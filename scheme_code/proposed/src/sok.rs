//! Five message-bound BG18-style proof relations with optimized circuits.
//! No identity public key is exposed by R/I/F/H. ACK has the certified Qg
//! as its public statement. Experimental implementation, not an audited SoK.
use ark_ec::{AffineRepr, CurveGroup, Group, pairing::{Pairing,PairingOutput}, hashing::{HashToCurve,curve_maps::wb::WBMap,map_to_curve_hasher::MapToCurveBasedHasher}};
use ark_ff::{BigInteger,Field,PrimeField,UniformRand,One,Zero,field_hashers::DefaultFieldHasher};
use ark_ed_on_bls12_381::{EdwardsProjective,EdwardsAffine,Fr as Secret};
use ark_groth16::{Groth16,ProvingKey,VerifyingKey};
use ark_r1cs_std::{alloc::AllocVar,bits::boolean::Boolean,eq::EqGadget,fields::{fp::FpVar,FieldVar},select::CondSelectGadget};
use ark_relations::r1cs::{ConstraintSynthesizer,ConstraintSystem,ConstraintSystemRef,SynthesisError};
use ark_serialize::CanonicalDeserialize;
use rand::{RngCore,CryptoRng};
use sha2::Sha256;
use zeroize::Zeroize;
use crate::{Bls12_381,Fr,G1,Result,merkle::{self,poseidon,poseidon_var,Tree,Path},util::{frame,hash,ser,need,fr_nonzero}};
pub use ark_ed_on_bls12_381::{EdwardsAffine as Point, Fr as Scalar};
pub const U_DOMAIN:u64=101;
pub const G_DOMAIN:u64=102;
pub const HO_DOMAIN:u64=103;
const POINT:u64=10; const U_LEAF:u64=11; const G_LEAF:u64=12;
const C0:u64=13; const BG:u64=14; const CR:u64=15;
const UID:u64=16; const HO_LEAF:u64=17; const HO_COM:u64=18;
pub fn scalar<R:RngCore+CryptoRng>(rng:&mut R)->Secret{loop{let s=Secret::rand(rng);if !s.is_zero(){return s;}}}
pub fn public_key(x:Secret)->Point{(EdwardsProjective::generator()*x).into_affine()}
pub fn valid_point(p:&Point)->bool{!p.is_zero()&&p.is_on_curve()&&p.is_in_correct_subgroup_assuming_on_curve()}
pub fn read_point(b:&[u8])->Result<Point>{let mut r=b;let p=Point::deserialize_compressed(&mut r).map_err(|_|"bad point encoding")?;need(r.is_empty()&&valid_point(&p),"invalid group point")?;Ok(p)}
pub fn dh(p:&Point,x:Secret)->Result<Point>{need(valid_point(p)&&!x.is_zero(),"invalid DH input")?;let z=(p.into_group()*x).into_affine();need(valid_point(&z),"invalid DH result")?;Ok(z)}
pub fn point_hash(p:&Point)->Fr{poseidon(POINT,p.x,p.y)}
pub fn ue_leaf(pid:Fr,q:&Point)->Fr{poseidon(U_LEAF,pid,point_hash(q))}
pub fn gnb_leaf(gid:Fr,q:&Point)->Fr{poseidon(G_LEAF,gid,point_hash(q))}
pub fn c0(pid:Fr,q:&Point,r:Fr)->Fr{poseidon(C0,ue_leaf(pid,q),r)}
pub fn bg(q:&Point,r:Fr)->Fr{poseidon(BG,point_hash(q),r)}
pub fn cr(gid:Fr,r:Fr)->Fr{poseidon(CR,gid,r)}
pub(crate) fn uid_hash(uid:Fr)->Fr{poseidon(UID,uid,Fr::zero())}
pub(crate) fn ho_leaf_from_hash(h:Fr,c:Fr)->Fr{poseidon(HO_LEAF,h,c)}
pub fn ho_leaf(uid:Fr,c:Fr)->Fr{ho_leaf_from_hash(uid_hash(uid),c)}
pub fn ho_commit(uid:Fr,r:Fr)->Fr{poseidon(HO_COM,uid,r)}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Kind{Registration,Initial,Forward,Handover,Ack}
impl Kind {
    pub const ALL:[Self;5]=[Self::Registration,Self::Initial,Self::Forward,Self::Handover,Self::Ack];
    pub fn label(self)->&'static str{match self{Self::Registration=>"R",Self::Initial=>"I",Self::Forward=>"F",Self::Handover=>"H",Self::Ack=>"ACK"}}
    fn count(self)->usize{match self{Self::Initial=>4,Self::Handover=>3,_=>2}}
}
/// Public statement: order is fixed by kind. Only the authority's roots enter it.
#[derive(Clone,Debug)]
pub enum Statement{
    Registration{root:merkle::Root,com:Fr},
    Initial{root:merkle::Root,x:Point,c0:Fr},
    Forward{root:merkle::Root,bg:Fr},
    Handover{reg:merkle::Root,ho:merkle::Root,com:Fr},
    Ack{q:Point},
}
impl Statement{
    pub fn kind(&self)->Kind{match self{Self::Registration{..}=>Kind::Registration,Self::Initial{..}=>Kind::Initial,Self::Forward{..}=>Kind::Forward,Self::Handover{..}=>Kind::Handover,Self::Ack{..}=>Kind::Ack}}
    pub fn inputs(&self)->Vec<Fr>{match self{Self::Registration{root,com}=>vec![root.value,*com],Self::Initial{root,x,c0}=>vec![root.value,x.x,x.y,*c0],Self::Forward{root,bg}=>vec![root.value,*bg],Self::Handover{reg,ho,com}=>vec![reg.value,ho.value,*com],Self::Ack{q}=>vec![q.x,q.y]}}
    fn valid(&self,d:usize)->bool{match self{Self::Registration{root,..}|Self::Forward{root,..}=>root.depth==d,Self::Initial{root,x,..}=>root.depth==d&&valid_point(x),Self::Handover{reg,ho,..}=>reg.depth==d&&ho.depth==d,Self::Ack{q}=>valid_point(q)}}
}
/// One circuit shape per language and tree depth. Values not used by a language
/// are ignored, not allocated. No branch in constraint generation depends on secrets.
#[derive(Clone)]
pub struct Circuit{
    pub kind:Kind,pub depth:usize,pub inputs:Vec<Fr>,pub id:Fr,pub sk:Secret,
    pub opening:Fr,pub a:Secret,pub uid:Fr,pub uid_open:Fr,pub reg_path:Path,pub ho_path:Path,
}
impl Circuit{
    pub fn blank(kind:Kind,depth:usize)->Self{Self{kind,depth,inputs:vec![Fr::zero();kind.count()],id:Fr::one(),sk:Secret::one(),opening:Fr::one(),a:Secret::one(),uid:Fr::one(),uid_open:Fr::one(),reg_path:Path::blank(depth),ho_path:Path::blank(depth)}}
    pub fn for_statement(s:&Statement,depth:usize)->Self{let mut c=Self::blank(s.kind(),depth);c.inputs=s.inputs();c}
    pub fn registration(tree:&Tree,gid:Fr,sk:Secret,r:Fr)->Result<(Statement,Self)>{
        crate::telemetry::measure("witness_build","R",||{let s=Statement::Registration{root:tree.root(),com:cr(gid,r)};let mut c=Self::for_statement(&s,tree.root().depth);c.id=gid;c.sk=sk;c.opening=r;c.reg_path=tree.path(gnb_leaf(gid,&public_key(sk)))?;Ok((s,c))
        })
    }
    pub fn initial(tree:&Tree,pid:Fr,sk:Secret,a:Secret,r:Fr)->Result<(Statement,Self)>{
        crate::telemetry::measure("witness_build","I",||{let s=Statement::Initial{root:tree.root(),x:public_key(a),c0:c0(pid,&public_key(sk),r)};let mut c=Self::for_statement(&s,tree.root().depth);c.id=pid;c.sk=sk;c.a=a;c.opening=r;c.reg_path=tree.path(ue_leaf(pid,&public_key(sk)))?;Ok((s,c))
        })
    }
    pub fn forward(tree:&Tree,gid:Fr,sk:Secret,r:Fr)->Result<(Statement,Self)>{
        crate::telemetry::measure("witness_build","F",||{let s=Statement::Forward{root:tree.root(),bg:bg(&public_key(sk),r)};let mut c=Self::for_statement(&s,tree.root().depth);c.id=gid;c.sk=sk;c.opening=r;c.reg_path=tree.path(gnb_leaf(gid,&public_key(sk)))?;Ok((s,c))
        })
    }
    pub fn handover(reg:&Tree,ho:&Tree,pid:Fr,sk:Secret,r0:Fr,uid:Fr,r:Fr)->Result<(Statement,Self)>{
        crate::telemetry::measure("witness_build","H",||{need(reg.root().depth==ho.root().depth,"tree depth mismatch")?;let q=public_key(sk);let s=Statement::Handover{reg:reg.root(),ho:ho.root(),com:ho_commit(uid,r)};let mut c=Self::for_statement(&s,reg.root().depth);c.id=pid;c.sk=sk;c.opening=r0;c.uid=uid;c.uid_open=r;c.reg_path=reg.path(ue_leaf(pid,&q))?;c.ho_path=ho.path(ho_leaf(uid,c0(pid,&q,r0)))?;Ok((s,c))
        })
    }
    pub fn ack(depth:usize,sk:Secret)->(Statement,Self){
        crate::telemetry::measure("witness_build","ACK",||{let s=Statement::Ack{q:public_key(sk)};let mut c=Self::for_statement(&s,depth);c.sk=sk;(s,c)
        })
    }
    pub fn inspect(&self)->Result<(bool,usize)>{let cs=ConstraintSystem::<Fr>::new_ref();self.clone().generate_constraints(cs.clone()).map_err(|_|"R1CS synthesis")?;let good=cs.is_satisfied().map_err(|_|"R1CS satisfaction")?;Ok((good,cs.num_constraints()))}
}
type V=FpVar<Fr>; type CS=ConstraintSystemRef<Fr>; type SRes<T>=std::result::Result<T,SynthesisError>;
fn constant(x:u64)->V{V::Constant(Fr::from(x))}
fn nz(cs:CS,x:Fr)->SRes<V>{let a=V::new_witness(cs.clone(),||Ok(x))?;let i=V::new_witness(cs,||Ok(x.inverse().unwrap_or_else(Fr::zero)))?;(&a*&i).enforce_equal(&constant(1))?;Ok(a)}
/// Fixed-base Jubjub exponentiation in its native base field (BLS12-381 Fr).
/// Each bit is boolean; scalar is canonical (< subgroup order), nonzero.
/// Complete Edwards addition formulas (a=-1, nonsquare d), fixed public powers.
fn fixed_base(cs:CS,s:Secret)->SRes<(V,V)>{
    let n=Secret::MODULUS_BIT_SIZE as usize;
    let raw=s.into_bigint().to_bits_le();let modulus=Secret::MODULUS.to_bits_le();
    let mut bits=Vec::with_capacity(n);for i in 0..n{bits.push(Boolean::new_witness(cs.clone(),||Ok(raw[i]))?);}
    let mut equal=Boolean::constant(true);let mut any=Boolean::constant(false);
    for i in (0..n).rev(){any=any.or(&bits[i])?;if modulus[i]{equal=equal.and(&bits[i])?;}else{equal.and(&bits[i])?.enforce_equal(&Boolean::constant(false))?;}}
    equal.enforce_equal(&Boolean::constant(false))?;any.enforce_equal(&Boolean::constant(true))?;
    windowed_base(&bits)
}
// Public, deterministic lookup table; no witness-dependent indexing or branching.
fn windows()->&'static Vec<[Point;8]>{
    static TABLE:std::sync::OnceLock<Vec<[Point;8]>>=std::sync::OnceLock::new();
    TABLE.get_or_init(||{
        let n=Secret::MODULUS_BIT_SIZE as usize;
        let mut base=EdwardsProjective::generator();
        let mut table=Vec::new();
        for _ in 0..((n+2)/3){
            let mut q=EdwardsProjective::zero();
            table.push(std::array::from_fn(|_|{let a=q.into_affine();q+=base;a}));
            for _ in 0..3{base.double_in_place();}
        }
        table
    })
}
// Evaluate a 2-bit lookup as a multilinear polynomial; share the b0*b1 product.
fn lookup2(c:[Fr;4],a:&V,b:&V,ab:&V)->V{
    V::Constant(c[0])+a*(c[1]-c[0])+b*(c[2]-c[0])+ab*(c[3]-c[2]-c[1]+c[0])
}
fn windowed_base(bits:&[Boolean<Fr>])->SRes<(V,V)>{
    let d=-Fr::from(10240u64)*Fr::from(10241u64).inverse().unwrap();
    let(mut x,mut y)=(constant(0),constant(1));
    for (j,t) in windows().iter().enumerate(){
        let bit=|i:usize|bits.get(3*j+i).cloned().unwrap_or_else(||Boolean::constant(false));
        let a=V::from(bit(0));let b=V::from(bit(1));let ab=&a*&b;let hi=bit(2);
        let u0=lookup2(std::array::from_fn(|i|t[i].x),&a,&b,&ab);
        let u1=lookup2(std::array::from_fn(|i|t[i+4].x),&a,&b,&ab);
        let v0=lookup2(std::array::from_fn(|i|t[i].y),&a,&b,&ab);
        let v1=lookup2(std::array::from_fn(|i|t[i+4].y),&a,&b,&ab);
        let u=V::conditionally_select(&hi,&u1,&u0)?;
        let v=V::conditionally_select(&hi,&v1,&v0)?;
        // Complete twisted Edwards addition for a=-1, with constrained inverses.
        let xx=&x*&u;let yy=&y*&v;
        let cross=(&x+&y)*(&u+&v)-&xx-&yy;
        let k=(&xx*&yy)*d;
        let nx=cross*(&constant(1)+&k).inverse()?;
        let ny=(&yy+&xx)*(&constant(1)-&k).inverse()?;
        x=nx;y=ny;
    }Ok((x,y))
}
fn path_var(cs:CS,mut v:V,p:&Path,depth:usize)->SRes<V>{
    if p.siblings.len()!=depth||p.right.len()!=depth{return Err(SynthesisError::Unsatisfiable);}
    for i in 0..depth{
        let s=V::new_witness(cs.clone(),||Ok(p.siblings[i]))?;
        let b=Boolean::new_witness(cs.clone(),||Ok(p.right[i]))?;
        let d=V::from(b)*(&s-&v);
        let(l,r)=(&v+&d,&s-&d);
        v=poseidon_var(2,l,r)?;
    }Ok(v)
}
impl ConstraintSynthesizer<Fr> for Circuit{
    fn generate_constraints(self,cs:CS)->SRes<()> {
        if self.inputs.len()!=self.kind.count()||!(1..=merkle::MAX_DEPTH).contains(&self.depth){return Err(SynthesisError::Unsatisfiable);}
        let mut p=Vec::new();for &v in &self.inputs{p.push(V::new_input(cs.clone(),||Ok(v))?);}
        let(qx,qy)=fixed_base(cs.clone(),self.sk)?;
        if self.kind==Kind::Ack{qx.enforce_equal(&p[0])?;qy.enforce_equal(&p[1])?;return Ok(());}
        let qh=poseidon_var(POINT,qx,qy)?;let id=nz(cs.clone(),self.id)?;let r=nz(cs.clone(),self.opening)?;
        let tag=if matches!(self.kind,Kind::Registration|Kind::Forward){G_LEAF}else{U_LEAF};
        let leaf=poseidon_var(tag,id.clone(),qh.clone())?;
        path_var(cs.clone(),leaf.clone(),&self.reg_path,self.depth)?.enforce_equal(&p[0])?;
        match self.kind{
            Kind::Registration=>poseidon_var(CR,id,r)?.enforce_equal(&p[1])?,
            Kind::Forward=>poseidon_var(BG,qh,r)?.enforce_equal(&p[1])?,
            Kind::Initial=>{let(x,y)=fixed_base(cs.clone(),self.a)?;x.enforce_equal(&p[1])?;y.enforce_equal(&p[2])?;poseidon_var(C0,leaf,r)?.enforce_equal(&p[3])?;},
            Kind::Handover=>{let c=poseidon_var(C0,leaf,r)?;let uid=nz(cs.clone(),self.uid)?;let rr=nz(cs.clone(),self.uid_open)?;let hu=poseidon_var(UID,uid.clone(),constant(0))?;let hl=poseidon_var(HO_LEAF,hu,c)?;path_var(cs,hl,&self.ho_path,self.depth)?.enforce_equal(&p[1])?;poseidon_var(HO_COM,uid,rr)?.enforce_equal(&p[2])?;},
            Kind::Ack=>unreachable!(),
        }Ok(())
    }
}
/// Fixed implementation identity, not a selectable backend.
pub fn profile()->&'static str{"optimized-i"}
/// All five proof relations use the same canonical compressed BG18 format.
pub fn proof_size(_kind:Kind)->usize{336}
type A1=ark_bls12_381::G1Affine;
type A2=ark_bls12_381::G2Affine;
#[derive(Clone)]
pub enum Proof{
    Bg18{a:A1,b:A2,c:A1,delta:A2,z:A1},
}
fn read<T:CanonicalDeserialize>(r:&mut &[u8])->Result<T>{
    T::deserialize_compressed(r).map_err(|_|"invalid canonical SoK encoding")
}
impl Proof{
    pub fn bytes(&self)->Vec<u8>{
        let fields=match self{
            Self::Bg18{a,b,c,delta,z}=>vec![ser(a),ser(b),ser(c),ser(delta),ser(z)],
        };
        fields.concat()
    }
    pub fn parse(b:&[u8])->Result<Self>{
        let mut r=b;
        let p=match b.len(){
            336=>{
                let a:A1=read(&mut r)?;
                let bb:A2=read(&mut r)?;
                let c:A1=read(&mut r)?;
                let delta:A2=read(&mut r)?;
                let z:A1=read(&mut r)?;
                // A BG18 proof must not contain an identity component.
                // Canonical encodings of the point at infinity are rejected here.
                need(!a.is_zero()&&!bb.is_zero()&&!c.is_zero()&&!delta.is_zero()&&!z.is_zero(),
                     "SoK identity component")?;
                Self::Bg18{a,b:bb,c,delta,z}
            }
            _=>return Err("SoK length"),
        };
        need(r.is_empty(),"SoK trailing bytes")?;Ok(p)
    }
}
fn h_point(vk:&VerifyingKey<Bls12_381>,kind:Kind,inputs:&[Fr],message:&[u8],a:&A1,b:&A2,c:&A1,delta:&A2)->G1{
    type H=MapToCurveBasedHasher<G1,DefaultFieldHasher<Sha256,128>,WBMap<ark_bls12_381::g1::Config>>;
    let h=H::new(b"PROPOSED-SOK-BG18-BLS12381G1_XMD:SHA-256_SSWU_RO_").expect("DST");
    let vk_id=hash(b"proposed/vk",&[&ser(vk)]);
    let t=frame(b"proposed/SoK/BG18/v1",&[kind.label().as_bytes(),&vk_id,&ser(&inputs.to_vec()),message,&ser(a),&ser(b),&ser(c),&ser(delta)]);
    h.hash(&t).expect("hash-to-curve").into_group()
}
fn good1(p:&A1)->bool{!p.is_zero()&&p.is_on_curve()&&p.is_in_correct_subgroup_assuming_on_curve()}
fn good2(p:&A2)->bool{!p.is_zero()&&p.is_on_curve()&&p.is_in_correct_subgroup_assuming_on_curve()}
/// Actor-local, one-use secret. No session message is accepted at preparation.
pub(crate) struct PreparedProof {
    kind:Kind, depth:usize, key_id:[u8;32], inputs:Vec<Fr>,
    a:A1, b:A2, c:A1, delta:A2, d:Fr,
}
impl Drop for PreparedProof { fn drop(&mut self){ self.d.zeroize(); } }
pub struct Params{pub kind:Kind,pub depth:usize,pk:ProvingKey<Bls12_381>,alpha_beta:PairingOutput<Bls12_381>,key_id:[u8;32]}
impl Params{
    pub fn setup<R:RngCore+CryptoRng>(kind:Kind,depth:usize,rng:&mut R)->Result<Self>{
        crate::telemetry::measure("crs_setup",kind.label(),||{
        need((1..=merkle::MAX_DEPTH).contains(&depth),"SoK depth")?;
        let pk=Groth16::<Bls12_381>::generate_random_parameters_with_reduction(Circuit::blank(kind,depth),rng)
            .map_err(|_|"SoK setup")?;
        let alpha_beta=Bls12_381::pairing(pk.vk.alpha_g1,pk.vk.beta_g2);
        let key_id=hash(b"proposed/vk",&[&ser(&pk.vk)]);
        Ok(Self{kind,depth,pk,alpha_beta,key_id})
    
        })
    }
    pub fn pk_bytes(&self)->usize{
        use ark_serialize::{CanonicalSerialize,Compress};
        self.pk.serialized_size(Compress::Yes)
    }
    pub fn vk_bytes(&self)->usize{ser(&self.pk.vk).len()}
    /// Offline: witness validation, Groth16 generation and BG18 blinding.
    /// The original circuit statement and randomness distribution are preserved.
    pub(crate) fn prepare_proof<R:RngCore+CryptoRng>(&self,s:&Statement,c:Circuit,rng:&mut R)->Result<PreparedProof>{
        crate::telemetry::measure("prove_offline",self.kind.label(),||{
        need(s.kind()==self.kind&&s.valid(self.depth)&&c.kind==self.kind&&c.depth==self.depth&&c.inputs==s.inputs(),"SoK offline statement/circuit mismatch")?;
        need(c.inspect()?.0,"SoK offline unsatisfied witness")?;
        let pk=&self.pk;
        for _ in 0..16 {
            let raw=Groth16::<Bls12_381>::create_random_proof_with_reduction(c.clone(),pk,rng).map_err(|_|"offline Groth16 prove")?;
            if !good1(&raw.a)||!good2(&raw.b)||!good1(&raw.c){continue;}
            let d=fr_nonzero(rng);
            let delta=(pk.vk.delta_g2.into_group()*d).into_affine();
            let c=(raw.c.into_group()*d.inverse().unwrap()).into_affine();
            return Ok(PreparedProof{kind:self.kind,depth:self.depth,key_id:self.key_id,
                inputs:s.inputs(),a:raw.a,b:raw.b,c,delta,d});
        }
        Err("offline SoK degenerate proof")
    
        })
    }
    /// Online: bind the real session message, then consume the secret d.
    /// Exactly the same transcript and hash-to-curve as the original prover.
    pub(crate) fn finish_proof(&self,s:&Statement,message:&[u8],p:PreparedProof)->Result<Proof>{
        crate::telemetry::measure("prove_online",self.kind.label(),||{
        need(s.kind()==self.kind&&s.valid(self.depth)&&p.kind==self.kind&&p.depth==self.depth
            &&p.key_id==self.key_id&&p.inputs==s.inputs(),"stale/foreign offline SoK")?;
        let z=(h_point(&self.pk.vk,self.kind,&p.inputs,message,&p.a,&p.b,&p.c,&p.delta)*p.d).into_affine();
        // Fail closed in the negligible degenerate case; never reuse a token.
        need(good1(&z),"online SoK degenerate proof")?;
        Ok(Proof::Bg18{a:p.a,b:p.b,c:p.c,delta:p.delta,z})
    
        })
    }
    pub fn prove<R:RngCore+CryptoRng>(&self,s:&Statement,message:&[u8],c:Circuit,rng:&mut R)->Result<Proof>{
        crate::telemetry::measure("prove_unsplit",self.kind.label(),||{
        need(s.kind()==self.kind&&s.valid(self.depth)&&c.kind==self.kind&&c.depth==self.depth&&c.inputs==s.inputs(),"SoK statement/circuit mismatch")?;
        let pk=&self.pk;
        need(c.inspect()?.0,"SoK unsatisfied witness")?;
        let inputs=s.inputs();
        for _ in 0..16{
            let raw=Groth16::<Bls12_381>::create_random_proof_with_reduction(c.clone(),pk,rng).map_err(|_|"Groth16 prove")?;
            if !good1(&raw.a)||!good2(&raw.b)||!good1(&raw.c){continue;}
            let d=fr_nonzero(rng);
            let delta=(pk.vk.delta_g2.into_group()*d).into_affine();
            let c=(raw.c.into_group()*d.inverse().unwrap()).into_affine();
            let z=(h_point(&pk.vk,self.kind,&inputs,message,&raw.a,&raw.b,&c,&delta)*d).into_affine();
            if good1(&z){return Ok(Proof::Bg18{a:raw.a,b:raw.b,c,delta,z});}
        }
        Err("SoK degenerate proof; retry")
    
        })
    }
    pub fn verify(&self,s:&Statement,message:&[u8],p:&Proof)->bool{
        crate::telemetry::measure("verify",self.kind.label(),||{
        if s.kind()!=self.kind||!s.valid(self.depth){return false;}
        let pk=&self.pk;let alpha_beta=&self.alpha_beta;
        let vk=&pk.vk;let inputs=s.inputs();
        if vk.gamma_abc_g1.len()!=inputs.len()+1{return false;}
        let mut ic=vk.gamma_abc_g1[0].into_group();
        for(x,g)in inputs.iter().zip(&vk.gamma_abc_g1[1..]){ic+=g.into_group()* *x;}
        let Proof::Bg18{a,b,c,delta,z}=p;
        if !good1(a)||!good2(b)||!good1(c)||!good2(delta)||!good1(z){return false;}
        let h=h_point(vk,self.kind,&inputs,message,a,b,c,delta);
        if !Bls12_381::multi_pairing([h,-z.into_group()],[*delta,vk.delta_g2]).is_zero(){return false;}
        Bls12_381::multi_pairing([a.into_group(),-ic,-c.into_group()],[*b,vk.gamma_g2,*delta]).eq(alpha_beta)
    
        })
    }
}
pub struct Suite{pub depth:usize,keys:Vec<Params>}
impl Suite{pub fn setup<R:RngCore+CryptoRng>(depth:usize,rng:&mut R)->Result<Self>{let mut keys=Vec::new();for k in Kind::ALL{keys.push(Params::setup(k,depth,rng)?);}Ok(Self{depth,keys})}pub fn get(&self,k:Kind)->&Params{&self.keys[Kind::ALL.iter().position(|x|*x==k).unwrap()]}}

#[cfg(test)]
mod window_tests{
    use super::*;
    use rand::{SeedableRng,rngs::StdRng};
    #[test]
    fn optimized_fixed_base_matches_native(){
        let mut rng=StdRng::seed_from_u64(20261204);
        let mut samples=vec![Secret::one(),Secret::from(7u64),Secret::from(8u64),-Secret::one()];
        for _ in 0..8{samples.push(scalar(&mut rng));}
        for sk in samples{
            let q=public_key(sk);
            let cs=ConstraintSystem::<Fr>::new_ref();
            let(x,y)=fixed_base(cs.clone(),sk).unwrap();
            x.enforce_equal(&V::Constant(q.x)).unwrap();
            y.enforce_equal(&V::Constant(q.y)).unwrap();
            assert!(cs.is_satisfied().unwrap());
            println!("optimized fixed-base constraints: {}",cs.num_constraints());
        }
    }
    #[test]
    fn optimized_fixed_base_rejects_zero(){
        let cs=ConstraintSystem::<Fr>::new_ref();
        // A constant/boolean gadget may report an error immediately or a bad R1CS.
        if fixed_base(cs.clone(),Secret::zero()).is_ok(){assert!(!cs.is_satisfied().unwrap());}
    }
}

#[cfg(test)]
mod offline_bg18_tests {
    use super::*;
    use rand::{SeedableRng,rngs::StdRng};
    #[test]
    fn split_all_online_languages_matches_original_and_binds_live_message(){
        let mut rng=StdRng::seed_from_u64(842);
        let pid=Fr::from(17u64); let gid=Fr::from(23u64);
        let sk=scalar(&mut rng); let a=scalar(&mut rng);
        let ru=fr_nonzero(&mut rng); let rg=fr_nonzero(&mut rng);
        let uid=fr_nonzero(&mut rng); let rh=fr_nonzero(&mut rng);
        let mut reg=Tree::new(2,U_DOMAIN).unwrap();
        reg.insert(ue_leaf(pid,&public_key(sk))).unwrap();
        let mut gnbs=Tree::new(2,G_DOMAIN).unwrap();
        gnbs.insert(gnb_leaf(gid,&public_key(sk))).unwrap();
        let mut ho=Tree::new(2,HO_DOMAIN).unwrap();
        ho.insert(ho_leaf(uid,c0(pid,&public_key(sk),ru))).unwrap();
        let cases=[
            Circuit::initial(&reg,pid,sk,a,ru).unwrap(),
            Circuit::forward(&gnbs,gid,sk,rg).unwrap(),
            Circuit::handover(&reg,&ho,pid,sk,ru,uid,rh).unwrap(),
            Circuit::ack(2,sk),
        ];
        for (s,c) in cases {
            let p=Params::setup(s.kind(),2,&mut rng).unwrap();
            let mut r1=StdRng::seed_from_u64(911);
            let mut r2=StdRng::seed_from_u64(911);
            let raw=p.prepare_proof(&s,c.clone(),&mut r1).unwrap();
            let msg=b"real session transcript, not available offline";
            let split=p.finish_proof(&s,msg,raw).unwrap();
            let standard=p.prove(&s,msg,c.clone(),&mut r2).unwrap();
            assert_eq!(split.bytes(),standard.bytes());
            assert_eq!(split.bytes().len(),336);
            assert!(p.verify(&s,msg,&split));
            assert!(!p.verify(&s,b"changed live transcript",&split));
            let raw=p.prepare_proof(&s,c.clone(),&mut rng).unwrap();
            let wrong=match s.clone(){
                Statement::Initial{root,x,c0}=>Statement::Initial{root,x,c0:c0+Fr::one()},
                Statement::Forward{root,bg}=>Statement::Forward{root,bg:bg+Fr::one()},
                Statement::Handover{reg,ho,com}=>Statement::Handover{reg,ho,com:com+Fr::one()},
                Statement::Ack{..}=>Statement::Ack{q:public_key(scalar(&mut rng))},
                _=>unreachable!(),
            };
            assert!(p.finish_proof(&wrong,msg,raw).is_err());
        }
    }
}

#[cfg(test)]
mod offline_uid_hash_tests {
    use super::*;
    #[test]
    fn staged_uid_hash_has_original_leaf_semantics(){
        for i in 1..20u64 {
            let uid=Fr::from(i);let c=Fr::from(100+i);
            let expected=poseidon(HO_LEAF,poseidon(UID,uid,Fr::zero()),c);
            assert_eq!(ho_leaf_from_hash(uid_hash(uid),c),expected);
            assert_eq!(ho_leaf(uid,c),expected);
        }
    }
}
