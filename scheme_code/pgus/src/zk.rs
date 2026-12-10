//! PGUS membership proof: Poseidon Merkle tree + Groth16 over BLS12-381 Fr.
//! The verifier takes an authoritative root, not a prover-provided root or list.
//! Private: identity, opening, sibling hashes, direction bits. Public: domain,
//! root, commitment, context digest. All four are constrained in the circuit.
use std::{collections::HashMap, sync::OnceLock};
use ark_crypto_primitives::sponge::poseidon::find_poseidon_ark_and_mds;
use ark_ec::AffineRepr;
use ark_ff::{Field, PrimeField, Zero, One};
use ark_groth16::{Groth16, PreparedVerifyingKey, ProvingKey, prepare_verifying_key};
use ark_r1cs_std::{alloc::AllocVar, bits::boolean::Boolean, eq::EqGadget, fields::{fp::FpVar, FieldVar}, select::CondSelectGadget};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem, ConstraintSystemRef, SynthesisError};
use ark_serialize::CanonicalDeserialize;
use rand::{RngCore, CryptoRng};
use crate::{Bls12_381, Fr, Result, util::{fr_nonzero, hash, need, ser}};

pub const MAX_DEPTH: usize = 12; // 4096 experimental members; not a protocol limit.
const RF: usize = 8;
const RP: usize = 57;
const LEAF: u64 = 1;
const NODE: u64 = 2;
const COMMIT: u64 = 3;
const OPEN: u64 = 4;
const EMPTY: u64 = 5;
type Constants = (Vec<Vec<Fr>>, Vec<Vec<Fr>>);
fn constants() -> &'static Constants {
    static C: OnceLock<Constants> = OnceLock::new();
    // Poseidon t=3, alpha=5, 8 full, 57 partial rounds, capacity=1.
    // Deterministic Grain LFSR, as in arkworks and the Poseidon reference.
    C.get_or_init(|| find_poseidon_ark_and_mds::<Fr>(255, 2, RF as u64, RP as u64, 0))
}
fn full(round: usize) -> bool { round < RF/2 || round >= RF/2 + RP }
/// Fixed arity hash, capacity/domain tag in state[0], output state[0].
pub fn poseidon(tag: u64, a: Fr, b: Fr) -> Fr {
    let (rc, mds) = constants();
    let mut x = [Fr::from(tag), a, b];
    for r in 0..RF+RP {
        for j in 0..3 { x[j] += rc[r][j]; if full(r) || j == 0 { x[j] = x[j].pow([5]); } }
        x = std::array::from_fn(|i| (0..3).map(|j| mds[i][j]*x[j]).sum());
    }
    x[0]
}
fn poseidon_var(tag: u64, a: FpVar<Fr>, b: FpVar<Fr>) -> std::result::Result<FpVar<Fr>, SynthesisError> {
    let (rc, mds) = constants();
    let mut x = [FpVar::Constant(Fr::from(tag)), a, b];
    for r in 0..RF+RP {
        for j in 0..3 {
            x[j] = &x[j] + rc[r][j];
            if full(r) || j == 0 { let x2=x[j].square()?; let x4=x2.square()?; x[j]=&x4*&x[j]; }
        }
        x = std::array::from_fn(|i| (0..3).fold(FpVar::Constant(Fr::zero()), |acc,j| acc + &x[j]*mds[i][j]));
    }
    Ok(x[0].clone())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum Domain { Gid=1, Pid=2, Uid=3, Benchmark=4 }
impl Domain { fn scalar(self) -> Fr { Fr::from(self as u64) } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Root { pub domain: Domain, pub depth: usize, pub value: Fr }
#[derive(Clone)]
pub struct Path { pub siblings: Vec<Fr>, pub right: Vec<bool> }
#[derive(Clone)]
pub struct MerkleTree {
    domain: Domain, depth: usize, levels: Vec<Vec<Fr>>, positions: HashMap<Fr,usize>, len: usize,
}
pub fn depth_for(n: usize) -> Result<usize> {
    need((1..=(1usize<<MAX_DEPTH)).contains(&n), "Merkle: list size out of range")?;
    Ok((usize::BITS - (n-1).leading_zeros()).max(1) as usize)
}
fn leaf(domain: Domain, id: Fr) -> Fr { poseidon(LEAF, domain.scalar(), id) }
/// Private, typed UID leaf. The online insertion still checks the current tree.
pub(crate) struct PreparedIdentity { domain:Domain, id:Fr, leaf:Fr }
impl PreparedIdentity { pub(crate) fn id(&self)->Fr{self.id} }
impl MerkleTree {
    pub fn new(domain: Domain, depth: usize) -> Result<Self> {
        need((1..=MAX_DEPTH).contains(&depth), "Merkle: bad depth")?;
        let mut pad=poseidon(EMPTY,domain.scalar(),Fr::zero()); let mut levels=Vec::with_capacity(depth+1);
        for h in 0..=depth { levels.push(vec![pad;1usize<<(depth-h)]); if h<depth { pad=poseidon(NODE,pad,pad); } }
        Ok(Self{domain,depth,levels,positions:HashMap::new(),len:0})
    }
    pub fn from_ids(domain: Domain, depth: usize, ids: &[Fr]) -> Result<Self> {
        let mut t=Self::new(domain,depth)?;
        need(ids.len()<=(1usize<<depth),"Merkle: too many identities")?;
        let pad=t.levels[0][0];
        for (i,id) in ids.iter().copied().enumerate(){
            need(!id.is_zero(),"Merkle: zero identity")?;let l=leaf(domain,id);
            need(l!=pad&&!t.positions.contains_key(&l),"Merkle: duplicate or reserved leaf")?;
            t.positions.insert(l,i);t.levels[0][i]=l;
        }
        t.len=ids.len();
        for h in 0..depth{for i in 0..(1usize<<(depth-h-1)){
            let v=poseidon(NODE,t.levels[h][2*i],t.levels[h][2*i+1]);t.levels[h+1][i]=v;
        }}
        Ok(t)
    }
    pub fn len(&self)->usize { self.len }
    pub fn snapshot(&self)->Root { Root{domain:self.domain,depth:self.depth,value:self.levels[self.depth][0]} }
    pub fn insert(&mut self, id: Fr)->Result<()> {
        let p=self.prepare_identity(id);
        self.insert_prepared(p)
    }
    pub(crate) fn prepare_identity(&self,id:Fr)->PreparedIdentity{
        PreparedIdentity{domain:self.domain,id,leaf:leaf(self.domain,id)}
    }
    pub(crate) fn available(&self,p:&PreparedIdentity)->bool{
        p.domain==self.domain&&!p.id.is_zero()&&!self.positions.contains_key(&p.leaf)
    }
    pub(crate) fn insert_prepared(&mut self,p:PreparedIdentity)->Result<()> {
        need(self.available(&p)&&self.len < (1usize<<self.depth),"Merkle: invalid/duplicate identity or full tree")?;
        let l=p.leaf;
        need(l!=poseidon(EMPTY,self.domain.scalar(),Fr::zero()) && !self.positions.contains_key(&l),"Merkle: duplicate or reserved leaf")?;
        let mut i=self.len; self.positions.insert(l,i);self.len+=1;self.levels[0][i]=l;
        for h in 0..self.depth { let left=i&!1; let v=poseidon(NODE,self.levels[h][left],self.levels[h][left+1]); i/=2;self.levels[h+1][i]=v; }
        Ok(())
    }
    pub fn path(&self,id:Fr)->Result<Path> {
        need(!id.is_zero(),"Merkle: zero identity")?;
        let mut i=*self.positions.get(&leaf(self.domain,id)).ok_or("Merkle: identity not registered")?;
        let mut siblings=Vec::with_capacity(self.depth);let mut right=Vec::with_capacity(self.depth);
        for h in 0..self.depth { siblings.push(self.levels[h][i^1]);right.push(i&1==1);i/=2; }
        Ok(Path{siblings,right})
    }
}
pub fn context_scalar(ctx:&[u8])->Fr { Fr::from_le_bytes_mod_order(&hash(b"PGUS/ZK/context/v3",&[ctx])) }
pub fn commitment(id:Fr, opening:Fr, context:Fr)->Fr { poseidon(COMMIT,id,poseidon(OPEN,opening,context)) }
pub fn public_inputs(root:Root, com:Fr, ctx:&[u8])->[Fr;4] { [root.domain.scalar(),root.value,com,context_scalar(ctx)] }
#[derive(Clone)]
pub struct MembershipCircuit {
    pub root:Root, pub com:Fr, pub context:Fr, pub id:Fr, pub opening:Fr, pub path:Path,
}
impl MembershipCircuit {
    pub fn new(tree:&MerkleTree,id:Fr,opening:Fr,ctx:&[u8])->Result<Self> {
        let root=tree.snapshot();let context=context_scalar(ctx);Ok(Self{root,com:commitment(id,opening,context),context,id,opening,path:tree.path(id)?})
    }
    fn blank(depth:usize)->Self { Self{root:Root{domain:Domain::Gid,depth,value:Fr::zero()},com:Fr::zero(),context:Fr::zero(),id:Fr::one(),opening:Fr::one(),path:Path{siblings:vec![Fr::zero();depth],right:vec![false;depth]}} }
    pub fn satisfied(&self)->Result<bool> {
        let cs=ConstraintSystem::<Fr>::new_ref();self.clone().generate_constraints(cs.clone()).map_err(|_|"R1CS synthesis")?;cs.is_satisfied().map_err(|_|"R1CS satisfaction")
    }
}
impl ConstraintSynthesizer<Fr> for MembershipCircuit {
    fn generate_constraints(self, cs:ConstraintSystemRef<Fr>)->std::result::Result<(),SynthesisError>{
        if self.path.siblings.len()!=self.root.depth || self.path.right.len()!=self.root.depth || !(1..=MAX_DEPTH).contains(&self.root.depth) {return Err(SynthesisError::Unsatisfiable);}
        // Input order must exactly match public_inputs(). No public path/index.
        let domain=FpVar::new_input(cs.clone(),||Ok(self.root.domain.scalar()))?;
        let root=FpVar::new_input(cs.clone(),||Ok(self.root.value))?;
        let com=FpVar::new_input(cs.clone(),||Ok(self.com))?;
        let ctx=FpVar::new_input(cs.clone(),||Ok(self.context))?;
        let id=FpVar::new_witness(cs.clone(),||Ok(self.id))?;
        let opening=FpVar::new_witness(cs.clone(),||Ok(self.opening))?;
        let ii=FpVar::new_witness(cs.clone(),||Ok(self.id.inverse().unwrap_or_else(Fr::zero)))?;
        let oi=FpVar::new_witness(cs.clone(),||Ok(self.opening.inverse().unwrap_or_else(Fr::zero)))?;
        (&id*&ii).enforce_equal(&FpVar::Constant(Fr::one()))?;
        (&opening*&oi).enforce_equal(&FpVar::Constant(Fr::one()))?;
        let mut current=poseidon_var(LEAF,domain,id.clone())?;
        for j in 0..self.root.depth {
            let sibling=FpVar::new_witness(cs.clone(),||Ok(self.path.siblings[j]))?;
            let right=Boolean::new_witness(cs.clone(),||Ok(self.path.right[j]))?;
            let left=FpVar::conditionally_select(&right,&sibling,&current)?;
            let other=FpVar::conditionally_select(&right,&current,&sibling)?;
            current=poseidon_var(NODE,left,other)?;
        }
        current.enforce_equal(&root)?;
        let inner=poseidon_var(OPEN,opening,ctx)?;
        poseidon_var(COMMIT,id,inner)?.enforce_equal(&com)?;
        Ok(())
    }
}
#[derive(Clone)]
pub struct Proof { pub inner: ark_groth16::Proof<Bls12_381> }
impl Proof {
    pub fn bytes(&self)->Vec<u8>{ser(&self.inner)}
    pub fn from_bytes(b:&[u8])->Result<Self>{
        need(b.len()==192,"Groth16 proof length")?;
        let mut r=b;
        let inner=ark_groth16::Proof::<Bls12_381>::deserialize_compressed(&mut r).map_err(|_|"Groth16 invalid proof encoding")?;
        need(r.is_empty(),"Groth16 trailing bytes")?;
        let p=Self{inner};
        // Reject non-canonical bytes. arkworks' compressed point decoder accepts
        // arbitrary field bytes when the infinity flag is set (e.g. [255;192]
        // decodes as the identity triple), so a byte-level import must also
        // require that re-encoding reproduces the input exactly, and that no
        // component is the identity (never valid for a real Groth16 proof).
        need(p.bytes().as_slice()==b,"Groth16 non-canonical proof encoding")?;
        let q=&p.inner;
        need(!q.a.is_zero()&&!q.b.is_zero()&&!q.c.is_zero(),"Groth16 identity proof component")?;
        Ok(p)
    }
}
pub struct Verifier { depth:usize, pvk:PreparedVerifyingKey<Bls12_381> }
pub struct Params { depth:usize, pk:ProvingKey<Bls12_381>, pub verifier:Verifier }
impl Params {
    pub fn setup<R:RngCore+CryptoRng>(depth:usize,rng:&mut R)->Result<Self>{
        need((1..=MAX_DEPTH).contains(&depth),"Groth16 depth")?;
        let pk=Groth16::<Bls12_381>::generate_random_parameters_with_reduction(MembershipCircuit::blank(depth),rng).map_err(|_|"Groth16 setup failed")?;
        let pvk=prepare_verifying_key(&pk.vk);Ok(Self{depth,pk,verifier:Verifier{depth,pvk}})
    }
    pub fn proving_key_bytes(&self)->usize { use ark_serialize::{CanonicalSerialize,Compress};self.pk.serialized_size(Compress::Yes) }
    pub fn verifying_key_bytes(&self)->usize { use ark_serialize::{CanonicalSerialize,Compress};self.pk.vk.serialized_size(Compress::Yes) }
}
pub fn prove<R:RngCore+CryptoRng>(p:&Params,tree:&MerkleTree,id:Fr,ctx:&[u8],rng:&mut R)->Result<(Fr,Proof)>{
    need(tree.depth==p.depth,"Groth16 tree/setup depth mismatch")?;
    let c=MembershipCircuit::new(tree,id,fr_nonzero(rng),ctx)?;let com=c.com;
    // This circuit is built from the authenticated tree and matching secret.
    // The public API cannot inject arbitrary path assignments. Negative circuit
    // tests deliberately construct invalid witnesses and check satisfaction.
    let inner=Groth16::<Bls12_381>::create_random_proof_with_reduction(c,&p.pk,rng).map_err(|_|"Groth16 prove failed")?;
    Ok((com,Proof{inner}))
}
pub fn verify(v:&Verifier,root:Root,com:Fr,ctx:&[u8],proof:&Proof)->bool{
    if root.depth!=v.depth {return false;}
    // Canonical deserialization validates subgroup on wire import. Also guard
    // direct typed inputs (tests and in-process callers can construct points).
    let p=&proof.inner;
    if p.a.is_zero()||p.b.is_zero()||p.c.is_zero()||!p.a.is_on_curve()||!p.b.is_on_curve()||!p.c.is_on_curve()||!p.a.is_in_correct_subgroup_assuming_on_curve()||!p.b.is_in_correct_subgroup_assuming_on_curve()||!p.c.is_in_correct_subgroup_assuming_on_curve(){return false;}
    Groth16::<Bls12_381>::verify_proof(&v.pvk,p,&public_inputs(root,com,ctx)).unwrap_or(false)
}


/// Paper Fig. 2 / Fig. 4 membership relation. Deliberately separate from the
/// old research reconstruction above, which binds a context inside Groth16.
/// Public: (registry domain, authoritative Merkle root, commitment).
/// Private: (identity, opening, Merkle authentication path).
/// Poseidon commitment/hash and Groth16 are our selected instantiation,
/// NOT a claim about the original authors' executable implementation.
pub mod paper {
    use super::*;
    // Distinct commitment domain: no session context, ephemeral public key,
    // timestamp, nonce, or gNB key enters this commitment or R1CS.
    const PAPER_COMMIT:u64=6;
    fn commitment(id:Fr,r:Fr)->Fr { poseidon(PAPER_COMMIT,id,r) }
    fn inputs(root:Root,com:Fr)->[Fr;3]{[root.domain.scalar(),root.value,com]}
    #[derive(Clone)]
    struct Circuit { root:Root,com:Fr,id:Fr,r:Fr,path:Path }
    impl Circuit {
        fn blank(depth:usize)->Self{
            Self{root:Root{domain:Domain::Pid,depth,value:Fr::zero()},
                com:Fr::zero(),id:Fr::one(),r:Fr::one(),
                path:Path{siblings:vec![Fr::zero();depth],right:vec![false;depth]}}
        }
        fn new(t:&MerkleTree,id:Fr,r:Fr)->Result<Self>{
            Ok(Self{root:t.snapshot(),com:commitment(id,r),id,r,path:t.path(id)?})
        }
    }
    impl ConstraintSynthesizer<Fr> for Circuit {
        fn generate_constraints(self,cs:ConstraintSystemRef<Fr>)->std::result::Result<(),SynthesisError>{
            if self.path.siblings.len()!=self.root.depth || self.path.right.len()!=self.root.depth
                || !(1..=MAX_DEPTH).contains(&self.root.depth){return Err(SynthesisError::Unsatisfiable);}
            let domain=FpVar::new_input(cs.clone(),||Ok(self.root.domain.scalar()))?;
            let root=FpVar::new_input(cs.clone(),||Ok(self.root.value))?;
            let com=FpVar::new_input(cs.clone(),||Ok(self.com))?;
            let id=FpVar::new_witness(cs.clone(),||Ok(self.id))?;
            let r=FpVar::new_witness(cs.clone(),||Ok(self.r))?;
            let ii=FpVar::new_witness(cs.clone(),||Ok(self.id.inverse().unwrap_or_else(Fr::zero)))?;
            let ri=FpVar::new_witness(cs.clone(),||Ok(self.r.inverse().unwrap_or_else(Fr::zero)))?;
            (&id*&ii).enforce_equal(&FpVar::Constant(Fr::one()))?;
            (&r*&ri).enforce_equal(&FpVar::Constant(Fr::one()))?;
            let mut current=poseidon_var(LEAF,domain,id.clone())?;
            for j in 0..self.root.depth{
                let sibling=FpVar::new_witness(cs.clone(),||Ok(self.path.siblings[j]))?;
                let right=Boolean::new_witness(cs.clone(),||Ok(self.path.right[j]))?;
                let left=FpVar::conditionally_select(&right,&sibling,&current)?;
                let other=FpVar::conditionally_select(&right,&current,&sibling)?;
                current=poseidon_var(NODE,left,other)?;
            }
            current.enforce_equal(&root)?;
            poseidon_var(PAPER_COMMIT,id,r)?.enforce_equal(&com)?;
            Ok(())
        }
    }
    #[derive(Clone)]
    pub struct MembershipProof { inner:Proof }
    impl MembershipProof { pub fn bytes(&self)->Vec<u8>{self.inner.bytes()} }
    pub struct Params { depth:usize,pk:ProvingKey<Bls12_381>,pvk:PreparedVerifyingKey<Bls12_381>,key_id:[u8;32] }
    /// Non-Clone, one-use preparation; no signing secret or opening needs to
    /// survive full proof generation. Owner identity remains actor-local.
    pub(crate) struct Prepared {root:Root,key_id:[u8;32],id:Fr,com:Fr,proof:MembershipProof}
    impl Params {
        pub fn setup<R:RngCore+CryptoRng>(depth:usize,rng:&mut R)->Result<Self>{
        crate::telemetry::measure("crs_setup","ZKP",||{
            need((1..=MAX_DEPTH).contains(&depth),"paper Groth16 depth")?;
            let pk=Groth16::<Bls12_381>::generate_random_parameters_with_reduction(Circuit::blank(depth),rng)
                .map_err(|_|"paper Groth16 setup")?;
            let pvk=prepare_verifying_key(&pk.vk);
            let key_id=hash(b"PGUS/paper/CRS",&[&ser(&pk.vk)]);
            Ok(Self{depth,pk,pvk,key_id})
        
        })
    }
        pub(crate) fn prepare<R:RngCore+CryptoRng>(&self,t:&MerkleTree,id:Fr,rng:&mut R)->Result<Prepared>{
            need(t.depth==self.depth&&matches!(t.domain,Domain::Pid|Domain::Uid),"paper membership domain/depth")?;
            let c=crate::telemetry::measure("witness_build",match t.domain{Domain::Pid=>"AKA-ZKP",_=>"HO-ZKP"},||Circuit::new(t,id,fr_nonzero(rng)))?;
            let com=c.com;
            let inner=crate::telemetry::measure("prove_offline",match t.domain{Domain::Pid=>"AKA-ZKP",_=>"HO-ZKP"},||
                Groth16::<Bls12_381>::create_random_proof_with_reduction(c,&self.pk,rng)
                .map_err(|_|"paper Groth16 prove"))?;
            Ok(Prepared{root:t.snapshot(),key_id:self.key_id,id,com,proof:MembershipProof{inner:Proof{inner}}})
        }
        pub(crate) fn consume(&self,root:Root,id:Fr,p:Prepared)->Result<(Fr,MembershipProof)>{
        crate::telemetry::measure("proof_consume",match root.domain{Domain::Pid=>"AKA-ZKP",_=>"HO-ZKP"},||{
            need(root==p.root&&p.key_id==self.key_id&&p.id==id,"stale/foreign paper proof preparation")?;
            Ok((p.com,p.proof))
        
        })
    }
        pub fn verify(&self,root:Root,com:Fr,proof:&MembershipProof)->bool{
        crate::telemetry::measure("verify",match root.domain{Domain::Pid=>"AKA-ZKP",_=>"HO-ZKP"},||{
            if root.depth!=self.depth||!matches!(root.domain,Domain::Pid|Domain::Uid){return false;}
            let p=&proof.inner.inner;
            if p.a.is_zero()||p.b.is_zero()||p.c.is_zero()||!p.a.is_on_curve()||!p.b.is_on_curve()||!p.c.is_on_curve()
                ||!p.a.is_in_correct_subgroup_assuming_on_curve()||!p.b.is_in_correct_subgroup_assuming_on_curve()
                ||!p.c.is_in_correct_subgroup_assuming_on_curve(){return false;}
            Groth16::<Bls12_381>::verify_proof(&self.pvk,p,&inputs(root,com)).unwrap_or(false)
        
        })
    }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        use rand::{SeedableRng,rngs::StdRng};
        #[test]
        fn complete_offline_membership_and_live_root_checks(){
            let mut rng=StdRng::seed_from_u64(112);
            let p=Params::setup(2,&mut rng).unwrap();
            for domain in [Domain::Pid,Domain::Uid]{
                let id=Fr::from(17u64);
                let mut t=MerkleTree::from_ids(domain,2,&[id,Fr::from(19u64)]).unwrap();
                let pre=p.prepare(&t,id,&mut rng).unwrap();
                let (c,proof)=p.consume(t.snapshot(),id,pre).unwrap();
                assert_eq!(proof.bytes().len(),192);
                assert!(p.verify(t.snapshot(),c,&proof));
                assert!(!p.verify(t.snapshot(),c+Fr::one(),&proof));
                assert!(p.prepare(&t,Fr::from(99u64),&mut rng).is_err());
                let pre=p.prepare(&t,id,&mut rng).unwrap();
                t.insert(Fr::from(23u64)).unwrap();
                assert!(!p.verify(t.snapshot(),c,&proof));
                assert!(p.consume(t.snapshot(),id,pre).is_err());
            }
            let id=Fr::from(27u64);
            let a=MerkleTree::from_ids(Domain::Pid,2,&[id]).unwrap();
            let b=MerkleTree::from_ids(Domain::Uid,2,&[id]).unwrap();
            let (c,proof)=p.consume(a.snapshot(),id,p.prepare(&a,id,&mut rng).unwrap()).unwrap();
            assert!(!p.verify(b.snapshot(),c,&proof));
        }
    }
}
