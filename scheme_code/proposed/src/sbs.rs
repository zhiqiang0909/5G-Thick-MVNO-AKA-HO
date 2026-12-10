//! SBS Definition 2 and Figures 3–4. User, signer and sanitizer keys separated.
use ark_ec::{AffineRepr,Group,CurveGroup,pairing::Pairing,hashing::{HashToCurve,curve_maps::wb::WBMap,map_to_curve_hasher::MapToCurveBasedHasher}};
use ark_ff::{Zero,field_hashers::DefaultFieldHasher};
use ark_serialize::CanonicalDeserialize;
use curve25519_dalek::ristretto::RistrettoPoint as P;
use rand::{RngCore,CryptoRng};
use sha2::Sha256;
use crate::{Fr,G1,G2,Bls12_381,Result,pke,trs,spseq::{self,SpsEqPublicKey,SpsEqSigningKey,SpsEqSignature},util::{frame,ser,fr_nonzero,need}};
const ISSUE:&[u8]=b"PGUS/SBS/TRS/fixed-pair/v2";
const INFO:&[u8]=b"PGUS/SBS/ADM/v2";
#[derive(Clone)] pub struct SignerPublic { pub spseq:SpsEqPublicKey,pub trs:P }
#[derive(Clone)] pub struct SanitizerPublic { pub pke:pke::PublicKey,pub trs:P }
pub struct SignerKeys { spseq:SpsEqSigningKey,trs:trs::KeyPair,pub public:SignerPublic }
pub struct SanitizerKeys { pke:pke::KeyPair,trs:trs::KeyPair,pub public:SanitizerPublic }
impl SignerPublic { pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/SBS/pk-sig/v2",&[&self.spseq.bytes(),&self.trs.compress().to_bytes()])} }
impl SanitizerPublic { pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/SBS/pk-san/v2",&[&self.pke,&self.trs.compress().to_bytes()])} }
impl SignerKeys {
    pub fn keygen<R:RngCore+CryptoRng>(l:usize,rng:&mut R)->Result<Self>{let(spseq,pk)=SpsEqSigningKey::keygen(l,rng)?;let trs=trs::KeyPair::keygen(rng);let public=SignerPublic{spseq:pk,trs:trs.pk};Ok(Self{spseq,trs,public})}
}
impl SanitizerKeys {
    pub fn keygen<R:RngCore+CryptoRng>(rng:&mut R)->Self{let pke=pke::KeyPair::keygen(rng);let trs=trs::KeyPair::keygen(rng);let public=SanitizerPublic{pke:pke.pk,trs:trs.pk};Self{pke,trs,public}}
}
pub fn keygen<R:RngCore+CryptoRng>(l:usize,rng:&mut R)->Result<(SignerKeys,SanitizerKeys)>{Ok((SignerKeys::keygen(l,rng)?,SanitizerKeys::keygen(rng)))}
#[derive(Clone)] pub struct ExtractedData { pub x:Vec<G1>,pub y:Vec<G1> }
pub struct UserState { dt:ExtractedData,h:Vec<G2>,ct:pke::Ciphertext }
#[derive(Clone)] pub struct InnerSignature { pub mu:SpsEqSignature,pub eta:SpsEqSignature,pub trs:trs::Signature }
#[derive(Clone)] pub struct SbsSignature { pub dt:ExtractedData,pub h:Vec<G2>,pub ct:pke::Ciphertext,pub inner:InnerSignature }
pub type Message=Vec<Vec<u8>>;
pub type Modification=Vec<(usize,Vec<u8>)>;
impl ExtractedData { pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/SBS/dt/v2",&[&ser(&self.x),&ser(&self.y)])} }
impl InnerSignature { pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/SBS/inner/v2",&[&self.mu.bytes(),&self.eta.bytes(),&self.trs.bytes()])} }
impl SbsSignature { pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/SBS/signature/v2",&[&self.dt.bytes(),&ser(&self.h),&self.ct.bytes(),&self.inner.bytes()])} }
fn ring(sig:&SignerPublic,san:&SanitizerPublic)->[P;2]{[sig.trs,san.trs]}
fn aad(sig:&SignerPublic,san:&SanitizerPublic)->Vec<u8>{frame(b"PGUS/SBS/public-pair/v2",&[&sig.bytes(),&san.bytes()])}
fn trs_message(sig:&SignerPublic,san:&SanitizerPublic,mu:&SpsEqSignature,eta:&SpsEqSignature)->Vec<u8>{frame(b"PGUS/SBS/piTRS/v2",&[&sig.bytes(),&san.bytes(),&mu.bytes(),&eta.bytes()])}
fn hblock(i:usize,san:&SanitizerPublic,m:&[u8])->G2{
    type H=MapToCurveBasedHasher<G2,DefaultFieldHasher<Sha256,128>,WBMap<ark_bls12_381::g2::Config>>;
    let h=H::new(b"PGUS-V2-SBS-BLS12381G2_XMD:SHA-256_SSWU_RO_").expect("valid DST");
    h.hash(&frame(b"PGUS/SBS/block/v2",&[&(i as u64+1).to_le_bytes(),&san.bytes(),m])).expect("hash-to-curve").into_group()
}
fn dt_ok(pk:&SignerPublic,dt:&ExtractedData)->bool{spseq::valid_vector(&dt.x,pk.spseq.y.len())&&spseq::valid_vector(&dt.y,pk.spseq.y.len())}
fn valid_message(pk:&SignerPublic,m:&Message)->bool{m.len()==pk.spseq.y.len()&&m.iter().all(|b|b.len()<=1024*1024)}
pub fn extract<R:RngCore+CryptoRng>(pk:&SignerPublic,san:&SanitizerPublic,m:&Message,adm:&[bool],rng:&mut R)->Result<(ExtractedData,UserState)>{
    need(valid_message(pk,m)&&m.len()==adm.len()&&m.len()>=2,"SBS: bad message/ADM length")?;
    let mut dt=ExtractedData{x:Vec::new(),y:Vec::new()};let mut h=Vec::new();let mut zeta=Vec::new();
    for (i,block) in m.iter().enumerate(){let x=G1::generator()*fr_nonzero(rng);let y=fr_nonzero(rng);dt.x.push(x);dt.y.push(x*y);h.push(hblock(i,san,block)*y);zeta.push(if adm[i]{y}else{Fr::zero()});}
    let ct=pke::encrypt(&san.pke,INFO,&aad(pk,san),&ser(&zeta),rng)?;
    Ok((dt.clone(),UserState{dt,h,ct}))
}
pub fn sign_inner<R:RngCore+CryptoRng>(sig:&SignerKeys,san:&SanitizerPublic,dt:&ExtractedData,rng:&mut R)->Result<InnerSignature>{
    need(dt_ok(&sig.public,dt),"SBS: invalid blinded input")?;
    let mu=sig.spseq.sign(&dt.x,rng)?;let eta=sig.spseq.sign(&dt.y,rng)?;
    let trs=trs::sign(&sig.trs,ISSUE,&ring(&sig.public,san),&trs_message(&sig.public,san,&mu,&eta),rng)?;
    Ok(InnerSignature{mu,eta,trs})
}
// The user requires no signer secret key or RNG in Derive.
pub fn derive(st:UserState,inner:InnerSignature)->SbsSignature{SbsSignature{dt:st.dt,h:st.h,ct:st.ct,inner}}
fn verify_trs(pk:&SignerPublic,san:&SanitizerPublic,s:&SbsSignature)->bool{
    trs::verify(ISSUE,&ring(pk,san),&trs_message(pk,san,&s.inner.mu,&s.inner.eta),&s.inner.trs)
}
pub fn verify(pk:&SignerPublic,san:&SanitizerPublic,m:&Message,s:&SbsSignature)->bool{
    if !valid_message(pk,m)||!dt_ok(pk,&s.dt)||s.h.len()!=m.len()||s.ct.enc.len()!=32||s.ct.body.len()!=8+32*m.len()+16{return false;}
    if !pk.spseq.verify(&s.dt.x,&s.inner.mu)||!pk.spseq.verify(&s.dt.y,&s.inner.eta)||!verify_trs(pk,san,s){return false;}
    for (i,block) in m.iter().enumerate(){let a=s.h[i].into_affine();if s.h[i].is_zero()||!a.is_on_curve()||!a.is_in_correct_subgroup_assuming_on_curve(){return false;}
        if Bls12_381::pairing(s.dt.x[i],s.h[i])!=Bls12_381::pairing(s.dt.y[i],hblock(i,san,block)){return false;}}
    true
}
pub fn sanit<R:RngCore+CryptoRng>(pk:&SignerPublic,san:&SanitizerKeys,m:&Message,modification:&Modification,sig:&SbsSignature,rng:&mut R)->Result<(Message,SbsSignature)>{
    need(verify(pk,&san.public,m,sig),"SBS: input signature failed verification")?;
    let raw=san.pke.decrypt(INFO,&aad(pk,&san.public),&sig.ct)?;
    // Check expected length and vector count BEFORE deserialization (bounded allocation).
    need(raw.len()==8+32*m.len()&&raw[..8]==(m.len() as u64).to_le_bytes(),"SBS: malformed ADM vector")?;
    let mut cursor=raw.as_slice();let zeta=Vec::<Fr>::deserialize_compressed(&mut cursor).map_err(|_|"SBS: invalid field scalar")?;
    need(cursor.is_empty()&&zeta.len()==m.len(),"SBS: malformed ADM vector")?;
    for (i,z) in zeta.iter().enumerate(){if !z.is_zero(){need(sig.dt.x[i]* *z==sig.dt.y[i],"SBS: inconsistent ADM scalar")?;}}
    let mut next=m.clone();let mut used=vec![false;m.len()];
    for (i,new) in modification {need(*i<m.len(),"SBS: modification index")?;need(!used[*i]&&!zeta[*i].is_zero()&&new.len()<=1024*1024,"SBS: forbidden/duplicate modification")?;used[*i]=true;next[*i]=new.clone();}
    let r=fr_nonzero(rng);let s=fr_nonzero(rng);let dt=ExtractedData{x:sig.dt.x.iter().map(|x|*x*r).collect(),y:sig.dt.y.iter().map(|y|*y*(r*s)).collect()};
    let znew:Vec<_>=zeta.iter().map(|z|*z*s).collect();
    let h=(0..m.len()).map(|i|if znew[i].is_zero(){sig.h[i]*s}else{hblock(i,&san.public,&next[i])*znew[i]}).collect();
    let ct=pke::encrypt(&san.public.pke,INFO,&aad(pk,&san.public),&ser(&znew),rng)?;
    let mu=sig.inner.mu.chg_rep(r,rng)?;let eta=sig.inner.eta.chg_rep(r*s,rng)?;
    let trs=trs::sign(&san.trs,ISSUE,&ring(pk,&san.public),&trs_message(pk,&san.public,&mu,&eta),rng)?;
    Ok((next,SbsSignature{dt,h,ct,inner:InnerSignature{mu,eta,trs}}))
}
// Figure 4 uses two signatures (no plaintext); verify TRS components first.
// For billing, callers also verify complete records with their plaintexts.
pub fn trace(pk:&SignerPublic,san:&SanitizerPublic,a:&SbsSignature,b:&SbsSignature)->trs::TraceResult{
    use trs::TraceResult::*;
    match trs::trace(ISSUE,&ring(pk,san),&trs_message(pk,san,&a.inner.mu,&a.inner.eta),&a.inner.trs,&trs_message(pk,san,&b.inner.mu,&b.inner.eta),&b.inner.trs){Linked=>Invalid,t=>t}
}
