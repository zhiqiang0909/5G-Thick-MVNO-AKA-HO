//! Pedersen commitment + Fiat–Shamir OR proof of knowledge (CDS 1994).
//! Concrete registry adaptation: P_i=B*id_i, H_id=SHA256(encode(P_i)).
//! Trusted registry publishes P_i plus its digest; no raw identifier is sent.
//! Proves existence of i,id,r: P_i=B*id, C=P_i+H*r. Not a SHA256-preimage SNARK.
use curve25519_dalek::{ristretto::RistrettoPoint as P,scalar::Scalar as S,traits::Identity};
use rand::{RngCore,CryptoRng};
use proposed_scheme::{Result,util::{B,point,hash,frame,challenge,nonzero,need,points,scalars}};
#[derive(Clone)] pub struct Params { pub h:P, pub domain:Vec<u8> }
#[derive(Clone)] pub struct Entry { pub p:P, pub digest:[u8;32] }
#[derive(Clone)] pub struct Proof { pub c:Vec<S>,pub z_id:Vec<S>,pub z_r:Vec<S> }
impl Params {
    pub fn new(domain:&[u8])->Self{let h=point(b"PGUS/ZK/Pedersen-H/v2",&[domain]);assert!(h!=P::identity()&&h!=B);Self{h,domain:domain.to_vec()}}
}
impl Entry {
    pub fn from_secret(id:S)->Self{let p=B*id;Self{p,digest:hash(b"PGUS/ZK/ID/v2",&[&p.compress().to_bytes()])}}
}
impl Proof {pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/ZK/proof/v2",&[&scalars(&self.c),&scalars(&self.z_id),&scalars(&self.z_r)])}}
fn valid(p:&Params,list:&[Entry])->bool{
    let mut seen=std::collections::HashSet::new();
    p.h==Params::new(&p.domain).h && (2..=4096).contains(&list.len()) && list.iter().all(|e|e.p!=P::identity() && e.digest==hash(b"PGUS/ZK/ID/v2",&[&e.p.compress().to_bytes()]) && seen.insert(e.p.compress().to_bytes()))
}
fn fs(p:&Params,list:&[Entry],com:P,ctx:&[u8],aa:&[P],bb:&[P])->S{
    let ps:Vec<_>=list.iter().map(|e|e.p).collect();let hashes:Vec<u8>=list.iter().flat_map(|e|e.digest).collect();
    challenge(b"PGUS/ZK/member/v2",&[&p.domain,&p.h.compress().to_bytes(),&points(&ps),&hashes,&com.compress().to_bytes(),ctx,&points(aa),&points(bb)])
}
pub fn commit(p:&Params,id:S,r:S)->P{B*id+p.h*r}
pub fn prove<R:RngCore+CryptoRng>(p:&Params,list:&[Entry],id:S,ctx:&[u8],rng:&mut R)->Result<(P,Proof)>{
    need(valid(p,list),"ZK: invalid list or params")?;
    let i=list.iter().position(|e|e.p==B*id).ok_or("ZK: witness is not registered")?;
    let r=nonzero(rng);let com=commit(p,id,r);let n=list.len();let wi=nonzero(rng);let wr=nonzero(rng);
    let mut proof=Proof{c:vec![S::ZERO;n],z_id:vec![S::ZERO;n],z_r:vec![S::ZERO;n]};let mut aa=Vec::new();let mut bb=Vec::new();
    for j in 0..n{
        if j==i{aa.push(B*wi);bb.push(p.h*wr);}
        else{let c=S::random(rng);let zi=S::random(rng);let zr=S::random(rng);proof.c[j]=c;proof.z_id[j]=zi;proof.z_r[j]=zr;
             aa.push(B*zi+list[j].p*c);bb.push(p.h*zr+(com-list[j].p)*c);}
    }
    proof.c[i]=fs(p,list,com,ctx,&aa,&bb)-proof.c.iter().copied().sum::<S>();
    proof.z_id[i]=wi-proof.c[i]*id;proof.z_r[i]=wr-proof.c[i]*r;
    Ok((com,proof))
}
pub fn verify(p:&Params,list:&[Entry],com:P,ctx:&[u8],s:&Proof)->bool{
    let n=list.len();if !valid(p,list)||s.c.len()!=n||s.z_id.len()!=n||s.z_r.len()!=n{return false;}
    let aa:Vec<_>=(0..n).map(|i|B*s.z_id[i]+list[i].p*s.c[i]).collect();
    let bb:Vec<_>=(0..n).map(|i|p.h*s.z_r[i]+(com-list[i].p)*s.c[i]).collect();
    fs(p,list,com,ctx,&aa,&bb)==s.c.iter().copied().sum::<S>()
}
