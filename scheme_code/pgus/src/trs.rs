//! Fujisaki–Suzuki PKC 2007 §4, additive notation, Ristretto255.
//! No tracing registry, no disclosed key image, public tracing under fixed tag.
use curve25519_dalek::{ristretto::RistrettoPoint as P, scalar::Scalar as S, traits::Identity};
use rand::{RngCore,CryptoRng};
use crate::{Result, util::{B,frame,point,challenge,nonzero,need,points,scalars}};
#[derive(Clone)] pub struct KeyPair { sk:S, pub pk:P }
#[derive(Clone)] pub struct Signature { pub a1:P, pub c:Vec<S>, pub z:Vec<S> }
#[derive(Clone,Debug,PartialEq,Eq)] pub enum TraceResult { Independent, Linked, Signer(P), Invalid }
impl KeyPair { pub fn keygen<R:RngCore+CryptoRng>(rng:&mut R)->Self { let sk=nonzero(rng); Self{sk,pk:B*sk} } }
impl Signature { pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/TRS/signature/v2",&[&self.a1.compress().to_bytes(),&scalars(&self.c),&scalars(&self.z)])} }
fn ring_ok(r:&[P])->bool { (2..=1024).contains(&r.len()) && r.iter().enumerate().all(|(i,p)| *p!=P::identity() && !r[..i].contains(p)) }
fn tag(issue:&[u8],ring:&[P])->Vec<u8> { frame(b"PGUS/TRS/tag/v2",&[issue,&points(ring)]) }
fn bases(t:&[u8],m:&[u8])->(P,P) { (point(b"PGUS/TRS/H/v2",&[t]),point(b"PGUS/TRS/Hprime/v2",&[t,m])) }
fn at(a0:P,a1:P,j:usize)->P { a0+a1*S::from((j+1) as u64) }
fn fs(t:&[u8],m:&[u8],a0:P,a1:P,aa:&[P],bb:&[P])->S {
    challenge(b"PGUS/TRS/challenge/v2",&[t,m,&a0.compress().to_bytes(),&a1.compress().to_bytes(),&points(aa),&points(bb)])
}
pub fn sign<R:RngCore+CryptoRng>(key:&KeyPair,issue:&[u8],ring:&[P],m:&[u8],rng:&mut R)->Result<Signature>{
    need(ring_ok(ring),"TRS: invalid ring")?;
    let i=ring.iter().position(|p| *p==key.pk).ok_or("TRS: signer absent")?;
    let t=tag(issue,ring); let (h,a0)=bases(&t,m);
    need(h!=P::identity() && a0!=P::identity(),"TRS: degenerate hash")?;
    let a1=(h*key.sk-a0)*S::from((i+1) as u64).invert();
    let mut c=vec![S::ZERO;ring.len()]; let mut z=c.clone();
    let w=nonzero(rng); let mut aa=Vec::new(); let mut bb=Vec::new();
    for j in 0..ring.len(){
        if j==i { aa.push(B*w); bb.push(h*w); }
        else { c[j]=S::random(rng); z[j]=S::random(rng); aa.push(B*z[j]+ring[j]*c[j]); bb.push(h*z[j]+at(a0,a1,j)*c[j]); }
    }
    c[i]=fs(&t,m,a0,a1,&aa,&bb)-c.iter().copied().sum::<S>(); z[i]=w-c[i]*key.sk;
    Ok(Signature{a1,c,z})
}
pub fn verify(issue:&[u8],ring:&[P],m:&[u8],s:&Signature)->bool {
    if !ring_ok(ring)||s.c.len()!=ring.len()||s.z.len()!=ring.len(){return false;}
    let t=tag(issue,ring); let(h,a0)=bases(&t,m);
    if h==P::identity()||a0==P::identity(){return false;}
    let aa:Vec<_>=(0..ring.len()).map(|j| B*s.z[j]+ring[j]*s.c[j]).collect();
    let bb:Vec<_>=(0..ring.len()).map(|j| h*s.z[j]+at(a0,s.a1,j)*s.c[j]).collect();
    fs(&t,m,a0,s.a1,&aa,&bb)==s.c.iter().copied().sum::<S>()
}
pub fn trace(issue:&[u8],ring:&[P],m:&[u8],s:&Signature,m2:&[u8],s2:&Signature)->TraceResult {
    if !verify(issue,ring,m,s)||!verify(issue,ring,m2,s2){return TraceResult::Invalid;}
    let t=tag(issue,ring); let(_,a0)=bases(&t,m); let(_,b0)=bases(&t,m2);
    let hits:Vec<_>=(0..ring.len()).filter(|&j|at(a0,s.a1,j)==at(b0,s2.a1,j)).collect();
    if hits.len()==1 { TraceResult::Signer(ring[hits[0]]) } else if hits.len()==ring.len(){TraceResult::Linked} else {TraceResult::Independent}
}
