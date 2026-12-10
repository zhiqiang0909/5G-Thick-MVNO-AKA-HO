//! Domain-separated Schnorr signatures on Ristretto255. Public key bound to hash.
use curve25519_dalek::{ristretto::RistrettoPoint as P,scalar::Scalar as S,traits::Identity};
use rand::{RngCore,CryptoRng};
use crate::util::{B,challenge,nonzero};
use zeroize::Zeroize;
/// Local, one-use nonce; neither Clone nor serialization is implemented.
pub(crate) struct PreparedSignature { owner:[u8;32], k:S, r:P }
impl Drop for PreparedSignature { fn drop(&mut self){self.k.zeroize();} }
#[derive(Clone)] pub struct KeyPair { sk:S,pub pk:P }
#[derive(Clone)] pub struct Signature {pub e:S,pub z:S}
fn chal(pk:&P,r:&P,m:&[u8])->S {challenge(b"PGUS/Schnorr/v2",&[&pk.compress().to_bytes(),&r.compress().to_bytes(),m])}
impl KeyPair {
    pub fn keygen<R:RngCore+CryptoRng>(rng:&mut R)->Self{let sk=nonzero(rng);Self{sk,pk:B*sk}}
    pub(crate) fn prepare_sign<R:RngCore+CryptoRng>(&self,rng:&mut R)->PreparedSignature {
        let k=nonzero(rng);PreparedSignature{owner:self.pk.compress().to_bytes(),k,r:B*k}
    }
    pub(crate) fn finish_sign(&self,m:&[u8],p:PreparedSignature)->crate::Result<Signature>{
        crate::util::need(p.owner==self.pk.compress().to_bytes(),"foreign offline signature")?;
        let e=chal(&self.pk,&p.r,m);Ok(Signature{e,z:p.k-e*self.sk})
    }
    pub fn sign<R:RngCore+CryptoRng>(&self,m:&[u8],rng:&mut R)->Signature{let k=nonzero(rng);let e=chal(&self.pk,&(B*k),m);Signature{e,z:k-e*self.sk}}
}
impl Signature {
    pub fn bytes(&self)->[u8;64]{let mut b=[0;64];b[..32].copy_from_slice(&self.e.to_bytes());b[32..].copy_from_slice(&self.z.to_bytes());b}
    pub fn parse(b:&[u8])->Option<Self>{if b.len()!=64{return None;}Some(Self{e:Option::<S>::from(S::from_canonical_bytes(b[..32].try_into().ok()?))?,z:Option::<S>::from(S::from_canonical_bytes(b[32..].try_into().ok()?))?})}
}
pub fn verify(pk:&P,m:&[u8],s:&Signature)->bool{if *pk==P::identity(){return false;}let r=B*s.z+*pk*s.e; r!=P::identity() && chal(pk,&r,m)==s.e}

#[cfg(test)]
mod offline_signature_tests {
    use super::*;
    use rand::{SeedableRng,rngs::StdRng};
    #[test]
    fn split_matches_standard_and_rejects_wrong_owner_and_message(){
        let mut rng=StdRng::seed_from_u64(6429);
        let a=KeyPair::keygen(&mut rng);let b=KeyPair::keygen(&mut rng);
        let mut r1=StdRng::seed_from_u64(30);let mut r2=StdRng::seed_from_u64(30);
        for m in [b"live message one".as_slice(),b"live message two".as_slice()]{
            let p=a.prepare_sign(&mut r1);
            let expected=a.sign(m,&mut r2);
            let got=a.finish_sign(m,p).unwrap();
            assert_eq!(got.bytes(),expected.bytes());
            assert!(verify(&a.pk,m,&got));
            assert!(!verify(&a.pk,b"changed", &got));
        }
        assert!(b.finish_sign(b"live",a.prepare_sign(&mut rng)).is_err());
    }
}
