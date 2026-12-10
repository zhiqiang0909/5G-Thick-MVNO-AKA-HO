//! SPSEQ on BLS12-381, retaining the original project's mathematical form.
use ark_ec::{Group, CurveGroup, pairing::Pairing};
use ark_ff::{Field, Zero};
use rand::{RngCore, CryptoRng};
use crate::{Bls12_381, Fr, G1, G2, Result, util::{fr_nonzero, need, ser, frame}};
#[derive(Clone)] pub struct SpsEqSigningKey { x: Vec<Fr> }
#[derive(Clone)] pub struct SpsEqPublicKey { pub y: Vec<G2> }
#[derive(Clone)] pub struct SpsEqSignature { pub z: G1, pub y: G1, pub yhat: G2 }
fn valid1(p: &G1) -> bool { let a = p.into_affine(); !p.is_zero() && a.is_on_curve() && a.is_in_correct_subgroup_assuming_on_curve() }
fn valid2(p: &G2) -> bool { let a = p.into_affine(); !p.is_zero() && a.is_on_curve() && a.is_in_correct_subgroup_assuming_on_curve() }
pub fn valid_vector(v: &[G1], n: usize) -> bool { (2..=1024).contains(&n) && v.len() == n && v.iter().all(valid1) }
impl SpsEqSigningKey {
    pub fn keygen<R: RngCore+CryptoRng>(n: usize, rng: &mut R) -> Result<(Self,SpsEqPublicKey)> {
        need((2..=1024).contains(&n), "SPSEQ: length")?;
        let x: Vec<_> = (0..n).map(|_| fr_nonzero(rng)).collect();
        let y = x.iter().map(|s| G2::generator() * *s).collect();
        Ok((Self{x},SpsEqPublicKey{y}))
    }
    pub fn sign<R: RngCore+CryptoRng>(&self, m: &[G1], rng: &mut R) -> Result<SpsEqSignature> {
        need(valid_vector(m,self.x.len()), "SPSEQ: invalid vector")?;
        let acc = m.iter().zip(&self.x).fold(G1::zero(), |a,(p,x)| a + *p * *x);
        let y = fr_nonzero(rng); let inv = y.inverse().unwrap();
        // z may be identity for a legitimate vector whose weighted sum is zero.
        // Reject it explicitly (negligible honest failure); do not accept degenerate signatures.
        need(!acc.is_zero(), "SPSEQ: degenerate weighted sum")?;
        Ok(SpsEqSignature{z:acc*y, y:G1::generator()*inv, yhat:G2::generator()*inv})
    }
}
impl SpsEqSignature {
    pub fn bytes(&self) -> Vec<u8> { frame(b"PGUS/SPSEQ/signature/v2", &[&ser(&self.z),&ser(&self.y),&ser(&self.yhat)]) }
    pub fn chg_rep<R: RngCore+CryptoRng>(&self, rho: Fr, rng: &mut R) -> Result<Self> {
        need(!rho.is_zero(),"SPSEQ: zero scaling")?;
        let psi=fr_nonzero(rng); let inv=psi.inverse().unwrap();
        Ok(Self{z:self.z*(rho*psi), y:self.y*inv, yhat:self.yhat*inv})
    }
}
impl SpsEqPublicKey {
    pub fn bytes(&self) -> Vec<u8> { ser(&self.y) }
    pub fn verify(&self,m:&[G1],s:&SpsEqSignature)->bool {
        if !valid_vector(m,self.y.len()) || !self.y.iter().all(valid2) || !valid1(&s.z) || !valid1(&s.y) || !valid2(&s.yhat) { return false; }
        Bls12_381::multi_pairing(m.iter().map(|p|p.into_affine()),self.y.iter().map(|p|p.into_affine())) == Bls12_381::pairing(s.z,s.yhat)
        && Bls12_381::pairing(s.y,G2::generator()) == Bls12_381::pairing(G1::generator(),s.yhat)
    }
}
