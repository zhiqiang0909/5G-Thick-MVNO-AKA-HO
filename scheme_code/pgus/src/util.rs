//! Canonical length-delimited transcript encoding and domain-separated hashes.
use ark_ff::{UniformRand, Zero};
use ark_serialize::CanonicalSerialize;
use curve25519_dalek::{ristretto::RistrettoPoint, scalar::Scalar};
use rand::{RngCore, CryptoRng};
use sha2::{Digest, Sha256, Sha512};
use crate::Fr;

pub use curve25519_dalek::constants::RISTRETTO_BASEPOINT_POINT as B;
pub fn frame(domain: &[u8], fields: &[&[u8]]) -> Vec<u8> {
    let mut b = Vec::new();
    for f in std::iter::once(domain).chain(fields.iter().copied()) {
        b.extend_from_slice(&(f.len() as u64).to_le_bytes()); b.extend_from_slice(f);
    }
    b
}
pub fn hash(domain: &[u8], fields: &[&[u8]]) -> [u8; 32] { Sha256::digest(frame(domain, fields)).into() }
pub fn wide(domain: &[u8], fields: &[&[u8]]) -> [u8; 64] { Sha512::digest(frame(domain, fields)).into() }
pub fn challenge(domain: &[u8], fields: &[&[u8]]) -> Scalar { Scalar::from_bytes_mod_order_wide(&wide(domain, fields)) }
pub fn point(domain: &[u8], fields: &[&[u8]]) -> RistrettoPoint { RistrettoPoint::from_uniform_bytes(&wide(domain, fields)) }
pub fn nonzero<R: RngCore + CryptoRng>(rng: &mut R) -> Scalar { loop { let s = Scalar::random(rng); if s != Scalar::ZERO { return s; } } }
pub fn fr_nonzero<R: RngCore + CryptoRng>(rng: &mut R) -> Fr { loop { let s = Fr::rand(rng); if !s.is_zero() { return s; } } }
pub fn ser<T: CanonicalSerialize>(v: &T) -> Vec<u8> { let mut b = Vec::new(); v.serialize_compressed(&mut b).expect("Vec writer"); b }
pub fn points(ps: &[RistrettoPoint]) -> Vec<u8> { ps.iter().flat_map(|p| p.compress().to_bytes()).collect() }
pub fn scalars(ss: &[Scalar]) -> Vec<u8> { ss.iter().flat_map(|s| s.to_bytes()).collect() }
pub fn fresh<R: RngCore + CryptoRng>(rng: &mut R) -> [u8; 32] { let mut v = [0;32]; rng.fill_bytes(&mut v); v }
pub fn need(ok: bool, msg: &'static str) -> crate::Result<()> { if ok { Ok(()) } else { Err(msg) } }
