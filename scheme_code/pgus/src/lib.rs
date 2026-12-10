//! PGUS research reconstruction. See docs/IMPLEMENTATION.md for security scope.
pub mod util;
pub mod spseq;
pub mod trs;
pub mod pke;
pub mod sig;
pub mod zk;
pub mod zk_or_baseline; // benchmark-only v0.2 comparator
pub mod sbs;
pub mod entities;
pub use ark_bls12_381::{Bls12_381, Fr, G1Projective as G1, G2Projective as G2};
pub type Result<T> = std::result::Result<T, &'static str>;

pub(crate) mod telemetry;
