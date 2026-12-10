//! Our proposed scheme, single-host research implementation; see docs.
pub mod util;
pub mod spseq;
pub mod trs;
pub mod pke;
pub mod sig;
pub mod sbs;
pub mod merkle;
pub mod sok;
pub mod entities;
pub use ark_bls12_381::{Bls12_381, Fr, G1Projective as G1, G2Projective as G2};
pub type Result<T> = std::result::Result<T, &'static str>;

pub(crate) mod telemetry;
