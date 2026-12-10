//! Vectors generated independently by libsodium Ristretto and Python HPKE.
//! Running this target compares the real Rust verifier with that independent oracle.
use std::collections::HashMap;
use curve25519_dalek::{ristretto::{CompressedRistretto,RistrettoPoint as P},scalar::Scalar as S};
use proposed_scheme::{trs,sig};
#[path="support/or_vector_helper.rs"]
mod zk;
fn hex(s:&str)->Vec<u8>{assert_eq!(s.len()%2,0);(0..s.len()).step_by(2).map(|i|u8::from_str_radix(&s[i..i+2],16).unwrap()).collect()}
fn vectors()->HashMap<&'static str,Vec<u8>>{include_str!("reference_vectors.txt").lines().map(|l|{let(k,v)=l.split_once('=').unwrap();(k,hex(v))}).collect()}
fn p(b:&[u8])->P{CompressedRistretto(b.try_into().unwrap()).decompress().unwrap()}
fn s(b:&[u8])->S{Option::<S>::from(S::from_canonical_bytes(b.try_into().unwrap())).unwrap()}
fn ps(b:&[u8])->Vec<P>{b.chunks_exact(32).map(p).collect()}
fn ss(b:&[u8])->Vec<S>{b.chunks_exact(32).map(s).collect()}
#[test]fn ristretto_python_trs_vector(){let v=vectors();let ring=ps(&v["trs_ring"]);let a=trs::Signature{a1:p(&v["trs_a1"]),c:ss(&v["trs_c"]),z:ss(&v["trs_z"])};let b=trs::Signature{a1:p(&v["trs_a12"]),c:ss(&v["trs_c2"]),z:ss(&v["trs_z2"])};assert!(trs::verify(&v["trs_issue"],&ring,&v["trs_m"],&a));assert_eq!(trs::trace(&v["trs_issue"],&ring,&v["trs_m"],&a,&v["trs_m2"],&b),trs::TraceResult::Signer(ring[1]));}
#[test]fn ristretto_python_or_baseline_vector(){let v=vectors();let params=zk::Params::new(&v["zk_domain"]);let list:Vec<_>=ps(&v["zk_list"]).into_iter().zip(v["zk_digests"].chunks_exact(32)).map(|(p,d)|zk::Entry{p,digest:d.try_into().unwrap()}).collect();let proof=zk::Proof{c:ss(&v["zk_c"]),z_id:ss(&v["zk_zi"]),z_r:ss(&v["zk_zr"])};assert!(zk::verify(&params,&list,p(&v["zk_com"]),&v["zk_ctx"],&proof));assert!(!zk::verify(&params,&list,p(&v["zk_com"]),b"wrong-context",&proof));}
#[test]fn ristretto_python_schnorr_vector(){let v=vectors();let sig=sig::Signature{e:s(&v["sig_e"]),z:s(&v["sig_z"])};assert!(sig::verify(&p(&v["sig_pk"]),&v["sig_msg"],&sig));}
#[test]fn python_hpke_vector(){use hpke::{aead::ChaCha20Poly1305,kdf::HkdfSha256,kem::X25519HkdfSha256 as K,Kem as KemTrait,Deserializable,OpModeR};let v=vectors();let sk=<K as KemTrait>::PrivateKey::from_bytes(&v["hpke_sk"]).unwrap();let enc=<K as KemTrait>::EncappedKey::from_bytes(&v["hpke_enc"]).unwrap();let mut ctx=hpke::setup_receiver::<ChaCha20Poly1305,HkdfSha256,K>(&OpModeR::Base,&sk,&enc,&v["hpke_info"]).unwrap();assert_eq!(ctx.open(&v["hpke_body"],&v["hpke_aad"]).unwrap(),v["hpke_plain"]);}
