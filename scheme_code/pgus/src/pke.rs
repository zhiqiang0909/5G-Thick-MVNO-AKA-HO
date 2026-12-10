//! RFC 9180 HPKE (Base mode): X25519 + HKDF-SHA256 + ChaCha20Poly1305.
//! Full byte strings are recovered, including arbitrary field scalars.
use hpke::{aead::ChaCha20Poly1305,kdf::HkdfSha256,kem::X25519HkdfSha256, Kem as KemTrait,Serializable,Deserializable,OpModeS,OpModeR};
use rand::{RngCore,CryptoRng};
use crate::{Result,util::frame};
type K = X25519HkdfSha256;
pub type PublicKey=[u8;32];
pub struct KeyPair { sk:<K as KemTrait>::PrivateKey, pub pk:PublicKey }
#[derive(Clone)] pub struct Ciphertext { pub enc:Vec<u8>, pub body:Vec<u8> }
impl Ciphertext { pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/HPKE/ct/v2",&[&self.enc,&self.body])} }
impl KeyPair {
    pub fn keygen<R:RngCore+CryptoRng>(rng:&mut R)->Self {
        let(sk,pk)=K::gen_keypair(rng); let mut p=[0u8;32]; p.copy_from_slice(&pk.to_bytes()); Self{sk,pk:p}
    }
    pub fn decrypt(&self,info:&[u8],aad:&[u8],ct:&Ciphertext)->Result<Vec<u8>> {
        let enc=<K as KemTrait>::EncappedKey::from_bytes(&ct.enc).map_err(|_|"HPKE: malformed enc")?;
        let mut ctx=hpke::setup_receiver::<ChaCha20Poly1305,HkdfSha256,K>(&OpModeR::Base,&self.sk,&enc,info).map_err(|_|"HPKE: receiver setup")?;
        ctx.open(&ct.body,aad).map_err(|_|"HPKE: authentication failed")
    }
}
pub fn encrypt<R:RngCore+CryptoRng>(pk:&PublicKey,info:&[u8],aad:&[u8],plain:&[u8],rng:&mut R)->Result<Ciphertext>{
    let pk=<K as KemTrait>::PublicKey::from_bytes(pk).map_err(|_|"HPKE: malformed pk")?;
    let(enc,mut ctx)=hpke::setup_sender::<ChaCha20Poly1305,HkdfSha256,K,R>(&OpModeS::Base,&pk,info,rng).map_err(|_|"HPKE: sender setup")?;
    let body=ctx.seal(plain,aad).map_err(|_|"HPKE: encryption failed")?;
    Ok(Ciphertext{enc:enc.to_bytes().to_vec(),body})
}
