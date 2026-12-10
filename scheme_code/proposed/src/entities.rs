//! Our proposed scheme, Section IV (SR1–2, IA1–4, HO1–3).
//! All message fields are explicit. Public directory is a trusted local snapshot.
//! No UE/gNB enrollment public key or slot identifier is sent to the online CN
//! in M2IA/M3IA. Radio handles are local, not part of the CN transcript.
use std::collections::{HashMap,HashSet};
use ark_ff::Zero;
use ark_serialize::CanonicalDeserialize;
use rand::{RngCore,CryptoRng};
use chacha20poly1305::{ChaCha20Poly1305,KeyInit,Nonce,aead::{Aead,Payload}};
use hkdf::Hkdf;
use sha2::Sha256;
use zeroize::{Zeroize,Zeroizing};
use curve25519_dalek::ristretto::RistrettoPoint;
use crate::{Fr,Result,sbs,sig,trs::TraceResult,merkle::{self,Tree},sok::{self,Circuit,Kind,Point,Proof,Scalar,Statement},util::{frame,hash,ser,need,fr_nonzero,fresh}};
pub const FRESHNESS:u64=30;
pub const CREDENTIAL_LIFETIME:u64=600;
pub const BLOCKS:usize=3;
pub type RadioContext=u64;
pub type Digest=[u8;32];
fn time_ok(t:u64,now:u64)->bool{t.abs_diff(now)<=FRESHNESS}
fn read_fr(b:&[u8])->Result<Fr>{let mut r=b;let f=Fr::deserialize_compressed(&mut r).map_err(|_|"invalid scalar")?;need(r.is_empty(),"scalar trailing bytes")?;Ok(f)}
fn scalar_from_bytes(b:&[u8])->Result<Scalar>{let mut r=b;let f=Scalar::deserialize_compressed(&mut r).map_err(|_|"invalid secret scalar")?;need(r.is_empty()&&!f.is_zero(),"invalid secret scalar")?;Ok(f)}
fn cert(q:&Point,id:&[u8],tau:u64)->sbs::Message{vec![ser(q),id.to_vec(),tau.to_le_bytes().to_vec()]}
fn cert_bytes(m:&sbs::Message)->Vec<u8>{let parts:Vec<&[u8]>=m.iter().map(Vec::as_slice).collect();frame(b"proposed/cert/v1",&parts)}
#[derive(Clone)]pub struct Certificate{pub pk_san:sbs::SanitizerPublic,pub message:sbs::Message,pub signature:sbs::SbsSignature}
impl Certificate{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/cert-sbs/v1",&[&self.pk_san.bytes(),&cert_bytes(&self.message),&self.signature.bytes()])}}
#[derive(Clone)]pub struct M1Sr{pub pk_san:sbs::SanitizerPublic,pub dt:sbs::ExtractedData,pub com:Fr,pub proof:Proof}
impl M1Sr{pub fn context(&self)->Vec<u8>{reg_context(&self.pk_san,&self.dt)}pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M1SR",&[&self.pk_san.bytes(),&self.dt.bytes(),&ser(&self.com),&self.proof.bytes()])}}
fn reg_context(pk:&sbs::SanitizerPublic,dt:&sbs::ExtractedData)->Vec<u8>{frame(b"proposed/SR/sok",&[&pk.bytes(),&dt.bytes()])}
pub struct PendingReg{slot:usize,st:sbs::UserState,message:sbs::Message}
#[derive(Clone)]pub struct M1Ia{pub cert:Certificate,pub bg:Fr,pub rg:Fr}
impl M1Ia{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M1IA",&[&self.cert.bytes(),&ser(&self.bg),&ser(&self.rg)])}}
#[derive(Clone)]pub struct M2Ia{pub x:Point,pub c0:Fr,pub bg:Fr,pub tau2:u64,pub pi_i:Proof}
fn initial_context(bg:Fr,tau:u64)->Vec<u8>{frame(b"proposed/IA/I",&[&ser(&bg),&tau.to_le_bytes()])}
impl M2Ia{
    pub fn context(&self)->Vec<u8>{initial_context(self.bg,self.tau2)}
    pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M2IA",&[&ser(&self.x),&ser(&self.c0),&ser(&self.bg),&self.tau2.to_le_bytes(),&self.pi_i.bytes()])}
    pub fn t(&self)->Digest{hash(b"proposed/t",&[&self.bytes()])}
    fn statement(&self,d:&Directory)->Statement{Statement::Initial{root:d.list_u.root(),x:self.x,c0:self.c0}}
}
#[derive(Clone)]pub struct M3Ia{pub request:M2Ia,pub tau3:u64,pub pi_f:Proof}
fn forward_context(t:&Digest,tau:u64)->Vec<u8>{frame(b"proposed/IA/F",&[t,&tau.to_le_bytes()])}
impl M3Ia{pub fn context(&self)->Vec<u8>{forward_context(&self.request.t(),self.tau3)}pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M3IA",&[&self.request.bytes(),&self.tau3.to_le_bytes(),&self.pi_f.bytes()])}}
#[derive(Clone)]pub struct Ciphertext{pub nonce:[u8;12],pub body:Vec<u8>}
impl Ciphertext{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/aead",&[&self.nonce,&self.body])}}
#[derive(Clone)]pub struct M4Ue{pub y:Point,pub ccred:Ciphertext}
impl M4Ue{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M4IA/UE",&[&ser(&self.y),&self.ccred.bytes()])}}
#[derive(Clone)]pub struct M4Ia{pub payload:M4Ue,pub alpha:sig::Signature}
impl M4Ia{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M4IA",&[&ser(&self.payload.y),&self.payload.ccred.bytes(),&self.alpha.bytes()])}}
fn alpha_message(f:&M3Ia,p:&M4Ue)->Vec<u8>{frame(b"proposed/IA/alpha",&[&hash(b"proposed/M3digest",&[&f.bytes()]),&ser(&p.y),&p.ccred.bytes()])}
#[derive(Clone)]pub struct KeyConfirm{pub t:Digest,pub ciphertext:Ciphertext}
impl KeyConfirm{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/KC",&[&self.t,&self.ciphertext.bytes()])}}
#[derive(Clone)]pub struct M1Ho{pub cert:Certificate,pub nonce:Digest}
impl M1Ho{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M1HO",&[&self.cert.bytes(),&self.nonce])}}
#[derive(Clone)]pub struct M2Ho{pub com:Fr,pub tau:u64,pub pi_h:Proof}
fn ho_context(m:&M1Ho,tau:u64)->Vec<u8>{frame(b"proposed/HO/H",&[&m.bytes(),&tau.to_le_bytes()])}
impl M2Ho{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M2HO",&[&ser(&self.com),&self.tau.to_le_bytes(),&self.pi_h.bytes()])}}
fn ack_context(m:&M1Ho,r:&M2Ho)->Vec<u8>{frame(b"proposed/HO/ACK",&[&m.bytes(),&r.bytes()])}
#[derive(Clone)]pub struct M3Ho{pub pi_ack:Proof}
impl M3Ho{pub fn bytes(&self)->Vec<u8>{frame(b"proposed/M3HO",&[&self.pi_ack.bytes()])}}

pub struct SlotPublic{pub pk:sbs::SanitizerPublic,active:bool}
/// Public hashed registries + public CRS + public key authorizations. In-process
/// trusted distribution models authenticated channels, not a network protocol.
pub struct Directory{
    pub sok:sok::Suite,pub list_g:Tree,pub list_u:Tree,pub list_ho:Tree,
    pub signer:sbs::SignerPublic,pub cn_pk:RistrettoPoint,pub slots:Vec<SlotPublic>,
    expiry:HashMap<Fr,u64>,
}
impl Directory{
    fn slot_index(&self,pk:&sbs::SanitizerPublic)->Option<usize>{self.slots.iter().position(|s|s.pk.bytes()==pk.bytes())}
    pub fn authorized(&self,pk:&sbs::SanitizerPublic)->bool{self.slot_index(pk).map(|i|self.slots[i].active).unwrap_or(false)}
    pub fn expire(&mut self,now:u64)->Result<()> {let expired:Vec<_>=self.expiry.iter().filter_map(|(l,e)|(*e<=now).then_some(*l)).collect();for l in expired{self.list_ho.remove(l)?;self.expiry.remove(&l);}Ok(())}
    fn ho_root(&self,now:u64)->Result<merkle::Root>{need(self.expiry.values().all(|e|*e>now),"stale credential registry: synchronize expiry")?;Ok(self.list_ho.root())}
    fn add_credential(&mut self,uid:Fr,c0:Fr,now:u64)->Result<()> {
        self.add_credential_leaf(sok::ho_leaf(uid,c0),now)
    }
    // Only this module's trusted issuance path calls this helper.
    fn add_credential_leaf(&mut self,l:Fr,now:u64)->Result<()> {
        let end=now.checked_add(CREDENTIAL_LIFETIME).ok_or("time overflow")?;
        self.list_ho.insert(l)?;self.expiry.insert(l,end);Ok(())
    }
    fn verify_cert(&self,c:&Certificate,id:&[u8],now:u64)->Result<Point>{
        need(self.authorized(&c.pk_san),"revoked/unknown sanitization key")?;
        need(c.message.len()==BLOCKS&&c.message[1].as_slice()==id&&c.message[2].len()==8,"certificate ID/shape")?;
        let tau=u64::from_le_bytes(c.message[2].as_slice().try_into().map_err(|_|"certificate time")?);need(time_ok(tau,now),"certificate stale")?;
        let q=sok::read_point(&c.message[0])?;need(crate::telemetry::measure("primitive","SBS.Verify",||sbs::verify(&self.signer,&c.pk_san,&c.message,&c.signature)),"SBS certificate invalid")?;Ok(q)
    }
}
struct Slot{index:usize,key:sbs::SanitizerKeys,fixed:Option<(sbs::Message,sbs::SbsSignature)>,used:bool}
struct IaState{m1:M1Ia,created:u64,forward:Option<M3Ia>}
struct HoState{m1:M1Ho,created:u64,used:bool}
pub struct Gnb{pub id:Vec<u8>,gid:Fr,sk:Scalar,q:Point,slots:Vec<Slot>,ia:HashMap<RadioContext,IaState>,ho:HashMap<RadioContext,HoState>}
// Prepared objects are private, non-Clone, held only by the local actor.
struct PreparedForward { owner:Fr, ctx:RadioContext, slot:usize, rg:Fr, bg:Fr, proof:sok::PreparedProof }
struct PreparedHoChallenge { owner:Fr,ctx:RadioContext,slot:usize,nonce:Digest }
struct PreparedAck { owner:Fr, statement:Statement, proof:sok::PreparedProof }
impl Gnb{
    pub fn q(&self)->Point{self.q}
    pub fn slot_count(&self)->usize{self.slots.len()}
    pub fn registration<R:RngCore+CryptoRng>(&self,d:&Directory,i:usize,now:u64,rng:&mut R)->Result<(M1Sr,PendingReg)>{
        let s=self.slots.get(i).ok_or("local slot")?;need(d.authorized(&s.key.public),"revoked slot")?;
        let message=cert(&self.q(),&self.id,now);let(dt,st)=sbs::extract(&d.signer,&s.key.public,&message,&[false,false,true],rng)?;
        let(smt,c)=Circuit::registration(&d.list_g,self.gid,self.sk,fr_nonzero(rng))?;let Statement::Registration{com,..}=smt.clone() else{unreachable!()};
        let proof=d.sok.get(Kind::Registration).prove(&smt,&reg_context(&s.key.public,&dt),c,rng)?;
        Ok((M1Sr{pk_san:s.key.public.clone(),dt,com,proof},PendingReg{slot:i,st,message}))
    }
    pub fn finish_registration(&mut self,d:&Directory,p:PendingReg,inner:sbs::InnerSignature)->Result<()> {
        let slot=self.slots.get_mut(p.slot).ok_or("local slot")?;need(slot.fixed.is_none(),"already registered")?;
        let s=sbs::derive(p.st,inner);need(crate::telemetry::measure("primitive","SBS.Verify",||sbs::verify(&d.signer,&slot.key.public,&p.message,&s)),"M2SR invalid SBS")?;slot.fixed=Some((p.message,s));Ok(())
    }
    fn certificate<R:RngCore+CryptoRng>(&mut self,d:&Directory,i:usize,now:u64,reuse_test:bool,rng:&mut R)->Result<Certificate>{
        let s=self.slots.get_mut(i).ok_or("local slot")?;need(d.authorized(&s.key.public)&&(!s.used||reuse_test),"revoked/consumed sanitization key")?;
        let(m,f)=s.fixed.as_ref().ok_or("not registered")?;let(message,signature)=crate::telemetry::measure("primitive","SBS.Sanit",||sbs::sanit(&d.signer,&s.key,m,&vec![(2,now.to_le_bytes().to_vec())],f,rng))?;s.used=true;Ok(Certificate{pk_san:s.key.public.clone(),message,signature})
    }
    pub fn start_ia<R:RngCore+CryptoRng>(&mut self,d:&Directory,ctx:RadioContext,i:usize,now:u64,rng:&mut R)->Result<M1Ia>{
        self.start_ia_inner(d,ctx,i,now,None,rng)
    }
    fn offline_forward<R:RngCore+CryptoRng>(&self,d:&Directory,ctx:RadioContext,slot:usize,rng:&mut R)->Result<PreparedForward>{
        let rg=fr_nonzero(rng);
        let(s,c)=Circuit::forward(&d.list_g,self.gid,self.sk,rg)?;
        let Statement::Forward{bg,..}=s.clone() else{unreachable!()};
        let proof=d.sok.get(Kind::Forward).prepare_proof(&s,c,rng)?;
        Ok(PreparedForward{owner:self.gid,ctx,slot,rg,bg,proof})
    }
    fn start_ia_inner<R:RngCore+CryptoRng>(&mut self,d:&Directory,ctx:RadioContext,i:usize,now:u64,pre:Option<&PreparedForward>,rng:&mut R)->Result<M1Ia>{
        need(!self.ia.contains_key(&ctx),"radio context already used")?;
        if let Some(p)=pre{need(p.owner==self.gid&&p.ctx==ctx&&p.slot==i&&!p.rg.is_zero(),"foreign offline forward state")?;}
        let c=self.certificate(d,i,now,false,rng)?;
        let (rg,bg)=match pre{
            Some(p)=>{need(p.owner==self.gid&&p.ctx==ctx&&p.slot==i&&!p.rg.is_zero(),"foreign offline forward state")?;(p.rg,p.bg)}
            None=>{let rg=fr_nonzero(rng);(rg,sok::bg(&self.q(),rg))}
        };
        let m1=M1Ia{cert:c,bg,rg};self.ia.insert(ctx,IaState{m1:m1.clone(),created:now,forward:None});Ok(m1)
    }
    pub fn forward<R:RngCore+CryptoRng>(&mut self,d:&Directory,ctx:RadioContext,r:&M2Ia,now:u64,rng:&mut R)->Result<M3Ia>{
        self.forward_inner(d,ctx,r,now,None,rng)
    }
    fn forward_inner<R:RngCore+CryptoRng>(&mut self,d:&Directory,ctx:RadioContext,r:&M2Ia,now:u64,pre:Option<PreparedForward>,rng:&mut R)->Result<M3Ia>{
        let st=self.ia.get(&ctx).ok_or("M2IA unknown radio context")?;
        need(st.forward.is_none()&&time_ok(st.created,now)&&time_ok(r.tau2,now)&&d.authorized(&st.m1.cert.pk_san),"M2IA replay/stale/revoked")?;
        need(r.bg==st.m1.bg&&sok::valid_point(&r.x),"M2IA peer/challenge mismatch")?;
        need(d.sok.get(Kind::Initial).verify(&r.statement(d),&r.context(),&r.pi_i),"M2IA invalid SoK")?;
        let context=forward_context(&r.t(),now);
        let pi_f=match pre {
            Some(p)=>{
                need(p.owner==self.gid&&p.ctx==ctx&&p.rg==st.m1.rg&&p.bg==r.bg,"M3IA offline commitment mismatch")?;
                let s=Statement::Forward{root:d.list_g.root(),bg:r.bg};
                d.sok.get(Kind::Forward).finish_proof(&s,&context,p.proof)?
            }
            None=>{
                let(s,c)=Circuit::forward(&d.list_g,self.gid,self.sk,st.m1.rg)?;
                need(s.inputs()==vec![d.list_g.root().value,r.bg],"M3IA wrong commitment opening")?;
                d.sok.get(Kind::Forward).prove(&s,&context,c,rng)?
            }
        };
        let f=M3Ia{request:r.clone(),tau3:now,pi_f};self.ia.get_mut(&ctx).unwrap().forward=Some(f.clone());Ok(f)
    }
    /// Exact retransmission of the previously stored M3, no second acceptance.
    pub fn retry_forward(&self,ctx:RadioContext)->Result<M3Ia>{self.ia.get(&ctx).and_then(|s|s.forward.clone()).ok_or("no stored M3IA")}
    pub fn relay(&self,d:&Directory,ctx:RadioContext,m:&M4Ia,now:u64)->Result<M4Ue>{
        let st=self.ia.get(&ctx).ok_or("M4IA unknown context")?;let f=st.forward.as_ref().ok_or("M4IA no outstanding M3")?;
        need(time_ok(f.tau3,now)&&d.authorized(&st.m1.cert.pk_san)&&sok::valid_point(&m.payload.y),"M4IA stale/invalid")?;
        need(sig::verify(&d.cn_pk,&alpha_message(f,&m.payload),&m.alpha),"M4IA alpha invalid")?;Ok(m.payload.clone())
    }
    pub fn start_ho<R:RngCore+CryptoRng>(&mut self,d:&Directory,ctx:RadioContext,i:usize,now:u64,rng:&mut R)->Result<M1Ho>{
        self.start_ho_inner(d,ctx,i,now,None,rng)
    }
    fn offline_ho_challenge<R:RngCore+CryptoRng>(&self,ctx:RadioContext,slot:usize,rng:&mut R)->PreparedHoChallenge{
        PreparedHoChallenge{owner:self.gid,ctx,slot,nonce:fresh(rng)}
    }
    fn start_ho_inner<R:RngCore+CryptoRng>(&mut self,d:&Directory,ctx:RadioContext,i:usize,now:u64,pre:Option<PreparedHoChallenge>,rng:&mut R)->Result<M1Ho>{
        need(!self.ho.contains_key(&ctx),"HO context already used")?;
        let nonce=match pre{Some(p)=>{need(p.owner==self.gid&&p.ctx==ctx&&p.slot==i,"foreign offline HO challenge")?;p.nonce},None=>fresh(rng)};
        let cert=self.certificate(d,i,now,false,rng)?;
        let m1=M1Ho{cert,nonce};self.ho.insert(ctx,HoState{m1:m1.clone(),created:now,used:false});Ok(m1)
    }
    pub fn accept_ho<R:RngCore+CryptoRng>(&mut self,d:&Directory,ctx:RadioContext,r:&M2Ho,now:u64,rng:&mut R)->Result<M3Ho>{
        self.accept_ho_inner(d,ctx,r,now,None,rng)
    }
    fn offline_ack<R:RngCore+CryptoRng>(&self,d:&Directory,rng:&mut R)->Result<PreparedAck>{
        let(s,c)=Circuit::ack(d.sok.depth,self.sk);
        let proof=d.sok.get(Kind::Ack).prepare_proof(&s,c,rng)?;
        Ok(PreparedAck{owner:self.gid,statement:s,proof})
    }
    fn accept_ho_inner<R:RngCore+CryptoRng>(&mut self,d:&Directory,ctx:RadioContext,r:&M2Ho,now:u64,pre:Option<PreparedAck>,rng:&mut R)->Result<M3Ho>{
        let st=self.ho.get(&ctx).ok_or("M2HO unknown context")?;need(!st.used&&time_ok(st.created,now)&&time_ok(r.tau,now)&&d.authorized(&st.m1.cert.pk_san),"M2HO replay/stale/revoked")?;
        let s=Statement::Handover{reg:d.list_u.root(),ho:d.ho_root(now)?,com:r.com};need(d.sok.get(Kind::Handover).verify(&s,&ho_context(&st.m1,r.tau),&r.pi_h),"M2HO invalid SoK")?;
        let context=ack_context(&st.m1,r);
        let pi_ack=match pre{
            Some(p)=>{let s=Statement::Ack{q:self.q()};
                need(p.owner==self.gid&&p.statement.inputs()==s.inputs(),"HO ACK foreign offline state")?;
                d.sok.get(Kind::Ack).finish_proof(&s,&context,p.proof)?}
            None=>{let(s,c)=Circuit::ack(d.sok.depth,self.sk);
                d.sok.get(Kind::Ack).prove(&s,&context,c,rng)?}
        };self.ho.get_mut(&ctx).unwrap().used=true;Ok(M3Ho{pi_ack})
    }
    /// Explicit malicious test only: bypass local one-use policy to create trace evidence.
    pub fn reuse_for_test<R:RngCore+CryptoRng>(&mut self,d:&Directory,i:usize,now:u64,rng:&mut R)->Result<Certificate>{self.certificate(d,i,now,true,rng)}
}
struct Keys{enc:Zeroizing<[u8;32]>,session:Zeroizing<[u8;32]>,confirm:Zeroizing<[u8;32]>}
fn kdf(z:&Point,t:&Digest,y:&Point)->Result<Keys>{
    let h=hash(b"proposed/IA/salt",&[t,&ser(y)]);let z=Zeroizing::new(ser(z));let k=Hkdf::<Sha256>::new(Some(&h),&z[..]);let mut enc=Zeroizing::new([0u8;32]);k.expand(b"proposed/K/credential",&mut enc[..]).map_err(|_|"KDF")?;
    let k2=Hkdf::<Sha256>::new(None,&enc[..]);let mut session=Zeroizing::new([0u8;32]);let mut confirm=Zeroizing::new([0u8;32]);k2.expand(b"proposed/K/UE-CN",&mut session[..]).map_err(|_|"KDF")?;k2.expand(b"proposed/K/confirm",&mut confirm[..]).map_err(|_|"KDF")?;Ok(Keys{enc,session,confirm})
}
fn aead_nonce<R:RngCore+CryptoRng>(rng:&mut R)->[u8;12]{let mut n=[0u8;12];rng.fill_bytes(&mut n);n}
fn seal<R:RngCore+CryptoRng>(key:&[u8;32],aad:&[u8],plain:&[u8],rng:&mut R)->Result<Ciphertext>{
    seal_with_nonce(key,aad,plain,aead_nonce(rng))
}
fn seal_with_nonce(key:&[u8;32],aad:&[u8],plain:&[u8],nonce:[u8;12])->Result<Ciphertext>{
    let a=ChaCha20Poly1305::new_from_slice(key).map_err(|_|"AEAD key")?;
    let body=a.encrypt(Nonce::from_slice(&nonce),Payload{msg:plain,aad}).map_err(|_|"AEAD encrypt")?;Ok(Ciphertext{nonce,body})
}
fn open(key:&[u8;32],aad:&[u8],c:&Ciphertext)->Result<Vec<u8>>{let a=ChaCha20Poly1305::new_from_slice(key).map_err(|_|"AEAD key")?;a.decrypt(Nonce::from_slice(&c.nonce),Payload{msg:&c.body,aad}).map_err(|_|"AEAD authentication")}
fn cred_aad(t:&Digest,y:&Point)->Vec<u8>{frame(b"proposed/IA/credential-aad",&[t,&ser(y)])}
fn cred_message(uid:Fr,c0:Fr,t:&Digest,y:&Point,tau:u64)->Vec<u8>{frame(b"proposed/IA/CN-sign",&[&ser(&uid),&ser(&c0),t,&ser(y),&tau.to_le_bytes()])}
fn kc_aad(t:&Digest)->Vec<u8>{frame(b"proposed/IA/key-confirm",&[t])}
struct Cached{t:Digest,f_digest:Digest,reply:M4Ia,session:Zeroizing<[u8;32]>,confirm:Zeroizing<[u8;32]>,confirmed:bool,issued_at:u64}
// Local CN state prepared before AKA M1; no future X, t, c0, or time.
struct PreparedIssue {
    owner:[u8;32], b:Zeroizing<Vec<u8>>, y:Point, uid:Fr, uid_hash:Fr,
    credential_sig:sig::PreparedSignature, alpha_sig:sig::PreparedSignature,
    nonce:[u8;12],
}
pub struct Cn{signer:sbs::SignerKeys,sign:sig::KeyPair,registered:HashSet<usize>,cache:HashMap<Vec<u8>,Cached>,issued:HashSet<Fr>,pub issued_count:usize}
impl Cn{
    pub fn register<R:RngCore+CryptoRng>(&mut self,d:&Directory,m:&M1Sr,rng:&mut R)->Result<sbs::InnerSignature>{
        let i=d.slot_index(&m.pk_san).ok_or("M1SR unknown sanitizer")?;need(d.authorized(&m.pk_san)&&!self.registered.contains(&i),"M1SR revoked/replayed sanitizer")?;
        let s=Statement::Registration{root:d.list_g.root(),com:m.com};need(d.sok.get(Kind::Registration).verify(&s,&m.context(),&m.proof),"M1SR invalid SoK")?;
        let inner=sbs::sign_inner(&self.signer,&m.pk_san,&m.dt,rng)?;self.registered.insert(i);Ok(inner)
    }
    pub fn issue<R:RngCore+CryptoRng>(&mut self,d:&mut Directory,f:&M3Ia,now:u64,rng:&mut R)->Result<M4Ia>{
        self.issue_inner(d,f,now,None,rng)
    }
    fn offline_issue<R:RngCore+CryptoRng>(&self,rng:&mut R)->PreparedIssue{
        let mut b=sok::scalar(rng);let y=sok::public_key(b);
        let bytes=Zeroizing::new(ser(&b));b.zeroize();
        let uid=loop{let u=fr_nonzero(rng);if !self.issued.contains(&u){break u;}};
        PreparedIssue{owner:self.sign.pk.compress().to_bytes(),b:bytes,y,uid,uid_hash:sok::uid_hash(uid),
            credential_sig:self.sign.prepare_sign(rng),alpha_sig:self.sign.prepare_sign(rng),
            nonce:aead_nonce(rng)}
    }
    fn issue_inner<R:RngCore+CryptoRng>(&mut self,d:&mut Directory,f:&M3Ia,now:u64,pre:Option<PreparedIssue>,rng:&mut R)->Result<M4Ia>{
        let m=&f.request;need(time_ok(m.tau2,now)&&time_ok(f.tau3,now)&&sok::valid_point(&m.x),"M3IA stale/invalid X")?;d.expire(now)?;
        need(d.sok.get(Kind::Initial).verify(&m.statement(d),&m.context(),&m.pi_i),"M3IA invalid pi_I")?;
        let sf=Statement::Forward{root:d.list_g.root(),bg:m.bg};need(d.sok.get(Kind::Forward).verify(&sf,&f.context(),&f.pi_f),"M3IA invalid pi_F")?;
        let x=ser(&m.x);let t=m.t();let fd=hash(b"proposed/M3digest",&[&f.bytes()]);
        if let Some(old)=self.cache.get(&x){
            // Never consume a fresh prepared token on a cached/replayed request.
            need(pre.is_none(),"fresh offline issue token on retry")?;
            need(old.t==t&&time_ok(old.issued_at,now),"M3IA conflicting X/stale retry")?;
            if old.f_digest==fd{return Ok(old.reply.clone());}
            // Same X,t with a newly valid forwarding proof: identical encrypted
            // credential/Y; alpha must authenticate the new M3 transcript.
            let payload=old.reply.payload.clone();let alpha=self.sign.sign(&alpha_message(f,&payload),rng);return Ok(M4Ia{payload,alpha});
        }
        // A prepared UID is only a candidate. Check uniqueness after receiving
        // and authenticating the actual request; do not issue or update a root offline.
        let (mut b,y,uid,prepared)=match pre{
            Some(p)=>{
                need(p.owner==self.sign.pk.compress().to_bytes(),"foreign offline issue token")?;
                need(!p.uid.is_zero()&&!self.issued.contains(&p.uid),"stale offline UID candidate")?;
                (scalar_from_bytes(&p.b[..])?,p.y,p.uid,Some(p))
            },
            None=>{
                let b=sok::scalar(rng);let y=sok::public_key(b);
                let uid=loop{let u=fr_nonzero(rng);if !self.issued.contains(&u){break u;}};
                (b,y,uid,None)
            }
        };
        let z=sok::dh(&m.x,b);b.zeroize();let mut z=z?;
        let keys=kdf(&z,&t,&y);z.zeroize();let keys=keys?;
        let cm=cred_message(uid,m.c0,&t,&y,now);
        let (cn_sig,alpha_pre,nonce,leaf)=match prepared{
            Some(p)=>(self.sign.finish_sign(&cm,p.credential_sig)?,Some(p.alpha_sig),
                Some(p.nonce),sok::ho_leaf_from_hash(p.uid_hash,m.c0)),
            None=>(self.sign.sign(&cm,rng),None,None,sok::ho_leaf(uid,m.c0))
        };
        let mut plain=Zeroizing::new(ser(&uid));plain.extend(now.to_le_bytes());plain.extend(cn_sig.bytes());
        let aad=cred_aad(&t,&y);
        let ccred=match nonce{Some(n)=>seal_with_nonce(&keys.enc,&aad,&plain[..],n)?,None=>seal(&keys.enc,&aad,&plain[..],rng)?};
        let payload=M4Ue{y,ccred};let am=alpha_message(f,&payload);
        let alpha=match alpha_pre{Some(p)=>self.sign.finish_sign(&am,p)?,None=>self.sign.sign(&am,rng)};
        let reply=M4Ia{payload,alpha};
        d.add_credential_leaf(leaf,now)?;self.issued.insert(uid);self.issued_count+=1;
        self.cache.insert(x,Cached{t,f_digest:fd,reply:reply.clone(),session:keys.session,confirm:keys.confirm,confirmed:false,issued_at:now});Ok(reply)
    }
    pub fn confirm(&mut self,m:&KeyConfirm,now:u64)->Result<()> {
        let c=self.cache.values_mut().find(|c|c.t==m.t).ok_or("unknown KC transcript")?;
        need(!c.confirmed&&time_ok(c.issued_at,now),"KC replay/stale")?;let p=open(&c.confirm,&kc_aad(&m.t),&m.ciphertext)?;need(p==b"first protected message","KC invalid payload")?;c.confirmed=true;Ok(())
    }
    /// Test harness equality check; the key is never an output of M4 or the relay.
    pub fn confirmed_session_matches(&self,t:&Digest,u:&Ue)->bool{self.cache.values().find(|c|&c.t==t).map(|c|c.confirmed&&u.session.as_ref().map(|k|k[..]==c.session[..]).unwrap_or(false)).unwrap_or(false)}
}
#[derive(Clone)]struct Credential{uid:Fr,c0:Fr,ru:Fr,tau:u64}
pub struct Ue{pid:Fr,sk:Scalar,q:Point,credential:Option<Credential>,session:Option<Zeroizing<[u8;32]>>}
pub struct PendingIa{a:Zeroizing<Vec<u8>>,c0:Fr,ru:Fr,t:Digest,kc_nonce:Option<[u8;12]>}
pub struct PendingHo{q:Point,m1:M1Ho,m2:M2Ho}
struct PreparedInitial { owner:Fr, a:Zeroizing<Vec<u8>>, ru:Fr, statement:Statement, proof:sok::PreparedProof,kc_nonce:[u8;12] }
struct PreparedHandover { owner:Fr, q:Point, uid:Fr, c0:Fr, ru:Fr, tau:u64, statement:Statement, proof:sok::PreparedProof }
impl Ue{
    pub fn prepare_ia<R:RngCore+CryptoRng>(&self,d:&Directory,m:&M1Ia,expected_id:&[u8],now:u64,rng:&mut R)->Result<(M2Ia,PendingIa)>{
        self.prepare_ia_inner(d,m,expected_id,now,None,rng)
    }
    fn offline_initial<R:RngCore+CryptoRng>(&self,d:&Directory,rng:&mut R)->Result<PreparedInitial>{
        let mut a=sok::scalar(rng);let ru=fr_nonzero(rng);
        let(s,c)=Circuit::initial(&d.list_u,self.pid,self.sk,a,ru)?;
        let a_bytes=Zeroizing::new(ser(&a));a.zeroize();
        let proof=d.sok.get(Kind::Initial).prepare_proof(&s,c,rng)?;
        Ok(PreparedInitial{owner:self.pid,a:a_bytes,ru,statement:s,proof,kc_nonce:aead_nonce(rng)})
    }
    fn prepare_ia_inner<R:RngCore+CryptoRng>(&self,d:&Directory,m:&M1Ia,expected_id:&[u8],now:u64,pre:Option<PreparedInitial>,rng:&mut R)->Result<(M2Ia,PendingIa)>{
        let q=d.verify_cert(&m.cert,expected_id,now)?;need(!m.rg.is_zero()&&sok::bg(&q,m.rg)==m.bg,"M1IA invalid Bg opening")?;
        let context=initial_context(m.bg,now);
        let (x,c0,a,ru,pi_i,kc_nonce)=match pre{
            Some(p)=>{
                need(p.owner==self.pid,"foreign offline initial state")?;
                let Statement::Initial{x,c0,..}=p.statement else{return Err("wrong offline initial kind");};
                let s=Statement::Initial{root:d.list_u.root(),x,c0};
                let pi=d.sok.get(Kind::Initial).finish_proof(&s,&context,p.proof)?;
                (x,c0,p.a,p.ru,pi,Some(p.kc_nonce))
            }
            None=>{
                let mut a=sok::scalar(rng);let ru=fr_nonzero(rng);
                let(s,c)=Circuit::initial(&d.list_u,self.pid,self.sk,a,ru)?;
                let Statement::Initial{x,c0,..}=s.clone() else{unreachable!()};
                let pi=d.sok.get(Kind::Initial).prove(&s,&context,c,rng)?;
                let a_bytes=Zeroizing::new(ser(&a));a.zeroize();
                (x,c0,a_bytes,ru,pi,None)
            }
        };
        let req=M2Ia{x,c0,bg:m.bg,tau2:now,pi_i};let t=req.t();
        Ok((req,PendingIa{a,c0,ru,t,kc_nonce}))
    }
    pub fn finish_ia<R:RngCore+CryptoRng>(&mut self,d:&Directory,p:PendingIa,m:&M4Ue,now:u64,rng:&mut R)->Result<KeyConfirm>{
        let mut a=scalar_from_bytes(&p.a[..])?;let z=sok::dh(&m.y,a);a.zeroize();let mut z=z?;let keys=kdf(&z,&p.t,&m.y);z.zeroize();let keys=keys?;let plain=Zeroizing::new(open(&keys.enc,&cred_aad(&p.t,&m.y),&m.ccred)?);
        need(plain.len()==104,"invalid credential encoding")?;let uid=read_fr(&plain[..32])?;let tau=u64::from_le_bytes(plain[32..40].try_into().map_err(|_|"credential time")?);let sig=sig::Signature::parse(&plain[40..]).ok_or("invalid CN signature encoding")?;
        need(!uid.is_zero()&&time_ok(tau,now)&&sig::verify(&d.cn_pk,&cred_message(uid,p.c0,&p.t,&m.y,tau),&sig),"invalid CN credential")?;
        let aad=kc_aad(&p.t);
        let ciphertext=match p.kc_nonce{Some(n)=>seal_with_nonce(&keys.confirm,&aad,b"first protected message",n)?,None=>seal(&keys.confirm,&aad,b"first protected message",rng)?};self.credential=Some(Credential{uid,c0:p.c0,ru:p.ru,tau});self.session=Some(keys.session);Ok(KeyConfirm{t:p.t,ciphertext})
    }
    pub fn prepare_ho<R:RngCore+CryptoRng>(&self,d:&Directory,m:&M1Ho,expected_id:&[u8],now:u64,rng:&mut R)->Result<(M2Ho,PendingHo)>{
        self.prepare_ho_inner(d,m,expected_id,now,None,rng)
    }
    fn offline_handover<R:RngCore+CryptoRng>(&self,d:&Directory,rng:&mut R)->Result<PreparedHandover>{
        let c=self.credential.as_ref().ok_or("offline HO requires real issued credential")?;
        need(sok::c0(self.pid,&self.q,c.ru)==c.c0,"offline foreign credential")?;
        let(s,w)=Circuit::handover(&d.list_u,&d.list_ho,self.pid,self.sk,c.ru,c.uid,fr_nonzero(rng))?;
        let proof=d.sok.get(Kind::Handover).prepare_proof(&s,w,rng)?;
        Ok(PreparedHandover{owner:self.pid,q:self.q,uid:c.uid,c0:c.c0,ru:c.ru,tau:c.tau,statement:s,proof})
    }
    fn prepare_ho_inner<R:RngCore+CryptoRng>(&self,d:&Directory,m:&M1Ho,expected_id:&[u8],now:u64,pre:Option<PreparedHandover>,rng:&mut R)->Result<(M2Ho,PendingHo)>{
        let q=d.verify_cert(&m.cert,expected_id,now)?;
        let ho_root=d.ho_root(now)?;
        let c=self.credential.as_ref().ok_or("no handover credential")?;
        need(now<c.tau.saturating_add(CREDENTIAL_LIFETIME),"expired credential")?;
        match pre.as_ref(){
            Some(p)=>need(p.owner==self.pid&&p.q==self.q&&p.uid==c.uid&&p.c0==c.c0&&p.ru==c.ru&&p.tau==c.tau,"offline HO credential mismatch")?,
            None=>need(sok::c0(self.pid,&self.q,c.ru)==c.c0,"foreign credential")?,
        }
        let context=ho_context(m,now);
        let (com,pi_h)=match pre{
            Some(p)=>{
                let Statement::Handover{com,..}=p.statement else{return Err("wrong offline HO kind");};
                let s=Statement::Handover{reg:d.list_u.root(),ho:ho_root,com};
                (com,d.sok.get(Kind::Handover).finish_proof(&s,&context,p.proof)?)
            }
            None=>{
                let(s,w)=Circuit::handover(&d.list_u,&d.list_ho,self.pid,self.sk,c.ru,c.uid,fr_nonzero(rng))?;
                let Statement::Handover{com,..}=s.clone() else{unreachable!()};
                (com,d.sok.get(Kind::Handover).prove(&s,&context,w,rng)?)
            }
        };
        let r=M2Ho{com,tau:now,pi_h};Ok((r.clone(),PendingHo{q,m1:m.clone(),m2:r}))
    }
    pub fn finish_ho(&self,d:&Directory,p:PendingHo,m:&M3Ho,now:u64)->Result<()>{need(time_ok(p.m2.tau,now)&&d.authorized(&p.m1.cert.pk_san),"HO ACK stale/revoked")?;let s=Statement::Ack{q:p.q};need(d.sok.get(Kind::Ack).verify(&s,&ack_context(&p.m1,&p.m2),&m.pi_ack),"HO ACK invalid")}
    /// For controlled stolen-credential tests, copy credential but not UE key.
    pub fn copy_credential_for_test(&mut self,source:&Ue)->Result<()>{self.credential=Some(source.credential.as_ref().ok_or("no credential")?.clone());Ok(())}
}
/// The MNO's provisioning records are kept outside the CN. The auditor resolves
/// traced sanitization keys to the provisioned owner using this separate map.
pub struct Simulation{pub directory:Directory,pub cn:Cn,pub gnbs:Vec<Gnb>,pub ues:Vec<Ue>,owners:Vec<usize>}
impl Simulation{
    pub fn setup<R:RngCore+CryptoRng>(users:usize,slots_per_gnb:usize,capacity:usize,rng:&mut R)->Result<Self>{
        need((1..=(1usize<<merkle::MAX_DEPTH)).contains(&users)&&(1..=256).contains(&slots_per_gnb)&&capacity>=users.max(2),"setup size")?;let depth=merkle::depth_for(capacity)?;
        let signer=sbs::SignerKeys::keygen(BLOCKS,rng)?;let sign=sig::KeyPair::keygen(rng);
        let mut directory=Directory{sok:sok::Suite::setup(depth,rng)?,list_g:Tree::new(depth,sok::G_DOMAIN)?,list_u:Tree::new(depth,sok::U_DOMAIN)?,list_ho:Tree::new(depth,sok::HO_DOMAIN)?,signer:signer.public.clone(),cn_pk:sign.pk,slots:Vec::new(),expiry:HashMap::new()};
        let mut ues=Vec::new();for _ in 0..users{let pid=fr_nonzero(rng);let sk=sok::scalar(rng);let q=sok::public_key(sk);directory.list_u.insert(sok::ue_leaf(pid,&q))?;ues.push(Ue{pid,sk,q,credential:None,session:None});}
        let mut gnbs=Vec::new();let mut owners=Vec::new();for i in 0..2{let gid=fr_nonzero(rng);let sk=sok::scalar(rng);let q=sok::public_key(sk);directory.list_g.insert(sok::gnb_leaf(gid,&q))?;let mut slots=Vec::new();for _ in 0..slots_per_gnb{let key=sbs::SanitizerKeys::keygen(rng);let index=directory.slots.len();directory.slots.push(SlotPublic{pk:key.public.clone(),active:true});owners.push(i);slots.push(Slot{index,key,fixed:None,used:false});}gnbs.push(Gnb{id:format!("gNB-{:03}",i+1).into_bytes(),gid,sk,q,slots,ia:HashMap::new(),ho:HashMap::new()});}
        let cn=Cn{signer,sign,registered:HashSet::new(),cache:HashMap::new(),issued:HashSet::new(),issued_count:0};Ok(Self{directory,cn,gnbs,ues,owners})
    }
    pub fn register_slot<R:RngCore+CryptoRng>(&mut self,g:usize,i:usize,now:u64,rng:&mut R)->Result<(usize,usize)>{let g=self.gnbs.get_mut(g).ok_or("gNB index")?;let(m,p)=crate::telemetry::measure("registration_step","SR.M1",||g.registration(&self.directory,i,now,rng))?;
        let inner=crate::telemetry::measure("registration_step","SR.M2",||self.cn.register(&self.directory,&m,rng))?;
        let sizes=(m.bytes().len(),inner.bytes().len());
        crate::telemetry::measure("registration_step","SR.Finish",||g.finish_registration(&self.directory,p,inner))?;
        Ok(sizes)}
    pub fn register_all<R:RngCore+CryptoRng>(&mut self,now:u64,rng:&mut R)->Result<()>{for g in 0..self.gnbs.len(){for i in 0..self.gnbs[g].slot_count(){self.register_slot(g,i,now,rng)?;}}Ok(())}
    pub fn revoke_ue(&mut self,i:usize)->Result<()>{let u=self.ues.get(i).ok_or("UE index")?;self.directory.list_u.remove(sok::ue_leaf(u.pid,&u.q))}
    pub fn revoke_gnb(&mut self,i:usize)->Result<()>{let g=self.gnbs.get(i).ok_or("gNB index")?;self.directory.list_g.remove(sok::gnb_leaf(g.gid,&g.q()))?;for s in &g.slots{self.directory.slots[s.index].active=false;}Ok(())}
    pub fn audit(&self,records:&[Certificate])->Audit{audit(&self.directory,&self.owners,records)}
}
#[derive(Default,Debug)]pub struct Audit{pub accepted:usize,pub duplicates:usize,pub reused:usize,pub invalid:usize,pub traced_owners:Vec<usize>}
fn audit(d:&Directory,owners:&[usize],records:&[Certificate])->Audit{
    let mut out=Audit::default();let mut first:HashMap<usize,&Certificate>=HashMap::new();let mut seen=HashSet::new();
    for c in records{let Some(i)=d.slot_index(&c.pk_san) else{out.invalid+=1;continue;};if !sbs::verify(&d.signer,&c.pk_san,&c.message,&c.signature){out.invalid+=1;continue;}
        if !seen.insert(hash(b"proposed/audit/record",&[&c.bytes()])){out.duplicates+=1;continue;}
        if let Some(prev)=first.get(&i){match sbs::trace(&d.signer,&c.pk_san,&prev.signature,&c.signature){TraceResult::Signer(pk) if pk==c.pk_san.trs=>{out.reused+=1;out.traced_owners.push(owners[i]);},TraceResult::Invalid=>out.duplicates+=1,_=>out.invalid+=1};}else{first.insert(i,c);out.accepted+=1;}
    }out
}
/// Microbenchmark the actual DH/AEAD/KDF/signature helpers used by AKA.
/// Returns durations, not keys or plaintext. The harness checks every result.
pub fn benchmark_primitives<R:RngCore+CryptoRng>(rng:&mut R)->Result<Vec<(&'static str,std::time::Duration,usize)>>{
    use std::time::Instant;let mut out=Vec::new();
    let t=Instant::now();let a=sok::scalar(rng);let x=sok::public_key(a);out.push(("Jubjub.KeyGen",t.elapsed(),ser(&x).len()));
    let b=sok::scalar(rng);let y=sok::public_key(b);let t=Instant::now();let z=sok::dh(&y,a)?;out.push(("Jubjub.DH",t.elapsed(),0));assert_eq!(z,sok::dh(&x,b)?);
    let r=fr_nonzero(rng);let pid=fr_nonzero(rng);let t=Instant::now();let c=sok::c0(pid,&x,r);out.push(("Poseidon.Commit",t.elapsed(),ser(&c).len()));
    let digest=hash(b"bench/transcript",&[&ser(&x),&ser(&c)]);let t=Instant::now();let keys=kdf(&z,&digest,&y)?;out.push(("HKDF",t.elapsed(),0));
    let t=Instant::now();let sign=sig::KeyPair::keygen(rng);out.push(("Sig.KeyGen",t.elapsed(),32));
    let m=cred_message(fr_nonzero(rng),c,&digest,&y,1);let t=Instant::now();let signature=sign.sign(&m,rng);out.push(("Sig.Sign",t.elapsed(),signature.bytes().len()));
    let t=Instant::now();let ok=sig::verify(&sign.pk,&m,&signature);out.push(("Sig.Verify",t.elapsed(),0));assert!(ok);
    let mut plain=vec![0u8;104];rng.fill_bytes(&mut plain);let ad=cred_aad(&digest,&y);let t=Instant::now();let ct=seal(&keys.enc,&ad,&plain,rng)?;out.push(("AEAD.Encrypt",t.elapsed(),ct.bytes().len()));
    let t=Instant::now();let opened=open(&keys.enc,&ad,&ct)?;out.push(("AEAD.Decrypt",t.elapsed(),0));assert_eq!(plain,opened);Ok(out)
}

/// Isolated offline experimental harness; not an online protocol API.
pub mod online_bench;

#[cfg(test)]
mod offline_non_sbs_tests {
    use super::*;
    use rand::{SeedableRng,rngs::StdRng};
    #[test]
    fn aead_nonce_split_identical_and_authenticated(){
        let mut a=StdRng::seed_from_u64(812);let mut b=StdRng::seed_from_u64(812);
        let key=[7u8;32];let ad=b"actual transcript";let msg=b"actual credential";
        let nonce=aead_nonce(&mut a);
        let split=seal_with_nonce(&key,ad,msg,nonce).unwrap();
        let direct=seal(&key,ad,msg,&mut b).unwrap();
        assert_eq!(split.bytes(),direct.bytes());
        assert_eq!(open(&key,ad,&split).unwrap(),msg.to_vec());
        assert!(open(&key,b"changed transcript",&split).is_err());
        assert_ne!(nonce,aead_nonce(&mut a));
    }
}
