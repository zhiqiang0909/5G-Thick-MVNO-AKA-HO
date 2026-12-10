//! Single-host protocol actors, typed messages, explicit trust directory.
//! Preserves the paper's Fig. 5/6 logical flow; no OAI/NAS/RRC or RF simulation.
use std::collections::HashSet;
use curve25519_dalek::{ristretto::RistrettoPoint as P,traits::Identity};
use rand::{RngCore,CryptoRng};
use ark_ff::Zero;
use ark_serialize::CanonicalDeserialize;
use crate::Fr;
use hkdf::Hkdf;
use sha2::Sha256;
use crate::{Result,sbs,pke,sig,zk,trs::TraceResult,util::{frame,hash,fresh,fr_nonzero,need,ser}};
pub mod online_bench; // isolated single-UE performance harness
pub const L_BLOCKS:usize=2;
pub const WINDOW:u64=30;
const REPLY_INFO:&[u8]=b"PGUS/protocol/reply/v3";
#[derive(Clone)] pub struct SlotPublic { pub signer:sbs::SignerPublic,pub sanitizer:sbs::SanitizerPublic }
pub struct Directory {
    pub zk:zk::Params,pub list_g:zk::MerkleTree,pub list_u:zk::MerkleTree,
    pub ue_keys:Vec<P>,pub gnb_keys:Vec<P>,pub cn_key:P,pub slots:Vec<SlotPublic>,
}
pub struct Mvno { pub authorized_ues:usize }
pub struct Mno { pub quota:usize }
pub struct Cn { signers:Vec<sbs::SignerKeys>,sign:sig::KeyPair,registered:HashSet<usize>,seen:HashSet<[u8;32]>,uids:zk::MerkleTree }
struct Slot { index:usize,key:sbs::SanitizerKeys,fixed:Option<(sbs::Message,sbs::SbsSignature)>,consumed:bool }
pub struct Gnb { pub id:Vec<u8>,gid:Fr,sign:sig::KeyPair,slots:Vec<Slot>,seen:HashSet<[u8;32]> }
pub struct Ue { pid:Fr,sign:sig::KeyPair,uid:Option<Fr> }
#[derive(Clone,Copy,Debug,PartialEq,Eq)] pub enum Scope { Aka,Ho }
impl Scope { fn tag(self)->[u8;1]{[match self{Self::Aka=>1,Self::Ho=>2}]} }
#[derive(Clone)] pub struct RegistrationRequest { pub slot:usize,pub dt:sbs::ExtractedData,pub com:Fr,pub proof:zk::Proof }
#[derive(Clone)] pub struct Broadcast { pub slot:usize,pub scope:Scope,pub message:sbs::Message,pub signature:sbs::SbsSignature,pub nonce:[u8;32],pub gnb_pk:P,pub auth:sig::Signature }
#[derive(Clone)] pub struct RequestCore { pub scope:Scope,pub nonce:[u8;32],pub gnb_pk:P,pub epk:pke::PublicKey,pub tau:u64,pub com:Fr,pub proof:zk::Proof }
#[derive(Clone)] pub struct AuthRequest { pub core:RequestCore,pub ue_pk:P,pub auth:sig::Signature }
#[derive(Clone)] pub struct Forwarded { pub core:RequestCore,pub tau:u64,pub auth:sig::Signature }
pub struct Pending { key:pke::KeyPair,id:[u8;32],scope:Scope,gnb_pk:P }
pub struct LocalReply { pub ct:pke::Ciphertext,pub session_key:[u8;32] }
#[derive(Default,Debug)] pub struct Settlement { pub accepted:usize,pub duplicates:usize,pub invalid:usize,pub double_spends:usize }
pub struct Simulation { pub mvno:Mvno,pub mno:Mno,pub directory:Directory,pub cn:Cn,pub gnbs:Vec<Gnb>,pub ues:Vec<Ue> }
fn check_time(t:u64,now:u64)->bool{t.abs_diff(now)<=WINDOW}
fn cert(id:&[u8],t:u64)->sbs::Message{vec![id.to_vec(),t.to_le_bytes().to_vec()]}
fn cert_ok(m:&sbs::Message,id:&[u8],now:u64)->bool{m.len()==2&&m[0].as_slice()==id&&m[1].len()==8&&check_time(u64::from_le_bytes(m[1].as_slice().try_into().unwrap()),now)}
fn slot_bytes(d:&Directory,slot:usize)->Result<Vec<u8>>{let p=d.slots.get(slot).ok_or("unknown slot")?;Ok(frame(b"PGUS/slot/v3",&[&(slot as u64).to_le_bytes(),&p.signer.bytes(),&p.sanitizer.bytes()]))}
fn reg_context(d:&Directory,slot:usize,dt:&sbs::ExtractedData)->Result<Vec<u8>>{Ok(frame(b"PGUS/MSR1/v3",&[&slot_bytes(d,slot)?,&dt.bytes()]))}
fn broadcast_data(slot:usize,scope:Scope,message:&sbs::Message,signature:&sbs::SbsSignature,nonce:&[u8;32],gnb_pk:&P)->Vec<u8>{
    frame(b"PGUS/broadcast/v3",&[&(slot as u64).to_le_bytes(),&scope.tag(),&frame(b"certificate",&message.iter().map(Vec::as_slice).collect::<Vec<_>>()),&signature.bytes(),nonce,&gnb_pk.compress().to_bytes()])
}
fn broadcast_payload(b:&Broadcast)->Vec<u8>{broadcast_data(b.slot,b.scope,&b.message,&b.signature,&b.nonce,&b.gnb_pk)}
fn core_context(scope:Scope,nonce:&[u8;32],gnb_pk:&P,epk:&pke::PublicKey,tau:u64)->Vec<u8>{frame(b"PGUS/UE/proof-context/v3",&[&scope.tag(),nonce,&gnb_pk.compress().to_bytes(),epk,&tau.to_le_bytes()])}
impl RequestCore {
    pub fn context(&self)->Vec<u8>{core_context(self.scope,&self.nonce,&self.gnb_pk,&self.epk,self.tau)}
    pub fn bytes(&self)->Vec<u8>{frame(b"PGUS/MIA4-MHO2/v3",&[&self.context(),&ser(&self.com),&self.proof.bytes()])}
    fn id(&self)->[u8;32]{hash(b"PGUS/request-id/v3",&[&self.bytes()])}
}
fn forward_payload(c:&RequestCore,t:u64)->Vec<u8>{frame(b"PGUS/MIA5/v3",&[&c.bytes(),&t.to_le_bytes()])}
fn reply_payload(scope:Scope,id:&[u8;32],body:&[u8])->Vec<u8>{frame(b"PGUS/MIA6-MHO3/v3",&[&scope.tag(),id,body])}
fn session_key(seed:&[u8;32],id:&[u8;32],scope:Scope)->[u8;32]{let mut out=[0;32];Hkdf::<Sha256>::new(Some(id),seed).expand(&frame(b"PGUS/session-key/v3",&[&scope.tag()]),&mut out).expect("32-byte HKDF output");out}
fn make_reply<R:RngCore+CryptoRng>(c:&RequestCore,sign:&sig::KeyPair,uid:Option<Fr>,now:u64,rng:&mut R)->Result<LocalReply>{
    let seed=fresh(rng);let id=c.id();let mut body=if let Some(u)=uid{ser(&u)}else{b"ACK".to_vec()};
    body.extend_from_slice(&seed);body.extend_from_slice(&now.to_le_bytes());let auth=sign.sign(&reply_payload(c.scope,&id,&body),rng);body.extend_from_slice(&auth.bytes());
    let ct=pke::encrypt(&c.epk,REPLY_INFO,&id,&body,rng)?;Ok(LocalReply{ct,session_key:session_key(&seed,&id,c.scope)})
}
fn open_reply(p:Pending,ct:&pke::Ciphertext,pk:P,now:u64)->Result<(Option<Fr>,[u8;32])>{
    let body=p.key.decrypt(REPLY_INFO,&p.id,ct)?;let n=if p.scope==Scope::Aka{32}else{3};need(body.len()==n+32+8+64,"reply length")?;
    let data=&body[..n+40];let auth=sig::Signature::parse(&body[n+40..]).ok_or("reply signature encoding")?;
    need(sig::verify(&pk,&reply_payload(p.scope,&p.id,data),&auth),"reply signature invalid")?;
    let tau=u64::from_le_bytes(data[n+32..n+40].try_into().unwrap());need(check_time(tau,now),"reply expired")?;
    let seed:[u8;32]=data[n..n+32].try_into().unwrap();let uid=if p.scope==Scope::Aka{let mut raw=&data[..32];let u=Fr::deserialize_compressed(&mut raw).map_err(|_|"UID encoding")?;need(raw.is_empty()&&!u.is_zero(),"UID zero or trailing bytes")?;Some(u)}else{need(&data[..3]==b"ACK","invalid ACK")?;None};
    Ok((uid,session_key(&seed,&p.id,p.scope)))
}
impl Simulation {
    /// Two base stations; one fresh key-pair slot per UE and station. No RF.
    pub fn setup<R:RngCore+CryptoRng>(users:usize,rng:&mut R)->Result<Self>{
        need((2..=128).contains(&users),"users must be 2..128")?;
        Self::setup_with_slots(users,users,rng)
    }
    // Private constructor for the experimental harness. The legacy public
    // constructor still uses exactly one slot per UE and station.
    fn setup_with_slots<R:RngCore+CryptoRng>(users:usize,slots_per_gnb:usize,rng:&mut R)->Result<Self>{
        need((1..=(1usize<<zk::MAX_DEPTH)).contains(&users),"registry size outside allowed range")?;
        need((1..=1100).contains(&slots_per_gnb),"slot count outside allowed range")?;
        let depth=zk::depth_for(users)?;
        let mut d=Directory{zk:zk::Params::setup(depth,rng)?,list_g:zk::MerkleTree::new(zk::Domain::Gid,depth)?,list_u:zk::MerkleTree::new(zk::Domain::Pid,depth)?,ue_keys:Vec::new(),gnb_keys:Vec::new(),cn_key:P::identity(),slots:Vec::new()};
        let mut cn=Cn{signers:Vec::new(),sign:sig::KeyPair::keygen(rng),registered:HashSet::new(),seen:HashSet::new(),uids:zk::MerkleTree::new(zk::Domain::Uid,depth)?};d.cn_key=cn.sign.pk;
        let mut ues=Vec::new();for _ in 0..users{let pid=fr_nonzero(rng);let sign=sig::KeyPair::keygen(rng);d.list_u.insert(pid)?;d.ue_keys.push(sign.pk);ues.push(Ue{pid,sign,uid:None});}
        let mut gnbs=Vec::new();for i in 0..2{let gid=fr_nonzero(rng);let sign=sig::KeyPair::keygen(rng);d.list_g.insert(gid)?;d.gnb_keys.push(sign.pk);let mut slots=Vec::new();
            for _ in 0..slots_per_gnb{let index=d.slots.len();let(signer,key)=sbs::keygen(L_BLOCKS,rng)?;d.slots.push(SlotPublic{signer:signer.public.clone(),sanitizer:key.public.clone()});cn.signers.push(signer);slots.push(Slot{index,key,fixed:None,consumed:false});}
            gnbs.push(Gnb{id:format!("gNB-{:03}",i+1).into_bytes(),gid,sign,slots,seen:HashSet::new()});}
        Ok(Self{mvno:Mvno{authorized_ues:users},mno:Mno{quota:slots_per_gnb*2},directory:d,cn,gnbs,ues})
    }
    pub fn register_all<R:RngCore+CryptoRng>(&mut self,now:u64,rng:&mut R)->Result<()>{for g in &mut self.gnbs{for i in 0..g.slots.len(){g.register(i,&self.directory,&mut self.cn,now,rng)?;}}Ok(())}
}
impl Cn {
    // MSR1 -> MSR2. No gNB secret, gid, certificate or UserState argument.
    pub fn register<R:RngCore+CryptoRng>(&mut self,d:&Directory,r:&RegistrationRequest,rng:&mut R)->Result<sbs::InnerSignature>{
        let slot=d.slots.get(r.slot).ok_or("MSR1 slot")?;let signer=self.signers.get(r.slot).ok_or("MSR1 signer")?;
        need(signer.public.bytes()==slot.signer.bytes(),"MSR1 key directory mismatch")?;
        need(!self.registered.contains(&r.slot),"MSR1 replay/quota")?;
        need(zk::verify(&d.zk.verifier,d.list_g.snapshot(),r.com,&reg_context(d,r.slot,&r.dt)?,&r.proof),"MSR1 proof invalid")?;
        let s=sbs::sign_inner(signer,&slot.sanitizer,&r.dt,rng)?;self.registered.insert(r.slot);Ok(s)
    }
    /// Trusted local snapshot; distribute the root to verifiers, tree to provers.
    pub fn uid_list(&self)->zk::MerkleTree{self.uids.clone()}
    pub fn uid_root(&self)->zk::Root{self.uids.snapshot()}
    pub fn issue<R:RngCore+CryptoRng>(&mut self,d:&Directory,f:&Forwarded,now:u64,rng:&mut R)->Result<LocalReply>{
        let c=&f.core;need(c.scope==Scope::Aka&&check_time(c.tau,now)&&check_time(f.tau,now),"MIA5 stale/wrong scope")?;
        need(d.gnb_keys.contains(&c.gnb_pk)&&sig::verify(&c.gnb_pk,&forward_payload(c,f.tau),&f.auth),"MIA5 gNB signature invalid")?;
        need(!self.seen.contains(&c.nonce),"MIA5 replay")?;
        need(zk::verify(&d.zk.verifier,d.list_u.snapshot(),c.com,&c.context(),&c.proof),"MIA5 UE proof invalid")?;
        let uid=loop{let u=fr_nonzero(rng);if self.uids.path(u).is_err(){break u;}};
        let reply=make_reply(c,&self.sign,Some(uid),now,rng)?;self.uids.insert(uid)?;self.seen.insert(c.nonce);Ok(reply)
    }
}
impl Gnb {
    pub fn register<R:RngCore+CryptoRng>(&mut self,i:usize,d:&Directory,cn:&mut Cn,now:u64,rng:&mut R)->Result<()>{
        let s=self.slots.get_mut(i).ok_or("local slot")?;let pk=&d.slots[s.index];let m=cert(&self.id,now);
        let(dt,st)=sbs::extract(&pk.signer,&pk.sanitizer,&m,&[false,true],rng)?;
        let(com,proof)=zk::prove(&d.zk,&d.list_g,self.gid,&reg_context(d,s.index,&dt)?,rng)?;
        let req=RegistrationRequest{slot:s.index,dt,com,proof};let inner=cn.register(d,&req,rng)?;let fixed=sbs::derive(st,inner);
        need(sbs::verify(&pk.signer,&pk.sanitizer,&m,&fixed),"MSR2 SBS invalid")?;s.fixed=Some((m,fixed));Ok(())
    }
    pub fn make_broadcast<R:RngCore+CryptoRng>(&mut self,i:usize,d:&Directory,scope:Scope,now:u64,rng:&mut R)->Result<Broadcast>{self.make_broadcast_internal(i,d,scope,now,true,rng)}
    fn make_broadcast_internal<R:RngCore+CryptoRng>(&mut self,i:usize,d:&Directory,scope:Scope,now:u64,enforce_quota:bool,rng:&mut R)->Result<Broadcast>{
        let s=self.slots.get_mut(i).ok_or("local slot")?;need(!enforce_quota||!s.consumed,"sanitizing slot already consumed")?;
        let(m,fixed)=s.fixed.as_ref().ok_or("unregistered slot")?;let pk=&d.slots[s.index];
        let(message,signature)=sbs::sanit(&pk.signer,&s.key,m,&vec![(1,now.to_le_bytes().to_vec())],fixed,rng)?;
        let nonce=fresh(rng);let gnb_pk=self.sign.pk;let auth=self.sign.sign(&broadcast_data(s.index,scope,&message,&signature,&nonce,&gnb_pk),rng);
        s.consumed=true;Ok(Broadcast{slot:s.index,scope,message,signature,nonce,gnb_pk,auth})
    }
    pub fn fixed_trace(&self,i:usize,d:&Directory,b:&Broadcast)->Result<TraceResult>{let s=self.slots.get(i).ok_or("local slot")?;need(s.index==b.slot,"trace pair mismatch")?;let(_,fixed)=s.fixed.as_ref().ok_or("no fixed signature")?;let p=&d.slots[s.index];Ok(sbs::trace(&p.signer,&p.sanitizer,fixed,&b.signature))}
    fn check_request(&mut self,d:&Directory,b:&Broadcast,r:&AuthRequest,root:zk::Root,now:u64)->Result<()> {
        let c=&r.core;need(c.scope==b.scope&&c.nonce==b.nonce&&c.gnb_pk==self.sign.pk&&b.gnb_pk==self.sign.pk,"request not bound to broadcast")?;
        need(self.slots.iter().any(|s|s.index==b.slot)&&sig::verify(&self.sign.pk,&broadcast_payload(b),&b.auth)&&cert_ok(&b.message,&self.id,now),"invalid local broadcast")?;
        need(!self.seen.contains(&c.nonce)&&check_time(c.tau,now),"request replay/expired")?;
        need(d.ue_keys.contains(&r.ue_pk)&&sig::verify(&r.ue_pk,&c.bytes(),&r.auth),"UE signature invalid")?;
        need(zk::verify(&d.zk.verifier,root,c.com,&c.context(),&c.proof),"UE proof invalid")?;self.seen.insert(c.nonce);Ok(())
    }
    pub fn forward<R:RngCore+CryptoRng>(&mut self,d:&Directory,b:&Broadcast,r:&AuthRequest,now:u64,rng:&mut R)->Result<Forwarded>{
        need(b.scope==Scope::Aka,"MIA4 scope")?;self.check_request(d,b,r,d.list_u.snapshot(),now)?;
        let core=r.core.clone();let auth=self.sign.sign(&forward_payload(&core,now),rng);Ok(Forwarded{core,tau:now,auth})
    }
    pub fn acknowledge<R:RngCore+CryptoRng>(&mut self,d:&Directory,b:&Broadcast,r:&AuthRequest,uid_root:zk::Root,now:u64,rng:&mut R)->Result<LocalReply>{
        need(b.scope==Scope::Ho&&uid_root.domain==zk::Domain::Uid,"MHO2 scope/root domain")?;self.check_request(d,b,r,uid_root,now)?;make_reply(&r.core,&self.sign,None,now,rng)
    }
    /// Explicit negative experiment only: intentionally bypass one-use slot policy.
    pub fn simulate_reuse_for_experiment<R:RngCore+CryptoRng>(&mut self,i:usize,d:&Directory,scope:Scope,now:u64,rng:&mut R)->Result<Broadcast>{self.make_broadcast_internal(i,d,scope,now,false,rng)}
}
impl Ue {
    pub fn prepare<R:RngCore+CryptoRng>(&self,d:&Directory,b:&Broadcast,expected_id:&[u8],uid_tree:Option<&zk::MerkleTree>,now:u64,rng:&mut R)->Result<(AuthRequest,Pending)>{
        need(cert_ok(&b.message,expected_id,now),"broadcast ID/timestamp invalid")?;
        need(d.gnb_keys.contains(&b.gnb_pk)&&sig::verify(&b.gnb_pk,&broadcast_payload(b),&b.auth),"broadcast authentication invalid")?;
        let p=d.slots.get(b.slot).ok_or("broadcast slot")?;need(sbs::verify(&p.signer,&p.sanitizer,&b.message,&b.signature),"broadcast SBS invalid")?;
        let (secret,list)=match b.scope{Scope::Aka=>(self.pid,&d.list_u),Scope::Ho=>{let t=uid_tree.ok_or("handover requires current UID tree")?;need(t.snapshot().domain==zk::Domain::Uid,"handover UID tree domain")?;(self.uid.ok_or("handover requires UID")?,t)}};
        let key=pke::KeyPair::keygen(rng);let ctx=core_context(b.scope,&b.nonce,&b.gnb_pk,&key.pk,now);let(com,proof)=zk::prove(&d.zk,list,secret,&ctx,rng)?;
        let core=RequestCore{scope:b.scope,nonce:b.nonce,gnb_pk:b.gnb_pk,epk:key.pk,tau:now,com,proof};let auth=self.sign.sign(&core.bytes(),rng);let pending=Pending{key,id:core.id(),scope:b.scope,gnb_pk:b.gnb_pk};
        Ok((AuthRequest{core,ue_pk:self.sign.pk,auth},pending))
    }
    pub fn complete_aka(&mut self,d:&Directory,p:Pending,ct:&pke::Ciphertext,now:u64)->Result<[u8;32]>{need(p.scope==Scope::Aka,"wrong reply scope")?;let(u,k)=open_reply(p,ct,d.cn_key,now)?;self.uid=u;Ok(k)}
    pub fn complete_ho(&self,p:Pending,ct:&pke::Ciphertext,now:u64)->Result<[u8;32]>{need(p.scope==Scope::Ho&&self.uid.is_some(),"wrong reply scope")?;let pk=p.gnb_pk;let(_,k)=open_reply(p,ct,pk,now)?;Ok(k)}
}
/// Settlement extension: the paper's fixed signature is signed by CN, so the
/// sanitizer's abuse can only be traced using SANITIZED records in a fixed pair.
/// Verify records, detect exact duplicate/linked, reveal repeated sanitizer.
pub fn settle(d:&Directory,records:&[Broadcast],quota:usize)->Settlement{
    let mut out=Settlement::default();let mut accepted:Vec<&Broadcast>=Vec::new();
    for b in records{let Some(p)=d.slots.get(b.slot) else{out.invalid+=1;continue;};
        if !d.gnb_keys.contains(&b.gnb_pk)||!sig::verify(&b.gnb_pk,&broadcast_payload(b),&b.auth)||!sbs::verify(&p.signer,&p.sanitizer,&b.message,&b.signature){out.invalid+=1;continue;}
        if let Some(old)=accepted.iter().find(|r|r.slot==b.slot){
            if old.signature.bytes()==b.signature.bytes(){out.duplicates+=1;continue;}
            match sbs::trace(&p.signer,&p.sanitizer,&old.signature,&b.signature){TraceResult::Signer(pk) if pk==p.sanitizer.trs=>out.double_spends+=1,TraceResult::Invalid=>out.duplicates+=1,_=>out.invalid+=1};continue;
        }
        if out.accepted>=quota{out.invalid+=1;continue;}
        accepted.push(b);out.accepted+=1;
    }out
}
