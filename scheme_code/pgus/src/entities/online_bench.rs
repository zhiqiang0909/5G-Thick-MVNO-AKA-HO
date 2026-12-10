//! Paper-aligned PGUS baseline: CCS 2024 Fig. 2, Fig. 4, Sec. 8.2.1.
//! Single-host benchmark with a trusted public-key directory. No additional
//! on-wire challenge, broadcast signature, session seed or AKA gNB ZKP check.
//! SBS implementation unchanged; all live Sanit and Verify calls are timed.
use crate::{Fr,Result,sbs,sig,pke,zk,trs::TraceResult,util::{need,ser,fr_nonzero,frame}};
use curve25519_dalek::ristretto::RistrettoPoint;
use ark_ff::Zero;
use ark_serialize::CanonicalDeserialize;
use rand::{RngCore,CryptoRng};
use std::{io::Write,time::{Instant,Duration}};
use zeroize::Zeroizing;

pub const MAX_SAMPLES:usize=1000;
pub const MAX_WARMUP:usize=100;
pub const HEADER:&str="sample,operation,elapsed_ms,encoded_bytes,list_size,blocks,ho_credentials,active_users,merkle_depth,slots_per_gnb";
const BLOCKS:usize=2;
const NOW:u64=1_700_000_000;
const WINDOW:u64=30;
const AKA_INFO:&[u8]=b"PGUS/paper/AKA/reply";
const HO_INFO:&[u8]=b"PGUS/paper/HO/reply";

#[derive(Clone,Copy,Debug)]
pub struct Config {pub registry_size:usize,pub ho_credentials:usize,pub samples:usize,pub warmup:usize}
impl Config {
    pub fn validate(self)->Result<Self>{
        need((1..=(1usize<<zk::MAX_DEPTH)).contains(&self.registry_size),"registry size: 1..4096")?;
        need((1..=self.registry_size).contains(&self.ho_credentials),"HO count")?;
        need((1..=MAX_SAMPLES).contains(&self.samples)&&self.warmup<=MAX_WARMUP,"sample/warmup count")?;
        Ok(self)
    }
    fn slots(self)->usize{self.samples+self.warmup}
}
fn timed<T>(scope:&'static str,f:impl FnOnce()->Result<T>)->Result<(T,Duration)>{
    crate::telemetry::scoped(scope,0,||{
        let start=Instant::now();
        let value=f()?;
        let elapsed=start.elapsed();
        crate::telemetry::record("handler","-",elapsed);
        Ok((value,elapsed))
    })
}
fn fresh(t:u64,now:u64)->bool{t.abs_diff(now)<=WINDOW}
fn read_uid(b:&[u8])->Result<Fr>{
    let mut s=b;
    let u=Fr::deserialize_compressed(&mut s).map_err(|_|"invalid UID")?;
    need(s.is_empty()&&!u.is_zero(),"invalid UID encoding")?;
    Ok(u)
}

// Exactly the abstract fields in Figures 2 and 4. Length-delimited encoding
// is a concrete implementation choice. Verification keys are trusted local
// inputs, not additional fields in M1, M2 or M3.
struct M1 {certificate:sbs::Message,signature:sbs::SbsSignature}
#[derive(Clone)]
struct Core {proof:zk::paper::MembershipProof,com:Fr,epk:pke::PublicKey}
impl Core {
    fn signed_message(&self,tau:u64)->Vec<u8>{
        frame(b"PGUS/paper/request",&[&self.proof.bytes(),&ser(&self.com),&self.epk,&tau.to_le_bytes()])
    }
}
struct M2 {core:Core,tau:u64,signature:sig::Signature}
struct M3 {core:Core,tau:u64,signature:sig::Signature}

struct Slot {
    key:sbs::SanitizerKeys,
    fixed_message:sbs::Message,
    fixed_signature:sbs::SbsSignature,
    used:bool,
}
impl Slot {
    fn provision<R:RngCore+CryptoRng>(signer:&sbs::SignerKeys,id:&[u8],rng:&mut R)->Result<Self>{
        let key=sbs::SanitizerKeys::keygen(rng);
        let fixed_message=vec![id.to_vec(),NOW.to_le_bytes().to_vec()];
        // MNO's trusted certificate provisioning, using the common SBS API.
        let (dt,st)=sbs::extract(&signer.public,&key.public,&fixed_message,&[false,true],rng)?;
        let inner=sbs::sign_inner(signer,&key.public,&dt,rng)?;
        let fixed_signature=sbs::derive(st,inner);
        need(crate::telemetry::measure("primitive","SBS.Verify",||sbs::verify(&signer.public,&key.public,&fixed_message,&fixed_signature)),"fixed certificate invalid")?;
        Ok(Self{key,fixed_message,fixed_signature,used:false})
    }
    fn m1<R:RngCore+CryptoRng>(&mut self,signer:&sbs::SignerPublic,now:u64,rng:&mut R)->Result<M1>{
        need(!self.used,"SBS slot already consumed")?;
        let (certificate,signature)=crate::telemetry::measure("primitive","SBS.Sanit",||sbs::sanit(signer,&self.key,&self.fixed_message,
            &vec![(1,now.to_le_bytes().to_vec())],&self.fixed_signature,rng))?;
        self.used=true;
        Ok(M1{certificate,signature})
    }
    fn check_trace(&self,signer:&sbs::SignerPublic,m:&M1)->Result<()>{
        need(sbs::trace(signer,&self.key.public,&self.fixed_signature,&m.signature)==TraceResult::Independent,
             "SBS independent trace check")
    }
}

#[derive(Clone,Copy,PartialEq,Eq)]
enum Scope {Aka,Ho}
struct Ue {pid:Fr,sign:sig::KeyPair,uid:Option<Fr>}
struct Gnb {id:Vec<u8>,sign:sig::KeyPair,slots:Vec<Slot>}
struct PreparedRequest {
    scope:Scope,
    owner:[u8;32],
    key:pke::KeyPair,
    membership:zk::paper::Prepared,
    signature:sig::PreparedSignature,
}
struct Pending {
    scope:Scope,key:pke::KeyPair,
    // Figure 4 echoes sigma in the encrypted ACK. Keep the exact sent
    // signature and signed input for the UE's integrity check.
    sent_signature:Option<[u8;64]>,
}
impl Ue {
    fn identity(&self,scope:Scope)->Result<Fr>{
        match scope {Scope::Aka=>Ok(self.pid),Scope::Ho=>self.uid.ok_or("HO requires issued UID")}
    }
    fn offline<R:RngCore+CryptoRng>(&self,p:&zk::paper::Params,scope:Scope,list:&zk::MerkleTree,rng:&mut R)->Result<PreparedRequest>{
        let expected=match scope {Scope::Aka=>zk::Domain::Pid,Scope::Ho=>zk::Domain::Uid};
        need(list.snapshot().domain==expected,"wrong paper list domain")?;
        let id=self.identity(scope)?;
        let key=pke::KeyPair::keygen(rng);
        let membership=p.prepare(list,id,rng)?;
        let signature=self.sign.prepare_sign(rng);
        Ok(PreparedRequest{scope,owner:self.sign.pk.compress().to_bytes(),key,membership,signature})
    }
    // Online M2: there is no prover invocation here or in any called helper.
    fn request(&self,p:&zk::paper::Params,list:&zk::MerkleTree,scope:Scope,
        m:&M1,expected_id:&[u8],signer:&sbs::SignerPublic,san:&sbs::SanitizerPublic,
        now:u64,pre:PreparedRequest)->Result<(M2,Pending)>{
        need(m.certificate.len()==BLOCKS&&m.certificate[0].as_slice()==expected_id
            &&m.certificate[1].len()==8,"M1 certificate ID/shape")?;
        let tau=u64::from_le_bytes(m.certificate[1].as_slice().try_into().map_err(|_|"certificate timestamp")?);
        need(fresh(tau,now),"M1 certificate stale")?;
        need(crate::telemetry::measure("primitive","SBS.Verify",||sbs::verify(signer,san,&m.certificate,&m.signature)),"M1 SBS invalid")?;
        need(pre.scope==scope&&pre.owner==self.sign.pk.compress().to_bytes(),"foreign paper request preparation")?;
        let (com,proof)=p.consume(list.snapshot(),self.identity(scope)?,pre.membership)?;
        let core=Core{proof,com,epk:pre.key.pk};
        let message=core.signed_message(now);
        let signature=self.sign.finish_sign(&message,pre.signature)?;
        let sent_signature=if scope==Scope::Ho{Some(signature.bytes())}else{None};
        let pending=Pending{scope,key:pre.key,sent_signature};
        Ok((M2{core,tau:now,signature},pending))
    }
    fn finish_aka(&mut self,cn:&RistrettoPoint,p:Pending,c:&pke::Ciphertext,now:u64)->Result<Fr>{
        need(p.scope==Scope::Aka,"wrong AKA reply scope")?;
        let body=Zeroizing::new(p.key.decrypt(AKA_INFO,b"",c)?);
        need(body.len()==64+32+8,"M4 plaintext shape")?;
        let signature=sig::Signature::parse(&body[..64]).ok_or("M4 signature encoding")?;
        let uid=read_uid(&body[64..96])?;
        let tau=u64::from_le_bytes(body[96..104].try_into().map_err(|_|"M4 timestamp")?);
        need(fresh(tau,now)&&sig::verify(cn,&credential_message(uid,tau),&signature),"M4 credential invalid")?;
        self.uid=Some(uid);Ok(uid)
    }
    fn finish_ho(&self,p:Pending,c:&pke::Ciphertext)->Result<()>{
        need(p.scope==Scope::Ho&&self.uid.is_some(),"wrong HO reply scope")?;
        let body=Zeroizing::new(p.key.decrypt(HO_INFO,b"",c)?);
        need(body.len()==3+64&&&body[..3]==b"ACK","M3HO ACK shape")?;
        // The paper does not specify a new gNB Sign call. Check the
        // exact echoed UE signature, already generated by this UE.
        // HPKE Base is not sender authentication; this echo is not
        // a fresh gNB proof of possession or authenticated ACK.
        let expected=p.sent_signature.ok_or("missing HO signature")?;
        need(&body[3..]==expected.as_slice(),"M3HO echoed sigma invalid")
    }
}
fn check_m2(r:&M2,pk:&RistrettoPoint,now:u64)->Result<()>{
    need(fresh(r.tau,now)&&sig::verify(pk,&r.core.signed_message(r.tau),&r.signature),"M2 signature/time invalid")
}
impl Gnb {
    // Figure 2: verify UE signature, then sign the core with tau3.
    // No Groth16 verification at the gNB in AKA.
    fn forward(&self,r:&M2,ue_pk:&RistrettoPoint,now:u64,pre:sig::PreparedSignature)->Result<M3>{
        check_m2(r,ue_pk,now)?;
        let signature=self.sign.finish_sign(&r.core.signed_message(now),pre)?;
        Ok(M3{core:r.core.clone(),tau:now,signature})
    }
    // Figure 4: both signature and UID membership verification are online.
    fn acknowledge<R:RngCore+CryptoRng>(&self,p:&zk::paper::Params,root:zk::Root,r:&M2,
        ue_pk:&RistrettoPoint,now:u64,rng:&mut R)->Result<pke::Ciphertext>{
        check_m2(r,ue_pk,now)?;
        need(root.domain==zk::Domain::Uid&&p.verify(root,r.core.com,&r.core.proof),"HO membership proof invalid")?;
        let mut body=Zeroizing::new(b"ACK".to_vec());
        body.extend_from_slice(&r.signature.bytes());
        pke::encrypt(&r.core.epk,HO_INFO,b"",&body[..],rng)
    }
}
fn credential_message(uid:Fr,tau:u64)->Vec<u8>{
    frame(b"PGUS/paper/credential",&[&ser(&uid),&tau.to_le_bytes()])
}
struct PreparedIssue {uid:zk::PreparedIdentity,signature:sig::PreparedSignature}
struct Cn {sign:sig::KeyPair,uids:zk::MerkleTree}
impl Cn {
    fn offline<R:RngCore+CryptoRng>(&self,rng:&mut R)->PreparedIssue{
        let uid=loop{let u=self.uids.prepare_identity(fr_nonzero(rng));if self.uids.available(&u){break u;}};
        PreparedIssue{uid,signature:self.sign.prepare_sign(rng)}
    }
    // Figure 2: CN alone verifies AKA membership. All issuance checks,
    // final signature, encryption and tree update remain online.
    fn issue<R:RngCore+CryptoRng>(&mut self,p:&zk::paper::Params,root:zk::Root,m:&M3,
        gnb_pk:&RistrettoPoint,now:u64,pre:PreparedIssue,rng:&mut R)->Result<pke::Ciphertext>{
        need(fresh(m.tau,now)&&sig::verify(gnb_pk,&m.core.signed_message(m.tau),&m.signature),"M3 signature/time invalid")?;
        need(root.domain==zk::Domain::Pid&&p.verify(root,m.core.com,&m.core.proof),"AKA membership proof invalid")?;
        need(self.uids.available(&pre.uid),"stale UID candidate")?;
        let uid=pre.uid.id();
        let sigma=self.sign.finish_sign(&credential_message(uid,now),pre.signature)?;
        let mut body=Zeroizing::new(sigma.bytes().to_vec());
        body.extend_from_slice(&ser(&uid));body.extend_from_slice(&now.to_le_bytes());
        let ct=pke::encrypt(&m.core.epk,AKA_INFO,b"",&body[..],rng)?;
        self.uids.insert_prepared(pre.uid)?;
        Ok(ct)
    }
}
struct Harness {
    cfg:Config,params:zk::paper::Params,signer:sbs::SignerPublic,
    reg:zk::MerkleTree,background:zk::MerkleTree,
    ues:Vec<Ue>,gnbs:Vec<Gnb>,cn:Cn,next:usize,depth:usize,
}
impl Harness {
    fn new<R:RngCore+CryptoRng>(cfg:Config,rng:&mut R)->Result<Self>{
        let cfg=cfg.validate()?;
        let t=Instant::now();
        let depth=zk::depth_for(cfg.registry_size)?;
        let params=zk::paper::Params::setup(depth,rng)?;
        let mut reg=zk::MerkleTree::new(zk::Domain::Pid,depth)?;
        let mut ues=Vec::new();
        for _ in 0..cfg.registry_size{
            let pid=loop{let x=fr_nonzero(rng);if reg.path(x).is_err(){break x;}};
            reg.insert(pid)?;
            ues.push(Ue{pid,sign:sig::KeyPair::keygen(rng),uid:None});
        }
        let mut background=zk::MerkleTree::new(zk::Domain::Uid,depth)?;
        for _ in 1..cfg.ho_credentials{
            let uid=loop{let x=fr_nonzero(rng);if background.path(x).is_err(){break x;}};
            background.insert(uid)?;
        }
        let cn=Cn{sign:sig::KeyPair::keygen(rng),uids:background.clone()};
        let signer=sbs::SignerKeys::keygen(BLOCKS,rng)?;
        let elapsed=t.elapsed();crate::telemetry::record("setup","system",elapsed);
        eprintln!("offline system_setup_ms={:.6}",elapsed.as_secs_f64()*1000.0);
        let t=Instant::now();
        let mut gnbs=Vec::new();
        for i in 0..2 {
            let id=format!("gNB-{:03}",i+1).into_bytes();
            let sign=sig::KeyPair::keygen(rng);
            let mut slots=Vec::new();
            for j in 0..cfg.slots(){
                let scope=if i==0{"SR.gNB1"}else{"SR.gNB2"};
                slots.push(crate::telemetry::scoped(scope,j+1,||crate::telemetry::measure("registration_slot","-",||
                    Slot::provision(&signer,&id,rng)))?);
            }
            gnbs.push(Gnb{id,sign,slots});
        }
        eprintln!("offline slot_registration_ms={:.6} slots_per_gnb={}",t.elapsed().as_secs_f64()*1000.0,cfg.slots());
        Ok(Self{cfg,params,signer:signer.public,reg,background,ues,gnbs,cn,next:0,depth})
    }
    fn trial<R:RngCore+CryptoRng>(&mut self,rng:&mut R)->Result<Vec<(&'static str,Duration)>>{
        let slot=self.next;
        need(slot<self.cfg.slots(),"trial slot exhausted")?;
        self.cn.uids=self.background.clone();
        self.ues[0].uid=None;
        // Public keys are assumed known from a trusted provisioned context,
        // as in the paper's Verify(spk,...) calls, not sent in protocol fields.
        // Local key selection and fixture distribution are outside timing.
        let ue_pk=self.ues[0].sign.pk;
        let cn_pk=self.cn.sign.pk;
        let gnb_pk=self.gnbs[0].sign.pk;
        let san1=self.gnbs[0].slots[slot].key.public.clone();
        let san2=self.gnbs[1].slots[slot].key.public.clone();
        let id1=self.gnbs[0].id.clone();let id2=self.gnbs[1].id.clone();
        let ((pre_ue,pre_forward,pre_cn),off_aka)=timed("AKA.offline",||Ok((
            crate::telemetry::measure("offline_actor","UE.AKA-ZKP",||self.ues[0].offline(&self.params,Scope::Aka,&self.reg,rng))?,
            crate::telemetry::measure("offline_actor","gNB.forward",||self.gnbs[0].sign.prepare_sign(rng)),
            crate::telemetry::measure("offline_actor","CN.issue",||self.cn.offline(rng)))))?;
        eprintln!("offline_trial={} phase=AKA elapsed_ms={:.6}",slot+1,off_aka.as_secs_f64()*1000.0);
        let (b,m1)=timed("IA.M1",||self.gnbs[0].slots[slot].m1(&self.signer,NOW+1,rng))?;
        let ((r,pending),m2)=timed("IA.M2",||self.ues[0].request(&self.params,&self.reg,Scope::Aka,&b,&id1,
            &self.signer,&san1,NOW+1,pre_ue))?;
        let (f,m3)=timed("IA.M3",||self.gnbs[0].forward(&r,&ue_pk,NOW+2,pre_forward))?;
        let (response,m4)=timed("IA.M4",||self.cn.issue(&self.params,self.reg.snapshot(),&f,&gnb_pk,NOW+3,pre_cn,rng))?;
        let (uid,finish)=timed("IA.UEFinish",||self.ues[0].finish_aka(&cn_pk,pending,&response,NOW+3))?;
        need(self.cn.uids.len()==self.cfg.ho_credentials&&self.cn.uids.path(uid).is_ok()
            &&self.background.path(uid).is_err(),"real AKA UID not issued")?;
        need(self.ues[1..].iter().all(|u|u.uid.is_none()),"inactive UE was used")?;
        self.gnbs[0].slots[slot].check_trace(&self.signer,&b)?;

        // Distribute the actual list containing the real newly issued UID.
        // Background entries are trusted fixtures, as in Proposed V2.
        let list=self.cn.uids.clone();
        let root=list.snapshot();
        let (pre_ho,off_ho)=timed("HO.offline",||crate::telemetry::measure("offline_actor","UE.HO-ZKP",||self.ues[0].offline(&self.params,Scope::Ho,&list,rng)))?;
        eprintln!("offline_trial={} phase=HO elapsed_ms={:.6}",slot+1,off_ho.as_secs_f64()*1000.0);
        let (invite,h1)=timed("HO.M1",||self.gnbs[1].slots[slot].m1(&self.signer,NOW+10,rng))?;
        let ((request,pending),h2)=timed("HO.M2",||self.ues[0].request(&self.params,&list,Scope::Ho,&invite,&id2,
            &self.signer,&san2,NOW+10,pre_ho))?;
        let (ack,h3)=timed("HO.M3",||self.gnbs[1].acknowledge(&self.params,root,&request,&ue_pk,NOW+11,rng))?;
        let ((),hfinish)=timed("HO.UEFinish",||self.ues[0].finish_ho(pending,&ack))?;
        need(self.cn.uids.snapshot()==root&&self.gnbs.iter().all(|g|g.slots[slot].used),"HO state or slot invariant")?;
        self.gnbs[1].slots[slot].check_trace(&self.signer,&invite)?;

        let ia_ue=m2+finish;let ia_gnb=m1+m3;let ia_cn=m4;
        let ho_ue=h2+hfinish;let ho_gnb=h1+h3;
        let aka=ia_ue+ia_gnb+ia_cn;let ho=ho_ue+ho_gnb;
        self.next+=1;
        Ok(vec![("IA.M1",m1),("IA.M2",m2),("IA.M3",m3),("IA.M4",m4),
            ("IA.UEFinish",finish),("AKA.M1-M4.Total",m1+m2+m3+m4),
            ("AKA.UE.Total",ia_ue),("AKA.gNB.Total",ia_gnb),("AKA.CN.Total",ia_cn),("PGUS-AKA",aka),
            ("HO.M1",h1),("HO.M2",h2),("HO.M3",h3),("HO.UEFinish",hfinish),
            ("HO.M1-M3.Total",h1+h2+h3),("HO.UE.Total",ho_ue),("HO.gNB.Total",ho_gnb),
            ("PGUS-HO",ho),("Protocol.Total",aka+ho)])
    }
}
pub fn run<R:RngCore+CryptoRng,W:Write>(cfg:Config,rng:&mut R,mut out:W)->Result<()>{
    eprintln!("timing_mode=paper-baseline-v3 scheme=PGUS context_bound=false sbs=unchanged-online");
    let _capture=crate::telemetry::Capture::begin();
    eprintln!("detail_schema=detail_v1 unit=ns");
    let mut h=Harness::new(cfg,rng)?;
    crate::telemetry::flush();
    writeln!(out,"{HEADER}").map_err(|_|"CSV header")?;
    for k in 0..cfg.slots(){
        crate::telemetry::trial(k+1);
        let rows=h.trial(rng)?;
        crate::telemetry::flush();
        if k<cfg.warmup{eprintln!("warmup {}/{} verified (not recorded)",k+1,cfg.warmup);continue;}
        let sample=k-cfg.warmup+1;
        for (name,t) in rows{
            writeln!(out,"{sample},{name},{:.6},0,{},{},{},1,{},{}",
                t.as_secs_f64()*1000.0,cfg.registry_size,BLOCKS,cfg.ho_credentials,h.depth,cfg.slots())
                .map_err(|_|"CSV row")?;
        }
        out.flush().map_err(|_|"CSV flush")?;
        eprintln!("sample {sample}/{} verified (AKA + HO)",cfg.samples);
    }
    need(h.next==cfg.slots(),"incomplete trials")
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng,rngs::StdRng};
    #[test]
    fn paper_protocol_one_ue_non_power_of_two_and_single_use(){
        let mut rng=StdRng::seed_from_u64(503);
        let cfg=Config{registry_size:3,ho_credentials:3,samples:2,warmup:1};
        let mut out=Vec::new();
        run(cfg,&mut rng,&mut out).unwrap();
        let text=String::from_utf8(out).unwrap();
        let rows:Vec<_>=text.lines().skip(1).collect();
        assert_eq!(rows.len(),38);
        for (i,r) in rows.iter().enumerate(){
            let c:Vec<_>=r.split(',').collect();
            assert_eq!(c[0].parse::<usize>().unwrap(),i/19+1);
            assert_eq!(&c[4..],&["3","2","3","1","2","3"]);
        }
    }
    #[test]
    fn proof_is_offline_but_online_signature_checks_and_current_root_are_real(){
        let mut rng=StdRng::seed_from_u64(504);
        let cfg=Config{registry_size:2,ho_credentials:1,samples:1,warmup:0};
        let mut h=Harness::new(cfg,&mut rng).unwrap();
        let ue=&h.ues[0];
        let pre=ue.offline(&h.params,Scope::Aka,&h.reg,&mut rng).unwrap();
        let pk=h.gnbs[0].slots[0].key.public.clone();
        let m=h.gnbs[0].slots[0].m1(&h.signer,NOW+1,&mut rng).unwrap();
        let (mut r,_)=ue.request(&h.params,&h.reg,Scope::Aka,&m,&h.gnbs[0].id,&h.signer,&pk,NOW+1,pre).unwrap();
        r.tau+=1;
        assert!(h.gnbs[0].forward(&r,&ue.sign.pk,NOW+2,h.gnbs[0].sign.prepare_sign(&mut rng)).is_err());
        r.tau-=1;
        let f=h.gnbs[0].forward(&r,&ue.sign.pk,NOW+2,h.gnbs[0].sign.prepare_sign(&mut rng)).unwrap();
        let pre=h.cn.offline(&mut rng);
        let mut bad=f;
        bad.core.com+=Fr::from(1u64);
        // Re-sign the bad commitment as a legitimate gNB: CN must still reject ZKP.
        bad.signature=h.gnbs[0].sign.sign(&bad.core.signed_message(bad.tau),&mut rng);
        assert!(h.cn.issue(&h.params,h.reg.snapshot(),&bad,&h.gnbs[0].sign.pk,NOW+3,pre,&mut rng).is_err());
        assert_eq!(h.cn.uids.len(),0);
        assert!(h.gnbs[0].slots[0].m1(&h.signer,NOW+2,&mut rng).is_err());
    }
}
