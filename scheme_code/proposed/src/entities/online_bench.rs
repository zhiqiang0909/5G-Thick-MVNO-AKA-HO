//! One active UE, independent local trials, explicit BG18 offline/online split.
//! Background HO leaves are trusted benchmark fixtures, not issued credentials.
//! No synthetic leaf is used as the active UE's credential or witness.
use super::*;
use std::{io::Write, time::{Duration, Instant}};

pub const MAX_WARMUP: usize = 16;
pub const MAX_SAMPLES: usize = 255;
pub const HEADER: &str =
    "sample,operation,elapsed_ms,encoded_bytes,list_size,blocks,ho_credentials,active_users,merkle_depth,slots_per_gnb";
const NOW: u64 = 1_700_000_000;

#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub registry_size: usize,
    pub ho_credentials: usize, // total at HO, including the active UE
    pub samples: usize,
    pub warmup: usize,
}
impl Config {
    pub fn validate(self) -> Result<Self> {
        need((1..=(1usize << merkle::MAX_DEPTH)).contains(&self.registry_size), "registry size: 1..4096")?;
        need((1..=self.registry_size).contains(&self.ho_credentials), "HO credentials: 1..registry size")?;
        need((1..=MAX_SAMPLES).contains(&self.samples), "samples: 1..255")?;
        need(self.warmup <= MAX_WARMUP && self.samples + self.warmup <= 256, "warmup: 0..16; samples + warmup <= 256")?;
        Ok(self)
    }
    fn slots(self) -> usize { self.samples + self.warmup }
}

#[derive(Clone, Debug)]
struct Measurement {
    name: &'static str,
    elapsed: Duration,
    bytes: usize,
}
impl Measurement {
    fn new(name: &'static str, elapsed: Duration, bytes: usize) -> Self {
        Self { name, elapsed, bytes }
    }
}
fn measured<T>(scope:&'static str,f:impl FnOnce()->Result<T>)->Result<(T,Duration)>{
    crate::telemetry::scoped(scope,0,||{
        let start=Instant::now();
        let value=f()?;
        let elapsed=start.elapsed();
        crate::telemetry::record("handler","-",elapsed);
        Ok((value,elapsed))
    })
}

// Only the offline harness may restore a trial's trusted initial state.
// Each slot is still registered once and consumed once. The live protocol's
// anti-replay, credential verification and key-confirmation code is unchanged.
struct Harness {
    sim: Simulation,
    cfg: Config,
    background_tree: Tree,
    background_expiry: HashMap<Fr, u64>,
    background_uids: HashSet<Fr>,
    next_slot: usize,
    u_root: merkle::Root,
    g_root: merkle::Root,
}
impl Harness {
    fn new<R: RngCore + CryptoRng>(cfg: Config, rng: &mut R) -> Result<Self> {
        let cfg = cfg.validate()?;
        let t = Instant::now();
        let mut sim = crate::telemetry::scoped("Setup",0,||crate::telemetry::measure("setup","system",||
            Simulation::setup(cfg.registry_size,cfg.slots(),cfg.registry_size.max(2),rng)))?;
        eprintln!("offline system_setup_ms={:.6} registered_ue={} registered_gnb={} depth={}",
            t.elapsed().as_secs_f64()*1000.0, sim.directory.list_u.len(),
            sim.directory.list_g.len(), sim.directory.sok.depth);
        // All one-use SBS slots are prepared before any online timing.
        let t = Instant::now();
        for g in 0..sim.gnbs.len(){
            let scope=if g==0{"SR.gNB1"}else{"SR.gNB2"};
            for i in 0..sim.gnbs[g].slot_count(){
                crate::telemetry::scoped(scope,i+1,||crate::telemetry::measure("registration_slot","-",||
                    sim.register_slot(g,i,NOW,rng)))?;
            }
        }
        eprintln!("offline slot_registration_ms={:.6} slots_per_gnb={}",
            t.elapsed().as_secs_f64()*1000.0, cfg.slots());
        let t = Instant::now();
        let mut background_uids = HashSet::new();
        // Create N_HO-1 domain-correct leaves from other actually registered
        // UE keys. They are fixtures of the trusted directory, not outputs of
        // CN.issue, and no background UE performs an AKA or HO.
        for i in 1..cfg.ho_credentials {
            let u = &sim.ues[i];
            let c0 = sok::c0(u.pid, &sok::public_key(u.sk), fr_nonzero(rng));
            let uid = loop {
                let candidate = fr_nonzero(rng);
                if background_uids.insert(candidate) { break candidate; }
            };
            sim.directory.add_credential(uid, c0, NOW)?;
        }
        need(sim.directory.list_u.len() == cfg.registry_size, "wrong registered UE count")?;
        need(sim.directory.list_g.len() == 2, "wrong gNB count")?;
        need(sim.directory.list_ho.len() + 1 == cfg.ho_credentials, "wrong background credential count")?;
        need(sim.directory.expiry.len() == sim.directory.list_ho.len(), "background expiry mismatch")?;
        let u_root = sim.directory.list_u.root();
        let g_root = sim.directory.list_g.root();
        let background_tree = sim.directory.list_ho.clone();
        let background_expiry = sim.directory.expiry.clone();
        eprintln!("offline background_ms={:.6} background_ho_leaves={} ho_target={}",
            t.elapsed().as_secs_f64()*1000.0, background_tree.len(), cfg.ho_credentials);
        Ok(Self { sim, cfg, background_tree, background_expiry, background_uids,
            next_slot: 0, u_root, g_root })
    }

    fn run_trial<R: RngCore + CryptoRng>(&mut self, rng: &mut R) -> Result<Vec<Measurement>> {
        let slot = self.next_slot;
        need(slot < self.cfg.slots(), "no unused trial slot")?;
        let s = &mut self.sim;
        // Restore independent initial session state, not protocol code or keys.
        // Fixed logical clock for each isolated trial; fresh randomness in every
        // message, distinct SBS slots and distinct radio handle.
        s.directory.list_ho = self.background_tree.clone();
        s.directory.expiry = self.background_expiry.clone();
        s.cn.cache.clear();
        s.cn.issued = self.background_uids.clone();
        s.cn.issued_count = 0;
        for g in &mut s.gnbs { g.ia.clear(); g.ho.clear(); }
        s.ues[0].credential = None;
        s.ues[0].session = None;
        need(s.directory.list_u.root() == self.u_root && s.directory.list_g.root() == self.g_root, "static registry changed")?;
        need(s.directory.list_ho.len() + 1 == self.cfg.ho_credentials, "trial HO initial state")?;
        need(!s.gnbs[0].slots[slot].used && !s.gnbs[1].slots[slot].used, "slot already consumed")?;
        let ctx = slot as u64 + 1;
        let id = s.gnbs[0].id.clone();
        let id2 = s.gnbs[1].id.clone();

        // Actor-local preparation BEFORE the first live message. No M1/M2
        // transcript or future timestamp is supplied to these functions.
        let ((pre_i,pre_f,pre_cn),off_aka)=measured("AKA.offline",|| {
            Ok((crate::telemetry::measure("offline_actor","UE.I",||s.ues[0].offline_initial(&s.directory,rng))?,
                crate::telemetry::measure("offline_actor","gNB.F",||s.gnbs[0].offline_forward(&s.directory,ctx,slot,rng))?,crate::telemetry::measure("offline_actor","CN.issue",||s.cn.offline_issue(rng))))
        })?;
        eprintln!("offline_trial={} phase=AKA elapsed_ms={:.6}",slot+1,off_aka.as_secs_f64()*1000.0);
        // Time all live checks and message completions; no post-hoc subtraction.
        let (b, m1) = measured("IA.M1",|| s.gnbs[0].start_ia_inner(&s.directory, ctx, slot, NOW+1, Some(&pre_f), rng))?;
        let ((r, pending), m2) = measured("IA.M2",|| s.ues[0].prepare_ia_inner(&s.directory, &b, &id, NOW+1, Some(pre_i), rng))?;
        let (f, m3) = measured("IA.M3",|| s.gnbs[0].forward_inner(&s.directory, ctx, &r, NOW+2, Some(pre_f), rng))?;
        let (response, m4) = measured("IA.M4",|| s.cn.issue_inner(&mut s.directory, &f, NOW+3, Some(pre_cn), rng))?;
        let (payload, relay) = measured("IA.Relay",|| s.gnbs[0].relay(&s.directory, ctx, &response, NOW+3))?;
        let (kc, finish) = measured("IA.UEFinish",|| s.ues[0].finish_ia(&s.directory, pending, &payload, NOW+3, rng))?;
        let ((), confirm) = measured("IA.KeyConfirm",|| s.cn.confirm(&kc, NOW+3))?;
        need(s.cn.issued_count == 1 && s.cn.cache.len() == 1, "not exactly one new AKA")?;
        need(s.cn.confirmed_session_matches(&r.t(), &s.ues[0]), "AKA session key mismatch")?;
        need(s.directory.list_ho.len() == self.cfg.ho_credentials, "wrong HO occupancy after real issuance")?;
        let cred = s.ues[0].credential.as_ref().ok_or("active credential absent")?;
        need(s.directory.list_ho.contains(sok::ho_leaf(cred.uid, cred.c0)), "active credential not a directory member")?;
        need(s.ues[1..].iter().all(|u| u.credential.is_none() && u.session.is_none()), "background UE was activated")?;

        // Keep the credential issued by this AKA. Expiry synchronization is
        // outside HO timing, just as in the legacy protocol benchmark.
        s.directory.expire(NOW+10)?;
        need(s.directory.list_ho.len() == self.cfg.ho_credentials, "HO list expired unexpectedly")?;
        // The HO witness is available only AFTER real AKA credential issuance
        // and successful key confirmation, but before the next gNB challenge.
        let ((pre_h,pre_ack,pre_challenge),off_ho)=measured("HO.offline",|| {
            Ok((crate::telemetry::measure("offline_actor","UE.H",||s.ues[0].offline_handover(&s.directory,rng))?,
                crate::telemetry::measure("offline_actor","gNB.ACK",||s.gnbs[1].offline_ack(&s.directory,rng))?,crate::telemetry::measure("offline_actor","gNB.challenge",||s.gnbs[1].offline_ho_challenge(ctx,slot,rng))))
        })?;
        eprintln!("offline_trial={} phase=HO elapsed_ms={:.6}",slot+1,off_ho.as_secs_f64()*1000.0);
        let (invite, h1) = measured("HO.M1",|| s.gnbs[1].start_ho_inner(&s.directory, ctx, slot, NOW+10, Some(pre_challenge), rng))?;
        let ((reply, pending_ho), h2) = measured("HO.M2",|| s.ues[0].prepare_ho_inner(&s.directory, &invite, &id2, NOW+10, Some(pre_h), rng))?;
        let (ack, h3) = measured("HO.M3",|| s.gnbs[1].accept_ho_inner(&s.directory, ctx, &reply, NOW+11, Some(pre_ack), rng))?;
        let ((), hfinish) = measured("HO.UEFinish",|| s.ues[0].finish_ho(&s.directory, pending_ho, &ack, NOW+11))?;
        need(s.cn.issued_count == 1 && s.cn.cache.len() == 1, "unexpected CN activity in HO")?;
        need(s.directory.list_ho.len() == self.cfg.ho_credentials, "HO registry changed")?;
        need(s.gnbs[0].slots[slot].used && s.gnbs[1].slots[slot].used, "slot consumption missing")?;
        need(s.gnbs[1].ho.get(&ctx).map(|st| st.used).unwrap_or(false), "HO not accepted")?;
        // Settlement verification is a check only, excluded from every timing.
        let audit = s.audit(&[b.cert.clone(), invite.cert.clone()]);
        need(audit.accepted == 2 && audit.reused == 0 && audit.invalid == 0 && audit.duplicates == 0, "certificate audit failed")?;

        let b1=b.bytes().len(); let b2=r.bytes().len(); let b3=f.bytes().len();
        let b4=response.bytes().len(); let br=payload.bytes().len(); let bk=kc.bytes().len();
        let bh1=invite.bytes().len(); let bh2=reply.bytes().len(); let bh3=ack.bytes().len();
        let ia_ue=m2+finish; let ia_gnb=m1+m3+relay; let ia_cn=m4+confirm;
        let ho_ue=h2+hfinish; let ho_gnb=h1+h3;
        self.next_slot += 1;

        Ok(vec![
            Measurement::new("IA.M1",m1,b1),
            Measurement::new("IA.M2",m2,b2),
            Measurement::new("IA.M3",m3,b3),
            Measurement::new("IA.M4",m4,b4),
            Measurement::new("IA.Relay",relay,br),
            Measurement::new("IA.UEFinish",finish,bk),
            Measurement::new("IA.KeyConfirm",confirm,0),
            Measurement::new("AKA.M1-M4.Total",m1+m2+m3+m4,b1+b2+b3+b4),
            Measurement::new("AKA.UE.Total",ia_ue,b2+bk),
            Measurement::new("AKA.gNB.Total",ia_gnb,b1+b3+br),
            Measurement::new("AKA.CN.Total",ia_cn,b4),
            Measurement::new("Proposed.AKA",ia_ue+ia_gnb+ia_cn,b1+b2+b3+b4+br+bk),
            Measurement::new("HO.M1",h1,bh1),
            Measurement::new("HO.M2",h2,bh2),
            Measurement::new("HO.M3",h3,bh3),
            Measurement::new("HO.UEFinish",hfinish,0),
            Measurement::new("HO.M1-M3.Total",h1+h2+h3,bh1+bh2+bh3),
            Measurement::new("HO.UE.Total",ho_ue,bh2),
            Measurement::new("HO.gNB.Total",ho_gnb,bh1+bh3),
            Measurement::new("Proposed.HO",ho_ue+ho_gnb,bh1+bh2+bh3),
        ])
    }
}

/// Emits only fully verified trials; warm-up is never emitted. The wrapper
/// validates sample counts and additive identities before publishing results.
pub fn run<R: RngCore + CryptoRng, W: Write>(cfg: Config, rng: &mut R, mut out: W) -> Result<()> {
    eprintln!("timing_mode=offline-online-v2 scheme=Proposed context_bound=true sbs=unchanged-online");
    let _capture=crate::telemetry::Capture::begin();
    eprintln!("detail_schema=detail_v1 unit=ns");
    let mut harness = Harness::new(cfg, rng)?;
    crate::telemetry::flush();
    writeln!(out, "{HEADER}").map_err(|_|"CSV header write")?;
    for k in 0..cfg.slots() {
        crate::telemetry::trial(k+1);
        let rows = harness.run_trial(rng)?;
        crate::telemetry::flush();
        if k < cfg.warmup {
            eprintln!("warmup {}/{} verified (not recorded)", k+1, cfg.warmup);
            continue;
        }
        let sample = k-cfg.warmup+1;
        for r in rows {
            writeln!(out, "{sample},{},{:.9},{},{},{},{},1,{},{}",
                r.name, r.elapsed.as_secs_f64()*1000.0, r.bytes, cfg.registry_size,
                BLOCKS, cfg.ho_credentials, harness.sim.directory.sok.depth, cfg.slots())
                .map_err(|_|"CSV row write")?;
        }
        out.flush().map_err(|_|"CSV flush")?;
        eprintln!("sample {sample}/{} verified (AKA + HO)", cfg.samples);
    }
    need(harness.next_slot == cfg.slots(), "trial count mismatch")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn configuration_bounds() {
        let c = Config { registry_size:128, ho_credentials:128, samples:30, warmup:1 };
        assert!(c.validate().is_ok());
        assert!(Config {registry_size:1,ho_credentials:1,..c}.validate().is_ok());
        assert!(Config {registry_size:4096,ho_credentials:4096,..c}.validate().is_ok());
        assert!(Config {registry_size:0,..c}.validate().is_err());
        assert!(Config {ho_credentials:129,..c}.validate().is_err());
        assert!(Config {ho_credentials:0,..c}.validate().is_err());
        assert!(Config {samples:0,..c}.validate().is_err());
        assert!(Config {samples:255,warmup:2,..c}.validate().is_err());
    }
    #[test]
    fn three_registered_one_active_two_measured_trials() {
        // Non-power-of-two N exercises true occupancy vs padded capacity.
        let mut rng=StdRng::seed_from_u64(0x20261204);
        let c=Config{registry_size:3,ho_credentials:3,samples:2,warmup:1};
        let mut out=Vec::new();
        run(c,&mut rng,&mut out).unwrap();
        let text=String::from_utf8(out).unwrap();
        let rows:Vec<_>=text.lines().skip(1).collect();
        assert_eq!(rows.len(),40);
        for (i,row) in rows.iter().enumerate() {
            let col:Vec<_>=row.split(',').collect();
            assert_eq!(col.len(),10);
            assert_eq!(col[0].parse::<usize>().unwrap(),i/20+1);
            assert_eq!(&col[4..], &["3","3","3","1","2","3"]);
        }
    }
}

#[cfg(test)]
mod offline_state_tests {
    use super::*;
    use rand::{SeedableRng,rngs::StdRng};
    #[test]
    fn offline_credential_snapshot_and_ho_challenge_fail_closed(){
        let mut rng=StdRng::seed_from_u64(8882);
        let cfg=Config{registry_size:2,ho_credentials:2,samples:2,warmup:0};
        let mut h=Harness::new(cfg,&mut rng).unwrap();
        h.run_trial(&mut rng).unwrap();
        let s=&mut h.sim;
        let credential=s.ues[0].credential.clone().unwrap();
        let pre=s.ues[0].offline_handover(&s.directory,&mut rng).unwrap();
        let challenge=s.gnbs[1].offline_ho_challenge(99,1,&mut rng);
        assert!(s.gnbs[1].start_ho_inner(&s.directory,100,1,NOW+10,Some(challenge),&mut rng).is_err());
        assert!(!s.gnbs[1].slots[1].used);
        let challenge=s.gnbs[1].offline_ho_challenge(99,1,&mut rng);
        let m=s.gnbs[1].start_ho_inner(&s.directory,99,1,NOW+10,Some(challenge),&mut rng).unwrap();
        let id=s.gnbs[1].id.clone();
        s.ues[0].credential.as_mut().unwrap().ru+=Fr::from(1u64);
        assert!(s.ues[0].prepare_ho_inner(&s.directory,&m,&id,NOW+10,Some(pre),&mut rng).is_err());
        s.ues[0].credential=Some(credential);
        let pre=s.ues[0].offline_handover(&s.directory,&mut rng).unwrap();
        s.revoke_ue(0).unwrap();
        assert!(s.ues[0].prepare_ho_inner(&s.directory,&m,&id,NOW+10,Some(pre),&mut rng).is_err());
        assert!(!s.gnbs[1].ho.get(&99).unwrap().used);
    }
    #[test]
    fn uid_preparation_does_not_issue_and_stale_candidate_rejected(){
        let mut rng=StdRng::seed_from_u64(8883);
        let cfg=Config{registry_size:2,ho_credentials:1,samples:1,warmup:0};
        let mut h=Harness::new(cfg,&mut rng).unwrap();
        let s=&mut h.sim;
        let pre=s.cn.offline_issue(&mut rng);
        assert_eq!(s.cn.issued_count,0);
        assert_eq!(s.directory.list_ho.len(),0);
        let id=s.gnbs[0].id.clone();
        let b=s.gnbs[0].start_ia(&s.directory,1,0,NOW+1,&mut rng).unwrap();
        let (r,_)=s.ues[0].prepare_ia(&s.directory,&b,&id,NOW+1,&mut rng).unwrap();
        let f=s.gnbs[0].forward(&s.directory,1,&r,NOW+2,&mut rng).unwrap();
        s.cn.issued.insert(pre.uid);
        assert!(s.cn.issue_inner(&mut s.directory,&f,NOW+3,Some(pre),&mut rng).is_err());
        assert_eq!(s.cn.issued_count,0);assert!(s.cn.cache.is_empty());
        assert_eq!(s.directory.list_ho.len(),0);
    }
}
