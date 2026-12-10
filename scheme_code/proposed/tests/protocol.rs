//! Full Rust integration tests. All run real SoK, SBS, DH, signatures and AEAD.
//! A single setup is reused within this test to keep VM cost manageable.
use proposed_scheme::{Fr,entities::{Simulation,CREDENTIAL_LIFETIME},sok::{self,Scalar}};
use ark_ff::One;
use rand::{SeedableRng,rngs::StdRng};
#[test]fn proposed_scheme_success_and_adversarial_cases(){
    let mut rng=StdRng::seed_from_u64(2026);let now=1_700_000_000;let mut s=Simulation::setup(2,5,4,&mut rng).unwrap();
    // Explicit registration replay + transcript tampering before acceptance.
    let (m,p)=s.gnbs[0].registration(&s.directory,0,now,&mut rng).unwrap();let mut bad=m.clone();bad.com+=Fr::one();assert!(s.cn.register(&s.directory,&bad,&mut rng).is_err());
    let inner=s.cn.register(&s.directory,&m,&mut rng).unwrap();assert!(s.cn.register(&s.directory,&m,&mut rng).is_err());s.gnbs[0].finish_registration(&s.directory,p,inner).unwrap();
    for i in 1..5{s.register_slot(0,i,now,&mut rng).unwrap();}for i in 0..5{s.register_slot(1,i,now,&mut rng).unwrap();}
    let b=s.gnbs[0].start_ia(&s.directory,1,0,now+1,&mut rng).unwrap();let other=s.gnbs[1].start_ia(&s.directory,2,0,now+1,&mut rng).unwrap();let id=s.gnbs[0].id.clone();let id2=s.gnbs[1].id.clone();
    assert!(s.ues[0].prepare_ia(&s.directory,&b,&id2,now+1,&mut rng).is_err());let mut bad=b.clone();bad.rg+=Fr::one();assert!(s.ues[0].prepare_ia(&s.directory,&bad,&id,now+1,&mut rng).is_err());
    let mut reused_rng=StdRng::seed_from_u64(9090);let(r,p)=s.ues[0].prepare_ia(&s.directory,&b,&id,now+1,&mut reused_rng).unwrap();assert!(s.gnbs[1].forward(&s.directory,2,&r,now+2,&mut rng).is_err());
    let mut bad=r.clone();bad.x=sok::public_key(Scalar::from(123u64));assert!(s.gnbs[0].forward(&s.directory,1,&bad,now+2,&mut rng).is_err());
    let mut bad=r.clone();bad.bg=other.bg;assert!(s.gnbs[1].forward(&s.directory,2,&bad,now+2,&mut rng).is_err());
    let mut bad=r.clone();bad.tau2+=1;assert!(s.gnbs[0].forward(&s.directory,1,&bad,now+2,&mut rng).is_err());
    let f=s.gnbs[0].forward(&s.directory,1,&r,now+2,&mut rng).unwrap();assert!(s.gnbs[0].forward(&s.directory,1,&r,now+2,&mut rng).is_err());assert_eq!(s.gnbs[0].retry_forward(1).unwrap().bytes(),f.bytes());
    let mut bad=f.clone();bad.tau3+=1;assert!(s.cn.issue(&mut s.directory,&bad,now+3,&mut rng).is_err());assert_eq!(s.cn.issued_count,0);
    let response=s.cn.issue(&mut s.directory,&f,now+3,&mut rng).unwrap();let repeated=s.cn.issue(&mut s.directory,&f,now+4,&mut rng).unwrap();assert_eq!(response.bytes(),repeated.bytes());assert_eq!(s.cn.issued_count,1);assert_eq!(s.directory.list_ho.len(),1);
    // Two otherwise valid sessions deliberately reuse the DH exponent X.
    let b_conf=s.gnbs[0].start_ia(&s.directory,8,3,now+4,&mut rng).unwrap();let mut reused_rng=StdRng::seed_from_u64(9090);let(r_conf,p_conf)=s.ues[0].prepare_ia(&s.directory,&b_conf,&id,now+4,&mut reused_rng).unwrap();assert_eq!(r_conf.x,r.x);assert_ne!(r_conf.t(),r.t());let f_conf=s.gnbs[0].forward(&s.directory,8,&r_conf,now+4,&mut rng).unwrap();assert!(s.cn.issue(&mut s.directory,&f_conf,now+4,&mut rng).is_err());assert_eq!(s.cn.issued_count,1);assert!(s.ues[0].finish_ia(&s.directory,p_conf,&response.payload,now+4,&mut rng).is_err());
    // The second UE has no prior credential and receives only its own.
    let(r2,p2)=s.ues[1].prepare_ia(&s.directory,&other,&id2,now+2,&mut rng).unwrap();let f2=s.gnbs[1].forward(&s.directory,2,&r2,now+3,&mut rng).unwrap();let response2=s.cn.issue(&mut s.directory,&f2,now+4,&mut rng).unwrap();assert!(s.gnbs[0].relay(&s.directory,1,&response2,now+4).is_err());
    let mut bad=response.clone();bad.payload.ccred.body[0]^=1;assert!(s.gnbs[0].relay(&s.directory,1,&bad,now+4).is_err());
    let payload=s.gnbs[0].relay(&s.directory,1,&response,now+4).unwrap();let payload2=s.gnbs[1].relay(&s.directory,2,&response2,now+4).unwrap();
    let kc=s.ues[0].finish_ia(&s.directory,p,&payload,now+4,&mut rng).unwrap();let kc2=s.ues[1].finish_ia(&s.directory,p2,&payload2,now+4,&mut rng).unwrap();let mut bad=kc.clone();bad.ciphertext.body[0]^=1;assert!(s.cn.confirm(&bad,now+4).is_err());s.cn.confirm(&kc,now+4).unwrap();s.cn.confirm(&kc2,now+4).unwrap();assert!(s.cn.confirm(&kc,now+4).is_err());assert!(s.cn.confirmed_session_matches(&r.t(),&s.ues[0]));assert!(s.cn.confirmed_session_matches(&r2.t(),&s.ues[1]));assert!(!s.cn.confirmed_session_matches(&r.t(),&s.ues[1]));
    // Independent local handover; no online CN call.
    let ho=s.gnbs[1].start_ho(&s.directory,3,1,now+10,&mut rng).unwrap();let ho2=s.gnbs[0].start_ho(&s.directory,4,1,now+10,&mut rng).unwrap();let(h,p)=s.ues[0].prepare_ho(&s.directory,&ho,&id2,now+10,&mut rng).unwrap();let(h2,p2)=s.ues[1].prepare_ho(&s.directory,&ho2,&id,now+10,&mut rng).unwrap();assert!(s.gnbs[0].accept_ho(&s.directory,4,&h,now+11,&mut rng).is_err());
    let ack=s.gnbs[1].accept_ho(&s.directory,3,&h,now+11,&mut rng).unwrap();let ack2=s.gnbs[0].accept_ho(&s.directory,4,&h2,now+11,&mut rng).unwrap();assert!(s.gnbs[1].accept_ho(&s.directory,3,&h,now+11,&mut rng).is_err());s.ues[0].finish_ho(&s.directory,p,&ack,now+11).unwrap();assert!(s.ues[1].finish_ho(&s.directory,p2,&ack,now+11).is_err());
    // Correct ACK for a new independent challenge.
    let ho3=s.gnbs[0].start_ho(&s.directory,5,2,now+12,&mut rng).unwrap();let(h3,p3)=s.ues[1].prepare_ho(&s.directory,&ho3,&id,now+12,&mut rng).unwrap();let ack3=s.gnbs[0].accept_ho(&s.directory,5,&h3,now+12,&mut rng).unwrap();s.ues[1].finish_ho(&s.directory,p3,&ack3,now+12).unwrap();assert_ne!(ack2.bytes(),ack3.bytes());
    // Stolen credential alone cannot be used with another enrollment secret.
    {let(a,b)=s.ues.split_at_mut(1);b[0].copy_credential_for_test(&a[0]).unwrap();}let ho4=s.gnbs[1].start_ho(&s.directory,6,2,now+13,&mut rng).unwrap();assert!(s.ues[1].prepare_ho(&s.directory,&ho4,&id2,now+13,&mut rng).is_err());
    // Revocation after proof generation, before verification.
    let(h4,_)=s.ues[0].prepare_ho(&s.directory,&ho4,&id2,now+13,&mut rng).unwrap();s.revoke_ue(0).unwrap();assert!(s.gnbs[1].accept_ho(&s.directory,6,&h4,now+14,&mut rng).is_err());
    let reuse=s.gnbs[0].reuse_for_test(&s.directory,0,now+14,&mut rng).unwrap();let result=s.audit(&[b.cert.clone(),other.cert.clone(),b.cert.clone(),reuse]);assert_eq!(result.accepted,2);assert_eq!(result.duplicates,1);assert_eq!(result.reused,1);assert_eq!(result.traced_owners,vec![0]);assert_eq!(result.invalid,0);
    s.revoke_gnb(1).unwrap();assert!(s.gnbs[1].start_ho(&s.directory,7,3,now+15,&mut rng).is_err());assert!(s.ues[0].prepare_ia(&s.directory,&other,&id2,now+15,&mut rng).is_err());
    s.directory.expire(now+CREDENTIAL_LIFETIME+10).unwrap();assert_eq!(s.directory.list_ho.len(),0);assert!(s.cn.issue(&mut s.directory,&f,now+CREDENTIAL_LIFETIME+10,&mut rng).is_err());
    println!("PASS: SR, IA + replay/redirect/alpha/AEAD-KC, local HO + foreign credential/ACK/replay, revocation, expiry, SBS trace");
}
