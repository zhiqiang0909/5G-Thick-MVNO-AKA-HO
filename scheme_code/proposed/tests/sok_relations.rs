use proposed_scheme::{Fr,merkle::{Tree,evaluate},sok::{self,Circuit,Kind,Params,Scalar,Statement}};
use ark_ff::{Zero,One};
use ark_ec::{CurveGroup,AffineRepr,Group};
use rand::{SeedableRng,rngs::StdRng};
fn fixture()->(Tree,Tree,Tree,Fr,Fr,Scalar,Scalar,Fr,Fr){
    let(mut u,mut g,mut h)=(Tree::new(2,sok::U_DOMAIN).unwrap(),Tree::new(2,sok::G_DOMAIN).unwrap(),Tree::new(2,sok::HO_DOMAIN).unwrap());
    let(pid,gid,xu,xg,r0,uid)=(Fr::from(17u64),Fr::from(19u64),Scalar::from(23u64),Scalar::from(29u64),Fr::from(31u64),Fr::from(37u64));
    u.insert(sok::ue_leaf(pid,&sok::public_key(xu))).unwrap();u.insert(sok::ue_leaf(Fr::from(41u64),&sok::public_key(Scalar::from(43u64)))).unwrap();
    g.insert(sok::gnb_leaf(gid,&sok::public_key(xg))).unwrap();h.insert(sok::ho_leaf(uid,sok::c0(pid,&sok::public_key(xu),r0))).unwrap();
    (u,g,h,pid,gid,xu,xg,r0,uid)
}
#[test]fn native_merkle_update_and_revocation(){let(mut u,_,_,pid,_,xu,_,_,_)=fixture();let l=sok::ue_leaf(pid,&sok::public_key(xu));let old=u.root();let p=u.path(l).unwrap();assert_eq!(evaluate(l,&p).unwrap(),old.value);u.remove(l).unwrap();assert!(!u.contains(l));assert_ne!(u.root(),old);assert!(u.path(l).is_err());u.insert(l).unwrap();assert_eq!(u.len(),2);assert!(u.insert(l).is_err());}
#[test]fn all_five_relations_and_witness_tampering(){let(u,g,h,pid,gid,xu,xg,r0,uid)=fixture();let r=Fr::from(47u64);let a=Scalar::from(53u64);
    let cases=[Circuit::registration(&g,gid,xg,r).unwrap(),Circuit::initial(&u,pid,xu,a,r0).unwrap(),Circuit::forward(&g,gid,xg,r).unwrap(),Circuit::handover(&u,&h,pid,xu,r0,uid,r).unwrap(),Circuit::ack(2,xg)];
    for (s,c) in &cases{let(ok,n)=c.inspect().unwrap();assert!(ok,"{:?}",s.kind());println!("{:?}: {n} constraints",s.kind());for i in 0..c.inputs.len(){let mut bad=c.clone();bad.inputs[i]+=Fr::one();assert!(!bad.inspect().unwrap().0);}let mut bad=c.clone();bad.sk=Scalar::zero();assert!(!bad.inspect().unwrap().0);let mut bad=c.clone();bad.sk+=Scalar::one();assert!(!bad.inspect().unwrap().0);if c.kind!=Kind::Ack{let mut bad=c.clone();bad.reg_path.siblings[0]+=Fr::one();assert!(!bad.inspect().unwrap().0);let mut bad=c.clone();bad.opening=Fr::zero();assert!(!bad.inspect().unwrap().0);}}
    let mut bad=cases[1].1.clone();bad.a+=Scalar::one();assert!(!bad.inspect().unwrap().0);
    let mut bad=cases[3].1.clone();bad.uid+=Fr::one();assert!(!bad.inspect().unwrap().0);let mut bad=cases[3].1.clone();bad.ho_path.right[0]=!bad.ho_path.right[0];assert!(!bad.inspect().unwrap().0);
    assert!(Circuit::handover(&u,&h,pid,xu,r0+Fr::one(),uid,r).is_err());
    assert!(Circuit::initial(&u,pid,xu+Scalar::one(),a,r0).is_err());
}
#[test]fn selected_sok_all_languages_real_proofs(){let(u,g,h,pid,gid,xu,xg,r0,uid)=fixture();let r=Fr::from(47u64);let a=Scalar::from(53u64);let mut rng=StdRng::seed_from_u64(1234);
    let cases=[Circuit::registration(&g,gid,xg,r).unwrap(),Circuit::initial(&u,pid,xu,a,r0).unwrap(),Circuit::forward(&g,gid,xg,r).unwrap(),Circuit::handover(&u,&h,pid,xu,r0,uid,r).unwrap(),Circuit::ack(2,xg)];
    for (s,c) in cases{let p=Params::setup(s.kind(),2,&mut rng).unwrap();let proof=p.prove(&s,b"message-A",c.clone(),&mut rng).unwrap();assert_eq!(proof.bytes().len(),sok::proof_size(s.kind()));assert!(p.verify(&s,b"message-A",&proof));assert!(p.verify(&s,b"message-A",&sok::Proof::parse(&proof.bytes()).unwrap()));assert!(!p.verify(&s,b"message-B",&proof));let mut bad=proof.clone();match &mut bad{
        sok::Proof::Bg18{z,..}=>*z=proposed_scheme::G1::zero().into_affine(),
    };assert!(!p.verify(&s,b"message-A",&bad));
    let mut bad=proof.clone();match &mut bad{
        sok::Proof::Bg18{a,..}=>*a=((*a).into_group()+proposed_scheme::G1::generator()).into_affine(),
    };assert!(!p.verify(&s,b"message-A",&bad));
    let mut bad=proof.bytes();bad.push(0);assert!(sok::Proof::parse(&bad).is_err());
    let mut bad=proof.bytes();bad.pop();assert!(sok::Proof::parse(&bad).is_err());
    assert!(sok::Proof::parse(&vec![255;proof.bytes().len()]).is_err());
    let mut wrong_witness=c.clone();wrong_witness.sk=Scalar::zero();assert!(p.prove(&s,b"message-A",wrong_witness,&mut rng).is_err());
    // The single backend must not decode obsolete/non-BG18 wire sizes.
    assert_eq!(sok::proof_size(s.kind()),336);
    assert!(sok::Proof::parse(&vec![0;288]).is_err());
    assert!(sok::Proof::parse(&vec![0;64]).is_err());
    let fresh=p.prove(&s,b"message-A",c,&mut rng).unwrap();assert_ne!(fresh.bytes(),proof.bytes());let wrong=match s.clone(){Statement::Registration{root,com}=>Statement::Registration{root,com:com+Fr::one()},Statement::Initial{root,x,c0}=>Statement::Initial{root,x,c0:c0+Fr::one()},Statement::Forward{root,bg}=>Statement::Forward{root,bg:bg+Fr::one()},Statement::Handover{reg,ho,com}=>Statement::Handover{reg,ho,com:com+Fr::one()},Statement::Ack{..}=>Statement::Ack{q:sok::public_key(Scalar::from(59u64))}};assert!(!p.verify(&wrong,b"message-A",&proof));}
}
#[test]fn cross_language_and_revoked_roots(){let(mut u,g,h,pid,gid,xu,xg,r0,uid)=fixture();let mut rng=StdRng::seed_from_u64(456);let(s,c)=Circuit::handover(&u,&h,pid,xu,r0,uid,Fr::from(47u64)).unwrap();let p=Params::setup(Kind::Handover,2,&mut rng).unwrap();let proof=p.prove(&s,b"ho",c,&mut rng).unwrap();assert!(p.verify(&s,b"ho",&proof));u.remove(sok::ue_leaf(pid,&sok::public_key(xu))).unwrap();let Statement::Handover{ho,com,..}=s else{unreachable!()};assert!(!p.verify(&Statement::Handover{reg:u.root(),ho,com},b"ho",&proof));let(s,_)=Circuit::forward(&g,gid,xg,Fr::from(47u64)).unwrap();assert!(!p.verify(&s,b"ho",&proof));}
#[test]fn independent_jubjub_poseidon_merkle_vectors(){use std::collections::HashMap;let v:HashMap<_,Fr>=include_str!("proposed_vectors.txt").lines().map(|l|{let(k,v)=l.split_once('=').unwrap();(k,v.parse::<Fr>().unwrap())}).collect();
    let(pid,gid,xu,xg,ru,rg,uid)=(Fr::from(17u64),Fr::from(19u64),Scalar::from(23u64),Scalar::from(29u64),Fr::from(31u64),Fr::from(47u64),Fr::from(37u64));let(qu,qg)=(sok::public_key(xu),sok::public_key(xg));assert_eq!((qu.x,qu.y,qg.x,qg.y),(v["qu_x"],v["qu_y"],v["qg_x"],v["qg_y"]));
    assert_eq!(sok::ue_leaf(pid,&qu),v["ue_leaf"]);assert_eq!(sok::gnb_leaf(gid,&qg),v["gnb_leaf"]);assert_eq!(sok::c0(pid,&qu,ru),v["c0"]);assert_eq!(sok::bg(&qg,rg),v["bg"]);assert_eq!(sok::cr(gid,rg),v["cr"]);assert_eq!(sok::ho_leaf(uid,v["c0"]),v["ho_leaf"]);assert_eq!(sok::ho_commit(uid,Fr::from(59u64)),v["ho_commit"]);
    let(mut u,mut g,mut h)=(Tree::new(2,sok::U_DOMAIN).unwrap(),Tree::new(2,sok::G_DOMAIN).unwrap(),Tree::new(2,sok::HO_DOMAIN).unwrap());u.insert(v["ue_leaf"]).unwrap();u.insert(sok::ue_leaf(Fr::from(41u64),&sok::public_key(Scalar::from(43u64)))).unwrap();g.insert(v["gnb_leaf"]).unwrap();g.insert(sok::gnb_leaf(Fr::from(61u64),&sok::public_key(Scalar::from(67u64)))).unwrap();h.insert(v["ho_leaf"]).unwrap();assert_eq!((u.root().value,g.root().value,h.root().value),(v["root_u"],v["root_g"],v["root_ho"]));}
