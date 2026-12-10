//! Actual arkworks tests; reference test script is independent of this target.
use pgus_sbs::{Fr,zk::{self,Domain,MerkleTree,MembershipCircuit,Params,Proof}};
use rand::{SeedableRng,rngs::StdRng};
fn f(x:u64)->Fr{Fr::from(x)}
#[test]fn merkle_insert_path_domain_capacity(){
    let mut t=MerkleTree::new(Domain::Uid,2).unwrap();let empty=t.snapshot();
    assert!(t.path(f(7)).is_err());assert!(t.insert(f(0)).is_err());
    t.insert(f(7)).unwrap();let root=t.snapshot();assert_ne!(root,empty);assert!(t.insert(f(7)).is_err());
    t.insert(f(9)).unwrap();assert_ne!(root,t.snapshot());assert_eq!(t.path(f(9)).unwrap().right,vec![true,false]);
    t.insert(f(11)).unwrap();t.insert(f(13)).unwrap();assert!(t.insert(f(15)).is_err());
    let other=MerkleTree::from_ids(Domain::Pid,2,&[f(7),f(9),f(11),f(13)]).unwrap();assert_ne!(t.snapshot().value,other.snapshot().value);
}
#[test]fn circuit_constraints_bind_all_inputs_and_witnesses(){
    let t=MerkleTree::from_ids(Domain::Pid,2,&[f(7),f(9),f(11)]).unwrap();
    let c=MembershipCircuit::new(&t,f(9),f(31),b"session").unwrap();assert!(c.satisfied().unwrap());
    let mut bad=c.clone();bad.root.value+=f(1);assert!(!bad.satisfied().unwrap());
    let mut bad=c.clone();bad.com+=f(1);assert!(!bad.satisfied().unwrap());
    let mut bad=c.clone();bad.context+=f(1);assert!(!bad.satisfied().unwrap());
    let mut bad=c.clone();bad.root.domain=Domain::Uid;assert!(!bad.satisfied().unwrap());
    let mut bad=c.clone();bad.id=f(123);assert!(!bad.satisfied().unwrap());
    let mut bad=c.clone();bad.opening=f(0);bad.com=zk::commitment(bad.id,bad.opening,bad.context);assert!(!bad.satisfied().unwrap());
    let mut bad=c.clone();bad.path.siblings[0]+=f(1);assert!(!bad.satisfied().unwrap());
    let mut bad=c.clone();bad.path.right[0]=!bad.path.right[0];assert!(!bad.satisfied().unwrap());
    let mut bad=c.clone();bad.path.siblings.pop();assert!(bad.satisfied().is_err());
    assert!(MembershipCircuit::new(&t,f(123),f(31),b"session").is_err());
}
#[test]fn groth16_prove_verify_tampering_and_root_updates(){
    let mut rng=StdRng::seed_from_u64(2027);let params=Params::setup(2,&mut rng).unwrap();
    let mut tree=MerkleTree::from_ids(Domain::Uid,2,&[f(7),f(9),f(11)]).unwrap();let root=tree.snapshot();
    let(c,p)=zk::prove(&params,&tree,f(9),b"A",&mut rng).unwrap();let(c2,p2)=zk::prove(&params,&tree,f(9),b"A",&mut rng).unwrap();
    assert_ne!(c,c2);assert_ne!(p.bytes(),p2.bytes());assert_eq!(p.bytes().len(),192);assert!(zk::verify(&params.verifier,root,c,b"A",&p));
    assert!(zk::verify(&params.verifier,root,c2,b"A",&p2));assert!(!zk::verify(&params.verifier,root,c,b"B",&p));assert!(!zk::verify(&params.verifier,root,c+f(1),b"A",&p));
    let mut wrong=root;wrong.domain=Domain::Pid;assert!(!zk::verify(&params.verifier,wrong,c,b"A",&p));
    let mut wrong=root;wrong.depth=1;assert!(!zk::verify(&params.verifier,wrong,c,b"A",&p));
    let decoded=Proof::from_bytes(&p.bytes()).unwrap();assert!(zk::verify(&params.verifier,root,c,b"A",&decoded));assert!(Proof::from_bytes(&p.bytes()[..191]).is_err());
    assert!(Proof::from_bytes(&[255;192]).is_err());assert!(!zk::verify(&params.verifier,root,c,b"A",&Proof{inner:ark_groth16::Proof::default()}));
    let mut bad=p.clone();bad.inner.a=p2.inner.a;assert!(!zk::verify(&params.verifier,root,c,b"A",&bad));
    let other=Params::setup(2,&mut rng).unwrap();assert!(!zk::verify(&other.verifier,root,c,b"A",&p));
    assert!(zk::prove(&params,&tree,f(99),b"A",&mut rng).is_err());tree.insert(f(13)).unwrap();assert!(!zk::verify(&params.verifier,tree.snapshot(),c,b"A",&p));
    let(c3,p3)=zk::prove(&params,&tree,f(9),b"A",&mut rng).unwrap();assert!(zk::verify(&params.verifier,tree.snapshot(),c3,b"A",&p3));
}
#[test]fn poseidon_and_merkle_independent_vectors(){
    use std::str::FromStr;
    let v:std::collections::HashMap<_,_>=include_str!("merkle_vectors.txt").lines().map(|l|l.split_once('=').unwrap()).collect();
    let value=|k:&str|Fr::from_str(v[k]).unwrap();
    assert_eq!(zk::poseidon(0,f(1),f(2)),value("poseidon"));
    let t=MerkleTree::from_ids(Domain::Pid,2,&[f(7),f(9),f(11)]).unwrap();assert_eq!(t.snapshot().value,value("root"));
    let c=MembershipCircuit::new(&t,f(9),f(31),b"session-A").unwrap();assert_eq!(c.context,value("context"));assert_eq!(c.com,value("commitment"));assert_eq!(c.path.siblings,vec![value("sibling0"),value("sibling1")]);assert!(c.satisfied().unwrap());
}
