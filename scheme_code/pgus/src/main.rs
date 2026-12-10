use std::{env,time::{Instant,Duration}};
use rand::rngs::OsRng;
use pgus_sbs::{sbs,zk,trs::TraceResult,entities::{self,Scope,Simulation},util::{nonzero,fr_nonzero},Result};
fn row(sample:usize,name:&str,t:Duration,bytes:usize,n:usize,blocks:usize){println!("{sample},{name},{:.6},{bytes},{n},{blocks}",t.as_secs_f64()*1000.0);}
fn header(){println!("sample,operation,elapsed_ms,encoded_bytes,list_size,blocks");}
fn bench_sbs(iter:usize,l:usize)->Result<()>{
    let mut rng=OsRng;header();
    for i in 0..=iter { // i=0 warm-up, not printed
        let t=Instant::now();let(a,b)=sbs::keygen(l,&mut rng)?;if i>0{row(i,"KGen",t.elapsed(),a.public.bytes().len()+b.public.bytes().len(),2,l);}
        let m:sbs::Message=(0..l).map(|j|format!("block-{j}").into_bytes()).collect();let mut adm=vec![false;l];adm[l-1]=true;
        let t=Instant::now();let(dt,st)=sbs::extract(&a.public,&b.public,&m,&adm,&mut rng)?;if i>0{row(i,"Extract",t.elapsed(),dt.bytes().len(),2,l);}
        let t=Instant::now();let inner=sbs::sign_inner(&a,&b.public,&dt,&mut rng)?;if i>0{row(i,"Sign",t.elapsed(),inner.bytes().len(),2,l);}
        let t=Instant::now();let fixed=sbs::derive(st,inner);if i>0{row(i,"Derive",t.elapsed(),fixed.bytes().len(),2,l);}
        let t=Instant::now();let(m2,s)=sbs::sanit(&a.public,&b,&m,&vec![(l-1,b"updated".to_vec())],&fixed,&mut rng)?;if i>0{row(i,"Sanit",t.elapsed(),s.bytes().len(),2,l);}
        let t=Instant::now();assert!(sbs::verify(&a.public,&b.public,&m2,&s));if i>0{row(i,"Verify",t.elapsed(),0,2,l);}
        let t=Instant::now();assert_eq!(sbs::trace(&a.public,&b.public,&fixed,&s),TraceResult::Independent);if i>0{row(i,"Trace",t.elapsed(),0,2,l);}
    }Ok(())
}
fn bench_zk_or(iter:usize,n:usize)->Result<()>{
    use pgus_sbs::zk_or_baseline as zk;
    let mut rng=OsRng;let p=zk::Params::new(b"benchmark");let ids:Vec<_>=(0..n).map(|_|nonzero(&mut rng)).collect();let list:Vec<_>=ids.iter().map(|x|zk::Entry::from_secret(*x)).collect();header();
    for i in 0..=iter{let t=Instant::now();let(c,s)=zk::prove(&p,&list,ids[i%n],b"bench context",&mut rng)?;if i>0{row(i,"OR.Prove",t.elapsed(),s.bytes().len(),n,0);}let t=Instant::now();assert!(zk::verify(&p,&list,c,b"bench context",&s));if i>0{row(i,"OR.Verify",t.elapsed(),0,n,0);}}Ok(())
}
fn bench_zk(iter:usize,n:usize)->Result<()>{
    let mut rng=OsRng;let depth=zk::depth_for(n)?;header();
    let t=Instant::now();let p=zk::Params::setup(depth,&mut rng)?;row(1,"Groth16.Setup",t.elapsed(),p.proving_key_bytes(),n,0);
    let ids:Vec<_>=(0..n).map(|_|fr_nonzero(&mut rng)).collect();
    let t=Instant::now();let tree=zk::MerkleTree::from_ids(zk::Domain::Benchmark,depth,&ids)?;row(1,"Merkle.Build",t.elapsed(),32,n,0);
    let root=tree.snapshot();eprintln!("depth={depth}; pk_bytes={}; vk_bytes={}; root_bytes=32",p.proving_key_bytes(),p.verifying_key_bytes());
    for i in 0..=iter{
        let t=Instant::now();let path=tree.path(ids[i%n])?;if i>0{row(i,"Merkle.Path",t.elapsed(),path.siblings.len()*32+(path.right.len()+7)/8,n,0);}
        let t=Instant::now();let(c,s)=zk::prove(&p,&tree,ids[i%n],b"bench context",&mut rng)?;if i>0{row(i,"Groth16.Prove",t.elapsed(),s.bytes().len(),n,0);}
        assert_eq!(s.bytes().len(),192);
        let t=Instant::now();assert!(zk::verify(&p.verifier,root,c,b"bench context",&s));if i>0{row(i,"Groth16.Verify",t.elapsed(),0,n,0);}
    }Ok(())
}
fn protocol(iter:usize,users:usize,bench:bool)->Result<()>{
    let mut rng=OsRng;if bench{header();}let start=if bench{0}else{1};
    for sample in start..=iter{let t=Instant::now();let mut s=Simulation::setup(users,&mut rng)?;if bench&&sample>0{row(sample,"SystemSetup",t.elapsed(),0,users,2);}
        let now=1_700_000_000;let t=Instant::now();s.register_all(now,&mut rng)?;if bench&&sample>0{row(sample,"SystemRegistrationAll",t.elapsed(),0,users,2);}if !bench{println!("[MSR1/MSR2] {} registered slots; {} UEs, 2 gNBs",s.mno.quota,users);}
        let mut records=Vec::new();
        for i in 0..users{let t=Instant::now();let b=s.gnbs[0].make_broadcast(i,&s.directory,Scope::Aka,now+1,&mut rng)?;
            let(r,p)=s.ues[i].prepare(&s.directory,&b,&s.gnbs[0].id,None,now+1,&mut rng)?;
            let f=s.gnbs[0].forward(&s.directory,&b,&r,now+2,&mut rng)?;let reply=s.cn.issue(&s.directory,&f,now+3,&mut rng)?;
            let key=s.ues[i].complete_aka(&s.directory,p,&reply.ct,now+3)?;assert_eq!(key,reply.session_key);
            if bench&&sample>0{row((sample-1)*users+i+1,"PGUS-AKA",t.elapsed(),0,users,2);}
            assert_eq!(s.gnbs[0].fixed_trace(i,&s.directory,&b)?,TraceResult::Independent);records.push(b);
        }let uids=s.cn.uid_list();let uid_root=s.cn.uid_root();if !bench{println!("[MIA3–MIA6] {} UIDs issued; all CN/UE session keys agree",uids.len());}
        for i in 0..users{let t=Instant::now();let b=s.gnbs[1].make_broadcast(i,&s.directory,Scope::Ho,now+10,&mut rng)?;
            let(r,p)=s.ues[i].prepare(&s.directory,&b,&s.gnbs[1].id,Some(&uids),now+10,&mut rng)?;let reply=s.gnbs[1].acknowledge(&s.directory,&b,&r,uid_root,now+11,&mut rng)?;
            let key=s.ues[i].complete_ho(p,&reply.ct,now+11)?;assert_eq!(key,reply.session_key);
            if bench&&sample>0{row((sample-1)*users+i+1,"PGUS-HO",t.elapsed(),0,users,2);}
            assert_eq!(s.gnbs[1].fixed_trace(i,&s.directory,&b)?,TraceResult::Independent);records.push(b);
        }if !bench{println!("[MHO1–MHO3] all UEs moved to gNB-002; ACK and session keys verified");}
        let t=Instant::now();let normal=entities::settle(&s.directory,&records,s.mno.quota);if bench&&sample>0{row(sample,"Settlement",t.elapsed(),0,users,2);}
        assert_eq!(normal.accepted,2*users);assert_eq!(normal.double_spends,0);
        if !bench{println!("[Settlement] honest records: {normal:?}");assert!(s.gnbs[0].make_broadcast(0,&s.directory,Scope::Aka,now+12,&mut rng).is_err());
            let reused=s.gnbs[0].simulate_reuse_for_experiment(0,&s.directory,Scope::Aka,now+12,&mut rng)?;records.push(records[0].clone());records.push(reused);
            let bad=entities::settle(&s.directory,&records,s.mno.quota);assert_eq!(bad.duplicates,1);assert_eq!(bad.double_spends,1);println!("[Attack experiment] {bad:?}");println!("PASS: demo assertions (research simulation only)");}
    }Ok(())
}
fn arg(a:&[String],i:usize,default:usize,min:usize,max:usize)->Result<usize>{let n=match a.get(i){Some(s)=>s.parse::<usize>().map_err(|_|"invalid integer argument")?,None=>default};if (min..=max).contains(&n){Ok(n)}else{Err("argument outside allowed range")}}
fn run()->Result<()>{let a:Vec<_>=env::args().collect();match a.get(1).map(String::as_str).unwrap_or("--help"){
    "legacy-demo"=>protocol(1,arg(&a,2,2,2,128)?,false),
    "bench-sbs"=>bench_sbs(arg(&a,2,20,1,10000)?,arg(&a,3,2,2,1024)?),
    "bench-zk-or"=>bench_zk_or(arg(&a,2,20,1,10000)?,arg(&a,3,8,2,4096)?),
    "legacy-bench-zk"=>bench_zk(arg(&a,2,20,1,10000)?,arg(&a,3,8,2,4096)?),
    "bench-protocol"|"bench-online"=>{
        use pgus_sbs::entities::online_bench::{self,Config};
        if a.len()>6{return Err("too many online benchmark arguments");}
        let samples=arg(&a,2,30,1,online_bench::MAX_SAMPLES)?;
        let registry_size=arg(&a,3,128,1,1usize<<zk::MAX_DEPTH)?;
        let ho_credentials=arg(&a,4,registry_size,1,registry_size)?;
        let warmup=arg(&a,5,1,0,online_bench::MAX_WARMUP)?;
        let mut rng=OsRng;
        online_bench::run(Config{registry_size,ho_credentials,samples,warmup},&mut rng,std::io::stdout().lock())
    },
    "legacy-bench-protocol-batch"=>protocol(arg(&a,2,3,1,1000)?,arg(&a,3,2,2,128)?,true),
    "--help"|"-h"=>{println!("pgus_sbs legacy-demo [users] (old context-bound reconstruction)\npgus_sbs bench-sbs [iterations] [blocks]\npgus_sbs legacy-bench-zk [iterations] [list_size]\npgus_sbs bench-zk-or [iterations] [list_size]\npgus_sbs bench-protocol [samples=30] [registry_size=128] [ho_credentials=registry_size] [warmup=1]\npgus_sbs bench-online (paper Fig.2/Fig.4, full offline ZKP)\npgus_sbs legacy-bench-protocol-batch [iterations] [users] (legacy multi-UE benchmark)");Ok(())},_=>Err("unknown command; try --help")}}
fn main(){if let Err(e)=run(){eprintln!("FAIL: {e}");std::process::exit(1);}}
