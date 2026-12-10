use std::{env,time::{Instant,Duration}};
use rand::rngs::OsRng;
use proposed_scheme::{sbs,merkle::{self,Tree},sok::{self,Kind,Circuit},trs::TraceResult,entities::Simulation,util::fr_nonzero,Result};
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
fn bench_primitives(iter:usize)->Result<()>{let mut rng=OsRng;header();for i in 0..=iter{for (name,t,bytes) in proposed_scheme::entities::benchmark_primitives(&mut rng)?{if i>0{row(i,name,t,bytes,0,0);}}}Ok(())}
fn bench_sok(iter:usize,n:usize)->Result<()>{
    let mut rng=OsRng;let depth=merkle::depth_for(n)?;header();
    let t=Instant::now();let(mut u,mut g,mut h)=(Tree::new(depth,sok::U_DOMAIN)?,Tree::new(depth,sok::G_DOMAIN)?,Tree::new(depth,sok::HO_DOMAIN)?);
    let mut ids=Vec::new();for _ in 0..n{let pid=fr_nonzero(&mut rng);let xu=sok::scalar(&mut rng);let gid=fr_nonzero(&mut rng);let xg=sok::scalar(&mut rng);let uid=fr_nonzero(&mut rng);let ru=fr_nonzero(&mut rng);let q=sok::public_key(xu);u.insert(sok::ue_leaf(pid,&q))?;g.insert(sok::gnb_leaf(gid,&sok::public_key(xg)))?;h.insert(sok::ho_leaf(uid,sok::c0(pid,&q,ru)))?;ids.push((pid,xu,gid,xg,uid,ru));}
    row(1,"Registry.Build",t.elapsed(),96,n,0);
    for kind in Kind::ALL{
        let t=Instant::now();let p=sok::Params::setup(kind,depth,&mut rng)?;let name=kind.label();row(1,&format!("SoK.{name}.Setup"),t.elapsed(),p.pk_bytes(),n,0);
        eprintln!("kind={name} depth={depth} pk_bytes={} vk_bytes={}",p.pk_bytes(),p.vk_bytes());
        for i in 0..=iter{let(pid,xu,gid,xg,uid,ru)=ids[i%n];let ctx=i.to_le_bytes();let t=Instant::now();let rr=fr_nonzero(&mut rng);
            let(s,c)=match kind{Kind::Registration=>Circuit::registration(&g,gid,xg,rr)?,Kind::Initial=>Circuit::initial(&u,pid,xu,sok::scalar(&mut rng),ru)?,Kind::Forward=>Circuit::forward(&g,gid,xg,rr)?,Kind::Handover=>Circuit::handover(&u,&h,pid,xu,ru,uid,rr)?,Kind::Ack=>Circuit::ack(depth,xg)};
            if i>0{row(i,&format!("SoK.{name}.Witness"),t.elapsed(),0,n,0);}else{let(good,nc)=c.inspect()?;assert!(good);eprintln!("kind={name} constraints={nc} reference_relation_constraints={nc}");}
            let t=Instant::now();let proof=p.prove(&s,&ctx,c,&mut rng)?;let elapsed=t.elapsed();assert_eq!(proof.bytes().len(),sok::proof_size(kind));if i>0{row(i,&format!("SoK.{name}.Prove"),elapsed,proof.bytes().len(),n,0);}
            let t=Instant::now();assert!(p.verify(&s,&ctx,&proof));if i>0{row(i,&format!("SoK.{name}.Verify"),t.elapsed(),0,n,0);}
        }
    }Ok(())
}
fn protocol(iter:usize,users:usize,bench:bool)->Result<()>{
    let mut rng=OsRng;if bench{header();}let start=if bench{0}else{1};
    for sample in start..=iter{let t=Instant::now();let mut s=Simulation::setup(users,users,users.max(2),&mut rng)?;if bench&&sample>0{row(sample,"System.Setup",t.elapsed(),0,users,3);}
        let now=1_700_000_000;let t=Instant::now();for g in 0..2{for i in 0..users{let st=Instant::now();let(a,b)=s.register_slot(g,i,now,&mut rng)?;if bench&&sample>0{row((sample-1)*users*2+g*users+i+1,"SR",st.elapsed(),a+b,users,3);row((sample-1)*users*2+g*users+i+1,"M1SR.Bytes",Duration::ZERO,a,users,3);row((sample-1)*users*2+g*users+i+1,"M2SR.Bytes",Duration::ZERO,b,users,3);}}}
        if bench&&sample>0{row(sample,"System.RegistrationAll",t.elapsed(),0,users,3);}if !bench{println!("[SR] {} sanitization slots registered",2*users);}
        let id=s.gnbs[0].id.clone();let id2=s.gnbs[1].id.clone();let mut records=Vec::new();
        for i in 0..users{let ix=(sample.saturating_sub(1))*users+i+1;let radio=i as u64+1;let t=Instant::now();let start=Instant::now();let b=s.gnbs[0].start_ia(&s.directory,radio,i,now+1,&mut rng)?;let e=start.elapsed();if bench&&sample>0{row(ix,"IA.M1",e,b.bytes().len(),users,3);}
            let start=Instant::now();let(r,p)=s.ues[i].prepare_ia(&s.directory,&b,&id,now+1,&mut rng)?;let e=start.elapsed();if bench&&sample>0{row(ix,"IA.M2",e,r.bytes().len(),users,3);}
            let start=Instant::now();let f=s.gnbs[0].forward(&s.directory,radio,&r,now+2,&mut rng)?;let e=start.elapsed();if bench&&sample>0{row(ix,"IA.M3",e,f.bytes().len(),users,3);}
            let start=Instant::now();let resp=s.cn.issue(&mut s.directory,&f,now+3,&mut rng)?;let e=start.elapsed();if bench&&sample>0{row(ix,"IA.M4",e,resp.bytes().len(),users,3);}
            let start=Instant::now();let m=s.gnbs[0].relay(&s.directory,radio,&resp,now+3)?;let e=start.elapsed();if bench&&sample>0{row(ix,"IA.Relay",e,m.bytes().len(),users,3);}
            let start=Instant::now();let kc=s.ues[i].finish_ia(&s.directory,p,&m,now+3,&mut rng)?;let e=start.elapsed();if bench&&sample>0{row(ix,"IA.UEFinish",e,kc.bytes().len(),users,3);}
            let start=Instant::now();s.cn.confirm(&kc,now+3)?;let elapsed=start.elapsed();let total=t.elapsed();assert!(s.cn.confirmed_session_matches(&r.t(),&s.ues[i]));
            if bench&&sample>0{row(ix,"IA.KeyConfirm",elapsed,0,users,3);row(ix,"Proposed.AKA",total,b.bytes().len()+r.bytes().len()+f.bytes().len()+resp.bytes().len()+m.bytes().len()+kc.bytes().len(),users,3);}
            if !bench&&i==0{let count=s.cn.issued_count;assert!(s.gnbs[0].forward(&s.directory,radio,&r,now+3,&mut rng).is_err());assert_eq!(s.cn.issue(&mut s.directory,&f,now+4,&mut rng)?.bytes(),resp.bytes());assert_eq!(s.cn.issued_count,count);println!("[IA] replay rejected by gNB; CN retry reused its response");}
            records.push(b.cert);
        }assert_eq!(s.cn.issued_count,users);if !bench{println!("[IA] {users} credentials issued; UE–CN DH keys and explicit confirmation agree");}
        s.directory.expire(now+10)?;
        for i in 0..users{let ix=(sample.saturating_sub(1))*users+i+1;let radio=i as u64+1;let t=Instant::now();let start=Instant::now();let b=s.gnbs[1].start_ho(&s.directory,radio,i,now+10,&mut rng)?;let e=start.elapsed();if bench&&sample>0{row(ix,"HO.M1",e,b.bytes().len(),users,3);}
            let start=Instant::now();let(r,p)=s.ues[i].prepare_ho(&s.directory,&b,&id2,now+10,&mut rng)?;let e=start.elapsed();if bench&&sample>0{row(ix,"HO.M2",e,r.bytes().len(),users,3);}
            let start=Instant::now();let ack=s.gnbs[1].accept_ho(&s.directory,radio,&r,now+11,&mut rng)?;let e=start.elapsed();if bench&&sample>0{row(ix,"HO.M3",e,ack.bytes().len(),users,3);}
            let start=Instant::now();s.ues[i].finish_ho(&s.directory,p,&ack,now+11)?;let e=start.elapsed();let total=t.elapsed();if bench&&sample>0{row(ix,"HO.UEFinish",e,0,users,3);row(ix,"Proposed.HO",total,b.bytes().len()+r.bytes().len()+ack.bytes().len(),users,3);}
            if !bench{assert!(s.gnbs[1].accept_ho(&s.directory,radio,&r,now+11,&mut rng).is_err());}records.push(b.cert);
        }if !bench{println!("[HO] {users} local handovers; bound credential + ACK, no online CN call");}
        let t=Instant::now();let result=s.audit(&records);let e=t.elapsed();assert_eq!(result.accepted,2*users);assert_eq!(result.reused,0);if bench&&sample>0{row(sample,"Settlement",e,0,users,3);}
        if !bench{println!("[Audit] {result:?}");let reuse=s.gnbs[0].reuse_for_test(&s.directory,0,now+12,&mut rng)?;records.push(records[0].clone());records.push(reuse);let result=s.audit(&records);assert_eq!(result.duplicates,1);assert_eq!(result.reused,1);println!("[Reuse experiment] {result:?}");println!("PASS: our proposed scheme demo (local protocol experiment)");}
    }Ok(())
}
fn arg(a:&[String],i:usize,default:usize,min:usize,max:usize)->Result<usize>{let n=match a.get(i){Some(s)=>s.parse::<usize>().map_err(|_|"invalid integer argument")?,None=>default};if (min..=max).contains(&n){Ok(n)}else{Err("argument outside allowed range")}}
fn run()->Result<()>{let a:Vec<_>=env::args().collect();match a.get(1).map(String::as_str).unwrap_or("demo"){
    "profile"=>{println!("{}",sok::profile());Ok(())},
    "demo"=>protocol(1,arg(&a,2,2,2,128)?,false),
    "bench-sbs"=>bench_sbs(arg(&a,2,20,1,10000)?,arg(&a,3,3,2,1024)?),
    "bench-primitives"=>bench_primitives(arg(&a,2,100,1,10000)?),
    "bench-sok"=>bench_sok(arg(&a,2,5,1,1000)?,arg(&a,3,8,2,4096)?),
    "bench-protocol-batch"=>protocol(arg(&a,2,1,1,1000)?,arg(&a,3,2,2,128)?,true),
    "bench-online"=>{
        use proposed_scheme::entities::online_bench::{self,Config};
        if a.len()>6{return Err("bench-online [samples] [registry_size] [ho_credentials] [warmup]");}
        let registry_size=arg(&a,3,128,1,4096)?;
        let cfg=Config{
            samples:arg(&a,2,30,1,255)?,
            registry_size,
            ho_credentials:arg(&a,4,registry_size,1,registry_size)?,
            warmup:arg(&a,5,1,0,16)?,
        };
        let mut rng=OsRng;
        online_bench::run(cfg,&mut rng,std::io::stdout().lock())
    },
    "--help"|"-h"=>{println!("proposed_scheme demo [users]\nproposed_scheme bench-sbs [iterations] [blocks]\nproposed_scheme bench-primitives [iterations]\nproposed_scheme bench-sok [iterations] [list_size]\nproposed_scheme bench-protocol-batch [iterations] [users] (diagnostic only)\nproposed_scheme bench-online [samples=30] [registry_size=128] [ho_credentials=registry_size] [warmup=1]");Ok(())},_=>Err("unknown command; try --help")}}
fn main(){if let Err(e)=run(){eprintln!("FAIL: {e}");std::process::exit(1);}}
