//! Benchmark-only timing records. No witness, key, nonce or transcript is logged.
use std::{cell::RefCell,time::{Duration,Instant}};
struct Event { trial:usize,item:usize,scope:&'static str,metric:&'static str,kind:&'static str,elapsed:Duration }
struct State { trial:usize,item:usize,scope:&'static str,events:Vec<Event> }
thread_local! {static STATE:RefCell<Option<State>>=RefCell::new(None);}
pub(crate) struct Capture;
impl Capture {
    pub(crate) fn begin()->Self{
        STATE.with(|s|{assert!(s.borrow().is_none());*s.borrow_mut()=Some(State{
            trial:0,item:0,scope:"Setup",events:Vec::with_capacity(16384)})});
        Self
    }
}
impl Drop for Capture { fn drop(&mut self){STATE.with(|s|{*s.borrow_mut()=None;});} }
pub(crate) fn trial(n:usize){
    STATE.with(|s|{if let Some(x)=s.borrow_mut().as_mut(){x.trial=n;x.item=0;x.scope="Trial";}});
}
pub(crate) fn scoped<T>(scope:&'static str,item:usize,f:impl FnOnce()->T)->T{
    let old=STATE.with(|s|{
        s.borrow_mut().as_mut().map(|x|{let old=(x.scope,x.item);x.scope=scope;x.item=item;old})
    });
    let v=f();
    if let Some((scope,item))=old{STATE.with(|s|{if let Some(x)=s.borrow_mut().as_mut(){x.scope=scope;x.item=item;}});}
    v
}
pub(crate) fn record(metric:&'static str,kind:&'static str,elapsed:Duration){
    STATE.with(|s|{if let Some(x)=s.borrow_mut().as_mut(){
        x.events.push(Event{trial:x.trial,item:x.item,scope:x.scope,metric,kind,elapsed});
    }});
}
pub(crate) fn measure<T>(metric:&'static str,kind:&'static str,f:impl FnOnce()->T)->T{
    let active=STATE.with(|s|s.borrow().is_some());
    if !active{return f();}
    let t=Instant::now();let v=f();let elapsed=t.elapsed();record(metric,kind,elapsed);v
}
/// Only after setup or a whole verified trial. Retain capacity across trials.
pub(crate) fn flush(){
    STATE.with(|s|{if let Some(x)=s.borrow_mut().as_mut(){
        for e in x.events.drain(..){
            eprintln!("detail_v1,{},{},{},{},{},{}",e.trial,e.item,e.scope,e.metric,e.kind,e.elapsed.as_nanos());
        }
    }});
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test] fn scope_restored_and_capture_dropped(){
        let _c=Capture::begin();trial(2);
        let n=scoped("IA.M2",0,||measure("prove_online","I",||7));
        assert_eq!(n,7);
        STATE.with(|s|{let s=s.borrow();let x=s.as_ref().unwrap();
            assert_eq!(x.scope,"Trial");assert_eq!(x.events.len(),1);
            assert_eq!(x.events[0].trial,2);assert_eq!(x.events[0].scope,"IA.M2");});
    }
}
