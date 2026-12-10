#!/usr/bin/env python3
"""All fabricated output below is an isolated test fixture, never a result."""
import importlib.util,json,tempfile,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('runner',ROOT/'tools/verify_v5.py')
r=importlib.util.module_from_spec(spec);spec.loader.exec_module(r)
info=r.lemma_info((ROOT/'models/Proposed_AKA.spthy').read_text())
assert r.dependencies(info,'auth_ue_cn')==['source_ue_longterm','source_cn_longterm']
assert r.dependencies(info,'session_key_secrecy')==['source_ue_longterm','source_cn_longterm','forward_secrecy']
assert r.dependencies(info,'sources')==[]
assert r.requested_plan(info,r.MANIFEST['aka']['paper_goals'],'session_key_secrecy')==['forward_secrecy','session_key_secrecy']
assert r.requested_plan(info,r.MANIFEST['aka']['paper_goals'],'auth_ue_cn')==['auth_ue_cn']
fixture='summary of summaries:\n  session_key_secrecy (all-traces): verified (2 steps)\n'+'='*78+'\n'
with tempfile.TemporaryDirectory() as temp:
    d=Path(temp);(d/'tamarin.log').write_text(fixture);(d/'analyzed.spthy').write_text('TEST FIXTURE')
    ok={'termination':'EXIT','exit_code':0}
    assert r.native_judgement(d,['session_key_secrecy'],['unproved_source'],ok)['rows'][0]['status']=='DEPENDENCY_INCOMPLETE'
    assert r.native_judgement(d,['session_key_secrecy'],[],{'termination':'TIMEOUT','exit_code':-15})['rows'][0]['status']=='TIMEOUT'
    (d/'analyzed.spthy').unlink()
    assert r.native_judgement(d,['session_key_secrecy'],[],ok)['rows'][0]['status']=='ERROR'
    (d/'analyzed.spthy').write_text('TEST FIXTURE')
    (d/'tamarin.log').write_text('WARNING: wellformedness checks failed\n'+fixture)
    assert r.native_judgement(d,['session_key_secrecy'],[],ok)['rows'][0]['status']=='ERROR'
with tempfile.TemporaryDirectory() as temp:
    d=Path(temp);root=r.ROOT;r.ROOT=d
    run=d/'results/001';run.mkdir(parents=True)
    for name,value in [('input.spthy','BASE'),('analyzed.spthy','PROOF FIXTURE'),('tamarin.log',fixture)]: (run/name).write_text(value)
    sha=r.core.sha
    receipt={'source_sha256':sha(run/'input.spthy'),'input_sha256':sha(run/'input.spthy'),
             'parent_checkpoint':None,'run_status':'COMPLETED','dependencies_verified':True,
             'proof_sha256':sha(run/'analyzed.spthy'),'log_sha256':sha(run/'tamarin.log'),
             'rows':[{'lemma':'session_key_secrecy','status':'VERIFIED','steps':2}]}
    r.core.write_json(run/'run_result.json',receipt)
    cfg={'source_sha256':receipt['source_sha256']}
    assert r.collect(d/'results',run/'input.spthy',cfg)[0]['session_key_secrecy']['status']=='VERIFIED'
    receipt['dependencies_verified']=False;r.core.write_json(run/'run_result.json',receipt)
    assert r.collect(d/'results',run/'input.spthy',cfg)[0]['session_key_secrecy']['status']=='ARTIFACT_UNAVAILABLE'
    receipt['dependencies_verified']=True;r.core.write_json(run/'run_result.json',receipt)
    (run/'analyzed.spthy').write_text('TAMPERED')
    assert r.collect(d/'results',run/'input.spthy',cfg)[0]['session_key_secrecy']['status']=='ARTIFACT_UNAVAILABLE'
    r.ROOT=root
sample="7: !KU( ~a ) @ #i\n2: CNResponse(x,y,z,b,t) @ #j\n99: !KU( mac(k,p) ) @ #r\n"
p=subprocess.run([sys.executable,str(ROOT/'models/oracle'),'forward_secrecy'],input=sample,text=True,capture_output=True,check=True)
ids=p.stdout.splitlines();assert set(ids)=={'7','2','99'} and len(ids)==3
assert ids[0]=='7'
print('PASS: dependency order, timeout/error rejection, artifact integrity, Oracle emits a full permutation.')
