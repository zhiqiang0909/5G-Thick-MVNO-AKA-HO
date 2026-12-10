#!/usr/bin/env python3
"""Checkpoint Tamarin proofs; export exactly the paper's 12 local goals."""
import argparse,csv,datetime,hashlib,importlib.util,json,os,re,shutil,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('core',ROOT/'tools/core.py')
core=importlib.util.module_from_spec(spec);spec.loader.exec_module(core)
MANIFEST=json.loads((ROOT/'paper_goals.json').read_text())

def lemma_info(text):
    return [(n,set(re.findall(r'\b(?:sources|reuse)\b',attrs or '')))
            for n,attrs in re.findall(r'(?m)^lemma\s+(\w+)\s*(?:\[([^\]]*)\])?\s*:',text)]

def dependencies(info,goal):
    if goal=='sources': return []
    result=[n for n,a in info if 'sources' in a]
    for n,a in info:
        if n==goal: break
        if 'reuse' in a: result.append(n)
    return list(dict.fromkeys(result))

def requested_plan(info,paper_goals,goal=None):
    if goal is None: return [n for n,a in info if n in paper_goals]
    if goal not in paper_goals: raise ValueError('Unknown paper goal')
    wanted={goal}
    while True:
        expanded=wanted|{n for item in wanted for n in dependencies(info,item) if n in paper_goals}
        if expanded==wanted: break
        wanted=expanded
    return [n for n,a in info if n in wanted]

def native_judgement(run,requested,deps,result):
    log=run/'tamarin.log';proof=run/'analyzed.spthy'
    text=log.read_text(errors='replace') if log.exists() else ''
    summary=core.parse_summary(text)
    excerpt=core.native_summary(text)
    warning=bool(re.search(r'wellformedness checks? failed|well-formedness checks? failed|quit-on-warning mode selected',text,re.I))
    complete=(result['termination']=='EXIT' and result['exit_code']==0 and bool(excerpt)
              and proof.is_file() and not warning)
    status=result['termination'] if result['termination']!='EXIT' else ('COMPLETED' if complete else 'ERROR')
    deps_ok=all(summary.get(n,{}).get('raw_status')=='VERIFIED' for n in deps)
    rows=[]
    for n in requested:
        raw=summary.get(n,{}).get('raw_status','MISSING_SUMMARY_ROW')
        accepted=raw if complete and deps_ok else (status if not complete else 'DEPENDENCY_INCOMPLETE')
        rows.append({'lemma':n,'status':accepted,'steps':summary.get(n,{}).get('steps')})
    if excerpt: (run/'native_summary.txt').write_text(excerpt)
    return {'run_status':status,'dependencies_verified':deps_ok,'dependencies':deps,
            'requested':requested,'rows':rows,'native_summary':summary,
            'log_sha256':core.sha(log) if log.exists() else None,
            'proof_sha256':core.sha(proof) if proof.exists() else None}

def tool_output(cmd):
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=30)
    if p.returncode: raise RuntimeError('Tool check failed: '+p.stdout)
    return p.stdout

def config_for(model):
    for name in ['tamarin-prover','maude','dot']:
        if not shutil.which(name): raise FileNotFoundError('Missing required tool: '+name)
    binary=Path(shutil.which('tamarin-prover')).resolve()
    helptext=tool_output([str(binary),'--help'])
    for flag in ['--prove','--parse-only','--quit-on-warning','--output','--saturation','--open-chains']:
        if flag not in helptext: raise RuntimeError('Unsupported flag: '+flag)
    source=ROOT/'models'/MANIFEST[model]['file']
    cfg={'model':model,'source_sha256':core.sha(source),'oracle_sha256':core.sha(ROOT/'models/oracle'),
         'binary_sha256':core.sha(binary),'tamarin_version':tool_output([str(binary),'--version']),
         'maude_version':tool_output(['maude','--version']),
         'timeout':int(os.environ.get('TIMEOUT_SECONDS','900')),
         'heap':os.environ.get('HEAP_LIMIT','3G'),'threads':int(os.environ.get('THREADS','2')),
         'derivcheck':int(os.environ.get('DERIVCHECK_TIMEOUT','120')),
         'saturation':int(os.environ.get('SATURATION','1')),
         'open_chains':int(os.environ.get('OPEN_CHAINS','3')),'workflow':'v5-proof-checkpoints-1'}
    if min(cfg[k] for k in ['timeout','threads','derivcheck','saturation','open_chains'])<1:
        raise ValueError('Resource limits must be positive')
    if not re.fullmatch(r'[1-9]\d*[kKmMgG]',cfg['heap']): raise ValueError('Invalid HEAP_LIMIT')
    return binary,source,cfg

def collect(directory,source,cfg):
    """A resumed proof must have an intact input/output/log provenance chain."""
    accepted={};state={};checkpoint=None
    for p in sorted(directory.glob('*/run_result.json')):
        r=json.loads(p.read_text());run=p.parent
        if r.get('source_sha256')!=cfg['source_sha256']: continue
        inp=run/'input.spthy';log=run/'tamarin.log';proof=run/'analyzed.spthy'
        parent=r.get('parent_checkpoint')
        parent_ok=(r.get('input_sha256')==cfg['source_sha256']) if parent is None else (
            parent in accepted and r.get('input_sha256')==accepted[parent])
        intact=(parent_ok and inp.is_file() and core.sha(inp)==r.get('input_sha256')
                and log.is_file() and core.sha(log)==r.get('log_sha256'))
        valid=(intact and r.get('run_status')=='COMPLETED' and r.get('dependencies_verified') is True and proof.is_file()
               and core.sha(proof)==r.get('proof_sha256'))
        if valid:
            accepted[run.name]=r['proof_sha256']
            checkpoint=proof
        for row in r.get('rows',[]):
            n=row['lemma'];value={**row,'evidence':str(p.relative_to(ROOT)),
                                'invocation_wall_seconds':r.get('wall_seconds')}
            if row['status']=='VERIFIED' and not valid: value['status']='ARTIFACT_UNAVAILABLE'
            if value['status']=='VERIFIED' or state.get(n,{}).get('status')!='VERIFIED' or value['status']=='FALSIFIED':
                state[n]=value
    return state,checkpoint

def export(states,models=('aka','ho')):
    out=ROOT/'results';out.mkdir(exist_ok=True)
    rows=[]
    for model in models:
        for goal in MANIFEST[model]['paper_goals']:
            row=states.get(model,{}).get(goal,{'status':'NOT_RUN'})
            rows.append({'model':model,'lemma':goal,'status':row['status'],'steps':row.get('steps',''),
                         'invocation_wall_seconds':row.get('invocation_wall_seconds',''),
                         'evidence':row.get('evidence','')})
    prefix='formal_verification' if tuple(models)==('aka','ho') else 'joint_verification'
    fields=['model','lemma','status','steps','invocation_wall_seconds','evidence']
    with (out/(prefix+'.tsv')).open('w',newline='',encoding='utf-8') as f:
        writer=csv.DictWriter(f,fieldnames=fields,delimiter='\t',lineterminator='\n')
        writer.writeheader();writer.writerows(rows)
    core.write_json(out/(prefix+'.json'),rows)
    lines=['Formal Verification — exact-model machine results','',f"{'Model':7} {'Lemma':29} {'Status':25} Steps"]
    lines += [f"{r['model']:7} {r['lemma']:29} {r['status']:25} {r['steps'] or ''}" for r in rows]
    (out/(prefix+'.txt')).write_text('\n'.join(lines)+'\n')
    return lines

def run_model(model,args,states,report_models):
    binary,source,cfg=config_for(model)
    key=hashlib.sha256(json.dumps(cfg,sort_keys=True).encode()).hexdigest()[:12]
    directory=ROOT/'results'/model/(cfg['source_sha256'][:12]+'-'+key)
    directory.mkdir(parents=True,exist_ok=True);core.write_json(directory/'config.json',cfg)
    info=lemma_info(source.read_text());src_goals=[n for n,a in info if 'sources' in a]
    goals=requested_plan(info,MANIFEST[model]['paper_goals'],args.goal)
    plan=(['sources'] if src_goals else [])+goals
    state,checkpoint=collect(directory,source,cfg) if not args.fresh else ({},None)
    states[model]=state;export(states,report_models)
    for target in plan:
        requested=src_goals if target=='sources' else [target]
        if requested and all(state.get(n,{}).get('status')=='VERIFIED' for n in requested): continue
        deps=dependencies(info,target)
        if any(state.get(n,{}).get('status')!='VERIFIED' for n in deps):
            state[target]={'status':'BLOCKED_DEPENDENCY'}
            export(states,report_models);continue
        stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
        run=directory/(stamp+'-'+target);run.mkdir()
        input_file=run/'input.spthy';shutil.copyfile(checkpoint or source,input_file)
        shutil.copyfile(ROOT/'models/oracle',run/'oracle');(run/'oracle').chmod(0o755)
        rts=['+RTS',f"-N{cfg['threads']}",f"-M{cfg['heap']}",'-RTS']
        parsed=core.run_process([str(binary),str(input_file),'--parse-only']+rts,run/'parse.log',120)
        if parsed['exit_code'] or parsed['termination']!='EXIT':
            state.update({n:{'status':'PARSE_ERROR'} for n in requested});export(states,report_models)
            return 2
        cmd=[str(binary),str(input_file),'--quit-on-warning',f"--derivcheck-timeout={cfg['derivcheck']}",
             f"--saturation={cfg['saturation']}",f"--open-chains={cfg['open_chains']}",
             '--output='+str(run/'analyzed.spthy')]+['--prove='+n for n in requested]+rts
        core.write_json(run/'command.json',cmd)
        print(f'\n[{model}] proving {target}; previous completed proofs retained',flush=True)
        result=core.run_process(cmd,run/'tamarin.log',cfg['timeout'])
        result.update(native_judgement(run,requested,deps,result))
        result.update(source_sha256=cfg['source_sha256'],input_sha256=core.sha(input_file),
                      parent_checkpoint=checkpoint.parent.name if checkpoint else None,target=target)
        core.write_json(run/'run_result.json',result)
        for row in result['rows']:
            state[row['lemma']]={**row,'evidence':str((run/'run_result.json').relative_to(ROOT)),
                                 'invocation_wall_seconds':result['wall_seconds']}
        if result['run_status']=='COMPLETED' and result['dependencies_verified']:
            checkpoint=run/'analyzed.spthy'
        export(states,report_models)
        print('STATUS:',', '.join(n+': '+state[n]['status'] for n in requested),flush=True)
        if result['termination']=='INTERRUPTED': return 130
        if target=='sources' and any(state[n]['status']!='VERIFIED' for n in requested):
            for goal in goals: state[goal]={'status':'DEPENDENCY_INCOMPLETE'}
            export(states,report_models);return 3
    return 0 if all(state.get(g,{}).get('status')=='VERIFIED' for g in goals) else 3

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('model',nargs='?',choices=['paper','aka','ho','joint'],default='paper')
    ap.add_argument('goal',nargs='?');ap.add_argument('--fresh',action='store_true')
    args=ap.parse_args();states={}
    report_models=('joint',) if args.model=='joint' else ('aka','ho')
    selected=['ho','aka'] if args.model=='paper' else [args.model]
    rc=0
    for model in selected:
        try: code=run_model(model,args,states,report_models)
        except FileNotFoundError as e:
            print(e,file=sys.stderr)
            for item in selected:
                states[item]={g:{'status':'TOOL_UNAVAILABLE'} for g in MANIFEST[item]['paper_goals']}
            rc=127;break
        rc=rc or code
        if code==130: break
    # A single-model rerun must retain valid results from the other local
    # model, rather than replacing them with NOT_RUN in the combined table.
    if rc!=127:
        for model in report_models:
            if model in states: continue
            _,source,cfg=config_for(model)
            key=hashlib.sha256(json.dumps(cfg,sort_keys=True).encode()).hexdigest()[:12]
            directory=ROOT/'results'/model/(cfg['source_sha256'][:12]+'-'+key)
            states[model]=collect(directory,source,cfg)[0] if directory.exists() else {}
    print('\n'+'\n'.join(export(states,report_models)))
    return rc

if __name__=='__main__':
    try: sys.exit(main())
    except (RuntimeError,ValueError,subprocess.TimeoutExpired) as error:
        print('ERROR:',error,file=sys.stderr);sys.exit(2)
