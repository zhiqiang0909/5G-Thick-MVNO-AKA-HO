"""Small native-output/process helpers. Protocol claims are checked by Tamarin."""
import hashlib,json,os,re,signal,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
ROW=re.compile(r"^\s*(\w+)\s*\((all-traces|exists-trace)\):\s*(.*?)\s*\((\d+)\s+steps?\)\s*$",re.M)

def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as f:
        for chunk in iter(lambda:f.read(1024*1024),b""):
            h.update(chunk)
    return h.hexdigest()


def write_json(path,value):
    temp=path.with_suffix(path.suffix+".tmp")
    temp.write_text(json.dumps(value,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    temp.replace(path)


def native_summary(text):
    hits=list(re.finditer(r"(?m)^summary of summaries:\s*$",text))
    if not hits:
        return ""
    tail=text[hits[-1].start():]
    # Require a closing native summary delimiter, not an unfinished block.
    end=re.search(r"(?m)^={20,}\s*$",tail)
    return tail[:end.end()].rstrip()+"\n" if end else ""


def parse_summary(text):
    result={}
    for name,kind,label,steps in ROW.findall(native_summary(text)):
        status={"verified":"VERIFIED","analysis incomplete":"INCOMPLETE"}.get(label.strip(),"UNKNOWN")
        if re.fullmatch(r"falsified(?:\s*-\s*(?:found trace|no trace found))?",label.strip()):
            status="FALSIFIED"
        result[name]={"kind":kind,"raw_status":status,"raw_label":label,"steps":int(steps)}
    return result


def tail_text(path,n=4096):
    if not path.exists():
        return ""
    with path.open("rb") as f:
        f.seek(max(0,path.stat().st_size-n))
        return f.read().decode("utf-8",errors="replace")


def run_process(cmd,log,limit):
    print("COMMAND:",subprocess.list2cmdline(list(map(str,cmd))),flush=True)
    print("LOG:",log,flush=True)
    started=time.monotonic()
    reason="EXIT"
    with log.open("wb") as out:
        p=subprocess.Popen(list(map(str,cmd)),cwd=ROOT,stdout=out,stderr=subprocess.STDOUT,
                           start_new_session=True)
        try:
            next_notice=15
            while p.poll() is None:
                elapsed=time.monotonic()-started
                if elapsed>=limit:
                    reason="TIMEOUT"
                    break
                if elapsed>=next_notice:
                    last=tail_text(log).splitlines()
                    msg=next((l.strip() for l in reversed(last) if l.strip()),"(no output yet)")
                    print(f"[{elapsed:.0f}s] last log line: {msg[:180]}",flush=True)
                    next_notice+=15
                time.sleep(.25)
        except KeyboardInterrupt:
            reason="INTERRUPTED"
        finally:
            if reason!="EXIT":
                try: os.killpg(p.pid,signal.SIGTERM)
                except ProcessLookupError: pass
                try: p.wait(timeout=8)
                except subprocess.TimeoutExpired: pass
                # Also stop any remaining group members, including Maude.
                try: os.killpg(p.pid,signal.SIGKILL)
                except ProcessLookupError: pass
            p.wait()
    return {"exit_code":p.returncode,"termination":reason,
            "wall_seconds":round(time.monotonic()-started,3)}


