#!/usr/bin/env python3
"""Concrete trace smoke tests for Proposed_AKA_HO.spthy.

This is a small, deliberately incomplete interpreter of the term/rule subset
used by this file. It checks specified ground executions and basic structural
consistency; it neither implements Tamarin's full parser nor its proof search.
"""
from pathlib import Path
from collections import Counter
import re
import sys
import hashlib, json
TRACE=[]

ROOT = Path(__file__).resolve().parents[1]
MODE = sys.argv[1] if len(sys.argv)>1 else "joint"
PROFILE = sys.argv[2] if len(sys.argv)>2 else "focused"
FOLDER = {"focused":"models", "plain":"models", "v4":"reference_v4"}[PROFILE]
P = ROOT / FOLDER / {"aka":"Proposed_AKA.spthy", "ho":"Proposed_HO.spthy", "joint":"Proposed_AKA_HO.spthy"}[MODE]
src = re.sub(r"/\*.*?\*/|//[^\n]*", "", P.read_text(), flags=re.S).replace("[no_precomp]","")
token_re = re.compile(r"'[^']*'|~?[A-Za-z_][A-Za-z0-9_]*|[!<>,()^]")
def tokens(s): return token_re.findall(s)

class Parser:
    def __init__(self,s): self.ts=tokens(s); self.i=0
    def peek(self): return self.ts[self.i] if self.i<len(self.ts) else None
    def take(self,t=None):
        v=self.peek()
        if v is None or (t is not None and v!=t):
            raise ValueError(f"Expected {t}, got {v} in {self.ts}")
        self.i+=1
        return v
    def term(self):
        a=self.take()
        if a=="<":
            args=[self.term()]
            while self.peek()==",":
                self.take(","); args.append(self.term())
            self.take(">")
            assert len(args)>=2
            v=("tuple",*args)
        elif a=="(":
            v=self.term(); self.take(")")
        elif a.startswith("'"):
            v=("pub",a[1:-1])
        elif self.peek()=="(":
            self.take("("); args=[]
            if self.peek()!=")":
                args=[self.term()]
                while self.peek()==",":
                    self.take(","); args.append(self.term())
            self.take(")"); v=("fun",a,*args)
        elif a in ("true","DH_neutral"):
            v=("const",a)
        else:
            v=("var",a)
        while self.peek()=="^":
            self.take("^"); v=("exp",v,self.term())
        return v
    def fact(self):
        persistent=False
        if self.peek()=="!": self.take("!"); persistent=True
        n=self.take(); self.take("("); args=[]
        if self.peek()!=")":
            args=[self.term()]
            while self.peek()==",":
                self.take(","); args.append(self.term())
        self.take(")")
        return (persistent,n,tuple(args))
    def facts(self):
        fs=[]
        while self.peek() is not None:
            fs.append(self.fact())
            if self.peek()==",": self.take(",")
            else: break
        assert self.peek() is None
        return fs

def pair(*a):
    if len(a)==2: return ("pair",a[0],a[1])
    return ("pair",a[0],pair(*a[1:]))
def pub(s): return ("pub",s)
def f(n,*a): return ("fun",n,*a)
def powterm(base,expo):
    if base[:1]==("pow",):
        return ("pow",base[1],tuple(sorted(base[2]+(expo,),key=repr)))
    return ("pow",base,(expo,))

rules={}
for block in re.split(r"(?m)^rule\s+",src)[1:]:
    name,body=block.split(":",1)
    body=re.split(r"(?m)^lemma\s+",body)[0]
    defs={}
    if body.strip().startswith("let "):
        dt,body=body.split("\n  in\n",1)
        for line in dt.strip()[4:].splitlines():
            key,expr=line.strip().split("=",1)
            p=Parser(expr); defs[key.strip()]=p.term(); assert p.peek() is None
    lists=re.findall(r"\[([^\[\]]*)\]",body,re.S)
    if "--[" in body:
        assert len(lists)==3,(name,lists)
        lhs,acts,rhs=map(lambda z:Parser(z).facts(),lists)
    else:
        assert len(lists)==2,(name,lists)
        lhs,rhs=map(lambda z:Parser(z).facts(),lists); acts=[]
    rules[name.strip()]=(defs,lhs,acts,rhs)

def vars_in(t,defs,stack=()):
    if t[0]=="var":
        v=t[1]
        if v in defs:
            assert v not in stack
            return vars_in(defs[v],defs,stack+(v,))
        return {v}
    if t[0] in ("pub","const"): return set()
    args=t[2:] if t[0]=="fun" else t[1:]
    return set().union(*(vars_in(a,defs,stack) for a in args))
arity={}
for n,(defs,lhs,acts,rhs) in rules.items():
    bound=set().union(*(vars_in(a,defs) for _,_,args in lhs for a in args))
    used=set().union(*(vars_in(a,defs) for _,_,args in acts+rhs for a in args))
    assert used<=bound,(n,used-bound)
    for _,fact,args in lhs+acts+rhs:
        if fact in arity: assert arity[fact]==len(args),(n,fact)
        arity[fact]=len(args)
print("PASS: all rule bodies parsed by the smoke-test subset parser; RHS/action variables bound.")

class World:
    def __init__(self):
        self.linear=Counter(); self.persistent=set()
        self.knowledge=set(); self.events=[]; self.step=0
    def add_knowledge(self,v):
        self.knowledge.add(v)
        if v[:1]==("pair",):
            self.add_knowledge(v[1]); self.add_knowledge(v[2])
    def knows(self,v):
        if v in self.knowledge or v[0]=="pub" or v==("const","true"): return True
        if v[0]=="fresh": return False
        if v[0]=="pair": return self.knows(v[1]) and self.knows(v[2])
        if v[0]=="fun":
            return all(self.knows(x) for x in v[2:])
        if v[0]=="pow":
            base,exps=v[1:]
            if self.knows(base) and all(self.knows(x) for x in exps): return True
            for w in self.knowledge:
                if w[0]=="pow" and w[1]==base:
                    rem=Counter(exps)-Counter(w[2])
                    if not (Counter(w[2])-Counter(exps)) and all(self.knows(x) for x in rem):
                        return True
        return False
    def fire(self,n,env=None):
        env=dict(env or {})
        if n=="UE_IA_Accept" and n not in rules:
            matches=[args for fact,args in self.persistent if fact=="CNResponse"
                     and args[0]==env["uid"] and args[1]==env["c0"] and args[2]==env["t"]
                     and powterm(pub("g"),args[3])==env["y"] and args[4]==env["t4"]]
            if matches:
                n="UE_IA_Accept_Issued";env["b"]=matches[0][3]
            else:
                n="UE_IA_Accept_Constructed"
                env["skcn"]=next(args[0] for fact,args in self.persistent if fact=="CNKey")
        defs,lhs,acts,rhs=rules[n]
        required=set().union(*(vars_in(a,defs) for _,_,args in lhs+acts+rhs for a in args))
        alloc={args[0][1] for _,fact,args in lhs if fact=="Fr"}
        for v in required-alloc:
            if v.startswith("~"):
                if v not in env and v[1:] in env:
                    env[v]=env[v[1:]]
                assert v in env and env[v][:1]==("fresh",),(n,"fresh-sort mismatch",v)
        for _,fact,args in lhs:
            if fact=="Fr":
                v=args[0][1]
                assert v not in env,(n,v)
                env[v]=("fresh",f"{self.step+1}:{n}:{v}")
        def ev(t):
            typ=t[0]
            if typ=="var":
                v=t[1]
                return ev(defs[v]) if v in defs else env[v]
            if typ in ("const","pub"): return t
            if typ=="tuple": return pair(*(ev(a) for a in t[1:]))
            if typ=="exp": return powterm(ev(t[1]),ev(t[2]))
            if typ=="fun":
                name=t[1]; a=tuple(ev(x) for x in t[2:])
                if name=="verify":
                    sig,msg,pk=a
                    return ("const","true") if sig[:2]==("fun","sign") and sig[2]==msg and pk==f("pk",sig[3]) else ("const","false")
                return f(name,*a)
            raise ValueError(t)
        def inst(F):
            p,n,args=F; return p,n,tuple(ev(a) for a in args)
        need=Counter()
        for p,fact,args in map(inst,lhs):
            if fact=="Fr": continue
            if fact=="In":
                assert self.knows(args[0]),(n,"undeliverable In",args[0])
            elif p:
                assert (fact,args) in self.persistent,(n,"missing persistent",fact)
            else:
                need[(fact,args)]+=1
        assert not need-self.linear,(n,"missing linear state",need-self.linear)
        ae=list(map(inst,acts))
        for _,fact,args in ae:
            if fact=="Eq": assert args[0]==args[1],(n,"Eq failed")
            if fact=="Neq": assert args[0]!=args[1],(n,"Neq failed")
            if fact=="InitCN": assert not any(z[1]=="InitCN" for z in self.events)
            if fact=="CNProcessedX" and "restriction CN_X_Once:" in src:
                assert not any(en=="CNProcessedX" and ea==args for _,en,ea in self.events),(n,"duplicate CN X")
        self.step+=1; self.linear.subtract(need)
        for p,fact,args in map(inst,rhs):
            if fact=="Out": self.add_knowledge(args[0])
            elif p: self.persistent.add((fact,args))
            else: self.linear[(fact,args)]+=1
        self.events.extend((self.step,fact,args) for _,fact,args in ae)
        TRACE.append((n,ae,[inst(x) for x in rhs if x[1]=="Out"]))
        ret=dict(env)
        ret.update({v:ev(("var",v)) for v in defs})
        # Strip fresh-variable prefixes for convenience only.
        ret.update({v[1:]:x for v,x in env.items() if v.startswith("~")})
        return ret
    def rejects(self,n,env):
        try: self.fire(n,env)
        except AssertionError: return
        raise AssertionError(f"Unexpected acceptance by {n}")

def select(d,*keys): return {k:d[k] for k in keys}
def init():
    w=World()
    cn=w.fire("Init_CN")
    cpk=f("pk",cn["skcn"]); ipk=f("pk",cn["skissuer"])
    ue=w.fire("Enroll_UE",{"cpk":cpk})
    g0=w.fire("Register_GNB",{"isk":cn["skissuer"]})
    g1=w.fire("Register_GNB",{"isk":cn["skissuer"]})
    return w,cn,cpk,ipk,ue,g0,g1


def honest_aka(w,cn,cpk,ipk,ue,g0,g1,before_accept_reveal=False):
    u=select(ue,"u","pid","xu")
    g=select(g0,"g","gid","xg","san","cert")
    choice=w.fire("UE_Select_IA",u|{"g":g["g"]})
    inv=w.fire("GNB_IA_Invite",g)
    r=w.fire("UE_IA_Request",u|{"g":g["g"],"local":choice.get("local"),"ipk":ipk}
              |select(inv,"qg","sp","cert","t1","sc","bg","rg"))
    badfwd=g|{"u":u["u"]}|select(inv,"bg","rg")|select(r,"x","c0","t2","pi")
    w.rejects("GNB_IA_Forward",badfwd|{"pi":pub("forged")})
    w.rejects("GNB_IA_Forward",badfwd|{"t2":pub("wrong-transcript")})
    fwd=w.fire("GNB_IA_Forward",g|{"u":u["u"]}|select(inv,"bg","rg")
               |select(r,"x","c0","t2","pi"))
    badissue={"skcn":cn["skcn"],"u":u["u"],"g":g["g"]}|select(r,"x","c0","bg","t2","pi")|select(fwd,"t3","pf")
    w.rejects("CN_IA_Issue",badissue|{"pf":pub("forged")})
    w.rejects("CN_IA_Issue",badissue|{"t3":pub("wrong-forwarding-context")})
    issue=w.fire("CN_IA_Issue",{"skcn":cn["skcn"],"u":u["u"],"g":g["g"]}
                |select(r,"x","c0","bg","t2","pi")|select(fwd,"t3","pf"))
    replay={"skcn":cn["skcn"],"u":u["u"],"g":g["g"]}|select(r,"x","c0","bg","t2","pi")|select(fwd,"t3","pf")
    if "restriction CN_X_Once:" in src:
        w.rejects("CN_IA_Issue",replay)
        print("PASS: selected duplicate CN issuance rejected by the modeled cache restriction.")
    else:
        w.fire("CN_IA_Issue",replay)
        print("OBSERVED: V3 accepts duplicate CN issuance for the same M3/X (limited ground trace).")
    relay={"g":g["g"],"u":u["u"],"d3":fwd["d3"],"t":fwd["t"],"cpk":cpk}
    # Wrong signature: all fields are public, but the signature is invalid.
    w.rejects("GNB_IA_Relay",relay|select(issue,"y","cc")|{"alpha":pub("forged")})
    w.fire("GNB_IA_Relay",relay|select(issue,"y","cc","alpha"))
    if before_accept_reveal:
        w.fire("Reveal_CN",{"skcn":cn["skcn"]})
        assert not w.knows(issue["uid"])
    acc=w.fire("UE_IA_Accept",{"u":u["u"],"g":g["g"],"qg":inv["qg"],"cpk":cpk}
               |select(r,"a","ru","c0","t")|select(issue,"y","uid","t4","sig"))
    assert acc["k"]==issue["k"] and acc["sid"]==issue["sid"]
    kc=w.fire("UE_IA_KeyConfirmation",{"u":u["u"]}|select(acc,"sid","k"))
    kcenv={"u":u["u"],"g":g["g"]}|select(acc,"sid","k")|select(kc,"payload","tag")
    w.rejects("CN_IA_KeyConfirmation",kcenv|{"tag":pub("forged")})
    w.fire("CN_IA_KeyConfirmation",kcenv)
    assert not w.knows(acc["k"])


    return acc, {"uid":issue["uid"],"ru":r["ru"],"c0":r["c0"]}


def honest_ho(w,cn,cpk,ipk,ue,g1,cred):
    u=select(ue,'u','pid','xu')
    g2=select(g1,"g","gid","xg","san","cert")
    ch=w.fire("UE_Select_HO",u|cred|{"g":g2["g"]})
    hi=w.fire("GNB_HO_Invite",g2)
    hr=w.fire("UE_HO_Request",u|cred|{"g":g2["g"],"local":ch.get("local"),"ipk":ipk}
              |select(hi,"qg","sp","cert","t1","sc","ng"))
    he={"g":g2["g"],"xg":g2["xg"],"u":u["u"],"uid":cred["uid"],"m1":hi["m1"]}
    he|=select(hr,"cu","tu","pi")
    w.rejects("GNB_HO_Acknowledge",he|{"pi":pub("forged-proof")})
    w.rejects("GNB_HO_Acknowledge",he|{"tu":pub("wrong-context")})
    ha=w.fire("GNB_HO_Acknowledge",he)
    w.rejects("GNB_HO_Acknowledge",he)
    uho={"u":u["u"],"g":g2["g"],"qg":hi["qg"],"uid":cred["uid"],"m1":hi["m1"],"m2":hr["m2"]}
    w.rejects("UE_HO_Accept",uho|{"ack":pub("forged")})
    w.fire("UE_HO_Accept",uho|{"ack":ha["ack"]})
    # Every actual commit in this selected trace has a prior matching running.
    for i,name,args in w.events:
        if name=="Commit":
            a,b,t=args
            assert any(j<i and en=="Running" and ea==(b,a,t) for j,en,ea in w.events)
    print("PASS: selected honest HO, transcript binding, forged proof/ACK and replay rejection.")


def compromised_aka():
    w,cn,cpk,ipk,ue,g0,g1=init()
    u=select(ue,"u","pid","xu")
    g=select(g0,"g","gid","xg","san","cert")
    w.fire("Reveal_UE",u)
    inv=w.fire("GNB_IA_Invite",g)
    attack=u|{"a":pub("chosen_a"),"ru":pub("chosen_ru"),"t2":pub("chosen_t2"),
              "bg":inv["bg"]}
    pr=w.fire("Attacker_Prove_I",attack)
    fwd=w.fire("GNB_IA_Forward",g|{"u":u["u"],"rg":inv["rg"],"bg":inv["bg"],"t2":attack["t2"]}
               |select(pr,"x","c0","pi"))
    issue=w.fire("CN_IA_Issue",{"skcn":cn["skcn"],"u":u["u"],"g":g["g"],"bg":inv["bg"],"t2":attack["t2"]}
                 |select(pr,"x","c0","pi")|select(fwd,"t3","pf"))
    w.fire("GNB_IA_Relay",{"g":g["g"],"u":u["u"],"d3":fwd["d3"],"t":fwd["t"],"cpk":cpk}|select(issue,"y","cc","alpha"))
    assert w.knows(issue["k"])
    payload=pub("chosen_payload")
    w.fire("CN_IA_KeyConfirmation",{"u":u["u"],"g":g["g"],"payload":payload,"tag":f("mac",issue["k"],payload)}
           |select(issue,"sid","k"))
    print("PASS: prior UE-key compromise permits a known-key impersonation and CN confirmation, as intended.")
    return w,cn,cpk,ipk,ue,g0,g1,issue,attack,pr


def compromised_ho(w, ue, g1, uid, ru, c0, reveal_key=True, reveal_credential=False):
    u=select(ue,"u","pid","xu")
    g=select(g1,"g","gid","xg","san","cert")
    if reveal_key:
        w.fire("Reveal_UE",u)
    if reveal_credential:
        w.fire("Reveal_HO_Credential",{"u":u["u"],"uid":uid,"ru":ru,"c0":c0})
    hi=w.fire("GNB_HO_Invite",g)
    witness=u|{"uid":uid,"ru":ru,"r":pub("attack_ho_r"),
               "tu":pub("attack_ho_tu"),"m1":hi["m1"]}
    pr=w.fire("Attacker_Prove_H",witness)
    w.fire("GNB_HO_Acknowledge",{"g":g["g"],"xg":g["xg"],"u":u["u"],
            "uid":uid,"m1":hi["m1"]}|select(pr,"cu","tu","pi"))
    assert any(name=="GNBDoneHO" for _,name,_ in w.events)
    print("PASS: known enrolled witness and valid credential permit attacker HO proof.")

w,cn,cpk,ipk,ue,g0,g1=init()
u=select(ue,"u","pid","xu")
if MODE in ("aka","joint"):
    acc,cred=honest_aka(w,cn,cpk,ipk,ue,g0,g1)
    print("PASS: honest AKA, matching keys, invalid CN signature and KC rejected.")
    if MODE=="joint":
        honest_ho(w,cn,cpk,ipk,ue,g1,cred)
    # Test credential-only and then long-term-key compromise, independently
    # of the actual proof search.
    w.fire("Reveal_HO_Credential",{"u":u["u"]}|cred)
    assert any(name=="RevealCredential" for _,name,_ in w.events)
    assert not any(name=="RevealUEKey" for _,name,_ in w.events)
    assert not w.knows(acc["k"])
    if MODE=="joint":
        # A credential opening alone does not enable a proof without xu.
        g=select(g1,"g","gid","xg","san","cert")
        hi=w.fire("GNB_HO_Invite",g)
        w.rejects("Attacker_Prove_H",u|cred|{"r":pub("r"),"tu":pub("t"),"m1":hi["m1"]})
    w.fire("Reveal_UE",u)
    w.fire("Reveal_GNB",select(g0,"g","gid","xg","san","cert"))
    w.fire("Reveal_CN",{"skcn":cn["skcn"]})
    assert not w.knows(acc["k"])
    print("PASS: selected established key not derived after credential and long-term disclosures (limited checker).")
    a,acn,acpk,aipk,aue,ag0,ag1,issue,chosen,pr=compromised_aka()
    if MODE=="joint":
        # The compromised UE chose its own DH exponent and can decrypt the
        # actual CN credential message. Explicitly check that deduction.
        assert a.knows(issue["cc"]) and a.knows(issue["k0"])
        a.add_knowledge(issue["cc"][2])
        assert a.knows(issue["uid"])
        compromised_ho(a,aue,ag1,issue["uid"],chosen["ru"],pr["c0"],False)
elif MODE=="ho":
    h=w.fire("Issue_HO_Honest",u)
    cred=select(h,"uid","ru","c0")
    honest_ho(w,cn,cpk,ipk,ue,g1,cred)
    w.fire("Reveal_HO_Credential",{"u":u["u"]}|cred)
    hi=w.fire("GNB_HO_Invite",select(g0,"g","gid","xg","san","cert"))
    w.rejects("Attacker_Prove_H",u|cred|{"r":pub("r"),"tu":pub("t"),"m1":hi["m1"]})
    w.fire("Reveal_UE",u)
    h2=w.fire("Attacker_Obtain_HO_Credential",u|{"ru":pub("attacker_ru")})
    compromised_ho(w,ue,g0,h2["uid"],pub("attacker_ru"),h2["c0"],False)
else:
    raise ValueError(MODE)

# Every actual action with an ideal proof check or credential use must match
# an earlier generation/issuance in the selected traces.
for i,name,args in w.events:
    if name.startswith("ProofChecked"):
        expected="ProofMade"+name.removeprefix("ProofChecked")
        assert any(j<i and e==expected and a==args for j,e,a in w.events)
    if name=="CredentialUsed":
        assert any(j<i and e=="IssuedCredential" and a==args for j,e,a in w.events)
print("PASS: selected proof-origin and issuance-origin events agree.")

def compromised_cn_response(uid_kind="public"):
    w,cn,cpk,ipk,ue,g0,g1=init()
    u=select(ue,"u","pid","xu")
    g=select(g0,"g","gid","xg","san","cert")
    choice=w.fire("UE_Select_IA",u|{"g":g["g"]})
    inv=w.fire("GNB_IA_Invite",g)
    r=w.fire("UE_IA_Request",u|{"g":g["g"],"local":choice.get("local"),"ipk":ipk}
             |select(inv,"qg","sp","cert","t1","sc","bg","rg"))
    w.fire("Reveal_CN",{"skcn":cn["skcn"]})
    b=pub("attacker-exponent")
    y=powterm(pub("g"),b)
    z=powterm(r["x"],b)
    k0=f("kdf2",z,f("h",pair(r["t"],y)))
    uid=pub("attacker-chosen-UID")
    if uid_kind=="fresh":
        uid=("fresh","attacker-generated-known-UID");w.add_knowledge(uid)
    elif uid_kind=="compound":
        uid=pair(pub("attacker-chosen"),f("h",pub("compound-UID")))
    t4=pub("attacker-chosen-time")
    sig=f("sign",pair(uid,r["c0"],r["t"],y,t4),cn["skcn"])
    assert w.knows(f("senc",pair(uid,t4,sig),k0))
    acc=w.fire("UE_IA_Accept",{"u":u["u"],"g":g["g"],"cpk":cpk,"qg":inv["qg"],
               "y":y,"uid":uid,"t4":t4,"sig":sig}|select(r,"a","ru","c0","t"))
    assert w.knows(acc["k"])
    # The credential is deliberately unissued. Revealing the credential
    # still works, and HO cannot use it as a valid authorized credential.
    cred={"uid":uid,"ru":r["ru"],"c0":r["c0"]}
    w.fire("Reveal_HO_Credential",{"u":u["u"]}|cred)
    if MODE=="joint":
        g2=select(g1,"g","gid","xg","san","cert")
        h=w.fire("UE_Select_HO",u|cred|{"g":g2["g"]})
        hi=w.fire("GNB_HO_Invite",g2)
        w.rejects("UE_HO_Request",u|cred|{"g":g2["g"],"ipk":ipk,"local":h.get("local")}
                  |select(hi,"qg","sp","cert","t1","sc","ng"))
    print("PASS: prior CN signing-key compromise still permits a forged, known-key response with a non-fresh UID.")

def compromised_gnb_proof():
    w,cn,cpk,ipk,ue,g0,g1=init()
    g=select(g0,"g","gid","xg","san","cert")
    if MODE in ("aka","joint"):
        env=g|{"rg":pub("chosen-opening"),"t":pub("chosen-request"),"t3":pub("chosen-t3")}
        w.rejects("Attacker_Prove_F",env)
        w.fire("Reveal_GNB",g)
        pf=w.fire("Attacker_Prove_F",env)
        assert w.knows(pf["pi"])
    else:
        w.fire("Reveal_GNB",g)
    if MODE in ("ho","joint"):
        p=w.fire("Attacker_Prove_ACK",g|{"m1":pub("arbitrary-m1"),"m2":pub("arbitrary-m2")})
        assert w.knows(p["pi"])
    print("PASS: compromised gNB retains witness-based proof-generation abilities.")

if MODE in ("aka","joint"):
    compromised_cn_response()
compromised_gnb_proof()
print("TRACE_DIGEST="+hashlib.sha256(json.dumps(TRACE,sort_keys=True).encode()).hexdigest())
# Compare the original protocol events and public outputs across V4 and V5.
compat=[]
for rn,acts,outs in TRACE:
    if rn in ("UE_IA_Accept_Issued","UE_IA_Accept_Constructed"): rn="UE_IA_Accept"
    acts=[a for a in acts if a[1] not in {"UEKeyCreated","CNKeyCreated"}]
    compat.append((rn,acts,outs))
print("COMPATIBLE_TRACE_DIGEST="+hashlib.sha256(json.dumps(compat,sort_keys=True).encode()).hexdigest())

if MODE in ("aka","joint"):
    compromised_cn_response("fresh")
    compromised_cn_response("compound")
    w2,cn2,cpk2,ipk2,ue2,g02,g12=init()
    honest_aka(w2,cn2,cpk2,ipk2,ue2,g02,g12,before_accept_reveal=True)
    print("PASS: source partition covers known fresh/compound forged UIDs and issued responses with unknown UID after CN disclosure.")
print("LIMITATION: selected ground traces only; incomplete intruder and DH semantics; no Tamarin proof.")
