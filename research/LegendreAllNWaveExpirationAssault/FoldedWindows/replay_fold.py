"""Scaled quotient pulses, compared independently with Newton D,T on the same addresses."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt, prod
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"CrescentGrid"))
from replay_powers import frozen,pulse,cube_root,LARGE,towers,subsets

FIELDS="N k z b P raw folded extra primeRays allRays price".split()+[
    f"{cut}_{mode}" for cut in ("off","short","full") for mode in ("unit","plain","rail","delete","twice")]
def sweep(source):
    with TemporaryDirectory(dir=HERE/".work") as tmp:
        exe=Path(tmp)/"sweep"
        opt="-O2" if os.environ.get("PYTHONHASHSEED")=="17" else "-O3"
        subprocess.run(["g++","-std=c++17",opt,"-Wall","-Wextra","-Werror",
                        source,"-o",exe],cwd=HERE,check=True,timeout=60)
        return subprocess.check_output([exe],cwd=HERE,timeout=180)


def species(n,tally,example):
    L=n*n
    U=L+2*n
    z=cube_root(U)
    b=isqrt(z)
    k=n.bit_length()-2
    src=frozen(n)
    t=Counter(N=n,k=k,b=b,z=z)
    groups=defaultdict(Counter)
    seen=set()
    for D in range(1,z+1):
        if D*isqrt(U//D)**2>L:
            t["allRays"]+=1
            t["primeRays"]+=D in src
    for x in range(L+1,U+1):
        F=towers(x,src)
        prime=len(F)==1 and F[0][0]==x
        # Independent path. Enumerate the squarefree divisors of the amplitude.
        factors=[(p,sum(pulse(p**i,v) for i in range(1,v.bit_length()+1))) for p,v in F]
        T=prod(p**(v//2) for p,v in factors)
        D=prod(p for p,v in factors if v%2)
        assert D*T*T==x and D>1
        if D in seen:raise AssertionError((n,x,D))
        seen.add(D)
        halves={}
        for S in subsets([p for p,v in factors if v>=2]):
            e=prod(S)
            if e>z:continue
            tau=prod(v+1-2*int(p in S) for p,v in factors)
            assert tau%2==0
            halves[e]=tau//2
            if n<=100 or (n,x)==(210,44149):
                short=[d for d in range(1,n//e+1) if pulse(e*e*d,x)]
                assert len(short)==tau//2
                tally["scaled_half_count"]+=1
        full=sum(halves.values())%2
        assert full>=prime
        if full and not prime:
            assert D<=z and D in src
            tally["full_fold_exception"]+=1
        t.update(P=prime,raw=halves[1]%2,folded=full,extra=full-prime)
        tally["canonical_newton_DT2_and_recovery"]+=1
        if pulse(2,x) or pulse(3,x):continue
        cell=((x-L-1)//(2*k),x%12)
        t["price"]+=sum(pulse(a*a,x) for a in range(k+1,n+1))
        for mode,R in (("off",1),("short",k),("full",z)):
            marked=sum(h for e,h in halves.items() if e<=R)
            t[mode+"_unit"]+=marked%2
            groups[mode+"_plain"][cell[0]]+=marked
            groups[mode+"_rail"][cell]+=marked
            groups[mode+"_delete"][cell]+=marked*int(not prime)
            groups[mode+"_twice"][cell]+=marked*2*int(len(F)%2==0)
            if mode=="short" and marked%2 and not prime:assert k<T
        if n<=100:
            w=Fraction(1 if x%4==1 else -1,x*x)
            assert w*full==w*int(prime)+w*int(full and not prime)
            tally["catalanWeightQ_projection_mod4_"+str(x%4)]+=1
        kind="first_unit_error" if full and not prime else None
        if (n,x) in [(30,901),(210,44149),(30,911),(30,931)]:kind=str(x)
        if kind and kind not in example:
            W=210 if n==210 else 30
            example[kind]=dict(N=n,x=x,W=W,wave_slot=divmod(x,W),rail_cell=cell,D=D,T=T,
                prime=prime,exponents=factors,short_half=halves,bit=full,
                scale_modulus_cofactor=[[e,e*e*d,x//(e*e*d)] for e in sorted(halves)
                    for d in range(1,n//e+1) if pulse(e*e*d,x)])
    for key,g in groups.items():t[key]=sum(m%2 for m in g.values())
    return [t[key] for key in FIELDS]


def run():
    raw=sweep("fold_sweep.cpp")
    prev=HERE.parent/"CutWindows"
    sys.path.insert(0,str(prev))
    from replay_windows import FIELDS as prev_fields
    prev_raw=sweep("../CutWindows/windows.cpp")
    assert sha256(prev_raw).hexdigest()==json.loads((prev/"receipt_windows.json").read_text())["sweep_sha256"]
    prior={d["N"]:d for d in (dict(zip(prev_fields,map(int,row.split()),strict=True)) for row in prev_raw.splitlines())}
    summary=Counter()
    checks=Counter()
    failures=defaultdict(list)
    worst={}
    examples={}
    samples=[]
    for row,n in zip(raw.splitlines(),list(range(30,3501))+LARGE,strict=True):
        a=list(map(int,row.split()))
        t=dict(zip(FIELDS,a,strict=True))
        z=cube_root(n*n+2*n)
        k=n.bit_length()-2
        assert [n,k,z,isqrt(z)]==a[:4] and k**3<=n*n
        assert t["P"]+t["extra"]==t["folded"] and t["extra"]<=t["primeRays"]<=t["allRays"]<=z
        if n<=230 or n in [568,1326,2310]:
            calc=species(n,checks,examples)
            assert a==calc,(n,a,calc)
            summary["independent_shells"]+=1
        for layer,charge in [("off","allRays"),("full","allRays"),("short","price")]:
            assert t[layer+"_twice"]==0
            assert t[layer+"_plain"]<=t[layer+"_rail"]<=t[layer+"_unit"]
            if layer!="off":
                assert t[layer+"_delete"]<=t[charge]
                assert t[layer+"_unit"]<=t["P"]+t[charge]
            for op in ("rail","plain","delete"):
                key=layer+"_"+op
                net=t[key]-t[charge]
                worst[key]=min((net,n),worst.get(key,(net,n)))
                if op=="delete":
                    summary[key+"_false_positive"]+=net>0
                elif net<=0:failures[key].append(n)
        checks.update(short_rail_floor=1,full_rail_floor=1,width_cube=1)
        summary.update(shells=1,primes=t["P"],raw_errors=t["raw"]-t["P"],full_errors=t["extra"],
            short_floor=t["short_rail"]-t["price"],full_floor=t["full_rail"]-t["allRays"],
            full_price=t["allRays"],full_lit=t["full_rail"],short_price=t["price"])
        assert prior[n]["P"]==t["P"]
        floors=[prior[n]["clear_rail"],t["full_rail"]-t["allRays"],t["short_rail"]-t["price"]]
        summary["strongest"]+=max(floors)
        if floors.count(max(floors))==1:summary["strict_win_"+["clear","full","short"][floors.index(max(floors))]]+=1
        if n in LARGE+[30,31,32,56,169,210,568,1326,2310]:samples.append(t)
    return dict(all_checks_ok=True,summary=summary,native_operator_receipts=checks,
        carrier="N=30..3500 and extras, all addresses in (N²,N²+2N], grouped readings restricted to units of 6.",
        fold="scaledMarks from bPulse at e²d, d<=N/e, clipped quotient traversal. Squarefree e generated with #171 through sqrt(r).",
        control="Off uses e=1 only with the same full charge (invalid as a floor). Delete drops primes. Twice puts weight two only on even distinct support, which forces zero by parity.",
        reference="Separate #171 bank through N for auditing only. The allRays charge uses every integer through z, without prime labels.",
        extras=LARGE,earlier_sha256=sha256(prev_raw).hexdigest(),examples=examples,minimum_margin_N=worst,samples=samples,
        failures={k:dict(count=len(v),first=v[:25]) for k,v in failures.items()},
        sweep_sha256=sha256(raw).hexdigest(),
        sources={f:sha256((HERE/f).read_bytes()).hexdigest() for f in
            ("fold_sweep.cpp","../CrescentGrid/pulse_bank.hpp","../CrescentGrid/replay_powers.py","../CrescentGrid/replay_crescent.py")})
if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(),sort_keys=True,separators=(",",":")))
