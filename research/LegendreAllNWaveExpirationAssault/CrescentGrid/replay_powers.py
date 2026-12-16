"""Whole prime towers, complementary short marks and the square bitmap."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import prod
import os
import json
import subprocess
import tempfile
from pathlib import Path
from replay_crescent import frozen, pulse, cube_root

HERE = Path(__file__).resolve().parent
LARGE = [10000,20000,30030,50000,100003,250007,510510,1000000,2000000]
CUTS = ["full","odd","30","seventh","cube"]
SAMPLES = set(range(30,241)) | {568,1326,2310}
KEYS = "A P powers l1 energy flat excess odd high refund deleted hits mask cubic even flat_wrong flat_extra".split()


def sweep():
    with tempfile.TemporaryDirectory(dir=HERE/".work") as scratch:
        exe=Path(scratch)/"powers"
        flag="-O2" if os.environ.get("PYTHONHASHSEED")=="17" else "-O3"
        subprocess.run(["g++","-std=c++17",flag,"-Wall","-Wextra","-Werror",
                        "power_sweep.cpp","-o",exe],cwd=HERE,check=True,timeout=60)
        return subprocess.check_output([exe],timeout=180)


def towers(x,src):
    a=x
    result=[]
    for p in src:
        if not pulse(p,a):
            continue
        v=1
        for _ in range(x.bit_length()):
            if not pulse(p,a):
                break
            a//=p
            v*=p
        assert not pulse(p,a)
        result.append((p,v))
    if a>1:
        result.append((a,a))
    assert prod(v for p,v in result)==x
    return result


def subsets(F):
    for k in range(len(F)+1):
        yield from combinations(F,k)


def independent(n,z,cuts,ops,examples):
    """Traverse physical addresses first. Check every short unitary divisor two ways."""
    total=[[0]*len(KEYS) for _ in cuts]
    src=frozen(n)
    for x in range(n*n+1,n*n+2*n+1):
        labels=towers(x,src)
        blocks=sorted(v for p,v in labels)
        h=sum(v<=z for v in blocks)
        w=len(blocks)
        prime=int(labels==[(x,x)])
        shadow=any(p<=z and v>p for p,v in labels)
        assert shadow==any(p<=z and (x%(p**3))//(p*p)*(p*p)==x%(p**3) for p,v in labels)
        digits={prod(t):(-1)**sum(v<=z for v in t) for t in subsets(blocks) if prod(t)<=n}
        assert len(digits)==2**(w-1)
        if n<=120 or n in (207,568,1326,2310):
            address={d for d in range(1,n+1) if pulse(d,x)
                     and all(not pulse(p,d) or not pulse(p,x//d) for p,v in labels)}
            assert set(digits)==address
            ops["unitary_address"]+=len(address)
        D=1-sum(digits.values())
        flat=sum(1 if d<=z else -1 for d in digits if d>1)
        a=abs(D)
        assert (a==0)==(w==1) and (not h or h%2 or D==1)
        assert (w==1 and not shadow)==bool(prime)
        assert w-h<=2
        if h:
            k=blocks[0]
            faces=[s for s in subsets(blocks[1:]) if prod(s)<=n<k*prod(s)]
            assert all(tuple(v for v in blocks[1:] if v not in s) in faces for s in faces)
            assert sum((-1)**sum(v<=z for v in s) for s in faces)==1-D
            ops["power_pivot_read"]+=1
            ops["power_crossing_flip"]+=len(faces)
        ops["power_variation_digit"]+=1
        if labels[0][0]>cuts[3]:
            assert 3*h+7*(w-h)<21
            assert (1-D**2)*(D+3)*(D+5)==15*int(w==1)
            assert (1-D**2)*(16-len(digits))*int(not shadow)==15*prime
            if a>1:
                assert h==w==5 and D in (-3,-5)
                assert all(len(s)==2 for s in faces) and D==1-len(faces)
            kind="excess" if a>1 else "tower" if w==1 and not prime else "flat" if abs(flat)>1 else None
            if kind and kind not in examples:
                examples[kind]=dict(n=n,x=x,W=30,t_wave=x//30,r_slot=x%30,z=z,b=cuts[3],
                    factors=labels,short=[(d,x//d,s) for d,s in sorted(digits.items())],
                    contrast=D,flat=flat,square_hit=shadow,faces=faces if h else [])
        for i,b in enumerate(cuts):
            if labels[0][0]<=b:
                continue
            v=[1,prime,int(w==1 and not prime),a,D*D,abs(flat),int(a>1),h%2,
               int(a>1 and w>h),max(0,a-1),1-a if w>1 else 0,len(digits)-1,
               int(not shadow),(1-D*D)*(16-len(digits)) if not shadow else 0,
               1-a if w%2==0 else 0,
               int(not shadow and (1-flat**2)*(16-len(digits))!=15*prime),
               int(not shadow and not flat and not prime)]
            total[i]=[s+t for s,t in zip(total[i],v)]
    return total


def rungs(u,b):
    v=1
    for i in range(u.bit_length()+1):
        v*=b+1
        if v>u:
            return max(0,i-1)//2
    raise ValueError((u,b))


def overview(rows):
    fields=("floor","flat_floor","square_floor","even","deleted")
    res={k:sum(r[k] for r in rows) for k in KEYS}
    res["positive"]={k:sum(t[k]>0 for t in rows) for k in fields}
    res["lowest"]={k:min((t[k],t["n"]) for t in rows) for k in fields}
    res["highest_l1_over_A"]=max((Fraction(t["l1"],t["A"]),t["n"]) for t in rows)
    return res


def main():
    stream=sweep()
    rows=[list(map(int,line.split())) for line in stream.splitlines()]
    assert len(rows)==5*(3471+len(LARGE))
    ops=Counter()
    examples={}
    data={k:[] for k in CUTS}
    for i,n in enumerate([*range(30,3501),*LARGE]):
        page=rows[5*i:5*i+5]
        u=n*n+2*n
        z=cube_root(u)
        b=page[3][3]
        assert b**7<=u<(b+1)**7
        cuts=[1,2,5,b,z]
        truth=independent(n,z,cuts,ops,examples) if n in SAMPLES else None
        for j,tab in enumerate(page):
            c=cuts[j]
            assert tab[:4]==[n,z,j,c]
            if truth is not None:
                assert tab[4:]==truth[j], (n,j,tab[4:],truth[j])
            assert len(tab)==len(KEYS)+4
            t=dict(zip(KEYS,tab[4:]))
            r=rungs(u,c)
            assert t['powers']<=r and t['P']==page[0][5]
            assert t['A']+t['refund']==t['l1']+t['P']+t['powers']
            assert t['deleted']==-t['refund']<=0 and t['even']<=0
            assert t['l1']<=t['energy'] and t['flat_extra']==0
            t.update(b=c,n=n,z=z,rungs=r,floor=t['A']-t['l1']-r,
                     square_floor=t['A']-t['energy']-r, flat_floor=t['A']-t['flat']-r)
            data[CUTS[j]].append(t)
            if u<(c+1)**7:
                assert t['cubic']==15*t['P'] and t['high']==0 and r<=2
        assert data['seventh'][-1]['floor']>0
    ops.update(seventh_prime_conservation=len(data["seventh"]),
        seventh_dual_cubic=sum(r["A"] for r in data["seventh"]),
        power_variation_exact=len(rows),physical_direct_shells=len(SAMPLES))
    keep=set(LARGE)|{30,36,207,210,568,1326,2310}
    return dict(all_checks_ok=True,sweep_sha256=sha256(stream).hexdigest(),
        native_operator_receipts=ops, examples=examples,
        sources={s:sha256((HERE/s).read_bytes()).hexdigest() for s in ("power_sweep.cpp","pulse_bank.hpp")},
        note="Each head is an alternative read on the same shell. Never add heads. The flat read tests column signs only.",
        summary={k:overview(t) for k,t in data.items()},
        sample={k:[r for r in t if r['n'] in keep] for k,t in data.items()})


if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":"),default=str))
