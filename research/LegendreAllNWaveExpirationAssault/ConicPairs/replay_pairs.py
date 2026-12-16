"""Cofactor-first reciprocal tiles against separate coordinate and address sweeps."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from hashlib import sha256
import json
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'GammaCrossing'))
import replay_gamma as cells
from replay_powers import pulse,towers,frozen,LARGE
cells.replay_fold.HERE=HERE
KEYS=("prime first pair deleted doubled_even no_right_screen fixed both_orientations "
      "local_rails neither left twice_right shared depth2 depth3 false_match lost_match "
      "overlap repeated_price distinct_price").split()


def signs(x,t):
    return 2**len(t) if all(p%12 in (1,5 if x%12==1 else x%12) for p,_ in t) else 0


def verify(n,counts,ops,example):
    source=frozen(n)
    s=isqrt(n)
    grid=cells.direct(n)
    base=n*n
    lane=defaultdict(Q)
    first=bill=flat=repeat=hits=accepted=0
    for x in range(base+1,base+2*n+1):
        if pulse(2,x) or pulse(3,x):continue
        t=towers(x,source)
        full=[(a,b) for a,b in grid[x] if Q(2*a*b,x).denominator==x]
        f=len(full)
        assert 2*f==signs(x,t)
        if full:
            # Recover every divisor and the dilation read on its reciprocal mate.
            assert 2*len(grid[x])==sum(pulse(d,x) for d in range(1,isqrt(x)+1))*2
            for a,b in full:
                tags=set()
                for c,d in grid[x]:
                    g2=x//Q(2*c*d,x).denominator
                    for j in (-1,1):
                        m=Q(b*c+j*a*d,x).denominator
                        v=Q(b*c-j*a*d,x).denominator
                        assert x==m*v and m not in tags
                        g=m//Q(m,v).numerator
                        assert g*g==g2
                        tags.add(m)
                        ops["reciprocal_paths"]+=1
        if t[0][0]<=s:continue
        first+=f
        flat+=1
        struck=[p for p,_ in t if p<=n]
        hits+=len(struck)
        agree=sum(int(signs(x,[(p,p)])>0) for p in struck)
        accepted+=agree
        again=any(p!=v for p,v in t)
        repeat+=again
        assert f-2*agree==1-len(struck)-int(again)
        price=0
        for p in struck:
            u=x//p
            assert n<u and pulse(p,x) and p*u==x
            e=towers(u,source)
            assert e[0][0]>s
            w=signs(x,e)
            back=int(pulse(p,u))
            assert (2-back)*w==2*f
            assert w==0 or signs(x,[(p,p)])==2
            price+=f
            ops["tile_edges"]+=1
            if n==31 and x==1003:
                example.update(N=n,x=x,offset=x-base,wave30=x//30,slot30=x%30,p=p,u=u,
                     p_mark=signs(p,[(p,p)]),u_mark=signs(u,e),parent_mark=signs(x,t))
        assert price==f*(len(grid[x])-1)
        bill+=price
        chiral=1 if x%4==1 else -1
        lane[chiral,"left"]+=Q(chiral*(f-2*agree),x*x)
        lane[chiral,"right"]+=Q(chiral*(1-len(struck)-again),x*x)
        ops["address_edges"]+=1
    for side in (-1,1):assert lane[side,"left"]==lane[side,"right"]
    assert first==counts["first"] and bill==counts["pair"]
    assert first-2*accepted==flat-hits-repeat==first-counts["left"]
    ops["independent_shells"]+=1


def run():
    raw=cells.replay_fold.sweep("pair_scan.cpp")
    baseline=cells.replay_fold.sweep("../ArcSupply/arc_scan.cpp")
    old=json.loads((HERE.parent/'ArcSupply/receipt_arc.json').read_text())
    assert sha256(baseline).hexdigest()==old["sweep_sha256"]
    samples={}
    passing=Counter()
    ops=Counter()
    totals=Counter()
    example={}
    minima={}
    runs=[]
    for a,t in zip(raw.splitlines(),baseline.splitlines(),strict=True):
        n,*vals=map(int,a.split())
        n0,b,s,z,*arr=map(int,t.split())
        assert n==n0 and s==isqrt(n)
        runs.append(n)
        r=dict(zip(KEYS,vals,strict=True))
        old_k=old["keys"]
        w=len(old_k)
        row=dict(zip(old_k,arr[2*w:3*w],strict=True))
        for k,j in zip(("prime","first","pair","deleted","doubled_even"),
                       ("P","full","mixed_bill","delete_mixed","even_mixed"),strict=True):
            assert r[k]==row[j]
        assert r["fixed"]==r["pair"]==r["twice_right"]-r["shared"]
        assert r["twice_right"]==r["both_orientations"]
        assert r["pair"]==r["depth2"]+r["depth3"]
        assert r["first"]-r["pair"]==r["prime"]-r["repeated_price"]-2*r["distinct_price"]
        assert r["deleted"]<=0 and r["doubled_even"]==0
        ops["coordinate_compare"]+=1
        if n<=143 or n in (210,291,540):verify(n,r,ops,example)
        if n in (30,31,95,122,210,2310,3500,*LARGE):samples[n]=r
        for k in ("pair","no_right_screen","both_orientations","local_rails","neither","left","twice_right"):
            gap=r["first"]-r[k]
            passing[k]+=int(gap>0)
            v=(Q(gap,r["prime"]),n)
            minima[k]=min(minima.get(k,v),v)
        totals.update(r)
    assert runs==list(range(30,3501))+LARGE
    assert example["parent_mark"]==0 and example["p_mark"]==example["u_mark"]==2
    return dict(all_checks_ok=True,shells=len(runs),large=LARGE,samples=samples,totals=totals,
        ablation="ON fixed parent and exact overlap. OFF each factor on its own rail, "
            "or no right screen, or charge two without checking compatibility.",
        projection="The left-only debit is a diagnostic. It need not bound the pair count. "
            "Both Catalan lanes independently check its signed cancellation on the small samples.",
        native_operator_receipts=ops,positive=passing,example=example,
        minima={k:[str(v),n] for k,(v,n) in minima.items()},sha256=sha256(raw).hexdigest(),
        geometry_sha256=sha256(baseline).hexdigest(),
        sources={s:sha256((HERE/s).read_bytes()).hexdigest() for s in
            ['pair_scan.cpp','../CrescentGrid/pulse_bank.hpp','../ArcSupply/arc_scan.cpp',
             '../GammaCrossing/replay_gamma.py','../FoldedWindows/replay_fold.py','../CrescentGrid/replay_powers.py']})


if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(),sort_keys=True,separators=(',',':')))
