"""Independent sheet, common-lag and active-source read. Keep physical multiplicity."""
from collections import Counter,defaultdict
from math import isqrt
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"GammaCrossing"))
import replay_gamma as cells
from replay_powers import pulse,towers,frozen,cube_root


def check_sheet(n,ops):
    lo=n*n
    hi=lo+2*n
    if n<=220:
        physical=[(a,b) for a in range(n+1) for b in range(a+1,n+1) if lo<a*a+b*b<=hi]
    sizes={}
    for d in range(4,isqrt(n)+1):
        L=cube_root(d)
        assert L**3<=d<(L+1)**3
        pairs=[]
        for b in range((n//2//d+1)*d,n+1,d):
            A=isqrt(lo-b*b)
            for a in range((A//d+1)*d,min(isqrt(hi-b*b)+1,b),d):
                pairs.append((a,b))
        pairs.sort()
        if n<=220:
            assert pairs==[(a,b) for a,b in physical if pulse(d,a) and pulse(d,b)]
            ops['full_grid']+=1
        bins=defaultdict(list)
        lags=defaultdict(list)
        for a,b in pairs:
            assert pulse(d,a) and pulse(d,b) and lo<a*a+b*b<=hi
            bins[(a+n-b)//(d*L)].append((a,b))
        for (a,b),(c,e) in zip(pairs,pairs[1:]):assert a<c and e<=b
        for bucket in bins.values():
            for (a,b),(c,e) in zip(bucket,bucket[1:]):
                i,h=(c-a)//d,(b-e)//d
                assert 1<=i<L and 0<=h<L
                assert c*c+e*e-a*a-b*b==2*d*(a*i-b*h)+d*d*(i*i+h*h)
                lags[i,h].append(a)
                ops['repeated_lag_origins']+=1
        assert len(bins)<=n//(d*L)+1
        for origins in lags.values():
            assert (max(origins)-min(origins))*d<=2*n and len(origins)<=2*n//(d*d)+1
        m=len(pairs)
        assert m<=n//(d*L)+1+L*L*(2*n//(d*d)+1)
        assert m*L**4<=5*n
        sizes[d]=m
        ops['sheet']+=1
    for L in range(2,cube_root(isqrt(n))+1):
        assert L*sum(v for d,v in sizes.items() if L**3<=d)<=80*n
        ops['joint_bands']+=1
    return max((Q(m*cube_root(d)**4,n),[n,d,cube_root(d),m]) for d,m in sizes.items())


def arc(n,K,ops,example):
    H=n//(8*K*K)
    assert H>=K
    src=frozen(isqrt(n))
    grid=cells.direct(n) if n<=220 else None
    live=active=off=base=0
    for t in range(H):
        b=n-t
        A=isqrt(n*n-b*b)
        start=A+(A+b)%2+1
        positions=[start+2*i for i in range(K)]
        sources=[p for p,v in towers(b,src) if p!=2]
        active_row={p for p in sources if any(pulse(p,a) for a in positions)}
        assert sum(p*p>n for p in active_row)<=1
        off+=len(sources)
        active+=len(active_row)
        base+=sum(K//p for p in sources)
        for a in positions:
            x=a*a+b*b
            assert a<b and not pulse(2,x) and n*n<x<=n*n+2*n
            kept=not any(pulse(p,a) for p in active_row)
            assert kept==(Q(a,b).denominator==b)==(Q(2*a*b,x).denominator==x)
            if kept:
                assert not pulse(3,x)
                if grid is not None:
                    assert (a,b) in grid[x]
                    ops['independent_cell']+=1
                live+=1
            elif not example and n>=210:
                p=min(p for p in active_row if pulse(p,a))
                example.update(N=n,t=t,i=(a-start)//2,a=a,b=b,x=x,p=p,u=x//p,
                    square_quotient=x//(p*p),wave=x//30,slot=x%30,offset=x-n*n)
            ops['arc_point']+=1
    assert H*K<=live+active+base and 2*base<=H*K
    return dict(N=n,H=H,K=K,live=live,base=base,off_round=off,on_round=active,
        off_net=H*K-base-off,on_net=H*K-base-active)


def run():
    ops=Counter()
    example={}
    worst=max(check_sheet(n,ops) for n in [*range(30,221),511,1024,4399,20000,510510])
    rows=[arc(n,k,ops,example) for n,k in [(96,2),(210,2),(1024,4),(10000,8),
        (510510,4),(510510,16),(2000000,32),(2000000,8)]]
    for e in (94,95,96,127,144,192,2048):
        for n in (2**e,2**e+1,2**(e+1)-1):
            H=n//2**21
            cap=72*H+2**72+80*n//2**24+H
            assert 32768*(H*512-2*cap)>=2*n
            ops["bound_arithmetic_only"]+=1
    assert example and all(r["off_round"]>r["on_round"] for r in rows)
    return dict(all_checks_ok=True,native_operator_receipts=ops,
        largest_normalized_sheet=[str(worst[0]),worst[1]],example=example,rows=rows,
        domain="Every d in [4,isqrt(N)] at N=30..220,511,1024,4399,20000,510510",
        ablation="OFF one rounding per odd source of b. ON only sources meeting a physical arc position.",
        projection="Cells with multiplicity. Bound arithmetic at the large onset uses no enumeration.",
        sources={s:sha256((HERE/s).read_bytes()).hexdigest() for s in
            ["../CrescentGrid/replay_powers.py","../GammaCrossing/replay_gamma.py",
             "../KorialShearInventory/ShortPairRotor/check_square_grid.py"]})


if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(),sort_keys=True,separators=(",",":")))
