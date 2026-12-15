"""Signed full-shell experiment. Integer reciprocals partition on p first."""
from collections import Counter
from bisect import bisect_right
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from replay import frozen, pulse, cube_root, registers
from rank_replay import collect

def floor_root(n,k):
    a,b=0,n+1
    while b>a+1:
        m=(a+b)//2
        v=1
        for _ in range(k):
            v*=m
        if v<=n:
            a=m
        else:
            b=m
    return a

def shell(n):
    L=n*n
    H=2*n
    U=L+H
    z=cube_root(U)
    ps=frozen(n)
    # Written without a logarithmic approximation. p^12 in (N^j,N^(j+1)].
    powers=[1]
    for _ in range(12):
        powers.append(powers[-1]*n)
    caps={k:floor_root(powers[k],12) for k in range(9,13)}
    assert caps[12]==n
    ps_high=ps[bisect_right(ps,z):]
    band={p:next(k for k in caps if p<=caps[k]) for p in ps_high}
    # For each head, compare physical, p-outer and #163 same-address readings.
    heads=sorted({cube_root(n),floor_root(n*n,5),floor_root(n*n*n*n,9),
                  floor_root(powers[11],24),isqrt(n)})
    B={y:{k:Counter() for k in caps} for y in heads}
    C={y:Counter() for y in heads}
    P=0
    trace={}
    for x,high,f in collect(n,ps,pulse):
        if not x&1:
            continue
        low=min(f)
        lower=[p for p in f if p<=z]
        upper=[p for p in f if z<p<=n]
        if low==x:
            P+=1
        for y,c in C.items():
            if low>y:
                s,t=len(lower),len(upper)
                c['A']+=1
                c['S']+=s
                c['T']+=t
                c['ST']+=s*t
                c['extra']+=max(s-1,0)*int(t==0)
                assert int(low==x)+s+t==1+s*t+max(s-1,0)*int(t==0)
        for p in upper:
            u=x//p
            # #013 and #163 in the same cell, including the exact endpoint overshoot.
            w,r=divmod(U,p)
            assert L//p<u<=w and x+r+(w-u)*p==U and n<u
            for q in lower:
                a,s=divmod(w,q)
                assert a*p*q+r+p*s==U and x//(p*q)<=a
            for y in heads:
                t=B[y][band[p]]
                m=sum(q>y for q in lower)
                # If m >= 2, u has at most floor(U/(p(y+1)^2)) left.
                g=min(y,U//(p*(y+1)*(y+1)))
                assert g<=y and p>g
                live=int(low>y)
                partial=int(low>g)
                assert not (m>=2 and partial and not live)
                t['T']+=live
                t['cross']+=live*m
                t['plus']+=live*int(m==0)
                t['minus']+=live*max(m-1,0)
                t['wide']+=partial*(1-m)
                t['wide_raw']+=partial
                if partial and not live and m==0 and 'loss' not in trace:
                    trace['loss']=(x,p,u,y,g,sorted(f.items()),registers(f))
                if live and m>=2 and 'credit' not in trace:
                    trace['credit']=(x,p,u,y,g,sorted(f.items()),registers(f))
    for y,c in C.items():
        assert c['A']+c['ST']+c['extra']==P+c['T']+c['S']
        if y==isqrt(n):
            assert c['extra']==0
        assert sum(t['T'] for t in B[y].values())==c['T']
        assert sum(t['cross'] for t in B[y].values())==c['ST']
        for t in B[y].values():
            assert t['wide']>=t['T']-t['cross']==t['plus']-t['minus']
        c['OFF']=c['A']-c['S']-c['T']
        c['ON']=c['OFF']+c['ST']
        c['relaxed']=c['A']-c['S']-sum(t['wide'] for t in B[y].values())
        c['relaxed_paid']=c['relaxed']+c['extra']
    return dict(n=n,P=P,z=z,heads=C,bands=B,trace=trace)

if __name__=='__main__':
    import json
    for n in [210,2310,10007,30030,100003,510510]:
        print(json.dumps(shell(n),sort_keys=True),flush=True)
