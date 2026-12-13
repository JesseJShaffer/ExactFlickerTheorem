#!/usr/bin/env python3
"""Check exact price changes on a fixed physical future bank and the forced loss."""
from collections import Counter
from itertools import combinations
from fractions import Fraction as Q
from math import prod
import json

from verify_euler_head import (HERE, TICK, R, SCALE, pulse, source_bank, profile, grid,
    profile_from_flicker, envelope, proper_flicker_rows, prefix_waves, power_cutoff, root_floor)


def obstruction(stats):
    earlier=json.loads((HERE/'euler_head_receipt.json').read_text())['curves']
    assert earlier['scale']==SCALE
    u,l,_=envelope(stats)
    assert u[R:]==earlier['upper_G'] and l[2*R:]==earlier['lower_G']
    # Direct upper mask at sqrt(N) with support exponent .995.
    j=199*R//100
    cap=2*(1+Q(R*u[j],j*TICK))
    assert cap<Q(3584,1000) and 100*j==199*R
    # All bins are on the same plateau at 51 and any larger integer r.
    for i in range(1001,3001):
        assert 51*(9000-2*i)>10*12000
        stats['plateau_bins']+=1
    cub=next(x for x in earlier['estimates'] if x['root']==51 and x['alpha'][0]==1000)
    lower=Q(cub['lower'],SCALE)
    assert lower>=Q(198649,100000000)
    forced=[]
    for r in (7100,10000,5000000000):
        net=Q(198649,100000000)-Q(3584,1000*r)
        assert net>Q(148,100000)
        forced.append([r,net.numerator,net.denominator,int(net*SCALE)])
    return dict(upper_cap=[cap.numerator,cap.denominator],lower_ticks=cub['lower'],
                lower_removal=forced,scale=SCALE)


def controls(stats):
    # Exact all-subset control, including empty and repeated rows.
    for n in (0,1,2,3,4):
        for e in range(1<<(n*(n-1)//2)):
            c=e.bit_count()
            gain=(2*(n-1)-c) if c else 0
            assert 0<=gain<=5*c
            for b in (False,True):
                j=(2*(1-n)+c-2*(1-n)*int(c==0)) if b else 0
                assert -j==int(b)*gain
                stats['mask_checks']+=1


def price(n,z,j,S):
    p=S[0]
    if p<=j:
        return 0,0,0
    T=[t for t in S if z<t]
    h=len(T)
    c=sum(t*r<=n for t,r in combinations(T,2))
    assert h<=4
    net=(1-h) if p<=z and not c else 0
    return 2*(1-h-net)+c,c,net


def shell(n,bank,stages,stats):
    W=max(w for w in stages if w<=n)
    z=power_cutoff(n,9,20)
    q=next(p for p in bank if p>z)
    assert prod([q]*5)>n*(n+2)
    heads=sorted(set([1,2,3,root_floor(n,12),root_floor(n,10),root_floor(n,8),z]))
    rows=proper_flicker_rows(n,bank)
    totals={j:[2*(2*n-len(rows)),0,0] for j in heads}
    steps=Counter()
    example={}
    cubic=root_floor(n,3)
    z0=next(p for p in bank if p>cubic)
    q0=next(p for p in bank if p>z0)
    m=root_floor(n,2)
    for x,S in rows.items():
        T=[p for p in S if z0<p]
        e=sum(a*b<=n and a*b*a*b*q0>n*(n+2) for a,b in combinations(T,2))
        old=1-len(T)+e
        full=int(z0<S[0])*old
        clear=int(m<S[0])
        assert full<=clear
        for j in (1,2,3):
            assert old*int(j<S[0])-clear<=old*int(j<S[0]<=z0)
            stats['cubic_rows']+=1
        target=[price(n,z,j,S) for j in heads]
        for j,t in zip(heads,target):
            for i,v in enumerate(t):
                totals[j][i]+=v
        for j,b,t,v in zip(heads,heads[1:],target,target[1:]):
            diff=v[0]-t[0]
            drop=t[1]-v[1]
            assert 0<=diff<=5*drop
            if diff:
                p=S[0]
                assert j<p<=b and pulse(p,x)
                T=[a for a in S if z<a and pulse(a,x//p)]
                assert diff==2*(len(T)-1)-drop
                steps[p]+=diff
                if not example:
                    factors=profile_from_flicker(x,S)
                    assert factors==profile(x,bank)
                    example=dict(j=j,b=b,x=x,width=W,owner=p,grid=grid(x,W,p),
                                 factors=factors,future=T,gain=diff,pair_drop=drop)
            stats['head_rows']+=1
    for j,b in combinations(heads,2):
        gain=totals[b][0]-totals[j][0]
        assert gain==sum(k for p,k in steps.items() if j<p<=b)
        assert 0<=gain<=5*(totals[j][1]-totals[b][1])
        stats['all_step_pairs']+=1
    return dict(N=n,W=W,q=q,z=z,steps=sorted(steps.items()),totals=totals,example=example)


def main():
    stats=Counter()
    forced=obstruction(stats)
    controls(stats)
    physical=(512,538,999,2310,5000,20887,30030)
    bank=source_bank(max(physical))
    stages=prefix_waves()
    frames=[shell(n,bank,stages,stats) for n in physical]
    prev=json.loads((HERE/'pair_reserve_receipt.json').read_text())
    for h,f in zip(frames,prev['frames']):
        assert h['N']==f['N']
        for r in (8,10,12):
            w=f['windows']['270_'+str(r)]
            j=w['y']
            assert h['totals'][j]==[w['comparison']['twice_lower'],w['totals']['A'],
                                     w['comparison']['full_net']]
            stats['independent_checks']+=1
    out=dict(native_operator_receipts=stats,all_checks_ok=True,forced=forced,frames=frames)
    (HERE/'signed_head_step_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    print(stats,forced,frames[-1])


if __name__=='__main__':
    main()
