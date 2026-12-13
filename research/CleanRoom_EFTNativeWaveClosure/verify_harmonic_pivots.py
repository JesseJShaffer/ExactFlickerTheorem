#!/usr/bin/env python3
"""Paired harmonic charges with exact rational brackets, using the physical Flicker rays."""
from collections import Counter
from math import prod, factorial
import json
from verify_tapered_shadow import (HERE, grid, pulse, proper_flicker_rows, profile_from_flicker,
     source_bank, signed_divisors, prefix_waves, factorial_ruler, times, bow)

def mesh(stats):
    # Exact common denominator for the small harmonic grid and the bow potential.
    z = factorial(201)
    h = [0]
    for k in range(1,202):
        h.append(h[-1]+z//k)
    for m in range(1,90):
        def err(t):
            return h[t]-h[m]-h[t//m]+(t//m)*m*(z//t)
        for t in range(m,201):
            step = z//(t*(t+1))
            e = err(t)
            u = t-m*(t//m)
            assert err(t+1)-e == step*u
            assert bow(m,t+1)-bow(m,t) == m-1-2*u
            assert 0 <= 2*e <= 2*e+step*bow(m,t) <= (m-1)*(z//m-z//t)
            stats['mesh_cells']+=1
    for n in range(2,41):
        for d in range(1,n+n+1):
            exact = h[n//d]-d*(n//d)*(z//n)
            raw = sum(d*(z//r-z//n)*pulse(d,r) for r in range(1,n+1))
            assert raw==exact
            for c in range(1,201//n+1):
                assert exact == h[(n*c)//(d*c)]-d*c*((n*c)//(d*c))*(z//(n*c))
                stats['calibration']+=1

def scan(n,bank,widths,stats):
    L = n*n
    k,f,b = factorial_ruler(n)
    assert f+b==n
    w = max(t for t in widths if t<=n)
    # Divide label by Z=BN. On large shells use 1/B outward intervals.
    B = factorial(n) if n<=512 else times(n,3)
    Z = B*n
    unit = 0 if n<=512 else n
    coef = [0]+[d*sum(Z//(d*i)-B for i in range(1,n//d+1)) for d in range(1,n+1)]
    def C(d):
        return coef[d] if d<=n else 0
    rows=proper_flicker_rows(n,bank)
    totals=Counter()
    rk={}
    samples={}
    maxspread=0
    for x,S in rows.items():
        profile=profile_from_flicker(x,S)
        assert all(pulse(p,x) for p,e in profile)
        P=[p for p,e in profile]
        assert P[:len(S)]==S
        j=len(P)
        sf=all(e==1 for p,e in profile)
        q=P[0]
        weight=min(x-L,L+n+n-x)
        v=sum(sign*C(d) for d,sign in signed_divisors(S,n))
        kind='repeated' if not sf else str(j)
        bucket=rk.setdefault(kind,Counter())
        bucket['rows']+=1
        bucket['signed']+=v*weight
        bucket['positive']+=max(0,v)*weight
        totals['signed']+=v*weight
        totals['positive']+=max(0,v)*weight
        stats['composites']+=1
        if not sf or j<3:
            continue
        r=P[1]
        def A(d):
            return C(d)-C(q*d)
        def G(d):
            return A(d)-A(r*d)
        pairs=signed_divisors(P[2:],x)
        assert sum(sign*G(d) for d,sign in pairs)==v
        assert all(G(d)+2*unit>=0 for d,sign in pairs)
        stats['two_pivots']+=1
        if j==4:
            assert q*r<=n and P[2]*P[3]>n
            assert G(P[2]*P[3])==0
            bound = min(Z//2, (q-1)*r*(Z//n))
            assert G(1)+2*unit <= bound
            assert v+8*unit <= bound
            bucket['pair_bound']+=bound*weight
            if 2*(G(1)-2*unit)*n > q*r*Z and 'over' not in samples:
                samples['over']=dict(address=x,sources=profile,mixed=G(1))
            stats['quartets']+=1
        if j%2==0:
            continue
        low=Z*n
        high=0
        same=0
        off=0
        for d,sign in signed_divisors(P[1:],x):
            e=x//(q*d)
            assert q*d*e==x
            value=A(d)+A(e)
            low=min(low,value)
            high=max(high,value)
            same+=sign*value
            off+=abs(value)
            stats['complement_pairs']+=1
        size=1<<(j-3)
        assert same==2*v
        assert high-low+4*unit<=Z
        assert abs(v)+size*4*unit<=size*Z
        maxspread=max(maxspread,high-low+4*unit)
        stats['odd_rows']+=1
        bucket['OFF_twice']+=off*weight
        bucket['ON_twice']+=abs(same)*weight
        bucket['rank_cap']+=size*Z*weight
        if str(j) not in samples or (j==5 and q>samples[str(j)]['pivot']):
            samples[str(j)]=dict(address=x,pivot=q,grid={p:grid(x,w,p) for p in P},
                sources=profile,low=low,high=high,ON=v,OFF_twice=off)
    stats['addresses']+=2*n
    print(n,maxspread*1000000//Z,[(j,rk[str(j)]['rows']) for j in (3,4,5,7,9) if str(j) in rk],flush=True)
    return dict(N=n,W=w,ruler=[k,f,b],Z=Z,outward_tick=unit,scale=L*Z,
       all_composites=totals,ranks=rk,samples=samples,max_spread_ticks=maxspread)

def main():
    stats=Counter()
    mesh(stats)
    ns=[4,6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    widths=prefix_waves()
    res=[scan(n,bank,widths,stats) for n in ns]
    rec=dict(all_checks_ok=True,native_operator_receipts=stats,shells=res,operators=dict(
        ON='complementary pair signs and two pivots on identical proper source rays',
        OFF='absolute complementary pairs before combining signs, same weights',
        verification='proper rays vs all factors including exterior quotient, integer harmonic grid vs pulse label',
        interval='C/Z in [computed/Z, (computed+outward_tick)/Z], actual signed values reported at integer scale Z'))
    (HERE/'harmonic_pivots_receipt.json').write_text(json.dumps(rec,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    main()
