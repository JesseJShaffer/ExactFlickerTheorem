#!/usr/bin/env python3
"""Delete the first cofactor band by a signed average of larger physical dilations."""
from collections import Counter
from fractions import Fraction as Q
from math import prod
import json
from verify_exterior_newton import (HERE, S, source_bank, prefix_waves, proper_flicker_rows,
    pulse, profile, profile_from_flicker, exact_species, grid, tick, factorial_ruler, power_cutoff)
from verify_euler_head import root_floor


def kernel(n,y,B,h,bank,cnt):
    # Ordered products retain multiplicities. No expansion of the full head.
    coeff=Counter()
    cols={}
    for d in range(2,B+1):
        f=profile(d,bank)
        c=0 if (f[-1][0]<=y or any(e>1 for _,e in f)) else (1 if len(f)%2 else -1)
        # Independent triangular inversion against additive Flicker read.
        g=int(f[0][0]>y)
        assert c==g-sum(w for m,w in cols.items() if pulse(m,d))
        if not c:
            continue
        cols[d]=c
        J=root_floor(B//d,h)+1
        assert d*prod([J]*h)>B
        coeff[d]+=c
        counts={d:1}
        for i in range(1,h+2):
            nxt=Counter()
            for w,r in counts.items():
                for a in range(J,2*J):
                    nxt[a*w]+=r
            counts=nxt
            assert sum(counts.values())==prod([J]*i)
            if i<h:
                continue
            fee=0
            for w,r in counts.items():
                assert w>B
                coeff[w]+=Q(c*(-(h+1) if i==h else h)*r*(w//d),prod([J]*i))
                fee+=r*sum(v*p for p,v in profile(w//d,bank))
            # Arbitrary additive increments suffice for exact mean cancellation.
            mean=sum(sum(v*p for p,v in profile(a,bank)) for a in range(J,2*J))
            assert fee==i*prod([J]*(i-1))*mean
            cnt['ordered_products']+=sum(counts.values())
    assert sum(Q(w,d) for d,w in coeff.items())==0
    assert sum(Q(w*sum(e*p for p,e in profile(d,bank)),d) for d,w in coeff.items())==0
    return coeff


def two_levels(n,y,B,unit,bank,cnt):
    # Exact triangular coefficients, then a short linear extrapolation at j and 2j.
    coeff=Counter()
    K=n.bit_length()*n.bit_length()
    drift=Q(0)
    cols={}
    for d in range(1,B+1):
        f=profile(d,bank)
        mu=0 if any(e>1 for _,e in f) else (1 if len(f)%2==0 else -1)
        c=mu if unit else (-mu if d>1 and f[-1][0]>y else 0)
        g=int(d==1) if unit else int(d>1 and f[0][0]>y)
        assert c==g-sum(w for m,w in cols.items() if pulse(m,d))
        if not c:
            continue
        cols[d]=c
        J=B//d
        coeff[d]+=c
        for j in range(J+1,2*J+1):
            h=tick(j,K)-1
            assert 1<<h <= prod([j]*K) < 1<<(h+1)
            assert B<d*j<2*d*j<=4*B
            coeff[d*j]-=Q(c*j*(K+h),K*J)
            coeff[2*d*j]+=Q(c*2*j*h,K*J)
            drift+=Q(abs(c),K*J*d)
            cnt['two_level_offsets']+=1
    assert sum(Q(w,d) for d,w in coeff.items())==0
    assert drift<=Q(B.bit_length()+1,K)
    return coeff,drift


def ratios(table):
    return [table.numerator,table.denominator]


def sample(n,bank,stages,cnt):
    W=max(w for w in stages if w<=n)
    y=power_cutoff(n,4,45)
    B=power_cutoff(n,3,25)
    L=n*n
    data=proper_flicker_rows(n,bank)
    T=[0]*(n+1)
    example=None
    k=128
    for x in range(L+1,L+2*n+1):
        labels=data.get(x,())
        f=profile_from_flicker(x,labels)
        b=f[-1][0]
        if b<=n:
            continue
        v=x//b
        assert 1<=v<=n and f[-1][1]==1 and pulse(b,x)
        T[v]+=tick(b,k)
        if 1<v<=B and y<labels[0] and example is None:
            assert f==profile(x,bank)
            example=dict(x=x,v=v,b=b,grid=grid(x,W,b),profile=f,species=exact_species(f))
    head=[p for p in bank if p<=y]
    flag=[int(v>1 and all(not pulse(p,v) for p in head)) for v in range(n+1)]
    gross=sum(t*g for t,g in zip(T,flag))
    early=sum(t*g for t,g in zip(T[:B+1],flag))
    def ray(d):
        return sum(T[d*u] for u in range(1,n//d+1) if pulse(d,d*u))

    results=[]
    for h in (1,8):
        coeff=kernel(n,y,B,h,bank,cnt)
        applied=sum(w*ray(d) for d,w in coeff.items())
        # EFT-OFF drops all cancellation in the lifted ray expansion.
        detached=sum(abs(w)*ray(d) for d,w in coeff.items())
        assert abs(applied)<=detached
        G=list(flag)
        for d,w in coeff.items():
            for u in range(1,n//d+1):
                v=d*u
                assert pulse(d,v)
                G[v]-=w
        assert all(t==0 for t in G[:B+1])
        pos=sum(t*w for t,w in zip(T,G) if w>0)
        neg=sum(-t*w for t,w in zip(T,G) if w<0)
        assert pos-neg+applied==gross
        cnt['short_cofactor_checks']+=B
        cnt['full_transposes']+=1
        def scaled(u):
            return u*S//(k*2*n)
        results.append(dict(h=h,max_d=max(coeff,default=0),coefficients=len(coeff),
            EFT_ON_shift=scaled(applied),EFT_OFF_abs=scaled(detached),
            long_positive=scaled(pos),long_negative=scaled(neg),
            initial=scaled(gross),short_removed=scaled(early)))
    transfers=[]
    for unit in (False,True):
        coeff,drift=two_levels(n,y,B,unit,bank,cnt)
        denominator=prod(sorted(set(Q(w).denominator for w in coeff.values())))
        wts={d:int(w*denominator) for d,w in coeff.items()}
        delta=sum(w*ray(d) for d,w in wts.items())
        cost=sum(abs(w)*ray(d) for d,w in wts.items())
        acc=([0,denominator]+[0]*(n-1)) if unit else [denominator*g for g in flag]
        for d,w in wts.items():
            for u in range(1,n//d+1):
                v=d*u
                assert pulse(d,v)
                acc[v]-=w
        assert all(x==0 for x in acc[:B+1])
        pos=sum(v*t for v,t in zip(acc,T) if v>0)
        neg=sum(-v*t for v,t in zip(acc,T) if v<0)
        orig=T[1] if unit else gross
        assert orig*denominator==delta+pos-neg and abs(delta)<=cost
        def ratio(w):
            return w*S//(denominator*k*2*n)
        transfers.append(dict(unit=unit,max_d=max(wts,default=0),drift_bound=ratios(drift),
            EFT_ON_correction=ratio(delta),EFT_OFF_absolute=ratio(cost),
            long_positive=ratio(pos),long_negative=ratio(neg),original=ratio(orig*denominator),
            net_long=ratio(pos-neg),coefficients={d:ratios(Q(c)) for d,c in coeff.items()}))
        cnt['short_transposes']+=1
    return dict(N=n,y=y,B=B,ruler=factorial_ruler(n),addressed=example,
                comparisons=results,two_level=transfers)


def support(cnt):
    # Choose a binary ruler with integral exponents for both cuts.
    rows=[]
    for i in (3600,10800,18000):
        N=1<<i
        y=1<<(i*4//45)
        B=1<<(i*3//25)
        assert i*4%45==0 and i*3%25==0
        for d in (y+1,(y+B)//2,B):
            J=root_floor(B//d,8)+1
            a=d*prod([J]*8)
            z=d*prod([2*J-1]*9)
            assert B<a<=z and prod([4*B]*8)<N
            inside=prod([z]*8)<N
            if i>=10800:
                assert inside
            # Maximum possible product per ordered tuple has bounded weight.
            assert prod([2*J-1]*9)<=512*prod([J]*9)
            cnt['large_power_checks']+=1
            rows.append([i,d.bit_length(),J.bit_length(),a.bit_length(),z.bit_length(),inside])
    return rows


def main():
    cnt=Counter()
    large=support(cnt)
    ns=(512,999,2310,5000,20887,30030,117091,233138,233139,510510,700001)
    bank=source_bank(max(ns))
    stages=prefix_waves()
    frames=[]
    for n in ns:
        row=sample(n,bank,stages,cnt)
        frames.append(row)
        print(n,row['y'],row['B'],[(r['h'],r['EFT_ON_shift']) for r in row['comparisons']],flush=True)
    obj=dict(all_checks_ok=True,ticks=S,frames=frames,large_support_bits=large,
        native_operator_receipts=cnt,operator_map=dict(
            lean=['ray_translate_range','ray_remainder_zero','exterior_short_projection','exterior_unit_recovery','exterior_slope_bracket'],
            on='Signed common rays before absolute value',off='Separate absolute costs on the same rays',
            unit='Upper binary ticks divided by precision and 2N, scaled and floored'))
    (HERE/'exterior_backfill_receipt.json').write_text(json.dumps(obj,sort_keys=True,indent=1)+'\n')
    print(cnt)


if __name__=='__main__':
    main()
