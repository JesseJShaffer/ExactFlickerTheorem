#!/usr/bin/env python3
"""Unrestricted proper depth, one exterior column per row, all physical shifts."""
from bisect import bisect_right
from collections import Counter
from itertools import accumulate
from math import prod, isqrt
import json
from verify_euler_head import (HERE, SHELLS, Q, TICK, R, SCALE as S, ceildiv, envelope,
    mask_terms, source_bank, prefix_waves, proper_flicker_rows, pulse, profile,
    profile_from_flicker, factorial_ruler, grid, exact_species, power_cutoff)
from verify_gpf_center import density


def paper(stats):
    # r in twentieths. Direct floor support on small p, two independent axes on large p.
    c0=json.loads((HERE/'gpf_center_receipt.json').read_text())['c0']
    U,L,_=envelope(stats)
    b=8400
    lo,hi,_=density(b,b,19*b,18*b,stats)
    lo=list(accumulate(lo,initial=0))
    hi=list(accumulate(hi,initial=0))
    out=[]
    B=12000
    # j is the strict support index. First partial bin charged by its exact width.
    for a in range(6*20,18*20+1):
        k=min(10*R,(a*R-1)//20)
        loss=ceildiv(L[k]*S*R,TICK*k)
        late=ceildiv(101*6*50000*50000*20*S,200*a*TICK)
        total=0
        for i in range(B*20//a+1,B+1):
            h=max(4*(B-i),3*B-2*i)
            j=min(10*R,(a*R*h-1)//(80*B))
            assert R<=j and j*80*B<a*R*h
            width=min(a,i*a-20*B)
            total+=ceildiv(width*U[j]*R*S,2*a*B*TICK*j)
        lower=(a+20)*S//(2*a)-loss-total-late
        n=a*b//20
        assert n*20==a*b
        mu=[lo[n]*S//(2*n*c0[1]),ceildiv(hi[n]*S,2*n*c0[0])]
        out.append(dict(r20=a,lower=lower,positive_loss=loss,upper_loss=total,
                        late=late,center=mu,room=lower-mu[1]))
        stats['support_cells']+=B-B*20//a
    return out


def tick(x,k):
    # Add one bit after the binary anchor floor, also at an exact binary rung.
    return prod([x]*k).bit_length()


def test(n,a,bank,stages,stats,k=256):
    L=n*n
    U=L+2*n
    W=max(w for w in stages if w<=n)
    H=W*(n//W)
    y=power_cutoff(n,20,a)
    head=bank[:bisect_right(bank,y)]
    num=prod(p-1 for p in head)
    den=prod(head)
    M=tick(L,k)
    costs={p:tick(p,k) for p in bank[:bisect_right(bank,n)]}
    raw=proper_flicker_rows(n,bank)
    supply=[M]*(2*n)
    debit=[0]*(2*n)
    primes=[1]*(2*n)
    examples={}
    kinds=Counter()
    ties=Counter()
    for x,src in raw.items():
        f=profile_from_flicker(x,src)
        i=x-L-1
        primes[i]=0
        if src[0]<=y:
            supply[i]=0
            kinds['blocked']+=1
            continue
        b=f[-1][0]
        fee=sum(costs[p]*e for p,e in f if p<=n)
        v=prod(p for p,e in f if p<=n for _ in range(e))
        supply[i]-=fee
        if b>n:
            assert f[-1][1]==1 and v*b==x and 2<=v<=n and fee<M
            debit[i]=M-fee
            tag='exterior'
        else:
            assert v==x and M<=fee
            tag='internal'
        if any(e>1 for _,e in f):
            tag+='_repeat'
        if tag not in examples:
            assert profile(x,bank)==f
            examples[tag]=dict(x=x,v=v,gpf=b,grid=grid(x,W,b),profile=f,
                    species=exact_species(f),raw=supply[i],exterior=debit[i])
        kinds[tag]+=1
        for p,e in f:
            if e>1:
                assert p<=n and pulse(p*p,x)
                if p*p*p>U:
                    u=x//(p*p)
                    assert u not in ties
                    ties[u]=p
                stats['higher_pulses']+=e-1
    stats['full_rows']+=2*n
    # EFT-OFF. Independent upper Euler face through floor sqrt(N) at each v.
    mask=dict(mask_terms(bank[:bisect_right(bank,isqrt(n))],Q(2),True,stats))
    cache={():1}
    top=max(mask)
    off=[0]*(2*n)
    # Independent transposition using all head-clear cofactors. First incidence
    # of a proper prime on b tests terminal status without using its GPF.
    on=[0]*(2*n)
    for v in range(2,n+1):
        if any(pulse(p,v) for p in head):
            continue
        fv=profile(v,bank)
        price=M-sum(costs[p]*e for p,e in fv)
        assert price>0
        partial=0
        for b in range(L//v+1,U//v+1):
            x=v*b
            assert b>n
            ps=raw[x]
            assert ps
            tag=tuple(p for p in ps[:bisect_right(ps,top)] if pulse(p,b))
            if tag not in cache:
                ds=[1]
                for p in tag:
                    ds.extend([p*d for d in ds if p*d<=top])
                cache[tag]=sum(mask.get(d,0) for d in ds)
            exact=int(not any(p*p<=b and pulse(p,b) for p in ps))
            assert cache[tag]>=exact
            on[x-L-1]+=price*exact
            off[x-L-1]+=price*cache[tag]
            partial+=cache[tag]
        stats['transposed_incidence']+=U//v-L//v
        if v<=24 or n<=2310:
            assert partial==sum(s*(U//(v*d)-L//(v*d)) for d,s in mask.items())
            stats['independent_floor_columns']+=1
    assert on==debit
    assert all(max(0,s)-d==p*M for s,d,p in zip(supply,debit,primes))
    assert sum(primes)==2*n-len(raw)
    cols=(supply,debit,off,primes)
    rolling=[sum(col[:H]) for col in cols]
    shifts=2*n-H+1
    yes=no=0
    min_on=M*H
    max_off=-M*H*H
    min_d=max_d=rolling[1]
    min_s=rolling[0]
    start=mass=0
    least=H
    for j in range(shifts):
        if j:
            for i,col in enumerate(cols):
                rolling[i]+=col[j+H-1]-col[j-1]
        s,d,o,c=rolling
        assert s-o<=s-d<=M*c
        yes+=int(s>d)
        no+=int(s>o)
        min_on=min(min_on,s-d)
        max_off=max(max_off,s-o)
        min_s=min(s,min_s)
        if d<min_d:
            min_d,start=d,j
        max_d=max(max_d,d)
        mass+=d
        least=min(least,c)
    assert mass==sum(v*min(H,i+1,shifts,2*n-i) for i,v in enumerate(debit))
    stats['shifts']+=shifts
    stats['positive_ON']+=yes
    stats['positive_OFF']+=no
    def scaled(t):
        return t*den*S//(num*M*H)
    return dict(N=n,r20=a,y=y,W=W,H=H,scale=M,precision=k,head_ratio=[num,den],
        ruler=factorial_ruler(n),kinds=kinds,examples=examples,tie_cofactors=len(ties),
        shifts=shifts,EFT_ON_positive=yes,EFT_OFF_positive=no,mask_terms=len(mask),
        min_raw_balance=scaled(min_on),max_detached_balance=scaled(max_off),
        min_supply=scaled(min_s),min_exterior=scaled(min_d),max_exterior=scaled(max_d),
        mean_exterior=scaled(mass)//shifts,min_prime_count=least,
        best_start=L+1+start,phase=(L+1+start)%W)


def main():
    counts=Counter()
    prices=paper(counts)
    best=max(prices,key=lambda d:d['room'])
    print('paper optimum on grid',best,flush=True)
    # Centre the boundary test on the first N with 3 in the chosen head.
    from verify_euler_head import root_floor
    a=best['r20']
    start=root_floor(prod([3]*a),20)
    if prod([start]*20)<prod([3]*a):
        start+=1
    assert power_cutoff(start-1,20,a)==2 and power_cutoff(start,20,a)==3
    charts=(*range(4,21),*SHELLS,start-1,start,start+1)
    bank=source_bank(max(charts))
    stages=prefix_waves()
    frames=[]
    for n in charts:
        row=test(n,best['r20'],bank,stages,counts)
        frames.append(row)
        print(n,row['y'],row['min_raw_balance'],row['min_exterior'],
              row['max_detached_balance'],flush=True)
    out=dict(all_checks_ok=True,selected=best,prices=prices,frames=frames,ticks=S,
        native_operator_receipts=counts,operator_map=dict(
        lean=['sharpFrontierSources','exterior_proper_support','exterior_transfer_charge',
              'exterior_prime_count','exterior_unclipped_lower','euler_physical_flicker'],
        on='All proper pulses with multiplicity, compared with independent terminal first incidence',
        off='Upper Euler mask at s=2 on each terminal column at identical head, ticks and clips'))
    (HERE/'exterior_newton_receipt.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
    print(counts)


if __name__=='__main__':
    main()
