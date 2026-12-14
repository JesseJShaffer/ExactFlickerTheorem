#!/usr/bin/env python3
"""Price the entire exterior multi-hit support and composite square absorbers."""
from collections import Counter
from math import factorial,prod
import json
from verify_harmonic_pivots import (HERE,pulse,grid,times,prefix_waves,factorial_ruler,
    source_bank,proper_flicker_rows,profile_from_flicker,signed_divisors)
from probe_native_wave_turnover import exact_species

def limits(stats):
    # Clear the denominators in the three positive prices.
    for j in range(3,81):
        a=2*j+17
        b=(2<<j)*times((2<<j)*(1<<(j-3))*1600*a,2)
        M=4096
        assert b>=1000000000000
        assert 10000*(2*b+M*M*2*(2*M+1))<=6*M*b
        assert 10000*528 <= 41*131072
        assert 50+41+6<=100
        stats['joint_scale']+=1
    assert 4096*4096*4096<=(1<<39)

def square_check(n,L,w_top,stats):
    # Independent read through every possible square, including composite bases.
    high=[1]*(2*n)
    for v in range(2,n+1):
        t=v*v
        for d in range(L//t+1,(L+2*n)//t+1):
            x=d*t
            assert pulse(t,x) and v>high[x-L-1]
            high[x-L-1]=v
            stats['all_square_strikes']+=1
    assert high==w_top
    hist=Counter(high)
    T=1
    while T*T*T<=n:
        mid=sum(c for v,c in hist.items() if T<v<=n//T)
        tail=sum(c for v,c in hist.items() if v>n//T)
        assert T*mid<=3*n and tail<=T*T
        assert T*(mid+tail)<=4*n
        stats['square_splits']+=1
        T+=T

def shell(s,bank,widths,stats):
    n=s['N']
    W=max(t for t in widths if t<=n)
    L=n*n
    Z=s['Z']
    B=Z//n
    assert B==(factorial(n) if n<=512 else times(n,3))
    slack=0 if n<=512 else 2*n
    c=[0]+[d*sum(Z//r-B for r in range(d,n+1,d)) for d in range(1,n+1)]
    w_top=[1]*(n+n)
    cuts=(4,32,4096)
    prime_clip={M:Counter() for M in cuts}
    top=Counter()
    examples={}
    charges=Counter()
    total=Counter()
    channels=Counter()
    address=[0]*(2*n)
    labels=[0]*(2*n)
    hits=proper_flicker_rows(n,bank)
    gain=Counter()
    for x,S in hits.items():
        loc=x-L-1
        wt=min(loc+1,2*n-1-loc)
        pf=profile_from_flicker(x,S)
        j=len(pf)
        R=prod(S)
        q=S[0]
        P=pf[-1][0]
        exterior=P>n
        assert pulse(R,x)
        w=prod(p for p,e in pf for _ in range(e//2))
        w_top[loc]=w
        assert pulse(w*w,x)
        if w>1:
            assert x//(w*w)==prod(p for p,e in pf if e%2)
            if all(p< w for p,e in pf if e>=2):
                total['combined_square']+=1
            for h in (0,2,17):
                T=1<<(2*j+h)
                if w>T:
                    total['square_'+str(h)]+=1
                    assert q<=w
                    if all(p<=T for p,e in pf if e>=2):
                        total['extra_'+str(h)]+=1
        if exterior:
            assert R<=x//P<=n and P*R<=x
        elif R<=n:
            assert w*w>n
            total['interior_low_radical']+=1
        semi=len(pf)==2 and w==1
        assert not semi or exterior
        if len(S)==1:
            assert semi or (w>1 and j<=2)
            total['singleton_nonsemi']+=int(not semi)
            continue
        if R>n:
            assert not exterior
            continue
        tag=exact_species(pf)
        kind='exterior' if exterior else 'interior'
        total[kind]+=1
        divs=signed_divisors(S[1:],R)
        assert sum(t for d,t in divs)==0
        on=off=price=0
        for d,sgn in divs:
            m=q*d
            assert m<=R and pulse(m,x)
            bond=c[d]-c[m]
            on+=sgn*bond
            off+=abs(bond)
            price+=m
        assert on==sum(t*c[d] for d,t in signed_divisors(S,n))
        assert abs(on)<=off and abs(on)<=B*price+slack*len(divs)
        stats['label_products']+=len(divs)
        if kind not in examples or j>examples[kind]['rank']:
            examples[kind]=dict(x=x,rank=j,profile=pf,W=W,tag=tag,grid=grid(x,W,q),
                joint_grid=grid(x,W,R),P=P,R=R,square=w,ticks=on)
        if not exterior:
            continue
        total['exterior_rank_'+str(j)]+=1
        address[loc]=abs(on)
        labels[loc]=price
        for M in cuts:
            if M*R>n:
                assert P<=2*M*n
                prime_clip[M][P]+=1
                assert prime_clip[M][P]<=2
                if P not in top:
                    top[P]=loc
                assert top[P]==loc or abs(loc-top[P])>=P
                assert sum(1 for d,t in divs if q*d*M>n)<=M
        charges['EFT_ON']+=wt*abs(on)
        charges['EFT_OFF']+=wt*off
        charges['positive']+=wt*max(0,on)
        charges['signed']+=wt*on
        charges['labels']+=wt*price*B
        channels[tag]+=wt*on
        for J in (3,5,13):
            prior=j<=J and (w>1 or j%2==1 or j==4 or q<=s['A'])
            if not prior and w<=(1<<(2*j+17)):
                gain[J]+=wt*max(0,on)
    square_check(n,L,w_top,stats)
    assert sum(channels.values())==charges['signed']
    peak=locsum=sum(address[:n])
    peak_label=labelsum=sum(labels[:n])
    tri=locsum
    labtri=labelsum
    for i in range(1,n+1):
        locsum+=address[n+i-1]-address[i-1]
        labelsum+=labels[n+i-1]-labels[i-1]
        peak=max(peak,locsum)
        peak_label=max(peak_label,labelsum)
        if i<n:
            tri+=locsum
            labtri+=labelsum
    assert tri==charges['EFT_ON'] and labtri*B==charges['labels']
    rates=[]
    for M in cuts:
        # For any translated clip of N slots, each p>N appears at most once.
        # Each small m costs <=m*(1+N/m) and the big labels cost <=M*N per address.
        pc=len(prime_clip[M])
        cap=2*n*(n//M)+M*n*pc
        assert peak_label<=cap
        rates.append(dict(M=M,large_distinct_primes=pc,peak_cap=cap))
    stats['all_clips']+=n+1
    stats['physical']+=2*n
    stats['shells']+=1
    stats.update(total)
    print(n,total['exterior'],[charges[t]*1000000//s['scale'] for t in
        ('EFT_ON','EFT_OFF','positive','signed')],flush=True)
    return dict(N=n,scale=s['scale'],W=W,ruler=factorial_ruler(n),examples=examples,
        counters=total,charges=charges,by_species=channels,extra_positive=gain,
        rates=rates,peak_abs=peak,peak_label=peak_label,peak_scale=n*Z)

def main():
    data=json.loads((HERE/'rank_balance_receipt.json').read_text())
    cases=data['shells']
    bank=source_bank(max(s['N'] for s in cases))
    widths=prefix_waves()
    stats=Counter()
    limits(stats)
    rows=[shell(s,bank,widths,stats) for s in cases]
    report=dict(all_checks_ok=True,native_operator_receipts=stats,shells=rows,
      operators=dict(EFT_ON='absolute value after summing all signed least-pivot bonds per exterior multi-hit address',
        EFT_OFF='sum absolute bonds on those same addresses before pairing',
        proof='sharpFrontierSources through N, slot_center_range when the whole proper radical fits, divisible_Ioc_card_eq',
        coordinates='(wave index, physical slot, quotient, remainder). Factorial scale and residual kept separately',
        price='finite measured label costs and independent caps. Actual R on finite rows. No asymptotic prices applied to samples',
        precision='N! through 512, else N cubed. Rounded label error at most N ticks. Two labels per bond.'))
    (HERE/'packed_support_receipt.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    main()
