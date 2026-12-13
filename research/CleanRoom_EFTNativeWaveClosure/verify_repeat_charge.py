#!/usr/bin/env python3
"""Same-row rank and pure-square transport on every N-clip of a square shell."""
from collections import Counter
from math import factorial
import json
from verify_harmonic_pivots import (HERE,pulse,grid,times,prefix_waves,factorial_ruler,
    source_bank,proper_flicker_rows,profile_from_flicker,signed_divisors)
from verify_tapered_shadow import defect

def octave(q):
    return (q-1).bit_length()

def cost_test(stat):
    # All of this uses exponents of powers of two, with no arrays of length N.
    cases=[]
    for j in [1,2,3,4,6,9,13,20,40,99,1000]:
        a=2*j+20
        k=1600*a
        assert (1<<a)>=2400*(a+3)*(1<<j)
        reserve=2*(1<<j)*(1<<max(0,j-3))*k
        exponent=10*(1<<j)*reserve*reserve
        assert 200*a*(1<<j)<=k*(1<<max(0,j-3))
        assert 12*(a+3)*200*(1<<j)<=1<<a
        stat['integer_onset_checks']+=1
        if j<=20:
            cases.append(dict(J=j,a=a,k=k,binary_exponent=exponent))
    return cases

def scan(n,bank,widths,stat):
    k,f,slot=factorial_ruler(n)
    W=max(w for w in widths if w<=n)
    L=n*n
    U=L+n+n
    rows=proper_flicker_rows(n,bank)
    B=factorial(n) if n<=512 else times(n,3)
    Z=n*B
    # C(d)/Z from the exact floor taper. With B=n! it is slotG(n,d).
    coeff=[0]+[d*sum(Z//u-B for u in range(d,n+1,d)) for d in range(1,n+1)]
    a=max(1,n.bit_length()//8)
    A=1<<a
    J=13
    charge=[0]*(2*n)
    clip_cost=[0]*(2*n)
    incidence=Counter()
    bases={}
    Q=Counter()
    profile_ex={}
    peak=0
    for x,owners in rows.items():
        pf=profile_from_flicker(x,owners)
        q=owners[0]
        rank=len(pf)
        idx=x-L-1
        w=min(idx+1,2*n-idx-1)
        sq=[p for p,e in pf if e>=2]
        assert sq==[p for p in owners if pulse(p*p,x)]
        bonds=0
        off=0
        for d,s in signed_divisors(owners[1:],n):
            amp=coeff[d]-(coeff[q*d] if q*d<=n else 0)
            assert amp>=0
            bonds+=s*amp
            off+=amp
        if sq or q<=A:
            total=sum(sign*coeff[d] for d,sign in signed_divisors([p for p,_ in pf],n))
            assert bonds==total
            # Outward error per label <= n ticks, even for the rounded ruler.
            err=0 if n<=512 else n*(1<<rank)
            assert abs(bonds)<=off<=octave(q)*(1<<(rank-1))*Z+err
            stat['double_reads']+=1
        charge[idx]=bonds
        incidence['all_signed']+=w*bonds
        if sq:
            peak=max(peak,max(e for p,e in pf))
            stat['repeated_addresses']+=1
            for p in sq:
                t=x//(p*p)
                assert p*p*t==x
                if t in bases:
                    assert bases[t]==p
                bases[t]=p
                Q[p]+=1
                stat['square_quotients']+=1
            mx=octave(max(sq))
            # One per address for the large-square tail, even on overlaps.
            incidence['tail_stop_'+str(mx)]+=octave(q)
            incidence['EFT_ON']+=w*bonds
            incidence['EFT_OFF']+=w*off
            incidence['positive']+=w*max(bonds,0)
            if len(sq)>1:
                stat['multiple_square_sources']+=1
            label='multiple' if len(sq)>1 else ('deeper' if max(e for p,e in pf)>2 else
                   'later' if sq[0]>q else 'first')
            if label not in profile_ex and w>0:
                profile_ex[label]=dict(x=x,profile=pf,grid=[grid(x,W,p) for p,e in pf],
                    square_grids=[grid(x,W,p*p) for p in sq],ON=bonds,OFF=off,weight=w)
        low=not sq and 3<=rank<=J and (rank%2==1 or rank==4)
        active=rank<=J and (low or bool(sq) or q<=A)
        if active:
            clip_cost[idx]=max(0,bonds)
            incidence['paid']+=w*clip_cost[idx]
            if low:
                incidence['old']+=w*clip_cost[idx]
            if sq:
                incidence['paid_repeated']+=w*clip_cost[idx]
    # Independent reconstruction from the cofactor end, with the divisibility clocks.
    for p in bank:
        if p>n:
            break
        d=p*p
        assert Q[p]==U//d-L//d
        assert d*Q[p]<=2*n+d
    assert len(bases)==sum(Q.values())
    maxbin=octave(n)+1
    s=0
    offsum=0
    layers=[]
    for b in reversed(range(maxbin+1)):
        t=1<<b
        s+=incidence.pop('tail_stop_'+str(b+1),0)
        cost=sum(v for p,v in Q.items() if t<p<=2*t)
        if t*t*t<=n:
            cut=n//t
            left=sum(v for p,v in Q.items() if t<p<=cut)
            right=sum(v for p,v in Q.items() if p>cut)
            assert t*left<=3*n and right<=t*t
            assert t*(left+right)<=4*n and t*cost<=3*n
            if n<8*t*t*t:
                assert s*t<=12*(b+1)*n
            assert t*s<=12*(b+3)*n
            stat['two_range_caps']+=1
        else:
            assert sum(v for p,v in Q.items() if p>t)<=U//(t*t)
        stat['depth_layers']+=1
        layers.append([b,s,cost])
        if b==a:
            offsum=s
    assert incidence['EFT_OFF']>=abs(incidence['EFT_ON'])
    assert incidence['paid_repeated']==incidence['positive']
    # The two signed composite projections are compared to an independent
    # second-difference reconstruction of every proper pulse on the shell.
    direct=sum(w*t for w,t in zip(range(1,n+1),charge[:n]))+sum(
        (n-1-i)*v for i,v in enumerate(charge[n:]))
    assert direct==incidence['all_signed']
    central=coeff[1]*(n*n-sum(min(j,n+n-j) for j in range(1,n+n+1) if L+j in rows))
    if n<=512:
        shadow=sum((Z//r-B)*sum(s*(n*n+defect(d,L,n)) for d,s in
            signed_divisors([p for p in bank if p<=r and pulse(p,r)],n)) for r in range(1,n+1))
        assert direct+central==shadow
        stat['factorial_exact_shells']+=1
    c=sum(clip_cost[:n])
    hi=c
    phase=0
    allcost=c
    for i in range(1,n):
        c+=clip_cost[n+i-1]-clip_cost[i-1]
        allcost+=c
        if c>hi:
            hi,phase=c,i
    assert allcost==incidence['paid']
    stat['all_shifts']+=n
    stat['physical_addresses']+=2*n
    print(n,'signed repeat / unsigned / positive / added, millionths',
          [x*1000000//(Z*L) for x in [incidence['EFT_ON'],incidence['EFT_OFF'],incidence['positive'],
            incidence['paid']-incidence['old']]],flush=True)
    return dict(N=n,W=W,ruler=[k,f,slot],Z=Z,scale=Z*L,J=J,a=a,
        rank_and_repeat=incidence,examples=profile_ex,largest_valuation=peak,
        tail_octaves_at_a=offsum,octave_layers=layers,
        peak_clip=dict(phase=phase,charge=hi,denominator=Z*n))

def main():
    ns=[2,3,4,6,30,91,210,511,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    widths=prefix_waves()
    stat=Counter()
    result=dict(all_checks_ok=True,native_operator_receipts=stat,onset=cost_test(stat),
        operators=dict(EFT_ON='signed LPF bonds over every repeated physical row',
         EFT_OFF='sum of absolute bond amplitudes on the same repeated rows',
         placement='proper_flicker_rows, profile_from_flicker, grid(x,W,p), grid(x,W,p*p), fixed-t inverse check',
         valuation='p^2 pulse iff depth >= 2. Count once on each address regardless of depth.',
         scale='Z=N*N! through 512. Larger N uses B=N cubed and Z=N*B with floor taper.',
         layers='[b, sum ceil binary heights of LPFs on rows with repeated prime above 2^b, square incidences in (2^b,2^(b+1)]]',
         scope='Small diagnostic a, below large-onset guarantee. No substitution of measured clip costs into that proof.'),
        shells=[scan(n,bank,widths,stat) for n in ns])
    (HERE/'repeat_charge_receipt.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    main()
