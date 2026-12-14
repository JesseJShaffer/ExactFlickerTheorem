#!/usr/bin/env python3
"""Combine both terminal bands and the adaptive square class at fixed addresses."""
from collections import Counter
from math import factorial
import json
from verify_harmonic_pivots import (HERE,pulse,grid,times,prefix_waves,factorial_ruler,
    source_bank,proper_flicker_rows,profile_from_flicker,signed_divisors)
from probe_native_wave_turnover import exact_species

def replay(old,bank,widths,stats):
    n=old['N']
    z=old['Z']
    B=z//n
    W=max(w for w in widths if w<=n)
    assert W==old['W'] and B==(factorial(n) if n<=512 else times(n,3))
    L=n*n
    scale=z*L
    a=old['a']
    J=old['J']
    qmax=1
    while times(qmax+1,12)<=n:
        qmax+=1
    rows=proper_flicker_rows(n,bank)
    c=[0]+[d*sum(z//r-B for r in range(d,n+1,d)) for d in range(1,n+1)]
    union=Counter()
    signed=unsigned=uncovered=0
    net=Counter()
    samples={}
    weights=[0]*(2*n)
    prime=0
    for s in range(1,2*n+1):
        x=L+s
        h=min(s,2*n-s)
        S=rows.get(x,())
        if not S:
            prime+=h*c[1]
            continue
        pf=profile_from_flicker(x,S)
        q=pf[0][0]
        j=len(pf)
        squares=[p for p,v in pf if v>=2]
        assert all(pulse(p*p,x) for p in squares)
        tag=exact_species(pf)
        assert (tag=='P_B')==(not squares)
        low=(j>=3 and (j%2==1 or j==4) and not squares)
        on=(j<=J and (low or q<=(1<<a) or squares)) or any(p>(1<<(2*j+17)) for p in squares)
        semi=j==2 and not squares and pf[1][0]>n
        early=semi and q<=qmax
        late=semi and q>n//2
        mask=4*int(bool(on))+2*int(early)+int(late)
        val=absval=0
        for d,sign in signed_divisors(S[1:],n):
            bond=c[d]-(c[q*d] if q*d<=n else 0)
            val+=sign*bond
            absval+=bond
        assert val==sum(sign*c[d] for d,sign in signed_divisors(S,n))
        signed+=h*val
        unsigned+=h*absval
        uncovered+=h*max(0,val) if not mask else 0
        weights[s-1]=val if not mask else min(0,val)
        union[mask]+=h*max(val,0)
        if not mask or val<0:
            channel=('semi' if semi else 'repeat' if squares else 'squarefree_'+str(j))
            net[channel]+=h*val
            if val and channel not in samples:
                samples[channel]=dict(x=x,W=W,grid=grid(x,W,q),q=q,profile=pf,tag=tag,mask=mask,charge=val)
    assert sum(v for k,v in union.items() if k&4)==old['rank_and_repeat']['paid']
    paid=sum(v for k,v in union.items() if k)
    retained=signed-paid
    assert retained==sum(net.values()) and uncovered==union[0]
    assert signed==old['rank_and_repeat']['all_signed']
    off=unsigned-paid
    base=B*(n-1)*L
    error=B*(29*L*n+468*L)
    assert abs(prime+signed-base)*864<=error
    assert 864*prime>=864*(base-paid-retained)-error
    assert off>=uncovered>=retained
    running=sum(weights[:n])
    best=worst=running
    total=running
    for i in range(1,n):
        running+=weights[n+i-1]-weights[i-1]
        total+=running
        best=min(best,running)
        worst=max(worst,running)
    assert total==retained
    stats['shells']+=1
    stats['finite_ON_clips']+=n
    stats['physical_addresses']+=2*n
    stats['finite_ON_positive']+=int(864*(base-paid-retained)>error)
    stats['finite_OFF_positive']+=int(864*(base-paid-off)>error)
    stats['finite_positive_part_only']+=int(864*(base-paid-uncovered)>error)
    print(n,'residual, unpaired, paid, finite prime floor per million',
          [v*1000000//scale for v in (retained,off,paid,base-paid-retained-(error+863)//864)],flush=True)
    return dict(N=n,Z=z,W=W,scale=scale,actual_prime_mass=prime,finite_floor_864=864*(base-paid-retained)-error,
      EFT_ON=retained,EFT_OFF=off,positive_only=uncovered,signed_by_channel=net,positive_by_mask=union,
      best_shift_sum=best,worst_shift_sum=worst,A=1<<a,Y=n//2,J=J,Q=qmax,
      clips_den=n*z,examples=samples,ruler=factorial_ruler(n))

def main():
    st=Counter()
    old=json.loads((HERE/'repeat_charge_receipt.json').read_text())['shells']
    bank=source_bank(max(r['N'] for r in old))
    waves=prefix_waves()
    r=dict(all_checks_ok=True,native_operator_receipts=st,
       operators=dict(EFT_ON='complete signed subset on every address, union of paid positive rows',
          EFT_OFF='absolute LPF bond sum at identical addresses, subtracting the same paid positive rows',
          mask='4 rank, 2 early, 1 late. Retain every negative term. Use actual paid totals for the finite floor.',
          scope='Finite diagnostic cuts below onset. Do not apply the asymptotic prices. N! through 512, then integer B=N cubed.',
          proof='conductor_triangle_error plus tapered_shadow_split on full Flicker profiles with cofactor and factorial phase'),
       shells=[replay(s,bank,waves,st) for s in old])
    (HERE/'rank_balance_receipt.json').write_text(json.dumps(r,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    main()
