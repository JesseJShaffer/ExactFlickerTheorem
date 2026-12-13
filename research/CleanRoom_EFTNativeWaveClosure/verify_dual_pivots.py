#!/usr/bin/env python3
"""All-pair cross-check of the common small-label bound and the two-pivot cut."""
from collections import Counter
from itertools import combinations
from math import prod
import json
from verify_harmonic_pivots import (HERE,pulse,grid,prefix_waves,factorial_ruler,
    source_bank,proper_flicker_rows,profile_from_flicker)
from verify_rotor_extended_pairs import divisor_rotor_labels

def check(n,W,x,S,C,B,stats,samples):
    Z=B*n
    err=0 if n<=512 else n
    def F(d):
        return C[d] if d<=n else 0
    j=len(S)
    terms=divisor_rotor_labels(tuple(S))
    small=sum(h for h,_ in terms if 4096*h<=n)
    direct=sum((1-2*(k%2))*F(h) for h,k in terms)
    dlow=direct-err*(1<<j)
    rate=1<<(j-3)
    # The tests with a small integral threshold check nonempty transitions
    # even below the much larger proof onset.
    threshold=max(0,min(16,(dlow-B*small-1)//(Z*rate)))
    exterior_gap=dlow>B*small
    abr=[]
    for q,r in combinations(S,2):
        assert pulse(q,x) and pulse(r,x)
        seen=set()
        joint=cost=absolute=pos=small_cost=0
        good=None
        crossing=0
        for d,k in divisor_rotor_labels(tuple(v for v in S if v!=q and v!=r)):
            h=q*r*d
            assert h not in seen and pulse(h,x)
            seen.add(h)
            s=F(d)+F(h)-F(q*d)-F(r*d)
            assert s>=-4*err
            joint+=(1-2*(k%2))*s
            absolute+=abs(s)
            if k%2:
                continue
            pos+=1
            cost+=max(s,0)
            if h<=n:
                assert s<=B*(q-1)*r*d+4*err
            if 4096*h<=n:
                small_cost+=h
                continue
            if d<n and s+4*err>threshold*Z:
                if threshold:
                    if not (min(q,r)>1<<threshold and (d<<threshold)<n and h>(n<<(threshold-1))):
                        assert s<=threshold*Z+4*err
                        continue
                crossing+=1
                if good is None:
                    good=(q,r,d,k,h,s,grid(x,W,h))
        assert pos==rate and joint==direct and small_cost<=small
        assert absolute>=cost>=direct
        if exterior_gap:
            assert good is not None
            if threshold>0:
                stats['wide_crossings']+=1
            stats['all_pair_crossings']+=1
            if str(threshold) not in samples:
                samples[str(threshold)]=dict(N=n,W=W,x=x,profile=profile_from_flicker(x,S),
                    Z=Z,signed=direct,boundary=good,small=small)
        abr.append(absolute)
    stats['pivots']+=len(abr)
    stats['pairs_including_repeats']+=len(abr)*int(prod(S)!=x)
    stats['all_pair_rows']+=int(exterior_gap)
    stats['negative_reads']+=int(direct<0)
    stats['rows']+=1
    return direct,min(abr),small

def replay(data,s,bank,stats):
    n=s['N']
    B=data['Z']//n
    W=s['W']
    assert W==max(w for w in prefix_waves_cached if w<=n)
    assert data['scale']==B*n*n*n
    C=[0]+[d*sum(B*n//r-B for r in range(d,n+1,d)) for d in range(1,n+1)]
    L=n*n
    samples={}
    hits=proper_flicker_rows(n,bank)
    k=n//4096
    # Full integer labels, including non-squarefree ones, across every clip.
    all_labels=[0]*(n+n)
    for h in range(1,k+1):
        for v in range(1+L//h,1+(L+n+n)//h):
            assert pulse(h,h*v)
            all_labels[h*v-L-1]+=h
    peak=a=sum(all_labels[:n])
    for i in range(n):
        a+=all_labels[i+n]-all_labels[i]
        peak=max(a,peak)
    assert peak<=2*k*n
    stats['clips']+=n+1
    stats['addresses']+=2*n
    comp=Counter()
    bins=Counter()
    for x,S in hits.items():
        j=len(S)
        if j<3:
            continue
        # All interior ranks six and higher. Supplement by low ranks
        # on short shells and a fixed sparse set of physical slots.
        if j<6 and n>2310 and not pulse(503,x-L):
            continue
        profile=profile_from_flicker(x,S)
        if profile[-1][0]>n:
            continue
        v,ab,small=check(n,W,x,S,C,B,stats,samples)
        loc=x-L
        assert 0<=small<=all_labels[loc-1]
        wt=min(loc,2*n-loc)
        comp['EFT_ON']+=wt*v
        comp['EFT_OFF']+=wt*ab
        comp['positive']+=wt*max(0,v)
        bins[str((j,x%12,sum(e for _,e in profile)%4))]+=wt*v
        if j>=6:
            comp['rank6plus']+=wt*max(v,0)
            comp['after_small']+=wt*max(v-B*all_labels[loc-1],0)
            comp['squarefree_labels']+=wt*small*B
    assert comp['EFT_ON']==sum(bins.values())
    assert comp['EFT_ON']<=comp['positive']<=comp['EFT_OFF']
    assert comp['after_small']<=comp['rank6plus']
    print(n,stats['rows'],stats['pivots'],stats['wide_crossings'],flush=True)
    return dict(N=n,W=W,ruler=factorial_ruler(n),measured=comp,scale=data['scale'],
                peak=peak,peak_cap=2*k*n,rails=bins,examples=samples)

if __name__=='__main__':
    prior=json.loads((HERE/'packed_balance_receipt.json').read_text())['shells']
    a=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in prior))
    prefix_waves_cached=prefix_waves()
    stats=Counter()
    rows=[replay(d,s,bank,stats) for d,s in zip(a,prior,strict=True)]
    assert stats['wide_crossings'] and stats['negative_reads'] and stats['pairs_including_repeats']
    output=dict(all_checks_ok=True,native_operator_receipts=stats,shells=rows,
        operators=dict(EFT_ON='Full signed two-pivot read on each address, independent of pivot choice',
        EFT_OFF='Minimum absolute sum before cancellation over the same pivot choices',
        coverage='Full rank >=6 interiors. Additional ranks 3..5 through 2310 or on offset pulse 503',
        grid='(wave index, slot, cofactor, remainder) at h=q*r*d. Physical prime powers via profile_from_flicker',
        precision='Integer harmonic taper B=N! through 512 else B=N cubed. At most N ticks per label above 512',
        thresholds='Positive excess over all small squarefree labels triggers crossings for every pair. Positive w uses exact integral margin above 2^(j-3) w Z.'))
    (HERE/'dual_pivots_receipt.json').write_text(json.dumps(output,indent=2,sort_keys=True)+'\n')
