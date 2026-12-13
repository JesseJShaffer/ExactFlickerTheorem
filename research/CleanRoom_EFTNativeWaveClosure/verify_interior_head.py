#!/usr/bin/env python3
"""Transfer a whole power-cleared shadow on the generated square-shell grid."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial,prod
import json
from verify_interior_frontier import (HERE, grid, pulse, profile, profile_from_flicker,
    source_bank, proper_flicker_rows, signed_divisors, prefix_waves, factorial_ruler, exact_species)
from verify_euler_head import envelope, R, TICK, ceildiv, mask_terms, root_floor

# The phase-pair extension is reported separately for factorial shift averages.
WORDS=('BABAABAAB','BABABABAAAB','BABABABAAB','BABABAAB','BABABAABAAB',
       'BAABAAABAAB','BAABAABAAB','BAABABABAAB','BAABABAAB','BAAABAABAAB',
       'BAAABABAAB','BAAAABAAAB','BAAAABABAAB','BAAAAABAAB')
def line(word):
    k,l=Q(0),Q(1)
    for c in reversed(word):
        if c=='A':
            k,l=k/(2*k+2),Q(1,2)+l/(2*k+2)
        else:
            assert c=='B'
            k,l=l-Q(1,2),k+Q(1,2)
    assert l>k
    return 1-Q(1,1000)-(Q(1,2)+l)/(2*(l-k)),(1/(l-k)-1)/2

MESH=4000
def limits(cnt):
    U,L,_=envelope(cnt)
    lines=[line(w) for w in WORDS]
    panels=[]
    for i in range(MESH):
        right=Q(i+1,MESH)
        left=Q(i,MESH)
        # Switch from exact rounding to the crossed-ray bound.
        b=Q(999,1000)-3*right/4
        c=b
        if left>Q(9,10):
            c=max(b,*(u+v*left for u,v in lines))
        panels.append((b,c))
    caps={}
    for r in [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32]:
        entries=[]
        for option in (0,1):
            # A signed Euler face costs <= max(G+,G-)/s.
            slot=min(10*R,999*r*R//1000)
            head=ceildiv(max(U[slot],L[slot])*R,slot)
            total=0
            worst=0
            for i,pair in enumerate(panels):
                if (i+1)*r<=MESH:
                    continue
                s=pair[option]*r
                j=min(int(s*R),10*R)
                assert j>=2*R and Q(j,R)<=s
                # Buchstab density <= 1 until 2, then <= .57.
                density=100 if i*r<2*MESH else 57
                total+=ceildiv(max(U[j],L[j])*R*density*r,100*MESH*j)
                worst=max(worst,ceildiv(U[j]*R,j))
                cnt['directed_panels']+=1
            rho=ceildiv(TICK,factorial(r))
            out=ceildiv(562*r*(rho+head+total),1000)
            entries.append(dict(radius=out,unit=head,upper_mask=TICK+worst,faces=total,dickman_upper=rho))
        caps[r]=entries
    return caps

from math import comb
from itertools import combinations
from functools import lru_cache

def volumes(caps,counts):
    # Unordered harmonic measures of j factors by the product cutoff.
    # The preceding primitive is increasing. Use its right endpoint and
    # the left endpoint of the reciprocal in each cell.
    step=1000
    size=step*max(caps)
    prev=[TICK]*(size+1)
    byrank={r:[TICK] for r in caps}
    for j in range(1,max(caps)+1):
        cur=[0]*(size+1)
        for i in range(step*j+1,size+1):
            cur[i]=cur[i-1]+ceildiv(prev[i-step],i-1)
            counts['volume_cells']+=1
        for r,v in byrank.items():
            v.append(cur[step*r])
        prev=cur
    for r,entry in caps.items():
        for op,a in enumerate(entry):
            # All panels use s >= 2. Use the same envelope at the
            # smallest available room for the absolute short faces.
            a['all_upper_remainder']={}
            for J in range(4,min(14,r)):
                # Apply the largest actual upper price across the nonempty cells.
                rem=ceildiv(562*r*a['upper_mask']*sum(byrank[r][J:r+1]),1000*TICK)
                a['all_upper_remainder'][J]=a['radius']+rem
    return byrank

@lru_cache(maxsize=None)
def terms(h,room,upper):
    return tuple(mask_terms(h,room,upper,Counter()))

def ablation(n,head,bank,rows,stats):
    # Use a deliberate finite short head to exercise both directions of the fold.
    L=n*n
    h=tuple(p for p in bank if p<=head)
    signed=upper=lower=absprice=priceoff=0
    counts=Counter()
    for x in range(L+1,L+2*n+1):
        src=rows.get(x,())
        clear=int(all(not pulse(p,x) for p in h))
        for d,mu in signed_divisors([p for p in src if p>head],n):
            assert pulse(d,x)
            v=x//d
            assert prod(1-pulse(p,v) for p in h)==clear
            box=Q(2) if d*d>n else Q(3)
            minus,plus=[sum(s*pulse(t,v) for t,s in terms(h,box,b)) for b in (False,True)]
            assert minus<=clear<=plus
            lower+=minus if mu==1 else -plus
            upper+=plus if mu==1 else -minus
            signed+=mu*clear
            absprice+=clear
            priceoff+=plus
            counts['word_checks']+=1
            counts['active_width']+=int(plus>minus)
    # Independent incidence on all grid moduli at once. No prime destination reads.
    a=b=0
    for d in range(1,n+1):
        f=profile(d,bank)
        if any(e>1 or p<=head for p,e in f):
            continue
        mu=1-2*(len(f)%2)
        box=Q(2) if d*d>n else Q(3)
        for up in [False,True]:
            value=0
            for t,weight in terms(h,box,up):
                m=t*d
                value+=weight*((L+2*n)//m-L//m)
                counts['endpoint_moduli']+=1
            if up==(mu==1):
                b+=mu*value
            else:
                a+=mu*value
    assert (a,b)==(lower,upper) and lower<=signed<=upper<=priceoff and abs(signed)<=absprice
    stats.update(counts)
    return dict(y=head,lower=lower,upper=upper,EFT_ON=signed,EFT_OFF=priceoff,detached=absprice,checks=counts)

def sample(n,bank,stats):
    L=n*n
    W=max(w for w in prefix_waves() if w<=n)
    hits=proper_flicker_rows(n,bank)
    checks=Counter()
    choices=[(r,root_floor(n,r)) for r in (4,6,9,12,16,20)]
    prices={r:Counter() for r,y in choices}
    examples={}
    for x in range(L+1,L+2*n+1):
        src=hits.get(x,())
        f=profile_from_flicker(x,src)
        labels=[p for p,e in f]
        k=len(labels)
        squarefree=all(e==1 for p,e in f)
        q=labels[0]
        terms0=signed_divisors(src,n)
        score=sum(w for d,w in terms0)
        primes=int(not src)
        if f[-1][0]>n:
            assert score==primes
        if squarefree and k%2==0:
            assert not score
        if len(src)%2:
            # Exact cut comparison, including arbitrary repeated factors.
            size=len(src)
            j=size//2
            strata=Counter()
            weighted=boundary=0
            for d,sig in terms0:
                deg=sum(pulse(p,d) for p in src)
                assert sig==1-2*(deg%2)
                strata[deg]+=1
                weighted+=size-2*deg
                boundary+=sum(d*p>n and not pulse(p,d) for p in src)
            assert boundary==weighted
            middle=strata[j]
            middle_all=comb(size,j)
            assert 2*middle>=middle_all
            assert size*abs(score)<=weighted<=j*middle_all+middle<=size*middle
            checks['pivot_flow']+=1
            checks['pivot_flow_repeated']+=int(not squarefree)
        if k>1 and k%2 and squarefree and labels[-1]<=n:
            j=k//2
            sizes=Counter()
            products=[]
            for z in combinations(labels,j):
                d=prod(z)
                sizes[d<=n]+=1
                if d>n:
                    products.append(z)
            assert sizes[True]>=comb(2*j,j)>=abs(score)
            h=[(d,w) for d,w in terms0 if not pulse(q,d) and q*d>n]
            assert score==sum(w for d,w in h)
            assert len(h)<=comb(2*j,j)
            assert all(not pulse(a[0],b[0]) and not pulse(b[0],a[0]) for a,b in combinations(h,2))
            checks['antichains']+=1
            assert abs(score)<=sum(1 for d,_ in terms0 if sum(pulse(p,d) for p in labels)>=j)
            checks['oversize_faces']+=len(products)
            if k not in examples:
                d=h[0][0] if h else q
                assert profile(x,bank)==f
                examples[k]=dict(x=x,grid=grid(x,W,d),q=q,d=d,valuation=f,species=exact_species(f),
                    score=score,antichain=len(h),short=sizes[True],central=comb(2*j,j))
        for r,y in choices:
            if q<=y:
                continue
            assert sum(e for p,e in f)<2*r
            b=prices[r]
            b['full']+=score
            if squarefree and k%2 and 3<=k<10:
                b['signed_3_to_9']+=score
            tag='prime' if primes else 'repeat' if not squarefree else 'odd_'+str(k) if k%2 else 'even'
            b[tag]+=score
            checks['power_gate']+=1
    for r,y in choices:
        b=prices[r]
        assert b['prime']==2*n-len(hits)
        assert b['full']==sum(v for key,v in b.items() if key not in ('full','signed_3_to_9'))
    stats.update(checks)
    controls=[ablation(n,k,bank,hits,stats) for k in (7,19)] if n<=2310 else []
    return dict(N=n,W=W,ruler=factorial_ruler(n),cuts=choices,examples=examples,prices=prices,
                ablations=controls,checks=checks)

def main():
    stats=Counter()
    caps=limits(stats)
    volume=volumes(caps,stats)
    assert max(envelope(Counter())[0][2*R:])<2*TICK
    for j in range(4,13):
        print(j,[(min((a[t]['all_upper_remainder'][j],r) for r,a in caps.items() if j<r))
                 for t in (0,1)],flush=True)
    ns=(6,30,91,210,512,2310,20887,117091,510510)
    bank=source_bank(max(ns))
    frames=[sample(n,bank,stats) for n in ns]
    rec=dict(all_checks_ok=True,native_operator_receipts=stats,panels=MESH,unit=TICK,caps=caps,
        primitive_mesh=1000,primitive=volume,frames=frames,
        operator_map=dict(on='fullShadowLow and euler_physical_flicker for signed short products',
          off='price every signed divisor by its absolute Euler upper mask on the same grid',
          calibration='Two analytic inputs are distinct. First column uses crossed rays. Second also uses stationary shifted averages.',
          warning='Directed prices for the open signed sum. No lower bound on primes inferred.'))
    (HERE/'interior_head_receipt.json').write_text(json.dumps(rec,indent=1,sort_keys=True)+'\n')
    print(stats)

if __name__=='__main__':
    main()
