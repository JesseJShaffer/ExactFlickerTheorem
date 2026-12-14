#!/usr/bin/env python3
"""Second and third label cuts on a physically placed signed cofactor."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse, profile
from verify_all_lane_cofactor_capacity import source_bank
from verify_newton_prefix_transfer import grid
from verify_quintet_pair_reweight import proth_labels
from verify_triprime_interval import BANDS, Z, depth_choice, loglo, room
from verify_vaughan_factor_axes import cutoff
from verify_vaughan_first_owner_sign import signed_divisors
from verify_vaughan_type_two_carry import power_le

HERE=Path(__file__).resolve().parent


@lru_cache(maxsize=None)
def pairs(A,step):
    # The second label is above the first, and their product is within A.
    return [(s,S,t,T,max(T,A-t),loglo(S,s)*loglo(T,t))
            for s in range(2,A//2,step) if (S:=s+step)<A//2
            for t in range(S,A-S,step) if (T:=min(t+step,A-S))>t]


def choose_axis(j,k,g,G,s,S,t,T):
    # Subtract q after maximizing. P contains r and a subset of {c,s,t}.
    choices=[(room(j,k)-G-S-T,'r')]
    for i,h,p,name in ((g,G,S+T,'rc'),(s,S,G+T,'rs'),(t,T,G+S,'rt'),
                       (g+s,G+S,T,'rcs'),(g+t,G+T,S,'rct'),(s+t,S+T,G,'rst'),
                       (g+s+t,G+S+T,0,'rcst')):
        if k+h<=999:
            choices.append((room(j+i,k+h)-p,name))
    return max(choices)


def alt_axis(j,k,g,G,s,S,t,T):
    labels=[('c',g,G),('s',s,S),('t',t,T)]
    trials=[]
    for m in range(4):
        for E in combinations(labels,m):
            upper=k+sum(row[2] for row in E)
            if upper<=999:
                a=room(j+sum(row[1] for row in E),upper)
                trials.append((a-sum(row[2] for row in labels if row not in E),
                               'r'+''.join(row[0] for row in E)))
    return max(trials)


def panels(step):
    total=Counter()
    cells=Counter()
    largest={}
    checked=0
    for l,h,A,C in BANDS:
        for a in range(l,h,step):
            b=min(a+step,h)
            for j in range(max(1000-a,b),(2000-b)//2,step):
                k=min(j+step,(2000-b)//2,(3952-4*b)//3)
                if k<=j:
                    continue
                assert a+j>=1000 and b+2*k<=2000 and 4*b+3*k<=3952 and j>=b
                lo=max(C,(998-a-A)-(3*j)//4)
                hi=994-b-2-(3*k+3)//4
                price=1000*Z//(2001-a-j)
                if h==80:
                    price=price*24//25
                common=loglo(b,a)*loglo(k,j)*price
                for g in range(lo,hi,step):
                    G=min(hi,g+step)
                    assert 4*(a+g+A)+3*j>=3992 and 4*(b+G+2)+3*k<=3976
                    for s,S,t,T,n,fac in pairs(A,step):
                        assert 2<=s<S<=t<T<=n and S+T<=A and t+n>=A and n+n>=A
                        cap,axis=choose_axis(j,k,g,G,s,S,t,T)
                        if step==5:
                            assert (cap,axis)==alt_axis(j,k,g,G,s,S,t,T)
                            checked+=1
                        depth,lower=depth_choice(cap-b,n)
                        if not lower:
                            continue
                        inc=common*fac*(G-g)*lower//(1000*Z*Z*Z*Z*Z)
                        assert inc>0 and Q(depth)*n < cap-b
                        total[axis]+=inc
                        cells[axis]+=1
                        if inc>largest.get(axis,[0])[0]:
                            largest[axis]=[inc,[a,b,j,k,g,G,s,S,t,T],n,cap-b,depth]
    return dict(step=step,total=sum(total.values()),by_axis=total,cells=cells,
                independent_placements=checked,largest=largest)


def clipped(S,A):
    return sum(v for m,v in signed_divisors(S) if m<=A)


def second_read(T,A,D):
    # T contains all distinct prime labels of the nonunit z, including repeats once.
    s=T[0]
    if s>A:
        return int(D>0)-1
    if any(a*b<=A for a,b in combinations(T[1:],2)):
        return None
    def gap(c):
        return sum(t<=c<s*t for t in T[1:])
    return int(0<D<s)+gap(A)-gap(D)


def tiers(S,A):
    if not S or not A:
        return int(A>0)
    B=isqrt(A)
    small=[p for p in S if p<=B]
    # Union support contains at most one label above B.
    v=clipped(small,A)-sum(clipped(small,A//p) for p in S if B<p<=A)
    assert v==clipped(S,A)
    return v


def read(S,A,D,counters):
    assert S and D<=A
    P=tiers(S,A)-tiers(S,D)
    R=sum(v for m,v in signed_divisors(S) if m<=D or m>A)
    assert P+R==0
    value=second_read(S,A,D)
    if value is not None:
        assert R==value,(S,A,D,R,value)
        counters['second_read']+=1
    if D and D<S[0] and len(S)>=2 and S[0]*S[1]<=A and value is not None:
        assert R>=1 and P<=-1
        counters['new_disjoint_credits']+=1
        counters['new_units']+=R
        if R>1:
            counters['strict_bonus']+=1
        assert not all(a*b>A for a,b in combinations(S,2))
    if R<0 and S[0]<=A:
        assert (len(S)>=3 and S[1]*S[2]<=A) or (D>=S[0] and D!=A)
    counters['all']+=1
    return P,R


def constructed(bits):
    data=proth_labels(bits)
    q,r,c,s,t,*more=[p for p,_ in data]
    S=sorted([s,t]+more)
    z=prod(S)
    x=q*r*c*z
    N=isqrt(x)
    W=510510
    assert N*N<x<=N*(N+2) and q<r<c*z<=N<q*r and q*r*r<=N*N
    assert not power_le(N,q,Q(80,1000)) and power_le(N,q,Q(250,1000))
    assert power_le(N,q*q*q*q*r*r*r,Q(3952,1000))
    A,D,C=(cutoff(N,Q(j,1000)) for j in (40,2,50))
    def fits(a):
        return power_le(N,r*r*r*prod([q*c*a]*4),Q(3988,1000))
    assert C<c and pulse(c,x) and not pulse(c*c,x) and fits(D) and not fits(A)
    assert S[:2]==[s,t] and D<s<t and s*t<=A
    assert all(t*p>A for p in S[2:])
    P,R=read(S,A,D,Counter())
    assert R==1+sum(p<=A<s*p for p in S[2:])
    a=grid(x,W,q*r*c)
    assert a[2:]==[z,0]
    return dict(N=N,W=W,x=x,proth=data,grid=a,previous=grid(x-1,W,q*r*c),
                z=z,A_D_C=[A,D,C],prefix=P,residual=R)


def test_rows():
    totals=Counter()
    cases=[]
    bank=source_bank(600)
    for n in range(2,4801):
        S=[p for p,k in profile(n,bank)]
        for A in (1,6,10,23,32,90):
            for D in sorted({0,1,isqrt(A),A}):
                read(S,A,D,totals)
    for n in range(1,10):
        for S in combinations(bank[:10],n):
            for A in (6,11,23,48,90,360,2310):
                for D in (0,1,2,3,6):
                    read(S,A,D,totals)
    for bits in ((222,795,148,9,19,807),(222,795,148,9,19,35,772)):
        cases.append(constructed(bits))
    return totals,cases


if __name__=='__main__':
    counts,cases=test_rows()
    print(counts,[r['residual'] for r in cases],flush=True)
    lower=[]
    for step in (5,3,2):
        entry=panels(step)
        lower.append(entry)
        print(step,sum(entry['cells'].values()),entry['total'],entry['by_axis'],flush=True)
    counts['trial_boxes_second_way']=lower[0]['independent_placements']
    counts['large_square_addresses']=len(cases)
    data=dict(all_checks_ok=True,units=Z,native_operator_receipts=counts,
              constructed=cases,panels=lower)
    (HERE/'tiered_interval_receipt.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')

