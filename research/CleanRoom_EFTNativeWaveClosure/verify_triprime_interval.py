#!/usr/bin/env python3
"""Price separated interval labels on the same q,r,c marks used in the prime transfer."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_interval_label_credit import lowerlog, LEVELS
from verify_newton_prefix_transfer import grid
from verify_quintet_pair_reweight import proth_labels
from verify_reciprocal_phase_pair_carry import pair_level_range
from verify_triprime_transfer import BANDS
from verify_vaughan_factor_axes import cutoff
from verify_vaughan_first_owner_sign import signed_divisors
from verify_vaughan_type_two_carry import power_le

HERE = Path(__file__).resolve().parent
Z = 1_000_000_000_000_000_000
# All exponent panels below are in thousandths. g is [c], t is [p].
@lru_cache(maxsize=None)
def loglo(x,y):
    return int(Z*lowerlog(x,y))


@lru_cache(maxsize=None)
def room(left,right):
    assert 500 <= left < right <= 999
    return (1000*pair_level_range(Q(left,1000),Q(right,1000))[0]-1)//1


@lru_cache(maxsize=None)
def depth_choice(need,n):
    for s in LEVELS:
        if s*n < need:
            return str(s), int(2000*Z*lowerlog(s-1,1)/(s*n))
    return None,0


def axis_room(a,b,j,k,g,G,t,T):
    # The same x = P Q v with the head terms attached to Q on each choice.
    choices=[]
    if k+G <= 999:
        choices.append((room(j+g,k+G)-b-T, 'rc'))
    if k+T <= 999:
        choices.append((room(j+t,k+T)-b-G, 'rp'))
    if k+T+G <= 999:
        choices.append((room(j+g+t,k+T+G)-b, 'rcp'))
    return max(choices,default=(0,'none'))


def panels(step):
    bins = Counter()
    boxes = Counter()
    examples = {}
    for l,h,A,C in BANDS:
        for a in range(l,h,step):
            b=min(a+step,h)
            for j in range(max(1000-a,b), (2000-b)//2,step):
                k=min(j+step,(2000-b)//2,(3952-4*b)//3)
                if k<=j:
                    continue
                assert a+j>=1000 and b+2*k<=2000 and 4*b+3*k<=3952 and j>=b
                # D fits and A fails, strictly. The endpoints use a one-milli pad.
                lo=max(C,(998-a-A)-(3*j)//4)
                hi=994-b-2-(3*k+3)//4
                price=1000*Z//(2001-a-j)
                if h==80:
                    price=price*24//25
                common=loglo(b,a)*loglo(k,j)*price
                for g in range(lo,hi,step):
                    G=min(hi,g+step)
                    assert 4*(a+g+A)+3*j>=3992 and 4*(b+G+2)+3*k<=3976
                    for t in range(2,A,step):
                        T=min(A,t+step)
                        n=max((A+1)//2,A-t)
                        budget,axis=axis_room(a,b,j,k,g,G,t,T)
                        depth,factor=depth_choice(budget,n)
                        if not factor:
                            continue
                        f=common*loglo(T,t)*(G-g)*factor//(1000*Z*Z*Z*Z)
                        assert f>0
                        key=axis+'_'+depth
                        bins[key]+=f
                        boxes[key]+=1
                        if axis not in examples or f>examples[axis][0]:
                            examples[axis]=[f,[a,b,j,k,g,G,t,T],n,budget,depth]
    return {'milli_step':step,'value_ticks':sum(bins.values()),'boxes':boxes,
            'by_axis_depth':bins,'largest':examples}


def marked(bits,small,expect):
    rows=proth_labels(bits)
    q,r,c,*tail=(p for p,_ in rows)
    tail+=list(small)
    assert all(p in (2,3) for p in small)
    z=prod(tail)
    u=c*z
    K=q*r
    x=K*u
    N=isqrt(x)
    W=510510
    assert N*N<x<=N*(N+2) and q<r<u<=N<K and K*r<=N*N
    assert power_le(N,K*K*K*q,Q(3952,1000))
    assert not power_le(N,q,Q(80,1000)) and power_le(N,q,Q(250,1000))
    A,D,C=(cutoff(N,Q(j,1000)) for j in (40,2,50))
    assert c>C and not pulse(c*c,x) and pulse(c,u)
    def fits(a):
        return power_le(N,r*r*r*(q*c*a)*(q*c*a)*(q*c*a)*(q*c*a),Q(3988,1000))
    d=A if fits(A) else D if fits(D) else 0
    labels=sorted(set(tail))
    signed=signed_divisors(labels)
    prefix=sum(s for v,s in signed if d<v<=A)
    residual=sum(s for v,s in signed if v<=d or v>A)
    assert prefix+residual==int(c==u)
    eligible=[]
    for p in labels:
        if not d==D or not D<p<=A:
            continue
        if all(t*t>A and t*p>A for t in labels if pulse(t,z//p)):
            eligible.append(p)
    if eligible:
        assert all(a*b>A for a,b in combinations(labels,2))
        assert residual==sum(D<t<=A for t in labels)>=len(eligible)
    assert [residual,len(eligible)]==expect
    reads=[grid(x,W,K*c*v) for v,s in signed]
    assert all(y[3]==0 for y in reads)
    return {'W':W,'sources_proth':rows,'small':small,'x':x,'N':N,'K':K,
            'u':u,'z':z,'A_D_C_d':[A,D,C,d],'interval_labels':eligible,
            'prefix':prefix,'residual':residual,'grid':grid(x,W,K*c),
            'previous':grid(x-1,W,K*c),'divisor_addresses':len(reads)}


def radical_controls():
    # The quotient exceeds A on the repeated two-power row. Its distinct source set fits.
    rows=[]
    for q0,r0,c0,m in [(190,880,883,47),(190,900,903,7),(190,903,907,0)]:
        records=proth_labels((q0,r0,c0))
        q,r,c=(v for v,_ in records)
        z=1<<m
        x=q*r*c*z
        N=isqrt(x)
        A,C=cutoff(N,Q(1,25)),cutoff(N,Q(1,20))
        assert q*r*r<=N*N<x<=N*(N+2) and N<q*r and A<=C<=r<c
        assert not power_le(N,q,Q(2,25)) and power_le(N,q,Q(1,4))
        assert not power_le(N,r*r*r*(q*c)*(q*c)*(q*c)*(q*c),Q(3988,1000))
        assert z<q and pulse(c,x) and not pulse(c*c,x)
        group=([2] if m else [])
        assert prod(group)<=A and z>A if m==47 else z<=A
        terms=signed_divisors(group)
        assert sum(s for v,s in terms if v<=A)==int(z==1)
        assert sum(s for v,s in terms if v>A)==0
        cap=q*r*(r+1)*(A+1)>N*(N+2)
        assert not cap or z<=A
        rows.append({'N':N,'W':510510,'x':x,'sources':records,'v2':m,
                     'uses_diagonal':cap,'z':z,'A':A,'C':C,'grid':grid(x,510510,q*r*c)})
    return rows


def main():
    cases=[marked(*line) for line in (
        ((222,795,148,23,31,781),(),[2,2]),
        ((222,795,148,832),(2,3),[-1,0]),
        ((222,795,195,788),(),[-1,0]),
        ((222,795,125,858),(),[0,0]))]
    bounds=[panels(step) for step in (5,3,2)]
    assert bounds[-1]['value_ticks']>0
    native={'full_address_divisor_reads':sum(c['divisor_addresses'] for c in cases),
            'interval_labels':sum(len(c['interval_labels']) for c in cases),
            'negative_controls':sum(c['residual']<0 for c in cases)}
    controls=radical_controls()
    native['radical_controls']=len(controls)
    data={'all_checks_ok':True,'native_operator_receipts':native,'units':Z,'radical':controls,
          'controls':cases,'lower_panels':bounds}
    (HERE/'triprime_interval_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print(native,[(b['milli_step'],b['value_ticks'],sum(b['boxes'].values())) for b in bounds],
          bounds[-1]['largest'])


if __name__=='__main__':
    main()
