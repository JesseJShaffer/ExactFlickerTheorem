#!/usr/bin/env python3
"""Read both sides of a source cutoff and charge the identical two physical pair banks."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json

from probe_native_wave_turnover import profile,pulse,exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_newton_prefix_transfer import grid
from verify_quintet_pair_reweight import proth_labels,up
from verify_reciprocal_depth_moment import SHELLS
from verify_rotor_extended_pairs import profile_from_flicker
from verify_split_wave_mask import (BOURGAIN_LINES,BA,SCALE,Z,double_cell,log_ratio,
                                    placed,newton_grid,rung,ten_floor)
from verify_tiered_interval import clipped
from verify_vaughan_type_two_carry import power_le

HERE=Path(__file__).resolve().parent
pad=Q(1,1000)
ceiling=Q(999,1000)
slope_loss=Q(633,1000)


def test_tiers():
    stats=Counter()
    bank=source_bank(29)
    for i in range(1,10):
        for S in combinations(bank,i):
            M=prod(S)
            for A in sorted({0,1,3,10,27,isqrt(M),isqrt(10*M),M//7,M}):
                f=clipped(S,A)
                assert f==-(1-2*(len(S)%2))*clipped(S,M//(A+1))
                for c in S:
                    H=[p for p in S if p!=c]
                    T=[p for p in H if p*c<=A]
                    R=prod(H)//(A+1)
                    assert f==int(not H)-(1-2*(len(H)%2))*clipped(H,R)-clipped(T,A//c)
                    stats['arbitrary_pivots']+=1
                    if M<(A+1)*(A+1):
                        assert R<=A//c and clipped(H,R)==clipped(T,R)
                        if H and prod(H)//prod(T)>A:
                            assert f==(-2 if not T and len(H)%2==0 else 0)
                            stats['bank_exact']+=1
                        if H and M>A*A and f>0:
                            assert len(T)>=2 and c*prod(T)>A
                            stats['positive_necessary']+=1
    return stats


def paired_prefix(N,bank):
    W,ruler=rung(N,bank)
    stats=Counter()
    samples={}
    hits=proper_flicker_rows(N,bank)
    for x,S in hits.items():
        if len(S)<3:
            continue
        labels=profile_from_flicker(x,S)
        if labels[-1][0]>N:
            continue
        f=clipped(S,N)
        if prod(S)!=x:
            count='repeated'
        else:
            count='squarefree'
        if count=='squarefree' and len(S)%2==0:
            assert f==0
            continue
        stats[count+'_addresses']+=1
        for c in S:
            H=[p for p in S if p!=c]
            T=[p for p in H if p*c<=N]
            a,R=N//c,prod(H)//(N+1)
            assert R<=a
            left,right=clipped(T,R),clipped(T,a)
            assert f==-(1-2*(len(H)%2))*left-right
            if count=='squarefree':
                assert f==-2*right
                if f>0:
                    assert len(T)>=2 and prod(T)>a
                    stats['all_pivot_necessary']+=1
            elif left!=right:
                stats['unequal_cuts']+=1
                if 'cut' not in samples:
                    samples['cut']=dict(x=x,c=c,S=labels,T=T,a=a,R=R,scores=[left,right,f],grid=grid(x,W,c))
            if prod(H)//prod(T)>N:
                assert f==(-2 if not T and len(H)%2==0 else 0)
                stats['long_bank']+=1
            if stats['pivots']%953==0:
                assert profile(x,bank)==labels and grid(x,W,c)[2:]==[x//c,0]
                stats['independent_address']+=1
            stats['pivots']+=1
    return dict(N=N,W=W,ruler=ruler,checks=stats,examples=samples)


def matching(s,t,B,H,Y):
    # Forced small labels remain on the attached side. Pool the rest of the union.
    pool={p for p in s|t if Y<p<=H*H}
    assert prod(s-pool)<=B and prod(t-pool)<=B
    chosen=set()
    for p in sorted(pool,reverse=True):
        if prod(chosen)>=H:
            break
        chosen.add(p)
    rest=(s|t)-chosen
    l,j=prod(chosen),prod(rest)
    assert l*j==prod(s|t) and l<=H*H
    if l<H:
        assert chosen==pool and j<=B*B
    else:
        assert l*j<=prod(s)*prod(t)
    return l,j


def small_masks():
    stats=Counter()
    for b,h,t,y,cap in ((5,2,1,1,5),(11,3,2,2,11),(23,4,2,2,23),(37,5,3,3,37)):
        primes=source_bank(cap)
        def family(limit,good):
            labels=[frozenset()]
            for p in primes:
                labels+=[s|{p} for s in labels if prod(s)*p<=limit and good(s|{p})]
            return labels
        for match in (False,True):
            if match:
                F=family(b*(h+1),lambda s:prod(p for p in s if p<=y or p>h*h)<=b)
            else:
                F=family(b*h,lambda s:prod(p for p in s if p<=y)<=t and prod(p for p in s if p*t>h*h)<=b)
            for s in F:
                for u in F:
                    if match:
                        l,j=matching(s,u,b,h,y)
                        stats['match_exhausted' if l<h else 'match_threshold']+=1
                        stats['expanded']+=int(max(prod(s),prod(u))>b*h)
                    else:
                        P,Q1=placed(s,u,(b,h,t,y,cap),False)
                        l,j=prod(P),prod(Q1)
                        assert j<=l*h*h*h*h and l<=b
                        stats['joint_ten']+=1
                    assert l*j==prod(s|u)
                    stats['shared']+=int(bool(s&u))
            if b==5:
                G=sum(Q(1,prod(p-1 for p in s)) for s in F)
                w={s:(1-2*(len(s)%2))*prod(s)*sum(Q(1,prod(p-1 for p in t1)) for t1 in F if s<=t1)/G for s in F}
                W=prod(primes)
                total=0
                for x in range(1,W+1):
                    m=sum(z for s,z in w.items() if pulse(prod(s),x))
                    total+=m*m
                    assert m*m==sum(w[s]*w[t1] for s in F for t1 in F if pulse(prod(s|t1),x))
                    stats['center_slots']+=1
                assert total*G==W
    return stats


def line(tag,a):
    x,y=BOURGAIN_LINES[tag]
    return x+y*a


def hull():
    b,l=BOURGAIN_LINES['original']
    d,m=BOURGAIN_LINES['BA1']
    a=(b-d)/(m-l)
    loss=a-line('original',a)+pad
    assert Q(4,5)<a<ceiling and line('original',a)==BA(a) and loss<slope_loss
    for t in (Q(76,100),Q(4,5),a,ceiling):
        value=Q(998,1000)-3*t/4 if t<Q(4,5) else max(line('original',t),BA(t))
        assert value>=t-slope_loss+pad
    assert 0<l<1<m
    return dict(crossing=str(a),loss=str(loss),reserve=str(slope_loss-loss))


def price1(lo,hi):
    v=ceiling-hi
    h=(lo-slope_loss)/4
    cap=Q(215,1000)
    assert 0<2*h<=v and 2*h<cap and hi+v<=ceiling
    cost=max(Q(3,5),2*h/v)*h/4
    u=max(0,v-cap)
    g=v+h-cost-u*(h+u/2)/cap
    old=max(ten_floor(hi,cap),(Q(997,1000)-3*hi/4)/2)
    return old,max(g,old)


def ten(d,reference=False):
    # Old and new schedules carry exactly the same nonnegative charges.
    sc=1000*d
    prices={}
    for i in range(-2*d,3*d+1):
        lo=Q(800*d+20*i,sc)
        pair=price1(lo,lo+Q(40,sc))
        prices[i]=tuple(int(2*p*SCALE) for p in pair)
    costs=[0,0]
    changed=total=0
    for i,j,num in double_cell(5,d):
        a,b=400*d+20*i,400*d+20*j
        for k,s in enumerate(prices[i+j]):
            costs[k]+=up(6*Z*SCALE*400*num,5*sc*a*b*s)
        total+=1
        changed+=int(prices[i+j][1]>prices[i+j][0])
    if reference:
        from verify_simplex_reuse import price
        # Independent full rectangular integration without diagonal doubling.
        y=0
        for i in range(-d,4*d):
            for j in range(-d,3*d-i+1):
                a,b=Q(i,d),Q(j,d)
                c=price(a,b,5)
                y+=Q(6,5)*c*400*Z*SCALE/((400*d+20*i)*(400*d+20*j)*prices[i+j][1])
        assert abs(up(y.numerator,y.denominator*SCALE)-up(costs[1],SCALE))<=1
    return dict(mesh=d,upper=[up(c,SCALE) for c in costs],changed=changed,cells=total)


@lru_cache(maxsize=None)
def support(t):
    a=Q(t,10000)
    V=ceiling-a-Q(1,10000)
    h=V/2
    extra,tag=max((line(k,a+h)-BA(a)+h,k) for k in ('BA1','BA2'))
    d=extra/2
    assert h<d<V and BOURGAIN_LINES[tag][1]>1
    return V,d,d-Q(3,10)*d*d/V,tag


def three():
    before=after=cells=0
    choices=Counter()
    for a in range(540,800):
        for t in range(9600,10000-a//2):
            V,d,inc,tag=support(t)
            base=BA(Q(t,10000))-pad-Q(a+1,10000)
            assert Q(5,2)*V<=base/2 and base/2+d<Q(1,5) and inc>Q(17,20)*V/2
            level=int((BA(Q(t,10000))-pad)*SCALE)-(a+1)*SCALE//10000
            gain=int(inc*SCALE)
            assert Q(level+2*gain,SCALE)<=base+2*inc
            w=(80000-4*a)*log_ratio(t+1-4800,4800)[1]*Z
            den=10000*a*t
            before+=up(w,den*(level+int(Q(17,20)*V*SCALE)))
            after+=up(w,den*(level+2*gain))
            choices[tag]+=1
            cells+=1
    return dict(upper=[up(before,SCALE),up(after,SCALE)],cells=cells,choices=choices)


def witness(match):
    bits=(481,483,60,134,20,133,21,668) if match else (383,397,202,51,199,52,716)
    cert=proth_labels(bits)
    labels=[p for p,_ in cert]
    x=prod(labels)
    N=isqrt(x)
    W,ruler=rung(N,source_bank(3000))
    assert N*N<x<N*N+2*N+1 and all(pulse(p,x) for p in labels)
    m=labels[0]*labels[1]
    q=labels[2] if match else 1
    a,b,c,d=labels[(3 if match else 2):-1]
    s=frozenset([a,b])
    t=frozenset([c,d])
    def le(n,i):
        return power_le(N,n,Q(i,1000))
    if match:
        assert not le(m,963) and le(m,965) and le(q,61)
        B,H=1<<136,1<<17
        assert le(B,136) and le(H,17) and BA(Q(963,1000))>=Q(334,1000)
        assert Q(155-136,1000)*2<=BA(Q(980,1000))-BA(Q(963,1000))+Q(17,1000)
        assert max(prod(s),prod(t))<=1<<155 and min(prod(s),prod(t))>B*H
        l,j=matching(s,t,B,H,2)
        assert le(q*j,349) and not le(m*l,983) and BA(Q(983,1000))>=Q(350,1000)
    else:
        assert not le(m,779) and le(m,781)
        B,H=1<<218,1<<36
        assert le(B,218) and le(H,36) and 4*36+633<=779
        v,u=placed(s,t,(B,H,1,1,1<<215),False)
        l,j=prod(v),prod(u)
        assert j<=l*H*H*H*H and not le(j,297)
        assert not le(m*l,980) and le(j,305) and BA(Q(980,1000))>=Q(306,1000)
    assert le(m*l,999) and x%(q*m*l*j)==0
    return dict(match=match,x=x,N=N,W=W,ruler=ruler,proth=cert,m=m,pivot=q,
                masks=[sorted(s),sorted(t)],moved=l,attached=q*j,
                grid=newton_grid(x,W,m,l,q*j),previous=newton_grid(x-W,W,m,l,q*j),
                species=exact_species([(p,1) for p in sorted(labels)]))


def main():
    h=hull()
    stats=small_masks()+test_tiers()
    controls=[witness(m) for m in (False,True)]
    trial=ten(10,True)
    matches=three()
    fine=ten(1000)
    print(h,fine,matches,flush=True)
    old=json.loads((HERE/'split_wave_mask_receipt.json').read_text())
    extra=json.loads((HERE/'tiered_interval_receipt.json').read_text())['panels'][-1]['total']
    assert [fine['upper'][0],matches['upper'][0]]==[old['ten'][-1]['new'],old['match']['new']]
    low=old['debit']-fine['upper'][0]-matches['upper'][0]
    debit=low+fine['upper'][1]+matches['upper'][1]
    units=old['joint_units']
    diff=(old['debit']-debit)*(units//SCALE)//4
    target=old['joint_target']-diff
    assert debit*units==4*target*SCALE and diff>0
    budget=dict(units=units,scale=SCALE,low=low,debit=debit,joint_target=target,
                separated_target=old['remainder_target']-diff-extra,new_interval=extra)
    print(budget,flush=True)
    bank=source_bank(max(SHELLS))
    frames=[]
    for N in SHELLS:
        f=paired_prefix(N,bank)
        frames.append(f)
        print(N,f['checks'],flush=True)
        stats.update(f['checks'])
    stats['lifted_stress_cases']=len(controls)
    data=dict(all_checks_ok=True,native_operator_receipts=stats,hull=h,ten=[trial,fine],match=matches,
              budget=budget,witnesses=controls,frames=frames)
    (HERE/'reciprocal_tiers_receipt.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    main()
