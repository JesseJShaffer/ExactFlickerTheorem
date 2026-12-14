#!/usr/bin/env python3
"""Keep the two priced labels on the physical address. Charge the residual only once."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import isqrt, prod
import json
from pathlib import Path

from probe_native_wave_turnover import exact_species, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_newton_prefix_transfer import grid
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE
from verify_quintet_pair_reweight import proth_labels, up
from verify_reciprocal_depth_moment import SHELLS
from verify_reciprocal_least_pair_balance import paired_faces
from verify_reciprocal_signed_credit import improved_levels
from verify_smoothed_shadow_pairing import log_ratio
from verify_stationary_shift_frontier import shift_axes, convolve_shifts
from verify_vaughan_factor_axes import cutoff, logarithms

HERE=Path(__file__).resolve().parent
Z=SCALE*SCALE
# Slopes in thousandths, constant on 1/10 bins beginning at -1.
# These are trial parameters. The universal inequality holds for any nonnegative list.
FIVE=(229,231,232,232,232,231,231,230,227,224,221,216,211,202,193,179,
      160,139,121,107,97,89,82,76,70,65,60,53,44,31,14)
FOUR=(249,257,266,274,283,290,296,301,304,303,290,277,260,246,235,226,
      218,209,187,145,98,49,16)


def slope(t,index):
    return t[index] if 0<=index<len(t) else 0


def price(y,z,n):
    g=FIVE if n==5 else FOUR
    a,b=(slope(g,((t+1)*10)//1) for t in (y,z))
    return max(Q(0),1-(a*(y+(n-1)*z)+b*(z+(n-1)*y))/Q(1000))


def double_cell(n,d):
    assert d%10==0
    g=FIVE if n==5 else FOUR
    values=[slope(g,10*i//d) for i in range(n*d+1)]
    for i in range(-d,(n-1)*d):
        for j in range(i,(n-2)*d-i+1):
            a,b=values[d+i],values[d+j]
            num=1000*d-a*(i+(n-1)*j)-b*(j+(n-1)*i)
            if num>0:
                yield i,j,num*(1 if i==j else 2)


def ten(b,d):
    assert 350<=b<=390
    h=400-b
    sc=1000*d
    rooms={}
    for k in range(-2*d,3*d+1):
        lo,hi=800*d+h*k,800*d+h*(k+2)
        s=improved_levels(Q(lo,sc),Q(hi,sc))[0]-Q(1,1000)
        assert s>0 and s/2 < Q(215 if b>=380 else 240,1000)
        rooms[k]=int(SCALE*s)
    support=charged=improved=0
    old=new=0
    for i,j,num in double_cell(5,d):
        a,beta=400*d+h*i,400*d+h*j
        flat=(997*sc-750*(a+beta+2*h))*SCALE//(1000*sc)
        better=max(flat,rooms[i+j])
        assert 0<flat<=better
        base=5*sc*a*beta
        weight=6*Z*SCALE*h*h*num
        old+=up(weight,flat*base)
        new+=up(weight,better*base)
        improved+=int(better>flat)
        support=max(support,a+beta)
        charged+=1
    return {'least':b,'mesh':d,'cells':charged,'improved':improved,
            'max_lower_sum':str(Q(support,sc)),'flat':up(old,SCALE),'upper':up(new,SCALE)}


@lru_cache(maxsize=None)
def s_tick(j):
    return int((improved_levels(Q(j,10000),Q(j+1,10000))[0]-Q(1,1000))*SCALE)


def six(b,d,step):
    # alpha in [54,2000-4b] in thousandths. For a fixed alpha use m=(2-alpha)/4,
    # h=m-b, a=m+h*y, c=m+h*z. In these coordinates da dc = h*h dy dz.
    assert 440<=b<=480
    cells=list(double_cell(4,d))
    total=old=count=0
    S=4000*d
    for a in range(54,2000-4*b,step):
        A=min(a+step,2000-4*b)
        v=4000-2*A if A<=80 else 4000
        w=2000-a-4*b
        M=2000-A
        m=(2000-a)
        for i,j,num in cells:
            b0=M*d+(M-4*b)*i
            c0=M*d+(M-4*b)*j
            tl=b0+c0
            if tl>=S:
                continue
            th=min(S,2*m*d+w*(i+j+2))
            assert 0<tl<th and b0>=4*b*d and c0>=4*b*d
            left,right=tl*10000//S,up(th*10000,S)
            flat=(997*S-750*th)*SCALE//(1000*S)
            # The upper envelope is a maximum of affine functions, the first decreasing
            # and the others increasing. Include each crossing cell when taking the minimum.
            extra=quick_floor(left,right)
            better=max(extra,flat)-A*SCALE//1000
            flat-=A*SCALE//1000
            assert 0<flat<=better<2*b*SCALE//1000
            # coefficient (4 - 2 alpha * 1_{alpha<=xi}) from half a packet
            cost=Z*SCALE*v*num*(A-a)*w*w
            den=2*1000*1000*d*a*b0*c0
            total+=up(cost,den*better)
            old+=up(cost,den*flat)
            count+=1
    return {'second':b,'mesh':d,'alpha_step':step,'panels':count,
            'six_upper':up(total,SCALE),'flat':up(old,SCALE)}


# Range minima of the actual carry lower bounds on 1/10000 strips.
@lru_cache(maxsize=None)
def floor_block(i,k):
    if k==0:
        return s_tick(i)
    return min(floor_block(i,k-1),floor_block(i+(1<<(k-1)),k-1))


def quick_floor(i,j):
    k=(j-i).bit_length()-1
    return min(floor_block(i,k),floor_block(j-(1<<k),k))


def three_matchings(b,step):
    # Each (2,1) gives one of three partitions of four primes. Use the
    # smaller product on each. The original charge covers any complementary
    # product whose two primes clear the short upper-mask threshold.
    total=old=count=0
    for a in range(540,20000-40*b,step):
        A=min(a+step,20000-40*b)
        weight=80000-4*a if A<=800 else 80000
        for k in range(max(20*b,10000-A),10000-a//2,step):
            j=min(k+step,10000-a//2)
            flat=(9970000-750*j-1000*A)*SCALE//10000000
            s=max(quick_floor(k,j)-A*SCALE//10000,flat)
            assert 0<flat<=s<2*b*SCALE//1000
            val=log_ratio(j-10*b,10*b)[1]
            # log((t-b)/b)/t is the unordered pair density.
            size=weight*(A-a)*(j-k)*val*Z
            den=10000*a*k
            total+=up(size,den*s)
            old+=up(size,den*flat)
            count+=1
    return {'second':b,'step_per_10000':step,'cells':count,'upper':up(total,SCALE),
            'flat':up(old,SCALE)}


def charges(x,N,W,S):
    L,exp=logarithms(N+1)
    q,r,*rest=S
    assert len(S)==5 and x==prod(S)
    T=tuple(paired_faces(N,S))
    pos=sum(max(0,t[-1]) for t in T)
    assert all((j,k)==(2,1) for _,_,j,k,sgn in T if sgn>0)
    assert sum(t[-1] for t in T)==6-2*sum(a*b>N for a,b in combinations(S,2))
    lo=Q(19,50)
    y=[50*exp(p)[0]-20 for p in S]
    assert sum(y)<0
    prices=[(i,j,price(y[i],y[j],5)) for i,j in combinations(range(5),2)]
    assert sum(h for _,_,h in prices)>=10
    high=cutoff(N,lo)
    free=Q(0)
    traces=[]
    # Exactly the high-q label pair domain. Use the smaller .215 head on the complement.
    if q>cutoff(N,Q(43,200)):
        cap=cutoff(N,Q(43,50))
        for i,j,h in prices:
            ab=S[i]*S[j]
            if S[i]<=high or ab>cap or not h:
                continue
            assert pulse(ab,x)
            traces.append([i,j,grid(x,W,ab),str(h)])
            free+=3*h/5
    # On the second-source schedule, inspect each actual partition once.
    matched=[]
    if (cutoff(N,Q(54,1000))<q<=cutoff(N,Q(80,1000)) and
             cutoff(N,Q(1,5))<r<=cutoff(N,Q(12,25))):
        for a,b,j,k,sgn in T:
            if sgn<=0:
                continue
            P=min(a,r*b)
            pair=[t for t in S[1:] if pulse(t,P)]
            assert prod(pair)==P and len(pair)==2 and q*P>N and q*P*P<=x
            if pair[0]>cutoff(N,Q(12,25)):
                matched.append([P,pair,grid(x,W,q*P)])
    assert len({v[0] for v in matched})==len(matched)
    # The multiplier x/N^2 only affects an outer shrinking collar.
    if q>high:
        assert pos<=6 and all(a*b<=N for a,b in combinations(S,2))
    extra=min(free,Q(pos)) if q<=high and r<=cutoff(N,Q(12,25)) else Q(0)
    assert not extra or not matched
    return {'N':N,'x':x,'W':W,'factorial':L,'labels':S,'positive':pos,'extra':str(extra),
            'priced_pairs':traces,'matches':matched,'species':exact_species([(p,1) for p in S]),
            'lane':[x%12,x%4,5%4]}


def replay(N,bank):
    W,H,_,ruler,_=anchor_for_shell(N)
    cuts=[cutoff(N,Q(i,1000)) for i in (215,350,380,440,480)]
    stats=Counter()
    extra_ticks=[Q(0),Q(0)]
    weights=Counter()
    sample={}
    hist=Counter()
    cum=[0]
    for v in convolve_shifts(shift_axes(N,H,ruler[0])):
        cum.append(cum[-1]+v)
    cutoff_small=cutoff(N,Q(54,1000))
    cutoff_fifth=cutoff(N,Q(1,5))
    xi=cutoff(N,Q(80,1000))
    for x,row in proper_flicker_rows(N,bank).items():
        if len(row)!=5 or prod(row)!=x or row[0]<=cutoff_small or (row[0]<=cuts[0] and row[1]<=cutoff_fifth):
            continue
        rec=charges(x,N,W,row)
        stats['profiled']+=1
        q,r=row[:2]
        d=x-N*N
        w=cum[min(d,len(cum)-1)]-cum[min(max(0,d-H),len(cum)-1)]
        if not w or not rec['positive'] or q>cuts[2] or r>cuts[4]:
            continue
        tag='high' if q>cuts[1] else 'middle' if q>cuts[0] else 'second'
        extra=Q(rec['extra'])+2*len(rec['matches'])
        stats[tag+'_rows']+=1
        weights[tag+'_mass']+=w*rec['positive']
        if extra:
            stats[tag+'_extra']+=1
            weights[tag+'_paid']+=w*extra
            # The log projection follows the exact paid fraction. It keeps its interval.
            for p in row:
                if p>xi:
                    for i,tick in enumerate(log_ratio(p,1)):
                        extra_ticks[i]+=extra*w*tick
            sample.setdefault(tag,rec)
            hist[str(rec['lane'])]+=1
    return {'N':N,'W':W,'H':H,'stats':stats,'examples':sample,'lane_counts':hist,
            'extra_ticks':[extra_ticks[0]//(cum[-1]*H),up(extra_ticks[1],cum[-1]*H)],
            'fractions':{s:str(weights[s+'_paid']/Q(weights[s+'_mass'])) for s in
                         ('high','middle','second') if weights[s+'_mass']}}


def six_checks():
    total=0
    for v in combinations_with_replacement(range(-10,31),4):
        if sum(v)>0:
            continue
        y=[Q(i,10) for i in v]
        a=[(price(i,j,4),i+j) for i,j in combinations(y,2)]
        assert sum(f for f,_ in a)>=6
        assert all(f<=2 for f,s in a if s>0)
        for t in (0,5,10,20):
            assert sum(f for f,s in a if 10*s<=t)+2*sum(10*s>t for f,s in a)>=6
            total+=1
    return total


def main():
    controlled=[]
    for bits in ((351,381,388,408,472),(361,370,381,390,498),(60,481,483,484,492),
                 (382,383,385,386,464),(226,382,383,391,618),(60,405,481,483,571)):
        cert=proth_labels(bits)
        S=[p for p,_ in cert]
        x=prod(S)
        row=charges(x,isqrt(x),510510,S)
        row['proth']=cert
        controlled.append(row)
    assert controlled[-1]["matches"]
    source=source_bank(max(SHELLS))
    finite=[replay(n,source) for n in SHELLS]
    ten_rows=[ten(b,200) for b in (350,360,370,375,380,385)]
    ten_rows.append(ten(380,1000))
    six_rows=[six(b,20,2) for b in (440,450,460,470,480)]
    matches=[three_matchings(b,10) for b in (440,450,460,470,480)]
    matches.append(three_matchings(480,1))
    assert ten_rows[-1]['upper']<32756830902
    native={'six_cuts':six_checks(),'full_flicker_rows':sum(x['stats']['profiled'] for x in finite),
            'further_charged':sum(x['stats'][t] for x in finite for t in x['stats'] if t.endswith('_extra')),
            'charged_tags_constructed':sum(len(a['priced_pairs']) for a in controlled)}
    data={'all_checks_ok':True,'scale':SCALE,'native_operator_receipts':native,'samples':finite,
          'proth':controlled,'ten':ten_rows,'six':six_rows,'matchings':matches,
          'five_slopes':FIVE,'four_slopes':FOUR}
    (HERE/'simplex_reuse_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print(native,ten_rows,six_rows,matches)
    for s in finite:
        print(s['N'],s['stats'],s['fractions'])


if __name__=='__main__':
    main()
