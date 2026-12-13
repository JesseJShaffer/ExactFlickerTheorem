#!/usr/bin/env python3
"""Project the union of two prime masks onto the actual Flicker quotient grid."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json

from probe_native_wave_turnover import pulse,profile,exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler
from verify_newton_prefix_transfer import grid
from verify_prime_source_phase import SCALE
from verify_ordered_prefix_frontier import integer_power
from verify_quintet_pair_reweight import up,proth_labels
from verify_reciprocal_signed_credit import BOURGAIN_LINES
from verify_rotor_extended_pairs import profile_from_flicker
from verify_simplex_reuse import double_cell,quick_floor
from verify_smoothed_shadow_pairing import log_ratio
from verify_vaughan_factor_axes import cutoff

HERE=Path(__file__).resolve().parent
Z=SCALE*SCALE


def parts(S,H,T,Y,match):
    # S contains the actual prime labels. Products 1 are allowed.
    if match:
        a=frozenset()
        other=frozenset(p for p in S if p<=Y or p>H*H)
    else:
        a=frozenset(p for p in S if p<=Y)
        other=frozenset(p for p in S if p>H*H//T)
    return a,S-a-other,other


def fits(S,B,H,T,Y,head,match):
    a,_,other=parts(S,H,T,Y,match)
    return (max(S,default=1)<=head and prod(S)<=B*H and prod(a)<=T and prod(other)<=B)


def project(S,B,H,T,Y,head,match):
    assert fits(S,B,H,T,Y,head,match) and 1<=T<=H and Y*T<=H*H
    a,pool,other=parts(S,H,T,Y,match)
    chosen=set(a)
    if prod(a)<H:
        for p in sorted(pool,reverse=True):
            chosen.add(p)
            if prod(chosen)>=H:
                break
    chosen=frozenset(chosen)
    assert prod(chosen)<=H*H and prod(S-chosen)<=B
    v=chosen if match else S-chosen
    assert all(p>Y for p in v)
    return v


def placed(S,T,bounds,match):
    if prod(S)<prod(T):
        S,T=T,S
    B,H,small,Y,head=bounds
    V=project(S,*bounds,match)
    assert fits(T,*bounds,match)
    union=S|T
    # Delete already moved labels before multiplying the attached axis.
    A=union-V
    v,w=prod(V),prod(A)
    assert v*w==prod(union) and A.isdisjoint(V) and V<=S
    if match:
        assert v<=H*H and w<=B*B*v
    else:
        assert v<=B and w<=B*H*H*H
    return V,A


def spectrum(bounds,match):
    B,H,_,_,head=bounds
    F=[frozenset()]
    for p in source_bank(min(head,B*H)):
        F.extend([t|{p} for t in F if fits(t|{p},*bounds,match)])
    for n in range(1,B*H+1):
        labels=profile(n,source_bank(isqrt(n)))
        s=frozenset(p for p,e in labels)
        assert (prod(s)==n and fits(s,*bounds,match))==(s in F and prod(s)==n)
    phi={s:prod(p-1 for p in s) for s in F}
    G=sum(Q(1,v) for v in phi.values())
    # selbergOptWeight on this downward closed family.
    lam={s:(-1 if len(s)%2 else 1)*prod(s)*sum(Q(1,phi[u]) for u in F if s<=u)/G for s in F}
    assert lam[frozenset()]==1 and all(abs(c)<=1 for c in lam.values())
    for s in F:
        assert all(s-{p} in phi for p in s)
    ker=Counter()
    checks=Counter()
    for s in F:
        for t in F:
            V,A=placed(s,t,bounds,match)
            ker[prod(V)*prod(A)]+=lam[s]*lam[t]
            checks['union']+=1
            checks['shared']+=int(bool(s&t))
            checks['shared_moved']+=int(bool(V&s&t))
    assert sum(c/d for d,c in ker.items())==1/G
    # Independent full-period evaluation of all centered products, cell by cell.
    W=prod(set().union(*F))
    if W<=30030:
        total=Q(0)
        for u in range(1,W+1):
            y=sum(w for s,w in lam.items() if pulse(prod(s),u))
            direct=sum(c for d,c in ker.items() if pulse(d,u))
            assert y*y==direct
            if not any(pulse(p,u) for p in set().union(*F)):
                assert direct==1
            total+=direct
        assert total*G==W
        checks['period_slots']=W
    record={'match':match,'bounds':bounds,'support':len(F),'G':str(G),'checks':checks}
    return record,lam,ker


def rung(n,bank):
    W=1
    for p in bank:
        if W*p>n:
            break
        W*=p
    else:
        raise ValueError('prime bank too short for ruler')
    return W, factorial_ruler(n)


def newton_grid(x,W,j,v,a):
    V=j*v
    h=x%V+V*((x//V)%a)
    assert x//(V*a)==(x//V)//a and x%(V*a)==h
    row=grid(x,W,V*a)
    assert row[2:]==[x//(V*a),h] and W*row[0]+row[1]==x
    return row


def physical(N,bank):
    W,ruler=rung(N,bank)
    rows=proper_flicker_rows(N,bank)
    L=N*N
    high,cap=cutoff(N,Q(38,100)),cutoff(N,Q(86,100))
    lower=cutoff(N,Q(215,1000))
    tests=Counter()
    chosen={}
    for x,S in rows.items():
        if len(S)!=5 or S[0]<=lower or prod(S)!=x:
            continue
        for i,j in combinations(S,2):
            m=i*j
            if i<=high or m>cap:
                continue
            # Verify the exact finite square using the projected label set on every lift.
            if m not in chosen:
                # Use the exact physical product. N^.999/m rounds downward before use.
                B=cutoff(N,Q(999,1000))//m
                H=1
                while B*(H+1)*(H+1)*(H+1)<=cutoff(N,Q(297,1000)):
                    H+=1
                bounds=(B,H,1,1,lower)
                res,lam,ker=spectrum(bounds,False)
                chosen[m]=(bounds,lam,ker)
            bounds,lam,ker=chosen[m]
            u=x//m
            assert pulse(m,x) and grid(x,W,m)[2:]==[u,0]
            assert sum(c for d,c in ker.items() if pulse(d,u))==1
            assert all(p>lower for p,_ in profile_from_flicker(x,S))
            tests['charged']+=1
    # All small-shell addresses at every actual pair, including rejected cofactors.
    sample=None
    for m,(bounds,lam,ker) in chosen.items():
        for u in range(L//m+1,(L+2*N)//m+1):
            x=m*u
            y=sum(c for s,c in lam.items() if pulse(prod(s),u))
            assert y*y==sum(c for d,c in ker.items() if pulse(m*d,x))
            tests['physical_cofactors']+=1
            if y!=1 and sample is None:
                sample={'x':x,'pair':m,'cofactor':u,'square':str(y*y),'grid':grid(x,W,m),
                        'labels':profile(x,bank)}
        for s in lam:
            for t in lam:
                V,A=placed(s,t,bounds,False)
                assert m*prod(V)<=cutoff(N,Q(999,1000))
                assert prod(A)<=cutoff(N,Q(297,1000))
                for end in [L,L+2*N]:
                    newton_grid(end,W,m,prod(V),prod(A))
                    tests['endpoint_shear']+=1
    return {'N':N,'W':W,'factorial':ruler,'tests':tests,'pairs':len(chosen),'control':sample}


def large(match):
    # Proth labels construct x, and the square root selects its actual shell.
    bits=(481,483,60,130,131,19,696) if match else (383,397,202,203,36,779)
    cert=proth_labels(bits)
    primes=[p for p,_ in cert]
    x=prod(primes)
    N=isqrt(x)
    W,ruler=rung(N,source_bank(3000))
    assert N*N<x<=N*N+2*N and all(pulse(p,x) for p in primes)
    a,b=primes[:2]
    m=a*b
    def le(n,k):
        return integer_power(n,1000)<=integer_power(N,k)
    if match:
        q,r,t,s,_=primes[2:]
        # t in [.964,.965], alpha <= .061. 2R=.272, h=.017.
        assert not le(m,963) and le(m,965) and le(q,61)
        assert Q(272+61+1,1000)<=BA(Q(963,1000))
        B,H=1<<136,1<<17
        assert le(B,136) and le(H,17)
        bounds=(B,H,1,2,1<<200)
        j=m*q
        prior=272
    else:
        r,t,s,_=primes[2:]
        assert not le(m,779) and le(m,781)
        B,H=1<<218,1<<26
        assert le(B,218) and le(H,26)
        bounds=(B,H,1,1,1<<215)
        j=m
        prior=413
    S,T=frozenset((r,s)),frozenset((t,s))
    V,A=placed(S,T,bounds,match)
    v,w=prod(V),prod(A)
    assert le(m*v,999) and not le(v*w,prior)
    if not match:
        assert le(w,297)
    assert pulse(j*v*w,x) and not pulse(j*prod(S)*prod(T),x)
    attached=(j//m)*w
    sample=newton_grid(x,W,m,v,attached)
    prev=newton_grid(x-W,W,m,v,attached)
    assert sample[3]==0 and prev[3]!=0
    return {'match':match,'N':N,'W':W,'factorial':ruler,'x':x,'certificates':cert,
            'pair':m,'long':m*v,'attached':attached,'label_source_sets':[sorted(S),sorted(T)],'moved':sorted(V),'rest':sorted(A),
            'full_grid':sample,'previous_grid':prev,'old_exponent_milli':prior,
            'species':exact_species([(p,1) for p in sorted(primes)])}

def BA(t):
    a,b=BOURGAIN_LINES['BA1']
    assert a==Q(-9711,11000) and b==Q(139,110)
    return a+b*t


def ten_floor(hi,cap):
    # Effective G/log N. Use the high factor product on the long axis.
    V=min(Q(246,1000),Q(999,1000)-hi)
    h=(Q(297,1000)-V)/3
    if V<2*h:
        return Q(0)
    assert h>0 and V+hi<=Q(999,1000)
    # Rough log density at u >= V/(2h).
    cost=max(Q(3,5),2*h/V)
    # Additional cut when a single large prime could exceed the admissible head.
    u=max(0,V-cap)
    loss=u*(h+u/2)/cap
    return V+h-cost*h/4-loss


def ten_price(d,b):
    # Each integer unit in the slopes is 1/1000.
    h=400-b
    sc=1000*d
    cap=Q(215 if b==380 else 240,1000)
    rooms={}
    for k in range(-2*d,3*d+1):
        t=Q(800*d+h*(k+2),sc)
        old=(Q(997,1000)-3*t/4)/2
        fresh=ten_floor(t,cap)
        assert 0<old<cap
        rooms[k]=int(2*old*SCALE),int(2*max(old,fresh)*SCALE)
    old=new=used=count=0
    for i,j,num in double_cell(5,d):
        a,c=400*d+h*i,400*d+h*j
        f,g=rooms[i+j]
        assert g>=f>0
        weight=6*Z*SCALE*h*h*num
        base=5*sc*a*c
        old+=up(weight,f*base)
        new+=up(weight,g*base)
        count+=1
        used+=int(g>f)
    return {'least':b,'mesh':d,'old':up(old,SCALE),'new':up(new,SCALE),'cells':count,
            'using_new':used}


def other_cuts(b):
    total=old=changed=0
    for a in range(540,20000-40*b,10):
        A=min(a+10,20000-40*b)
        weight=80000-4*a if A<=800 else 80000
        for t in range(max(20*b,10000-A),10000-a//2,10):
            k=min(t+10,10000-a//2)
            room=quick_floor(t,k)-A*SCALE//10000
            better=room
            if t>=9600:
                v=Q(9990-k,10000)
                base=BA(Q(t,10000))-Q(10+A,10000)
                if 5*v<=base and base+v<=Q(2*b,1000):
                    better=max(room,int(SCALE*(base+17*v/20)))
            amount=weight*(A-a)*(k-t)*log_ratio(k-10*b,10*b)[1]*Z
            den=10000*a*t
            total+=up(amount,den*better)
            old+=up(amount,den*room)
            changed+=int(better>room)
    return {'second':b,'cells_improved':changed,'old':up(old,SCALE),'new':up(total,SCALE)}


def independent_cells():
    # Full square grid instead of symmetry doubling. The cell density is 6/(5ab*2G).
    count=0
    for b in (350,380):
        from verify_simplex_reuse import FIVE
        exact=0
        size=10
        delta=Q(400-b,1000)
        for i in range(-size,4*size):
            for j in range(-size,3*size-i+1):
                x,y=Q(i,size),Q(j,size)
                a=Q(2,5)+x*delta
                c=Q(2,5)+y*delta
                t=a+c+2*delta/size
                gi=Q(FIVE[i+size] if i+size<len(FIVE) else 0,1000)
                gj=Q(FIVE[j+size] if j+size<len(FIVE) else 0,1000)
                weight=max(0,1-gi*(x+4*y)-gj*(y+4*x))
                if not weight:
                    continue
                G0=(Q(997,1000)-3*t/4)/2
                G1=ten_floor(t,Q(215 if b==380 else 240,1000))
                level=Q(int(2*SCALE*max(G0,G1)),SCALE)
                val=Q(6,5)*weight*delta*delta/(a*c*level*size*size)
                exact+=up(val.numerator*Z,val.denominator)
                count+=1
        assert abs(up(exact,SCALE)-ten_price(size,b)['new'])<=1
    return count


def matches():
    # The original three-match method. A grid unit is 1/10000.
    S=10000
    before=after=cells=0
    line={}
    for t in range(9600,9731):
        V=Q(9990-t-1,S)
        line[t]=int((BA(Q(t,S))-Q(1,1000))*SCALE),int(Q(17,20)*V*SCALE)
    for a in range(540,800):
        for t in range(9600,S-a//2):
            level,gain=line[t]
            s=level-(a+1)*SCALE//S
            # Verify the rough exponent for every rectangle and the cofactor head.
            assert 0<s and 5*(9990-t-1)*SCALE<=s*S
            assert s*S+(9990-t-1)*SCALE<4000*SCALE
            assert s<=quick_floor(t,t+1)-(a+1)*SCALE//S
            wt=80000-4*a
            amount=wt*log_ratio(t+1-4800,4800)[1]*Z
            den=S*a*t
            before+=up(amount,den*s)
            after+=up(amount,den*(s+gain))
            cells+=1
    return {'cells':cells,'second':480,'old':up(before,SCALE),'new':up(after,SCALE)}


def main():
    controls=[]
    for match in (False,True):
        for b in ((5,2,1,1,5),(11,3,2,2,11),(23,4,2,2,23),(37,5,3,3,37)):
            controls.append(spectrum(b,match)[0])
    big=[large(False),large(True)]
    bank=source_bank(510510)
    frames=[physical(N,bank) for N in (20887,117091,510510)]
    ten=[ten_price(200,b) for b in (350,360,370,375,380)]+[ten_price(1000,380)]
    other=matches()
    coarse=[other_cuts(b) for b in (440,450,460,470,480)]
    earlier=json.loads((HERE/'joint_wave_budget_receipt.json').read_text())['directed_paper_terms']
    assert ten[-1]['old']==earlier['three_debits'][1] and other['old']==earlier['three_debits'][2]
    new=earlier['three_debits'][0]+ten[-1]['new']+other['new']
    assert 0<new<earlier['debit']
    stats=sum((c['checks'] for c in controls),Counter())
    stats.update(sum((f['tests'] for f in frames),Counter()))
    stats['large_union_strikes']=len(big)
    stats['independent_square_cells']=independent_cells()
    change=(earlier['debit']-new)*(earlier['target_scale']//SCALE)//4
    data={'all_checks_ok':True,'native_operator_receipts':stats,'frames':frames,'controls':controls,
          'large':big,'ten':ten,'match':other,'coarse_matching':coarse,'scale':SCALE,'old_debit':earlier['debit'],
          'debit':new,'joint_units':earlier['target_scale'],
          'joint_target':earlier['with_both_prefixes']-change,
          'remainder_target':earlier['signed_test_threshold']-change}
    (HERE/'split_wave_mask_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print(stats,ten,other,new,data['joint_target'],data['remainder_target'])


if __name__=='__main__':
    main()

