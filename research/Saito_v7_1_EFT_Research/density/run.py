"""Simultaneous arm pins, a constructive common-support upper model, and adjacent CRT caps."""
from capacity import F,E,excess,ALPHAS,allocate,product,PRIMES,round_up_ratio,sqrt_up,bank
from math import prod
from functools import lru_cache
from owner_pair import build as physical_joint
from pathlib import Path
import argparse,json
HERE=Path(__file__).resolve().parent
def mean_arm(l,u,h):
    if u<=l:return F(0)
    w=2*h
    def g(t):return w*(1-E)-2*E*(2-t)
    # Positive part of the affine interval lower bound before Stieltjes integration.
    l=max(l,2-w*(1-E)/(2*E))
    if l>=u:return F(0)
    return max(F(0),((1+E)*(u-l)*(g(l)+g(u))/2-2*E*u*g(u))/h)
def pin(l,u,h):
    w=2*h;d=u-l
    main=mean_arm(l,u,h)
    dual=mean_arm(2+w-u,2-l,h)
    upper=4*(d+E*(l+u))
    lower=4*(d+w+E*(4+w-u-l))
    assert max(main,dual)<=2*d and min(upper,lower)>=4*d
    return (d,max(main,dual),min(upper,lower),main,dual,upper,lower)

@lru_cache(None)
def one(mean,supply,tau):
    # Use a fixed, reproducible price grid for optimization, all exact.
    return max((allocate(mean,supply,tau,2310,True,a),a) for a in (F(0),F(5,1000),F(10,1000),F(20,1000)))

@lru_cache(None)
def adjacent_atoms():
    ps=[p for p in PRIMES if p<=23]
    C=product(1-F(1,(p-1)**2) for p in ps)
    cells=[(F(1),F(1),F(1))]
    for p in ps:
        factor=F(p-1,p-2)
        cells=[q for a,b,prob in cells for q in ((a,b,prob*(p-2)/p),
                 (a*factor,b,prob/p),(a,b*factor,prob/p))]
    mass={}
    for a,b,prob in cells:
        c=16*C*(a+b)
        mass[c]=mass.get(c,F(0))+prob
    assert sum(mass.values())==1 and sum(k*v for k,v in mass.items())==32
    # Each tail local factor has mean 1 and variance 1/(p-1)^3.
    # Exclusive p|M or p|(M+1) gives covariance -1/(p-1)^4.
    flags=bank(10001)
    Q=10**30
    marginal=joint=Q
    for p in range(25,10002,2):
        if flags[p]:
            k=(p-1)**3
            j=k*(p-1)
            marginal=-(-marginal*(k+1)//k)
            joint=-(-joint*(j-1)//j)
    tail_sum=F(1,4*10000**2)
    variance=F(marginal,Q)/(1-tail_sum)-1
    # Omitting remaining factors (<1) bounds the joint moment upwards.
    covariance=F(joint,Q)-1
    assert covariance<0<variance
    # Complementary CRT head arms change the tail mixture at the actual head.
    # Mirror-identical ratios share the same normalized variance bound.
    weights={}
    for a,b,prob in cells:
        eta=(a*a+b*b)/(a+b)**2
        weights[eta]=weights.get(eta,F(0))+prob*C*(a+b)/2
    assert sum(weights.values())==1
    mixture=[(eta*variance+(1-eta)*covariance,w) for eta,w in weights.items()]
    assert all(0<=v<variance for v,w in mixture)
    return sorted(mass.items(),reverse=True),mixture,variance,covariance

@lru_cache(None)
def adjacent_loss(alpha):
    _,mixture,marginal,_=adjacent_atoms()
    # One-sided second-moment bound on the combined two-arm tail, per head.
    # Outward rounding also keeps accumulated rational denominators compact.
    loss=sum(w*(sqrt_up(v+alpha*alpha)-alpha)/2 for v,w in mixture)
    up=round_up_ratio(loss,10**15)
    assert up<(sqrt_up(marginal+alpha*alpha)-alpha)/2
    return up

@lru_cache(None)
def adjacent(mean,tau):
    cells,*_=adjacent_atoms()
    best=(F(0),F(0))
    for alpha in (F(0),F(1,100),F(2,100),F(3,100),F(4,100)):
        loss=adjacent_loss(alpha)
        want=2*mean-2*tau-32*loss;f=F(0)
        for cap,prob in cells:
            if want<=0:break
            benefit=cap*(1+alpha)-2*tau
            if benefit<=0:continue
            take=min(prob,want/benefit);want-=take*benefit;f+=take
        assert want<=0
        best=max(best,(f,alpha))
    return best

def mixed_constraints(blocks,K):
    # Nonnegative prices on ALL pins, with an extra price on a contiguous sub-union.
    # These are valid simultaneous joint dual tests. Normalize max lambda to one.
    _,_,d0,m0,s0=next(b for b in blocks if b[:2]==(0,K))
    for i,j,d,m,s in blocks:
        for c in (F(1,4),F(1,2),F(3,4)):
            yield (i,j,c,c*d0+(1-c)*d,c*m0+(1-c)*m,c*s0+(1-c)*s)

def micro_low(x):return max(0,-(-x.numerator*10**6//x.denominator)-1)
def micro_high(x):return -(-x.numerator*10**6//x.denominator)
def build():
    rows=[]
    for h in (F(1,2000),F(1,6)):
      w=2*h;L=1+w;U=F(2)
      for K in (2,4,8):
        edges=[L+i*(U-L)/K for i in range(K+1)]
        # All contiguous unions, dual lower and upper means, and a single global cap.
        # Superadditivity of actual disjoint pin mass also permits the sum of component means.
        pp=[pin(u,v,h) for u,v in zip(edges,edges[1:])]
        blocks=[]
        for i in range(K):
          for j in range(i+1,K+1):
            d,m,s,*_=pin(edges[i],edges[j],h)
            m=max(m,sum(p[1] for p in pp[i:j]))
            s=min(s,sum(p[2] for p in pp[i:j]))
            blocks.append((i,j,d,m,s))
        # Uniform allocation scaled by d works for every listed constraint at once.
        mstar=max(m/d for i,j,d,m,s in blocks);sstar=min(s/d for i,j,d,m,s in blocks)
        dtotal=U-L
        assert mstar<=2 and sstar>=4
        for t in (F(0),F(7,10)):
            tau=t*(1+h)
            # For representeds, tau=0. For rich targets use a threshold on the
            # *whole* PA sum, hence a subset must clear the entire threshold.
            lower=F(0);pair=F(0);win=pairwin=None
            for i,j,d,m,s in blocks:
                if m<=tau:continue
                # Monotonicity permits skipping dominated intervals of same physical length.
                if any(D==d and M>=m and S<=s and (M>m or S<s) for _,_,D,M,S in blocks):continue
                low,alpha=one(m/d,s/d,tau/d)
                if low>lower:lower=low;win=[i,j,str(alpha)]
                val,a=adjacent(m/d,tau/d)
                if val>pair:pair=val;pairwin=[i,j,str(a)]
            # A single collection of successful midpoints must service both the
            # whole population and every pin. Price the lower and source/type caps together.
            # Retain nondominated normalized prices to avoid redundant exact sorts.
            tested=0
            options=list(mixed_constraints(blocks,K))
            for i,j,c,d,m,s in options:
                if m<=tau:continue
                if any(M/D>=m/d and S/D<=s/d and tau/D<=tau/d for _,_,D,M,S in blocks):continue
                tested+=1
                value,a=one(m/d,s/d,tau/d)
                if value>lower:lower=value;win=[i,j,str(a),'global blend',str(c)]
                value,a=adjacent(m/d,tau/d)
                if value>pair:pair=value;pairwin=[i,j,str(a),'global blend',str(c)]
            ceiling=allocate(mstar,sstar,t/dtotal,2310,False)
            # t is the minimum physical threshold on this block, so every
            # synthetic poor row stays below the midpoint-dependent threshold.
            common_ceiling=allocate(mstar,sstar,tau/dtotal,2310,False)
            assert lower<=ceiling
            rows.append(dict(h=str(h),K=K,threshold=str(t),single_lower_millionths=micro_low(lower),
                             shared_model_upper_millionths=micro_high(ceiling),
                             common_cut_upper_millionths=micro_high(common_ceiling),non_dominated_mixed_prices_tested=tested,
                             pair_lower_millionths=micro_low(max(lower,pair)),raw_pair_receiver_millionths=micro_low(pair),
                             pair_price=pairwin,single_price=win,max_mean_per_length=str(mstar),
                             min_supply_per_length=str(sstar),pins=[[str(x) for x in p] for p in pp]))
    return dict(rows=rows,adjacent_grounded_residue_ledger=physical_joint(),full_carrier=True,prefix_cap_used=False,tail_split=23,pair_types=3**8,
                reference_ceiling_millionths=micro_high(allocate(F(2),F(4),F(0),2310,False)),
                prime_bank_max=10001,max_raster_target=10001)
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('--write',action='store_true');opts=pa.parse_args()
    x=build();dest=HERE/'receipt.json'
    if opts.write:dest.write_text(json.dumps(x,indent=2)+'\n')
    else:assert x==json.loads(dest.read_text())
    print('Rational paired and multi-pin three-state allocations replayed.')
