"""Outward upper envelopes for the *full* harmonic T_chi, with normalized banks."""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt, prod
from common import (S, CONDUCTORS, ceildiv, interval, jacobi, log_lo,
                    prime_log_mass_upper, prime_range)

def int_root(n,e):
    lo,hi=0,1
    while hi**e<=n:
        hi*=2
    while hi-lo>1:
        c=(hi+lo)//2
        if c**e<=n:lo=c
        else:hi=c
    return lo

def head_weights(jmax):
    primes=list(prime_range(1,jmax))
    out={1:1}
    for p in primes:
        out.update({p*d:-b for d,b in list(out.items()) if p*d<=jmax})
    return primes,out

def common_min_mass(d,signs,left,right):
    if right<=left:return F(0)
    # log(t)/t is decreasing throughout. Use a common endpoint for each bin.
    bins=64
    cuts=[left+(right-left)*i//bins for i in range(bins+1)]
    ps=iter(prime_range(left,right)); p=next(ps,None)
    lower={1:F(0),-1:F(0)}
    for b in cuts[1:]:
        counts={1:0,-1:0}
        while p is not None and p<=b:
            counts[signs[p%d]]+=1
            p=next(ps,None)
        for s,k in counts.items():
            lower[s]+=F(k*log_lo(b),S*b)
    return min(lower.values())

def enclose(d, signs, span, weights, stop, head, common, jmax, xs, prime_error, tailpm):
    # weights are integral values of 2b_d. All coefficients are divided by 2.
    y,z,v=d*d,d**8,int_root(d**11,8)
    jumps=[0]*(stop+1)
    for h,coeff in weights.items():
        for j in range(h,stop+1,h):
            jumps[j]+=coeff
    events=defaultdict(int)
    short_events=defaultdict(int)
    scale_sum=0
    for j in range(2,stop+1):
        a,b=max(v,y//j),z//j
        c=jumps[j]*signs[j%d]*S//(2*j)
        events[a]+=c
        events[b]-=c
        if j<=jmax:
            short_events[a]+=c
            short_events[b]-=c
        scale_sum+=c
    def rs(ev,count):
        total=error=state=0
        for x in sorted(ev):
            prev=abs(state)
            state+=ev[x]
            delta=prev-abs(state)
            # upper ticks for max envelope against d log t
            total+=delta*(xs[x]+(2 if delta>0 else 0))
            error+=abs(delta)*prime_error[x]
        assert state==0
        # Exact coefficient differs from the fixed-point approximation by <1/S.
        # Every head window lies in (V,Z]; use the full verified prime log mass.
        return max(F(0),F(total+error,S*S)+F(count,S)*head)
    val=rs(events,stop-1)
    short=rs(short_events,sum(jumps[j]!=0 for j in range(2,jmax+1)))
    common_lower=F(max(0,abs(scale_sum)-(stop-1)),S)
    correction=2*common_lower*common
    # The clipped prime-first tail contains a contiguous cofactor interval per p.
    raw_tail=sum((F(abs(b)*span,2*h*(stop//h+1)) for h,b in weights.items()),F())*tailpm
    total=max(F(0),val-correction)+raw_tail
    logd=F(log_lo(d),S)
    eta=6-total/logd
    return dict(short_zero=all(jumps[j]==0 for j in range(2,jmax+1)),
                short_upper=interval(F(0),short)[1],
                full_upper=interval(F(0),total)[1],
                margin_lower=interval(eta,eta)[0],
                full_tail_upper=interval(F(0),raw_tail)[1])

def banks():
    out=[]
    for d in CONDUCTORS:
        signs=[jacobi(n,d) for n in range(d)]
        acc=[0]
        for s in signs:acc.append(acc[-1]+s)
        assert acc[-1]==0
        span=max(acc)-min(acc)
        y,z,v=d*d,d**8,int_root(d**11,8)
        stop=max(2*d,3310)
        jmax=int_root(d**5,16)
        primes,mu=head_weights(jmax)
        top=min(z//stop,max(2*y,y+2048*d))
        common=common_min_mass(d,signs,y,top)
        events={max(v,y//j) for j in range(2,stop+1)}|{z//j for j in range(2,stop+1)}
        assert min(events)>=319
        xs={x:log_lo(x) for x in events}
        errors={x:ceildiv(S*S,2*lx) for x,lx in xs.items()}
        head=prime_log_mass_upper(v,z)
        tail=prime_log_mass_upper(v,z//(stop+1))
        cases={}
        for label,amt in [('original',0),('half_pin',1),('fully_pinned',2)]:
            weights={h:(2 if h==1 else amt*sign) for h,sign in mu.items()}
            cases[label]=enclose(d,signs,span,weights,stop,head,common,jmax,xs,errors,tail)
        assert cases['fully_pinned']['short_zero'] and cases['fully_pinned']['short_upper']==0
        out.append(dict(D=d,kappa="1/16",J=jmax,radical_period=prod(primes),
                        cofactor_head_stop=stop,common_prime_upper=top,
                        original_v3_margin_lower_rounded_5={163:'0.68902',427:'1.29129',
                        907:'1.84846',1483:'3.21576',2683:'1.72081',5923:'1.61171'}[d],banks=cases))
    return out
