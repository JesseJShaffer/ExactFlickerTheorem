"""Directed all-type allocation on two disjoint, physically oriented upper bands."""
from shared import F,P,TAG,up,down,local,E
from math import isqrt

GRID=40000
Q=10**9

def head(B):
    rows={GRID:1};period=1;C=F(1)
    for p in P:
        if p>B:break
        C*=F(p*(p-2),(p-1)**2);period*=p
        following={v:(p-1)*w for v,w in rows.items()}
        for v,w in rows.items():
            z=(v*(p-1)+p-3)//(p-2)
            following[z]=following.get(z,0)+w
        rows=following
    hist={}
    for a,w in rows.items():
        z=(a*C.numerator+C.denominator-1)//C.denominator
        hist[z]=hist.get(z,0)+w
    assert sum(hist.values())==period
    return sorted(hist.items()),period

def represented_dual(hist,period,B,m,s,z0):
    # At threshold zero F(z)=s*(z-z0)_+. A conditional second-moment
    # premium bounds the infinite Euler tail, with directed integer roots.
    S=up(s,Q);M=down(m,Q);VQ=10**16;SQ=10**8
    variance=local(B)[0];v=up(variance,VQ)
    total=0
    for z,w in hist:
        dz=z-z0
        f=0 if dz<=0 else (S*dz+GRID-1)//GRID
        rem=isqrt(VQ*dz*dz+v*z*z)+1-SQ*abs(dz)
        assert rem>=0
        premium=(S*rem+2*GRID*SQ-1)//(2*GRID*SQ)
        total+=w*(f+premium)
    k=F(16*z0,GRID)
    result=(F(M,Q)-F(total,period*Q))/k
    return result,dict(evidence_class=TAG,mean_lower_ticks=M,supply_upper_ticks=S,
        tick_denominator=Q,tail_variance_upper=str(variance),tail_variance_ticks=v,
        tail_variance_tick_denominator=VQ,call_upper_weighted_ticks=total,
        period=period,dual_denominator=str(k))

def lower_mean_interval(l,u,h,e):
    d=u-l
    def g(t):return 2*h*(1-e)-2*e*(2-t)
    assert 0<d and g(l)>0
    return ((1+e)*d*(g(l)+g(u))/2-2*e*u*g(u))/(h*d)

def derive():
    h=F(1,6);d=F(5,6);l=2-d
    bands=[(F(7,6),F(4,3)),(F(4,3),F(2))]
    assert l==1+h and sum(b-a for a,b in bands)==d
    assert bands[0][1]==bands[1][0]
    # At every M <=(1+h)X and g>(1+h)X, a=2M-g<M<g.
    assert 2*(1+h)-l==l and l>1
    m=lower_mean_interval(l,F(2),h,E)
    s=4*(d+E*(4-d))/d
    assert m==F(1597596851349991344314677,800000000000000000000000)
    assert s==F(2001563749913,500000000000)
    rows=[]
    separated=F(0)
    for a,b in bands:
        width=b-a;mass=lower_mean_interval(a,b,h,E)
        separated+=width*mass
        rows.append(dict(evidence_class=TAG,lower_exclusive=str(a),upper_inclusive=str(b),
            width=str(width),normalized_mean_lower=str(mass)))
    assert d*m>separated
    B=199;hist,period=head(B)
    z0=52790
    value,detail=represented_dual(hist,period,B,m,s,z0)
    prior=F(83168,10**6)
    assert value>prior
    lower=up(value,10**6)-1
    assert lower==83171 and F(lower,10**6)<value
    return dict(evidence_class=TAG,kind='asymptotic_represented_midpoint_lower_bound',
        h=str(h),factorial_error=str(E),union_width=str(d),upper_prime_bands=rows,
        orientation_condition='g>(1+h)X >= M and a=2M-g<M',
        prior_pin_width_limit='1-2*h',extended_oriented_width_limit='1-h',
        union_mean_lower=str(m),union_type_supply_upper=str(s),
        union_minus_separate_mean_mass=str(d*m-separated),
        head=B,directed_head_cells=len(hist),head_grid=GRID,threshold_ticks=z0,
        exact_dual_lower=str(value),strict_lower_millionths=lower,
        prior_single_pin_upper=str(prior),exact_gain_over_prior=str(value-prior),
        directed_certificate=detail,
        scope='eventual density on (X,7X/6]; two adjacent disjoint upper bands; no effective onset',
        adjacent_covariance_used_in_single_target_bound=False,
        rail_partition_is_retained_without_claiming_an_extra_supply_gain=True)

if __name__=='__main__':
    import json
    print(json.dumps(derive(),sort_keys=True,indent=2))
