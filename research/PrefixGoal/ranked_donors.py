"""Exact receiver for decreasing-height Walsh donor ranks and the derivative edge."""
import json
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import ceil, floor, isqrt
from matched_zero_factors import first_rotated_shift, rotated_shift_conditions
from smooth_flicker_replay import pi_bounds
from zero_free_sector import log_bounds

PARAMETERS = (
    ("xi_published", 1, F(3000175332800), F(5558691, 10**6), 10300),
    ("xi_2026_preprint", 1, F(3000175332800), F(4896, 1000), 10300),
    ("chi4", 4, F(10**8,4), F(28,5), 200),
    ("chi12", 12, F(10**8,12), F(28,5), 137),
)


def sector(q,t,c):
    lo,hi=log_bounds(q*t)
    assert lo>2 and c>4 and F(1,2)-1/(c*lo)-1/(c*lo**2)>0
    def bound(log):
        alpha=F(1,2)-1/(c*log)
        return ((t/alpha+alpha/t)/2)**2
    d=floor(bound(hi))
    assert d==floor(bound(lo))
    return d


def count_controls(q,T,H):
    pi_lo,pi_hi=pi_bounds()
    # T-H is a conservative lower endpoint for the allocated real interval.
    lo=log_bounds(q*(T-H)/(2*pi_hi))[0]/(2*pi_hi)
    hi=log_bounds(q*(T+H)/(2*pi_lo))[1]/(2*pi_lo)
    if q==1:
        l=ceil(log_bounds(T+H)[1])
        err=F(1038,10000)*l+F(2573,10000)*log_bounds(F(l))[1]+F(93675,10000)
    else:
        assert log_bounds(q*(T-H+2)/(2*pi_hi))[0]>F(1567,1000)
        l=ceil(log_bounds(q*(T+H+2)/(2*pi_lo))[1])
        err=(F(22737,100000)*l+2*log_bounds(F(1+l))[1]-F(1,2))/2
    # Small outward rational endpoints suffice for inventory.
    return F(floor(lo*10**8),10**8),F(ceil(hi*10**8),10**8),ceil(err)


def section(q,T,c,H):
    d=sector(q,T+H,c)
    L,U,e=count_controls(q,T,H)
    sections=[]
    for i in range(32):
        x=F(i*H,32)
        y=F((i+1)*H,32)
        # Taking the lower-endpoint left limit includes all equal ordinates in the rank.
        demand=floor(((H-x)*U+2*e)/2)
        width=ceil((demand+2*e)/L)
        supply=ceil(width*L-2*e)
        assert 0<=demand<=supply and 0<width<=H
        D=sector(q,T+x,c)
        B=F(d*(d-D),D-1)
        h=isqrt(floor(B))+1
        delta=1/(4*(T+x)**2)
        rel=((T-width)/(T+y))**2*(1-delta)/(1+delta)**2
        debit=h*(1-rel+F(h+2,d-h))
        assert 0<rel<=1 and 0<h<d
        sections.append([i,width,demand,supply,h,ceil(debit*10**6)])
    worst=max(sections,key=lambda row:row[-1])
    if worst[-1]>=10**6: raise ValueError((q,H,worst))
    n=10**6
    while not rotated_shift_conditions(d,n):n*=2
    start=first_rotated_shift(d,n)
    return dict(height=str(T),horizon=H,count_error=e,sector_at_height=sector(q,T,c),
                proved_row=d,first_sufficient_shift=start,all_shifts_degree=d-start+1,
                chart_fields=["slab","donor_width","rank_upper","supply_lower","h","debit_upper_ppm"],
                worst_slab=worst[0],slabs=sections)


def interval_counts(centers,donors,width):
    return all(sum(a-width<=v<=b+width for v in donors)>=j-i+1
               for i,a in enumerate(centers) for j,b in enumerate(centers) if j>=i)


def brute(centers,donors,width):
    if not centers:return True
    for i,v in enumerate(donors):
        if abs(v-centers[0])<=width and brute(centers[1:],donors[:i]+donors[i+1:],width):
            return True
    return False


def tests():
    checked=0
    for size in (1,2,3):
        for c in combinations_with_replacement(range(5),size):
            for v in combinations_with_replacement(range(5),size+1):
                for span in (0,1,2):
                    assert interval_counts(c,v,span)==brute(c,v,span)
                    checked+=1
    # The limiting discriminant at v=0 distinguishes the two sides of the cusp.
    from sympy import Poly, Symbol
    x=Symbol('x')
    profiles=[]
    for b,v in [(F(1),F(0)),(F(3),F(0)),(F(1),F(2)),(F(1,4),F(1,4))]:
        count=Poly(x**3-v*x**2+(b-2)*x-v*b,x).count_roots()
        actual=[]
        for root_d in (32,64,128):
            d=root_d**2;B=d*b;c=1+v/root_d
            cubic=c*x**3+d*(1-c)*x**2+(c*B-2*d)*x+B*(d-2-d*c)
            actual.append(int(Poly(cubic,x).count_roots()))
        assert all(k==count for k in actual)
        profiles.append([str(b),str(v),int(count),actual])
    # A mesoscopic block has two finite roots on x=sqrt(B)*y, and one escaping root.
    mesoscopic = []
    for v, expected in ((F(3, 4), 3), (F(5, 4), 1)):
        finite = []
        for h in (16, 32, 64):
            d, B = h**4, h**2
            c = 1 - v/h
            cubic = c*x**3 + d*(1-c)*x**2 + (c*B-2*d)*x + B*(d-2-d*c)
            finite.append(int(Poly(cubic, x).count_roots()))
        assert finite == [expected]*3
        mesoscopic.append([str(v), finite])
    return dict(interval_matching_cases=checked, scaled_cubic_cases=profiles,
                mesoscopic_cubic_cases=mesoscopic)


if __name__=='__main__':
    result={name:section(q,T,c,H) for name,q,T,c,H in PARAMETERS}
    print(json.dumps(dict(ranked_donors=result,exact_controls=tests()),indent=2,sort_keys=True))
