"""Outward rational constants for the elementary moving-window and Selberg bounds."""
from fractions import Fraction as F
from math import isqrt


def constants():
    e = F(6573568213,31250000000000)
    h = F(1,2000)
    w = 2*h
    g_left = w*(1-e)-2*e*(1-w)
    assert g_left > 0
    mean = ((1+e)*(1-w)*(w-e)-4*e*w*(1-e))/h
    assert mean>F(1576361,1000000)
    tau = F(7,10)*(1+h)
    degree = 15
    horizon = 5001
    ticks = 10**22
    c2_upper = moment_upper = ticks
    def rounded_product(value, numerator, denominator):
        return -(-(value*numerator)//denominator)
    for p in range(3,horizon+1,2):
        if any(p%d==0 for d in range(3,isqrt(p)+1,2)):
            continue
        c2_upper=rounded_product(c2_upper,(p-1)**2-1,(p-1)**2)
        den=p*(p-2)**degree
        num=(p-1)*(p-2)**degree+(p-1)**degree
        moment_upper=rounded_product(moment_upper,num,den)
    # Remaining odd-integer reciprocal tail telescopes. exp(t)<=1/(1-t).
    assert horizon%2==1 and horizon>2*degree+2
    moment=F(moment_upper,ticks)*F(horizon,horizon-degree)
    cap=16*F(c2_upper,ticks)
    # H(f)=tau*(1-f)+cap*(moment)^(1/r)*f^(1-1/r).
    # Its derivative is positive on (0,1] since cap*(1-1/r)>tau.
    assert cap*F(degree-1,degree)>tau
    def passes(fraction):
        return (mean-tau*(1-fraction))**degree > cap**degree*moment*fraction**(degree-1)
    lo,hi=0,10**6
    while lo+1<hi:
        mid=(lo+hi)//2
        if passes(F(mid,10**6)):lo=mid
        else:hi=mid
    assert passes(F(26,1000)) and not passes(F(hi,10**6))
    assert F(105,10)<cap<F(1057,100)
    return dict(e=str(e),h=str(h),mean_lower=str(mean),uniform_full_sieve_constant_upper=str(cap),
                moment_degree=degree,singularity_moment_upper=str(moment),
                residual_fraction_lower_millionths=lo,
                reported_conservative_fraction='13/500',finite_euler_horizon=horizon)


if __name__=='__main__':
    print(constants())
