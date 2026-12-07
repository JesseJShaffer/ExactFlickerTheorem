"""Two exact recentered extraction routes with final integer sign pincers."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb


def coarse(a, k):
    lo=1 << ((a.bit_length()-1)//k)
    hi=lo*2
    lo,hi=F(lo),F(hi)
    for _ in range(6):
        m=(lo+hi)/2
        if m**k<=a:lo=m
        else:hi=m
    return (lo+hi)/2


def prove_integer(a,k,x):
    floor=x.numerator//x.denominator
    for near in (floor,floor+1):
        if near**k==a:
            assert (near-1)**k<a<(near+1)**k
            return near
    raise ArithmeticError('Root approximation missed both adjacent integers')


@lru_cache(None)
def quartic_root(a,k):
    x=coarse(a,k)
    scale=1<<64
    for _ in range(2):
        c1=k*x**(k-1)
        h=(a-x**k)/c1
        t2=-h*comb(k,2)*x**(k-2)/c1
        t3=-h*h*comb(k,3)*x**(k-3)/c1 if k>=3 else 0
        x=x+h*(1+t2*(1+2*t2)+t3)
        x=F(x*scale//1,scale)
    return prove_integer(a,k,x)


@lru_cache(None)
def ternary_root(a):
    y=coarse(a,3)
    b=F(a)/y**3
    d=b-1/b
    t=-d*d/27
    assert abs(t)*7<1
    # s^3+3s=d, s=(d/3) T(-d^2/27), T=1+t*T^3.
    coeff=1
    power=1
    total=F(0)
    for n in range(12):
        total+=coeff*power
        num=coeff*3*(3*n+1)*(3*n+2)
        den=2*(n+1)*(2*n+3)
        coeff,rem=divmod(num,den)
        assert rem==0
        power*=t
    error=abs(power)*coeff/(1-7*abs(t))
    s=d*total/3
    es=abs(d)*error/3
    lower,upper=s-es,s+es
    assert lower**3+3*lower<=d<=upper**3+3*upper
    # x=b^(1/3), x-1/x=s and b=(1+s^2)x+s.
    return prove_integer(a,3,y*(b-s)/(1+s*s))
