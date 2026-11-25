"""Integer enclosures of logarithms and linear-sieve functions."""
from fractions import Fraction
from functools import lru_cache

Q=1<<96
N=36


def ceiling(a,b):
    return -((-a)//b)


def atanh_log(num,den):
    # log(num/den), with 1 <= num/den <= 2.
    x=num-den; y=num+den
    if x==0: return 0,0
    assert 0<x*3<=y
    a=x*Q//y
    b=ceiling(x*Q,y)
    lo=hi=0
    l,h=a,b
    aa,bb=a*a,b*b
    for j in range(N):
        d=2*j+1
        lo+=2*l//d
        hi+=ceiling(2*h,d)
        l=l*aa//(Q*Q)
        h=ceiling(h*bb,Q*Q)
    # At x/y <= 1/3 the entire positive tail is < 1/Q.
    assert 18*Q<8*(2*N+1)*3**(2*N+1)
    return lo,hi+1


LN2=atanh_log(2,1)


@lru_cache(maxsize=None)
def lb(a,b=1):
    """Return enclosing integers with denominator Q for log(a/b)."""
    assert a>0 and b>0
    if a<b:
        lo,hi=lb(b,a)
        return -hi,-lo
    k=a.bit_length()-b.bit_length()
    n=b<<k
    if n>a:
        k-=1; n>>=1
    l,h=atanh_log(a,n)
    return l+k*LN2[0],h+k*LN2[1]


def ln_ratio(a,b):
    """Log of the ratio of two positive enclosed real values."""
    return (lb(a[0],b[1])[0],lb(a[1],b[0])[1])


def exp_small(x):
    if x==0: return Fraction(1),Fraction(1)
    assert 0<x<1
    term=s=Fraction(1)
    for k in range(1,32):
        term=term*x/k
        s+=term
    return s,s+term*x/32*Fraction(33,32)


@lru_cache(maxsize=1)
def exp_gamma():
    n=96
    h=sum((Fraction(1,j) for j in range(1,n+1)),Fraction())
    a,b=lb(n)
    correction=-Fraction(1,2*n)+Fraction(1,12*n*n)
    lo=h-Fraction(b,Q)+correction-Fraction(1,120*n**4)
    hi=h-Fraction(a,Q)+correction
    return exp_small(lo)[0],exp_small(hi)[1]


def sieve_functions(s):
    # s stays between 1 and 3 in every requested level/alpha pair.
    assert 1<=s<=3
    gl,gh=exp_gamma()
    upper=(2*gl/s,2*gh/s)
    if s<=2:
        lower=(Fraction(),Fraction())
    else:
        a,b=lb(s.numerator-s.denominator,s.denominator)
        lower=(upper[0]*a/Q,upper[1]*b/Q)
    return lower,upper


def outward(x,scale=10**12):
    lo,hi=x
    return [lo.numerator*scale//lo.denominator,ceiling(hi.numerator*scale,hi.denominator)]
