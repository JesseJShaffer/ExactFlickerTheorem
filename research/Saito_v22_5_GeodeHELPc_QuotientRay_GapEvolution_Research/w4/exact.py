"""Directed integer log enclosures, fixed-point G7 inversion and exact final sign checks."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
S=1<<144
def ceil(a,b):return -((-a)//b)
def mid(t):return F(sum(t),2*S)
def ticks(q):return (q.numerator*S)//q.denominator
def sqrt(q):
    v=F(q);return F(isqrt((v.numerator*S*S)//v.denominator),S)
def show(q,places=10):
    f=F(q);n=round(f*10**places);return ('-' if n<0 else '')+str(abs(n)//10**places)+'.'+str(abs(n)%10**places).zfill(places)
def small(a,b):
    n,d=a-b,a+b
    l=n*S//d;h=ceil(n*S,d); ll=l*l//S;hh=ceil(h*h,S)
    low=high=0
    for j in range(54):
        low+=l//(2*j+1);high+=ceil(h,2*j+1)
        l=l*ll//S;h=ceil(h*hh,S)
    return 2*low,2*(high+ceil(9*h,8*109))
LN2=small(2,1)
@lru_cache(maxsize=65536)
def lnbox(q):
    f=F(q);a,b=f.as_integer_ratio()
    if a<=0:raise ValueError('logarithm domain')
    k=a.bit_length()-b.bit_length()
    if F(a,b)<F(2)**k:k-=1
    if k>=0:b<<=k
    else:a<<=-k
    l,h=small(a,b);return l+min(k*LN2[0],k*LN2[1]),h+max(k*LN2[0],k*LN2[1])
def ln(q):return mid(lnbox(q))
def inverse(level,j):
    """Return root of u-j ln u = level on the increasing branch, with endpoints."""
    level=F(ticks(F(level)),S)
    u=F(max(j+3,int(level)+5))
    for _ in range(7):
        f=u-j*ln(u)-level
        deriv=1-F(j,u)
        c0=-f;c2=-F(j,2*u*u);c3=F(j,3*u**3)
        h0=c0/deriv;t2=h0*c2/deriv;t3=h0**2*c3/deriv
        u=F(ticks(u+h0*(1+t2*(1+2*t2)+t3)),S)
    t=ticks(u);eps=8192
    while True:
        a=F(t-eps,S);b=F(t+eps,S)
        al,ah=lnbox(a);bl,bh=lnbox(b)
        if a>j and a-F(j*al,S)<=level<=b-F(j*bh,S):return a,b
        eps*=2
        if eps>S//8:raise ArithmeticError('quartic pincer failed')
def exp_integer(u):
    k=max(0,int(u//mid(LN2)))
    # An integer comparison with ln(p) is the final arbiter.
    l,h=(1<<max(0,k-1)),1<<(k+2)
    while h-l>1:
        n=(h+l)//2;a,b=lnbox(n)
        if F(b,S)<=u:l=n
        elif F(a,S)>u:h=n
        else:raise ValueError('log precision is insufficient to separate integer crossing')
    return l
