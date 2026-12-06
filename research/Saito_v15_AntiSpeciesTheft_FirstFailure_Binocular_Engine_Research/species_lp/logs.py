"""Integer physical coordinates, source banks and directed prices."""
from functools import lru_cache
from math import isqrt

SCALE=1<<176
def ceil_div(a,b): return -(-a//b)


def address(m,d,A):
    t,r=divmod(m,A); q,e=divmod(m,d); T,s=divmod(t,d)
    assert A*t+r==m==d*q+e==A*d*T+A*s+r
    return q,e


def primes_to(cap):
    if cap<2: return []
    blocked=bytearray(cap+1)
    for p in range(2,isqrt(cap)+1):
        if not blocked[p]:
            blocked[p*p::p]=b'\1'*((cap-p*p)//p+1)
    return [p for p in range(2,cap+1) if not blocked[p]]


def reduced_log(a,b):
    assert b<=a<=2*b
    tl=(a-b)*SCALE//(a+b);tu=ceil_div((a-b)*SCALE,a+b)
    pl,pu=tl,tu;lo=hi=0
    sl=tl*tl//SCALE;su=ceil_div(tu*tu,SCALE)
    for j in range(72):
        lo+=2*(pl//(2*j+1));hi+=2*ceil_div(pu,2*j+1)
        pl=pl*sl//SCALE;pu=ceil_div(pu*su,SCALE)
    return lo,hi+ceil_div(9*pu,4*145)


LN2=reduced_log(2,1)


@lru_cache(maxsize=250000)
def log_interval(a,b=1):
    assert a>0 and b>0
    k=a.bit_length()-b.bit_length()
    aa,bb=(a,b<<k) if k>=0 else (a<<-k,b)
    if aa<bb:
        k-=1;aa,bb=(a,b<<k) if k>=0 else (a<<-k,b)
    lo,hi=reduced_log(aa,bb)
    return (lo+k*LN2[0],hi+k*LN2[1]) if k>=0 else (lo+k*LN2[1],hi+k*LN2[0])


@lru_cache(maxsize=None)
def fine_price(x,k):
    assert 2<=k<=5 and x>=1
    power=x**(1<<k); tick=power.bit_length()-1
    assert (1<<tick)<=power<(2<<tick)
    lo=tick*(32>>k);hi=(tick+(power!=(1<<tick)))*(32>>k)
    return lo,hi


