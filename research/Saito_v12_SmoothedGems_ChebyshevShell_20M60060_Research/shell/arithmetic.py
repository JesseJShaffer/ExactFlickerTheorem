"""Integer coordinates, spline windows, price enclosures, and shell source banks."""
from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt

SCALE=1<<86
DENSITY_SCALE=1<<30
GRID=(50,100,250,500,1000,2500,5000,10000,25000)
WIDTHS=((1,4),(1,3),(1,2),(2,3))
REF=('W0','W1','FT1_1_3','FT2_1_4')
LAYERS=('W0','W1')+tuple(f'FT{k}_{a}_{b}' for k in (1,2) for a,b in WIDTHS)


def ceil_div(a,b): return -(-a//b)


def address(m,d,A):
    t,r=divmod(m,A); q,e=divmod(m,d); T,s=divmod(t,d)
    assert A*t+r==m==d*q+e==A*d*T+A*s+r
    return q,e


def windows(n):
    result={name:[0]*(2*n+1) for name in LAYERS}
    for u in range(1,2*n+1):
        s=min(u,2*n-u)
        result['W0'][u]=1; result['W1'][u]=u*(2*n-u)
        for a,b in WIDTHS:
            R=n*a//b;v=min(s,R)
            result[f'FT1_{a}_{b}'][u]=3*R*v*v-2*v**3
            result[f'FT2_{a}_{b}'][u]=10*R**2*v**3-15*R*v**4+6*v**5
    return result


def primes_to(cap):
    if cap<2: return []
    blocked=bytearray(cap+1)
    for p in range(2,isqrt(cap)+1):
        if not blocked[p]:
            blocked[p*p::p]=b'\1'*((cap-p*p)//p+1)
    return [p for p in range(2,cap+1) if not blocked[p]]


def first_after(cap,bank):
    p=cap+1
    while any(p%a==0 for a in bank if a*a<=p):p+=1
    assert isqrt(p)<=cap
    return p


def reduced_log(a,b):
    assert b<=a<=2*b
    tl=(a-b)*SCALE//(a+b);tu=ceil_div((a-b)*SCALE,a+b)
    pl,pu=tl,tu;lo=hi=0
    sl=tl*tl//SCALE;su=ceil_div(tu*tu,SCALE)
    for j in range(36):
        lo+=2*(pl//(2*j+1));hi+=2*ceil_div(pu,2*j+1)
        pl=pl*sl//SCALE;pu=ceil_div(pu*su,SCALE)
    return lo,hi+ceil_div(9*pu,4*73)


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


@lru_cache(maxsize=None)
def coarse_price(x):
    # Piecewise-linear folded binary mantissa, rounded outward to 1/32 bit.
    e=x.bit_length()-1;den=1<<e;v=x-den
    if v==0:return 32*e,32*e
    return 32*e+32*v//den,32*e+min(32,ceil_div(32*v,den)+8)


@lru_cache(maxsize=None)
def geode(d,r):
    t=d*(d+1)//2
    coeff=[(-1)**k*t for k in range(d-1)]+[(-1)**(d-1)*(t-1),(-1)**d*d*(d-1)//2]
    val=sum(c*comb(r,k) for k,c in enumerate(coeff) if k<=r)
    assert val>=t*(r==0)
    return val


@lru_cache(maxsize=150000)
def eft_price(q,C,P,rho):
    if q<P*P:return DENSITY_SCALE,DENSITY_SCALE
    xl,xh=log_interval(q);cl,ch=log_interval(C)
    a=log_interval(xl-ch,ch)[0];b=log_interval(xh-cl,cl)[1]
    low=max(Fraction(0),min(Fraction(1),1-Fraction(b,xl)/rho))
    high=max(Fraction(0),min(Fraction(1),1-Fraction(a,xh)/rho))
    assert 0<=low<=high<=1
    return low.numerator*DENSITY_SCALE//low.denominator,ceil_div(high.numerator*DENSITY_SCALE,high.denominator)


def natural_partition(n, label):
    # Three disjoint bands; the first has precedence if floor(sqrt(n))<10.
    return '2..10' if label<=10 else '11..root' if label<=isqrt(n) else 'beyond_both'


def rational_string(a,b):return str(Fraction(a,b))
