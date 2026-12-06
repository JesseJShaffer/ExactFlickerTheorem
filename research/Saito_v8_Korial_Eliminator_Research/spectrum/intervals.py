"""Dyadic interval arithmetic and exact Bareiss pivots from the v7.1 spectral receipt."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

S = 1 << 96
DS = (163,427,1007,1483,2683,4027,5923)
HS = (F(1,4),F(1,3),F(2,5),F(1,2),F(3,4),F(1))
Z = (0,0)
def ceil(a,b): return -((-a)//b)
def iv(x):
    x=F(x)*S
    return x.numerator//x.denominator,ceil(x.numerator,x.denominator)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[1],a[1]-b[0]
def times(a,b):
    p=[x*y for x in a for y in b]
    return min(p)//S,ceil(max(p),S)
def scale(a,x):
    x=F(x)
    if x<0:return scale((-a[1],-a[0]),-x)
    return a[0]*x.numerator//x.denominator,ceil(a[1]*x.numerator,x.denominator)
def inv(a):
    assert a[0]>0
    return S*S//a[1],ceil(S*S,a[0])
def dot(A,B):
    u=Z
    for a,b in zip(A,B):u=add(u,times(a,b))
    return u
def trans(a,op):
    # A dyadic endpoint divided by 2^96 has at most 96 fractional decimal
    # digits. At 140 digits these inputs and the outward conversion are exact
    # apart from the correctly rounded transcendental and multiplication.
    with localcontext() as c:
        c.prec=140
        aa=getattr(Decimal(a[0])/Decimal(S),op)()
        bb=getattr(Decimal(a[1])/Decimal(S),op)()
        l=(aa.next_minus()*S).next_minus()
        u=(bb.next_plus()*S).next_plus()
        return int(l.to_integral_value(rounding='ROUND_FLOOR')),int(u.to_integral_value(rounding='ROUND_CEILING'))
def ln(a):return trans(a,'ln')
def exp(a):return trans(a,'exp')
def constants():
    def atan(k):
        a=sum((F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(40)),F())
        return iv(a)[0],iv(a+F(1,81*k**81))[1]
    pi=sub(scale(atan(5),16),scale(atan(239),4))
    n=100
    em=sum((F(1,i) for i in range(1,n+1)),F())-F(1,2*n)
    for k,b in enumerate((F(1,6),-F(1,30),F(1,42),-F(1,30),F(5,66),-F(691,2730)),1):
        em+=b/(2*k*n**(2*k))
    # Digamma expansion for H_n has alternating remainder bounded by first omitted term.
    g=sub(iv(em),ln(iv(n)))
    gamma=g[0],g[1]+iv(F(7,6*14*n**14))[1]
    return sub(sub(scale(pi,F(1,2)),gamma),ln(scale(pi,8))),pi

@lru_cache(None)
def quadrature(deg=24,panels=32):
    weights=[]
    for i in range(deg+1):
        a=[1];b=1
        for j in range(deg+1):
            if i==j:continue
            a=[-j*a[0]]+[a[k-1]-j*a[k] for k in range(1,len(a))]+[a[-1]]
            b*=i-j
        weights.append(sum((F(t*deg**k,(k+1)*b) for k,t in enumerate(a)),F()))
    assert sum(weights)==1
    w=[F()]*(panels*deg+1)
    for j in range(panels):
        for i,c in enumerate(weights):w[j*deg+i]+=c/panels
    err=F(64)*(1+sum(map(abs,weights)))*F(2,panels)**(deg+1)/(1-F(2,panels))
    return [(F(i,panels*deg),wi) for i,wi in enumerate(w)],iv(err)[1]

def pd_int(mat):
    a=[list(r) for r in mat];d=1
    for k in range(len(a)):
        q=a[k][k]
        if q<=0:return False
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                x=q*a[i][j]-a[i][k]*a[j][k]
                a[i][j]=a[j][i]=x//d
        d=q
    return True

