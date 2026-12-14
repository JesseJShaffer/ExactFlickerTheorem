"""Outward odd-gamma archimedean form on the raw Run 37 cubic spline shifts."""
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
def jacobi(a,n):
    r=1;a%=n
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):r=-r
        if a%4==n%4==3:r=-r
        a,n=n%a,a
    return r if n==1 else 0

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
def kernel_poly(s,h):
    if s < -4 or s >= 4:return (F(),)*8
    raw=[F(comb(7,i)*sum((-1)**j*comb(8,j)*(s+4-j)**(7-i) for j in range(s+5)),5040) for i in range(8)]
    # Coefficients in the local variable v on x/h=s+v.
    return tuple(h*t for t in raw)

def shape(s,k,h):return tuple((x+y)/2 for x,y in zip(kernel_poly(s-k,h),kernel_poly(s+k,h)))
@lru_cache(None)
def quadrature(deg=20,panels=16):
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
    err=F(24)*(1+sum(map(abs,weights)))*F(1,8)**(deg+1)/F(7,8)
    return [(F(i,panels*deg),wi) for i,wi in enumerate(w)],iv(err)[1]

def arch_and_origin(h):
    # All arch integrals share eight moments on each spline limb.
    nodes,err=quadrature()
    moments=[]
    for s in range(18):
        acc=[Z]*8
        for v,w in nodes:
            x=iv(h*(s+v))
            if s==0 and v==0:
                f=iv(1)
            else:
                e=exp(scale(x,-F(1,2)))
                e2=times(e,e)
                f=times(scale(times(e,e2),2*h),inv(sub(iv(1),times(e2,e2))))
                if s==0:f=scale(f,v)
            f=scale(f,w)
            for k in range(8):
                acc[k]=add(acc[k],f)
                f=scale(f,v)
        moments.append([(v[0]-err,v[1]+err) for v in acc])
    t=exp(iv(-9*h)); t2=times(t,t); t4=times(t2,t2); term=times(t2,t)
    tail=Z
    for k in range(32):
        tail=add(tail,scale(term,F(4,4*k+3)))
        term=times(term,t4)
    tail=(tail[0],tail[1]+times(scale(term,F(4,131)),inv(sub(iv(1),t4)))[1])
    arch=[]; g0=[]
    for k in range(15):
        K=shape(0,k,h)[0]
        base=times(iv(K),tail)
        for s in range(18):
            c=list(shape(s,k,h));c=[-q for q in c];c[0]+=K
            if s==0:
                assert c[0]==0
                c=c[1:]+[F()]
            base=add(base,dot([iv(q) for q in c],moments[s]))
        arch.append(base);g0.append(iv(K))
    return arch,g0

def sector(lags,parity):
    # Reflection about the middle of nodes -7,...,+7. Integer congruences
    # with basis e_i +/- e_-i, and e_0 in the even sector.
    a=0 if parity==1 else 1
    nodes=range(a,8);M=[]
    for i in nodes:
        row=[]
        for j in nodes:
            if not i and not j:v=lags[0]
            elif not i or not j:v=scale(lags[i+j],2)
            else:v=scale(add(lags[abs(i-j)],scale(lags[i+j],parity)),2)
            row.append(v)
        M.append(row)
    return M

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

def definite(lags,parities):
    status=True
    for p in parities:
        m=sector(lags,p)
        mid=[[(a+b)//2 for a,b in rr] for rr in m]
        err=[sum(max(c-a,b-c) for (a,b),c in zip(rr,rs)) for rr,rs in zip(m,mid)]
        def side(sign):
            return [[v+(sign*err[i] if j==i else 0) for j,v in enumerate(row)] for i,row in enumerate(mid)]
        if not pd_int(side(-1)):
            if not pd_int(side(1)):return False
            status=None
    return status
def comb_lag(a,b,factor=1):
    return [add(v,scale(w,factor)) for v,w in zip(a,b)]
def radius(d,r,parities):
    status=definite(d,parities)
    if status is None:raise ArithmeticError('reference metric definiteness unresolved')
    if status is False:return None
    def fits(k):
        q=[scale(y,F(k,4096)) for y in d]
        checks=[definite(comb_lag(q,r,s),parities) for s in (1,-1)]
        if False in checks:return False
        if None in checks:raise ArithmeticError('inconclusive spectral pincer')
        return True
    lo,hi=0,4096
    while not fits(hi):hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if fits(m):hi=m
        else:lo=m
    return [lo,hi]

