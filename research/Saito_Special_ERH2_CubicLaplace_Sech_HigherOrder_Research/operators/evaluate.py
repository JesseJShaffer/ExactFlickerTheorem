"""Directed explicit-formula transforms, archimedean terms and finite budgets."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys
from mpmath import iv
from mpmath.libmp import to_rational

iv.dps=39
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'banks'))
def N(q):
    if hasattr(q,'_mpi_'): return q
    q=F(q)
    return iv.mpf(q.numerator)/q.denominator

def end(v,i):
    return F(*to_rational(v._mpi_[i]))

def interval(l,r):
    return iv.mpf([N(l).a,N(r).b])

def box(v,scale=10**9):
    return [int((end(v,0)*scale).__floor__()),int((end(v,1)*scale).__ceil__())]

def canonical(f):return {'US':'USINH','SECH':'SECH1'}.get(f,f)

def h(f,a,u):
    f=canonical(f);a=N(a);q=a*u;em=iv.exp(-q)
    if f=='SECH1':return 2*em/(1+em*em)
    if f=='USINH':return 2*q*em/(1-em*em)
    p=N(1)
    if f in ('K2','K3','K4'):p+=q
    if f=='K3':p+=q*q/3
    if f=='K4':p+=2*q*q/5+q**3/15
    return p*em

def H(f,a,x=0,t=0):
    """Real part of H(x+it). Accept rational point or interval x,t."""
    f=canonical(f);a=N(a);x=N(x);t=N(t)
    if f in ('USINH','SECH1'):
        q=iv.pi/(2*a);A=q*x;b=q*t
        exp=iv.exp(b);em=iv.exp(-b)
        u=iv.cos(A)*(exp+em)/2
        v=iv.sin(A)*(exp-em)/2
        den=u**2+v**2
        if f=='SECH1':return q*u/den
        return (iv.pi**2/(4*a))*(u**2-v**2)/den**2
    u=a*a-x**2+t**2
    v=2*x*t;den=u**2+v**2
    if f=='K1':return a*u/den
    if f=='K2':return 2*a**3*(u**2-v**2)/den**2
    if f=='K3':return 8*a**5*u*(u**2-3*v**2)/(3*den**3)
    if f=='K4':return 16*a**7*(u**4-6*u**2*v**2+v**4)/(5*den**4)
    raise ValueError(f)

def legendre(n,x):
    p=1;r=x
    for j in range(2,n+1):p,r=r,((2*j-1)*x*r-(j-1)*p)/j
    return r,p

@cache
def nodes(n):
    # Exact dyadic bracketing of all simple roots; quadrature weights from P'_n.
    found=[]
    for i in range(-64,64):
        l,r=F(i,64),F(i+1,64);v=legendre(n,l)[0]
        if v*legendre(n,r)[0]>=0:continue
        for _ in range(72):
            m=(l+r)/2
            if v*legendre(n,m)[0]>0:l=m
            else:r=m
        x=interval(l,r);p,q=legendre(n,x);dp=n*(q-x*p)/(1-x*x)
        found.append((x,2/((1-x*x)*dp**2)))
    assert len(found)==n
    return found

@cache
def panels(power,n=24):
    first=F(1,8*power);segs=[(F(0),first)]
    while segs[-1][1]<80:
        left=segs[-1][1];segs.append((left,min(2*left,F(80))))
    out=[]
    for left,right in segs:
        mid=(left+right)/2;dr=(right-left)/2
        quad=[]
        for x,w in nodes(n):
            z=N(mid)+x*N(dr)
            factor=N(dr)*w*iv.exp(-z/2)/(1-iv.exp(-z))
            quad.append((z,factor))
        rad=2*first if left==0 else left/2
        # Cauchy's derivative bound and the exact Gauss--Legendre remainder.
        fac=(right-left)*((right-left)/rad)**(2*n)/((2*n+1)*comb(2*n,n)**2)
        out.append((left,mid,fac,quad))
    return out

@cache
def arch(f,a):
    f=canonical(f);a=F(a);assert a>0
    pw=1
    while pw<a:pw*=2
    val=-iv.euler-2*iv.ln(2);err=F(0)
    for left,mid,factor,quad in panels(pw):
        if left==0:M=40*pw
        else:M=2*(1+max(F(1000),2/(a*left)))/left
        err+=M*factor
        for u,w in quad:val+=(1-h(f,a,u))*w
    # h in (0,1], thus true remainder from 80 to infinity is in the interval below.
    return val+interval(-err,err)+interval(0,end(2*iv.exp(-40)/(1-iv.exp(-80)),1))

@cache
def constant(field):
    if isinstance(field,tuple):return iv.ln(N(field[0]*field[1])/(4*iv.pi**2)),2
    return iv.ln(N(field)/(4*iv.pi**2))/2,1

@cache
def prime(field,X,f,a):
    from prices import prime_bounds
    d,b=field if isinstance(field,tuple) else (field,0)
    return tuple(F(q) for q in prime_bounds(d,b,X,canonical(f),F(a)))

@cache
def raw_budget(field,X,f,a):
    c,g=constant(field);a=F(a);pl,ph,nl,nh=prime(field,X,f,a)
    assert pl<=ph and nl<=nh and max(pl,nl)<=min(ph,nh)
    return 2*H(f,a,F(1,2))+c+g*arch(f,a)-interval(pl,ph)

@cache
def budget(field,X,f,a):
    """Bounds on the finite budget, debited on each side by the full C++ width."""
    raw=raw_budget(field,X,f,a)
    pl,ph,nl,nh=prime(field,X,f,a);extra=nh-nl
    return raw+interval(-extra,extra)

def admission(f,a):
    a=F(a);f=canonical(f)
    if f in ('K1','SECH1'):return a>F(1,2)
    if f=='K2':return a>0 and 2*a*a>=1
    if f in ('K3','USINH'):return a>=1
    return f=='K4' and a>0 and a*a>1 and 2*a**4-4*a*a+1>=0
