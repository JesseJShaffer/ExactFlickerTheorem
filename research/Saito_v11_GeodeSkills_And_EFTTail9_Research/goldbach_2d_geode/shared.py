"""Exact pin moments, head primes, directed matrix operations and bank error."""
from fractions import Fraction as F
from math import isqrt,prod
from pathlib import Path
from functools import lru_cache
from subprocess import check_output,run
from tempfile import TemporaryDirectory
HERE=Path(__file__).resolve().parent
E=F(82302627,400000000000)
E0=F(6573568213,31250000000000)
TAG='asymptotic_zero_pnt_proof'
def down(x,n=10**6):return x.numerator*n//x.denominator
def up(x,n=10**6):return -((-x.numerator*n)//x.denominator)
def rootup(x,Q=10**16):return F(isqrt(x.numerator*Q**2//x.denominator)+1,Q)
def compile_run(name):
    with TemporaryDirectory() as t:
        exe=Path(t)/name
        run(['c++','-O3','-std=c++17',str(HERE/(name+'.cpp')),'-o',str(exe)],check=True)
        return check_output([str(exe)],text=True)
def source(n):
    s=bytearray(n+1);max_target=n
    for p in range(2,isqrt(n)+1):
        if not s[p]:
            for m in range(p*p,n+1,p):
                cof,rem=divmod(m,p);t,r=divmod(m,6);T,z=divmod(t,p)
                assert p*cof+rem==m and t*6+r==m and T*(6*p)+z*6+r==m
                s[m]=1
    primes=[p for p in range(3,n+1,2) if not s[p]]
    prime_bank_max=primes[-1] if primes else 0
    assert isqrt(max_target)<=prime_bank_max
    return primes
P=source(20001)
@lru_cache(None)
def local(B):
    Q=10**32;var=cov=Q
    for p in P:
        if p<=B:continue
        k=p-1
        var=(var*(k**3+1)+k**3-1)//k**3
        cov=(cov*(k**4-1)+k**4-1)//k**4
    tail=1-F(1,4*20000**2)
    return F(var,Q)/tail-1,F(cov,Q)-1
def first(l,u,h,e):
    l=max(l,2-h*(1-e)/e) if e else l
    if l>=u:return F(0)
    def g(x):return 2*h*(1-e)-2*e*(2-x)
    return max(F(0),((1+e)*(u-l)*(g(l)+g(u))/2-2*e*u*g(u))/h)
def pin(h,d,e):
    l=2-d;w=2*h
    m=max(first(l,2,h,e),first(w,d,h,e)) # reflected interval (w,d]
    # 2+w-u=w, 2-l=d. Correction when d<=w has zero reversed mean.
    s=min(4*(d+e*(4-d)),4*(d+w+e*(w+d)))
    return m/d,s/d
