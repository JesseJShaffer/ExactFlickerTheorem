"""Finite factorial-mass Chebyshev intervals and integral cardinality support on a laminar tree."""
from math import isqrt
from functools import lru_cache
from prices import BITS,SLOTS

def sieve(h):
    f=bytearray(h+1)
    for p in range(2,isqrt(h)+1):
        if not f[p]: f[p*p::p]=bytes([1])*((h-p*p)//p+1)
    return f

def small_mask(C,h):
    f=bytearray(h+1)
    for p in range(2,min(h,C)+1):
        if not f[p]:f[p*p::p]=bytes([1])*max(0,((h-p*p)//p+1))
    return f

def ceilq(a,b):return -(-a//b)

class Chebyshev:
    """No prime labels above isqrt(B) or target-shell data."""
    def __init__(self,h,tab):
        self.bound=isqrt(h);self.tab=tab;self.ps=[p for p in range(2,self.bound+1) if not sieve_cached(self.bound)[p]]
        self.flo=[0];self.fhi=[0]
        for k in range(1,h+1):
            l,u=self.price(k);self.flo.append(self.flo[-1]+l);self.fhi.append(self.fhi[-1]+u)
        assert all(self.weight(j) in (0,1) for j in range(30))
        assert all(self.weight(j)==1 for j in range(1,6))
    def price(self,k):
        e=k.bit_length()-1;i=k*SLOTS//(1<<e)-SLOTS
        return e*BITS+self.tab[i],e*BITS+self.tab[i+1]+1
    @staticmethod
    def weight(n):return n-n//2-n//3-n//5+n//30
    @lru_cache(None)
    def large_theta(self,n):
        if n<=self.bound:return 0,0
        fl,fh=self.flo,self.fhi
        l=fl[n]+fl[n//30]-sum(fh[n//d] for d in (2,3,5))
        h=fh[n]+fh[n//30]-sum(fl[n//d] for d in (2,3,5))
        for p in self.ps:
            x=p
            while x<=n:
                if self.weight(n//x):
                    a,b=self.price(p);l-=b;h-=a
                x*=p
        return max(0,l),h+self.large_theta(n//6)[1]
    @lru_cache(None)
    def bracket(self,l,h):
        small=sum(l<=p<=h for p in self.ps)
        if h<=self.bound:return small,small
        alo,ahi=self.large_theta(l-1);blo,bhi=self.large_theta(h)
        a=max(l,self.bound+1)
        return small+max(0,ceilq(blo-ahi,self.price(h)[1])),small+(bhi-alo)//self.price(a)[0]

@lru_cache(None)
def sieve_cached(n):return sieve(n)
