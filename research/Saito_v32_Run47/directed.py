"""Directed integer dyadic arithmetic. Each operation returns an enclosure.
Operation counters count interval primitives, not physical energy or bit complexity.
"""
from collections import Counter
from replay import root
Q=1<<128
OPS=Counter()
COST=Counter()
def charge(n):COST["integer_arithmetic"]+=n
def ceil(a,b): return -((-a)//b)
class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        assert l<=h
        self.l,self.h=l,h
    @classmethod
    def rat(cls,n,d=1):
        assert d>0
        OPS['rational']+=1;charge(6)
        return cls(n*Q//d,ceil(n*Q,d))
    def __add__(self,b):
        OPS['add']+=1;charge(2)
        return I(self.l+b.l,self.h+b.h)
    def __neg__(self):
        OPS['neg']+=1;charge(2)
        return I(-self.h,-self.l)
    def __sub__(self,b): return self+-b
    def __mul__(self,b):
        OPS['multiply']+=1
        if self.l>=0 and b.l>=0:
            charge(6);return I(self.l*b.l//Q,ceil(self.h*b.h,Q))
        charge(8);xs=[self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h]
        return I(min(xs)//Q,ceil(max(xs),Q))
    def scale(self,n,d=1):
        assert d>0
        OPS['scale']+=1;charge(6)
        a,b=sorted((n*self.l,n*self.h));return I(a//d,ceil(b,d))
    def inv(self):
        OPS['reciprocal']+=1;charge(6)
        assert self.l>0 or self.h<0
        return I(Q*Q//self.h,ceil(Q*Q,self.l)) if self.l>0 else -(-self).inv()
    def __truediv__(self,b): return self*b.inv()
    def pow(self,k):
        assert k>=0
        r=ONE;a=self
        while k:
            charge(2)
            if k%2:r=r*a
            k//=2
            if k:a=a*a
        return r
    def sqroot(self):
        OPS['sqrt']+=1
        assert self.l>=0
        l=root(self.l*Q);h=root(self.h*Q)
        return I(l,h+(h*h<self.h*Q))
    def mag(self):
        charge(2);return I(0,max(abs(self.l),abs(self.h)))
    def pair(self):return [self.l,self.h]
    def width(self):
        charge(1);return self.h-self.l
ZERO=I(0,0);ONE=I(Q,Q)
def isum(xs):
    v=ZERO
    for x in xs:v=v+x
    return v

def exp_pos(x):
    assert x.l>=0
    # Range reduction followed by a positive Taylor majorant.
    s=0
    while x.h>Q//2:x=x.scale(1,2);s+=1
    t=ONE;y=ONE
    for k in range(1,33):t=(t*x).scale(1,k);y=y+t
    tail=((t*x).scale(1,33))/(ONE-x.scale(1,34))
    y=I(y.l,y.h+tail.h)
    for _ in range(s):y=y*y
    return y

def exp_neg(x):
    assert x.l>=0
    # exp(-x) <= 2^-128 once x>=128 (e>2). Avoid huge positive integers.
    if x.l>=128*Q:return I(0,1)
    s=0
    while x.h>Q//2:x=x.scale(1,2);s+=1
    y=exp_pos(x).inv()
    for _ in range(s):y=y*y
    return y

def pi():
    def atan_inv(n,m):
        a=isum(I.rat((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(m))
        e=I.rat(1,(2*m+1)*n**(2*m+1)).h
        return I(a.l-e,a.h+e)
    return atan_inv(5,60).scale(16)-atan_inv(239,25).scale(4)

def factorial(k):
    n=1
    for i in range(2,k+1):n*=i
    return n

def choose(n,k):
    if k>n:return 0
    r=1
    for j in range(1,k+1):charge(4);r=r*(n-j+1)//j
    return r
