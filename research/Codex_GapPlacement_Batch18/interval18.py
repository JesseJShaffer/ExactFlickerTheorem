"""IEEE binary64 interval arrays. Elementary functions use MPFR constants or bounded series."""
from core18 import *
from balls16 import *
def down(x):return np.nextafter(x,-np.inf)
def up(x):return np.nextafter(x,np.inf)
class Box:
    __array_priority__=1000
    def __init__(self,l,u=None):
        self.l=np.asarray(l,np.float64);self.u=self.l if u is None else np.asarray(u,np.float64)
    def __add__(self,o):
        o=box(o);return Box(down(self.l+o.l),up(self.u+o.u))
    __radd__=__add__
    def __neg__(self):return Box(-self.u,-self.l)
    def __sub__(self,o):return self+-box(o)
    def __rsub__(self,o):return box(o)+-self
    def __mul__(self,o):
        o=box(o);v=[self.l*o.l,self.l*o.u,self.u*o.l,self.u*o.u]
        return Box(down(np.minimum.reduce(v)),up(np.maximum.reduce(v)))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=box(o);assert np.all((o.l>0)|(o.u<0))
        return self*Box(down(1/o.u),up(1/o.l))
    def __rtruediv__(self,o):return box(o)/self
    def __pow__(self,n):
        if n==0:return Box(1)
        if n==1:return self
        v=self**(n//2);v=v*v
        return v*self if n%2 else v
    def __getitem__(self,i):return Box(self.l[i],self.u[i])
    def abs(self):return Box(np.maximum(0,np.maximum(self.l,-self.u)),np.maximum(-self.l,self.u))
    def pos(self):return Box(np.maximum(0,self.l),np.maximum(0,self.u))
    def widen(self,e):return Box(down(self.l-e),up(self.u+e))
    def total(self):
        # Balanced interval tree avoids assumptions about the reduction order.
        l=self.l.ravel();u=self.u.ravel()
        while len(l)>1:
            if len(l)%2:l=np.r_[l,0.];u=np.r_[u,0.]
            l=down(l[::2]+l[1::2]);u=up(u[::2]+u[1::2])
        return Box(l[0],u[0]) if len(l) else Box(0)
    def ints(self,unit=10**12):
        return [math.floor(Q(float(self.l))*unit),math.ceil(Q(float(self.u))*unit)]
def box(x):return x if isinstance(x,Box) else Box(x)
def exactiv(x):
    a,b=ends(x);return Box(down(float(a)),up(float(b)))
def rational(a,b=1):return exactiv(pt(Q(a,b)))
def select(cond,x,y):
    x=box(x);y=box(y);return Box(np.where(cond,x.l,y.l),np.where(cond,x.u,y.u))
def sqrtbox(x):
    x=box(x);return Box(down(np.sqrt(x.l)),up(np.sqrt(x.u)))
def logints(n):
    n=np.asarray(n,dtype=np.float64);m,e=np.frexp(n)
    z=(Box(2*m)-1)/(Box(2*m)+1);z2=z*z;v=rational(1,39)
    for k in range(37,0,-2):v=rational(1,k)+z2*v
    # 0<=z<=1/3, tail beyond degree 39 < 2*(1/3)^41/(41*(1-1/9)).
    return 2*z*v+box(e-1)*exactiv(iv.ln(I(2)))+Box(0,2e-21)
def expneg(x):
    # x can be signed; halve into |u|<=1/2, then square back.
    x=box(x);m=max(abs(float(np.min(x.l))),abs(float(np.max(x.u))))
    shift=max(0,math.ceil(math.log2(max(1,m*4)))+1);v=x/(2**shift)
    assert np.all(v.abs().u<=.5)
    s=Box(1);term=Box(1)
    for j in range(1,19):term=term*v/j;s=s+term
    s=s.widen(1e-22)
    for j in range(shift):s=s*s
    return s

