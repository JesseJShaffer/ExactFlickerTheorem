from functools import cache
from fractions import Fraction as F
from math import isqrt
from logs import primes_to,log_interval,SCALE
from groups16 import partition
DEN=1<<140
def floor(x):return x.numerator//x.denominator
def ticks(q):return F(floor(q*DEN),DEN)
@cache
def price(v):
    l,h=log_interval(v);lo=(l*DEN)//SCALE
    assert h*DEN<=(lo+2)*SCALE
    return F(lo,DEN)

def count(n,w,d):
    l=n*n;u=l+2*n
    def freq(t):return u//t-l//t
    return freq(d)-freq(2*d)-(freq(3*d)-freq(6*d) if w==6 else 0)

@cache
def metadata(n,w):
    ps=tuple(p for p in primes_to(n) if p!=2 and not(w==6 and p==3))
    Q=2*n;U=n*(n+2);tail=set(primes_to(Q))-set(ps);ds=tuple(j for j in range(1,Q+1) if j%2 and (w!=6 or j%3) and j not in tail)
    b=tuple(F(count(n,w,d)) for d in ds)
    k=F(0)
    for p in ps:
        h=p
        while h<=U:k+=count(n,w,h)*price(p);h*=p
    return ps,ds,b,b[0]*price(n*n)-k

@cache
def profiles(n,w):
    ps=metadata(n,w)[0];Q=n*2;U=n*(n+2);got=set()
    def visit(m,key,offset):
        if m>1:got.add(key)
        for j in range(offset,len(ps)):
            p=ps[j]
            if m*p>U:break
            power=p;vis=p
            while m*power<=U:
                if power<=Q:vis=power
                visit(m*power,key*vis,j+1)
                power*=p
    visit(1,1,0)
    return tuple(sorted(got))

@cache
def small_divs(d,Q):
    remaining=d;divs=[1];p=2
    while p*p<=remaining:
        if remaining%p==0:
            new=[];a=1
            while remaining%p==0:
                a*=p;remaining//=p;new.extend(i*a for i in divs if i*a<=Q)
            divs+=new
        p=3 if p==2 else p+2
    if remaining>1:divs+=[i*remaining for i in divs if i*remaining<=Q]
    return tuple(divs)

class Model:
    def __init__(self,n,w,family,fixed=None,positive=False):
        self.n=n;self.w=w;self.family=family;self.fixed=F(fixed) if fixed is not None else None
        self.positive=positive
        self.ps,self.D,b,self.B=metadata(n,w);self._prime_set=set(self.ps);self.b=list(b)
        self.names=list(partition(n,w,family));parts=partition(n,w,family)
        self.band={d:i for i,g in enumerate(parts.values())for d in g}
        self.cost={d:price(n*n)-price(d) for d in self.band};self.f=self.cost
        self.h=[sum((F(2*n,d) for d in g),F()) for g in parts.values()]
        self.cap_count=len(self.h);self.free=[fixed is None or name.startswith('P_pven') for name in self.names]
        self.row_id={d:i for i,d in enumerate(self.D)};self.nb=len(b);self.lrow=self.nb;self.nr=self.nb+1+self.cap_count
        self.true_error=F(20*n**3,DEN);self.track='T2'
        self.R=F(1)+F(1,n) if w==2 else F(2,3)+F(1,n)
    @property
    def prof(self):return profiles(self.n,self.w)
    def valid_smooth(self,d):
        if not 2<=d<=self.n*(self.n+2):return False
        for p in self.ps:
            if p*p>d:break
            q=1
            while d%p==0:q*=p;d//=p
            if q>2*self.n:return False
        return d==1 or d in self._prime_set
    def rhs(self,perturb=0):
        return self.b+[self.B+perturb]+[F() if free else self.fixed*h-abs(perturb)/2 for free,h in zip(self.free,self.h)]
    def col(self,key):
        tag,d=key
        if tag=='r':return {d:F(1)}
        if tag=='C':return {self.nb+1+i:-self.h[i] for i,f in enumerate(self.free) if f}
        if tag=='t':return {0:F(1),self.lrow:price(self.n*self.n)}
        a={self.row_id[v]:F(1) for v in small_divs(d,2*self.n) if v in self.row_id}
        if tag=='x':a[self.lrow]=self.cost[d];a[self.nb+1+self.band[d]]=self.cost[d]
        return a

def smooth_max(m,y):
    if not any(v for i,v in y.items() if i):return y.get(0,0)
    buf=[y.get(0,0)]*(m.n*(m.n+2)+1)
    for i,d in enumerate(m.D[1:],1):
        z=y.get(i,0)
        if z:
            for j in range(d,len(buf),d):buf[j]+=z
    return max(buf[v] for v in m.prof)

class Full(Model):
    """Positive-target receiver. The first unit of target is removed from the variables."""
    def __init__(self,n,w,endpoint):
        super().__init__(n,w,'PW')
        self.endpoint=endpoint.replace('wide','')
        self.h=[h*(2 if 'wide' in endpoint or int(label) in self.ps else F(21,20)) for h,label in zip(self.h,self.names)]
    def rhs(self,perturb=0):
        gap=self.true_error*16
        b=list(self.b);b[0]-=1
        budget=self.B-price(self.n*self.n)+(self.R+gap if self.endpoint=='hi' else -gap)
        return b+[budget]+[F()]*len(self.h)
