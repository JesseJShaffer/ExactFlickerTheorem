"""Integer progression prices, supported signed subtrees and centered objectives."""
from fractions import Fraction as F
from functools import cache
from math import isqrt,prod
from hashlib import sha256
import zlib,base64

@cache
def primes(n):
    s=bytearray([1])*(n+1);s[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=bytes((n-p*p)//p+1)
    return tuple(i for i,v in enumerate(s) if v)

def children(d,j,sign,ps,Q,upper):
    optional=(sign<0) != upper
    for i in range(j):
        v=d*ps[i]
        if v>Q or (optional and i and v*ps[i-1]>Q):break
        yield v,i

class Domain:
    def __init__(self,Q,cap,upper=False):
        self.Q=Q;self.cap=cap;self.upper=upper
        self.ps=primes(cap)
        self.sign={1:1};self.div={1:[1]};self.small={1:0}
        self.sons={};self.groups={}
        def visit(d,j,sign,ds,g):
            self.sign[d]=sign;self.div[d]=ds;self.small[d]=self.ps[j];g.append(d)
            ch=[]
            for v,i in children(d,j,sign,self.ps,Q,upper):
                p=self.ps[i];ch.append(v);visit(v,i,-sign,ds+[p*u for u in ds],g)
            self.sons[d]=ch
        roots=[]
        for j,p in enumerate(self.ps):
            g=[];self.groups[p]=g
            if upper and (j and p*self.ps[j-1]>Q):continue
            roots.append(p);visit(p,j,-1,[1,p],g)
        self.sons[1]=roots
        self.P=prod(self.ps);self.scale={d:self.P//d for d in self.sign}
        self.sub={d for ds in self.div.values() for d in ds}
        self.parents={ch:d for d,children_ in self.sons.items() for ch in children_}
        self.sgn={d:1 for d in self.sub}
        for p in self.ps:
            for j in range(p,Q+1,p):
                if j in self.sgn:self.sgn[j]=-self.sgn[j]

def wings(R,name):
    def shape(k,r,h):
        if k<1 or k>r:return 0
        t=r+1-k
        return t*t*(3*r-2*t) if h==3 else t**3*(10*r*r-15*r*t+6*t*t)
    if name=='quintic':return R**5,[shape(k,R,5) for k in range(1,R+1)]
    if name=='richardson':return 24*R**3,[32*shape(k,R,3)-shape(k,2*R,3) for k in range(1,2*R+1)]
    return 1,[]

class Window:
    def __init__(self,N,M,R,name):
        self.n=N;self.m=M;self.l=N*N;self.e=(N+M)**2
        self.card=self.e-self.l-M
        self.name=name;self.peak,self.skirt=wings(R,name)
        if name=='W1':
            assert M==1
            self.peak=N*N
        self.pos=[max(0,w) for w in self.skirt]
        self.neg=[max(0,-w) for w in self.skirt]
    def parts(self,d):
        n,m=self.n,self.m
        if self.name=='W1':
            start=n*n+1;stop=self.e-1
            cnt=stop//d-(start-1)//d;first=(-start)%d+1;l=2*n
            s1=cnt*first+d*cnt*(cnt-1)//2
            s2=cnt*first*first+first*d*cnt*(cnt-1)+d*d*cnt*(cnt-1)*(2*cnt-1)//6
            return l*s1-s2,0,0
        # d is squarefree: d divides k^2 exactly when d divides k.
        ch=(self.e-1)//d-self.l//d-((n+m-1)//d-n//d)
        if not self.skirt:return ch*self.peak,0,0
        i=self.l%d;j=(-self.e)%d
        pos=sum(self.pos[i::d])+sum(self.pos[j::d])
        neg=sum(self.neg[i::d])+sum(self.neg[j::d])
        return ch*self.peak+pos-neg,pos,neg

class Data:
    def __init__(self,dom,hit):
        self.d=dom;self.hit=hit;self.W=hit[1]
        # Triangular Mobius inversion of d*h_d on squarefree divisors.
        V={d:d*hit[d] for d in dom.sub}
        if len(dom.sub)>0:
            for p in dom.ps:
                for v in range(p,dom.Q+1,p):
                    if v in V:V[v]-=V[v//p]
        self.V=V;self.cost={t:abs(v) for t,v in V.items()};self.cost[1]=0

def linear_tree(D,objective):
    d=D.d;upper=d.upper;take={1}
    def rec(v):
        val=objective[v]
        for u in d.sons[v]:
            sub=rec(u)
            if (d.sign[v]<0)==upper or ((sub<0) if upper else (sub>0)):
                take.add(u);val+=sub
        return val
    # During recursion nodes may be selected before their parent. Walk out from 1.
    rec(1);actual=set()
    def walk(v):
        actual.add(v)
        for u in d.sons[v]:
            if u in take:walk(u)
    walk(1);return actual

class Center:
    def __init__(self,data):
        self.d=data;self.main=self.err=0;self.b={}
    def flip(self,v,delta):
        d=self.d.d;inc=delta*d.sign[v]*d.scale[v]
        self.main+=inc*self.d.W
        for t in d.div[v]:
            x=self.b.get(t,0);z=x+inc
            self.err+=(abs(z)-abs(x))*self.d.cost[t];self.b[t]=z
    def score(self):
        return self.main+self.err if self.d.d.upper else self.main-self.err

def greedy(D,rev=False):
    d=D.d;price=Center(D)
    def rec(v):
        order=d.sons[v];ss=[v];price.flip(v,1)
        for u in (reversed(order) if rev and v!=1 else order):
            before=price.score();trial=rec(u)
            if (d.sign[v]<0)==d.upper or (price.score()<before if d.upper else price.score()>before):ss.extend(trial)
            else:
                for t in trial:price.flip(t,-1)
        return ss
    return set(rec(1))

def raw_choice(D):
    d=D.d
    weights={v:d.scale[v]*(d.sign[v]*D.W+(1 if d.upper else -1)*abs(v*D.hit[v]-D.W)) for v in d.sign}
    return linear_tree(D,weights)

def scan(D,tree,neg=None):
    price=Center(D);d=D.d
    price.flip(1,1);sub=neg[1] if neg else 0
    nets=[];extras=[]
    for p in d.ps:
        for v in d.groups[p]:
            if v in tree:
                price.flip(v,1)
                if neg:sub+=d.sign[v]*neg[v]
        nets.append(price.score());extras.append(sub)
    return nets,extras

def treebits(co):
    buf=bytearray((max(co)+8)//8)
    for d in co:buf[d//8]|=1<<(d%8)
    return base64.b85encode(zlib.compress(bytes(buf),9)).decode()

def untree(code):
    b=zlib.decompress(base64.b85decode(code))
    return {8*i+j for i,k in enumerate(b) for j in range(8) if k>>j&1}

def closure(d,t):
    assert 1 in t and max(t)<=d.Q and t<=d.sign.keys()
    for v in t:
        if v!=1:assert d.parents[v] in t
        if (d.sign[v]<0)==d.upper:assert all(u in t for u in d.sons[v])
    return True
