"""Native integer source clock, positional masks and QR/RSC witnesses."""
from collections import Counter, defaultdict
from bisect import bisect_left, bisect_right
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent

def save(name,obj):
    (ROOT/'results').mkdir(exist_ok=True)
    (ROOT/'results'/f'{name}.json').write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
def rat(n,d=1):
    f=Fraction(n,d);return {'num':f.numerator,'den':f.denominator}
def ceildiv(a,b):return -((-a)//b)
def root(n,k=2):
    assert n>=0 and k>=1
    if k==2:
        if n<2:return n
        x=1<<ceildiv(n.bit_length(),2)
        while True:
            y=(x+n//x)//2
            if y>=x:return x
            x=y
    lo,hi=0,1<<ceildiv(max(1,n.bit_length()),k)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**k<=n:lo=m
        else:hi=m-1
    return lo
@lru_cache(None)
def prime_bank(U):
    # Native forward source clock: new source is born only on a clear odd
    # coordinate; its first scheduled proper event is its square.
    if U<2:return ()
    out=[2]; events={}
    for x in range(3,U+1,2):
        ps=events.pop(x,None)
        if ps is None:
            out.append(x)
            if x*x<=U:events.setdefault(x*x,[]).append(2*x)
        else:
            for h in ps:
                if x+h<=U:events.setdefault(x+h,[]).append(h)
    return tuple(out)
def nextp(x,bank):return bank[bisect_right(bank,x)]
def pcount(bank,l,h):return max(0,bisect_right(bank,h)-bisect_left(bank,l))
def grid(A,x):
    assert A>0
    t,r=divmod(x,A);assert A*t+r==x and 0<=r<A
    return (t,r)
def decode(A,c):return A*c[0]+c[1]
def witness(A,x,d):
    t,r=grid(A,x);u,v=divmod(x,d);assert A*t+r==d*u+v
    return (t,r,u,v)
def qrmul(A,a,b):
    t,r=a;u,v=b;c,s=divmod(r*v,A);res=(A*t*u+t*v+u*r+c,s)
    assert decode(A,res)==decode(A,a)*decode(A,b)
    return res
def reflect(A,E,x):
    T,R=grid(A,E);t,r=grid(A,x);b=int(r>R);res=(T-t-b,R-r+A*b)
    assert decode(A,res)==E-x;return res
def shear(x,p,d):
    Q,R=divmod(x,d);t,s=divmod(Q,p);r=R+d*s
    assert (p*d)*t+r==x and 0<=r<p*d;return (t,r)
def chi(x):return (0,1,0,-1)[x%4]
def bandpass(z,on,off):return min(1,max(0,z+1-on))*min(1,max(0,off+1-z))
def proper(p,x):return p*p<=x and x%p==0
def depth(p,x):
    assert x>0 and p>=2
    e=0
    while x%p==0:x//=p;e+=1
    return e
def pulse(p,k,x):return int(x%(p**k)==0)
def band(p,k,x):return p*pulse(p,k+1,x)-pulse(p,k,x)
def rsc(fs):
    R=S=C=1;k=j=l=s=B=om=0
    for p,e in fs:
        a=int(e==1);c=int(e>=3 and e%2==1);b=e//2-c
        assert a+2*b+3*c==e
        R*=p**a;S*=p**b;C*=p**c;k+=a;j+=int(b>0);l+=c;s+=int(b>0)*c;B+=b;om+=e
    return (R,S,C,k,j-s,l,s,B,om,k+B+2*l,k+l+min(1,B+l),R*C,S*C)
def species(fs):
    R,S,C,k,j,l,s,B,om,_,_,_,_=rsc(fs)
    if not fs:return 'UNIT'
    if j==l==0:return 'P_A' if k==1 else f'P_{k}'
    if k==l==0:return ('SQ_A' if B==1 else 'SQ_B') if j==1 else 'SQ_SQ'
    if k==j==0:return ('C_A' if s==0 else ('SQ_A_C_A' if B==1 else 'SQ_B_C_A')) if l==1 else 'C_C'
    if l==0:return 'P_SQ'
    if j==0:return 'P_C'
    if k==0:return 'SQ_C'
    return 'P_SQ_C'
def factor(x,bank):
    assert x>=1
    u=x;fs=[]
    for p in bank:
        if p*p>u:break
        if u%p==0:
            e=0
            while u%p==0:u//=p;e+=1
            fs.append((p,e))
    if u>1:fs.append((u,1))
    return tuple(fs)
def record(A,x,fs):
    info=rsc(fs);R,S,C=info[:3];assert R*S*S*C*C*C==info[-2]*info[-1]**2==x
    c=grid(A,1)
    for p,e in fs:
        c=qrmul(A,c,grid(A,p**e));w=witness(A,x,p**e);assert w[3]==0
        assert pulse(p,e,x)==1 and pulse(p,e+1,x)==0
    assert c==grid(A,x)
    return (x,c,fs,info,species(fs),chi(x))
def ap_bits(n,first,step):
    """Exact geometric-series progression; no iteration over individual hits."""
    assert step>0 and first>=0
    if first>=n:return 0
    count=1+(n-1-first)//step
    if count==1:return 1<<first
    return (((1<<(step*count))-1)//((1<<step)-1))<<first
class Mask:
    """Unit WaveSet coefficients on physical clipped interval. Bit i is
    grid(A,lo+i). Retain A and origin through operations."""
    def __init__(self,A,lo,hi,bits):
        assert A>0 and hi>=lo and bits>=0 and bits.bit_length()<=hi-lo+1
        self.A=A;self.lo=lo;self.hi=hi;self.bits=bits
    @classmethod
    def full(cls,A,lo,hi):return cls(A,lo,hi,(1<<(hi-lo+1))-1)
    @classmethod
    def of(cls,A,lo,hi,values):
        z=0
        for x in values:
            assert lo<=x<=hi and decode(A,grid(A,x))==x;z|=1<<(x-lo)
        return cls(A,lo,hi,z)
    def new(self,z):return Mask(self.A,self.lo,self.hi,z)
    def compat(self,o):assert (self.A,self.lo,self.hi)==(o.A,o.lo,o.hi)
    def had(self,o):self.compat(o);return self.new(self.bits&o.bits)
    def union(self,o):self.compat(o);return self.new(self.bits|o.bits)
    def diff(self,o):self.compat(o);return self.new(self.bits&~o.bits)
    def clip(self,lo,hi):
        l=max(lo,self.lo);h=min(hi,self.hi)
        return self.new(0 if l>h else self.bits&(((1<<(h-l+1))-1)<<(l-self.lo)))
    def phase(self,p,r,lo=None,hi=None):
        x=self.new(ap_bits(self.hi-self.lo+1,(r-witness(self.A,self.lo,p)[3])%p,p))
        return self.had(x).clip(self.lo if lo is None else lo,self.hi if hi is None else hi)
    def hit(self,p,E=None):return self.phase(p,0,p*p,self.hi) if E is None else self.phase(p,E,self.lo,E-p*p)
    def count(self):return self.bits.bit_count()
    def contains(self,x):return self.lo<=x<=self.hi and (self.bits>>(x-self.lo))&1
    def values(self):
        b=self.bits
        while b:
            l=b&-b;i=l.bit_length()-1;yield self.lo+i;b-=l
    def positions(self):return {grid(self.A,x) for x in self.values()}
def head_mask(A,a,U,head,E=None):
    m=Mask.full(A,a,U);r=m
    for p in head:
        r=r.diff(m.hit(p))
        if E is not None:r=r.diff(m.hit(p,E))
    return r
def geom(N):
    a=max(N*N+1,N*(N+1)-2*root(N));U=min((N+1)**2-1,N*(N+1)+2*root(N));return a,U,U-a+1
def exact_on_mask(R,bank,E=None):
    sources=defaultdict(list)
    for p in bank:
        if p*p>(R.hi if E is None else E-R.lo):break
        for x in R.hit(p,E).values():sources[x].append(p)
    rows={}
    for x in R.values():
        n=x if E is None else E-x;u=n;fs=[]
        for p in sources[x]:
            e=0
            while u%p==0:u//=p;e+=1
            fs.append((p,e))
        if u>1:fs.append((u,1))
        rows[x]=record(R.A,n,tuple(fs))
    return rows,sources
