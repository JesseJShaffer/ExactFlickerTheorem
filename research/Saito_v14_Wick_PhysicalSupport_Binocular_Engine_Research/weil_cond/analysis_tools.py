"""Directed analytic integration for the two signature gamma factors and the band."""
from functools import cache
from fractions import Fraction as F
from math import comb, factorial
from mpmath.ctx_iv import MPIntervalContext

iv=MPIntervalContext();iv.dps=65
Q=1<<56
S=1<<76
Z=iv.mpf(0)

def rat(x):return iv.mpf(x.numerator)/x.denominator

def ticks(x,scale=S):
    out=[]
    for signum,man,e,kind in x._mpi_:
        assert kind>=0, 'Unbounded analytic interval'
        a=(-man if signum else man)*scale
        if e>=0:out.append(a<<e)
        elif not out:out.append(a//(1<<(-e)))
        else:out.append(-(-a//(1<<(-e))))
    return out

def radius(e):return iv.mpf([-e.b,e.b])

def as_iv(pair,scale=S):return iv.mpf([iv.mpf(pair[0])/scale,iv.mpf(pair[1])/scale])

def fixed(x):
    a,b=ticks(x,Q)
    assert a+1==b or a==b
    return a

@cache
def nodes(deg,parts):
    weights=[]
    for i in range(deg+1):
        poly=[1];den=1
        for j in range(deg+1):
            if i==j:continue
            poly=[-j*poly[0]]+[poly[k-1]-j*poly[k] for k in range(1,len(poly))]+[poly[-1]]
            den*=i-j
        weights.append(sum(F(a*deg**k,(1+k)*den) for k,a in enumerate(poly)))
    assert sum(weights)==1
    grid=[F()]*(parts*deg+1)
    for p in range(parts):
        for i,w in enumerate(weights):grid[p*deg+i]+=w/parts
    return [(rat(F(j,deg*parts)),rat(w)) for j,w in enumerate(grid)],1+sum(map(abs,weights))

@cache
def polyints(s):
    if not -4<=s<4:return (0,)*8
    return tuple(comb(7,i)*sum((-1)**j*comb(8,j)*(s+4-j)**(7-i) for j in range(s+5)) for i in range(8))

def local_rows(h):
    tables={}
    for s in range(-4,4):
        c=polyints(s)
        def cd(i,d):
            return c[i+d]*factorial(i+d)//factorial(i) if i+d<8 else 0
        tables[s]=tuple((cd(i,4)/h**3-cd(i,2)/(2*h)+c[i]*h/16)/5040 for i in range(8))
    return tables

ZERO=(Z,)*8
def row(rows,s):return rows.get(s,ZERO)

def gamma_moments(h,extended=False):
    grid,amp=nodes(18,20)
    err=rat(amp*F(1,10)**19/(1-F(1,10)))
    out={}
    for s in (range(108) if extended else (*range(18),*range(72,108))):
        vals=[[Z]*8 for _ in range(2)]
        for v,w in grid:
            if s==0 and v.a==0 and v.b==0:continue
            t=h*(s+v); ex=iv.exp(-t/2)
            u=2*h*w*ex/(1-ex**4)
            us=(u,u*ex**2)
            for k,x in enumerate(us):
                p=x
                for j in range(8):
                    if s or j>=2:vals[k][j]+=p
                    p*=v
        for cs in vals:
            for j in range(8):
                if not s and j<2:continue
                # For s>=1 use |1-e^-2z| >= 1-e^-2Re(z), 1/(1-e^-u)<=1+1/u.
                # At s=0 use e^z/(sinh z/z), with |z|<1/4 and ||sinh z/z|-1|<1/8.
                bound=(2+F(1)/(F(s)-F(1,4)))*F(5,4)**j if s else 4*F(5,4)**(j-1)
                cs[j]+=radius(err*rat(bound))
        out[s]=vals
    return out

def arch_price(lag,k,h,rows,moments):
    origin=row(rows,lag)[0]
    total=Z
    for s in range(max(0,lag-4),lag+4):
        first=row(rows,s-lag);second=row(rows,s+lag)
        terms=[-(a+b)/2 for a,b in zip(first,second)];terms[0]+=origin
        if s==0:
            for j in (0,1):
                assert terms[j].a<=0<=terms[j].b
                terms[j]=Z
        total+=sum((x*y for x,y in zip(terms,moments[s][k])),Z)
    if lag<4:
        q=iv.exp(-(lag+4)*h/2)
        primitive=iv.log((1+q)/(1-q))+(1 if k==0 else -1)*2*iv.atan2(q,1)
        total+=origin*primitive
    return total

def continuous_common():
    grid,amp=nodes(12,512)
    ans=[[[Z]*3 for _ in range(15)] for test in range(2)]
    for t0,w in grid:
        t=t0*iv.pi
        a=iv.mpf(1) if t0.a==0 and t0.b==0 else iv.sin(t/2)/(t/2)
        cos_t=iv.cos(t);old,cur=cos_t,iv.mpf(1)
        base=a**8*w
        multi=2+2*iv.cos(90*t)
        for i in range(15):
            for c,scale in zip(ans,(base,base*multi)):
                val=cur*scale
                for j in range(3):
                    c[i][j]+=val;val*=t*t
            old,cur=cur,2*cos_t*cur-old
    # On the disk |z-x|<=1/20: |sinc(z/2)|<=exp(1/40), |2+2cos90z|<=2+2exp(4.5).
    # Every transform component through z^4 has modulus below 80,000.
    err=rat(80000*amp*F(1,16)**13/(1-F(1,16)))
    return [[[v+radius(err) for v in col] for col in run] for run in ans]

def continuous_rows(common,h):
    return [(x[2]/h**3 + x[1]/(2*h)+x[0]*h/16) for x in common]
