"""Certified compact kernels and archimedean integrals at arbitrary dyadic placements."""
from core18 import *
from interval18 import *

@lru_cache(None)
def trig_coeff():
    return [[rational((-1)**j,math.factorial(2*j+p)) for j in range(19)] for p in (0,1)]
PI=exactiv(iv.pi)

def r0(shape,x):
    x=x.abs();v=Box(np.minimum(1,x.l),np.minimum(1,x.u))
    if shape=='Fejer':
        ans=rational(2,3)*((1-v)**3-4*(.5-v).pos()**3)
    elif shape=='Sonine':
        ans=rational(8,15)*(1-5*v**2+5*v**3-v**5)
    elif shape=='Hann':
        t=2*PI*(v-.5);tt=t*t;cs,sn=trig_coeff();c=cs[-1];s=sn[-1]
        for a,b in zip(cs[-2::-1],sn[-2::-1]):c=a+tt*c;s=b+tt*s
        # Omitted cosine/sine Taylor terms at |t|<=pi are < 4e-26.
        co=(-c).widen(1e-24);si=(-s*t).widen(1e-24)
        ans=(1-v)*(2+co)/8+3*si/(16*PI)
    else:
        assert shape=='B3'
        ans=sum(((-1)**j*math.comb(8,j)*(4-4*v-j).pos()**7 for j in range(4)),Box(0))/(4*math.factorial(7))
    return select(x.l>=1,0,ans)

@lru_cache(None)
def filtercoef(b):
    w=pt(Q(1,b));c=exactiv(iv.exp(w/2)+iv.exp(-w/2))
    return (Box(1),-2*c,2+c*c,-2*c,Box(1))
def g(shape,x,d,b):
    x=box(x);coeff=filtercoef(b)
    def corr(t):
        both=Box(np.zeros_like(t.l))
        for i,c in zip(range(-2,3),coeff):
            z=b*t-i;mask=z.abs().l<1
            if np.ndim(mask)==0:
                if mask:both=both+c*r0(shape,z)
            elif np.any(mask):
                l=both.l.copy();u=both.u.copy();v=both[mask]+c*r0(shape,z[mask]);l[mask]=v.l;u[mask]=v.u;both=Box(l,u)
        return both/b
    return corr(x) if d==0 else (corr(x-d)+corr(x+d))/2

@lru_cache(None)
def gauss8():
    def leg(x):return (6435*x**8-12012*x**6+6930*x**4-1260*x*x+35)/128
    nodes=[];weights=[]
    for y in np.polynomial.legendre.leggauss(8)[0]:
        l=Q(round(y*10**10)-2,10**10);u=l+Q(4,10**10)
        assert leg(l)*leg(u)<0
        for _ in range(50):
            m=(l+u)/2
            if leg(l)*leg(m)<0:u=m
            else:l=m
        x=hull(l,u);der=(51480*x**7-72072*x**5+27720*x**3-2520*x)/128
        nodes.append(exactiv(x));weights.append(exactiv(2/((1-x*x)*der*der)))
    return nodes,weights

@lru_cache(None)
def arch(shape,b,d,odd):
    assert d*8==int(8*d) or d*16==int(16*d)
    a=.75 if odd else .25;w=1/b;end=d+3*w;tiny=2.**-25
    g0=g(shape,Box(0),d,b);start=max(tiny,d-3*w)
    edges=[start]
    # Split smooth branches at their exact dyadic knots, including all spline knots.
    knots=sorted({z for off in (d,-d) for j in range(-12,13) if start<(z:=off+j*w/4)<end}|{end})
    for t in knots:
        while edges[-1]<t:
            l=edges[-1];edges.append(min(t,l+min(l/8,w/32)))
    l=np.array(edges[:-1]);u=np.array(edges[1:]);mid=(Box(l)+Box(u))/2;half=(Box(u)-Box(l))/2
    integral=Box(np.zeros_like(l))
    for j,v in zip(*gauss8()):
        x=mid+half*j
        f=2*expneg(-2*a*x)*(g0-g(shape,x,d,b))/(1-expneg(-2*x))
        integral=integral+v*f
    ans=(integral*half).total()
    # For any real point of a panel use a complex disk of radius min(l/2,w/8).
    # On the analytic branch |g|<=2e5*w (also for the B7 truncated polynomial).
    # |1-exp(-2z)|>=1-exp(-l)>=l/(1+l); h/r<=1/4.
    B=Box(1e6*w)*(1+Box(l))/Box(l)
    ratio=(Box(u)-Box(l))/Box(np.minimum(l/2,w/8))
    err=((Box(u)-Box(l))*B*ratio**16/(17*math.comb(16,8)**2)).total()
    # ||f'||^2 < 4096*b for all four generators (B3' is a difference of two B2s).
    if start==tiny:err=err+4096*b*2*tiny*tiny/4
    # Integrate beyond support by the exact geometric kernel expansion.
    # Skip the empty tail when g(0) vanishes geometrically.
    if d<3*w:
        v=exactiv(iv.exp(-2*I(a)*I(end)));r=exactiv(iv.exp(-2*I(end)));k=0;tail=Box(0)
        while v.u>1e-21:
            tail=tail+v/(a+k);v=v*r;k+=1
        ans=ans+g0*(tail+Box(0,(v/((a+k)*(1-r))).u))
    psi=exactiv(-iv.euler+(1 if odd else -1)*iv.pi/2-3*iv.ln(I(2))-iv.ln(iv.pi))
    return ans.widen(float(err.u))+g0*psi

