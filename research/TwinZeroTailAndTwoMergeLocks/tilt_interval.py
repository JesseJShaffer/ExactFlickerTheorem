"""Exact polynomial certificates for ideal geometric gains on a fixed lift."""
from collections import Counter
from math import comb
from fractions import Fraction as Q


def lin(*terms):
    c = Counter()
    for scale,f in terms:
        for k,v in f.items():
            c[k] += scale*v
    return c


def mul(f,g):
    c = Counter()
    for i,a in f.items():
        for j,b in g.items():
            c[i+j] += a*b
    return c


def powers(h):
    """Sum of u^x, u^y, u^(x+y) on the same physical pair carrier."""
    x,y,xy = Counter(),Counter(),Counter()
    for (a,b),n in h.items():
        x[a] += n
        y[b] += n
        xy[a+b] += n
    return x,y,xy


def forms(p,X,cols,two):
    nx = sum(X.values())
    ny = nx*(p-2)
    a,ar,xy = powers(X)
    assert a==ar
    aa = mul(a,a)
    def old(h):
        x,y,m = powers(h)
        return lin((nx*nx,m),(-nx,mul(a,x+y)),(sum(h.values()),aa))
    cov = lin((nx,xy),(-1,aa))
    d = lin((ny*(p-2)*(p-2),cov),(-p*p,old(cols[0]+cols[1])))
    x,y,m = powers(two)
    base = {0:1}
    shift = lin((2,a),(sum(two.values())-2*nx,base),(1,m),(-1,x),(-1,y))
    s = lin((nx*nx,mul(shift,shift)),(-ny,old(cols[2]+cols[3])))
    b,br,child_joint = powers(sum(cols,Counter()))
    assert b==br
    negative = lin((1,mul(b,b)),(-ny,child_joint))
    b[0] -= ny
    ey = mul(b,b)
    # Two margins divided by child energy. Each pair is numerator, denominator.
    return dict(noTail=(lin((ny,d)),lin((p*p*nx*nx,ey))),
                sink=(s,lin((nx*nx,ey))), negative_cov=(negative,ey))


def translated(f,n):
    """u = 1+t. Remove the common zero of order two."""
    a = [sum(comb(j,i)*v for j,v in f.items() if i<=j) for i in range(n+1)]
    assert a[:2]==[0,0]
    return a[2:]


def positive_basis(a,end):
    """Homogenize on [0,end] using t=end*s/(1+s) and clear denominators."""
    n = len(a)-1
    b,c = end.numerator,end.denominator
    out = [0]*(n+1)
    # b^k c^(n-k) by exact multiplicative stepping.
    scale = 1
    for _ in range(n):
        scale *= c
    for k,x in enumerate(a):
        for i in range(k,n+1):
            out[i] += x*scale*comb(n-k,i-k)
        if k<n:
            scale = scale//c*b
    return out


def certificate(p,X,cols,two,period):
    ny = sum(X.values())*(p-2)
    bound = Q(13*ny,20*period)
    end = bound/(1-bound)
    obj = dict(max_t=end,margins={})
    for key,(f,g) in forms(p,X,cols,two).items():
        n = max(max(f),max(g))
        a,b = (positive_basis(translated(v,n),end) for v in (f,g))
        assert min(b)>0
        floor = min(Q(x,y) for x,y in zip(a,b))
        obj["margins"][key] = dict(degree=n-2,lower_over_EY=floor,
            numerators=a,denominators=b)
    # Bound rounding in the separate discrete floor grid, across every tilt.
    width = max(max(x+y for x,y in X),max(x for h in cols for x,y in h))
    cap = Q(0)
    for _ in range(width):
        cap = (1+end)*cap+1
    eps = Q(width,int("1"+"0"*20))
    err = 20*eps*cap*cap
    obj.update(width=width,gain_scale=cap,relative_error=eps,error=err)
    assert sum(two.values())<=ny and bound<1 and eps<1
    obj["checked_points"] = 2*width+1
    for s in range(1,2*width+2):
        check_point(s,X,cols,p,two,obj)
    floors = {k:v["lower_over_EY"]-err for k,v in obj["margins"].items()}
    if p>=19:
        assert floors["noTail"]>Q(1,625) and floors["sink"]>Q(1,800)
    assert floors["negative_cov"]>Q(1,100)
    obj["floored_bounds"] = {k:q for k,q in floors.items() if q>0}
    return obj


def check_point(s,X,cols,p,two,cert):
    """Second evaluation using centered gaps. Clear the common scale per gap.
    After homogenization the two sides have degree at most 2*width.
    """
    end = cert["max_t"]
    d = cert["width"]
    dt = end.numerator*s
    den = end.denominator*(1+s)
    xx, yy = [1], [1]
    for _ in range(d):
        xx.append(xx[-1]*(den+dt))
        yy.append(yy[-1]*den)
    g = [a*b-yy[-1] for a,b in zip(xx,reversed(yy))]
    nx = sum(X.values())
    ny = nx*(p-2)
    A = sum(n*g[x] for (x,y),n in X.items())
    B = sum(n*g[x] for h in cols for (x,y),n in h.items())
    c = [nx*v-A for v in g]
    old = [sum(n*c[x]*c[y] for (x,y),n in h.items()) for h in cols]
    cv = nx*sum(n*g[x]*g[y] for (x,y),n in X.items())-A*A
    delta = 2*A + sum(n*(g[x+y]-g[x]-g[y]) for (x,y),n in two.items())
    targets = dict(noTail=(ny*(ny*(p-2)*(p-2)*cv-p*p*(old[0]+old[1])),p*p*nx*nx*B*B),
                   sink=(nx*nx*delta*delta-ny*(old[2]+old[3]),nx*nx*B*B),
                   negative_cov=(B*B-ny*sum(n*g[x]*g[y] for h in cols for (x,y),n in h.items()),B*B))
    for key,(a,b) in targets.items():
        pair = cert["margins"][key]
        pad = 2*d-2-pair["degree"]
        assert 0<=pad<=2*d
        for side,target in zip(("numerators","denominators"),(a,b)):
            value = 0
            for v in reversed(pair[side]):
                value = value*s+v
            assert value*dt*dt*yy[min(pad,d)]*yy[max(0,pad-d)]==target
