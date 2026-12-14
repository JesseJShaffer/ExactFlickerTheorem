"""Integer Jacobi data and outward dyadic enclosures in units of 2^-256."""
from functools import lru_cache
from itertools import accumulate
from math import comb, isqrt, prod
from operator import mul

BITS = 256
U = 1 << BITS


def recurrence(diag, edges):
    """Monic determinant from the last-row continuant, in ascending powers."""
    prev, curr = [], [1]
    for i, a in enumerate(diag):
        nxt = [0]+curr
        for j,c in enumerate(curr):
            nxt[j] -= a*c
        for j,c in enumerate(prev):
            nxt[j] -= edges[i-1]*c
        prev, curr = curr, nxt
    return curr


def he_coeffs(d):
    """Probabilists' Hermite coefficients from the factorial anchors."""
    anchor = list(accumulate(range(1,d+1),mul,initial=1))
    c = [0]*(d+1)
    for j in range(1+d//2):
        i = d-2*j
        den = (anchor[i]*anchor[j]) << j
        assert anchor[d] % den == 0
        c[i] = (1 if j % 2 == 0 else -1)*(anchor[d]//den)
    return c


def lag_coeffs(d,n,b):
    """genLaguerreCoeff at alpha=n-1/2, scaled to (2t)^d factRead(y/(2t))."""
    c = [0]*(d+1)
    a2 = 2*n+1
    for j in range(d+1):
        weight = comb(d,j)*prod(a2+2*i for i in range(j,d))
        z = 1
        # (-1)^j (2a+2b-y)^j = (y-2a-2b)^j
        for i in range(j,-1,-1):
            c[i] += weight*comb(j,i)*z
            z *= -(a2+2*b)
    return c


def variations(diag, edges, x):
    """Number of roots above x/U by the signs of the leading principal minors."""
    prev, curr = 0, 1
    s, changes = True, 0
    for i,a in enumerate(diag):
        nxt = (x-a)*curr - (prev*edges[i] << (2*BITS))
        if nxt:
            changes += (nxt>0) != s
            s = nxt>0
        prev,curr = curr,nxt
    return changes


def root_boxes(diag, edges):
    d = len(diag)
    radius = max(map(abs,diag))+2*isqrt(max(edges,default=0))+4
    a = [v*U for v in diag]
    e = [0]+edges
    out = []
    for count in range(d,0,-1):
        lo,hi = -radius*U,radius*U
        while hi-lo>1:
            x = (lo+hi)//2
            if variations(a,e,x) >= count:
                lo = x
            else:
                hi = x
        # Include exact grid roots strictly inside their brackets.
        assert not out or out[-1][1] < lo
        out.append((lo,hi+1))
    return out


@lru_cache(None)
def hermite(d):
    diag,edges = [0]*d, list(range(1,d))
    c = recurrence(diag,edges)
    assert c == he_coeffs(d)
    return dict(coefficients=c,roots=root_boxes(diag,edges),error="0/1")


def laguerre(d,n,b):
    # y = 2t x makes every edge square and diagonal an integer.
    diag = [2*b-4*j for j in range(d)]
    edges = [2*(k+1)*(2*n+1+2*k) for k in range(d-1)]
    c = recurrence(diag,edges)
    assert c == lag_coeffs(d,n,b)
    return dict(coefficients=c,roots=root_boxes(diag,edges),error="0/1")


def exact(m):
    return m*U,m*U


def root_half(k):
    x = k*(U*U//2)
    v = isqrt(x)
    return v,v+(v*v<x)


def plus(a,b):
    return a[0]+b[0],a[1]+b[1]


def minus(a,b):
    return a[0]-b[1],a[1]-b[0]


def norm(a):
    return max(0,a[0],-a[1]),max(-a[0],a[1])


def times(a,b):
    m = [x*y for x in a for y in b]
    return min(m)//U,-((-max(m))//U)


def ratio(a,b):
    assert b[0]>0
    return min(x*U//y for x in a for y in b),max(-((-x*U)//y) for x in a for y in b)


def maximum(pairs):
    a,b = zip(*pairs)
    return max(a),max(b)


def scale(d,n,mode,wrong):
    a2 = 2*n+1
    if wrong:
        return root_half(a2+2*d)
    if mode:
        return ratio(plus(root_half(a2),root_half(a2+2*d-2)),exact(2))
    return ratio(exact(a2),times(exact(2),root_half(a2+2)))


def radius(d,n,mode):
    a2 = 2*n+1
    u,v,s = (root_half(k) for k in (a2,a2+2*d-2,a2+2))
    z = times(exact(2),root_half(2*d-2))
    length = exact(2*d-2)
    if mode:
        return ratio(plus(length,times(z,minus(v,u))),plus(v,u))
    a = ratio(exact(a2),exact(2))
    return ratio(plus(times(length,s),times(z,minus(times(s,v),a))),a)


def weyl(d,n,b,t):
    off = [times(root_half(2*k+2),norm(minus(root_half(2*n+1+2*k),t)))
           for k in range(d-1)]
    axis = max(abs(2*i-b) for i in range(d))
    return ratio(plus(exact(axis),times(exact(2),maximum(off))),t)


def sign_at(roots,x):
    right = 0
    for lo,hi in roots:
        assert hi < x[0] or x[1] < lo, (x,(lo,hi))
        right += x[1] < lo
    return 1 if right % 2 == 0 else -1


def compare(d,n,mode,wrong,model):
    t = scale(d,n,mode,wrong)
    hr = hermite(d)["roots"]
    lr = [ratio(y,times(exact(2),t)) for y in model["roots"]]
    gap = maximum(norm(minus(y,x)) for x,y in zip(hr,lr,strict=True))
    bound = weyl(d,n,d-1 if mode else 0,t)
    limit = ratio(exact(1),root_half(2*d))
    failures = []
    for i,x in enumerate(hermite(d-1)["roots"]):
        assert times(x,x)[1] < (4*d-2)*U
        if sign_at(hr,x)*sign_at(lr,x) < 0:
            failures.append(i)
    assert gap[1] <= bound[0]
    assert bound[1]<limit[0] or bound[0]>=limit[1]
    assert gap[1]<limit[0] or gap[0]>=limit[1]
    result = dict(t=t, max_gap=gap, tridiag=bound, limit=limit, failed_extrema=failures,
                  weyl_break=bound[0]>=limit[1], gap_break=gap[0]>=limit[1])
    if not wrong:
        rad = radius(d,n,mode)
        if mode and d == 2:
            # There is only one edge. Both diagonal endpoints attain the same norm.
            assert max(rad[0],bound[0]) <= min(rad[1],bound[1])
            result["radius_equality"] = "centered d=2, k=0"
        else:
            assert bound[1] <= rad[0]
        result["jacobi_radius"] = rad
    return result
