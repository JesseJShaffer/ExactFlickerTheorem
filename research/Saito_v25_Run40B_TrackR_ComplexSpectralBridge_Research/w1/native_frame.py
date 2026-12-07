"""Zeta-channel pole-killed Basis A. All decisions use interval endpoints or integers."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, isqrt
from mpmath.ctx_iv import MPIntervalContext

iv = MPIntervalContext()
iv.prec = 192
Q = 1 << 120
Z = iv.mpf(0)
N = 64
G = 360

def interval(x):
    return iv.mpf(x.numerator) / x.denominator

def ticks(x):
    out = []
    for i, (sgn, man, e, code) in enumerate(x._mpi_):
        assert code >= 0
        t = Q * (-man if sgn else man)
        out.append(t << e if e >= 0 else (-((-t) // (1 << -e)) if i else t // (1 << -e)))
    return out

def ball(lo, hi):
    return iv.mpf([iv.mpf(lo)/Q, iv.mpf(hi)/Q])

def price_rows(h):
    out = {}
    for s in range(-4, 4):
        c = [comb(7,j)*sum((-1)**k * comb(8,k) * (s+4-k)**(7-j) for k in range(s+5))
             for j in range(8)]
        def deriv(i, order):
            return c[i+order]*factorial(i+order)//factorial(i) if i+order < 8 else 0
        out[s] = [(deriv(i,4)/h**3 - deriv(i,2)/(2*h) + c[i]*h/16)/5040 for i in range(8)]
    return out

@cache
def quadrature():
    # Integrated Lagrange cardinal polynomials at the 19 equispaced nodes.
    degree, panels = 18, 20
    w = []
    for i in range(degree+1):
        c, den = [1], 1
        for j in range(degree+1):
            if i == j: continue
            c = [-j*c[0]] + [c[k-1]-j*c[k] for k in range(1,len(c))] + [c[-1]]
            den *= i-j
        w.append(sum(F(a*degree**k, den*(k+1)) for k,a in enumerate(c)))
    assert sum(w) == 1
    grid = [F()]*(G+1)
    for p in range(panels):
        for i,x in enumerate(w): grid[p*degree+i] += x/panels
    assert sum(grid) == 1 and degree*panels == G
    return [interval(x) for x in grid], (1+sum(map(abs,w)))*F(1,10)**19/(1-F(1,10))

def gamma_bank(h):
    weights, err = quadrature()
    step = iv.exp(-h/(2*G))
    result = []
    j_powers = [[j**r for r in range(8)] for j in range(G+1)]
    for s in range(N+3):
        ex = iv.exp(-s*h/2)
        lo, hi = [0]*8, [0]*8
        for j,w in enumerate(weights):
            if s or j:
                a,b = ticks((2*h*w*ex)/(1-ex**4))
                for k,jk in enumerate(j_powers[j]):
                    lo[k] += a*jk
                    hi[k] += b*jk
            ex *= step
        row = []
        for k in range(8):
            if s == 0 and k<2:
                row.append(Z)
                continue
            norm = ((2+1/(F(s)-F(1,4)))*F(5,4)**k if s else 4*F(5,4)**(k-1))
            e = interval(norm*err)
            row.append(ball(lo[k],hi[k])/(G**k) + iv.mpf([-e.b,e.b]))
        result.append(row)
    return result

def arch_lags(h, rows):
    moments = gamma_bank(h)
    out = []
    zero = [Z]*8
    for d in range(N):
        origin = rows.get(d,zero)[0]
        val = Z
        for s in range(max(0,d-4),d+4):
            first, second = rows.get(s-d,zero), rows.get(s+d,zero)
            coef = [-(a+b)/2 for a,b in zip(first,second)]
            coef[0] += origin
            if s == 0:
                for k in (0,1):
                    assert coef[k].a <= 0 <= coef[k].b
                    coef[k] = Z
            val += sum((x*y for x,y in zip(coef,moments[s])), Z)
        if d < 4:
            q = iv.exp(-(d+4)*h/2)
            val += origin * (iv.log((1+q)/(1-q))+2*iv.atan2(q,1))
        out.append(val)
    return out

def prime_bank(B, h):
    primes = bytearray(b'\1')*(B+1); primes[:2] = b'\0\0'
    for p in range(2,isqrt(B)+1):
        if primes[p]:
            primes[p*p::p] = bytes(1+(B-p*p)//p)
    sums = [[[0,0] for _ in range(8)] for _ in range(N+3)]
    count = [0,0,0]
    for p in range(2,B+1):
        if not primes[p]: continue
        n, e = p, 1
        lp = iv.log(p)
        while n <= B:
            count[0] += 1
            if n>900: count[1] += 1
            if e>1: count[2] += 1
            if n==B: break # outer boundary, K(+/-4h)=0 at maximal lag
            ya, yb = ticks(e*lp/h)
            cell = ya // Q
            if yb//Q != cell:
                # Ambiguous interval at an exact integer knot is resolved algebraically.
                c = yb//Q
                assert n**(N+3) == B**c
                cell,ya,yb = c,c*Q,c*Q
            assert 0<=cell<N+3
            va, vb = ya-cell*Q,yb-cell*Q
            pa,pb = ticks(lp/iv.sqrt(n))
            for j in range(8):
                sums[cell][j][0] += pa
                sums[cell][j][1] += pb
                pa,pb = (pa*va)//Q,-((-pb*vb)//Q)
            n *= p
            e += 1
    return [[ball(a,b) for a,b in row] for row in sums],count

def frame(B):
    h = iv.log(B)/(N+3)
    assert 0<h.a<=h.b<1
    rows = price_rows(h)
    bank,counts = prime_bank(B,h)
    arch = arch_lags(h,rows)
    gamma_constant = -iv.log(iv.pi)-iv.euler-iv.pi/2-3*iv.log(2)
    D, R, G0, lift = [],[],[],[]
    kappa = iv.log(iv.pi)+iv.euler+2*iv.log(2)
    zero = [Z]*8
    for d in range(N):
        g = rows.get(d,zero)[0]
        D.append(ticks(gamma_constant*g + arch[d]))
        G0.append(ticks(g))
        lift.append(ticks(kappa*g))
        charge = Z
        for c,mom in enumerate(bank):
            if abs(c-d)>4 and c+d>4:continue
            a,b=rows.get(c-d,zero),rows.get(c+d,zero)
            charge -= sum(((x+y)*z for x,y,z in zip(a,b,mom)),Z)
        R.append(ticks(charge))
    return dict(anchor=B, common_denominator=str(Q), prime_power_count=counts[0],
                higher_power_count=counts[2], prime_power_jumps_above_900=counts[1],
                D=D, R=R, G=G0, native_half_lift=lift, lift_coefficient=ticks(kappa))
