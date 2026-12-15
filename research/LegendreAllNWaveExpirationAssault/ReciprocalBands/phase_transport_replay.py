"""Independent reads of the signed transport, power tower and weighted Gram.

The finite nondegenerate heads exercise operator identities. The asymptotic
head-size premise is a theorem hypothesis and is never inferred from these runs.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt, prod

from signed_shell import collect, frozen, pulse, registers, cube_root, floor_root

# Fixed units for outward rounding only. No primality decision uses a weight.
UNIT = 1_000_000_000_000


def enc(x):
    return [x.numerator, x.denominator]


def ceil(x):
    return -(-x.numerator // x.denominator)


def atanh_log_ratio(a, b):
    """Enclose log(a/b) for b<=a<=2b by positive rational odd powers."""
    w = Q(a-b, a+b)
    assert 0 <= w <= Q(1, 3)
    term, lo = w, Q()
    for j in range(1, 28, 2):
        lo += 2*term/j
        term *= w*w
    return lo, lo+2*term/(29*(1-w*w))


TWO = atanh_log_ratio(2, 1)


@lru_cache(None)
def prices(p):
    exponent = p.bit_length()-1
    lo, hi = atanh_log_ratio(p, 1 << exponent)
    lo = UNIT*(lo+exponent*TWO[0])
    hi = UNIT*(hi+exponent*TWO[1])
    return lo.numerator//lo.denominator, ceil(hi)


def shifted_floor(a, length, d):
    """#013/#163 floor primitive on the full progression of shifted endpoints."""
    def partial(h):
        t, r = divmod(h, d)
        return t*(t-1)//2*d + t*r
    return partial(a+length)-partial(a)


def gain(ps, b):
    return prod((Q(p, p-1) for p in ps if p <= b), start=Q(1))


def scaled_rays(n, D, W):
    """The same log p weights and support tests as rayRead and lifted_head_gram."""
    F = D*D
    ps = frozen(n)
    inner = [p for p in ps if p <= F]
    outer = [p for p in ps if n//2 < p <= n]
    X = n*n
    L = n//(n.bit_length()+1)
    H = 2*n-L
    assert F <= n//2 and H+L == 2*n
    coeff = factorial(D)
    harm = sum(coeff//d for d in range(1, D+1))
    support = [(coeff//d, tuple(q for q in inner if pulse(q, d))) for d in range(1, D+1)]
    main_lo = main_hi = energy_lo = energy_hi = screened = 0
    err_lo, err_hi, off = ([0]*(F+1) for _ in range(3))
    physical = Counter()
    trace = None
    on_rows = off_rows = 0
    for x, rem, f in collect(n, ps, pulse):
        # Slot multiplicity in the shifted clips (X+s, X+s+H], 0 <= s < L.
        mu = max(0, min(L-1, x-X-1)-max(0, x-X-H)+1)
        if not mu:
            continue
        for p in f:
            if not n//2 < p <= n:
                continue
            u = x//p
            assert x == p*u and pulse(p, x) == 1
            physical[p, u] += mu
            if trace is None and min(f)>F:
                trace = dict(W=W, t_slot=divmod(x,W), x=x, owner=p, cofactor=u,
                             remainder=x-p*u, shifts=mu, factors=sorted(f.items()),
                             indexed=registers(f), residual=rem)
    for p in outer:
        a, b = prices(p)
        main_lo += L*H*(a//p)
        main_hi += L*H*((b+p-1)//p)
        rows = []
        for u in range(X//p+1, (X+2*n)//p+1):
            left = max(0, u*p-X-H)
            right = min(L, u*p-X)
            multiplicity = max(0, right-left)
            assert multiplicity == physical.pop((p,u), 0)
            if not multiplicity:
                continue
            rows.append((u, multiplicity))
            off_rows += multiplicity
            amplitude = sum(c*prod(1-q*pulse(q, u) for q in qs) for c, qs in support)
            energy_lo += multiplicity*amplitude*amplitude*a
            energy_hi += multiplicity*amplitude*amplitude*b
            if all(not pulse(q, u) for q in inner):
                assert amplitude == harm
                screened += multiplicity*b
                on_rows += multiplicity
        for d in range(1, F+1):
            steps = shifted_floor(X+H, L, p*d)-shifted_floor(X, L, p*d)
            assert steps == sum(mult*pulse(d, u) for u, mult in rows)
            diff = steps*p*d-L*H
            l, h = sorted((diff*(a//p), diff*((b+p-1)//p)))
            err_lo[d] += l
            err_hi[d] += h
            off[d] += min(abs(l), abs(h))
    assert not physical and trace and on_rows < off_rows
    B = max(Q(max(abs(err_lo[d]), abs(err_hi[d])), d) for d in range(1, F+1))
    uncoupled = max(Q(off[d], d) for d in range(1, F+1))
    assert B < uncoupled
    assert harm*harm*screened <= energy_lo
    assert energy_hi <= main_lo*harm*coeff+4*F*B*coeff*coeff
    return dict(n=n, D=D, F=F, head=F, prime_from_exclusive=n//2, shifts=L, width=H,
                EFT_OFF_error_lower=enc(uncoupled/UNIT), EFT_ON_error_upper=enc(B/UNIT),
                improvement_at_least_milli=int(1000*uncoupled/B), terms_checked=len(outer)*F,
                unfiltered=off_rows, filtered=on_rows,
                T_lower=main_lo//UNIT, T_upper=(main_hi+UNIT-1)//UNIT,
                gram_upper=ceil(Q(energy_hi, UNIT*coeff*coeff)), example=trace)


def tower(b):
    """Test the square cutoff and prime-power fold independently by support."""
    ps = frozen(b)
    R = b*b
    a, c = prices(R)
    price_lo = sum(Q(prices(p)[0], p-1) for p in ps)
    g = gain(ps,b)
    lo = hi = 0
    count = repeats = 0
    # Reverse peel the largest bank label, reading every multiplicity.
    for x in range(1, R+1):
        m = x
        repeated = False
        for p in reversed(ps):
            if pulse(p,m):
                m //= p
                while pulse(p,m):
                    repeated = True
                    m //= p
        if m != 1:
            continue
        count += 1
        repeats += int(repeated)
        l, h = prices(x)
        lo += max(0,a-h)//x
        hi += (max(0,c-l)+x-1)//x
    assert g*(c-price_lo) <= lo and hi <= a+Q(a*a, 2*UNIT)
    assert g*UNIT <= Q(17,8)*prices(b)[0]
    return dict(b=b, bound=R, cells=count, repeated=repeats, gain=enc(g),
                mass_lower_units=lo, mass_upper_units=hi)


def family():
    """Construct an interior example of the suggested exterior-prime family."""
    small = (3,5,7,11)
    m = prod(small)
    n, W = m*m, 2
    X, U = n*n, n*n+2*n
    cutoff = isqrt(U//m)
    ps = frozen(cutoff)
    assert all(p in ps and p > 2 and prod([p]*5)<=n for p in small)
    for a in range(X//m+1, U//m+1):
        if any(pulse(q,a) for q in ps if q*q <= a):
            continue
        x = m*a
        factors = {p:1 for p in (*small,a)}
        assert X < x <= U and m <= isqrt(n) and n*n*n < a*a and a > n
        assert all(pulse(p,x) and not pulse(p*p,x) for p in factors)
        assert all(p <= isqrt(n) or n < p for p in factors)
        return dict(n=n, bank=2, W=W, t_slot=divmod(x,W), x=x, small=small, m=m,
                    prime=a, quotient_horizon=cutoff, first=min(small),
                    cofactor=x//min(small), remainder=x%min(small),
                    S=0, T=0, V=1, X=0, indexed=registers(factors))
    raise AssertionError("missing family witness")


def credited(n, s, W):
    """Compare two signed head changes on the same addressed shell."""
    ps = frozen(n)
    y, z, w = floor_root(n*n*n*n, 9), cube_root(n*n+2*n), isqrt(n)
    assert 1 <= s < y <= w <= z and 2*(y+1) <= n
    cuts = [p for p in ps if s < p <= y]
    labels = [p for p in ps if p <= s]
    charges = [Counter(), Counter()]
    terminal = Counter()
    initial = Counter()
    example = None
    direct = [Counter(), Counter()]
    for x, residual, f in collect(n, ps, pulse):
        first = min(f)
        if first <= s:
            continue
        reg = registers(f)
        lo = [p for p in f if y < p <= z]
        upper = [p for p in f if z < p <= n]
        S, T = len(lo), len(upper)
        V = (1-S)*(1-T)
        C = max(0, sum(p<=w for p in lo)-1)
        if n <= 2310:
            assert all(not pulse(p,x) for p in labels)
            for p in cuts:
                for c, v in enumerate((V,V+C)):
                    direct[c][p] += (p*pulse(p,x)-1)*v
                if pulse(p,x):
                    assert first == p
                    break
        for c, v in enumerate((V,V+C)):
            charges[c][first] += v
        initial.update(dict(cells=1, raw=V, cross=S*T, credit=C))
        if first <= y:
            continue
        M = max(S-1,0) if T==0 else 0
        assert sum(f.values()) < 5 and V+M == int(first==x) and C <= M
        for i, p in enumerate(lo):
            for q in lo[i+1:]:
                if p*q <= n:
                    assert T==0 and p*q*(z+1)*(y+1)>n*n+2*n
        terminal.update(dict(cells=1, raw=V, cross=S*T, credit=C, missed=M, primes=int(first==x)))
        if C and example is None:
            example = dict(x=x,W=W,t_slot=divmod(x,W),strike=first,cofactor=x//first,
                           remainder=x%first, residual=residual, factors=list(f.items()),
                           indexed=reg, V=V, C=C, M=M)
    assert terminal['raw']+terminal['missed']==terminal['primes']
    Gs, Gy = gain(ps,s), gain(ps,y)
    profiles = []
    for c, by_source in enumerate(charges):
        total = sum(by_source.values())
        assert total == initial['raw']+c*initial['credit']
        G = Gs
        steps = []
        for p in cuts:
            defect = p*by_source[p]-total
            if n <= 2310:
                assert direct[c][p] == defect
            delta = G*defect/(p-1)
            nextG = G*p/(p-1)
            assert G*total == nextG*(total-by_source[p])+delta
            total -= by_source[p]
            steps.append(delta)
            G = nextG
        assert G == Gy and total==terminal['raw']+c*terminal['credit']
        assert sum(steps)==Gs*sum(by_source.values())-Gy*total
        profiles.append((sum(steps),sum(d for d in steps if d>0),sum(d for d in steps if d<0)))
    assert profiles[1][0]-profiles[0][0]==Gs*initial['credit']-Gy*terminal['credit']
    def normalized(values):
        return dict(zip(['signed','positive','negative'],[enc(Q(v,2*n)) for v in values]))
    return dict(n=n,s=s,y=y,z=z,w=w,steps=len(cuts),initial=initial,terminal=terminal,
                EFT_OFF=normalized(profiles[0]),EFT_ON=normalized(profiles[1]),example=example)


def phase_batch():
    rows = [credited(n,s,W) for n,s,W in
            [(210,5,30),(2310,7,210),(10007,11,2310),(30030,13,30030),(100003,17,30030)]]
    assert any(row["example"] for row in rows)
    rays = [scaled_rays(n,d,W) for n,d,W in [(210,3,30),(2310,4,210),(10007,5,2310),(30030,6,2310)]]
    return dict(heads="Test heads only. These N do not meet the large-size hypotheses.",
                scaled_rays=rays,tower=[tower(b) for b in (11,31,97)],
                family=family(),credited=rows)
