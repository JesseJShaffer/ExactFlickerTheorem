"""Joint changes of the screened score and the terminal Gram inequality.

A statement about a finite sample never substitutes for the analytic onset.
Integer millionths use floor for recorded mass and ceiling for upper bills.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from math import factorial, isqrt
from signed_columns import head_data
from signed_shell import collect, cube_root, floor_root, frozen, pulse, registers, shell


def as_fraction(q):
    return [q.numerator, q.denominator]


def ceil(q):
    return -(-q.numerator // q.denominator)


def upper_root(q):
    n = isqrt(q.numerator // q.denominator)
    return n + int(n*n < q)


def cofactor_energy(N, P, lo, y):
    """Columns ordered by p. Exact Gram and diagonal-plus-endpoint upper bound."""
    L, U = N*N, N*N+2*N
    weights = [Q()]
    factors = [[]]
    for d in range(1, 3*isqrt(N//y)+1):
        weights.append(weights[-1]+Q(1, d))
        factors.append([p for p in P[:bisect_right(P, d)] if pulse(p, d)])
    cache = {}

    def cost(d, length):
        h = weights[d]
        return (length*h+4*d*d)/(h*h)

    def energy(p, D):
        # D! makes all the harmonics integral before squaring.
        if D not in cache:
            a = factorial(D)
            cache[D] = [(a//j, factors[j]) for j in range(1, D+1)]
        e = 0
        scale = factorial(D)*weights[D]
        assert scale.denominator == 1
        for u in range(L//p+1, U//p+1):
            k, clear = 0, True
            for coefficient, support in cache[D]:
                g = coefficient
                for q in support:
                    B = pulse(q, u)
                    assert B == pulse(q, p*u)
                    g *= 1-q*B
                    clear = clear and not B
                k += g
            if clear:
                assert k == scale
            e += k*k
        return e/(scale*scale)

    paid = {}
    for p in P[bisect_right(P, lo):bisect_right(P, y)]:
        m = U//p-L//p
        c, d = min((cost(j, m), j) for j in range(1, min(lo+1, len(weights))))
        g = energy(p, d)
        assert g <= c and d <= lo < p
        paid[p] = (g, c, d, cost(isqrt(y), m))
    return paid


def coupled(N, base):
    H, z, y = 2*N, base['z'], isqrt(N)
    assert z == cube_root(N*N+H)
    P = frozen(N)
    roots = sorted({floor_root(N*N*N*N, 9), isqrt(y), floor_root(N*N, 5),
                    y//2, floor_root(N*N*N, 7),
                    floor_root(N*N*N*N*N*N*N, 15), floor_root(pow_product(y, 49), 50)})
    assert roots[0] >= isqrt(y)
    parts = {b: Counter() for b in roots}
    first = {m: [Counter() for _ in range(5)] for m in base['heads']}
    powers = pow_product(N, 9)
    caps = [floor_root(powers, 12), floor_root(powers*N, 12), floor_root(powers*N*N, 12), N]
    bands = {p: next(i for i,c in enumerate(caps) if p <= c)+1 for p in P if p > z}
    example = {}
    for x, high, f in collect(N, P, pulse):
        q = min(f)
        S = [p for p in f if p <= z]
        T = [bands[p] for p in f if z < p <= N]
        for m, channels in first.items():
            a = 1-sum(m < p for p in S)
            channels[0][q] += a
            for i in T:
                channels[i][q] -= a
        if q <= roots[0]:
            continue
        V = (1-sum(y < p for p in S))*(1-len(T))
        assert V <= 1
        if q > y:
            assert V == int(q == x)
        for b in roots:
            if q <= b:
                continue
            a = parts[b]
            a['J'] += V
            if q <= y:
                mid = [p for p in S if b < p <= y]
                assert mid
                a['debit'] += V
                a['hits'] += len(mid)
                a['collisions'] += len(mid)-1
                a['return'] += 1-V
                if len(mid)>1 and 'collision' not in example:
                    t, slot = divmod(x, 210)
                    example['collision'] = dict(N=N,W=210,t=t,r=slot,x=x,q=q,u=x//q,
                        rem=x-(x//q)*q,high=high,b=b,mid=mid,V=V,
                        factors=sorted(f.items()),indexed=registers(f))

    def floor_ppm(q):
        return q*1000000//H

    def ceil_ppm(q):
        return ceil(Q(q)*1000000/H)

    pressure = {}
    for m, channels in first.items():
        labels = P[:bisect_right(P,m)]
        prices = [sum(c.values()) for c in channels]
        start = sum(prices)
        gain = Q(1)
        spent = loss = split = reciprocal = weighted = Q()
        worst = (Q(), 0)
        for p in labels:
            changes = [gain*Q(p*c[p]-v, p-1) for c,v in zip(channels,prices)]
            gap = sum(changes)
            worst = max(worst, (gap, p))
            if gap > 0:
                spent += gap
                reciprocal += Q(1, p)
                weighted += p*gap*gap
            loss += gap
            split += sum(max(Q(),v) for v in changes)
            prices = [v-c[p] for v,c in zip(prices,channels)]
            gain *= Q(p,p-1)
        assert start == loss+gain*base['heads'][m]['ON']
        assert loss <= spent <= split and spent*spent <= weighted*reciprocal
        pressure[m] = dict(raw=start, signed_ppm=floor_ppm(loss),
            OFF_separate_ppm=ceil_ppm(split), ON_joint_ppm=ceil_ppm(spent),
            exact_change=as_fraction(loss), worst_prime=worst[1],
            pressure_ppm_upper=upper_root(reciprocal*weighted*1000000*1000000/(H*H)))

    paid = cofactor_energy(N,P,roots[0],y)
    ledger = {}
    for b,a in parts.items():
        G = Q(1)
        for p in P[:bisect_right(P,b)]:
            G *= Q(p,p-1)
        assert a['J'] == a['debit']+base['P']
        credit = a['return']+a['collisions']
        assert a['hits'] == a['debit']+credit
        cols = [row for p,row in paid.items() if p>b]
        gram = sum((r[0] for r in cols), Q())
        envelope = sum((r[1] for r in cols), Q())
        fixed = sum((r[3] for r in cols), Q())
        assert a['hits'] <= gram <= envelope and a['hits'] <= fixed
        ledger[b] = dict(counts=a, cut_ppm=floor_ppm(G*a['J']), gram_ppm=ceil_ppm(G*gram),
            debit_ppm=floor_ppm(G*a['debit']), raw_ppm=floor_ppm(G*a['hits']),
            upper_ppm=ceil_ppm(G*envelope), fixed_ppm=ceil_ppm(G*fixed),
            reserve_ppm=floor_ppm(G*(a['J']-envelope)),
            with_return_ppm=floor_ppm(G*(a['J']+credit-envelope)),
            exact_upper=as_fraction(envelope), D_used=sorted({r[2] for r in cols}))
    return dict(pressure=pressure, terminal=ledger, example=example)


def pow_product(n, j):
    m = 1
    for _ in range(j):
        m *= n
    return m


def signed_checks(n):
    physical = shell(n)
    columns = head_data(n,n<=2310)
    assert all(c['prime'] == physical['P'] for c in columns['heads'].values())
    return dict(physical=physical, columns=columns, joint=coupled(n,physical))
