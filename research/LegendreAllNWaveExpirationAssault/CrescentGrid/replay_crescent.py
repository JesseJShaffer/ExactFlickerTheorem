"""Independent integer reconstruction, after #171 and the bilateral physical pass."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "KorialShearInventory/ShortPairRotor"))
from check_square_grid import physical, frozen, pulse, cube_root
from replay import registers


def interval(a, b):
    """Sum [a,b). Check against actual additions for small spans."""
    assert a <= b
    s = (a+b-1)*(b-a)//2
    if b-a <= 64:
        assert s == sum(range(a, b))
    return s


def geometry(n, x, d, u, radii, ops):
    assert d <= n < u and d*u == x
    y = (u-d)//2
    assert 2*y == u-d and y not in radii
    radii.add(y)
    M = isqrt(n*n+y*y)+1
    assert M-y == d and M+y == u
    assert 2*interval(y, M)+d == x
    assert 2*interval(y, u-y+1) == x+u
    half = interval(0, u)
    assert interval(2*half, u*u)+half+u == u*x+2*y*u*u
    assert isqrt((n*n+2*n)*d//u) == d
    ops["odd_mul_eq_trapezoidSum"] += 1
    ops["yTrim_identity"] += 1
    ops["x3SumAlt0_add_x2HalfSum_add_self"] += 1
    ops["crescent_divisor_cofactor_recovery"] += 1


def shape(n, x, primes, pairs, z, ops):
    a, b, c, d = primes
    assert pairs == [a*b, a*c, min(a*d, b*c)]
    E = sum(primes)
    F = sum(p*q for p, q in combinations(primes, 2))
    G = sum(x//p for p in primes)
    signed = x*E*E - G*G
    assert signed == (c*d-a*b)*(b*d-a*c)*(a*d-b*c)
    def cubic(t):
        return t**3-F*t*t+(E*G-4*x)*t-(x*E*E+G*G-4*x*F)
    def radial(w):
        return (w+4*x)*(w+E*G)**2-(F*w+x*E**2+G**2)**2
    assert radial(0) == -signed**2
    for v in pairs:
        assert cubic(v+x//v) == 0 == radial((x//v-v)**2)
    for t in (n,2*n+1):
        w = t*t-4*x
        assert radial(w) == -cubic(t)*cubic(-t) == prod(w-(x//v-v)**2 for v in pairs)
        ops["ferrari_radius_filter"] += 1
    assert cubic(2*n+1) == prod(2*n+1-v-x//v for v in pairs)
    assert (b*d-a*c)**2-(a*d-b*c)**2 == (b*b-a*a)*(d*d-c*c)
    star = signed < 0
    assert star == (a*d <= n) == any(all(pulse(p,v) for v in pairs) for p in primes)
    assert prod(pairs) == (x*a*a if star else (a*b*c)**2)
    assert prod(Fraction(v, x//v) for v in pairs) == (
        Fraction(a**4, x) if star else Fraction(x, d**4))
    assert not (star and d > z)
    ops["P4_dual_cubic"] += 1
    return "star" if star else ("triangle_high" if d > z else "triangle_low")


def shell(n, ops):
    b, z = cube_root(n), cube_root(n*n+2*n)
    low = n*n
    high = low+2*n
    data = physical(n, ops)
    # Read every proper zero on the short side independently of physical().
    columns = {x: [] for x in data}
    for d in range(b+1, n+1):
        for u in range(low//d+1, high//d+1):
            if d*u in columns:
                columns[d*u].append(d)
    ps = set(frozen(n))
    small = sorted(p for p in ps if p <= b)
    assert all((x in data) == all(not pulse(p,x) for p in small) for x in range(low+1, high+1))
    scores = {m: Counter() for m in ("physical", "delete", "even")}
    hist, shapes, diag, marks = Counter(), Counter(), Counter(), Counter()
    radii, examples, repeat_rows, single_square = set(), {}, set(), set()
    for x, ds in columns.items():
        t, slot = divmod(x, 30)
        unit, residual, gross, sq = data[x]
        fac = {}
        left = x
        for d in ds:
            u, rem = divmod(x, d)
            assert rem == 0 and pulse(d, t*30+slot)
            geometry(n, x, d, u, radii, ops)
            if d in ps:
                for j in range(6):
                    if not pulse(d, left):
                        break
                    left //= d
                assert 0 < j < 6
                fac[d] = j
        if left > 1:
            assert left > n
            fac[left] = 1
        k, j, _, ell, _, overlap, B = registers(fac)
        depth = k+2*B+3*ell
        ops["indexedRSC5_omega_and_bigOmega_conservation"] += 1
        assert k+j+ell-overlap == len(fac) and 1 <= depth <= 5
        assert prod(p**e for p, e in fac.items()) == x
        assert prod(e+1 for e in fac.values()) == 2*len(ds)+2
        hist[f"{k},{j},{ell},{overlap},{B}"] += 1
        D = prod(p**e for p, e in fac.items() if p <= z)
        assert unit == int(D == 1) and residual == int(n < D < x)
        pairs = [p*q for p, q in combinations(fac, 2) if p*q <= n]
        assert sorted(pairs) == [d for d in ds if d not in ps and isqrt(d)**2 != d]
        outer = [d for d in ds if z < d and d in ps]
        s = len(outer)*int(1 < D <= z)
        J = len(pairs)
        net = [d for d in ds if d > z and isqrt(d)**2 != d and (D <= z or d not in ps)]
        prime = int(depth == 1)
        assert len(net) == gross-sq-residual == unit-prime+s+J
        assert not (J and s)
        assert unit-int(bool(net)) == prime-int(s+J > 0)
        if s:
            assert 1 <= s <= 2 and depth == 3
            diag[str(s)] += 1
            if s == 1:
                assert x == D*outer[0]**2 and D not in single_square
                single_square.add(D)
        if J:
            h = {3:1, 4:3, 5:10}[depth]
            assert 0 < J <= h and D > z
            marks[str(depth)] += J
            if J < h:
                assert any(p <= z and e >= 2 for p, e in fac.items())
                repeat_rows.add(x)
        if not j and not ell and k == 4:
            typ = shape(n, x, sorted(fac), sorted(pairs), z, ops)
            shapes[typ] += 1
            examples.setdefault(typ, [x,t,slot,sorted(fac),sorted(pairs)])
        if not j and not ell and k == 5:
            assert J == 10
        for mode, C in scores.items():
            if (mode == "delete" and prime) or (mode == "even" and depth % 2):
                continue
            C["rows"] += 1
            C["primes"] += prime
            C["terminal"] += unit
            C["S1"] += s
            C["J"] += J
            C["EFT_OFF_grid"] += unit-len(net)
            C["pairs_only"] += unit-len(net)+max(0, J-1)
            C["EFT_ON_projection"] += unit-int(bool(net))
    for mode, C in scores.items():
        assert C["EFT_OFF_grid"] == C["primes"]-C["S1"]-C["J"]
        if mode != "physical":
            assert C["EFT_ON_projection"] <= 0 and C["primes"] == 0
    C = scores["physical"]
    mass30 = 15*C["S1"]+30*marks["3"]+10*marks["4"]+3*marks["5"]
    error30 = 30*(C["primes"]-C["EFT_ON_projection"])-mass30
    assert 0 <= error30 <= 30*len(repeat_rows)+15*len(single_square)
    assert len(repeat_rows)*b <= 2*n+b*(z-b) and len(single_square) <= z-b
    assert error30 <= 27*(2*n//b-2*n//z)+42*sum(b<p<=z for p in ps)
    assert error30*b <= 60*n+45*b*(z-b)
    return dict(n=n, b=b, z=z, modes=scores, marks=marks, singleton=diag, shapes=shapes,
                examples=examples, signatures=hist, radii=len(radii), weighted30=mass30,
                error30=error30, repeat_rows=len(repeat_rows))


if __name__ == "__main__":
    assert __debug__
    counts = Counter()
    cases = [shell(n, counts) for n in (*range(8, 501), 1326, 2310, 10000, 30030, 510510)]
    print(json.dumps(dict(all_checks_ok=True, native_operator_receipts=counts, cases=cases),
                     separators=(",", ":"), sort_keys=True))
