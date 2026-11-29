"""Eisenstein units and independent norm-by-norm counts in the nonprincipal ideal ring."""
from collections import Counter
from math import isqrt
from mpmath import mp
from io_common import (EISEN_UNITS, audit_norm_counts, chi3, chi23, d23_prime_ideals_of_p,
                       eisen_mul, eisen_norm, eisen_primary_decompose, ideal_mul_hnf,
                       is_valid_ideal_hnf, rational_primes_up_to)
from probe_io2 import prefix_bias


def all_ideals(cap):
    # Each unique integral HNF has (a,b,c)=(cm,cr,c), with r canonical mod m.
    ideals = []
    for m in range(1, cap + 1):
        roots = [r for r in range(m) if (r*(r+1)+6) % m == 0]
        for c in range(1, isqrt(cap//m)+1):
            for r in roots:
                i = (c*m, c*r, c)
                assert is_valid_ideal_hnf(23, *i)
                ideals.append(i)
    assert len(set(ideals)) == len(ideals)
    return ideals


def run(e):
    sizes = e["big_omega_map"]
    flat = {}
    sectors = Counter()
    for a, om in sizes.items():
        z = eisen_mul(EISEN_UNITS[om % 6], a)
        sec, u, rec = eisen_primary_decompose(z)
        assert rec == a and sec == om % 6
        assert eisen_mul(u, eisen_mul(u, u)) == ((-1)**om, 0)
        flat[a] = z
        sectors[sec] += 1
    assert len(set(flat.values())) == len(sizes)
    norms = {a: eisen_norm(a) for a in sizes}
    add_pairs = 0
    for a in e["primaries"]:
        for b in e["primaries"]:
            if norms[a]*norms[b] > e["u_bound"]:
                break
            _, unit, reduced = eisen_primary_decompose(eisen_mul(a,b))
            assert sizes[reduced] == sizes[a]+sizes[b]
            assert eisen_mul(flat[a],flat[b]) == eisen_mul(unit,flat[reduced])
            add_pairs += 1
    en = audit_norm_counts(Counter(norms.values()), e["u_bound"], chi3)
    cap = 2000
    ideals = all_ideals(cap)
    hnf_counts = audit_norm_counts(Counter(a*c for a,b,c in ideals), cap, chi23)
    primes = set(rational_primes_up_to(cap))
    ideal_primes = sorted((a*c, (a,b,c)) for a,b,c in ideals
                          if a*c in primes or (a == c and b == 0 and a in primes and chi23(a) == -1))
    keys = {i for _,i in ideal_primes}
    for p in primes:
        assert {i for i in d23_prime_ideals_of_p(p) if i[0]*i[2] <= cap} <= keys
    def mul(x, y):
        return ideal_mul_hnf(23, x, y)
    hnf_axis = ramified_rows = 0
    rs = sorted(p for p in primes if p <= 200)
    for n in range(1, 201):
        acc, multiplicity, left = (1,0,1), 0, n
        for p in rs:
            if p > left:
                break
            while left % p == 0:
                left //= p
                for i in d23_prime_ideals_of_p(p):
                    acc = mul(acc,i)
                    multiplicity += 1
        assert acc == (n,0,n) and left == 1
        if n % 23:
            assert (-1)**multiplicity == chi23(n)
            hnf_axis += 1
        else:
            assert chi23(n) == 0
            ramified_rows += 1
    I = (2,0,1)
    I3 = mul(mul(I,I), I)
    assert I3 == (8,6,1) and mul(I,(2,1,1)) == (2,0,2)
    # eta-2 and eta*(eta-2) generate a sublattice of the same index eight.
    basis = [(-2,1), (-6,-1)]
    assert all((x-6*y) % 8 == 0 for x,y in basis)
    assert abs(basis[0][0]*basis[1][1]-basis[1][0]*basis[0][1]) == 8
    # 4*N = (2a+b)^2 + 23b^2 forces b=0 at N=2.
    assert 23 > 4*2 and isqrt(2)**2 < 2
    with mp.workdps(50):
        ed = prefix_bias([eisen_norm(p) for p in e["primes"]],
                         mp.zeta(2)*mp.dirichlet(2,[0,1,-1]))
        hd = prefix_bias([n for n,_ in ideal_primes],
                         mp.zeta(2)*mp.dirichlet(2,[chi23(j) for j in range(23)]))
    return {"ok": True, "eisenstein_sectors": dict(sectors), "eisenstein_pairs": add_pairs,
            "eisenstein_counts": en, "eisenstein_bias": ed, "HNF_all_ideal_counts": hnf_counts,
            "HNF_bias": hd, "principal_ideal_coprime_checks": hnf_axis,
            "principal_ideal_ramified_controls": ramified_rows, "nonprincipal_I": I,
            "I_cubed": I3, "principal_generator_coefficients": basis[0]}


