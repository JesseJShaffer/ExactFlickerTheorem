#!/usr/bin/env python3
"""
Pure-stdlib verification suite for Track 1:
  - RiemannHypothesis/Research/ImaginaryCoordinateGridAndWaveShearBridge.lean
  - RiemannHypothesis/Research/ProjectiveHyperbolaAndGaussFoldBridge.lean
"""
from __future__ import annotations

from math import gcd, isqrt


# ---------------------------------------------------------------------------
# 1. Gaussian & Eisenstein Arithmetic + Voronoi Coordinate Grids
# ---------------------------------------------------------------------------

def gnorm(z: tuple[int, int]) -> int:
    return z[0] * z[0] + z[1] * z[1]


def gmul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gconj(z: tuple[int, int]) -> tuple[int, int]:
    return (z[0], -z[1])


def round_half_open_z(x: int, d: int) -> int:
    return (2 * x + d) // (2 * d)


def gauss_qr(alpha: tuple[int, int], beta: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    if beta == (0, 0):
        return (0, 0), (0, 0)
    d = gnorm(beta)
    p = gmul(alpha, gconj(beta))
    q = (round_half_open_z(p[0], d), round_half_open_z(p[1], d))
    qb = gmul(q, beta)
    r = (alpha[0] - qb[0], alpha[1] - qb[1])
    return q, r


def enorm(z: tuple[int, int]) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def emul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def econj(z: tuple[int, int]) -> tuple[int, int]:
    return (z[0] - z[1], -z[1])


def eisen_qr(alpha: tuple[int, int], beta: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    if beta == (0, 0):
        return (0, 0), (0, 0)
    d = enorm(beta)
    p = emul(alpha, econj(beta))
    q0 = (p[0] // d, p[1] // d)
    cands = [q0, (q0[0] + 1, q0[1]), (q0[0], q0[1] + 1), (q0[0] + 1, q0[1] + 1)]

    def rem(u: tuple[int, int]) -> tuple[int, int]:
        ub = emul(u, beta)
        return (alpha[0] - ub[0], alpha[1] - ub[1])

    def pick2(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return u if enorm(rem(u)) <= enorm(rem(v)) else v

    q = pick2(pick2(cands[0], cands[1]), pick2(cands[2], cands[3]))
    return q, rem(q)


def verify_gauss_voronoi_and_waveshear() -> dict[str, int]:
    assert gauss_qr((17, -9), (0, 0)) == ((0, 0), (0, 0))
    anchors_checked = 0
    total_norm_sum = 0
    for ar in range(-5, 6):
        for ai in range(-5, 6):
            A = (ar, ai)
            if A == (0, 0):
                continue
            anchors_checked += 1
            nA = gnorm(A)
            total_norm_sum += nA
            slots = set()
            for xr in range(-12, 13):
                for xi in range(-12, 13):
                    alpha = (xr, xi)
                    t, r = gauss_qr(alpha, A)
                    assert 2 * gnorm(r) <= nA
                    assert (gmul(A, t)[0] + r[0], gmul(A, t)[1] + r[1]) == alpha
                    slots.add(r)
            assert len(slots) == nA, (A, nA, len(slots))

    # Segment transport & Wave-Shear carry identities
    transport_checks = 0
    for gamma in ((2, 1), (3, -2)):
        for j in ((1, 0), (-2, 3)):
            for t in ((0, 1), (4, -1)):
                for h in ((-1, 2), (3, 1)):
                    j2 = (j[0] + h[0], j[1] + h[1])
                    hg = gmul(h, gamma)
                    t2 = (t[0] - hg[0], t[1] - hg[1])
                    lhs = (gmul(gamma, j2)[0] + t2[0], gmul(gamma, j2)[1] + t2[1])
                    rhs = (gmul(gamma, j)[0] + t[0], gmul(gamma, j)[1] + t[1])
                    assert lhs == rhs
                    transport_checks += 1

    carry_checks = 0
    zero_hits = 0
    for A in ((3, 2), (4, 1), (5, 0)):
        for delta in ((2, 1), (1, 2), (3, 0)):
            for xr in range(-6, 7):
                for xi in range(-6, 7):
                    alpha = (xr, xi)
                    t_a, r_a = gauss_qr(alpha, A)
                    u_cof, rem = gauss_qr(alpha, delta)
                    assert 2 * gnorm(r_a) <= gnorm(A)
                    assert 2 * gnorm(rem) <= gnorm(delta)
                    is_zero = (rem == (0, 0))
                    if is_zero:
                        zero_hits += 1
                        assert gmul(delta, u_cof) == alpha
                    # Test quotient-carry against beta = (2, -1) * A + (1, 1)
                    t_b, r_b = (2, -1), (1, 1)
                    beta = (gmul(A, t_b)[0] + r_b[0], gmul(A, t_b)[1] + r_b[1])
                    prod = gmul(alpha, beta)
                    tp, rp = gauss_qr(prod, A)
                    trem, rrem = gauss_qr(gmul(r_a, r_b), A)
                    expected_t = (
                        gmul(gmul(A, t_a), t_b)[0] + gmul(t_a, r_b)[0] + gmul(r_a, t_b)[0] + trem[0],
                        gmul(gmul(A, t_a), t_b)[1] + gmul(t_a, r_b)[1] + gmul(r_a, t_b)[1] + trem[1],
                    )
                    assert tp == expected_t and rp == rrem
                    carry_checks += 1
    return {
        "gauss_anchors": anchors_checked,
        "gauss_total_slots": total_norm_sum,
        "gauss_transports": transport_checks,
        "gauss_carries": carry_checks,
        "gauss_zero_hits": zero_hits,
    }


def verify_eisen_voronoi_and_mod12() -> dict[str, int]:
    assert eisen_qr((7, -5), (0, 0)) == ((0, 0), (0, 0))
    anchors_checked = 0
    total_norm_sum = 0
    for ar in range(-4, 5):
        for ai in range(-4, 5):
            A = (ar, ai)
            if A == (0, 0):
                continue
            anchors_checked += 1
            nA = enorm(A)
            total_norm_sum += nA
            slots = set()
            for xr in range(-12, 13):
                for xi in range(-12, 13):
                    alpha = (xr, xi)
                    t, r = eisen_qr(alpha, A)
                    assert 3 * enorm(r) <= nA
                    assert (emul(A, t)[0] + r[0], emul(A, t)[1] + r[1]) == alpha
                    slots.add(r)
            assert len(slots) == nA, (A, nA, len(slots))

    def chi4(x: int) -> int:
        return 0 if x % 2 == 0 else (1 if x % 4 == 1 else -1)

    def chi3(x: int) -> int:
        return 0 if x % 3 == 0 else (1 if x % 3 == 1 else -1)

    rails = {a: (chi4(a), chi3(a)) for a in (1, 5, 7, 11)}
    assert rails == {1: (1, 1), 5: (1, -1), 7: (-1, 1), 11: (-1, -1)}
    assert len(set(rails.values())) == 4
    return {"eisen_anchors": anchors_checked, "eisen_total_slots": total_norm_sum}


# ---------------------------------------------------------------------------
# 2. Rational AxisBox Shift & HNF Quotient Tiles (D = 23)
# ---------------------------------------------------------------------------

def verify_axis_box_and_hnf() -> dict[str, int]:
    shift_checks = 0
    for N in (1, 2, 3, 4, 5, 6, 10, 12):
        A = (N, 0)
        for xr in range(-15, 16):
            for xi in range(-15, 16):
                alpha = (xr, xi)
                vt, vr = gauss_qr(alpha, A)
                bq = (xr // N, xi // N)
                br = (xr % N, xi % N)
                sx = 0 if 2 * br[0] < N else 1
                sy = 0 if 2 * br[1] < N else 1
                assert vt == (bq[0] + sx, bq[1] + sy)
                assert vr == (br[0] - sx * N, br[1] - sy * N)
                shift_checks += 1
        # Real-axis compatibility (im == 0)
        for x in range(-25, 26):
            bq = (x // N, 0 // N)
            br = (x % N, 0 % N)
            assert bq == (x // N, 0) and br == (x % N, 0)

    d23_ideals = [(6, 0, 6), (2, 0, 1), (2, 1, 1), (3, 1, 1), (3, 2, 1)]
    hnf_reduced = 0
    for a, b, c in d23_ideals:
        tile = set()
        for x in range(-12, 13):
            for y in range(-12, 13):
                q_y, ry = divmod(y, c)
                x_prime = x - q_y * b
                q_x, rx = divmod(x_prime, a)
                assert q_y * b + q_x * a + rx == x
                assert q_y * c + ry == y
                assert 0 <= rx < a and 0 <= ry < c
                tile.add((rx, ry))
                hnf_reduced += 1
        assert len(tile) == a * c
    return {"axis_box_shifts": shift_checks, "hnf_ideals": len(d23_ideals), "hnf_reductions": hnf_reduced}


# ---------------------------------------------------------------------------
# 3. Hyperbola Dual (PC-4, PC-6, PC-7, PC-8) & M(X) Split-Prime Recursion
# ---------------------------------------------------------------------------

def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        f[n] = 1
    return f


def chi4(n: int) -> int:
    return (0, 1, 0, -1)[n % 4]


def Q_chi4(k: int) -> int:
    return 1 if k % 4 in (1, 2) else 0


def moebius_val(n: int) -> int:
    f = factorize(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


def b_gauss_moebius(n: int) -> int:
    res = 1
    for p, e in factorize(n).items():
        if p == 2:
            res *= (-1 if e == 1 else 0)
        elif p % 4 == 1:
            res *= (-2 if e == 1 else (1 if e == 2 else 0))
        else:
            res *= (0 if e == 1 else (-1 if e == 2 else 0))
    return res


def verify_hyperbola_and_mertens() -> dict[str, int]:
    # PC-6 & PC-GUARD-3 + PC-7
    pc6_pairs = 0
    mod4_eq2_fails = 0
    r4_eq_tau_count = 0
    r4_zero_count = 0
    for n in range(1, 501):
        divs = [d for d in range(1, n + 1) if n % d == 0]
        for d in divs:
            u = n // d
            if d <= u:
                assert (u + d) ** 2 - (u - d) ** 2 == 4 * n
                pc6_pairs += 1
                if n % 4 == 2:
                    assert (u + d) % 2 == 1
                    mod4_eq2_fails += 1
        r4 = sum(chi4(d) for d in divs)
        tau = len(divs)
        assert 0 <= r4 <= tau
        f = factorize(n)
        assert (r4 == tau) == all(p % 4 == 1 for p in f)
        assert (r4 == 0) == any(p % 4 == 3 and e % 2 == 1 for p, e in f.items())
        if r4 == tau:
            r4_eq_tau_count += 1
        if r4 == 0:
            r4_zero_count += 1
        # HyperbolaCharacterFold when chi4(n) == -1
        if chi4(n) == -1:
            assert r4 == 0
            assert sum(chi4(d) + chi4(n // d) for d in divs) == 0

    # PC-4 & PC-GUARD-2
    for z in ((3, 2), (5, -1), (2, 7)):
        n = gmul(z, z)[0]
        rots = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        vals = [gmul(gmul(u, z), gmul(u, z))[0] for u in rots]
        assert vals == [n, -n, n, -n]
    assert gnorm((3, 4)) == 25 and gnorm((5, 0)) == 25
    assert gmul((2, 1), (2, 1)) == (3, 4)
    assert gmul(gmul((0, -1), (2, 1)), (1, 2)) == (5, 0)

    # b * chi4 == mu and M(X) split-prime recursion for X in 1..200 and X = 10000
    limit = 10000
    mu = [0] + [moebius_val(n) for n in range(1, limit + 1)]
    b_vals = [0] + [b_gauss_moebius(n) for n in range(1, limit + 1)]
    pfs = [set()] + [set(factorize(n).keys()) for n in range(1, limit + 1)]
    for n in range(1, 501):
        conv = sum(b_vals[d] * chi4(n // d) for d in range(1, n + 1) if n % d == 0)
        assert conv == mu[n], (n, conv, mu[n])

    m_prefix = [0] * (limit + 1)
    for n in range(1, limit + 1):
        m_prefix[n] = m_prefix[n - 1] + mu[n]

    endpoints = list(range(1, 201)) + [10000]
    head_10000 = tail_10000 = split_cnt_10000 = 0
    for X in endpoints:
        w = isqrt(X)
        quot_m = sum(b_vals[n] * Q_chi4(X // n) for n in range(1, X + 1))
        assert quot_m == m_prefix[X], (X, quot_m, m_prefix[X])
        head = sum(
            b_vals[n] * Q_chi4(X // n)
            for n in range(1, X + 1)
            if all(p == 2 or p <= w for p in pfs[n])
        )
        split_primes = [
            p for p in range(w + 1, X + 1) if p % 4 == 1 and len(pfs[p]) == 1 and p in pfs[p]
        ]
        tail = -2 * sum(m_prefix[X // p] for p in split_primes)
        assert head + tail == m_prefix[X], (X, head, tail, m_prefix[X])
        if X == 10000:
            head_10000, tail_10000, split_cnt_10000 = head, tail, len(split_primes)

    assert (head_10000, tail_10000, m_prefix[10000]) == (-115, 92, -23)
    return {
        "pc6_pairs": pc6_pairs,
        "mod4_eq2_parity_checks": mod4_eq2_fails,
        "r4_eq_tau_count_500": r4_eq_tau_count,
        "r4_zero_count_500": r4_zero_count,
        "mertens_endpoints": len(endpoints),
        "mertens_200": m_prefix[200],
        "mertens_10000": m_prefix[10000],
        "head_10000": head_10000,
        "tail_10000": tail_10000,
        "split_primes_above_100": split_cnt_10000,
    }


def main() -> None:
    g_stats = verify_gauss_voronoi_and_waveshear()
    e_stats = verify_eisen_voronoi_and_mod12()
    a_stats = verify_axis_box_and_hnf()
    m_stats = verify_hyperbola_and_mertens()
    print("verify_2d_grid_and_hyperbola: ALL CHECKS PASSED")
    for label, d in (("GaussGrid", g_stats), ("EisenGrid", e_stats), ("AxisHNF", a_stats), ("HyperbolaMertens", m_stats)):
        print(f"  [{label}] " + ", ".join(f"{k}={v}" for k, v in d.items()))


if __name__ == "__main__":
    main()
