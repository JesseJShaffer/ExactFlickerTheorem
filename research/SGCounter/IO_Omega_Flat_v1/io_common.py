#!/usr/bin/env python3
"""
Shared pure-pulse 2D Gaussian/Eisenstein/D=23 HNF primitives and PrimeEX/Species helpers
for IO-Omega-Flat-v1 (Imaginary Native Omega, PseudoSpecies Flattening & Countercases).
"""

from __future__ import annotations

import math
from typing import Dict, List, Optional, Tuple

Int2 = Tuple[int, int]
HNF3 = Tuple[int, int, int]
FactorList2D = List[Tuple[Int2, int]]

GAUSS_UNITS: Tuple[Int2, ...] = ((1, 0), (0, 1), (-1, 0), (0, -1))
EISEN_UNITS: Tuple[Int2, ...] = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


# ---------------------------------------------------------------------------
# Pure-Z Divisibility Pulse (Zero %, gcd, abs inside pulses) & Characters
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact divisibility pulse on Z for v >= 1: returns 1 iff v | m else 0."""
    return (m // v) - ((m - 1) // v)


def chi4(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi3(n: int) -> int:
    r = n % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


def chi23(n: int) -> int:
    r = n % 23
    if r == 0:
        return 0
    return 1 if pow(r, 11, 23) == 1 else -1


# ---------------------------------------------------------------------------
# Gaussian Z[i] (Q1 = {a > 0, b >= 0}) Primitives & Pure-Pulse Factorizer
# ---------------------------------------------------------------------------


def gauss_norm(z: Int2) -> int:
    return z[0] * z[0] + z[1] * z[1]


def gauss_mul(a: Int2, b: Int2) -> Int2:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_pow(z: Int2, e: int) -> Int2:
    res: Int2 = (1, 0)
    base = z
    k = e
    while k > 0:
        if k & 1:
            res = gauss_mul(res, base)
        base = gauss_mul(base, base)
        k >>= 1
    return res


def gauss_conj(z: Int2) -> Int2:
    return (z[0], -z[1])


def gauss_add(a: Int2, b: Int2) -> Int2:
    return (a[0] + b[0], a[1] + b[1])


def gauss_sub(a: Int2, b: Int2) -> Int2:
    return (a[0] - b[0], a[1] - b[1])


def b_pulse_gauss(pi: Int2, alpha: Int2) -> int:
    """Zero-mod/gcd/abs dual-channel 2D divisibility pulse in Z[i]: 1 iff pi | alpha."""
    n_pi = gauss_norm(pi)
    prod = gauss_mul(alpha, gauss_conj(pi))
    return b_pulse_z(n_pi, prod[0]) * b_pulse_z(n_pi, prod[1])


def gauss_in_q1(z: Int2) -> bool:
    return z[0] > 0 and z[1] >= 0


def gauss_order_key(z: Int2) -> Tuple[int, int, int]:
    return (gauss_norm(z), z[0], z[1])


def gauss_rotor(m: int) -> Int2:
    return GAUSS_UNITS[m % 4]


def gauss_primary_decompose(z: Int2) -> Tuple[Int2, Int2]:
    """Return unique (u, p) with u in mu_4, p in Q1, and u * p == z."""
    if z == (0, 0):
        raise ValueError("Cannot primary-decompose 0 in Z[i]")
    a, b = z
    if a > 0 and b >= 0:
        return ((1, 0), (a, b))
    if a <= 0 and b > 0:
        return ((0, 1), (b, -a))
    if a < 0 and b <= 0:
        return ((-1, 0), (-a, -b))
    return ((0, -1), (-b, a))


def gauss_quadrant(z: Int2) -> int:
    """Return q in {0, 1, 2, 3} such that z == i^q * primary(z)."""
    if z == (0, 0):
        raise ValueError("0 has no quadrant")
    a, b = z
    if a > 0 and b >= 0:
        return 0
    if a <= 0 and b > 0:
        return 1
    if a < 0 and b <= 0:
        return 2
    return 3


def gauss_div_exact(alpha: Int2, beta: Int2) -> Optional[Int2]:
    nb = gauss_norm(beta)
    if nb == 0:
        return None
    pr = gauss_mul(alpha, gauss_conj(beta))
    if pr[0] % nb != 0 or pr[1] % nb != 0:
        return None
    return (pr[0] // nb, pr[1] // nb)


def gauss_qr(a: Int2, w: Int2) -> Tuple[Int2, Int2]:
    """Centered Voronoi division a = q * w + rem with 2 * N(rem) <= N(w)."""
    d = gauss_norm(w)
    pr = gauss_mul(a, gauss_conj(w))
    q0 = (2 * pr[0] + d) // (2 * d)
    q1 = (2 * pr[1] + d) // (2 * d)
    q = (q0, q1)
    rem = gauss_sub(a, gauss_mul(q, w))
    return q, rem


def q1_primaries_up_to(u_bound: int) -> List[Int2]:
    rad = math.isqrt(u_bound)
    elems: List[Int2] = []
    for a in range(1, rad + 1):
        max_b = math.isqrt(u_bound - a * a)
        for b in range(0, max_b + 1):
            elems.append((a, b))
    elems.sort(key=gauss_order_key)
    return elems


def gauss_primes_and_factorizations(
    u_bound: int,
) -> Dict[str, object]:
    """
    Generate all Q1 primary Gaussian elements and factorizations up to norm u_bound
    strictly via pure dual-channel `b_pulse_gauss` and Square Cutoff `N(pi)^2 <= N(alpha)`.
    """
    primaries = q1_primaries_up_to(u_bound)
    primes: List[Int2] = []
    factors_map: Dict[Int2, FactorList2D] = {}
    small_omega_map: Dict[Int2, int] = {}
    big_omega_map: Dict[Int2, int] = {}
    mobius_map: Dict[Int2, int] = {}
    sqrt_u = math.isqrt(u_bound)
    small_primes: List[Int2] = []

    for alpha in primaries:
        na = gauss_norm(alpha)
        if na == 1:
            factors_map[alpha] = []
            small_omega_map[alpha] = 0
            big_omega_map[alpha] = 0
            mobius_map[alpha] = 1
            continue

        rem = alpha
        fac: FactorList2D = []
        for pi in small_primes:
            if gauss_norm(pi) ** 2 > gauss_norm(rem):
                break
            if b_pulse_gauss(pi, rem) == 1:
                e = 0
                while b_pulse_gauss(pi, rem) == 1:
                    e += 1
                    quot = gauss_div_exact(rem, pi)
                    assert quot is not None
                    _, rem = gauss_primary_decompose(quot)
                fac.append((pi, e))

        if rem != (1, 0):
            fac.append((rem, 1))
            if not fac or (len(fac) == 1 and fac[0][1] == 1):
                primes.append(alpha)
                if na <= sqrt_u:
                    small_primes.append(alpha)

        fac.sort(key=lambda item: gauss_order_key(item[0]))
        factors_map[alpha] = fac
        sm = len(fac)
        bg = sum(e for _, e in fac)
        small_omega_map[alpha] = sm
        big_omega_map[alpha] = bg
        if all(e == 1 for _, e in fac):
            mobius_map[alpha] = 1 if (sm % 2 == 0) else -1
        else:
            mobius_map[alpha] = 0

    return {
        "u_bound": u_bound,
        "primaries": primaries,
        "primes": primes,
        "prime_set": set(primes),
        "factors_map": factors_map,
        "small_omega_map": small_omega_map,
        "big_omega_map": big_omega_map,
        "mobius_map": mobius_map,
    }


def factor_rational_in_gauss(n: int, gauss_primes_small: List[Int2]) -> FactorList2D:
    """Factor integer (n, 0) in Q1(Z[i]) using Square-Cutoff pure pulse against primes."""
    rem: Int2 = (n, 0)
    fac: FactorList2D = []
    for pi in gauss_primes_small:
        if gauss_norm(pi) ** 2 > gauss_norm(rem):
            break
        if b_pulse_gauss(pi, rem) == 1:
            e = 0
            while b_pulse_gauss(pi, rem) == 1:
                e += 1
                quot = gauss_div_exact(rem, pi)
                assert quot is not None
                _, rem = gauss_primary_decompose(quot)
            fac.append((pi, e))
    if rem != (1, 0):
        fac.append((rem, 1))
    return fac


# ---------------------------------------------------------------------------
# Eisenstein Z[omega] (S6 = {a > b >= 0}) Primitives & Factorizer
# ---------------------------------------------------------------------------


def eisen_norm(z: Int2) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def eisen_mul(a: Int2, b: Int2) -> Int2:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def eisen_conj(z: Int2) -> Int2:
    return (z[0] - z[1], -z[1])


def b_pulse_eisen(pi: Int2, alpha: Int2) -> int:
    """Zero-mod/gcd/abs dual-channel 2D divisibility pulse in Z[w]: 1 iff pi | alpha."""
    n_pi = eisen_norm(pi)
    prod = eisen_mul(alpha, eisen_conj(pi))
    return b_pulse_z(n_pi, prod[0]) * b_pulse_z(n_pi, prod[1])


def eisen_order_key(z: Int2) -> Tuple[int, int, int]:
    return (eisen_norm(z), z[0], z[1])


def eisen_rotor(m: int) -> Int2:
    return EISEN_UNITS[m % 6]


def eisen_primary_decompose(z: Int2) -> Tuple[int, Int2, Int2]:
    """Return unique (sector_idx, u, p) with u = z6^sector_idx in EISEN_UNITS, p in S6, and u * p == z."""
    if z == (0, 0):
        raise ValueError("Cannot primary-decompose 0 in Z[w]")
    for sec, u in enumerate(EISEN_UNITS):
        # Multiply z by u^{-1} = EISEN_UNITS[(6 - sec) % 6] to bring z into S6
        u_inv = EISEN_UNITS[(6 - sec) % 6]
        cand = eisen_mul(u_inv, z)
        if cand[0] > cand[1] >= 0:
            return (sec, u, cand)
    raise RuntimeError(f"Failed S6 decomposition for {z}")


def eisen_div_exact(alpha: Int2, beta: Int2) -> Optional[Int2]:
    nb = eisen_norm(beta)
    if nb == 0:
        return None
    pr = eisen_mul(alpha, eisen_conj(beta))
    if pr[0] % nb != 0 or pr[1] % nb != 0:
        return None
    return (pr[0] // nb, pr[1] // nb)


def eisen_primes_and_factorizations(u_bound: int) -> Dict[str, object]:
    lim_a = math.isqrt((4 * u_bound) // 3) + 1
    primaries: List[Int2] = []
    for a in range(1, lim_a + 1):
        for b in range(0, a):
            z = (a, b)
            if eisen_norm(z) <= u_bound:
                primaries.append(z)
    primaries.sort(key=eisen_order_key)

    primes: List[Int2] = []
    small_primes: List[Int2] = []
    sqrt_u = math.isqrt(u_bound)
    factors_map: Dict[Int2, FactorList2D] = {}
    big_omega_map: Dict[Int2, int] = {}

    for alpha in primaries:
        na = eisen_norm(alpha)
        if na == 1:
            factors_map[alpha] = []
            big_omega_map[alpha] = 0
            continue
        rem = alpha
        fac: FactorList2D = []
        for pi in small_primes:
            if eisen_norm(pi) ** 2 > eisen_norm(rem):
                break
            if b_pulse_eisen(pi, rem) == 1:
                e = 0
                while b_pulse_eisen(pi, rem) == 1:
                    e += 1
                    quot = eisen_div_exact(rem, pi)
                    assert quot is not None
                    _, _, rem = eisen_primary_decompose(quot)
                fac.append((pi, e))
        if rem != (1, 0):
            fac.append((rem, 1))
            if len(fac) == 1 and fac[0][1] == 1:
                primes.append(alpha)
                if na <= sqrt_u:
                    small_primes.append(alpha)
        fac.sort(key=lambda item: eisen_order_key(item[0]))
        factors_map[alpha] = fac
        big_omega_map[alpha] = sum(e for _, e in fac)

    return {
        "u_bound": u_bound,
        "primaries": primaries,
        "primes": primes,
        "prime_set": set(primes),
        "factors_map": factors_map,
        "big_omega_map": big_omega_map,
    }


def factor_rational_in_eisen(n: int, eisen_primes_small: List[Int2]) -> FactorList2D:
    rem: Int2 = (n, 0)
    fac: FactorList2D = []
    for pi in eisen_primes_small:
        if eisen_norm(pi) ** 2 > eisen_norm(rem):
            break
        if b_pulse_eisen(pi, rem) == 1:
            e = 0
            while b_pulse_eisen(pi, rem) == 1:
                e += 1
                quot = eisen_div_exact(rem, pi)
                assert quot is not None
                _, _, rem = eisen_primary_decompose(quot)
            fac.append((pi, e))
    if rem != (1, 0):
        fac.append((rem, 1))
    return fac


# ---------------------------------------------------------------------------
# #021 / #027 / #028 / #029 PrimeEX, Species-14, Coarse-9 & 2D RSC Dehydrator
# ---------------------------------------------------------------------------


def prime_ex_registers(e: int) -> Tuple[int, int, int, int, int]:
    """(linExp, sqExp, cbExp, sqInd, sharedInd)."""
    cb = min(e % 2, e // 2)
    lin = (e % 2) - cb
    sq = (e // 2) - cb
    sq_ind = min(1, sq)
    shared = sq_ind * cb
    return lin, sq, cb, sq_ind, shared


def indexed_rsc_counts(exps: List[int]) -> Tuple[int, int, int, int, int, int]:
    """Return (k, j, ell, s, B, j0) matching IndexedRSC5Tuple."""
    k = j = ell = s = B = 0
    for e in exps:
        lin, sq, cb, sq_ind, shared = prime_ex_registers(e)
        k += lin
        j += sq_ind
        ell += cb
        s += shared
        B += sq
    return k, j, ell, s, B, j - s


def classify_exact_species_14(exps: List[int]) -> str:
    k, j, ell, s, B, j0 = indexed_rsc_counts(exps)
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        if j == 1:
            return "SQ_A" if B == 1 else "SQ_B"
        return "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C_A"
            return "SQ_A_C_A" if B == 1 else "SQ_B_C_A"
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def classify_coarse_9(exps: List[int]) -> str:
    k, j, ell, _, _, _ = indexed_rsc_counts(exps)
    if k == 0 and j == 0 and ell == 0:
        return "PS_UNIT"
    if j == 0 and ell == 0:
        return "PS_PA" if k == 1 else "PS_PB"
    if k == 0 and ell == 0:
        return "PS_SQ"
    if k == 0 and j == 0:
        return "PS_C"
    if ell == 0:
        return "PS_P_SQ"
    if j == 0:
        return "PS_P_C"
    if k == 0:
        return "PS_SQ_C"
    return "PS_P_SQ_C"


def gauss_dehydrate_rsc(alpha: Int2, fac: FactorList2D) -> Tuple[Int2, Int2, Int2, Int2]:
    """
    2D PrimeEX dehydration returning `(u_rsc, R_G, S_G, C_G)` with:
      u_rsc * R_G * S_G^2 * C_G^3 == alpha  and  u_rsc in GAUSS_UNITS.
    """
    r_g: Int2 = (1, 0)
    s_g: Int2 = (1, 0)
    c_g: Int2 = (1, 0)
    for pi, e in fac:
        lin, sq, cb, _, _ = prime_ex_registers(e)
        if lin:
            r_g = gauss_mul(r_g, gauss_pow(pi, lin))
        if sq:
            s_g = gauss_mul(s_g, gauss_pow(pi, sq))
        if cb:
            c_g = gauss_mul(c_g, gauss_pow(pi, cb))
    raw = gauss_mul(gauss_mul(r_g, gauss_pow(s_g, 2)), gauss_pow(c_g, 3))
    u_rsc = gauss_div_exact(alpha, raw)
    assert u_rsc in GAUSS_UNITS, f"Unexpected RSC unit factor {u_rsc} for {alpha}"
    return u_rsc, r_g, s_g, c_g


# ---------------------------------------------------------------------------
# Certified D = 23 ValidIdealHNF Primitives
# ---------------------------------------------------------------------------


def is_valid_ideal_hnf(D: int, a: int, b: int, c: int) -> bool:
    if c <= 0 or a <= 0 or b < 0 or b >= a:
        return False
    if a % c != 0 or b % c != 0:
        return False
    assert D % 4 == 3
    k = (D + 1) // 4
    m = a // c
    r = b // c
    return (r * r + r + k) % m == 0


def ideal_mul_hnf(D: int, i1: HNF3, i2: HNF3) -> HNF3:
    assert is_valid_ideal_hnf(D, *i1) and is_valid_ideal_hnf(D, *i2)
    a1, b1, c1 = i1
    a2, b2, c2 = i2
    k = (D + 1) // 4
    gens = [
        (a1 * a2, 0),
        (a1 * b2, a1 * c2),
        (a2 * b1, a2 * c1),
        (b1 * b2 - k * c1 * c2, b1 * c2 + b2 * c1 + c1 * c2),
    ]
    c = 0
    for _, y in gens:
        c = math.gcd(c, abs(y))
    cur_x, cur_y = 0, 0
    for gx, gy in gens:
        if gy == 0:
            continue
        if cur_y == 0:
            cur_x, cur_y = (gx, gy) if gy > 0 else (-gx, -gy)
        else:
            old_r, r = cur_y, abs(gy)
            s_gx = gx if gy > 0 else -gx
            old_s, s = 1, 0
            old_t, t = 0, 1
            while r != 0:
                q = old_r // r
                old_r, r = r, old_r - q * r
                old_s, s = s, old_s - q * s
                old_t, t = t, old_t - q * t
            cur_x = old_s * cur_x + old_t * s_gx
            cur_y = old_r
    assert cur_y == c
    a = 0
    for gx, gy in gens:
        q = gy // c
        x_rem = gx - q * cur_x
        a = math.gcd(a, abs(x_rem))
    b = cur_x % a
    assert is_valid_ideal_hnf(D, a, b, c)
    return (a, b, c)


def d23_prime_ideals_of_p(p: int) -> List[HNF3]:
    """Return the prime ideal factorization of `(p)` in Z[(1+sqrt(-23))/2]."""
    if p == 23:
        return [(23, 11, 1), (23, 11, 1)]
    c = chi23(p)
    if c == -1:
        return [(p, 0, p)]
    roots = [r for r in range(p) if (r * r + r + 6) % p == 0]
    assert len(roots) == 2
    return [(p, roots[0], 1), (p, roots[1], 1)]


def rational_primes_up_to(limit: int) -> List[int]:
    primes: List[int] = []
    for n in range(2, limit + 1):
        sq = math.isqrt(n)
        hit = False
        for p in primes:
            if p > sq:
                break
            if b_pulse_z(p, n) == 1:
                hit = True
                break
        if not hit:
            primes.append(n)
    return primes


def audit_norm_counts(observed, limit, character):
    """Compare every coefficient, including empty norm shells, with 1 * chi."""
    expected = [0] * (limit + 1)
    for d in range(1, limit + 1):
        c = character(d)
        if c:
            for m in range(d, limit + 1, d):
                expected[m] += c
    for m in range(1, limit + 1):
        assert observed[m] == expected[m], (m, observed[m], expected[m])
    return {"norm_limit": limit, "objects": sum(expected), "empty_norms": expected[1:].count(0)}


def gauss_flat(a, omega):
    return gauss_mul(gauss_rotor(omega), a)
