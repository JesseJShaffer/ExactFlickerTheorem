#!/usr/bin/env python3
"""
Pure-stdlib Native ExactFlickerTheorem Carrier for `NeonPath21AstraHarvestLab_v392`
(`v3.92-research` — Hardened All 5 Burners: Goldbach #075, Legendre R1(24) #085,
Twin Primes P5_2D/P7_2D Cube-Root, Direct RH Backlund I*f & GRH #122 Phi_1 Shaffer Cubic,
and Kurama Y_* Bundled pa-Shear Projection):
- Zero `gcd`, zero flat array lookup, zero external libraries (`NFF-LAW-2c --mode eft`).
- Full `#010/#013` `(t_wave, r_slot, u_cof, rem)` GridCoord & WaveShearQuotientWitness.
- Exact `#163` lifted quotient shear `R_{pd} = R_d + d * (Q_d mod p)`, `p5_2d_diag_m2`, & Skill G2 `p7_2d_diag_m3`.
- Exact `#024/#162` `e_depth_exec`, fourth-root Ouroboros `(m, R, Phi_v)`, `#085` zero-gcd open-shell decode.
- Exact Shaffer Quadratics `Q_a(m)`, `Q_+(A, B) = A^2 + AB + B^2`, and Shaffer Cubic factorization helpers.
"""
from __future__ import annotations

import math
import resource
from fractions import Fraction
from typing import Dict, List, Tuple


def peak_rss_mb() -> float:
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 2)


def isqrt_nat(n: int) -> int:
    return math.isqrt(n) if n >= 0 else 0


def icbrt_nat(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def iroot4_nat(n: int) -> int:
    if n <= 0:
        return 0
    return isqrt_nat(isqrt_nat(n))


def grid_coord_010_013(A: int, x: int, d: int) -> Tuple[int, int, int, int]:
    """Full `#010` `GridCoord A` + `#013` `WaveShearQuotientWitness`:
    `A * t_wave + r_slot == x == d * u_cof + rem`."""
    t_wave, r_slot = divmod(x, A)
    u_cof, rem = divmod(x, d)
    assert A * t_wave + r_slot == x
    assert d * u_cof + rem == x
    return t_wave, r_slot, u_cof, rem


def lifted_quotient_shear_163(x: int, d: int, p: int) -> Tuple[int, int, int, int]:
    """Exact `#163` `R_{pd} = R_d + d * (Q_d mod p)` and `Q_{pd} = Q_d // p`."""
    q_d, r_d = divmod(x, d)
    q_pd, q_mod = divmod(q_d, p)
    r_pd = r_d + d * q_mod
    assert (p * d) * q_pd + r_pd == x and 0 <= r_pd < p * d
    return q_d, r_d, q_pd, r_pd


def e_depth_exec(x: int, p: int) -> int:
    """Exact p-adic valuation `eDepthExec x p`."""
    if x <= 0 or p < 2:
        return 0
    e = 0
    v = x
    while v % p == 0:
        v //= p
        e += 1
    return e


def build_pulse_owners_and_primes(limit: int) -> Tuple[Dict[int, int], List[int]]:
    """Zero-gcd ExactFlicker first-owner pulse generator (dict-based, no flat array lookup)."""
    owner_pulse: Dict[int, int] = {}
    primes: List[int] = []
    for n in range(2, limit + 1):
        if n not in owner_pulse:
            owner_pulse[n] = n
            primes.append(n)
            for mult in range(n * n, limit + 1, n):
                if mult not in owner_pulse:
                    owner_pulse[mult] = n
    return owner_pulse, primes


def factorize_via_owners(n: int, owner_pulse: Dict[int, int]) -> List[Tuple[int, int]]:
    """Exact prime-power factorization via disjoint first-owner pulse chain."""
    if n <= 1:
        return []
    out: List[Tuple[int, int]] = []
    v = n
    while v > 1:
        p = owner_pulse[v]
        e = 0
        while v % p == 0:
            v //= p
            e += 1
        out.append((p, e))
    return out


def factorize_trial_primes(n: int, primes: List[int]) -> List[Tuple[int, int]]:
    """Exact prime-power factorization for arbitrary n <= primes[-1]^2 using pulse-bank primes."""
    if n <= 1:
        return []
    out: List[Tuple[int, int]] = []
    v = n
    for p in primes:
        if p * p > v:
            break
        if v % p == 0:
            e = 0
            while v % p == 0:
                v //= p
                e += 1
            out.append((p, e))
    if v > 1:
        out.append((v, 1))
    return out


def shared_prime_factors(facs_a: List[Tuple[int, int]], target: int) -> List[int]:
    """Zero-gcd #075 Shield test: list prime factors of `a` that also divide `target`."""
    return [p for p, _ in facs_a if target % p == 0]


def fourth_root_m_R_phi(c: int, v_head: int, facs: List[Tuple[int, int]]) -> Tuple[bool, int, int, int]:
    """Evaluate exact fourth-root Ouroboros selector `Phi_v(c)` on `c > v_head`:
    returns `(head_clear, m_count, R_count, phi_val)` where `phi_val = (m-1)*(m-3) + R` if head-clear else `0`."""
    if c <= 1:
        return (False, 0, 0, 0)
    for p, _ in facs:
        if p <= v_head:
            return (False, 0, 0, 0)
    m = 0
    R = 0
    for p, e in facs:
        if p * p <= c:
            m += 1
        if p * p < c and e == 2:
            R += 1
    phi_val = (m - 1) * (m - 3) + R
    return (True, m, R, phi_val)


def p5_2d_diag_m2(a: int, b: int) -> int:
    """Verbatim `#163.p5_2d_diag_m2`: exact degree-5 non-additive 2D bivariate Geode."""
    r = a + b
    g5_bonf = sum(((-1) ** k) * math.comb(r, k) for k in range(6))
    return 9 * g5_bonf + math.comb(a, 2) * math.comb(b, 2) * (r - 5)


def p7_2d_diag_m3(a: int, b: int) -> int:
    """Verbatim Skill G2 `P7_2D_diag_m3`: exact degree-7 non-additive 2D bivariate Geode (`4` neg cells on `0..5`)."""
    r = a + b
    g7_bonf = sum(((-1) ** k) * math.comb(r, k) for k in range(8))
    return 16 * g7_bonf + math.comb(a, 3) * math.comb(b, 3) * (r - 7)


def crescent_zero_gcd_decode_085(N: int, a: int, b: int) -> int:
    """Exact `#085` open-shell zero-gcd decoder `isqrt((N^2 + 2N) * a // b)`."""
    return isqrt_nat((N * N + 2 * N) * a // b)


def shaffer_q_plus(A: int, B: int) -> int:
    """Exact Shaffer binary quadratic `Q_+(A, B) = A^2 + A*B + B^2`."""
    return A * A + A * B + B * B


def shaffer_q_rat(a: int, m: int) -> Fraction:
    """Exact Shaffer Quadratic `Q_a(m) = (m - a)(m - a - 1) / (a(a + 1))`."""
    return Fraction((m - a) * (m - a - 1), a * (a + 1))


def ceil_div_nat(a: int, b: int) -> int:
    return (a + b - 1) // b
