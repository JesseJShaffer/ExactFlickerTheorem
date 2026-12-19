#!/usr/bin/env python3
"""
Pure-stdlib Native ExactFlickerTheorem Carrier for `NeonPath20SymbolicFrontierLab_v391`
(`v3.91-research` — All 5 Burners: Goldbach, Legendre R1(24), Twin Primes, Direct RH/GRH, & Kurama Ninth Tail):
- Zero `gcd`, zero flat array lookup, zero external libraries (`NFF-LAW-2c --mode eft`).
- Full `#010/#013` `(t_wave, r_slot, u_cof, rem)` GridCoord & WaveShearQuotientWitness.
- Exact `#163` lifted quotient shear `R_{pd} = R_d + d * (Q_d mod p)` & `#163.p5_2d_diag_m2`.
- Exact `#024/#162` `e_depth_exec`, `indexed_rsc5`, fourth-root Ouroboros `(m, R, Phi_v)` evaluator.
- Exact `#125/#167` `flog`, `plog`, `shaffer_q_rat`, `shaffer_f4_rat`.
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


def mod_inv_native(a: int, m: int) -> int:
    """Exact Bézout inverse of `a` modulo `m` via iterative division (zero `pow(a,b,m)`, zero `gcd`)."""
    t0, t1 = 0, 1
    r0, r1 = m, a % m
    while r1 != 0:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    assert r0 == 1, f"Non-coprime inverse request ({a}, {m})"
    return t0 % m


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
    """Zero-`gcd` ExactFlicker first-owner pulse generator (dict-based, no flat array lookup)."""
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
    """Exact prime-power factorization via disjoint first-owner pulse chain (zero `gcd`)."""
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


def prime_ex_decomp(e: int) -> Tuple[int, int, int, int, int]:
    """Exact `PrimeExDefinitions` decomposition `(linExp, sqExp, cbExp, sqInd, sharedInd)`."""
    if e <= 0:
        return (0, 0, 0, 0, 0)
    if e == 1:
        return (1, 0, 0, 0, 0)
    if e % 2 == 0:
        return (0, e // 2, 0, 1, 0)
    b = (e - 3) // 2
    sq_i = 1 if b >= 1 else 0
    return (0, b, 1, sq_i, sq_i)


def indexed_rsc5_from_facs(facs: List[Tuple[int, int]]) -> Tuple[int, int, int, int, int]:
    """Exact 5-register tuple `(k, j0, ell, s, B)` matching `ExactSpeciesBridge.wavesetFlicker5MarkerPoly`."""
    k = j = ell = s = B = 0
    for _, e in facs:
        lin, sq, cb, sq_i, sh_i = prime_ex_decomp(e)
        k += lin
        j += sq_i
        ell += cb
        s += sh_i
        B += sq
    return (k, j - s, ell, s, B)


def fourth_root_m_R_phi(c: int, v_head: int, facs: List[Tuple[int, int]]) -> Tuple[bool, int, int, int]:
    """Evaluate exact fourth-root Ouroboros selector `Phi_v(c)` on `c > v_head`:
    returns `(head_clear, m_count, R_count, phi_val)` where `phi_val = (m-1)*(m-3) + R` if head-clear else `0`.
    Under `v_head < c < (v_head + 1)^4`, `phi_val == 3 * 1_{Prime}(c)` identically!"""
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


def flog_nat(x: int) -> int:
    """Exact `FLogCurves.flog x`: largest `k` with `k! <= x` (`0` for `x = 0`)."""
    if x == 0:
        return 0
    k = 0
    f = 1
    while f * (k + 1) <= x:
        k += 1
        f *= k
    return k


def plog_nat(x: int, primes: List[int]) -> int:
    """Exact `FLogCurves.plog x`: largest `k` with `P_k# <= x` (`P_0# = 1`, `P_1# = 2`, ...)."""
    if x == 0:
        return 0
    k = 0
    prod = 1
    for p in primes:
        if prod * p <= x:
            prod *= p
            k += 1
        else:
            break
    return k


def shaffer_q_rat(a: int, m: int) -> Fraction:
    """Exact Shaffer Quadratic `Q_a(m) = (m - a)(m - a - 1) / (a(a + 1))`."""
    return Fraction((m - a) * (m - a - 1), a * (a + 1))


def shaffer_f4_rat(k: int) -> Fraction:
    """Exact Shaffer Quartet `F_4(k) = Q_2(2k - C(k, 2))`."""
    return shaffer_q_rat(2, 2 * k - (k * (k - 1)) // 2)
