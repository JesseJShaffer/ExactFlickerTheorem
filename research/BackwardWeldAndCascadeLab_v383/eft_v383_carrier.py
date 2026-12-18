#!/usr/bin/env python3
"""
Native EFT Shared Carrier for `BackwardWeldAndCascadeLab_v383` (`v3.83-research`).

Strictly NFF-LAW-2c (`--mode eft`) compliant:
- Zero `sympy`, zero `math.gcd`, zero 3-arg `pow`, zero CSV.
- Full `#010` `GridCoord A` + `#013` `WaveShearQuotientWitness` 4-tuple `(t_wave, r_slot, u_cof, rem)`.
- Full `#163` lifted quotient-shear `R_{pd} = R_d + d * (Q_d mod p)` & `p5_2d_diag_m2` (`G_{5,bonf}`).
- Pure `#016` integer-division prime-pulse bank & exact factorization via LPF table (zero probabilistic oracles).
- Pure integer `fLog` / `pLog` / `pronicFloor` rulers, `nextPrimeAbove`, `#146` Quarter-Turn Rotor (`R = +i`),
  `Burner13` discrete integer `null_cost` staircase, and adversarial zero-prime controls
  (`Physical`, `deleted`, `double_even(omega)`, True Selberg `1 + lambda(Omega)`).
"""
from __future__ import annotations

import math
import resource
from fractions import Fraction
from heapq import heappop, heappush
from typing import Dict, List, Optional, Sequence, Tuple


def peak_rss_mb() -> float:
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 2)


def isqrt_nat(n: int) -> int:
    return math.isqrt(n)


def icbrt_nat(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def i6rt_nat(n: int) -> int:
    return isqrt_nat(icbrt_nat(n))


def flog_nat(n: int) -> int:
    k = 1
    fac = 1
    while fac * (k + 1) <= n:
        k += 1
        fac *= k
    return k


def flexp_nat(k: int) -> int:
    out = 1
    for i in range(2, k + 1):
        out *= i
    return out


def pronic_nat(a: int) -> int:
    return a * (a + 1)


def pronic_floor_nat(q: int) -> int:
    a = math.isqrt(q)
    return a if a * (a + 1) <= q else a - 1


def grid_coord_010_013(
    x: int, anchor: int, d: int, receipts: Optional[Dict[str, int]] = None
) -> Tuple[int, int, int, int]:
    """Full native `#010/#013` 4-tuple carrier `(t_wave, r_slot, u_cof, rem)`."""
    t_wave, r_slot = divmod(x, anchor)
    u_cof, rem = divmod(x, d)
    if receipts is not None:
        receipts["p010_013_grid_coords"] = receipts.get("p010_013_grid_coords", 0) + 1
    return t_wave, r_slot, u_cof, rem


def lifted_quotient_shear_163(
    x: int, d: int, p: int, receipts: Optional[Dict[str, int]] = None
) -> Tuple[int, int]:
    """Exact `#163` lifted quotient-remainder shear `R_{pd} = R_d + d * (Q_d mod p)`."""
    qd, rd = divmod(x, d)
    qpd, r_step = divmod(qd, p)
    rpd = rd + d * r_step
    if receipts is not None:
        receipts["p163_lifted_shear_calls"] = receipts.get("p163_lifted_shear_calls", 0) + 1
    return qpd, rpd


def chi4_nat(x: int) -> int:
    r = x & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def build_pulse_owners_and_primes(
    limit: int, receipts: Optional[Dict[str, int]] = None
) -> Tuple[List[int], List[int]]:
    """Deterministic `#016 / #052` integer-division pulse first-owner table up to `limit`."""
    owner_first = [0] * (limit + 1)
    primes: List[int] = []
    ops = 0
    for q in range(2, limit + 1):
        if owner_first[q] == 0:
            owner_first[q] = q
            primes.append(q)
            x = q * q
            while x <= limit:
                if owner_first[x] == 0:
                    owner_first[x] = q
                x += q
                ops += 1
    if receipts is not None:
        receipts["p016_pulse_bank_ops"] = receipts.get("p016_pulse_bank_ops", 0) + max(1, ops + len(primes))
    return owner_first, primes


def plog_and_pexp_nat(q: int, primes: Sequence[int]) -> Tuple[int, int]:
    """Exact primorial index `plog q` and anchor `pexp (plog q)`."""
    k = 0
    prod = 1
    for p in primes:
        if prod * p <= q:
            prod *= p
            k += 1
        else:
            break
    return k, prod


def next_prime_above(z: int, primes: Sequence[int]) -> int:
    for p in primes:
        if p > z:
            return p
    # Fallback deterministic trial division strictly using existing prime bank
    cand = z + 1
    while True:
        lim = isqrt_nat(cand)
        ok = True
        for p in primes:
            if p > lim:
                break
            if cand % p == 0:
                ok = False
                break
        if ok:
            return cand
        cand += 1


def factor_with_primes(n: int, primes: Sequence[int]) -> Tuple[int, int, List[Tuple[int, int]]]:
    """Exact deterministic prime factorization returning `(small_omega, big_omega, [(p, e), ...])`."""
    x = n
    factors: List[Tuple[int, int]] = []
    big_o = 0
    for p in primes:
        if p * p > x:
            break
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            factors.append((p, e))
            big_o += e
    if x > 1:
        factors.append((x, 1))
        big_o += 1
    return len(factors), big_o, factors


def rotor_plus_i_indicator(big_omega: int) -> int:
    """`#146` Quarter-Turn Rotor `R = +i` indicator: `1` iff `big_omega ≡ 1 mod 4`."""
    return 1 if (big_omega & 3) == 1 else 0


def comb_nat(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def g_bonf_odd(d: int, r: int) -> int:
    """Exact closed-form Bonferroni base `G_{d,bonf}(r) = sum_{k=0}^d (-1)^k C(r, k)`."""
    if r == 0:
        return 1
    return -comb_nat(r - 1, d)


def g_triangular_5(r: int) -> int:
    """Standard 1D Triangular Geode `G_5(r)` (used as EFT-OFF baseline vs 2D `p5_2d_diag_m2`)."""
    if r == 0:
        return 15
    return -(comb_nat(r - 1, 3) * (r - 5) * (r - 6)) // 2


def p5_2d_diag_m2(a: int, b: int) -> int:
    """Canonical `#163` non-additive 2D degree-5 champion `P5_2D_diag_m2(a, b)` anchored on `G_{5,bonf}`."""
    r = a + b
    return 9 * g_bonf_odd(5, r) + comb_nat(a, 2) * comb_nat(b, 2) * (r - 5)


def discrete_integer_null_cost(
    weights: Sequence[Fraction],
    caps: Sequence[int],
    target_hits: int,
) -> Fraction:
    """Exact `Burner13` discrete integer marginal staircase `w_p, 3*w_p, 5*w_p, ...`."""
    if target_hits <= 0:
        return Fraction(0)
    heap: List[Tuple[Fraction, int, int]] = []
    for idx, (w, cap) in enumerate(zip(weights, caps)):
        if cap > 0:
            heappush(heap, (w, idx, 1))
    total = Fraction(0)
    taken = 0
    while taken < target_hits and heap:
        cost, idx, k = heappop(heap)
        total += cost
        taken += 1
        if k < caps[idx]:
            heappush(heap, (weights[idx] * (2 * k + 1), idx, k + 1))
    return total


def control_weight(mode: str, small_omega: int, big_omega: int) -> int:
    """Adversarial zero-prime control weight:
    - `physical`: 1 everywhere
    - `deleted`: 0 on primes (big_omega == 1), 1 on composites
    - `double_even`: 0 on odd `small_omega`, 2 on even `small_omega` (parity control)
    - `selberg_lambda`: `1 + (-1)^big_omega` = 2 on even `big_omega`, 0 on odd `big_omega` (True Selberg parity).
    """
    if mode == "physical":
        return 1
    if mode == "deleted":
        return 0 if big_omega == 1 else 1
    if mode == "double_even":
        return 2 if (small_omega % 2 == 0) else 0
    if mode == "selberg_lambda":
        return 2 if (big_omega % 2 == 0) else 0
    raise ValueError(f"Unknown control mode: {mode}")
