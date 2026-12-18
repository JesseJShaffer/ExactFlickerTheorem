#!/usr/bin/env python3
"""
Native EFT Shared Carrier for `StageDFourBurnerFrontierLab_v384` (`v3.84-research`).

Strictly NFF-LAW-2c (`--mode eft`) compliant:
- Zero `sympy`, zero `math.gcd`, zero 3-arg `pow`, zero CSV.
- Full `#010` `GridCoord A` + `#013` `WaveShearQuotientWitness` 4-tuple `(t_wave, r_slot, u_cof, rem)`.
- Full `#163` lifted quotient-shear `R_{pd} = R_d + d * (Q_d mod p)` & `p5_2d_diag_m2` (`G_{5,bonf}`).
- Pure `#016` integer-division prime-pulse bank & exact LPF factorization (zero probabilistic oracles).
- Pure integer `fLog` / `pLog` / `pronicFloor` rulers, `nextPrimeAbove`, `#146` Quarter-Turn Rotor (`R = +i`),
  `Burner13` discrete integer `null_cost` staircase, Exact Species Dyadic `2^(omega - 1)` support bound,
  and all 4 adversarial zero-prime controls (`physical`, `deleted`, `double_even`, `selberg_lambda`).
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


def i4rt_nat(n: int) -> int:
    return isqrt_nat(isqrt_nat(n))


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


def next_prime_above(z: int, primes: Sequence[int]) -> int:
    for p in primes:
        if p > z:
            return p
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


def factor_with_lpf(n: int, owner_first: Sequence[int]) -> Tuple[int, int, List[Tuple[int, int]]]:
    """Exact deterministic prime factorization via `#016/#052` LPF table (valid for `n < len(owner_first)`)."""
    x = n
    factors: List[Tuple[int, int]] = []
    big_o = 0
    while x > 1:
        p = owner_first[x]
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        factors.append((p, e))
        big_o += e
    return len(factors), big_o, factors


def factor_with_primes(n: int, primes: Sequence[int]) -> Tuple[int, int, List[Tuple[int, int]]]:
    """Exact deterministic prime factorization using `#016` prime bank up to `sqrt(n)`."""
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


def comb_nat(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def g_bonf_odd(d: int, r: int) -> int:
    """Exact closed-form Bonferroni base `G_{d,bonf}(r) = sum_{k=0}^d (-1)^k C(r, k)`."""
    if r == 0:
        return 1
    return -comb_nat(r - 1, d)


def p5_2d_diag_m2(a: int, b: int) -> int:
    """Canonical `#163` non-additive 2D degree-5 champion `P5_2D_diag_m2(a, b)` anchored on `G_{5,bonf}`."""
    r = a + b
    return 9 * g_bonf_odd(5, r) + comb_nat(a, 2) * comb_nat(b, 2) * (r - 5)


def dyadic_support_floor(c1: int, c2: int) -> Tuple[int, int, int]:
    """Exact Species power-of-two multiplicity (`r in {1, 2, 4, 8, ...}`) lower bound:
    For consecutive powers of two `(a, b) = (2^k, 2^{k+1})`, `(x - a)(x - b) >= 0` on all powers of two,
    giving `M >= ceil(((a + b - 1) * C1 - 2 * C2) / (a * b))`. Returns `(best_floor, best_a, best_b)`."""
    best = 0
    best_a, best_b = 1, 2
    for k in range(0, 12):
        a = 1 << k
        b = 1 << (k + 1)
        num = (a + b - 1) * c1 - 2 * c2
        den = a * b
        if num > 0:
            val = (num + den - 1) // den
            if val > best:
                best = val
                best_a, best_b = a, b
    return best, best_a, best_b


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
    """Adversarial zero-prime control weights (`0` on primes for deleted, parity controls for double_even & selberg)."""
    if mode == "physical":
        return 1
    if mode == "deleted":
        return 0 if big_omega == 1 else 1
    if mode == "double_even":
        return 2 if (small_omega % 2 == 0) else 0
    if mode == "selberg_lambda":
        return 2 if (big_omega % 2 == 0) else 0
    raise ValueError(f"Unknown control mode: {mode}")
