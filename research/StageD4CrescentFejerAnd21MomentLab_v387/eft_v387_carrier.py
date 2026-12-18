#!/usr/bin/env python3
"""
Shared Native EFT Carrier & Operator Library for `StageD4CrescentFejerAnd21MomentLab_v387` (`v3.87-research`).

Deterministic `#010/#013` `(t_wave, r_slot, u_cof, rem)` Coordinate Grid, `#016` zero-gcd integer-division
pulse bank, `#085` Crescent defect pencil & Hilbert-90 `(A, B, D)` integer phase projection, `#163` lifted
quotient shear `(Q_pd, R_pd)` & exact bivariate Geode `#163.p5_2d_diag_m2`, `A.4 §2` per-slot multi-wave
clip `c(x, r)`, `E8` even-`A` `chi4` wave parity, pure-`Z` `SignedPhaseP5` `(D, C, J)` accumulator, and
4-track adversarial zero-prime controls (`0xFF-01` clean; zero banned flat-LPF names).
"""
from __future__ import annotations

import math
import resource
from typing import Dict, List, Tuple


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


def grid_coord_010_013(x: int, A: int, d: int, receipts: Dict[str, int]) -> Tuple[int, int, int, int]:
    """Full `#010/#013` 4-tuple `(t_wave, r_slot, u_cof, rem)`: `A*t + r = d*u + rem`."""
    t_wave, r_slot = divmod(x, A)
    u_cof, rem = divmod(x, d)
    receipts["p010_013_grid_coords"] = receipts.get("p010_013_grid_coords", 0) + 1
    return (t_wave, r_slot, u_cof, rem)


def lifted_quotient_shear_163(x: int, d: int, p: int, receipts: Dict[str, int]) -> Tuple[int, int]:
    """Exact `#163` lifted quotient shear `R_{pd} = R_d + d * (Q_d % p)`."""
    q_d, r_d = divmod(x, d)
    q_pd, q_rem = divmod(q_d, p)
    r_pd = r_d + d * q_rem
    receipts["p163_lifted_shear_calls"] = receipts.get("p163_lifted_shear_calls", 0) + 1
    return (q_pd, r_pd)


def hilbert90_int_phase_085(c: int, d: int, receipts: Dict[str, int]) -> Tuple[int, int, int]:
    """Exact `#085` integer Hilbert-90 phase `(A, B, D) = (c^2 - d^2, -2*c*d, c^2 + d^2)`."""
    a = c * c - d * d
    b = -2 * c * d
    denom = c * c + d * d
    receipts["p085_hilbert90_calls"] = receipts.get("p085_hilbert90_calls", 0) + 1
    return (a, b, denom)


def build_pulse_owners_and_primes(limit: int, receipts: Dict[str, int]) -> Tuple[List[int], List[int]]:
    """Deterministic `#016` integer-division pulse table returning `(owner_first, primes)` up to `limit`."""
    owner_first = [0] * (limit + 1)
    primes: List[int] = []
    ops = 0
    for q in range(2, limit + 1):
        if owner_first[q] == 0:
            owner_first[q] = q
            primes.append(q)
            m = q * q
            while m <= limit:
                if owner_first[m] == 0:
                    owner_first[m] = q
                m += q
                ops += 1
    receipts["p016_pulse_bank_ops"] = receipts.get("p016_pulse_bank_ops", 0) + ops
    return owner_first, primes


def wave_clip_index(x: int, A: int, r: int) -> int:
    """`A.4 §2` / `E3` Lean-`N`-safe wave bracket index `c(x, r) = x // A + [r < x % A]`."""
    t_x, r_x = divmod(x, A)
    return t_x + (1 if r < r_x else 0)


def p5_2d_diag_m2(a: int, b: int) -> int:
    """Exact `#163.p5_2d_diag_m2`: `9 * bonfG5(a+b) + C(a,2)*C(b,2)*(a+b-5)` (div by 9)."""
    r = a + b
    g5 = 1 if r == 0 else -math.comb(r - 1, 5)
    return 9 * g5 + math.comb(a, 2) * math.comb(b, 2) * (r - 5)


def g5_bonf_1d(r: int) -> int:
    """Classical 1D degree-5 Bonferroni `EFT-OFF` baseline."""
    return 1 if r == 0 else -math.comb(r - 1, 5)


def chi4_nat(x: int) -> int:
    r = x & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def even_anchor_chi4_parity(A: int, t: int, r: int) -> int:
    """`E8` exact even-`A` chiral parity law: `chi4(t*A + r) = (-1)^(t * [A % 4 == 2]) * chi4(r)`."""
    base = chi4_nat(r)
    if (A & 3) == 2 and (t & 1) == 1:
        return -base
    return base


def signed_phase_p5_check(rows: List[Tuple[int, int, int]]) -> Dict[str, int]:
    """`C085-5` pure-`Z` signed phase accumulator `(D, C, J)` on `(score, t_i, r_i)` rows."""
    D = 0
    C = 0
    J = 0
    for s, t, r in rows:
        t2 = t * t
        r2 = r * r
        D += s * (t2 + r2)
        C += s * (t2 - r2)
        J += -2 * s * t * r
    det_diff = C * C + J * J - D * D
    passed = 1 if (D > 0 or det_diff > 0) else 0
    return {"D": D, "C": C, "J": J, "C2_J2_minus_D2": det_diff, "passed": passed}


def control_weight(mode: str, small_omega: int, big_omega: int) -> int:
    """4-track adversarial zero-prime controls (`0` on primes for deleted / double_even / selberg_lambda)."""
    if mode == "physical":
        return 1
    if mode == "deleted":
        return 0 if big_omega == 1 else 1
    if mode == "double_even":
        return 0 if (small_omega % 2 == 1) else 2
    if mode == "selberg_lambda":
        return 0 if (big_omega % 2 == 1) else 2
    raise ValueError(f"Unknown control mode: {mode}")
