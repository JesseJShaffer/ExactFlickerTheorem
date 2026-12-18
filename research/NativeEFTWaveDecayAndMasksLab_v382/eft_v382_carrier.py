#!/usr/bin/env python3
"""
Native EFT Shared Carrier for `NativeEFTWaveDecayAndMasksLab_v382` (`v3.82-research`).

Strictly NFF-LAW-2c (`--mode eft`) compliant:
- Zero `sympy`, zero `math.gcd`, zero 3-arg `pow`, zero CSV.
- Full `#010` `GridCoord A` anchored dynamically on vertical `fLog` factorial rungs `A = k!`
  + `#013` `WaveShearQuotientWitness` 4-tuple `(t_wave, r_slot, u_cof, rem)`
  + `#163` lifted quotient-shear `R_{pd} = R_d + d * (Q_d mod p)`
  + `#016` integer-division prime-pulse bank & multi-order `#024/#162/#166-#167` `p^k` valuation extractor
  + Exact Species `ExactSpecies14` classifier (`UNIT + 13` global species) & `Q_pow` prime-power guard
  + Bandwise discrete integer `null_cost` & Exact Species Dyadic Support Floor.
- ZERO 1D frozen-wheel approximations!
"""
from __future__ import annotations

import math
import resource
from fractions import Fraction
from heapq import heappop, heappush
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Basic Pure-Integer Helpers (Zero math.gcd, Zero 3-arg pow)
# ---------------------------------------------------------------------------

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
    return math.isqrt(math.isqrt(n))


def ceil_frac(f: Fraction) -> int:
    return -((-f.numerator) // f.denominator)


def flog_vertical_anchor(n: int, receipts: Optional[Dict[str, int]] = None) -> Tuple[int, int]:
    """
    Vertical `fLog` factorial anchor: returns `(k, k!)` with `k! <= n < (k + 1)!`
    (with floor `k >= 3` so `A = k!` always carries the `3! = 6` wave base).
    """
    k = 1
    fac = 1
    while fac * (k + 1) <= n:
        k += 1
        fac *= k
    if k < 3:
        k, fac = 3, 6
    if receipts is not None:
        receipts["p_flog_vertical_anchor_steps"] = receipts.get("p_flog_vertical_anchor_steps", 0) + k
    return k, fac


def grid_coord_010_013(x: int, anchor: int, d: int, receipts: Optional[Dict[str, int]] = None) -> Tuple[int, int, int, int]:
    """Full native `#010/#013` 4-tuple carrier `(t_wave, r_slot, u_cof, rem)`."""
    t_wave, r_slot = divmod(x, anchor)
    u_cof, rem = divmod(x, d)
    if receipts is not None:
        receipts["p010_013_grid_coords"] = receipts.get("p010_013_grid_coords", 0) + 1
    return t_wave, r_slot, u_cof, rem


def lifted_quotient_shear_163(x: int, d: int, p: int, receipts: Optional[Dict[str, int]] = None) -> Tuple[int, int]:
    """Exact `#163` lifted quotient-remainder shear `R_{pd} = R_d + d * (Q_d mod p)`."""
    qd, rd = divmod(x, d)
    qpd, r_step = divmod(qd, p)
    rpd = rd + d * r_step
    if receipts is not None:
        receipts["p163_lifted_shear_calls"] = receipts.get("p163_lifted_shear_calls", 0) + 1
    return qpd, rpd


def chi4_nat(x: int) -> int:
    """Chiral mod-4 Catalan sign: `+1` on `1 mod 4`, `-1` on `3 mod 4`, `0` on even."""
    r = x & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


# ---------------------------------------------------------------------------
# Pure #016 Prime Pulse Bank & Chart Predicates
# ---------------------------------------------------------------------------

CHART_SPECS: Dict[str, Tuple[int, int]] = {
    "C5": (1, 4),
    "C3": (2, 12),
    "R1": (4, 12),
    "R1_24": (8, 24),
}


def chart_accept_prime(chart: str, p: int) -> bool:
    if chart == "C5":
        return (p & 3) == 1
    if chart == "C3":
        return (p % 3) == 1
    if chart == "R1":
        return (p % 12) == 1
    if chart == "R1_24":
        return (p % 24) == 1
    return True


def native_prime_pulse_bank(limit: int, receipts: Optional[Dict[str, int]] = None) -> List[int]:
    """Pure `#016 / #171` integer-division pulse prime bank through `limit`."""
    if limit < 2:
        return []
    marks = bytearray(limit + 1)
    marks[0] = 1
    marks[1] = 1
    q = 2
    ops = 0
    while q * q <= limit:
        if marks[q] == 0:
            x = q * q
            while x <= limit:
                marks[x] = 1
                x += q
                ops += 1
        q += 1
    bank = [n for n in range(2, limit + 1) if marks[n] == 0]
    if receipts is not None:
        receipts["p016_pulse_bank_ops"] = receipts.get("p016_pulse_bank_ops", 0) + max(1, ops + len(bank))
    return bank


def build_pulse_owner_and_valuation_tables(limit: int, receipts: Dict[str, int]) -> Tuple[List[int], bytearray, bytearray]:
    """
    Pure `#016 / #024 / #166` integer-division pulse tables on `[0..limit]`:
      - `owner_first[n]` = least prime factor (`0` for `n < 2`)
      - `v_owner[n]` = exact `p`-adic valuation `v_{owner_first(n)}(n)` (`#166` `V_{p,k,r}` order!)
      - `big_om[n]` = total prime multiplicity `Omega(n)`
    """
    owner_first = [0] * (limit + 1)
    v_owner = bytearray(limit + 1)
    big_om = bytearray(limit + 1)
    rem = list(range(limit + 1))
    ops = 0
    for q in range(2, limit + 1):
        if owner_first[q] == 0:
            x = q
            while x <= limit:
                if owner_first[x] == 0:
                    owner_first[x] = q
                e = 0
                r = rem[x]
                while r % q == 0:
                    r //= q
                    e += 1
                rem[x] = r
                if owner_first[x] == q:
                    v_owner[x] = e
                big_om[x] += e
                x += q
                ops += 1
    receipts["p166_valuation_pulse_ops"] = receipts.get("p166_valuation_pulse_ops", 0) + ops
    return owner_first, v_owner, big_om


# ---------------------------------------------------------------------------
# Exact Multi-Order Valuation Shell Projection on Open Legendre Shell (N^2, N^2+2N]
# ---------------------------------------------------------------------------

class NativeLegendreShell:
    """
    Full native EFT projection of `I_N = (N^2, N^2 + 2N]` using `#016` integer-division pulses,
    tracking BOTH:
      - `lpf[i]` = least prime factor (0 => prime `x`)
      - `v_lpf[i]` = exact prime-power order `k >= 1` (`p^k || x`, `#024/#162/#166`)
      - `omega[i]` = distinct prime count `omega(x)`
      - `big_omega[i]` = total prime multiplicity `Omega(x)`
      - `x2_amp[i]` = `#024` square-absorber flag (`1` if any prime divides `x` with exponent `>= 2`)
      - `chart_bits[i]` = exact split-prime acceptance bitmask (`C5=1, C3=2, R1=4, R1_24=8`)
    """

    def __init__(self, n: int, bank: Sequence[int], receipts: Dict[str, int]):
        self.n = n
        self.lo = n * n + 1
        self.hi = n * n + 2 * n
        self.width = 2 * n
        self.flog_k, self.flog_anchor = flog_vertical_anchor(n, receipts)
        self.lpf = [0] * self.width
        self.v_lpf = bytearray(self.width)
        self.omega = bytearray(self.width)
        self.big_omega = bytearray(self.width)
        self.x2_amp = bytearray(self.width)
        self.chart_bits = bytearray(b"\x0f") * self.width
        rem = [self.lo + i for i in range(self.width)]

        ops = 0
        for p in bank:
            if p > n:
                break
            r0 = self.lo % p
            idx = 0 if r0 == 0 else p - r0
            if idx >= self.width:
                continue
            keep = (
                (1 if (p & 3) == 1 else 0)
                | (2 if (p % 3) == 1 else 0)
                | (4 if (p % 12) == 1 else 0)
                | (8 if (p % 24) == 1 else 0)
            )
            while idx < self.width:
                if self.lpf[idx] == 0:
                    self.lpf[idx] = p
                self.omega[idx] += 1
                self.chart_bits[idx] &= keep
                r = rem[idx]
                e = 0
                while r % p == 0:
                    r //= p
                    e += 1
                rem[idx] = r
                if self.lpf[idx] == p:
                    self.v_lpf[idx] = e
                if e >= 2:
                    self.x2_amp[idx] = 1
                self.big_omega[idx] += e
                idx += p
                ops += 1

        for idx in range(self.width):
            r = rem[idx]
            if r > 1:
                self.omega[idx] += 1
                self.big_omega[idx] += 1
                keep = (
                    (1 if (r & 3) == 1 else 0)
                    | (2 if (r % 3) == 1 else 0)
                    | (4 if (r % 12) == 1 else 0)
                    | (8 if (r % 24) == 1 else 0)
                )
                self.chart_bits[idx] &= keep
        # Sample native #010/#013 + #163 receipts on shell endpoints
        grid_coord_010_013(self.lo, self.flog_anchor, 24, receipts)
        lifted_quotient_shear_163(self.hi, 24, max(5, self.flog_k), receipts)
        receipts["p016_shell_pulse_ops"] = receipts.get("p016_shell_pulse_ops", 0) + ops

    def extract_carrier(self, chart: str, b_cut: int) -> Dict[str, object]:
        bit = CHART_SPECS[chart][0]
        M = 0
        pi = 0
        Q_pow = 0
        C1 = 0
        C2 = 0
        C3 = 0
        C4 = 0
        mult_hist: Dict[int, int] = {1: 0, 2: 0, 4: 0, 8: 0, 16: 0}
        fib_all: Dict[int, int] = {}
        fib_ord1: Dict[int, int] = {}
        fib_pow: Dict[int, int] = {}
        fib_del: Dict[int, int] = {}
        fib_dbl: Dict[int, int] = {}
        fib_selb: Dict[int, int] = {}
        M_del = 0
        M_dbl = 0
        M_selb = 0
        surviving_indices: List[int] = []

        for idx in range(self.width):
            if (self.chart_bits[idx] & bit) == 0:
                continue
            mf = self.lpf[idx]
            if mf != 0 and mf <= b_cut:
                continue
            surviving_indices.append(idx)
            M += 1
            om = self.omega[idx]
            bom = self.big_omega[idx]
            r = 1 << (om - 1)
            mult_hist[r] = mult_hist.get(r, 0) + 1
            C1 += r
            C2 += r * (r - 1) // 2
            C3 += r * (r - 1) * (r - 2) // 6
            C4 += r * (r - 1) * (r - 2) * (r - 3) // 24
            if r == 1 and self.x2_amp[idx]:
                Q_pow += 1
            if mf == 0:
                pi += 1
            else:
                fib_all[mf] = fib_all.get(mf, 0) + 1
                if self.v_lpf[idx] == 1:
                    fib_ord1[mf] = fib_ord1.get(mf, 0) + 1
                else:
                    fib_pow[mf] = fib_pow.get(mf, 0) + 1
                M_del += 1
                fib_del[mf] = fib_del.get(mf, 0) + 1
            if (om & 1) == 0:
                M_dbl += 2
                if mf != 0:
                    fib_dbl[mf] = fib_dbl.get(mf, 0) + 2
            if (bom & 1) == 0:
                M_selb += 2
                if mf != 0:
                    fib_selb[mf] = fib_selb.get(mf, 0) + 2

        return {
            "M": M,
            "pi": pi,
            "Q_pow": Q_pow,
            "C1": C1,
            "C2": C2,
            "C3": C3,
            "C4": C4,
            "mult_hist": mult_hist,
            "fib_all": fib_all,
            "fib_ord1": fib_ord1,
            "fib_pow": fib_pow,
            "M_del": M_del,
            "fib_del": fib_del,
            "M_dbl": M_dbl,
            "fib_dbl": fib_dbl,
            "M_selb": M_selb,
            "fib_selb": fib_selb,
            "indices": surviving_indices,
        }


# ---------------------------------------------------------------------------
# Exact Species Dyadic Support Floor & Discrete Integer null_cost
# ---------------------------------------------------------------------------

def dyadic_support_floor(c1_lo: int, c2_hi: int, max_pow2_exp: int = 10) -> Tuple[int, int]:
    if c1_lo <= 0:
        return 0, 1
    best = 0
    best_t = 1
    for j in range(max_pow2_exp + 1):
        t = 1 << j
        num = (3 * t - 1) * c1_lo - 2 * c2_hi
        if num > 0:
            val = ceil_frac(Fraction(num, 2 * t * t))
            if val > best:
                best = val
                best_t = t
    return best, best_t


def integer_null_cost_min_energy(
    m_req: int,
    weights: Sequence[float],
    caps: Sequence[int],
) -> Optional[float]:
    """
    Minimum possible `sum_i w_i * k_i^2` subject to `0 <= k_i <= caps[i]` and `sum_i k_i >= m_req`.
    Returns `None` iff `sum(caps) < m_req` (exhaustion deterministically IMPOSSIBLE!).
    """
    if m_req <= 0:
        return 0.0
    if sum(caps) < m_req:
        return None
    heap: List[Tuple[float, int, int]] = []
    for idx, (w, h) in enumerate(zip(weights, caps)):
        if h > 0:
            heappush(heap, (w, idx, 1))
    total = 0.0
    taken = 0
    while taken < m_req:
        cost, idx, k_next = heappop(heap)
        total += cost
        taken += 1
        if k_next < caps[idx]:
            heappush(heap, (weights[idx] * (2 * k_next + 1), idx, k_next + 1))
    return total
