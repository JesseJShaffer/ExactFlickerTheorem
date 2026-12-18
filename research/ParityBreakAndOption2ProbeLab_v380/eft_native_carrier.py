#!/usr/bin/env python3
"""
Shared Native EFT Carrier & 4-Track Adversarial Control Library (v3.80-research).

Strictly NFF-LAW-2c clean:
- Zero sympy, zero math.gcd, zero 3-arg pow, zero CSV, zero variable-step slices,
  zero flat lpf/spf lookup tables.
- Pure #016 integer-division pulse bank, #010/#013 (t_wave, r_slot, u_cof, rem)
  coordinate projection, #024/#026 Exact Species (splitFullCount = 2^(omega-1),
  x2AbsorberAmp), #052 disjoint first-owner projection, #163 lifted quotient shear
  R_{pd} = R_d + d * (Q_d mod p), and fixed-parent charts:
    ALL    : bit-unrestricted
    C5     : all prime factors q == 1 (mod 4)
    C3     : all prime factors q == 1 (mod 3)
    R1     : all prime factors q == 1 (mod 12)
    R1_24  : all prime factors q == 1 (mod 24)
"""
from __future__ import annotations

import array
import hashlib
import math
import resource
import time
from fractions import Fraction
from heapq import heappop, heappush
from typing import Callable, Dict, List, Optional, Sequence, Tuple

# Chart bitmasks
BIT_C5 = 1 << 0
BIT_C3 = 1 << 1
BIT_R1 = 1 << 2
BIT_R1_24 = 1 << 3
ALL_CHART_BITS = BIT_C5 | BIT_C3 | BIT_R1 | BIT_R1_24

CHART_SPECS: Dict[str, Tuple[int, int, int, str]] = {
    # chart_id -> (bitmask, step_factor_on_owner_p, mod_base, description)
    "ALL": (0, 2, 1, "All integers"),
    "C5": (BIT_C5, 4, 4, "Gaussian fixed-parent q == 1 mod 4"),
    "C3": (BIT_C3, 6, 3, "Eisenstein fixed-parent q == 1 mod 3"),
    "R1": (BIT_R1, 12, 12, "Klein-4 fixed-parent q == 1 mod 12"),
    "R1_24": (BIT_R1_24, 24, 24, "Order-8 fixed-parent q == 1 mod 24"),
}


def peak_rss_mb() -> float:
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 2)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def ceil_frac(q: Fraction) -> int:
    return -(-q.numerator // q.denominator)


def icbrt_nat(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def iroot_7_19(n: int) -> int:
    """Exact floor(n^(7/19)) satisfying b^19 <= n^7 < (b+1)^19 in pure integer arithmetic."""
    if n <= 0:
        return 0
    target = n ** 7
    b = max(1, int(round(n ** (7.0 / 19.0))))
    while (b + 1) ** 19 <= target:
        b += 1
    while b ** 19 > target:
        b -= 1
    assert b ** 19 <= target < (b + 1) ** 19
    return b


def b_safe_nat(n: int) -> int:
    """Astra's exact safe upper-credit horizon floor(sqrt((N^2 + 2N) / (floor(sqrt(N)) + 1)))."""
    return math.isqrt((n * n + 2 * n) // (math.isqrt(n) + 1))


def chart_accept_prime(chart: str, p: int) -> bool:
    if chart == "ALL":
        return True
    if chart == "C5":
        return p % 4 == 1
    if chart == "C3":
        return p % 3 == 1
    if chart == "R1":
        return p % 12 == 1
    if chart == "R1_24":
        return p % 24 == 1
    raise ValueError(f"Unknown chart: {chart}")


def native_prime_pulse_bank(limit: int, receipts: Optional[Dict[str, int]] = None) -> List[int]:
    """
    Pure #016 / #171 integer-division pulse prime bank through `limit`.
    Zero variable-step slices, zero gcd, zero sympy.
    """
    if limit < 2:
        return []
    composite_marks = bytearray(limit + 1)
    composite_marks[0] = 1
    composite_marks[1] = 1
    q = 2
    pulse_ops = 0
    while q * q <= limit:
        if composite_marks[q] == 0:
            x = q * q
            while x <= limit:
                composite_marks[x] = 1
                x += q
                pulse_ops += 1
        q += 1
    bank = [n for n in range(2, limit + 1) if composite_marks[n] == 0]
    if receipts is not None:
        receipts["p016_pulse_bank_ops"] = receipts.get("p016_pulse_bank_ops", 0) + max(1, pulse_ops + len(bank))
    return bank


def lifted_quotient_shear_163(x: int, d: int, p: int, receipts: Optional[Dict[str, int]] = None) -> Tuple[int, int]:
    """
    Exact #163 lifted quotient-remainder shear:
      Q_d, R_d = divmod(x, d)
      R_{pd} = R_d + d * (Q_d mod p), Q_{pd} = Q_d // p
    """
    qd, rd = divmod(x, d)
    qpd, r_step = divmod(qd, p)
    rpd = rd + d * r_step
    if receipts is not None:
        receipts["p163_lifted_shear_calls"] = receipts.get("p163_lifted_shear_calls", 0) + 1
    return qpd, rpd


def grid_coord_010_013(x: int, anchor: int, d: int, receipts: Optional[Dict[str, int]] = None) -> Tuple[int, int, int, int]:
    """Full #010/#013 4-tuple carrier (t_wave, r_slot, u_cof, rem) satisfying A*t + r = d*u + rem."""
    t_wave, r_slot = divmod(x, anchor)
    u_cof, rem = divmod(x, d)
    if receipts is not None:
        receipts["p010_013_grid_coords"] = receipts.get("p010_013_grid_coords", 0) + 1
    return t_wave, r_slot, u_cof, rem


class ShellProjection:
    """
    Exact multi-chart projection of open Legendre shell I_N = (N^2, N^2 + 2N]
    built strictly by #016 first-incidence integer-division pulses from source bank <= N.
    """

    def __init__(self, n: int, bank: Sequence[int], receipts: Dict[str, int]):
        self.n = n
        self.lo = n * n + 1
        self.hi = n * n + 2 * n
        self.width = 2 * n
        self.bank = [p for p in bank if p <= n]

        size = self.width
        lo = self.lo
        hi = self.hi
        owner_first = array.array("I", [0]) * size
        rem_cof = array.array("Q", range(lo, hi + 1))
        omega_dist = bytearray(size)
        big_om = bytearray(size)
        sqfree = bytearray(b"\x01") * size
        chart_bits = bytearray([ALL_CHART_BITS]) * size

        pulse_strikes = 0
        for p in self.bank:
            u0 = (lo + p - 1) // p
            x = p * u0
            keep_mask = 0
            if p % 4 == 1:
                keep_mask |= BIT_C5
            if p % 3 == 1:
                keep_mask |= BIT_C3
            if p % 12 == 1:
                keep_mask |= BIT_R1
            if p % 24 == 1:
                keep_mask |= BIT_R1_24
            while x <= hi:
                idx = x - lo
                if owner_first[idx] == 0:
                    owner_first[idx] = p
                chart_bits[idx] &= keep_mask
                rc = rem_cof[idx]
                e = 0
                while rc % p == 0:
                    rc //= p
                    e += 1
                rem_cof[idx] = rc
                omega_dist[idx] += 1
                big_om[idx] += e
                if e >= 2:
                    sqfree[idx] = 0
                x += p
                pulse_strikes += 1

        # Residual cofactors > N are guaranteed prime since U = N^2 + 2N < (N + 1)^2
        for idx in range(size):
            rc = rem_cof[idx]
            if rc > 1:
                omega_dist[idx] += 1
                big_om[idx] += 1
                keep_mask = 0
                if rc % 4 == 1:
                    keep_mask |= BIT_C5
                if rc % 3 == 1:
                    keep_mask |= BIT_C3
                if rc % 12 == 1:
                    keep_mask |= BIT_R1
                if rc % 24 == 1:
                    keep_mask |= BIT_R1_24
                chart_bits[idx] &= keep_mask

        self.owner_first = owner_first
        self.omega_dist = omega_dist
        self.big_om = big_om
        self.sqfree = sqfree
        self.chart_bits = chart_bits
        receipts["p052_shell_pulse_strikes"] = receipts.get("p052_shell_pulse_strikes", 0) + max(1, pulse_strikes)
        receipts["p026_exact_species_rows"] = receipts.get("p026_exact_species_rows", 0) + size

    def factor_accept_check(self, x: int, chart: str) -> bool:
        """Direct factor-level check on an address inside this shell."""
        idx = x - self.lo
        bit = CHART_SPECS[chart][0]
        return bit == 0 or bool(self.chart_bits[idx] & bit)

    def extract_carrier(self, chart: str, b_cut: int, require_sqfree: bool = False) -> Dict[str, object]:
        """
        Extract exact carrier statistics, fibers, and all 4 adversarial control measures:
          - physical: weight 1 on every row in quadCarrier(chart, N, b_cut)
          - deleted: weight 0 on primes (owner == 0), weight 1 on composites
          - double_even_omega: weight 0 on odd-omega_dist (distinct prime count), 2 on even-omega_dist
          - selberg_1_plus_lambda: weight 1 + (-1)^big_om = 2 on even big_om (with multiplicity), 0 on odd big_om
        Returns exact integer counts, fibers, and SHA-256 weight-vector digests!
        """
        bit = CHART_SPECS[chart][0]
        owner_first = self.owner_first
        omega_dist = self.omega_dist
        big_om = self.big_om
        sqfree = self.sqfree
        chart_bits = self.chart_bits

        M_real = 0
        pi_real = 0
        C1 = 0
        C2 = 0
        C3 = 0
        Q_pow = 0
        fibers_real: Dict[int, int] = {}
        fibers_del: Dict[int, int] = {}
        fibers_dbl_dist: Dict[int, int] = {}
        fibers_selb: Dict[int, int] = {}

        M_del = 0
        M_dbl_dist = 0
        M_selb = 0

        w_dbl_dist_bytes = bytearray()
        w_selb_bytes = bytearray()
        diff_dbl_vs_selb = 0
        mult_hist: Dict[int, int] = {}
        spectrum_pow2 = True

        for idx in range(self.width):
            if bit != 0 and not (chart_bits[idx] & bit):
                continue
            if require_sqfree and not sqfree[idx]:
                continue
            mf = owner_first[idx]
            if mf != 0 and mf <= b_cut:
                continue

            M_real += 1
            om = omega_dist[idx]
            bom = big_om[idx]
            r = 1 << (om - 1) if om >= 1 else 0
            if r <= 0 or (r & (r - 1)) != 0:
                spectrum_pow2 = False
            mult_hist[r] = mult_hist.get(r, 0) + 1
            C1 += r
            C2 += r * (r - 1) // 2
            C3 += r * (r - 1) * (r - 2) // 6
            if om == 1 and bom >= 2:
                Q_pow += 1

            if mf == 0:
                pi_real += 1
            else:
                fibers_real[mf] = fibers_real.get(mf, 0) + 1
                M_del += 1
                fibers_del[mf] = fibers_del.get(mf, 0) + 1

            w_d = 2 if (om % 2 == 0) else 0
            w_s = 2 if (bom % 2 == 0) else 0
            w_dbl_dist_bytes.append(w_d)
            w_selb_bytes.append(w_s)
            if w_d != w_s:
                diff_dbl_vs_selb += 1

            if w_d:
                M_dbl_dist += w_d
                if mf != 0:
                    fibers_dbl_dist[mf] = fibers_dbl_dist.get(mf, 0) + w_d
            if w_s:
                M_selb += w_s
                if mf != 0:
                    fibers_selb[mf] = fibers_selb.get(mf, 0) + w_s

        bank_active = [p for p in self.bank if b_cut < p <= self.n and chart_accept_prime(chart, p)]
        return {
            "chart": chart,
            "b_cut": b_cut,
            "M_real": M_real,
            "pi_real": pi_real,
            "C1": C1,
            "C2": C2,
            "C3": C3,
            "Q_pow": Q_pow,
            "spectrum_pow2": spectrum_pow2,
            "mult_hist": mult_hist,
            "bank_active": bank_active,
            "fibers_real": fibers_real,
            "M_del": M_del,
            "fibers_del": fibers_del,
            "M_dbl_dist": M_dbl_dist,
            "fibers_dbl_dist": fibers_dbl_dist,
            "M_selb": M_selb,
            "fibers_selb": fibers_selb,
            "w_dbl_dist_sha256": hashlib.sha256(bytes(w_dbl_dist_bytes)).hexdigest(),
            "w_selb_sha256": hashlib.sha256(bytes(w_selb_bytes)).hexdigest(),
            "diff_dbl_vs_selb_rows": diff_dbl_vs_selb,
        }


# ---------------------------------------------------------------------------
# Exact Support Floors (Paley-Zygmund, General Integer, Exact Species Dyadic)
# ---------------------------------------------------------------------------

def pz_floor(c1_lo: int, c2_hi: int) -> int:
    if c1_lo <= 0:
        return 0
    return ceil_frac(Fraction(c1_lo * c1_lo, c1_lo + 2 * c2_hi))


def integer_support_floor(c1_lo: int, c2_hi: int) -> int:
    if c1_lo <= 0:
        return 0
    a = (c1_lo + 2 * c2_hi) // c1_lo
    if a < 1:
        a = 1
    val = Fraction(2 * a * c1_lo - 2 * c2_hi, a * (a + 1))
    return max(0, ceil_frac(val))


def dyadic_species_floor(c1_lo: int, c2_hi: int) -> Tuple[int, int]:
    """
    Exact Species power-of-two support lower bound for splitFullCount in {1, 2, 4, 8, ...}.
    Returns (floor_val, t_param) where a = t, b = 2*t.
    """
    if c1_lo <= 0:
        return 0, 1
    ratio_floor = (c1_lo + 2 * c2_hi) // c1_lo
    t = 1 << (max(1, ratio_floor).bit_length() - 1)
    val = Fraction((3 * t - 1) * c1_lo - 2 * c2_hi, 2 * t * t)
    return max(0, ceil_frac(val)), t


def exact_sqrt_bracket(p: int, shift_bits: int = 20) -> Tuple[Fraction, Fraction]:
    """Outward exact rational bracket [lo, hi] around sqrt(p) via integer sqrt."""
    scale = 1 << shift_bits
    t = math.isqrt(p << (2 * shift_bits))
    lo = Fraction(t, scale)
    hi = Fraction(t, scale) if t * t == (p << (2 * shift_bits)) else Fraction(t + 1, scale)
    return lo, hi


def integer_null_cost(m: int, weights: Sequence[Fraction], caps: Sequence[int]) -> Optional[Fraction]:
    """
    Exact minimum of sum_p w_p * k_p^2 over integer 0 <= k_p <= caps[p] with sum k_p >= m.
    Returns None if sum(caps) < m (exhaustion infeasible!).
    """
    if m <= 0:
        return Fraction(0)
    if sum(caps) < m:
        return None
    heap: List[Tuple[Fraction, int]] = []
    for i, (w, cap) in enumerate(zip(weights, caps)):
        if cap > 0:
            heappush(heap, (w, i))
    used = [0] * len(weights)
    total = Fraction(0)
    for _ in range(m):
        marg, i = heappop(heap)
        total += marg
        used[i] += 1
        if used[i] < caps[i]:
            heappush(heap, ((2 * used[i] + 1) * weights[i], i))
    return total


def verify_omega_vs_big_omega_controls() -> Dict[str, object]:
    """
    Explicitly separates smallOmega (distinct primes) from bigOmega (with multiplicity)
    on {8, 12, 16, 27} plus factor-level acceptance fixtures 1003, 25, 73.
    """
    def factor_counts(n: int) -> Tuple[int, int, List[int]]:
        tmp = n
        d = 2
        primes_seen: List[int] = []
        bom = 0
        while d * d <= tmp:
            if tmp % d == 0:
                primes_seen.append(d)
                while tmp % d == 0:
                    tmp //= d
                    bom += 1
            d += 1
        if tmp > 1:
            primes_seen.append(tmp)
            bom += 1
        return len(primes_seen), bom, primes_seen

    sep_rows = {}
    for x in (8, 12, 16, 27):
        om, bom, ps = factor_counts(x)
        sep_rows[str(x)] = {
            "small_omega": om,
            "big_omega": bom,
            "w_double_even_distinct": 2 if om % 2 == 0 else 0,
            "w_selberg_1_plus_lambda": 2 if bom % 2 == 0 else 0,
            "distinct_from_selberg": (om % 2) != (bom % 2),
        }

    # Factor-level acceptance checks: 1003=17*59, 25=5^2, 73=73
    acc_rows = {}
    for x in (1003, 25, 73):
        _, _, ps = factor_counts(x)
        acc_rows[str(x)] = {
            "prime_factors": ps,
            "x_mod_24": x % 24,
            "C5_accept": all(p % 4 == 1 for p in ps),
            "C3_accept": all(p % 3 == 1 for p in ps),
            "R1_accept": all(p % 12 == 1 for p in ps),
            "R1_24_accept": all(p % 24 == 1 for p in ps),
        }

    assert sep_rows["8"]["distinct_from_selberg"] is False and sep_rows["16"]["distinct_from_selberg"] is True
    assert sep_rows["12"]["distinct_from_selberg"] is True
    assert acc_rows["1003"]["C5_accept"] is False and acc_rows["1003"]["C3_accept"] is False and acc_rows["1003"]["R1_accept"] is False
    assert acc_rows["25"]["x_mod_24"] == 1 and acc_rows["25"]["R1_24_accept"] is False
    assert acc_rows["73"]["R1_24_accept"] is True
    return {"omega_vs_big_omega_fixtures": sep_rows, "factor_acceptance_fixtures": acc_rows}


def make_receipt_row(
    *,
    proposal_id: str,
    status: str,
    carrier_id: str,
    endpoints: Tuple[int, int],
    eligibility: str,
    bound_direction: str,
    exact_num: int,
    exact_den: int,
    signed_slack: float,
    frozen_parameters: Dict[str, object],
    fitted_parameters: Dict[str, object],
    first_failure: Optional[str],
    target_queries: int,
    singleton_cells: int,
    source_entries: int,
    work_units: int,
    elapsed_s: float,
    control_premise_holds: bool,
    control_false_positive: bool,
    weight_vec_sha256: str,
    extra: Optional[Dict[str, object]] = None,
) -> Dict[str, object]:
    valid_statuses = {
        "Certified",
        "Inconclusive",
        "Counterexample",
        "Implementation defect",
        "Inapplicable",
        "Resource limited",
    }
    assert status in valid_statuses, f"Invalid status {status}"
    input_digest = sha256_text(f"{proposal_id}|{carrier_id}|{endpoints}|{eligibility}|{frozen_parameters}")
    row: Dict[str, object] = {
        "proposal_id": proposal_id,
        "status": status,
        "input_digest": input_digest,
        "carrier_id": carrier_id,
        "endpoints": [endpoints[0], endpoints[1]],
        "eligibility": eligibility,
        "bound_direction": bound_direction,
        "exact_num": exact_num,
        "exact_den": exact_den,
        "signed_slack": round(signed_slack, 6),
        "frozen_parameters": frozen_parameters,
        "fitted_parameters": fitted_parameters,
        "first_failure": first_failure,
        "target_queries": target_queries,
        "singleton_cells": singleton_cells,
        "source_entries": source_entries,
        "work_units": work_units,
        "peak_rss_mb": peak_rss_mb(),
        "elapsed_s": round(elapsed_s, 4),
        "control_premise_holds": control_premise_holds,
        "control_false_positive": control_false_positive,
        "weight_vec_sha256": weight_vec_sha256,
    }
    if extra:
        row["extra"] = extra
    return row
