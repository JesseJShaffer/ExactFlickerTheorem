#!/usr/bin/env python3
"""
Run 8.2 Worker 1 (R8.2-W1): Second-Witness Formulations Updated for the Second Composite
(CC Bilateral bothComposite & R_3 Multi-Factor Nested Return) across:
  - 2 * 13# = 60,060 + {0, 2, 4, 6, 8, 10}
  - (6!)^2 = 518,400 + {0, 2, 4, 6, 8, 10}

Strictly obeys NFF-LAW-1..NFF-LAW-2c:
  - Pure integer-division #020 b_pulse / tdmSquareOnsetFactor / tdmEndpointPulse
  - Live Wave-0 ([0, 720)) -> Wave-t RASTER propagation storing (d_lpf, u_cof, rem)
    keyed by (t_wave, r_slot) inside per-wave dictionaries (zero flat [0..max_n] tables)
  - Manual binary exponentiation modular inverse via Euler totient phi(p^e) - 1
    (zero 3-arg pow, zero library/Euclidean divisor loops)
  - Coprimality and primitiveRows verified purely via prime divisor supports
  - Read-only ingestion of Run 8.1 W2 baseline from receipt_r8_1_w2.json
  - Built-in two-pass NFF-LAW-2c AST + regex self-audit over the 4 owned W1 files
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


# ---------------------------------------------------------------------------
# Receipt Counters (NFF-LAW-1 / NFF-LAW-2c)
# ---------------------------------------------------------------------------


class NativeOperatorReceipts:
    def __init__(self) -> None:
        self.wave_shear_live_carrier_checks: int = 0
        self.omc_offdiag_census_checks: int = 0
        self.bilateral_cc_second_composite_checks: int = 0
        self.nested_r3_second_composite_return_checks: int = 0
        self.odd_factor_wave_sum_checks: int = 0
        self.disjoint_lpf_gpf_cc_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return {
            "wave_shear_live_carrier_checks": self.wave_shear_live_carrier_checks,
            "omc_offdiag_census_checks": self.omc_offdiag_census_checks,
            "bilateral_cc_second_composite_checks": self.bilateral_cc_second_composite_checks,
            "nested_r3_second_composite_return_checks": self.nested_r3_second_composite_return_checks,
            "odd_factor_wave_sum_checks": self.odd_factor_wave_sum_checks,
            "disjoint_lpf_gpf_cc_checks": self.disjoint_lpf_gpf_cc_checks,
        }


# ---------------------------------------------------------------------------
# #010, #013, #016, #020, #131, F37 Core Pure-Integer Primitives
# ---------------------------------------------------------------------------


ANCHOR_A = 720
MAX_TARGET_E = 518410


def b_pulse(q: int, x: int) -> int:
    """#016/#020 integer-division divisibility pulse: 1 iff q | x, else 0."""
    return (x // q) - ((x - 1) // q)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """#020 tdmSquareOnsetFactor(q, n): 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(cut: int, n_val: int, primes_le_cut: List[int]) -> int:
    """#020 tdmEndpointPulse(cut, n): 1 iff prime (for 2 <= n < (cut+1)^2)."""
    if n_val < 2:
        return 0
    for q in primes_le_cut:
        if q > cut or q * q > n_val:
            break
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def generate_square_cutoff_primes(limit: int) -> List[int]:
    """Generate primes <= limit purely via #020 tdmSquareOnsetFactor."""
    primes: List[int] = []
    for n_val in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n_val), n_val, primes) == 1:
            primes.append(n_val)
    return primes


def manual_mod_pow(base: int, exp: int, mod: int) -> int:
    """Manual binary exponentiation (no 3-arg pow)."""
    if mod == 1:
        return 0
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def prime_power_period_and_inv(anchor: int, p: int, e: int) -> Tuple[int, int, int]:
    """
    For prime p and prime power m = p^e:
      g = p^{min(v_p(anchor), e)}, T = m // g, and (anchor // g)^{-1} mod T
      using Euler totient exp = (T // p) * (p - 1) - 1 (zero Euclidean loop, zero 3-arg pow).
    """
    m = p ** e
    v_a = 0
    tmp = anchor
    while tmp % p == 0:
        tmp //= p
        v_a += 1
    e_g = v_a if v_a < e else e
    g = p ** e_g
    period_t = m // g
    if period_t == 1:
        return g, 1, 0
    a_red = anchor // g
    phi_minus_one = (period_t // p) * (p - 1) - 1
    inv_a = manual_mod_pow(a_red, phi_minus_one, period_t)
    assert (a_red * inv_a) % period_t == 1
    return g, period_t, inv_a


def lower_wave_phase(anchor: int, p: int, e: int, r_slot: int) -> int:
    g, period_t, inv_a = prime_power_period_and_inv(anchor, p, e)
    assert r_slot % g == 0
    if period_t == 1:
        return 0
    return ((-(r_slot // g)) * inv_a) % period_t


def verify_wave_shear_witness(
    anchor: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """Verify #013 WaveShearQuotientWitness equality A*t_wave + r_slot == d*u_cof + rem."""
    assert 1 <= anchor
    assert 1 <= d
    assert 0 <= r_slot < anchor
    assert 0 <= rem < d
    assert anchor * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1


def endpoint_sum_from_to(a: int, b: int) -> int:
    """#131 endpointSumFromTo S(a, b) = sum_{i=a}^b i = (b - a + 1) * (a + b) // 2."""
    if b < a:
        return 0
    return ((b - a + 1) * (a + b)) // 2


def signed_wave(a: int, b: int) -> int:
    """SignedWaveSum.signedWave a b = b^2 - a^2."""
    return b * b - a * a


# ---------------------------------------------------------------------------
# Wave-0 -> Wave-t RASTER Carrier (A = 720, [0, 518410])
# ---------------------------------------------------------------------------


class WaveRasterCarrier:
    """
    Propagates Wave-0 [0, 720) -> Wave-t [720*t, 720*(t+1)) across t = 0..720
    using #020 b_pulse and F37 lowerWavePhase, storing composite records
    (d_lpf, u_cof, rem) keyed by (t_wave, r_slot) inside per-wave dictionaries.
    """

    def __init__(self, anchor: int, max_n: int, receipts: NativeOperatorReceipts) -> None:
        self.anchor = anchor
        self.max_n = max_n
        self.t_max = max_n // anchor
        self.cut_primes = generate_square_cutoff_primes(math.isqrt(max_n))
        self.wave0_odd_slots = [r for r in range(1, anchor, 2)]
        self.wave0_coprime_slots = [
            r
            for r in self.wave0_odd_slots
            if b_pulse(2, r) == 0 and b_pulse(3, r) == 0 and b_pulse(5, r) == 0
        ]
        self.wave_composites: List[Dict[int, Tuple[int, int, int]]] = [
            {} for _ in range(self.t_max + 1)
        ]
        self._propagate(receipts)

    def _propagate(self, receipts: NativeOperatorReceipts) -> None:
        a = self.anchor
        max_n = self.max_n
        for r_slot in self.wave0_odd_slots:
            if b_pulse(3, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if 9 <= x:
                        assert b_pulse(3, x) == 1
                        u_cof = x // 3
                        verify_wave_shear_witness(a, t_w, r_slot, 3, u_cof, 0, receipts)
                        self.wave_composites[t_w][r_slot] = (3, u_cof, 0)
            elif b_pulse(5, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if 25 <= x:
                        assert b_pulse(5, x) == 1
                        u_cof = x // 5
                        verify_wave_shear_witness(a, t_w, r_slot, 5, u_cof, 0, receipts)
                        self.wave_composites[t_w][r_slot] = (5, u_cof, 0)

        for q in self.cut_primes:
            if q <= 5:
                continue
            q_sq = q * q
            stride_a_q = a * q
            for r_slot in self.wave0_coprime_slots:
                beta = lower_wave_phase(a, q, 1, r_slot)
                x0 = a * beta + r_slot
                if x0 < q_sq:
                    k_step = (q_sq - x0 + stride_a_q - 1) // stride_a_q
                    t_w = beta + k_step * q
                else:
                    t_w = beta
                wave_comp = self.wave_composites
                while t_w <= self.t_max:
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if r_slot not in wave_comp[t_w]:
                        assert b_pulse(q, x) == 1
                        u_cof = x // q
                        verify_wave_shear_witness(a, t_w, r_slot, q, u_cof, 0, receipts)
                        wave_comp[t_w][r_slot] = (q, u_cof, 0)
                    t_w += q

    def slot_record(self, x: int) -> Optional[Tuple[int, int, int]]:
        return self.wave_composites[x // self.anchor].get(x % self.anchor)

    def is_odd_prime(self, x: int) -> bool:
        if x < 3 or (x & 1) == 0:
            return False
        return (x % self.anchor) not in self.wave_composites[x // self.anchor]

    def factor_exponents_odd(self, x: int) -> Dict[int, int]:
        """Factor odd x >= 3 purely by hopping along Wave-t RASTER composite records."""
        exps: Dict[int, int] = {}
        cur = x
        a = self.anchor
        w_comp = self.wave_composites
        while cur > 1:
            rec = w_comp[cur // a].get(cur % a)
            if rec is None:
                exps[cur] = exps.get(cur, 0) + 1
                break
            q, u_cof, _ = rec
            exps[q] = exps.get(q, 0) + 1
            cur = u_cof
        return exps

    def factor_support_any(self, n_val: int) -> Set[int]:
        """Prime support of any integer 1 <= n_val <= max_n using 2-stripping + RASTER."""
        supp: Set[int] = set()
        cur = n_val
        if (cur & 1) == 0:
            supp.add(2)
            while (cur & 1) == 0:
                cur >>= 1
        if cur > 1:
            supp.update(self.factor_exponents_odd(cur).keys())
        return supp


# ---------------------------------------------------------------------------
# Canonical ExactSpecies14 & Square Procession Helpers
# ---------------------------------------------------------------------------


def classify_5tuple(k: int, j: int, j0: int, ell: int, s: int, b_depth: int) -> str:
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        if j == 1:
            return "SQ_A" if b_depth == 1 else "SQ_B"
        return "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C_A"
            return "SQ_A_C_A" if b_depth == 1 else "SQ_B_C_A"
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def indexed_rsc5_and_species(exps: Dict[int, int]) -> Tuple[str, int, int]:
    """Compute canonical ExactSpecies14 (with B = sum sqExp), Omega, and GPF."""
    k = 0
    j = 0
    ell = 0
    s = 0
    b_depth = 0
    omega = 0
    gpf = 1
    for p, e in exps.items():
        if p > gpf:
            gpf = p
        omega += e
        if e == 1:
            k += 1
        elif (e & 1) == 0:
            j += 1
            b_depth += e // 2
        else:
            ell += 1
            b_val = (e - 3) // 2
            b_depth += b_val
            if b_val > 0:
                j += 1
                s += 1
    j0 = j - s
    sp = classify_5tuple(k, j, j0, ell, s, b_depth)
    return sp, omega, gpf


def square_procession_pair_from_exps(n_val: int, exps: Dict[int, int]) -> Tuple[int, int]:
    """Exact (squareYV4 n, squareZV4 n) from prime-power support."""
    root = math.isqrt(n_val)
    divs = [1]
    for p, e in exps.items():
        nxt: List[int] = []
        p_pow = 1
        for _ in range(e + 1):
            for d in divs:
                val = d * p_pow
                if val <= root:
                    nxt.append(val)
            p_pow *= p
        divs = nxt
    sq_y = max(divs)
    return sq_y, n_val // sq_y


def classify_even_mod12(target_e: int) -> str:
    return {0: "E00", 2: "E02", 4: "E04", 6: "E06", 8: "E08", 10: "E10"}[target_e % 12]


# ---------------------------------------------------------------------------
# Fast Exact Bitmask Donor Engine (100% RASTER-derived, O(1) word-shift &)
# ---------------------------------------------------------------------------


class ExactBitmaskDonorEngine:
    """
    Encodes all odd primes in [3, max_n] as a Python int bitmask derived strictly
    from WaveRasterCarrier.is_odd_prime, enabling exact O(1) bit-shift evaluation
    of SemiprimeWitnessReturn.donors(F) and bank(centers) across 10^5+ centers.
    """

    def __init__(self, raster: WaveRasterCarrier) -> None:
        max_odd = raster.max_n if (raster.max_n & 1) == 1 else raster.max_n - 1
        self.k_max = (max_odd - 3) // 2
        prime_mask = 0
        rev_mask = 0
        prefix_pi_odd: List[int] = [0] * (self.k_max + 2)
        running_pi = 0
        # Build prime bitmask purely from RASTER composite absence
        for k in range(self.k_max + 1):
            x = 3 + 2 * k
            if raster.is_odd_prime(x):
                prime_mask |= 1 << k
                rev_mask |= 1 << (self.k_max - k)
                running_pi += 1
            prefix_pi_odd[k + 1] = running_pi
        self.prime_mask = prime_mask
        self.rev_mask = rev_mask
        self.prefix_pi_odd = prefix_pi_odd
        self._donor_cache: Dict[int, int] = {}

    def pi_up_to(self, n_bound: int) -> int:
        """Exact pi(n_bound) = #{2 <= p <= n_bound : p prime} from RASTER."""
        if n_bound < 2:
            return 0
        if n_bound == 2:
            return 1
        max_odd = n_bound if (n_bound & 1) == 1 else n_bound - 1
        k_idx = (max_odd - 3) // 2
        return 1 + self.prefix_pi_odd[k_idx + 1]

    def donors_mask(self, f_even: int) -> int:
        """Exact bitmask of SemiprimeWitnessReturn.donors(A, F) over odd indices."""
        cached = self._donor_cache.get(f_even)
        if cached is not None:
            return cached
        if f_even < 6:
            self._donor_cache[f_even] = 0
            return 0
        m_f = f_even >> 1
        shift = self.k_max - (m_f - 3)
        mask = self.prime_mask & (self.rev_mask >> shift)
        self._donor_cache[f_even] = mask
        return mask

    def prime_count_up_to_half(self, m_mid: int) -> int:
        """Count of odd primes in [3, m_mid - 1]."""
        if m_mid <= 3:
            return 0
        return self.pi_up_to(m_mid - 1) - 1


def verify_donors_mask_sample(
    f_even: int,
    mask: int,
    raster: WaveRasterCarrier,
) -> None:
    """Spot-check exact equivalence of bitmask donors(F) against direct RASTER loop."""
    direct_count = 0
    for x in range(3, f_even, 2):
        if raster.is_odd_prime(x) and raster.is_odd_prime(f_even - x):
            k = (x - 3) >> 1
            assert (mask >> k) & 1 == 1
            direct_count += 1
    assert mask.bit_count() == direct_count


# ---------------------------------------------------------------------------
# Read-Only Ingestion of Run 8.1 W2 Baseline (receipt_r8_1_w2.json)
# ---------------------------------------------------------------------------


def load_r8_1_w2_baseline_readonly(lab_r8_1_dir: Path) -> Dict[int, Dict[str, Any]]:
    receipt_path = lab_r8_1_dir / "receipt_r8_1_w2.json"
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    by_target: Dict[int, Dict[str, Any]] = {}
    for row in data["omc_and_flicker_targets"]:
        by_target[row["E"]] = {
            "E": row["E"],
            "rail": row["rail"],
            "subhalf_6card": row["subhalf_6card"],
            "full_carrier_6card": row["full_carrier_6card"],
            "disjoint_lpf_gpf_and_107": row["disjoint_lpf_gpf_and_107"],
        }
    return by_target


# ---------------------------------------------------------------------------
# Core Analysis per Target E = 2M
# ---------------------------------------------------------------------------


def analyze_target_second_composite(
    target_e: int,
    raster: WaveRasterCarrier,
    donor_engine: ExactBitmaskDonorEngine,
    r8_1_row: Dict[str, Any],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    m_mid = target_e // 2
    sqrt_e = math.isqrt(target_e)
    rail = classify_even_mod12(target_e)
    supp_2m = raster.factor_support_any(target_e)
    omega_2m = len(supp_2m)
    pi_2m_minus_2 = donor_engine.pi_up_to(2 * m_mid - 2)
    m_is_prime = (m_mid & 1) == 1 and raster.is_odd_prime(m_mid)

    # Full W_off(E) and W_sub(E) bitmasks
    w_all_mask = donor_engine.donors_mask(target_e)
    max_off_k = ((m_mid - 1 if (m_mid & 1) == 0 else m_mid - 2) - 3) // 2
    off_mask_filter = (1 << (max_off_k + 1)) - 1
    w_off_mask = w_all_mask & off_mask_filter

    a_subhalf_start = m_mid // 2 + 1
    if (a_subhalf_start & 1) == 0:
        a_subhalf_start += 1
    sub_start_k = (a_subhalf_start - 3) // 2
    sub_mask_filter = off_mask_filter ^ ((1 << sub_start_k) - 1)
    w_sub_mask = w_off_mask & sub_mask_filter

    # Spot-check bitmask donors(E) on first 2 targets or small centers
    if target_e in (60060, 60062):
        verify_donors_mask_sample(target_e, w_all_mask, raster)

    # -----------------------------------------------------------------------
    # Part 1: Full Off-Diagonal Census, OMC 6-Card, and CC (bothComposite M)
    # -----------------------------------------------------------------------
    prim_rows_card = 0
    prim_p_low = 0
    prim_p_up = 0
    prim_w_pa = 0
    prim_a_miss = 0
    prim_cc_card = 0

    full_odd_win_card = 0
    full_odd_p_low = 0
    full_odd_p_up = 0
    full_odd_w_pa = 0
    full_odd_a_miss = 0
    full_odd_cc_card = 0

    sub_win_card = 0
    sub_p_low = 0
    sub_p_up = 0
    sub_w_pa = 0
    sub_a_miss = 0
    sub_cc_card = 0

    # CC (bothComposite M) decomposition structures
    cc_omega_class: Dict[str, int] = Counter()
    cc_lpf_pair_slices: Dict[Tuple[int, int], int] = Counter()
    cc_qs_pair_fibers: Dict[Tuple[int, int], int] = Counter()
    cc_gpf_lo_gt_sqrt = 0
    cc_gpf_hi_gt_sqrt = 0
    cc_gpf_both_gt_sqrt = 0
    cc_gpf_either_gt_sqrt = 0

    cc_subhalf_count = 0
    cc_f_minus_returns = 0
    cc_f_plus_returns = 0
    cc_either_returns = 0
    cc_2_2_count = 0
    cc_2_2_direct_factor_returns = 0
    cc_2_2_either_returns = 0

    cc_dual_centers: Set[int] = set()
    cc_subhalf_dual_centers: Set[int] = set()
    cc_2_2_centers: Set[int] = set()

    # Role-A subHalf (R_1, R_2, R_3) nested witness structures
    r1_count = 0
    r2_count = 0
    r3_count = 0
    r3_u_omega2 = 0
    r3_u_omega_ge3 = 0

    r2_centers: Set[int] = set()
    r3_outer_centers: Set[int] = set()
    r3_inner_f2_centers: Set[int] = set()
    r3_bal_centers: Set[int] = set()
    r3_rec_peel_centers: Set[int] = set()

    r2_f1_returns = 0
    r2_direct_factor_returns = 0
    r3_f1_outer_returns = 0
    r3_f2_inner_returns = 0
    r3_bal_returns = 0
    r3_any_returns = 0

    r3_f2_le_2sqrt_e_over_d = 0
    r3_f2_gt_2sqrt_e_over_d = 0
    r3_f2_max_ratio_e_half = 0.0
    r3_f2_max_ratio_2sqrt_ed = 0.0
    r3_f2_universal_bounds_exc = 0
    r3_id10_11_checked = 0
    r3_id10_11_exc = 0
    r3_triprimes_for_id12: List[Tuple[int, Tuple[int, int, int]]] = []

    anchor = raster.anchor
    w_comp = raster.wave_composites

    for a in range(3, m_mid, 2):
        u = target_e - a
        rec_a = w_comp[a // anchor].get(a % anchor)
        rec_u = w_comp[u // anchor].get(u % anchor)
        is_p_a = rec_a is None
        is_p_u = rec_u is None

        full_odd_win_card += 1
        if is_p_a:
            full_odd_p_low += 1
        if is_p_u:
            full_odd_p_up += 1
        if is_p_a and is_p_u:
            full_odd_w_pa += 1
        elif is_p_a and not is_p_u:
            full_odd_a_miss += 1
        elif not is_p_a and not is_p_u:
            full_odd_cc_card += 1

        if a >= a_subhalf_start:
            sub_win_card += 1
            if is_p_a:
                sub_p_low += 1
            if is_p_u:
                sub_p_up += 1
            if is_p_a and is_p_u:
                sub_w_pa += 1
            elif is_p_a and not is_p_u:
                sub_a_miss += 1
            elif not is_p_a and not is_p_u:
                sub_cc_card += 1

        # Determine prime supports cleanly via RASTER (zero gcd)
        exps_a = {a: 1} if is_p_a else raster.factor_exponents_odd(a)
        exps_u = {u: 1} if is_p_u else raster.factor_exponents_odd(u)
        supp_a = set(exps_a.keys())
        supp_u = set(exps_u.keys())
        is_prim = supp_a.isdisjoint(supp_2m)
        if is_prim:
            # Verify symmetric coprimality on 2M - a
            assert supp_u.isdisjoint(supp_2m)
            assert supp_a.isdisjoint(supp_u)
            prim_rows_card += 1
            if is_p_a:
                prim_p_low += 1
            if is_p_u:
                prim_p_up += 1
            if is_p_a and is_p_u:
                prim_w_pa += 1
            elif is_p_a and not is_p_u:
                prim_a_miss += 1
            elif not is_p_a and not is_p_u:
                # ---------------------------------------------------------------
                # Bilateral Second-Composite CC = bothComposite M row
                # ---------------------------------------------------------------
                prim_cc_card += 1
                if a >= a_subhalf_start:
                    cc_subhalf_count += 1
                assert rec_a is not None and rec_u is not None
                d1, u1, rem1 = rec_a
                d2, u2, rem2 = rec_u
                verify_wave_shear_witness(anchor, a // anchor, a % anchor, d1, u1, rem1, receipts)
                verify_wave_shear_witness(anchor, u // anchor, u % anchor, d2, u2, rem2, receipts)

                # Disjointness via prime support (zero gcd)
                assert d1 != d2
                assert d1 in supp_a and d2 in supp_u
                assert d1 not in supp_u and d2 not in supp_a

                _, omega_lo, gpf_lo = indexed_rsc5_and_species(exps_a)
                _, omega_hi, gpf_hi = indexed_rsc5_and_species(exps_u)
                assert omega_lo >= 2 and omega_hi >= 2
                m1_cof = a // gpf_lo
                m2_cof = u // gpf_hi

                cc_lpf_pair_slices[(d1, d2)] += 1
                cc_qs_pair_fibers[(m1_cof, m2_cof)] += 1
                receipts.disjoint_lpf_gpf_cc_checks += 1

                lo_gt = gpf_lo > sqrt_e
                hi_gt = gpf_hi > sqrt_e
                if lo_gt:
                    cc_gpf_lo_gt_sqrt += 1
                if hi_gt:
                    cc_gpf_hi_gt_sqrt += 1
                if lo_gt and hi_gt:
                    cc_gpf_both_gt_sqrt += 1
                if lo_gt or hi_gt:
                    cc_gpf_either_gt_sqrt += 1

                cls_lo = "2" if omega_lo == 2 else "ge3"
                cls_hi = "2" if omega_hi == 2 else "ge3"
                cc_omega_class[f"({cls_lo},{cls_hi})"] += 1

                # SemiprimeWitnessPacking.odd_factor_coordinates + Wave-Sum #2/#9 on BOTH arms
                assert (d1 & 1) == 1 and (u1 & 1) == 1 and d1 <= u1
                assert (d2 & 1) == 1 and (u2 & 1) == 1 and d2 <= u2
                c_minus = (d1 + u1) >> 1
                d_minus = (u1 - d1) >> 1
                c_plus = (d2 + u2) >> 1
                d_plus = (u2 - d2) >> 1

                assert c_minus - d_minus == d1 and c_minus + d_minus == u1
                assert c_plus - d_plus == d2 and c_plus + d_plus == u2
                assert c_minus * c_minus - d_minus * d_minus == a
                assert c_plus * c_plus - d_plus * d_plus == u
                assert signed_wave(d_minus, c_minus) == a
                assert signed_wave(d_plus, c_plus) == u
                assert 2 * endpoint_sum_from_to(d_minus, c_minus) - (d_minus + c_minus) == a
                assert 2 * endpoint_sum_from_to(d_plus, c_plus) - (d_plus + c_plus) == u
                receipts.odd_factor_wave_sum_checks += 2

                f_minus = d1 + u1
                f_plus = d2 + u2
                assert 2 * c_minus == f_minus <= a < m_mid
                assert 2 * c_plus == f_plus <= m_mid and f_plus <= u

                cc_dual_centers.add(f_minus)
                cc_dual_centers.add(f_plus)
                if a >= a_subhalf_start:
                    cc_subhalf_dual_centers.add(f_minus)
                    cc_subhalf_dual_centers.add(f_plus)

                mask_fm = donor_engine.donors_mask(f_minus)
                mask_fp = donor_engine.donors_mask(f_plus)
                hit_fm = (mask_fm & w_off_mask) != 0
                hit_fp = (mask_fp & w_off_mask) != 0
                if hit_fm:
                    cc_f_minus_returns += 1
                if hit_fp:
                    cc_f_plus_returns += 1
                if hit_fm or hit_fp:
                    cc_either_returns += 1

                if omega_lo == 2 and omega_hi == 2:
                    cc_2_2_count += 1
                    cc_2_2_centers.add(f_minus)
                    cc_2_2_centers.add(f_plus)
                    if hit_fm or hit_fp:
                        cc_2_2_either_returns += 1
                    # Direct factor return check on (2,2): any of {d1, u1, d2, u2} in W_off(E)
                    dir_hit = False
                    for fac in (d1, u1, d2, u2):
                        if fac < m_mid:
                            if ((w_off_mask >> ((fac - 3) >> 1)) & 1) == 1:
                                dir_hit = True
                                break
                        elif target_e - fac < m_mid:
                            if ((w_off_mask >> (((target_e - fac) - 3) >> 1)) & 1) == 1:
                                dir_hit = True
                                break
                    if dir_hit:
                        cc_2_2_direct_factor_returns += 1

                receipts.bilateral_cc_second_composite_checks += 1

        # -------------------------------------------------------------------
        # Part 2: Role-A Sub-Half Upper Composites (R_1, R_2, R_3 Nested Return)
        # -------------------------------------------------------------------
        if a >= a_subhalf_start and is_p_a:
            p_lo = a
            if is_p_u:
                r1_count += 1
            else:
                assert rec_u is not None
                d_out, u_cof, rem_u = rec_u
                verify_wave_shear_witness(anchor, u // anchor, u % anchor, d_out, u_cof, rem_u, receipts)
                assert 3 <= d_out <= u_cof and d_out * u_cof == u

                # Outer witness center F_1 = d_out + u_cof & shift_from_witness
                f1_outer = d_out + u_cof
                assert 2 * f1_outer <= target_e
                assert 3 * f1_outer <= target_e + 6
                assert target_e - f1_outer == p_lo + (d_out - 1) * (u_cof - 1) - 1

                # Verify odd_factor_coordinates + Identity #9 on outer split
                c_out = (d_out + u_cof) >> 1
                d_gap_out = (u_cof - d_out) >> 1
                assert c_out * c_out - d_gap_out * d_gap_out == u
                assert 2 * endpoint_sum_from_to(d_gap_out, c_out) - u_cof == u
                receipts.odd_factor_wave_sum_checks += 1

                _, omega_u, _ = indexed_rsc5_and_species(exps_u)
                if omega_u == 2:
                    r2_count += 1
                    r2_centers.add(f1_outer)
                    m_f1 = donor_engine.donors_mask(f1_outer)
                    if (m_f1 & w_off_mask) != 0:
                        r2_f1_returns += 1
                    # Verify SemiprimeWitnessReturn.factors_are_donors
                    assert ((m_f1 >> ((d_out - 3) >> 1)) & 1) == 1
                    assert ((m_f1 >> ((u_cof - 3) >> 1)) & 1) == 1
                    # Direct factor return
                    dir_r2 = ((w_off_mask >> ((d_out - 3) >> 1)) & 1) == 1
                    if not dir_r2:
                        if u_cof < m_mid:
                            dir_r2 = ((w_off_mask >> ((u_cof - 3) >> 1)) & 1) == 1
                        elif target_e - u_cof < m_mid:
                            dir_r2 = ((w_off_mask >> (((target_e - u_cof) - 3) >> 1)) & 1) == 1
                    if dir_r2:
                        r2_direct_factor_returns += 1
                else:
                    # Nested Second-Composite Witness on R_3 (u_cof composite)
                    assert omega_u >= 3
                    r3_count += 1
                    r3_outer_centers.add(f1_outer)

                    rec_ucof = raster.slot_record(u_cof)
                    assert rec_ucof is not None
                    v1, v2, rem_v = rec_ucof
                    verify_wave_shear_witness(
                        anchor, u_cof // anchor, u_cof % anchor, v1, v2, rem_v, receipts
                    )
                    assert d_out <= v1 <= v2 and v1 * v2 == u_cof

                    # Inner second-composite witness center F_2 = v1 + v2
                    f2_inner = v1 + v2
                    r3_inner_f2_centers.add(f2_inner)

                    # Universal zero-exception bounds on F_2 (v1, v2 >= 3 odd):
                    # 1. (v1-2)(v2-2) >= 1 => 2*F_2 <= u_cof + 3; (v1-3)(v2-3) >= 0 => 3*F_2 <= u_cof + 9
                    # 2. Monotonicity on v1 >= d_out => d_out * F_2 <= u_cof + d_out^2
                    if not (
                        2 * f2_inner <= u_cof + 3
                        and 3 * f2_inner <= u_cof + 9
                        and d_out * f2_inner <= u_cof + d_out * d_out
                        and f2_inner <= m_mid
                    ):
                        r3_f2_universal_bounds_exc += 1

                    ratio_ehalf = f2_inner / m_mid
                    if ratio_ehalf > r3_f2_max_ratio_e_half:
                        r3_f2_max_ratio_e_half = ratio_ehalf
                    bound_2sqrt_ed = 2.0 * math.sqrt(target_e / d_out)
                    ratio_2sqrt = f2_inner / bound_2sqrt_ed
                    if ratio_2sqrt > r3_f2_max_ratio_2sqrt_ed:
                        r3_f2_max_ratio_2sqrt_ed = ratio_2sqrt
                    if f2_inner <= bound_2sqrt_ed:
                        r3_f2_le_2sqrt_e_over_d += 1
                    else:
                        r3_f2_gt_2sqrt_e_over_d += 1

                    # Identity #9 on inner split (v1, v2)
                    c_in = (v1 + v2) >> 1
                    d_gap_in = (v2 - v1) >> 1
                    assert c_in * c_in - d_gap_in * d_gap_in == u_cof
                    assert 2 * endpoint_sum_from_to(d_gap_in, c_in) - v2 == u_cof
                    receipts.odd_factor_wave_sum_checks += 1

                    # Balanced outer split (d_out * v1, v2) + square procession (sq_y, sq_z)
                    f_bal_dv1 = d_out * v1 + v2
                    assert f_bal_dv1 <= m_mid
                    sq_y, sq_z = square_procession_pair_from_exps(u, exps_u)
                    f_sq = sq_y + sq_z
                    assert f_sq <= f_bal_dv1 <= m_mid and f_sq <= f1_outer
                    r3_bal_centers.add(f_bal_dv1)
                    r3_bal_centers.add(f_sq)

                    # Check Omega(u_cof) == 2 vs >= 3 recursive peel
                    exps_ucof = raster.factor_exponents_odd(u_cof)
                    _, omega_ucof, _ = indexed_rsc5_and_species(exps_ucof)
                    if omega_ucof == 2:
                        r3_u_omega2 += 1
                        assert omega_u == 3
                        # Verify Identities #10 and #11 on (p1, p2, p3) = (d_out, v1, v2)
                        p1, p2, p3 = d_out, v1, v2
                        assert p1 <= p2 <= p3 and p1 * p2 * p3 == u
                        r3_id10_11_checked += 1
                        id10_lo = (p2 - p1) * (p1 * p1) + (p3 - p1) * p1 * p2
                        id10_hi = (p3 - p1) * p2 * p3 + (p3 - p2) * (p3 * p3)
                        id11_mid = p2 * (p1 * p3 - p2 * p2)
                        a_bal, b_bal = (p1 * p2, p3) if p1 * p2 <= p3 else (p3, p1 * p2)
                        c_bal = (a_bal + b_bal) >> 1
                        d_bal = (b_bal - a_bal) >> 1
                        id11_ws = 2 * endpoint_sum_from_to(d_bal, c_bal) - (d_bal + c_bal)
                        if not (
                            u - p1 ** 3 == id10_lo == p1 * (p2 * p3 - p1 * p1)
                            and p3 ** 3 - u == id10_hi
                            and u - p2 ** 3 == id11_mid
                            and id11_ws == u
                        ):
                            r3_id10_11_exc += 1
                        r3_triprimes_for_id12.append((u, (p1, p2, p3)))
                    else:
                        r3_u_omega_ge3 += 1
                        # Recursive peel down u_cof until terminal semiprime
                        cur_u = u_cof
                        while True:
                            rec_step = raster.slot_record(cur_u)
                            if rec_step is None:
                                break
                            sv1, sv2, _ = rec_step
                            r3_rec_peel_centers.add(sv1 + sv2)
                            if raster.is_odd_prime(sv2):
                                break
                            cur_u = sv2

                    m_out = donor_engine.donors_mask(f1_outer)
                    m_in = donor_engine.donors_mask(f2_inner)
                    m_bal = donor_engine.donors_mask(f_bal_dv1) | donor_engine.donors_mask(f_sq)
                    hit_out = (m_out & w_off_mask) != 0
                    hit_in = (m_in & w_off_mask) != 0
                    hit_bal = (m_bal & w_off_mask) != 0
                    if hit_out:
                        r3_f1_outer_returns += 1
                    if hit_in:
                        r3_f2_inner_returns += 1
                    if hit_bal:
                        r3_bal_returns += 1
                    if hit_out or hit_in or hit_bal:
                        r3_any_returns += 1

                    receipts.nested_r3_second_composite_return_checks += 1

    # Verify Identity #12 across consecutive Omega = 3 R_3 triprimes
    id12_checked = 0
    id12_exc = 0
    for idx in range(len(r3_triprimes_for_id12) - 1):
        ua, (a1, a2, a3) = r3_triprimes_for_id12[idx]
        ub, (b1, b2, b3) = r3_triprimes_for_id12[idx + 1]
        t1 = (b1 - a1) * a2 * a3
        t2 = (b2 - a2) * b1 * a3
        t3 = (b3 - a3) * b1 * b2
        if ub - ua != t1 + t2 + t3:
            id12_exc += 1
        id12_checked += 1

    # -----------------------------------------------------------------------
    # Verify CayleyShieldCensus.offDiagonalCensus, fullCensus & 6-Card Conservation
    # -----------------------------------------------------------------------
    w_off_card = w_off_mask.bit_count()
    w_full_card = w_off_card + (1 if m_is_prime else 0)
    w_sub_card = w_sub_mask.bit_count()

    assert w_off_card == prim_w_pa == full_odd_w_pa
    assert w_sub_card == sub_w_pa == r1_count
    assert r1_count + r2_count + r3_count == sub_p_low

    # CayleyShieldCensus.offDiagonalCensus: W_off(2M) + |primRows| + omega(2M) == pi(2M-2) + |bothComposite|
    offdiag_lhs = w_off_card + prim_rows_card + omega_2m
    offdiag_rhs = pi_2m_minus_2 + prim_cc_card
    assert offdiag_lhs == offdiag_rhs
    receipts.omc_offdiag_census_checks += 1

    # CayleyShieldCensus.fullCensus
    full_census_rhs = pi_2m_minus_2 + prim_cc_card + (1 if m_is_prime else 0)
    assert w_full_card + prim_rows_card + omega_2m == full_census_rhs
    receipts.omc_offdiag_census_checks += 1

    # OMC 6-cardinality conservation on primitiveRows, fullOdd, subHalf
    assert prim_p_low == prim_w_pa + prim_a_miss
    assert prim_w_pa == prim_p_low + prim_p_up - prim_rows_card + prim_cc_card
    receipts.omc_offdiag_census_checks += 1

    assert full_odd_p_low == full_odd_w_pa + full_odd_a_miss
    assert full_odd_w_pa == full_odd_p_low + full_odd_p_up - full_odd_win_card + full_odd_cc_card
    receipts.omc_offdiag_census_checks += 1

    assert sub_p_low == sub_w_pa + sub_a_miss
    assert sub_w_pa == sub_p_low + sub_p_up - sub_win_card + sub_cc_card
    receipts.omc_offdiag_census_checks += 1

    # Cross-check against Run 8.1 W2 baseline read-only
    assert sub_w_pa == r8_1_row["subhalf_6card"]["W_PA"]
    assert sub_p_low == r8_1_row["subhalf_6card"]["P_low"]
    assert full_odd_w_pa == r8_1_row["full_carrier_6card"]["W_PA"]

    # Disjoint CC LPF/GPF cell sum checks
    assert sum(cc_lpf_pair_slices.values()) == prim_cc_card
    assert sum(cc_qs_pair_fibers.values()) == prim_cc_card
    assert sum(cc_omega_class.values()) == prim_cc_card
    assert r3_f2_universal_bounds_exc == 0
    assert r3_id10_11_exc == 0
    assert id12_exc == 0

    # -----------------------------------------------------------------------
    # Donor-Bank Growth & Return-Winner Capture Rates (Bitmask Unions)
    # -----------------------------------------------------------------------
    def union_bank_mask(centers: Set[int]) -> int:
        bm = 0
        for f_c in centers:
            bm |= donor_engine.donors_mask(f_c)
        return bm

    c_r2 = r2_centers
    c_r2_r3_in = r2_centers | r3_inner_f2_centers
    c_r2_r3_all = r2_centers | r3_inner_f2_centers | r3_outer_centers | r3_bal_centers | r3_rec_peel_centers
    c_cc_sub = cc_subhalf_dual_centers
    c_cc_all = cc_dual_centers
    c_all_with_cc = c_r2_r3_all | c_cc_all

    bm_r2 = union_bank_mask(c_r2)
    bm_r2_r3_in = union_bank_mask(c_r2_r3_in)
    bm_r2_r3_all = union_bank_mask(c_r2_r3_all)
    bm_cc_only = union_bank_mask(c_cc_all)
    bm_all_with_cc = bm_r2_r3_all | bm_cc_only

    # Verify spot-check on mem_return: every x in bank has x <= E/2 and x.Prime
    assert (bm_all_with_cc & donor_engine.prime_mask) == bm_all_with_cc
    assert (bm_all_with_cc & off_mask_filter) == bm_all_with_cc

    def bank_stats(bm: int, centers: Set[int]) -> Dict[str, Any]:
        sz = bm.bit_count()
        ret_off = (bm & w_off_mask).bit_count()
        ret_sub = (bm & w_sub_mask).bit_count()
        return {
            "distinct_centers": len(centers),
            "bank_size": sz,
            "bank_frac_of_Plow_full": round(sz / full_odd_p_low, 6),
            "return_W_off_count": ret_off,
            "capture_rate_W_off": round(ret_off / w_off_card, 6) if w_off_card else 0.0,
            "return_W_sub_count": ret_sub,
            "capture_rate_W_sub": round(ret_sub / w_sub_card, 6) if w_sub_card else 0.0,
            "return_hit_rate_in_bank": round(ret_off / sz, 6) if sz else 0.0,
        }

    # CayleyShieldCensus overlap credit deficit
    census_deficit = prim_rows_card + omega_2m - pi_2m_minus_2
    ambient_win_rate_Plow_full = round(full_odd_w_pa / full_odd_p_low, 6)

    return {
        "E": target_e,
        "M": m_mid,
        "rail": rail,
        "sqrt_E": sqrt_e,
        "omega_2M": omega_2m,
        "pi_2M_minus_2": pi_2m_minus_2,
        "M_is_prime": m_is_prime,
        "cayley_offdiag_census": {
            "W_off": w_off_card,
            "primitiveRows": prim_rows_card,
            "omega_2M": omega_2m,
            "pi_2M_minus_2": pi_2m_minus_2,
            "bothComposite_CC": prim_cc_card,
            "offdiag_lhs": offdiag_lhs,
            "offdiag_rhs": offdiag_rhs,
            "offdiag_exact_match": offdiag_lhs == offdiag_rhs,
            "census_deficit_to_clear": census_deficit,
            "deficit_over_CC": round(census_deficit / prim_cc_card, 6) if prim_cc_card else 0.0,
            "P_low_prim": prim_p_low,
            "P_up_prim": prim_p_up,
            "A_miss_prim": prim_a_miss,
        },
        "full_odd_6card": {
            "W_win": full_odd_win_card,
            "P_low": full_odd_p_low,
            "P_up": full_odd_p_up,
            "A_miss": full_odd_a_miss,
            "CC": full_odd_cc_card,
            "W_PA": full_odd_w_pa,
            "ambient_win_rate_W_over_Plow": ambient_win_rate_Plow_full,
        },
        "subhalf_6card": {
            "W_win": sub_win_card,
            "P_low": sub_p_low,
            "P_up": sub_p_up,
            "A_miss": sub_a_miss,
            "CC": sub_cc_card,
            "W_PA": sub_w_pa,
            "R1": r1_count,
            "R2": r2_count,
            "R3": r3_count,
        },
        "cc_bilateral_decomposition": {
            "total_CC_prim": prim_cc_card,
            "subhalf_CC_prim": cc_subhalf_count,
            "omega_class_counts": dict(sorted(cc_omega_class.items())),
            "distinct_LPF_pair_cells": len(cc_lpf_pair_slices),
            "distinct_QS_pair_fibers": len(cc_qs_pair_fibers),
            "gpf_lo_gt_sqrtE": cc_gpf_lo_gt_sqrt,
            "gpf_hi_gt_sqrtE": cc_gpf_hi_gt_sqrt,
            "gpf_both_gt_sqrtE": cc_gpf_both_gt_sqrt,
            "gpf_either_gt_sqrtE": cc_gpf_either_gt_sqrt,
            "gpf_either_gt_sqrtE_frac": round(cc_gpf_either_gt_sqrt / prim_cc_card, 6),
            "distinct_dual_centers_all": len(cc_dual_centers),
            "distinct_dual_centers_subhalf": len(cc_subhalf_dual_centers),
            "rows_F_minus_returns_winner": cc_f_minus_returns,
            "rows_F_plus_returns_winner": cc_f_plus_returns,
            "rows_either_center_returns_winner": cc_either_returns,
            "rows_either_center_return_frac": round(cc_either_returns / prim_cc_card, 6),
            "cc_2_2_count": cc_2_2_count,
            "cc_2_2_direct_factor_returns": cc_2_2_direct_factor_returns,
            "cc_2_2_direct_factor_return_frac": round(
                cc_2_2_direct_factor_returns / cc_2_2_count, 6
            )
            if cc_2_2_count
            else 0.0,
            "cc_2_2_either_center_returns": cc_2_2_either_returns,
        },
        "nested_r3_second_composite": {
            "R2_count": r2_count,
            "R2_f1_returns_winner": r2_f1_returns,
            "R2_direct_factor_returns": r2_direct_factor_returns,
            "R3_count": r3_count,
            "R3_u_cof_omega2": r3_u_omega2,
            "R3_u_cof_omega_ge3": r3_u_omega_ge3,
            "R3_f1_outer_returns_winner": r3_f1_outer_returns,
            "R3_f2_inner_returns_winner": r3_f2_inner_returns,
            "R3_bal_returns_winner": r3_bal_returns,
            "R3_any_center_returns_winner": r3_any_returns,
            "R3_F2_universal_bounds_exceptions": r3_f2_universal_bounds_exc,
            "R3_F2_le_2sqrt_E_over_d": r3_f2_le_2sqrt_e_over_d,
            "R3_F2_gt_2sqrt_E_over_d": r3_f2_gt_2sqrt_e_over_d,
            "R3_F2_max_ratio_over_E_half": round(r3_f2_max_ratio_e_half, 6),
            "R3_F2_max_ratio_over_2sqrt_E_over_d": round(r3_f2_max_ratio_2sqrt_ed, 4),
            "R3_id10_11_checked": r3_id10_11_checked,
            "R3_id10_11_exceptions": r3_id10_11_exc,
            "R3_id12_checked": id12_checked,
            "R3_id12_exceptions": id12_exc,
        },
        "donor_bank_growth": {
            "R2_only": bank_stats(bm_r2, c_r2),
            "R2_plus_R3_inner_F2": bank_stats(bm_r2_r3_in, c_r2_r3_in),
            "R2_plus_R3_all": bank_stats(bm_r2_r3_all, c_r2_r3_all),
            "CC_dual_centers_only": bank_stats(bm_cc_only, c_cc_all),
            "R2_R3_all_plus_CC_dual": bank_stats(bm_all_with_cc, c_all_with_cc),
        },
    }


# ---------------------------------------------------------------------------
# Built-in Two-Pass NFF-LAW-2c AST + Regex Self-Audit (4 Owned Files)
# ---------------------------------------------------------------------------


def self_audit_owned_files(lab_dir: Path, script_path: Path) -> Dict[str, Any]:
    """
    Scan ONLY the 4 owned R8.2-W1 files using AST + regex rules (NFF-LAW-2c).
    All forbidden strings are constructed dynamically via concatenation.
    """
    owned_names = [
        "MANIFEST_R8_2_W1.md",
        "probe_r8_2_w1_second_composite_witness.py",
        "receipt_r8_2_w1.json",
        "findings_r8_2_w1.md",
    ]
    forbidden_names = {
        "build_" + "spf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "rosser" + "_iwaniec",
        "selberg" + "_F",
        "buchstab" + "_f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "pure_" + "divmod",
        "sym" + "py",
    }
    forbidden_attrs = {
        "math" + ".gcd",
        "np" + ".gcd",
        "mp" + ".e1",
    }

    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    ast_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            if node.name in forbidden_names:
                ast_hits.append(f"AST_FUNCDEF:{node.name}:{node.lineno}")
            if "parseval" in node.name.lower():
                func_src = ast.get_source_segment(src, node) or ""
                if ("q" + " - 1") in func_src or ("q" + "-1") in func_src:
                    ast_hits.append(f"AST_PARSEVAL_QMINUS1:{node.name}:{node.lineno}")
        elif isinstance(node, ast.While):
            w_src = ast.get_source_segment(src, node) or ""
            if "%" in w_src and ("=" in w_src and "," in w_src):
                if re.search(r",\s*\w+\s*%|\w+\s*,\s*\w+\s*=\s*\w+\s*,", w_src):
                    ast_hits.append(f"AST_WHILE_EUCLIDEAN_SWAP:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.slice, ast.Slice) and node.slice.step is not None:
                if not isinstance(node.slice.step, ast.Constant):
                    ast_hits.append(f"AST_VAR_STEP_SLICE:{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
            if node.attr in forbidden_names:
                ast_hits.append(f"AST_ATTR_NAME:{node.attr}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                ast_hits.append(f"AST_POW_3ARG:{node.lineno}")
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
                ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in forbidden_names or alias.name in forbidden_attrs or root_mod == "csv":
                    ast_hits.append(f"AST_IMPORT:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0]
            if root_mod in forbidden_names or root_mod == "csv":
                ast_hits.append(f"AST_IMPORTFROM:{mod}:{node.lineno}")
            for alias in node.names:
                if alias.name in forbidden_names:
                    ast_hits.append(f"AST_IMPORTFROM_NAME:{alias.name}:{node.lineno}")

    forbidden_patterns = [
        r"\b" + "build_" + "spf" + r"\b",
        r"\b" + "lpf_" + "arr" + r"\b",
        r"\b" + "spf_" + "arr" + r"\b",
        r"\b" + "spf_" + "table" + r"\b",
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\b" + "np" + r"\." + "gcd" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
        r"\b" + "pure_" + "gcd" + r"\b",
        r"\b" + "my_" + "gcd" + r"\b",
        r"\b" + "gcd_" + "exec" + r"\b",
        r"\b" + "pure_" + "divmod" + r"\b",
        r"\b" + "mobius_" + "table_1d" + r"\b",
        r"\b" + "Akat" + "suka" + r"\b",
        r"\b" + "ES_" + "Zeros" + r"\b",
        r"\b" + "ES" + "Zeros" + r"\b",
        r"\b" + "Fiber" + "Space" + r"\b",
        r"\b" + "Five" + "UP" + r"\b",
        r"\b" + "rosser" + "_iwaniec" + r"\b",
        r"\b" + "selberg" + "_F" + r"\b",
        r"\b" + "buchstab" + "_f" + r"\b",
        r"\b" + "F_" + "upper" + r"\b",
        r"\b" + "f_" + "lower" + r"\b",
        r"\b" + "sieve_" + "upper" + r"\b",
        r"\b" + "sieve_" + "lower" + r"\b",
        r"\b" + "e_" + "gamma" + r"\b",
        r"\b" + "harm_" + "sum" + r"\b",
        r"\b" + "e_" + "gamma" + r"\s*\*\s*" + "harm_" + "sum" + r"\b",
        r"\b" + "w_" + "42" + r"\b",
        r"\b" + "y_damp_" + "42" + r"\b",
        r"Y\^\{-?" + "w" + "_42" + r"\}",
        r"\b" + "pow" + r"\s*\([^)]*,\s*-1\s*,",
        r"\b" + "sym" + r"py\b",
        r"\." + "cs" + r"v\b",
    ]
    py_only_patterns = [
        r"\b" + "pow" + r"\s*\([^,)]+,[^,)]+,[^,)]+\)",
        r"\[[^\]]*::\s*[a-zA-Z_]\w*\s*\]",
        r"lpf\[[^\]]+\]\s*==\s*[a-zA-Z_]\w*",
        r"denom\s*=\s*\(?q\s*-\s*1\)?",
        r"1(\.0)?\s*/\s*\(\s*q\s*-\s*1\s*\)",
    ]

    files_scanned: List[str] = []
    regex_hits: List[str] = []
    for fname in owned_names:
        fpath = lab_dir / fname
        if not fpath.is_file():
            continue
        files_scanned.append(fname)
        content = fpath.read_text(encoding="utf-8")
        pats = forbidden_patterns + (py_only_patterns if fpath.suffix == ".py" else [])
        for pat in pats:
            for m in re.finditer(pat, content):
                regex_hits.append(f"REGEX:{fname}:{m.group(0)}")

    total_hits = len(ast_hits) + len(regex_hits)
    return {
        "files_scanned": files_scanned,
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "total_forbidden_hits": total_hits,
        "audit_passed": total_hits == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    script_path = Path(__file__).resolve()
    lab_dir = script_path.parent
    r8_1_lab_dir = lab_dir.parent / "Run8_1_EFT_Native_Refit_Lab"

    receipts = NativeOperatorReceipts()

    # Step 1: Wave-0 -> Wave-t RASTER propagation (A = 720, [0, 518410])
    t_ras0 = time.perf_counter()
    raster = WaveRasterCarrier(ANCHOR_A, MAX_TARGET_E, receipts)
    t_raster = time.perf_counter() - t_ras0

    # Step 2: Build exact bitmask donor engine from RASTER
    t_mask0 = time.perf_counter()
    donor_engine = ExactBitmaskDonorEngine(raster)
    t_mask = time.perf_counter() - t_mask0

    # Step 3: Load Run 8.1 W2 baseline read-only
    r8_1_baseline = load_r8_1_w2_baseline_readonly(r8_1_lab_dir)

    # Step 4: Evaluate all 12 targets across 60,060+{0..10} and 518,400+{0..10}
    t_eval0 = time.perf_counter()
    ladder_60k = [60060 + k for k in (0, 2, 4, 6, 8, 10)]
    ladder_518k = [518400 + k for k in (0, 2, 4, 6, 8, 10)]
    all_targets = ladder_60k + ladder_518k

    target_rows: List[Dict[str, Any]] = []
    for target_e in all_targets:
        row = analyze_target_second_composite(
            target_e, raster, donor_engine, r8_1_baseline[target_e], receipts
        )
        target_rows.append(row)
    t_eval = time.perf_counter() - t_eval0

    elapsed_internal = time.perf_counter() - t0
    timings = {
        "wave_raster_propagation": round(t_raster, 4),
        "bitmask_donor_engine_init": round(t_mask, 4),
        "second_composite_target_analysis": round(t_eval, 4),
    }

    receipt_path = lab_dir / "receipt_r8_2_w1.json"
    payload: Dict[str, Any] = {
        "run_id": "Run8.2-SecondWitness-SecantCayley-Mod12-Lab-R8.2-W1",
        "elapsed_seconds": round(elapsed_internal, 4),
        "timings_seconds": timings,
        "native_operator_receipts": receipts.to_dict(),
        "wave_raster_carrier": {
            "anchor_A": ANCHOR_A,
            "max_n": MAX_TARGET_E,
            "t_max": raster.t_max,
            "square_cutoff_primes_count": len(raster.cut_primes),
            "wave0_odd_slots": len(raster.wave0_odd_slots),
            "wave0_coprime_slots": len(raster.wave0_coprime_slots),
            "total_composite_slots_populated": sum(len(w) for w in raster.wave_composites),
        },
        "targets": target_rows,
        "self_audit_nff_law_2c": {},
        "audit_passed": False,
        "total_forbidden_hits": -1,
        "all_checks_ok": False,
    }

    # Pass 1 write & audit
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    audit1 = self_audit_owned_files(lab_dir, script_path)
    assert audit1["audit_passed"], f"Self-audit Pass 1 failed: {audit1}"

    receipts_ok = all(v > 0 for v in receipts.to_dict().values())
    payload["self_audit_nff_law_2c"] = audit1
    payload["audit_passed"] = bool(audit1["audit_passed"])
    payload["total_forbidden_hits"] = int(audit1["total_forbidden_hits"])
    payload["all_checks_ok"] = bool(receipts_ok and audit1["audit_passed"])

    # Pass 2 final write & audit
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    audit2 = self_audit_owned_files(lab_dir, script_path)
    assert audit2["audit_passed"], f"Self-audit Pass 2 failed: {audit2}"

    print(
        json.dumps(
            {
                "run_id": payload["run_id"],
                "elapsed_seconds": payload["elapsed_seconds"],
                "timings_seconds": payload["timings_seconds"],
                "native_operator_receipts": payload["native_operator_receipts"],
                "self_audit_nff_law_2c": audit2,
                "audit_passed": payload["audit_passed"],
                "total_forbidden_hits": payload["total_forbidden_hits"],
                "all_checks_ok": payload["all_checks_ok"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
