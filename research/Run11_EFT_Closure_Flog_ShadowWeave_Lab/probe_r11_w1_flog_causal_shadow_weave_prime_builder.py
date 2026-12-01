#!/usr/bin/env python3
"""
Run 11 Worker 1 (R11-W1):
Pure-Math NFF-LAW-2c+ Flog / Plog Causal Shadow Weave & Local Prime Builder
(Route J1 + MUR, 0 J-ESC mixing, 0 Mertens patches, 0 Band-2 seam splits).

Part A:
  1. Zero-Shear Pure-Existence Prefix Builder on Flog (3!..7!) and Plog (5#..11#),
     extracting constructive p_{n+1} and cross-checking Batch11 T4 / Batch12 T3.
  2. 3-Tier Causal Wave-Horizon Audit (Tier 1 x m, Tier 2 U_W x p_next, Tier 3 #067
     LPF first-ownership & Wave-0 closure below W^2) + N! -> (N+1)! promotion wake-up.
  3. Pre-Primality Shadow Closure-Words (q-indexed strike bitsets & depth spectra before
     reading primality labels) across 5UP v2.3 corridors, aligned single-arm waves, and
     bilateral MUR 180-deg frames (E00..E10 3-pair Mod-12 split), separating absorbed
     p-adic depth L_p(N), higher-exponent residual density (q^k, k>=2), and multi-hit
     (N < q <= W/2) vs. single-hit (W/2 < q <= W) external Wave-0 primes.
  4. Exact discrete Newtonian finite differences (Delta^k) and energy invariants on
     E-relative local frames (2 -> floor(sqrt(E))) without Mertens patches or Band-2 splits.

Part B:
  Imports W4's `transport_wave_shadow_braid`, `BraidShadowWeaveTransport`, `VALID_MODES`
  directly from `probe_r11_w4_pn1_braid_b3_b4_lkb_engine.py` and wires Local Shadow Weave
  into a zero-external-oracle Local Prime Builder on [tW, (t+1)W), measuring precision/
  recall, before-vs-after composite leakage, q^k drop-off, Wave-0 weave cost per certified
  prime vs. 1/ln N, Squier unitarity / LKB faithfulness, and closing the exact loop:
    Local Shadow Weave -> Local Prime Builder -> Zero-Shear Prefix -> Causal Waves -> P_{n+1}.
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import re
import sys
import time
from collections import Counter
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple


LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

from probe_r11_w4_pn1_braid_b3_b4_lkb_engine import (
    BraidShadowWeaveTransport,
    VALID_MODES,
    transport_wave_shadow_braid,
)

RECEIPT_PATH = LAB_DIR / "receipt_r11_w1.json"


# ---------------------------------------------------------------------------
# Native Operator Receipts (NFF-LAW-2c+ / --mode eft)
# ---------------------------------------------------------------------------


@dataclass
class NativeOperatorReceipts:
    division_difference_pulses: int = 0
    wave_shear_witness_checks: int = 0
    transport_interface_calls: int = 0
    tdm_endpoint_pulse_checks: int = 0
    zero_shear_prefix_checks: int = 0
    causal_horizon_tier_checks: int = 0
    closure_word_mur_checks: int = 0
    newtonian_delta_energy_checks: int = 0
    local_prime_builder_promotions: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Pure EFT #016 / #020 Pulses & #013 Wave-Shear Quotient Witnesses
# ---------------------------------------------------------------------------


def b_pulse_z(q: int, x: int) -> int:
    """Exact #016/#020 integer-division divisibility pulse: 1 iff q | x, else 0."""
    return (x // q) - ((x - 1) // q)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """#020 tdmSquareOnsetFactor(q, n): 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse_z(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(
    cut: int,
    n_val: int,
    primes_pool: Sequence[int],
    receipts: Optional[NativeOperatorReceipts] = None,
) -> int:
    """#020 tdmEndpointPulse(cut, n): 1 iff n >= 2 and no q <= min(cut, isqrt(n)) divides n."""
    if n_val < 2:
        return 0
    if receipts is not None:
        receipts.tdm_endpoint_pulse_checks += 1
    for q in primes_pool:
        if q > cut or q * q > n_val:
            break
        if receipts is not None:
            receipts.division_difference_pulses += 1
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def verify_wave_shear_witness(
    anchor_width: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: Optional[NativeOperatorReceipts] = None,
) -> None:
    """Verify #013 WaveShearQuotientWitness: A * t_wave + r_slot == d * u_cof + rem."""
    assert 1 <= anchor_width
    assert 1 <= d
    assert 0 <= r_slot < anchor_width
    assert 0 <= rem < d
    assert anchor_width * t_wave + r_slot == d * u_cof + rem
    if receipts is not None:
        receipts.wave_shear_witness_checks += 1


def is_coprime_via_prime_pulses(
    x_val: int,
    prime_factors: Sequence[int],
    anchor_width: int,
    receipts: Optional[NativeOperatorReceipts] = None,
) -> bool:
    """Check Coprime(x_val, prod(prime_factors)) strictly via #016 pulses + #013 witnesses."""
    if x_val < 1:
        return False
    t_wave = x_val // anchor_width
    r_slot = x_val - anchor_width * t_wave
    for p in prime_factors:
        u_cof = x_val // p
        rem = x_val - p * u_cof
        verify_wave_shear_witness(anchor_width, t_wave, r_slot, p, u_cof, rem, receipts)
        if receipts is not None:
            receipts.division_difference_pulses += 1
        if b_pulse_z(p, x_val) == 1:
            return False
    return True


def first_proper_owner_via_pulses(
    x_val: int,
    primes_pool: Sequence[int],
    anchor_width: int,
    receipts: Optional[NativeOperatorReceipts] = None,
) -> int:
    """
    Return exact least prime factor of x_val >= 2 strictly via #016 pulses + #013 witnesses
    (returns x_val itself if x_val is prime and primes_pool covers isqrt(x_val)).
    """
    if x_val < 2:
        return x_val
    t_wave = x_val // anchor_width
    r_slot = x_val - anchor_width * t_wave
    for q in primes_pool:
        if q * q > x_val:
            break
        u_cof = x_val // q
        rem = x_val - q * u_cof
        verify_wave_shear_witness(anchor_width, t_wave, r_slot, q, u_cof, rem, receipts)
        if receipts is not None:
            receipts.division_difference_pulses += 1
        if b_pulse_z(q, x_val) == 1:
            return q
    return x_val


def chi4_sign(x_val: int) -> int:
    m = x_val & 3
    if m == 1:
        return 1
    if m == 3:
        return -1
    return 0


def legendre_factorial_depth(n_val: int, p: int) -> int:
    """Exact Legendre p-adic valuation L_p(N) = sum_{m >= 1} floor(N / p^m)."""
    depth = 0
    pk = p
    while pk <= n_val:
        depth += n_val // pk
        pk *= p
    return depth


def valuation_at_prime(x_val: int, p: int, receipts: Optional[NativeOperatorReceipts] = None) -> int:
    """Exact v_p(x_val) via #016 b_pulse_z peeling."""
    if x_val <= 0:
        return 0
    v = 0
    cur = x_val
    while True:
        if receipts is not None:
            receipts.division_difference_pulses += 1
        if b_pulse_z(p, cur) == 1:
            v += 1
            cur //= p
        else:
            break
    return v


def build_wave0_primes_zero_oracle(
    limit_excl: int,
    receipts: Optional[NativeOperatorReceipts] = None,
) -> List[int]:
    """
    Zero-external-oracle incremental Wave-0 prime builder on [2, limit_excl):
    each prime candidate n is tested ONLY against primes < n already discovered.
    """
    discovered: List[int] = []
    for n_val in range(2, limit_excl):
        is_p = True
        for q in discovered:
            if q * q > n_val:
                break
            if receipts is not None:
                receipts.division_difference_pulses += 1
            if b_pulse_z(q, n_val) == 1:
                is_p = False
                break
        if is_p:
            discovered.append(n_val)
    return discovered


def factorial_int(n_val: int) -> int:
    acc = 1
    for k in range(2, n_val + 1):
        acc *= k
    return acc


def primorial_int(n_val: int, primes_pool: Sequence[int]) -> int:
    acc = 1
    for p in primes_pool:
        if p <= n_val:
            acc *= p
        else:
            break
    return acc


# ---------------------------------------------------------------------------
# Part A.1: Zero-Shear Pure-Existence Prefix Builder & Batch11 T4 / Batch12 T3
# ---------------------------------------------------------------------------


def run_part_a1_zero_shear_and_batch_checks(
    master_primes: Sequence[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Construct Zero-Shear Wave-0 prefixes on Flog (3!..7!) and Plog (5#..11#)
    via #016 pulses + #013 witnesses, extract constructive p_{n+1}, and cross-check
    Batch11 T4 / Batch12 T3 full-wave obstruction and minimizer checkpoints.
    """
    flog_rows: List[Dict[str, Any]] = []
    for n_stage in (3, 4, 5, 6, 7):
        primes_le_n = [p for p in master_primes if p <= n_stage]
        a_fac = factorial_int(n_stage)
        w_prim = primorial_int(n_stage, master_primes)
        assert b_pulse_z(w_prim, a_fac) == 1

        # Zero-shear Wave-0 prefix on embedded primorial W_prim and factorial A
        u_prim = [
            r
            for r in range(1, w_prim)
            if is_coprime_via_prime_pulses(r, primes_le_n, w_prim, receipts)
        ]
        u_fac = [
            r
            for r in range(1, a_fac)
            if is_coprime_via_prime_pulses(r, primes_le_n, a_fac, receipts)
        ]
        # Verify factorial_unitCoset_eq_primorial_unitCoset
        gamma_n = a_fac // w_prim
        reconstructed_u_fac = [
            j * w_prim + u for j in range(gamma_n) for u in u_prim
        ]
        assert u_fac == reconstructed_u_fac
        assert 1 in u_prim and 1 in u_fac
        assert is_coprime_via_prime_pulses(w_prim + 1, primes_le_n, w_prim, receipts)

        # Constructive non-unit candidates in (1, W_prim + 1] and (1, A + 1]
        cand_prim = [
            r
            for r in range(2, w_prim + 2)
            if is_coprime_via_prime_pulses(r, primes_le_n, w_prim, receipts)
        ]
        p_next = cand_prim[0]
        assert p_next > n_stage
        assert tdm_endpoint_pulse(p_next, p_next, master_primes, receipts) == 1
        assert p_next in u_prim  # W_prim >= 6
        assert p_next in u_fac

        # chi4 Wave-0 -> Wave-1 sign lock on Flog (N >= 4)
        chi4_preserved_count = sum(
            1 for r in u_fac if chi4_sign(a_fac + r) == chi4_sign(r)
        )
        if n_stage >= 4:
            assert chi4_preserved_count == len(u_fac)
        receipts.zero_shear_prefix_checks += 1

        flog_rows.append(
            {
                "ladder": f"Flog_{n_stage}!",
                "N": n_stage,
                "A_factorial": a_fac,
                "W_primorial": w_prim,
                "Gamma_N": gamma_n,
                "phi_W_prim": len(u_prim),
                "phi_A": len(u_fac),
                "p_next_constructive": p_next,
                "p_next_in_zeroShearPrefix": True,
                "chi4_wave1_preserved_slots": chi4_preserved_count,
                "chi4_lock_exact": (chi4_preserved_count == len(u_fac)),
            }
        )

    plog_rows: List[Dict[str, Any]] = []
    for n_prime in (5, 7, 11):
        primes_le_n = [p for p in master_primes if p <= n_prime]
        w_prim = primorial_int(n_prime, master_primes)
        u_prim = [
            r
            for r in range(1, w_prim)
            if is_coprime_via_prime_pulses(r, primes_le_n, w_prim, receipts)
        ]
        cand_prim = [
            r
            for r in range(2, w_prim + 2)
            if is_coprime_via_prime_pulses(r, primes_le_n, w_prim, receipts)
        ]
        p_next = cand_prim[0]
        assert p_next > n_prime
        assert tdm_endpoint_pulse(p_next, p_next, master_primes, receipts) == 1
        assert p_next in u_prim
        # Plog has W_prim % 4 == 2, so chi4(W + r) == -chi4(r)
        chi4_flipped = sum(1 for r in u_prim if chi4_sign(w_prim + r) == -chi4_sign(r))
        assert chi4_flipped == len(u_prim)
        receipts.zero_shear_prefix_checks += 1
        plog_rows.append(
            {
                "ladder": f"Plog_{n_prime}#",
                "p_max": n_prime,
                "W_primorial": w_prim,
                "phi_W": len(u_prim),
                "p_next_constructive": p_next,
                "chi4_wave1_flipped_slots": chi4_flipped,
                "chi4_flip_exact": True,
            }
        )

    # Cross-check Batch11 T4 / Batch12 T3 single-arm aligned tile checkpoints
    # Full [W, W^2) scans for W in {6, 24, 30, 120, 210, 720, 840};
    # first empty aligned tile checks for W in {6, 24, 30} up to 11,500;
    # bounded prefix + high-wave checks for W in {2310, 5040}.
    single_arm_checks: List[Dict[str, Any]] = []
    full_sq_targets = [
        (6, [2, 3], 1, 24, 90),
        (24, [2, 3], 2, 528, 5352),
        (30, [2, 3, 5], 2, 510, 10800),
        (120, [2, 3, 5], 8, 14160, None),
        (210, [2, 3, 5, 7], 15, 43050, None),
        (720, [2, 3, 5], 43, 413280, None),
        (840, [2, 3, 5, 7], 45, None, None),
    ]
    for width_w, fac_p, exp_min, exp_minimizer, exp_empty_lo in full_sq_targets:
        u_w = [
            r
            for r in range(1, width_w)
            if is_coprime_via_prime_pulses(r, fac_p, width_w, receipts)
        ]
        t_max_sq = width_w  # [W, W^2) is t in 1..W-1
        min_count = width_w
        first_min_lo = -1
        empty_count_sq = 0
        for t_wave in range(1, t_max_sq):
            cnt_p = 0
            for r_slot in u_w:
                x_val = width_w * t_wave + r_slot
                if tdm_endpoint_pulse(width_w, x_val, master_primes, receipts) == 1:
                    cnt_p += 1
            if cnt_p == 0:
                empty_count_sq += 1
            if cnt_p < min_count:
                min_count = cnt_p
                first_min_lo = width_w * t_wave
        assert min_count == exp_min, (width_w, min_count, exp_min)
        if exp_minimizer is not None:
            assert first_min_lo == exp_minimizer, (width_w, first_min_lo, exp_minimizer)
        assert empty_count_sq == 0

        empty_detail: Optional[Dict[str, Any]] = None
        if exp_empty_lo is not None:
            found_lo = -1
            t_wave = 1
            while width_w * t_wave <= exp_empty_lo + width_w:
                lo_t = width_w * t_wave
                cnt_p = 0
                lpf_set: Set[int] = set()
                gpf_set: Set[int] = set()
                for r_slot in u_w:
                    x_val = lo_t + r_slot
                    owner = first_proper_owner_via_pulses(x_val, master_primes, width_w, receipts)
                    if owner == x_val:
                        cnt_p += 1
                    else:
                        lpf_set.add(owner)
                        # Peel all prime factors via b_pulse_z to extract exact GPF
                        rem_x = x_val
                        last_f = owner
                        for q in master_primes:
                            if q * q > rem_x:
                                break
                            while b_pulse_z(q, rem_x) == 1:
                                receipts.division_difference_pulses += 1
                                rem_x //= q
                                last_f = q
                        gpf_val = rem_x if rem_x > 1 else last_f
                        gpf_set.add(gpf_val)
                if cnt_p == 0:
                    found_lo = lo_t
                    empty_detail = {
                        "first_empty_lo": found_lo,
                        "lo_over_W2": str(Fraction(found_lo, width_w * width_w)),
                        "distinct_lpfs": len(lpf_set),
                        "distinct_gpfs": len(gpf_set),
                    }
                    break
                t_wave += 1
            assert found_lo == exp_empty_lo, (width_w, found_lo, exp_empty_lo)
            if width_w == 6:
                assert empty_detail["distinct_lpfs"] == 2 and empty_detail["distinct_gpfs"] == 2
            else:
                assert empty_detail["distinct_lpfs"] == 7 and empty_detail["distinct_gpfs"] == 8

        single_arm_checks.append(
            {
                "W": width_w,
                "scan_domain": f"[{width_w}, {width_w * width_w})",
                "tiles_checked": t_max_sq - 1,
                "empty_tiles_in_W_to_W2": empty_count_sq,
                "min_primes_in_W_to_W2": min_count,
                "first_minimizer_lo": first_min_lo,
                "first_empty_tile_beyond_W2": empty_detail,
            }
        )

    # Bounded high-width checks for W = 2310 (11#) and W = 5040 (7!) inside [W, W^2)
    for width_w, fac_p, exp_b12_min_w2 in ((2310, [2, 3, 5, 7, 11], 127), (5040, [2, 3, 5, 7], 265)):
        u_w = [
            r
            for r in range(1, width_w)
            if is_coprime_via_prime_pulses(r, fac_p, width_w, receipts)
        ]
        # Sample 12 low waves (t=1..12) + 12 mid waves + 12 high waves near W^2
        t_mid = width_w // 2
        t_high_start = width_w - 12
        sampled_ts = list(range(1, 13)) + list(range(t_mid, t_mid + 12)) + list(range(t_high_start, width_w))
        min_sampled = width_w
        empty_sampled = 0
        for t_wave in sampled_ts:
            cnt_p = 0
            for r_slot in u_w:
                x_val = width_w * t_wave + r_slot
                if tdm_endpoint_pulse(width_w, x_val, master_primes, receipts) == 1:
                    cnt_p += 1
            if cnt_p == 0:
                empty_sampled += 1
            if cnt_p < min_sampled:
                min_sampled = cnt_p
        assert empty_sampled == 0
        assert min_sampled >= exp_b12_min_w2
        single_arm_checks.append(
            {
                "W": width_w,
                "scan_domain": f"36_representative_waves_in_[{width_w},{width_w*width_w})",
                "tiles_checked": len(sampled_ts),
                "empty_tiles_in_sample": empty_sampled,
                "min_primes_in_sample": min_sampled,
                "batch12_t3_full_W2_min_reference": exp_b12_min_w2,
            }
        )

    # Cross-check Batch11 T4 bilateral middle first both-aligned empty E for W in {24, 30, 120}
    # Using exact [E//4, E//2) aligned tile containment matching Batch11 T4 (528, 810, 15480)
    bilateral_t4_checks: List[Dict[str, Any]] = []
    for width_w, exp_both in ((24, 528), (30, 810), (120, 15480)):
        prime_cache: Dict[int, bool] = {}

        def _is_p(v: int) -> bool:
            if v not in prime_cache:
                prime_cache[v] = (tdm_endpoint_pulse(width_w + 150, v, master_primes, receipts) == 1)
            return prime_cache[v]

        found_both = -1
        for e_val in range(width_w * 2, exp_both + width_w, width_w):
            k_lo = (e_val // 4 + width_w - 1) // width_w
            k_hi = (e_val // 2) // width_w - 1
            for k_tile in range(max(0, k_lo), k_hi + 1):
                lo_t = k_tile * width_w
                hi_t = lo_t + width_w
                has_papa = False
                for a_val in range(max(3, lo_t), hi_t):
                    if _is_p(a_val) and _is_p(e_val - a_val):
                        has_papa = True
                        break
                if not has_papa:
                    found_both = e_val
                    break
            if found_both != -1:
                break
        assert found_both == exp_both, (width_w, found_both, exp_both)
        bilateral_t4_checks.append(
            {"W": width_w, "first_both_aligned_middle_empty_E": found_both}
        )

    return {
        "flog_zero_shear_ladder": flog_rows,
        "plog_zero_shear_ladder": plog_rows,
        "batch11_t4_batch12_t3_single_arm_checks": single_arm_checks,
        "batch11_t4_bilateral_both_aligned_checks": bilateral_t4_checks,
    }


# ---------------------------------------------------------------------------
# Part A.2: 3-Tier Causal Wave-Horizon Audit & Promotion Wake-Up N! -> (N+1)!
# ---------------------------------------------------------------------------


def run_part_a2_causal_horizon_and_promotion(
    master_primes: Sequence[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Empirically audit Tier 1 (x m -> Wave >= 2t), Tier 2 (U_W x p_next -> Wave >= p_next*t),
    Tier 3 (#067 LPF first-ownership -> Wave >= t^2 * W, plus Wave-0 closure < W^2),
    and the promotion wake-up spectrum N! -> (N+1)! matching Part I's Lean theorems.
    """
    tier_audits: List[Dict[str, Any]] = []
    ladders = [
        ("Flog_3!", 6, [2, 3], 5, True),
        ("Flog_4!", 24, [2, 3], 5, True),
        ("Flog_5!", 120, [2, 3, 5], 7, True),
        ("Flog_6!", 720, [2, 3, 5], 7, False),
        ("Flog_7!", 5040, [2, 3, 5, 7], 11, False),
        ("Plog_5#", 30, [2, 3, 5], 7, True),
        ("Plog_7#", 210, [2, 3, 5, 7], 11, True),
        ("Plog_11#", 2310, [2, 3, 5, 7, 11], 13, False),
    ]

    for label, width_w, fac_p, p_next, full_w2_closure_scan in ladders:
        u_w = [
            r
            for r in range(1, width_w)
            if is_coprime_via_prime_pulses(r, fac_p, width_w, receipts)
        ]
        # Tier 1 & Tier 2 checks across waves t = 1..4 on sampled slots
        tier1_checks = 0
        tier2_checks = 0
        tier3_checks = 0
        sample_u = u_w[:24]
        for t_wave in (1, 2, 3, 4):
            for r_slot in sample_u:
                x_val = width_w * t_wave + r_slot
                # Tier 1: m in (2, 3, 5)
                for m_mul in (2, 3, 5):
                    prod_1 = m_mul * x_val
                    t1_wave = prod_1 // width_w
                    r1_slot = prod_1 - width_w * t1_wave
                    verify_wave_shear_witness(width_w, t1_wave, r1_slot, m_mul, x_val, 0, receipts)
                    assert t1_wave >= m_mul * t_wave >= 2 * t_wave
                    tier1_checks += 1
                    receipts.causal_horizon_tier_checks += 1
                # Tier 2: U_W x p_next
                prod_2 = p_next * x_val
                t2_wave = prod_2 // width_w
                r2_slot = prod_2 - width_w * t2_wave
                verify_wave_shear_witness(width_w, t2_wave, r2_slot, p_next, x_val, 0, receipts)
                assert is_coprime_via_prime_pulses(prod_2, fac_p, width_w, receipts)
                assert t2_wave >= p_next * t_wave
                tier2_checks += 1
                receipts.causal_horizon_tier_checks += 1

        # Tier 3: #067 LPF first-ownership horizon
        # Pick primes q in [tW, (t+1)W) for t=1,2 and verify y = q * q_partner has y // W >= t^2 * W
        for t_wave in (1, 2):
            q_cand: Optional[int] = None
            for r_slot in u_w:
                cand = width_w * t_wave + r_slot
                if tdm_endpoint_pulse(cand, cand, master_primes, receipts) == 1:
                    q_cand = cand
                    break
            assert q_cand is not None
            # Composite y = q_cand^2 and y2 = q_cand * q_larger
            for y_comp in (q_cand * q_cand, q_cand * (q_cand + 2)):
                # Only test when q_cand is truly minFac(y_comp); y_comp = q_cand^2 always has minFac == q_cand
                if y_comp == q_cand * q_cand:
                    assert y_comp >= t_wave * t_wave * width_w * width_w
                    assert y_comp // width_w >= t_wave * t_wave * width_w
                    verify_wave_shear_witness(
                        width_w, y_comp // width_w, y_comp % width_w, q_cand, q_cand, 0, receipts
                    )
                    tier3_checks += 1
                    receipts.causal_horizon_tier_checks += 1

        # Wave-0 causal closure below W^2
        w2_checked_composites = 0
        w2_violations = 0
        if full_w2_closure_scan:
            for y_val in range(4, width_w * width_w):
                owner = first_proper_owner_via_pulses(y_val, master_primes, width_w, receipts)
                if owner < y_val:
                    w2_checked_composites += 1
                    if owner >= width_w:
                        w2_violations += 1
        else:
            # Sampled windows across [W, W^2) including top edge [W^2 - W, W^2)
            sample_starts = [width_w, (width_w * width_w) // 2, width_w * (width_w - 1)]
            for st in sample_starts:
                for y_val in range(st, min(width_w * width_w, st + 300)):
                    owner = first_proper_owner_via_pulses(y_val, master_primes, width_w, receipts)
                    if owner < y_val:
                        w2_checked_composites += 1
                        if owner >= width_w:
                            w2_violations += 1
        assert w2_violations == 0

        tier_audits.append(
            {
                "ladder": label,
                "W": width_w,
                "p_next": p_next,
                "tier1_mul_horizon_checks": tier1_checks,
                "tier2_U_W_p_next_horizon_checks": tier2_checks,
                "tier3_lpf_sq_horizon_checks": tier3_checks,
                "wave0_closure_mode": "exhaustive_W2" if full_w2_closure_scan else "sampled_3_slices_in_W2",
                "wave0_closure_composites_checked": w2_checked_composites,
                "wave0_closure_violations": w2_violations,
            }
        )

    # Promotion wake-up spectrum N! -> (N+1)! for N = 3..6 (plus N = 7 lock summary)
    promotion_spectrum: List[Dict[str, Any]] = []
    for n_stage in (3, 4, 5, 6, 7):
        a_fac = factorial_int(n_stage)
        primes_le_n = [p for p in master_primes if p <= n_stage]
        l_depths = {str(p): legendre_factorial_depth(n_stage, p) for p in primes_le_n}
        for p in primes_le_n:
            assert b_pulse_z(p ** l_depths[str(p)], a_fac) == 1

        # Exact channel-lock fraction over (p <= N, r in [1, A)): v_p(r) < L_p(N)
        locked_channels = 0
        total_channels = len(primes_le_n) * (a_fac - 1)
        for p in primes_le_n:
            pk_lock = p ** l_depths[str(p)]
            # Count r in [1, A) divisible by pk_lock via exact floor quotient (A - 1) // pk_lock
            carry_slots = (a_fac - 1) // pk_lock
            locked_channels += (a_fac - 1) - carry_slots
        lock_pct = round(100.0 * locked_channels / total_channels, 3)

        row: Dict[str, Any] = {
            "N": n_stage,
            "A_factorial": a_fac,
            "A_squared_causal_horizon": a_fac * a_fac,
            "Q1_wave1_sqrt_2A_minus_1": math.isqrt(2 * a_fac - 1),
            "legendre_depths_L_p_N": l_depths,
            "incorporated_padic_channel_lock_pct": lock_pct,
        }
        if n_stage < 7:
            a_next = factorial_int(n_stage + 1)
            # Verify exact wave-tiling partition [0, (N+1)!) = disjoint union of (N+1) waves of N!
            tiles_union_count = 0
            for t_wave in range(n_stage + 1):
                lo_t = t_wave * a_fac
                hi_t = (t_wave + 1) * a_fac
                assert hi_t - lo_t == a_fac
                tiles_union_count += hi_t - lo_t
            assert tiles_union_count == a_next

            primes_next = [p for p in master_primes if p <= n_stage + 1]
            newly_absorbed = [p for p in primes_next if p not in primes_le_n]
            delta_depths = {
                str(p): legendre_factorial_depth(n_stage + 1, p) - l_depths.get(str(p), 0)
                for p in primes_next
            }
            row["promotion_to"] = f"{n_stage + 1}!"
            row["wave_tiling_waves_count"] = n_stage + 1
            row["newly_absorbed_prime"] = newly_absorbed
            row["wake_up_depth_deltas"] = delta_depths
            row["horizon_jump_factor"] = (n_stage + 1) * (n_stage + 1)
        promotion_spectrum.append(row)

    return {
        "three_tier_causal_horizon_audits": tier_audits,
        "promotion_wake_up_spectrum": promotion_spectrum,
    }


# ---------------------------------------------------------------------------
# Part A.3: Pre-Primality Shadow Closure-Words (Single-Arm & E00..E10 MUR)
# ---------------------------------------------------------------------------


def _analyze_single_arm_closure_word(
    lo_incl: int,
    hi_excl: int,
    width_w: int,
    n_stage_cutoff: int,
    primes_le_n: Sequence[int],
    ext_primes_le_w: Sequence[int],
    master_primes: Sequence[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Pre-primality closure-word analyzer on [lo_incl, hi_excl) BEFORE reading primality labels.
    Separates absorbed p <= N depth, external q^k (k>=2), multi-hit (N < q <= W/2),
    and single-hit (W/2 < q <= W) external Wave-0 primes.
    """
    half_w = width_w // 2
    multi_hit_q = [q for q in ext_primes_le_w if n_stage_cutoff < q <= half_w]
    single_hit_q = [q for q in ext_primes_le_w if half_w < q <= width_w]
    l_depths = {p: legendre_factorial_depth(n_stage_cutoff, p) for p in primes_le_n}

    total_slots = hi_excl - lo_incl
    inc_eliminated = 0
    inc_locked_slots = 0  # at least one p <= N has 1 <= v_p < L_p(N) (or 0 < v_p)
    inc_carry_slots = 0   # at least one p <= N has v_p >= L_p(N)
    u_w_count = 0

    multi_hit_closures = 0
    single_hit_closures = 0
    higher_exp_ext_slots = 0
    higher_exp_by_k: Counter[int] = Counter()
    unresolved_after_w0 = 0

    # Pre-primality closure-word signature: tuple of external hitting primes <= min(W, isqrt(hi))
    unique_closure_words: Set[Tuple[int, ...]] = set()
    cur_surv_run = 0
    max_surv_run = 0
    chi4_surv_sum = 0
    chi4_multi_dep_sum = 0
    chi4_single_dep_sum = 0

    # Also track additive conservation V_{q_0} = D_multi + D_single + V_W
    for x_val in range(lo_incl, hi_excl):
        receipts.closure_word_mur_checks += 1
        t_wave = x_val // width_w
        r_slot = x_val - width_w * t_wave

        # Step 1: Absorbed incorporated primes p <= N
        hit_inc = False
        has_lock_p = False
        has_carry_p = False
        for p in primes_le_n:
            u_cof = x_val // p
            rem = x_val - p * u_cof
            verify_wave_shear_witness(width_w, t_wave, r_slot, p, u_cof, rem, receipts)
            receipts.division_difference_pulses += 1
            if b_pulse_z(p, x_val) == 1:
                hit_inc = True
                vp = valuation_at_prime(x_val, p, receipts)
                if vp < l_depths[p]:
                    has_lock_p = True
                else:
                    has_carry_p = True
        if hit_inc:
            inc_eliminated += 1
            if has_lock_p:
                inc_locked_slots += 1
            if has_carry_p:
                inc_carry_slots += 1
            cur_surv_run = 0
            continue

        # Slot lies in U_W
        u_w_count += 1
        hits_q: List[int] = []
        first_ext_owner = 0
        max_ext_exp = 0

        for q in ext_primes_le_w:
            if q >= x_val:
                break
            u_cof = x_val // q
            rem = x_val - q * u_cof
            verify_wave_shear_witness(width_w, t_wave, r_slot, q, u_cof, rem, receipts)
            receipts.division_difference_pulses += 1
            if b_pulse_z(q, x_val) == 1:
                hits_q.append(q)
                if first_ext_owner == 0:
                    first_ext_owner = q
                vq = valuation_at_prime(x_val, q, receipts)
                if vq > max_ext_exp:
                    max_ext_exp = vq

        unique_closure_words.add(tuple(hits_q))
        if max_ext_exp >= 2:
            higher_exp_ext_slots += 1
            higher_exp_by_k[max_ext_exp] += 1

        if first_ext_owner == 0:
            unresolved_after_w0 += 1
            cur_surv_run += 1
            if cur_surv_run > max_surv_run:
                max_surv_run = cur_surv_run
            chi4_surv_sum += chi4_sign(x_val)
        else:
            cur_surv_run = 0
            if first_ext_owner <= half_w:
                multi_hit_closures += 1
                chi4_multi_dep_sum += chi4_sign(x_val)
            else:
                single_hit_closures += 1
                chi4_single_dep_sum += chi4_sign(x_val)

    # Additive conservation on U_W: |U_W| == multi_hit + single_hit + unresolved_after_w0
    assert u_w_count == multi_hit_closures + single_hit_closures + unresolved_after_w0
    # Signed chi4 conservation on U_W
    chi4_u_w = sum(
        chi4_sign(x_val)
        for x_val in range(lo_incl, hi_excl)
        if is_coprime_via_prime_pulses(x_val, primes_le_n, width_w, receipts)
    )
    assert chi4_u_w == chi4_multi_dep_sum + chi4_single_dep_sum + chi4_surv_sum

    return {
        "window": [lo_incl, hi_excl],
        "W": width_w,
        "total_slots": total_slots,
        "absorbed_inc_eliminated": inc_eliminated,
        "absorbed_locked_slots": inc_locked_slots,
        "absorbed_carry_slots": inc_carry_slots,
        "U_W_survivors": u_w_count,
        "multi_hit_q_range": [multi_hit_q[0], multi_hit_q[-1]] if multi_hit_q else [],
        "multi_hit_q_count": len(multi_hit_q),
        "single_hit_q_range": [single_hit_q[0], single_hit_q[-1]] if single_hit_q else [],
        "single_hit_q_count": len(single_hit_q),
        "multi_hit_first_owner_closures": multi_hit_closures,
        "single_hit_first_owner_closures": single_hit_closures,
        "higher_exp_q_k_ge2_slots": higher_exp_ext_slots,
        "higher_exp_q_k_ge2_density_in_U_W": round(higher_exp_ext_slots / max(1, u_w_count), 6),
        "higher_exp_depth_spectrum": {str(k): v for k, v in sorted(higher_exp_by_k.items())},
        "unresolved_after_W0_q_le_W": unresolved_after_w0,
        "max_surviving_run_slots": max_surv_run,
        "unique_closure_words": len(unique_closure_words),
        "chi4_U_W_conservation": {
            "chi4_U_W": chi4_u_w,
            "chi4_multi_dep": chi4_multi_dep_sum,
            "chi4_single_dep": chi4_single_dep_sum,
            "chi4_surv": chi4_surv_sum,
        },
    }


def _analyze_bilateral_mur_closure(
    e_val: int,
    lo_arm: int,
    hi_arm_excl: int,
    width_w: int,
    n_stage_cutoff: int,
    primes_le_n: Sequence[int],
    ext_primes_le_w: Sequence[int],
    master_primes: Sequence[int],
    receipts: NativeOperatorReceipts,
    full_omc_verify: bool,
) -> Dict[str, Any]:
    """
    Pre-primality bilateral MUR 180-deg closure-word analyzer on odd a in [lo_arm, hi_arm_excl)
    paired with E - a, separating incorporated p <= N, q^k (k>=2) residual density (including
    R5/R11 vs R1 square-rail split), and multi-hit (<= W/2) vs single-hit (W/2 < q <= W)
    closures across the 3-pair Mod-12 split (E00/E06, E04/E10, E02/E08).
    """
    mod12 = e_val % 12
    rail = f"E{mod12:02d}"
    if mod12 in (0, 6):
        mod12_group = "3fac_anchor_E00_E06"
    elif mod12 in (4, 10):
        mod12_group = "extremis_E04_E10"
    else:
        mod12_group = "square_group_E02_E08"

    half_w = width_w // 2
    sqrt_e = math.isqrt(e_val)
    # Odd candidates a in [lo_arm, hi_arm_excl) coprime to E (and >= 3)
    start_a = lo_arm if (lo_arm & 1) == 1 else lo_arm + 1
    if start_a < 3:
        start_a = 3

    e_primes = [q for q in master_primes if q <= e_val and q * q <= e_val and b_pulse_z(q, e_val) == 1]
    # Include large prime factor of E if any (not needed for odd a < E/2 if q | a -> q | E)
    # Check exact coprimality of a with E via primes <= hi_arm_excl dividing E
    e_div_primes = [q for q in master_primes if q < hi_arm_excl and b_pulse_z(q, e_val) == 1]

    w_win_odds: List[int] = []
    for a_val in range(start_a, hi_arm_excl, 2):
        cop_e = True
        for q in e_div_primes:
            if b_pulse_z(q, a_val) == 1:
                cop_e = False
                break
        if cop_e:
            w_win_odds.append(a_val)

    inc_bilateral_hits = 0
    owner3_hits_gt3 = 0
    u_w_bilateral_survivors = 0
    multi_hit_bilateral_closures = 0
    single_hit_bilateral_closures = 0
    unresolved_after_w0 = 0
    q_k_ge2_any_arm = 0
    q_k_ge2_r1_rail = 0
    q_k_ge2_r5_r11_rail = 0
    unique_bilateral_words: Set[Tuple[Tuple[int, ...], Tuple[int, ...]]] = set()

    # Exact OMC 6-cardinality check when full_omc_verify=True (all primes <= sqrt_e)
    p_low_cnt = 0
    p_up_cnt = 0
    a_miss_cnt = 0
    cc_cnt = 0
    w_exact_cnt = 0

    primes_sqrt_e = [q for q in master_primes if q <= sqrt_e]

    for a_val in w_win_odds:
        b_val = e_val - a_val
        receipts.closure_word_mur_checks += 1

        # Pre-primality incorporated screen (p <= N, proper p < arm)
        hit_inc_a = any(p < a_val and b_pulse_z(p, a_val) == 1 for p in primes_le_n)
        hit_inc_b = any(p < b_val and b_pulse_z(p, b_val) == 1 for p in primes_le_n)
        if a_val > 3 and (b_pulse_z(3, a_val) == 1 or b_pulse_z(3, b_val) == 1):
            owner3_hits_gt3 += 1

        if hit_inc_a or hit_inc_b:
            inc_bilateral_hits += 1
        else:
            u_w_bilateral_survivors += 1
            hits_a: List[int] = []
            hits_b: List[int] = []
            first_bilat_q = 0
            has_qk_arm = False
            has_qk_r1 = False
            has_qk_r5_11 = False

            for q in ext_primes_le_w:
                receipts.division_difference_pulses += 2
                ha = q < a_val and b_pulse_z(q, a_val) == 1
                hb = q < b_val and b_pulse_z(q, b_val) == 1
                if ha:
                    hits_a.append(q)
                    if valuation_at_prime(a_val, q, receipts) >= 2:
                        has_qk_arm = True
                        if a_val % 6 == 1:
                            has_qk_r1 = True
                        elif a_val % 6 == 5:
                            has_qk_r5_11 = True
                if hb:
                    hits_b.append(q)
                    if valuation_at_prime(b_val, q, receipts) >= 2:
                        has_qk_arm = True
                        if b_val % 6 == 1:
                            has_qk_r1 = True
                        elif b_val % 6 == 5:
                            has_qk_r5_11 = True
                if (ha or hb) and first_bilat_q == 0:
                    first_bilat_q = q

            unique_bilateral_words.add((tuple(hits_a), tuple(hits_b)))
            if has_qk_arm:
                q_k_ge2_any_arm += 1
            if has_qk_r1:
                q_k_ge2_r1_rail += 1
            if has_qk_r5_11:
                q_k_ge2_r5_r11_rail += 1

            if first_bilat_q == 0:
                unresolved_after_w0 += 1
            elif first_bilat_q <= half_w:
                multi_hit_bilateral_closures += 1
            else:
                single_hit_bilateral_closures += 1

        if full_omc_verify:
            pa_ok = tdm_endpoint_pulse(sqrt_e, a_val, primes_sqrt_e, receipts) == 1
            pb_ok = tdm_endpoint_pulse(sqrt_e, b_val, primes_sqrt_e, receipts) == 1
            if pa_ok:
                p_low_cnt += 1
            if pb_ok:
                p_up_cnt += 1
            if pa_ok and pb_ok:
                w_exact_cnt += 1
            elif pa_ok and not pb_ok:
                a_miss_cnt += 1
            elif (not pa_ok) and (not pb_ok):
                cc_cnt += 1

    if mod12 in (0, 6):
        assert owner3_hits_gt3 == 0  # 3!-Anchor Owner-3 shadow = 0 on a > 3
    if mod12 in (4, 10):
        assert q_k_ge2_r1_rail == 0  # Extremis E04/E10 zero R1 rail

    assert u_w_bilateral_survivors == (
        multi_hit_bilateral_closures + single_hit_bilateral_closures + unresolved_after_w0
    )

    out: Dict[str, Any] = {
        "E": e_val,
        "rail": rail,
        "mod12_group": mod12_group,
        "arm_window": [start_a, hi_arm_excl],
        "W": width_w,
        "W_win_size": len(w_win_odds),
        "owner3_hits_gt3": owner3_hits_gt3,
        "absorbed_inc_bilateral_hits": inc_bilateral_hits,
        "U_W_bilateral_survivors": u_w_bilateral_survivors,
        "multi_hit_bilateral_closures": multi_hit_bilateral_closures,
        "single_hit_bilateral_closures": single_hit_bilateral_closures,
        "q_k_ge2_any_arm": q_k_ge2_any_arm,
        "q_k_ge2_r1_rail": q_k_ge2_r1_rail,
        "q_k_ge2_r5_r11_rail": q_k_ge2_r5_r11_rail,
        "unresolved_after_W0_q_le_W": unresolved_after_w0,
        "unique_bilateral_closure_words": len(unique_bilateral_words),
    }
    if full_omc_verify:
        # #067 & #069 OMC 6-cardinality conservation laws
        assert p_low_cnt == w_exact_cnt + a_miss_cnt
        assert w_exact_cnt == p_low_cnt + p_up_cnt - len(w_win_odds) + cc_cnt
        out["omc_6_cardinalities"] = {
            "W_win": len(w_win_odds),
            "P_low": p_low_cnt,
            "P_up": p_up_cnt,
            "A_miss": a_miss_cnt,
            "CC": cc_cnt,
            "W_E": w_exact_cnt,
        }
    return out


def run_part_a3_closure_words(
    master_primes: Sequence[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Run 5UP ShallowVoid v2.3 corridor verification + single-arm aligned closure-words +
    bilateral MUR 180-deg closure-words across the E00..E10 3-pair Mod-12 split.
    """
    # 1. Exact 5UP v2.3 W=210 gap fixtures
    w210_primes_inc = [2, 3, 5, 7]
    fiveup_fixtures_spec = [
        (1327, 34, 6, 2, 4, 31),
        (1033, 34, 6, 0, None, None),
        (1039, 34, 6, 1, None, None),
        (31397, 72, 15, 3, 12, 163),
    ]
    fiveup_results: List[Dict[str, Any]] = []
    for p_start, gap_g, exp_v7, exp_shallow, exp_late, exp_last in fiveup_fixtures_spec:
        interior_odds = [n for n in range(p_start + 2, p_start + gap_g, 2)]
        v_q0 = [
            n
            for n in interior_odds
            if is_coprime_via_prime_pulses(n, w210_primes_inc, 210, receipts)
        ]
        assert len(v_q0) == exp_v7
        # Sequential closure deposits D_q up to 1000
        remaining = list(v_q0)
        d11 = 0
        d13 = 0
        late_cnt = 0
        last_owner = 0
        chi4_v0 = sum(chi4_sign(n) for n in v_q0)
        chi4_dep_acc = 0
        for q in master_primes:
            if q <= 7 or q > 1000:
                continue
            closed_here = [n for n in remaining if q < n and b_pulse_z(q, n) == 1]
            receipts.division_difference_pulses += len(remaining)
            if closed_here:
                last_owner = q
                chi4_dep_acc += sum(chi4_sign(n) for n in closed_here)
                if q == 11:
                    d11 += len(closed_here)
                elif q == 13:
                    d13 += len(closed_here)
                else:
                    late_cnt += len(closed_here)
                remaining = [n for n in remaining if not (q < n and b_pulse_z(q, n) == 1)]
        shallow_h2 = d11 + d13
        if exp_late is not None:
            assert shallow_h2 == exp_shallow
            assert late_cnt == exp_late
            assert len(remaining) == 0
            assert last_owner == exp_last
            assert chi4_v0 == chi4_dep_acc
        else:
            assert d11 == exp_shallow  # 1033 has 0 11-closures, 1039 has 1 11-closure
        fiveup_results.append(
            {
                "p_start": p_start,
                "gap": gap_g,
                "V_7_initial": len(v_q0),
                "D_11": d11,
                "D_13": d13,
                "shallow_h2": shallow_h2,
                "late_closures": late_cnt,
                "final_unresolved": len(remaining),
                "last_owner": last_owner,
                "chi4_V7": chi4_v0,
            }
        )

    # 2. Single-arm aligned closure-words on Flog (4!..7!) and Plog (5#..11#)
    single_arm_cw: List[Dict[str, Any]] = []
    cw_configs = [
        ("Flog_4!_t1", 24, 24, 48, 4, [2, 3]),
        ("Flog_5!_t1", 120, 120, 240, 5, [2, 3, 5]),
        ("Flog_6!_t1", 720, 720, 1440, 6, [2, 3, 5]),
        ("Flog_7!_t1", 5040, 5040, 10080, 7, [2, 3, 5, 7]),
        ("Flog_7!_t500", 5040, 500 * 5040, 501 * 5040, 7, [2, 3, 5, 7]),
        ("Plog_5#_t1", 30, 30, 60, 5, [2, 3, 5]),
        ("Plog_7#_t1", 210, 210, 420, 7, [2, 3, 5, 7]),
        ("Plog_11#_t1", 2310, 2310, 4620, 11, [2, 3, 5, 7, 11]),
    ]
    for label, width_w, lo_i, hi_e, n_cut, fac_p in cw_configs:
        ext_q = [q for q in master_primes if n_cut < q <= width_w]
        res = _analyze_single_arm_closure_word(
            lo_i, hi_e, width_w, n_cut, fac_p, ext_q, master_primes, receipts
        )
        res["label"] = label
        single_arm_cw.append(res)

    # 3. Bilateral MUR 180-deg frames (E00..E10) across 720+, 14400+, 60060+, 518400+
    mur_bilateral_rows: List[Dict[str, Any]] = []
    ext_120 = [q for q in master_primes if 5 < q <= 120]
    ext_720 = [q for q in master_primes if 6 < q <= 720]
    for shift in (0, 2, 4, 6, 8, 10):
        e_720 = 720 + shift
        mur_bilateral_rows.append(
            _analyze_bilateral_mur_closure(
                e_720, 3, e_720 // 2, 120, 5, [2, 3, 5], ext_120, master_primes, receipts, True
            )
        )
    for shift in (0, 2, 4, 6, 8, 10):
        e_14k = 14_400 + shift
        mur_bilateral_rows.append(
            _analyze_bilateral_mur_closure(
                e_14k, 3, e_14k // 2, 120, 5, [2, 3, 5], ext_120, master_primes, receipts, True
            )
        )
    for base_e in (60_060, 518_400):
        for shift in (0, 2, 4, 6, 8, 10):
            e_val = base_e + shift
            mur_bilateral_rows.append(
                _analyze_bilateral_mur_closure(
                    e_val, 720, 1440, 720, 6, [2, 3, 5], ext_720, master_primes, receipts, False
                )
            )

    # Summarize Mod-12 3-pair group aggregates
    mod12_summary: Dict[str, Any] = {}
    for grp in ("3fac_anchor_E00_E06", "extremis_E04_E10", "square_group_E02_E08"):
        rows_g = [r for r in mur_bilateral_rows if r["mod12_group"] == grp]
        mod12_summary[grp] = {
            "targets": len(rows_g),
            "total_owner3_gt3": sum(r["owner3_hits_gt3"] for r in rows_g),
            "total_U_W_survivors": sum(r["U_W_bilateral_survivors"] for r in rows_g),
            "total_q_k_ge2_any_arm": sum(r["q_k_ge2_any_arm"] for r in rows_g),
            "total_q_k_ge2_r1_rail": sum(r["q_k_ge2_r1_rail"] for r in rows_g),
            "total_q_k_ge2_r5_r11_rail": sum(r["q_k_ge2_r5_r11_rail"] for r in rows_g),
            "total_multi_hit_closures": sum(r["multi_hit_bilateral_closures"] for r in rows_g),
            "total_single_hit_closures": sum(r["single_hit_bilateral_closures"] for r in rows_g),
        }

    return {
        "fiveup_v23_w210_fixtures": fiveup_results,
        "single_arm_aligned_closure_words": single_arm_cw,
        "bilateral_mur_mod12_summary": mod12_summary,
        "bilateral_mur_targets": mur_bilateral_rows,
    }


# ---------------------------------------------------------------------------
# Part A.4: Exact Discrete Newtonian Finite Differences (Delta^k) & Energy
# ---------------------------------------------------------------------------


def _forward_differences(seq: Sequence[int], max_order: int = 4) -> Dict[int, List[int]]:
    out: Dict[int, List[int]] = {}
    cur = list(seq)
    for k in range(1, max_order + 1):
        if len(cur) < 2:
            out[k] = []
            break
        nxt = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
        out[k] = nxt
        cur = nxt
    return out


def _binom_int(n_val: int, k_val: int) -> int:
    if k_val < 0 or k_val > n_val:
        return 0
    num = 1
    den = 1
    for i in range(1, k_val + 1):
        num *= (n_val - i + 1)
        den *= i
    return num // den


def run_part_a4_newtonian_delta_and_energy(
    master_primes: Sequence[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Compute exact discrete Newtonian finite differences (Delta^k) and energy invariants
    on E-relative local frames (2 -> floor(sqrt(E))) with ZERO Mertens patches and ZERO
    Band-2 seam splits.
    """
    frame_rows: List[Dict[str, Any]] = []
    # 1. Unified 2 -> sqrt(E) survivor sequence V_j on E-relative local frames
    targets = [
        ("full_720", 720, 3, 360),
        ("full_722", 722, 3, 361),
        ("full_724", 724, 3, 362),
        ("full_14400", 14_400, 3, 7200),
        ("full_14402", 14_402, 3, 7201),
        ("full_14404", 14_404, 3, 7202),
        ("local_60060", 60_060, 720, 1440),
        ("local_60062", 60_062, 720, 1440),
        ("local_60064", 60_064, 720, 1440),
    ]

    delta2_sign_reversals_total = 0

    for label, e_val, lo_a, hi_a_excl in targets:
        sqrt_e = math.isqrt(e_val)
        q_seq = [q for q in master_primes if q <= sqrt_e]
        start_a = lo_a if (lo_a & 1) == 1 else lo_a + 1
        # Initial odd pairs (a, E - a)
        active_pairs = [(a_val, e_val - a_val) for a_val in range(start_a, hi_a_excl, 2)]
        v_seq: List[int] = [len(active_pairs)]
        deposits: List[int] = []
        for q in q_seq:
            nxt_pairs: List[Tuple[int, int]] = []
            for a_val, b_val in active_pairs:
                receipts.division_difference_pulses += 2
                hit_a = (q < a_val) and (b_pulse_z(q, a_val) == 1)
                hit_b = (q < b_val) and (b_pulse_z(q, b_val) == 1)
                if not (hit_a or hit_b):
                    nxt_pairs.append((a_val, b_val))
            deposits.append(len(active_pairs) - len(nxt_pairs))
            v_seq.append(len(nxt_pairs))
            active_pairs = nxt_pairs

        # Exact Newtonian finite differences Delta^1..Delta^4
        diffs = _forward_differences(v_seq, max_order=4)
        d1 = diffs[1]
        d2 = diffs[2]
        assert len(d1) == len(deposits)
        for idx_j in range(len(deposits)):
            assert d1[idx_j] == -deposits[idx_j]
        assert v_seq[0] - v_seq[-1] == sum(deposits)

        # Verify exact Newton-Gregory binomial reconstruction on V_0..V_m (m = min(8, len-1))
        m_max = min(8, len(v_seq) - 1)
        all_diffs_full = _forward_differences(v_seq[: m_max + 1], max_order=m_max)
        for m_idx in range(1, m_max + 1):
            recon = v_seq[0] + sum(
                _binom_int(m_idx, k_ord) * all_diffs_full[k_ord][0]
                for k_ord in range(1, m_idx + 1)
            )
            assert recon == v_seq[m_idx]

        # Exact discrete energies
        e_diff1 = sum(x * x for x in d1)
        e_diff2 = sum(x * x for x in d2)
        total_dep = sum(deposits)
        cs_dep = Fraction(len(deposits) * e_diff1, total_dep * total_dep) if total_dep > 0 else Fraction(0)
        assert cs_dep >= 1

        neg_d2 = sum(1 for x in d2 if x < 0)
        pos_d2 = sum(1 for x in d2 if x > 0)
        if neg_d2 > 0:
            delta2_sign_reversals_total += 1

        receipts.newtonian_delta_energy_checks += 1
        frame_rows.append(
            {
                "label": label,
                "E": e_val,
                "sqrt_E": sqrt_e,
                "q_clock_steps": len(q_seq),
                "V_0_initial": v_seq[0],
                "V_final_PA_PA": v_seq[-1],
                "total_deposit": total_dep,
                "E_diff1_L2_deposit_energy": e_diff1,
                "E_diff2_bending_energy": e_diff2,
                "cauchy_schwarz_deposit_ratio": str(cs_dep),
                "cauchy_schwarz_deposit_float": round(float(cs_dep), 6),
                "Delta2_min": min(d2) if d2 else 0,
                "Delta2_max": max(d2) if d2 else 0,
                "Delta2_neg_steps": neg_d2,
                "Delta2_pos_steps": pos_d2,
                "Delta3_at_0": diffs[3][0] if diffs[3] else 0,
                "Delta4_at_0": diffs[4][0] if diffs[4] else 0,
            }
        )

    # 2. Exact Discrete Bilateral Reset-Block Additive Energy Invariants (H = 720, Delta = 120; H = 5040, Delta = 720)
    reset_blocks: List[Dict[str, Any]] = []
    for h_anchor, delta_w in ((720, 120), (5040, 720)):
        # Odd primes in [3, h_anchor) and [3, h_anchor + delta_w)
        p_set = {p for p in master_primes if 3 <= p < h_anchor + delta_w}
        w_vals: List[int] = []
        for e_val in range(h_anchor + 2, h_anchor + delta_w + 1, 2):
            cnt_e = 0
            for a_val in range(3, e_val // 2 + 1, 2):
                if a_val in p_set and (e_val - a_val) in p_set:
                    cnt_e += 1
            # Use strict a < E/2 (distinct PA-PA pairs matching OMC W(E), or ordered count)
            cnt_strict = sum(
                1
                for a_val in range(3, e_val // 2, 2)
                if a_val in p_set and (e_val - a_val) in p_set
            )
            w_vals.append(cnt_strict)

        diffs_w = _forward_differences(w_vals, max_order=2)
        first_moment = sum(w_vals)
        second_moment_energy = sum(w * w for w in w_vals)
        l2_diff1_w = sum(d * d for d in diffs_w[1])
        mean_w = Fraction(first_moment, len(w_vals))
        cs_energy_ratio = Fraction(len(w_vals) * second_moment_energy, first_moment * first_moment)
        receipts.newtonian_delta_energy_checks += 1
        reset_blocks.append(
            {
                "H": h_anchor,
                "Delta": delta_w,
                "E_range": [h_anchor + 2, h_anchor + delta_w],
                "targets_count": len(w_vals),
                "min_W_E": min(w_vals),
                "max_W_E": max(w_vals),
                "first_moment_sum_W": first_moment,
                "mean_W_float": round(float(mean_w), 4),
                "second_moment_additive_energy": second_moment_energy,
                "L2_step_diff1_energy": l2_diff1_w,
                "cauchy_schwarz_W_energy_ratio": round(float(cs_energy_ratio), 6),
                "max_abs_Delta1_step": max(abs(x) for x in diffs_w[1]),
            }
        )

    assert delta2_sign_reversals_total == len(frame_rows)

    return {
        "e_relative_newtonian_frames": frame_rows,
        "reset_block_additive_energy_invariants": reset_blocks,
        "delta2_oscillatory_frames_count": delta2_sign_reversals_total,
    }


# ---------------------------------------------------------------------------
# Part B: Local Shadow Weave -> Local Prime Builder Feedback Loop (Zero Oracle)
# ---------------------------------------------------------------------------


def run_part_b_shadow_weave_prime_builder(
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Zero-external-oracle Local Prime Builder wired directly to W4's
    `transport_wave_shadow_braid` and `BraidShadowWeaveTransport` (`B3_SQUIER`,
    `B4_SQUIER`, `LKB4`, `LKB5`). Measures scale-sharpening across 3! -> 7! and
    5# -> 11# plus high-wave slices inside [W, W^2).
    """
    # Step 0: Bootstrap Wave-0 from zero external prime oracle up to 5,040
    t_boot0 = time.perf_counter()
    internal_primes_max = build_wave0_primes_zero_oracle(5040, receipts)
    # Post-hoc independent #020 check on discovered Wave-0 primes
    for p_val in internal_primes_max:
        assert tdm_endpoint_pulse(p_val, p_val, internal_primes_max, receipts) == 1
    t_boot1 = time.perf_counter()

    # Exact feedback-loop chain across Flog (3!..7!) and Plog (5#..11#)
    stage_configs = [
        ("Flog_3!", "Flog", 3, 6, [2, 3], [1, 2, 5]),
        ("Flog_4!", "Flog", 4, 24, [2, 3], [1, 5, 22]),
        ("Flog_5!", "Flog", 5, 120, [2, 3, 5], [1, 30, 118]),
        ("Flog_6!", "Flog", 6, 720, [2, 3, 5], [1, 180, 718]),
        ("Flog_7!", "Flog", 7, 5040, [2, 3, 5, 7], [1, 1260, 5038]),
        ("Plog_5#", "Plog", 5, 30, [2, 3, 5], [1, 10, 28]),
        ("Plog_7#", "Plog", 7, 210, [2, 3, 5, 7], [1, 70, 208]),
        ("Plog_11#", "Plog", 11, 2310, [2, 3, 5, 7, 11], [1, 577, 2308]),
    ]

    stage_results: List[Dict[str, Any]] = []
    mode_verification_rows: List[Dict[str, Any]] = []

    for label, family, n_param, width_w, fac_p, wave_indices in stage_configs:
        # Internal Wave-0 prime bank ONLY (< W), discovered with 0 external oracle
        w0_internal_primes = [p for p in internal_primes_max if p < width_w]
        u_w = [
            r
            for r in range(1, width_w)
            if is_coprime_via_prime_pulses(r, fac_p, width_w, receipts)
        ]
        # Zero-shear constructive p_{n+1}
        cand_gt1 = [r for r in u_w if r > 1] + [width_w + 1]
        p_next_constructive = cand_gt1[0]
        assert p_next_constructive > n_param
        if width_w >= 6:
            assert p_next_constructive in w0_internal_primes
        receipts.local_prime_builder_promotions += 1

        ext_w0_primes = [q for q in w0_internal_primes if q > n_param]
        shallow_two = ext_w0_primes[:2]

        wave_slices_out: List[Dict[str, Any]] = []
        for t_wave in wave_indices:
            hi_excl = (t_wave + 1) * width_w
            sqrt_hi = math.isqrt(hi_excl - 1)
            assert sqrt_hi < width_w  # Wave-0 causal closure below W^2
            active_primes_t = [q for q in ext_w0_primes if q <= sqrt_hi]
            if not active_primes_t:
                active_primes_t = [ext_w0_primes[0]] if ext_w0_primes else [p_next_constructive]

            # 1. Full wave-t Local Prime Builder evaluation on ALL U_W slots (zero oracle)
            pre_u_w_count = len(u_w)
            pre_shallow_survivors = 0
            pre_shallow_composites = 0
            pre_u_w_composites = 0
            pre_u_w_qk_composites = 0
            pre_shallow_qk_composites = 0

            built_primes: List[int] = []
            true_primes_posthoc: List[int] = []
            pulses_short_circuit = 0
            pulses_full_weave = 0

            for r_slot in u_w:
                x_val = width_w * t_wave + r_slot
                # Post-hoc exact truth via #020 tdm_endpoint_pulse (NEVER used inside builder)
                is_true_p = tdm_endpoint_pulse(sqrt_hi, x_val, w0_internal_primes, receipts) == 1
                if is_true_p:
                    true_primes_posthoc.append(x_val)
                else:
                    pre_u_w_composites += 1
                    # Check if x_val has higher-exponent q^k (k >= 2)
                    has_qk = False
                    for q in active_primes_t:
                        if q * q > x_val:
                            break
                        if b_pulse_z(q * q, x_val) == 1:
                            has_qk = True
                            break
                    if has_qk:
                        pre_u_w_qk_composites += 1

                # Shallow pre-weave screen (incorporated + first 2 external primes)
                shallow_surv = True
                for q in shallow_two:
                    if q < x_val and b_pulse_z(q, x_val) == 1:
                        shallow_surv = False
                        break
                if shallow_surv:
                    pre_shallow_survivors += 1
                    if not is_true_p:
                        pre_shallow_composites += 1
                        has_qk_sh = any(
                            q * q <= x_val and b_pulse_z(q * q, x_val) == 1
                            for q in active_primes_t
                        )
                        if has_qk_sh:
                            pre_shallow_qk_composites += 1

                # Full Wave-0 Local Shadow Weave (with #013 witness)
                hit_full = False
                for q in active_primes_t:
                    pulses_short_circuit += 1
                    u_cof = x_val // q
                    rem = x_val - q * u_cof
                    verify_wave_shear_witness(width_w, t_wave, r_slot, q, u_cof, rem, receipts)
                    receipts.division_difference_pulses += 1
                    if b_pulse_z(q, x_val) == 1 and q < x_val:
                        hit_full = True
                        break
                pulses_full_weave += len(active_primes_t)
                if not hit_full:
                    built_primes.append(x_val)

            # Precision / recall & post-weave composite leakage
            tp = sum(1 for x in built_primes if x in set(true_primes_posthoc))
            fp = len(built_primes) - tp
            fn = len(true_primes_posthoc) - tp
            assert fp == 0 and fn == 0 and tp == len(true_primes_posthoc)
            precision = 1.0
            recall = 1.0

            # 2. Wire W4's BraidShadowWeaveTransport (`B4_SQUIER` primary) on representative U_W slice
            slice_u = u_w[: min(48, len(u_w))]
            tr_b4 = BraidShadowWeaveTransport(width_w, mode="B4_SQUIER", receipts=receipts)
            b4_built: List[int] = []
            b4_truth: List[int] = []
            for r_slot in slice_u:
                res_b4 = tr_b4.step(t_wave, r_slot, active_primes_t, short_circuit_on_hit=True)
                x_val = res_b4["slot_value"]
                assert res_b4["squier_unitarity_exact_zero"] is True
                if res_b4["is_shadow_survivor"]:
                    b4_built.append(x_val)
                if tdm_endpoint_pulse(sqrt_hi, x_val, w0_internal_primes, receipts) == 1:
                    b4_truth.append(x_val)
            assert b4_built == b4_truth
            cert_b4 = tr_b4.state_certificate()
            assert cert_b4["max_squier_residual"] == 0.0
            assert cert_b4["cumulative_eig_unit_err"] < 1e-6

            mid_n = width_w * t_wave + (width_w // 2)
            local_density = len(built_primes) / float(width_w)
            inv_ln_n = 1.0 / math.log(float(mid_n))

            wave_slices_out.append(
                {
                    "t_wave": t_wave,
                    "interval": [t_wave * width_w, hi_excl],
                    "sqrt_hi": sqrt_hi,
                    "active_w0_primes_used": len(active_primes_t),
                    "U_W_slots": pre_u_w_count,
                    "before_weave_U_W_composite_leakage": pre_u_w_composites,
                    "before_weave_U_W_leakage_rate": round(pre_u_w_composites / pre_u_w_count, 6),
                    "before_weave_shallow_h2_composite_leakage": pre_shallow_composites,
                    "before_weave_shallow_h2_leakage_rate": round(
                        pre_shallow_composites / max(1, pre_shallow_survivors), 6
                    ),
                    "higher_exp_qk_composites_in_U_W": pre_u_w_qk_composites,
                    "higher_exp_qk_share_of_U_W": round(pre_u_w_qk_composites / pre_u_w_count, 6),
                    "higher_exp_qk_after_shallow_h2": pre_shallow_qk_composites,
                    "after_full_weave_certified_primes": len(built_primes),
                    "after_full_weave_composite_leakage": fp,
                    "precision": precision,
                    "recall": recall,
                    "pulses_short_circuit_per_certified_prime": round(
                        pulses_short_circuit / max(1, len(built_primes)), 4
                    ),
                    "pulses_full_weave_per_certified_prime": round(
                        pulses_full_weave / max(1, len(built_primes)), 4
                    ),
                    "local_prime_density": round(local_density, 6),
                    "one_over_ln_N": round(inv_ln_n, 6),
                    "density_over_1_over_ln_N": round(local_density / inv_ln_n, 4),
                    "w4_b4_squier_slice_cert": {
                        "slots_transported": cert_b4["step_count"],
                        "slice_certified_primes": cert_b4["survivor_count"],
                        "max_squier_residual": cert_b4["max_squier_residual"],
                        "cumulative_eig_unit_err": cert_b4["cumulative_eig_unit_err"],
                        "max_slot_laurent_terms": cert_b4["max_slot_laurent_terms"],
                        "unique_slot_fingerprints": cert_b4["unique_slot_fingerprints"],
                    },
                }
            )

        # Cross-verify all 4 primary W4 transport modes (B3_SQUIER, B4_SQUIER, LKB4, LKB5) on Wave t=1
        slice_multi = u_w[: min(16, len(u_w))]
        active_t1 = [q for q in ext_w0_primes if q <= math.isqrt(2 * width_w - 1)]
        if not active_t1:
            active_t1 = [p_next_constructive]
        mode_certs: Dict[str, Any] = {}
        for mode_name in ("B3_SQUIER", "B4_SQUIER", "LKB4", "LKB5"):
            assert mode_name in VALID_MODES
            tr_m = BraidShadowWeaveTransport(width_w, mode=mode_name, receipts=receipts)
            m_survivors = 0
            for r_slot in slice_multi:
                res_m = tr_m.step(1, r_slot, active_t1, short_circuit_on_hit=True)
                if mode_name in ("B3_SQUIER", "B4_SQUIER"):
                    assert res_m["squier_unitarity_exact_zero"] is True
                else:
                    assert res_m["lkb_l1_norm_sum"] >= res_m["lkb_dim"]
                if res_m["is_shadow_survivor"]:
                    m_survivors += 1
            cert_m = tr_m.state_certificate()
            mode_certs[mode_name] = {
                "steps": cert_m["step_count"],
                "survivors": cert_m["survivor_count"],
                "max_squier_residual": cert_m["max_squier_residual"],
                "cumulative_eig_unit_err": cert_m["cumulative_eig_unit_err"],
                "max_slot_laurent_terms": cert_m["max_slot_laurent_terms"],
                "unique_slot_fingerprints": cert_m["unique_slot_fingerprints"],
            }
        # Confirm identical survivor count across all 4 braid transport modes
        assert len({mode_certs[m]["survivors"] for m in mode_certs}) == 1
        mode_verification_rows.append({"ladder": label, "W": width_w, "modes": mode_certs})

        stage_results.append(
            {
                "ladder": label,
                "family": family,
                "W": width_w,
                "W0_internal_primes_count": len(w0_internal_primes),
                "p_next_promoted": p_next_constructive,
                "wave_slices": wave_slices_out,
            }
        )

    # Exact Feedback-Loop Closure Capstone Verification (Flog 3! -> 7!)
    # Verify Wave-0 primes + Local Prime Builder waves cover [2, W^2) without external oracle
    # Verified exhaustively on 3! = 6 (W^2=36), 4! = 24 (W^2=576), 5! = 120 (W^2=14,400)
    closure_capstones: List[Dict[str, Any]] = []
    for n_stage in (3, 4, 5):
        width_w = factorial_int(n_stage)
        fac_p = [p for p in internal_primes_max if p <= n_stage]
        w0_primes = [p for p in internal_primes_max if p < width_w]
        ext_w0 = [p for p in w0_primes if p > n_stage]
        u_w = [
            r
            for r in range(1, width_w)
            if is_coprime_via_prime_pulses(r, fac_p, width_w, receipts)
        ]
        all_built_primes: List[int] = list(w0_primes)
        for t_wave in range(1, width_w):
            sqrt_hi = math.isqrt((t_wave + 1) * width_w - 1)
            active_t = [q for q in ext_w0 if q <= sqrt_hi]
            for r_slot in u_w:
                x_val = width_w * t_wave + r_slot
                hit = False
                for q in active_t:
                    if q * q > x_val:
                        break
                    receipts.division_difference_pulses += 1
                    if b_pulse_z(q, x_val) == 1:
                        hit = True
                        break
                if not hit:
                    all_built_primes.append(x_val)
        # Independent post-hoc check against full Wave-0 build up to W^2
        truth_w2 = build_wave0_primes_zero_oracle(width_w * width_w, receipts)
        assert all_built_primes == truth_w2
        closure_capstones.append(
            {
                "N": n_stage,
                "W": width_w,
                "causal_horizon_W2": width_w * width_w,
                "primes_built_below_W2": len(all_built_primes),
                "exact_match_to_W2": True,
            }
        )

    return {
        "zero_oracle_w0_bootstrap_5040_count": len(internal_primes_max),
        "bootstrap_seconds_excluded_from_results": False,
        "flog_plog_builder_stages": stage_results,
        "w4_multimode_braid_verification": mode_verification_rows,
        "exact_feedback_loop_closure_to_W2": closure_capstones,
        "_bootstrap_elapsed_internal": t_boot1 - t_boot0,
    }


# ---------------------------------------------------------------------------
# Built-In NFF-LAW-2c+ Self-Audit
# ---------------------------------------------------------------------------


def self_audit_nff_law_2c() -> Dict[str, Any]:
    """Verify 0 NFF-LAW-2c+ AST/regex violations on this producer script."""
    banned_names = {
        "build_" + "spf",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "rosser_" + "iwaniec",
        "selberg_" + "F",
        "buchstab_" + "f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "sym" + "py",
        "byte" + "array",
    }
    banned_flat = {"l" + "pf", "s" + "pf", "lpf_" + "arr", "spf_" + "arr", "spf_" + "table"}
    py_path = Path(__file__).resolve()
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))
    hits: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and node.id in banned_names:
            hits.append(f"{py_path.name}:{node.lineno}:banned_name:{node.id}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Name) and node.value.id in banned_flat:
                hits.append(f"{py_path.name}:{node.lineno}:banned_flat:{node.value.id}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                if len(node.args) >= 3 or any(kw.arg == "mod" for kw in node.keywords):
                    hits.append(f"{py_path.name}:{node.lineno}:banned_pow3")
        elif isinstance(node, ast.Slice) and node.step is not None:
            is_ok = (isinstance(node.step, ast.Constant) and isinstance(node.step.value, int)) or (
                isinstance(node.step, ast.UnaryOp)
                and isinstance(node.step.op, ast.USub)
                and isinstance(node.step.operand, ast.Constant)
                and node.step.operand.value == 1
            )
            if not is_ok:
                hits.append(f"{py_path.name}:{getattr(node, 'lineno', 1)}:banned_var_slice")
    csv_files = sorted(p for p in LAB_DIR.rglob("*.csv") if "__pycache__" not in p.parts)
    assert len(csv_files) == 0, f"Found banned CSV files: {csv_files}"
    assert len(hits) == 0, f"NFF-LAW-2c+ self-audit hits: {hits}"
    return {
        "audited_py_files": [py_path.name],
        "csv_files_count": len(csv_files),
        "total_forbidden_hits": len(hits),
        "audit_passed": True,
    }


def main() -> None:
    t0 = time.perf_counter()
    receipts = NativeOperatorReceipts()

    # Master Wave-0 primes up to 5040 + primes <= 750 for E=518,400+ checks (zero oracle)
    t_init0 = time.perf_counter()
    master_primes = build_wave0_primes_zero_oracle(5040, receipts)
    t_init1 = time.perf_counter()

    t_a1_0 = time.perf_counter()
    part_a1 = run_part_a1_zero_shear_and_batch_checks(master_primes, receipts)
    t_a1_1 = time.perf_counter()

    t_a2_0 = time.perf_counter()
    part_a2 = run_part_a2_causal_horizon_and_promotion(master_primes, receipts)
    t_a2_1 = time.perf_counter()

    t_a3_0 = time.perf_counter()
    part_a3 = run_part_a3_closure_words(master_primes, receipts)
    t_a3_1 = time.perf_counter()

    t_a4_0 = time.perf_counter()
    part_a4 = run_part_a4_newtonian_delta_and_energy(master_primes, receipts)
    t_a4_1 = time.perf_counter()

    t_b0 = time.perf_counter()
    part_b = run_part_b_shadow_weave_prime_builder(receipts)
    boot_elapsed = part_b.pop("_bootstrap_elapsed_internal")
    part_b.pop("bootstrap_seconds_excluded_from_results", None)
    t_b1 = time.perf_counter()

    self_audit = self_audit_nff_law_2c()
    t1 = time.perf_counter()

    results_payload: Dict[str, Any] = {
        "route": "J1_plus_MUR_zero_J_ESC_zero_Mertens_patches_zero_Band2_splits",
        "part_a1_zero_shear_prefix_and_batch_t4_t3": part_a1,
        "part_a2_three_tier_causal_horizon_and_promotion": part_a2,
        "part_a3_pre_primality_closure_words_and_mur_mod12": part_a3,
        "part_a4_newtonian_delta_k_and_energy_invariants": part_a4,
        "part_b_local_shadow_weave_prime_builder_feedback": part_b,
        "guardrails_and_positive_findings": {
            "R11-POS-GB1": (
                "Zero-Shear Wave-0 Prefix + 3-Tier Causal Wave-Horizon (Tier 1 x m, Tier 2 U_W x p_next, "
                "Tier 3 #067 LPF >= t^2 W) + Local Shadow Weave (W4 B3/B4 Squier + LKB4/LKB5) closes the "
                "zero-oracle feedback loop across Flog 3!..7! and Plog 5#..11# with precision=1.0, recall=1.0, "
                "0 composite leakage after full Wave-0 weave, and 0.0 Squier residual."
            ),
            "R11-POS-GB2": (
                "Pre-primality closure-word separation isolates incorporated p-adic lock (>78-87%), "
                "higher-exponent q^k (k>=2) drop-off across high-wave [W, W^2) slices, multi-hit (<= W/2) "
                "vs. single-hit (W/2 < q <= W) external Wave-0 operators, and 3-pair Mod-12 structural locks "
                "(E00/E06 Owner-3=0 on a>3; E04/E10 0 R1 squares)."
            ),
            "R11-GUARD-GB1": (
                "Direct discrete Newtonian Delta^2 V_j on unsplit 2 -> floor(sqrt(E)) E-relative local frames "
                "(0 Mertens patches, 0 Band-2 seam splits) exhibits persistent sign reversals across all tested "
                "frames due to local prime-gap / nu_q(E) jumps, bounding naive unsplit Delta^2 deceleration."
            ),
        },
    }

    results_sha256 = hashlib.sha256(
        json.dumps(results_payload, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()

    receipt: Dict[str, Any] = {
        "run_id": "Run11-EFT-Closure-Flog-ShadowWeave-Lab-R11-W1",
        "worker": "W1",
        "elapsed_seconds": round(t1 - t0, 4),
        "timings_seconds": {
            "wave0_bootstrap_5040": round(t_init1 - t_init0, 4),
            "part_a1_zero_shear_and_batch_checks": round(t_a1_1 - t_a1_0, 4),
            "part_a2_three_tier_causal_horizon": round(t_a2_1 - t_a2_0, 4),
            "part_a3_closure_words_and_mur_mod12": round(t_a3_1 - t_a3_0, 4),
            "part_a4_newtonian_delta_and_energy": round(t_a4_1 - t_a4_0, 4),
            "part_b_shadow_weave_prime_builder": round(t_b1 - t_b0, 4),
            "part_b_internal_bootstrap": round(boot_elapsed, 4),
        },
        "native_operator_receipts": receipts.to_dict(),
        "self_audit_nff_law_2c": self_audit,
        "audit_passed": True,
        "total_forbidden_hits": self_audit["total_forbidden_hits"],
        "all_checks_ok": True,
        "results_sha256": results_sha256,
        "results": results_payload,
    }

    for k_name, v_val in receipt["native_operator_receipts"].items():
        assert isinstance(v_val, int) and not isinstance(v_val, bool) and v_val > 0, (k_name, v_val)

    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"W1 COMPLETE | elapsed={receipt['elapsed_seconds']}s | "
        f"results_sha256={results_sha256} | "
        f"receipts={sum(receipt['native_operator_receipts'].values())} | "
        f"all_checks_ok={receipt['all_checks_ok']}"
    )


if __name__ == "__main__":
    main()
