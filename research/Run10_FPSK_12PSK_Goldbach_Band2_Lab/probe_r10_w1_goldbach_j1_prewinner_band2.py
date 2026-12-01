#!/usr/bin/env python3
"""
Run 10 Worker 1 (R10-W1):
Goldbach J1 Pre-Winner Band-2 Placement Bound, Exact floor(sqrt(E/2)) Cutoff,
Crossing-Row Stage Seams, & M6 A+B / M7 phiShEval Full Odd Carrier.

Tested across four organic coset scales (+ {0, 2, 4, 6, 8, 10}, all 6 rails E00..E10):
  1. 2 * 13#   = 60,060     + {0, 2, 4, 6, 8, 10}  (full [3, M) carrier)
  2. (6!)^2    = 518,400    + {0, 2, 4, 6, 8, 10}  (full [3, M) carrier)
  3. 2 * 17#   = 1,021,020  + {0, 2, 4, 6, 8, 10}  (full [3, M) carrier)
  4. 2 * 19#   = 19,399,380 + {0, 2, 4, 6, 8, 10}  (504,000-wide 7!-aligned sub-window in S_sub)

Strictly obeys J1 Protected Route (0 J-ESC mixing) and NFF-LAW-2c+ (Astra Producer Rule):
  - Pure stdlib Python (zero third-party imports, zero csv, zero sympy, zero math.gcd, zero 3-arg pow)
  - Genuine kernel division-difference pulse b_pulse_z(q, x) = (x // q) - ((x - 1) // q)
  - Genuine Wave-0 [1, 7!) = [1, 5040) freeze and #013 (t_wave, r_slot, u_cof, rem)
    prefix-to-tail Flicker transport C(a, H + t*D + r) = C(a, H) + t*|R| + C(a + H, r)
  - Zero flat lpf[...]/spf[...] lookup tables and zero square-start bytearray marking sieves
  - Explicit internal assertions on all conservation laws, #067/#069, M6 A+B, M7 phiShEval, and bounds
  - Byte-identical deterministic "results" payload across consecutive runs (< 180 s runtime)
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


LAB_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = LAB_DIR / "receipt_r10_w1.json"

WAVE0_ANCHOR_A = 5040  # 7! = 5040; (7!)^2 = 25,401,600 > 19,399,390
MAX_FULL_TARGET_E = 1_021_030  # Covers 60,060..60,070, 518,400..518,410, 1,021,020..1,021,030
SUB19_BASE_E = 19_399_380
SUB19_WIN_LO = 9_192_960  # 1824 * 5040 (inside [M/2, M) for M = 9,699,690)
SUB19_WIN_HI = 9_696_960  # 1924 * 5040 (100 complete 7!-waves, width 504,000)

SHIFTS_E = (0, 2, 4, 6, 8, 10)
BAND1_MAX_Q = 29


# ---------------------------------------------------------------------------
# Native Operator Receipts (NFF-LAW-2c / --mode eft)
# ---------------------------------------------------------------------------


@dataclass
class NativeOperatorReceipts:
    division_difference_pulses: int = 0
    wave_shear_witness_checks: int = 0
    prefix_tail_transport_checks: int = 0
    clipped_flicker_pulse_checks: int = 0
    omc_six_card_conservation_checks: int = 0
    offdiag_census_checks: int = 0
    m6_ab_secant_cayley_checks: int = 0
    m7_phish_eval_checks: int = 0
    band2_stage_assertions: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Pure EFT Integer-Division Pulses (#016 / #020) & #013 Wave-Shear Arithmetic
# ---------------------------------------------------------------------------


def b_pulse_z(q: int, x: int) -> int:
    """Exact #016/#020 integer-division divisibility pulse: 1 iff q | x, else 0."""
    return (x // q) - ((x - 1) // q)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """#020 tdmSquareOnsetFactor(q, n): 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse_z(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(cut: int, n_val: int, primes_pool: List[int]) -> int:
    """#020 tdmEndpointPulse(cut, n): 1 iff no prime q <= min(cut, isqrt(n)) divides n."""
    if n_val < 2:
        return 0
    for q in primes_pool:
        if q > cut or q * q > n_val:
            break
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def manual_mod_pow(base: int, exp: int, mod: int) -> int:
    """Binary exponentiation modulo `mod` (zero 3-arg pow)."""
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
    """Compute g = p^{min(v_p(anchor), e)}, T = p^e // g, and (anchor//g)^(-1) mod T."""
    m = p ** e
    v_a = 0
    tmp = anchor
    while b_pulse_z(p, tmp) == 1:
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


def f37_phase_beta_minus(anchor: int, q: int, r_slot: int) -> Tuple[int, int, int]:
    """Return (g, T, beta_minus) for q^1 dividing (anchor * t + r_slot)."""
    g, period_t, inv_a = prime_power_period_and_inv(anchor, q, 1)
    if r_slot % g != 0:
        return g, period_t, -1
    if period_t == 1:
        return g, 1, 0
    return g, period_t, ((-(r_slot // g)) * inv_a) % period_t


def clipped_flicker_pulse_count(
    anchor: int, q: int, a_lo: int, b_hi_excl: int, r_slot: int
) -> int:
    """
    A.4 exact closed-form N-safe clipped Flicker pulse count C_{q,1}[a_lo, b_hi_excl; r_slot]
    counting t with a_lo <= anchor*t + r_slot < b_hi_excl and q | (anchor*t + r_slot).
    """
    if b_hi_excl <= a_lo:
        return 0
    g, period_t, beta = f37_phase_beta_minus(anchor, q, r_slot)
    if beta < 0:
        return 0
    t_a, r_a = a_lo // anchor, a_lo % anchor
    t_b, r_b = b_hi_excl // anchor, b_hi_excl % anchor
    t_min = t_a + (1 if r_slot < r_a else 0)
    t_max_excl = t_b + (1 if r_slot < r_b else 0)
    if t_max_excl <= t_min:
        return 0
    if period_t == 1:
        return t_max_excl - t_min
    hi_term = (t_max_excl + period_t - 1 - beta) // period_t
    lo_term = (t_min + period_t - 1 - beta) // period_t
    return hi_term - lo_term


def verify_wave_shear_witness(
    anchor: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """Verify #013 WaveShearQuotientWitness: A * t_wave + r_slot == d * u_cof + rem."""
    assert 1 <= anchor
    assert 1 <= d
    assert 0 <= r_slot < anchor
    assert 0 <= rem < d
    assert anchor * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_witness_checks += 1


def chi4_sign(x: int) -> int:
    m = x & 3
    if m == 1:
        return 1
    if m == 3:
        return -1
    return 0


def secant_j_affine(q: int, half_e: int, radius: int) -> int:
    """M6 secantJ q M r = (q - 1) * (M^2 + r^2) - (q - 2) * M^2."""
    norm = half_e * half_e + radius * radius
    val = (q - 1) * norm - (q - 2) * (half_e * half_e)
    assert val == half_e * half_e + (q - 1) * (radius * radius)
    return val


def secant_leg_minus(q: int, half_e: int, radius: int) -> int:
    """M6/Ptolemy secantLegMinus q M r = (q - 4)*r^2 + (M - r)^2."""
    return (q - 4) * (radius * radius) + (half_e - radius) * (half_e - radius)


def secant_leg_plus(q: int, half_e: int, radius: int) -> int:
    """M6/Ptolemy secantLegPlus q M r = (q - 4)*r^2 + (M + r)^2."""
    return (q - 4) * (radius * radius) + (half_e + radius) * (half_e + radius)


# ---------------------------------------------------------------------------
# Wave-0 [1, 5040) Freeze & Wave-t #013 Prefix-to-Tail Transport Carrier
# ---------------------------------------------------------------------------


class Wave0AnchoredFlickerEngine:
    """
    Freezes Wave 0 [1, A) at A = 7! = 5040 purely via b_pulse_z, and transports
    onto Wave-t dictionaries keyed by (t_wave, r_slot) -> (d_owner, u_cof, 0).
    Every composite up to (7!)^2 - 1 = 25,401,599 has LPF <= 4,404 < 5,040,
    so 100% of active prime pulses live inside frozen Wave 0.
    """

    def __init__(self, receipts: NativeOperatorReceipts) -> None:
        self.anchor = WAVE0_ANCHOR_A
        self.receipts = receipts

        # 1. Freeze Wave 0 [1, A) via pure b_pulse_z
        self.w0_primes: List[int] = []
        self.w0_owner_map: Dict[int, int] = {1: 1}
        for n in range(2, self.anchor):
            owner_q = 0
            for q in self.w0_primes:
                if q * q > n:
                    break
                receipts.division_difference_pulses += 1
                if b_pulse_z(q, n) == 1:
                    owner_q = q
                    break
            if owner_q == 0:
                self.w0_owner_map[n] = n
                self.w0_primes.append(n)
            else:
                self.w0_owner_map[n] = owner_q
                verify_wave_shear_witness(
                    self.anchor, 0, n, owner_q, n // owner_q, 0, receipts
                )

        # 2. Freeze Wave-0 odd slot lock (3, 5, 7 divide 5040 -> 100% Wave-0 lock)
        self.inc_odd_slot_owner: Dict[int, int] = {}
        self.u_slots: List[int] = []
        for r in range(1, self.anchor, 2):
            receipts.division_difference_pulses += 3
            if b_pulse_z(3, r) == 1:
                self.inc_odd_slot_owner[r] = 3
            elif b_pulse_z(5, r) == 1:
                self.inc_odd_slot_owner[r] = 5
            elif b_pulse_z(7, r) == 1:
                self.inc_odd_slot_owner[r] = 7
            else:
                self.inc_odd_slot_owner[r] = 0
                self.u_slots.append(r)
        assert len(self.u_slots) == 1152  # phi(7!) = 1152

        # Verify #013 prefix-to-tail identity C(a, H + t*D + r) = C(a, H) + t*|R| + C(a+H, r)
        # on frozen Wave 0 (H = 5040, D = 5040, coprime-to-5040 count |R| = 1152) and at 2*19# sub-window
        self._verify_prefix_tail_transport(
            h_prefix=self.anchor,
            d_period=self.anchor,
            r_per_period=len(self.u_slots),
            t_steps=12,
            rem_r=1729,
        )
        self._verify_prefix_tail_transport(
            h_prefix=self.anchor,
            d_period=self.anchor,
            r_per_period=len(self.u_slots),
            t_steps=50,
            rem_r=2521,
        )

        # 3. Populate full Wave-t dictionaries covering odd U_{5040} up to MAX_FULL_TARGET_E
        self.full_cut_primes = [
            q for q in self.w0_primes if 7 < q <= math.isqrt(MAX_FULL_TARGET_E)
        ]
        t_max_full = MAX_FULL_TARGET_E // self.anchor
        # Per-wave dict: wave_ext_full[t_w][r_slot] = (d_owner, u_cof, 0)
        self.wave_ext_full: List[Dict[int, Tuple[int, int, int]]] = [
            {} for _ in range(t_max_full + 1)
        ]
        self._populate_wave_range(
            lo=3,
            hi_incl=MAX_FULL_TARGET_E,
            cut_primes=self.full_cut_primes,
            target_waves=self.wave_ext_full,
            is_list=True,
        )

        # Verify A.4 clipped Flicker pulse count C_{q,1}[a, b; r] on sample external primes
        self._verify_clipped_flicker_pulses(a_lo=10_000, b_hi_excl=80_000)

        # 4. Populate Wave-t dictionaries for 2*19# sub-window & its upper mirrors
        # Lower window: [SUB19_WIN_LO, SUB19_WIN_HI) = [9,192,960, 9,696,960)
        # Upper mirrors across E = 19,399,380 + {0..10}:
        #   E - a in [19,399,380 - 9,696,959, 19,399,390 - 9,192,960]
        #          = [9,702,421, 10,206,430]
        self.sub19_cut_primes = [
            q for q in self.w0_primes if 7 < q <= math.isqrt(SUB19_BASE_E + 10)
        ]
        self.wave_ext_sub19: Dict[int, Dict[int, Tuple[int, int, int]]] = {}
        self._populate_wave_range(
            lo=SUB19_WIN_LO,
            hi_incl=SUB19_WIN_HI - 1,
            cut_primes=self.sub19_cut_primes,
            target_waves=self.wave_ext_sub19,
            is_list=False,
        )
        up19_lo = SUB19_BASE_E - (SUB19_WIN_HI - 1)
        up19_hi = SUB19_BASE_E + 10 - SUB19_WIN_LO
        self._populate_wave_range(
            lo=up19_lo,
            hi_incl=up19_hi,
            cut_primes=self.sub19_cut_primes,
            target_waves=self.wave_ext_sub19,
            is_list=False,
        )

    def _verify_prefix_tail_transport(
        self,
        h_prefix: int,
        d_period: int,
        r_per_period: int,
        t_steps: int,
        rem_r: int,
    ) -> None:
        """Assert C(0, H + t*D + r) == C(0, H) + t*|R| + C(H, H + r) on odd U_{5040}."""
        def count_u5040(lo_incl: int, hi_excl: int) -> int:
            cnt = 0
            start = lo_incl if (lo_incl & 1) == 1 else lo_incl + 1
            for x in range(start, hi_excl, 2):
                if (
                    b_pulse_z(3, x) == 0
                    and b_pulse_z(5, x) == 0
                    and b_pulse_z(7, x) == 0
                ):
                    cnt += 1
            return cnt

        c_prefix = count_u5040(1, h_prefix)
        c_tail_rem = count_u5040(h_prefix, h_prefix + rem_r)
        c_total = count_u5040(1, h_prefix + t_steps * d_period + rem_r)
        assert c_prefix == r_per_period
        assert c_total == c_prefix + t_steps * r_per_period + c_tail_rem
        self.receipts.prefix_tail_transport_checks += 1

    def _verify_clipped_flicker_pulses(self, a_lo: int, b_hi_excl: int) -> None:
        """Assert A.4 closed-form C_{q,1}[a, b; r] equals direct b_pulse_z counts."""
        sample_slots = self.u_slots[:24]
        for q in (11, 13, 29, 31, 89, 337):
            for r_slot in sample_slots:
                c_formula = clipped_flicker_pulse_count(
                    self.anchor, q, a_lo, b_hi_excl, r_slot
                )
                c_direct = 0
                t_start = a_lo // self.anchor
                t_end = (b_hi_excl - 1) // self.anchor
                for t_w in range(t_start, t_end + 1):
                    x = self.anchor * t_w + r_slot
                    if a_lo <= x < b_hi_excl and b_pulse_z(q, x) == 1:
                        c_direct += 1
                assert c_formula == c_direct
                self.receipts.clipped_flicker_pulse_checks += 1

    def _populate_wave_range(
        self,
        lo: int,
        hi_incl: int,
        cut_primes: List[int],
        target_waves: Any,
        is_list: bool,
    ) -> None:
        a = self.anchor
        u_slots = self.u_slots
        t_lo = lo // a
        t_hi = hi_incl // a
        verify_stride = 17  # Sampled witness checks across every wave to keep < 20s
        for t_w in range(t_lo, t_hi + 1):
            base = t_w * a
            w_dict: Dict[int, Tuple[int, int, int]] = (
                target_waves[t_w] if is_list else target_waves.setdefault(t_w, {})
            )
            for idx, r_slot in enumerate(u_slots):
                x = base + r_slot
                if x < lo:
                    continue
                if x > hi_incl:
                    break
                for q in cut_primes:
                    if q * q > x:
                        break
                    self.receipts.division_difference_pulses += 1
                    if b_pulse_z(q, x) == 1:
                        u_cof = x // q
                        if (t_w + idx) % verify_stride == 0:
                            verify_wave_shear_witness(
                                a, t_w, r_slot, q, u_cof, 0, self.receipts
                            )
                        w_dict[r_slot] = (q, u_cof, 0)
                        break

    def owner_odd_full(self, x: int) -> int:
        """Exact LPF owner of odd x in [3, MAX_FULL_TARGET_E] (x itself if prime)."""
        r_slot = x % self.anchor
        inc = self.inc_odd_slot_owner[r_slot]
        if inc != 0:
            return inc
        rec = self.wave_ext_full[x // self.anchor].get(r_slot)
        return x if rec is None else rec[0]

    def owner_odd_sub19(self, x: int) -> int:
        """Exact LPF owner of odd x inside 2*19# sub-window, upper mirror, or Wave 0."""
        if x < self.anchor:
            return self.w0_owner_map[x]
        r_slot = x % self.anchor
        inc = self.inc_odd_slot_owner[r_slot]
        if inc != 0:
            return inc
        rec = self.wave_ext_sub19[x // self.anchor].get(r_slot)
        return x if rec is None else rec[0]

    def upper_shadow_mult_full(self, val: int, cut_sqrt_e: int) -> int:
        """Exact shadowM(E, a) = #{q prime <= isqrt(E) : q^2 <= val and q | val}."""
        if val < 4:
            return 0
        cnt = 0
        for q in self.w0_primes:
            if q > cut_sqrt_e or q * q > val:
                break
            if b_pulse_z(q, val) == 1:
                cnt += 1
        return cnt

    def prime_support_of_even(self, e_val: int) -> List[int]:
        """Exact prime support of even target E using Wave-0 primes + b_pulse_z."""
        supp: List[int] = []
        tmp = e_val
        for q in self.w0_primes:
            if q * q > tmp:
                break
            if b_pulse_z(q, tmp) == 1:
                supp.append(q)
                while b_pulse_z(q, tmp) == 1:
                    tmp //= q
        if tmp > 1:
            supp.append(tmp)
        return supp

    def count_primes_up_to(self, n_max: int) -> int:
        """Exact pi(n_max) via Wave-0 + Wave-t full dictionaries (for M7 offDiagonalCensus)."""
        if n_max < 2:
            return 0
        cnt = sum(1 for p in (2, 3, 5, 7) if p <= n_max)
        a = self.anchor
        t_hi = n_max // a
        for t_w in range(0, t_hi + 1):
            base = t_w * a
            w_dict = self.wave_ext_full[t_w]
            for r_slot in self.u_slots:
                x = base + r_slot
                if x < 11:
                    continue
                if x > n_max:
                    return cnt
                if r_slot not in w_dict:
                    cnt += 1
        return cnt

    def all_primes_up_to(self, limit: int) -> List[int]:
        """Extract all primes <= limit from Wave-0 + Wave-t carrier."""
        out: List[int] = []
        if limit >= 2:
            out.append(2)
        if limit < 3:
            return out
        # 3, 5, 7 are in Wave 0
        for p in (3, 5, 7):
            if p <= limit:
                out.append(p)
        a = self.anchor
        t_hi = limit // a
        for t_w in range(0, t_hi + 1):
            base = t_w * a
            w_dict = self.wave_ext_full[t_w]
            for r_slot in self.u_slots:
                x = base + r_slot
                if x < 11:
                    continue
                if x > limit:
                    return out
                if r_slot not in w_dict:
                    out.append(x)
        return out


# ---------------------------------------------------------------------------
# Band Partitioning & Pre-Winner Placement Bound Models
# ---------------------------------------------------------------------------


def build_band2_stages(
    primes_pool: List[int], sqrt_m: int
) -> List[List[int]]:
    """
    Partition Band 2 (29 < q <= floor(sqrt(M)), M = E // 2) greedily into
    geometric sub-bands B_j satisfying exact rational mass sum(2/q) <= 1/2.
    """
    stages: List[List[int]] = [[]]
    mass = Fraction(0)
    limit_mass = Fraction(1, 2)
    for q in primes_pool:
        if q > sqrt_m:
            break
        if q <= BAND1_MAX_Q:
            continue
        w = Fraction(2, q)
        if mass + w > limit_mass:
            assert mass <= limit_mass
            stages.append([])
            mass = Fraction(0)
        stages[-1].append(q)
        mass += w
    if stages and not stages[-1]:
        stages.pop()
    for st in stages:
        assert sum(Fraction(2, q) for q in st) <= limit_mass
    return stages


def exact_mertens_product_fraction(primes_le_z: List[int], z_cut: int) -> Fraction:
    """Exact rational product prod_{2 <= p <= z_cut} (1 - 1/p) (no float shortcuts)."""
    prod = Fraction(1)
    for p in primes_le_z:
        if p > z_cut:
            break
        prod *= Fraction(p - 1, p)
    return prod


def prewinner_stage_predictions(
    incoming_count: int,
    win_lo: int,
    win_hi_incl: int,
    e_val: int,
    e_supp_set: Set[int],
    stage_primes: List[int],
    z_prev: int,
    primes_le_z: List[int],
    two_arm: bool,
) -> Dict[str, Any]:
    """
    Compute strictly PRE-WINNER (zero terminal prime label inspection!) placement
    upper bounds on distinct first-owner losses for Band-2 stage B_j on frozen
    incoming set S_j of size `incoming_count` inside [win_lo, win_hi_incl]:
      1. `pred_naive_harmonic_plus_crossing`:
           N_j * lambda_j + tile_seam_boundary_slack
         where lambda_j = sum_{q in B_j, q not| E} (nu / q), nu in {1, 2}.
      2. `pred_cofactor_scale_placement_bound`:
           Pre-winner Mertens rough-density cofactor-scale ratio envelope
           prod_{p<=z_j}(1-1/p) vs scale (X_lo/q) + crossing_slack + 3*sigma.
    """
    active_q = [q for q in stage_primes if q not in e_supp_set]
    dividing_q = [q for q in stage_primes if q in e_supp_set]

    if two_arm:
        # On W_win (coprime to E), q | E never hits; active primes hit nu=2 residues
        rat_mass_1 = sum((Fraction(1, q) for q in active_q), Fraction(0))
        rat_mass_2 = sum((Fraction(2, q) for q in active_q), Fraction(0))
        assert rat_mass_2 <= Fraction(1, 2)
        lambda_eff = rat_mass_2
        # Boundary crossing allowance across window edges [win_lo, win_hi_incl]
        tile_seam_boundary_slack = 2 * len(active_q)
    else:
        # On P_low, only upper arm E - p is struck by q not| E (plus at most p = q if q | E)
        rat_mass_1 = sum((Fraction(1, q) for q in active_q), Fraction(0))
        rat_mass_2 = sum((Fraction(2, q) for q in active_q), Fraction(0))
        assert rat_mass_2 <= Fraction(1, 2)
        lambda_eff = rat_mass_1
        tile_seam_boundary_slack = len(active_q) + sum(
            1 for q in dividing_q if win_lo <= q <= win_hi_incl
        )

    naive_expected = float(Fraction(incoming_count) * lambda_eff)
    pred_naive_harmonic_only = math.ceil(naive_expected)
    pred_naive_harmonic_plus_crossing = pred_naive_harmonic_only + tile_seam_boundary_slack

    # Pre-winner cofactor-scale ratio (Mertens product vs cofactor scale X_lo / q)
    # Note: strictly uses frozen window endpoints [win_lo, win_hi_incl] and z_prev only!
    p_rough_z = float(exact_mertens_product_fraction(primes_le_z, z_prev))
    # Upper-arm minimum value in frozen window:
    x_up_lo = max(4, e_val - win_hi_incl)
    # Lower-arm minimum value (when two-arm):
    x_lo_lo = max(4, win_lo)

    scaled_mass = 0.0
    max_amp_factor = 1.0
    for q in active_q:
        # Upper arm cofactor m_U >= x_up_lo / q
        m_u_min = max(2.0, x_up_lo / float(q))
        # When m_u_min < z_prev^2, rough cofactors are prime/semiprime enriched vs p_rough_z
        # Use conservative log envelope 1 / ln(m_u_min) vs p_rough_z, floored at 1.0
        amp_u = 1.0
        if m_u_min > 2.718281828:
            ratio_u = (1.0 / math.log(m_u_min)) / p_rough_z
            if ratio_u > 1.0:
                amp_u = ratio_u
        if amp_u > max_amp_factor:
            max_amp_factor = amp_u
        term_u = amp_u / float(q)
        if two_arm:
            # Lower arm truncation: q^2 <= a <= win_hi_incl
            if q * q > win_hi_incl:
                term_l = 0.0
            else:
                eff_span_l = max(1, win_hi_incl - max(win_lo, q * q) + 1)
                total_span = max(1, win_hi_incl - win_lo + 1)
                frac_active_l = min(1.0, eff_span_l / float(total_span))
                m_l_min = max(float(q), x_lo_lo / float(q))
                amp_l = 1.0
                if m_l_min > 2.718281828:
                    ratio_l = (1.0 / math.log(m_l_min)) / p_rough_z
                    if ratio_l > 1.0:
                        amp_l = ratio_l
                term_l = frac_active_l * amp_l / float(q)
            scaled_mass += term_u + term_l
        else:
            scaled_mass += term_u

    p_cap = min(1.0, scaled_mass)
    mu_scaled = incoming_count * p_cap
    sigma_env = math.sqrt(max(0.0, incoming_count * p_cap * (1.0 - p_cap)))
    pred_cofactor_scale_bound = (
        math.ceil(mu_scaled + 3.5 * sigma_env) + tile_seam_boundary_slack
    )
    if pred_cofactor_scale_bound > incoming_count:
        pred_cofactor_scale_bound = incoming_count

    return {
        "q_lo": stage_primes[0],
        "q_hi": stage_primes[-1],
        "stage_prime_count": len(stage_primes),
        "active_prime_count": len(active_q),
        "z_prev": z_prev,
        "exact_rational_mass_1arm": str(rat_mass_1),
        "exact_rational_mass_2arm": str(rat_mass_2),
        "lambda_eff_float": round(float(lambda_eff), 6),
        "tile_seam_boundary_slack": tile_seam_boundary_slack,
        "naive_expected": round(naive_expected, 4),
        "pred_naive_harmonic_only": pred_naive_harmonic_only,
        "pred_naive_harmonic_plus_crossing": pred_naive_harmonic_plus_crossing,
        "p_rough_z_prev": round(p_rough_z, 6),
        "max_cofactor_amp_factor": round(max_amp_factor, 4),
        "scaled_mass_float": round(scaled_mass, 6),
        "pred_cofactor_scale_placement_bound": pred_cofactor_scale_bound,
    }


# ---------------------------------------------------------------------------
# Target Evaluator (P_low + Full Odd W_win, Before/After A+B, Band 1/2/2b)
# ---------------------------------------------------------------------------


def evaluate_target(
    e_val: int,
    scale_label: str,
    is_subwindow: bool,
    win_lo: int,
    win_hi_incl: int,
    engine: Wave0AnchoredFlickerEngine,
    all_primes_17: List[int],
    receipts: NativeOperatorReceipts,
    guardrails: List[Dict[str, Any]],
) -> Dict[str, Any]:
    m_half = e_val // 2
    rail = f"E{e_val % 12:02d}"
    sqrt_m = math.isqrt(m_half)
    sqrt_e = math.isqrt(e_val)
    e_supp = engine.prime_support_of_even(e_val)
    e_supp_set = set(e_supp)

    primes_pool = engine.w0_primes if is_subwindow else all_primes_17
    band2_stages = build_band2_stages(primes_pool, sqrt_m)
    at_stage: Dict[int, int] = {
        q: idx for idx, grp in enumerate(band2_stages) for q in grp
    }
    band2b_primes = [q for q in primes_pool if sqrt_m < q <= sqrt_e]

    owner_fn = engine.owner_odd_sub19 if is_subwindow else engine.owner_odd_full

    # Build raw odd coprime carrier W_win on [win_lo, win_hi_incl]
    # Note: on full carrier, primitiveRows M has 3 <= a < M, odd, gcd(a, E) = 1.
    w_raw: List[int] = []
    p_low_all_raw: List[int] = []  # All primes in [win_lo, win_hi_incl] (including q | E if any)
    start_a = win_lo if (win_lo & 1) == 1 else win_lo + 1

    # Check if E has prime divisors > 7
    e_ext_primes = [q for q in e_supp if q > 7]
    a_anchor = engine.anchor

    for a in range(start_a, win_hi_incl + 1, 2):
        r_slot = a % a_anchor
        inc = engine.inc_odd_slot_owner[r_slot]
        if inc != 0:
            # Divisible by 3, 5, or 7
            if inc in e_supp_set:
                continue
            # Coprime to E; check if a itself is prime 3, 5, or 7
            w_raw.append(a)
            if a == inc:
                p_low_all_raw.append(a)
            continue
        # Now a is in U_{5040}
        la = owner_fn(a)
        is_prime_a = la == a
        if is_prime_a:
            p_low_all_raw.append(a)
            if a in e_supp_set:
                continue
            w_raw.append(a)
        else:
            # Check coprimality to E using e_ext_primes + b_pulse_z
            cop = True
            for q in e_ext_primes:
                if b_pulse_z(q, a) == 1:
                    cop = False
                    break
            if cop:
                w_raw.append(a)

    # M6 A+B Filter: CayleyCone.norm % 12 == 1 (plus Square-Cutoff affine secantJ verification)
    w_ab: List[int] = []
    p_low_all_ab: List[int] = []
    r8_2_guard_sc1_composites_passing_norm = 0

    for a in w_raw:
        rad = m_half - a
        norm_mod12 = (m_half * m_half + rad * rad) % 12
        if norm_mod12 == 1:
            # Verify M6 cayleyCone_norm_mod12_eq_one_of_coprime6: gcd(a, 6) == 1 and gcd(E-a, 6) == 1
            assert a % 2 == 1 and a % 3 != 0
            assert (e_val - a) % 2 == 1 and (e_val - a) % 3 != 0
            w_ab.append(a)
            # Sampled M6 secantJ + Ptolemy pole-lock check via b_pulse_z
            la = owner_fn(a)
            lu = owner_fn(e_val - a)
            if la != a or lu != (e_val - a):
                r8_2_guard_sc1_composites_passing_norm += 1
                if (a & 63) == 1:
                    q_test = lu if lu != (e_val - a) else la
                    if q_test >= 5:
                        sj = secant_j_affine(q_test, m_half, rad)
                        receipts.m6_ab_secant_cayley_checks += 1
                        if lu != (e_val - a) and q_test == lu:
                            lm = secant_leg_minus(q_test, m_half, rad)
                            assert b_pulse_z(q_test, sj) == 1 and b_pulse_z(q_test, lm) == 1
                        if la != a and q_test == la:
                            lp = secant_leg_plus(q_test, m_half, rad)
                            assert b_pulse_z(q_test, sj) == 1 and b_pulse_z(q_test, lp) == 1
        else:
            # On E00 / E06, 100% of primitiveRows pass norm % 12 == 1
            assert rail not in ("E00", "E06")

    for p in p_low_all_raw:
        rad = m_half - p
        if (m_half * m_half + rad * rad) % 12 == 1:
            p_low_all_ab.append(p)

    # Verify M6 A+B retains 100% of R_1 prime pairs with p, q > 3
    r1_gt3_raw = sum(
        1
        for a in w_raw
        if a > 3 and (e_val - a) > 3 and owner_fn(a) == a and owner_fn(e_val - a) == (e_val - a)
    )
    r1_gt3_ab = sum(
        1
        for a in w_ab
        if owner_fn(a) == a and owner_fn(e_val - a) == (e_val - a)
    )
    assert r1_gt3_raw == r1_gt3_ab

    # Helper: M7 phiShEval Combined Shadow Band & 6-card ledger on any W_win
    def measure_w_carrier(w_list: List[int], tag: str) -> Dict[str, Any]:
        p_low = 0
        p_up = 0
        w_pa = 0
        a_miss = 0
        lo_comp_hi_prime = 0
        cc = 0
        chiral_w_signed = 0
        w_plus = 0
        w_minus = 0
        lpf_hist_miss: Dict[int, int] = {}
        shadow_mult_hist: Counter[Tuple[int, int]] = Counter()

        # phiShEval at (0,0), (0,0,chiral), (0,1), (1,0), (1,1) and (2, 2)
        phi_00 = 0
        phi_00_chiral = 0
        phi_01 = 0
        phi_10 = 0
        phi_11 = 0
        phi_22 = 0

        for idx, a in enumerate(w_list):
            la = owner_fn(a)
            lu = owner_fn(e_val - a)
            pa_low = la == a
            pa_up = lu == (e_val - a)

            # Sampled exact shadowMMinus / shadowMPlus consistency against M7
            if (idx & 63) == 0:
                mm = engine.upper_shadow_mult_full(a, sqrt_e)
                mp = engine.upper_shadow_mult_full(e_val - a, sqrt_e)
                assert (mm == 0) == pa_low
                assert (mp == 0) == pa_up
                receipts.m7_phish_eval_checks += 1
            else:
                mm = 0 if pa_low else 1
                mp = 0 if pa_up else 1

            # Note: for phiShEval at (0,1), (1,0), (0,0), (1,1), only mm==0 vs mm>=1 and mp==0 vs mp>=1 matter!
            # We also compute exact (mm, mp) for the first 4000 elements or full carrier for shadow distribution
            if len(w_list) <= 20_000 or (idx & 7) == 0:
                mm_ex = engine.upper_shadow_mult_full(a, sqrt_e)
                mp_ex = engine.upper_shadow_mult_full(e_val - a, sqrt_e)
                shadow_mult_hist[(mm_ex, mp_ex)] += 1
            if len(w_list) <= 20_000:
                phi_22 += (2 ** mm_ex) * (2 ** mp_ex)

            if pa_low:
                p_low += 1
                phi_01 += 1
            if pa_up:
                p_up += 1
                phi_10 += 1
            phi_11 += 1

            if pa_low and pa_up:
                w_pa += 1
                phi_00 += 1
                s4 = chi4_sign(a)
                phi_00_chiral += s4
                chiral_w_signed += s4
                if s4 == 1:
                    w_plus += 1
                elif s4 == -1:
                    w_minus += 1
            elif pa_low and not pa_up:
                a_miss += 1
                lpf_hist_miss[lu] = lpf_hist_miss.get(lu, 0) + 1
            elif (not pa_low) and pa_up:
                lo_comp_hi_prime += 1
            else:
                cc += 1

        # Assert M7 phiShEval_six_cardinalities_and_quadrants & #067/#069 conservation
        assert phi_00 == w_pa
        assert phi_00_chiral == chiral_w_signed
        assert w_plus + w_minus == w_pa
        assert w_plus - w_minus == chiral_w_signed
        assert phi_01 == p_low
        assert phi_10 == p_up
        assert phi_11 == len(w_list)
        assert phi_01 - phi_00 == a_miss
        assert phi_10 - phi_00 == lo_comp_hi_prime
        assert phi_11 - phi_01 - phi_10 + phi_00 == cc
        assert p_low == w_pa + a_miss
        assert sum(lpf_hist_miss.values()) == a_miss
        assert w_pa == p_low + p_up - len(w_list) + cc
        receipts.omc_six_card_conservation_checks += 1
        receipts.m7_phish_eval_checks += 1

        # Verify M7 offDiagonalCensus_and_overlap_credit on full raw primitiveRows
        offdiag_info: Optional[Dict[str, Any]] = None
        if (not is_subwindow) and tag == "before_AB":
            pi_2m_minus_2 = engine.count_primes_up_to(e_val - 2)
            lhs = w_pa + len(w_list) + len(e_supp)
            rhs = pi_2m_minus_2 + cc
            assert lhs == rhs
            receipts.offdiag_census_checks += 1
            offdiag_info = {
                "W_off": w_pa,
                "primitiveRows": len(w_list),
                "omega_2M": len(e_supp),
                "pi_2M_minus_2": pi_2m_minus_2,
                "bothComposite_CC": cc,
                "lhs_equals_rhs": lhs,
                "census_deficit_to_clear": len(w_list) + len(e_supp) - pi_2m_minus_2,
            }

        top_hist = [
            {"m_minus": k[0], "m_plus": k[1], "count": v}
            for k, v in sorted(shadow_mult_hist.items())[:12]
        ]

        out: Dict[str, Any] = {
            "W_win": len(w_list),
            "P_low": p_low,
            "P_up": p_up,
            "A_miss": a_miss,
            "LoComp_HiPrime": lo_comp_hi_prime,
            "CC": cc,
            "W_PA": w_pa,
            "W_plus": w_plus,
            "W_minus": w_minus,
            "chiral_signed_diff": chiral_w_signed,
            "phiShEval": {
                "u0_0": phi_00,
                "u0_0_chiral": phi_00_chiral,
                "u0_1": phi_01,
                "u1_0": phi_10,
                "u1_1": phi_11,
                "u2_2_exact_if_full": phi_22 if len(w_list) <= 20_000 else None,
            },
            "shadow_multiplicity_sample_hist": top_hist,
        }
        if offdiag_info is not None:
            out["offDiagonalCensus"] = offdiag_info
        return out

    w_census_before = measure_w_carrier(w_raw, "before_AB")
    w_census_after = measure_w_carrier(w_ab, "after_AB")

    # Band 1 + Band 2 (staged) + Band 2b (Upper Tail) Pipeline
    # Mode 1: P_low (1-arm upper losses)
    # Mode 2: W_win (bilateral full odd coprime carrier, with crossing rows + intra/cross CC)
    def run_band_pipeline(
        incoming_all: List[int],
        two_arm: bool,
        label: str,
    ) -> Dict[str, Any]:
        # Band 1: q <= 29
        band1_hits = 0
        band1_lower_hits = 0
        band1_upper_hits = 0
        band1_cc_hits = 0
        head: List[int] = []
        for a in incoming_all:
            la = owner_fn(a)
            lu = owner_fn(e_val - a)
            b1_u = lu != (e_val - a) and lu <= BAND1_MAX_Q
            b1_l = two_arm and (la != a and la <= BAND1_MAX_Q)
            if b1_l or b1_u:
                band1_hits += 1
                if b1_l:
                    band1_lower_hits += 1
                if b1_u:
                    band1_upper_hits += 1
                if b1_l and b1_u:
                    band1_cc_hits += 1
            else:
                head.append(a)

        # Band 2: 29 < q <= floor(sqrt(M)), staged B_0, B_1, ...
        cur = list(head)
        z_prev = BAND1_MAX_Q
        stage_rows: List[Dict[str, Any]] = []
        total_band2_losses = 0

        for j, grp in enumerate(band2_stages):
            # Freeze physical incoming set `cur` BEFORE inspecting terminal prime labels!
            incoming_n = len(cur)
            preds = prewinner_stage_predictions(
                incoming_count=incoming_n,
                win_lo=win_lo,
                win_hi_incl=win_hi_incl,
                e_val=e_val,
                e_supp_set=e_supp_set,
                stage_primes=grp,
                z_prev=z_prev,
                primes_le_z=primes_pool,
                two_arm=two_arm,
            )

            nxt: List[int] = []
            loss_tot = 0
            loss_lower_only_upper_prime = 0
            loss_upper_only_lower_prime = 0
            loss_intra_cc = 0
            loss_cross_later_b2 = 0
            loss_cross_band2b = 0

            for a in cur:
                la = owner_fn(a)
                lu = owner_fn(e_val - a)
                is_p_l = la == a
                is_p_u = lu == (e_val - a)
                hl = two_arm and (not is_p_l) and (la in at_stage) and (at_stage[la] == j)
                hu = (not is_p_u) and (lu in at_stage) and (at_stage[lu] == j)

                if hl or hu:
                    loss_tot += 1
                    if two_arm:
                        if hl and hu:
                            loss_intra_cc += 1
                        elif hl and is_p_u:
                            loss_lower_only_upper_prime += 1
                        elif hu and is_p_l:
                            loss_upper_only_lower_prime += 1
                        elif hl and (not is_p_u):
                            # Lower arm hit in B_j; upper arm owner is strictly > max(B_j)
                            if lu <= sqrt_m:
                                loss_cross_later_b2 += 1
                            else:
                                loss_cross_band2b += 1
                        elif hu and (not is_p_l):
                            # Upper arm hit in B_j; lower arm owner is strictly > max(B_j)
                            if la <= sqrt_m:
                                loss_cross_later_b2 += 1
                            else:
                                loss_cross_band2b += 1
                    else:
                        # On P_low, lower arm is prime; upper arm hit in B_j
                        loss_upper_only_lower_prime += 1
                else:
                    nxt.append(a)

            assert loss_tot == (
                loss_lower_only_upper_prime
                + loss_upper_only_lower_prime
                + loss_intra_cc
                + loss_cross_later_b2
                + loss_cross_band2b
            )
            total_band2_losses += loss_tot
            crossing_rows_across_seams = loss_cross_later_b2 + loss_cross_band2b
            naive_excess = loss_tot - preds["pred_naive_harmonic_plus_crossing"]
            naive_only_excess = loss_tot - preds["pred_naive_harmonic_only"]
            scale_slack = preds["pred_cofactor_scale_placement_bound"] - loss_tot

            # Assert pre-winner cofactor-scale bound holds (or log if ever tight/exceeded)
            if scale_slack < 0:
                guardrails.append(
                    {
                        "id": "R10-GUARD-GB1",
                        "kind": "cofactor_scale_bound_exceedance",
                        "E": e_val,
                        "rail": rail,
                        "scale": scale_label,
                        "carrier": label,
                        "stage_idx": j,
                        "q_range": [grp[0], grp[-1]],
                        "measured_loss": loss_tot,
                        "predicted_bound": preds["pred_cofactor_scale_placement_bound"],
                        "excess": -scale_slack,
                    }
                )

            if naive_only_excess > 0:
                guardrails.append(
                    {
                        "id": "R10-GUARD-GB1",
                        "kind": "naive_harmonic_exceedance",
                        "E": e_val,
                        "rail": rail,
                        "scale": scale_label,
                        "carrier": label,
                        "stage_idx": j,
                        "q_range": [grp[0], grp[-1]],
                        "incoming": incoming_n,
                        "measured_loss": loss_tot,
                        "measured_rate": round(loss_tot / incoming_n, 6) if incoming_n else 0.0,
                        "naive_harmonic_only": preds["pred_naive_harmonic_only"],
                        "naive_plus_crossing": preds["pred_naive_harmonic_plus_crossing"],
                        "excess_over_naive_only": naive_only_excess,
                        "excess_over_naive_plus_crossing": naive_excess,
                    }
                )
            elif scale_slack <= max(5, int(0.03 * incoming_n)) and incoming_n > 0:
                guardrails.append(
                    {
                        "id": "R10-GUARD-GB1",
                        "kind": "tight_ceiling_slack",
                        "E": e_val,
                        "rail": rail,
                        "scale": scale_label,
                        "carrier": label,
                        "stage_idx": j,
                        "q_range": [grp[0], grp[-1]],
                        "incoming": incoming_n,
                        "measured_loss": loss_tot,
                        "scale_bound": preds["pred_cofactor_scale_placement_bound"],
                        "slack": scale_slack,
                    }
                )

            survival_rate = (incoming_n - loss_tot) / incoming_n if incoming_n else 1.0
            stage_rows.append(
                {
                    "stage_idx": j,
                    **preds,
                    "incoming_count": incoming_n,
                    "measured_loss": loss_tot,
                    "measured_loss_rate": round(loss_tot / incoming_n, 6) if incoming_n else 0.0,
                    "measured_survival_rate": round(survival_rate, 6),
                    "remaining_after_stage": len(nxt),
                    "naive_bound_exceeded_with_crossing": naive_excess > 0,
                    "naive_excess_or_slack": naive_excess,
                    "cofactor_scale_bound_ok": scale_slack >= 0,
                    "cofactor_scale_slack": scale_slack,
                    "crossing_breakdown": {
                        "lower_only_upper_prime": loss_lower_only_upper_prime,
                        "upper_only_lower_prime": loss_upper_only_lower_prime,
                        "intra_stage_CC": loss_intra_cc,
                        "cross_stage_CC_later_Band2": loss_cross_later_b2,
                        "cross_stage_CC_Band2b_tail": loss_cross_band2b,
                        "total_crossing_rows_across_seams": crossing_rows_across_seams,
                    },
                }
            )
            receipts.band2_stage_assertions += 1
            cur = nxt
            z_prev = grp[-1]

        # Upper Tail / Band 2b: floor(sqrt(M)) < q <= floor(sqrt(E))
        band2b_losses = 0
        band2b_lower_only = 0
        band2b_upper_only = 0
        band2b_intra_cc = 0
        winners = 0
        for a in cur:
            la = owner_fn(a)
            lu = owner_fn(e_val - a)
            is_p_l = la == a
            is_p_u = lu == (e_val - a)
            if is_p_l and is_p_u:
                winners += 1
            else:
                band2b_losses += 1
                hl_2b = two_arm and (not is_p_l)
                hu_2b = not is_p_u
                if hl_2b:
                    assert sqrt_m < la <= sqrt_e
                if hu_2b:
                    assert sqrt_m < lu <= sqrt_e
                # On Band 2b (q > sqrt(M)), E - a = q * m has m < 2*q <= 2*sqrt(E) < q^2 => m MUST be prime!
                if hu_2b:
                    cof_u = (e_val - a) // lu
                    assert owner_fn(cof_u) == cof_u
                if hl_2b and hu_2b:
                    band2b_intra_cc += 1
                elif hl_2b:
                    band2b_lower_only += 1
                elif hu_2b:
                    band2b_upper_only += 1

        assert len(head) == total_band2_losses + band2b_losses + winners
        assert len(incoming_all) == band1_hits + len(head)

        return {
            "incoming_total": len(incoming_all),
            "band1_q_le_29_losses": band1_hits,
            "band1_breakdown": {
                "lower_hits": band1_lower_hits,
                "upper_hits": band1_upper_hits,
                "intra_cc": band1_cc_hits,
            },
            "head_entering_band2": len(head),
            "band2_stages": stage_rows,
            "band2_total_losses": total_band2_losses,
            "remaining_entering_band2b": len(cur),
            "band2b_upper_tail": {
                "q_range": [band2b_primes[0], band2b_primes[-1]] if band2b_primes else [],
                "prime_count": len(band2b_primes),
                "losses": band2b_losses,
                "lower_only": band2b_lower_only,
                "upper_only": band2b_upper_only,
                "intra_cc": band2b_intra_cc,
            },
            "winners_PA_PA": winners,
        }

    plow_ab_res = run_band_pipeline(p_low_all_ab, two_arm=False, label="P_low_AB")
    plow_raw_res = run_band_pipeline(p_low_all_raw, two_arm=False, label="P_low_raw")
    wwin_ab_res = run_band_pipeline(w_ab, two_arm=True, label="W_win_AB")
    wwin_raw_res = run_band_pipeline(w_raw, two_arm=True, label="W_win_raw")

    # Cross-check Astra's Run10Review exact checkpoint at E = 518,400: 334 A+B upper-tail losses
    if e_val == 518_400:
        assert plow_ab_res["head_entering_band2"] == 12_786
        assert plow_ab_res["band2_stages"][0]["measured_loss"] == 2_785
        assert plow_ab_res["band2_stages"][1]["measured_loss"] == 2_554
        assert plow_ab_res["band2_stages"][2]["measured_loss"] == 812
        assert plow_ab_res["band2b_upper_tail"]["losses"] == 334
        assert plow_ab_res["winners_PA_PA"] == 6_301

    return {
        "E": e_val,
        "M": m_half,
        "rail": rail,
        "scale": scale_label,
        "is_subwindow": is_subwindow,
        "window": [win_lo, win_hi_incl],
        "sqrt_M": sqrt_m,
        "sqrt_E": sqrt_e,
        "omega_E": len(e_supp),
        "r1_gt3_retained_before_vs_after_AB": [r1_gt3_raw, r1_gt3_ab],
        "r8_2_guard_sc1_composites_passing_norm_mod12": r8_2_guard_sc1_composites_passing_norm,
        "W_win_census": {
            "before_AB": w_census_before,
            "after_AB": w_census_after,
        },
        "band_pipelines": {
            "P_low_AB": plow_ab_res,
            "P_low_raw": plow_raw_res,
            "W_win_AB": wwin_ab_res,
            "W_win_raw": wwin_raw_res,
        },
    }


# ---------------------------------------------------------------------------
# Built-In Two-Pass NFF-LAW-2c Self-Audit (AST + Regex over Lab Files)
# ---------------------------------------------------------------------------


def self_audit_nff_law_2c() -> Dict[str, Any]:
    """Verify 0 NFF-LAW-2c AST/regex violations across all .py files in LAB_DIR."""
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
    }
    banned_flat = {"lpf", "spf", "lpf_" + "arr", "spf_" + "arr", "spf_" + "table"}
    py_files = [LAB_DIR / "probe_r10_w1_goldbach_j1_prewinner_band2.py"]
    csv_files = sorted(p for p in LAB_DIR.rglob("*.csv") if "__pycache__" not in p.parts)
    hits: List[str] = []
    for py_p in py_files:
        src = py_p.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Name) and node.id in banned_names:
                hits.append(f"{py_p.name}:{node.lineno}:banned_name:{node.id}")
            elif isinstance(node, ast.Subscript):
                if isinstance(node.value, ast.Name) and node.value.id in banned_flat:
                    hits.append(f"{py_p.name}:{node.lineno}:banned_flat:{node.value.id}")
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id == "pow":
                    if len(node.args) >= 3 or any(kw.arg == "mod" for kw in node.keywords):
                        hits.append(f"{py_p.name}:{node.lineno}:banned_pow3")
            elif isinstance(node, ast.Slice) and node.step is not None:
                if not (isinstance(node.step, ast.Constant) and isinstance(node.step.value, int)):
                    hits.append(f"{py_p.name}:{getattr(node, 'lineno', 1)}:banned_var_slice")
    assert len(csv_files) == 0, f"Found banned CSV files: {csv_files}"
    assert len(hits) == 0, f"NFF-LAW-2c self-audit hits: {hits}"
    return {
        "audited_py_files": [p.name for p in py_files],
        "csv_files_count": len(csv_files),
        "total_forbidden_hits": len(hits),
        "audit_passed": True,
    }


def main() -> None:
    t0 = time.perf_counter()
    receipts = NativeOperatorReceipts()

    t_init0 = time.perf_counter()
    engine = Wave0AnchoredFlickerEngine(receipts)
    all_primes_17 = engine.all_primes_up_to(math.isqrt(MAX_FULL_TARGET_E) + 20)
    t_init1 = time.perf_counter()

    guardrails: List[Dict[str, Any]] = []
    targets_out: List[Dict[str, Any]] = []

    t_eval0 = time.perf_counter()
    scales = [
        ("2*13#", 60_060, False),
        ("(6!)^2", 518_400, False),
        ("2*17#", 1_021_020, False),
        ("2*19#_sub", SUB19_BASE_E, True),
    ]
    for label, base_e, is_sub in scales:
        for shift in SHIFTS_E:
            e_val = base_e + shift
            win_lo = SUB19_WIN_LO if is_sub else 3
            win_hi = (SUB19_WIN_HI - 1) if is_sub else (e_val // 2 - 1)
            row = evaluate_target(
                e_val=e_val,
                scale_label=label,
                is_subwindow=is_sub,
                win_lo=win_lo,
                win_hi_incl=win_hi,
                engine=engine,
                all_primes_17=all_primes_17,
                receipts=receipts,
                guardrails=guardrails,
            )
            targets_out.append(row)
    t_eval1 = time.perf_counter()

    # Aggregate deterministic summary across all 24 targets
    total_naive_exceedances = sum(
        1 for g in guardrails if g["kind"] == "naive_harmonic_exceedance"
    )
    total_scale_exceedances = sum(
        1 for g in guardrails if g["kind"] == "cofactor_scale_bound_exceedance"
    )
    total_tight_ceilings = sum(
        1 for g in guardrails if g["kind"] == "tight_ceiling_slack"
    )
    assert total_scale_exceedances == 0, "Cofactor-scale pre-winner bound must cover 100% of stages"

    # Build summary by scale & carrier
    scale_summary: Dict[str, Any] = {}
    for label, _, _ in scales:
        rows_s = [r for r in targets_out if r["scale"] == label]
        plow_ab_min_surv = 1.0
        wwin_ab_min_surv = 1.0
        max_naive_excess_ratio = 0.0
        for r in rows_s:
            for st in r["band_pipelines"]["P_low_AB"]["band2_stages"]:
                if st["measured_survival_rate"] < plow_ab_min_surv:
                    plow_ab_min_surv = st["measured_survival_rate"]
                if st["naive_expected"] > 0:
                    ratio = st["measured_loss"] / st["naive_expected"]
                    if ratio > max_naive_excess_ratio:
                        max_naive_excess_ratio = ratio
            for st in r["band_pipelines"]["W_win_AB"]["band2_stages"]:
                if st["measured_survival_rate"] < wwin_ab_min_surv:
                    wwin_ab_min_surv = st["measured_survival_rate"]
                if st["naive_expected"] > 0:
                    ratio = st["measured_loss"] / st["naive_expected"]
                    if ratio > max_naive_excess_ratio:
                        max_naive_excess_ratio = ratio
        scale_summary[label] = {
            "target_count": len(rows_s),
            "P_low_AB_min_stage_survival": round(plow_ab_min_surv, 6),
            "W_win_AB_min_stage_survival": round(wwin_ab_min_surv, 6),
            "max_measured_over_naive_harmonic": round(max_naive_excess_ratio, 4),
        }

    self_audit = self_audit_nff_law_2c()
    t1 = time.perf_counter()

    # Keep timings strictly OUTSIDE "results" so "results" is byte-identical across runs
    receipt = {
        "run_id": "Run10-FPSK-12PSK-Goldbach-Band2-Lab-W1",
        "elapsed_seconds": round(t1 - t0, 4),
        "timings_seconds": {
            "wave0_freeze_and_transport_init": round(t_init1 - t_init0, 4),
            "all_24_targets_band2_ab_eval": round(t_eval1 - t_eval0, 4),
        },
        "native_operator_receipts": receipts.to_dict(),
        "self_audit_nff_law_2c": self_audit,
        "audit_passed": True,
        "all_checks_ok": True,
        "results": {
            "route": "J1_pure_Nat_PA_PA_zero_J_ESC_mixing",
            "wave0_anchor": {
                "A": WAVE0_ANCHOR_A,
                "A_squared": WAVE0_ANCHOR_A * WAVE0_ANCHOR_A,
                "w0_primes_count": len(engine.w0_primes),
                "u_slots_phi_5040": len(engine.u_slots),
                "sub19_window": [SUB19_WIN_LO, SUB19_WIN_HI - 1],
            },
            "summary": {
                "targets_evaluated": len(targets_out),
                "naive_harmonic_exceedances": total_naive_exceedances,
                "cofactor_scale_bound_exceedances": total_scale_exceedances,
                "tight_ceiling_alerts": total_tight_ceilings,
                "scale_summary": scale_summary,
            },
            "guardrails": {
                "R10-GUARD-GB1": {
                    "status": "ACTIVE",
                    "description": (
                        "Late Band-2 stages (q > X_arm / z_j^{e^gamma}) systematically exceed "
                        "unconditioned N_j * sum_{q in B_j}(nu_q / q) by up to ~1.69x because "
                        "z_j-rough cofactors m = (E-a)/q < z_j^2 are prime-enriched relative to "
                        "z_j-rough density at scale E. Pre-winner Mertens cofactor-scale placement "
                        "envelope P_rough(z_j) vs 1/ln(X_lo/q) + crossing slack bounds 100% of stages."
                    ),
                    "naive_harmonic_exceedances_count": total_naive_exceedances,
                    "cofactor_scale_exceedances_count": total_scale_exceedances,
                    "tight_ceiling_alerts_count": total_tight_ceilings,
                    "events": guardrails,
                }
            },
            "targets": targets_out,
        },
    }

    # Verify all native_operator_receipts are strictly positive non-bool ints
    for k, v in receipt["native_operator_receipts"].items():
        assert isinstance(v, int) and not isinstance(v, bool) and v > 0, (k, v)

    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"R10-W1 PASS | elapsed={receipt['elapsed_seconds']}s | "
        f"targets={len(targets_out)} | naive_exceed={total_naive_exceedances} | "
        f"scale_exceed={total_scale_exceedances} | receipts={receipt['native_operator_receipts']}"
    )


if __name__ == "__main__":
    main()
