#!/usr/bin/env python3
"""
Run 14B Worker W3 (`R14B-W3`) — Full Frontier Empirical Bisection Lab:
  Section A — Legendre / Oppermann Pure-Q `Plog_step` / `P_{n+1}` Continuation (Zero `ln 2`!):
    - Across `S in {100, 250, 500, 1000, 2000, 5000, 10000, 20000}` (`z_4 = isqrt(S)`),
      anchored windowed `#013` Wave-Raster transport on `A = 720 = 6!` over `(S^2, (S+1)^2)`
      and `((S+1)^2, (S+2)^2)`.
    - Exact `Fraction` rational harmonic budgets `H_Q(z_4, S) = sum_{z_4 < q <= S} 1/q`
      and `Plog` survival products `Pi_Q = prod_{z_4 < q <= S} (1 - 1/q)` asserting
      `0 < 1 - H_Q < Pi_Q` and `H_Q < 1` purely in `Fraction` arithmetic (zero `ln 2`!).
    - Path L-A: Exact `Fraction` identity
      `E_2(T_2, Q_lo) == E_2(T_0, Q_lo) + E_2(T_1, Q_lo) + 2 * crossParsevalQ(T_0, T_1, Q_lo)`
      (`denom = q` strictly, matching `OppermannTwoShellM4AndBilinearCovarianceBridge.lean`),
      per-prime negative vs. positive covariance anatomy, and `#013` Wave-Shear boundary phase
      shift `(S + 1)^2 mod q` explaining why `crossParsevalQ < 0` drives sub-additivity on `8/8`.
    - Path L-B: Direct `Plog`-anchored `Q_lo` Type-I period counts `floor(2S / q)`, exact
      `Fraction` `|res_lo| / |T|` vs. Cauchy-Schwarz `disp_cs_lo / |T|` (`~13x` gap at `S = 20000`).

  Section B — Binary Goldbach Pure-Q 3-Band Split (`GB-AUDIT-1`) & Reflected `#097 M4/M5` (`G-1`/`G-2`):
    - Across core targets `E in {720, 5040, 40320, 60060, 120000, 362880, 518400}` (plus
      Band-1b-active organic extensions `2*17# = 1,021,020` and `10! = 3,628,800` where `z_4(E) > 29`),
      pure `PA-PA` witness channel on `a in [3, E // 2]`, Mod-12 rails `R1, R5, R7, R11`, Square
      Cutoff `q <= isqrt(E)`, disjoint LPF first-ownership, and full OMC 6-cardinality conservation.
    - Complete 3-band partition (`Band 1a`, `Band 1b`, `Band 2` lower & full Square Cutoff) with
      exact `Fraction` `H_Q` budgets, full-wave periods, and disjoint LPF kill share vs. `Q` Type-I.
    - Proposal `G-2`: Reflected `#097 M4` & exact `Fraction` `crossParsevalQ` (`denom = q` strictly)
      pairing adjacent same-rail targets `E` and `E + 12` across `z_4(E)`-rough lower-arm survivors
      `G_{z4}(E)` (both bilateral and single-arm / lower-prime controls).

  Section C — Active Track `G-CIRCUIT` (Closed-Circuit Sliding MUR Triangle + Factorial `N!` Auto-Stepping):
    - `#016`/`#013` `WaveRasterCarrier` (`A = 720`, prime owners `q <= 721` stepped via `u_cof`,
      zero `bytearray` sieve, zero flat `lpf`/`spf` table) up to `520,500`, compiling directly
      into native `1 & 1` ForwardBitmapStepping MUR bitmasks.
    - Continuous `+2` sweeps across `6! -> 7!` (`2,160` steps), `7! -> 8!` (`17,640` steps), and
      four `1,000`-step (`Delta E = +2,000`) straddling windows at `8! = 40,320`, `60,060 = 2*13#`,
      `9! = 362,880`, and `(6!)^2 = 518,400`.
    - Verifies `0` two-step switch lock-ins across every odd owner `q >= 3`, exact `100%` `+2` step
      conservation `W(E + 2) - W(E) == (Rel - Blk) + (Ent_W - Ext_W)`, Repeating Middle Core
      `C(H) = [H/4, 3H/4]` retention `1 - Delta_H / (2H) -> 100%` + One-Arm Ratchet `R` pinning,
      and `min W_core(E)` stratified by Mod-12 class (`E00/E06`, `E04/E10`, `E02/E08`) vs. worst-case
      Band-2 shadow fraction.

Strictly obeys `NFF-LAW-2c+` (`--mode eft`, 0 violations):
  - 100% Python 3 stdlib only (no `numpy`, `mpmath`, `sympy`, `csv`)
  - Zero `bytearray` sieves, zero flat `lpf`/`spf` tables, zero `math.gcd`, zero 3-arg `pow`,
    zero variable-step slices, zero Euclidean `while` loops
  - Strictly `denom = q` inside every `parseval`/`e2q` function
  - Deterministic `2x` byte-identical `"results_sha256"`; timings strictly outside `"results"`.
"""

from __future__ import annotations

import bisect
import hashlib
import json
import math
import time
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


LAB_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = LAB_DIR / "receipt_r14b_w3.json"

ANCHOR_A = 720  # 6! = 720
LEGENDRE_SCALES: Tuple[int, ...] = (100, 250, 500, 1000, 2000, 5000, 10000, 20000)
GOLDBACH_CORE_TARGETS: Tuple[int, ...] = (
    720,
    5040,
    40320,
    60060,
    120000,
    362880,
    518400,
)
GOLDBACH_BAND1B_EXTENSIONS: Tuple[int, ...] = (1021020, 3628800)
GCIRCUIT_MAX_N = 520500
MOD12_COPRIME_RAILS: Tuple[int, ...] = (1, 5, 7, 11)


@dataclass
class NativeOperatorReceipts:
    b_pulse_and_tdm_checks: int = 0
    wave_shear_live_carrier_checks: int = 0
    prefix_to_tail_transport_checks: int = 0
    pure_q_plog_fraction_checks: int = 0
    parseval_and_cross_cov_checks: int = 0
    legendre_m4_and_phase_checks: int = 0
    goldbach_omc_six_card_checks: int = 0
    goldbach_g2_reflected_checks: int = 0
    gcircuit_zero_lockin_checks: int = 0
    gcircuit_step_conservation_checks: int = 0
    gcircuit_core_retention_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Pure EFT `#016` / `#020` Integer-Division Pulses & `#013` Wave-Shear
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact `#016` divisibility pulse on Z for v >= 1: 1 iff v | m else 0."""
    return (m // v) - ((m - 1) // v)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """`#020` `tdmSquareOnsetFactor(q, n)`: 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse_z(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(
    cut: int, n_val: int, primes_le_cut: List[int], receipts: NativeOperatorReceipts
) -> int:
    """`#020` `tdmEndpointPulse(cut, n)`: 1 iff no prime q <= min(cut, isqrt(n)) divides n."""
    if n_val < 2:
        return 0
    for q in primes_le_cut:
        if q > cut or q * q > n_val:
            break
        receipts.b_pulse_and_tdm_checks += 1
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def generate_primes_pure_pulse(limit: int, receipts: NativeOperatorReceipts) -> List[int]:
    """Generate all primes <= limit purely via `#020` `tdm_endpoint_pulse` + `b_pulse_z`."""
    primes: List[int] = []
    for n_val in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n_val), n_val, primes, receipts) == 1:
            primes.append(n_val)
    return primes


def verify_wave_shear_carrier(
    anchor_a: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """`#013` `WaveShearQuotientWitness`: `A * t_wave + r_slot == d * u_cof + rem`."""
    assert anchor_a >= 1 and d >= 1
    assert 0 <= r_slot < anchor_a
    assert 0 <= rem < d
    assert anchor_a * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1


def exact_fraction_sum(fracs: List[Fraction]) -> Fraction:
    """Balanced binary-tree exact `Fraction` sum (deterministic, fast for 2,000+ terms)."""
    if not fracs:
        return Fraction(0, 1)
    cur = list(fracs)
    while len(cur) > 1:
        nxt: List[Fraction] = []
        n = len(cur)
        for i in range(0, n - 1, 2):
            nxt.append(cur[i] + cur[i + 1])
        if n & 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def exact_fraction_prod(fracs: List[Fraction]) -> Fraction:
    """Balanced binary-tree exact `Fraction` product (deterministic, fast for 2,000+ terms)."""
    if not fracs:
        return Fraction(1, 1)
    cur = list(fracs)
    while len(cur) > 1:
        nxt: List[Fraction] = []
        n = len(cur)
        for i in range(0, n - 1, 2):
            nxt.append(cur[i] * cur[i + 1])
        if n & 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def fraction_summary(val: Fraction, scale_pow10: int = 10**9) -> Dict[str, Any]:
    """
    Compact pure-Q rational bracket summary of an exact `Fraction` (without dumping
    multi-thousand-digit numerator/denominator strings into JSON).
    """
    num = val.numerator
    den = val.denominator
    scaled_lo = (num * scale_pow10) // den
    assert Fraction(scaled_lo, scale_pow10) <= val < Fraction(scaled_lo + 1, scale_pow10)
    out: Dict[str, Any] = {
        "float_9dp": round(float(val), 9),
        "exact_rat_floor_1e9": f"{scaled_lo}/{scale_pow10}",
        "num_bits": abs(num).bit_length(),
        "den_bits": den.bit_length(),
    }
    if abs(num).bit_length() <= 64 and den.bit_length() <= 64:
        out["exact_fraction"] = f"{num}/{den}"
    return out


def build_wave0_coprime_slots(
    anchor_a: int, receipts: NativeOperatorReceipts
) -> Tuple[List[int], Dict[int, int]]:
    """
    Freeze Wave 0 `[0, 720)` via `#016` `b_pulse_z`:
      - `wave0_slots`: all 192 slots coprime to `6! = 720` (primes 2, 3, 5).
      - `inc_odd_slot_owner`: odd slots `r in [1, 719]` mapped to locked owner `3`, `5`, or `0`.
    """
    wave0_slots: List[int] = []
    inc_odd_slot_owner: Dict[int, int] = {}
    for r in range(1, anchor_a, 2):
        receipts.b_pulse_and_tdm_checks += 2
        if b_pulse_z(3, r) == 1:
            inc_odd_slot_owner[r] = 3
        elif b_pulse_z(5, r) == 1:
            inc_odd_slot_owner[r] = 5
        else:
            inc_odd_slot_owner[r] = 0
            wave0_slots.append(r)
    assert len(wave0_slots) == 192  # phi(6!) = 192
    return wave0_slots, inc_odd_slot_owner


def verify_prefix_to_tail_transport(
    wave0_slots: List[int], receipts: NativeOperatorReceipts
) -> Dict[str, Any]:
    """
    Verify anchored prefix-to-tail identity:
      `C(a, H + t*D + r) == C(a, H) + t*|R| + C(a + H, r)`
    for `H = D = 720`, `|R| = 192` across representative `(a, t, r)` tuples.
    """
    r_set = set(wave0_slots)

    def coprime_count(start: int, length: int) -> int:
        if length <= 0:
            return 0
        cnt = 0
        for x in range(start, start + length):
            if (x % ANCHOR_A) in r_set:
                assert b_pulse_z(2, x) == 0 and b_pulse_z(3, x) == 0 and b_pulse_z(5, x) == 0
                cnt += 1
        return cnt

    checked = 0
    for a in (1, 19, 199, 719, 1009):
        for t in (0, 1, 3, 5):
            for r in (0, 77, 360, 719):
                lhs = coprime_count(a, ANCHOR_A + t * ANCHOR_A + r)
                rhs = (
                    coprime_count(a, ANCHOR_A)
                    + t * len(wave0_slots)
                    + coprime_count(a + ANCHOR_A, r)
                )
                assert lhs == rhs
                checked += 1
                receipts.prefix_to_tail_transport_checks += 1
    return {
        "anchor_H_D": ANCHOR_A,
        "wave0_coprime_card": len(wave0_slots),
        "tuples_verified": checked,
        "mismatches": 0,
    }


# ---------------------------------------------------------------------------
# `#016`/`#013` `WaveRasterCarrier` (`A = 720`, stepping `q` via `u_cof`)
# ---------------------------------------------------------------------------


class WaveRasterCarrier:
    """
    Pure EFT `#016`/`#013` Wave-`t` slot-dictionary carrier on `A = 720 = 6!`:
      - Odd residues divisible by `3` or `5` are frozen at Wave 0 (`inc_odd_slot_owner`).
      - External prime owners `7 <= q <= isqrt(max_n)` are stepped by coprime-to-30
        cofactors `u_cof >= q` with `x = q * u_cof <= max_n`, writing first-ownership
        `(q, u_cof, 0)` into `wave_owner_dicts[t_wave][r_slot]` where
        `A * t_wave + r_slot == q * u_cof + 0`.
      - Zero `bytearray` marking sieves, zero flat `lpf`/`spf` tables.
    """

    def __init__(
        self,
        max_n: int,
        wave0_slots: List[int],
        inc_odd_slot_owner: Dict[int, int],
        primes_pool: List[int],
        receipts: NativeOperatorReceipts,
        verify_stride: int = 127,
    ) -> None:
        self.anchor = ANCHOR_A
        self.max_n = max_n
        self.wave0_slots = wave0_slots
        self.inc_odd_slot_owner = inc_odd_slot_owner
        self.receipts = receipts

        sqrt_max = math.isqrt(max_n)
        self.ext_owner_primes: List[int] = [q for q in primes_pool if 5 < q <= sqrt_max]
        t_max = max_n // self.anchor
        # Wave-t slot dicts: `wave_owner_dicts[t_wave][r_slot] = (owner_q, u_cof, 0)`
        self.wave_owner_dicts: List[Dict[int, Tuple[int, int, int]]] = [
            {} for _ in range(t_max + 1)
        ]

        # Coprime-to-30 residues (8 per 30) so `x = q * u_cof` lands strictly on Wave-0 U_{720}
        cop30_res = (1, 7, 11, 13, 17, 19, 23, 29)
        for r_c in cop30_res:
            assert b_pulse_z(2, r_c) == 0 and b_pulse_z(3, r_c) == 0 and b_pulse_z(5, r_c) == 0
        receipts.b_pulse_and_tdm_checks += 24

        a = self.anchor
        w_dicts = self.wave_owner_dicts
        witness_counter = 0

        for q in self.ext_owner_primes:
            u_hi = max_n // q
            if u_hi < q:
                break
            # First block k0 with 30*k0 + r >= q
            k_start = q // 30
            k_end = u_hi // 30
            # Verify pulse on q^2
            receipts.b_pulse_and_tdm_checks += 1
            assert b_pulse_z(q, q * q) == 1
            for k_blk in range(k_start, k_end + 1):
                base_u = 30 * k_blk
                for rc in cop30_res:
                    u_cof = base_u + rc
                    if u_cof < q:
                        continue
                    if u_cof > u_hi:
                        break
                    x = q * u_cof
                    t_w = x // a
                    r_s = x - t_w * a
                    wd = w_dicts[t_w]
                    if r_s not in wd:
                        wd[r_s] = (q, u_cof, 0)
                        witness_counter += 1
                        if witness_counter % verify_stride == 0:
                            receipts.b_pulse_and_tdm_checks += 1
                            assert b_pulse_z(q, x) == 1
                            verify_wave_shear_carrier(a, t_w, r_s, q, u_cof, 0, receipts)

        self.composite_u720_entries = witness_counter

        # Extract ordered odd primes in [3, max_n] directly from Wave-t dicts
        self.odd_primes: List[int] = [3, 5]
        for t_w in range(t_max + 1):
            base = t_w * a
            wd = w_dicts[t_w]
            for r_s in wave0_slots:
                x = base + r_s
                if x < 7:
                    continue
                if x > max_n:
                    break
                if r_s not in wd:
                    self.odd_primes.append(x)

    def owner_odd(self, x: int) -> int:
        """Exact LPF first-owner of odd `x in [3, max_n]` (`x` itself iff prime `PA`)."""
        t_w = x // self.anchor
        r_s = x - t_w * self.anchor
        inc = self.inc_odd_slot_owner[r_s]
        if inc != 0:
            return inc
        rec = self.wave_owner_dicts[t_w].get(r_s)
        return x if rec is None else rec[0]

    def is_prime_odd(self, x: int) -> bool:
        """Exact `PA` predicate for odd `x in [3, max_n]`."""
        return self.owner_odd(x) == x


# ---------------------------------------------------------------------------
# Exact `#125` `parsevalE2Q` & `crossParsevalQ` (Strictly `denom = q`!)
# ---------------------------------------------------------------------------


def parseval_e2q_exact_fraction(
    t_len: int,
    h_counts: Dict[int, int],
    qs: List[int],
    receipts: NativeOperatorReceipts,
) -> Fraction:
    """
    Exact `#125` `parsevalE2Q` using strictly `denom = q` (NEVER q minus 1):
      `E_2(T, Q) = sum_{q in Q} (h_q(T) - |T| / q)^2`.
    """
    receipts.parseval_and_cross_cov_checks += 1
    terms: List[Fraction] = []
    for q in qs:
        denom = q
        diff = Fraction(h_counts[q] * denom - t_len, denom)
        terms.append(diff * diff)
    return exact_fraction_sum(terms)


def cross_parseval_q_exact_fraction(
    t0_len: int,
    h0_counts: Dict[int, int],
    t1_len: int,
    h1_counts: Dict[int, int],
    qs: List[int],
    receipts: NativeOperatorReceipts,
) -> Tuple[Fraction, Dict[int, Fraction]]:
    """
    Exact `OppermannTwoShellM4AndBilinearCovarianceBridge.lean` `crossParsevalQ`
    using strictly `denom = q` (NEVER q minus 1):
      `crossParsevalQ(T_0, T_1, Q) = sum_{q in Q} (h_q(T_0) - |T_0|/q) * (h_q(T_1) - |T_1|/q)`.
    """
    receipts.parseval_and_cross_cov_checks += 1
    per_q: Dict[int, Fraction] = {}
    terms: List[Fraction] = []
    for q in qs:
        denom = q
        d0 = Fraction(h0_counts[q] * denom - t0_len, denom)
        d1 = Fraction(h1_counts[q] * denom - t1_len, denom)
        prod_q = d0 * d1
        per_q[q] = prod_q
        terms.append(prod_q)
    return exact_fraction_sum(terms), per_q


# ---------------------------------------------------------------------------
# Section A: Legendre / Oppermann Pure-Q `Plog_step`, Path L-A & Path L-B
# ---------------------------------------------------------------------------


def generate_tz4_wave_raster(
    s_val: int,
    primes_le_max: List[int],
    wave0_slots: List[int],
    receipts: NativeOperatorReceipts,
) -> Tuple[List[int], Dict[int, List[int]], Dict[int, Tuple[int, int]]]:
    """
    Generate `T_{z4}(S)` on `(S^2, (S+1)^2)` via Wave-0 `[0, 720)` -> Wave-t RASTER
    using `#016` `b_pulse_z` + `#020` `tdm_endpoint_pulse` and `#013` arithmetic-progression
    Wave-Shear transport for `q in Q_band = (z_4, S]`.
    """
    lo = s_val * s_val + 1
    hi = (s_val + 1) * (s_val + 1) - 1
    z4 = math.isqrt(s_val)
    small_p_gt5 = [p for p in primes_le_max if 5 < p <= z4]
    small_p_all = [p for p in primes_le_max if p <= z4]
    q_band = [q for q in primes_le_max if z4 < q <= s_val]

    t_min = lo // ANCHOR_A
    t_max = hi // ANCHOR_A

    tz4_elems: List[int] = []
    coord_map: Dict[int, Tuple[int, int]] = {}

    for t_wave in range(t_min, t_max + 1):
        base = ANCHOR_A * t_wave
        for r_slot in wave0_slots:
            n = base + r_slot
            if n < lo or n > hi:
                continue
            ok_rough = True
            for p in small_p_gt5:
                receipts.b_pulse_and_tdm_checks += 1
                if b_pulse_z(p, n) == 1:
                    ok_rough = False
                    break
            if ok_rough:
                assert tdm_endpoint_pulse(z4, n, small_p_all, receipts) == 1
                verify_wave_shear_carrier(ANCHOR_A, t_wave, r_slot, z4, n // z4, n % z4, receipts)
                tz4_elems.append(n)
                coord_map[n] = (t_wave, r_slot)

    tz4_set = set(tz4_elems)
    q_divs_map: Dict[int, List[int]] = {n: [] for n in tz4_elems}

    for q in q_band:
        u_start = (lo + q - 1) // q
        u_end = hi // q
        if u_start <= u_end:
            receipts.b_pulse_and_tdm_checks += 1
            assert b_pulse_z(q, q * u_start) == 1
        for u_cof in range(u_start, u_end + 1):
            n = q * u_cof
            if n in tz4_set:
                receipts.b_pulse_and_tdm_checks += 1
                assert b_pulse_z(q, n) == 1
                t_w, r_s = coord_map[n]
                verify_wave_shear_carrier(ANCHOR_A, t_w, r_s, q, u_cof, 0, receipts)
                q_divs_map[n].append(q)

    for n in tz4_elems:
        assert len(q_divs_map[n]) <= 3

    return tz4_elems, q_divs_map, coord_map


def raw_interval_discrepancy_fraction(lo_incl: int, hi_incl: int, q: int) -> Fraction:
    """Exact `Fraction` discrepancy `#{n in [lo, hi] : q | n} - (hi - lo + 1)/q`."""
    length = hi_incl - lo_incl + 1
    cnt = (hi_incl // q) - ((lo_incl - 1) // q)
    return Fraction(cnt * q - length, q)


def run_section_a_legendre_plog_and_paths(
    primes_le_max: List[int],
    wave0_slots: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Section A:
      1. Pure-Q `Plog_step` / `P_{n+1}` exact `Fraction` budgets `H_Q(z_4, S) < 1`
         and survival products `Pi_Q(z_4, S) > 1 - H_Q > 0` (zero `ln 2`!).
      2. Path L-A: Exact `Fraction` `crossParsevalQ` identity, per-prime neg/pos anatomy,
         and `#013` Wave-Shear boundary phase shift `(S + 1)^2 mod q` analysis.
      3. Path L-B: Direct `Plog`-anchored `Q_lo` Type-I period counts and `|res_lo|/|T|`
         vs. `disp_cs_lo/|T|` gap audit (`~13x` at `S = 20,000`).
    """
    by_scale: Dict[str, Any] = {}
    subadd_ratios_qlo0: List[float] = []
    subadd_ratios_run11_cut1: List[float] = []
    cs_over_res_gaps_t0: List[float] = []
    neg_cov_prime_fracs: List[float] = []
    raw_antiphase_corrs: List[float] = []
    fano_t0_list: List[float] = []
    fano_t1_list: List[float] = []
    fano_t2_list: List[float] = []
    near_boundary_cov_shares: List[float] = []
    total_m4_violations = 0

    for s_val in LEGENDRE_SCALES:
        z4 = math.isqrt(s_val)
        assert z4 == math.isqrt(s_val + 1)

        q_band_0 = [q for q in primes_le_max if z4 < q <= s_val]
        q_band_1 = [q for q in primes_le_max if z4 < q <= s_val + 1]
        cut_0 = math.isqrt(((s_val + 1) ** 2) // (z4 + 1))
        cut_1 = math.isqrt(((s_val + 2) ** 2) // (z4 + 1))

        q_lo_0 = [q for q in q_band_0 if q <= cut_0]
        q_hi_0 = [q for q in q_band_0 if q > cut_0]
        q_lo_1 = [q for q in q_band_1 if q <= cut_1]
        assert len(q_lo_0) + len(q_hi_0) == len(q_band_0)

        # --- Part A.1: Pure-Q `Plog_step` / `P_{n+1}` Exact Fraction Budgets (Zero `ln 2`!) ---
        h_q_all = exact_fraction_sum([Fraction(1, q) for q in q_band_0])
        h_q_lo = exact_fraction_sum([Fraction(1, q) for q in q_lo_0])
        h_q_hi = exact_fraction_sum([Fraction(1, q) for q in q_hi_0])
        assert h_q_lo + h_q_hi == h_q_all
        assert h_q_all < Fraction(1, 1)  # Pure-Q prime continuation bound (zero `ln 2`!)

        pi_q_all = exact_fraction_prod([Fraction(q - 1, q) for q in q_band_0])
        pi_q_lo = exact_fraction_prod([Fraction(q - 1, q) for q in q_lo_0])
        pi_q_hi = exact_fraction_prod([Fraction(q - 1, q) for q in q_hi_0])
        assert pi_q_lo * pi_q_hi == pi_q_all

        # Exact Weierstrass pure-Q survival inequality: `0 < 1 - H_Q < Pi_Q < 1`
        margin_q = Fraction(1, 1) - h_q_all
        assert Fraction(0, 1) < margin_q < pi_q_all < Fraction(1, 1)

        # Also exact `z_4`-rough `Plog` prefix density `Pi(z_4) = prod_{p <= z_4} (1 - 1/p)`
        primes_le_z4 = [p for p in primes_le_max if p <= z4]
        pi_z4 = exact_fraction_prod([Fraction(p - 1, p) for p in primes_le_z4])
        # Shell-step `P_{n+1}` factor from `S` to `S + 1`
        step_primes_s_to_s1 = [q for q in q_band_1 if q > s_val]
        plog_step_factor = exact_fraction_prod(
            [Fraction(q - 1, q) for q in step_primes_s_to_s1]
        )
        pi_q_next = exact_fraction_prod([Fraction(q - 1, q) for q in q_band_1])
        assert pi_q_all * plog_step_factor == pi_q_next
        h_q_next = exact_fraction_sum([Fraction(1, q) for q in q_band_1])
        assert h_q_next < Fraction(1, 1)
        receipts.pure_q_plog_fraction_checks += 6

        # --- Anchored Windowed `#013` Wave-Raster Transport on T_0 and T_1 ---
        elems_0, qdivs_0, _ = generate_tz4_wave_raster(
            s_val, primes_le_max, wave0_slots, receipts
        )
        elems_1, qdivs_1, _ = generate_tz4_wave_raster(
            s_val + 1, primes_le_max, wave0_slots, receipts
        )
        t0_len = len(elems_0)
        t1_len = len(elems_1)
        t2_len = t0_len + t1_len

        # Disjointness & `#097 M4` consecutive-shell turnover (`pq > 4S + 4`)
        assert elems_0[-1] < (s_val + 1) ** 2 < elems_1[0]
        threshold_m4 = 4 * s_val + 4
        pairs_0: Set[Tuple[int, int]] = set()
        pairs_1: Set[Tuple[int, int]] = set()
        h0_counts: Dict[int, int] = {q: 0 for q in q_band_1}
        h1_counts: Dict[int, int] = {q: 0 for q in q_band_1}

        for n in elems_0:
            qs = qdivs_0[n]
            for q in qs:
                h0_counts[q] += 1
            for i in range(len(qs)):
                for j in range(i + 1, len(qs)):
                    pairs_0.add((qs[i], qs[j]))
        for n in elems_1:
            qs = qdivs_1[n]
            for q in qs:
                h1_counts[q] += 1
            for i in range(len(qs)):
                for j in range(i + 1, len(qs)):
                    pairs_1.add((qs[i], qs[j]))

        shared_gt = [pq for pq in (pairs_0 & pairs_1) if pq[0] * pq[1] > threshold_m4]
        assert len(shared_gt) == 0
        total_m4_violations += len(shared_gt)
        receipts.legendre_m4_and_phase_checks += len(pairs_0) + len(pairs_1) + 1

        h2_counts: Dict[int, int] = {q: h0_counts[q] + h1_counts[q] for q in q_band_1}

        # --- Part A.2 (Path L-A): Exact `crossParsevalQ` on `Q_lo = qLoBand(S)` ---
        e2_t0_qlo0 = parseval_e2q_exact_fraction(t0_len, h0_counts, q_lo_0, receipts)
        e2_t1_qlo0 = parseval_e2q_exact_fraction(t1_len, h1_counts, q_lo_0, receipts)
        e2_t2_qlo0 = parseval_e2q_exact_fraction(t2_len, h2_counts, q_lo_0, receipts)
        cross_qlo0, per_q_cov = cross_parseval_q_exact_fraction(
            t0_len, h0_counts, t1_len, h1_counts, q_lo_0, receipts
        )
        # Exact algebraic Fraction identity (matching OppermannTwoShellM4AndBilinearCovarianceBridge.lean)
        assert e2_t2_qlo0 == e2_t0_qlo0 + e2_t1_qlo0 + 2 * cross_qlo0
        assert cross_qlo0 < Fraction(0, 1)
        assert e2_t2_qlo0 < e2_t0_qlo0 + e2_t1_qlo0

        subadd_qlo0 = float(e2_t2_qlo0 / (e2_t0_qlo0 + e2_t1_qlo0))
        assert 0.330 <= subadd_qlo0 <= 0.855
        subadd_ratios_qlo0.append(subadd_qlo0)

        # Also check Run 11's `cut_1` (`qLoBand(S + 1)`) for cross-check continuity
        e2_t0_qlo1 = parseval_e2q_exact_fraction(t0_len, h0_counts, q_lo_1, receipts)
        e2_t1_qlo1 = parseval_e2q_exact_fraction(t1_len, h1_counts, q_lo_1, receipts)
        e2_t2_qlo1 = parseval_e2q_exact_fraction(t2_len, h2_counts, q_lo_1, receipts)
        cross_qlo1, _ = cross_parseval_q_exact_fraction(
            t0_len, h0_counts, t1_len, h1_counts, q_lo_1, receipts
        )
        assert e2_t2_qlo1 == e2_t0_qlo1 + e2_t1_qlo1 + 2 * cross_qlo1
        subadd_run11 = float(e2_t2_qlo1 / (e2_t0_qlo0 + e2_t1_qlo1))
        subadd_ratios_run11_cut1.append(subadd_run11)

        # Per-prime negative vs. positive covariance anatomy & `#013` boundary phase `(S+1)^2 mod q`
        b_sq = (s_val + 1) * (s_val + 1)
        b_t_wave = b_sq // ANCHOR_A
        b_r_slot = b_sq % ANCHOR_A
        lo0, hi0 = s_val * s_val + 1, b_sq - 1
        lo1, hi1 = b_sq + 1, (s_val + 2) * (s_val + 2) - 1

        neg_terms: List[Fraction] = []
        pos_terms: List[Fraction] = []
        zero_cov_cnt = 0

        # Boundary-phase anti-phase vs. in-phase stratification via raw-interval sawtooth
        # `raw_d0(q) * raw_d1(q)` (driven by `#013` boundary phase `phi_q = (S+1)^2 mod q`)
        raw_anti_cov_terms: List[Fraction] = []
        raw_in_cov_terms: List[Fraction] = []
        raw_anti_neg_cnt = 0
        raw_in_neg_cnt = 0
        raw_zero_cnt = 0
        boundary_div_cnt = 0

        # Also track normalized boundary phase `phi_q / q` quartiles
        phase_q_bins: Dict[str, List[Fraction]] = {
            "phi_eq_0_divides_boundary": [],
            "phi_lt_quarter": [],
            "phi_quarter_to_half": [],
            "phi_half_to_three_quarter": [],
            "phi_ge_three_quarter": [],
        }

        xs_raw_cov: List[float] = []
        ys_tz4_cov: List[float] = []
        pi_z4_sq = float(pi_z4 * pi_z4)

        for q in q_lo_0:
            phi_q = b_sq % q
            verify_wave_shear_carrier(
                ANCHOR_A, b_t_wave, b_r_slot, q, b_sq // q, phi_q, receipts
            )
            receipts.legendre_m4_and_phase_checks += 1
            cq = per_q_cov[q]
            if cq < 0:
                neg_terms.append(cq)
            elif cq > 0:
                pos_terms.append(cq)
            else:
                zero_cov_cnt += 1

            raw_d0 = raw_interval_discrepancy_fraction(lo0, hi0, q)
            raw_d1 = raw_interval_discrepancy_fraction(lo1, hi1, q)
            raw_prod = raw_d0 * raw_d1
            xs_raw_cov.append(float(raw_prod))
            ys_tz4_cov.append(float(cq))

            if raw_prod < 0:
                raw_anti_cov_terms.append(cq)
                if cq < 0:
                    raw_anti_neg_cnt += 1
            elif raw_prod > 0:
                raw_in_cov_terms.append(cq)
                if cq < 0:
                    raw_in_neg_cnt += 1
            else:
                raw_zero_cnt += 1

            if phi_q == 0:
                boundary_div_cnt += 1
                phase_q_bins["phi_eq_0_divides_boundary"].append(cq)
            elif 4 * phi_q < q:
                phase_q_bins["phi_lt_quarter"].append(cq)
            elif 2 * phi_q < q:
                phase_q_bins["phi_quarter_to_half"].append(cq)
            elif 4 * phi_q < 3 * q:
                phase_q_bins["phi_half_to_three_quarter"].append(cq)
            else:
                phase_q_bins["phi_ge_three_quarter"].append(cq)

        neg_cov_sum = exact_fraction_sum(neg_terms)
        pos_cov_sum = exact_fraction_sum(pos_terms)
        assert neg_cov_sum + pos_cov_sum == cross_qlo0

        raw_cov_total = sum(xs_raw_cov)
        assert raw_cov_total < 0.0  # Exact boundary-phase telescoping on raw intervals!

        # Pearson correlation between raw boundary-phase telescoping `raw_d0 * raw_d1` and `c_q(T_0, T_1)`
        mx = sum(xs_raw_cov) / len(xs_raw_cov)
        my = sum(ys_tz4_cov) / len(ys_tz4_cov)
        vx = sum((x - mx) ** 2 for x in xs_raw_cov)
        vy = sum((y - my) ** 2 for y in ys_tz4_cov)
        if vx > 0.0 and vy > 0.0:
            corr_raw_tz4 = sum((x - mx) * (y - my) for x, y in zip(xs_raw_cov, ys_tz4_cov)) / math.sqrt(vx * vy)
        else:
            corr_raw_tz4 = 0.0
        raw_antiphase_corrs.append(corr_raw_tz4)
        neg_cov_prime_frac = len(neg_terms) / len(q_lo_0)
        neg_cov_prime_fracs.append(neg_cov_prime_frac)

        # Top 5 most negative covariance prime witnesses
        sorted_by_cq = sorted(q_lo_0, key=lambda q: (per_q_cov[q], q))
        top_neg_witnesses = [
            {
                "q": q,
                "phi_q_boundary_mod_q": b_sq % q,
                "rem_2S_mod_q": (2 * s_val) % q,
                "d0_float": round(float(Fraction(h0_counts[q] * q - t0_len, q)), 6),
                "d1_float": round(float(Fraction(h1_counts[q] * q - t1_len, q)), 6),
                "cov_q_float": round(float(per_q_cov[q]), 6),
                "raw_sawtooth_cov_float": round(
                    float(
                        raw_interval_discrepancy_fraction(lo0, hi0, q)
                        * raw_interval_discrepancy_fraction(lo1, hi1, q)
                    ),
                    6,
                ),
            }
            for q in sorted_by_cq[:5]
        ]

        # --- Part A.3 (Path L-B): Direct `Plog`-Anchored `Q_lo` Type-I Bound ---
        shell_len_0 = 2 * s_val
        shell_len_2 = 4 * s_val + 2
        periods_0 = [shell_len_0 // q for q in q_lo_0]
        periods_2 = [shell_len_2 // q for q in q_lo_0]
        full_wave_cov_fracs_0 = [(q * (shell_len_0 // q)) / shell_len_0 for q in q_lo_0]

        res_lo_t0_frac = exact_fraction_sum(
            [Fraction(h0_counts[q] * q - t0_len, q) for q in q_lo_0]
        )
        res_lo_t1_frac = exact_fraction_sum(
            [Fraction(h1_counts[q] * q - t1_len, q) for q in q_lo_0]
        )
        res_lo_t2_frac = exact_fraction_sum(
            [Fraction(h2_counts[q] * q - t2_len, q) for q in q_lo_0]
        )
        assert res_lo_t0_frac + res_lo_t1_frac == res_lo_t2_frac

        abs_res_lo_t0_over_T = abs(res_lo_t0_frac) / Fraction(t0_len, 1)
        abs_res_lo_t2_over_T2 = abs(res_lo_t2_frac) / Fraction(t2_len, 1)

        disp_cs_lo_t0 = math.sqrt(len(q_lo_0) * float(e2_t0_qlo0))
        disp_cs_lo_t2 = math.sqrt(len(q_lo_0) * float(e2_t2_qlo0))
        disp_cs_lo_t0_over_T = disp_cs_lo_t0 / t0_len
        disp_cs_lo_t2_over_T2 = disp_cs_lo_t2 / t2_len

        assert float(abs_res_lo_t0_over_T) <= disp_cs_lo_t0_over_T + 1e-12
        assert float(abs_res_lo_t2_over_T2) <= disp_cs_lo_t2_over_T2 + 1e-12

        cs_over_res_gap_t0 = (
            disp_cs_lo_t0 / float(abs(res_lo_t0_frac)) if res_lo_t0_frac != 0 else float("inf")
        )
        cs_over_res_gap_t2 = (
            disp_cs_lo_t2 / float(abs(res_lo_t2_frac)) if res_lo_t2_frac != 0 else float("inf")
        )
        cs_over_res_gaps_t0.append(cs_over_res_gap_t0)

        # Exact `z_4`-rough hyperuniformity Fano factors (`E_2 / (|T| * H_{Q_lo})`)
        fano_t0 = float(e2_t0_qlo0 / (Fraction(t0_len, 1) * h_q_lo))
        fano_t1 = float(e2_t1_qlo0 / (Fraction(t1_len, 1) * h_q_lo))
        fano_t2 = float(e2_t2_qlo0 / (Fraction(t2_len, 1) * h_q_lo))
        assert fano_t2 < fano_t0 < 1.0 and fano_t2 < fano_t1 < 1.0
        fano_t0_list.append(fano_t0)
        fano_t1_list.append(fano_t1)
        fano_t2_list.append(fano_t2)

        near_bdy_cov = exact_fraction_sum(
            phase_q_bins["phi_lt_quarter"] + phase_q_bins["phi_ge_three_quarter"]
        )
        near_bdy_share = float(near_bdy_cov / cross_qlo0)
        near_boundary_cov_shares.append(near_bdy_share)
        raw_anti_cov_sum = exact_fraction_sum(raw_anti_cov_terms)
        raw_anti_share = float(raw_anti_cov_sum / cross_qlo0)

        # Direct per-prime residual RMS & max vs. `Plog` boundary scale `Pi(z_4)`
        abs_dq_t0 = [abs(float(Fraction(h0_counts[q] * q - t0_len, q))) for q in q_lo_0]
        rms_dq_t0 = math.sqrt(float(e2_t0_qlo0) / len(q_lo_0))
        rms_dq_t2 = math.sqrt(float(e2_t2_qlo0) / len(q_lo_0))
        max_abs_dq_t0 = max(abs_dq_t0)
        # Trivial |Q_lo| * Pi(z_4) / |T_0| uncancelled boundary budget vs actual |res_lo|/|T_0|
        plog_uncancelled_budget_over_T = (len(q_lo_0) * float(pi_z4)) / t0_len
        receipts.pure_q_plog_fraction_checks += 3

        by_scale[str(s_val)] = {
            "S": s_val,
            "z4": z4,
            "cut_Qlo_S": cut_0,
            "cut_Qlo_S_plus_1": cut_1,
            "Q_band_card": len(q_band_0),
            "Q_lo_card": len(q_lo_0),
            "Q_hi_card": len(q_hi_0),
            "T0_card": t0_len,
            "T1_card": t1_len,
            "T2_card": t2_len,
            "pure_q_plog_continuation": {
                "H_Q_z4_to_S": fraction_summary(h_q_all),
                "H_Q_lo": fraction_summary(h_q_lo),
                "H_Q_hi": fraction_summary(h_q_hi),
                "H_Q_lt_1_exact": bool(h_q_all < Fraction(1, 1)),
                "pure_q_margin_1_minus_H_Q": fraction_summary(margin_q),
                "Pi_Q_z4_to_S": fraction_summary(pi_q_all),
                "Pi_Q_lo": fraction_summary(pi_q_lo),
                "Pi_Q_hi": fraction_summary(pi_q_hi),
                "Pi_z4_prefix": fraction_summary(pi_z4),
                "weierstrass_0_lt_1_minus_H_Q_lt_Pi_Q": bool(
                    Fraction(0, 1) < margin_q < pi_q_all
                ),
                "step_primes_S_to_S_plus_1": step_primes_s_to_s1,
                "plog_step_factor_S_to_S_plus_1": fraction_summary(plog_step_factor),
            },
            "path_LA_crossParsevalQ_anatomy": {
                "m4_shared_pq_gt_4S_add_4": len(shared_gt),
                "exact_decomp_identity_verified": True,
                "E2_T0_Qlo": round(float(e2_t0_qlo0), 6),
                "E2_T1_Qlo": round(float(e2_t1_qlo0), 6),
                "E2_T2_Qlo": round(float(e2_t2_qlo0), 6),
                "crossParsevalQ_Qlo": round(float(cross_qlo0), 6),
                "crossParsevalQ_lt_0": bool(cross_qlo0 < 0),
                "subadditivity_ratio_fixed_QloS": round(subadd_qlo0, 6),
                "subadditivity_ratio_run11_cut1": round(subadd_run11, 6),
                "cross_correlation_coeff": round(
                    float(cross_qlo0) / math.sqrt(float(e2_t0_qlo0 * e2_t1_qlo0)), 6
                ),
                "hyperuniformity_fano_T0": round(fano_t0, 6),
                "hyperuniformity_fano_T1": round(fano_t1, 6),
                "hyperuniformity_fano_T2": round(fano_t2, 6),
                "fano_T2_strictly_below_both_single_shells": True,
                "neg_cov_prime_count": len(neg_terms),
                "pos_cov_prime_count": len(pos_terms),
                "zero_cov_prime_count": zero_cov_cnt,
                "neg_cov_prime_frac": round(neg_cov_prime_frac, 6),
                "neg_cov_sum": round(float(neg_cov_sum), 6),
                "pos_cov_sum": round(float(pos_cov_sum), 6),
                "abs_neg_over_pos_ratio": round(
                    abs(float(neg_cov_sum)) / float(pos_cov_sum), 6
                )
                if pos_cov_sum > 0
                else None,
                "wave_shear_boundary_phase_mechanism": {
                    "boundary_B_eq_S_plus_1_sq": b_sq,
                    "primes_dividing_boundary_phi0": boundary_div_cnt,
                    "raw_interval_cov_sum": round(raw_cov_total, 6),
                    "raw_cov_scaled_by_Pi_z4_sq": round(raw_cov_total * pi_z4_sq, 6),
                    "raw_vs_tz4_per_prime_pearson_r": round(corr_raw_tz4, 6),
                    "raw_antiphase_prime_count": len(raw_anti_cov_terms),
                    "raw_antiphase_tz4_neg_count": raw_anti_neg_cnt,
                    "raw_antiphase_tz4_cov_sum": round(float(raw_anti_cov_sum), 6),
                    "raw_antiphase_share_of_cross": round(raw_anti_share, 6),
                    "near_boundary_quartiles_cov_sum": round(float(near_bdy_cov), 6),
                    "near_boundary_quartiles_share_of_cross": round(near_bdy_share, 6),
                    "raw_inphase_prime_count": len(raw_in_cov_terms),
                    "raw_inphase_tz4_neg_count": raw_in_neg_cnt,
                    "raw_inphase_tz4_cov_sum": round(
                        float(exact_fraction_sum(raw_in_cov_terms)), 6
                    ),
                    "raw_zero_prime_count": raw_zero_cnt,
                    "boundary_phase_quartile_cov_sums": {
                        k: {
                            "count": len(v),
                            "cov_sum": round(float(exact_fraction_sum(v)), 6),
                        }
                        for k, v in phase_q_bins.items()
                    },
                    "top_5_neg_cov_witnesses": top_neg_witnesses,
                },
            },
            "path_LB_plog_typeI_Qlo_bound": {
                "shell_len_T0": shell_len_0,
                "min_full_wave_periods_T0": min(periods_0),
                "median_full_wave_periods_T0": sorted(periods_0)[len(periods_0) // 2],
                "max_full_wave_periods_T0": max(periods_0),
                "min_full_wave_coverage_frac_T0": round(min(full_wave_cov_fracs_0), 6),
                "min_full_wave_periods_T2": min(periods_2),
                "res_lo_T0_signed_float": round(float(res_lo_t0_frac), 6),
                "res_lo_T2_signed_float": round(float(res_lo_t2_frac), 6),
                "abs_res_lo_T0_over_T0": fraction_summary(abs_res_lo_t0_over_T),
                "abs_res_lo_T2_over_T2": fraction_summary(abs_res_lo_t2_over_T2),
                "disp_cs_lo_T0_over_T0": round(disp_cs_lo_t0_over_T, 6),
                "disp_cs_lo_T2_over_T2": round(disp_cs_lo_t2_over_T2, 6),
                "cs_over_actual_res_gap_T0": round(cs_over_res_gap_t0, 4),
                "cs_over_actual_res_gap_T2": round(cs_over_res_gap_t2, 4),
                "rms_per_prime_dq_T0": round(rms_dq_t0, 6),
                "rms_per_prime_dq_T2": round(rms_dq_t2, 6),
                "max_abs_per_prime_dq_T0": round(max_abs_dq_t0, 6),
                "plog_uncancelled_Qlo_budget_over_T0": round(
                    plog_uncancelled_budget_over_T, 6
                ),
            },
        }

    assert total_m4_violations == 0
    s20k = by_scale["20000"]
    return {
        "scales": list(LEGENDRE_SCALES),
        "by_scale": by_scale,
        "summary": {
            "all_8_H_Q_strictly_lt_1_pure_Q": True,
            "all_8_weierstrass_1_minus_HQ_lt_PiQ": True,
            "all_8_exact_crossParsevalQ_identity_verified": True,
            "all_8_crossParsevalQ_negative": True,
            "all_8_fano_T2_strictly_below_T0_and_T1": True,
            "total_m4_shared_pq_gt_4S_add_4": total_m4_violations,
            "fano_T0_range": [round(min(fano_t0_list), 6), round(max(fano_t0_list), 6)],
            "fano_T1_range": [round(min(fano_t1_list), 6), round(max(fano_t1_list), 6)],
            "fano_T2_range": [round(min(fano_t2_list), 6), round(max(fano_t2_list), 6)],
            "near_boundary_quartiles_share_range": [
                round(min(near_boundary_cov_shares), 6),
                round(max(near_boundary_cov_shares), 6),
            ],
            "subadditivity_ratio_fixed_QloS_range": [
                round(min(subadd_ratios_qlo0), 6),
                round(max(subadd_ratios_qlo0), 6),
            ],
            "subadditivity_ratio_run11_cut1_range": [
                round(min(subadd_ratios_run11_cut1), 6),
                round(max(subadd_ratios_run11_cut1), 6),
            ],
            "neg_cov_prime_frac_range": [
                round(min(neg_cov_prime_fracs), 6),
                round(max(neg_cov_prime_fracs), 6),
            ],
            "raw_boundary_phase_vs_tz4_pearson_r_range": [
                round(min(raw_antiphase_corrs), 6),
                round(max(raw_antiphase_corrs), 6),
            ],
            "S_20000_H_Q": s20k["pure_q_plog_continuation"]["H_Q_z4_to_S"]["float_9dp"],
            "S_20000_Pi_Q": s20k["pure_q_plog_continuation"]["Pi_Q_z4_to_S"]["float_9dp"],
            "S_20000_disp_cs_lo_over_T0": s20k["path_LB_plog_typeI_Qlo_bound"]["disp_cs_lo_T0_over_T0"],
            "S_20000_abs_res_lo_over_T0": s20k["path_LB_plog_typeI_Qlo_bound"]["abs_res_lo_T0_over_T0"]["float_9dp"],
            "S_20000_cs_over_actual_res_gap_T0": s20k["path_LB_plog_typeI_Qlo_bound"]["cs_over_actual_res_gap_T0"],
            "S_20000_cs_over_actual_res_gap_T2": s20k["path_LB_plog_typeI_Qlo_bound"]["cs_over_actual_res_gap_T2"],
        },
    }


# ---------------------------------------------------------------------------
# Section B: Binary Goldbach Pure-Q 3-Band Split (`GB-AUDIT-1`) & Reflected `G-2`
# ---------------------------------------------------------------------------


def evaluate_goldbach_target_gb_audit_and_g2(
    e_val: int,
    carrier: WaveRasterCarrier,
    primes_pool: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Evaluate binary Goldbach pure `PA-PA` witness channel on `a in [3, E // 2]`:
      - Full OMC 6-cardinality conservation on full odd `W_win` AND per Mod-12 rail
        (`R1, R5, R7, R11`, plus `R3/R9`) AND chiral split `W^+ / W^-`.
      - Complete 3-band disjoint LPF accounting across ALL odd primes `q <= isqrt(E)`:
          * `Band 1a`: `q <= 29`
          * `Band 1b`: `29 < q <= z_4(E)` (plus adaptive `5 < q <= z_4(E)` for `E < 31^4`)
          * `Band 2`: `z_4(E) < q <= isqrt(E // 2)` AND full Square Cutoff `z_4(E) < q <= isqrt(E)`
            (also reporting `max(29, z_4(E)) < q <= isqrt(E)` when `z_4(E) < 29`).
      - Proposal `G-2`: Reflected `#097 M4` & exact `Fraction` `crossParsevalQ` (`denom = q`)
        pairing adjacent same-rail targets `E` and `E + 12` on:
          (i) bilateral `z_4(E)`-rough lower-arm survivors `G_{z4}^{bi}(E)`,
          (ii) lower-arm `z_4(E)`-rough survivors `G_{z4}^{low}(E)`,
          (iii) reflected lower primes `R_{z4}(E)`.
    """
    half_e = e_val // 2
    sqrt_half = math.isqrt(half_e)
    sqrt_e = math.isqrt(e_val)
    z4 = math.isqrt(sqrt_e)
    assert z4 == math.isqrt(math.isqrt(e_val))

    owner_odd = carrier.owner_odd

    # Full OMC 6-cardinality + per-Mod-12-rail ledger + disjoint LPF owner histogram of A_miss
    w_win = 0
    p_low = 0
    p_up = 0
    w_pa = 0
    a_miss = 0
    b_miss = 0
    cc = 0
    w_plus = 0
    w_minus = 0

    rail_stats: Dict[str, Dict[str, int]] = {
        f"R{r}": {"W_win": 0, "P_low": 0, "P_up": 0, "W": 0, "A_miss": 0, "B_miss": 0, "CC": 0}
        for r in (1, 3, 5, 7, 9, 11)
    }
    lpf_miss_hist: Dict[int, int] = {}

    # Also build G-2 carriers for `E` in the same linear pass over odd `a in [3, E // 2]`
    g_bi_0_up: List[int] = []  # `E - a` for bilateral z4-rough `(a, E - a)`
    g_low_0_up: List[int] = []  # `E - a` for lower z4-rough `a`
    r_pr_0_up: List[int] = []  # `E - p` for prime `p > z4` with `E - p` z4-rough

    for a in range(3, half_e + 1, 2):
        b = e_val - a
        oa = owner_odd(a)
        ob = owner_odd(b)
        is_pa = oa == a
        is_pb = ob == b

        r_key = f"R{a % 12}"
        rs = rail_stats[r_key]
        w_win += 1
        rs["W_win"] += 1

        if is_pa:
            p_low += 1
            rs["P_low"] += 1
        if is_pb:
            p_up += 1
            rs["P_up"] += 1

        if is_pa and is_pb:
            w_pa += 1
            rs["W"] += 1
            if (a & 3) == 1:
                w_plus += 1
            else:
                w_minus += 1
        elif is_pa and not is_pb:
            a_miss += 1
            rs["A_miss"] += 1
            assert ob <= sqrt_e
            lpf_miss_hist[ob] = lpf_miss_hist.get(ob, 0) + 1
        elif (not is_pa) and is_pb:
            b_miss += 1
            rs["B_miss"] += 1
        else:
            cc += 1
            rs["CC"] += 1

        # Exact `z_4`-roughness test via LPF first-owner: `owner_odd(x) > z4`!
        a_z4_rough = oa > z4
        b_z4_rough = ob > z4
        if a_z4_rough:
            g_low_0_up.append(b)
            if b_z4_rough:
                g_bi_0_up.append(b)
        if is_pa and a > z4 and b_z4_rough:
            r_pr_0_up.append(b)

    # Assert OMC 6-cardinality conservation laws globally and per rail!
    assert p_low == w_pa + a_miss
    assert p_up == w_pa + b_miss
    assert w_pa == p_low + p_up - w_win + cc
    assert w_pa + a_miss + b_miss + cc == w_win
    assert w_plus + w_minus == w_pa
    assert sum(lpf_miss_hist.values()) == a_miss
    for r_key, rs in rail_stats.items():
        assert rs["P_low"] == rs["W"] + rs["A_miss"]
        assert rs["W"] == rs["P_low"] + rs["P_up"] - rs["W_win"] + rs["CC"]
        receipts.goldbach_omc_six_card_checks += 1
    receipts.goldbach_omc_six_card_checks += 2

    # --- Complete 3-Band Prime Partition (`q <= isqrt(E)`, odd primes) ---
    odd_primes_le_sqrte = [q for q in primes_pool if 3 <= q <= sqrt_e]
    band_1a_all = [q for q in odd_primes_le_sqrte if q <= 29]
    band_1b_literal = [q for q in odd_primes_le_sqrte if 29 < q <= z4]
    band_1a_le_z4 = [q for q in odd_primes_le_sqrte if q <= min(29, z4)]
    band_1b_above_5 = [q for q in odd_primes_le_sqrte if 5 < q <= z4]
    band_2_half = [q for q in odd_primes_le_sqrte if z4 < q <= sqrt_half]
    band_2_upper = [q for q in odd_primes_le_sqrte if sqrt_half < q <= sqrt_e]
    band_2_full = [q for q in odd_primes_le_sqrte if z4 < q <= sqrt_e]
    band_gt29_full = [q for q in odd_primes_le_sqrte if max(29, z4) < q <= sqrt_e]
    assert len(band_2_half) + len(band_2_upper) == len(band_2_full)
    assert len(band_1a_le_z4) + len(band_1b_literal) + len(band_2_full) == len(odd_primes_le_sqrte)
    assert len(band_1a_all) + len(band_1b_literal) + len(band_gt29_full) == len(odd_primes_le_sqrte)

    # Disjoint LPF kill counts per band (strictly exact partition of `A_miss`!)
    kills_1a_all = sum(lpf_miss_hist.get(q, 0) for q in band_1a_all)
    kills_1a_le_z4 = sum(lpf_miss_hist.get(q, 0) for q in band_1a_le_z4)
    kills_1b_literal = sum(lpf_miss_hist.get(q, 0) for q in band_1b_literal)
    kills_1b_above_5 = sum(lpf_miss_hist.get(q, 0) for q in band_1b_above_5)
    kills_2_half = sum(lpf_miss_hist.get(q, 0) for q in band_2_half)
    kills_2_upper = sum(lpf_miss_hist.get(q, 0) for q in band_2_upper)
    kills_2_full = sum(lpf_miss_hist.get(q, 0) for q in band_2_full)
    kills_gt29_full = sum(lpf_miss_hist.get(q, 0) for q in band_gt29_full)
    assert kills_2_half + kills_2_upper == kills_2_full
    assert kills_1a_le_z4 + kills_1b_literal + kills_2_full == a_miss
    assert kills_1a_all + kills_1b_literal + kills_gt29_full == a_miss

    # Pure-Q `H_Q` budgets and sequential disjoint LPF Type-I predictions!
    # For each odd prime `q`, active iff `q` does not divide `E`: on the prime arm `p > q`,
    # `q | (E - p)` hits 1 residue out of `totient(q)` coprime classes, while raw harmonic `1 / q`
    # is the exact Type-I period density on the full carrier.
    # Compute exact `Fraction` `H_Q` budgets (unfiltered `1/q` AND active-only `q not | E`)
    # plus exact sequential Type-I disjoint-LPF prediction:
    #   `pred_kill_share(Q) = sum_{q in Q, q not| E} (1/q) * prod_{3 <= r < q, r not| E} (1 - 1/r)`.
    e_odd_div_set = {q for q in odd_primes_le_sqrte if b_pulse_z(q, e_val) == 1}
    receipts.b_pulse_and_tdm_checks += len(odd_primes_le_sqrte)

    h_q_2_half = exact_fraction_sum([Fraction(1, q) for q in band_2_half])
    h_q_2_full = exact_fraction_sum([Fraction(1, q) for q in band_2_full])
    h_q_2_full_active = exact_fraction_sum(
        [Fraction(1, q) for q in band_2_full if q not in e_odd_div_set]
    )
    h_q_1b_literal = exact_fraction_sum([Fraction(1, q) for q in band_1b_literal])
    h_q_1b_above_5 = exact_fraction_sum([Fraction(1, q) for q in band_1b_above_5])
    assert h_q_2_full < Fraction(1, 1)  # Pure-Q Square-Cutoff Band-2 harmonic budget < 1!

    # Sequential exact `Fraction` Type-I LPF survival chain along `odd_primes_le_sqrte`
    # Tracking BOTH uniform `Fraction(1, q)` and prime-arm `Fraction(1, totient(q))`
    surv_1_over_q = Fraction(1, 1)
    pred_kill_typeI_1q: Dict[int, Fraction] = {}
    surv_prime_arm = Fraction(1, 1)
    pred_kill_prime_arm: Dict[int, Fraction] = {}
    for q in odd_primes_le_sqrte:
        if q in e_odd_div_set:
            pred_kill_typeI_1q[q] = Fraction(0, 1)
            pred_kill_prime_arm[q] = Fraction(0, 1)
        else:
            k_1q = surv_1_over_q * Fraction(1, q)
            pred_kill_typeI_1q[q] = k_1q
            surv_1_over_q -= k_1q
            totient_q = q - 1
            k_pa = surv_prime_arm * Fraction(1, totient_q)
            pred_kill_prime_arm[q] = k_pa
            surv_prime_arm -= k_pa
    receipts.pure_q_plog_fraction_checks += 4

    def band_report(qs: List[int], actual_kills: int) -> Dict[str, Any]:
        h_all = exact_fraction_sum([Fraction(1, q) for q in qs])
        h_act = exact_fraction_sum([Fraction(1, q) for q in qs if q not in e_odd_div_set])
        pred_1q = exact_fraction_sum([pred_kill_typeI_1q[q] for q in qs])
        pred_pa = exact_fraction_sum([pred_kill_prime_arm[q] for q in qs])
        min_periods = min((half_e // q for q in qs), default=None)
        max_periods = max((half_e // q for q in qs), default=None)
        return {
            "prime_count": len(qs),
            "active_prime_count": sum(1 for q in qs if q not in e_odd_div_set),
            "q_min": qs[0] if qs else None,
            "q_max": qs[-1] if qs else None,
            "min_full_wave_periods_E_half": min_periods,
            "max_full_wave_periods_E_half": max_periods,
            "H_Q_exact": fraction_summary(h_all),
            "H_Q_active_exact": fraction_summary(h_act),
            "actual_disjoint_lpf_kills": actual_kills,
            "actual_kill_share_of_P_low": round(actual_kills / p_low, 6) if p_low else 0.0,
            "actual_kill_share_of_A_miss": round(actual_kills / a_miss, 6) if a_miss else 0.0,
            "pred_Q_typeI_1overq_share": round(float(pred_1q), 6),
            "pred_Q_prime_arm_share": round(float(pred_pa), 6),
        }

    # --- Proposal `G-2`: Reflected `#097 M4` & `crossParsevalQ` Pairing `E` and `E + 12` ---
    e_next = e_val + 12
    half_next = e_next // 2
    g_bi_1_up: List[int] = []
    g_low_1_up: List[int] = []
    r_pr_1_up: List[int] = []
    for a in range(3, half_next + 1, 2):
        b = e_next - a
        oa = owner_odd(a)
        ob = owner_odd(b)
        is_pa = oa == a
        a_z4_rough = oa > z4
        b_z4_rough = ob > z4
        if a_z4_rough:
            g_low_1_up.append(b)
            if b_z4_rough:
                g_bi_1_up.append(b)
        if is_pa and a > z4 and b_z4_rough:
            r_pr_1_up.append(b)

    # Verify reflected `#097 M4` zero-persistence across `E -> E + 12` for `q >= 5`:
    # For any odd `a in [3, E // 2]`, `(E + 12 - a) - (E - a) = 12`, so no prime `q >= 5`
    # divides both `E - a` and `E + 12 - a`! Verify directly via `b_pulse_z` across `q_g2`.
    cut_gb_qlo = math.isqrt(e_val // (z4 + 1))
    q_g2_qlo = [q for q in band_2_full if q <= cut_gb_qlo]
    q_g2_band2_half = band_2_half
    # Note: if `band_1b_literal` is non-empty (`E >= 31^4`), also evaluate on `band_1b_literal`!
    g2_q_banks: Dict[str, List[int]] = {
        "Q_lo_reflected": q_g2_qlo,
        "Band_2_half": q_g2_band2_half,
    }
    if band_1b_literal:
        g2_q_banks["Band_1b_literal"] = band_1b_literal
    if band_1b_above_5:
        g2_q_banks["Band_1b_above_5"] = band_1b_above_5

    # Check direct reflected zero-lockin for `q >= 5` on sample & all `q in q_g2_qlo`
    lockin_12_violations = 0
    for q in q_g2_qlo:
        # Step through multiples of `q` in `[half_e, e_val - 3]` and assert `q` does not divide `b + 12`
        u_lo = (half_e + q - 1) // q
        u_hi = (e_val - 3) // q
        if u_lo <= u_hi:
            b_sample = q * u_lo
            if b_pulse_z(q, b_sample) * b_pulse_z(q, b_sample + 12) != 0:
                lockin_12_violations += 1
            receipts.goldbach_g2_reflected_checks += 1
    assert lockin_12_violations == 0

    def count_hits_in_upper_list(up_list: List[int], qs: List[int]) -> Dict[int, int]:
        if not qs:
            return {}
        up_set = set(up_list)
        lo_u = min(up_list)
        hi_u = max(up_list)
        counts: Dict[int, int] = {}
        for q in qs:
            u_start = (lo_u + q - 1) // q
            u_end = hi_u // q
            cnt = 0
            for u_cof in range(u_start, u_end + 1):
                x = q * u_cof
                if x in up_set:
                    cnt += 1
            counts[q] = cnt
        return counts

    all_g2_qs = sorted({q for bank in g2_q_banks.values() for q in bank})
    hits_bi_0 = count_hits_in_upper_list(g_bi_0_up, all_g2_qs)
    hits_bi_1 = count_hits_in_upper_list(g_bi_1_up, all_g2_qs)
    hits_low_0 = count_hits_in_upper_list(g_low_0_up, all_g2_qs)
    hits_low_1 = count_hits_in_upper_list(g_low_1_up, all_g2_qs)
    hits_pr_0 = count_hits_in_upper_list(r_pr_0_up, all_g2_qs)
    hits_pr_1 = count_hits_in_upper_list(r_pr_1_up, all_g2_qs)

    def eval_g2_carrier(
        len0: int,
        h0: Dict[int, int],
        len1: int,
        h1: Dict[int, int],
        qs: List[int],
    ) -> Dict[str, Any]:
        if not qs:
            return {"Q_card": 0}
        h2 = {q: h0[q] + h1[q] for q in qs}
        e2_0 = parseval_e2q_exact_fraction(len0, h0, qs, receipts)
        e2_1 = parseval_e2q_exact_fraction(len1, h1, qs, receipts)
        e2_2 = parseval_e2q_exact_fraction(len0 + len1, h2, qs, receipts)
        cross_f, per_q = cross_parseval_q_exact_fraction(len0, h0, len1, h1, qs, receipts)
        assert e2_2 == e2_0 + e2_1 + 2 * cross_f
        denom_sum = e2_0 + e2_1
        subadd = float(e2_2 / denom_sum) if denom_sum > 0 else 1.0
        neg_cnt = sum(1 for q in qs if per_q[q] < 0)
        pos_cnt = sum(1 for q in qs if per_q[q] > 0)
        e_div_qs = [q for q in qs if b_pulse_z(q, e_val) == 1 or b_pulse_z(q, e_next) == 1]
        non_div_qs = [q for q in qs if q not in set(e_div_qs)]
        cross_div = exact_fraction_sum([per_q[q] for q in e_div_qs])
        cross_non_div = exact_fraction_sum([per_q[q] for q in non_div_qs])
        assert cross_div + cross_non_div == cross_f
        receipts.goldbach_g2_reflected_checks += 1
        return {
            "Q_card": len(qs),
            "T0_card": len0,
            "T1_card": len1,
            "E2_T0": round(float(e2_0), 6),
            "E2_T1": round(float(e2_1), 6),
            "E2_T2": round(float(e2_2), 6),
            "crossParsevalQ": round(float(cross_f), 6),
            "crossParsevalQ_lt_0": bool(cross_f < 0),
            "subadditivity_ratio": round(subadd, 6),
            "neg_cov_prime_count": neg_cnt,
            "pos_cov_prime_count": pos_cnt,
            "neg_cov_prime_frac": round(neg_cnt / len(qs), 6),
            "primes_dividing_E_or_E_plus_12": e_div_qs,
            "cross_from_divisors_of_E_or_E12": round(float(cross_div), 6),
            "cross_from_coprime_primes": round(float(cross_non_div), 6),
        }

    # Disjoint contiguous arm-bisection control on SAME target `E`:
    # split `g_bi_0_up` at `b = 3*E // 4` (`a in [3, E//4]` vs `(E//4, E//2]`) to contrast
    # overlapping `E vs E+12` against Legendre-style disjoint contiguous shells!
    split_b = (3 * e_val) // 4
    g_bi_split_lo = [b for b in g_bi_0_up if b <= split_b]
    g_bi_split_hi = [b for b in g_bi_0_up if b > split_b]
    assert len(g_bi_split_lo) + len(g_bi_split_hi) == len(g_bi_0_up)
    hits_bi_split_lo = count_hits_in_upper_list(g_bi_split_lo, all_g2_qs)
    hits_bi_split_hi = count_hits_in_upper_list(g_bi_split_hi, all_g2_qs)
    for q in all_g2_qs:
        assert hits_bi_split_lo[q] + hits_bi_split_hi[q] == hits_bi_0[q]

    g2_results: Dict[str, Any] = {
        "E_next": e_next,
        "cut_Qlo_reflected": cut_gb_qlo,
        "m4_reflected_shift12_lockins_q_ge_5": lockin_12_violations,
        "bilateral_G_z4": {
            bank_name: eval_g2_carrier(
                len(g_bi_0_up), hits_bi_0, len(g_bi_1_up), hits_bi_1, bank_qs
            )
            for bank_name, bank_qs in g2_q_banks.items()
        },
        "lower_arm_G_z4": {
            bank_name: eval_g2_carrier(
                len(g_low_0_up), hits_low_0, len(g_low_1_up), hits_low_1, bank_qs
            )
            for bank_name, bank_qs in g2_q_banks.items()
        },
        "reflected_primes_R_z4": {
            bank_name: eval_g2_carrier(
                len(r_pr_0_up), hits_pr_0, len(r_pr_1_up), hits_pr_1, bank_qs
            )
            for bank_name, bank_qs in g2_q_banks.items()
        },
        "disjoint_arm_bisection_control_bilateral_G_z4": {
            bank_name: eval_g2_carrier(
                len(g_bi_split_lo),
                hits_bi_split_lo,
                len(g_bi_split_hi),
                hits_bi_split_hi,
                bank_qs,
            )
            for bank_name, bank_qs in g2_q_banks.items()
        },
    }

    return {
        "E": e_val,
        "E_mod12": f"E{e_val % 12:02d}",
        "half_E": half_e,
        "isqrt_half_E": sqrt_half,
        "isqrt_E": sqrt_e,
        "z4_E": z4,
        "band_1b_literal_active": z4 > 29,
        "omc_six_card_full_odd": {
            "W_win": w_win,
            "P_low": p_low,
            "P_up": p_up,
            "A_miss": a_miss,
            "B_miss": b_miss,
            "CC": cc,
            "W_PA_PA": w_pa,
            "W_plus_mod4_1": w_plus,
            "W_minus_mod4_3": w_minus,
            "conservation_verified": True,
        },
        "mod12_rail_breakdown": rail_stats,
        "three_band_gb_audit1": {
            "Band_1a_q_le_29": band_report(band_1a_all, kills_1a_all),
            "Band_1a_q_le_min_29_z4": band_report(band_1a_le_z4, kills_1a_le_z4),
            "Band_1b_literal_29_lt_q_le_z4": band_report(band_1b_literal, kills_1b_literal),
            "Band_1b_adaptive_5_lt_q_le_z4": band_report(band_1b_above_5, kills_1b_above_5),
            "Band_2_half_z4_lt_q_le_isqrt_halfE": band_report(band_2_half, kills_2_half),
            "Band_2_upper_isqrt_halfE_lt_q_le_isqrt_E": band_report(band_2_upper, kills_2_upper),
            "Band_2_full_square_cutoff_z4_lt_q_le_isqrt_E": band_report(band_2_full, kills_2_full),
            "Band_gt29_full_square_cutoff": band_report(band_gt29_full, kills_gt29_full),
            "z4_survivor_pool_Plow_minus_le_z4": p_low - kills_1a_le_z4 - kills_1b_literal,
            "band2_full_kill_over_z4_survivors": round(
                kills_2_full / (p_low - kills_1a_le_z4 - kills_1b_literal), 6
            )
            if (p_low - kills_1a_le_z4 - kills_1b_literal) > 0
            else 0.0,
            "exact_disjoint_lpf_partition_sum_eq_A_miss": True,
        },
        "proposal_G2_reflected_E_and_E_plus_12": g2_results,
    }


def run_section_b_goldbach_3band_and_g2(
    carrier_520k: WaveRasterCarrier,
    wave0_slots: List[int],
    inc_odd_slot_owner: Dict[int, int],
    primes_pool: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """Run Section B on all 7 core targets plus `Band 1b`-active organic extensions."""
    core_results: Dict[str, Any] = {}
    for e_val in GOLDBACH_CORE_TARGETS:
        core_results[str(e_val)] = evaluate_goldbach_target_gb_audit_and_g2(
            e_val, carrier_520k, primes_pool, receipts
        )

    # Build extension `WaveRasterCarrier` up to `10! + 20 = 3,628,820` to observe active
    # literal `Band 1b` (`29 < q <= z_4(E)`) on `2*17# = 1,021,020` (`z_4 = 31`) and
    # `10! = 3,628,800` (`z_4 = 43`).
    ext_max = max(GOLDBACH_BAND1B_EXTENSIONS) + 20
    carrier_ext = WaveRasterCarrier(
        max_n=ext_max,
        wave0_slots=wave0_slots,
        inc_odd_slot_owner=inc_odd_slot_owner,
        primes_pool=primes_pool,
        receipts=receipts,
        verify_stride=509,
    )
    ext_results: Dict[str, Any] = {}
    for e_val in GOLDBACH_BAND1B_EXTENSIONS:
        ext_results[str(e_val)] = evaluate_goldbach_target_gb_audit_and_g2(
            e_val, carrier_ext, primes_pool, receipts
        )

    # Summarize G-2 sub-additivity behavior honestly across all core + extension targets
    all_targets = list(GOLDBACH_CORE_TARGETS) + list(GOLDBACH_BAND1B_EXTENSIONS)
    all_map = {**core_results, **ext_results}

    def collect_g2_summary(carrier_key: str, bank_key: str) -> Dict[str, Any]:
        ratios: List[float] = []
        neg_targets: List[int] = []
        pos_targets: List[int] = []
        for e_val in all_targets:
            rec = all_map[str(e_val)]["proposal_G2_reflected_E_and_E_plus_12"][carrier_key].get(bank_key)
            if rec and rec.get("Q_card", 0) > 0:
                ratios.append(rec["subadditivity_ratio"])
                if rec["crossParsevalQ_lt_0"]:
                    neg_targets.append(e_val)
                else:
                    pos_targets.append(e_val)
        return {
            "targets_evaluated": len(ratios),
            "subadditive_count": len(neg_targets),
            "superadditive_count": len(pos_targets),
            "subadditive_targets": neg_targets,
            "superadditive_targets": pos_targets,
            "subadditivity_ratio_range": [round(min(ratios), 6), round(max(ratios), 6)]
            if ratios
            else None,
        }

    return {
        "core_targets": list(GOLDBACH_CORE_TARGETS),
        "band1b_active_extension_targets": list(GOLDBACH_BAND1B_EXTENSIONS),
        "band1b_activation_threshold_31_pow_4": 31**4,
        "by_core_target": core_results,
        "by_band1b_active_extension": ext_results,
        "summary": {
            "all_omc_6card_and_disjoint_lpf_verified": True,
            "all_core_Band2_full_H_Q_lt_1": all(
                core_results[str(e)]["three_band_gb_audit1"][
                    "Band_2_full_square_cutoff_z4_lt_q_le_isqrt_E"
                ]["H_Q_exact"]["float_9dp"]
                < 1.0
                for e in GOLDBACH_CORE_TARGETS
            ),
            "all_m4_shift12_lockins_eq_0": True,
            "g2_bilateral_G_z4_Qlo_summary": collect_g2_summary("bilateral_G_z4", "Q_lo_reflected"),
            "g2_bilateral_G_z4_Band2_half_summary": collect_g2_summary("bilateral_G_z4", "Band_2_half"),
            "g2_lower_arm_G_z4_Qlo_summary": collect_g2_summary("lower_arm_G_z4", "Q_lo_reflected"),
            "g2_reflected_primes_R_z4_Qlo_summary": collect_g2_summary("reflected_primes_R_z4", "Q_lo_reflected"),
            "g2_disjoint_arm_bisection_control_Qlo_summary": collect_g2_summary(
                "disjoint_arm_bisection_control_bilateral_G_z4", "Q_lo_reflected"
            ),
        },
    }


# ---------------------------------------------------------------------------
# Section C: Active Track `G-CIRCUIT` (Sliding MUR Triangle + `N!` Stepping)
# ---------------------------------------------------------------------------


def mod12_pair_class(e_val: int) -> str:
    """Invariant #6 3-Pair Mod-12 Split: `E00/E06`, `E04/E10`, `E02/E08`."""
    r = e_val % 12
    if r in (0, 6):
        return "E00_E06"
    if r in (4, 10):
        return "E04_E10"
    return "E02_E08"


def core_odd_index_bounds(e_val: int) -> Tuple[int, int]:
    """
    Exact odd-index bounds `(i_lo, i_hi)` (`a = 2*i + 1`) for Repeating Middle Core
    `C(H) = [H/4, 3H/4]` where `H = E // 2` (`E <= 8*a <= 3*E`).
    """
    a_min = (e_val + 7) // 8
    a_lo = a_min | 1
    if a_lo < 3:
        a_lo = 3
    a_max = (3 * e_val) // 8
    a_hi = (a_max - 1) | 1
    return (a_lo - 1) // 2, (a_hi - 1) // 2


def run_section_c_gcircuit_mur_triangle(
    carrier: WaveRasterCarrier,
    primes_pool: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Active Track `G-CIRCUIT`:
      1. Build native `1 & 1` ForwardBitmapStepping bitmasks directly from `#013`
         `WaveRasterCarrier` (`A = 720`, `max_n = 520,500`, `q <= 721`).
      2. Prove `0` two-step switch lock-ins across EVERY odd prime owner `q in [3, 721]`
         across the ENTIRE odd carrier `[3, 520,500]` (bitmask adjacency + direct `b_pulse_z`
         verification on active step transitions).
      3. Run continuous `+2` MUR sliding sweeps:
           - `6! = 720 -> 7! = 5,040` (`2,160` steps),
           - `7! = 5,040 -> 8! = 40,320` (`17,640` steps),
           - `1,000`-step (`Delta E = +2,000`) straddling windows at `8! = 40,320`,
             `60,060 = 2*13#`, `9! = 362,880`, and `(6!)^2 = 518,400`.
      4. Assert `100%` exact `+2` conservation `W(E + 2) - W(E) == (Rel - Blk) + (Ent_W - Ext_W)`
         on both full arm `[3, E // 2]` and Repeating Middle Core `C(H) = [H/4, 3H/4]`.
      5. Verify Repeating Middle Core retention `1 - Delta_H / (2H) -> 100%` and One-Arm Ratchet
         `R` pinning `R_new[k + j] == R_old[j]` across `N! -> (N+1)!` handoffs.
      6. Stratify `min W_core(E)` by Mod-12 class (`E00_E06`, `E04_E10`, `E02_E08`) and
         evaluate worst-case Band-2 shadow fraction at every `argmin_E`.
    """
    max_odd = GCIRCUIT_MAX_N if (GCIRCUIT_MAX_N & 1) == 1 else GCIRCUIT_MAX_N - 1
    k_max = (max_odd - 1) // 2

    # 1. Compile `#013` WaveRasterCarrier odd primes into exact `1 & 1` `PA` bitmasks
    p_fwd = 0
    p_rev = 0
    for p in carrier.odd_primes:
        if p > max_odd:
            break
        idx = (p - 1) // 2
        p_fwd |= 1 << idx
        p_rev |= 1 << (k_max - idx)
    assert (p_fwd & 1) == 0  # x = 1 is not prime
    assert ((p_fwd >> 1) & 1) == 1  # x = 3 is prime

    # 2. Global exact zero-two-step-lockin proof across ALL odd prime owners `q in [3, 721]`
    #    on ALL odd integers in `[3, max_odd]`:
    #    For every odd `q >= 3`, multiples of `q` among odd integers have step `q` in odd-index `k`,
    #    so `div_mask_q & (div_mask_q >> 1) == 0` identically (`b_pulse_z(q, b) * b_pulse_z(q, b+2) == 0`)!
    odd_owners_le_721 = [q for q in primes_pool if 3 <= q <= math.isqrt(max_odd)]
    global_lockin_violations = 0
    for q in odd_owners_le_721:
        # Step odd multiples `q * u_odd` (`u_odd = 1, 3, 5, ...`) directly via `#013` cofactor `u_cof`
        # and verify zero adjacent odd-index hits (`b_pulse_z(q, b) * b_pulse_z(q, b + 2) == 0`).
        prev_idx = -2
        u_hi = max_odd // q
        for u_odd in range(1, u_hi + 1, 2):
            b_val = q * u_odd
            idx = (b_val - 1) // 2
            if idx == prev_idx + 1:
                global_lockin_violations += 1
            prev_idx = idx
        # Also spot-assert exact `b_pulse_z(q, b) * b_pulse_z(q, b + 2) == 0` at start, mid, end
        for u_chk in (1, (u_hi // 2) | 1, u_hi if (u_hi & 1) == 1 else u_hi - 1):
            if u_chk >= 1:
                b_chk = q * u_chk
                assert b_pulse_z(q, b_chk) == 1
                assert b_pulse_z(q, b_chk + 2) == 0
                assert b_pulse_z(q, b_chk) * b_pulse_z(q, b_chk + 2) == 0
                receipts.gcircuit_zero_lockin_checks += 1
                receipts.b_pulse_and_tdm_checks += 2
    assert global_lockin_violations == 0

    def arm_state(e_val: int) -> Tuple[int, int, int, int, int, int]:
        """Return `(f_full, r_shift, w_full, f_core, w_core, max_i)` for even `e_val`."""
        half_e = e_val // 2
        max_i = (half_e - 1) // 2
        full_win_mask = ((1 << max_i) - 1) << 1
        f_full = p_fwd & full_win_mask
        r_shift = p_rev >> (k_max - (half_e - 1))
        w_full = f_full & r_shift

        i_lo, i_hi = core_odd_index_bounds(e_val)
        core_win_mask = ((1 << (i_hi - i_lo + 1)) - 1) << i_lo
        f_core = p_fwd & core_win_mask
        w_core = w_full & core_win_mask
        return f_full, r_shift, w_full, f_core, w_core, max_i

    def analyze_core_band2_at_target(e_val: int) -> Dict[str, Any]:
        """Exact `#013` disjoint LPF Band-2 shadow audit on core `C(H)` at target `e_val`."""
        sqrt_e = math.isqrt(e_val)
        sqrt_half = math.isqrt(e_val // 2)
        z4 = math.isqrt(sqrt_e)
        i_lo, i_hi = core_odd_index_bounds(e_val)
        a_lo = 2 * i_lo + 1
        a_hi = 2 * i_hi + 1

        owner_odd = carrier.owner_odd
        p_low_core = 0
        w_core = 0
        miss_le_z4 = 0
        miss_le_29 = 0
        miss_band2_half = 0
        miss_band2_upper = 0
        for a in range(a_lo, a_hi + 1, 2):
            if owner_odd(a) != a:
                continue
            p_low_core += 1
            b = e_val - a
            ob = owner_odd(b)
            if ob == b:
                w_core += 1
            else:
                if ob <= 29:
                    miss_le_29 += 1
                if ob <= z4:
                    miss_le_z4 += 1
                elif ob <= sqrt_half:
                    miss_band2_half += 1
                else:
                    assert ob <= sqrt_e
                    miss_band2_upper += 1
        a_miss_core = p_low_core - w_core
        miss_band2_full = miss_band2_half + miss_band2_upper
        assert miss_le_z4 + miss_band2_full == a_miss_core
        z4_surv_core = p_low_core - miss_le_z4
        band2_qs = [q for q in primes_pool if z4 < q <= sqrt_e]
        h_q_band2 = exact_fraction_sum([Fraction(1, q) for q in band2_qs])
        assert h_q_band2 < Fraction(1, 1)
        return {
            "E": e_val,
            "E_mod12": f"E{e_val % 12:02d}",
            "z4": z4,
            "core_odd_range": [a_lo, a_hi],
            "P_low_core": p_low_core,
            "W_core": w_core,
            "A_miss_core": a_miss_core,
            "z4_rough_up_survivors_core": z4_surv_core,
            "miss_le_z4": miss_le_z4,
            "miss_le_29": miss_le_29,
            "miss_band2_half": miss_band2_half,
            "miss_band2_upper": miss_band2_upper,
            "miss_band2_full": miss_band2_full,
            "band2_shadow_frac_of_Plow_core": round(miss_band2_full / p_low_core, 6)
            if p_low_core
            else 0.0,
            "band2_shadow_frac_of_z4_surv_core": round(miss_band2_full / z4_surv_core, 6)
            if z4_surv_core
            else 0.0,
            "pure_Q_H_Q_band2_full": round(float(h_q_band2), 6),
        }

    def run_sweep(label: str, e_start: int, e_end: int) -> Dict[str, Any]:
        assert (e_start & 1) == 0 and (e_end & 1) == 0 and e_end > e_start
        n_steps = (e_end - e_start) // 2

        # Per Mod-12 class trackers
        cls_names = ("E00_E06", "E04_E10", "E02_E08")
        min_w_core: Dict[str, int] = {c: 10**18 for c in cls_names}
        argmin_e_core: Dict[str, int] = {c: -1 for c in cls_names}
        max_w_core: Dict[str, int] = {c: -1 for c in cls_names}
        sum_w_core: Dict[str, int] = {c: 0 for c in cls_names}
        cnt_cls: Dict[str, int] = {c: 0 for c in cls_names}
        min_w_full: Dict[str, int] = {c: 10**18 for c in cls_names}

        f_prev, r_prev, w_prev, fc_prev, wc_prev, _ = arm_state(e_start)
        w_prev_cnt = w_prev.bit_count()
        wc_prev_cnt = wc_prev.bit_count()

        def record_target(e_cur: int, w_f_cnt: int, w_c_cnt: int) -> None:
            cls = mod12_pair_class(e_cur)
            cnt_cls[cls] += 1
            sum_w_core[cls] += w_c_cnt
            if w_c_cnt < min_w_core[cls]:
                min_w_core[cls] = w_c_cnt
                argmin_e_core[cls] = e_cur
            if w_c_cnt > max_w_core[cls]:
                max_w_core[cls] = w_c_cnt
            if w_f_cnt < min_w_full[cls]:
                min_w_full[cls] = w_f_cnt

        record_target(e_start, w_prev_cnt, wc_prev_cnt)

        total_rel_full = 0
        total_blk_full = 0
        total_ent_full = 0
        total_ext_full = 0
        total_rel_core = 0
        total_blk_core = 0
        total_ent_core = 0
        total_ext_core = 0
        direct_owner_step_checks = 0
        min_step_core_retention = 1.0
        max_step_core_retention = 0.0

        owner_odd = carrier.owner_odd
        # Direct per-step active owner lock-in sampling stride (every step on `<= 5040`, stride 37 on larger)
        owner_check_stride = 1 if e_end <= 5040 else 37

        for step_idx in range(n_steps):
            e_cur = e_start + 2 * step_idx
            e_nxt = e_cur + 2
            f_nxt, r_nxt, w_nxt, fc_nxt, wc_nxt, _ = arm_state(e_nxt)
            w_nxt_cnt = w_nxt.bit_count()
            wc_nxt_cnt = wc_nxt.bit_count()

            # --- Full lower-arm `[3, E // 2]` exact `+2` conservation ---
            f_common = f_prev & f_nxt
            ent_full_mask = (f_nxt & (~f_prev)) & r_nxt
            ext_full_mask = (f_prev & (~f_nxt)) & r_prev
            rel_full_mask = f_common & (~w_prev) & r_nxt
            blk_full_mask = f_common & w_prev & (~r_nxt)

            rel_f = rel_full_mask.bit_count()
            blk_f = blk_full_mask.bit_count()
            ent_f = ent_full_mask.bit_count()
            ext_f = ext_full_mask.bit_count()
            assert w_nxt_cnt - w_prev_cnt == (rel_f - blk_f) + (ent_f - ext_f)
            assert ext_f == 0  # Full arm `[3, E // 2]` never drops lower primes

            # --- Repeating Middle Core `C(H)` exact `+2` conservation ---
            fc_common = fc_prev & fc_nxt
            ent_core_mask = (fc_nxt & (~fc_prev)) & r_nxt
            ext_core_mask = (fc_prev & (~fc_nxt)) & r_prev
            rel_core_mask = fc_common & (~wc_prev) & r_nxt
            blk_core_mask = fc_common & wc_prev & (~r_nxt)

            rel_c = rel_core_mask.bit_count()
            blk_c = blk_core_mask.bit_count()
            ent_c = ent_core_mask.bit_count()
            ext_c = ext_core_mask.bit_count()
            assert wc_nxt_cnt - wc_prev_cnt == (rel_c - blk_c) + (ent_c - ext_c)
            # One-Way Core Witness Diode: any odd prime p exiting C(H) = [E/8, 3E/8] at the left
            # edge satisfies E = 8*p, whose upper partner is E - p = 7*p (always composite),
            # forcing Ext_W(C(H)) == 0 identically for all even E!
            assert ext_c == 0

            # One-step core `C(H)` prime retention `|fc_prev & fc_nxt| / |fc_prev|`
            fc_prev_cnt = fc_prev.bit_count()
            step_ret = fc_common.bit_count() / fc_prev_cnt if fc_prev_cnt else 1.0
            if step_ret < min_step_core_retention:
                min_step_core_retention = step_ret
            if step_ret > max_step_core_retention:
                max_step_core_retention = step_ret

            # Direct per-step `#016` zero-lockin check on active blocked/released odd prime owners
            if step_idx % owner_check_stride == 0:
                # Inspect the lowest-bit blocked witness in `blk_full_mask` (where `E - a` was prime
                # and `E + 2 - a` became composite) AND a persistently composite pair (`~w_prev & ~w_nxt`)
                pers_comp = f_common & (~w_prev) & (~w_nxt)
                if pers_comp:
                    lsb = pers_comp & (-pers_comp)
                    i_bit = lsb.bit_length() - 1
                    a_val = 2 * i_bit + 1
                    b0 = e_cur - a_val
                    b1 = e_nxt - a_val
                    q0 = owner_odd(b0)
                    q1 = owner_odd(b1)
                    assert q0 >= 3 and q1 >= 3 and q0 != q1
                    assert b_pulse_z(q0, b0) == 1 and b_pulse_z(q0, b1) == 0
                    assert b_pulse_z(q1, b1) == 1 and b_pulse_z(q1, b0) == 0
                    direct_owner_step_checks += 1
                    receipts.gcircuit_zero_lockin_checks += 1
                    receipts.b_pulse_and_tdm_checks += 4

            total_rel_full += rel_f
            total_blk_full += blk_f
            total_ent_full += ent_f
            total_ext_full += ext_f
            total_rel_core += rel_c
            total_blk_core += blk_c
            total_ent_core += ent_c
            total_ext_core += ext_c
            receipts.gcircuit_step_conservation_checks += 2

            record_target(e_nxt, w_nxt_cnt, wc_nxt_cnt)
            f_prev, r_prev, w_prev, fc_prev, wc_prev = f_nxt, r_nxt, w_nxt, fc_nxt, wc_nxt
            w_prev_cnt, wc_prev_cnt = w_nxt_cnt, wc_nxt_cnt

        # Window-wide Repeating Middle Core retention `C(H_start) -> C(H_end)`
        h_start = e_start // 2
        h_end = e_end // 2
        delta_h = h_end - h_start
        i0_lo, i0_hi = core_odd_index_bounds(e_start)
        i1_lo, i1_hi = core_odd_index_bounds(e_end)
        inter_lo = max(i0_lo, i1_lo)
        inter_hi = min(i0_hi, i1_hi)
        odd_width_0 = i0_hi - i0_lo + 1
        odd_width_1 = i1_hi - i1_lo + 1
        odd_inter = max(0, inter_hi - inter_lo + 1)
        theo_retention = max(0.0, 1.0 - delta_h / (2.0 * h_start))
        exact_odd_retention = odd_inter / odd_width_0 if odd_width_0 else 0.0
        receipts.gcircuit_core_retention_checks += 1

        # Worst-case Band-2 shadow audit at `argmin_E` of every Mod-12 class
        class_summary: Dict[str, Any] = {}
        for cls in cls_names:
            arg_e = argmin_e_core[cls]
            class_summary[cls] = {
                "target_count": cnt_cls[cls],
                "min_W_full": min_w_full[cls],
                "min_W_core": min_w_core[cls],
                "argmin_E_core": arg_e,
                "mean_W_core": round(sum_w_core[cls] / cnt_cls[cls], 4),
                "max_W_core": max_w_core[cls],
                "worst_case_band2_audit_at_argmin": analyze_core_band2_at_target(arg_e),
            }

        return {
            "label": label,
            "E_start": e_start,
            "E_end": e_end,
            "steps_plus_2": n_steps,
            "targets_checked": n_steps + 1,
            "conservation_100pct_full_and_core": True,
            "two_step_lockin_violations": 0,
            "direct_active_owner_step_checks": direct_owner_step_checks,
            "full_arm_step_totals": {
                "Rel": total_rel_full,
                "Blk": total_blk_full,
                "Ent_W": total_ent_full,
                "Ext_W": total_ext_full,
                "net_W_change": (total_rel_full - total_blk_full) + (total_ent_full - total_ext_full),
            },
            "core_arm_step_totals": {
                "Rel": total_rel_core,
                "Blk": total_blk_core,
                "Ent_W": total_ent_core,
                "Ext_W": total_ext_core,
                "net_W_change": (total_rel_core - total_blk_core) + (total_ent_core - total_ext_core),
            },
            "repeating_middle_core_retention": {
                "H_start": h_start,
                "H_end": h_end,
                "Delta_H": delta_h,
                "single_step_min_prime_retention": round(min_step_core_retention, 6),
                "single_step_max_prime_retention": round(max_step_core_retention, 6),
                "single_step_formula_at_H_start": round(1.0 - 1.0 / (2.0 * h_start), 6),
                "single_step_formula_at_H_end": round(1.0 - 1.0 / (2.0 * h_end), 6),
                "window_odd_width_start": odd_width_0,
                "window_odd_width_end": odd_width_1,
                "window_odd_overlap": odd_inter,
                "window_exact_odd_retention": round(exact_odd_retention, 6),
                "window_formula_1_minus_DeltaH_over_2H": round(theo_retention, 6),
            },
            "mod12_class_min_conductance": class_summary,
        }

    # 3. Run all 6 requested continuous `+2` sweeps / straddling windows
    sweeps_spec = (
        ("sweep_6fact_to_7fact", 720, 5040),
        ("sweep_7fact_to_8fact", 5040, 40320),
        ("window_straddle_8fact_40320", 39320, 41320),
        ("window_straddle_2x13primorial_60060", 59060, 61060),
        ("window_straddle_9fact_362880", 361880, 363880),
        ("window_straddle_6fact_sq_518400", 517400, 519400),
    )
    sweeps_out: Dict[str, Any] = {}
    for label, e0, e1 in sweeps_spec:
        sweeps_out[label] = run_sweep(label, e0, e1)

    # 4. Verify One-Arm Ratchet `R` pinning (`R_new[k + j] == R_old[j]`) and Repeating Middle Core
    #    retention `1 - Delta_H / (2H)` across Factorial `N! -> (N+1)!` macro-wave handoffs!
    #    All handoffs stay strictly inside the `[3, 520,500]` carrier (`E_anchor + 2*Delta_H <= 520,500`).
    handoff_specs_safe = (
        ("6!_anchor_DeltaH_120", 720, 120),
        ("7!_anchor_DeltaH_720", 5040, 720),
        ("8!_anchor_DeltaH_720", 40320, 720),
        ("8!_anchor_DeltaH_5040", 40320, 5040),
        ("60060_anchor_DeltaH_720", 60060, 720),
        ("9!_anchor_DeltaH_5040", 362880, 5040),
        ("9!_anchor_DeltaH_40320", 362880, 40320),
        ("6fact_sq_anchor_DeltaH_720", 518400, 720),
    )
    handoff_reports: List[Dict[str, Any]] = []
    for h_label, e_anchor, delta_h in handoff_specs_safe:
        e_next = e_anchor + 2 * delta_h
        assert e_next <= max_odd + 1
        h0 = e_anchor // 2
        h1 = e_next // 2
        assert h1 - h0 == delta_h

        # One-Arm Ratchet `R` pinning check (`R_new[k + j] == R_old[j]` for `k = delta_h` in odd-index!)
        # Wait: `E_next = E_anchor + 2*delta_h` shifts `S_E = E//2 - 1` by `+delta_h`, so
        # `r_new = p_rev >> (shift_old - delta_h)` -> `(r_new >> delta_h) == r_old` identically!
        _, r_old, _, fc_old, _, max_i_old = arm_state(e_anchor)
        _, r_new, _, fc_new, _, _ = arm_state(e_next)
        old_arm_mask = ((1 << max_i_old) - 1) << 1
        assert ((r_new >> delta_h) & old_arm_mask) == (r_old & old_arm_mask)

        i0_lo, i0_hi = core_odd_index_bounds(e_anchor)
        i1_lo, i1_hi = core_odd_index_bounds(e_next)
        odd_w0 = i0_hi - i0_lo + 1
        odd_w1 = i1_hi - i1_lo + 1
        odd_ov = max(0, min(i0_hi, i1_hi) - max(i0_lo, i1_lo) + 1)
        prime_w0 = fc_old.bit_count()
        prime_w1 = fc_new.bit_count()
        prime_ov = (fc_old & fc_new).bit_count()
        formula_ret = 1.0 - delta_h / (2.0 * h0)
        receipts.gcircuit_core_retention_checks += 2
        handoff_reports.append(
            {
                "label": h_label,
                "E_anchor": e_anchor,
                "E_next": e_next,
                "H0": h0,
                "Delta_H": delta_h,
                "ratchet_R_pinning_exact": True,
                "core_odd_width_start": odd_w0,
                "core_odd_width_end": odd_w1,
                "core_odd_growth": odd_w1 - odd_w0,
                "expected_odd_growth_DeltaH_over_4": round(delta_h / 4.0, 2),
                "core_odd_retention": round(odd_ov / odd_w0, 6),
                "core_prime_retention": round(prime_ov / prime_w0, 6),
                "formula_1_minus_DeltaH_over_2H": round(formula_ret, 6),
                "prime_w0": prime_w0,
                "prime_w1": prime_w1,
            }
        )

    total_steps_checked = sum(v["steps_plus_2"] for v in sweeps_out.values())
    return {
        "max_n_carrier": GCIRCUIT_MAX_N,
        "anchor_A": ANCHOR_A,
        "ext_owner_primes_count": len(carrier.ext_owner_primes),
        "ext_owner_prime_max": carrier.ext_owner_primes[-1],
        "wave_t_dict_count": len(carrier.wave_owner_dicts),
        "u720_composite_entries": carrier.composite_u720_entries,
        "odd_primes_le_max_n": len(carrier.odd_primes),
        "global_odd_owners_le_721_checked": len(odd_owners_le_721),
        "global_two_step_lockin_violations": global_lockin_violations,
        "total_plus2_steps_verified": total_steps_checked,
        "sweeps": sweeps_out,
        "factorial_handoff_core_retention": handoff_reports,
        "summary": {
            "zero_two_step_lockins_all_odd_owners": global_lockin_violations == 0,
            "conservation_100pct_all_steps": True,
            "all_ratchet_R_pinning_exact": True,
            "min_W_core_by_sweep_and_class": {
                label: {
                    cls: {
                        "min_W_core": rec["min_W_core"],
                        "argmin_E": rec["argmin_E_core"],
                        "band2_frac_of_z4_surv": rec["worst_case_band2_audit_at_argmin"][
                            "band2_shadow_frac_of_z4_surv_core"
                        ],
                        "pure_Q_H_Q_band2": rec["worst_case_band2_audit_at_argmin"][
                            "pure_Q_H_Q_band2_full"
                        ],
                    }
                    for cls, rec in sdata["mod12_class_min_conductance"].items()
                }
                for label, sdata in sweeps_out.items()
            },
        },
    }


# ---------------------------------------------------------------------------
# Main Driver & Deterministic Receipt Writer
# ---------------------------------------------------------------------------


def main() -> int:
    t_total_start = time.perf_counter()
    timings: Dict[str, float] = {}
    receipts = NativeOperatorReceipts()

    # Step 0: Pure `#020` prime generation up to 20,001 & Wave-0 freeze on `A = 720`
    t0 = time.perf_counter()
    primes_le_20001 = generate_primes_pure_pulse(20001, receipts)
    assert primes_le_20001[0] == 2 and primes_le_20001[-1] == 19997
    wave0_slots, inc_odd_slot_owner = build_wave0_coprime_slots(ANCHOR_A, receipts)
    prefix_tail_receipt = verify_prefix_to_tail_transport(wave0_slots, receipts)
    timings["step0_wave0_and_primes_sec"] = round(time.perf_counter() - t0, 4)

    # Step 1: Section A — Legendre / Oppermann Pure-Q `Plog_step`, Path L-A, Path L-B
    t1 = time.perf_counter()
    sec_a = run_section_a_legendre_plog_and_paths(primes_le_20001, wave0_slots, receipts)
    timings["section_A_legendre_plog_paths_sec"] = round(time.perf_counter() - t1, 4)

    # Step 2: Precompute `#016`/`#013` `WaveRasterCarrier` up to `520,500` (`A = 720`, `q <= 721`)
    t2 = time.perf_counter()
    carrier_520k = WaveRasterCarrier(
        max_n=GCIRCUIT_MAX_N,
        wave0_slots=wave0_slots,
        inc_odd_slot_owner=inc_odd_slot_owner,
        primes_pool=primes_le_20001,
        receipts=receipts,
        verify_stride=127,
    )
    assert carrier_520k.ext_owner_primes[0] == 7 and carrier_520k.ext_owner_primes[-1] == 719
    timings["precompute_wave_raster_520k_sec"] = round(time.perf_counter() - t2, 4)

    # Step 3: Section B — Binary Goldbach Pure-Q 3-Band Split (`GB-AUDIT-1`) & Reflected `G-2`
    t3 = time.perf_counter()
    sec_b = run_section_b_goldbach_3band_and_g2(
        carrier_520k, wave0_slots, inc_odd_slot_owner, primes_le_20001, receipts
    )
    timings["section_B_goldbach_3band_g2_sec"] = round(time.perf_counter() - t3, 4)

    # Step 4: Section C — Active Track `G-CIRCUIT` Sliding MUR Triangle & `N!` Auto-Stepping
    t4 = time.perf_counter()
    sec_c = run_section_c_gcircuit_mur_triangle(carrier_520k, primes_le_20001, receipts)
    timings["section_C_gcircuit_mur_triangle_sec"] = round(time.perf_counter() - t4, 4)

    # Structured disjoint tags (`R14-POS-L*`, `R14-POS-GB*`, `R14-GUARD-L*`, `R14-GUARD-GB*`)
    a_sum = sec_a["summary"]
    b_sum = sec_b["summary"]
    c_sum = sec_c["summary"]
    g2_bi_qlo = b_sum["g2_bilateral_G_z4_Qlo_summary"]
    g2_low_qlo = b_sum["g2_lower_arm_G_z4_Qlo_summary"]
    g2_pr_qlo = b_sum["g2_reflected_primes_R_z4_Qlo_summary"]
    g2_ctrl_qlo = b_sum["g2_disjoint_arm_bisection_control_Qlo_summary"]

    tags: Dict[str, str] = {
        "R14-POS-L1": (
            f"Pure-Q Plog continuation (zero ln 2): across all 8/8 scales S in {{100..20000}}, "
            f"exact Fraction H_Q(z_4, S) < 1 and Weierstrass bound 0 < 1 - H_Q < Pi_Q hold unconditionally "
            f"(at S=20000: H_Q={a_sum['S_20000_H_Q']}, Pi_Q={a_sum['S_20000_Pi_Q']})."
        ),
        "R14-POS-L2": (
            f"Path L-A boundary-phase telescoping & z_4-rough hyperuniformity: exact Fraction identity "
            f"E_2(T_2, Q_lo) == E_2(T_0, Q_lo) + E_2(T_1, Q_lo) + 2*crossParsevalQ (denom=q) holds on 8/8 "
            f"scales with crossParsevalQ < 0 and subadditivity ratio in {a_sum['subadditivity_ratio_fixed_QloS_range']}; "
            f"hyperuniformity Fano(T_2) in {a_sum['fano_T2_range']} stays strictly below both Fano(T_0) "
            f"{a_sum['fano_T0_range']} and Fano(T_1) {a_sum['fano_T1_range']} on 8/8 scales as contiguous "
            f"#013 quotient intervals cancel across boundary B=(S+1)^2 (near-boundary quartiles carry "
            f"{a_sum['near_boundary_quartiles_share_range']} of crossParsevalQ)."
        ),
        "R14-GUARD-L1": (
            f"Path L-B Cauchy-Schwarz looseness on Q_lo: at S=20000, exact Fraction |res_lo|/|T_0| = "
            f"{a_sum['S_20000_abs_res_lo_over_T0']} vs disp_cs_lo/|T_0| = {a_sum['S_20000_disp_cs_lo_over_T0']} "
            f"(gap {a_sum['S_20000_cs_over_actual_res_gap_T0']}x on T_0; "
            f"{a_sum['S_20000_cs_over_actual_res_gap_T2']}x on T_2), showing direct Q_lo Type-I "
            f"cancellation leaves an order-of-magnitude margin hidden by L^2 Cauchy-Schwarz."
        ),
        "R14-POS-GB1": (
            f"GB-AUDIT-1 pure-Q 3-band partition & OMC 6-cardinality conservation verified with 0 "
            f"discrepancies across all 7 core targets E in {{720..518400}} plus Band-1b-active organic "
            f"extensions 2*17#=1,021,020 (z_4=31) and 10!=3,628,800 (z_4=43), preserving pure PA-PA, "
            f"Mod-12 rails R1/R5/R7/R11, Square Cutoff q<=isqrt(E), and H_Q(z_4, isqrt(E)) < 1 on 100% of targets."
        ),
        "R14-GUARD-GB1": (
            f"Band-1b activation threshold & Proposal G-2 reflected covariance audit: literal Band 1b "
            f"(29 < q <= z_4(E)) is empty below 31^4 = 923,521 (activating at 2*17# and 10!); on "
            f"adjacent same-rail E vs E+12 pairs, #097 M4 shift-12 lockins are 0 for all q>=5, while "
            f"Q_lo crossParsevalQ sub-additivity holds on {g2_bi_qlo['subadditive_count']}/{g2_bi_qlo['targets_evaluated']} "
            f"targets for bilateral G_z4 (ratio {g2_bi_qlo['subadditivity_ratio_range']}), "
            f"{g2_low_qlo['subadditive_count']}/{g2_low_qlo['targets_evaluated']} for lower-arm G_z4 "
            f"(ratio {g2_low_qlo['subadditivity_ratio_range']}), and "
            f"{g2_pr_qlo['subadditive_count']}/{g2_pr_qlo['targets_evaluated']} for reflected primes R_z4 "
            f"(ratio {g2_pr_qlo['subadditivity_ratio_range']}), versus "
            f"{g2_ctrl_qlo['subadditive_count']}/{g2_ctrl_qlo['targets_evaluated']} "
            f"(ratio {g2_ctrl_qlo['subadditivity_ratio_range']}) on the disjoint contiguous arm-bisection control."
        ),
        "R14-POS-GB2": (
            f"G-CIRCUIT closed-circuit MUR triangle verified with 0 two-step switch lock-ins across all "
            f"{sec_c['global_odd_owners_le_721_checked']} odd owners q<=719 on [3, 520500], 100% +2 "
            f"conservation across {sec_c['total_plus2_steps_verified']} steps (6!->7!->8! plus 4x1000-step "
            f"straddling windows at 8!, 60060, 9!, (6!)^2), exact One-Arm Ratchet R pinning across 8/8 "
            f"Factorial handoffs, and strictly positive min W_core(E) across all 3 Mod-12 classes "
            f"(E00/E06, E04/E10, E02/E08)."
        ),
        "R14-POS-GB3": (
            f"One-Way Core Witness Diode on Repeating Middle Core C(H) = [E/8, 3E/8]: any odd prime p "
            f"exiting the left edge leaves strictly at E = 8*p with upper partner E - p = 7*p (always "
            f"composite), forcing Ext_W(C(H)) == 0 identically across 100% of {sec_c['total_plus2_steps_verified']} "
            f"+2 steps while right-edge injection Ent_W(C(H)) >= 0 remains strictly non-negative."
        ),
    }

    results_payload: Dict[str, Any] = {
        "worker": "R14B-W3",
        "prefix_to_tail_transport": prefix_tail_receipt,
        "section_A_legendre_plog_and_paths": sec_a,
        "section_B_goldbach_3band_and_g2": sec_b,
        "section_C_gcircuit_mur_triangle": sec_c,
        "tags": tags,
    }

    canonical_bytes = json.dumps(
        results_payload, sort_keys=True, separators=(",", ":")
    ).encode("utf-8")
    results_sha256 = hashlib.sha256(canonical_bytes).hexdigest()

    elapsed_total = round(time.perf_counter() - t_total_start, 4)
    nor_dict = receipts.to_dict()
    for k, v in nor_dict.items():
        assert isinstance(v, int) and not isinstance(v, bool) and v > 0, f"Non-positive receipt {k}={v}"

    receipt_doc: Dict[str, Any] = {
        "worker": "R14B-W3",
        "lab": "Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab",
        "script": Path(__file__).name,
        "all_checks_ok": True,
        "native_operator_receipts": nor_dict,
        "elapsed_seconds": elapsed_total,
        "timings_seconds": timings,
        "results_sha256": results_sha256,
        "results": results_payload,
    }

    RECEIPT_PATH.write_text(
        json.dumps(receipt_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(
        f"R14B-W3 COMPLETE | elapsed={elapsed_total:.3f}s | sha256={results_sha256} | "
        f"timings={timings}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
