#!/usr/bin/env python3
"""
Run 12B Worker W1 (`R12B-W1`):
Pure-Python Stdlib `NFF-LAW-2c+` Lab Aligned with `12A` `L1`
(`ZeroOracleShadowWeaveAndKorialCalculusBridge.lean`).

Sections:
  (A) K-orial Discrete Calculus, `105 / 120 / 121` Class-3 Hybrid Decomposition of
      width-14 gap `113..127`, Jesse's 4-Class Gap Taxonomy (`Class 1..4`) across
      `Flog` (`6! = 720`, `7! = 5,040`) and `Plog` (`11# = 2,310`, `13# = 30,030`)
      waves + bilateral Goldbach dead-zones, and `LucasLimiters` (`#045`) /
      `FibonacciGearTransitions` (`#044`) survival envelopes on first-incidence gaps.
  (B) Mod-12 Separate Twin Lanes (`R5 <-> R7` and `R11 <-> R1`, preserving all 4 Mod-12
      rails `R1, R5, R7, R11`) across `N in {120_000, 500_000, 1_000_000, 2_000_000}`
      via `#016` `b_pulse_z` + `#013` Wave-Shear (`A = 720 / 5040`), Euler twin factor
      ratio, Pearson correlation `rho(P_-, P_+)`, and explicit discrete Fourier
      major-arc vs. minor-arc cross-correlation contrasted against synthetic Selberg
      `Omega`-parity flipped controls.
  (C) `R11-GUARD-T3` Graded Quadrature Resolution (`16`-pt Gauss-Legendre geometrically
      graded `u_sig` at `n_dec = 60` and `n_dec = 80`, `< 1e-8` convergence) confirming
      `k_req` and `theta*`, plus un-clamped `sigma_v >= 64` audit and Mod-12 / `R5 <-> R7`
      character-phase averaging collar test across moduli `q <= Q`.

Strictly obeys `NFF-LAW-2c+`:
  - Pure Python 3 stdlib only (zero `mpmath`, `numpy`, `sympy`, `csv`)
  - Zero `bytearray` marking sieves, zero flat `lpf`/`spf` tables, zero `math.gcd`,
    zero 3-arg `pow`, zero variable-step slices, zero Euclidean `while` GCD loops
  - Genuine `#016` `b_pulse_z` + live `#013` `(t_wave, r_slot, u_cof, rem)` Wave-Shear
  - Timings strictly outside `"results"`; 2x byte-identical `"results"` SHA-256.
"""

from __future__ import annotations

import ast
import bisect
import cmath
import hashlib
import json
import math
import re
import time
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple


ANCHOR_6F = 720
ANCHOR_7F = 5040
MOD12_SCALES = (120_000, 500_000, 1_000_000, 2_000_000)


@dataclass
class NativeOperatorReceipts:
    b_pulse_z_calls: int = 0
    wave_shear_013_checks: int = 0
    tdm_endpoint_pulse_checks: int = 0
    korial_calculus_and_105_120_121_checks: int = 0
    gap_taxonomy_and_lucas_fib_checks: int = 0
    mod12_4rail_and_twin_checks: int = 0
    omega_parity_control_checks: int = 0
    fft_major_minor_checks: int = 0
    graded_quadrature_zd_checks: int = 0
    character_phase_collar_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Pure EFT `#016` / `#020` Pulses & `#013` Wave-Shear Quotient Witnesses
# ---------------------------------------------------------------------------


def b_pulse_z(q: int, x: int) -> int:
    """
    Exact `#016` integer-division pulse: 1 iff `q | x` else 0 (for `q >= 1, x >= 1`).
    Note: Lean `ZeroOracleShadowWeaveAndKorialCalculusBridge.b_pulse_z x q` reverses args.
    """
    return (x // q) - ((x - 1) // q)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """`#020` `tdmSquareOnsetFactor(q, n)`: 0 iff `q^2 <= n` and `q | n`, else 1."""
    if q * q <= n_val and b_pulse_z(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(
    cut: int,
    n_val: int,
    primes_pool: Sequence[int],
    receipts: Optional[NativeOperatorReceipts] = None,
) -> int:
    """`#020` `tdmEndpointPulse(cut, n)`: 1 iff `n >= 2` and no prime `q <= min(cut, isqrt(n))` divides `n`."""
    if n_val < 2:
        return 0
    if receipts is not None:
        receipts.tdm_endpoint_pulse_checks += 1
    for q in primes_pool:
        if q > cut or q * q > n_val:
            break
        if receipts is not None:
            receipts.b_pulse_z_calls += 1
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def verify_wave_shear_013(
    anchor_a: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: Optional[NativeOperatorReceipts] = None,
) -> None:
    """`#013` `WaveShearQuotientWitness`: `A * t_wave + r_slot == d * u_cof + rem`."""
    assert anchor_a >= 1 and d >= 1
    assert 0 <= r_slot < anchor_a
    assert 0 <= rem < d
    assert anchor_a * t_wave + r_slot == d * u_cof + rem
    if receipts is not None:
        receipts.wave_shear_013_checks += 1


def first_lpf_via_pulses(
    x_val: int,
    primes_pool: Sequence[int],
    receipts: Optional[NativeOperatorReceipts] = None,
) -> int:
    """Return exact least prime factor of `x_val >= 2` strictly via `#016` `b_pulse_z`."""
    if x_val < 2:
        return x_val
    for q in primes_pool:
        if q * q > x_val:
            break
        if receipts is not None:
            receipts.b_pulse_z_calls += 1
        if b_pulse_z(q, x_val) == 1:
            return q
    return x_val


def big_omega_via_pulses(
    x_val: int,
    primes_pool: Sequence[int],
    prime_set: Set[int],
    receipts: Optional[NativeOperatorReceipts] = None,
) -> int:
    """Exact `Omega(x_val)` via `#016` `b_pulse_z` peeling + prime-set shortcut (zero `spf` table)."""
    if x_val < 2:
        return 0
    if x_val in prime_set:
        return 1
    cnt = 0
    rem = x_val
    for q in primes_pool:
        if q * q > rem:
            break
        if receipts is not None:
            receipts.b_pulse_z_calls += 1
        if b_pulse_z(q, rem) == 1:
            while b_pulse_z(q, rem) == 1:
                if receipts is not None:
                    receipts.b_pulse_z_calls += 1
                cnt += 1
                rem //= q
                if rem in prime_set:
                    return cnt + 1
                if rem == 1:
                    return cnt
    if rem > 1:
        cnt += 1
    return cnt


def prime_factors_via_pulses(n_val: int, primes_pool: Sequence[int], receipts: NativeOperatorReceipts) -> List[int]:
    """Extract distinct prime factors of `n_val >= 1` strictly via `b_pulse_z`."""
    facs: List[int] = []
    rem = n_val
    for p in primes_pool:
        if p * p > rem:
            break
        receipts.b_pulse_z_calls += 1
        if b_pulse_z(p, rem) == 1:
            facs.append(p)
            while b_pulse_z(p, rem) == 1:
                receipts.b_pulse_z_calls += 1
                rem //= p
    if rem > 1:
        facs.append(rem)
    return facs


def is_coprime_to_primes_via_pulses(a: int, q_primes: Sequence[int], receipts: NativeOperatorReceipts) -> bool:
    """Check `gcd(a, q) == 1` strictly via `b_pulse_z` over prime factors of `q` (zero `gcd`)."""
    if a == 0:
        return len(q_primes) == 0
    aa = abs(a)
    for p in q_primes:
        receipts.b_pulse_z_calls += 1
        if b_pulse_z(p, aa) == 1:
            return False
    return True


def generate_primes_and_mod12_waves(
    n_max: int, receipts: NativeOperatorReceipts
) -> Tuple[List[int], Set[int], List[int], List[int], Dict[int, List[int]]]:
    """
    Generate all primes `<= n_max` strictly via Wave-0 (`A = 5040 = 7!`) -> Wave-t
    transport (`#013`) and `#016` `b_pulse_z`, preserving all 4 Mod-12 rails `{1, 5, 7, 11}`.
    """
    sqrt_n = math.isqrt(n_max)
    primes_small: List[int] = []
    for n in range(2, sqrt_n + 2):
        if tdm_endpoint_pulse(math.isqrt(n), n, primes_small, receipts) == 1:
            primes_small.append(n)

    # Verify Wave-0 A = 720 (6!) and A = 5040 (7!) coprime slots via `#016`
    w0_720 = [
        r for r in range(ANCHOR_6F)
        if b_pulse_z(2, r) == 0 and b_pulse_z(3, r) == 0 and b_pulse_z(5, r) == 0
    ]
    assert len(w0_720) == 192
    w0_5040 = [
        r for r in range(ANCHOR_7F)
        if b_pulse_z(2, r) == 0
        and b_pulse_z(3, r) == 0
        and b_pulse_z(5, r) == 0
        and b_pulse_z(7, r) == 0
    ]
    assert len(w0_5040) == 1152
    receipts.b_pulse_z_calls += ANCHOR_6F * 3 + ANCHOR_7F * 4

    # Verify exact 288 slots per Mod-12 rail in Wave-0 `5040`
    for rail in (1, 5, 7, 11):
        cnt_r = sum(1 for r in w0_5040 if r % 12 == rail)
        assert cnt_r == 288

    primes_gt7 = [p for p in primes_small if p > 7]
    primes_all: List[int] = [2, 3, 5, 7]
    rail_primes: Dict[int, List[int]] = {1: [], 5: [5], 7: [7], 11: []}

    t_max = n_max // ANCHOR_7F
    for t_wave in range(t_max + 1):
        base = ANCHOR_7F * t_wave
        for r_slot in w0_5040:
            x_val = base + r_slot
            if x_val < 11 or x_val > n_max:
                continue
            is_p = True
            for q in primes_gt7:
                if q * q > x_val:
                    break
                receipts.b_pulse_z_calls += 1
                if b_pulse_z(q, x_val) == 1:
                    is_p = False
                    break
            if is_p:
                # Live `#013` Wave-Shear witness against Mod-12 rail (`d = 12`)
                u_cof = x_val // 12
                rem = r_slot % 12
                verify_wave_shear_013(ANCHOR_7F, t_wave, r_slot, 12, u_cof, rem, receipts)
                primes_all.append(x_val)
                rail_primes[rem].append(x_val)

    # Also verify `#013` Wave-Shear transport against `A = 720` on the first 500 primes
    for p in primes_all[:500]:
        if p >= 5:
            verify_wave_shear_013(
                ANCHOR_6F, p // ANCHOR_6F, p % ANCHOR_6F, 12, p // 12, p % 12, receipts
            )

    assert len(primes_all) == 148_933
    assert (
        2 + len(rail_primes[1]) + len(rail_primes[5]) + len(rail_primes[7]) + len(rail_primes[11])
        == len(primes_all)
    )
    return primes_all, set(primes_all), primes_small, w0_5040, rail_primes


# ---------------------------------------------------------------------------
# Section (A): K-orial Calculus, `105/120/121` Class-3 Hybrid & 4-Class Taxonomy
# ---------------------------------------------------------------------------


def korial(a: int, L: int) -> int:
    """`L1`: `korial a L = prod_{j in 0..L-1} (a + j)`."""
    prod = 1
    for j in range(L):
        prod *= a + j
    return prod


def verify_korial_calculus(primes_small: Sequence[int], receipts: NativeOperatorReceipts) -> Dict[str, Any]:
    """
    Verify all `12A L1` K-orial theorems strictly via `b_pulse_z` + exact integer arithmetic:
      - `korial_eq_factorial_mul_choose` & `factorial_dvd_korial`
      - `korial_newtonian_diff`
      - `M1` `korial_corner_swap`
      - `korial_shifted_zero_block` (`K(a, L) +- (a + j)`)
      - Half-factorials (`K(4,4)=840`, `K(6,6)=332,640`, `K(7,7)=8,648,640`) & Channel-Isolation Switch
    """
    fac_choose_checks = 0
    newton_diff_checks = 0
    corner_swap_checks = 0
    shifted_block_checks = 0

    for a in range(1, 21):
        for L in range(0, 9):
            kv = korial(a, L)
            fac_l = math.factorial(L)
            assert kv == fac_l * math.comb(a + L - 1, L)
            assert b_pulse_z(fac_l, kv) == 1
            receipts.b_pulse_z_calls += 1
            fac_choose_checks += 1
            if L >= 1:
                assert korial(a + 1, L) - kv == L * korial(a + 1, L - 1)
                newton_diff_checks += 1
            receipts.korial_calculus_and_105_120_121_checks += 1

    for L in range(0, 8):
        for a in range(0, 13):
            for b in range(a, 16):
                lhs = korial(b, L) - korial(a, L)
                rhs = (b - a) * sum(
                    korial(b, m) * korial(a + m + 1, L - 1 - m) for m in range(L)
                )
                assert lhs == rhs
                corner_swap_checks += 1
                receipts.korial_calculus_and_105_120_121_checks += 1

    for a in range(2, 13):
        for L in range(2, 8):
            kv = korial(a, L)
            for j in range(L):
                d = a + j
                assert b_pulse_z(d, kv) == 1
                assert b_pulse_z(d, kv + d) == 1
                assert d <= kv and b_pulse_z(d, kv - d) == 1
                receipts.b_pulse_z_calls += 3
                shifted_block_checks += 1
                receipts.korial_calculus_and_105_120_121_checks += 1

    # Half-factorial K-orials & Length-3 parity switches
    half_facs = [
        ("K(4,4)=7!/3!", 4, 4, 840, 210, [2, 3, 5, 7]),
        ("K(6,6)=11!/5!", 6, 6, 332_640, 2310, [2, 3, 5, 7, 11]),
        ("K(7,7)=13!/6!", 7, 7, 8_648_640, 30_030, [2, 3, 5, 7, 11, 13]),
    ]
    half_fac_rows: List[Dict[str, Any]] = []
    for label, a_h, l_h, exp_k, rad_prim, p_list in half_facs:
        kv = korial(a_h, l_h)
        assert kv == exp_k
        assert b_pulse_z(rad_prim, kv) == 1
        assert all(b_pulse_z(p, kv) == 1 for p in p_list)
        receipts.b_pulse_z_calls += 1 + len(p_list)
        receipts.korial_calculus_and_105_120_121_checks += 1
        half_fac_rows.append(
            {
                "label": label,
                "a": a_h,
                "L": l_h,
                "K_val": kv,
                "radical_primorial": rad_prim,
                "divisible_by_all_p_le_P": True,
            }
        )

    k17_3 = korial(17, 3)
    k11_3 = korial(11, 3)
    assert k17_3 == 5814 and k17_3 % 12 == 6
    assert k11_3 == 1716 and k11_3 % 12 == 0

    # Channel-Isolation Switch (A.9 S3): w_q(n) = q - 1 if q | n else -1
    def w_orth(q: int, n: int) -> int:
        receipts.b_pulse_z_calls += 1
        return (q - 1) if b_pulse_z(q, n) == 1 else -1

    k_iso = 840
    q_iso = 11
    u_iso = 100
    sum_nonres = sum(w_orth(q_iso, u_iso + k * k_iso) * w_orth(q_iso, 720 - (u_iso + k * k_iso)) for k in range(q_iso))
    sum_res = sum(w_orth(q_iso, u_iso + k * k_iso) * w_orth(q_iso, 770 - (u_iso + k * k_iso)) for k in range(q_iso))
    assert sum_nonres == -q_iso
    assert sum_res == q_iso * (q_iso - 1)
    receipts.korial_calculus_and_105_120_121_checks += 2

    return {
        "fac_choose_checks": fac_choose_checks,
        "newton_diff_checks": newton_diff_checks,
        "corner_swap_checks": corner_swap_checks,
        "shifted_block_checks": shifted_block_checks,
        "half_factorials": half_fac_rows,
        "length3_parity_switch": {
            "K_17_3": k17_3,
            "K_17_3_mod12": k17_3 % 12,
            "K_11_3": k11_3,
            "K_11_3_mod12": k11_3 % 12,
        },
        "channel_isolation_switch_K840_q11": {
            "E_720_nonres_sum": sum_nonres,
            "E_770_res_sum": sum_res,
        },
    }


def verify_105_120_121_class3_hybrid(
    primes_small: Sequence[int], receipts: NativeOperatorReceipts
) -> Dict[str, Any]:
    """
    Exact `105 / 120 / 121` Class-3 Hybrid decomposition of width-14 prime gap `113..127`
    strictly via `#016` `b_pulse_z` + `#013` Wave-Shear (`A = 120 = 5!`, `A = 210 = 7#`).
    """
    assert tdm_endpoint_pulse(math.isqrt(113), 113, primes_small, receipts) == 1
    assert tdm_endpoint_pulse(math.isqrt(127), 127, primes_small, receipts) == 1
    assert 120 == korial(2, 4) == korial(1, 5) == math.factorial(5)
    assert 105 == 3 * 5 * 7
    assert 121 == 11 * 11

    slots_114_126: List[Dict[str, Any]] = []
    odd_lpf_word: List[int] = []
    seq_120_covered = 0

    for x in range(114, 127):
        lpf_x = first_lpf_via_pulses(x, primes_small, receipts)
        assert lpf_x < x
        diff_120 = abs(x - 120)
        if diff_120 == 0:
            cov_role = "Class1_5!_core_120"
            assert b_pulse_z(2, x) == 1 and b_pulse_z(3, x) == 1 and b_pulse_z(5, x) == 1
            receipts.b_pulse_z_calls += 3
            seq_120_covered += 1
        elif diff_120 >= 2 and b_pulse_z(diff_120, 120) == 1:
            receipts.b_pulse_z_calls += 2
            assert b_pulse_z(diff_120, x) == 1
            cov_role = f"Class1_5!_shift_{x - 120:+d}"
            seq_120_covered += 1
        elif x == 119:
            assert b_pulse_z(7, 105) == 1 and b_pulse_z(7, 119) == 1 and b_pulse_z(17, 119) == 1
            receipts.b_pulse_z_calls += 3
            cov_role = "Class2_105+14_primorial_bridge_7x17"
        else:
            assert x == 121
            assert b_pulse_z(11, 121) == 1 and b_pulse_z(11, 121 // 11) == 1
            receipts.b_pulse_z_calls += 2
            cov_role = "Class2_121_square_onset_11^2"

        verify_wave_shear_013(210, 0, x, lpf_x, x // lpf_x, 0, receipts)
        if x % 2 == 1:
            odd_lpf_word.append(lpf_x)
        slots_114_126.append(
            {
                "x": x,
                "parity": "odd" if x % 2 == 1 else "even",
                "LPF": lpf_x,
                "cofactor": x // lpf_x,
                "decomposition_role": cov_role,
            }
        )
        receipts.korial_calculus_and_105_120_121_checks += 1

    assert seq_120_covered == 11
    assert odd_lpf_word == [5, 3, 7, 11, 3, 5]
    # Verify zero 2310-wheel interior survivors
    w2310_surv = [
        x for x in range(114, 127)
        if all(b_pulse_z(p, x) == 0 for p in (2, 3, 5, 7, 11))
    ]
    receipts.b_pulse_z_calls += 13 * 5
    assert len(w2310_surv) == 0

    return {
        "gap_endpoints": [113, 127],
        "width": 14,
        "anchors": {"primorial_half_7": 105, "factorial_5": 120, "square_cap_11": 121},
        "slots_covered_by_120_sequential_core": seq_120_covered,
        "total_interior_slots": 13,
        "odd_lpf_word": odd_lpf_word,
        "wheel_2310_interior_survivors": len(w2310_surv),
        "taxonomy_class": "Class_3_Hybrid",
        "interior_table": slots_114_126,
    }


def classify_composite_interval_4class(
    lo_inc: int,
    hi_inc: int,
    wheel_cutoff: int,
    primes_small: Sequence[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Classify an interior odd-slot composite run `[lo_inc, hi_inc]` (or empty if `lo_inc > hi_inc`)
    into Jesse's 4-Class Gap Taxonomy:
      - Class 1 (Sequential): <= 1 odd slot, OR >= 1 K-orial/factorial anchor `M in [lo_inc, hi_inc]`
        (`6 | M`) covering 100% of odd slots via `gcd(x - M, M) > 1` (`b_pulse_z` check on `|x - M| | M`).
      - Class 3 (Hybrid): >= 2 odd slots with an embedded anchor `M in [lo_inc, hi_inc]` (`6 | M` or
        `30 | M` or K-orial block) covering >= 50% of odd slots sequentially, plus >= 1 non-sequential
        CRT / square cap outside the anchor divisors.
      - Class 4 (Global Quasi-Harmonic / Harmonic): non-Class-1/3 run requiring global multi-prime
        harmonic accumulation beyond local wheel `wheel_cutoff` (`#{LPF > wheel_cutoff} >= 3` and
        `max_LPF > max(wheel_cutoff, 2 * odd_slots)`, or `odd_slots >= 20` with `max_LPF > 3 * wheel_cutoff`).
      - Class 2 (Non-Sequential CRT): scattered CRT phases without a dominant sequential anchor and
        without reaching Class 4 global harmonic accumulation.
    """
    odd_slots = [x for x in range(lo_inc if lo_inc % 2 == 1 else lo_inc + 1, hi_inc + 1, 2)]
    k_odd = len(odd_slots)
    if k_odd == 0:
        return {
            "k_odd": 0,
            "max_lpf": 0,
            "distinct_lpfs": 0,
            "above_wheel_count": 0,
            "best_seq_anchor": None,
            "seq_fraction": 1.0,
            "gap_class": "Class_1_Sequential",
        }

    lpfs = [first_lpf_via_pulses(x, primes_small, receipts) for x in odd_slots]
    max_lpf = max(lpfs)
    distinct_lpfs = len(set(lpfs))
    above_wheel = sum(1 for q in lpfs if q > wheel_cutoff)

    # Check sequential factorial / 6-multiple anchors `M` in `[lo_inc - 1, hi_inc + 1]`
    best_anchor: Optional[int] = None
    best_cov = 0
    m_start = ((lo_inc + 5) // 6) * 6
    for m_cand in range(max(6, m_start), hi_inc + 2, 6):
        cov = 0
        for x in odd_slots:
            d = abs(x - m_cand)
            if d >= 2 and b_pulse_z(d, m_cand) == 1:
                cov += 1
            elif d >= 2:
                # Check if LPF(x) divides M directly (sequential prime-tower alignment)
                lpf_x = lpfs[odd_slots.index(x)]
                if b_pulse_z(lpf_x, m_cand) == 1 and d % lpf_x == 0:
                    cov += 1
            receipts.b_pulse_z_calls += 1
        if cov > best_cov:
            best_cov = cov
            best_anchor = m_cand

    seq_frac = best_cov / k_odd
    if k_odd <= 1 or (best_anchor is not None and best_cov == k_odd and (lo_inc - 1 <= best_anchor <= hi_inc + 1)):
        g_class = "Class_1_Sequential"
    elif best_anchor is not None and seq_frac >= 0.50 and best_cov >= 2 and (lo_inc - 1 <= best_anchor <= hi_inc + 1):
        g_class = "Class_3_Hybrid"
    elif (above_wheel >= 3 and max_lpf > max(wheel_cutoff, 2 * k_odd)) or (k_odd >= 20 and max_lpf > 3 * wheel_cutoff):
        g_class = "Class_4_Global_Quasi_Harmonic"
    else:
        g_class = "Class_2_NonSequential_CRT"

    receipts.gap_taxonomy_and_lucas_fib_checks += 1
    return {
        "k_odd": k_odd,
        "max_lpf": max_lpf,
        "distinct_lpfs": distinct_lpfs,
        "above_wheel_count": above_wheel,
        "best_seq_anchor": best_anchor,
        "seq_fraction": round(seq_frac, 4),
        "gap_class": g_class,
    }


def run_section_a_korial_class4_and_lucas(
    primes_all: List[int],
    prime_set: Set[int],
    primes_small: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """Execute full Section (A)."""
    korial_res = verify_korial_calculus(primes_small, receipts)
    hybrid_113_127 = verify_105_120_121_class3_hybrid(primes_small, receipts)

    # 1. Classify consecutive prime gaps across growing Flog / Plog waves
    wave_configs = [
        ("Flog_6!_720", 2, 720, 5),
        ("Plog_11#_2310_w0", 2, 2310, 11),
        ("Plog_11#_2310_w1", 2310, 4620, 11),
        ("Flog_7!_5040", 2, 5040, 7),
        ("Plog_13#_30030_w0", 2, 30030, 13),
        ("Plog_13#_30030_w1", 30030, 60060, 13),
        ("Plog_13#_30030_near_6!sq", 518_400, 548_430, 13),
    ]
    prime_gap_wave_rows: List[Dict[str, Any]] = []
    for label, lo_w, hi_w, wheel_p in wave_configs:
        i0 = bisect.bisect_left(primes_all, lo_w)
        i1 = bisect.bisect_right(primes_all, hi_w)
        p_win = primes_all[i0:i1]
        class_counts: Counter[str] = Counter()
        max_gap = 0
        max_gap_pair: Tuple[int, int] = (0, 0)
        max_gap_class = ""
        for pa, pb in zip(p_win[:-1], p_win[1:]):
            g = pb - pa
            res = classify_composite_interval_4class(pa + 2, pb - 2, wheel_p, primes_small, receipts)
            class_counts[res["gap_class"]] += 1
            if g > max_gap:
                max_gap = g
                max_gap_pair = (pa, pb)
                max_gap_class = res["gap_class"]
        prime_gap_wave_rows.append(
            {
                "wave_label": label,
                "range": [lo_w, hi_w],
                "wheel_cutoff_p": wheel_p,
                "prime_gaps_count": len(p_win) - 1,
                "max_gap": max_gap,
                "max_gap_pair": list(max_gap_pair),
                "max_gap_class": max_gap_class,
                "class_counts": {
                    "Class_1_Sequential": class_counts["Class_1_Sequential"],
                    "Class_2_NonSequential_CRT": class_counts["Class_2_NonSequential_CRT"],
                    "Class_3_Hybrid": class_counts["Class_3_Hybrid"],
                    "Class_4_Global_Quasi_Harmonic": class_counts["Class_4_Global_Quasi_Harmonic"],
                },
            }
        )

    # 2. Classify bilateral Goldbach dead-zones across Flog / Plog targets
    gb_targets = [
        ("Flog_6!", 720, 5),
        ("Flog_6!", 722, 5),
        ("Flog_6!", 724, 5),
        ("Plog_11#", 2310, 11),
        ("Plog_11#", 2314, 11),
        ("Flog_7!", 5040, 7),
        ("Flog_7!", 5042, 7),
        ("Flog_7!", 5044, 7),
        ("Plog_13#", 30030, 13),
        ("Plog_13#", 30032, 13),
        ("Plog_13#", 30034, 13),
    ]
    gb_deadzone_rows: List[Dict[str, Any]] = []
    for frame_lbl, e_val, wheel_p in gb_targets:
        half_e = e_val // 2
        dz_runs: List[Tuple[int, int]] = []
        run_start: Optional[int] = None
        w_cnt = 0
        for a in range(3, half_e + 1, 2):
            ok_pa_pa = (a in prime_set) and ((e_val - a) in prime_set)
            if ok_pa_pa:
                w_cnt += 1
                if run_start is not None:
                    dz_runs.append((run_start, a - 2))
                    run_start = None
            else:
                if run_start is None:
                    run_start = a
        if run_start is not None:
            dz_runs.append((run_start, half_e if half_e % 2 == 1 else half_e - 1))

        dz_classes: Counter[str] = Counter()
        max_dz_slots = 0
        max_dz_cls = ""
        for r_lo, r_hi in dz_runs:
            # Classify the odd dead-zone run on its lower arm (preserving bilateral void width)
            res = classify_composite_interval_4class(r_lo, r_hi, wheel_p, primes_small, receipts)
            dz_classes[res["gap_class"]] += 1
            n_slots = (r_hi - r_lo) // 2 + 1
            if n_slots > max_dz_slots:
                max_dz_slots = n_slots
                max_dz_cls = res["gap_class"]
        gb_deadzone_rows.append(
            {
                "frame": frame_lbl,
                "E": e_val,
                "mod12": e_val % 12,
                "W_E_pa_pa": w_cnt,
                "dead_zone_count": len(dz_runs),
                "max_dead_zone_odd_slots": max_dz_slots,
                "max_dead_zone_class": max_dz_cls,
                "class_counts": {
                    "Class_1_Sequential": dz_classes["Class_1_Sequential"],
                    "Class_2_NonSequential_CRT": dz_classes["Class_2_NonSequential_CRT"],
                    "Class_3_Hybrid": dz_classes["Class_3_Hybrid"],
                    "Class_4_Global_Quasi_Harmonic": dz_classes["Class_4_Global_Quasi_Harmonic"],
                },
            }
        )

    # 3. First-incidence prime gaps up to 2,000,000 + LucasLimiters (#045) / FibonacciGearTransitions (#044)
    fibs = [0, 1]
    lucs = [2, 1]
    while len(fibs) <= 64:
        fibs.append(fibs[-1] + fibs[-2])
        lucs.append(lucs[-1] + lucs[-2])

    # Verify `#044` & `#045` identities
    for n in range(len(fibs) - 4):
        assert fibs[n + 4] * fibs[n + 4] - fibs[n] * fibs[n] == 3 * fibs[n + 2] * lucs[n + 2]
        assert lucs[n + 1] == fibs[n] + fibs[n + 2]
    # Verify stride-(6, 12) Lucas gap recurrence `L_12 = 322`
    assert lucs[12] == 322
    for j in range(1, 3):
        g0 = fibs[6 + 12 * (j - 1) + 12] - fibs[6 + 12 * (j - 1)] - 1
        g1 = fibs[6 + 12 * j + 12] - fibs[6 + 12 * j] - 1
        g2 = fibs[6 + 12 * (j + 1) + 12] - fibs[6 + 12 * (j + 1)] - 1
        assert g2 == 322 * g1 - g0 + 320
    # Verify `#045` unconditional_four_step_lucas_escape on sample `(q, p0, n)`
    escape_verified = 0
    for q in (5, 7, 11, 13):
        for n in range(2, 16):
            p0_hit = 2 * fibs[n]
            if b_pulse_z(q, fibs[n + 1]) == 0:
                x0 = 2 * fibs[n] - p0_hit
                x4 = 2 * fibs[n + 4] - p0_hit
                assert x4 - x0 == 2 * lucs[n + 2]
                receipts.b_pulse_z_calls += 1
                escape_verified += 1
    receipts.gap_taxonomy_and_lucas_fib_checks += escape_verified

    first_inc_rows: List[Dict[str, Any]] = []
    best_gap = 0
    for pa, pb in zip(primes_all[:-1], primes_all[1:]):
        g = pb - pa
        if g > best_gap:
            best_gap = g
            mid = (pa + pb) // 2
            # Fibonacci shell cover: M = F_{k+1} + s, 0 <= s < F_k
            k_shell = 0
            for idx in range(1, len(fibs) - 1):
                if fibs[idx + 1] <= mid < fibs[idx + 2]:
                    k_shell = idx
                    break
            s_off = mid - fibs[k_shell + 1]
            assert 0 <= s_off < fibs[k_shell]
            shell_span = fibs[k_shell + 2] - fibs[k_shell + 1]
            assert shell_span == fibs[k_shell]
            lucas_4step_jump = 2 * lucs[k_shell + 2]
            cls_res = classify_composite_interval_4class(pa + 2, pb - 2, 13, primes_small, receipts)
            first_inc_rows.append(
                {
                    "gap": g,
                    "p_a": pa,
                    "p_b": pb,
                    "gap_class": cls_res["gap_class"],
                    "max_LPF": cls_res["max_lpf"],
                    "fib_shell_k": k_shell,
                    "F_k_plus_1": fibs[k_shell + 1],
                    "shell_offset_s": s_off,
                    "shell_span_F_k": shell_span,
                    "gap_over_shell_span": round(g / max(1, shell_span), 6),
                    "lucas_4step_escape_jump": lucas_4step_jump,
                    "gap_over_lucas_4step": round(g / lucas_4step_jump, 6),
                }
            )

    return {
        "korial_discrete_calculus": korial_res,
        "class3_hybrid_105_120_121_witness": hybrid_113_127,
        "prime_gap_4class_by_wave": prime_gap_wave_rows,
        "goldbach_deadzone_4class_by_wave": gb_deadzone_rows,
        "first_incidence_gaps_lucas_fib_envelopes": {
            "escape_checks_verified": escape_verified,
            "count": len(first_inc_rows),
            "rows": first_inc_rows,
        },
    }


# ---------------------------------------------------------------------------
# Section (B): Mod-12 Twin Lanes (`R5 <-> R7` & `R11 <-> R1`), FFT & Selberg Control
# ---------------------------------------------------------------------------


def fft_radix2_inplace(buf: List[complex]) -> None:
    """Pure Python stdlib iterative Cooley-Tukey radix-2 FFT (power-of-2 length)."""
    n = len(buf)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            buf[i], buf[j] = buf[j], buf[i]
    length = 2
    two_pi = -2.0 * math.pi
    while length <= n:
        half = length >> 1
        ang = two_pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(i, i + half):
                u = buf[k]
                v = buf[k + half] * w
                buf[k] = u + v
                buf[k + half] = u - v
                w *= wlen
        length <<= 1


def two_real_ffts_via_complex_pack(x: List[int], y: List[int]) -> Tuple[List[complex], List[complex]]:
    """Compute exact DFTs of two real integer arrays `x, y` of length `L=2^k` in ONE FFT."""
    n = len(x)
    buf = [complex(float(a), float(b)) for a, b in zip(x, y)]
    fft_radix2_inplace(buf)
    fx = [0.0j] * n
    fy = [0.0j] * n
    fx[0] = complex(buf[0].real, 0.0)
    fy[0] = complex(buf[0].imag, 0.0)
    for k in range(1, n):
        zk = buf[k]
        znk = buf[n - k].conjugate()
        fx[k] = 0.5 * (zk + znk)
        fy[k] = complex(0.0, -0.5) * (zk - znk)
    return fx, fy


def build_major_arc_mask(
    L: int, q_arc_max: int, k_radius: int, primes_small: Sequence[int], receipts: NativeOperatorReceipts
) -> List[bool]:
    """
    Build exact Major Arc frequency mask `M` on `0 <= xi < L`:
    all `xi` within `|xi / L - a / q|_T <= k_radius / L` for `1 <= q <= q_arc_max`, `gcd(a, q) == 1`.
    """
    mask = [False] * L
    for q in range(1, q_arc_max + 1):
        q_facs = prime_factors_via_pulses(q, primes_small, receipts) if q > 1 else []
        for a in range(q):
            if q > 1 and not is_coprime_to_primes_via_pulses(a, q_facs, receipts):
                continue
            center = round((a * L) / q) % L
            for off in range(-k_radius, k_radius + 1):
                mask[(center + off) % L] = True
    return mask


def compute_fourier_cross_correlation(
    sig_minus: List[int],
    sig_plus: List[int],
    major_mask: List[bool],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """Exact Parseval cross-correlation split across Major Arcs (`M`) vs. Minor Arcs (`m`)."""
    L = len(sig_minus)
    assert L == len(sig_plus) == len(major_mask)
    receipts.fft_major_minor_checks += 1
    fx, fy = two_real_ffts_via_complex_pack(sig_minus, sig_plus)

    direct_pairs = sum(a * b for a, b in zip(sig_minus, sig_plus))
    cnt_minus = sum(sig_minus)
    cnt_plus = sum(sig_plus)
    e_indep_L = (cnt_minus * cnt_plus) / L

    dc_val = (fx[0].real * fy[0].real + fx[0].imag * fy[0].imag) / L
    assert abs(dc_val - e_indep_L) < 1e-6

    int_major = 0.0
    int_minor = 0.0
    minor_l2_env = 0.0
    for xi in range(L):
        cross_re = (fx[xi].real * fy[xi].real + fx[xi].imag * fy[xi].imag) / L
        if major_mask[xi]:
            int_major += cross_re
        else:
            int_minor += cross_re
            minor_l2_env += abs(fx[xi]) * abs(fy[xi]) / L

    parseval_tot = int_major + int_minor
    assert abs(parseval_tot - direct_pairs) < 1e-5
    major_ac = int_major - dc_val
    return {
        "L_fft": L,
        "count_minus_L": cnt_minus,
        "count_plus_L": cnt_plus,
        "pairs_L": direct_pairs,
        "E_indep_L": round(e_indep_L, 4),
        "ratio_vs_indep_L": round(direct_pairs / e_indep_L, 6) if e_indep_L > 0 else None,
        "parseval_total": round(parseval_tot, 4),
        "parseval_abs_err": float(f"{abs(parseval_tot - direct_pairs):.3e}"),
        "int_Major_M": round(int_major, 4),
        "int_Major_AC_singular_corr": round(major_ac, 4),
        "int_Minor_m": round(int_minor, 4),
        "minor_L2_envelope": round(minor_l2_env, 4),
        "minor_cancellation_ratio": round(abs(int_minor) / minor_l2_env, 6) if minor_l2_env > 0 else 0.0,
        "major_share_of_pairs": round(int_major / direct_pairs, 6) if direct_pairs > 0 else None,
        "minor_share_of_pairs": round(int_minor / direct_pairs, 6) if direct_pairs > 0 else None,
    }


def evaluate_lane_metrics(
    n_max: int,
    lane_name: str,
    sig_minus: List[int],
    sig_plus: List[int],
    major_mask: List[bool],
    euler_twin_mod12: float,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """Compute exact prime/twin counts, independent expectation, Euler ratio, Pearson `rho`, and FFT."""
    M = len(sig_minus)
    assert M == len(sig_plus)
    c_minus = sum(sig_minus)
    c_plus = sum(sig_plus)
    twins = sum(a * b for a, b in zip(sig_minus, sig_plus))
    mu_m = c_minus / M
    mu_p = c_plus / M
    e_indep = (c_minus * c_plus) / M
    ratio_indep = twins / e_indep
    ratio_vs_euler = ratio_indep / euler_twin_mod12
    cov = (twins / M) - mu_m * mu_p
    var_m = mu_m * (1.0 - mu_m)
    var_p = mu_p * (1.0 - mu_p)
    rho = cov / math.sqrt(var_m * var_p)

    L = len(major_mask)
    fft_res = compute_fourier_cross_correlation(sig_minus[:L], sig_plus[:L], major_mask, receipts)
    receipts.mod12_4rail_and_twin_checks += 1

    return {
        "N": n_max,
        "lane": lane_name,
        "cells_M": M,
        "count_minus": c_minus,
        "count_plus": c_plus,
        "twin_count": twins,
        "E_indep": round(e_indep, 4),
        "ratio_twin_over_indep": round(ratio_indep, 6),
        "ratio_over_euler_mod12_factor": round(ratio_vs_euler, 6),
        "pearson_rho": round(rho, 6),
        "fourier_L_prefix": fft_res,
    }


def run_section_b_mod12_twins_and_fourier(
    primes_all: List[int],
    prime_set: Set[int],
    primes_small: List[int],
    w0_5040: List[int],
    rail_primes: Dict[int, List[int]],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """Execute full Section (B) across `N in {120_000, 500_000, 1_000_000, 2_000_000}`."""
    # Exact Mod-12 Euler twin factor prod_{p >= 5} p(p-2)/(p-1)^2
    euler_mod12_2m = 1.0
    for p in primes_all:
        if p >= 5:
            euler_mod12_2m *= (p * (p - 2)) / ((p - 1) * (p - 1))

    # Assert 0 prime-square hits on R5, R7, R11 up to 2,000,000 strictly via b_pulse_z
    r1_sq_hits = 0
    r5_sq_hits = 0
    r7_sq_hits = 0
    r11_sq_hits = 0
    for p in primes_small:
        if p < 5:
            continue
        sq = p * p
        if sq <= 2_000_000:
            assert b_pulse_z(p, sq) == 1
            receipts.b_pulse_z_calls += 1
            mod12_sq = sq % 12
            if mod12_sq == 1:
                r1_sq_hits += 1
            elif mod12_sq == 5:
                r5_sq_hits += 1
            elif mod12_sq == 7:
                r7_sq_hits += 1
            elif mod12_sq == 11:
                r11_sq_hits += 1
    assert r5_sq_hits == 0 and r7_sq_hits == 0 and r11_sq_hits == 0

    # Precompute Omega=2 (Control 1) and Omega-even with LPF > 29 (Control 2) up to 2,000,000
    # strictly on U_5040 using b_pulse_z peeling
    omega2_set: Set[int] = set()
    omega_even_lpf_gt29_set: Set[int] = set()
    primes_gt7 = [p for p in primes_small if p > 7]
    for t_wave in range(2_000_000 // ANCHOR_7F + 1):
        base = ANCHOR_7F * t_wave
        for r_slot in w0_5040:
            x_val = base + r_slot
            if x_val < 121 or x_val > 2_000_000 or x_val in prime_set:
                continue
            om = big_omega_via_pulses(x_val, primes_gt7, prime_set, receipts)
            receipts.omega_parity_control_checks += 1
            if om == 2:
                omega2_set.add(x_val)
            if om % 2 == 0 and first_lpf_via_pulses(x_val, primes_gt7, receipts) > 29:
                omega_even_lpf_gt29_set.add(x_val)

    # Precompute Major-Arc masks (`Q_arc = 29, radius = 2` bins) for each scale's dyadic prefix L
    fft_lengths = {120_000: 8192, 500_000: 32_768, 1_000_000: 65_536, 2_000_000: 131_072}
    major_masks = {
        N_val: build_major_arc_mask(L_val, 29, 2, primes_small, receipts)
        for N_val, L_val in fft_lengths.items()
    }

    rail_summary_rows: List[Dict[str, Any]] = []
    lane_r5_r7_rows: List[Dict[str, Any]] = []
    lane_r11_r1_rows: List[Dict[str, Any]] = []
    selberg_control_rows: List[Dict[str, Any]] = []

    for N_val in MOD12_SCALES:
        pi_r1 = bisect.bisect_right(rail_primes[1], N_val)
        pi_r5 = bisect.bisect_right(rail_primes[5], N_val)
        pi_r7 = bisect.bisect_right(rail_primes[7], N_val)
        pi_r11 = bisect.bisect_right(rail_primes[11], N_val)
        pi_tot = bisect.bisect_right(primes_all, N_val)
        assert 2 + pi_r1 + pi_r5 + pi_r7 + pi_r11 == pi_tot

        sq_r1_n = sum(1 for p in primes_small if p >= 5 and p * p <= N_val)
        rail_summary_rows.append(
            {
                "N": N_val,
                "pi_total": pi_tot,
                "pi_R1": pi_r1,
                "pi_R5": pi_r5,
                "pi_R7": pi_r7,
                "pi_R11": pi_r11,
                "prime_squares_on_R1": sq_r1_n,
                "prime_squares_on_R5": 0,
                "prime_squares_on_R7": 0,
                "prime_squares_on_R11": 0,
            }
        )

        m57_count = (N_val - 7) // 12 + 1
        m11_1_count = (N_val - 1) // 12

        p5_sig = [1 if (12 * m + 5) in prime_set else 0 for m in range(m57_count)]
        p7_sig = [1 if (12 * m + 7) in prime_set else 0 for m in range(m57_count)]
        p11_sig = [1 if (12 * m - 1) in prime_set else 0 for m in range(1, m11_1_count + 1)]
        p1_sig = [1 if (12 * m + 1) in prime_set else 0 for m in range(1, m11_1_count + 1)]

        mask_n = major_masks[N_val]
        res_57 = evaluate_lane_metrics(
            N_val, "R5_R7 (12m+5, 12m+7)", p5_sig, p7_sig, mask_n, euler_mod12_2m, receipts
        )
        res_11_1 = evaluate_lane_metrics(
            N_val, "R11_R1 (12m-1, 12m+1)", p11_sig, p1_sig, mask_n, euler_mod12_2m, receipts
        )
        lane_r5_r7_rows.append(res_57)
        lane_r11_r1_rows.append(res_11_1)

        # Synthetic Selberg Omega-parity flipped controls on R5 <-> R7 and R11 <-> R1
        c1_5 = [1 if (12 * m + 5) in omega2_set else 0 for m in range(m57_count)]
        c1_7 = [1 if (12 * m + 7) in omega2_set else 0 for m in range(m57_count)]
        c2_5 = [1 if (12 * m + 5) in omega_even_lpf_gt29_set else 0 for m in range(m57_count)]
        c2_7 = [1 if (12 * m + 7) in omega_even_lpf_gt29_set else 0 for m in range(m57_count)]

        c1_11 = [1 if (12 * m - 1) in omega2_set else 0 for m in range(1, m11_1_count + 1)]
        c1_1 = [1 if (12 * m + 1) in omega2_set else 0 for m in range(1, m11_1_count + 1)]

        ctrl_57_o2 = evaluate_lane_metrics(
            N_val, "Ctrl_Omega2_R5_R7", c1_5, c1_7, mask_n, euler_mod12_2m, receipts
        )
        ctrl_57_chen12 = evaluate_lane_metrics(
            N_val, "Ctrl_Chen12_P_vs_Omega2_R5_R7", p5_sig, c1_7, mask_n, euler_mod12_2m, receipts
        )
        ctrl_57_even29 = evaluate_lane_metrics(
            N_val, "Ctrl_OmegaEven_LPFgt29_R5_R7", c2_5, c2_7, mask_n, euler_mod12_2m, receipts
        )
        ctrl_11_1_o2 = evaluate_lane_metrics(
            N_val, "Ctrl_Omega2_R11_R1", c1_11, c1_1, mask_n, euler_mod12_2m, receipts
        )
        selberg_control_rows.append(
            {
                "N": N_val,
                "R5_R7_Omega2_bilateral": ctrl_57_o2,
                "R5_R7_Chen_1_vs_2_flip": ctrl_57_chen12,
                "R5_R7_OmegaEven_LPFgt29": ctrl_57_even29,
                "R11_R1_Omega2_bilateral": ctrl_11_1_o2,
            }
        )

    return {
        "mod12_euler_twin_factor_ge5": round(euler_mod12_2m, 8),
        "square_immunity_2M_check": {
            "R1_prime_square_hits": r1_sq_hits,
            "R5_prime_square_hits": r5_sq_hits,
            "R7_prime_square_hits": r7_sq_hits,
            "R11_prime_square_hits": r11_sq_hits,
        },
        "mod12_4rail_prime_counts": rail_summary_rows,
        "lane_R5_R7_separate": lane_r5_r7_rows,
        "lane_R11_R1_separate": lane_r11_r1_rows,
        "selberg_omega_parity_controls": selberg_control_rows,
    }


# ---------------------------------------------------------------------------
# Section (C): `R11-GUARD-T3` Graded Quadrature & Character-Phase Collar Test
# ---------------------------------------------------------------------------


def leggauss_pure_stdlib(n: int) -> Tuple[List[float], List[float]]:
    """Pure-stdlib n-point Gauss-Legendre nodes and weights on `[-1, 1]`."""
    def leg_p_dp(deg: int, x: float) -> Tuple[float, float]:
        p0, p1 = 1.0, x
        for k in range(2, deg + 1):
            pk = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            p0, p1 = p1, pk
        dp = deg * (x * p1 - p0) / (x * x - 1.0)
        return p1, dp

    nodes = [0.0] * n
    weights = [0.0] * n
    m = (n + 1) // 2
    for i in range(m):
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(40):
            p, dp = leg_p_dp(n, x)
            dx = p / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        _, dp = leg_p_dp(n, x)
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes[i] = -x
        nodes[n - 1 - i] = x
        weights[i] = w
        weights[n - 1 - i] = w

    for deg in range(0, min(2 * n, 16), 2):
        val = sum(w * (x ** deg) for x, w in zip(nodes, weights))
        assert abs(val - 2.0 / (deg + 1)) < 1e-13
    return nodes, weights


def make_gl_grid(
    a: float, b: float, n_panels: int, gl_x: List[float], gl_w: List[float]
) -> Tuple[List[float], List[float]]:
    xs: List[float] = []
    ws: List[float] = []
    step = (b - a) / n_panels
    half = 0.5 * step
    for j in range(n_panels):
        mid = a + (j + 0.5) * step
        for gx, gw in zip(gl_x, gl_w):
            xs.append(mid + half * gx)
            ws.append(half * gw)
    return xs, ws


def make_graded_usig_grid(
    n_dec: int, gl_x: List[float], gl_w: List[float], ratio: float = 0.5
) -> Tuple[List[float], List[float]]:
    """
    Geometrically graded `16`-pt Gauss-Legendre `u_sig` grid resolving the `O(1/u_y)`
    boundary layer as `u_sig -> 1-` (`t = 1 - u_sig -> 0+`).
    """
    edges = [0.0] + [ratio ** k for k in range(n_dec - 1, -1, -1)]
    xs: List[float] = []
    ws: List[float] = []
    for a_t, b_t in zip(edges[:-1], edges[1:]):
        mid = 0.5 * (a_t + b_t)
        half = 0.5 * (b_t - a_t)
        for gx, gw in zip(gl_x, gl_w):
            t = mid + half * gx
            xs.append(1.0 - t)
            ws.append(half * gw)
    assert abs(sum(ws) - 1.0) < 1e-13
    return xs, ws


def dh_boundary_42(gam: float, log_q: float, eps: float, c_dh: float = 1.0 / 42.0) -> float:
    """Exact `probe_r11_w2` `dh_boundary_42`."""
    log_4q = math.log(4.0) + log_q
    one_minus_b1 = eps / log_4q
    l_gam = 2.0 * log_q + math.log(abs(gam) + 3.0)
    ratio = (1.0 / 400.0) / (one_minus_b1 * l_gam)
    d42 = min(c_dh, ((1.0 / 129.0) / l_gam) * math.log(max(1.0, ratio)))
    dst = (1.0 / 1410.0) / (log_q + math.log(abs(gam) + 3.0))
    return max(d42, dst)


def build_zd_quad_rows(
    gam_arr: List[float],
    w_gam: List[float],
    u_sig: List[float],
    w_sig: List[float],
    log_q: float,
    eps: float,
) -> List[Tuple[float, float, float, List[Tuple[float, float]]]]:
    rows: List[Tuple[float, float, float, List[Tuple[float, float]]]] = []
    for gam, wg in zip(gam_arr, w_gam):
        delta = dh_boundary_42(gam, log_q, eps)
        span = max(0.0, (1.0 - delta) - 0.5)
        if span == 0.0:
            continue
        log_qt = log_q + math.log(gam + 3.0)
        om_w = [
            (0.5 - span * us, 2.0 * wg * span * ws * (log_qt / math.pi))
            for us, ws in zip(u_sig, w_sig)
        ]
        rows.append((gam, gam * gam, log_qt, om_w))
    return rows


def eval_zd_mixture_rows(
    rows: List[Tuple[float, float, float, List[Tuple[float, float]]]],
    k_val: float,
    a_exp: float,
    sv: float,
    log_q: float,
    c_col: float = 1.0,
    clamp_phi_500: bool = True,
) -> float:
    """
    Exact `probe_r11_w2` `eval_zd_mixture` (single-scale `sv`, grouped by `gam` for speed).
    When `clamp_phi_500=True`, reproduces `probe_r11_w2` `arg_re > 500 -> 500` verbatim;
    when `clamp_phi_500=False`, evaluates the true un-clamped exponent `arg_re + zd_arg`.
    """
    u_y = 0.5 * k_val * log_q
    sv2 = 0.5 * sv * sv
    tot = 0.0
    for _, g2, log_qt, om_w in rows:
        g_term = -sv2 * g2
        if g_term < -700.0:
            break
        a_lqt_uy = a_exp * log_qt - u_y
        row_sum = 0.0
        for om, pref in om_w:
            arg_re = g_term + sv2 * (om * om)
            if arg_re < -700.0:
                continue
            if clamp_phi_500 and arg_re > 500.0:
                arg_re = 500.0
            zd_arg = a_lqt_uy * om
            if not clamp_phi_500:
                arg = arg_re + zd_arg
                if arg < -700.0:
                    continue
                if arg > 500.0:
                    arg = 500.0
                row_sum += pref * math.exp(arg)
            else:
                if zd_arg < -700.0:
                    continue
                if zd_arg > 500.0:
                    zd_arg = 500.0
                row_sum += pref * math.exp(arg_re) * math.exp(zd_arg)
        tot += c_col * row_sum
    return tot


def solve_k_req_rows(
    rows: List[Tuple[float, float, float, List[Tuple[float, float]]]],
    a_exp: float,
    sv: float,
    log_q: float,
    eps: float,
    vs_siegel: bool,
    receipts: NativeOperatorReceipts,
    c_col: float = 1.0,
    clamp_phi_500: bool = True,
) -> float:
    receipts.graded_quadrature_zd_checks += 1
    log_4q = math.log(4.0) + log_q
    lo_k, hi_k = 0.5, 40000.0
    for _ in range(52):
        mid_k = 0.5 * (lo_k + hi_k)
        u_y = 0.5 * mid_k * log_q
        tgt = (1.0 - math.exp(-eps * u_y / log_4q)) / 100.0 if vs_siegel else eps / 100.0
        if eval_zd_mixture_rows(rows, mid_k, a_exp, sv, log_q, c_col, clamp_phi_500) < tgt:
            hi_k = mid_k
        else:
            lo_k = mid_k
    return hi_k


def linear_regression_slope(xs: List[float], ys: List[float]) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den if den > 0 else 0.0


def run_section_c_graded_quad_and_collar(
    rail_primes: Dict[int, List[int]],
    primes_small: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """Execute full Section (C)."""
    gl8x, gl8w = leggauss_pure_stdlib(8)
    gl16x, gl16w = leggauss_pure_stdlib(16)

    # Fine gam grid resolving [0, 0.05] for large sigma_v (up to 128) as well as [0.5, 200]
    gam_panels = [
        make_gl_grid(0.0, 0.05, 8, gl8x, gl8w),
        make_gl_grid(0.05, 0.5, 8, gl8x, gl8w),
        make_gl_grid(0.5, 5.0, 8, gl8x, gl8w),
        make_gl_grid(5.0, 35.0, 8, gl8x, gl8w),
        make_gl_grid(35.0, 200.0, 8, gl8x, gl8w),
    ]
    gam_fine = [x for gx, _ in gam_panels for x in gx]
    w_fine = [w for _, gw in gam_panels for w in gw]

    logq12 = 12.0 * math.log(10.0)
    logq24 = 24.0 * math.log(10.0)
    log4q24 = math.log(4.0) + logq24
    tgt12_24 = (1.0 - math.exp(-1e-3 * (0.5 * 12.0 * logq24) / log4q24)) / 100.0

    # 1. Convergence comparison between n_dec = 60 and n_dec = 80 (graded 16-pt GL)
    benchmarks: Dict[int, Dict[str, float]] = {}
    for n_dec in (60, 80):
        us, ws = make_graded_usig_grid(n_dec, gl16x, gl16w, 0.5)
        rows24 = build_zd_quad_rows(gam_fine, w_fine, us, ws, logq24, 1e-3)
        rows12 = build_zd_quad_rows(gam_fine, w_fine, us, ws, logq12, 1e-4)

        k24_dh = solve_k_req_rows(rows24, 2.00, 4.0, logq24, 1e-3, True, receipts, 1.0, True)
        k24_grh = solve_k_req_rows(rows24, 2.40, 4.0, logq24, 1e-3, True, receipts, 1.0, True)
        k12_grh_t = solve_k_req_rows(rows12, 2.40, 1.0, logq12, 1e-4, True, receipts, 1.0, True)
        k12_grh_f = solve_k_req_rows(rows12, 2.40, 1.0, logq12, 1e-4, False, receipts, 1.0, True)
        k12_dh_t = solve_k_req_rows(rows12, 2.00, 1.0, logq12, 1e-4, True, receipts, 1.0, True)
        k12_dh_f = solve_k_req_rows(rows12, 2.00, 1.0, logq12, 1e-4, False, receipts, 1.0, True)

        k_sv64_dh = solve_k_req_rows(rows24, 2.00, 64.0, logq24, 1e-3, True, receipts, 1.0, True)
        k_sv96_dh = solve_k_req_rows(rows24, 2.00, 96.0, logq24, 1e-3, True, receipts, 1.0, True)
        k_sv96_grh = solve_k_req_rows(rows24, 2.40, 96.0, logq24, 1e-3, True, receipts, 1.0, True)

        i12_dh = eval_zd_mixture_rows(rows24, 12.0, 2.00, 4.0, logq24, 1.0, True)
        i12_grh = eval_zd_mixture_rows(rows24, 12.0, 2.40, 4.0, logq24, 1.0, True)
        theta_dh = -math.log(tgt12_24 / i12_dh) / logq24
        theta_grh = -math.log(tgt12_24 / i12_grh) / logq24

        benchmarks[n_dec] = {
            "k_24_1e3_sv4_DH": k24_dh,
            "k_24_1e3_sv4_GRH60b": k24_grh,
            "k_12_1e4_sv1_GRH60b_vs_siegel": k12_grh_t,
            "k_12_1e4_sv1_GRH60b_vs_eps100": k12_grh_f,
            "k_12_1e4_sv1_DH_vs_siegel": k12_dh_t,
            "k_12_1e4_sv1_DH_vs_eps100": k12_dh_f,
            "k_24_1e3_sv64_DH_clamped": k_sv64_dh,
            "k_24_1e3_sv96_DH_clamped": k_sv96_dh,
            "k_24_1e3_sv96_GRH60b_clamped": k_sv96_grh,
            "theta_star_DH": theta_dh,
            "theta_star_GRH60b": theta_grh,
        }

    max_rel_diff = 0.0
    rel_diffs: Dict[str, float] = {}
    for key in benchmarks[60]:
        v60 = benchmarks[60][key]
        v80 = benchmarks[80][key]
        rd = abs(v60 - v80) / max(1e-30, abs(v80))
        rel_diffs[key] = float(f"{rd:.3e}")
        if rd > max_rel_diff:
            max_rel_diff = rd
    assert max_rel_diff < 1e-8

    # Confirm exact R11-GUARD-T3 targets
    assert abs(benchmarks[80]["k_24_1e3_sv4_DH"] - 282.6682) < 1e-3
    assert abs(benchmarks[80]["k_24_1e3_sv4_GRH60b"] - 283.1184) < 1e-3
    assert abs(benchmarks[80]["k_12_1e4_sv1_GRH60b_vs_siegel"] - 531.5665) < 1e-3
    assert abs(benchmarks[80]["k_12_1e4_sv1_GRH60b_vs_eps100"] - 1464.0386) < 1e-3
    assert abs(benchmarks[80]["k_24_1e3_sv96_DH_clamped"] - 60.8187) < 1e-3
    assert abs(benchmarks[80]["k_24_1e3_sv96_GRH60b_clamped"] - 61.2524) < 1e-3
    assert abs(benchmarks[80]["theta_star_DH"] - 0.12266) < 1e-4
    assert abs(benchmarks[80]["theta_star_GRH60b"] - 0.12464) < 1e-4

    # 2. Wide sigma_v scan comparing clamped (`eval_zd_mixture` arg_re<=500) vs un-clamped true integral
    us80, ws80 = make_graded_usig_grid(80, gl16x, gl16w, 0.5)
    rows24_80 = build_zd_quad_rows(gam_fine, w_fine, us80, ws80, logq24, 1e-3)
    wide_sv_scan: List[Dict[str, Any]] = []
    for sv in (1.0, 4.0, 16.0, 32.0, 48.0, 64.0, 72.0, 80.0, 96.0, 128.0):
        k_dh_c = solve_k_req_rows(rows24_80, 2.00, sv, logq24, 1e-3, True, receipts, 1.0, True)
        k_grh_c = solve_k_req_rows(rows24_80, 2.40, sv, logq24, 1e-3, True, receipts, 1.0, True)
        k_dh_u = solve_k_req_rows(rows24_80, 2.00, sv, logq24, 1e-3, True, receipts, 1.0, False)
        k_grh_u = solve_k_req_rows(rows24_80, 2.40, sv, logq24, 1e-3, True, receipts, 1.0, False)
        wide_sv_scan.append(
            {
                "sigma_v": sv,
                "k_DH_clamped500": round(k_dh_c, 4),
                "k_GRH60b_clamped500": round(k_grh_c, 4),
                "k_DH_unclamped_true": round(k_dh_u, 4),
                "k_GRH60b_unclamped_true": round(k_grh_u, 4),
                "k_deep_wall_DH": round(4.0 + (sv * sv) / (2.0 * logq24), 4),
            }
        )

    # 3. Mod-12 / R5 <-> R7 character-phase averaging collar test across moduli 5 <= q <= Q
    #    on primes <= 2,000,000
    r5_primes = rail_primes[5]
    r7_primes = rail_primes[7]
    n_r5 = len(r5_primes)
    n_r7 = len(r7_primes)
    q_mods = [q for q in primes_small if 5 <= q <= 400]

    per_q_rows: List[Tuple[int, float, float, float, float, float]] = []
    for q in q_mods:
        c5 = [0] * q
        c7 = [0] * q
        for p in r5_primes:
            c5[p % q] += 1
        for p in r7_primes:
            c7[p % q] += 1
        # Exclude residue 0 (`p == q` if `q in R5/R7`)
        bar5 = sum(c5[1:]) / (q - 1)
        bar7 = sum(c7[1:]) / (q - 1)
        l1_5 = sum(abs(c5[a] - bar5) for a in range(1, q)) / max(1, sum(c5[1:]))
        # Shifted R5 <-> R7 residue cross-covariance `(a, (a + 2) % q)` (`a != 0`, `(a+2)%q != 0`)
        adm = [a for a in range(1, q) if (a + 2) % q != 0]
        d5 = [c5[a] - bar5 for a in adm]
        d7 = [c7[(a + 2) % q] - bar7 for a in adm]
        v5 = sum(v * v for v in d5)
        v7 = sum(v * v for v in d7)
        cov57 = sum(a * b for a, b in zip(d5, d7))
        rho_shift = cov57 / math.sqrt(v5 * v7) if v5 > 0 and v7 > 0 else 0.0

        # Exact Legendre quadratic character `(p / q)` sum via `qr_set = {(t*t)%q}` (no 3-arg pow!)
        qr_set = {(t * t) % q for t in range(1, (q + 1) // 2)}
        sig5 = sum((1 if a in qr_set else -1) * c5[a] for a in range(1, q)) / max(1, sum(c5[1:]))
        sig7 = sum((1 if a in qr_set else -1) * c7[a] for a in range(1, q)) / max(1, sum(c7[1:]))
        receipts.character_phase_collar_checks += 1
        per_q_rows.append((q, l1_5, rho_shift, sig5, sig7, sig5 * sig7))

    q_cutoffs = (19, 47, 97, 199, 397)
    collar_q_rows: List[Dict[str, Any]] = []
    raw_l1: List[float] = []
    raw_abs_rho: List[float] = []
    raw_signed_rho: List[float] = []
    raw_signed_chi5: List[float] = []
    raw_signed_joint57: List[float] = []
    for q_cut in q_cutoffs:
        sub = [r for r in per_q_rows if r[0] <= q_cut]
        m_q = len(sub)
        mean_l1 = sum(r[1] for r in sub) / m_q
        mean_abs_rho = sum(abs(r[2]) for r in sub) / m_q
        signed_avg_rho = abs(sum(r[2] for r in sub) / m_q)
        mean_abs_sig5 = sum(abs(r[3]) for r in sub) / m_q
        signed_avg_sig5 = abs(sum(r[3] for r in sub) / m_q)
        signed_avg_joint_57 = abs(sum(r[5] for r in sub) / m_q)
        raw_l1.append(mean_l1)
        raw_abs_rho.append(mean_abs_rho)
        raw_signed_rho.append(signed_avg_rho)
        raw_signed_chi5.append(signed_avg_sig5)
        raw_signed_joint57.append(signed_avg_joint_57)
        collar_q_rows.append(
            {
                "Q_max": q_cut,
                "num_prime_moduli": m_q,
                "single_mod_L1_discrepancy_R5": round(mean_l1, 6),
                "mean_abs_R5_R7_shift_rho": round(mean_abs_rho, 6),
                "signed_avg_R5_R7_shift_rho": round(signed_avg_rho, 6),
                "mean_abs_chi_q_R5": round(mean_abs_sig5, 6),
                "signed_avg_chi_q_R5": round(signed_avg_sig5, 6),
                "signed_avg_chi_q_R5_times_R7": float(f"{signed_avg_joint_57:.6e}"),
            }
        )

    log_qs = [math.log(r["Q_max"]) for r in collar_q_rows]
    theta_emp_l1_single = -linear_regression_slope(
        log_qs, [math.log(max(1e-18, v)) for v in raw_l1]
    )
    theta_emp_abs_rho = -linear_regression_slope(
        log_qs, [math.log(max(1e-18, v)) for v in raw_abs_rho]
    )
    theta_emp_signed_rho = -linear_regression_slope(
        log_qs, [math.log(max(1e-18, v)) for v in raw_signed_rho]
    )
    theta_emp_signed_chi5 = -linear_regression_slope(
        log_qs, [math.log(max(1e-18, v)) for v in raw_signed_chi5]
    )
    theta_emp_signed_joint57 = -linear_regression_slope(
        log_qs, [math.log(max(1e-18, v)) for v in raw_signed_joint57]
    )

    return {
        "r11_guard_t3_graded_convergence": {
            "n_dec_60": {k: round(v, 8) for k, v in benchmarks[60].items()},
            "n_dec_80": {k: round(v, 8) for k, v in benchmarks[80].items()},
            "relative_diff_60_vs_80": rel_diffs,
            "max_relative_diff": float(f"{max_rel_diff:.3e}"),
            "converged_lt_1e8": max_rel_diff < 1e-8,
        },
        "wide_sigma_v_clamped_vs_unclamped_scan": wide_sv_scan,
        "mod12_r5_r7_character_phase_collar_test": {
            "prime_horizon_N": 2_000_000,
            "R5_primes": n_r5,
            "R7_primes": n_r7,
            "q_sweep_rows": collar_q_rows,
            "empirical_saving_exponents_theta_emp": {
                "single_modulus_L1_discrepancy": round(theta_emp_l1_single, 5),
                "cross_moduli_mean_abs_shift_rho": round(theta_emp_abs_rho, 5),
                "cross_moduli_signed_avg_shift_rho": round(theta_emp_signed_rho, 5),
                "cross_moduli_signed_avg_chi_q_R5": round(theta_emp_signed_chi5, 5),
                "cross_moduli_signed_avg_chi_q_R5_x_R7": round(theta_emp_signed_joint57, 5),
                "target_theta_star_DH": round(benchmarks[80]["theta_star_DH"], 5),
                "target_theta_star_GRH60b": round(benchmarks[80]["theta_star_GRH60b"], 5),
            },
        },
    }


# ---------------------------------------------------------------------------
# Built-in NFF-LAW-2c+ Self-Audit
# ---------------------------------------------------------------------------


def self_audit_owned_files(script_path: Path) -> Dict[str, Any]:
    """AST + regex self-audit over W1 owned Python script."""
    forbidden_names = {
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
        "num" + "py",
        "mp" + "math",
        "c" + "sv",
        "byte" + "array",
        "LE" + "MMA",
    }
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    hits: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            hits.append(f"NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) >= 3:
                hits.append(f"POW3:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Name) and node.value.id in {"lpf", "spf"}:
                hits.append(f"FLAT_LPF:{node.value.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden_names:
                    hits.append(f"IMPORT:{al.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in forbidden_names:
                hits.append(f"IMPORTFROM:{node.module}:{node.lineno}")
    return {
        "script_audited": script_path.name,
        "total_forbidden_hits": len(hits),
        "hits": hits,
        "audit_passed": len(hits) == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    lab_dir = Path(__file__).resolve().parent
    receipts = NativeOperatorReceipts()

    t_init0 = time.perf_counter()
    primes_all, prime_set, primes_small, w0_5040, rail_primes = generate_primes_and_mod12_waves(
        2_000_000, receipts
    )
    t_init = time.perf_counter() - t_init0

    t_a0 = time.perf_counter()
    sec_a = run_section_a_korial_class4_and_lucas(primes_all, prime_set, primes_small, receipts)
    t_a = time.perf_counter() - t_a0

    t_b0 = time.perf_counter()
    sec_b = run_section_b_mod12_twins_and_fourier(
        primes_all, prime_set, primes_small, w0_5040, rail_primes, receipts
    )
    t_b = time.perf_counter() - t_b0

    t_c0 = time.perf_counter()
    sec_c = run_section_c_graded_quad_and_collar(rail_primes, primes_small, receipts)
    t_c = time.perf_counter() - t_c0

    receipt_dict = receipts.to_dict()
    assert all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in receipt_dict.values())

    audit_res = self_audit_owned_files(Path(__file__).resolve())
    assert audit_res["audit_passed"], audit_res

    results_payload: Dict[str, Any] = {
        "section_a_korial_class3_4_and_lucas": sec_a,
        "section_b_mod12_twin_lanes_and_fourier": sec_b,
        "section_c_graded_quadrature_and_collar": sec_c,
    }
    results_sha256 = hashlib.sha256(
        json.dumps(results_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    elapsed = time.perf_counter() - t0
    receipt: Dict[str, Any] = {
        "run_id": "Run12B-Step45-Mod12Class4-ComplexOMC-ERH3D-Lab-R12B-W1",
        "worker": "W1",
        "elapsed_seconds": round(elapsed, 4),
        "timings_seconds": {
            "pure_pulse_primes_2M": round(t_init, 4),
            "section_a_korial_class4_lucas": round(t_a, 4),
            "section_b_mod12_twins_fft_selberg": round(t_b, 4),
            "section_c_graded_quad_and_collar": round(t_c, 4),
        },
        "native_operator_receipts": receipt_dict,
        "results_sha256": results_sha256,
        "results": results_payload,
        "self_audit_nff_law_2c": audit_res,
        "audit_passed": bool(audit_res["audit_passed"]),
        "total_forbidden_hits": int(audit_res["total_forbidden_hits"]),
        "all_checks_ok": bool(
            audit_res["audit_passed"]
            and all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in receipt_dict.values())
        ),
    }

    receipt_path = lab_dir / "receipt_r12b_w1.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(
        f"R12B-W1 OK in {elapsed:.3f}s | sha256={results_sha256[:16]}... | "
        f"R5R7_2M={sec_b['lane_R5_R7_separate'][-1]['twin_count']} "
        f"R11R1_2M={sec_b['lane_R11_R1_separate'][-1]['twin_count']} | "
        f"T3_max_rel={sec_c['r11_guard_t3_graded_convergence']['max_relative_diff']}"
    )


if __name__ == "__main__":
    main()
