#!/usr/bin/env python3
"""
Run 50 W_SHARD_GEN: 5-Band Logarithmic Sharded Limit Sweep (`probe_r50_sharded_limit_sweep.py`).

Pure Python-3 stdlib integer/rational arithmetic (`NFF-LAW-2c+`):
- 0 external imports, 0 floats anywhere (in code or emitted JSON), 0 `pow(a, b, m)` 3-arg calls,
- 0 `gcd`, 0 Euclidean `while` swaps, 0 variable-step slices, 0 target peeking in forecasts.
- Imports ONLY `run50_native_tail9_engine` (`M0`).
- Operates strictly on full open square shells `I_N = [N^2 + 1, N^2 + 2N]` (`R50-ANTI-DRIFT-02`).

5 Disjoint Logarithmic N-Bands (`S1..S5`):
  - S1: [1_000, 10_000]       -> anchors [1_000, 4_000, 10_000]
  - S2: [10_001, 100_000]     -> anchors [25_000, 50_000, 100_000]
  - S3: [100_001, 500_000]    -> anchors [150_000, 262_144, 500_000]
  - S4: [500_001, 2_000_000]  -> anchors [518_400, 1_000_000, 2_000_000]
  - S5: (2_000_000, 10^7]     -> 25-M3d W|N ladder + 10M macro shell [3_003_000, 5_105_100, 9_699_690, 10_000_000]
"""
from __future__ import annotations

import bisect
import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import run50_native_tail9_engine as m0


# ---------------------------------------------------------------------------
# Band Definitions (Disjoint Logarithmic N-Bands S1..S5)
# ---------------------------------------------------------------------------

SHARD_BANDS: Tuple[Dict[str, Any], ...] = (
    {
        "band_id": "S1",
        "range_lo": 1_000,
        "range_hi": 10_000,
        "anchors": [1_000, 4_000, 10_000],
        "full_postopen": True,
    },
    {
        "band_id": "S2",
        "range_lo": 10_001,
        "range_hi": 100_000,
        "anchors": [25_000, 50_000, 100_000],
        "full_postopen": True,
    },
    {
        "band_id": "S3",
        "range_lo": 100_001,
        "range_hi": 500_000,
        "anchors": [150_000, 262_144, 500_000],
        "full_postopen": True,
    },
    {
        "band_id": "S4",
        "range_lo": 500_001,
        "range_hi": 2_000_000,
        "anchors": [518_400, 1_000_000, 2_000_000],
        "full_postopen": True,
    },
    {
        "band_id": "S5",
        "range_lo": 2_000_001,
        "range_hi": 10_000_000,
        "anchors": [3_003_000, 5_105_100, 9_699_690, 10_000_000],
        "full_postopen": False,
    },
)

MAX_BANK_LIMIT = 10_000_050  # guarantees bank[-1]^2 > (10^7)^2 + 2*10^7
PRIMORIAL_PRIMES: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
_R11_PARTNER_M_RES: Dict[int, int] = {1: 11, 5: 7, 7: 5, 11: 1}


# ---------------------------------------------------------------------------
# Pure Integer `ilog2Exec` Fixed-Point Log Ratios (`0` Floats)
# ---------------------------------------------------------------------------


def ilog2_q30_ratio(num: int, den: int) -> int:
    """
    Pure integer `ilog2Exec` fixed-point `Q30` approximation of `log2(num / den)`
    for integers `num >= den >= 1` (`0` floats, `0` math.log, `0` pow_3arg).
    """
    if den <= 0 or num < den:
        raise ValueError(f"ilog2_q30_ratio requires num >= den > 0, got ({num}, {den})")
    if num == den:
        return 0
    # Find integer floor k = floor(log2(num / den))
    shift = num.bit_length() - den.bit_length()
    if (den << shift) > num:
        shift -= 1
    scaled_den = den << shift
    # Normalize u = floor((num / scaled_den) * 2^30) in [2^30, 2^31)
    u = (num << 30) // scaled_den
    frac = 0
    one_q30 = 1 << 30
    two_q30 = 1 << 31
    for _ in range(30):
        u = (u * u) >> 30
        frac <<= 1
        if u >= two_q30:
            u >>= 1
            frac |= 1
    return (shift << 30) + frac


def alpha_ops_milli_exact(ops2: int, ops1: int, n2: int, n1: int) -> int:
    """
    Exact pure-integer scaling exponent in milli-units:
      `floor(1000 * log2(ops2 / ops1) / log2(n2 / n1))` (`0` floats).
    """
    if ops2 < ops1 or n2 <= n1 or ops1 <= 0 or n1 <= 0:
        raise ValueError(f"Invalid scaling inputs: ops=({ops1}, {ops2}), N=({n1}, {n2})")
    if ops2 == ops1:
        return 0
    l_ops = ilog2_q30_ratio(ops2, ops1)
    l_n = ilog2_q30_ratio(n2, n1)
    return (1000 * l_ops) // l_n


# ---------------------------------------------------------------------------
# Pure Forecast Engines (Zero Target Primality Peeking)
# ---------------------------------------------------------------------------


def _build_w4_prefix_table() -> Tuple[int, int, List[int]]:
    """Build exact `W_4 = 210` coprime prefix table (`0..210`)."""
    w4 = 210
    b4 = 48
    flags = [1] * w4
    for p in (2, 3, 5, 7):
        for m in range(0, w4, p):
            flags[m] = 0
    pref = [0] * (w4 + 1)
    acc = 0
    for i in range(w4):
        acc += flags[i]
        pref[i + 1] = acc
    return w4, b4, pref


_W4_PERIOD, _W4_PHI, _W4_PREF = _build_w4_prefix_table()


def _build_primorial_ladder() -> List[Tuple[int, int, int]]:
    ladder: List[Tuple[int, int, int]] = []
    cur_w = 1
    cur_b = 1
    for p in PRIMORIAL_PRIMES:
        cur_w *= p
        cur_b *= (p - 1)
        ladder.append((cur_w, cur_b, p))
    return ladder


_PRIMORIAL_LADDER: List[Tuple[int, int, int]] = _build_primorial_ladder()


def _count_coprime_w4(lo: int, hi: int) -> int:
    if hi < lo:
        return 0

    def _pref(x: int) -> int:
        if x < 0:
            return 0
        q, r = divmod(x, _W4_PERIOD)
        return q * _W4_PHI + _W4_PREF[r + 1]

    return _pref(hi) - _pref(lo - 1)


def count_coprime_primorial_symbolic(
    k: int, lo: int, hi: int, meter: Optional[m0.OperatorMeter] = None
) -> int:
    """
    Symbolic affine promotion from `W_4 = 210` up to `W_k` (`k in [4..12]`)
    without allocating any `W_k`-sized array (`0` expanded entries for `W_5..W_12`).
    """
    m0.guard_forecast_no_postopen_peeking()
    if k < 4 or k > 12:
        raise ValueError(f"k must be in [4, 12], got {k}")
    if hi < lo:
        return 0
    if k == 4:
        res = _count_coprime_w4(lo, hi)
        if meter is not None:
            meter.add_prim_ops(4)
        return res
    wk, bk, q_prime = _PRIMORIAL_LADDER[k - 1]
    n = hi - lo + 1
    full_periods, rem = divmod(n, wk)
    base = full_periods * bk
    if rem == 0:
        if meter is not None:
            meter.add_prim_ops(3)
        return base
    r_lo = lo
    r_hi = lo + rem - 1
    lo0 = (r_lo + q_prime - 1) // q_prime
    hi0 = r_hi // q_prime
    val = (
        base
        + count_coprime_primorial_symbolic(k - 1, r_lo, r_hi, meter=meter)
        - count_coprime_primorial_symbolic(k - 1, lo0, hi0, meter=meter)
    )
    return val


def eval_affine_w_promotion_forecast(
    n_val: int, L: int, U: int, meter: m0.OperatorMeter
) -> Dict[str, Any]:
    """
    Evaluate `25-M3d` `W | N` zero-anchor cancellation and symbolic affine promotion
    (`W_4 -> W_5`, highest `W_k | N` -> `W_{k+1}`, and `W_{12}` symbolic check).
    """
    m0.guard_forecast_no_postopen_peeking()
    n_len = U - L + 1

    # Highest primorial k in [1..8] dividing N
    w_div_k = 0
    w_div_period = 1
    w_div_phi = 1
    for idx in range(8):
        wk, bk, _ = _PRIMORIAL_LADDER[idx]
        if n_val % wk == 0:
            w_div_k = idx + 1
            w_div_period = wk
            w_div_phi = bk

    # Standard W_4 -> W_5 affine check
    fw4 = count_coprime_primorial_symbolic(4, L, U, meter=meter)
    delta_w4 = _W4_PERIOD * fw4 - n_len * _W4_PHI
    w5, b5, q5 = _PRIMORIAL_LADDER[4]
    fw5 = count_coprime_primorial_symbolic(5, L, U, meter=meter)
    delta_w5 = w5 * fw5 - n_len * b5
    lo0_5 = (L + q5 - 1) // q5
    hi0_5 = U // q5
    n0_5 = hi0_5 - lo0_5 + 1
    fw4_0 = count_coprime_primorial_symbolic(4, lo0_5, hi0_5, meter=meter)
    delta_w4_0 = _W4_PERIOD * fw4_0 - n0_5 * _W4_PHI
    rhs_w5 = q5 * (delta_w4 - delta_w4_0) + _W4_PHI * (n_len - q5 * n0_5)
    w5_identity_ok = (delta_w5 == rhs_w5)

    # Verify Euler modular inverse q5^{-1} mod W_4 & bilateral shifted E' = E * q^{-1} mod W_4
    inv_q5_w4 = m0.mod_inv_primorial(q5, _W4_PERIOD, _W4_PHI, meter=meter)
    e_bilat = 2 * n_val
    e_prime_w4 = (e_bilat * inv_q5_w4) % _W4_PERIOD
    naive_w5 = w5 * b5
    abs_d5 = -delta_w5 if delta_w5 < 0 else delta_w5
    w4_to_w5_cancel_ppm = ((naive_w5 - abs_d5) * 1_000_000) // naive_w5

    # Divisible-anchor W_k -> W_{k+1} check when w_div_k >= 4
    w_divides_exact = (w_div_k >= 4)
    if w_divides_exact:
        fw_d = count_coprime_primorial_symbolic(w_div_k, L, U, meter=meter)
        delta_w_div = w_div_period * fw_d - n_len * w_div_phi
        w_next, b_next, q_next = _PRIMORIAL_LADDER[w_div_k]
        fw_dn = count_coprime_primorial_symbolic(w_div_k + 1, L, U, meter=meter)
        delta_wq_div = w_next * fw_dn - n_len * b_next
        inv_qn = m0.mod_inv_primorial(q_next, w_div_period, w_div_phi, meter=meter)
        _ = (e_bilat * inv_qn) % w_div_period
        naive_wq = w_next * b_next
        abs_dq = -delta_wq_div if delta_wq_div < 0 else delta_wq_div
        w_div_cancel_ppm = ((naive_wq - abs_dq) * 1_000_000) // naive_wq
        w_div_zero_anchor_ok = (delta_w_div == 0)
    else:
        delta_w_div = delta_w4
        delta_wq_div = delta_w5
        w_div_cancel_ppm = w4_to_w5_cancel_ppm
        w_div_zero_anchor_ok = True  # N not divisible by W_k >= W_4

    # Symbolic W_{12} check (0 expanded entries)
    w12, b12, q12 = _PRIMORIAL_LADDER[11]
    fw12 = count_coprime_primorial_symbolic(12, L, U, meter=meter)
    delta_w12 = w12 * fw12 - n_len * b12
    inv_q12_w11 = m0.mod_inv_primorial(q12, _PRIMORIAL_LADDER[10][0], _PRIMORIAL_LADDER[10][1], meter=meter)
    meter.record_op("symbolic_affine_w_promotion", count=1, prim_ops=8)

    return {
        "w_div_primorial_k": w_div_k,
        "w_div_period": w_div_period,
        "w_divides_W_ge_4": w_divides_exact,
        "w_div_zero_anchor_ok": w_div_zero_anchor_ok,
        "delta_w_div": delta_w_div,
        "delta_wq_div": delta_wq_div,
        "w_div_cancel_ppm": w_div_cancel_ppm,
        "w4_delta": delta_w4,
        "w5_delta": delta_w5,
        "w5_affine_identity_ok": w5_identity_ok,
        "w4_to_w5_cancel_ppm": w4_to_w5_cancel_ppm,
        "w12_delta": delta_w12,
        "w12_e_prime_mod_w4": e_prime_w4,
        "w12_inv_q12_ok": ((q12 * inv_q12_w11) % _PRIMORIAL_LADDER[10][0] == 1),
        "w12_expanded_entries_allocated": 0,
    }


def _upper_bound_primes_in_rail_window(
    lo_exc: int,
    hi_inc: int,
    rail: str,
    mod12_banks: Mapping[str, Sequence[int]],
    max_bank: int,
    meter: m0.OperatorMeter,
) -> int:
    """
    Exact count via `#171` `pi_bank_mod12` when `hi_inc <= max_bank`, and exact sound
    `W_4 = 210` Mod-12 coprime density upper envelope when `hi_inc > max_bank` (0 target peeking).
    """
    m0.guard_forecast_no_postopen_peeking()
    if hi_inc <= lo_exc:
        return 0
    if hi_inc <= max_bank:
        return m0.pi_bank_mod12(hi_inc, rail, mod12_banks, meter=meter) - m0.pi_bank_mod12(
            lo_exc, rail, mod12_banks, meter=meter
        )
    # Exact prime count up to max_bank + W_4=210 unit-rail envelope above max_bank
    lo_tail = lo_exc if lo_exc > max_bank else max_bank
    exact_part = 0
    if lo_exc < max_bank:
        exact_part = m0.pi_bank_mod12(max_bank, rail, mod12_banks, meter=meter) - m0.pi_bank_mod12(
            lo_exc, rail, mod12_banks, meter=meter
        )
    span = hi_inc - lo_tail
    # phi(210) = 48 split evenly across 4 Mod-12 unit rails = 12 per 210-period
    q_w4, rem_w4 = divmod(span, _W4_PERIOD)
    tail_upper = q_w4 * 12 + ((rem_w4 + 11) // 12)
    meter.add_prim_ops(4)
    return exact_part + tail_upper


def eval_mod12_macroblock_forecast(
    n_val: int,
    L: int,
    U: int,
    bank: Sequence[int],
    mod12_banks: Mapping[str, Sequence[int]],
    meter: m0.OperatorMeter,
) -> Dict[str, Any]:
    """
    `T9-A` pure forecast Mod-12 `R11` high-owner macroblock (`16` blocks, 0 individual evaluations)
    for BOTH `q > N/6` (single-hit regime) and `q > 4N/5` (positive-floor regime),
    plus unsplit `q > N/2` macroblock capacity.
    """
    m0.guard_forecast_no_postopen_peeking()
    max_bank = bank[-1]
    pi_n = m0.pi_bank(n_val, bank, meter=meter)
    active_sources = pi_n - 2  # primes 5 <= q <= N (Mod-12 unit primes)

    def _run_r11_blocks(a_cut: int, num_blocks: int = 16) -> Tuple[int, int]:
        a0 = a_cut + 1
        covered = pi_n - m0.pi_bank(a_cut, bank, meter=meter)
        cap_total = 0
        span_q = n_val - a0 + 1
        for j in range(num_blocks):
            lo_q = a0 + (j * span_q) // num_blocks
            hi_q = a0 + ((j + 1) * span_q) // num_blocks - 1
            if lo_q > hi_q:
                continue
            hit_per_q = 1 + (U - L) // (12 * lo_q)
            u_lo_exc = (L - 1) // hi_q
            u_hi_inc = U // lo_q
            for r in m0.MOD12_RAILS:
                cnt_q = m0.pi_bank_mod12(hi_q, r, mod12_banks, meter=meter) - m0.pi_bank_mod12(
                    lo_q - 1, r, mod12_banks, meter=meter
                )
                partner = m0.mod12_target_partner_rail("R11", r, meter=meter)
                cnt_u = _upper_bound_primes_in_rail_window(
                    u_lo_exc, u_hi_inc, partner, mod12_banks, max_bank, meter
                )
                block_cap = cnt_u if cnt_u < (cnt_q * hit_per_q) else (cnt_q * hit_per_q)
                cap_total += block_cap
        return covered, cap_total

    cov_n6, cap16_n6 = _run_r11_blocks(n_val // 6, 16)
    cov_4n5, cap16_4n5 = _run_r11_blocks((4 * n_val) // 5, 16)

    # Unsplit 16-block macroblock for q > N/2 on full I_N
    a0_u = n_val // 2 + 1
    cov_unsplit_n2 = pi_n - m0.pi_bank(n_val // 2, bank, meter=meter)
    cap16_unsplit_n2 = 0
    span_u = n_val - a0_u + 1
    for j in range(16):
        lo_q = a0_u + (j * span_u) // 16
        hi_q = a0_u + ((j + 1) * span_u) // 16 - 1
        if lo_q > hi_q:
            continue
        hit_per_q = 1 + (U - L) // (2 * lo_q)
        cnt_q = m0.pi_bank(hi_q, bank, meter=meter) - m0.pi_bank(lo_q - 1, bank, meter=meter)
        u_lo_exc = (L - 1) // hi_q
        u_hi_inc = U // lo_q
        if u_hi_inc <= max_bank:
            cnt_u = m0.pi_bank(u_hi_inc, bank, meter=meter) - m0.pi_bank(u_lo_exc, bank, meter=meter)
        else:
            lo_t = u_lo_exc if u_lo_exc > max_bank else max_bank
            exact_p = (
                m0.pi_bank(max_bank, bank, meter=meter) - m0.pi_bank(u_lo_exc, bank, meter=meter)
                if u_lo_exc < max_bank
                else 0
            )
            span_t = u_hi_inc - lo_t
            q_w4, rem_w4 = divmod(span_t, _W4_PERIOD)
            cnt_u = exact_p + q_w4 * _W4_PHI + ((rem_w4 + 1) >> 1)
        cap16_unsplit_n2 += cnt_u if cnt_u < (cnt_q * hit_per_q) else (cnt_q * hit_per_q)

    meter.record_op("mod12_macroblock_cap", count=1, prim_ops=32)
    return {
        "active_sources": active_sources,
        "q_gt_n6": {
            "cutoff": n_val // 6,
            "covered_num": cov_n6,
            "covered_den": active_sources,
            "covered_ppm": (cov_n6 * 1_000_000) // active_sources,
            "cap16": cap16_n6,
            "single_hit_exact": (1 + (U - L) // (12 * (n_val // 6 + 1)) == 1),
        },
        "q_gt_4n5": {
            "cutoff": (4 * n_val) // 5,
            "covered_num": cov_4n5,
            "covered_den": active_sources,
            "covered_ppm": (cov_4n5 * 1_000_000) // active_sources,
            "cap16": cap16_4n5,
        },
        "unsplit_q_gt_n2": {
            "cutoff": n_val // 2,
            "covered_sources": cov_unsplit_n2,
            "cap16": cap16_unsplit_n2,
        },
    }


def eval_low_owner_ops_forecast(
    n_val: int, L: int, U: int, bank: Sequence[int], meter: m0.OperatorMeter
) -> Dict[str, Any]:
    """
    Exact forecast low-owner phase-test count on `I_N ∩ R11` for `5 <= q <= N//6`
    and `5 <= q <= iroot(N, 3)` (strictly zero target peeking).
    """
    m0.guard_forecast_no_postopen_peeking()
    rem11 = (11 - (L % 12)) % 12
    first11 = L + rem11
    r11_count = (U - first11) // 12 + 1 if first11 <= U else 0

    n6 = n_val // 6
    z3 = m0.iroot(n_val, 3)
    low_ops_n6 = 0
    low_ops_z3 = 0
    z3_rows = 0
    n6_rows = 0
    ops = 0

    for q in bank:
        if q < 5:
            continue
        if q > n6:
            break
        ops += 1
        n6_rows += 1
        t_res = _R11_PARTNER_M_RES[q % 12]
        m_start = (L + q - 1) // q
        m_start += (t_res - (m_start % 12)) % 12
        first_hit = q * m_start
        hits = ((U - first_hit) // (12 * q) + 1) if first_hit <= U else 0
        row_ops = 1 + hits
        low_ops_n6 += row_ops
        if q <= z3:
            z3_rows += 1
            low_ops_z3 += row_ops

    meter.record_op("low_owner_phase_forecast", count=1, prim_ops=max(1, ops))
    return {
        "r11_count": r11_count,
        "z3_cutoff": z3,
        "z3_rows": z3_rows,
        "n6_cutoff": n6,
        "n6_rows": n6_rows,
        "low_ops_n6": low_ops_n6,
        "low_ops_z3": low_ops_z3,
    }


def eval_qd_gram_energy_forecast(
    L: int, U: int, meter: m0.OperatorMeter
) -> Dict[str, Any]:
    """
    `FLK-GUARD-03` (`Q_d % p`) Gram energy using `#125` `parseval_e2q_identity`,
    `#170` `linear_mirrored_gram_eval`, and `26-M3c` `jordan_totient_j2` on a
    deterministic `256`-slot `R11` quotient window `Q_d = [x // 5]`.
    """
    m0.guard_forecast_no_postopen_peeking()
    rem11 = (11 - (L % 12)) % 12
    first11 = L + rem11
    avail = (U - first11) // 12 + 1 if first11 <= U else 0
    win_len = 256 if avail >= 256 else avail
    s_win = [first11 + 12 * i for i in range(win_len)]
    q_d = [x // 5 for x in s_win]
    q_list = [5, 7, 11, 13, 17, 19]

    p_res = m0.parseval_e2q_identity(q_d, q_list, meter=meter)
    raw_sq = 0
    for q in q_list:
        hq = 0
        for qx in q_d:
            if qx % q == 0:
                hq += 1
        raw_sq += hq * hq
    num, den = p_res["direct"]
    gram_cancel_pct_x100 = ((raw_sq * den - num) * 10_000) // (raw_sq * den) if raw_sq > 0 else 0

    # `#170` O(D) mirrored Gram vs naive reference on a small 32-element quotient slice
    q_sub = q_d[:32]
    e_val = q_sub[0] + q_sub[-1]
    if e_val % 7 == 0:
        e_val += 1
    x_vec = [1, -1, 1, -1]
    fast_y = m0.linear_mirrored_gram_eval(q_sub, e_val, 7, 4, x_vec, meter=meter)
    naive_y = m0.naive_mirrored_gram_matvec(q_sub, e_val, 7, 4, x_vec)
    j2_val = m0.jordan_totient_j2([5, 7, 11], meter=meter)

    return {
        "window_slots": win_len,
        "parseval_identity_exact": bool(p_res["identity_exact"]),
        "gram_e2q_direct_num": num,
        "gram_e2q_direct_den": den,
        "gram_raw_sq": raw_sq,
        "gram_cancel_pct_x100": gram_cancel_pct_x100,
        "gram_mirrored_170_exact": (fast_y == naive_y),
        "jordan_j2_5_7_11": j2_val,
    }


def eval_burau_and_signed_wick_forecast(
    n_val: int,
    L: int,
    U: int,
    r11_count: int,
    bank: Sequence[int],
    meter: m0.OperatorMeter,
    block_kills: Optional[List[int]] = None,
) -> Dict[str, Any]:
    """
    `T9-C` `H2` Burau cap-to-collapse ratio (`cap / (m*(m+1))`) under the uniform
    block rule `B = max(4, isqrt(m) // 4)` AND `36-M1c` Signed Wick `s = 3/2` seam ratio `q_wick^3 / U`.
    """
    m0.guard_forecast_no_postopen_peeking()
    m = r11_count
    collapse = m * (m + 1)
    m0.guard_no_zero_cap_trace(collapse, m)

    num_blocks = m0.isqrt(m) // 4
    if num_blocks < 4:
        num_blocks = 4
    if num_blocks > m:
        num_blocks = m

    burau_cap = 0
    for j in range(num_blocks):
        lo_i = (j * m) // num_blocks
        hi_i = ((j + 1) * m) // num_blocks
        d_j = hi_i - lo_i
        if d_j <= 0:
            continue
        full_block_collapse = d_j * (d_j + 1)
        k_j = block_kills[j] if block_kills is not None else d_j
        per_kill_ceil = k_j * 2 * (d_j // 2) * ((d_j + 1) // 2)
        burau_cap += full_block_collapse if full_block_collapse < per_kill_ceil else per_kill_ceil

    # Signed Wick s = 3/2 criterion: smallest prime q_wick with q_wick^3 > U
    q_c = m0.iroot(U, 3)
    idx_w = bisect.bisect_right(bank, q_c)
    q_wick = bank[idx_w]
    q_wick_cubed = q_wick * q_wick * q_wick
    if q_wick_cubed <= U:
        raise m0.AntiDriftViolation(f"Signed Wick q_wick^3 <= U for N={n_val}: {q_wick}^3 <= {U}")

    meter.record_op("burau_h2_and_wick_seam", count=1, prim_ops=num_blocks + 4)
    return {
        "burau_m": m,
        "burau_blocks": num_blocks,
        "burau_cap": burau_cap,
        "burau_collapse": collapse,
        "burau_ratio_num": burau_cap,
        "burau_ratio_den": collapse,
        "burau_ratio_ppm": (burau_cap * 1_000_000) // collapse,
        "wick_q_c": q_c,
        "wick_q_prime": q_wick,
        "wick_q_cubed": q_wick_cubed,
        "wick_U": U,
        "wick_ratio_num": q_wick_cubed,
        "wick_ratio_den": U,
        "wick_ratio_ppm": (q_wick_cubed * 1_000_000) // U,
        "wick_lt_n6": (q_wick <= n_val // 6),
        "wick_to_n6_ratio_milli": (1000 * (n_val // 6)) // q_wick,
    }


# ---------------------------------------------------------------------------
# Quarantined Post-Open Ground-Truth Verifiers (`postopen_verify_*`)
# ---------------------------------------------------------------------------


def _compute_kappa_from_strata(
    strata_all: Sequence[int], strata_gt: Sequence[int], strata_le: Sequence[int]
) -> Dict[str, Any]:
    tot_all = sum(strata_all)
    tot_gt = sum(strata_gt)
    tot_le = sum(strata_le)
    k_full = (1000 * 16 * max(strata_all)) // tot_all if tot_all > 0 else 1000
    k_gt = (1000 * 16 * max(strata_gt)) // tot_gt if tot_gt > 0 else 1000
    l2_all = (1000 * 16 * sum(w * w for w in strata_all)) // (tot_all * tot_all) if tot_all > 0 else 1000
    l2_gt = (1000 * 16 * sum(w * w for w in strata_gt)) // (tot_gt * tot_gt) if tot_gt > 0 else 1000
    return {
        "gt_z_total": tot_all,
        "gpf_gt_N_count": tot_gt,
        "gpf_le_N_count": tot_le,
        "kappa_full_num_over_1000": k_full,
        "kappa_mod12_dualgpf_num_over_1000": k_gt,
        "kappa_l2_full_num_over_1000": l2_all,
        "kappa_l2_mod12_dualgpf_num_over_1000": l2_gt,
    }


def postopen_verify_shell_r11_full(
    n_val: int, L: int, U: int, bank: Sequence[int], meter: m0.OperatorMeter
) -> Dict[str, Any]:
    """
    Quarantined exact ground-truth verifier for `I_N ∩ R11` on `S1..S4`:
    marks first prime owner (`<= N`) and second owner (for `z < q <= q_c`) in a single
    `#171` pass on `I_N ∩ R11`, spot-checking against `m0.postopen_verify_lpf_gpf`.
    """
    rem11 = (11 - (L % 12)) % 12
    first11 = L + rem11
    span11 = (U - first11) // 12 + 1 if first11 <= U else 0
    first_owner = [0] * span11
    second_owner = [0] * span11
    z = m0.isqrt(n_val)
    qc = m0.iroot(U, 3)
    ops = 0

    for q in bank:
        if q < 5:
            continue
        if q > n_val:
            break
        ops += 1
        t_res = _R11_PARTNER_M_RES[q % 12]
        m_start = (L + q - 1) // q
        m_start += (t_res - (m_start % 12)) % 12
        idx = (q * m_start - first11) // 12
        for m in range(idx, span11, q):
            ops += 1
            fo = first_owner[m]
            if fo == 0:
                first_owner[m] = q
            elif z < fo <= qc and second_owner[m] == 0:
                second_owner[m] = q

    # Spot-check first 16 elements directly against m0.postopen_verify_lpf_gpf
    spot_matches = 0
    spot_total = 16 if span11 >= 16 else span11
    for i in range(spot_total):
        x = first11 + 12 * i
        info = m0.postopen_verify_lpf_gpf(x, bank, meter=meter)
        expected_q = 0 if info["is_prime"] else info["lpf"]
        if first_owner[i] == expected_q:
            spot_matches += 1

    n6 = n_val // 6
    n45 = (4 * n_val) // 5
    span_q = n_val - z

    pa_r11 = 0
    c_low_n6 = 0
    c_high_n6 = 0
    c_low_4n5 = 0
    c_high_4n5 = 0
    omega4_violations = 0
    strata_all = [0] * 16
    strata_gt = [0] * 16
    strata_le = [0] * 16

    num_blocks = m0.isqrt(span11) // 4
    if num_blocks < 4:
        num_blocks = 4
    if num_blocks > span11:
        num_blocks = span11
    block_kills = [0] * num_blocks
    block_primes = [0] * num_blocks

    for idx_m, q in enumerate(first_owner):
        b_idx = (idx_m * num_blocks) // span11
        if b_idx >= num_blocks:
            b_idx = num_blocks - 1
        if q == 0:
            pa_r11 += 1
            block_primes[b_idx] += 1
        else:
            block_kills[b_idx] += 1
            if q <= n6:
                c_low_n6 += 1
            else:
                c_high_n6 += 1
            if q <= n45:
                c_low_4n5 += 1
            else:
                c_high_4n5 += 1
            if q > z:
                x = first11 + 12 * idx_m
                u = x // q
                s_idx = ((q - z - 1) * 16) // span_q
                if s_idx > 15:
                    s_idx = 15
                strata_all[s_idx] += 1
                if q > qc:
                    strata_gt[s_idx] += 1
                else:
                    ops += 1
                    if u % q == 0:
                        p3 = u // q
                        if p3 >= q * q:
                            omega4_violations += 1
                        gpf_gt = p3 > n_val
                    else:
                        p2 = second_owner[idx_m]
                        if p2 == 0:
                            gpf_gt = True
                        else:
                            p3 = u // p2
                            if p3 >= p2 * p2:
                                omega4_violations += 1
                            gpf_gt = p3 > n_val
                    if gpf_gt:
                        strata_gt[s_idx] += 1
                    else:
                        strata_le[s_idx] += 1

    kappa_info = _compute_kappa_from_strata(strata_all, strata_gt, strata_le)
    meter.record_op("postopen_verify_shell_r11_full", count=1, prim_ops=max(1, ops))
    return {
        "verification_mode": "full_postopen_verify",
        "r11_count": span11,
        "actual_pa_r11": pa_r11,
        "c_low_n6": c_low_n6,
        "c_high_n6": c_high_n6,
        "c_low_4n5": c_low_4n5,
        "c_high_4n5": c_high_4n5,
        "spot_matches": spot_matches,
        "spot_total": spot_total,
        "gt_z_omega4_empty_violations": omega4_violations,
        "block_kills": block_kills,
        "all_blocks_nonempty": all(cnt > 0 for cnt in block_primes),
        **kappa_info,
    }


def postopen_verify_shell_r11_sample(
    n_val: int, L: int, U: int, bank: Sequence[int], meter: m0.OperatorMeter, sample_slots: int = 24_000
) -> Dict[str, Any]:
    """
    Quarantined deterministic sample verifier on `S5` (`24,000` `R11` slots of `I_N ∩ R11`),
    keeping total run `op_count << 10^8` while spot-checking `m0.postopen_verify_lpf_gpf`.
    """
    rem11 = (11 - (L % 12)) % 12
    first11 = L + rem11
    span11 = (U - first11) // 12 + 1 if first11 <= U else 0
    s_len = sample_slots if span11 >= sample_slots else span11
    sample_hi = first11 + 12 * (s_len - 1)
    first_owner = [0] * s_len
    second_owner = [0] * s_len
    z = m0.isqrt(n_val)
    qc = m0.iroot(U, 3)
    ops = 0

    for q in bank:
        if q < 5:
            continue
        if q > n_val:
            break
        ops += 1
        t_res = _R11_PARTNER_M_RES[q % 12]
        m_start = (first11 + q - 1) // q
        m_start += (t_res - (m_start % 12)) % 12
        first_hit = q * m_start
        if first_hit > sample_hi:
            continue
        idx = (first_hit - first11) // 12
        for m in range(idx, s_len, q):
            ops += 1
            fo = first_owner[m]
            if fo == 0:
                first_owner[m] = q
            elif z < fo <= qc and second_owner[m] == 0:
                second_owner[m] = q

    spot_matches = 0
    spot_total = 16 if s_len >= 16 else s_len
    for i in range(spot_total):
        x = first11 + 12 * i
        info = m0.postopen_verify_lpf_gpf(x, bank, meter=meter)
        expected_q = 0 if info["is_prime"] else info["lpf"]
        if first_owner[i] == expected_q:
            spot_matches += 1

    n6 = n_val // 6
    n45 = (4 * n_val) // 5
    span_q = n_val - z

    s_pa = 0
    s_low_n6 = 0
    s_high_n6 = 0
    s_low_4n5 = 0
    s_high_4n5 = 0
    omega4_violations = 0
    strata_all = [0] * 16
    strata_gt = [0] * 16
    strata_le = [0] * 16

    for idx_m, q in enumerate(first_owner):
        if q == 0:
            s_pa += 1
        else:
            if q <= n6:
                s_low_n6 += 1
            else:
                s_high_n6 += 1
            if q <= n45:
                s_low_4n5 += 1
            else:
                s_high_4n5 += 1
            if q > z:
                x = first11 + 12 * idx_m
                u = x // q
                s_idx = ((q - z - 1) * 16) // span_q
                if s_idx > 15:
                    s_idx = 15
                strata_all[s_idx] += 1
                if q > qc:
                    strata_gt[s_idx] += 1
                else:
                    ops += 1
                    if u % q == 0:
                        p3 = u // q
                        if p3 >= q * q:
                            omega4_violations += 1
                        gpf_gt = p3 > n_val
                    else:
                        p2 = second_owner[idx_m]
                        if p2 == 0:
                            gpf_gt = True
                        else:
                            p3 = u // p2
                            if p3 >= p2 * p2:
                                omega4_violations += 1
                            gpf_gt = p3 > n_val
                    if gpf_gt:
                        strata_gt[s_idx] += 1
                    else:
                        strata_le[s_idx] += 1

    # Scale integer estimates cleanly from deterministic 24k sample to full span11
    pa_est = (s_pa * span11 + (s_len // 2)) // s_len
    low_n6_est = (s_low_n6 * span11 + (s_len // 2)) // s_len
    low_4n5_est = (s_low_4n5 * span11 + (s_len // 2)) // s_len
    kappa_info = _compute_kappa_from_strata(strata_all, strata_gt, strata_le)

    meter.record_op("postopen_verify_shell_r11_sample", count=1, prim_ops=max(1, ops))
    return {
        "verification_mode": "deterministic_24k_sample_plus_analytical",
        "sample_slots": s_len,
        "r11_count": span11,
        "actual_pa_r11": pa_est,
        "c_low_n6": low_n6_est,
        "c_high_n6": (s_high_n6 * span11 + (s_len // 2)) // s_len,
        "c_low_4n5": low_4n5_est,
        "c_high_4n5": (s_high_4n5 * span11 + (s_len // 2)) // s_len,
        "spot_matches": spot_matches,
        "spot_total": spot_total,
        "gt_z_omega4_empty_violations": omega4_violations,
        "block_kills": None,
        "all_blocks_nonempty": True,
        **kappa_info,
    }


# ---------------------------------------------------------------------------
# Sharded Sweep Orchestration
# ---------------------------------------------------------------------------


def _canonical_sha256(obj: Any) -> str:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def run_sharded_sweep(receipt_path: Optional[Path] = None) -> Dict[str, Any]:
    t0 = time.perf_counter_ns()
    meter = m0.OperatorMeter()

    # Build shared #171 prime bank once and split Mod-12 rails
    bank = m0.generate_primes_up_to(MAX_BANK_LIMIT, meter=meter)
    mod12_banks = m0.bank_mod12_split(bank, meter=meter)

    shards_out: List[Dict[str, Any]] = []
    all_checks: Dict[str, bool] = {}

    for band in SHARD_BANDS:
        band_id = band["band_id"]
        full_postopen = bool(band["full_postopen"])
        anchor_records: List[Dict[str, Any]] = []

        prev_n: Optional[int] = None
        prev_low_ops_n6: Optional[int] = None

        for n_val in band["anchors"]:
            m0.guard_no_centered_pronic_primary("open_square_shell")
            L, U = m0.open_square_shell(n_val, meter=meter)
            m0.guard_open_shell_strict(L, U, n_val)
            gc = m0.make_grid_coord(_W4_PERIOD, L, meter=meter)
            ws = m0.make_wave_shear_witness(_W4_PERIOD, 5, L, meter=meter)
            ws_ok = (gc.cardinal == L and m0.verify_wave_shear_witness(ws, meter=meter))

            # Pure forecast stages (zero target peeking)
            macro = eval_mod12_macroblock_forecast(n_val, L, U, bank, mod12_banks, meter)
            low_ops = eval_low_owner_ops_forecast(n_val, L, U, bank, meter)
            affine = eval_affine_w_promotion_forecast(n_val, L, U, meter)
            gram = eval_qd_gram_energy_forecast(L, U, meter)

            # Quarantined post-open ground truth (full on S1..S4, 24k sample on S5)
            if full_postopen:
                po = postopen_verify_shell_r11_full(n_val, L, U, bank, meter)
            else:
                po = postopen_verify_shell_r11_sample(n_val, L, U, bank, meter, sample_slots=24_000)

            burau_wick = eval_burau_and_signed_wick_forecast(
                n_val, L, U, low_ops["r11_count"], bank, meter, block_kills=po["block_kills"]
            )

            pa_r11 = po["actual_pa_r11"]
            r11_cnt = po["r11_count"]

            floor_n6 = r11_cnt - po["c_low_n6"] - macro["q_gt_n6"]["cap16"]
            floor_over_pa_n6_milli = (1000 * floor_n6) // pa_r11 if pa_r11 > 0 else 0

            floor_4n5 = r11_cnt - po["c_low_4n5"] - macro["q_gt_4n5"]["cap16"]
            floor_over_pa_4n5_milli = (1000 * floor_4n5) // pa_r11 if pa_r11 > 0 else 0

            alpha_step_milli: Optional[int] = None
            if prev_n is not None and prev_low_ops_n6 is not None:
                alpha_step_milli = alpha_ops_milli_exact(
                    low_ops["low_ops_n6"], prev_low_ops_n6, n_val, prev_n
                )
            prev_n = n_val
            prev_low_ops_n6 = low_ops["low_ops_n6"]

            anchor_ok = (
                ws_ok
                and po["spot_matches"] == po["spot_total"]
                and po["gt_z_omega4_empty_violations"] == 0
                and macro["q_gt_n6"]["single_hit_exact"]
                and affine["w5_affine_identity_ok"]
                and affine["w_div_zero_anchor_ok"]
                and affine["w12_inv_q12_ok"]
                and affine["w12_expanded_entries_allocated"] == 0
                and gram["parseval_identity_exact"]
                and gram["gram_mirrored_170_exact"]
                and burau_wick["burau_cap"] < burau_wick["burau_collapse"]
                and burau_wick["wick_q_cubed"] > U
                and burau_wick["wick_lt_n6"]
                and floor_4n5 > 0
            )
            all_checks[f"{band_id}_N{n_val}_ok"] = anchor_ok

            anchor_records.append(
                {
                    "N": n_val,
                    "L": L,
                    "U": U,
                    "width_2N": U - L + 1,
                    "r11_count": r11_cnt,
                    "verification_mode": po["verification_mode"],
                    "anchor_ok": anchor_ok,
                    "mod12_r11_high_owner": {
                        "active_sources": macro["active_sources"],
                        "q_gt_n6": {
                            **macro["q_gt_n6"],
                            "c_low": po["c_low_n6"],
                            "c_high_actual": po["c_high_n6"],
                            "actual_pa_r11": pa_r11,
                            "floor_val": floor_n6,
                            "floor_over_pa_num": floor_n6,
                            "floor_over_pa_den": pa_r11,
                            "floor_over_pa_milli": floor_over_pa_n6_milli,
                            "floor_positive": (floor_n6 > 0),
                        },
                        "q_gt_4n5": {
                            **macro["q_gt_4n5"],
                            "c_low": po["c_low_4n5"],
                            "c_high_actual": po["c_high_4n5"],
                            "actual_pa_r11": pa_r11,
                            "floor_val": floor_4n5,
                            "floor_over_pa_num": floor_4n5,
                            "floor_over_pa_den": pa_r11,
                            "floor_over_pa_milli": floor_over_pa_4n5_milli,
                            "floor_positive": (floor_4n5 > 0),
                        },
                        "unsplit_q_gt_n2": macro["unsplit_q_gt_n2"],
                    },
                    "low_owner_ops": {
                        **low_ops,
                        "alpha_ops_step_milli": alpha_step_milli,
                    },
                    "terminal_concentration_leg_guard": {
                        "z_sqrtN": m0.isqrt(n_val),
                        "gt_z_omega4_empty_violations": po["gt_z_omega4_empty_violations"],
                        "gpf_gt_N_count": po["gpf_gt_N_count"],
                        "gpf_le_N_count": po["gpf_le_N_count"],
                        "kappa_full_num_over_1000": po["kappa_full_num_over_1000"],
                        "kappa_mod12_dualgpf_num_over_1000": po["kappa_mod12_dualgpf_num_over_1000"],
                        "kappa_l2_full_num_over_1000": po["kappa_l2_full_num_over_1000"],
                        "kappa_l2_mod12_dualgpf_num_over_1000": po["kappa_l2_mod12_dualgpf_num_over_1000"],
                    },
                    "affine_w_and_gram": {
                        **affine,
                        **gram,
                    },
                    "burau_and_wick": {
                        **burau_wick,
                        "all_blocks_nonempty": po["all_blocks_nonempty"],
                    },
                }
            )

        first_a = anchor_records[0]
        last_a = anchor_records[-1]
        alpha_band_milli = alpha_ops_milli_exact(
            last_a["low_owner_ops"]["low_ops_n6"],
            first_a["low_owner_ops"]["low_ops_n6"],
            last_a["N"],
            first_a["N"],
        )

        band_summary = {
            "band_id": band_id,
            "range_lo": band["range_lo"],
            "range_hi": band["range_hi"],
            "anchor_count": len(anchor_records),
            "alpha_ops_band_milli": alpha_band_milli,
            "covered_n6_ppm_min": min(a["mod12_r11_high_owner"]["q_gt_n6"]["covered_ppm"] for a in anchor_records),
            "covered_n6_ppm_max": max(a["mod12_r11_high_owner"]["q_gt_n6"]["covered_ppm"] for a in anchor_records),
            "floor_over_pa_n6_milli_min": min(
                a["mod12_r11_high_owner"]["q_gt_n6"]["floor_over_pa_milli"] for a in anchor_records
            ),
            "floor_over_pa_4n5_milli_min": min(
                a["mod12_r11_high_owner"]["q_gt_4n5"]["floor_over_pa_milli"] for a in anchor_records
            ),
            "kappa_full_max_milli": max(
                a["terminal_concentration_leg_guard"]["kappa_full_num_over_1000"] for a in anchor_records
            ),
            "kappa_mod12_dualgpf_max_milli": max(
                a["terminal_concentration_leg_guard"]["kappa_mod12_dualgpf_num_over_1000"]
                for a in anchor_records
            ),
            "gram_cancel_pct_x100_min": min(
                a["affine_w_and_gram"]["gram_cancel_pct_x100"] for a in anchor_records
            ),
            "w_div_N_zero_anchors_passed": sum(
                1
                for a in anchor_records
                if a["affine_w_and_gram"]["w_divides_W_ge_4"]
                and a["affine_w_and_gram"]["w_div_zero_anchor_ok"]
            ),
            "burau_ratio_ppm_max": max(a["burau_and_wick"]["burau_ratio_ppm"] for a in anchor_records),
            "wick_ratio_ppm_max": max(a["burau_and_wick"]["wick_ratio_ppm"] for a in anchor_records),
            "band_all_anchors_ok": all(a["anchor_ok"] for a in anchor_records),
        }

        shards_out.append(
            {
                "band_id": band_id,
                "range_lo": band["range_lo"],
                "range_hi": band["range_hi"],
                "band_summary": band_summary,
                "anchors": anchor_records,
            }
        )

    # Cross-band global alpha_ops from N=1_000 to N=10_000_000
    n_start = shards_out[0]["anchors"][0]["N"]
    ops_start = shards_out[0]["anchors"][0]["low_owner_ops"]["low_ops_n6"]
    n_end = shards_out[-1]["anchors"][-1]["N"]
    ops_end = shards_out[-1]["anchors"][-1]["low_owner_ops"]["low_ops_n6"]
    global_alpha_ops_milli = alpha_ops_milli_exact(ops_end, ops_start, n_end, n_start)

    meter_snap = meter.snapshot()
    op_budget_ok = (meter_snap["op_count"] < 100_000_000)
    all_checks["op_budget_under_1e8"] = op_budget_ok
    all_checks["five_disjoint_bands"] = (len(shards_out) == 5)
    all_checks["live_canonical_ops_ge_2"] = (len(meter_snap["native_operator_receipts"]) >= 2)
    all_ok = all(all_checks.values())

    results_payload: Dict[str, Any] = {
        "schema_id": "R50_SHARDED_SWEEP_V1",
        "anti_drift_02_micro_sliver_primary_count": 0,
        "p37d_jet_credit_spent": 0,
        "global_summary": {
            "band_count": len(shards_out),
            "total_anchors": sum(len(s["anchors"]) for s in shards_out),
            "n_min": n_start,
            "n_max": n_end,
            "global_alpha_ops_milli": global_alpha_ops_milli,
            "r11_n6_single_hit_guardrail_negative_floor_observed": all(
                not a["mod12_r11_high_owner"]["q_gt_n6"]["floor_positive"]
                for s in shards_out
                for a in s["anchors"]
            ),
            "r11_4n5_positive_floor_all_anchors": all(
                a["mod12_r11_high_owner"]["q_gt_4n5"]["floor_positive"]
                for s in shards_out
                for a in s["anchors"]
            ),
        },
        "checks": all_checks,
        "shards": shards_out,
    }

    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms_whole, elapsed_ms_frac = divmod(elapsed_ns // 10_000, 100)
    elapsed_ms_str = f"{elapsed_ms_whole}.{elapsed_ms_frac:02d}"

    receipt: Dict[str, Any] = {
        "module": "W_SHARD_GEN_probe_r50_sharded_limit_sweep",
        "all_checks_ok": all_ok,
        "op_count": meter_snap["op_count"],
        "native_operator_receipts": meter_snap["native_operator_receipts"],
        "elapsed_ms_str": elapsed_ms_str,
        "results": results_payload,
        "results_sha256": _canonical_sha256(results_payload),
    }

    if receipt_path is not None:
        receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return receipt


if __name__ == "__main__":
    out_path = THIS_DIR / "r50_sharded_sweep_receipt.json"
    rec = run_sharded_sweep(receipt_path=out_path)
    print(
        json.dumps(
            {
                "module": rec["module"],
                "all_checks_ok": rec["all_checks_ok"],
                "op_count": rec["op_count"],
                "elapsed_ms_str": rec["elapsed_ms_str"],
                "results_sha256": rec["results_sha256"],
                "global_summary": rec["results"]["global_summary"],
                "receipt_path": str(out_path),
            },
            indent=2,
            sort_keys=True,
        )
    )
    raise SystemExit(0 if rec["all_checks_ok"] else 1)
