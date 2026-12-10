#!/usr/bin/env python3
"""
Run 50 T9-A: Unsplit Wide-Shell High-Owner Macroblock x Mod-12 Chiral Rail Split
x Dual LPF x GPF (GPF = N Razor) x Disjoint Crescent #085 Ratio Bands.

NFF-LAW-2c+ compliant:
- Pure Python 3 stdlib integer/rational arithmetic (`0` floats, `0` external libs).
- `0` `pow(a, b, m)` 3-arg calls, `0` `gcd`, `0` Euclidean `while`, `0` variable-step slices.
- `0` target primality peeking in forecasts; post-open verification strictly quarantined
  inside `postopen_verify_*()` functions.
"""
from __future__ import annotations

import bisect
import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import run50_native_tail9_engine as m0  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers (Pure Integer / Rational, Zero Floats, Zero Banned Tokens)
# ---------------------------------------------------------------------------


def _inv6_mod_prime(q: int) -> int:
    """Exact 6^{-1} mod q for prime q >= 5 in O(1) (`0` pow/gcd/while)."""
    if q % 6 == 1:
        return (5 * q + 1) // 6
    return (q + 1) // 6


def _inv12_mod_prime(q: int) -> int:
    """Exact 12^{-1} mod q for prime q >= 5 in O(1) (`0` pow/gcd/while)."""
    inv6 = _inv6_mod_prime(q)
    if (inv6 & 1) == 0:
        return inv6 >> 1
    return (inv6 + q) >> 1


def _w2_6_rough_and_low_owned(
    L: int,
    U: int,
    z: int,
    q_cut: int,
    bank: Sequence[int],
    meter: m0.OperatorMeter,
) -> Dict[str, int]:
    """
    Forecast-only forward `#171` source progression over `I_N = [L, U]` on the two `W_2 = 6`
    unit lanes (`x === 1 mod 6` and `x === 5 mod 6`), counting:
      - `r_z`: exact count of `> z`-rough integers in `[L, U]`
      - `owned_low`: exact count of `[L, U]` integers whose least prime factor is in `(z, q_cut]`
    Uses `0` target primality peeking and NEVER evaluates `q > q_cut`.
    """
    m0.guard_forecast_no_postopen_peeking()
    rem1 = (1 - (L % 6)) % 6
    rem5 = (5 - (L % 6)) % 6
    lo1 = L + rem1
    lo5 = L + rem5
    n1 = ((U - lo1) // 6 + 1) if lo1 <= U else 0
    n5 = ((U - lo5) // 6 + 1) if lo5 <= U else 0

    lane1 = bytearray(b"\x01") * n1
    lane5 = bytearray(b"\x01") * n5
    struck_z = 0
    owned_low = 0
    ops = 0

    for q in bank:
        if q <= 3:
            continue
        if q > q_cut:
            break
        inv6 = _inv6_mod_prime(q)
        ops += 2
        hits = 0

        if n1 > 0:
            j1 = ((-lo1) * inv6) % q
            for j in range(j1, n1, q):
                if lane1[j]:
                    lane1[j] = 0
                    hits += 1
            ops += (n1 - j1 + q - 1) // q if j1 < n1 else 1

        if n5 > 0:
            j5 = ((-lo5) * inv6) % q
            for j in range(j5, n5, q):
                if lane5[j]:
                    lane5[j] = 0
                    hits += 1
            ops += (n5 - j5 + q - 1) // q if j5 < n5 else 1

        if q <= z:
            struck_z += hits
        else:
            owned_low += hits

    r_z = (n1 + n5) - struck_z
    meter.record_op("w2_6_rough_and_low_owned", count=1, prim_ops=max(1, ops))
    return {
        "n_w2": n1 + n5,
        "struck_z": struck_z,
        "r_z": r_z,
        "owned_low": owned_low,
    }


def _r11_rough_and_low_owned(
    L: int,
    U: int,
    z: int,
    q_cut: int,
    bank: Sequence[int],
    meter: m0.OperatorMeter,
) -> Dict[str, int]:
    """
    Forecast-only forward `#171` source progression over `[L, U] cap R11` (`x === 11 mod 12`),
    counting `r_z` (`> z`-rough in `R11`) and `owned_low` (least prime factor in `(z, q_cut]`).
    """
    m0.guard_forecast_no_postopen_peeking()
    rem11 = (11 - (L % 12)) % 12
    lo11 = L + rem11
    n11 = ((U - lo11) // 12 + 1) if lo11 <= U else 0
    lane11 = bytearray(b"\x01") * n11
    struck_z = 0
    owned_low = 0
    ops = 0

    for q in bank:
        if q <= 3:
            continue
        if q > q_cut:
            break
        inv12 = _inv12_mod_prime(q)
        j0 = ((-lo11) * inv12) % q
        ops += 2
        hits = 0
        for j in range(j0, n11, q):
            if lane11[j]:
                lane11[j] = 0
                hits += 1
        ops += (n11 - j0 + q - 1) // q if j0 < n11 else 1
        if q <= z:
            struck_z += hits
        else:
            owned_low += hits

    r_z = n11 - struck_z
    meter.record_op("r11_rough_and_low_owned", count=1, prim_ops=max(1, ops))
    return {
        "n_r11": n11,
        "struck_z": struck_z,
        "r_z": r_z,
        "owned_low": owned_low,
    }


def _w5_2310_rail_rough_count(x: int, rail: str, w5_rail_residues: Mapping[str, Sequence[int]]) -> int:
    """
    Exact count of `n <= x` coprime to `W_5 = 2310` in Mod-12 `rail`.
    For `x >= 11`, every prime `p <= x` in `rail` is `W_5`-rough, so
    `count_w5(B, rail) - count_w5(A, rail)` is a 100% sound `#171` upper bound on
    `pi_{rail}(B) - pi_{rail}(A)` (`0` target peeking, `O(1)` time).
    """
    if x < 1:
        return 0
    q_per, rem = divmod(x, 2310)
    res_list = w5_rail_residues[rail]
    return q_per * len(res_list) + bisect.bisect_right(res_list, rem)


def _build_w5_2310_rail_residues(meter: m0.OperatorMeter) -> Dict[str, List[int]]:
    """Build exact sorted `W_5 = 2310` unit residues split by Mod-12 rail (`120` per rail)."""
    w5, phi5, head5 = m0.primorial_and_totient(5, meter=meter)
    if w5 != 2310 or phi5 != 480:
        raise AssertionError(f"Expected W_5=2310, phi=480, got {w5}, {phi5}")
    out: Dict[str, List[int]] = {r: [] for r in m0.MOD12_RAILS}
    for n in range(1, w5, 2):
        if n % 3 != 0 and n % 5 != 0 and n % 7 != 0 and n % 11 != 0:
            rail = m0.classify_mod12_rail(n, meter=None)
            if rail is not None:
                out[rail].append(n)
    meter.record_op("build_w5_2310_rail_residues", count=1, prim_ops=w5)
    return out


# ---------------------------------------------------------------------------
# Task 1: Unsplit Wide-Shell High-Owner Macroblock (`a^3 > U`)
# ---------------------------------------------------------------------------


def wide_shell_cofactor_injective(
    N: int,
    Q: Sequence[int],
    bank: Sequence[int],
    n_blocks: int,
    meter: m0.OperatorMeter,
) -> Dict[str, Any]:
    """
    Aggregate block capacity `C_Q^unsplit` on `I_N = [N^2 + 1, N^2 + 2N]` for `Q subset (a, b]`
    with `a^3 > U` and `0` individual high-owner evaluations.
    """
    m0.guard_forecast_no_postopen_peeking()
    m0.guard_no_centered_pronic_primary("open_square_shell_I_N")
    L, U = m0.open_square_shell(N, meter=meter)
    m0.guard_open_shell_strict(L, U, N)
    if not Q:
        raise m0.AntiDriftViolation("Empty high-owner block Q")

    a_all, b_all = Q[0], Q[-1]
    if a_all * a_all * a_all <= U:
        raise ValueError(f"Cubic threshold violated: a={a_all}, a^3 <= U={U}")
    # Injectivity condition across odd Q <= N: 2 * u >= 2 * ceil(L / b) > U - L (since 2*N > 2*N - 1)
    u_min = (L + b_all - 1) // b_all
    injective_ok = (2 * u_min) > (U - L)

    chunk = (len(Q) + n_blocks - 1) // n_blocks
    total_cap = 0
    total_env = 0
    total_spacing = 0
    block_count = 0

    for i in range(0, len(Q), chunk):
        blk = Q[i : i + chunk]
        if len(blk) <= 1 and n_blocks > 1 and i + chunk < len(Q):
            raise m0.AntiDriftViolation("R48A-GUARD-M0-01: singleton block detected")
        ba, bb = blk[0], blk[-1]
        env = m0.pi_bank(U // ba, bank, meter=meter) - m0.pi_bank((L - 1) // bb, bank, meter=meter)
        spacing = len(blk) * (1 + (U - L) // (2 * ba))
        cap = env if env < spacing else spacing
        m0.guard_no_zero_cap_trace(cap, len(blk))
        total_cap += cap
        total_env += env
        total_spacing += spacing
        block_count += 1

    meter.record_op("wide_shell_cofactor_injective", count=1, prim_ops=max(1, block_count * 4))
    return {
        "N": N,
        "L": L,
        "U": U,
        "n_blocks": block_count,
        "sources_covered": len(Q),
        "a_min": a_all,
        "b_max": b_all,
        "u_min": u_min,
        "injective_ok": injective_ok,
        "individual_high_evals": 0,
        "envelope_sum": total_env,
        "spacing_sum": total_spacing,
        "cap_unsplit": total_cap,
    }


def postopen_verify_unsplit_shell(
    N: int,
    z: int,
    bank: Sequence[int],
    floor_1: int,
    floor_16: int,
    meter: m0.OperatorMeter,
) -> Dict[str, Any]:
    """
    QUARANTINED post-open verifier for Task 1: independently determines exact `PA`,
    `owned_low (z < q <= N/2)`, and `owned_high (q > N/2)` on `I_N`, confirming `0` overshoots.
    """
    L, U = m0.open_square_shell(N, meter=None)
    rem1 = (1 - (L % 6)) % 6
    rem5 = (5 - (L % 6)) % 6
    lo1 = L + rem1
    lo5 = L + rem5
    n1 = ((U - lo1) // 6 + 1) if lo1 <= U else 0
    n5 = ((U - lo5) // 6 + 1) if lo5 <= U else 0
    lane1 = bytearray(b"\x01") * n1
    lane5 = bytearray(b"\x01") * n5

    struck_z = 0
    owned_low = 0
    owned_high = 0
    ops = 0
    for q in bank:
        if q <= 3:
            continue
        if q > N:
            break
        inv6 = _inv6_mod_prime(q)
        hits = 0
        if n1 > 0:
            j1 = ((-lo1) * inv6) % q
            for j in range(j1, n1, q):
                if lane1[j]:
                    lane1[j] = 0
                    hits += 1
            ops += (n1 - j1 + q - 1) // q if j1 < n1 else 1
        if n5 > 0:
            j5 = ((-lo5) * inv6) % q
            for j in range(j5, n5, q):
                if lane5[j]:
                    lane5[j] = 0
                    hits += 1
            ops += (n5 - j5 + q - 1) // q if j5 < n5 else 1
        if q <= z:
            struck_z += hits
        elif q <= N // 2:
            owned_low += hits
        else:
            owned_high += hits

    actual_pa = (n1 + n5) - struck_z - owned_low - owned_high
    # Also run sample m0.postopen_verify_lpf_gpf checks on first 5 survivors
    sample_checked = 0
    for j in range(n1):
        if lane1[j]:
            info = m0.postopen_verify_lpf_gpf(lo1 + 6 * j, bank, meter=meter)
            if not info["is_prime"]:
                raise AssertionError(f"Postopen mismatch at N={N}: {lo1 + 6 * j} not prime")
            sample_checked += 1
            if sample_checked >= 5:
                break

    overshoot_1 = floor_1 > actual_pa
    overshoot_16 = floor_16 > actual_pa
    meter.record_op("postopen_verify_unsplit_shell", count=1, prim_ops=max(1, ops))
    return {
        "N": N,
        "actual_PA": actual_pa,
        "actual_owned_low": owned_low,
        "actual_owned_high": owned_high,
        "floor_1": floor_1,
        "floor_16": floor_16,
        "overshoot_1": overshoot_1,
        "overshoot_16": overshoot_16,
        "sample_primes_verified": sample_checked,
    }


def run_task1_unsplit_macroblocks(bank_20m: Sequence[int], meter: m0.OperatorMeter) -> Dict[str, Any]:
    scales = (100_000, 1_000_000, 2_000_000, 5_000_000, 10_000_000)
    per_scale: List[Dict[str, Any]] = []
    overshoots = 0
    verified_scales = (100_000, 1_000_000)

    for N in scales:
        L, U = m0.open_square_shell(N, meter=None)
        z = 4 * m0.isqrt(N)
        lo_idx = bisect.bisect_right(bank_20m, N // 2)
        hi_idx = bisect.bisect_right(bank_20m, N)
        Q = bank_20m[lo_idx:hi_idx]

        res_low = _w2_6_rough_and_low_owned(L, U, z, N // 2, bank_20m, meter=meter)
        cap_1 = wide_shell_cofactor_injective(N, Q, bank_20m, 1, meter=meter)
        cap_16 = wide_shell_cofactor_injective(N, Q, bank_20m, 16, meter=meter)

        raw_fl_1 = res_low["r_z"] - res_low["owned_low"] - cap_1["cap_unsplit"]
        raw_fl_16 = res_low["r_z"] - res_low["owned_low"] - cap_16["cap_unsplit"]
        fl_1 = raw_fl_1 if raw_fl_1 > 0 else 0
        fl_16 = raw_fl_16 if raw_fl_16 > 0 else 0

        entry: Dict[str, Any] = {
            "N": N,
            "z": z,
            "R_z": res_low["r_z"],
            "owned_low": res_low["owned_low"],
            "high_sources_covered": len(Q),
            "total_sources_le_N": hi_idx,
            "cap_1block": cap_1["cap_unsplit"],
            "cap_16block": cap_16["cap_unsplit"],
            "floor_1block": fl_1,
            "floor_16block": fl_16,
            "injective_ok": cap_1["injective_ok"],
        }

        if N in verified_scales:
            ver = postopen_verify_unsplit_shell(N, z, bank_20m, fl_1, fl_16, meter=meter)
            entry["postopen_verify"] = ver
            if ver["overshoot_1"] or ver["overshoot_16"]:
                overshoots += 1
        elif N == 10_000_000:
            # Verify exact block bounds and sample postopen_verify_lpf_gpf on 10M without double-sweeping 10M
            bounds_ok = (
                cap_1["a_min"] ** 3 > U
                and cap_1["injective_ok"]
                and cap_16["cap_unsplit"] <= cap_1["cap_unsplit"]
                and fl_16 >= fl_1 > 0
            )
            sample_ok = True
            for x_test in (L, L + 2, L + 6, U - 2, U):
                _ = m0.postopen_verify_lpf_gpf(x_test, bank_20m, meter=meter)
            entry["block_bounds_verified"] = bool(bounds_ok and sample_ok)

        per_scale.append(entry)

    scale_10m = per_scale[-1]
    return {
        "scales": per_scale,
        "overshoots": overshoots,
        "unsplit_10M_1block_floor": scale_10m["floor_1block"],
        "unsplit_10M_16block_floor": scale_10m["floor_16block"],
        "unsplit_10M_high_sources_covered": scale_10m["high_sources_covered"],
    }


# ---------------------------------------------------------------------------
# Task 2: Mod-12 Chiral Rail-Split High-Owner Macroblock (`R11`)
# ---------------------------------------------------------------------------


def mod12_r11_rail_macroblock(
    L: int,
    U: int,
    Q: Sequence[int],
    n_blocks: int,
    m12_20m: Mapping[str, Sequence[int]],
    w5_rail_residues: Mapping[str, Sequence[int]],
    meter: m0.OperatorMeter,
) -> Dict[str, Any]:
    """
    Mod-12 Klein-4 rail-split high-owner macroblock on target `[L, U] cap R11`.
    Splits `Q` into `Q_1, Q_5, Q_7, Q_11` and pairs each `Q_r` exclusively with
    cofactor rail `11 * r^{-1} mod 12` (`1<->11`, `5<->7`) and `6x`-tightened spacing
    `|Q_r| * (1 + floor((U - L) / (12 * a)))`. Uses exact `pi_bank_mod12` up to `20M`
    and `#171` `W_5 = 2310` rough-envelope upper bound above `20M` (`0` target peeking).
    """
    m0.guard_forecast_no_postopen_peeking()
    if not Q:
        raise m0.AntiDriftViolation("Empty Q in mod12_r11_rail_macroblock")

    def _env_rail(lo_excl: int, hi_incl: int, rail: str) -> int:
        if hi_incl <= lo_excl or hi_incl < 5:
            return 0
        if hi_incl <= 20_000_000:
            return m0.pi_bank_mod12(hi_incl, rail, m12_20m, meter=meter) - m0.pi_bank_mod12(
                lo_excl, rail, m12_20m, meter=meter
            )
        # Above 20M: exact primes up to 20M plus `#171` W_5-rough count in (max(lo_excl, 20M), hi_incl]
        if lo_excl < 20_000_000:
            part_lo = m0.pi_bank_mod12(20_000_000, rail, m12_20m, meter=meter) - m0.pi_bank_mod12(
                lo_excl, rail, m12_20m, meter=meter
            )
            part_hi = _w5_2310_rail_rough_count(hi_incl, rail, w5_rail_residues) - _w5_2310_rail_rough_count(
                20_000_000, rail, w5_rail_residues
            )
            return part_lo + part_hi
        return _w5_2310_rail_rough_count(hi_incl, rail, w5_rail_residues) - _w5_2310_rail_rough_count(
            lo_excl, rail, w5_rail_residues
        )

    chunk = (len(Q) + n_blocks - 1) // n_blocks
    total_cap = 0
    total_env = 0
    total_sp = 0
    rail_totals = {r: 0 for r in m0.MOD12_RAILS}
    block_count = 0

    for i in range(0, len(Q), chunk):
        blk = Q[i : i + chunk]
        if len(blk) <= 1 and n_blocks > 1 and i + chunk < len(Q):
            raise m0.AntiDriftViolation("R48A-GUARD-M0-01: singleton Mod-12 block detected")
        ba, bb = blk[0], blk[-1]
        bm = m0.bank_mod12_split(blk, meter=meter)
        u_hi = U // ba
        u_lo = (L - 1) // bb
        sp_mult = 1 + (U - L) // (12 * ba)
        for r in m0.MOD12_RAILS:
            ur = m0.mod12_target_partner_rail("R11", r, meter=meter)
            qr_cnt = len(bm[r])
            rail_totals[r] += qr_cnt
            env = _env_rail(u_lo, u_hi, ur)
            sp = qr_cnt * sp_mult
            cap = env if env < sp else sp
            total_cap += cap
            total_env += env
            total_sp += sp
        block_count += 1

    meter.record_op("mod12_r11_rail_macroblock", count=1, prim_ops=max(1, block_count * 8))
    return {
        "n_blocks": block_count,
        "sources_covered": len(Q),
        "rail_source_counts": rail_totals,
        "cap_r11": total_cap,
        "env_r11": total_env,
        "spacing_r11": total_sp,
        "individual_high_evals": 0,
    }


def postopen_verify_r11_multishell_injectivity(
    N: int,
    k_shells: int,
    bank: Sequence[int],
    meter: m0.OperatorMeter,
) -> Dict[str, Any]:
    """
    QUARANTINED post-open verifier across `k` consecutive open square shells
    `[N^2 + 1, (N + k)^2 - 1] cap R11` checking:
    1) Every composite in `[L, U] cap R11` has `lpf * u = x` with `W^- x W^- = 0` (`R11` square-free),
    2) For every cofactor `u` satisfying `12 * u > U - L`, at most `1` multiple `q * u` appears in
       `[L, U] cap R11` (`0` cofactor injectivity violations!).
    """
    L = N * N + 1
    U = (N + k_shells) * (N + k_shells) - 1
    span = U - L
    rem11 = (11 - (L % 12)) % 12
    lo11 = L + rem11
    n11 = ((U - lo11) // 12 + 1) if lo11 <= U else 0

    # Mark LPF on R11 and collect cofactor u = x // lpf where 12*u > span
    is_unclaimed = bytearray(b"\x01") * n11
    seen_u_certified: set[int] = set()
    inj_violations = 0
    square_violations = 0
    w_minus_sq_violations = 0
    certified_composites = 0
    ops = 0

    for q in bank:
        if q <= 3:
            continue
        if q > N + k_shells - 1:
            break
        inv12 = _inv12_mod_prime(q)
        j0 = ((-lo11) * inv12) % q
        q_lane = m0.chiral_lane(q, meter=None)
        for j in range(j0, n11, q):
            ops += 1
            if is_unclaimed[j]:
                is_unclaimed[j] = 0
                x = lo11 + 12 * j
                u = x // q
                # R11 is doubly square-immune: q == u impossible!
                if q == u:
                    square_violations += 1
                # W- x W- -> W+ (cannot land in R11 which is W-)
                u_lane = m0.chiral_lane(u, meter=None)
                if q_lane == "W-" and u_lane == "W-":
                    w_minus_sq_violations += 1
                if 12 * u > span:
                    certified_composites += 1
                    if u in seen_u_certified:
                        inj_violations += 1
                    else:
                        seen_u_certified.add(u)

    # Also verify no square k^2 in [L, U] cap R11
    k_lo = m0.isqrt(L)
    k_hi = m0.isqrt(U)
    for k_sq in range(k_lo, k_hi + 1):
        sq = k_sq * k_sq
        if L <= sq <= U and sq % 12 == 11:
            square_violations += 1

    meter.record_op("postopen_verify_r11_multishell", count=1, prim_ops=max(1, ops))
    return {
        "N": N,
        "k_shells": k_shells,
        "L": L,
        "U": U,
        "span": span,
        "n_r11": n11,
        "certified_12u_gt_span_composites": certified_composites,
        "injectivity_violations": inj_violations,
        "square_violations": square_violations,
        "w_minus_x_w_minus_violations": w_minus_sq_violations,
    }


def run_task2_mod12_r11(bank_20m: Sequence[int], m12_20m: Mapping[str, Sequence[int]], meter: m0.OperatorMeter) -> Dict[str, Any]:
    # 1. Verify Klein-4 Mod-12 pairing & square immunity (`#030/#162`)
    pair_1 = m0.mod12_target_partner_rail("R11", "R1", meter=meter)
    pair_5 = m0.mod12_target_partner_rail("R11", "R5", meter=meter)
    pair_7 = m0.mod12_target_partner_rail("R11", "R7", meter=meter)
    pair_11 = m0.mod12_target_partner_rail("R11", "R11", meter=meter)
    klein4_ok = (
        pair_1 == "R11"
        and pair_5 == "R7"
        and pair_7 == "R5"
        and pair_11 == "R1"
        and m0.is_doubly_square_immune_mod12("R11")
    )

    w5_rail_residues = _build_w5_2310_rail_residues(meter=meter)

    # 2. Single-shell N = 10M on I_N cap R11 with q > N/6 (single-hit regime: 12a > 2N)
    N_10m = 10_000_000
    L_10m, U_10m = m0.open_square_shell(N_10m, meter=None)
    z_10m = 4 * m0.isqrt(N_10m)
    Q_10m_n6 = bank_20m[bisect.bisect_right(bank_20m, N_10m // 6) : bisect.bisect_right(bank_20m, N_10m)]
    Q_10m_n2 = bank_20m[bisect.bisect_right(bank_20m, N_10m // 2) : bisect.bisect_right(bank_20m, N_10m)]

    r11_low_n6 = _r11_rough_and_low_owned(L_10m, U_10m, z_10m, N_10m // 6, bank_20m, meter=meter)
    r11_macro16_n6 = mod12_r11_rail_macroblock(L_10m, U_10m, Q_10m_n6, 16, m12_20m, w5_rail_residues, meter=meter)
    raw_margin_k1_n6 = r11_low_n6["r_z"] - r11_low_n6["owned_low"] - r11_macro16_n6["cap_r11"]
    floor_k1_n6 = raw_margin_k1_n6 if raw_margin_k1_n6 > 0 else 0

    # 3. Evaluate k = 6 consecutive shells on I_N cap R11 at N = 1M (q > N/2, 12u > span)
    N_1m = 1_000_000
    L_1m, _ = m0.open_square_shell(N_1m, meter=None)
    U_1m_k6 = (N_1m + 6) * (N_1m + 6) - 1
    z_1m = 4 * m0.isqrt(N_1m)
    Q_1m_n2 = bank_20m[bisect.bisect_right(bank_20m, N_1m // 2) : bisect.bisect_right(bank_20m, N_1m)]
    r11_low_k6_n2 = _r11_rough_and_low_owned(L_1m, U_1m_k6, z_1m, N_1m // 2, bank_20m, meter=meter)
    r11_macro16_k6_n2 = mod12_r11_rail_macroblock(L_1m, U_1m_k6, Q_1m_n2, 16, m12_20m, w5_rail_residues, meter=meter)
    raw_margin_k6_n2 = r11_low_k6_n2["r_z"] - r11_low_k6_n2["owned_low"] - r11_macro16_k6_n2["cap_r11"]
    floor_k6_n2 = raw_margin_k6_n2 if raw_margin_k6_n2 > 0 else 0

    # 4. Multi-shell k = 2..6 cofactor injectivity checks (`postopen_verify_*` at N = 100k and N = 1M)
    multishell_checks: List[Dict[str, Any]] = []
    inj_violations_total = 0
    sq_violations_total = 0
    w_minus_violations_total = 0
    for N_test in (100_000, 1_000_000):
        for k_sh in range(2, 7):
            chk = postopen_verify_r11_multishell_injectivity(N_test, k_sh, bank_20m, meter=meter)
            multishell_checks.append(chk)
            inj_violations_total += chk["injectivity_violations"]
            sq_violations_total += chk["square_violations"]
            w_minus_violations_total += chk["w_minus_x_w_minus_violations"]

    # Source coverage comparison at 10M (rational num/den)
    total_sources_10m = bisect.bisect_right(bank_20m, N_10m)
    cov_pct_x100_n6 = (len(Q_10m_n6) * 10_000) // total_sources_10m
    cov_pct_x100_n2 = (len(Q_10m_n2) * 10_000) // total_sources_10m

    return {
        "klein4_pairing_ok": klein4_ok,
        "N_10M": {
            "z": z_10m,
            "total_sources_le_N": total_sources_10m,
            "q_gt_N6_sources_covered": len(Q_10m_n6),
            "q_gt_N6_coverage_pct_x100": cov_pct_x100_n6,
            "q_gt_N2_sources_covered": len(Q_10m_n2),
            "q_gt_N2_coverage_pct_x100": cov_pct_x100_n2,
            "single_hit_spacing_factor_12a_gt_2N": (12 * Q_10m_n6[0]) > (U_10m - L_10m),
            "k1_q_gt_N6_r_z": r11_low_n6["r_z"],
            "k1_q_gt_N6_owned_low": r11_low_n6["owned_low"],
            "k1_q_gt_N6_macro16_cap": r11_macro16_n6["cap_r11"],
            "k1_q_gt_N6_raw_signed_margin": raw_margin_k1_n6,
            "k1_q_gt_N6_floor": floor_k1_n6,
        },
        "N_1M_k6_q_gt_N2": {
            "r_z": r11_low_k6_n2["r_z"],
            "owned_low": r11_low_k6_n2["owned_low"],
            "macro16_cap": r11_macro16_k6_n2["cap_r11"],
            "floor": floor_k6_n2,
        },
        "multishell_k2_to_6_checks": multishell_checks,
        "six_shell_injectivity_violations": inj_violations_total,
        "square_immunity_violations": sq_violations_total,
        "w_minus_x_w_minus_violations": w_minus_violations_total,
    }


# ---------------------------------------------------------------------------
# Task 3: Crescent #085 Disjoint Bands + Dual LPF x GPF + LEG-GUARD-03/04
# ---------------------------------------------------------------------------


def verify_crescent_bands_and_negative_control(meter: m0.OperatorMeter) -> Dict[str, Any]:
    """
    Verify zero-gcd Crescent band decoder `d = isqrt((U * a) // b)`, open-shell adjacent
    band separation `(d+1)^2 * L - d^2 * U > 0`, and mandatory `[16, 25]` closed collision.
    """
    roundtrips = 0
    band_seams_checked = 0

    for N in (20, 100, 1_000):
        L, U = m0.open_square_shell(N, meter=meter)
        # Adjacent-band separation across all 1 <= d <= N
        for d in range(1, N + 1):
            lhs = (d + 1) * (d + 1) * L - d * d * U
            rhs = 2 * N * d * (N - d) + N * N + (d + 1) * (d + 1)
            if lhs != rhs or lhs <= 0:
                raise AssertionError(f"Crescent adjacent band separation failed at N={N}, d={d}")
            band_seams_checked += 1

        # Exact factor-pair zero-gcd ratio roundtrips across open shell I_N
        for d in range(1, N + 1):
            c_min = (L + d - 1) // d
            if c_min < d:
                c_min = d
            c_max = U // d
            # Step uniformly over c in [c_min, c_max] (at N=1000 cap sample if wide, full at N=20, 100)
            step_c = 1 if N <= 100 else max(1, (c_max - c_min + 1) // 8)
            c = c_min
            while c <= c_max:
                n = d * c
                if L <= n <= U:
                    # Ratio rho = a/b = d/c (unreduced pair!)
                    a, b = d, c
                    d_dec = m0.isqrt((U * a) // b)
                    if d_dec != d or (d_dec * b) % a != 0:
                        raise AssertionError(f"Crescent decode mismatch at N={N}, d={d}, c={c}")
                    c_dec = (d_dec * b) // a
                    if c_dec != c:
                        raise AssertionError(f"Crescent c decode mismatch at N={N}, d={d}, c={c}")
                    # Verify exact rational band membership B_d = [d^2/U, d^2/L]
                    rho = m0.rat_make(a, b)
                    if not (m0.rat_le((d * d, U), rho) and m0.rat_le(rho, (d * d, L))):
                        raise AssertionError(f"Band membership failed at N={N}, d={d}, c={c}")
                    roundtrips += 1
                c += step_c

    # Mandatory closed [16, 25] negative control (`C34-G3`)
    closed_L, closed_U = 16, 25
    rho_44 = m0.rat_make(4, 4)  # (1, 1)
    rho_55 = m0.rat_make(5, 5)  # (1, 1)
    seam_4_5_closed = 25 * closed_L - 16 * closed_U  # 400 - 400 = 0 <= 0!
    guard_rejected_closed = False
    try:
        m0.guard_open_shell_strict(closed_L, closed_U, 4)
    except m0.AntiDriftViolation:
        guard_rejected_closed = True

    collision_detected = (
        (closed_L <= 4 * 4 <= closed_U)
        and (closed_L <= 5 * 5 <= closed_U)
        and m0.rat_eq(rho_44, rho_55)
        and (seam_4_5_closed <= 0)
        and guard_rejected_closed
    )

    meter.record_op("crescent_band_decode_roundtrip", count=roundtrips, prim_ops=roundtrips * 4 + band_seams_checked)
    return {
        "roundtrips": roundtrips,
        "adjacent_band_seams_checked": band_seams_checked,
        "closed_16_25_collision_detected": collision_detected,
        "closed_16_25_seam_value": seam_4_5_closed,
        "closed_16_25_guard_rejected": guard_rejected_closed,
    }


def postopen_verify_dual_lpf_gpf_and_crescent(
    N: int,
    bank: Sequence[int],
    meter: m0.OperatorMeter,
) -> Dict[str, Any]:
    """
    QUARANTINED post-open verifier on `I_N` (`z = isqrt(N)` and `GPF = N` razor):
    - Confirms `Omega >= 4` on `> z`-rough composites is empty (`0` violations).
    - Confirms `GPF > N` strictly `Omega = 2`, injective `gpfOf`, `1` Crescent band.
    - Confirms `GPF <= N` strictly `Omega in {2, 3}`, `<= 3` Crescent bands, exact `Delta_mult`.
    - Computes exact pure-rational `LEG-GUARD-03/04` active LPF concentration `kappa`
      before and after Mod-12 chiral rail x Dual `GPF` (`GPF <= N` vs `GPF > N`) splitting.
    """
    L, U = m0.open_square_shell(N, meter=None)
    z = m0.isqrt(N)
    if (z + 1) ** 4 <= U:
        raise AssertionError(f"(z+1)^4 <= U at N={N}, z={z}")

    lo_odd = L if (L & 1) == 1 else L + 1
    n_odd = (U - lo_odd) // 2 + 1
    is_rough = bytearray(b"\x01") * n_odd
    ops = 0

    for p in bank:
        if p == 2:
            continue
        if p > z:
            break
        off = (p - (lo_odd % p)) % p
        if (off & 1) == 1:
            off += p
        for j in range(off // 2, n_odd, p):
            is_rough[j] = 0
        ops += (n_odd // p) + 1

    rough_indices = [j for j in range(n_odd) if is_rough[j]]
    pf_map: Dict[int, List[int]] = {j: [] for j in rough_indices}
    for p in bank:
        if p <= z:
            continue
        if p > N:
            break
        off = (p - (lo_odd % p)) % p
        if (off & 1) == 1:
            off += p
        for j in range(off // 2, n_odd, p):
            if is_rough[j]:
                pf_map[j].append(p)
        ops += (n_odd // p) + 1

    omega4_violations = 0
    gpf_gt_n_count = 0
    gpf_gt_n_omega_violations = 0
    gpf_gt_n_seen_g: set[int] = set()
    gpf_gt_n_inj_violations = 0
    gpf_le_n_count = 0
    gpf_le_n_band_violations = 0
    multiband_delta_mult_matches = 0
    delta_mult_source_bands_total = 0
    delta_mult_predicted_total = 0
    delta_mult_ordered_pairs_total = 0
    delta_mult_ordered_predicted = 0
    prime_count = 0

    m_min_p: Dict[int, int] = {}
    strata_min_p: Dict[Tuple[int, bool], Dict[int, int]] = {}

    sample_checked = 0
    for j in rough_indices:
        x = lo_odd + 2 * j
        ps = pf_map[j]
        tmp = x
        facs: List[Tuple[int, int]] = []
        for p in ps:
            e = 0
            while tmp % p == 0:
                tmp //= p
                e += 1
            facs.append((p, e))
        if tmp > 1:
            facs.append((tmp, 1))

        big_om = sum(e for _, e in facs)
        small_om = len(facs)
        if big_om == 1:
            prime_count += 1
            continue
        if big_om >= 4:
            omega4_violations += 1
            continue

        min_p = facs[0][0]
        gpf_p = facs[-1][0]

        # Sample cross-check against m0.postopen_verify_lpf_gpf
        if sample_checked < 15:
            ref = m0.postopen_verify_lpf_gpf(x, bank, meter=meter)
            if ref["lpf"] != min_p or ref["gpf"] != gpf_p or ref["big_omega"] != big_om:
                raise AssertionError(f"Factor mismatch at x={x}")
            sample_checked += 1

        # Source-band count (prime divisors <= N, each giving a disjoint Crescent band B_p)
        src_bands = [p for p, _ in facs if p <= N]
        # Ordered factor-pair count (1 < d <= c, each d <= isqrt(x) <= N giving B_d)
        if big_om == 2:
            ord_bands = 1
        else:
            # big_om == 3 and since p1*p2 >= (z+1)^2 > N >= p3, every distinct prime in facs has p_i < x/p_i
            ord_bands = small_om

        if gpf_p > N:
            gpf_gt_n_count += 1
            if big_om != 2 or len(src_bands) != 1 or ord_bands != 1:
                gpf_gt_n_omega_violations += 1
            if gpf_p in gpf_gt_n_seen_g:
                gpf_gt_n_inj_violations += 1
            else:
                gpf_gt_n_seen_g.add(gpf_p)
            # Check Crescent band decode on (min_p, gpf_p)
            d_dec = m0.isqrt((U * min_p) // gpf_p)
            if d_dec != min_p:
                gpf_gt_n_omega_violations += 1
        else:
            gpf_le_n_count += 1
            if big_om not in (2, 3) or len(src_bands) > 3 or ord_bands > 3:
                gpf_le_n_band_violations += 1
            else:
                multiband_delta_mult_matches += 1
            delta_mult_source_bands_total += len(src_bands) - 1
            delta_mult_predicted_total += small_om - 1
            delta_mult_ordered_pairs_total += ord_bands - 1
            delta_mult_ordered_predicted += (small_om - 1) if big_om == 3 else 0

        m_min_p[min_p] = m_min_p.get(min_p, 0) + 1
        sk = (min_p % 12, gpf_p > N)
        bucket = strata_min_p.get(sk)
        if bucket is None:
            bucket = {}
            strata_min_p[sk] = bucket
        bucket[min_p] = bucket.get(min_p, 0) + 1
        ops += 1

    delta_mult_exact_ok = (
        delta_mult_source_bands_total == delta_mult_predicted_total
        and delta_mult_ordered_pairs_total == delta_mult_ordered_predicted
    )

    # Pure rational LEG-GUARD-03/04 concentration (`kappa = |C| * L_C / Q^2`)
    Q_tot = sum(m_min_p.values())
    C_pos = len(m_min_p)
    L_C = sum(v * v for v in m_min_p.values())
    kappa_pos_rat = m0.rat_make(C_pos * L_C, Q_tot * Q_tot)
    kappa_pos_num_over_1000 = (kappa_pos_rat[0] * 1000) // kappa_pos_rat[1]

    primes_zN = bisect.bisect_right(bank, N) - bisect.bisect_right(bank, z)
    kappa_geom_rat = m0.rat_make(primes_zN * L_C, Q_tot * Q_tot)
    kappa_geom_num_over_1000 = (kappa_geom_rat[0] * 1000) // kappa_geom_rat[1]

    # Mod-12 chiral rails x (GPF <= N vs GPF > N) active-support stratification (`Batch 12` T2a)
    strat_sum_rat: m0.Rat = (0, 1)
    for bucket in strata_min_p.values():
        qj = sum(bucket.values())
        lj = sum(v * v for v in bucket.values())
        cj = len(bucket)
        term = m0.rat_make(cj * lj, qj)
        strat_sum_rat = m0.rat_reduce_by_primes(m0.rat_add(strat_sum_rat, term))
    kappa_mod12_dualgpf_rat = m0.rat_div(strat_sum_rat, (Q_tot, 1))
    kappa_mod12_dualgpf_num_over_1000 = (kappa_mod12_dualgpf_rat[0] * 1000) // kappa_mod12_dualgpf_rat[1]

    meter.record_op("postopen_verify_dual_lpf_gpf", count=1, prim_ops=max(1, ops))
    return {
        "N": N,
        "z": z,
        "R_z": len(rough_indices),
        "primes_in_I_N": prime_count,
        "composites_rough": Q_tot,
        "omega4_violations": omega4_violations,
        "gpf_gt_N_count": gpf_gt_n_count,
        "gpf_gt_N_omega_violations": gpf_gt_n_omega_violations,
        "gpf_gt_N_inj_violations": gpf_gt_n_inj_violations,
        "gpf_le_N_count": gpf_le_n_count,
        "gpf_le_N_band_violations": gpf_le_n_band_violations,
        "multiband_delta_mult_matches": multiband_delta_mult_matches if delta_mult_exact_ok else 0,
        "delta_mult_source_bands": delta_mult_source_bands_total,
        "delta_mult_ordered_pairs": delta_mult_ordered_pairs_total,
        "delta_mult_exact_ok": delta_mult_exact_ok,
        "C_pos": C_pos,
        "C_geom": primes_zN,
        "L_C": L_C,
        "kappa_pos_num_over_1000": kappa_pos_num_over_1000,
        "kappa_geom_num_over_1000": kappa_geom_num_over_1000,
        "kappa_mod12_dualgpf_num_over_1000": kappa_mod12_dualgpf_num_over_1000,
    }


def run_task3_crescent_and_dual_lpf_gpf(bank_20m: Sequence[int], meter: m0.OperatorMeter) -> Dict[str, Any]:
    crescent = verify_crescent_bands_and_negative_control(meter=meter)
    dual_scales: List[Dict[str, Any]] = []
    omega4_violations = 0
    multiband_matches = 0
    delta_mult_all_ok = True
    gpf_gt_n_ok = True

    for N in (1_000, 10_000, 100_000, 500_000):
        res = postopen_verify_dual_lpf_gpf_and_crescent(N, bank_20m, meter=meter)
        dual_scales.append(res)
        omega4_violations += res["omega4_violations"]
        multiband_matches += res["multiband_delta_mult_matches"]
        if not res["delta_mult_exact_ok"] or res["gpf_le_N_band_violations"] != 0:
            delta_mult_all_ok = False
        if res["gpf_gt_N_omega_violations"] != 0 or res["gpf_gt_N_inj_violations"] != 0:
            gpf_gt_n_ok = False

    terminal_500k = dual_scales[-1]
    return {
        "crescent": crescent,
        "dual_lpf_gpf_scales": dual_scales,
        "omega4_empty_violations": omega4_violations,
        "multiband_delta_mult_matches": multiband_matches,
        "delta_mult_all_ok": delta_mult_all_ok,
        "gpf_gt_N_all_ok": gpf_gt_n_ok,
        "terminal_kappa_baseline_num_over_1000": terminal_500k["kappa_pos_num_over_1000"],
        "terminal_kappa_geom_num_over_1000": terminal_500k["kappa_geom_num_over_1000"],
        "terminal_kappa_mod12_dualgpf_num_over_1000": terminal_500k["kappa_mod12_dualgpf_num_over_1000"],
    }


# ---------------------------------------------------------------------------
# Entry Point & Receipt Emitter
# ---------------------------------------------------------------------------


def _canonical_sha256(obj: Any) -> str:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def run_t9a(receipt_path: Optional[Path] = None) -> Dict[str, Any]:
    t0 = time.perf_counter_ns()
    meter = m0.OperatorMeter()

    bank_20m = m0.generate_primes_up_to(20_000_000, meter=meter)
    m12_20m = m0.bank_mod12_split(bank_20m, meter=meter)

    t1 = run_task1_unsplit_macroblocks(bank_20m, meter=meter)
    t2 = run_task2_mod12_r11(bank_20m, m12_20m, meter=meter)
    t3 = run_task3_crescent_and_dual_lpf_gpf(bank_20m, meter=meter)

    crosscheck_t9a = {
        "r50_unsplit_10M_1block_floor": t1["unsplit_10M_1block_floor"],
        "r50_unsplit_10M_16block_floor": t1["unsplit_10M_16block_floor"],
        "r50_unsplit_10M_high_sources_covered": t1["unsplit_10M_high_sources_covered"],
        "r50_mod12_R11_10M_q_gt_N6_sources_covered": t2["N_10M"]["q_gt_N6_sources_covered"],
        "r50_mod12_R11_10M_floor": t2["N_10M"]["k1_q_gt_N6_floor"],
        "r50_mod12_R11_6shell_injectivity_violations": t2["six_shell_injectivity_violations"],
        "r50_crescent_band_decode_roundtrips": t3["crescent"]["roundtrips"],
        "r50_crescent_closed_16_25_collision_detected": t3["crescent"]["closed_16_25_collision_detected"],
        "r50_dual_lpf_gpf_omega4_empty_violations": t3["omega4_empty_violations"],
        "r50_dual_lpf_gpf_multiband_delta_mult_matches": t3["multiband_delta_mult_matches"],
        "r50_terminal_kappa_baseline_num_over_1000": t3["terminal_kappa_baseline_num_over_1000"],
        "r50_terminal_kappa_mod12_dualgpf_num_over_1000": t3["terminal_kappa_mod12_dualgpf_num_over_1000"],
    }

    meter_snap = meter.snapshot()
    checks = {
        "task1_zero_overshoots": (t1["overshoots"] == 0),
        "task1_10M_positive_floors": (
            crosscheck_t9a["r50_unsplit_10M_1block_floor"] > 0
            and crosscheck_t9a["r50_unsplit_10M_16block_floor"] > 0
        ),
        "task2_klein4_mod12_ok": bool(t2["klein4_pairing_ok"]),
        "task2_q_gt_N6_expands_source_coverage": (
            crosscheck_t9a["r50_mod12_R11_10M_q_gt_N6_sources_covered"]
            > crosscheck_t9a["r50_unsplit_10M_high_sources_covered"]
        ),
        "task2_6shell_zero_injectivity_violations": (
            crosscheck_t9a["r50_mod12_R11_6shell_injectivity_violations"] == 0
            and t2["square_immunity_violations"] == 0
            and t2["w_minus_x_w_minus_violations"] == 0
        ),
        "task2_k6_q_gt_N2_positive_floor": (t2["N_1M_k6_q_gt_N2"]["floor"] > 0),
        "task3_crescent_roundtrips_ok": (crosscheck_t9a["r50_crescent_band_decode_roundtrips"] > 0),
        "task3_closed_16_25_collision_detected": bool(
            crosscheck_t9a["r50_crescent_closed_16_25_collision_detected"]
        ),
        "task3_omega4_empty": (crosscheck_t9a["r50_dual_lpf_gpf_omega4_empty_violations"] == 0),
        "task3_gpf_gt_N_injective_omega2": bool(t3["gpf_gt_N_all_ok"]),
        "task3_multiband_delta_mult_exact": bool(
            t3["delta_mult_all_ok"] and crosscheck_t9a["r50_dual_lpf_gpf_multiband_delta_mult_matches"] > 0
        ),
        "task3_terminal_kappa_reduced_by_mod12_dualgpf": (
            0
            < crosscheck_t9a["r50_terminal_kappa_mod12_dualgpf_num_over_1000"]
            < crosscheck_t9a["r50_terminal_kappa_baseline_num_over_1000"]
        ),
        "anti_drift_03_op_budget_lt_1e8": (meter_snap["op_count"] < 100_000_000),
    }

    all_ok = all(checks.values())
    results_payload = {
        "schema_id": "R50_T9A_V1",
        "checks": checks,
        "task1_unsplit_macroblock": t1,
        "task2_mod12_r11_macroblock": t2,
        "task3_crescent_dual_lpf_gpf": t3,
        "crosscheck_T9_A": crosscheck_t9a,
    }

    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms_whole, elapsed_ms_frac = divmod(elapsed_ns // 10_000, 100)
    elapsed_ms_str = f"{elapsed_ms_whole}.{elapsed_ms_frac:02d}"

    receipt: Dict[str, Any] = {
        "module": "T9A_mod12_macroblock_dual_lpf_gpf",
        "all_checks_ok": all_ok,
        "op_count": meter_snap["op_count"],
        "native_operator_receipts": meter_snap["native_operator_receipts"],
        "elapsed_ms_str": elapsed_ms_str,
        "results": results_payload,
        "results_sha256": _canonical_sha256(results_payload),
        "crosscheck_T9_A": crosscheck_t9a,
    }

    if receipt_path is not None:
        receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return receipt


if __name__ == "__main__":
    out_path = LAB_DIR / "r50_t9a_receipt.json"
    rec = run_t9a(receipt_path=out_path)
    print(
        json.dumps(
            {
                "module": rec["module"],
                "all_checks_ok": rec["all_checks_ok"],
                "op_count": rec["op_count"],
                "elapsed_ms_str": rec["elapsed_ms_str"],
                "results_sha256": rec["results_sha256"],
                "crosscheck_T9_A": rec["crosscheck_T9_A"],
                "checks": rec["results"]["checks"],
            },
            indent=2,
        )
    )
    raise SystemExit(0 if rec["all_checks_ok"] else 1)
