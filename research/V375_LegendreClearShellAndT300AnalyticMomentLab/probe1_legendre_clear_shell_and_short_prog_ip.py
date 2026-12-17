#!/usr/bin/env python3
"""
v3.75 Research Lab (`V375_LegendreClearShellAndT300AnalyticMomentLab`) · Probe 1 (Burner 2 — Legendre Front Burner):
  Part 1A — Single-Shell Open `(N^2, (N+1)^2)` Clear-Window Extinction at Cube-Root Cutoff (`N^2 + 2N < (b+1)^3`):
    Directly on `quadCarrier P_acc N b` (`Ioc (N^2) (N^2 + 2N)` = strict open `(N^2, (N+1)^2)`), verifies:
      1. ZERO perfect squares exist in `(N^2, (N+1)^2)` AND `(b+1)^3 > N^2 + 2N`, so EVERY surviving `x` is
         automatically `Squarefree x` (`Q_pow = 0` IDENTICALLY!) AND has `omega(x) <= 2` (`0` triprimes,
         `100%` pure squarefree `P-2` composites!).
      2. Pure zero-correction Legendre prime-counting identity:
           `2 * M - C_1 == pi_chart(N, b)` IDENTICALLY (ZERO `Q_pow`, ZERO `C_2`, ZERO `upperCredit`, ZERO triprimes!),
         strictly beating `EFT-OFF` at `b = floor(sqrt(N))` (which leaks BOTH `Q_pow > 0` AND triprimes `omega = 3`),
         and passing `0` false positives on BOTH zero-prime controls (`deleted`, `double_even`) across dense
         `N = 30..150` + ladder `{210, 720, 2310, 5040, 12766, 30030}` on BOTH `C5` & `C3`!

  Part 1B — Bilateral Open Clear-Shell Extinction on `((N-1)^2, N^2) U (N^2, (N+1)^2)` (`#150` `scaleGcd = 1`):
    For odd `r in (0, 2N - 1)` coprime to `N` (`#150` full-denominator irreducibility, zero `math.gcd` via
    exact prime-bank `#016` pulse check) with BOTH arms `N^2 - r` and `N^2 + r` strictly `b`-rough at
    cube-root cutoff `N^2 + 2N < (b+1)^3`:
      1. BOTH arms `N^2 - r` AND `N^2 + r` are automatically `Squarefree` (`Q_- = Q_+ = 0`) AND have
         `omega <= 2` (`0` triprimes) AND `0` `#052` cross-arm collisions (`r < 2N - 1` avoids squares!).
      2. Pure zero-correction either-arm Legendre identity: `4*M - C1_- - C1_+ == pi_- + pi_+`, AND
         pure zero-correction simultaneous Goldbach `2N^2` join: `3*M - C1_- - C1_+ == pi_- + pi_+ - M <= pi_both`!
      3. Paired `EFT-OFF` at `b = floor(sqrt(N))` leaks both `Q_pow` and triprimes; `0` FP on zero-prime controls.

  Part 1C — Short-Progression `I_p` Anchored Sub-Wheel + 2-Ray Bonferroni Sound `openBandEnergy` Attack:
    Directly addresses `v3.69-GUARD-LEG-03` & `v3.70-GUARD-LEG-01` across `N in {10_000, 30_030, 100_000, 510_510}`
    on BOTH `C5` & `C3` (evaluating BOTH `sqrt(N)` and `cbrt(N^2 + 2N)` screens!):
      - `EFT-OFF (flat)`: `2 m (m - 5)`
      - `v3.67 baseline`: unscreened `yTrim` `(m - 5)(m - 4)`
      - `EFT-OFF (phase-blind saturated W_13)`: `ceil(K / W_13) * rho(W_13, Delta)` (`v3.70-GUARD-LEG-01` saturation!)
      - `EFT-ON (Phase-Free Telescoping Sub-Wheel)`: greedy nested sub-wheel slice `W_r -> ... -> W_1 -> 1` on `K = m - Delta`
      - `EFT-ON (Phase-Free Telescoping Sub-Wheel + 2-Ray Bonferroni)`: `min(telescoped_ub, bonf2_ub)` on every `(p, Delta)`
      - `EFT-ON (Phase-Locked #010/#013 W_13 / sqrt(N))`: exact slot-level `#016` pulse lag count
      Verifies `0` underestimates (`actual <= phase_locked <= phase_free_bonf <= phase_free_tele <= yTrim <= flat`)
      on EVERY SINGLE shell & chart, and reports honest comparison against the `251.96` (`sqrt N`) and `161.97` (`cbrt`) walls!
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True

V365_DIR = Path(__file__).resolve().parent.parent / "OuroborosYTrimAssemblyLab_v365"
if str(V365_DIR) not in sys.path:
    sys.path.insert(0, str(V365_DIR))

from ouroboros_assembly_core import (  # noqa: E402
    chart_accept_fn,
    chart_spacing_period,
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    icbrt_nat,
    live_rung,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
)

LAB_DIR = Path(__file__).resolve().parent
SCALE_SHIFT = 60
SCALE_ONE = 1 << SCALE_SHIFT


def is_prime_by_bank(x: int, bank: List[int]) -> bool:
    if x < 2:
        return False
    for p in bank:
        if p * p > x:
            return True
        if eft_pulse(p, x) == 1:
            return x == p
    return True


def prime_factors_and_sqfree(x: int, bank: List[int]) -> Tuple[List[int], bool, int]:
    """Exact prime-bank `#016` pulse factorization (zero `gcd`). Returns `(distinct_primes, is_squarefree, omega_mult)`."""
    rem = x
    dp: List[int] = []
    sqfree = True
    om = 0
    for p in bank:
        if p * p > rem:
            break
        if eft_pulse(p, rem) == 1:
            dp.append(p)
            cnt = 0
            while rem % p == 0:
                rem //= p
                cnt += 1
            om += cnt
            if cnt >= 2:
                sqfree = False
    if rem > 1:
        dp.append(rem)
        om += 1
    return dp, sqfree, om


def coprime_via_primes(a: int, b_primes: List[int]) -> bool:
    """Exact `#016` pulse coprimality check against pre-extracted prime support of `N` (zero `math.gcd`)."""
    for p in b_primes:
        if eft_pulse(p, a) == 1:
            return False
    return True


def is_b_rough(x: int, b_primes: List[int]) -> bool:
    for p in b_primes:
        if eft_pulse(p, x) == 1:
            return False
    return True


def run_part1a_single_shell_clear_extinction(
    bank: List[int], op_counts: Dict[str, int]
) -> Dict[str, object]:
    dense_ns = list(range(30, 151))
    ladder_ns = [210, 720, 2310, 5040, 12766, 30030]
    all_ns = dense_ns + ladder_ns

    total_cases = 0
    on_qpow_total = 0
    on_triprime_total = 0
    on_identity_exact = 0
    on_deleted_fp = 0
    on_double_even_fp = 0

    off_qpow_total = 0
    off_triprime_total = 0
    off_identity_fail_cases = 0

    ladder_rows: List[Dict[str, object]] = []

    for N in all_ns:
        U = N * N + 2 * N
        b_cbrt = icbrt_nat(U)
        assert U < (b_cbrt + 1) ** 3
        b_sqrt = math.isqrt(N)

        towers_cbrt = scan_shell_factor_towers(N, b_cbrt, bank)
        towers_sqrt = scan_shell_factor_towers(N, b_sqrt, bank)

        for chart in ("C5", "C3"):
            total_cases += 1
            op_counts["#ClearShell_SingleCubeRoot_Scan"] += 1

            # EFT-ON: Cube-root open shell `(N^2, (N+1)^2)`
            M_on = 0
            C1_on = 0
            Q_on = 0
            tri_on = 0
            pi_on = 0
            p2_on = 0
            del_score = 0
            de_score = 0

            for x, (tw, cof) in towers_cbrt.items():
                dp = exact_distinct_primes(tw, cof)
                if not all(chart_accept_fn(chart, q) for q in dp):
                    continue
                om = exact_omega_mult(tw, cof)
                w = len(dp)
                r = 1 << (w - 1)
                M_on += 1
                C1_on += r
                is_p = (om == 1)
                if is_p:
                    pi_on += 1
                else:
                    if w == 1:
                        Q_on += 1
                    elif w == 2:
                        if om == 2:
                            p2_on += 1
                        else:
                            Q_on += 1
                    else:
                        tri_on += 1
                # Controls using exact zero-correction formula `2 - r`:
                if om > 1:
                    del_score += (2 - r)
                if om % 2 == 0:
                    de_score += 2 * (2 - r)

            on_qpow_total += Q_on
            on_triprime_total += tri_on
            pure_score = 2 * M_on - C1_on
            if pure_score == pi_on and Q_on == 0 and tri_on == 0:
                on_identity_exact += 1
            if del_score > 0:
                on_deleted_fp += 1
            if de_score > 0:
                on_double_even_fp += 1

            # Paired EFT-OFF: `sqrt(N)` cutoff on the exact same shell & chart
            M_off = 0
            C1_off = 0
            Q_off = 0
            tri_off = 0
            pi_off = 0
            for x, (tw, cof) in towers_sqrt.items():
                dp = exact_distinct_primes(tw, cof)
                if not all(chart_accept_fn(chart, q) for q in dp):
                    continue
                om = exact_omega_mult(tw, cof)
                w = len(dp)
                r = 1 << (w - 1)
                M_off += 1
                C1_off += r
                if om == 1:
                    pi_off += 1
                else:
                    if w == 1 or om > w:
                        Q_off += 1
                    if w >= 3:
                        tri_off += 1

            off_qpow_total += Q_off
            off_triprime_total += tri_off
            if (2 * M_off - C1_off) != pi_off:
                off_identity_fail_cases += 1

            if N in ladder_ns:
                ladder_rows.append({
                    "N": N,
                    "chart": chart,
                    "b_cbrt": b_cbrt,
                    "b_sqrt": b_sqrt,
                    "M_cbrt_ON": M_on,
                    "C1_cbrt_ON": C1_on,
                    "pure_2M_sub_C1_ON": pure_score,
                    "pi_chart_ON": pi_on,
                    "pure_P2_composites_ON": p2_on,
                    "Q_pow_ON": Q_on,
                    "triprimes_ON": tri_on,
                    "deleted_ctrl_ON": del_score,
                    "double_even_ctrl_ON": de_score,
                    "Q_pow_sqrt_OFF": Q_off,
                    "triprimes_sqrt_OFF": tri_off,
                    "pure_2M_sub_C1_err_sqrt_OFF": (2 * M_off - C1_off) - pi_off,
                })

    all_ok = (
        on_qpow_total == 0
        and on_triprime_total == 0
        and on_identity_exact == total_cases
        and on_deleted_fp == 0
        and on_double_even_fp == 0
        and off_qpow_total > 0
        and off_triprime_total > 0
        and off_identity_fail_cases > 0
    )
    return {
        "all_ok": all_ok,
        "total_cases": total_cases,
        "on_qpow_total": on_qpow_total,
        "on_triprime_total": on_triprime_total,
        "on_identity_exact": on_identity_exact,
        "on_deleted_fp": on_deleted_fp,
        "on_double_even_fp": on_double_even_fp,
        "off_qpow_total_at_sqrt": off_qpow_total,
        "off_triprime_total_at_sqrt": off_triprime_total,
        "off_identity_fail_cases_at_sqrt": off_identity_fail_cases,
        "ladder_rows": ladder_rows,
    }


def run_part1b_bilateral_clear_extinction(
    bank: List[int], op_counts: Dict[str, int]
) -> Dict[str, object]:
    ns = [30, 60, 120, 210, 720, 2310, 5040]
    rows: List[Dict[str, object]] = []
    all_ok = True
    total_off_leaks = 0

    for N in ns:
        op_counts["#ClearShell_BilateralCubeRoot_Scan"] += 1
        U_hi = N * N + 2 * N
        b_cbrt = icbrt_nat(U_hi)
        b_sqrt = math.isqrt(N)
        b_cbrt_primes = [p for p in bank if p <= b_cbrt]
        b_sqrt_primes = [p for p in bank if p <= b_sqrt]
        n_primes, _, _ = prime_factors_and_sqfree(N, bank)

        # EFT-ON: Cube-root bilateral open carrier `r in (0, 2N - 1)` odd, coprime to N, both arms b_cbrt-rough
        M_on = 0
        C1_lo = 0
        C1_hi = 0
        Q_lo = 0
        Q_hi = 0
        tri_lo = 0
        tri_hi = 0
        cross_coll = 0
        pi_lo = 0
        pi_hi = 0
        pi_both = 0
        del_either = 0
        del_both = 0
        de_either = 0

        for r in range(1, 2 * N - 1, 2):
            if not coprime_via_primes(r, n_primes):
                continue
            xm = N * N - r
            xp = N * N + r
            if not (is_b_rough(xm, b_cbrt_primes) and is_b_rough(xp, b_cbrt_primes)):
                continue
            dpm, sqfm, omm = prime_factors_and_sqfree(xm, bank)
            dpp, sqfp, omp = prime_factors_and_sqfree(xp, bank)
            M_on += 1
            rm = 1 << (len(dpm) - 1)
            rp = 1 << (len(dpp) - 1)
            C1_lo += rm
            C1_hi += rp
            if not sqfm:
                Q_lo += 1
            if not sqfp:
                Q_hi += 1
            if len(dpm) >= 3:
                tri_lo += 1
            if len(dpp) >= 3:
                tri_hi += 1
            if set(dpm) & set(dpp):
                cross_coll += 1
            pm = (omm == 1)
            pp = (omp == 1)
            if pm:
                pi_lo += 1
            if pp:
                pi_hi += 1
            if pm and pp:
                pi_both += 1
            # Zero-prime controls (keep ONLY pairs where NEITHER arm is prime!)
            if (not pm) and (not pp):
                del_either += (2 - rm) + (2 - rp)
                del_both += (2 - rm) + (2 - rp) - 1
            if (omm % 2 == 0) and (omp % 2 == 0):
                de_either += 2 * ((2 - rm) + (2 - rp))

        either_score = 4 * M_on - C1_lo - C1_hi
        join_score = 3 * M_on - C1_lo - C1_hi

        # Paired EFT-OFF at `sqrt(N)` cutoff on the exact same bilateral carrier
        off_q_tri = 0
        for r in range(1, 2 * N - 1, 2):
            if not coprime_via_primes(r, n_primes):
                continue
            xm = N * N - r
            xp = N * N + r
            if not (is_b_rough(xm, b_sqrt_primes) and is_b_rough(xp, b_sqrt_primes)):
                continue
            dpm, sqfm, _ = prime_factors_and_sqfree(xm, bank)
            dpp, sqfp, _ = prime_factors_and_sqfree(xp, bank)
            if (not sqfm) or (not sqfp) or len(dpm) >= 3 or len(dpp) >= 3:
                off_q_tri += 1
        total_off_leaks += off_q_tri

        row_ok = (
            Q_lo == 0
            and Q_hi == 0
            and tri_lo == 0
            and tri_hi == 0
            and cross_coll == 0
            and either_score == pi_lo + pi_hi
            and join_score == pi_lo + pi_hi - M_on
            and join_score <= pi_both
            and del_either <= 0
            and del_both <= 0
            and de_either <= 0
        )
        if not row_ok:
            all_ok = False
        rows.append({
            "N": N,
            "b_cbrt": b_cbrt,
            "M_bilateral_ON": M_on,
            "either_score_4M_sub_C1": either_score,
            "pi_lo_plus_pi_hi": pi_lo + pi_hi,
            "join_score_3M_sub_C1": join_score,
            "pi_both_Goldbach_2N2": pi_both,
            "Q_pow_arms_ON": Q_lo + Q_hi,
            "triprimes_arms_ON": tri_lo + tri_hi,
            "cross_arm_collisions_ON": cross_coll,
            "deleted_either_ctrl": del_either,
            "deleted_both_ctrl": del_both,
            "double_even_ctrl": de_either,
            "sqrt_OFF_qpow_or_tri_leaks": off_q_tri,
        })

    return {
        "all_ok": bool(all_ok and total_off_leaks > 0),
        "total_off_leaks_at_sqrt": total_off_leaks,
        "rows": rows,
    }


def live_weight_2_60(m_start: int, c_prev: int, c_cur: int) -> int:
    num = (65536 * 65536) << SCALE_SHIFT
    den = live_rung(m_start, c_prev) * live_rung(m_start, c_cur)
    q, r = divmod(num, den)
    return q + (1 if r else 0)


def rho_twin_mod_wheel(w_primes: List[int], delta: int) -> Tuple[int, int]:
    """Exact `#010/#013` Wave-0 twin-admissible residue count `rho(W, delta)` and period `W`."""
    W = 1
    rho = 1
    for q in w_primes:
        W *= q
        rho *= (q - 1) if eft_pulse(q, delta) == 1 else (q - 2)
    return W, rho


def telescoped_subwheel_lag_ub(K: int, delta: int, wheel_chain: List[List[int]]) -> int:
    """
    100% PURE-`N` SOUND, PHASE-FREE ANCHORED SUB-WHEEL TELESCOPING UPPER BOUND on `lagHitCount S delta`
    over ANY contiguous progression of length `K`!
    Proof: Partition `[0, K)` into `q_j` full blocks of length `W_j` (each containing EXACTLY `rho(W_j, delta)`
    admissible pairs!) plus one remainder interval of length `r_j = K % W_j`, then recursively slice the
    remainder using strictly smaller sub-wheels `W_{j-1} | W_j` down to `1`!
    Also takes `min` with `ceil(K / W_j) * rho(W_j, delta)` whenever `r_j` is close to `W_j` (since a single
    partial `W_j`-block can never contain more than `rho(W_j, delta)` hits!).
    """
    if K <= 0:
        return 0
    best = K
    # Recursive greedy descending chain from every starting rung in `wheel_chain`
    for start_idx in range(len(wheel_chain)):
        rem = K
        acc = 0
        for idx in range(start_idx, -1, -1):
            w_primes = wheel_chain[idx]
            W, rho = rho_twin_mod_wheel(w_primes, delta)
            if rem >= W:
                q_blk, rem = divmod(rem, W)
                acc += q_blk * rho
            # Check capping the entire remaining `rem < W` by a single `rho(W, delta)` block
            if acc + min(rem, rho) < best:
                best = acc + min(rem, rho)
        if acc + rem < best:
            best = acc + rem
    return best


def bonferroni_2ray_lag_ub(K: int, delta: int, active_primes: List[int]) -> int:
    """
    100% PURE-`N` SOUND, PHASE-FREE 2-RAY BONFERRONI UPPER BOUND on `lagHitCount S delta` over `[0, K)`:
      `|A_0 \\ U_{q in Q} B_q| <= K - sum_{q in Q} nu_q * floor(K/q) + sum_{q1 < q2 in Q} nu_{q1}*nu_{q2}*ceil(K/(q1*q2))`
    where `nu_q = 1` if `q | delta` else `2`.
    We greedily build `Q subset active_primes` (taking ONLY primes `q <= K` whose marginal gain
    `nu_q * floor(K/q) - sum_{q' in Q} nu_q * nu_{q'} * ceil(K/(q*q')) > 0`), guaranteeing monotonicity `<= K`
    and 100% soundness for EVERY `(K, delta, u_start)`!
    """
    if K <= 0:
        return 0
    chosen: List[Tuple[int, int]] = []  # (q, nu_q)
    cur_ub = K
    for q in active_primes:
        if q > K:
            break
        nu = 1 if eft_pulse(q, delta) == 1 else 2
        gain = nu * (K // q)
        if gain == 0:
            continue
        pair_cost = 0
        for q2, nu2 in chosen:
            prod = q * q2
            ceil_div = (K + prod - 1) // prod
            pair_cost += nu * nu2 * ceil_div
        if gain > pair_cost:
            chosen.append((q, nu))
            cur_ub -= (gain - pair_cost)
    return max(0, cur_ub)


def exact_phase_locked_lag_hits(
    u_start: int, step: int, m_slots: int, lag_cut: int, active_q: List[int]
) -> Tuple[int, List[int]]:
    """Exact `#010/#013` phase-locked surviving slot set and exact `lagHitCount` per `Delta > lag_cut`."""
    if m_slots <= lag_cut + 1:
        return 0, []
    alive = [True] * m_slots
    for i in range(m_slots):
        u = u_start + i * step
        for q in active_q:
            if eft_pulse(q, u) == 1:
                alive[i] = False
                break
    tot_2x = 0
    per_delta: List[int] = []
    for delta in range(lag_cut + 1, m_slots):
        cnt = 0
        for i in range(m_slots - delta):
            if alive[i] and alive[i + delta]:
                cnt += 1
        per_delta.append(cnt)
        tot_2x += 2 * cnt
    return tot_2x, per_delta


def run_part1c_short_prog_ip_openband(
    bank: List[int], op_counts: Dict[str, int]
) -> Dict[str, object]:
    ns = [10_000, 30_030, 100_000, 510_510]
    lag_cut = 4
    rows: List[Dict[str, object]] = []
    all_sound = True
    total_underestimates = 0
    beats_ytrim_all = True
    beats_blind_w13_all = True

    for N in ns:
        sqrt_n = math.isqrt(N)
        cbrt_u = icbrt_nat(N * N + 2 * N)

        for cut_name, b_cut, wall in (("sqrt", sqrt_n, 251.96), ("cbrt", cbrt_u, 161.97)):
            towers = scan_shell_factor_towers(N, b_cut, bank)
            for chart in ("C5", "C3"):
                op_counts["#ShortProgIp_AnchoredTwoRay_Shell"] += 1
                step = chart_spacing_period(chart)
                min_q = 3 if chart == "C5" else 5
                wheel_base_primes = [q for q in (3, 5, 7, 11, 13, 17) if q >= min_q and q <= b_cut]
                wheel_chain = [wheel_base_primes[:j] for j in range(1, len(wheel_base_primes) + 1)]
                w13_primes = [q for q in (3, 5, 7, 11, 13) if q >= min_q and q <= b_cut]
                b_active_q = [q for q in bank if min_q <= q <= b_cut]

                # Build physical fibers on `quadCarrier P_acc N b_cut`
                addr_owner: Dict[int, int] = {}
                for x, (tw, cof) in towers.items():
                    dp = exact_distinct_primes(tw, cof)
                    if not all(chart_accept_fn(chart, q) for q in dp):
                        continue
                    addr_owner[x] = tw[0] if tw else 0

                m_start = len(addr_owner)
                fibers: Dict[int, List[int]] = {}
                for x, fp in addr_owner.items():
                    if fp > 0:
                        fibers.setdefault(fp, []).append(x)
                for fp in fibers:
                    fibers[fp].sort()

                acc_primes = [p for p in bank if b_cut < p <= N and chart_accept_fn(chart, p)]
                cur = m_start

                e_act = 0
                e_flat = 0
                e_ytrim = 0
                e_blind_w13 = 0
                e_tele_pf = 0
                e_tele_bonf_pf = 0
                e_phase_w13 = 0
                e_phase_bcut = 0
                bonf_wins_lags = 0
                total_lags = 0

                for p in acc_primes:
                    xs = fibers.get(p)
                    k_phys = len(xs) if xs else 0
                    c_prev = cur
                    c_cur = cur - k_phys
                    cur = c_cur
                    w_hi = live_weight_2_60(m_start, c_prev, c_cur)
                    pw = p * w_hi

                    open_2x = 0
                    if k_phys >= 2:
                        step_p = step * p
                        for i in range(k_phys):
                            xi = xs[i]
                            for j in range(i + 1, k_phys):
                                if (xs[j] - xi) // step_p > lag_cut:
                                    open_2x += 2
                    e_act += pw * open_2x

                    u_lo = (N * N) // p + 1
                    u_hi = (N * N + 2 * N) // p
                    rem_u = (1 - u_lo) % step
                    u_start = u_lo + rem_u
                    m_slots = ((u_hi - u_start) // step + 1) if u_start <= u_hi else 0
                    if m_slots <= lag_cut + 1:
                        continue

                    flat_2x = 2 * m_slots * (m_slots - (lag_cut + 1))
                    ytrim_2x = (m_slots - (lag_cut + 1)) * (m_slots - lag_cut)
                    e_flat += pw * flat_2x
                    e_ytrim += pw * ytrim_2x

                    # Exact phase-locked W_13 and full b_cut screened lag hits
                    w13_ex_2x, _ = exact_phase_locked_lag_hits(u_start, step, m_slots, lag_cut, w13_primes)
                    bcut_ex_2x, bcut_per_d = exact_phase_locked_lag_hits(u_start, step, m_slots, lag_cut, b_active_q)
                    e_phase_w13 += pw * w13_ex_2x
                    e_phase_bcut += pw * bcut_ex_2x

                    # Lag-by-lag phase-free bounds
                    blind_w13_2x = 0
                    tele_2x = 0
                    tele_bonf_2x = 0
                    for idx_d, delta in enumerate(range(lag_cut + 1, m_slots)):
                        total_lags += 1
                        K = m_slots - delta
                        W13, rho13 = rho_twin_mod_wheel(w13_primes, delta)
                        blind_ub = ((K + W13 - 1) // W13) * rho13
                        tele_ub = telescoped_subwheel_lag_ub(K, delta, wheel_chain)
                        bonf_ub = bonferroni_2ray_lag_ub(K, delta, b_active_q)
                        comb_ub = min(tele_ub, bonf_ub)
                        if bonf_ub < tele_ub:
                            bonf_wins_lags += 1
                        # Pointwise lag-level soundness audit against actual `b_cut`-screened lag hits!
                        if bcut_per_d[idx_d] > comb_ub or comb_ub > tele_ub or tele_ub > K:
                            all_sound = False
                            total_underestimates += 1
                        blind_w13_2x += 2 * blind_ub
                        tele_2x += 2 * tele_ub
                        tele_bonf_2x += 2 * comb_ub

                    if not (open_2x <= bcut_ex_2x <= w13_ex_2x and bcut_ex_2x <= tele_bonf_2x <= tele_2x <= ytrim_2x <= flat_2x):
                        all_sound = False
                        total_underestimates += 1

                    e_blind_w13 += pw * blind_w13_2x
                    e_tele_pf += pw * tele_2x
                    e_tele_bonf_pf += pw * tele_bonf_2x

                f_act = e_act / SCALE_ONE
                f_flat = e_flat / SCALE_ONE
                f_ytrim = e_ytrim / SCALE_ONE
                f_blind = e_blind_w13 / SCALE_ONE
                f_tele = e_tele_pf / SCALE_ONE
                f_comb = e_tele_bonf_pf / SCALE_ONE
                f_pw13 = e_phase_w13 / SCALE_ONE
                f_pbcut = e_phase_bcut / SCALE_ONE

                if f_comb > f_ytrim + 1e-12:
                    beats_ytrim_all = False
                if f_comb >= f_blind and f_blind > 0:
                    beats_blind_w13_all = False

                rows.append({
                    "N": N,
                    "cut": cut_name,
                    "b_cut": b_cut,
                    "wall": wall,
                    "chart": chart,
                    "M_start": m_start,
                    "E_open_actual": round(f_act, 4),
                    "EFT_OFF_flat": round(f_flat, 4),
                    "v367_yTrim": round(f_ytrim, 4),
                    "EFT_OFF_blind_W13": round(f_blind, 4),
                    "EFT_ON_phaseFree_tele": round(f_tele, 4),
                    "EFT_ON_phaseFree_tele_bonf": round(f_comb, 4),
                    "EFT_ON_phaseLocked_W13": round(f_pw13, 4),
                    "EFT_ON_phaseLocked_bcut": round(f_pbcut, 4),
                    "phaseFree_vs_yTrim_cut_x": round(f_ytrim / max(f_comb, 1e-9), 2),
                    "phaseFree_vs_blindW13_cut_x": round(f_blind / max(f_comb, 1e-9), 2),
                    "phaseFree_under_wall": bool(f_comb < wall),
                    "phaseLocked_bcut_under_wall": bool(f_pbcut < wall),
                    "bonf_improved_lags": bonf_wins_lags,
                    "total_lags": total_lags,
                })

    return {
        "all_ok": bool(all_sound and total_underestimates == 0 and beats_ytrim_all and beats_blind_w13_all),
        "total_underestimates": total_underestimates,
        "beats_ytrim_all": beats_ytrim_all,
        "beats_blind_w13_all": beats_blind_w13_all,
        "rows": rows,
    }


def main() -> None:
    t0 = time.time()
    print("=== v3.75 Research Lab · Probe 1 (Burner 2 — Legendre Clear-Shell Extinction & Short-Prog I_p) ===")
    bank = recursive_prime_wave_bank(510_600)
    op_counts: Dict[str, int] = {
        "#ClearShell_SingleCubeRoot_Scan": 0,
        "#ClearShell_BilateralCubeRoot_Scan": 0,
        "#ShortProgIp_AnchoredTwoRay_Shell": 0,
    }

    p1a = run_part1a_single_shell_clear_extinction(bank, op_counts)
    print(
        f"[Part 1A] Single-shell cube-root extinction: cases={p1a['total_cases']} "
        f"exact={p1a['on_identity_exact']}/{p1a['total_cases']} "
        f"Q_pow_ON={p1a['on_qpow_total']} tri_ON={p1a['on_triprime_total']} "
        f"ctrl_FP=({p1a['on_deleted_fp']},{p1a['on_double_even_fp']}) | "
        f"sqrt_OFF: Q_pow={p1a['off_qpow_total_at_sqrt']} tri={p1a['off_triprime_total_at_sqrt']} "
        f"id_fails={p1a['off_identity_fail_cases_at_sqrt']} -> ok={p1a['all_ok']}"
    )
    for r in p1a["ladder_rows"]:
        if r["N"] in (210, 5040, 12766, 30030):
            print(
                f"  N={r['N']:5d} {r['chart']}: b={r['b_cbrt']:4d} M={r['M_cbrt_ON']:5d} "
                f"2M-C1={r['pure_2M_sub_C1_ON']:5d}==pi({r['pi_chart_ON']:5d}) "
                f"P2={r['pure_P2_composites_ON']:5d} Q={r['Q_pow_ON']} tri={r['triprimes_ON']} "
                f"(sqrt_OFF: Q={r['Q_pow_sqrt_OFF']} tri={r['triprimes_sqrt_OFF']} err={r['pure_2M_sub_C1_err_sqrt_OFF']})"
            )

    p1b = run_part1b_bilateral_clear_extinction(bank, op_counts)
    print(
        f"[Part 1B] Bilateral cube-root extinction: ok={p1b['all_ok']} "
        f"(sqrt_OFF leaks={p1b['total_off_leaks_at_sqrt']})"
    )
    for r in p1b["rows"]:
        print(
            f"  N={r['N']:4d}: M={r['M_bilateral_ON']:4d} 4M-C1={r['either_score_4M_sub_C1']:4d}=={r['pi_lo_plus_pi_hi']:4d} "
            f"3M-C1={r['join_score_3M_sub_C1']:4d}<=pi_both({r['pi_both_Goldbach_2N2']:3d}) "
            f"Q={r['Q_pow_arms_ON']} tri={r['triprimes_arms_ON']} xcoll={r['cross_arm_collisions_ON']} "
            f"(sqrt_OFF leaks={r['sqrt_OFF_qpow_or_tri_leaks']})"
        )

    p1c = run_part1c_short_prog_ip_openband(bank, op_counts)
    print(
        f"[Part 1C] Short-prog I_p anchored+2-ray openBandEnergy: ok={p1c['all_ok']} "
        f"underest={p1c['total_underestimates']} beats_yTrim={p1c['beats_ytrim_all']} "
        f"beats_blindW13={p1c['beats_blind_w13_all']}"
    )
    for r in p1c["rows"]:
        print(
            f"  N={r['N']:6d} {r['cut']:4s} {r['chart']}: act={r['E_open_actual']:7.4f} "
            f"bcut_lock={r['EFT_ON_phaseLocked_bcut']:8.4f} W13_lock={r['EFT_ON_phaseLocked_W13']:8.4f} "
            f"pf_tele+bonf={r['EFT_ON_phaseFree_tele_bonf']:9.3f} (vs yTrim={r['v367_yTrim']:9.2f} "
            f"blindW13={r['EFT_OFF_blind_W13']:10.2f}, {r['phaseFree_vs_yTrim_cut_x']}x/{r['phaseFree_vs_blindW13_cut_x']}x) "
            f"wall={r['wall']} pf<wall={r['phaseFree_under_wall']} lock<wall={r['phaseLocked_bcut_under_wall']}"
        )

    all_ok_val = bool(p1a["all_ok"] and p1b["all_ok"] and p1c["all_ok"])
    out = {
        "probe": "probe1_legendre_clear_shell_and_short_prog_ip",
        "elapsed_sec": round(time.time() - t0, 3),
        "all_ok": all_ok_val,
        "all_checks_ok": all_ok_val,
        "op_counts": op_counts,
        "native_operator_receipts": op_counts,
        "part1a_single_shell_clear_extinction": p1a,
        "part1b_bilateral_clear_extinction": p1b,
        "part1c_short_prog_ip_openband": p1c,
    }
    raw = json.dumps(out, indent=2, sort_keys=True)
    out["receipt_sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    out_path = LAB_DIR / "probe1_legendre_clear_shell_and_short_prog_ip.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"Wrote {out_path.name} (all_ok={out['all_ok']}, elapsed={out['elapsed_sec']}s)")
    if not out["all_ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
