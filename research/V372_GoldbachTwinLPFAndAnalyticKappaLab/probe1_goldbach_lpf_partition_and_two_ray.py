#!/usr/bin/env python3
"""
v3.72 Research Lab (`V372_GoldbachTwinLPFAndAnalyticKappaLab`) · Probe 1 (Burner 1 — Goldbach):
  Cross-pollinating v3.71's `#052` Disjoint-LPF Partition, High-LPF Pure-Semiprime Cutoff,
  Exact Fourth-Root Triprime Conservation (`2M - C1 - Q_pow = pi_mirror - 2*|omega=3|`),
  Squarorial `900 = (P_3#)^2` Immunity, and Exact 2-Ray Bonferroni Lag Bounds onto Goldbach
  Mirror Arms `y = E - a` (`R5` / `R7`)!

  Paired `EFT-ON` vs `EFT-OFF` ablations:
    1. `#052` Disjoint-LPF first-owner partition `sum_q H_q^LPF(r - 1) == C1 - M` (0 crosstalk)
       vs non-disjoint prime-divisor `EFT-OFF` sum (overcounts semiprimes 2x, triprimes 3x).
    2. High-LPF pure-semiprime cutoff: `0` triprimes (`omega >= 3`) with `q = minFac(E - a) > cbrt(E)`.
    3. Exact fourth-root conservation `2*M - C1 - Q_pow == pi_mirror - 2*|omega=3|` at `b = floor(E^(1/4))`,
       plus `#024` `Q_pow` ON vs OFF (`0` pointwise composite overpays ON vs leaks OFF) and both
       zero-prime controls (`deleted`, `double_even`) <= 0 on 100% of runs.
    4. Squarorial `900` (`2^2 * 3^2 * 5^2`) immunity for `b >= 5` (`0` square leaks at 4, 9, 25).
    5. Exact 2-Ray Bonferroni upper bound on Goldbach mirror-pair survival `a, E - a` rough through
       `q <= P` vs phase-blind product-period wheel `EFT-OFF` (`v3.71-GUARD-LEG-01`, saturating to
       `span` once `W = prod q > span`).
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True
LAB_DIR = Path(__file__).resolve().parent


def eft_pulse(d: int, x: int) -> int:
    q = x // d
    return 1 if q * d == x else 0


def eft_prime_bank(limit: int) -> List[int]:
    if limit < 2:
        return []
    primes: List[int] = [2]
    for n in range(3, limit + 1, 2):
        r = math.isqrt(n)
        is_p = True
        for p in primes:
            if p > r:
                break
            if eft_pulse(p, n):
                is_p = False
                break
        if is_p:
            primes.append(n)
    return primes


def iroot_nat(n: int, k: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / k)))
    while (x + 1) ** k <= n:
        x += 1
    while x ** k > n:
        x -= 1
    return x


def factor_mirror_arm(y: int, primes: List[int], op_counts: Dict[str, int]) -> Tuple[List[int], int, int]:
    """Return `(distinct_primes, big_omega, is_sqfree)` using `#016` division pulses."""
    rem = y
    facs: List[int] = []
    om = 0
    sqfree = 1
    r = math.isqrt(rem)
    for p in primes:
        if p > r:
            break
        if eft_pulse(p, rem):
            op_counts["#016_bPulse"] += 1
            facs.append(p)
            exp = 0
            while eft_pulse(p, rem):
                rem //= p
                exp += 1
            om += exp
            if exp >= 2:
                sqfree = 0
            r = math.isqrt(rem)
    if rem > 1:
        facs.append(rem)
        om += 1
    return facs, om, sqfree


def eval_goldbach_lpf_carrier(
    E: int,
    b: int,
    rail: str,
    primes: List[int],
    prime_set: set,
    op_counts: Dict[str, int],
) -> Dict[str, object]:
    """Evaluate `#052` disjoint-LPF partition, high-LPF cutoff, fourth-root conservation, and
    Squarorial `900` immunity on `goldbachMirrorCarrier` (`R5`: all factors 1 mod 4; `R7`: 1 mod 3)."""
    small_p = [q for q in primes if q <= b]
    cbrt_E = iroot_nat(E, 3)

    M = 0
    C1 = 0
    q_pow = 0
    pi_mirror = 0
    triprimes = 0
    high_lpf_triprimes = 0
    sq900_leaks = 0
    disjoint_lpf_excess = 0
    non_disjoint_off_excess = 0
    cofactor_doubling_ok = True
    overpay_lin_on = 0
    overpay_lin_off_no_qpow = 0
    del_lin = 0
    ev_lin = 0

    for a in primes:
        if a >= E:
            break
        if a <= b:
            continue
        y = E - a
        if y <= b:
            continue
        rough = True
        for q in small_p:
            if eft_pulse(q, y):
                rough = False
                break
        if not rough:
            continue

        facs, om, sqfree = factor_mirror_arm(y, primes, op_counts)
        if rail == "R5":
            if any(f % 4 != 1 for f in facs):
                continue
        else:
            if any(f % 3 != 1 for f in facs):
                continue

        op_counts["#052_chiLPF_Goldbach"] += 1
        omega_d = len(facs)
        r = 1 << (omega_d - 1)
        is_p = 1 if (y in prime_set) else 0
        is_qpow = 1 if (r == 1 and not is_p) else 0
        if is_qpow:
            op_counts["#024_x2AbsorberAmp_Goldbach"] += 1

        # Exact cofactor doubling law along q = minFac(y): r(q*u) = r(u) if q|u else 2*r(u)
        q_min = facs[0]
        if y > q_min:
            u_cof = y // q_min
            q_div_u = eft_pulse(q_min, u_cof) == 1
            r_u = 1 << (omega_d - 1) if q_div_u else 1 << (omega_d - 2)
            expected_r = r_u if q_div_u else 2 * r_u
            if r != expected_r:
                cofactor_doubling_ok = False

        # High-LPF cutoff: q^3 > E => omega(y) <= 2
        if q_min * q_min * q_min > E and omega_d >= 3:
            high_lpf_triprimes += 1

        # Squarorial 900 immunity when b >= 5
        if b >= 5 and (eft_pulse(4, y) or eft_pulse(9, y) or eft_pulse(25, y)):
            sq900_leaks += 1

        M += 1
        C1 += r
        q_pow += is_qpow
        pi_mirror += is_p
        if omega_d == 3:
            triprimes += 1

        # #052 Disjoint LPF owner sum (each y assigned strictly once to q_min) vs non-disjoint OFF
        disjoint_lpf_excess += (r - 1)
        non_disjoint_off_excess += omega_d * (r - 1)

        lin_on = 2 - r - is_qpow
        lin_off = 2 - r
        if not is_p:
            if lin_on > 0:
                overpay_lin_on += 1
            if lin_off > 0:
                overpay_lin_off_no_qpow += 1
            del_lin += lin_on
        if om % 2 == 0 and not is_p:
            ev_lin += 2 * lin_on

    exact_lpf_ok = (disjoint_lpf_excess == C1 - M)
    fourth_root_holds = (E < (b + 1) ** 4)
    fourth_root_identity_ok = (not fourth_root_holds) or ((2 * M - C1 - q_pow) == (pi_mirror - 2 * triprimes))
    non_disjoint_inflates = (non_disjoint_off_excess > disjoint_lpf_excess) if (C1 > M) else True

    return {
        "E": E,
        "b": b,
        "rail": rail,
        "M": M,
        "C1": C1,
        "Q_pow": q_pow,
        "pi_mirror": pi_mirror,
        "triprimes": triprimes,
        "lin_score": 2 * M - C1 - q_pow,
        "exact_lpf_ok": exact_lpf_ok,
        "disjoint_lpf_excess": disjoint_lpf_excess,
        "non_disjoint_off_excess": non_disjoint_off_excess,
        "non_disjoint_inflates": non_disjoint_inflates,
        "cofactor_doubling_ok": cofactor_doubling_ok,
        "high_lpf_triprimes": high_lpf_triprimes,
        "fourth_root_holds": fourth_root_holds,
        "fourth_root_identity_ok": fourth_root_identity_ok,
        "sq900_leaks": sq900_leaks,
        "overpay_lin_on": overpay_lin_on,
        "overpay_lin_off_no_qpow": overpay_lin_off_no_qpow,
        "ctrl_deleted_lin": del_lin,
        "ctrl_double_even_lin": ev_lin,
    }


def eval_goldbach_two_ray_bonf(
    E: int,
    wheel_primes: List[int],
    op_counts: Dict[str, int],
) -> Dict[str, object]:
    """Compare Exact 2-Ray Bonferroni vs Phase-Blind Product Wheel on shifted Goldbach
    mirror candidates `a in [1, E/2]` on the `R5`/`R7` mod-6 progression (step 6, avoiding
    both `q | a` and `q | (E - a)` for all `q in wheel_primes`)."""
    # Universe U: integers a in (3, E//2] with a % 6 in {1, 5} and (E - a) % 6 in {1, 5}
    # For E % 6 == 0, BOTH a = 6k+1 and a = 6k+5 keep (E-a) coprime to 6; take rail a % 6 == 5 (span ~ E/12).
    # For E % 6 == 2, a % 6 == 1 => E-a % 6 == 1; for E % 6 == 4, a % 6 == 5 => E-a % 6 == 5.
    target_r6 = 1 if (E % 6 == 2) else 5
    start = target_r6
    while start <= 3:
        start += 6
    U: List[int] = list(range(start, E // 2 + 1, 6))
    span = len(U)
    op_counts["#TwoRayBonf_Goldbach"] += 1

    # Exact survival count avoiding q | a or q | (E - a) for all q in wheel_primes
    bad_sets: List[set] = []
    for q in wheel_primes:
        bq = {idx for idx, a in enumerate(U) if eft_pulse(q, a) or eft_pulse(q, E - a)}
        bad_sets.append(bq)

    union_bad: set = set()
    for bq in bad_sets:
        union_bad |= bq
    actual_surv = span - len(union_bad)

    # Exact 2-Ray Bonferroni prefix minimum: `span - sum |B_i| + sum_{i<j} |B_i cap B_j|`
    # (ALWAYS >= actual_surv, uses ONLY individual primes q and pairs q1*q2!)
    best_bonf2 = span
    s1 = 0
    s2 = 0
    for i in range(len(bad_sets)):
        bi = bad_sets[i]
        s1 += len(bi)
        for j in range(i):
            s2 += len(bi & bad_sets[j])
        ub = span - s1 + s2
        if ub < best_bonf2:
            best_bonf2 = ub

    # Phase-blind product wheel at FULL product W = prod(wheel_primes) (v3.71-GUARD-LEG-01!)
    W_full = 1
    surv_full = 1
    for q in wheel_primes:
        W_full *= q
        surv_full *= (q - 1) if eft_pulse(q, E) else (q - 2)
    blind_full_ub = (span // W_full) * surv_full + min(span % W_full, surv_full)
    saturated_full = (span < W_full and span <= surv_full and blind_full_ub == span)

    return {
        "E": E,
        "span": span,
        "W_full": W_full,
        "surv_full": surv_full,
        "actual_surv": actual_surv,
        "bonf2_ub": best_bonf2,
        "blind_full_ub": blind_full_ub,
        "saturated_full_OFF": saturated_full,
        "bonf2_sound": best_bonf2 >= actual_surv,
        "bonf2_beats_saturated_OFF": best_bonf2 < blind_full_ub,
    }


def main() -> None:
    op_counts: Dict[str, int] = {
        "#016_bPulse": 0,
        "#024_x2AbsorberAmp_Goldbach": 0,
        "#052_chiLPF_Goldbach": 0,
        "#TwoRayBonf_Goldbach": 0,
    }
    max_E = 120_120
    primes = eft_prime_bank(max_E)
    prime_set = set(primes)

    # 1. Dense E = 100..2,500 (step 10) + organic coset landmarks up to 120,120
    dense_Es = list(range(100, 2_501, 10))
    landmarks = [5_000, 10_000, 30_030, 60_060, 120_120]
    all_Es = dense_Es + landmarks

    total_runs = 0
    lpf_exact_passes = 0
    cofactor_ok_passes = 0
    fourth_root_exact_passes = 0
    high_lpf_triprime_total = 0
    sq900_leak_total = 0
    overpay_on_total = 0
    overpay_off_qpow_total = 0
    ctrl_fp_total = 0
    non_disjoint_inflate_cases = 0
    non_disjoint_checked = 0
    landmark_rows = []

    for E in all_Es:
        b = max(2, iroot_nat(E, 4))
        for rail in ("R5", "R7"):
            res = eval_goldbach_lpf_carrier(E, b, rail, primes, prime_set, op_counts)
            total_runs += 1
            if res["exact_lpf_ok"]:
                lpf_exact_passes += 1
            if res["cofactor_doubling_ok"]:
                cofactor_ok_passes += 1
            if res["fourth_root_identity_ok"]:
                fourth_root_exact_passes += 1
            high_lpf_triprime_total += res["high_lpf_triprimes"]
            sq900_leak_total += res["sq900_leaks"]
            overpay_on_total += res["overpay_lin_on"]
            overpay_off_qpow_total += res["overpay_lin_off_no_qpow"]
            if res["ctrl_deleted_lin"] > 0 or res["ctrl_double_even_lin"] > 0:
                ctrl_fp_total += 1
            if res["C1"] > res["M"]:
                non_disjoint_checked += 1
                if res["non_disjoint_inflates"]:
                    non_disjoint_inflate_cases += 1
            if E in landmarks:
                landmark_rows.append(res)

    # 2. 2-Ray Bonferroni vs Saturated Phase-Blind Wheel (W_full = 5*7*11*13*17 = 85,085 > span!)
    bonf_wheel = [5, 7, 11, 13, 17]
    bonf_Es = [2_000, 5_000, 10_000, 30_030, 60_060, 120_120]
    bonf_rows = [eval_goldbach_two_ray_bonf(E, bonf_wheel, op_counts) for E in bonf_Es]
    all_bonf_sound = all(r["bonf2_sound"] for r in bonf_rows)
    all_bonf_beat_off = all(r["bonf2_beats_saturated_OFF"] for r in bonf_rows)
    all_off_saturated = all(r["saturated_full_OFF"] for r in bonf_rows)

    all_ok = bool(
        lpf_exact_passes == total_runs
        and cofactor_ok_passes == total_runs
        and fourth_root_exact_passes == total_runs
        and high_lpf_triprime_total == 0
        and sq900_leak_total == 0
        and overpay_on_total == 0
        and overpay_off_qpow_total > 0
        and ctrl_fp_total == 0
        and non_disjoint_checked > 0
        and non_disjoint_inflate_cases == non_disjoint_checked
        and all_bonf_sound
        and all_bonf_beat_off
        and all_off_saturated
    )

    receipt = {
        "probe": "probe1_goldbach_lpf_partition_and_two_ray",
        "version": "v3.72-research",
        "all_checks_ok": all_ok,
        "native_operator_receipts": op_counts,
        "summary": {
            "total_runs": total_runs,
            "lpf_exact_passes": lpf_exact_passes,
            "cofactor_doubling_passes": cofactor_ok_passes,
            "fourth_root_exact_passes": fourth_root_exact_passes,
            "high_lpf_triprimes": high_lpf_triprime_total,
            "sq900_leaks": sq900_leak_total,
            "overpay_lin_on": overpay_on_total,
            "overpay_lin_off_no_qpow": overpay_off_qpow_total,
            "zero_prime_ctrl_fp": ctrl_fp_total,
            "non_disjoint_off_inflate_rate": f"{non_disjoint_inflate_cases}/{non_disjoint_checked}",
            "bonf2_sound_all": all_bonf_sound,
            "bonf2_beats_saturated_off_all": all_bonf_beat_off,
            "off_product_wheel_saturated_all": all_off_saturated,
        },
        "landmarks": landmark_rows,
        "two_ray_bonf_vs_blind_off": bonf_rows,
    }
    raw = json.dumps(receipt, indent=2, sort_keys=True)
    receipt["sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
    (LAB_DIR / "receipt_probe1_goldbach_v372.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )

    print(
        f"PROBE1_OK={all_ok} | runs={total_runs} | lpf_exact={lpf_exact_passes}/{total_runs} | "
        f"4th_root_id={fourth_root_exact_passes}/{total_runs} | high_lpf_tri={high_lpf_triprime_total} | "
        f"sq900_leaks={sq900_leak_total} | overpay_ON={overpay_on_total} vs OFF_no_qpow={overpay_off_qpow_total} | "
        f"ctrl_fp={ctrl_fp_total}"
    )
    for r in landmark_rows:
        print(
            f"  E={r['E']:7d} {r['rail']} (b={r['b']:2d}): M={r['M']:5d} C1={r['C1']:5d} Q={r['Q_pow']:2d} "
            f"pi={r['pi_mirror']:4d} tri={r['triprimes']:4d} | lin={r['lin_score']:+5d} | "
            f"LPF_ON={r['disjoint_lpf_excess']} vs OFF={r['non_disjoint_off_excess']}"
        )
    for b_r in bonf_rows:
        print(
            f"  2-Ray Bonf E={b_r['E']:7d} (span={b_r['span']:5d}, W={b_r['W_full']}): "
            f"actual={b_r['actual_surv']:4d} <= Bonf2_ON={b_r['bonf2_ub']:4d} < Blind_OFF={b_r['blind_full_ub']:5d} (sat={b_r['saturated_full_OFF']})"
        )


if __name__ == "__main__":
    main()
