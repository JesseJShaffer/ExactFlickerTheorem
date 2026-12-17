#!/usr/bin/env python3
"""
v3.72 Research Lab (`V372_GoldbachTwinLPFAndAnalyticKappaLab`) · Probe 2 (Burner 2 — Twin Primes):
  Cross-pollinating v3.71's `#052` Disjoint-LPF Partition (with Cross-Arm Zero Crosstalk
  `chiLPF(x, q) * chiLPF(x+2, q) == 0`!), High-LPF Pure-Semiprime Cutoff, Bilateral Fourth-Root
  Exact Conservation (`3M - C1,5 - C1,3 - Q5 - Q3 = pi_5 + pi_3 - M - 2*(|omega5=3| + |omega3=3|)`),
  Squarorial `900` Immunity, AND Exact 2-Ray Bonferroni on Localized `[p_n^2, p_{n+1}^2)` Windows!

  Key Discovery Quantified (`TP-GUARD-V357A-04` + `v3.71-GUARD-LEG-01`):
    On EVERY localized first-wave twin window `[p_n^2, p_{n+1}^2)` (`17 <= p_n <= 313`, 59 windows),
    the window's twin-center span `span_6 <= (p_{n+1}^2 - p_n^2)/6` is STRICTLY SMALLER than the
    active primorial period `P_n#` (`span_6 << P_n#`), so phase-blind periodic wheel bounds saturate
    trivially (`blind_ub == span_6`, 0% tightening) on 59/59 windows!
    By contrast, Exact 2-Ray Bonferroni (`twoRay_bonferroni_card_sdiff_biUnion_le`) uses ONLY single
    primes `q` and pairs `q1*q2`, strictly cutting every localized window well below `span_6` with
    ZERO soundness violations!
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


def factor_arm(y: int, primes: List[int], op_counts: Dict[str, int]) -> Tuple[List[int], int]:
    rem = y
    facs: List[int] = []
    om = 0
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
            r = math.isqrt(rem)
    if rem > 1:
        facs.append(rem)
        om += 1
    return facs, om


def eval_bilateral_lpf_block(
    lo: int,
    hi: int,
    b: int,
    primes: List[int],
    prime_set: set,
    op_counts: Dict[str, int],
) -> Dict[str, object]:
    """Evaluate bilateral `(R5, R7)` carrier in `[lo, hi]` (`x ≡ 5 mod 12`, `x+2 ≡ 7 mod 12`,
    both arms `b`-rough and chart-accepted on C5 / C3)."""
    U = hi + 2
    small_p = [q for q in primes if q <= b]
    M = 0
    C1_5 = C1_3 = 0
    Q_5 = Q_3 = 0
    pi_5 = pi_3 = pi_tw = 0
    tri_5 = tri_3 = 0
    cross_arm_collisions = 0
    high_lpf_triprimes = 0
    sq900_leaks = 0
    disjoint_excess = 0
    non_disjoint_off_excess = 0
    overpay_lin_on = 0
    overpay_lin_off_no_qpow = 0
    del_lin = 0
    ev_lin = 0

    x = lo
    while x % 12 != 5:
        x += 1
    while x <= hi:
        y = x + 2
        rough = True
        for q in small_p:
            if eft_pulse(q, x) or eft_pulse(q, y):
                rough = False
                break
        if rough:
            fx, omx = factor_arm(x, primes, op_counts)
            fy, omy = factor_arm(y, primes, op_counts)
            if all(f % 4 == 1 for f in fx) and all(f % 3 == 1 for f in fy):
                op_counts["#052_chiLPF_TwinBilateral"] += 1
                ox, oy = len(fx), len(fy)
                rx, ry = 1 << (ox - 1), 1 << (oy - 1)
                px = 1 if (x in prime_set) else 0
                py = 1 if (y in prime_set) else 0
                qx = 1 if (rx == 1 and not px) else 0
                qy = 1 if (ry == 1 and not py) else 0
                if qx or qy:
                    op_counts["#024_x2AbsorberAmp_Twin"] += 1

                # Cross-arm zero crosstalk: x and x+2 are odd coprime => minFac(x) != minFac(x+2)!
                if fx[0] == fy[0]:
                    cross_arm_collisions += 1

                # High-LPF cutoff: q^3 > U => omega <= 2 on that arm
                if fx[0] ** 3 > U and ox >= 3:
                    high_lpf_triprimes += 1
                if fy[0] ** 3 > U and oy >= 3:
                    high_lpf_triprimes += 1

                # Squarorial 900 immunity on both arms when b >= 5
                if b >= 5:
                    for v in (x, y):
                        if eft_pulse(4, v) or eft_pulse(9, v) or eft_pulse(25, v):
                            sq900_leaks += 1

                M += 1
                C1_5 += rx
                C1_3 += ry
                Q_5 += qx
                Q_3 += qy
                pi_5 += px
                pi_3 += py
                is_tw = 1 if (px and py) else 0
                pi_tw += is_tw
                if ox == 3:
                    tri_5 += 1
                if oy == 3:
                    tri_3 += 1

                disjoint_excess += (rx - 1) + (ry - 1)
                non_disjoint_off_excess += ox * (rx - 1) + oy * (ry - 1)

                lin_on = (2 - rx - qx) + (2 - ry - qy) - 1
                lin_off = (2 - rx) + (2 - ry) - 1
                if not is_tw:
                    if lin_on > 0:
                        overpay_lin_on += 1
                    if lin_off > 0:
                        overpay_lin_off_no_qpow += 1
                    del_lin += lin_on
                if (omx + omy) % 2 == 0 and not is_tw:
                    ev_lin += 2 * lin_on
        x += 12

    lin_sum = 3 * M - C1_5 - C1_3 - Q_5 - Q_3
    fourth_holds = U < (b + 1) ** 4
    fourth_id_ok = (not fourth_holds) or (lin_sum == pi_5 + pi_3 - M - 2 * (tri_5 + tri_3))
    return {
        "lo": lo,
        "hi": hi,
        "U": U,
        "b": b,
        "M": M,
        "C1_5": C1_5,
        "C1_3": C1_3,
        "Q_5": Q_5,
        "Q_3": Q_3,
        "pi_5": pi_5,
        "pi_3": pi_3,
        "pi_tw": pi_tw,
        "tri_5": tri_5,
        "tri_3": tri_3,
        "lin_sum": lin_sum,
        "exact_lpf_ok": disjoint_excess == (C1_5 - M) + (C1_3 - M),
        "disjoint_excess": disjoint_excess,
        "non_disjoint_off_excess": non_disjoint_off_excess,
        "cross_arm_collisions": cross_arm_collisions,
        "high_lpf_triprimes": high_lpf_triprimes,
        "sq900_leaks": sq900_leaks,
        "fourth_root_identity_ok": fourth_id_ok,
        "lin_le_twins": lin_sum <= pi_tw,
        "overpay_lin_on": overpay_lin_on,
        "overpay_lin_off_no_qpow": overpay_lin_off_no_qpow,
        "ctrl_deleted_lin": del_lin,
        "ctrl_double_even_lin": ev_lin,
    }


def eval_localized_window_bonf(
    p_n: int,
    p_next: int,
    active_primes: List[int],
    op_counts: Dict[str, int],
) -> Dict[str, object]:
    """On localized first-wave twin window `[p_n^2, p_{n+1}^2)`, compare Exact 2-Ray Bonferroni
    against Phase-Blind Primorial Wheel (`W_active = prod_{5 <= q <= p_n} q`, `v3.71-GUARD-LEG-01`)."""
    lo = p_n * p_n
    hi = p_next * p_next
    # Twin centers k with lo < 6k - 1 and 6k + 1 < hi
    k_lo = (lo + 2 + 5) // 6
    k_hi = (hi - 2) // 6
    ks = list(range(k_lo, k_hi + 1))
    span = len(ks)
    op_counts["#TwoRayBonf_TwinLocalized"] += 1

    # Active primes q in [5, p_n] (both 2 and 3 already factored into 6k +/- 1)
    wheel_q = [q for q in active_primes if 5 <= q <= p_n]
    bad_sets: List[set] = []
    for q in wheel_q:
        bq = {idx for idx, k in enumerate(ks) if eft_pulse(q, 6 * k - 1) or eft_pulse(q, 6 * k + 1)}
        bad_sets.append(bq)

    union_bad: set = set()
    for bq in bad_sets:
        union_bad |= bq
    actual_twins = span - len(union_bad)

    # Exact 2-Ray Bonferroni prefix minimum across q in wheel_q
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

    # Phase-blind active primorial wheel W = prod(wheel_q), surv = prod(q - 2)
    W_act = 1
    surv_act = 1
    for q in wheel_q:
        W_act *= q
        surv_act *= (q - 2)
    blind_ub = (span // W_act) * surv_act + min(span % W_act, surv_act)
    saturated_off = (span < W_act and span <= surv_act and blind_ub == span)

    return {
        "p_n": p_n,
        "p_next": p_next,
        "span_6": span,
        "actual_twins": actual_twins,
        "bonf2_ub": best_bonf2,
        "blind_active_ub": blind_ub,
        "saturated_off": saturated_off,
        "bonf2_sound": best_bonf2 >= actual_twins,
        "bonf2_strictly_tightens": best_bonf2 < blind_ub,
    }


def main() -> None:
    op_counts: Dict[str, int] = {
        "#016_bPulse": 0,
        "#024_x2AbsorberAmp_Twin": 0,
        "#052_chiLPF_TwinBilateral": 0,
        "#TwoRayBonf_TwinLocalized": 0,
    }
    primes = eft_prime_bank(125_000)
    prime_set = set(primes)

    # 1. Witness check on (125, 127) = (5^3, 127) with b = 3 (125 is 3-rough, caught by #024!)
    wit_125 = eval_bilateral_lpf_block(120, 130, 3, primes, prime_set, op_counts)
    assert wit_125["overpay_lin_on"] == 0 and wit_125["overpay_lin_off_no_qpow"] == 1, wit_125

    # 2. 59 localized first-wave windows [p_n^2, p_{n+1}^2) for 17 <= p_n <= 313
    fw_primes = [p for p in primes if 17 <= p <= 317]
    lpf_exact_cnt = 0
    fourth_id_cnt = 0
    cross_arm_tot = 0
    high_lpf_tri_tot = 0
    sq900_tot = 0
    overpay_on_tot = 0
    ctrl_fp_tot = 0

    bonf_sat_off_cnt = 0
    bonf_sound_cnt = 0
    bonf_tighten_cnt = 0
    bonf_sample_rows = []

    for idx in range(len(fw_primes) - 1):
        p_n = fw_primes[idx]
        p_next = fw_primes[idx + 1]
        lo = p_n * p_n + 1
        hi = p_next * p_next - 2
        b = max(2, iroot_nat(hi + 2, 4))
        blk = eval_bilateral_lpf_block(lo, hi, b, primes, prime_set, op_counts)
        if blk["exact_lpf_ok"]:
            lpf_exact_cnt += 1
        if blk["fourth_root_identity_ok"]:
            fourth_id_cnt += 1
        cross_arm_tot += blk["cross_arm_collisions"]
        high_lpf_tri_tot += blk["high_lpf_triprimes"]
        sq900_tot += blk["sq900_leaks"]
        overpay_on_tot += blk["overpay_lin_on"]
        if blk["ctrl_deleted_lin"] > 0 or blk["ctrl_double_even_lin"] > 0:
            ctrl_fp_tot += 1

        bf = eval_localized_window_bonf(p_n, p_next, primes, op_counts)
        if bf["saturated_off"]:
            bonf_sat_off_cnt += 1
        if bf["bonf2_sound"]:
            bonf_sound_cnt += 1
        if bf["bonf2_strictly_tightens"]:
            bonf_tighten_cnt += 1
        if p_n in (17, 37, 53, 101, 199, 313):
            bonf_sample_rows.append(bf)

    num_win = len(fw_primes) - 1

    # 3. Wide bilateral landmarks up to 120,000
    wide_rows = []
    for U_lim in (10_000, 30_030, 60_060, 120_000):
        b = iroot_nat(U_lim, 4)
        res = eval_bilateral_lpf_block(b + 1, U_lim - 2, b, primes, prime_set, op_counts)
        wide_rows.append(res)
        cross_arm_tot += res["cross_arm_collisions"]
        high_lpf_tri_tot += res["high_lpf_triprimes"]
        sq900_tot += res["sq900_leaks"]
        overpay_on_tot += res["overpay_lin_on"]
        if res["ctrl_deleted_lin"] > 0 or res["ctrl_double_even_lin"] > 0:
            ctrl_fp_tot += 1

    all_wide_ok = all(
        r["exact_lpf_ok"]
        and r["fourth_root_identity_ok"]
        and r["lin_le_twins"]
        and (r["non_disjoint_off_excess"] > r["disjoint_excess"])
        for r in wide_rows
    )

    all_ok = bool(
        wit_125["overpay_lin_on"] == 0
        and wit_125["overpay_lin_off_no_qpow"] == 1
        and lpf_exact_cnt == num_win
        and fourth_id_cnt == num_win
        and cross_arm_tot == 0
        and high_lpf_tri_tot == 0
        and sq900_tot == 0
        and overpay_on_tot == 0
        and ctrl_fp_tot == 0
        and bonf_sat_off_cnt == num_win
        and bonf_sound_cnt == num_win
        and bonf_tighten_cnt == num_win
        and all_wide_ok
    )

    receipt = {
        "probe": "probe2_twin_bilateral_lpf_and_localized_two_ray",
        "version": "v3.72-research",
        "all_checks_ok": all_ok,
        "native_operator_receipts": op_counts,
        "summary": {
            "localized_windows": num_win,
            "lpf_exact_passes": lpf_exact_cnt,
            "fourth_root_id_passes": fourth_id_cnt,
            "cross_arm_lpf_collisions": cross_arm_tot,
            "high_lpf_triprimes": high_lpf_tri_tot,
            "sq900_leaks": sq900_tot,
            "overpay_lin_on": overpay_on_tot,
            "witness_125_127_off_leak": wit_125["overpay_lin_off_no_qpow"],
            "zero_twin_ctrl_fp": ctrl_fp_tot,
            "localized_blind_off_saturated": f"{bonf_sat_off_cnt}/{num_win}",
            "localized_bonf2_sound": f"{bonf_sound_cnt}/{num_win}",
            "localized_bonf2_strictly_tightens": f"{bonf_tighten_cnt}/{num_win}",
            "all_wide_ok": all_wide_ok,
        },
        "localized_bonf_samples": bonf_sample_rows,
        "wide_landmarks": wide_rows,
    }
    raw = json.dumps(receipt, indent=2, sort_keys=True)
    receipt["sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
    (LAB_DIR / "receipt_probe2_twin_v372.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )

    print(
        f"PROBE2_OK={all_ok} | win={num_win} | lpf_exact={lpf_exact_cnt}/{num_win} | "
        f"4th_id={fourth_id_cnt}/{num_win} | cross_arm_col={cross_arm_tot} | high_lpf_tri={high_lpf_tri_tot} | "
        f"sq900_leaks={sq900_tot} | blind_OFF_sat={bonf_sat_off_cnt}/{num_win} | "
        f"Bonf2_tighten={bonf_tighten_cnt}/{num_win} | ctrl_fp={ctrl_fp_tot}"
    )
    for b_r in bonf_sample_rows:
        print(
            f"  [p={b_r['p_n']:3d}^2, {b_r['p_next']:3d}^2) span={b_r['span_6']:4d}: "
            f"twins={b_r['actual_twins']:3d} <= Bonf2_ON={b_r['bonf2_ub']:3d} < Blind_OFF={b_r['blind_active_ub']:4d} (sat={b_r['saturated_off']})"
        )
    for w_r in wide_rows:
        print(
            f"  Wide U={w_r['U']:6d} (b={w_r['b']:2d}): M={w_r['M']:4d} tw={w_r['pi_tw']:3d} "
            f"lin={w_r['lin_sum']:+5d} | LPF_ON={w_r['disjoint_excess']} vs OFF={w_r['non_disjoint_off_excess']}"
        )


if __name__ == "__main__":
    main()
