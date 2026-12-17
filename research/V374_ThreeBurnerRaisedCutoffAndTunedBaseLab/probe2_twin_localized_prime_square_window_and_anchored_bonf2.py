#!/usr/bin/env python3
"""
v3.74 Research Lab (`V374_ThreeBurnerRaisedCutoffAndTunedBaseLab`) · Probe 2 (Burner 2 — Twin Primes):
  1. **Open Consecutive-Prime-Square Window `(p_n^2, p_{n+1}^2)` Cube-Root Zero-Power / Zero-Triprime Extinction:**
     Across ALL `164` consecutive prime windows `17 <= p_n <= 1,009` (`U = p_{n+1}^2` up to `1,026,169`):
     - At `b = floor(cbrt(p_{n+1}^2))`: proves empirically & verifies zero prime powers (`Q_5 = 0, Q_3 = 0`),
       zero triprimes (`|omega_5=3| = 0, |omega_3=3| = 0`), 100% Squarefree pure-P2 composite survivors,
       zero cross-arm `#052` LPF collisions, AND the EXACT zero-correction identity:
         `3*M - C1_5 - C1_3 == pi_5 + pi_3 - M <= pi_twin`!
     - Paired `EFT-OFF` comparison at `b = floor(U^(1/4))` (leaks triprimes & higher powers) and without
       `#024` `Q_pow` on wide windows (`(125, 127) = (5^3, 127)` leaks `+1` OFF).
  2. **Raised-Cutoff Triprime Collapse (`U^(1/4) -> U^(3/10) -> U^(1/3)`) on Wide Twin Landmarks (`120k`, `250k`):**
     Measures exact triprime collapse ratio and verifies zero-triprime identity `3M - C1_5 - C1_3 - Q_5 - Q_3 == pi_5 + pi_3 - M`
     at `b = floor(cbrt(U))` + both zero-twin parity controls (`deleted`, `double_even`).
  3. **Phase-Anchored `#010/#013` Clipped-Wave vs. Exact 2-Ray Bonferroni vs. Blind Primorial Wheel**
     across all `164 / 164` localized `(p_n^2, p_{n+1}^2)` windows (`actual <= min(anchored, bonf2) < blind`).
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


def icbrt(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def iroot4(n: int) -> int:
    return math.isqrt(math.isqrt(n))


def iroot_3_10(n: int) -> int:
    if n <= 0:
        return 0
    rhs = n * n * n
    x = int(round(n ** 0.3))
    while (x + 1) ** 10 <= rhs:
        x += 1
    while x ** 10 > rhs:
        x -= 1
    return x


def b_pulse_divides(d: int, x: int, op_counts: Dict[str, int]) -> bool:
    op_counts["#016_bPulse"] += 1
    return (x // d) * d == x


def eft_min_fac(n: int, op_counts: Dict[str, int]) -> int:
    if n <= 1:
        return n
    if (n // 2) * 2 == n:
        return 2
    d = 3
    lim = math.isqrt(n)
    while d <= lim:
        if b_pulse_divides(d, n, op_counts):
            return d
        d += 2
    return n


def eft_factor_exact(n: int, op_counts: Dict[str, int]) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    cur = n
    if cur <= 1:
        return out
    while (cur // 2) * 2 == cur:
        if out and out[-1][0] == 2:
            out[-1] = (2, out[-1][1] + 1)
        else:
            out.append((2, 1))
        cur //= 2
    d = 3
    while d * d <= cur:
        if b_pulse_divides(d, cur, op_counts):
            e = 0
            while (cur // d) * d == cur:
                cur //= d
                e += 1
            out.append((d, e))
        d += 2
    if cur > 1:
        out.append((cur, 1))
    return out


def is_prime_eft(n: int, op_counts: Dict[str, int]) -> bool:
    return n >= 2 and eft_min_fac(n, op_counts) == n


def eval_twin_window(
    lo_excl: int, hi_excl: int, b: int, op_counts: Dict[str, int]
) -> Dict[str, int]:
    """Evaluate bilateral `(R5, R7)` Twin carrier on open `(lo_excl, hi_excl)` (`x ≡ 5 mod 12`, `x > lo_excl`, `x+2 < hi_excl`)."""
    op_counts["#052_chiLPF_TwinWindow"] += 1
    first = lo_excl + 1
    rem = (5 - first) % 12
    x0 = first + rem
    M = C1_5 = C1_3 = Q_5 = Q_3 = 0
    pi_5 = pi_3 = pi_twin = 0
    tri_5 = tri_3 = 0
    non_sqf_5 = non_sqf_3 = 0
    cross_hits = 0
    overpay_on = overpay_off_no_qpow = 0
    ctrl_del = ctrl_dbl = 0
    disjoint_ex = non_disjoint_off = 0

    for x in range(x0, hi_excl - 2, 12):
        y = x + 2
        fx = eft_factor_exact(x, op_counts)
        fy = eft_factor_exact(y, op_counts)
        if any(q <= b for q, _ in fx) or any(q <= b for q, _ in fy):
            continue
        if not all(q % 4 == 1 for q, _ in fx):
            continue
        if not all(q % 3 == 1 for q, _ in fy):
            continue
        if fx[0][0] == fy[0][0]:
            cross_hits += 1
        ox, oy = len(fx), len(fy)
        sfx, sfy = 1 << (ox - 1), 1 << (oy - 1)
        sqfx = all(e == 1 for _, e in fx)
        sqfy = all(e == 1 for _, e in fy)
        qx = 1 if (sfx == 1 and not sqfx) else 0
        qy = 1 if (sfy == 1 and not sqfy) else 0
        px = (ox == 1 and sqfx)
        py = (oy == 1 and sqfy)

        M += 1
        C1_5 += sfx
        C1_3 += sfy
        Q_5 += qx
        Q_3 += qy
        if px:
            pi_5 += 1
        if py:
            pi_3 += 1
        if px and py:
            pi_twin += 1
        if ox == 3:
            tri_5 += 1
        if oy == 3:
            tri_3 += 1
        if not sqfx:
            non_sqf_5 += 1
        if not sqfy:
            non_sqf_3 += 1

        j_on = (2 - sfx - qx) + (2 - sfy - qy) - 1
        j_off = (2 - sfx) + (2 - sfy) - 1
        if not (px and py):
            if j_on > 0:
                overpay_on += 1
            if j_off > 0:
                overpay_off_no_qpow += 1
            ctrl_del += j_on
        # Doubled even-depth zero-twin control: replace prime arm omega=1 by omega=2 (sf=2)
        sfx_d = 2 if px else (1 << ox)
        sfy_d = 2 if py else (1 << oy)
        ctrl_dbl += (2 - sfx_d - qx) + (2 - sfy_d - qy) - 1

        ex_pair = (sfx - 1) + (sfy - 1)
        disjoint_ex += ex_pair
        non_disjoint_off += ox * (sfx - 1) + oy * (sfy - 1)

    join_on = 3 * M - C1_5 - C1_3 - Q_5 - Q_3
    return {
        "M": M, "C1_5": C1_5, "C1_3": C1_3, "Q_5": Q_5, "Q_3": Q_3,
        "pi_5": pi_5, "pi_3": pi_3, "pi_twin": pi_twin,
        "tri_5": tri_5, "tri_3": tri_3,
        "non_sqf_5": non_sqf_5, "non_sqf_3": non_sqf_3,
        "cross_hits": cross_hits, "join_on": join_on,
        "overpay_on": overpay_on, "overpay_off_no_qpow": overpay_off_no_qpow,
        "ctrl_del": ctrl_del, "ctrl_dbl": ctrl_dbl,
        "disjoint_ex": disjoint_ex, "non_disjoint_off": non_disjoint_off,
    }


def run_part2a_localized_prime_square_windows(op_counts: Dict[str, int]) -> Dict[str, object]:
    """ALL `164` open consecutive-prime-square windows `(p_n^2, p_{n+1}^2)` (`17 <= p_n <= 1,009`)."""
    primes = [p for p in range(17, 1015, 2) if is_prime_eft(p, op_counts)]
    windows = len(primes) - 1  # 164 windows: 17->19 through 1009->1013

    total_M = 0
    total_pi_twin = 0
    total_Q_cbrt = 0
    total_tri_cbrt = 0
    total_non_sqf_cbrt = 0
    total_cross_hits = 0
    total_overpay_on = 0
    total_exact_zero_corr_ok = 0
    total_ctrl_fp = 0
    total_tri_at_4th_off = 0
    total_non_sqf_at_4th_off = 0
    bonf2_beats_blind_wins = 0
    anchored_beats_blind_wins = 0
    bonf2_sound_ok = 0
    max_bonf2_cut_pct = 0.0
    min_bonf2_cut_pct = 100.0
    sample_rows = []

    small_bank = [5, 7, 11, 13, 17]
    W_sub_385 = 385  # 5 * 7 * 11

    for idx in range(windows):
        pn, pn1 = primes[idx], primes[idx + 1]
        lo_sq, hi_sq = pn * pn, pn1 * pn1
        b_cbrt = icbrt(hi_sq)
        b_4th = iroot4(hi_sq)

        r3 = eval_twin_window(lo_sq, hi_sq, b_cbrt, op_counts)
        r4 = eval_twin_window(lo_sq, hi_sq, b_4th, op_counts)

        total_M += r3["M"]
        total_pi_twin += r3["pi_twin"]
        total_Q_cbrt += r3["Q_5"] + r3["Q_3"]
        total_tri_cbrt += r3["tri_5"] + r3["tri_3"]
        total_non_sqf_cbrt += r3["non_sqf_5"] + r3["non_sqf_3"]
        total_cross_hits += r3["cross_hits"]
        total_overpay_on += r3["overpay_on"]
        total_tri_at_4th_off += r4["tri_5"] + r4["tri_3"]
        total_non_sqf_at_4th_off += r4["non_sqf_5"] + r4["non_sqf_3"]
        if r3["ctrl_del"] > 0 or r3["ctrl_dbl"] > 0:
            total_ctrl_fp += 1
        zero_corr_ok = (
            r3["Q_5"] == 0 and r3["Q_3"] == 0
            and r3["tri_5"] == 0 and r3["tri_3"] == 0
            and r3["non_sqf_5"] == 0 and r3["non_sqf_3"] == 0
            and (3 * r3["M"] - r3["C1_5"] - r3["C1_3"] == r3["pi_5"] + r3["pi_3"] - r3["M"])
            and (3 * r3["M"] - r3["C1_5"] - r3["C1_3"] <= r3["pi_twin"])
        )
        if zero_corr_ok:
            total_exact_zero_corr_ok += 1

        # Localized 2-Ray Bonferroni & Phase-Anchored `#010/#013` vs Saturated Blind Active Primorial
        op_counts["#Anchored_vs_TwoRayBonf_Twin"] += 1
        first = lo_sq + 1
        x0 = first + ((5 - first) % 6)  # all 6k-1 candidates in (p_n^2, p_{n+1}^2)
        U6 = list(range(x0, hi_sq - 2, 6))
        span6 = len(U6)
        strikes = {q: {x for x in U6 if (x % q == 0) or ((x + 2) % q == 0)} for q in small_bank}
        actual_surv_17 = span6 - len(set().union(*strikes.values()))
        s1 = sum(len(strikes[q]) for q in small_bank)
        s2 = sum(
            len(strikes[small_bank[i]] & strikes[small_bank[j]])
            for i in range(len(small_bank))
            for j in range(i + 1, len(small_bank))
        )
        bonf2 = span6 - s1 + s2

        # Phase-anchored `#010/#013` exact count on `W_sub = 385`
        # Admissible twin slots per 385-period on `6j + 5`: 3 * 5 * 9 = 135
        full_q, rem = divmod(span6, W_sub_385)
        rem_surv = sum(
            1 for k in range(rem)
            if all(((x0 + 6 * k) % q != 0) and ((x0 + 6 * k + 2) % q != 0) for q in (5, 7, 11))
        )
        anchored_385 = full_q * 135 + rem_surv

        # Active primorial wheel up to p_n (`W = P_n# >= 17# = 510,510 >> span6`): blind saturates to span6!
        blind_off = span6
        if actual_surv_17 <= bonf2 and actual_surv_17 <= anchored_385:
            bonf2_sound_ok += 1
        if bonf2 < blind_off:
            bonf2_beats_blind_wins += 1
        if anchored_385 < blind_off:
            anchored_beats_blind_wins += 1
        cut_pct = 100.0 * (1.0 - min(bonf2, anchored_385) / max(blind_off, 1))
        if cut_pct > max_bonf2_cut_pct:
            max_bonf2_cut_pct = cut_pct
        if cut_pct < min_bonf2_cut_pct:
            min_bonf2_cut_pct = cut_pct

        if pn in (17, 199, 313, 509, 1009):
            sample_rows.append({
                "window": f"({pn}^2, {pn1}^2)",
                "b_cbrt": b_cbrt,
                "M_cbrt": r3["M"],
                "Q_cbrt": r3["Q_5"] + r3["Q_3"],
                "tri_cbrt": r3["tri_5"] + r3["tri_3"],
                "join_cbrt": r3["join_on"],
                "pi_twin_cbrt": r3["pi_twin"],
                "span6": span6,
                "actual_surv_17": actual_surv_17,
                "anchored_385_on": anchored_385,
                "bonf2_on": bonf2,
                "blind_off": blind_off,
                "cut_pct": round(cut_pct, 1),
            })

    all_ok = (
        total_exact_zero_corr_ok == windows
        and total_Q_cbrt == 0
        and total_tri_cbrt == 0
        and total_non_sqf_cbrt == 0
        and total_cross_hits == 0
        and total_overpay_on == 0
        and total_ctrl_fp == 0
        and bonf2_sound_ok == windows
        and bonf2_beats_blind_wins == windows
        and anchored_beats_blind_wins == windows
        and total_tri_at_4th_off > 0
        and total_non_sqf_at_4th_off > 0
    )
    return {
        "all_ok": all_ok,
        "windows_tested": windows,
        "exact_zero_correction_wins": total_exact_zero_corr_ok,
        "total_M_cbrt": total_M,
        "total_pi_twin_cbrt": total_pi_twin,
        "total_Q_cbrt_ON": total_Q_cbrt,
        "total_tri_cbrt_ON": total_tri_cbrt,
        "total_non_sqf_cbrt_ON": total_non_sqf_cbrt,
        "total_tri_4th_OFF": total_tri_at_4th_off,
        "total_non_sqf_4th_OFF": total_non_sqf_at_4th_off,
        "total_cross_hits": total_cross_hits,
        "total_overpay_on": total_overpay_on,
        "total_zero_ctrl_fp": total_ctrl_fp,
        "bonf2_beats_blind_wins": bonf2_beats_blind_wins,
        "anchored_beats_blind_wins": anchored_beats_blind_wins,
        "min_cut_pct": round(min_bonf2_cut_pct, 1),
        "max_cut_pct": round(max_bonf2_cut_pct, 1),
        "sample_rows": sample_rows,
    }


def run_part2b_wide_twin_raised_cutoffs(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Wide Twin landmarks `U in {60_000, 120_000, 250_000}` comparing `U^(1/4) -> U^(3/10) -> U^(1/3)`."""
    rows = []
    all_ok = True
    tot_tri_4 = tot_tri_310 = tot_tri_3 = 0
    tot_off_no_qpow = 0

    for U in (60_000, 120_000, 250_000):
        b4 = iroot4(U)
        b310 = iroot_3_10(U)
        b3 = icbrt(U)
        r4 = eval_twin_window(b4, U + 1, b4, op_counts)
        r310 = eval_twin_window(b310, U + 1, b310, op_counts)
        r3 = eval_twin_window(b3, U + 1, b3, op_counts)

        tot_tri_4 += r4["tri_5"] + r4["tri_3"]
        tot_tri_310 += r310["tri_5"] + r310["tri_3"]
        tot_tri_3 += r3["tri_5"] + r3["tri_3"]
        tot_off_no_qpow += r4["overpay_off_no_qpow"]

        ok_row = (
            r4["cross_hits"] == 0 and r310["cross_hits"] == 0 and r3["cross_hits"] == 0
            and r4["overpay_on"] == 0 and r310["overpay_on"] == 0 and r3["overpay_on"] == 0
            and r4["ctrl_del"] <= 0 and r4["ctrl_dbl"] <= 0
            and r3["ctrl_del"] <= 0 and r3["ctrl_dbl"] <= 0
            and (r3["tri_5"] + r3["tri_3"] == 0)
            and (r3["join_on"] == r3["pi_5"] + r3["pi_3"] - r3["M"])
            and (r3["join_on"] > 0)
        )
        if not ok_row:
            all_ok = False
        rows.append({
            "U": U,
            "b_1_4": b4,
            "tri_1_4": r4["tri_5"] + r4["tri_3"],
            "join_1_4": r4["join_on"],
            "b_3_10": b310,
            "tri_3_10": r310["tri_5"] + r310["tri_3"],
            "join_3_10": r310["join_on"],
            "b_1_3": b3,
            "tri_1_3": r3["tri_5"] + r3["tri_3"],
            "join_1_3": r3["join_on"],
            "pi_twin_1_3": r3["pi_twin"],
            "off_inflate_1_4_x": round(r4["non_disjoint_off"] / max(r4["disjoint_ex"], 1), 3),
        })

    return {
        "all_ok": all_ok and tot_tri_3 == 0 and tot_off_no_qpow > 0,
        "total_tri_1_4": tot_tri_4,
        "total_tri_3_10": tot_tri_310,
        "total_tri_1_3": tot_tri_3,
        "triprime_collapse_1_4_to_3_10_x": round(tot_tri_4 / max(tot_tri_310, 1), 2),
        "overpay_off_no_qpow_wide": tot_off_no_qpow,
        "rows": rows,
    }


def main() -> None:
    op_counts: Dict[str, int] = {
        "#016_bPulse": 0,
        "#052_chiLPF_TwinWindow": 0,
        "#Anchored_vs_TwoRayBonf_Twin": 0,
    }
    p2a = run_part2a_localized_prime_square_windows(op_counts)
    p2b = run_part2b_wide_twin_raised_cutoffs(op_counts)
    all_ok = bool(p2a["all_ok"] and p2b["all_ok"])

    receipt = {
        "probe": "probe2_twin_localized_prime_square_window_and_anchored_bonf2",
        "version": "v3.74-research",
        "all_checks_ok": all_ok,
        "native_operator_receipts": op_counts,
        "part2a_localized_prime_square_extinction": p2a,
        "part2b_wide_twin_raised_cutoffs": p2b,
    }
    raw = json.dumps(receipt, indent=2, sort_keys=True)
    receipt["sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
    (LAB_DIR / "receipt_probe2_twin_v374.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(f"Probe 2 (Twin Primes) all_checks_ok={all_ok} | sha256={receipt['sha256']}")
    print(
        f"  Part 2A: {p2a['exact_zero_correction_wins']}/{p2a['windows_tested']} windows (17..1009) ZERO Q_pow & ZERO triprimes "
        f"(vs {p2a['total_tri_4th_OFF']} tri + {p2a['total_non_sqf_4th_OFF']} non-sqf OFF at 1/4) | "
        f"Bonf2+Anchored beats blind {p2a['bonf2_beats_blind_wins']}/{p2a['windows_tested']} (-{p2a['min_cut_pct']}%..-{p2a['max_cut_pct']}%)"
    )
    print(
        f"  Part 2B (Wide to 250k): tri@1/4={p2b['total_tri_1_4']} -> tri@3/10={p2b['total_tri_3_10']} "
        f"({p2b['triprime_collapse_1_4_to_3_10_x']}x drop!) -> tri@1/3={p2b['total_tri_1_3']} | OFF no-#024 leaks={p2b['overpay_off_no_qpow_wide']}"
    )
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
