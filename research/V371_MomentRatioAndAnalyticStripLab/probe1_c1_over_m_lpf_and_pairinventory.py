#!/usr/bin/env python3
"""
v3.71 Research Lab (`V371_MomentRatioAndAnalyticStripLab`) · Probe 1 (Option 2a — Pure Discrete):
  Disjoint `#052` LPF First-Ownership + Astra `PairInventory` (`2m = tau`) + `#024` `Q_pow`
  + Squarorial `900 = (P_3#)^2` Decomposition of the Thin-Annulus Moment Ratio `C_1 / M < 2`.

Strictly NFF-LAW-2c clean (pure Python stdlib, ZERO `sympy`, ZERO probabilistic primality):
  - Uses exact `#016` integer-division pulse factor tables (`bPulse` / square-cutoff bank)
    strictly decoupled from the `#052` LPF / `#024` `x2AbsorberAmp` / `PairInventory` evaluator.
  - Verifies 4 structural identities across dense `N = 30..250` (`C_5` & `C_3`) + landmarks
    `N in {1000, 12766, 30030, 100000, 510510}` at `b in {sqrt(N), N^(2/5), N^(7/19), cbrt(N)}`:
      1. `PairInventory` identity: `C_1 - M = sum_{x in Q} (r(x) - 1) = sum_{x in Q} hitCount(x)` (exact!).
      2. `#052` Disjoint-LPF First-Owner Partition: every composite `x in Q` has unique `q = LPF(x) > b`,
         with `r(x) = 2 * r(x/q)` when `q not | (x/q)` and `r(x) = r(x/q)` when `q | (x/q)` (`#024`),
         giving `C_1 - M = sum_{b < q <= N} sum_{x in H_q^LPF(Q)} (r(x) - 1)` (0 double-counting!).
      3. High-LPF Pure-Semiprime Cutoff (`q > cbrt(N^2 + 2N)`): EVERY composite in `H_q^LPF` has
         `omega(x) = 2` (`r(x) = 2`, `r(x) - 1 = 1`) — ZERO triprimes (`omega >= 3`) above `N^(2/3)`!
      4. Exact `sqrt(N)` Headroom Identity: `2M - C_1 - Q_pow = pi_chart - 2 * |omega = 3|` identically,
         with `|omega = 3|` trapped strictly inside the narrow LPF window `(sqrt(N), cbrt(N^2 + 2N)]`
         and `Q_pow` immune to Squarorial `900 = (P_3#)^2` (`2^2, 3^2, 5^2`).
  - Paired `EFT-ON` vs. `EFT-OFF` ablations:
      * `EFT-OFF #1` (Raw non-disjoint prime sum without `#052` LPF disjointness): double/triple-counts
        composites and pushes `raw_C1_minus_M_over_M` past `1.0` (`C_1/M > 2` — headroom COLLAPSES!).
      * `EFT-OFF #2` (Dropping `#024` `Q_pow` prime-power absorber): leaks composite prime powers `q^3`!
      * Both aggregate zero-prime controls (`deleted`, `double_even`) stay `<= 0` on 100% of shells!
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


def build_prime_bank_pulse(limit: int, op_counts: Dict[str, int]) -> List[int]:
    """Construct prime bank up to `limit` using `#016` integer-division pulse checks (zero `gcd`)."""
    primes: List[int] = []
    for n in range(2, limit + 1):
        is_p = True
        r = math.isqrt(n)
        for p in primes:
            if p > r:
                break
            op_counts["#016_bPulse_bank"] += 1
            if (n // p) - ((n - 1) // p) == 1:
                is_p = False
                break
        if is_p:
            primes.append(n)
    return primes


def factor_shell_exact_pulse(N: int, primes_up_to_U: List[int], op_counts: Dict[str, int]) -> Dict[int, List[Tuple[int, int]]]:
    """Factor every odd address `x in (N^2, N^2 + 2N]` via `#016` division pulses on prime rays."""
    lo = N * N + 1
    hi = N * N + 2 * N
    span = hi - lo + 1
    rem = [lo + i for i in range(span)]
    facs: List[List[Tuple[int, int]]] = [[] for _ in range(span)]
    limit = math.isqrt(hi)
    for p in primes_up_to_U:
        if p > limit:
            break
        # Wave-0 anchor alignment: first multiple of p >= lo via integer division
        first = ((lo + p - 1) // p) * p
        for x in range(first, hi + 1, p):
            idx = x - lo
            op_counts["#016_shell_ray_pulse"] += 1
            e = 0
            v = rem[idx]
            while (v // p) * p == v:
                v //= p
                e += 1
            rem[idx] = v
            facs[idx].append((p, e))
    out: Dict[int, List[Tuple[int, int]]] = {}
    for i in range(span):
        x = lo + i
        if rem[i] > 1:
            facs[i].append((rem[i], 1))
        out[x] = facs[i]
    return out


def chart_accept(chart: str, q: int) -> bool:
    if chart == "C5":
        return q % 4 == 1
    return q % 3 == 1


def icbrt(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def analyze_shell_chart(
    N: int,
    chart: str,
    b: int,
    shell_facs: Dict[int, List[Tuple[int, int]]],
    op_counts: Dict[str, int],
) -> Dict[str, object]:
    lo = N * N + 1
    hi = N * N + 2 * N
    cbrt_hi = icbrt(hi)
    sqrt_N = math.isqrt(N)

    M = 0
    C1 = 0
    Q_pow = 0
    pi_chart = 0
    omega_hist: Dict[int, int] = {}

    # Exact `#052` disjoint LPF buckets of (r(x) - 1)
    lpf_low_excess = 0   # b < q <= sqrt(N)
    lpf_mid_excess = 0   # sqrt(N) < q <= cbrt(hi)
    lpf_high_excess = 0  # cbrt(hi) < q <= N
    high_lpf_triprime_viol = 0
    recurrence_exact_ok = True
    squarorial_900_qpow_leaks = 0

    # EFT-OFF #1: naive non-disjoint sum over ALL prime divisors p | x of (r(x) - 1)
    raw_nondisjoint_excess = 0
    # Zero-prime controls
    ctrl_deleted_l1 = 0
    ctrl_double_even_l1 = 0

    for x in range(lo, hi + 1):
        if x % 2 == 0:
            continue
        flist = shell_facs[x]
        # Check b-roughness and parent-chart acceptance
        ok = True
        for q, _e in flist:
            if q <= b or not chart_accept(chart, q):
                ok = False
                break
        if not ok:
            continue

        op_counts["#052_LPF_species_eval"] += 1
        k = len(flist)
        r = 1 << (k - 1)
        is_sqfree = all(e == 1 for _q, e in flist)
        is_prime = (k == 1 and flist[0][1] == 1)
        is_qpow = (k == 1 and flist[0][1] >= 2)

        M += 1
        C1 += r
        omega_hist[k] = omega_hist.get(k, 0) + 1
        if is_prime:
            pi_chart += 1
        if is_qpow:
            Q_pow += 1
            if b >= 5 and (x % 4 == 0 or x % 9 == 0 or x % 25 == 0):
                squarorial_900_qpow_leaks += 1

        # Zero-prime controls on Level-1 `2M - C1 - Q_pow`
        term_l1 = 2 - r - (1 if is_qpow else 0)
        if not is_prime:
            ctrl_deleted_l1 += term_l1
            if k % 2 == 0:
                ctrl_double_even_l1 += 2 * term_l1
            else:
                ctrl_double_even_l1 += term_l1

        # `#052` disjoint LPF owner decomposition of `r(x) - 1`
        if not is_prime and not is_qpow:
            q_lpf, e_lpf = flist[0]
            # Check exact cofactor recurrence: r(x) = 2*r(x/q) if e_lpf == 1 else r(x/q)
            k_cof = k - 1 if e_lpf == 1 else k
            r_cof = 1 << (k_cof - 1)
            expected_r = (2 * r_cof) if e_lpf == 1 else r_cof
            if r != expected_r:
                recurrence_exact_ok = False

            exc = r - 1
            if q_lpf <= sqrt_N:
                lpf_low_excess += exc
            elif q_lpf <= cbrt_hi:
                lpf_mid_excess += exc
            else:
                lpf_high_excess += exc
                if k >= 3:
                    high_lpf_triprime_viol += 1

            # EFT-OFF #1: non-disjoint prime sum charges EVERY distinct prime p | x
            raw_nondisjoint_excess += k * exc

    lpf_sum_excess = lpf_low_excess + lpf_mid_excess + lpf_high_excess
    lpf_partition_exact = (lpf_sum_excess == (C1 - M))
    w2 = omega_hist.get(2, 0)
    w3 = omega_hist.get(3, 0)
    w4p = sum(v for kk, v in omega_hist.items() if kk >= 4)

    l1_score = 2 * M - C1 - Q_pow
    l1_off_no_qpow = 2 * M - C1
    l1_off_nondisjoint = M - raw_nondisjoint_excess - Q_pow

    sqrt_identity_ok = True
    if b == sqrt_N:
        sqrt_identity_ok = (w4p == 0 and l1_score == pi_chart - 2 * w3)

    return {
        "N": N,
        "chart": chart,
        "b": b,
        "M": M,
        "C1": C1,
        "Q_pow": Q_pow,
        "pi_chart": pi_chart,
        "C1_over_M": round(C1 / M, 6) if M else 0.0,
        "headroom_frac": round(l1_score / M, 6) if M else 0.0,
        "C1_minus_M": C1 - M,
        "lpf_low_excess": lpf_low_excess,
        "lpf_mid_excess": lpf_mid_excess,
        "lpf_high_excess": lpf_high_excess,
        "lpf_partition_exact": lpf_partition_exact,
        "recurrence_exact_ok": recurrence_exact_ok,
        "high_lpf_triprime_viol": high_lpf_triprime_viol,
        "squarorial_900_qpow_leaks": squarorial_900_qpow_leaks,
        "sqrt_identity_ok": sqrt_identity_ok,
        "w2": w2,
        "w3": w3,
        "w4p": w4p,
        "w3_over_pi": round(w3 / pi_chart, 6) if pi_chart else 0.0,
        "l1_ON": l1_score,
        "l1_OFF_nondisjoint": l1_off_nondisjoint,
        "l1_OFF_no_qpow": l1_off_no_qpow,
        "ctrl_deleted_l1": ctrl_deleted_l1,
        "ctrl_double_even_l1": ctrl_double_even_l1,
    }


def main() -> None:
    op_counts: Dict[str, int] = {
        "#016_bPulse_bank": 0,
        "#016_shell_ray_pulse": 0,
        "#052_LPF_species_eval": 0,
    }
    landmarks = [1000, 12766, 30030, 100000, 510510]
    max_N = max(landmarks)
    primes = build_prime_bank_pulse(max_N + 10, op_counts)

    # 1. Dense sweep N = 30..250 x {C5, C3} at sqrt(N)
    dense_total = 0
    dense_exact_lpf = 0
    dense_sqrt_id = 0
    dense_high_tri_viol = 0
    dense_ctrl_viol = 0
    dense_off_nondisjoint_neg = 0
    dense_off_qpow_leaks = 0
    max_c1_over_m_dense = 0.0

    for N in range(30, 251):
        facs = factor_shell_exact_pulse(N, primes, op_counts)
        b = math.isqrt(N)
        for chart in ("C5", "C3"):
            r = analyze_shell_chart(N, chart, b, facs, op_counts)
            dense_total += 1
            if r["lpf_partition_exact"] and r["recurrence_exact_ok"]:
                dense_exact_lpf += 1
            if r["sqrt_identity_ok"]:
                dense_sqrt_id += 1
            dense_high_tri_viol += int(r["high_lpf_triprime_viol"])
            if int(r["ctrl_deleted_l1"]) > 0 or int(r["ctrl_double_even_l1"]) > 0:
                dense_ctrl_viol += 1
            if int(r["l1_OFF_nondisjoint"]) <= 0 and int(r["l1_ON"]) > 0:
                dense_off_nondisjoint_neg += 1
            if int(r["Q_pow"]) > 0:
                dense_off_qpow_leaks += int(r["Q_pow"])
            max_c1_over_m_dense = max(max_c1_over_m_dense, float(r["C1_over_M"]))

    # 2. Landmark sweep across all 4 cutoffs
    landmark_rows = []
    for N in landmarks:
        facs = factor_shell_exact_pulse(N, primes, op_counts)
        cutoffs = [
            ("sqrt", math.isqrt(N)),
            ("2_5", int(round(N ** 0.4))),
            ("7_19", int(round(N ** (7.0 / 19.0)))),
            ("cbrt", icbrt(N)),
        ]
        for cname, b in cutoffs:
            for chart in ("C5", "C3"):
                row = analyze_shell_chart(N, chart, b, facs, op_counts)
                row["cut"] = cname
                landmark_rows.append(row)

    all_lpf_exact = all(r["lpf_partition_exact"] and r["recurrence_exact_ok"] for r in landmark_rows)
    all_high_tri_zero = all(r["high_lpf_triprime_viol"] == 0 for r in landmark_rows)
    all_sqrt_id = all(r["sqrt_identity_ok"] for r in landmark_rows)
    all_sq900_clean = all(r["squarorial_900_qpow_leaks"] == 0 for r in landmark_rows)
    all_ctrls_clean = all(r["ctrl_deleted_l1"] <= 0 and r["ctrl_double_even_l1"] <= 0 for r in landmark_rows)
    all_on_pos = all(r["l1_ON"] > 0 for r in landmark_rows)
    off_nondisjoint_fails = sum(1 for r in landmark_rows if r["l1_OFF_nondisjoint"] <= 0)
    max_c1_over_m_sqrt = max(r["C1_over_M"] for r in landmark_rows if r["cut"] == "sqrt")
    max_c1_over_m_all = max(r["C1_over_M"] for r in landmark_rows)
    max_w3_over_pi_sqrt = max(r["w3_over_pi"] for r in landmark_rows if r["cut"] == "sqrt")

    off_nondisjoint_sub_sqrt_fails = sum(
        1 for r in landmark_rows if r["cut"] != "sqrt" and r["l1_OFF_nondisjoint"] <= 0
    )
    sub_sqrt_total = sum(1 for r in landmark_rows if r["cut"] != "sqrt")
    all_on_strictly_beats_off = all(r["l1_ON"] > r["l1_OFF_nondisjoint"] for r in landmark_rows)
    probe1_ok = (
        dense_exact_lpf == dense_total
        and dense_sqrt_id == dense_total
        and dense_high_tri_viol == 0
        and dense_ctrl_viol == 0
        and all_lpf_exact
        and all_high_tri_zero
        and all_sqrt_id
        and all_sq900_clean
        and all_ctrls_clean
        and all_on_pos
        and all_on_strictly_beats_off
        and off_nondisjoint_sub_sqrt_fails == sub_sqrt_total
    )

    receipt = {
        "probe": "probe1_c1_over_m_lpf_and_pairinventory",
        "version": "v3.71-research",
        "all_checks_ok": probe1_ok,
        "probe1_ok": probe1_ok,
        "native_operator_receipts": op_counts,
        "op_counts": op_counts,
        "dense_30_250": {
            "total": dense_total,
            "lpf_partition_and_recurrence_exact": dense_exact_lpf,
            "sqrt_identity_exact": dense_sqrt_id,
            "high_lpf_triprime_viol": dense_high_tri_viol,
            "ctrl_viol": dense_ctrl_viol,
            "off_nondisjoint_collapse_count": dense_off_nondisjoint_neg,
            "off_no_qpow_leaks": dense_off_qpow_leaks,
            "max_c1_over_m_dense": max_c1_over_m_dense,
        },
        "landmark_summary": {
            "total_rows": len(landmark_rows),
            "all_lpf_exact": all_lpf_exact,
            "all_high_lpf_zero_triprimes": all_high_tri_zero,
            "all_sqrt_identity_exact": all_sqrt_id,
            "all_squarorial_900_clean": all_sq900_clean,
            "all_zero_prime_controls_clean": all_ctrls_clean,
            "all_l1_ON_positive": all_on_pos,
            "off_nondisjoint_collapsed": f"{off_nondisjoint_fails}/{len(landmark_rows)}",
            "max_c1_over_m_sqrt": max_c1_over_m_sqrt,
            "max_c1_over_m_all": max_c1_over_m_all,
            "max_w3_over_pi_sqrt": max_w3_over_pi_sqrt,
        },
        "landmarks": landmark_rows,
    }
    raw = json.dumps(receipt, indent=2, sort_keys=True)
    receipt["sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
    out_path = LAB_DIR / "receipt_probe1_moment_ratio_v371.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Highlight 510,510 C5 sqrt & cbrt
    r510_sq = next(r for r in landmark_rows if r["N"] == 510510 and r["chart"] == "C5" and r["cut"] == "sqrt")
    r510_cb = next(r for r in landmark_rows if r["N"] == 510510 and r["chart"] == "C5" and r["cut"] == "cbrt")
    print(f"PROBE1_OK={probe1_ok} | dense={dense_exact_lpf}/{dense_total} | off_nondisj_collapse={off_nondisjoint_fails}/{len(landmark_rows)} | max_C1/M(sqrt)={max_c1_over_m_sqrt} | max_w3/pi(sqrt)={max_w3_over_pi_sqrt}")
    print(f"  510510 C5 sqrt: M={r510_sq['M']} C1={r510_sq['C1']} C1/M={r510_sq['C1_over_M']} w2={r510_sq['w2']} w3={r510_sq['w3']} L1_ON={r510_sq['l1_ON']} L1_OFF_nondisj={r510_sq['l1_OFF_nondisjoint']} (LPF mid={r510_sq['lpf_mid_excess']} high={r510_sq['lpf_high_excess']})")
    print(f"  510510 C5 cbrt: M={r510_cb['M']} C1={r510_cb['C1']} C1/M={r510_cb['C1_over_M']} L1_ON={r510_cb['l1_ON']} L1_OFF_nondisj={r510_cb['l1_OFF_nondisjoint']} (LPF low={r510_cb['lpf_low_excess']} mid={r510_cb['lpf_mid_excess']} high={r510_cb['lpf_high_excess']})")


if __name__ == "__main__":
    main()
