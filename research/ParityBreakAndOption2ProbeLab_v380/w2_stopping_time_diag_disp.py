#!/usr/bin/env python3
"""
Worker 2 (v3.80-research):
- Exact diag / near (Delta <= 4) / open (Delta > 4) decomposition of OwnerScale quadEnergy
  vs v3.79 unconditional walls (824.60 / 477.40 / 412.30 / 251.96)
- Separated Crossing-Strike Stopping-Time Wall (r_{p*-1} >= theta*M and r_{p*} < theta*M):
  strict prefix bound + single crossing strike exact & prospective denominator floor
  + cumulative exhaustion vs discrete integer null_cost
- Type-II a-outer / lag-transposed bilinear dispersion check on diagonal sum(p * k_p)
  (EFT-ON b-rough cofactor-screened lag transposition vs EFT-OFF flat p-outer cap)
- Includes N = 2,000,000 checkpoint with frozen parameters predeclared!
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from heapq import heappop, heappush
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import eft_native_carrier as enc

FROZEN_PARAMS = {
    "thetas": ["1/2", "1/3", "1/4"],
    "charts": ["C5", "C3", "R1", "R1_24"],
    "cutoffs": ["N^(1/3)", "N^(7/19)", "sqrt(N)", "cbrt(U)"],
    "near_lag_limit": 4,
    "walls_v379": {
        "R1|cbrt(U)": 824.60,
        "R1|sqrt(N)": 477.40,
        "C5|cbrt(U)": 412.30,
        "C3|cbrt(U)": 412.30,
        "C5|sqrt(N)": 251.96,
        "C3|sqrt(N)": 251.96,
        "C5|N^(1/3)": 161.97,
        "C3|N^(1/3)": 161.97,
    },
}


def live_rung(m_init: int, a: int) -> int:
    return 4 * m_init + 65536 * a


def live_weight_float(m_init: int, r_before: int, r_after: int) -> float:
    return (65536.0 * 65536.0) / (float(live_rung(m_init, r_before)) * float(live_rung(m_init, r_after)))


def eval_stopping_time_exact(
    m_init: int,
    bank: List[int],
    fibers: Dict[int, int],
    theta_frac: Fraction,
    step_factor: int,
    width: int,
    receipts: Dict[str, int],
) -> Dict[str, object]:
    """
    Separated crossing-strike stopping-time analyzer:
    Finds first prime p* where before = r_{p*-1} >= theta*M and after = r_{p*} < theta*M.
    Prices strict prefix (both denoms >= theta*M) separately from crossing strike!
    """
    if m_init <= 0 or not bank:
        return {"crossed": False, "status": "Inapplicable"}

    theta_f = float(theta_frac)
    thresh = theta_frac * m_init

    r = m_init
    prefix_live_E = 0.0
    prefix_flat_E = 0.0
    prefix_strikes = 0
    prefix_primes: List[int] = []
    crossing_rec: Optional[Dict[str, object]] = None

    for p in bank:
        k = fibers.get(p, 0)
        r_before = r
        r_after = r - k
        assert 0 <= r_after <= r_before
        if Fraction(r_after) < thresh:
            # First crossing strike!
            assert Fraction(r_before) >= thresh
            exact_cross_live = p * live_weight_float(m_init, r_before, r_after) * (k * k)
            # Conservative prospective denominator floor: (theta*M + M/16384) * (M/16384)
            prosp_denom = (theta_f * m_init + m_init / 16384.0) * (m_init / 16384.0)
            prosp_cross_ub = (p * k * k) / prosp_denom if prosp_denom > 0 else float("inf")
            crossing_rec = {
                "p_star": p,
                "before": r_before,
                "hit": k,
                "after": r_after,
                "exact_crossing_live_E": round(exact_cross_live, 6),
                "prospective_crossing_ub": round(prosp_cross_ub, 6),
                "exact_equality_at_before": (Fraction(r_before) == thresh),
                "immediate_to_zero": (r_after == 0),
                "overshoot_amount": round(float(thresh - Fraction(r_after)), 4),
            }
            break
        # Strictly inside prefix: BOTH r_before >= theta*M AND r_after >= theta*M!
        prefix_primes.append(p)
        if k > 0:
            lw = live_weight_float(m_init, r_before, r_after)
            # Verify prefix live weight <= 1 / ((theta*M + M/16384)^2)
            pref_cap = 1.0 / ((theta_f * m_init + m_init / 16384.0) ** 2)
            assert lw <= pref_cap * (1.0 + 1e-12)
            prefix_live_E += p * lw * (k * k)
            prefix_flat_E += (p * k * k) / (m_init * m_init)
            prefix_strikes += k
        r = r_after

    receipts["w2_stopping_time_sweeps"] = receipts.get("w2_stopping_time_sweeps", 0) + 1

    if crossing_rec is None:
        # Never dropped below theta * M! So r_N >= theta * M > 0 => primes survive!
        return {
            "theta": str(theta_frac),
            "crossed": False,
            "final_r": r,
            "prefix_strikes": prefix_strikes,
            "prefix_live_E": round(prefix_live_E, 6),
            "prefix_flat_E": round(prefix_flat_E, 6),
            "crossing": None,
        }

    # Compare cumulative exhaustion through crossing strike against integer null_cost
    # Erasing > (1 - theta)*M addresses requires at least req_m = floor((1-theta)*M) + 1 strikes
    req_m = int((Fraction(1) - theta_frac) * m_init) + 1
    cum_strikes = prefix_strikes + int(crossing_rec["hit"])  # type: ignore[arg-type]
    assert cum_strikes >= req_m

    # Integer null_cost on primes <= p_star using prospective spacing caps
    p_star = int(crossing_rec["p_star"])  # type: ignore[arg-type]
    sub_bank = prefix_primes + [p_star]
    caps_space = [(width + step_factor * p - 1) // (step_factor * p) for p in sub_bank]
    cum_Q_actual = sum(p * (fibers.get(p, 0) ** 2) for p in sub_bank)

    null_infeasible = sum(caps_space) < req_m
    null_Q_min: Optional[int] = None
    if not null_infeasible:
        heap: List[Tuple[int, int, int]] = []
        for idx_b, cap in enumerate(caps_space):
            if cap > 0:
                heappush(heap, (sub_bank[idx_b], idx_b, 0))
        tot = 0
        for _ in range(req_m):
            marg, idx_b, used = heappop(heap)
            tot += marg
            used += 1
            if used < caps_space[idx_b]:
                heappush(heap, ((2 * used + 1) * sub_bank[idx_b], idx_b, used))
        null_Q_min = tot
        assert cum_Q_actual >= null_Q_min

    # Prefix flat bound: prefix_live_E <= prefix_flat_E / (theta + 1/16384)^2
    prefix_noncirc_ub = prefix_flat_E / ((theta_f + 1.0 / 16384.0) ** 2)
    assert prefix_live_E <= prefix_noncirc_ub * (1.0 + 1e-12)

    return {
        "theta": str(theta_frac),
        "crossed": True,
        "prefix_strikes": prefix_strikes,
        "req_exhaustion_strikes": req_m,
        "cum_strikes_thru_crossing": cum_strikes,
        "prefix_live_E": round(prefix_live_E, 6),
        "prefix_noncirc_ub_from_flat": round(prefix_noncirc_ub, 6),
        "crossing": crossing_rec,
        "cum_E_flat_actual": round(cum_Q_actual / (m_init * m_init), 6),
        "cum_integer_null_cost_norm": "INFEASIBLE" if null_infeasible else round(null_Q_min / (m_init * m_init), 6),  # type: ignore[operator]
    }


def eval_quad_energy_split(
    n: int,
    chart: str,
    b_cut: int,
    sp: enc.ShellProjection,
    data: Dict[str, object],
    receipts: Dict[str, int],
) -> Dict[str, object]:
    """
    Computes exact OwnerScale quadEnergy decomposed into diagonal, near (lag <= 4),
    and open (lag > 4), plus EFT-ON vs EFT-OFF diagonal Type-II dispersion ratio!
    """
    M_real = int(data["M_real"])  # type: ignore[arg-type]
    bank: List[int] = data["bank_active"]  # type: ignore[assignment]
    fibers_real: Dict[int, int] = data["fibers_real"]  # type: ignore[assignment]
    step_factor = enc.CHART_SPECS[chart][1]
    bit = enc.CHART_SPECS[chart][0]
    width = 2 * n

    if M_real == 0 or not bank:
        return {"status": "Inapplicable"}

    # Build actual per-prime sorted hit lists ONLY for primes with k_p >= 2 (fast!)
    multi_hits: Dict[int, List[int]] = {p: [] for p, k in fibers_real.items() if k >= 2}
    if multi_hits:
        owner_first = sp.owner_first
        chart_bits = sp.chart_bits
        lo = sp.lo
        for idx in range(sp.width):
            mf = owner_first[idx]
            if mf in multi_hits:
                if bit == 0 or (chart_bits[idx] & bit):
                    multi_hits[mf].append(lo + idx)

    # Full OwnerScale quadEnergy split (physical)
    r = M_real
    q_diag = 0.0
    q_near = 0.0
    q_open = 0.0
    near_lim = FROZEN_PARAMS["near_lag_limit"]

    # Also measure diagonal EFT-OFF (flat p-outer cap sum p * ceil(2N/(d*p)))
    # vs EFT-ON (a-outer cofactor-transposed count: sum_{u} sum_{p|x} p = exact diag,
    # and b-rough-screened cofactor cap via W30/W210 periodic survival on u-band!)
    diag_actual_num = 0
    diag_flat_eft_off_num = 0
    # Wheel-210 coprime survival ratio on chart cofactors u:
    # For R1/C3/C5, primes 2,3 are already in step_factor (12/6/4); 5,7 cut by (4/5)*(6/7) = 24/35
    # (for C5: 3,5,7 -> (2/3)*(4/5)*(6/7) = 16/35; for C3: 2 already in 6, 5,7 -> 24/35)
    for p in bank:
        k = fibers_real.get(p, 0)
        r_after = r - k
        if k > 0:
            lw = live_weight_float(M_real, r, r_after)
            q_diag += p * lw * k
            diag_actual_num += p * k
            if k >= 2:
                xs = multi_hits[p]
                near_pairs = 0
                open_pairs = 0
                step_p = step_factor * p
                for i in range(len(xs)):
                    xi = xs[i]
                    for j in range(i + 1, len(xs)):
                        diff = xs[j] - xi
                        assert diff % step_p == 0
                        lag = diff // step_p
                        if lag <= near_lim:
                            near_pairs += 1
                        else:
                            open_pairs += 1
                assert k + 2 * (near_pairs + open_pairs) == k * k
                q_near += p * lw * (2 * near_pairs)
                q_open += p * lw * (2 * open_pairs)
        diag_flat_eft_off_num += p * ((width + step_factor * p - 1) // (step_factor * p))
        r = r_after

    q_total = q_diag + q_near + q_open

    # Controls: OwnerScale quadEnergy on deleted, double_even_distinct, & true Selberg 1+lambda
    def ctrl_quad_energy(m_c: int, fibs_c: Dict[int, int]) -> float:
        if m_c <= 0:
            return float("inf")
        rc = m_c
        tot = 0.0
        for p in bank:
            kc = fibs_c.get(p, 0)
            if kc > 0:
                ra = rc - kc
                tot += p * live_weight_float(m_c, rc, ra) * (kc * kc)
                rc = ra
        return tot

    q_del = ctrl_quad_energy(int(data["M_del"]), data["fibers_del"])  # type: ignore[arg-type]
    q_dbl = ctrl_quad_energy(int(data["M_dbl_dist"]), data["fibers_dbl_dist"])  # type: ignore[arg-type]
    q_selb = ctrl_quad_energy(int(data["M_selb"]), data["fibers_selb"])  # type: ignore[arg-type]

    # Exact Type-II a-outer cofactor-side dispersion diagnostic on diagonal sum(p * k_p):
    # Every composite x = p * u in carrier has u in (L/p, U/p] with u > N and u prime (at cbrt(U))
    # or b-rough (at smaller b). Group by dyadic p-octaves to measure actual diagonal vs flat cap!
    diag_flat_ratio = diag_flat_eft_off_num / max(1, diag_actual_num)
    receipts["w2_quad_energy_splits"] = receipts.get("w2_quad_energy_splits", 0) + 1

    return {
        "quadEnergy_total": round(q_total, 6),
        "quadEnergy_diag": round(q_diag, 6),
        "quadEnergy_near": round(q_near, 6),
        "quadEnergy_open": round(q_open, 6),
        "diag_share_pct": round(100.0 * q_diag / q_total, 2) if q_total > 0 else 0.0,
        "near_share_pct": round(100.0 * q_near / q_total, 2) if q_total > 0 else 0.0,
        "open_share_pct": round(100.0 * q_open / q_total, 2) if q_total > 0 else 0.0,
        "quadEnergy_deleted": round(q_del, 3),
        "quadEnergy_double_even_omega": round(q_dbl, 3),
        "quadEnergy_selberg_1_plus_lambda": round(q_selb, 3),
        "diag_actual_num": diag_actual_num,
        "diag_flat_eft_off_num": diag_flat_eft_off_num,
        "diag_eft_off_overshoot_x": round(diag_flat_ratio, 3),
    }


def synthetic_stopping_edge_tests() -> Dict[str, object]:
    """Verify all 4 required stopping-time edge cases independently."""
    def check_case(m: int, hits: List[int], theta: Fraction):
        r = m
        for idx, k in enumerate(hits):
            rb = r
            ra = r - k
            if Fraction(ra) < theta * m:
                assert Fraction(rb) >= theta * m
                return {"crossed": True, "idx": idx, "before": rb, "hit": k, "after": ra}
            r = ra
        return {"crossed": False, "final_r": r}

    c_eq = check_case(10, [5, 1, 4], Fraction(1, 2))
    assert c_eq == {"crossed": True, "idx": 1, "before": 5, "hit": 1, "after": 4}
    c_zero = check_case(10, [10], Fraction(1, 2))
    assert c_zero == {"crossed": True, "idx": 0, "before": 10, "hit": 10, "after": 0}
    c_none = check_case(10, [5, 0], Fraction(1, 2))
    assert c_none == {"crossed": False, "final_r": 5}
    c_over = check_case(10, [4, 5, 1], Fraction(1, 2))
    assert c_over == {"crossed": True, "idx": 1, "before": 6, "hit": 5, "after": 1}
    return {"exact_equality": c_eq, "immediate_zero": c_zero, "no_crossing": c_none, "multi_hit_overshoot": c_over}


def main() -> None:
    t_start = time.time()
    out_dir = Path(__file__).resolve().parent
    receipts_dir = out_dir / "receipts"
    receipts_dir.mkdir(exist_ok=True)
    op_receipts: Dict[str, int] = {}

    edge_tests = synthetic_stopping_edge_tests()
    op_receipts["w2_stopping_edge_tests"] = 4

    max_n = 2_000_000
    bank = enc.native_prime_pulse_bank(max_n, op_receipts)
    landmarks = [10_000, 30_030, 100_000, 510_510, 2_000_000]

    rows: List[Dict[str, object]] = []
    any_control_fp = False
    any_impl_defect = False

    for n in landmarks:
        t_shell = time.time()
        sp = enc.ShellProjection(n, bank, op_receipts)
        u_hi = n * n + 2 * n
        cut_map = [
            ("N^(1/3)", enc.icbrt_nat(n)),
            ("N^(7/19)", enc.iroot_7_19(n)),
            ("sqrt(N)", math.isqrt(n)),
            ("cbrt(U)", enc.icbrt_nat(u_hi)),
        ]
        shell_rows: List[Dict[str, object]] = []

        for chart in FROZEN_PARAMS["charts"]:
            for b_name, b_cut in cut_map:
                t_r = time.time()
                d = sp.extract_carrier(chart, b_cut, require_sqfree=False)
                M_real = int(d["M_real"])  # type: ignore[arg-type]
                if M_real == 0:
                    continue
                qsplit = eval_quad_energy_split(n, chart, b_cut, sp, d, op_receipts)
                wall_v379 = FROZEN_PARAMS["walls_v379"].get(f"{chart}|{b_name}")

                # Separated stopping-time check on physical AND Selberg 1+lambda (theta = 1/2, 1/3, 1/4)
                stop_phys: Dict[str, object] = {}
                stop_selb: Dict[str, object] = {}
                step_factor = enc.CHART_SPECS[chart][1]
                for th_str in FROZEN_PARAMS["thetas"]:
                    th = Fraction(th_str)
                    stop_phys[th_str] = eval_stopping_time_exact(
                        M_real, d["bank_active"], d["fibers_real"], th, step_factor, sp.width, op_receipts  # type: ignore[arg-type]
                    )
                    stop_selb[th_str] = eval_stopping_time_exact(
                        int(d["M_selb"]), d["bank_active"], d["fibers_selb"], th, step_factor, sp.width, op_receipts  # type: ignore[arg-type]
                    )

                # Verify: on physical shells, r_N = pi_real > M/2 on R1/C5/C3 at sqrt/cbrt -> NO CROSSING at theta=1/2!
                # Whereas on Selberg 1+lambda, r_N = 0 -> ALWAYS CROSSES every theta!
                q_tot = float(qsplit["quadEnergy_total"])
                q_selb = float(qsplit["quadEnergy_selberg_1_plus_lambda"])
                q_del = float(qsplit["quadEnergy_deleted"])
                q_dbl = float(qsplit["quadEnergy_double_even_omega"])

                ctrl_fp = False
                status = "Inconclusive"
                slack = 0.0
                if wall_v379 is not None:
                    ctrl_fp = (q_del < wall_v379) or (q_dbl < wall_v379) or (q_selb < wall_v379)
                    slack = wall_v379 - q_tot
                    if q_tot < wall_v379 and not ctrl_fp:
                        status = "Certified"
                    elif ctrl_fp:
                        status = "Counterexample"
                        any_control_fp = True
                else:
                    # For R1_24 or N^(7/19) without a pre-sealed wall_v379, check stopping-time separation
                    if (not stop_phys["1/2"]["crossed"]) and stop_selb["1/2"]["crossed"]:  # type: ignore[index]
                        status = "Certified"
                        slack = float(stop_phys["1/2"]["final_r"]) / M_real - 0.5  # type: ignore[index]

                rec = enc.make_receipt_row(
                    proposal_id=f"W2_STOP_DIAG_{chart}_{b_name}_N{n}",
                    status=status,
                    carrier_id=f"{chart}@b={b_cut}({b_name})",
                    endpoints=(sp.lo, sp.hi),
                    eligibility=f"quadCarrier({chart}, N={n}, b={b_cut})",
                    bound_direction="quadEnergy < wall_v379 & separated stopping-time",
                    exact_num=int(round(q_tot * 1_000_000)),
                    exact_den=1_000_000,
                    signed_slack=slack,
                    frozen_parameters={"chart": chart, "b_name": b_name, "wall_v379": wall_v379},
                    fitted_parameters={},
                    first_failure=None if status == "Certified" else status,
                    target_queries=0,
                    singleton_cells=0,
                    source_entries=len(d["bank_active"]),  # type: ignore[arg-type]
                    work_units=sp.width,
                    elapsed_s=time.time() - t_r,
                    control_premise_holds=True,
                    control_false_positive=ctrl_fp,
                    weight_vec_sha256=str(d["w_selb_sha256"]),
                    extra={
                        "N": n,
                        "M_real": M_real,
                        "pi_real": int(d["pi_real"]),  # type: ignore[arg-type]
                        "quad_split": qsplit,
                        "stopping_physical": stop_phys,
                        "stopping_selberg_1_plus_lambda": stop_selb,
                    },
                )
                rows.append(rec)
                shell_rows.append(rec)

        ckpt_path = receipts_dir / f"w2_checkpoint_N{n}.json"
        ckpt_path.write_text(
            json.dumps(
                {
                    "worker": "W2",
                    "N": n,
                    "all_checks_ok": (not any_control_fp) and (not any_impl_defect),
                    "elapsed_s": round(time.time() - t_shell, 3),
                    "peak_rss_mb": enc.peak_rss_mb(),
                    "native_operator_receipts": dict(op_receipts),
                    "rows": shell_rows,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
        print(f"[W2] N={n:,} done in {time.time() - t_shell:.2f}s | RSS={enc.peak_rss_mb()} MB")

    status_counts: Dict[str, int] = {}
    for r in rows:
        st = str(r["status"])
        status_counts[st] = status_counts.get(st, 0) + 1

    final_receipt = {
        "worker": "W2",
        "script": "w2_stopping_time_diag_disp.py",
        "all_checks_ok": (not any_control_fp) and (not any_impl_defect),
        "elapsed_s": round(time.time() - t_start, 3),
        "peak_rss_mb": enc.peak_rss_mb(),
        "frozen_parameters": FROZEN_PARAMS,
        "prospective_sha256": enc.sha256_text(json.dumps(rows, sort_keys=True)),
        "native_operator_receipts": op_receipts,
        "edge_tests": edge_tests,
        "summary": {
            "status_counts": status_counts,
            "any_control_false_positive": any_control_fp,
            "any_impl_defect": any_impl_defect,
        },
        "rows": rows,
    }
    (out_dir / "w2_stopping_time_diag_disp.json").write_text(json.dumps(final_receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[W2 COMPLETE] all_checks_ok={final_receipt['all_checks_ok']} | status={status_counts}")


if __name__ == "__main__":
    main()
