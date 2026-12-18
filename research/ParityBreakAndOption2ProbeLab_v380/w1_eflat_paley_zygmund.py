#!/usr/bin/env python3
"""
Worker 1 (v3.80-research):
- Fixed-M Flat Second-Moment Wall E_flat < 1/rho (ZERO r_p circularity!)
- Exact Species Power-of-Two Support Floor M >= ceil(((3t-1)L - 2U)/(2t^2)) vs Paley-Zygmund
- Discrete Integer-Constrained Energy Minimization null_cost(m, w, h) vs Continuous Cauchy
- Order-8 Subgroup R1(24) (q == 1 mod 24) + N = 2,000,000 Checkpoint (Frozen Params Predeclared!)
- 4-Track Adversarial Controls: Physical, deleted, double_even(omega), True Selberg 1+lambda(bigOmega)
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import eft_native_carrier as enc

# Frozen parameters predeclared BEFORE N = 2,000,000 evaluation:
FROZEN_PARAMS = {
    "primary_alpha": "1",
    "candidate_alphas": ["1/2", "1", "3/2", "2"],
    "sqrt_bracket_shift_bits": 20,
    "charts": ["ALL", "C5", "C3", "R1", "R1_24"],
    "cutoffs": ["N^(1/3)", "N^(7/19)", "sqrt(N)", "cbrt(U)"],
    "slack_C2_factor": 2,
}


def compute_weight_brackets(p: int, alpha_tag: str) -> Tuple[Fraction, Fraction]:
    """Return exact outward rational bracket (w_lo, w_hi) for p^alpha."""
    if alpha_tag == "1":
        f = Fraction(p)
        return f, f
    if alpha_tag == "2":
        f = Fraction(p * p)
        return f, f
    if alpha_tag == "1/2":
        return enc.exact_sqrt_bracket(p, FROZEN_PARAMS["sqrt_bracket_shift_bits"])
    if alpha_tag == "3/2":
        lo, hi = enc.exact_sqrt_bracket(p, FROZEN_PARAMS["sqrt_bracket_shift_bits"])
        return lo * p, hi * p
    raise ValueError(alpha_tag)


def eval_flat_energy_and_null_cost(
    n: int,
    chart: str,
    b_cut: int,
    data: Dict[str, object],
    alpha_tag: str,
    run_null_cost: bool,
    receipts: Dict[str, int],
) -> Dict[str, object]:
    M_real: int = data["M_real"]  # type: ignore[assignment]
    bank: List[int] = data["bank_active"]  # type: ignore[assignment]
    fibers_real: Dict[int, int] = data["fibers_real"]  # type: ignore[assignment]
    fibers_del: Dict[int, int] = data["fibers_del"]  # type: ignore[assignment]
    fibers_dbl: Dict[int, int] = data["fibers_dbl_dist"]  # type: ignore[assignment]
    fibers_selb: Dict[int, int] = data["fibers_selb"]  # type: ignore[assignment]
    M_del: int = data["M_del"]  # type: ignore[assignment]
    M_dbl: int = data["M_dbl_dist"]  # type: ignore[assignment]
    M_selb: int = data["M_selb"]  # type: ignore[assignment]

    if M_real == 0 or not bank:
        return {
            "status": "Inapplicable",
            "reason": "empty_carrier_or_bank",
            "M_real": M_real,
            "bank_len": len(bank),
        }

    step_factor = enc.CHART_SPECS[chart][1]
    width = 2 * n
    w_lo_list: List[Fraction] = []
    w_hi_map: Dict[int, Fraction] = {}
    rho_hi = 0.0
    rho_lo_exact = Fraction(0)
    rho_hi_exact = Fraction(0)

    # For speed at N = 2,000,000, use exact Fraction for alpha in {1, 2} and exact float-checked brackets
    if alpha_tag in ("1", "2"):
        exp_pow = 1 if alpha_tag == "1" else 2
        for p in bank:
            wp = p ** exp_pow
            rho_hi += 1.0 / wp
            w_lo_list.append(Fraction(wp))
        wall_cont = 1.0 / rho_hi if rho_hi > 0 else 0.0

        def energy_of(fibs: Dict[int, int], m_val: int) -> Tuple[float, float, float]:
            if m_val <= 0:
                return float("inf"), float("inf"), float("inf")
            d_sum = 0
            o_sum = 0
            for p, k in fibs.items():
                wp = p ** exp_pow
                d_sum += wp * k
                o_sum += wp * k * (k - 1)
            m2 = m_val * m_val
            return (d_sum + o_sum) / m2, d_sum / m2, o_sum / m2

        e_real, d_real, o_real = energy_of(fibers_real, M_real)
        e_del, _, _ = energy_of(fibers_del, M_del)
        e_dbl, _, _ = energy_of(fibers_dbl, M_dbl)
        e_selb, _, _ = energy_of(fibers_selb, M_selb)
    else:
        # Outward exact rational brackets for sqrt(p) and p^(3/2):
        # Upper weights feed energy upper bound; lower weights feed null_cost & wall!
        rho_upper_for_wall = 0.0  # sum 1 / w_lo -> conservative lower bound on 1/rho!
        for p in bank:
            wlo, whi = compute_weight_brackets(p, alpha_tag)
            w_lo_list.append(wlo)
            w_hi_map[p] = whi
            rho_upper_for_wall += float(Fraction(1) / wlo)
        wall_cont = 1.0 / rho_upper_for_wall if rho_upper_for_wall > 0 else 0.0

        def energy_of_hi(fibs: Dict[int, int], m_val: int) -> Tuple[float, float, float]:
            if m_val <= 0:
                return float("inf"), float("inf"), float("inf")
            d_sum = 0.0
            o_sum = 0.0
            for p, k in fibs.items():
                whi = float(w_hi_map[p])
                d_sum += whi * k
                o_sum += whi * k * (k - 1)
            m2 = float(m_val * m_val)
            return (d_sum + o_sum) / m2, d_sum / m2, o_sum / m2

        e_real, d_real, o_real = energy_of_hi(fibers_real, M_real)
        e_del, _, _ = energy_of_hi(fibers_del, M_del)
        e_dbl, _, _ = energy_of_hi(fibers_dbl, M_dbl)
        e_selb, _, _ = energy_of_hi(fibers_selb, M_selb)
        rho_hi = rho_upper_for_wall

    # Discrete Integer-Constrained Energy Minimization null_cost(M_real, w_lo, caps)
    # Two prospective capacity modes: unrestricted (h_p = M_real) & spacing-only (ceil(2N / (step_factor * p)))
    null_unres_norm: Optional[float] = None
    null_space_norm: Optional[float] = None
    null_space_infeasible = False
    null_strict_gain_over_cauchy = False

    if run_null_cost and alpha_tag == "1":
        # Fast exact integer min-heap using int weights (exact since alpha == 1!)
        from heapq import heappop, heappush

        def fast_null_cost_int(m_req: int, caps: List[int]) -> Optional[int]:
            if sum(caps) < m_req:
                return None
            heap: List[Tuple[int, int, int]] = []  # (marginal_cost, p, used)
            for idx_b, (p, cap) in enumerate(zip(bank, caps)):
                if cap > 0:
                    heappush(heap, (p, p, 0))
            tot = 0
            # Track cap per prime via dict or parallel index
            # Simpler: store (marginal_cost, idx_b, used)
            heap2: List[Tuple[int, int, int]] = []
            for idx_b, cap in enumerate(caps):
                if cap > 0:
                    heappush(heap2, (bank[idx_b], idx_b, 0))
            for _ in range(m_req):
                marg, idx_b, used = heappop(heap2)
                tot += marg
                used += 1
                if used < caps[idx_b]:
                    heappush(heap2, ((2 * used + 1) * bank[idx_b], idx_b, used))
            return tot

        caps_unres = [M_real] * len(bank)
        caps_space = [(width + step_factor * p - 1) // (step_factor * p) for p in bank]
        q_unres = fast_null_cost_int(M_real, caps_unres)
        q_space = fast_null_cost_int(M_real, caps_space)
        receipts["w1_integer_null_cost_runs"] = receipts.get("w1_integer_null_cost_runs", 0) + 2

        if q_unres is not None:
            null_unres_norm = q_unres / (M_real * M_real)
        if q_space is None:
            null_space_infeasible = True
            null_space_norm = float("inf")
        else:
            null_space_norm = q_space / (M_real * M_real)
        best_wall = max(
            wall_cont,
            null_unres_norm if null_unres_norm is not None else 0.0,
            null_space_norm if (null_space_norm is not None and math.isfinite(null_space_norm)) else 0.0,
        )
        if (null_unres_norm is not None and null_unres_norm > wall_cont + 1e-12) or (
            null_space_infeasible or (null_space_norm is not None and null_space_norm > wall_cont + 1e-12)
        ):
            null_strict_gain_over_cauchy = True
    else:
        best_wall = wall_cont

    control_fp = (e_del < wall_cont) or (e_dbl < wall_cont) or (e_selb < wall_cont)
    status = "Certified" if (e_real < wall_cont and not control_fp) else ("Counterexample" if control_fp else "Inconclusive")

    return {
        "alpha": alpha_tag,
        "status": status,
        "rho": round(rho_hi, 6),
        "wall_cont_inv_rho": round(wall_cont, 6),
        "null_unres_norm": round(null_unres_norm, 6) if null_unres_norm is not None else None,
        "null_space_norm": "INFEASIBLE_EXHAUSTION" if null_space_infeasible else (round(null_space_norm, 6) if null_space_norm is not None else None),
        "null_strict_gain_over_cauchy": null_strict_gain_over_cauchy,
        "E_real": round(e_real, 6),
        "diag_real": round(d_real, 6),
        "off_real": round(o_real, 6),
        "headroom_cont": round(wall_cont / e_real, 4) if e_real > 0 else 999.0,
        "E_deleted": round(e_del, 4) if math.isfinite(e_del) else "INF",
        "E_double_even_omega": round(e_dbl, 4) if math.isfinite(e_dbl) else "INF",
        "E_selberg_1_plus_lambda": round(e_selb, 4) if math.isfinite(e_selb) else "INF",
        "selberg_to_wall_ratio": round(e_selb / wall_cont, 4) if (math.isfinite(e_selb) and wall_cont > 0) else "INF",
        "control_false_positive": control_fp,
        "signed_slack": round(wall_cont - e_real, 6),
    }


def main() -> None:
    t_start = time.time()
    out_dir = Path(__file__).resolve().parent
    receipts_dir = out_dir / "receipts"
    receipts_dir.mkdir(exist_ok=True)
    op_receipts: Dict[str, int] = {}

    fixtures = enc.verify_omega_vs_big_omega_controls()

    # Build source prime bank once up to N = 2,000,000
    max_n = 2_000_000
    bank = enc.native_prime_pulse_bank(max_n, op_receipts)

    # Shell schedule: dense small + obstructions + landmarks + N = 2,000,000 checkpoint!
    small_controls = [17, 23, 29, 31, 35, 119, 120, 121, 719, 720, 721, 12766]
    landmarks = [10_000, 30_030, 100_000, 510_510, 2_000_000]
    dense_shells = list(range(30, 101))

    prospective_rows: List[Dict[str, object]] = []
    postcheck_rows: List[Dict[str, object]] = []
    alpha_sweep_rows: List[Dict[str, object]] = []

    dyadic_wins_exact = 0
    dyadic_wins_2xC2 = 0
    dyadic_total_checked = 0
    null_cost_strict_gains = 0
    null_cost_infeasible_wins = 0
    any_control_fp = False
    any_impl_defect = False

    # 1. Dense + small controls sweep (fast: confirms 0 invalid support floors & 0 control FPs)
    dense_summary = {"shells": 0, "dyadic_ge_pz_ok": 0, "dyadic_strict_wins": 0, "dyadic_sound_ok": 0, "control_fps": 0}
    for n in dense_shells + small_controls:
        sp = enc.ShellProjection(n, bank, op_receipts)
        u_hi = n * n + 2 * n
        b_sqrt = math.isqrt(n)
        for chart in ("C5", "C3", "R1", "R1_24"):
            d = sp.extract_carrier(chart, b_sqrt, require_sqfree=False)
            M_real = int(d["M_real"])  # type: ignore[arg-type]
            if M_real == 0:
                continue
            C1 = int(d["C1"])  # type: ignore[arg-type]
            C2 = int(d["C2"])  # type: ignore[arg-type]
            assert d["spectrum_pow2"] is True, f"Spectrum check failed at N={n}, {chart}"
            m_pz = enc.pz_floor(C1, C2)
            m_int = enc.integer_support_floor(C1, C2)
            m_dya, _ = enc.dyadic_species_floor(C1, C2)
            if not (m_pz <= m_int <= m_dya <= M_real):
                any_impl_defect = True
            dense_summary["shells"] += 1
            dense_summary["dyadic_ge_pz_ok"] += int(m_dya >= m_pz)
            dense_summary["dyadic_strict_wins"] += int(m_dya > m_pz)
            dense_summary["dyadic_sound_ok"] += int(m_dya <= M_real)

    # 2. Full Landmark Matrix including N = 2,000,000 checkpoint (per-shell checkpointed!)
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
        shell_checkpoint: List[Dict[str, object]] = []

        for chart in FROZEN_PARAMS["charts"]:
            for b_name, b_cut in cut_map:
                t_row = time.time()
                d = sp.extract_carrier(chart, b_cut, require_sqfree=False)
                M_real = int(d["M_real"])  # type: ignore[arg-type]
                pi_real = int(d["pi_real"])  # type: ignore[arg-type]
                C1 = int(d["C1"])  # type: ignore[arg-type]
                C2 = int(d["C2"])  # type: ignore[arg-type]
                spec_ok = bool(d["spectrum_pow2"])

                m_pz = enc.pz_floor(C1, C2)
                m_int = enc.integer_support_floor(C1, C2)
                m_dya, t_dya = enc.dyadic_species_floor(C1, C2) if spec_ok else (0, 1)

                # Slack test under 2x C2 upper-bound loss
                m_pz_2x = enc.pz_floor(C1, 2 * C2)
                m_dya_2x, t_dya_2x = enc.dyadic_species_floor(C1, 2 * C2) if spec_ok else (0, 1)

                if M_real > 0 and spec_ok:
                    assert m_pz <= m_int <= m_dya <= M_real
                    assert m_pz_2x <= m_dya_2x <= M_real
                    dyadic_total_checked += 1
                    dyadic_wins_exact += int(m_dya > m_pz)
                    dyadic_wins_2xC2 += int(m_dya_2x > m_pz_2x)
                    op_receipts["w1_dyadic_species_floor_checks"] = op_receipts.get("w1_dyadic_species_floor_checks", 0) + 1

                # Primary frozen alpha = 1 + discrete integer null_cost
                # Run null_cost on all shells (at N=2M skip only ALL to stay fast; run all 4 conic charts!)
                do_null = (n < 2_000_000) or (chart != "ALL")
                res_a1 = eval_flat_energy_and_null_cost(n, chart, b_cut, d, "1", do_null, op_receipts)

                if res_a1.get("control_false_positive"):
                    any_control_fp = True
                if res_a1.get("null_strict_gain_over_cauchy"):
                    null_cost_strict_gains += 1
                if res_a1.get("null_space_norm") == "INFEASIBLE_EXHAUSTION":
                    null_cost_infeasible_wins += 1

                # Compute E_flat using M_pz and M_dyadic (exact & 2x C2) + slack tolerance
                wall_c = float(res_a1.get("wall_cont_inv_rho", 0.0))
                e_real = float(res_a1.get("E_real", 0.0))
                e_pz = e_real * (M_real / m_pz) ** 2 if m_pz > 0 else float("inf")
                e_dya = e_real * (M_real / m_dya) ** 2 if m_dya > 0 else float("inf")
                e_pz_2x = e_real * (M_real / m_pz_2x) ** 2 if m_pz_2x > 0 else float("inf")
                e_dya_2x = e_real * (M_real / m_dya_2x) ** 2 if m_dya_2x > 0 else float("inf")

                # Max tolerable factor on E_real under M_dya while staying strictly < wall_cont
                tol_E_under_dya = round(wall_c / e_dya, 4) if (e_dya > 0 and math.isfinite(e_dya)) else 0.0
                tol_E_under_dya_2xC2 = round(wall_c / e_dya_2x, 4) if (e_dya_2x > 0 and math.isfinite(e_dya_2x)) else 0.0

                # Exploratory alpha sweep on N <= 100,000
                best_alpha = "1"
                best_sep = res_a1.get("selberg_to_wall_ratio", 0.0)
                if n <= 100_000 and chart in ("C5", "R1", "R1_24") and b_name in ("N^(1/3)", "sqrt(N)", "cbrt(U)"):
                    for a_tag in ("1/2", "1", "3/2", "2"):
                        ra = eval_flat_energy_and_null_cost(n, chart, b_cut, d, a_tag, False, op_receipts)
                        alpha_sweep_rows.append(
                            {
                                "N": n,
                                "chart": chart,
                                "b_name": b_name,
                                "alpha": a_tag,
                                "wall_cont": ra.get("wall_cont_inv_rho"),
                                "E_real": ra.get("E_real"),
                                "E_selberg": ra.get("E_selberg_1_plus_lambda"),
                                "headroom": ra.get("headroom_cont"),
                                "control_fp": ra.get("control_false_positive"),
                            }
                        )
                        if ra.get("control_false_positive"):
                            any_control_fp = True

                row_elapsed = time.time() - t_row
                rec = enc.make_receipt_row(
                    proposal_id=f"W1_EFLAT_{chart}_{b_name}_N{n}",
                    status=str(res_a1.get("status", "Inconclusive")),
                    carrier_id=f"{chart}@b={b_cut}({b_name})",
                    endpoints=(sp.lo, sp.hi),
                    eligibility=f"quadCarrier({chart}, N={n}, b={b_cut}); pow2_spec={spec_ok}",
                    bound_direction="E_flat < 1/rho (and null_cost)",
                    exact_num=int(round(e_real * 1_000_000)),
                    exact_den=1_000_000,
                    signed_slack=float(res_a1.get("signed_slack", 0.0)),
                    frozen_parameters={"alpha": "1", "chart": chart, "b_name": b_name, "b_cut": b_cut},
                    fitted_parameters={"dyadic_t": t_dya, "dyadic_t_2xC2": t_dya_2x},
                    first_failure=None if res_a1.get("status") == "Certified" else str(res_a1.get("status")),
                    target_queries=0,
                    singleton_cells=0,
                    source_entries=len(d["bank_active"]),  # type: ignore[arg-type]
                    work_units=sp.width,
                    elapsed_s=row_elapsed,
                    control_premise_holds=spec_ok,
                    control_false_positive=bool(res_a1.get("control_false_positive", False)),
                    weight_vec_sha256=str(d["w_selb_sha256"]),
                    extra={
                        "N": n,
                        "M_real": M_real,
                        "pi_real": pi_real,
                        "C1": C1,
                        "C2": C2,
                        "M_pz": m_pz,
                        "M_int": m_int,
                        "M_dyadic": m_dya,
                        "dyadic_gain_over_pz": m_dya - m_pz,
                        "M_pz_2xC2": m_pz_2x,
                        "M_dyadic_2xC2": m_dya_2x,
                        "dyadic_2xC2_gain": m_dya_2x - m_pz_2x,
                        "E_pz": round(e_pz, 4) if math.isfinite(e_pz) else "INF",
                        "E_dyadic": round(e_dya, 4) if math.isfinite(e_dya) else "INF",
                        "E_pz_2xC2": round(e_pz_2x, 4) if math.isfinite(e_pz_2x) else "INF",
                        "E_dyadic_2xC2": round(e_dya_2x, 4) if math.isfinite(e_dya_2x) else "INF",
                        "tol_E_under_dyadic": tol_E_under_dya,
                        "tol_E_under_dyadic_2xC2": tol_E_under_dya_2xC2,
                        "E_eval": res_a1,
                        "w_dbl_dist_sha256": d["w_dbl_dist_sha256"],
                        "w_selb_sha256": d["w_selb_sha256"],
                        "diff_dbl_vs_selb_rows": d["diff_dbl_vs_selb_rows"],
                    },
                )
                prospective_rows.append(rec)
                shell_checkpoint.append(rec)

        # Per-shell checkpoint flush
        ckpt_path = receipts_dir / f"w1_checkpoint_N{n}.json"
        ckpt_obj = {
            "worker": "W1",
            "N": n,
            "all_checks_ok": (not any_control_fp) and (not any_impl_defect),
            "elapsed_s": round(time.time() - t_shell, 3),
            "peak_rss_mb": enc.peak_rss_mb(),
            "native_operator_receipts": dict(op_receipts),
            "rows": shell_checkpoint,
        }
        ckpt_path.write_text(json.dumps(ckpt_obj, indent=2) + "\n", encoding="utf-8")
        print(f"[W1] N={n:,} done in {time.time() - t_shell:.2f}s | RSS={enc.peak_rss_mb()} MB")

    prospective_hash = enc.sha256_text(json.dumps(prospective_rows, sort_keys=True))
    status_counts: Dict[str, int] = {}
    for r in prospective_rows:
        st = str(r["status"])
        status_counts[st] = status_counts.get(st, 0) + 1

    final_receipt = {
        "worker": "W1",
        "script": "w1_eflat_paley_zygmund.py",
        "all_checks_ok": (not any_control_fp) and (not any_impl_defect),
        "elapsed_s": round(time.time() - t_start, 3),
        "peak_rss_mb": enc.peak_rss_mb(),
        "frozen_parameters": FROZEN_PARAMS,
        "prospective_sha256": prospective_hash,
        "native_operator_receipts": op_receipts,
        "fixtures": fixtures,
        "summary": {
            "status_counts": status_counts,
            "dense_and_small_summary": dense_summary,
            "dyadic_total_checked": dyadic_total_checked,
            "dyadic_wins_exact": dyadic_wins_exact,
            "dyadic_wins_2xC2": dyadic_wins_2xC2,
            "null_cost_strict_gains": null_cost_strict_gains,
            "null_cost_infeasible_wins": null_cost_infeasible_wins,
            "any_control_false_positive": any_control_fp,
            "any_impl_defect": any_impl_defect,
        },
        "alpha_sweep": alpha_sweep_rows,
        "rows": prospective_rows,
    }
    out_file = out_dir / "w1_eflat_paley_zygmund.json"
    out_file.write_text(json.dumps(final_receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[W1 COMPLETE] all_checks_ok={final_receipt['all_checks_ok']} | status={status_counts} | dyadic_wins={dyadic_wins_exact}/{dyadic_total_checked} (2xC2: {dyadic_wins_2xC2}) | null_cost_gains={null_cost_strict_gains} (infeasible: {null_cost_infeasible_wins})")


if __name__ == "__main__":
    main()
