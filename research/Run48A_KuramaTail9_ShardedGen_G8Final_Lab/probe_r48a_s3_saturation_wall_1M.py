"""
Run 48A Shard S3: Centered-Pronic Saturation Wall Assault (N in {262144, 518400, 1000000}).

Pure-integer / exact rational carrier probe (`NFF-LAW-2c+`), zero target-primality
peeking in bounding/forecast paths, separate evaluation of concrete physical
evaluator sub-naivety vs. conditional receiver validity, and N = 1M sub-curvature
ModularFiberMultigraph peeling.
"""

from pathlib import Path
import sys
from typing import Any, Dict, List

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

from kurama_tail9_canonical_engine import (
    build_native_layer_audit,
    evaluate_centered_pronic_scale,
    gcd_free_rat_pair,
    isqrt_int,
    sieve_primes_up_to,
    to_normalized_scale_feature,
    write_canonical_receipt,
)


S3_SCALES = (262144, 518400, 1000000)
RUN47_SINGLE_ARC_MUR_OPS_N1M = 1230715


def run_s3_probe() -> int:
    n_max = 1000000
    t_max = n_max * (n_max + 1)
    hw_max = 2 * isqrt_int(n_max)
    u_max = isqrt_int(t_max + hw_max)
    primes = sieve_primes_up_to(u_max)

    scale_features: List[Dict[str, Any]] = []
    prospective_scales: List[Dict[str, Any]] = []
    eval_vs_receiver: List[Dict[str, Any]] = []
    checks_detail: List[Dict[str, Any]] = []
    checks_passed = 0
    checks_total = 0

    def record_check(name: str, passed: bool, detail: str) -> None:
        nonlocal checks_passed, checks_total
        checks_total += 1
        if passed:
            checks_passed += 1
        checks_detail.append({"check": name, "passed": passed, "detail": detail})

    res_1m = None
    total_ops_all_scales = 0
    total_naive_ops_all_scales = 0

    for n_val in S3_SCALES:
        res = evaluate_centered_pronic_scale(n_val, primes, run_trace_audit=True)
        feat = to_normalized_scale_feature(res)
        feat["naive_ops"] = res.naive_ops
        feat["tail_primes_count"] = res.tail_primes_count
        scale_features.append(feat)

        subnaive_flag = res.total_internal_ops < res.naive_ops
        receiver_flag = (res.post_open_soundness_violations == 0) and (
            res.bilinear_floor <= res.pa_count
        )

        prospective_scales.append(
            {
                "N": res.n_val,
                "window_kind": res.window_kind,
                "lo": res.lo,
                "hi": res.hi,
                "q0": res.q0,
                "u_sqrt": res.u_sqrt,
                "R": res.r_count,
                "q_curv": res.q_curv,
                "pi_1mod24": res.pi_1mod24,
                "subcurv_mass": res.subcurv_mass,
                "bilinear_cap": res.bilinear_cap,
                "bilinear_floor": res.bilinear_floor,
                "total_internal_ops": res.total_internal_ops,
                "naive_ops": res.naive_ops,
                "prestrip_min_width": res.prestrip_min_width,
                "singleton_cells": res.singleton_cells,
            }
        )

        eval_vs_receiver.append(
            {
                "N": res.n_val,
                "total_internal_ops": res.total_internal_ops,
                "naive_ops": res.naive_ops,
                "s3_macro_v2_concrete_physical_evaluator_subnaive": subnaive_flag,
                "conditional_receiver_valid": receiver_flag,
                "post_open_soundness_violations": res.post_open_soundness_violations,
            }
        )

        total_ops_all_scales += res.total_internal_ops
        total_naive_ops_all_scales += res.naive_ops

        op_sum = (
            res.ops_descent
            + res.ops_marginal
            + res.ops_phase_mask
            + res.ops_mod_inv
            + res.ops_graph_peeling
        )
        record_check(
            f"s3_N{n_val}_op_conservation",
            op_sum == res.total_internal_ops and res.total_internal_ops > 0,
            f"op_sum={op_sum} total={res.total_internal_ops}",
        )
        record_check(
            f"s3_N{n_val}_nonsingleton_and_sound",
            (res.singleton_cells == 0)
            and (res.prestrip_min_width >= 2)
            and (res.post_open_soundness_violations == 0)
            and (res.bilinear_floor <= res.pa_count),
            f"sing={res.singleton_cells} minw={res.prestrip_min_width} viol={res.post_open_soundness_violations}",
        )
        record_check(
            f"s3_N{n_val}_subnaive_evaluator",
            subnaive_flag and (subnaive_flag == res.eval_subnaive),
            f"ops={res.total_internal_ops} naive={res.naive_ops}",
        )
        record_check(
            f"s3_N{n_val}_receiver_valid",
            receiver_flag and (receiver_flag == res.conditional_receiver_valid),
            f"floor={res.bilinear_floor} PA={res.pa_count}",
        )

        if n_val == 1000000:
            res_1m = res

    if res_1m is None:
        raise RuntimeError("Missing N=1000000 evaluation in S3")

    # Verify exact N = 1,000,000 anchor invariants
    record_check(
        "s3_N1M_exact_anchor_metrics",
        (res_1m.r_count == 278)
        and (res_1m.pa_count == 156)
        and (res_1m.q_curv == 15811)
        and (res_1m.pi_1mod24 == 9671)
        and (res_1m.subcurv_mass == 1294)
        and (res_1m.prestrip_min_width >= 2)
        and (res_1m.singleton_cells == 0)
        and (res_1m.post_open_soundness_violations == 0),
        (
            f"R={res_1m.r_count} PA={res_1m.pa_count} q_curv={res_1m.q_curv} "
            f"pi_1mod24={res_1m.pi_1mod24} subcurv={res_1m.subcurv_mass}"
        ),
    )

    cap_over_r_1m = gcd_free_rat_pair(res_1m.bilinear_cap, res_1m.r_count)
    n1m_subnaive = res_1m.total_internal_ops < res_1m.naive_ops
    n1m_beats_mur = res_1m.total_internal_ops < RUN47_SINGLE_ARC_MUR_OPS_N1M
    n1m_breaks_sat = (res_1m.bilinear_floor > 0) and (res_1m.total_internal_ops < 9671)
    n1m_receiver_valid = (res_1m.post_open_soundness_violations == 0) and (
        res_1m.bilinear_floor <= res_1m.pa_count
    )

    record_check(
        "s3_N1M_beats_single_arc_mur_ops",
        n1m_beats_mur,
        f"ops={res_1m.total_internal_ops} mur={RUN47_SINGLE_ARC_MUR_OPS_N1M}",
    )
    record_check(
        "s3_N1M_subcurv_fiber_peeling",
        (res_1m.subcurv_peelable_frac["den"] == 1294)
        and (res_1m.subcurv_peelable_frac["num"] > 0)
        and (res_1m.subcurv_cycle_rank_beta1 >= 0),
        (
            f"peel={res_1m.subcurv_peelable_frac['num']}/{res_1m.subcurv_peelable_frac['den']} "
            f"beta1={res_1m.subcurv_cycle_rank_beta1}"
        ),
    )

    if checks_passed != checks_total:
        raise RuntimeError(f"S3 checks failed: {checks_passed}/{checks_total}")

    n1m_summary = {
        "N": res_1m.n_val,
        "R": res_1m.r_count,
        "PA": res_1m.pa_count,
        "q_curv": res_1m.q_curv,
        "pi_1mod24": res_1m.pi_1mod24,
        "subcurv_mass": res_1m.subcurv_mass,
        "prestrip_min_width": res_1m.prestrip_min_width,
        "singleton_cells": res_1m.singleton_cells,
        "post_open_soundness_violations": res_1m.post_open_soundness_violations,
        "s3_N1M_nonzero_singleton_cells_counted": res_1m.singleton_cells,
        "s3_N1M_kurama_v2_bilinear_cap_over_R": cap_over_r_1m,
        "s3_N1M_kurama_v2_bilinear_certified_floor": res_1m.bilinear_floor,
        "s3_N1M_total_internal_ops": res_1m.total_internal_ops,
        "s3_N1M_naive_ops": res_1m.naive_ops,
        "s3_macro_v2_concrete_physical_evaluator_subnaive": n1m_subnaive,
        "conditional_receiver_valid": n1m_receiver_valid,
        "bilinear_2d_beats_single_arc_mur_ops_N1M": n1m_beats_mur,
        "run47_single_arc_mur_ops_N1M": RUN47_SINGLE_ARC_MUR_OPS_N1M,
        "s3_N1M_breaks_pronic_saturation_sub9671_ops": n1m_breaks_sat,
        "fiber_N1M_subcurv_peelable_fraction": res_1m.subcurv_peelable_frac,
        "fiber_N1M_subcurv_cycle_rank_beta1": res_1m.subcurv_cycle_rank_beta1,
        "fiber_N1M_pair": [res_1m.fiber_pair[0], res_1m.fiber_pair[1]],
        "fiber_N1M_subcurv_pair": [
            res_1m.subcurv_fiber_pair[0],
            res_1m.subcurv_fiber_pair[1],
        ],
    }

    crosscheck_contrib = {
        "s3_N1M_nonzero_singleton_cells_counted": res_1m.singleton_cells,
        "s3_N1M_kurama_v2_bilinear_cap_over_R": cap_over_r_1m,
        "s3_N1M_kurama_v2_bilinear_certified_floor": res_1m.bilinear_floor,
        "s3_N1M_total_internal_ops": res_1m.total_internal_ops,
        "s3_N1M_breaks_pronic_saturation_sub9671_ops": n1m_breaks_sat,
        "s3_macro_v2_concrete_physical_evaluator_subnaive": n1m_subnaive,
        "fiber_N1M_subcurv_peelable_fraction": res_1m.subcurv_peelable_frac,
        "fiber_N1M_subcurv_cycle_rank_beta1": res_1m.subcurv_cycle_rank_beta1,
        "bilinear_2d_beats_single_arc_mur_ops_N1M": n1m_beats_mur,
    }

    prospective_payload = {
        "probe_id": "R48A-S3",
        "window_kind": "centered_pronic",
        "scales": list(S3_SCALES),
        "prospective_scales": prospective_scales,
    }

    results_payload = {
        "shard": "S3",
        "window_kind": "centered_pronic",
        "scales": list(S3_SCALES),
        "scale_features": scale_features,
        "n1m_saturation_summary": n1m_summary,
        "evaluator_vs_receiver_separation": eval_vs_receiver,
        "checks_detail": checks_detail,
        "crosscheck_contrib": crosscheck_contrib,
    }

    native_operator_receipts = {
        "scales_evaluated": len(S3_SCALES),
        "primes_sieved_count": len(primes),
        "n1m_r_count": res_1m.r_count,
        "n1m_subcurv_mass": res_1m.subcurv_mass,
        "n1m_total_internal_ops": res_1m.total_internal_ops,
        "n1m_naive_ops": res_1m.naive_ops,
        "total_internal_ops_all_scales": total_ops_all_scales,
        "total_naive_ops_all_scales": total_naive_ops_all_scales,
        "checks_passed": checks_passed,
    }

    native_layer_audit = build_native_layer_audit(
        step_symbols={
            "1_absorb": ["sieve_primes_up_to", "isqrt_int", "segmented_rough_carrier"],
            "2_resolve": ["evaluate_centered_pronic_scale", "best_rational_slope"],
            "3_eliminate": ["MacroStripInput", "MacroStripTrace", "eval_macro_strip_trace"],
            "4_transfer": ["peel_modular_fiber_multigraph", "canonical_fiber_pair"],
            "5_bound_residual": ["gcd_free_rat_pair", "to_normalized_scale_feature"],
        },
        step_justifications={
            "1_absorb": "Absorbed head primes <= q0 into segmented integer rough carrier without gcd.",
            "2_resolve": "Resolved 2D pronic-reflection bilinear strips T - r = p * u with exact slope (b, c).",
            "3_eliminate": "Eliminated infeasible strip slots via Tails 1-8 cascade and mod-phase mask with min width >= 2.",
            "4_transfer": "Transferred R_N and subcurv primes onto physical-edge ModularFiberMultigraph without edge collapse.",
            "5_bound_residual": "Evaluated subnaive op accounting separately from post-hoc PA receiver validity.",
        },
    )

    out_path = str(LAB_DIR.joinpath("r48a_s3_receipt.json"))
    write_canonical_receipt(
        out_path=out_path,
        probe_id="R48A-S3",
        checks_passed=checks_passed,
        checks_total=checks_total,
        native_operator_receipts=native_operator_receipts,
        native_layer_audit=native_layer_audit,
        prospective_payload=prospective_payload,
        results_payload=results_payload,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_s3_probe())
