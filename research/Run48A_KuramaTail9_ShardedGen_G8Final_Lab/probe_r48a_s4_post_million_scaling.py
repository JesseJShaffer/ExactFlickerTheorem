"""
Run 48A Shard S4: Post-Million Centered-Pronic Scaling (N in {2000000, 5000000, 10000000}).

Uses a single pure-integer prime sieve up to isqrt_int(T_10M + hw_10M) passed to
evaluate_centered_pronic_scale, emitting normalized scale features and all 5 exact
rational scaling ratios per scale (`cap_over_R`, `subcurv_mass_over_R`,
`ops_over_pi_1mod24`, `peelable_fraction`, `beta1_over_E`).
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
    isqrt_int,
    rat_lt,
    sieve_primes_up_to,
    to_normalized_scale_feature,
    to_s4_scaling_ratios,
    write_canonical_receipt,
)


S4_SCALES = (2000000, 5000000, 10000000)


def run_s4_probe() -> int:
    n_10m = 10000000
    t_10m = n_10m * (n_10m + 1)
    hw_10m = 2 * isqrt_int(n_10m)
    u_10m = isqrt_int(t_10m + hw_10m)
    primes = sieve_primes_up_to(u_10m)

    scale_features: List[Dict[str, Any]] = []
    derived_scaling_ratios: Dict[str, Dict[str, Dict[str, int]]] = {}
    prospective_scales: List[Dict[str, Any]] = []
    checks_detail: List[Dict[str, Any]] = []
    checks_passed = 0
    checks_total = 0

    def record_check(name: str, passed: bool, detail: str) -> None:
        nonlocal checks_passed, checks_total
        checks_total += 1
        if passed:
            checks_passed += 1
        checks_detail.append({"check": name, "passed": passed, "detail": detail})

    prev_r = 0
    prev_pi1 = 0
    prev_subcurv = 0
    prev_ops = 0
    prev_ops_ratio = None
    total_ops_all_scales = 0
    total_r_all_scales = 0
    s4_scaling_0_viol = True

    for n_val in S4_SCALES:
        res = evaluate_centered_pronic_scale(n_val, primes, run_trace_audit=True)
        feat = to_normalized_scale_feature(res)
        ratios = to_s4_scaling_ratios(res)
        scale_features.append(feat)
        derived_scaling_ratios[str(n_val)] = ratios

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
                "prestrip_min_width": res.prestrip_min_width,
                "singleton_cells": res.singleton_cells,
            }
        )

        total_ops_all_scales += res.total_internal_ops
        total_r_all_scales += res.r_count

        op_sum = (
            res.ops_descent
            + res.ops_marginal
            + res.ops_phase_mask
            + res.ops_mod_inv
            + res.ops_graph_peeling
        )
        scale_ok = (
            (res.window_kind == "centered_pronic")
            and (res.r_count > 0)
            and (res.singleton_cells == 0)
            and (res.prestrip_min_width >= 2)
            and (res.post_open_soundness_violations == 0)
            and (res.bilinear_floor <= res.pa_count)
            and (op_sum == res.total_internal_ops)
            and (res.total_internal_ops < res.naive_ops)
            and (ratios["cap_over_R"]["den"] > 0)
            and (ratios["subcurv_mass_over_R"]["den"] > 0)
            and (ratios["ops_over_pi_1mod24"]["den"] > 0)
            and (ratios["peelable_fraction"]["den"] > 0)
            and (ratios["beta1_over_E"]["den"] > 0)
        )
        if not scale_ok:
            s4_scaling_0_viol = False
        record_check(
            f"s4_N{n_val}_carrier_and_ratios_ok",
            scale_ok,
            (
                f"R={res.r_count} PA={res.pa_count} subcurv={res.subcurv_mass} "
                f"ops={res.total_internal_ops} peel={res.peelable_frac['num']}/{res.peelable_frac['den']} "
                f"beta1={res.cycle_rank_beta1}"
            ),
        )

        if prev_r > 0:
            mono_ok = (
                (res.r_count > prev_r)
                and (res.pi_1mod24 > prev_pi1)
                and (res.subcurv_mass > prev_subcurv)
                and (res.total_internal_ops > prev_ops)
            )
            sublin_ok = (prev_ops_ratio is not None) and rat_lt(
                ratios["ops_over_pi_1mod24"], prev_ops_ratio
            )
            if not (mono_ok and sublin_ok):
                s4_scaling_0_viol = False
            record_check(
                f"s4_N{n_val}_monotone_and_sublinear_ops_ratio",
                mono_ok and sublin_ok,
                (
                    f"R:{prev_r}->{res.r_count} ops/pi1:{prev_ops_ratio['num']}/{prev_ops_ratio['den']}"
                    f"->{ratios['ops_over_pi_1mod24']['num']}/{ratios['ops_over_pi_1mod24']['den']}"
                ),
            )

        prev_r = res.r_count
        prev_pi1 = res.pi_1mod24
        prev_subcurv = res.subcurv_mass
        prev_ops = res.total_internal_ops
        prev_ops_ratio = ratios["ops_over_pi_1mod24"]

    record_check(
        "s4_post_million_N2M_5M_10M_scaling_0_viol",
        s4_scaling_0_viol,
        f"s4_scaling_0_viol={s4_scaling_0_viol}",
    )

    if checks_passed != checks_total:
        raise RuntimeError(f"S4 checks failed: {checks_passed}/{checks_total}")

    crosscheck_contrib = {
        "s4_post_million_N2M_5M_10M_scaling_0_viol": s4_scaling_0_viol,
    }

    prospective_payload = {
        "probe_id": "R48A-S4",
        "window_kind": "centered_pronic",
        "scales": list(S4_SCALES),
        "u_max_10m": u_10m,
        "prospective_scales": prospective_scales,
    }

    results_payload = {
        "shard": "S4",
        "window_kind": "centered_pronic",
        "scales": list(S4_SCALES),
        "scale_features": scale_features,
        "derived_scaling_ratios": derived_scaling_ratios,
        "checks_detail": checks_detail,
        "crosscheck_contrib": crosscheck_contrib,
    }

    native_operator_receipts = {
        "scales_evaluated": len(S4_SCALES),
        "primes_sieved_up_to_10m": len(primes),
        "u_max_10m": u_10m,
        "total_r_all_scales": total_r_all_scales,
        "total_internal_ops_all_scales": total_ops_all_scales,
        "checks_passed": checks_passed,
    }

    native_layer_audit = build_native_layer_audit(
        step_symbols={
            "1_absorb": ["sieve_primes_up_to", "isqrt_int", "segmented_rough_carrier"],
            "2_resolve": ["evaluate_centered_pronic_scale", "best_rational_slope"],
            "3_eliminate": ["MacroStripInput", "MacroStripTrace", "eval_macro_strip_trace"],
            "4_transfer": ["peel_modular_fiber_multigraph", "canonical_fiber_pair"],
            "5_bound_residual": ["to_normalized_scale_feature", "to_s4_scaling_ratios", "rat_lt"],
        },
        step_justifications={
            "1_absorb": "Single pure-integer prime sieve up to isqrt(T_10M + hw_10M) feeds all three post-million windows.",
            "2_resolve": "Resolved 2D pronic-reflection bilinear strips across 2M, 5M, and 10M without float or gcd.",
            "3_eliminate": "Enforced non-singleton preStrip width >= 2 and Tails 1-8 cascade with 0 post-open violations.",
            "4_transfer": "Peeling ModularFiberMultigraph G_{p_f,q_f}(R_N) preserves all parallel edges across 2M..10M.",
            "5_bound_residual": "Emitted exact rational pairs for all 5 scaling ratios and verified sublinear ops/pi_1mod24 decay.",
        },
    )

    out_path = str(LAB_DIR.joinpath("r48a_s4_receipt.json"))
    write_canonical_receipt(
        out_path=out_path,
        probe_id="R48A-S4",
        checks_passed=checks_passed,
        checks_total=checks_total,
        native_operator_receipts=native_operator_receipts,
        native_layer_audit=native_layer_audit,
        prospective_payload=prospective_payload,
        results_payload=results_payload,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_s4_probe())
