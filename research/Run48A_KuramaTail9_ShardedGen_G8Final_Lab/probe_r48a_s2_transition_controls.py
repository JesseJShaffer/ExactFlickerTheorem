"""
Run 48A Shard S2: Transition Controls & Centered-Pronic Scaling (N = 50k..112707).

Centered-pronic scales: N in {50000, 100000, 104300, 112707} (window_kind = "centered_pronic").
Separate transition/regression controls (non-mixed window_kind tags):
  1. challenger_N104300 ("challenger_control"): 3889 * 2797273 == 10878594697,
     qr_mul_840 = [12950707, 817], covering block [3882, 3953, 10].
  2. zone3_N100000 ("zone3_halfshell_control"): [10000085000, 10000114984],
     q0 = 29989, R = 1601, floor >= 126, 0 singletons.
  3. saito_v17_M112707 ("full_legendre_shell"): W = 6 full Legendre shell (M^2, M^2 + 2M],
     strict > q_90 triprime 12702922231 == 2297 * 2311 * 2393 + ModularFiberMultigraph stats.
"""

from pathlib import Path
from typing import Any, Dict, List

from kurama_tail9_canonical_engine import (
    bisect_right_int,
    build_native_layer_audit,
    canonical_fiber_pair,
    compute_post_hoc_pa,
    evaluate_centered_pronic_scale,
    evaluate_window_kurama_tail9,
    isqrt_int,
    peel_modular_fiber_multigraph,
    segmented_rough_carrier,
    sieve_primes_up_to,
    to_normalized_scale_feature,
    write_canonical_receipt,
)


def run_s2_probe() -> Dict[str, Any]:
    target_scales = (50000, 100000, 104300, 112707)
    m_v17 = 112707
    v17_hi = m_v17 * m_v17 + 2 * m_v17
    max_n = target_scales[-1]
    pronic_max_hi = max_n * (max_n + 1) + 2 * isqrt_int(max_n)
    max_hi = v17_hi if v17_hi > pronic_max_hi else pronic_max_hi
    max_u_sqrt = isqrt_int(max_hi)
    primes = sieve_primes_up_to(max_u_sqrt)
    prime_set = frozenset(primes)

    checks_passed = 0
    checks_total = 0

    def record_check(cond: bool) -> bool:
        nonlocal checks_passed, checks_total
        checks_total += 1
        if cond:
            checks_passed += 1
        return cond

    scale_features: List[Dict[str, Any]] = []
    total_ops_sum = 0
    total_r_sum = 0
    total_cascade_pruned = 0
    n100k_peel_frac: Dict[str, int] = {"num": 0, "den": 1}
    n100k_profile_ok = False

    for n_val in target_scales:
        res = evaluate_centered_pronic_scale(n_val, primes, run_trace_audit=True)
        feat = to_normalized_scale_feature(res)
        scale_features.append(feat)

        total_ops_sum += res.total_internal_ops
        total_r_sum += res.r_count
        total_cascade_pruned += res.cascade_pruned_mass

        record_check(res.window_kind == "centered_pronic")
        record_check(res.singleton_cells == 0)
        record_check(res.prestrip_min_width >= 2)
        record_check(res.post_open_soundness_violations == 0)
        record_check(res.conditional_receiver_valid)
        record_check(res.bilinear_cap + res.bilinear_floor == res.r_count)

        if n_val == 100000:
            n100k_peel_frac = {
                "num": res.peelable_frac["num"],
                "den": res.peelable_frac["den"],
            }
            n100k_profile_ok = record_check(
                res.r_count == 90
                and res.pa_count == 49
                and res.q0 == 1265
                and res.q_curv == 2810
                and res.pi_1mod24 == 1161
                and res.subcurv_mass == 204
                and n100k_peel_frac["num"] == 86
                and n100k_peel_frac["den"] == 90
                and res.cycle_rank_beta1 == 1
            )

    # Control 1: challenger_N104300
    chal_n = 104300
    chal_t = chal_n * (chal_n + 1)
    chal_hw = 2 * isqrt_int(chal_n)
    chal_lo = chal_t - chal_hw
    chal_hi = chal_t + chal_hw
    chal_q0 = 4 * isqrt_int(chal_n) + 1
    chal_left = 3889
    chal_right = 2797273
    chal_target = 10878594697
    chal_prod_ok = record_check(
        (chal_left * chal_right == chal_target)
        and (chal_lo <= chal_target <= chal_hi)
        and (chal_left in prime_set)
    )
    chal_q840 = chal_target // 840
    chal_r840 = chal_target % 840
    chal_qr_ok = record_check(
        (chal_q840 == 12950707)
        and (chal_r840 == 817)
        and (840 * chal_q840 + chal_r840 == chal_target)
    )
    blk_lo = 3882
    blk_hi = 3953
    blk_cnt_expected = 10
    blk_primes = [p for p in primes if blk_lo <= p <= blk_hi]
    chal_blk_ok = record_check(
        (blk_lo <= chal_left <= blk_hi)
        and (len(blk_primes) == blk_cnt_expected)
    )
    res_chal = evaluate_window_kurama_tail9(
        n_val=chal_n,
        lo=chal_lo,
        hi=chal_hi,
        q0=chal_q0,
        window_kind="challenger_control",
        primes=primes,
        run_trace_audit=True,
    )
    feat_chal = to_normalized_scale_feature(res_chal)
    chal_eval_ok = record_check(
        (res_chal.window_kind == "challenger_control")
        and (res_chal.singleton_cells == 0)
        and (res_chal.prestrip_min_width >= 2)
        and (res_chal.post_open_soundness_violations == 0)
        and res_chal.conditional_receiver_valid
    )
    total_ops_sum += res_chal.total_internal_ops
    total_r_sum += res_chal.r_count
    total_cascade_pruned += res_chal.cascade_pruned_mass

    # Control 2: zone3_N100000
    z3_lo = 10000085000
    z3_hi = 10000114984
    z3_q0 = 29989
    res_z3 = evaluate_window_kurama_tail9(
        n_val=100000,
        lo=z3_lo,
        hi=z3_hi,
        q0=z3_q0,
        window_kind="zone3_halfshell_control",
        primes=primes,
        run_trace_audit=True,
    )
    feat_z3 = to_normalized_scale_feature(res_z3)
    z3_ok = record_check(
        (res_z3.window_kind == "zone3_halfshell_control")
        and (res_z3.r_count == 1601)
        and (res_z3.bilinear_floor >= 126)
        and (res_z3.singleton_cells == 0)
        and (res_z3.prestrip_min_width >= 2)
        and (res_z3.post_open_soundness_violations == 0)
        and res_z3.conditional_receiver_valid
    )
    total_ops_sum += res_z3.total_internal_ops
    total_r_sum += res_z3.r_count
    total_cascade_pruned += res_z3.cascade_pruned_mass

    # Control 3: saito_v17_M112707 (W = 6 full Legendre shell (M^2, M^2 + 2M])
    v17_lo = m_v17 * m_v17 + 1
    v17_triprime = 12702922231
    v17_factors = [2297, 2311, 2393]
    q_90 = primes[89]
    q_90_zero_idx = primes[90]
    v17_triprime_ok = record_check(
        (v17_factors[0] * v17_factors[1] * v17_factors[2] == v17_triprime)
        and (v17_lo <= v17_triprime <= v17_hi)
        and (v17_factors[0] in prime_set)
        and (v17_factors[1] in prime_set)
        and (v17_factors[2] in prime_set)
        and (v17_factors[0] > q_90)
        and (v17_factors[0] > q_90_zero_idx)
    )
    r_v17 = segmented_rough_carrier(v17_lo, v17_hi, [2, 3])
    v17_in_carrier_ok = record_check(v17_triprime in frozenset(r_v17))
    tail_end_v17 = bisect_right_int(primes, m_v17)
    tail_primes_v17 = primes[2:tail_end_v17]
    pa_v17 = compute_post_hoc_pa(v17_lo, v17_hi, r_v17, tail_primes_v17)
    pf_v17, qf_v17 = canonical_fiber_pair(len(r_v17), primes)
    fiber_v17 = peel_modular_fiber_multigraph(pf_v17, qf_v17, r_v17)
    v17_fiber_ok = record_check(
        (fiber_v17.edges_count == len(r_v17))
        and (fiber_v17.peeled_count + fiber_v17.residual_2core == fiber_v17.edges_count)
        and (fiber_v17.edges_count + fiber_v17.kappa == fiber_v17.vertices_count + fiber_v17.beta1)
        and (pa_v17 > 0)
    )
    total_ops_sum += fiber_v17.ops_graph_peeling
    total_r_sum += len(r_v17)

    if checks_passed != checks_total:
        raise RuntimeError(
            f"S2 probe failed checks: {checks_passed}/{checks_total}"
        )

    prospective_payload = {
        "probe_id": "R48A-S2",
        "window_kind": "centered_pronic",
        "scales": list(target_scales),
        "transition_controls": [
            "challenger_N104300",
            "zone3_N100000",
            "saito_v17_M112707",
        ],
    }

    s2_chal_and_z3_ok = (
        chal_prod_ok
        and chal_qr_ok
        and chal_blk_ok
        and chal_eval_ok
        and z3_ok
        and n100k_profile_ok
    )
    s2_v17_ok = v17_triprime_ok and v17_in_carrier_ok and v17_fiber_ok

    results_payload = {
        "scale_features": scale_features,
        "transition_controls": {
            "challenger_N104300": {
                "window_kind": "challenger_control",
                "target_value": chal_target,
                "factor_left": chal_left,
                "factor_right": chal_right,
                "product_verified": chal_prod_ok,
                "qr_mul_840": [chal_q840, chal_r840],
                "qr_mul_840_verified": chal_qr_ok,
                "covering_block": [blk_lo, blk_hi, blk_cnt_expected],
                "covering_block_verified": chal_blk_ok,
                "window_eval": feat_chal,
            },
            "zone3_N100000": {
                "window_kind": "zone3_halfshell_control",
                "lo": z3_lo,
                "hi": z3_hi,
                "q0": z3_q0,
                "R_expected": 1601,
                "floor_min_expected": 126,
                "floor_ge_126_ok": res_z3.bilinear_floor >= 126,
                "zero_singletons_ok": res_z3.singleton_cells == 0,
                "window_eval": feat_z3,
            },
            "saito_v17_M112707": {
                "window_kind": "full_legendre_shell",
                "M": m_v17,
                "W": 6,
                "lo": v17_lo,
                "hi": v17_hi,
                "triprime_witness": v17_triprime,
                "triprime_factors": v17_factors,
                "q_90": q_90,
                "strict_gt_q90_verified": v17_triprime_ok and v17_in_carrier_ok,
                "R": len(r_v17),
                "PA": pa_v17,
                "fiber_pair": [pf_v17, qf_v17],
                "peelable_frac": fiber_v17.peelable_frac,
                "residual_2core": fiber_v17.residual_2core,
                "cycle_rank_beta1": fiber_v17.beta1,
                "ops_graph_peeling": fiber_v17.ops_graph_peeling,
            },
        },
        "crosscheck_contrib": {
            "s2_challenger_N104300_and_zone3_N100k_126_0_viol": s2_chal_and_z3_ok,
            "s2_v17_M112707_strict_triprime_verified": s2_v17_ok,
            "fiber_N100k_peelable_fraction": n100k_peel_frac,
        },
    }

    native_operator_receipts = {
        "s2_centered_pronic_scales": len(target_scales),
        "s2_transition_controls": 3,
        "s2_total_rough_carrier_count": total_r_sum,
        "s2_total_internal_ops": total_ops_sum,
        "s2_total_cascade_pruned": total_cascade_pruned,
        "s2_primes_sieved": len(primes),
        "s2_checks_passed": checks_passed,
    }

    step_symbols = {
        "1_absorb": [
            "sieve_primes_up_to",
            "evaluate_centered_pronic_scale",
            "segmented_rough_carrier",
        ],
        "2_resolve": [
            "evaluate_window_kurama_tail9",
            "canonical_fiber_pair",
            "peel_modular_fiber_multigraph",
        ],
        "3_eliminate": [
            "evaluate_centered_pronic_scale",
            "evaluate_window_kurama_tail9",
        ],
        "4_transfer": [
            "to_normalized_scale_feature",
            "bisect_right_int",
        ],
        "5_bound_residual": [
            "compute_post_hoc_pa",
            "build_native_layer_audit",
            "write_canonical_receipt",
        ],
    }
    step_justifications = {
        "1_absorb": "Absorbed centered-pronic scales N in {50000, 100000, 104300, 112707} and separate transition control windows via pure-integer sieve.",
        "2_resolve": "Resolved 2D pronic-reflection strips and ModularFiberMultigraph G_{p,q}(S) peeling across pronic and full-shell controls.",
        "3_eliminate": "Eliminated composite strips via Tails 1-8 cascade with non-singleton preStrip width >= 2 while isolating non-centered controls.",
        "4_transfer": "Transferred normalized centered-pronic feature vectors cleanly separated from challenger, zone3, and full Legendre shell controls.",
        "5_bound_residual": "Certified zone3 floor >= 126, challenger 840-quotient/covering block, and v17 M=112707 strict > q_90 triprime witness.",
    }
    native_layer_audit = build_native_layer_audit(step_symbols, step_justifications)

    out_path = str(Path(__file__).resolve().parent.joinpath("r48a_s2_receipt.json"))
    prosp_sha, res_sha = write_canonical_receipt(
        out_path=out_path,
        probe_id="R48A-S2",
        checks_passed=checks_passed,
        checks_total=checks_total,
        native_operator_receipts=native_operator_receipts,
        native_layer_audit=native_layer_audit,
        prospective_payload=prospective_payload,
        results_payload=results_payload,
    )
    return {
        "out_path": out_path,
        "prosp_sha": prosp_sha,
        "res_sha": res_sha,
        "checks_passed": checks_passed,
        "checks_total": checks_total,
    }


def main() -> None:
    summary = run_s2_probe()
    print(
        f"R48A-S2 OK out={summary['out_path']} "
        f"checks={summary['checks_passed']}/{summary['checks_total']} "
        f"prospective_sha256={summary['prosp_sha']} "
        f"results_sha256={summary['res_sha']}"
    )


if __name__ == "__main__":
    main()
