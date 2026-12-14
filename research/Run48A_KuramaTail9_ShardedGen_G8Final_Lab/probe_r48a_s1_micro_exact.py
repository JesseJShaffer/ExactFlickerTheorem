"""
Run 48A Shard S1: Micro-Exact Kurama Tail 9 + Full Cascade Tails 1-8 + Modular Fiber Controls.

Centered-pronic scales: N in {1000, 5000, 10000, 25000}.
Controls: KUR-GUARD-01 (385 = 5*7*11 in I_19), PF-02 (T=30, r=1, p=3),
44-M1d N=24 W=6 tree (8/8), parallel edges ({1, 22}, {5, 47}, beta_1 = 1),
CR-GUARD-01, CR-GUARD-02 ({1, 31} mod 5).
"""

from pathlib import Path
from typing import Any, Dict, List

from kurama_tail9_canonical_engine import (
    build_native_layer_audit,
    evaluate_centered_pronic_scale,
    isqrt_int,
    sieve_primes_up_to,
    to_normalized_scale_feature,
    verify_kurama_tails_1_to_8_hardened_v2,
    verify_modular_fiber_controls,
    write_canonical_receipt,
)


def run_s1_probe() -> Dict[str, Any]:
    target_scales = (1000, 5000, 10000, 25000)
    max_n = target_scales[-1]
    max_hi = max_n * (max_n + 1) + 2 * isqrt_int(max_n)
    max_u_sqrt = isqrt_int(max_hi)
    primes = sieve_primes_up_to(max_u_sqrt)

    checks_passed = 0
    checks_total = 0

    def record_check(cond: bool) -> bool:
        nonlocal checks_passed, checks_total
        checks_total += 1
        if cond:
            checks_passed += 1
        return cond

    kur_check = verify_kurama_tails_1_to_8_hardened_v2(primes)
    t1_ok = record_check(kur_check.tail1_pf02_ok)
    t2_ok = record_check(kur_check.tail2_pf05_ok)
    t3_ok = record_check(kur_check.tail3_shell_skip_ok)
    t4_ok = record_check(kur_check.tail4_cofactor_ok)
    t5_ok = record_check(kur_check.tail5_power_qr_ok)
    t6_ok = record_check(kur_check.tail6_gram_and_385_ok)
    t7_ok = record_check(kur_check.tail7_anchor_4w_ok)
    t8_ok = record_check(kur_check.tail8_monotone_cap_ok)
    all_tails_ok = record_check(kur_check.all_tails_ok)

    # Explicit KUR-GUARD-01 (385 = 5*7*11 in I_19) and PF-02 (T=30, r=1, p=3) checks
    kur_385_explicit = (
        (385 == 5 * 7 * 11)
        and (19 * 19 < 385)
        and (385 <= 19 * 19 + 2 * 19)
        and t6_ok
    )
    pf02_30_explicit = (
        ((2 * 30) % 3 == 0)
        and ((30 - 1) % 3 != 0)
        and ((30 + 1) % 3 != 0)
        and t1_ok
    )
    kur_and_pf02_ok = record_check(kur_385_explicit and pf02_30_explicit)

    fib_check = verify_modular_fiber_controls()
    fib_tree_ok = record_check(fib_check.n24_w6_tree_ok)
    fib_par_ok = record_check(fib_check.parallel_edges_preserved_ok)
    fib_cr2_ok = record_check(fib_check.cr_guard_02_ok)
    fib_cr1_ok = record_check(fib_check.cr_guard_01_ok)
    fib_all_ok = record_check(fib_check.all_fiber_controls_ok)

    scale_features: List[Dict[str, Any]] = []
    total_ops_sum = 0
    total_r_sum = 0
    total_cascade_pruned = 0
    n1k_profile_ok = False
    n10k_profile_ok = False
    n10k_floor = 0
    n10k_peel_frac: Dict[str, int] = {"num": 0, "den": 1}
    n10k_beta1 = 0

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

        if n_val == 1000:
            n1k_profile_ok = record_check(
                res.r_count == 13
                and res.pa_count == 9
                and res.q0 == 125
                and res.q_curv == 88
                and res.pi_1mod24 == 12
                and res.subcurv_mass == 0
            )
        if n_val == 10000:
            n10k_floor = res.bilinear_floor
            n10k_peel_frac = {
                "num": res.peelable_frac["num"],
                "den": res.peelable_frac["den"],
            }
            n10k_beta1 = res.cycle_rank_beta1
            n10k_profile_ok = record_check(
                res.r_count == 41
                and res.pa_count == 28
                and res.q0 == 401
                and res.q_curv == 500
                and res.pi_1mod24 == 137
                and res.subcurv_mass == 16
                and n10k_peel_frac["num"] == 41
                and n10k_peel_frac["den"] == 41
                and n10k_beta1 == 0
            )

    if checks_passed != checks_total:
        raise RuntimeError(
            f"S1 probe failed checks: {checks_passed}/{checks_total}"
        )

    prospective_payload = {
        "probe_id": "R48A-S1",
        "window_kind": "centered_pronic",
        "scales": list(target_scales),
        "controls": [
            "KUR-GUARD-01",
            "PF-02",
            "44-M1d-N24-W6",
            "PF-03-parallel-edges",
            "CR-GUARD-01",
            "CR-GUARD-02",
        ],
    }

    results_payload = {
        "scale_features": scale_features,
        "kurama_v2_cascade_checks": {
            "tail1_pf02_ok": t1_ok,
            "tail2_pf05_ok": t2_ok,
            "tail3_shell_skip_ok": t3_ok,
            "tail4_cofactor_ok": t4_ok,
            "tail5_power_qr_ok": t5_ok,
            "tail6_gram_and_385_ok": t6_ok,
            "tail7_anchor_4w_ok": t7_ok,
            "tail8_monotone_cap_ok": t8_ok,
            "all_tails_ok": all_tails_ok,
            "kur_guard_01_385_explicit": kur_385_explicit,
            "pf02_30_explicit": pf02_30_explicit,
        },
        "fiber_controls": {
            "n24_w6_tree_ok": fib_tree_ok,
            "parallel_edges_preserved_ok": fib_par_ok,
            "cr_guard_02_ok": fib_cr2_ok,
            "cr_guard_01_ok": fib_cr1_ok,
            "all_fiber_controls_ok": fib_all_ok,
        },
        "anchor_profile_checks": {
            "n1k_profile_ok": n1k_profile_ok,
            "n10k_profile_ok": n10k_profile_ok,
        },
        "crosscheck_contrib": {
            "s1_micro_kurama_v2_cascade_0_viol": all_tails_ok and n1k_profile_ok and n10k_profile_ok,
            "s1_N10k_nonsingleton_floor": n10k_floor,
            "fiber_multigraph_parallel_edges_preserved_0_viol": fib_all_ok,
            "fiber_N10k_peelable_fraction": n10k_peel_frac,
            "fiber_N10k_cycle_rank_beta1": n10k_beta1,
            "kur_guard_01_385_and_pf02_30_controls_0_viol": kur_and_pf02_ok,
        },
    }

    native_operator_receipts = {
        "s1_scales_evaluated": len(target_scales),
        "s1_total_rough_carrier_count": total_r_sum,
        "s1_total_internal_ops": total_ops_sum,
        "s1_total_cascade_pruned": total_cascade_pruned,
        "s1_primes_sieved": len(primes),
        "s1_checks_passed": checks_passed,
    }

    step_symbols = {
        "1_absorb": [
            "sieve_primes_up_to",
            "evaluate_centered_pronic_scale",
            "verify_kurama_tails_1_to_8_hardened_v2",
        ],
        "2_resolve": [
            "evaluate_centered_pronic_scale",
            "verify_modular_fiber_controls",
        ],
        "3_eliminate": [
            "verify_kurama_tails_1_to_8_hardened_v2",
            "verify_modular_fiber_controls",
        ],
        "4_transfer": [
            "evaluate_centered_pronic_scale",
            "to_normalized_scale_feature",
        ],
        "5_bound_residual": [
            "to_normalized_scale_feature",
            "build_native_layer_audit",
            "write_canonical_receipt",
        ],
    }
    step_justifications = {
        "1_absorb": "Absorbed centered-pronic carrier generation and Kurama Tails 1-8 exact anchors via pure-integer segmented sieve.",
        "2_resolve": "Resolved 2D pronic-reflection strip fibers and preserved parallel edges in ModularFiberMultigraph G_{p,q}(S).",
        "3_eliminate": "Eliminated composite strips via Tails 1-8 cascade with non-singleton preStrip width >= 2 and 0 target-primality peeking.",
        "4_transfer": "Transferred wave-shear tuple bounds across centered-pronic scales N in {1000, 5000, 10000, 25000}.",
        "5_bound_residual": "Certified post-open bilinear floors, peelable fractions, and beta_1 cycle ranks with 0 soundness violations.",
    }
    native_layer_audit = build_native_layer_audit(step_symbols, step_justifications)

    out_path = str(Path(__file__).resolve().parent.joinpath("r48a_s1_receipt.json"))
    prosp_sha, res_sha = write_canonical_receipt(
        out_path=out_path,
        probe_id="R48A-S1",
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
    summary = run_s1_probe()
    print(
        f"R48A-S1 OK out={summary['out_path']} "
        f"checks={summary['checks_passed']}/{summary['checks_total']} "
        f"prospective_sha256={summary['prosp_sha']} "
        f"results_sha256={summary['res_sha']}"
    )


if __name__ == "__main__":
    main()
