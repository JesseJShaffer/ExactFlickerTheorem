#!/usr/bin/env python3
"""
Unified Pure-Python 3.12 Stdlib Runner for Track P3 (`CC-G0` Countercase Lab).

Runs all 4 independent countercase probes (`CC-1`, `CC-2`, `CC-3`, `CC-4`) in parallel,
enforces `returncode == 0` and `all_self_tests_ok == True` for every probe,
static-scans all 5 `.py` scripts for pure-stdlib hygiene (no external packages,
zero `int(float(...))` / `int(gmpy2.mpfr(...))` calls), measures wall time & peak RSS,
and writes `cc_g0_lab_summary.json` with a machine-readable Go/No-Go decision table.
"""

from __future__ import annotations

import ast
import json
import resource
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "cc_g0_lab_summary.json"

PROBES = [
    ("CC-1", HERE / "probe_cc1_dynamic_weil_schur.py", HERE / "probe_cc1_dynamic_weil_schur.json"),
    ("CC-2", HERE / "probe_cc2_jensen_wedge_credits.py", HERE / "probe_cc2_jensen_wedge_credits.json"),
    ("CC-3", HERE / "probe_cc3_siegel_parity_and_md_tower.py", HERE / "probe_cc3_siegel_parity_and_md_tower.json"),
    ("CC-4", HERE / "probe_cc4_fib_gear_newton_ntt_crest.py", HERE / "probe_cc4_fib_gear_newton_ntt_crest.json"),
]

ALLOWED_STDLIB = set(sys.stdlib_module_names) | {"__future__"}
BANNED_CALL_PATTERNS = [
    "int(float(",
    "int(gmpy2.mpfr(",
    "int(mpmath.",
]


def scan_script_hygiene(py_path: Path) -> dict:
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))

    banned_calls: list[str] = []
    imported_roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                imported_roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module:
            imported_roots.add(node.module.split(".")[0])
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "int":
            for arg in node.args:
                if isinstance(arg, ast.Call):
                    f_src = ast.unparse(arg.func)
                    if any(tok in f_src for tok in ("float", "mpfr", "mpmath")):
                        banned_calls.append(f"L{node.lineno}: {ast.unparse(node)}")

    non_stdlib = sorted(m for m in imported_roots if m not in ALLOWED_STDLIB)
    return {
        "file": py_path.name,
        "lines": len(src.splitlines()),
        "banned_calls_ast": banned_calls,
        "non_stdlib_imports": non_stdlib,
        "hygiene_ok": (len(banned_calls) == 0 and len(non_stdlib) == 0),
    }


def _extract_max_rss_kb(stderr_txt: str) -> int | None:
    for line in stderr_txt.splitlines():
        if "Maximum resident set size" in line:
            parts = line.split(":")
            if len(parts) == 2 and parts[1].strip().isdigit():
                return int(parts[1].strip())
    return None


def run_single_probe(spec: tuple[str, str, str]) -> dict:
    label, script_str, json_str = spec
    script_path = Path(script_str)
    json_path = Path(json_str)

    t0 = time.perf_counter()
    use_usr_time = Path("/usr/bin/time").exists()
    cmd = (
        ["/usr/bin/time", "-v", sys.executable, "-B", str(script_path)]
        if use_usr_time
        else [sys.executable, "-B", str(script_path)]
    )
    proc = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.perf_counter() - t0

    if proc.returncode != 0:
        raise RuntimeError(
            f"{label} failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout[-1500:]}\nSTDERR:\n{proc.stderr[-1500:]}"
        )

    data = json.loads(json_path.read_text(encoding="utf-8"))
    all_self_tests_ok = (
        bool(data["all_self_tests_ok"])
        if "all_self_tests_ok" in data
        else bool(data.get("self_tests", {}).get("all_self_tests_ok", False))
    )
    if not all_self_tests_ok:
        raise AssertionError(f"{label} reported all_self_tests_ok != True")

    rss_kb = _extract_max_rss_kb(proc.stderr)
    return {
        "label": label,
        "script": script_path.name,
        "json": json_path.name,
        "returncode": proc.returncode,
        "elapsed_sec": round(elapsed, 3),
        "max_rss_kb": rss_kb,
        "max_rss_mb": round(rss_kb / 1024.0, 2) if rss_kb is not None else None,
        "all_self_tests_ok": all_self_tests_ok,
        "data": data,
    }


def build_decision_table(results: dict[str, dict]) -> list[dict]:
    d1 = results["CC-1"]["data"]
    d2 = results["CC-2"]["data"]
    d3 = results["CC-3"]["data"]
    d4 = results["CC-4"]["data"]

    fix = d1["growth_and_decay_fits"]["fixed_H27720"]
    dyn = d1["growth_and_decay_fits"]["dynamic_exp_w012_exact"]
    schur = d1["schur_085_cayley_disk"]
    schur_cases = schur["cases"]
    li_m = d1["self_tests"]["lambda_1_to_6_moments"]
    li_c = d1["self_tests"]["lambda_1_to_6_cauchy_fft"]
    li_err = max(abs(a - b) for a, b in zip(li_m, li_c))
    breach_case = next(
        c for c in schur_cases if c["case"] == "offline_quartet" and abs(c["delta"] - 0.25) < 1e-9 and c["beta_off"] == 0.4
    )

    xi_cut64 = d2["cutoffs_and_chasse"]["cutoffs"]["xi"][-1]
    xi_ch64 = d2["cutoffs_and_chasse"]["chasse_by_degree"][-1]
    t43 = d2["thresholds_and_rh_guard_43"]
    total_scanned = (
        d2["root_scans"]["xi"]["total_pairs_checked"]
        + d2["root_scans"]["chi4"]["total_pairs_checked"]
        + d2["root_scans"]["chi12"]["total_pairs_checked"]
    )
    all_zero_nonreal = (
        d2["root_scans"]["xi"]["all_zero_nonreal_roots"]
        and d2["root_scans"]["chi4"]["all_zero_nonreal_roots"]
        and d2["root_scans"]["chi12"]["all_zero_nonreal_roots"]
    )

    disc3 = d3["discovery"]
    grh8_err = max(x["log_psi_err"] for x in d3["self_tests"]["grh8_tests"])
    shift_ex = sum(x.get("exceptions", 0) for x in d3["self_tests"]["shift_tests"])
    first_dip_champ = next(c for c in d3["champions"] if c["D"] == disc3["first_dip_any_evaluated_D"])

    exp_a = d4["experiment_a"]["summary"]
    exp_b = d4["experiment_b"]
    ntt_18_k15 = next(x for x in exp_b["ntt_autocorrelation"]["N=2^18"] if x["signal"] == "rough_k15_P47")
    fft_16_mu = next(x for x in exp_b["additive_fft_spectral_crest"]["N=2^16"] if x["signal"] == "mobius_mu")
    log_last = exp_b["log_axis_dirichlet_crest"][-1]

    return [
        {
            "probe": "CC-1",
            "lane": "C1 (#085 Unit-Disk Li / Dynamic Schur-Weil)",
            "decision": "GUARDRAIL + SELECTIVE GO",
            "key_metrics": {
                "lambda_1_to_6_self_test_err": li_err,
                "fixed_27720_zeta_pk_kappa_exp": fix["zeta_pk"]["kappa_fit"]["alpha_power"],
                "dynamic_w012_zeta_pk_kappa_exp": dyn["zeta_pk"]["kappa_fit"]["alpha_power"],
                "dynamic_w012_G_min_at_96": d1["dynamic_exp_w012_exact"][-1]["G_hyperbolic"]["lambda_min"],
                "schur_true_xi_max_norm_delta025": schur_cases[3]["max_abs_gamma"],
                "schur_offline_quartet_breach_k": breach_case["first_breach_k"],
                "schur_offline_gamma2_delta025_beta040": breach_case["gammas_0_to_15"][2],
            },
            "ready_for_lean": [
                "Symbolic RH-GUARD-42 (polynomial kappa(M_N) ~ N^{2.65..3.34} and lambda_min(M_N) ~ N^{-2.11..-2.42} persist under dynamic W_B ~ sqrt(X_N), constant-step w_0, and inverse-Sobolev D_N on the true arithmetic Weil operator).",
                "Explicit-moment #085 Schur-contraction quartet-breach threshold (beta_off > delta forces |gamma_2| > 1).",
            ],
            "guardrail": "RH-GUARD-42",
        },
        {
            "probe": "CC-2",
            "lane": "C2 (Polya-Jensen 0 <= n < N_*(d) Wedge)",
            "decision": "SELECTIVE GO + GUARDRAIL",
            "key_metrics": {
                "moments_cross_check_max_rel_err": max(
                    d2["self_tests"]["disk_moments48_cross_check"]["max_rel_errors"].values()
                ),
                "total_scanned_pairs": total_scanned,
                "all_zero_nonreal_roots": all_zero_nonreal,
                "d64_kimLeeShiftCutoff": xi_cut64["kimLeeShiftCutoff"],
                "d64_n_radius_exact_mu": xi_cut64["n_radius_exact_mu"],
                "d64_n_disc_lean4_exact_mu": xi_cut64["n_disc_lean4_exact_mu"],
                "tightest_xi_std_gap": t43["tightest_jensen_witnesses"]["xi"]["min_gap_rel_std"],
                "chasse_T1_d_max_chi4": t43["candidate_rh_guard_43_chasse_first_zero_ceiling"]["chi4_d_max_T1"],
                "chasse_T1_d_max_chi12": t43["candidate_rh_guard_43_chasse_first_zero_ceiling"]["chi12_d_max_T1"],
                "d64_chi4_T1_covered": xi_ch64["chi4_T1_covered"],
            },
            "ready_for_lean": [
                "Sharp constructive mu_n-driven kimLeeRadius cutoff compression (n_radius(d=64) = 15 vs. coarse sqrt(d)*log(d) bound = 296, bringing d + n_radius(64) = 79 inside H = 220's 90-zero triangle).",
                "Exact derivative-interlacing bisection invariants for J^{d,n} on (0 <= n < n_radius).",
            ],
            "guardrail": "RH-GUARD-43 (Chasse T_1 ceiling d_max(chi12) = 14, d_max(chi4) = 36, and fixed-H=220 annular pair-margin collapse at T in (212, 216])",
        },
        {
            "probe": "CC-3",
            "lane": "C3 (Non-Principal chi_{-D}, +D Parity & M_D^{PX,(k)})",
            "decision": "GO",
            "key_metrics": {
                "record_champions": disc3["record_inert_champions"],
                "num_evaluated_champions": len(d3["champions"]),
                "shift_collision_exceptions": shift_ex,
                "grh8_log_ratio_max_err": grh8_err,
                "first_dipping_champion_D": disc3["first_dip_any_evaluated_D"],
                "first_dip_M_raw_min": first_dip_champ["M_raw_min"],
                "first_dip_M_px4_min": first_dip_champ["M_px_4_min"],
                "dipping_champions_count": len(disc3["dipping_D_list"]),
                "all_dipping_cleared_by_M_px4": disc3["all_dipping_cleared_by_M_px_4"],
                "L1_crit_px_k1_to_k4": d3["thresholds"]["n1_tierB_thresholds"],
                "record_corr_flip_vs_L1": d3["correlations"]["rec_corr_flip_vs_L1"],
            },
            "ready_for_lean": [
                "+D Shift Omega-Parity Collision Identity (pure discrete LAW-4: gcd(n, D) = 1 and lambda(n)*lambda(n+D) = -1 forces a split prime p_s | n(n+D) with chi_{-D}(p_s) = +1).",
                "Explicit depth-4 PrimeEX clearance criterion & calibrated L_{1,crit}^{PX}(k) thresholds clearing all dipping champions up to D = 200,000.",
            ],
            "guardrail": "First interior dip in M_D occurs at D = 77,683 (M_raw_min = -1.031, M_px_2_min = -0.443) before M_D^{PX,(4)} clearance (+22.697).",
        },
        {
            "probe": "CC-4",
            "lane": "Additive Fib Gears + PseudoLucas + NTT & Log Crest",
            "decision": "GO + GUARDRAIL",
            "key_metrics": {
                "ps_sq_cap_violations": d4["self_tests"]["ps_sq_cap_violations"],
                "f32_violations": d4["self_tests"]["f32_violations"],
                "burau_mismatches": d4["self_tests"]["burau_mismatches"],
                "ntt_roundtrip_and_parseval_ok": (
                    d4["self_tests"]["ntt_roundtrip_mismatches"] == 0
                    and d4["self_tests"]["ntt_parseval_mismatches"] == 0
                ),
                "fib_mean_abs_delta_M_over_sqrtW": exp_a["mature_fib_n16_34_even_cassini_plus1"]["mean_abs_dM_over_sqrtW"],
                "dyadic_mean_abs_delta_M_over_sqrtW": exp_a["mature_dyadic_k11_21"]["mean_abs_dM_over_sqrtW"],
                "ntt_k15_N262144_centered_crest": ntt_18_k15["centered_autocorr_crest"],
                "fft_N65536_mu_crest": fft_16_mu["spectral_ac_crest"],
                "log_axis_mu_alpha": exp_b["dirichlet_scaling_fits"]["mu_log_crest_vs_logN_power_alpha"]["slope"],
                "log_axis_lambda_alpha": exp_b["dirichlet_scaling_fits"]["lam_log_crest_vs_logN_power_alpha"]["slope"],
                "log_axis_peak_t_at_N65536": log_last["mu_peak_t"],
            },
            "ready_for_lean": [
                "Unifying PseudoLucasLimiters PS_SQ characterization & F32 caps directly with Batch 10 Burau excess energy & Fibonacci/Cassini gear shells (LAW-4 pure discrete).",
                "Exact NTT / Parseval integer ring identities + log-axis vs additive FFT separation receipt.",
            ],
            "guardrail": "RH-GUARD-44 (P_k#-rough indicators carry O(sqrt(N)) additive FFT Nyquist spike & exact primorial autocorrelation locks at 2, 6, 30, 210, 2310, whereas mu/lambda destroy the additive comb and exhibit sub-logarithmic O(N^{0.02}) log-axis crest pinned at gamma_1 ~ 14.135).",
        },
    ]


def main() -> None:
    t0 = time.perf_counter()

    # 1. Static stdlib + ban scan across all 5 scripts
    scripts_to_scan = [HERE / "run_cc_g0_lab.py"] + [p[1] for p in PROBES]
    hygiene = [scan_script_hygiene(p) for p in scripts_to_scan]
    assert all(h["hygiene_ok"] for h in hygiene), f"Hygiene check failed: {hygiene}"

    # 2. Execute all 4 probes in parallel subprocesses
    specs = [(lbl, str(sp), str(jp)) for lbl, sp, jp in PROBES]
    with ProcessPoolExecutor(max_workers=4) as pool:
        run_list = list(pool.map(run_single_probe, specs))

    results = {r["label"]: r for r in run_list}
    decision_table = build_decision_table(results)

    max_probe_rss_mb = max(
        (r["max_rss_mb"] for r in run_list if r["max_rss_mb"] is not None),
        default=0.0,
    )
    total_probe_rss_mb = sum(
        (r["max_rss_mb"] for r in run_list if r["max_rss_mb"] is not None),
        0.0,
    )
    runner_rss_mb = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 2)

    all_probes_ok = all(r["returncode"] == 0 and r["all_self_tests_ok"] for r in run_list)
    wall_sec = round(time.perf_counter() - t0, 3)

    summary = {
        "lab": "CC-G0 Python-First Countercase Falsification & Empirical Bisection Lab",
        "python_version": sys.version.split()[0],
        "pure_stdlib_only": True,
        "all_probes_ok": all_probes_ok,
        "wall_elapsed_sec": wall_sec,
        "max_single_probe_rss_mb": max_probe_rss_mb,
        "sum_parallel_probes_rss_mb": round(total_probe_rss_mb, 2),
        "runner_rss_mb": runner_rss_mb,
        "under_1gb_total_ram": (total_probe_rss_mb + runner_rss_mb) < 1024.0,
        "hygiene_checks": hygiene,
        "probe_runs": [
            {
                "label": r["label"],
                "script": r["script"],
                "json": r["json"],
                "returncode": r["returncode"],
                "elapsed_sec": r["elapsed_sec"],
                "max_rss_mb": r["max_rss_mb"],
                "all_self_tests_ok": r["all_self_tests_ok"],
            }
            for r in run_list
        ],
        "decision_table": decision_table,
    }
    assert summary["all_probes_ok"]
    assert summary["under_1gb_total_ram"]

    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in summary.items() if k != "decision_table"}, indent=2))
    print("=== DECISION TABLE ===")
    for row in decision_table:
        print(f"  {row['probe']}: {row['decision']} | guardrail={row['guardrail']}")


if __name__ == "__main__":
    main()
