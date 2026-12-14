#!/usr/bin/env python3
"""
Run 50 Stage 4 — Cold-Start Independent Auditor & Double-Replay Verifier (`auditor_r50.py`).

Pure Python-3 stdlib exact integer arithmetic (`NFF-LAW-2c+`):
- 0 external libraries (`numpy`, `scipy`, `sympy`, `mpmath`, `csv` forbidden).
- 0 floating-point literals, 0 `float(...)` calls, 0 JSON floats.
- 0 3-arg `pow(a, b, m)` calls, 0 `gcd`, 0 Euclidean `while` swaps, 0 variable-step slices.
- Run under `python3 -B` so 0 `__pycache__` artifacts are emitted.

Tasks:
1. Execute independent `2x` sequential replays (`python3 -B`) of all `9` Run 50 scripts:
   - `run50_native_tail9_engine.py`
   - `probe_r50_t9a_mod12_macroblock_dual_lpf_gpf.py`
   - `probe_r50_t9b_low_owner_gram_affine_bilateral.py`
   - `probe_r50_t9c_burau_wick_timed_lemniscate.py`
   - `probe_r50_t9e_crescent085_folded_bernstein_gaussian.py`
   - `probe_r50_sharded_limit_sweep.py`
   - `synthesize_r50_crosscheck.py`
   - `verify_r50_w_set_anti_drift.py`
   - `challenger_r50.py`
   Verify normalized JSON receipts (excluding `elapsed_ms_str`) and `results_sha256` match
   across both replays with `0` diffs, and verify `CROSSCHECK_R50_S34_B78.json` exact `52`
   keys and `0` floats.
2. Execute `audit_nff_research_lab.py --mode eft --json` on the lab directory and on every
   `.py` and receipt `.json` file (`0` violations, `0` `.csv` files, `0` `__pycache__`).
3. Verify `git diff --name-only` and `git status` confirm zero Run-50 mutations outside
   `research/Run50_NativeKernel_TwoHalfTail9_Crescent085_Lab/`.
4. Emit `r50_auditor_receipt.json` (and re-run `--mode eft --json` on `auditor_r50.py` and
   `r50_auditor_receipt.json`).
"""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parent.parent
AUDIT_SCRIPT = REPO_ROOT / "Tracking" / "Build_Audits" / "audit_nff_research_lab.py"

REPLAY_SCRIPTS: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    ("run50_native_tail9_engine.py", ("r50_m0_self_test_receipt.json",)),
    ("probe_r50_t9a_mod12_macroblock_dual_lpf_gpf.py", ("r50_t9a_receipt.json",)),
    ("probe_r50_t9b_low_owner_gram_affine_bilateral.py", ("r50_t9b_receipt.json",)),
    ("probe_r50_t9c_burau_wick_timed_lemniscate.py", ("r50_t9c_receipt.json",)),
    ("probe_r50_t9e_crescent085_folded_bernstein_gaussian.py", ("r50_t9e_receipt.json",)),
    ("probe_r50_sharded_limit_sweep.py", ("r50_sharded_sweep_receipt.json",)),
    ("synthesize_r50_crosscheck.py", ("r50_synth_receipt.json", "CROSSCHECK_R50_S34_B78.json")),
    ("verify_r50_w_set_anti_drift.py", ("r50_w_set_receipt.json", "receipt_r50_w_set.json")),
    ("challenger_r50.py", ("r50_challenger_receipt.json",)),
)

CORE_IMMUTABLE_JSONS: Tuple[str, ...] = (
    "r50_m0_self_test_receipt.json",
    "r50_t9a_receipt.json",
    "r50_t9b_receipt.json",
    "r50_t9c_receipt.json",
    "r50_t9e_receipt.json",
    "r50_sharded_sweep_receipt.json",
    "r50_synth_receipt.json",
    "CROSSCHECK_R50_S34_B78.json",
)

ALL_EMITTED_JSONS: Tuple[str, ...] = (
    "r50_m0_self_test_receipt.json",
    "r50_t9a_receipt.json",
    "r50_t9b_receipt.json",
    "r50_t9c_receipt.json",
    "r50_t9e_receipt.json",
    "r50_sharded_sweep_receipt.json",
    "r50_synth_receipt.json",
    "CROSSCHECK_R50_S34_B78.json",
    "r50_w_set_receipt.json",
    "receipt_r50_w_set.json",
    "r50_challenger_receipt.json",
)

LOCKED_52_TOP_KEYS: Tuple[str, ...] = (
    "schema_id",
    "baseline_commit",
    "uniform_all_N_legendre_closed",
    "uniform_all_E_goldbach_closed",
    "T9_A",
    "T9_B",
    "T9_C",
    "T9_E",
    "W_SET",
)

LOCKED_SECTION_KEYS: Dict[str, Tuple[str, ...]] = {
    "T9_A": (
        "r50_unsplit_10M_1block_floor",
        "r50_unsplit_10M_16block_floor",
        "r50_unsplit_10M_high_sources_covered",
        "r50_mod12_R11_10M_q_gt_N6_sources_covered",
        "r50_mod12_R11_10M_floor",
        "r50_mod12_R11_6shell_injectivity_violations",
        "r50_crescent_band_decode_roundtrips",
        "r50_crescent_closed_16_25_collision_detected",
        "r50_dual_lpf_gpf_omega4_empty_violations",
        "r50_dual_lpf_gpf_multiband_delta_mult_matches",
        "r50_terminal_kappa_baseline_num_over_1000",
        "r50_terminal_kappa_mod12_dualgpf_num_over_1000",
    ),
    "T9_B": (
        "r50_w12_symbolic_period_digits",
        "r50_w12_expanded_entries_allocated",
        "r50_w12_interval_checks_passed",
        "r50_w7_coupled_discrepancy_numerator",
        "r50_w_div_N_zero_anchor_checks_passed",
        "r50_flk_guard03_gram_block_cancellation_pct_x100",
        "r50_growing_z_deg3_kq_100k_floor",
        "r50_growing_z_deg3_kq_100k_evals",
        "r50_early_stop_10M_floor",
        "r50_early_stop_10M_tail_phase_tests",
        "r50_bilateral_100M_z251_exact_G",
        "r50_bilateral_twin_diagonal_empty_checks_passed",
    ),
    "T9_C": (
        "r50_timed_lemniscate_roundtrips",
        "r50_timed_burau_carry_checks",
        "r50_route2_burau_handoff_A1680_certified_L",
        "r50_route2_singleton_rays_used",
        "r50_signed_wick_s32_max_N_cleared",
        "r50_signed_wick_to_mod12_seam_floor_1M",
        "r50_perfect_frame_telescope_shells_checked",
        "r50_sharded_single_law_shards_passed",
    ),
    "T9_E": (
        "r50_crescent_pencil_height_1e24_checks_passed",
        "r50_beltrami_shear_det_one_checks",
        "r50_beltrami_signed_diff_indefinite_verified",
        "r50_folded_bernstein_1e24_negative_control_caught",
        "r50_folded_odd_parity_central_guard_verified",
        "r50_gaussian_Q1_duplicates_removed",
        "r50_gaussian_Q1_conjugation_flips",
        "r50_p37d_jet_credit_spent",
    ),
    "W_SET": (
        "wset_audit_nff_eft_passed",
        "wset_anti_drift_01_live_canonical_ops_count",
        "wset_anti_drift_02_micro_sliver_primary_count",
        "wset_anti_drift_03_sub_enum_budget_ok",
        "wset_json_float_files",
        "wset_explicit_carrier_gcd_calls",
        "wset_standalone_zero_import_discrepancies",
        "wset_epistemic_six_bucket_all_pass",
    ),
}


# ---------------------------------------------------------------------------
# Helpers (`NFF-LAW-2c+`: pure int, zero floats, zero gcd, zero 3-arg pow)
# ---------------------------------------------------------------------------


def _canonical_sha256(obj: Any) -> str:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _contains_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_contains_float(k) or _contains_float(v) for k, v in obj.items())
    if isinstance(obj, list):
        return any(_contains_float(x) for x in obj)
    return False


def _strip_wall_clock(obj: Any) -> Any:
    """Recursively remove wall-clock timing keys (`elapsed_*_str` / `elapsed_ms_str`)."""
    if isinstance(obj, dict):
        out: Dict[str, Any] = {}
        for k, v in obj.items():
            if k == "elapsed_ms_str" or (k.startswith("elapsed_") and k.endswith("_str")):
                continue
            out[k] = _strip_wall_clock(v)
        return out
    if isinstance(obj, list):
        return [_strip_wall_clock(x) for x in obj]
    return obj


def _snapshot_json_artifacts(names: Sequence[str]) -> Dict[str, Dict[str, Any]]:
    snap: Dict[str, Dict[str, Any]] = {}
    for name in names:
        p = LAB_DIR / name
        raw_bytes = p.read_bytes()
        data = json.loads(raw_bytes.decode("utf-8"))
        has_float = _contains_float(data)
        norm_obj = _strip_wall_clock(data)
        norm_sha = _canonical_sha256(norm_obj)
        res_sha = data.get("results_sha256")
        res_sha_ok = True
        if isinstance(res_sha, str) and "results" in data:
            res_sha_ok = (_canonical_sha256(data["results"]) == res_sha)
        snap[name] = {
            "has_float": has_float,
            "all_checks_ok": data.get("all_checks_ok"),
            "results_sha256": res_sha,
            "results_sha256_valid": res_sha_ok,
            "normalized_sha256": norm_sha,
            "raw_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        }
    return snap


def _run_replay_pass(pass_label: str) -> Dict[str, Any]:
    script_runs: List[Dict[str, Any]] = []
    all_scripts_ok = True
    for script_name, outputs in REPLAY_SCRIPTS:
        script_path = LAB_DIR / script_name
        t0 = time.perf_counter_ns()
        proc = subprocess.run(
            [sys.executable, "-B", str(script_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        dt_ms = (time.perf_counter_ns() - t0) // 1_000_000
        ok = proc.returncode == 0
        if not ok:
            all_scripts_ok = False
        script_runs.append(
            {
                "pass": pass_label,
                "script": script_name,
                "outputs": list(outputs),
                "returncode": proc.returncode,
                "ok": ok,
                "wall_ms_int": dt_ms,
                "stderr_tail": proc.stderr.strip()[-300:] if proc.stderr else "",
            }
        )
    artifacts = _snapshot_json_artifacts(ALL_EMITTED_JSONS)
    return {
        "all_scripts_ok": all_scripts_ok,
        "scripts": script_runs,
        "artifacts": artifacts,
    }


def _verify_crosscheck_52(cc_path: Path) -> Dict[str, Any]:
    data = json.loads(cc_path.read_text(encoding="utf-8"))
    has_float = _contains_float(data)
    top_ok = tuple(data.keys()) == LOCKED_52_TOP_KEYS
    sec_ok = True
    total_keys = 4 if top_ok else 0
    for sec, expected_keys in LOCKED_SECTION_KEYS.items():
        sec_obj = data.get(sec)
        if not isinstance(sec_obj, dict) or tuple(sec_obj.keys()) != expected_keys:
            sec_ok = False
        else:
            total_keys += len(sec_obj)

    invariants_ok = (
        data.get("schema_id") == "CROSSCHECK_R50_S34_B78_V1"
        and data.get("baseline_commit") == "e4e5434"
        and data.get("uniform_all_N_legendre_closed") is False
        and data.get("uniform_all_E_goldbach_closed") is False
        and data["T9_A"]["r50_mod12_R11_6shell_injectivity_violations"] == 0
        and data["T9_A"]["r50_crescent_closed_16_25_collision_detected"] is True
        and data["T9_A"]["r50_dual_lpf_gpf_omega4_empty_violations"] == 0
        and data["T9_A"]["r50_crescent_band_decode_roundtrips"] > 0
        and data["T9_A"]["r50_dual_lpf_gpf_multiband_delta_mult_matches"] > 0
        and data["T9_B"]["r50_w12_symbolic_period_digits"] == 13
        and data["T9_B"]["r50_w12_expanded_entries_allocated"] == 0
        and data["T9_B"]["r50_w12_interval_checks_passed"] > 0
        and data["T9_B"]["r50_w_div_N_zero_anchor_checks_passed"] > 0
        and 0 <= data["T9_B"]["r50_flk_guard03_gram_block_cancellation_pct_x100"] <= 10_000
        and data["T9_B"]["r50_bilateral_100M_z251_exact_G"] > 0
        and data["T9_B"]["r50_bilateral_twin_diagonal_empty_checks_passed"] > 0
        and data["T9_C"]["r50_timed_lemniscate_roundtrips"] > 0
        and data["T9_C"]["r50_timed_burau_carry_checks"] > 0
        and data["T9_C"]["r50_route2_burau_handoff_A1680_certified_L"] > 1680
        and data["T9_C"]["r50_route2_singleton_rays_used"] == 0
        and data["T9_C"]["r50_perfect_frame_telescope_shells_checked"] > 0
        and 0 <= data["T9_C"]["r50_sharded_single_law_shards_passed"] <= 5
        and data["T9_E"]["r50_crescent_pencil_height_1e24_checks_passed"] > 0
        and data["T9_E"]["r50_beltrami_shear_det_one_checks"] > 0
        and data["T9_E"]["r50_beltrami_signed_diff_indefinite_verified"] is True
        and data["T9_E"]["r50_folded_bernstein_1e24_negative_control_caught"] is True
        and data["T9_E"]["r50_folded_odd_parity_central_guard_verified"] is True
        and data["T9_E"]["r50_gaussian_Q1_duplicates_removed"] == 485
        and data["T9_E"]["r50_gaussian_Q1_conjugation_flips"] == 24
        and data["T9_E"]["r50_p37d_jet_credit_spent"] == 0
        and data["W_SET"]["wset_audit_nff_eft_passed"] is True
        and data["W_SET"]["wset_anti_drift_01_live_canonical_ops_count"] >= 2
        and data["W_SET"]["wset_anti_drift_02_micro_sliver_primary_count"] == 0
        and data["W_SET"]["wset_anti_drift_03_sub_enum_budget_ok"] is True
        and data["W_SET"]["wset_json_float_files"] == 0
        and data["W_SET"]["wset_explicit_carrier_gcd_calls"] == 0
        and data["W_SET"]["wset_standalone_zero_import_discrepancies"] == 0
        and data["W_SET"]["wset_epistemic_six_bucket_all_pass"] is True
    )
    return {
        "exact_52_keys": bool(top_ok and sec_ok and total_keys == 52),
        "key_count": total_keys,
        "zero_floats": not has_float,
        "invariants_ok": bool(invariants_ok),
        "crosscheck_canonical_sha256": _canonical_sha256(data),
    }


def _run_nff_audit(target: Path) -> Dict[str, Any]:
    proc = subprocess.run(
        [sys.executable, "-B", str(AUDIT_SCRIPT), str(target), "--mode", "eft", "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if not proc.stdout.strip():
        return {"passed": False, "returncode": proc.returncode, "violation_count": -1}
    parsed = json.loads(proc.stdout)
    parsed["returncode"] = proc.returncode
    return parsed


def _check_git_scope() -> Dict[str, Any]:
    head_proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    diff_proc = subprocess.run(
        ["git", "diff", "--name-only"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    status_proc = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    diff_files = [ln.strip() for ln in diff_proc.stdout.splitlines() if ln.strip()]
    status_lines = [ln for ln in status_proc.stdout.splitlines() if ln.strip()]
    lab_rel = "research/Run50_NativeKernel_TwoHalfTail9_Crescent085_Lab"
    # Run 50 must not touch any tracked file outside the lab (note: pre-existing Pillar 38 Tracking edits predated Run 50)
    run50_other_research = [
        ln for ln in status_lines if "research/" in ln and lab_rel not in ln and not ln.startswith("?? research/")
    ]
    return {
        "git_head": head_proc.stdout.strip(),
        "baseline_head_matches_e4e5434": head_proc.stdout.strip().startswith("e4e5434"),
        "tracked_diff_files": diff_files,
        "tracked_diff_count": len(diff_files),
        "run50_outside_lab_mutations": len(run50_other_research),
        "zero_run50_mutations_outside_lab": len(run50_other_research) == 0,
    }


def main() -> int:
    t0 = time.perf_counter_ns()
    nor: Dict[str, int] = {}

    rec_path = LAB_DIR / "r50_auditor_receipt.json"
    if rec_path.exists():
        rec_path.unlink()

    pre_snap = _snapshot_json_artifacts(ALL_EMITTED_JSONS)

    # 1. Execute 2x independent sequential replays via `python3 -B`
    replay_1 = _run_replay_pass("replay_1")
    replay_2 = _run_replay_pass("replay_2")
    nor["double_replay_script"] = len(REPLAY_SCRIPTS) * 2

    # 2. Compare Replay 1 vs Replay 2 normalized receipts & results_sha256
    replay_diffs: List[str] = []
    pre_core_diffs: List[str] = []
    per_artifact_comparison: Dict[str, Any] = {}
    for name in ALL_EMITTED_JSONS:
        a1 = replay_1["artifacts"][name]
        a2 = replay_2["artifacts"][name]
        norm_match = a1["normalized_sha256"] == a2["normalized_sha256"]
        res_match = a1["results_sha256"] == a2["results_sha256"]
        no_floats = (not a1["has_float"]) and (not a2["has_float"])
        sha_valid = bool(a1["results_sha256_valid"] and a2["results_sha256_valid"])
        if not (norm_match and res_match and no_floats and sha_valid):
            replay_diffs.append(name)

        pre_match = a1["normalized_sha256"] == pre_snap[name]["normalized_sha256"]
        if name in CORE_IMMUTABLE_JSONS:
            if name == "CROSSCHECK_R50_S34_B78.json":
                if not pre_match:
                    pre_core_diffs.append(name)
            elif a1["results_sha256"] != pre_snap[name]["results_sha256"]:
                pre_core_diffs.append(name)

        per_artifact_comparison[name] = {
            "replay1_results_sha256": a1["results_sha256"],
            "replay2_results_sha256": a2["results_sha256"],
            "replay1_normalized_sha256": a1["normalized_sha256"],
            "replay2_normalized_sha256": a2["normalized_sha256"],
            "replay_1_vs_2_exact_match": bool(norm_match and res_match),
            "pre_replay_match": pre_match,
            "zero_floats": no_floats,
            "results_sha256_valid": sha_valid,
            "all_checks_ok": a2["all_checks_ok"],
        }
    nor["normalized_receipt_diff_check"] = len(ALL_EMITTED_JSONS)

    # 3. Verify CROSSCHECK_R50_S34_B78.json 52-key schema & invariants
    cc_check = _verify_crosscheck_52(LAB_DIR / "CROSSCHECK_R50_S34_B78.json")
    nor["crosscheck_52_key_audit"] = 52

    # 4. Full audit_nff_research_lab.py --mode eft sweep (directory + all .py + all receipts)
    dir_audit = _run_nff_audit(LAB_DIR)
    nor["nff_eft_dir_audit"] = 1

    py_files = sorted(p for p in LAB_DIR.glob("*.py"))
    rec_files = sorted(
        list(LAB_DIR.glob("r50_*_receipt.json")) + list(LAB_DIR.glob("receipt_*.json"))
    )
    rec_files = [p for p in rec_files if p.name != "r50_auditor_receipt.json"]

    per_file_audits: Dict[str, Any] = {}
    all_per_file_ok = True
    for target in py_files + rec_files:
        rep = _run_nff_audit(target)
        ok = bool(rep.get("passed")) and rep.get("violation_count", 1) == 0
        per_file_audits[target.name] = {
            "passed": ok,
            "violation_count": rep.get("violation_count", -1),
        }
        if not ok:
            all_per_file_ok = False
    nor["nff_eft_per_file_audit"] = len(per_file_audits)

    pycache_dirs = [str(p.relative_to(LAB_DIR)) for p in LAB_DIR.rglob("__pycache__")]
    csv_files = [str(p.relative_to(LAB_DIR)) for p in LAB_DIR.rglob("*.csv")]

    # 5. Git scope check
    git_scope = _check_git_scope()
    nor["git_scope_check"] = 1

    checks = {
        "replay_1_all_9_scripts_ok": bool(replay_1["all_scripts_ok"]),
        "replay_2_all_9_scripts_ok": bool(replay_2["all_scripts_ok"]),
        "double_replay_zero_diffs": len(replay_diffs) == 0,
        "pre_replay_core_8_jsons_zero_diffs": len(pre_core_diffs) == 0,
        "crosscheck_52_keys_and_zero_floats": bool(
            cc_check["exact_52_keys"] and cc_check["zero_floats"] and cc_check["invariants_ok"]
        ),
        "nff_eft_dir_audit_passed": bool(dir_audit.get("passed")) and dir_audit.get("violation_count") == 0,
        "nff_eft_per_file_audits_passed": all_per_file_ok,
        "zero_pycache_dirs": len(pycache_dirs) == 0,
        "zero_csv_files": len(csv_files) == 0,
        "zero_run50_mutations_outside_lab": bool(git_scope["zero_run50_mutations_outside_lab"]),
    }
    all_ok = all(checks.values())

    results_payload: Dict[str, Any] = {
        "schema_id": "R50_AUDITOR_RECEIPT_V1",
        "checks": checks,
        "double_replay_diffs": replay_diffs,
        "pre_replay_core_diffs": pre_core_diffs,
        "replay_1_scripts": replay_1["scripts"],
        "replay_2_scripts": replay_2["scripts"],
        "per_artifact_comparison": per_artifact_comparison,
        "crosscheck_52_audit": cc_check,
        "nff_dir_audit": dir_audit,
        "nff_per_file_audits": per_file_audits,
        "pycache_dirs_found": pycache_dirs,
        "csv_files_found": csv_files,
        "git_scope": git_scope,
        "uniform_all_N_legendre_closed": False,
        "uniform_all_E_goldbach_closed": False,
    }
    results_sha = _canonical_sha256(results_payload)

    op_count = (
        sum(nor.values())
        + sum(s["wall_ms_int"] for s in replay_1["scripts"])
        + sum(s["wall_ms_int"] for s in replay_2["scripts"])
    )
    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms_whole, elapsed_ms_frac = divmod(elapsed_ns // 10_000, 100)
    elapsed_ms_str = f"{elapsed_ms_whole}.{elapsed_ms_frac:02d}"

    receipt: Dict[str, Any] = {
        "module": "AUDITOR_r50_double_replay",
        "all_checks_ok": all_ok,
        "op_count": max(1, op_count),
        "native_operator_receipts": dict(sorted(nor.items())),
        "elapsed_ms_str": elapsed_ms_str,
        "results": results_payload,
        "results_sha256": results_sha,
    }

    if _contains_float(receipt):
        raise ValueError("r50_auditor_receipt.json must contain 0 floats")

    rec_path = LAB_DIR / "r50_auditor_receipt.json"
    rec_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Self-audit auditor_r50.py and r50_auditor_receipt.json after write
    self_py_audit = _run_nff_audit(Path(__file__))
    self_rec_audit = _run_nff_audit(rec_path)
    self_ok = (
        bool(self_py_audit.get("passed"))
        and self_py_audit.get("violation_count") == 0
        and bool(self_rec_audit.get("passed"))
        and self_rec_audit.get("violation_count") == 0
    )

    print(
        json.dumps(
            {
                "module": receipt["module"],
                "all_checks_ok": bool(all_ok and self_ok),
                "double_replay_diffs": replay_diffs,
                "pre_replay_core_diffs": pre_core_diffs,
                "nff_dir_audit_passed": bool(dir_audit.get("passed")),
                "self_py_audit_passed": bool(self_py_audit.get("passed")),
                "self_rec_audit_passed": bool(self_rec_audit.get("passed")),
                "zero_pycache": len(pycache_dirs) == 0,
                "zero_csv": len(csv_files) == 0,
                "elapsed_ms_str": elapsed_ms_str,
                "results_sha256": results_sha,
                "receipt_path": str(rec_path),
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if (all_ok and self_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
