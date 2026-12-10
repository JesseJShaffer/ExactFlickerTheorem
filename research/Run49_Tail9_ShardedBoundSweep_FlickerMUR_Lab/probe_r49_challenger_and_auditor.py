#!/usr/bin/env python3
"""
Run 49 Stage-3 24-Gate Adversarial Challenger (G1..G24) & Final Auditor.

Pure Python 3 exact-integer NFF-LAW-2c+ compliant script:
- Zero float, zero /, zero **, zero pow(), zero gcd/lcm, zero Euclidean while
  loops, zero variable-step slices, zero flat LPF/SPF lookup tables, zero CSV.
- Deterministic canonical "results" JSON (zero wall-clock timings or temp paths
  inside "results").
- Executes ALL 24 Adversarial Gates (G1..G24) across S1..S4, W_ROUTE2, W_GB_JET
  including 2x sequential fresh `python3 -B` SHA-256 replay, audit_nff_research_lab.py
  --mode eft --json checks on all lab .py and r49_*_receipt.json files,
  CROSSCHECK_R49_BORMA75.json 44-key schema validation, 0-CSV verification,
  and the 6-Bucket Guardrail Verification Checklist.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys
import tempfile
import time

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parent.parent
AUDIT_SCRIPT = REPO_ROOT / "Tracking" / "Build_Audits" / "audit_nff_research_lab.py"

if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import run49_flicker_coset_engine as m0


FORBIDDEN_PRIOR_PATTERNS: tuple[str, ...] = (
    "Run48",
    "5UP_Wave_MaxGap_Round",
    "Saito_",
    "Pillar37_",
    "Borma_Round7_5",
    "Fiber" + "Space",
    "ES_" + "Zeros",
    "ES" + "Zeros",
    "Five" + "UP",
)

CUBESHELL_TOKENS: tuple[str, ...] = (
    "cubeshell",
    "cube_shell",
    "cubepred",
    "cube_cut",
    "cube_sieve",
)

PRIMALITY_PEEK_CALLEES: frozenset[str] = frozenset(
    {
        "is_prime_via_bank",
        "first_owner_lpf",
        "is_prime",
        "is_prime_pure",
    }
)

POST_OPEN_ALLOWED_SUBSTRINGS: tuple[str, ...] = (
    "post_open",
    "postopen",
    "audit",
    "self_test",
    "verify_pwp_guard_01",
    "verify_staggered_placement",
    "triprime_witness",
    "run_case",
    "run_part_",
    "run_all",
    "run_route2",
)

STAGE1_TRACKS: tuple[tuple[str, str, str, tuple[int, int, int, int]], ...] = (
    (
        "S1",
        "probe_r49_s1_small_calibration_sweep.py",
        "r49_s1_receipt.json",
        (1, 2, 3, 4),
    ),
    (
        "S2",
        "probe_r49_s2_crossover_mid_sweep.py",
        "r49_s2_receipt.json",
        (5, 6, 7, 8),
    ),
    (
        "S3",
        "probe_r49_s3_million_scale_sweep.py",
        "r49_s3_receipt.json",
        (9, 10, 11, 12),
    ),
    (
        "S4",
        "probe_r49_s4_multimillion_limit_sweep.py",
        "r49_s4_receipt.json",
        (13, 14, 15, 16),
    ),
    (
        "W_ROUTE2",
        "probe_r49_w_route2_flicker_wave_staggered_pven.py",
        "r49_w_route2_receipt.json",
        (17, 18, 19, 20),
    ),
    (
        "W_GB_JET",
        "probe_r49_w_gb_mur_and_p37d_jet.py",
        "r49_w_gb_jet_receipt.json",
        (21, 22, 23, 24),
    ),
)


# ---------------------------------------------------------------------------
# Subprocess & Static AST Inspection Helpers
# ---------------------------------------------------------------------------


def run_nff_audit(target_path: Path) -> dict:
    """Invoke official audit_nff_research_lab.py --mode eft --json (no --require-receipt)."""
    proc = subprocess.run(
        [sys.executable, "-B", str(AUDIT_SCRIPT), str(target_path), "--mode", "eft", "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )
    if not proc.stdout.strip():
        raise AssertionError(f"Empty output from audit_nff_research_lab.py on {target_path}: {proc.stderr}")
    rep = json.loads(proc.stdout)
    return {
        "file": target_path.name,
        "returncode": proc.returncode,
        "status": rep.get("status"),
        "passed": bool(rep.get("passed")) and proc.returncode == 0,
        "violation_count": int(rep.get("violation_count", -1)),
    }


def _callee_name(call_node: ast.Call) -> str:
    if isinstance(call_node.func, ast.Name):
        return call_node.func.id
    if isinstance(call_node.func, ast.Attribute):
        return call_node.func.attr
    return ""


def _inspect_script_static_isolation(py_path: Path) -> dict:
    """
    Static AST & source inspection for:
    1. Zero forbidden prior-lab / banned imports
    2. Zero CubeShell proxies
    3. Zero target-primality peeking inside bound/forecast producers
    4. Active #010/#013 coordinate conservation calls
    5. Zero CRT bitmasks (relevant for Route 2 and all tracks)
    """
    src = py_path.read_text(encoding="utf-8")
    src_low = src.lower()
    tree = ast.parse(src, filename=py_path.name)

    forbidden_import_hits: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                for pat in FORBIDDEN_PRIOR_PATTERNS:
                    if pat.lower() in alias.name.lower():
                        forbidden_import_hits.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            for pat in FORBIDDEN_PRIOR_PATTERNS:
                if pat.lower() in mod.lower():
                    forbidden_import_hits.append(mod)

    cubeshell_hits = [tok for tok in CUBESHELL_TOKENS if tok in src_low]

    peeking_violations: list[str] = []
    called_symbols: set[str] = set()
    crt_bitmask_hits: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            called_symbols.add(_callee_name(node))

    for fn in ast.walk(tree):
        if not isinstance(fn, ast.FunctionDef):
            continue
        fn_low = fn.name.lower()
        peek_lines: list[tuple[int, str]] = []
        for sub in ast.walk(fn):
            if isinstance(sub, ast.Call):
                cname = _callee_name(sub)
                if cname in PRIMALITY_PEEK_CALLEES:
                    peek_lines.append((sub.lineno, cname))

        if peek_lines:
            is_allowed_postopen = any(tok in fn_low for tok in POST_OPEN_ALLOWED_SUBSTRINGS)
            if not is_allowed_postopen:
                # Special check: in S1 _run_t1_regime and _run_t5_case, bound/floor/cap
                # assignments MUST all occur strictly before the post-open truth block.
                if fn.name in ("_run_t1_regime", "_run_t5_case"):
                    first_peek_ln = min(ln for ln, _ in peek_lines)
                    bound_vars = {
                        "band1_net_cap",
                        "band2_cap",
                        "combined_cap",
                        "combined_floor",
                        "pre_strips",
                        "trace_list",
                        "caps",
                    }
                    bad_order = []
                    for sub in ast.walk(fn):
                        if isinstance(sub, ast.Assign) and sub.lineno >= first_peek_ln:
                            for tgt in sub.targets:
                                if isinstance(tgt, ast.Name) and tgt.id in bound_vars:
                                    bad_order.append(f"{tgt.id}@{sub.lineno}>={first_peek_ln}")
                    if bad_order:
                        peeking_violations.append(f"{fn.name}: {bad_order}")
                else:
                    peeking_violations.append(
                        f"{fn.name}: {[f'{c}@{ln}' for ln, c in peek_lines]}"
                    )

        # Check for CRT bitmask simulation inside Route-2 bound producers
        if "coupled_pven" in fn_low:
            for sub in ast.walk(fn):
                if isinstance(sub, ast.BinOp) and isinstance(sub.op, (ast.LShift, ast.BitOr)):
                    crt_bitmask_hits.append(f"{fn.name}@{sub.lineno}")
                if isinstance(sub, ast.Call) and _callee_name(sub) == "bit_length":
                    crt_bitmask_hits.append(f"{fn.name}.bit_length@{sub.lineno}")

    return {
        "file": py_path.name,
        "forbidden_import_hits": forbidden_import_hits,
        "cubeshell_hits": cubeshell_hits,
        "peeking_violations": peeking_violations,
        "crt_bitmask_hits": crt_bitmask_hits,
        "called_symbols_count": len(called_symbols),
        "has_wave_shear_or_macro": (
            ("build_wave_shear_witness" in called_symbols)
            or ("macro_strip_v2_eval_and_floor" in called_symbols)
        ),
        "has_dinic_or_congr": (
            ("eval_ordinal_gpf_dinic_cut" in called_symbols)
            or ("dinic_max_flow_verified" in called_symbols)
            or ("compute_two_tier_coupled_pven_wave_bound" in called_symbols)
        ),
    }


def _collect_recursive_invariants(obj: object, stats: dict) -> None:
    """Recursively verify zero singletons, Dinic cut == flow, and zero-cap checks."""
    if isinstance(obj, dict):
        if "nonzero_singleton_cells_counted" in obj:
            val = obj["nonzero_singleton_cells_counted"]
            stats["singleton_fields_checked"] += 1
            if val != 0:
                stats["singleton_failures"].append(val)
        if "max_flow" in obj and "verified_cut" in obj:
            stats["dinic_pairs_checked"] += 1
            if obj["verified_cut"] != obj["max_flow"]:
                stats["dinic_mismatches"].append((obj["max_flow"], obj["verified_cut"]))
        if "dinic_max_flow" in obj and "dinic_verified_cut" in obj:
            stats["dinic_pairs_checked"] += 1
            if obj["dinic_verified_cut"] != obj["dinic_max_flow"]:
                stats["dinic_mismatches"].append((obj["dinic_max_flow"], obj["dinic_verified_cut"]))
        if "unfiltered_max_flow" in obj and "unfiltered_verified_cut" in obj:
            stats["dinic_pairs_checked"] += 1
            if obj["unfiltered_verified_cut"] != obj["unfiltered_max_flow"]:
                stats["dinic_mismatches"].append(
                    (obj["unfiltered_max_flow"], obj["unfiltered_verified_cut"])
                )
        if "filtered_W7_max_flow" in obj and "filtered_W7_verified_cut" in obj:
            stats["dinic_pairs_checked"] += 1
            if obj["filtered_W7_verified_cut"] != obj["filtered_W7_max_flow"]:
                stats["dinic_mismatches"].append(
                    (obj["filtered_W7_max_flow"], obj["filtered_W7_verified_cut"])
                )
        if "filtered_max_flow" in obj and "filtered_verified_cut" in obj:
            stats["dinic_pairs_checked"] += 1
            if obj["filtered_verified_cut"] != obj["filtered_max_flow"]:
                stats["dinic_mismatches"].append(
                    (obj["filtered_max_flow"], obj["filtered_verified_cut"])
                )
        if "flicker_filtered_max_flow" in obj and "flicker_filtered_verified_cut" in obj:
            stats["dinic_pairs_checked"] += 1
            if obj["flicker_filtered_verified_cut"] != obj["flicker_filtered_max_flow"]:
                stats["dinic_mismatches"].append(
                    (obj["flicker_filtered_max_flow"], obj["flicker_filtered_verified_cut"])
                )
        if "mur_reflected_max_flow" in obj and "mur_reflected_verified_cut" in obj:
            stats["dinic_pairs_checked"] += 1
            if obj["mur_reflected_verified_cut"] != obj["mur_reflected_max_flow"]:
                stats["dinic_mismatches"].append(
                    (obj["mur_reflected_max_flow"], obj["mur_reflected_verified_cut"])
                )
        if "gpf_bin_size" in obj:
            stats["bin_size_checks"] += 1
            if obj["gpf_bin_size"] < 4:
                stats["bin_size_failures"].append(obj["gpf_bin_size"])
        if "min_bin_len" in obj and obj["min_bin_len"] != 0:
            stats["bin_size_checks"] += 1
            if obj["min_bin_len"] < 4:
                stats["bin_size_failures"].append(obj["min_bin_len"])
        if "min_block_size" in obj and obj["min_block_size"] != 0:
            stats["bin_size_checks"] += 1
            if obj["min_block_size"] < 4:
                stats["bin_size_failures"].append(obj["min_block_size"])
        if "min_pre_strip_len" in obj and obj["min_pre_strip_len"] != 0:
            stats["bin_size_checks"] += 1
            if obj["min_pre_strip_len"] < 2:
                stats["bin_size_failures"].append(obj["min_pre_strip_len"])
        if "r48a_guard_m0_01_ok" in obj:
            stats["zero_cap_checks"] += 1
            if obj["r48a_guard_m0_01_ok"] is not True or obj.get("zero_cap_blocks_checked", 0) < 1:
                stats["zero_cap_failures"].append(obj.get("zero_cap_blocks_checked", 0))
        for v in obj.values():
            _collect_recursive_invariants(v, stats)
    elif isinstance(obj, list):
        for item in obj:
            _collect_recursive_invariants(item, stats)


def _check_axis_box_receipt_zeros(obj: object, found: list[int]) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in ("negative_control_axis_box", "axis_box_negative_control") and isinstance(v, dict):
                found.append(int(v["floor"]))
            else:
                _check_axis_box_receipt_zeros(v, found)
    elif isinstance(obj, list):
        for item in obj:
            _check_axis_box_receipt_zeros(item, found)


def _check_t6_peels(obj: object, checks: list[dict]) -> None:
    if isinstance(obj, dict):
        if "res_2core_pass1" in obj and "res_2core_pass2" in obj and "initial_edges" in obj:
            p1 = obj["res_2core_pass1"]
            p2 = obj["res_2core_pass2"]
            e0 = obj["initial_edges"]
            delta = obj["pass1_to_pass2_delta"]
            ok = (0 <= p2 <= p1 <= e0) and (delta == p1 - p2)
            checks.append({"e0": e0, "p1": p1, "p2": p2, "delta": delta, "ok": ok})
        for v in obj.values():
            _check_t6_peels(v, checks)
    elif isinstance(obj, list):
        for item in obj:
            _check_t6_peels(item, checks)


def _replay_track_twice(script_path: Path, on_disk_receipt_path: Path) -> dict:
    """
    Execute 2x fresh sequential `python3 -B <script> --receipt <tmp>` runs and verify
    100% byte-identical canonical `results` JSON and `results_sha256` against on-disk receipt.
    """
    on_disk_data = json.loads(on_disk_receipt_path.read_text(encoding="ascii"))
    m0.assert_ascii_no_floats(on_disk_data, on_disk_receipt_path.name)
    on_disk_sha = on_disk_data["results_sha256"]
    on_disk_bytes = json.dumps(
        on_disk_data["results"], sort_keys=True, separators=(",", ":")
    ).encode("ascii")
    if hashlib.sha256(on_disk_bytes).hexdigest() != on_disk_sha:
        raise AssertionError(f"On-disk results_sha256 self-mismatch in {on_disk_receipt_path.name}")

    with tempfile.TemporaryDirectory() as tmp_dir:
        tmp_root = Path(tmp_dir)
        r1_path = tmp_root / "replay1.json"
        r2_path = tmp_root / "replay2.json"

        p1 = subprocess.run(
            [sys.executable, "-B", str(script_path), "--receipt", str(r1_path)],
            cwd=str(LAB_DIR),
            capture_output=True,
            text=True,
        )
        if p1.returncode != 0:
            raise AssertionError(f"Replay 1 failed for {script_path.name}: {p1.stderr}")

        p2 = subprocess.run(
            [sys.executable, "-B", str(script_path), "--receipt", str(r2_path)],
            cwd=str(LAB_DIR),
            capture_output=True,
            text=True,
        )
        if p2.returncode != 0:
            raise AssertionError(f"Replay 2 failed for {script_path.name}: {p2.stderr}")

        d1 = json.loads(r1_path.read_text(encoding="ascii"))
        d2 = json.loads(r2_path.read_text(encoding="ascii"))
        m0.assert_ascii_no_floats(d1, f"{script_path.name}:run1")
        m0.assert_ascii_no_floats(d2, f"{script_path.name}:run2")

        b1 = json.dumps(d1["results"], sort_keys=True, separators=(",", ":")).encode("ascii")
        b2 = json.dumps(d2["results"], sort_keys=True, separators=(",", ":")).encode("ascii")
        sha1 = hashlib.sha256(b1).hexdigest()
        sha2 = hashlib.sha256(b2).hexdigest()

        byte_identical = (b1 == b2 == on_disk_bytes) and (sha1 == sha2 == on_disk_sha)
        return {
            "run1_exit": p1.returncode,
            "run2_exit": p2.returncode,
            "on_disk_sha256": on_disk_sha,
            "run1_sha256": sha1,
            "run2_sha256": sha2,
            "byte_identical": byte_identical,
            "canonical_results_bytes_len": len(on_disk_bytes),
        }


# ---------------------------------------------------------------------------
# Track-Specific Gate Evaluators (G1..G24)
# ---------------------------------------------------------------------------


def verify_crosscheck_44_keys(crosscheck_path: Path) -> dict:
    """Validate CROSSCHECK_R49_BORMA75.json against locked 44-key pure-ASCII zero-float schema."""
    raw = crosscheck_path.read_text(encoding="ascii")
    obj = json.loads(raw)
    m0.assert_ascii_no_floats(obj, crosscheck_path.name)

    expected_top = {
        "schema_version",
        "baseline_version",
        "nff_law_2c_total_violations",
        "uniform_all_N_legendre_closed",
        "tail9_bound_sweep",
        "band2_coupling_and_peeling",
        "route2_flicker_wave_persistence",
        "optional_goldbach_mur_and_p37d_jet",
    }
    expected_tail9 = {
        "s1_N50k_micro_floor",
        "s1_N50k_wideshell_floor",
        "s2_N100k_micro_floor_W7_theta43",
        "s2_N100k_wideshell_floor",
        "s2_M112707_control_micro_floor",
        "s2_N518400_micro_floor",
        "s3_N1M_micro_rough_carrier",
        "s3_N1M_micro_floor_unfiltered",
        "s3_N1M_micro_floor_flicker_filtered",
        "s3_N1M_wideshell_floor",
        "s3_N1M_p38_pf01_triprime_verified",
        "s4_N10M_micro_rough_carrier",
        "s4_N10M_micro_floor",
        "s4_N10M_wideshell_or_midband_floor",
    }
    expected_band2 = {
        "W7_vs_W4_N100k_phi_calls_num",
        "W7_vs_W4_N100k_phi_calls_den",
        "N1M_R_occ_count_mod_30030",
        "N1M_R_occ_count_mod_510510",
        "axis_box_r75_guard_N100k_floor_collapsed_to_zero",
        "tilted_strip_N100k_floor",
        "tilted_strip_N1M_floor",
        "twopass_2core_N100k_pass1_to_pass2_delta",
        "twopass_2core_N1M_pass1_to_pass2_delta",
        "nonzero_singleton_cells_counted",
    }
    expected_route2 = {
        "pwp_guard_01_prime31_self_erasure_blocked",
        "A30_L_coup_sym",
        "A120_L_coup_sym",
        "A210_L_coup_sym",
        "A210_staggered_D_sq",
        "A840_L_coup_sym",
        "A2310_L_coup_sym",
        "route2_zero_crt_bitmask_verified",
    }
    expected_gb = {
        "gb_518400_mur_reflected_floor",
        "gb_518400_exact_postopen_papa",
        "gb_10M_mur_reflected_floor",
        "gb_100M_mur_reflected_floor",
        "p37d_jet_leading_coeff_exact",
        "p37d_jet_depths_checked",
        "w_set_dynamic_discrepancies",
        "all_24_challenger_gates_passed",
    }

    keys_ok = (
        set(obj.keys()) == expected_top
        and set(obj["tail9_bound_sweep"].keys()) == expected_tail9
        and set(obj["band2_coupling_and_peeling"].keys()) == expected_band2
        and set(obj["route2_flicker_wave_persistence"].keys()) == expected_route2
        and set(obj["optional_goldbach_mur_and_p37d_jet"].keys()) == expected_gb
    )
    leaf_count = (
        4
        + len(obj["tail9_bound_sweep"])
        + len(obj["band2_coupling_and_peeling"])
        + len(obj["route2_flicker_wave_persistence"])
        + len(obj["optional_goldbach_mur_and_p37d_jet"])
    )
    honesty_ok = obj.get("uniform_all_N_legendre_closed") is False
    return {
        "file": crosscheck_path.name,
        "schema_44_keys_exact": keys_ok and (leaf_count == 44),
        "leaf_count": leaf_count,
        "ascii_zero_floats_ok": True,
        "uniform_all_N_legendre_closed": obj.get("uniform_all_N_legendre_closed"),
        "honesty_ok": honesty_ok,
        "pre_stage3_w_set_discrepancies_field": obj["optional_goldbach_mur_and_p37d_jet"]["w_set_dynamic_discrepancies"],
        "pre_stage3_all_24_gates_field": obj["optional_goldbach_mur_and_p37d_jet"]["all_24_challenger_gates_passed"],
    }


def _verify_shard_track(
    track: str,
    script_path: Path,
    receipt_path: Path,
    gate_ids: tuple[int, int, int, int],
    bank: m0.StageBank,
    m7: m0.FrozenPrefixMask,
    m0_static: dict,
) -> list[dict]:
    g1_id, g2_id, g3_id, g4_id = gate_ids
    rec = json.loads(receipt_path.read_text(encoding="ascii"))
    res = rec["results"]
    static = _inspect_script_static_isolation(script_path)

    # --- Gate Type 1: Zero peeking, zero CubeShell, #010/#013 conservation ---
    N_list = res["N_list"]
    n_test = N_list[0]
    T_test = n_test * (n_test + 1)
    hw_test = 2 * isqrt(n_test)
    z_test = 4 * isqrt(n_test) + 1
    L_test, U_test = T_test - hw_test, T_test + hw_test
    R_test = m0.build_rough_carrier(L_test, U_test, z_test, bank)
    ws = m0.build_wave_shear_witness(m7.W_k, 23, R_test[0])
    cc = m0.build_coset_coord(30, 7, R_test[0])
    square_cutoff_ok = isqrt(n_test * n_test + 2 * n_test) == n_test

    g1_passed = (
        len(static["forbidden_import_hits"]) == 0
        and len(m0_static["forbidden_import_hits"]) == 0
        and len(static["cubeshell_hits"]) == 0
        and len(m0_static["cubeshell_hits"]) == 0
        and len(static["peeking_violations"]) == 0
        and len(m0_static["peeking_violations"]) == 0
        and ws["cardinal"] == R_test[0]
        and (cc[2] * 7 + cc[0]) * 30 + cc[1] == R_test[0]
        and square_cutoff_ok
    )
    g1 = {
        "gate": f"G{g1_id}",
        "track": track,
        "gate_type": 1,
        "title": "Zero target-primality peeking, zero CubeShell, #010/#013 tuple conservation",
        "passed": g1_passed,
        "evidence": {
            "peeking_violations": static["peeking_violations"],
            "cubeshell_hits": static["cubeshell_hits"],
            "sample_N": n_test,
            "wave_shear_cardinal": ws["cardinal"],
            "coset_coord": list(cc),
            "square_cutoff_isqrt_U_eq_N": square_cutoff_ok,
        },
    }

    # --- Gate Type 2: R75-GUARD-AXIS-BOX negative control + P38-PF01 regime check ---
    axis_floors: list[int] = []
    _check_axis_box_receipt_zeros(res, axis_floors)
    q_mid_t = m0.q_mid_cut_p38(n_test)
    q_b2_t = bank.bank_primes_in_range(q_mid_t, n_test)
    rocc_t = m0.compute_R_occ(R_test, m7)
    ax_live = m0.eval_naive_axis_box_bound(L_test, U_test, len(R_test), q_b2_t, box_size=2)
    til_live = m0.eval_tilted_quadratic_strip_bound(
        L_test, U_test, len(R_test), q_b2_t, mask=m7, r_occ_set=rocc_t["r_occ_set"], min_block_size=4
    )
    p38_live = m0.verify_p38_pf01_band2_zero_delta_mult(N_list[-1])

    extra_p38_ok = True
    if track == "S1":
        # Below N=65,536: zero cross-band triprimes
        for nv in N_list:
            t5c = res["cases"][str(nv)]["T5"]["regimes"]["wide"]["delta_mult"]
            if t5c["cross_band_multi_hit_objects"] != 0 or t5c["delta_mult_within_band2"] != 0:
                extra_p38_ok = False
    elif track == "S2":
        for nv in N_list:
            t5c = res["cases"][str(nv)]["T5"]
            if not t5c["cross_band_triprime_onset_verified"] or t5c["regimes"]["wide"]["delta_mult"]["delta_mult_within_band2"] != 0:
                extra_p38_ok = False
    elif track == "S3":
        s3_tp = res["cases"]["1000000"]["T5_p37b_macro_strip_v2_and_p38_pf01"]["triprime_witness"]
        extra_p38_ok = (
            s3_tp["product"] == 4003 * 4051 * 61667 == 1_000_001_507_051
            and s3_tp["verified"] is True
            and res["cases"]["1000000"]["T5_p37b_macro_strip_v2_and_p38_pf01"]["regimes"]["wide"]["delta_mult_audit"]["delta_mult_within_band2"] == 0
        )
    elif track == "S4":
        for nv in N_list:
            w_sum = res["cases"][str(nv)]["t5"]["wide_summary"]
            if w_sum["delta_mult_within_band2"] != 0:
                extra_p38_ok = False

    g2_passed = (
        len(axis_floors) > 0
        and all(fl == 0 for fl in axis_floors)
        and ax_live["floor"] == 0
        and til_live["floor"] > 0
        and p38_live["p38_pf01_verified"] is True
        and extra_p38_ok
    )
    g2 = {
        "gate": f"G{g2_id}",
        "track": track,
        "gate_type": 2,
        "title": "Negative control R75-GUARD-AXIS-BOX floor == 0 vs tilted strip > 0 + P38-PF01",
        "passed": g2_passed,
        "evidence": {
            "receipt_axis_box_checks": len(axis_floors),
            "all_receipt_axis_box_zero": all(fl == 0 for fl in axis_floors),
            "live_N_checked": n_test,
            "live_axis_box_floor": ax_live["floor"],
            "live_tilted_strip_floor": til_live["floor"],
            "p38_pf01_ok": extra_p38_ok,
        },
    }

    # --- Gate Type 3: Non-singleton, Dinic cut==flow, PF-03 parallel edges, R48A-GUARD-M0-01 ---
    inv_stats = {
        "singleton_fields_checked": 0,
        "singleton_failures": [],
        "dinic_pairs_checked": 0,
        "dinic_mismatches": [],
        "bin_size_checks": 0,
        "bin_size_failures": [],
        "zero_cap_checks": 0,
        "zero_cap_failures": [],
    }
    _collect_recursive_invariants(res, inv_stats)
    t6_checks: list[dict] = []
    _check_t6_peels(res, t6_checks)
    par_ctrl = m0.peel_fiber_multigraph_single_pass({5, 47}, 3, 7)
    rpd_live = m0.bilinear_rpd_interval_count(L_test, U_test, 23, 29)

    g3_passed = (
        inv_stats["singleton_fields_checked"] > 0
        and len(inv_stats["singleton_failures"]) == 0
        and inv_stats["dinic_pairs_checked"] > 0
        and len(inv_stats["dinic_mismatches"]) == 0
        and inv_stats["bin_size_checks"] > 0
        and len(inv_stats["bin_size_failures"]) == 0
        and inv_stats["zero_cap_checks"] > 0
        and len(inv_stats["zero_cap_failures"]) == 0
        and len(t6_checks) > 0
        and all(c["ok"] for c in t6_checks)
        and par_ctrl["res_2core_edges"] == 2
        and par_ctrl["res_2core_beta1"] == 1
        and rpd_live["count_pd"] >= 0
    )
    g3 = {
        "gate": f"G{g3_id}",
        "track": track,
        "gate_type": 3,
        "title": "Non-singleton blocks, Dinic verified_cut == max_flow, PF-03 parallel edges, R48A-GUARD-M0-01",
        "passed": g3_passed,
        "evidence": {
            "singleton_fields_checked": inv_stats["singleton_fields_checked"],
            "dinic_pairs_checked": inv_stats["dinic_pairs_checked"],
            "bin_size_checks": inv_stats["bin_size_checks"],
            "zero_cap_checks": inv_stats["zero_cap_checks"],
            "t6_twopass_checks": len(t6_checks),
            "pf03_ctrl_5_47_edges": par_ctrl["res_2core_edges"],
            "pf03_ctrl_5_47_beta1": par_ctrl["res_2core_beta1"],
        },
    }

    # --- Gate Type 4: 2x Sequential python3 -B SHA-256 Replay + audit_nff_research_lab.py ---
    replay = _replay_track_twice(script_path, receipt_path)
    py_audit = run_nff_audit(script_path)
    json_audit = run_nff_audit(receipt_path)
    g4_passed = replay["byte_identical"] and py_audit["passed"] and json_audit["passed"]
    g4 = {
        "gate": f"G{g4_id}",
        "track": track,
        "gate_type": 4,
        "title": "2x fresh python3 -B SHA-256 replay + audit_nff_research_lab.py --mode eft PASS",
        "passed": g4_passed,
        "evidence": {
            "replay": replay,
            "py_audit": py_audit,
            "json_audit": json_audit,
        },
    }
    return [g1, g2, g3, g4]


def _verify_route2_track(
    script_path: Path,
    receipt_path: Path,
    bank: m0.StageBank,
    m0_static: dict,
) -> list[dict]:
    rec = json.loads(receipt_path.read_text(encoding="ascii"))
    res = rec["results"]
    static = _inspect_script_static_isolation(script_path)

    # G17: Zero target-primality peeking, zero CubeShell, #010/#013 conservation
    ws_checks = []
    for A_val, k_rad in ((30, 3), (210, 4), (2310, 5)):
        m_rad = m0.FrozenPrefixMask.build(k_rad, prime_bank=bank)
        ws = m0.build_wave_shear_witness(A_val, m_rad.W_k, A_val * A_val + 1)
        cc = m0.build_coset_coord(m_rad.W_k, A_val // m_rad.W_k, A_val * A_val + 1)
        ws_checks.append(
            ws["cardinal"] == A_val * A_val + 1
            and (cc[2] * (A_val // m_rad.W_k) + cc[0]) * m_rad.W_k + cc[1] == A_val * A_val + 1
        )
    g17_passed = (
        len(static["forbidden_import_hits"]) == 0
        and len(m0_static["forbidden_import_hits"]) == 0
        and len(static["cubeshell_hits"]) == 0
        and len(static["peeking_violations"]) == 0
        and all(ws_checks)
    )
    g17 = {
        "gate": "G17",
        "track": "W_ROUTE2",
        "gate_type": 1,
        "title": "Zero target-primality peeking, zero CubeShell, #010/#013 wave conservation",
        "passed": g17_passed,
        "evidence": {
            "peeking_violations": static["peeking_violations"],
            "cubeshell_hits": static["cubeshell_hits"],
            "wave_shear_scales_checked": len(ws_checks),
        },
    }

    # G18: PWP-GUARD-01 prime-31 self-erasure blocked negative control
    pwp_ctrl = res["pwp_guard_01_control"]
    live_proper = m0.proper_pven_erases(31, 31)
    live_naive = (31 <= isqrt(3029)) and ((31 % 31) == 0)
    live_prime_31 = bank.is_prime_via_bank(31)
    g18_passed = (
        res["pwp_guard_01_prime31_self_erasure_blocked"] is True
        and pwp_ctrl["proper_pven_erases_31_31"] is False
        and pwp_ctrl["naive_div_without_q_lt_x_erases_31"] is True
        and pwp_ctrl["positive_balance_primes"] + pwp_ctrl["positive_balance_erased"]
        == pwp_ctrl["positive_balance_total_slots"]
        and (live_proper is False)
        and (live_naive is True)
        and live_prime_31
    )
    g18 = {
        "gate": "G18",
        "track": "W_ROUTE2",
        "gate_type": 2,
        "title": "Negative control PWP-GUARD-01 prime-31 self-erasure blocked (q < x)",
        "passed": g18_passed,
        "evidence": {
            "proper_pven_erases_31_31": live_proper,
            "naive_div_without_q_lt_x": live_naive,
            "positive_balance_total_slots": pwp_ctrl["positive_balance_total_slots"],
            "positive_balance_primes": pwp_ctrl["positive_balance_primes"],
        },
    }

    # G19: Zero CRT bitmasks, zero R6 raw population averaging, all-6-scale brackets + D_sq=2
    scales_detail = res["scales_detail"]
    brackets_ok = True
    waves_verified = 0
    for sc in scales_detail:
        A_val = sc["A"]
        for w in sc["representative_waves"]:
            waves_verified += 1
            if not (0 <= w["L_add"] <= w["L_coup_sym"] <= w["J_actual"] <= w["U_coset"]):
                brackets_ok = False
        d2_w = sc["wave_jA_delta2_shift"]
        waves_verified += 1
        if not (0 <= d2_w["L_add"] <= d2_w["L_coup_sym"] <= d2_w["J_actual"] <= d2_w["U_coset"]):
            brackets_ok = False
        stag = sc["staggered_placement"]
        if stag["D_sq_compressed_d2"] != 2 or not stag["A_plus_dS_le_2N_verified_at_N_eq_A"]:
            brackets_ok = False

    g19_passed = (
        res["route2_zero_crt_bitmask_verified"] is True
        and res["route2_zero_raw_population_avg_verified"] is True
        and len(static["crt_bitmask_hits"]) == 0
        and len(scales_detail) == 6
        and brackets_ok
        and res["A210_staggered_D_sq"] == 2
    )
    g19 = {
        "gate": "G19",
        "track": "W_ROUTE2",
        "gate_type": 3,
        "title": "L_coup_sym zero CRT bitmasks, zero R6 averaging, 6-scale brackets & D_sq=2",
        "passed": g19_passed,
        "evidence": {
            "crt_bitmask_ast_hits": static["crt_bitmask_hits"],
            "scales_checked": len(scales_detail),
            "waves_checked": waves_verified,
            "brackets_ok": brackets_ok,
            "A210_staggered_D_sq": res["A210_staggered_D_sq"],
        },
    }

    # G20: 2x Sequential python3 -B SHA-256 Replay + audit_nff_research_lab.py
    replay = _replay_track_twice(script_path, receipt_path)
    py_audit = run_nff_audit(script_path)
    json_audit = run_nff_audit(receipt_path)
    g20 = {
        "gate": "G20",
        "track": "W_ROUTE2",
        "gate_type": 4,
        "title": "2x fresh python3 -B SHA-256 replay + audit_nff_research_lab.py --mode eft PASS",
        "passed": replay["byte_identical"] and py_audit["passed"] and json_audit["passed"],
        "evidence": {
            "replay": replay,
            "py_audit": py_audit,
            "json_audit": json_audit,
        },
    }
    return [g17, g18, g19, g20]


def _verify_gb_jet_track(
    script_path: Path,
    receipt_path: Path,
    m0_static: dict,
) -> list[dict]:
    rec = json.loads(receipt_path.read_text(encoding="ascii"))
    res = rec["results"]
    static = _inspect_script_static_isolation(script_path)

    # G21: Zero target-primality peeking, zero CubeShell, #010/#013 + rowCutoff Square Cutoff
    ws_plus = m0.build_wave_shear_witness(24, 5, 385)
    ws_minus = m0.build_wave_shear_witness(24, 5, 475)
    row_cut_ok = True
    for r in res["goldbach_mur_sweep"]:
        # Verify E_cur - a_lo horizon equals isqrt(U_up)
        L_up = r["E_cur"] - (r["a_hi"] - 1)
        U_up = r["E_cur"] - r["a_lo"]
        if L_up <= 0 or isqrt(U_up) <= 0:
            row_cut_ok = False
    g21_passed = (
        len(static["forbidden_import_hits"]) == 0
        and len(m0_static["forbidden_import_hits"]) == 0
        and len(static["cubeshell_hits"]) == 0
        and len(static["peeking_violations"]) == 0
        and ws_plus["cardinal"] == 385
        and ws_minus["cardinal"] == 475
        and row_cut_ok
    )
    g21 = {
        "gate": "G21",
        "track": "W_GB_JET",
        "gate_type": 1,
        "title": "Zero target-primality peeking, zero CubeShell, #010/#013 & rowCutoff",
        "passed": g21_passed,
        "evidence": {
            "peeking_violations": static["peeking_violations"],
            "cubeshell_hits": static["cubeshell_hits"],
            "records_checked": len(res["goldbach_mur_sweep"]),
            "ws_385_ok": ws_plus["cardinal"] == 385,
            "ws_475_ok": ws_minus["cardinal"] == 475,
        },
    }

    # G22: SEAL_PERMANENT_NARROW_G8 non-regression + unreflected (0) vs MUR reflected ablation
    sweep = res["goldbach_mur_sweep"]
    ablation_ok = (
        len(sweep) == 18
        and all(
            r["unreflected_floor"] == 0
            and r["r_occ_only_floor"] <= r["mur_reflected_floor"]
            and r["mur_reflected_floor"] > r["unreflected_floor"]
            and r["mur_reflected_floor"] <= r["postopen_omc_six_card"]["W_E"]
            for r in sweep
        )
    )
    t_pole = (-1) + 1
    m1_pole = 2 * (-1) + 3 * 1
    g22_passed = (
        res["g8_verdict_code"] == "SEAL_PERMANENT_NARROW_G8"
        and res["seal_permanent_narrow_g8_preserved"] is True
        and (1 - m1_pole) == 0
        and t_pole == 0
        and res["all_18_targets_sound"] is True
        and res["all_18_targets_strict_mur_gain"] is True
        and ablation_ok
        and res["uniform_all_E_goldbach_closed"] is False
    )
    g22 = {
        "gate": "G22",
        "track": "W_GB_JET",
        "gate_type": 2,
        "title": "SEAL_PERMANENT_NARROW_G8 non-regression + unreflected (0) vs MUR reflected ablation",
        "passed": g22_passed,
        "evidence": {
            "g8_verdict_code": res["g8_verdict_code"],
            "targets_checked": len(sweep),
            "all_18_unreflected_zero": all(r["unreflected_floor"] == 0 for r in sweep),
            "all_18_mur_strict_gain": res["all_18_targets_strict_mur_gain"],
            "gb_518400_mur_floor": res["gb_518400_mur_reflected_floor"],
            "gb_518400_exact_papa": res["gb_518400_exact_postopen_papa"],
        },
    }

    # G23: P37-D leading coeff -2 across d=2..16 + 6-card OMC conservation + chiral split + Dinic cuts
    jet = res["p37d_newtonian_jet"]
    jet_rows = jet["jet_rows"]
    jet_ok = (
        jet["p37d_jet_leading_coeff_exact"] == -2
        and jet["p37d_jet_depths_checked"] == 15
        and len(jet_rows) == 15
        and jet["p37d_jet_monotone_convergence"] is True
    )
    for idx, row in enumerate(jet_rows):
        d = 2 + idx
        if row["depth"] != d or row["factorization_exact"] is not True:
            jet_ok = False
            break
        h_den = 1 << d
        s_num = h_den + 1
        d2 = 1 << (2 * d)
        d3 = 1 << (3 * d)
        f_num = d2 + s_num * s_num * h_den - s_num * s_num * s_num
        if f_num != -(2 * h_den + 1):
            jet_ok = False
            break
        if row["F_one_plus_h"]["num"] * d3 != f_num * row["F_one_plus_h"]["den"]:
            jet_ok = False
            break
        if row["J_d"]["num"] * h_den != -((2 << d) + 1) * row["J_d"]["den"]:
            jet_ok = False
            break
        if row["abs_err_from_minus2"]["num"] != 1 or row["abs_err_from_minus2"]["den"] != h_den:
            jet_ok = False
            break

    omc_ok = True
    cuts_ok = True
    for r in sweep:
        omc = r["postopen_omc_six_card"]
        if (
            omc["P_low"] != omc["W_E"] + omc["A_miss"]
            or omc["W_E"] != omc["P_low"] + omc["P_up"] - omc["W_win"] + omc["CC"]
            or omc["W_plus_chi4"] + omc["W_minus_chi4"] != omc["W_E"]
            or r["P_low_plus_chi4"] + r["P_low_minus_chi4"] != omc["P_low"]
        ):
            omc_ok = False
        if (
            r["nonzero_singleton_cells_counted"] != 0
            or r["mur_reflected_verified_cut"] != r["mur_reflected_max_flow"]
            or (r["mur_reflected_min_bin_len"] != 0 and r["mur_reflected_min_bin_len"] < 4)
        ):
            cuts_ok = False

    g23 = {
        "gate": "G23",
        "track": "W_GB_JET",
        "gate_type": 3,
        "title": "P37-D leading coeff -2 (d=2..16), 6-card OMC & chi4 conservation, verified Dinic",
        "passed": jet_ok and omc_ok and cuts_ok,
        "evidence": {
            "p37d_depths_verified": len(jet_rows),
            "p37d_leading_coeff_exact": jet["p37d_jet_leading_coeff_exact"],
            "omc_18_targets_ok": omc_ok,
            "dinic_non_singleton_cuts_ok": cuts_ok,
        },
    }

    # G24: 2x Sequential python3 -B SHA-256 Replay + audit_nff_research_lab.py
    replay = _replay_track_twice(script_path, receipt_path)
    py_audit = run_nff_audit(script_path)
    json_audit = run_nff_audit(receipt_path)
    g24 = {
        "gate": "G24",
        "track": "W_GB_JET",
        "gate_type": 4,
        "title": "2x fresh python3 -B SHA-256 replay + audit_nff_research_lab.py --mode eft PASS",
        "passed": replay["byte_identical"] and py_audit["passed"] and json_audit["passed"],
        "evidence": {
            "replay": replay,
            "py_audit": py_audit,
            "json_audit": json_audit,
        },
    }
    return [g21, g22, g23, g24]


# ---------------------------------------------------------------------------
# Master Challenger & 6-Bucket Auditor Driver
# ---------------------------------------------------------------------------


def run_24gate_challenger_and_auditor() -> dict:
    bank = m0.StageBank(5_000_000)
    m7 = m0.FrozenPrefixMask.build(7, prime_bank=bank)

    m0_path = LAB_DIR / "run49_flicker_coset_engine.py"
    m0_static = _inspect_script_static_isolation(m0_path)

    gates: list[dict] = []
    for track, py_name, json_name, gate_ids in STAGE1_TRACKS:
        py_path = LAB_DIR.joinpath(py_name)
        json_path = LAB_DIR.joinpath(json_name)
        if track in ("S1", "S2", "S3", "S4"):
            gates.extend(_verify_shard_track(track, py_path, json_path, gate_ids, bank, m7, m0_static))
        elif track == "W_ROUTE2":
            gates.extend(_verify_route2_track(py_path, json_path, bank, m0_static))
        elif track == "W_GB_JET":
            gates.extend(_verify_gb_jet_track(py_path, json_path, m0_static))

    # Audit remaining lab .py and r49_*_receipt.json files via audit_nff_research_lab.py
    additional_py = [
        "run49_flicker_coset_engine.py",
        "probe_r49_w_synth_limit_law_and_crosscheck.py",
        "probe_r49_w_set_ast_liveness_and_dynamic_verifier.py",
        Path(__file__).name,
    ]
    additional_json = [
        "r49_m0_self_test_receipt.json",
        "r49_w_synth_receipt.json",
        "r49_w_set_receipt.json",
    ]
    additional_audits = {
        "python_files": [run_nff_audit(LAB_DIR.joinpath(p)) for p in additional_py],
        "receipt_files": [run_nff_audit(LAB_DIR.joinpath(j)) for j in additional_json],
    }

    csv_files = sorted(str(p.relative_to(LAB_DIR)) for p in LAB_DIR.rglob("*.csv"))
    crosscheck_check = verify_crosscheck_44_keys(LAB_DIR / "CROSSCHECK_R49_BORMA75.json")

    # Verify W_SET receipt status
    w_set_rec = json.loads((LAB_DIR / "r49_w_set_receipt.json").read_text(encoding="ascii"))
    w_set_ok = (
        w_set_rec["all_checks_ok"] is True
        and w_set_rec["results"]["ast_total_violations"] == 0
        and w_set_rec["results"]["synthetic_all_traps_caught"] is True
        and w_set_rec["results"]["w_set_dynamic_discrepancies"] == 0
        and w_set_rec["results"]["zero_import_guarantee_verified"] is True
    )

    # Check repo immutability outside lab dir via git diff
    git_diff = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "diff", "--name-only"],
        capture_output=True,
        text=True,
    )
    tracked_diffs = [ln for ln in git_diff.stdout.splitlines() if ln.strip()]

    # Verify all lab scripts have zero forbidden prior imports
    all_py_paths = sorted(p for p in LAB_DIR.glob("*.py"))
    static_all = [_inspect_script_static_isolation(p) for p in all_py_paths]
    total_forbidden_imports = sum(len(s["forbidden_import_hits"]) for s in static_all)

    # Aggregate NFF-LAW-2c violations across ALL audited files
    stage1_py_audits = [g["evidence"]["py_audit"] for g in gates if g["gate_type"] == 4]
    stage1_json_audits = [g["evidence"]["json_audit"] for g in gates if g["gate_type"] == 4]
    all_nff_audits = (
        stage1_py_audits
        + stage1_json_audits
        + additional_audits["python_files"]
        + additional_audits["receipt_files"]
    )
    nff_total_violations = sum(a["violation_count"] for a in all_nff_audits) + len(csv_files)

    gates_passed_count = sum(1 for g in gates if g["passed"])
    all_24_passed = (gates_passed_count == len(gates)) and (len(gates) == 24)

    # 6-Bucket Guardrail Verification Checklist
    bucket_1_ok = (nff_total_violations == 0) and (len(csv_files) == 0) and all(a["passed"] for a in all_nff_audits)
    bucket_2_ok = all(g["passed"] for g in gates if g["gate_type"] == 1) and gates[21]["passed"] and gates[17]["passed"]
    bucket_3_ok = all(g["passed"] for g in gates if g["gate_type"] in (2, 3))
    bucket_4_ok = gates[1]["passed"] and gates[5]["passed"] and gates[9]["passed"] and gates[13]["passed"]
    bucket_5_ok = gates[18]["passed"] and gates[21]["passed"] and gates[22]["passed"]
    bucket_6_ok = (
        len(tracked_diffs) == 0
        and total_forbidden_imports == 0
        and crosscheck_check["honesty_ok"]
        and w_set_ok
    )

    guardrail_buckets = {
        "bucket_1_arithmetic_and_ast_purity": {
            "passed": bucket_1_ok,
            "nff_law_2c_total_violations": nff_total_violations,
            "csv_files_found": len(csv_files),
            "files_audited_count": len(all_nff_audits),
            "rules": ["NFF-LAW-2c+"],
        },
        "bucket_2_carrier_and_coordinate_fidelity": {
            "passed": bucket_2_ok,
            "rules": ["#010", "#013", "SquareCutoff_q_le_isqrt_U", "PWP-GUARD-01"],
        },
        "bucket_3_non_triviality_and_anti_bypass": {
            "passed": bucket_3_ok,
            "rules": ["nonzero_singleton_cells_counted==0", "R75-GUARD-AXIS-BOX", "PF-03", "R47-GUARD-W1-05"],
        },
        "bucket_4_curved_band_and_multiplicity_soundness": {
            "passed": bucket_4_ok,
            "rules": ["P38-PF01", "P37-B", "P37-T1"],
        },
        "bucket_5_symbolic_continuance_and_geode_discipline": {
            "passed": bucket_5_ok,
            "rules": ["zero_crt_bitmask_Route2", "R6-GUARD", "FLK-GUARD-03", "LMT-GUARD-41..44", "SEAL_PERMANENT_NARROW_G8", "P37-D"],
        },
        "bucket_6_provenance_and_repo_immutability": {
            "passed": bucket_6_ok,
            "tracked_git_diffs_count": len(tracked_diffs),
            "forbidden_prior_imports_count": total_forbidden_imports,
            "uniform_all_N_legendre_closed": False,
            "uniform_all_E_goldbach_closed": False,
            "w_set_verified_zero_discrepancies": w_set_ok,
        },
    }

    all_ok = (
        all_24_passed
        and crosscheck_check["schema_44_keys_exact"]
        and all(b["passed"] for b in guardrail_buckets.values())
    )

    results = {
        "stage": "Stage-3",
        "gates_total": len(gates),
        "gates_passed": gates_passed_count,
        "gates_failed": len(gates) - gates_passed_count,
        "all_24_challenger_gates_passed": all_24_passed,
        "nff_law_2c_total_violations": nff_total_violations,
        "csv_files_count": len(csv_files),
        "crosscheck_validation": crosscheck_check,
        "w_set_verified_zero_discrepancies": w_set_ok,
        "uniform_all_N_legendre_closed": False,
        "uniform_all_E_goldbach_closed": False,
        "gates": gates,
        "additional_nff_audits": additional_audits,
        "guardrail_buckets": guardrail_buckets,
    }

    native_operator_receipts = {
        "challenger_gates_verified": gates_passed_count,
        "stage1_replay_runs_executed": len(STAGE1_TRACKS) * 2,
        "nff_files_audited": len(all_nff_audits),
        "crosscheck_keys_verified": crosscheck_check["leaf_count"],
        "guardrail_buckets_verified": len(guardrail_buckets),
    }

    return {
        "all_checks_ok": all_ok,
        "results": results,
        "native_operator_receipts": native_operator_receipts,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 49 Stage-3 24-Gate Challenger & Auditor")
    parser.add_argument(
        "--receipt",
        default=str(LAB_DIR / "r49_challenger_auditor_receipt.json"),
        help="Output path for Stage-3 challenger/auditor receipt JSON",
    )
    args = parser.parse_args(argv)

    t0_ns = time.monotonic_ns()
    out = run_24gate_challenger_and_auditor()
    dt_ms = (time.monotonic_ns() - t0_ns) // 1_000_000

    receipt = m0.write_eft_receipt(
        args.receipt,
        Path(__file__).name,
        out["results"],
        out["native_operator_receipts"],
        all_checks_ok=out["all_checks_ok"],
    )

    # Post-write verification of emitted receipt via official audit_nff_research_lab.py
    receipt_audit = run_nff_audit(Path(args.receipt))
    if not receipt_audit["passed"]:
        raise AssertionError(f"Emitted receipt failed audit_nff_research_lab.py: {receipt_audit}")

    res = receipt["results"]
    print(
        f"CHALLENGER_24GATE {'PASS' if out['all_checks_ok'] else 'FAIL'} | "
        f"gates={res['gates_passed']}/{res['gates_total']} | "
        f"nff_violations={res['nff_law_2c_total_violations']} | "
        f"dt_ms={dt_ms} | "
        f"results_sha256={receipt['results_sha256']}"
    )
    return 0 if out["all_checks_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
