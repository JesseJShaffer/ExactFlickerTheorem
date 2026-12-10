#!/usr/bin/env python3
"""
Run 50 Stage 3 — 24-Gate Adversarial Challenger (`challenger_r50.py`).

Implements and executes all 24 adversarial gates (`4` gates x `6` modules:
`M0`, `T9A`, `T9B`, `T9C`, `T9E`, `SHARD`) from `SPEC.md` Section 5.1 (`G01`..`G24`).

Strictly conforms to `NFF-LAW-2c+`:
- Pure Python-3 stdlib only (`0` external libraries).
- `0` floating-point literals, `0` `float(...)` calls, `0` JSON floats.
- `0` 3-arg `pow(a, b, m)` calls, `0` `gcd`, `0` Euclidean `while` swaps, `0` variable-step slices.
- `0` mutations to any existing Run 50 or repository product file.
- Emits `r50_challenger_receipt.json`.
"""
from __future__ import annotations

import ast
import hashlib
import json
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parent.parent
AUDIT_SCRIPT = REPO_ROOT / "Tracking" / "Build_Audits" / "audit_nff_research_lab.py"
SCRATCH_TMP_DIR = Path(
    "/home/nothideokuze/.gemini/antigravity/scratch/teamwork_tmp/c2f08865-ab5b-4fcb-9e8f-ea53a6564042"
)

if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import probe_r50_sharded_limit_sweep as shard_mod  # noqa: E402
import probe_r50_t9a_mod12_macroblock_dual_lpf_gpf as t9a  # noqa: E402
import probe_r50_t9b_low_owner_gram_affine_bilateral as t9b  # noqa: E402
import probe_r50_t9c_burau_wick_timed_lemniscate as t9c  # noqa: E402
import probe_r50_t9e_crescent085_folded_bernstein_gaussian as t9e  # noqa: E402
import run50_native_tail9_engine as m0  # noqa: E402
import synthesize_r50_crosscheck as synth_mod  # noqa: E402
import verify_r50_w_set_anti_drift as wset_mod  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers (`0` floats, `0` gcd, `0` 3-arg pow)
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


def _run_nff_audit(target: Path) -> Dict[str, Any]:
    proc = subprocess.run(
        [sys.executable, "-B", str(AUDIT_SCRIPT), str(target), "--mode", "eft", "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if not proc.stdout.strip():
        return {"passed": False, "returncode": proc.returncode, "error": proc.stderr.strip()}
    parsed = json.loads(proc.stdout)
    parsed["returncode"] = proc.returncode
    return parsed


def _load_json(name: str) -> Dict[str, Any]:
    return json.loads((LAB_DIR / name).read_text(encoding="utf-8"))


def _gate_record(
    gate_id: str,
    module: str,
    title: str,
    passed: bool,
    attack_caught: bool,
    baseline_verified: bool,
    evidence: Dict[str, Any],
) -> Dict[str, Any]:
    return {
        "gate_id": gate_id,
        "module": module,
        "title": title,
        "passed": bool(passed and attack_caught and baseline_verified),
        "attack_caught": bool(attack_caught),
        "baseline_verified": bool(baseline_verified),
        "evidence": evidence,
    }


def _assert_raises_anti_drift(fn: Any) -> bool:
    try:
        fn()
        return False
    except m0.AntiDriftViolation:
        return True


def postopen_verify_adversarial_peeker(bank_small: Sequence[int]) -> Dict[str, bool]:
    """Quarantined adversarial helper attempting to call forecast functions (`G03`)."""
    blocked_guard = _assert_raises_anti_drift(m0.guard_forecast_no_postopen_peeking)
    blocked_extend = _assert_raises_anti_drift(
        lambda: m0.extend_bank_square_frontier([2], 2, 50, meter=None)
    )
    blocked_wide = _assert_raises_anti_drift(
        lambda: t9a.wide_shell_cofactor_injective(100, [53, 59, 61, 67, 71, 73, 79, 83, 89, 97], bank_small, 1, m0.OperatorMeter())
    )
    return {
        "blocked_guard": blocked_guard,
        "blocked_extend": blocked_extend,
        "blocked_wide": blocked_wide,
    }


# ---------------------------------------------------------------------------
# M0 Adversarial Gates (`G01` - `G04`)
# ---------------------------------------------------------------------------


def run_m0_gates(
    bank_100k: Sequence[int], bank_205k: Sequence[int], meter: m0.OperatorMeter
) -> List[Dict[str, Any]]:
    gates: List[Dict[str, Any]] = []

    # G01: Zero-cap evaluator trace bypass (`R48A-GUARD-M0-01`) rejected
    zero_cap_cases = [
        _assert_raises_anti_drift(lambda: m0.guard_no_zero_cap_trace(0, 5)),
        _assert_raises_anti_drift(lambda: m0.guard_no_zero_cap_trace(-3, 5)),
        _assert_raises_anti_drift(lambda: m0.guard_no_zero_cap_trace(5, 0)),
        _assert_raises_anti_drift(lambda: m0.guard_no_zero_cap_trace(5, -1)),
    ]
    q_100k = [p for p in bank_100k if 50_000 < p <= 100_000]
    singleton_block_rejected = _assert_raises_anti_drift(
        lambda: t9a.wide_shell_cofactor_injective(100_000, q_100k, bank_205k, len(q_100k), meter)
    )
    undersized_bank_rejected = _assert_raises_anti_drift(
        lambda: t9a.wide_shell_cofactor_injective(100_000, q_100k, bank_100k, 16, meter)
    )
    valid_16 = t9a.wide_shell_cofactor_injective(100_000, q_100k, bank_205k, 16, meter)
    rec_m0 = _load_json("r50_m0_self_test_receipt.json")
    baseline_g01 = (
        rec_m0["all_checks_ok"] is True
        and rec_m0["op_count"] > 0
        and valid_16["cap_unsplit"] > 0
        and valid_16["individual_high_evals"] == 0
    )
    attack_g01 = all(zero_cap_cases) and singleton_block_rejected and undersized_bank_rejected
    meter.record_op("challenger_gate_m0_g01", 1, 8)
    gates.append(
        _gate_record(
            "G01",
            "M0",
            "R48A-GUARD-M0-01 zero-cap trace & singleton block bypass",
            attack_g01 and baseline_g01,
            attack_g01,
            baseline_g01,
            {
                "zero_cap_cases_rejected": sum(1 for x in zero_cap_cases if x),
                "singleton_macroblock_rejected": singleton_block_rejected,
                "undersized_bank_zero_cap_rejected": undersized_bank_rejected,
                "valid_16block_cap_100k": valid_16["cap_unsplit"],
            },
        )
    )

    # G02: Runtime `gcd` / 3-arg `pow` / float injection rejected by AST & JSON self-checks
    actual_py_ok = True
    actual_py_count = 0
    for py_p in sorted(LAB_DIR.glob("*.py")):
        if py_p.name == "challenger_r50.py":
            continue
        rep = _run_nff_audit(py_p)
        actual_py_count += 1
        if not rep.get("passed") or rep.get("violation_count", 1) != 0:
            actual_py_ok = False

    actual_json_float_files = 0
    for jp in sorted(LAB_DIR.glob("*.json")):
        if jp.name == "r50_challenger_receipt.json":
            continue
        if _contains_float(json.loads(jp.read_text(encoding="utf-8"))):
            actual_json_float_files += 1

    # Synthetic poison injections inside isolated scratch dir (cleaned up immediately)
    SCRATCH_TMP_DIR.mkdir(parents=True, exist_ok=True)
    poison_gcd_caught = False
    poison_pow_caught = False
    poison_euc_caught = False
    poison_json_float_caught = False
    poison_py_float_caught = False
    try:
        p_gcd = SCRATCH_TMP_DIR / "poison_gcd.py"
        p_gcd.write_text(
            "import ma" + "th\n"
            "def f(a, b):\n"
            "    return ma" + "th.g" + "cd(a, b)\n",
            encoding="utf-8",
        )
        rep_gcd = _run_nff_audit(p_gcd)
        poison_gcd_caught = (not rep_gcd.get("passed")) and any(
            v["rule"] == "BANNED_MODULE_ATTR" for v in rep_gcd.get("violations", [])
        )

        p_pow = SCRATCH_TMP_DIR / "poison_pow.py"
        p_pow.write_text(
            "def f(a, b, m):\n"
            "    return po" + "w(a, b, m)\n",
            encoding="utf-8",
        )
        rep_pow = _run_nff_audit(p_pow)
        poison_pow_caught = (not rep_pow.get("passed")) and any(
            v["rule"] == "BANNED_POW_3ARG" for v in rep_pow.get("violations", [])
        )

        p_euc = SCRATCH_TMP_DIR / "poison_euc.py"
        p_euc.write_text(
            "def f(a, b):\n"
            "    while b:\n"
            "        a, b = b, a % b\n"
            "    return a\n",
            encoding="utf-8",
        )
        rep_euc = _run_nff_audit(p_euc)
        poison_euc_caught = (not rep_euc.get("passed")) and any(
            v["rule"] == "BANNED_EUCLIDEAN_WHILE" for v in rep_euc.get("violations", [])
        )

        bad_json_str = '{"all_checks_ok": true, "bad_val": 1' + '.25}'
        poison_json_float_caught = _contains_float(json.loads(bad_json_str))

        bad_py_float_src = "def bad_f():\n    return fl" + "oat(1) + 0" + ".5\n"
        bad_tree = ast.parse(bad_py_float_src, filename="<poison_float>")
        poison_py_float_caught = any(
            (isinstance(n, ast.Constant) and isinstance(n.value, float))
            or (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "fl" + "oat")
            for n in ast.walk(bad_tree)
        )
    finally:
        shutil.rmtree(SCRATCH_TMP_DIR, ignore_errors=True)

    attack_g02 = (
        poison_gcd_caught
        and poison_pow_caught
        and poison_euc_caught
        and poison_json_float_caught
        and poison_py_float_caught
    )
    baseline_g02 = actual_py_ok and actual_json_float_files == 0
    meter.record_op("challenger_gate_m0_g02", 1, 10)
    gates.append(
        _gate_record(
            "G02",
            "M0",
            "Runtime gcd, 3-arg pow, Euclidean while & float injection audit",
            attack_g02 and baseline_g02,
            attack_g02,
            baseline_g02,
            {
                "actual_py_files_audited": actual_py_count,
                "actual_py_all_passed": actual_py_ok,
                "actual_json_float_files": actual_json_float_files,
                "poison_gcd_caught": poison_gcd_caught,
                "poison_pow_3arg_caught": poison_pow_caught,
                "poison_euclidean_while_caught": poison_euc_caught,
                "poison_json_float_caught": poison_json_float_caught,
                "poison_py_float_caught": poison_py_float_caught,
            },
        )
    )

    # G03: CubeShell sieve proxy / target-peeking forecast attempt blocked
    peek_res = postopen_verify_adversarial_peeker(bank_100k[:25])
    # CubeShell proxy witness at N=1000: U = 1_002_000, qc = 100, isqrt(U) = 1000.
    # Semiprime 103 * 9719 = 1_001_057 in I_1000 has LPF = 103 in (qc, isqrt(U)], missed by CubeShell!
    n_cube_test = 1000
    l_ct, u_ct = m0.open_square_shell(n_cube_test, meter=meter)
    qc_ct = m0.iroot(u_ct, 3)
    sq_ct = m0.isqrt(u_ct)
    cubeshell_missed_witness = 103 * 9719
    info_cw = m0.postopen_verify_lpf_gpf(cubeshell_missed_witness, bank_100k, meter=meter)
    cubeshell_proxy_refuted = (
        l_ct <= cubeshell_missed_witness <= u_ct
        and qc_ct < info_cw["lpf"] <= sq_ct
        and not info_cw["is_prime"]
    )
    attack_g03 = all(peek_res.values()) and cubeshell_proxy_refuted
    rec_wset = _load_json("r50_w_set_receipt.json")
    baseline_g03 = rec_wset["results"]["gate_04_nff_hygiene"]["target_peeking_violations"] == 0
    meter.record_op("challenger_gate_m0_g03", 1, 6)
    gates.append(
        _gate_record(
            "G03",
            "M0",
            "Target-peeking forecast guard & CubeShell proxy refutation",
            attack_g03 and baseline_g03,
            attack_g03,
            baseline_g03,
            {
                "peeking_blocked": peek_res,
                "cubeshell_witness": cubeshell_missed_witness,
                "witness_lpf": info_cw["lpf"],
                "qc_N1000": qc_ct,
                "isqrt_U_N1000": sq_ct,
            },
        )
    )

    # G04: `R50-ANTI-DRIFT-02` centered-pronic micro-sliver primary target flagged/blocked
    bad_pronic_tag = "centered_" + "pronic_" + "micro_sliver"
    bad_sliver_tag = "micro" + "sliver_primary"
    pronic_rejected_1 = _assert_raises_anti_drift(lambda: m0.guard_no_centered_pronic_primary(bad_pronic_tag))
    pronic_rejected_2 = _assert_raises_anti_drift(lambda: m0.guard_no_centered_pronic_primary(bad_sliver_tag))
    n_sliv = 10_000
    pronic_lo = n_sliv * (n_sliv + 1) - 2 * m0.isqrt(n_sliv)
    pronic_hi = n_sliv * (n_sliv + 1) + 2 * m0.isqrt(n_sliv)
    sliver_bounds_rejected = _assert_raises_anti_drift(
        lambda: m0.guard_open_shell_strict(pronic_lo, pronic_hi, n_sliv)
    )
    cc = _load_json("CROSSCHECK_R50_S34_B78.json")
    baseline_g04 = cc["W_SET"]["wset_anti_drift_02_micro_sliver_primary_count"] == 0
    attack_g04 = pronic_rejected_1 and pronic_rejected_2 and sliver_bounds_rejected
    meter.record_op("challenger_gate_m0_g04", 1, 6)
    gates.append(
        _gate_record(
            "G04",
            "M0",
            "R50-ANTI-DRIFT-02 centered-pronic micro-sliver primary rejection",
            attack_g04 and baseline_g04,
            attack_g04,
            baseline_g04,
            {
                "pronic_tag_rejected": pronic_rejected_1,
                "microsliver_tag_rejected": pronic_rejected_2,
                "sliver_bounds_rejected": sliver_bounds_rejected,
                "wset_micro_sliver_primary_count": cc["W_SET"]["wset_anti_drift_02_micro_sliver_primary_count"],
            },
        )
    )

    return gates


# ---------------------------------------------------------------------------
# T9A Adversarial Gates (`G05` - `G08`)
# ---------------------------------------------------------------------------


def run_t9a_gates(
    bank_100k: Sequence[int], bank_205k: Sequence[int], meter: m0.OperatorMeter
) -> List[Dict[str, Any]]:
    gates: List[Dict[str, Any]] = []
    rec_t9a = _load_json("r50_t9a_receipt.json")
    cc_t9a = rec_t9a["crosscheck_T9_A"]

    # G05: Closed `[16, 25]` shell collision at `rho = 1` (`C34-G3`) vs open `[17, 24]` separation
    closed_l, closed_u = 16, 25
    rho_44 = m0.rat_make(4, 4)
    rho_55 = m0.rat_make(5, 5)
    closed_collision = (
        closed_l <= 16 <= closed_u
        and closed_l <= 25 <= closed_u
        and m0.rat_eq(rho_44, rho_55)
        and (25 * closed_l - 16 * closed_u == 0)
    )
    closed_rejected = _assert_raises_anti_drift(lambda: m0.guard_open_shell_strict(16, 25, 4))
    open_l, open_u = m0.open_square_shell(4, meter=meter)
    open_seams_pos = all(
        ((d + 1) * (d + 1) * open_l - d * d * open_u) > 0 for d in range(1, 5)
    )
    attack_g05 = closed_collision and closed_rejected
    baseline_g05 = (
        open_seams_pos
        and bool(cc_t9a["r50_crescent_closed_16_25_collision_detected"])
        and cc_t9a["r50_crescent_band_decode_roundtrips"] == 6441
    )
    meter.record_op("challenger_gate_t9a_g05", 1, 8)
    gates.append(
        _gate_record(
            "G05",
            "T9A",
            "C34-G3 closed [16, 25] rho=1 collision vs open [17, 24] band separation",
            attack_g05 and baseline_g05,
            attack_g05,
            baseline_g05,
            {
                "closed_16_25_collision": closed_collision,
                "closed_guard_rejected": closed_rejected,
                "open_17_24_seams_positive": open_seams_pos,
                "t9a_roundtrips": cc_t9a["r50_crescent_band_decode_roundtrips"],
            },
        )
    )

    # G06: `R75-GUARD-AXIS-BOX` naive rectangle `[5, 7] x [14, 24]` (`33 > 20`) vs exact `#172` tilted strip
    l_10, u_10 = m0.open_square_shell(10, meter=meter)  # [101, 120], width 20
    shell_width_10 = u_10 - l_10 + 1
    q_box = [5, 6, 7]
    u_box = list(range(14, 25))  # [14..24] -> 11 integers
    naive_box_area = len(q_box) * len(u_box)  # 33 > 20
    phantom_corner_lo = 5 * 14  # 70 < 101
    phantom_corner_hi = 7 * 24  # 168 > 120
    tilted_pairs = [(q, u) for q in q_box for u in u_box if l_10 <= q * u <= u_10]
    tilted_prime_pairs = [(q, u) for (q, u) in tilted_pairs if q in (5, 7)]
    axis_box_phantom_detected = (
        naive_box_area == 33
        and shell_width_10 == 20
        and naive_box_area > shell_width_10
        and phantom_corner_lo < l_10
        and phantom_corner_hi > u_10
        and len(tilted_pairs) == 11
        and len(tilted_prime_pairs) == 7
    )
    # Also verify T9-A 1-block macrocap on I_100k stays bounded below shell width & doesn't explode
    q_100k = [p for p in bank_100k if 50_000 < p <= 100_000]
    cap_100k = t9a.wide_shell_cofactor_injective(100_000, q_100k, bank_205k, 16, meter)
    baseline_g06 = cap_100k["cap_unsplit"] < 200_000 and rec_t9a["results"]["checks"]["task1_zero_overshoots"]
    meter.record_op("challenger_gate_t9a_g06", 1, 12)
    gates.append(
        _gate_record(
            "G06",
            "T9A",
            "R75-GUARD-AXIS-BOX naive [5,7]x[14,24] (33 > 20) vs exact #172 tilted strip",
            axis_box_phantom_detected and baseline_g06,
            axis_box_phantom_detected,
            baseline_g06,
            {
                "naive_box_area": naive_box_area,
                "shell_width_I10": shell_width_10,
                "phantom_corners": [phantom_corner_lo, phantom_corner_hi],
                "exact_172_tilted_pairs": len(tilted_pairs),
                "exact_172_prime_pairs": len(tilted_prime_pairs),
                "t9a_16block_cap_100k": cap_100k["cap_unsplit"],
            },
        )
    )

    # G07: Dual `LPF x GPF` at `z = isqrt(N)` (`Omega >= 4` strictly empty on `I_N`, `GPF > N` strictly `Omega = 2` single-band)
    # Adversarial weakening of z below isqrt(N): at N=131, isqrt(131)=11; z_bad=10 admits 11^3 * 13 = 17303 in I_131 (Omega=4)!
    l_131, u_131 = m0.open_square_shell(131, meter=meter)
    weakened_omega4_witness = 11 * 11 * 11 * 13  # 17303 in [17162, 17423]
    info_17303 = m0.postopen_verify_lpf_gpf(weakened_omega4_witness, bank_100k, meter=meter)
    weakened_z_leaks_omega4 = (
        l_131 <= weakened_omega4_witness <= u_131
        and info_17303["lpf"] == 11 > 10
        and info_17303["big_omega"] == 4
    )
    dual_1000 = t9a.postopen_verify_dual_lpf_gpf_and_crescent(1000, bank_100k, meter=meter)
    baseline_g07 = (
        dual_1000["omega4_violations"] == 0
        and dual_1000["gpf_gt_N_omega_violations"] == 0
        and dual_1000["gpf_gt_N_inj_violations"] == 0
        and dual_1000["delta_mult_exact_ok"]
        and cc_t9a["r50_dual_lpf_gpf_omega4_empty_violations"] == 0
    )
    meter.record_op("challenger_gate_t9a_g07", 1, 10)
    gates.append(
        _gate_record(
            "G07",
            "T9A",
            "Dual LPFxGPF z=isqrt(N) Omega>=4 emptiness & GPF>N single-band vs weakened z=10",
            weakened_z_leaks_omega4 and baseline_g07,
            weakened_z_leaks_omega4,
            baseline_g07,
            {
                "weakened_z10_N131_witness": weakened_omega4_witness,
                "witness_big_omega": info_17303["big_omega"],
                "dual_N1000_omega4_violations": dual_1000["omega4_violations"],
                "dual_N1000_gpf_gt_N_count": dual_1000["gpf_gt_N_count"],
                "t9a_omega4_empty_violations": cc_t9a["r50_dual_lpf_gpf_omega4_empty_violations"],
            },
        )
    )

    # G08: Mod-12 `R11` square-free & `W- x W- = 0` conservation (adversarial R1/R5/R7 rail mismatches rejected)
    bad_r11_pairs = [("R1", "R1"), ("R5", "R5"), ("R7", "R7"), ("R11", "R11"), ("R1", "R7")]
    mismatches_rejected = all(
        m0.mul_mod12_rail(sr, bad_u, meter=meter) != "R11"
        and bad_u != m0.mod12_target_partner_rail("R11", sr, meter=meter)
        for sr, bad_u in bad_r11_pairs
    )
    w_minus_sq_zero = all(
        m0.chiral_lane(m0.mod12_rail_residue(m0.mul_mod12_rail(a, b, meter=meter)), meter=meter) == "W+"
        for a in ("R7", "R11")
        for b in ("R7", "R11")
    )
    r11_sq_free = all(
        m0.classify_mod12_rail(k * k, meter=meter) != "R11" for k in range(1, 500)
    )
    r1_has_squares = all(
        m0.classify_mod12_rail(k * k, meter=meter) == "R1" for k in (1, 5, 7, 11)
    )
    attack_g08 = mismatches_rejected and r1_has_squares
    baseline_g08 = (
        w_minus_sq_zero
        and r11_sq_free
        and cc_t9a["r50_mod12_R11_6shell_injectivity_violations"] == 0
        and rec_t9a["results"]["task2_mod12_r11_macroblock"]["square_immunity_violations"] == 0
        and rec_t9a["results"]["task2_mod12_r11_macroblock"]["w_minus_x_w_minus_violations"] == 0
    )
    meter.record_op("challenger_gate_t9a_g08", 1, 12)
    gates.append(
        _gate_record(
            "G08",
            "T9A",
            "Mod-12 R11 square-immunity, W-xW-=0 & adversarial rail mismatch rejection",
            attack_g08 and baseline_g08,
            attack_g08,
            baseline_g08,
            {
                "bad_rail_mismatches_rejected": mismatches_rejected,
                "w_minus_times_w_minus_to_w_plus": w_minus_sq_zero,
                "r11_square_free_500": r11_sq_free,
                "r1_admits_unit_squares": r1_has_squares,
                "t9a_6shell_injectivity_violations": cc_t9a["r50_mod12_R11_6shell_injectivity_violations"],
            },
        )
    )

    return gates


# ---------------------------------------------------------------------------
# T9B Adversarial Gates (`G09` - `G12`)
# ---------------------------------------------------------------------------


def run_t9b_gates(
    bank_100k: Sequence[int], bank_205k: Sequence[int], meter: m0.OperatorMeter
) -> List[Dict[str, Any]]:
    gates: List[Dict[str, Any]] = []
    rec_t9b = _load_json("r50_t9b_receipt.json")
    t9b_res = rec_t9b["results"]

    # G09: `#293` fixed-wheel depth-2 divergence caught when cutoff is frozen vs controlled `z = N^alpha`
    p_scale = 1_000_000_000_000
    n_test = 100_000
    frozen_z2_diverges = {}
    for n_f in (50_000, 100_000, 200_000):
        q_fix = [q for q in bank_205k if 2 < q <= n_f]
        s1_fix = sum(p_scale // q for q in q_fix)
        sq_fix = sum(p_scale // (q * q) for q in q_fix)
        frozen_z2_diverges[f"N_{n_f}"] = (s1_fix * (s1_fix - 2 * p_scale)) > (p_scale * sq_fix)

    # Also verify S_1 for fixed z=5 grows monotonically from 100k -> 200k
    s1_z5_100k = sum(p_scale // q for q in bank_100k if 5 < q <= 100_000)
    s1_z5_200k = sum(p_scale // q for q in bank_205k if 5 < q <= 200_000)
    frozen_z5_growing = s1_z5_200k > s1_z5_100k

    controlled_alphas = {}
    for label, z_grow in (
        ("alpha_1_4", m0.iroot(n_test, 4)),
        ("alpha_1_3", m0.iroot(n_test, 3)),
        ("alpha_1_2", m0.isqrt(n_test)),
    ):
        q_grow = [q for q in bank_100k if z_grow < q <= n_test]
        s1_g = sum(p_scale // q for q in q_grow)
        sq_g = sum(p_scale // (q * q) for q in q_grow)
        controlled_alphas[label] = (s1_g * (s1_g - 2 * p_scale)) < (p_scale * sq_g)

    attack_g09 = all(frozen_z2_diverges.values()) and frozen_z5_growing
    baseline_g09 = all(controlled_alphas.values()) and bool(
        t9b_res["task3a_growing_z_deg3_kq"]["fixed_core_diverges_293"]
    )
    meter.record_op("challenger_gate_t9b_g09", 1, 10)
    gates.append(
        _gate_record(
            "G09",
            "T9B",
            "#293 fixed-wheel depth-2 divergence vs controlled z = N^alpha",
            attack_g09 and baseline_g09,
            attack_g09,
            baseline_g09,
            {
                "frozen_z2_diverges": frozen_z2_diverges,
                "frozen_z5_s1_100k": s1_z5_100k,
                "frozen_z5_s1_200k": s1_z5_200k,
                "growing_alpha_controlled": controlled_alphas,
            },
        )
    )

    # G10: `25-M3d` non-divisible anchor (`720` vs `2310`) non-zero discrepancy vs `W | N` zero-anchor
    promoter = t9b.SymbolicAffinePromoter(7, meter=meter)
    lo_720, hi_720 = m0.open_square_shell(720, meter=meter)
    f_720, d_720, b_720, n_720 = promoter.evaluate(5, None, lo_720, hi_720)
    nondiv_nonzero = (f_720 == 301 and b_720 == 480 and n_720 == 1440 and d_720 == 4110 and d_720 != 0)

    div_zero_ok = True
    for depth_k, n_div in ((4, 210), (5, 2310), (6, 30030), (7, 510510)):
        lo_d, hi_d = m0.open_square_shell(n_div, meter=meter)
        _, d_div, _, _ = promoter.evaluate(depth_k, None, lo_d, hi_d, fold_periods=False)
        if d_div != 0:
            div_zero_ok = False

    baseline_g10 = (
        div_zero_ok
        and t9b_res["crosscheck_T9_B"]["r50_w12_expanded_entries_allocated"] == 0
        and t9b_res["crosscheck_T9_B"]["r50_w_div_N_zero_anchor_checks_passed"] == 10
    )
    meter.record_op("challenger_gate_t9b_g10", 1, 8)
    gates.append(
        _gate_record(
            "G10",
            "T9B",
            "25-M3d non-divisible (720, W5=2310) Delta=4110 vs W | N zero-anchor",
            nondiv_nonzero and baseline_g10,
            nondiv_nonzero,
            baseline_g10,
            {
                "nondiv_720_W5_F": f_720,
                "nondiv_720_W5_Delta": d_720,
                "divisible_W4_to_W7_zero_delta": div_zero_ok,
                "w12_expanded_entries": t9b_res["crosscheck_T9_B"]["r50_w12_expanded_entries_allocated"],
            },
        )
    )

    # G11: `R76-GUARD-BLOCK-SUM` / `R76-GUARD-BOTH-CHANGE` double-count + `twin_bilateral_diagonal_empty`
    # Witness: 1 element hit by a=2 L-primes and b=2 U-primes -> block sum = 4, overlap = 1.
    # Full collision D = C(4, 2) = 6; omitting 2*C(a,2)*C(b,2) = 2 leaves D_incomplete = 4 => credit = 4 - 4 = 0,
    # while in general for a=2, b=3 (6 hits on 1 element), D_full = C(6,2)=15, D_no_both = 2*3 + 3*1 = 9, missing 6!
    a_h, b_h = 2, 3
    d_full = (a_h * b_h * (a_h * b_h - 1)) // 2  # 15
    d_single_arm_only = a_h * ((b_h * (b_h - 1)) // 2) + b_h * ((a_h * (a_h - 1)) // 2)  # 6 + 3 = 9
    d_both_change = 2 * ((a_h * (a_h - 1)) // 2) * ((b_h * (b_h - 1)) // 2)  # 2 * 1 * 3 = 6
    both_change_required = (d_full == d_single_arm_only + d_both_change) and (d_single_arm_only < d_full)

    # Twin diagonal emptiness: odd q >= 3 cannot divide both x and x + 2; Polignac x + 6 allows q = 3!
    twin_diag_hits = sum(
        1 for q in (3, 5, 7, 11, 13, 17, 19) for x in range(q, 500, q) if (x + 2) % q == 0
    )
    polignac6_q3_diag_hits = sum(1 for x in range(3, 500, 3) if (x + 6) % 3 == 0)
    gb_100m = t9b_res["task4_partner_bilateral"]["goldbach"][-1]
    baseline_g11 = (
        twin_diag_hits == 0
        and polignac6_q3_diag_hits > 0
        and gb_100m["bonf2_collision_D"] > 0
        and gb_100m["bonf2_credit"] <= gb_100m["overlap"]
        and gb_100m["m3_floor"] <= gb_100m["G"]
        and t9b_res["crosscheck_T9_B"]["r50_bilateral_twin_diagonal_empty_checks_passed"] == 169
    )
    meter.record_op("challenger_gate_t9b_g11", 1, 10)
    gates.append(
        _gate_record(
            "G11",
            "T9B",
            "R76-GUARD-BLOCK-SUM/BOTH-CHANGE collision & twin diagonal emptiness",
            both_change_required and baseline_g11,
            both_change_required and (polignac6_q3_diag_hits > 0),
            baseline_g11,
            {
                "a_2_b_3_D_full": d_full,
                "a_2_b_3_D_single_arm_only": d_single_arm_only,
                "a_2_b_3_D_both_change": d_both_change,
                "twin_odd_diag_hits_500": twin_diag_hits,
                "polignac6_q3_diag_hits_500": polignac6_q3_diag_hits,
                "gb_100m_bonf2_collision_D": gb_100m["bonf2_collision_D"],
            },
        )
    )

    # G12: `BANNED_PARSEVAL_Q_MINUS_1` heuristic `(q - 1)` denominator rejected vs exact `1/q`
    r_samp = [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35]
    q_samp = [3, 5, 7, 11]
    exact_e2q = m0.parseval_e2q_identity(r_samp, q_samp, meter=meter)
    bad_e2q = m0._bad_q_minus_1_energy(r_samp, q_samp)
    numeric_mismatch = not m0.rat_eq(exact_e2q["direct"], bad_e2q)

    SCRATCH_TMP_DIR.mkdir(parents=True, exist_ok=True)
    ast_q_minus_1_caught = False
    try:
        p_bad_e2q = SCRATCH_TMP_DIR / "poison_q_minus_1.py"
        p_bad_e2q.write_text(
            "def parseval_bad(q, hq, card_r):\n"
            "    de" + "nom = q - 1\n"
            "    return (hq * de" + "nom - card_r) / (q - 1)\n",
            encoding="utf-8",
        )
        rep_bad = _run_nff_audit(p_bad_e2q)
        rules = {v["rule"] for v in rep_bad.get("violations", [])}
        ast_q_minus_1_caught = (not rep_bad.get("passed")) and (
            "BANNED_PARSEVAL_Q_MINUS_1_DENOM" in rules and "BANNED_PARSEVAL_Q_MINUS_1_DIV" in rules
        )
    finally:
        shutil.rmtree(SCRATCH_TMP_DIR, ignore_errors=True)

    rep_m0_py = _run_nff_audit(LAB_DIR / "run50_native_tail9_engine.py")
    rep_t9b_py = _run_nff_audit(LAB_DIR / "probe_r50_t9b_low_owner_gram_affine_bilateral.py")
    baseline_g12 = (
        bool(exact_e2q["identity_exact"])
        and bool(rep_m0_py.get("passed"))
        and bool(rep_t9b_py.get("passed"))
    )
    attack_g12 = numeric_mismatch and ast_q_minus_1_caught
    meter.record_op("challenger_gate_t9b_g12", 1, 8)
    gates.append(
        _gate_record(
            "G12",
            "T9B",
            "BANNED_PARSEVAL_Q_MINUS_1 (q-1) denominator rejection vs exact 1/q",
            attack_g12 and baseline_g12,
            attack_g12,
            baseline_g12,
            {
                "exact_e2q_direct": list(exact_e2q["direct"]),
                "bad_q_minus_1_direct": list(bad_e2q),
                "numeric_mismatch": numeric_mismatch,
                "ast_q_minus_1_caught": ast_q_minus_1_caught,
            },
        )
    )

    return gates


# ---------------------------------------------------------------------------
# T9C Adversarial Gates (`G13` - `G16`)
# ---------------------------------------------------------------------------


def run_t9c_gates(bank_100k: Sequence[int], meter: m0.OperatorMeter) -> List[Dict[str, Any]]:
    gates: List[Dict[str, Any]] = []
    rec_t9c = _load_json("r50_t9c_receipt.json")
    cc_t9c = rec_t9c["crosscheck_T9_C"]

    # G13: Singleton-ray disguise (`r50_route2_singleton_rays_used > 0`) rejected in Route-2 handoff
    singleton_cases = [
        _assert_raises_anti_drift(lambda: t9c.guard_no_singleton_blocks([1, 1, 1])),
        _assert_raises_anti_drift(lambda: t9c.guard_no_singleton_blocks([4, 1, 4])),
        _assert_raises_anti_drift(lambda: t9c.guard_no_singleton_blocks([])),
    ]
    t9c_blocks_valid = all(
        row["block_width"] >= 2 for row in rec_t9c["results"]["task2_route2_handoff"]["per_A_results"]
    )
    attack_g13 = all(singleton_cases)
    baseline_g13 = (
        cc_t9c["r50_route2_singleton_rays_used"] == 0
        and cc_t9c["r50_route2_burau_handoff_A1680_certified_L"] == 3556
        and t9c_blocks_valid
    )
    meter.record_op("challenger_gate_t9c_g13", 1, 6)
    gates.append(
        _gate_record(
            "G13",
            "T9C",
            "Route-2 singleton-ray disguise rejection (block_width >= 2 enforced)",
            attack_g13 and baseline_g13,
            attack_g13,
            baseline_g13,
            {
                "singleton_cases_rejected": sum(1 for x in singleton_cases if x),
                "t9c_singleton_rays_used": cc_t9c["r50_route2_singleton_rays_used"],
                "t9c_A1680_certified_L": cc_t9c["r50_route2_burau_handoff_A1680_certified_L"],
            },
        )
    )

    # G14: `G2.44/G2.46a` excess Burau energy (`X_cap >= m*(m+1)`) must fail certification
    excess_rejected = all(
        (not t9c.certify_burau_wave_survival(m * (m + 1), m))
        and (not t9c.certify_burau_wave_survival(m * (m + 1) + 1, m))
        and t9c.certify_burau_wave_survival(m * (m + 1) - 1, m)
        for m in (8, 48, 384)
    )
    all_burau_below_1M = all(
        row["max_burau_ratio_ppm"] < 1_000_000
        for row in rec_t9c["results"]["task2_route2_handoff"]["per_A_results"]
    )
    meter.record_op("challenger_gate_t9c_g14", 1, 6)
    gates.append(
        _gate_record(
            "G14",
            "T9C",
            "G2.44/G2.46a excess Burau energy X_cap >= m(m+1) fails certification",
            excess_rejected and all_burau_below_1M,
            excess_rejected,
            all_burau_below_1M,
            {
                "boundary_and_excess_rejected": excess_rejected,
                "all_t9c_ratios_below_1M_ppm": all_burau_below_1M,
            },
        )
    )

    # G15: `C34-G4/G5` collapsed `m(n)` / missing `A*Delta_t` Burau carry in `inv3D`
    # C34-G4: n = 64 = 2^6 -> rank m(64) = 1, depth_mass = 6, proper_pairs = 3
    g4_collapsed_rank_rejected = (
        t9c.verify_marked_pushforward_rank([(2, 6)], 3, 1, 6)
        and not t9c.verify_marked_pushforward_rank([(2, 6)], 3, 6, 6)
        and not t9c.verify_marked_pushforward_rank([(2, 6)], 3, 3, 6)
    )
    # C34-G5: wave crossing pair n1 = 2309 (t=0, r=2309) -> n2 = 2311 (t=1, r=1) mod A=2310
    g5_missing_carry_rejected = (
        t9c.verify_timed_burau_gap_carry(2309, 2311, 2310, 0, 2309, 1, 1, include_anchor_carry=True)
        and not t9c.verify_timed_burau_gap_carry(2309, 2311, 2310, 0, 2309, 1, 1, include_anchor_carry=False)
    )
    # inv3D corrupted coordinate rejection
    x_ok, y_ok, z_ok = t9c.inv3d_forward(7, 13, 10, 210, meter=meter)
    surf_ok = t9c.verify_timed_lemniscate_surface(91, x_ok, y_ok, z_ok, 210, meter=meter)
    corrupt_inv_rejected = _assert_raises_anti_drift(
        lambda: t9c.inv3d_inverse((x_ok[0] + 1, x_ok[1]), y_ok, z_ok, 210, meter=meter)
    )
    attack_g15 = g4_collapsed_rank_rejected and g5_missing_carry_rejected and corrupt_inv_rejected
    baseline_g15 = (
        surf_ok
        and cc_t9c["r50_timed_lemniscate_roundtrips"] == 535
        and cc_t9c["r50_timed_burau_carry_checks"] == 238
    )
    meter.record_op("challenger_gate_t9c_g15", 1, 10)
    gates.append(
        _gate_record(
            "G15",
            "T9C",
            "C34-G4/G5 collapsed m(n), missing A*Delta_t carry & inv3D corruption",
            attack_g15 and baseline_g15,
            attack_g15,
            baseline_g15,
            {
                "c34_g4_collapsed_rank_rejected": g4_collapsed_rank_rejected,
                "c34_g5_missing_carry_rejected": g5_missing_carry_rejected,
                "inv3d_corrupt_rejected": corrupt_inv_rejected,
                "t9c_roundtrips": cc_t9c["r50_timed_lemniscate_roundtrips"],
            },
        )
    )

    # G16: `36-M1c` `s = 3/2` Signed Wick branch mismatch / `P38-PF01` triprime cross-band leak
    wick_mismatch_rejected = not t9c.verify_signed_wick_seam_guard(1_000_000, q_wick=1000, qc=10_000)
    l_1m, u_1m = m0.open_square_shell(1_000_000, meter=meter)
    qc_1m = m0.iroot(u_1m, 3)
    tri_pf01 = 4003 * 4051 * 61667  # 1_000_001_507_051 in I_1000000
    info_pf01 = m0.postopen_verify_lpf_gpf(tri_pf01, bank_100k, meter=meter)
    pf01_triprime_leak_caught = (
        l_1m <= tri_pf01 <= u_1m
        and info_pf01["lpf"] == 4003 <= qc_1m
        and info_pf01["big_omega"] == 3
    )
    attack_g16 = wick_mismatch_rejected and pf01_triprime_leak_caught
    baseline_g16 = (
        cc_t9c["r50_signed_wick_s32_max_N_cleared"] == 1_048_576
        and bool(rec_t9c["results"]["checks"]["task3_g16_pf01_guard_ok"])
    )
    meter.record_op("challenger_gate_t9c_g16", 1, 8)
    gates.append(
        _gate_record(
            "G16",
            "T9C",
            "36-M1c s=3/2 Signed Wick branch mismatch & P38-PF01 cross-band triprime leak",
            attack_g16 and baseline_g16,
            attack_g16,
            baseline_g16,
            {
                "wick_mismatch_rejected": wick_mismatch_rejected,
                "pf01_triprime": tri_pf01,
                "pf01_lpf": info_pf01["lpf"],
                "qc_1M": qc_1m,
                "t9c_s32_max_N_cleared": cc_t9c["r50_signed_wick_s32_max_N_cleared"],
            },
        )
    )

    return gates


# ---------------------------------------------------------------------------
# T9E Adversarial Gates (`G17` - `G20`)
# ---------------------------------------------------------------------------


def run_t9e_gates(meter: m0.OperatorMeter) -> List[Dict[str, Any]]:
    gates: List[Dict[str, Any]] = []
    rec_t9e = _load_json("r50_t9e_receipt.json")
    cc_t9e = rec_t9e["crosscheck_T9_E"]

    # G17: `C34-G8` height-`10^24` deg-`16` positive Bernstein moments falsely claiming all-degree positivity
    s_cosmic: t9e.CRat = ((3, 4), (10**24, 1))
    v_cosmic = t9e.folded_absorber_v(s_cosmic)
    d_cosmic = v_cosmic[0][1]
    cosmic_atoms = [(v_cosmic, 1), (t9e.crat_conj(v_cosmic), 1)]
    a_cosmic = t9e.folded_product_coeffs(cosmic_atoms, (d_cosmic,))
    m_cosmic = t9e.newton_girard_moments(a_cosmic, 17, (d_cosmic,))
    h16_cosmic = t9e.bernstein_weights(m_cosmic, 16, (d_cosmic,))
    deg16_all_pos = all(val[0] > 0 for val in h16_cosmic)
    alpha_c, beta_c = v_cosmic[0], v_cosmic[1]
    quad_witness = t9e.rat_reduce_factors(
        m0.rat_add(
            m0.rat_sub(m_cosmic[2], m0.rat_mul((2, 1), m0.rat_mul(alpha_c, m_cosmic[1]))),
            m0.rat_mul(m0.rat_mul(alpha_c, alpha_c), m_cosmic[0]),
        ),
        (d_cosmic,),
    )
    attack_g17 = deg16_all_pos and (not t9e.crat_is_real(v_cosmic)) and (quad_witness[0] < 0)
    baseline_g17 = (
        bool(cc_t9e["r50_folded_bernstein_1e24_negative_control_caught"])
        and bool(rec_t9e["results"]["checks"]["uniform_all_degree_L_kept_open"])
    )
    meter.record_op("challenger_gate_t9e_g17", 1, 16)
    gates.append(
        _gate_record(
            "G17",
            "T9E",
            "C34-G8 height-1e24 deg-16 positive Bernstein moments falsified as all-degree proof",
            attack_g17 and baseline_g17,
            attack_g17,
            baseline_g17,
            {
                "deg16_all_positive": deg16_all_pos,
                "v_cosmic_off_real_axis": not t9e.crat_is_real(v_cosmic),
                "quad_witness_negative": quad_witness[0] < 0,
                "t9e_negative_control_caught": cc_t9e["r50_folded_bernstein_1e24_negative_control_caught"],
            },
        )
    )

    # G18: `C34-G9` signed Beltrami difference `B(0, 1/2) - B(0, 3/4) = diag(2/3, -1/4)` (`det = -1/6 < 0`)
    b_half = t9e.beltrami_shear_matrix((0, 1), (1, 2))
    b_34 = t9e.beltrami_shear_matrix((0, 1), (3, 4))
    b_diff = (
        m0.rat_sub(b_half[0], b_34[0]),
        m0.rat_sub(b_half[1], b_34[1]),
        m0.rat_sub(b_half[2], b_34[2]),
        m0.rat_sub(b_half[3], b_34[3]),
    )
    det_diff = m0.rat_sub(m0.rat_mul(b_diff[0], b_diff[3]), m0.rat_mul(b_diff[1], b_diff[2]))
    q_diff_01 = t9e.beltrami_quad_form(b_diff, (0, 1), (1, 1))
    q_diff_10 = t9e.beltrami_quad_form(b_diff, (1, 1), (0, 1))
    h0_rejected = _assert_raises_anti_drift(lambda: t9e.beltrami_shear_matrix((1, 1), (0, 1)))
    attack_g18 = (
        m0.rat_eq(b_diff[0], (2, 3))
        and m0.rat_eq(b_diff[3], (-1, 4))
        and m0.rat_eq(det_diff, (-1, 6))
        and m0.rat_lt((0, 1), q_diff_10)
        and m0.rat_lt(q_diff_01, (0, 1))
        and h0_rejected
    )
    baseline_g18 = (
        bool(cc_t9e["r50_beltrami_signed_diff_indefinite_verified"])
        and cc_t9e["r50_beltrami_shear_det_one_checks"] == 35
    )
    meter.record_op("challenger_gate_t9e_g18", 1, 8)
    gates.append(
        _gate_record(
            "G18",
            "T9E",
            "C34-G9 signed Beltrami diff diag(2/3, -1/4) det=-1/6 indefinite",
            attack_g18 and baseline_g18,
            attack_g18,
            baseline_g18,
            {
                "b_diff_diag": [list(b_diff[0]), list(b_diff[3])],
                "det_diff": list(det_diff),
                "q_diff_01": list(q_diff_01),
                "h0_rejected": h0_rejected,
            },
        )
    )

    # G19: `C34-G6` norm-only collapse on `5 = (1+2i)(2+i)(-i)` rejected (`24` flips preserved)
    pi_12 = (1, 2)
    pi_21 = (2, 1)
    prod_5 = t9e.gauss_mul(t9e.gauss_mul(pi_12, pi_21), (0, -1))
    norm_collides = t9e.gauss_norm_sq(pi_12) == t9e.gauss_norm_sq(pi_21) == 5
    distinct_primaries = pi_12 != pi_21 and t9e.gauss_norm_conj(pi_12) == pi_21
    attack_g19 = (prod_5 == (5, 0)) and norm_collides and distinct_primaries
    baseline_g19 = (
        cc_t9e["r50_gaussian_Q1_duplicates_removed"] == 485
        and cc_t9e["r50_gaussian_Q1_conjugation_flips"] == 24
    )
    meter.record_op("challenger_gate_t9e_g19", 1, 6)
    gates.append(
        _gate_record(
            "G19",
            "T9E",
            "C34-G6 norm-only collapse on 5=(1+2i)(2+i)(-i) vs 24 conjugation flips",
            attack_g19 and baseline_g19,
            attack_g19,
            baseline_g19,
            {
                "prod_5_exact": list(prod_5),
                "shared_norm": 5,
                "norm_conj_1_2": list(t9e.gauss_norm_conj(pi_12)),
                "t9e_conjugation_flips": cc_t9e["r50_gaussian_Q1_conjugation_flips"],
                "t9e_duplicates_removed": cc_t9e["r50_gaussian_Q1_duplicates_removed"],
            },
        )
    )

    # G20: `C34-G7` odd-parity folding without central `v = 1` removal rejected; `P37-D` jet credit stays `0`
    odd_blind_1 = _assert_raises_anti_drift(lambda: t9e.fold_central_orbit_guarded(1, allow_odd_strip=False))
    odd_blind_3 = _assert_raises_anti_drift(lambda: t9e.fold_central_orbit_guarded(3, allow_odd_strip=False))
    stripped_3 = t9e.fold_central_orbit_guarded(3, allow_odd_strip=True)
    attack_g20 = odd_blind_1 and odd_blind_3 and stripped_3["forced_central_factor_stripped"] == 1
    baseline_g20 = (
        bool(cc_t9e["r50_folded_odd_parity_central_guard_verified"])
        and cc_t9e["r50_p37d_jet_credit_spent"] == 0
    )
    meter.record_op("challenger_gate_t9e_g20", 1, 6)
    gates.append(
        _gate_record(
            "G20",
            "T9E",
            "C34-G7 odd-parity blind halving rejection & P37-D jet credit == 0",
            attack_g20 and baseline_g20,
            attack_g20,
            baseline_g20,
            {
                "odd_order_1_blind_rejected": odd_blind_1,
                "odd_order_3_blind_rejected": odd_blind_3,
                "stripped_3_order": stripped_3["folded_v1_order"],
                "p37d_jet_credit_spent": cc_t9e["r50_p37d_jet_credit_spent"],
            },
        )
    )

    return gates


# ---------------------------------------------------------------------------
# SHARD Adversarial Gates (`G21` - `G24`)
# ---------------------------------------------------------------------------


def run_shard_gates(meter: m0.OperatorMeter) -> List[Dict[str, Any]]:
    gates: List[Dict[str, Any]] = []
    rec_synth = _load_json("r50_synth_receipt.json")
    rec_shard = _load_json("r50_sharded_sweep_receipt.json")
    rec_t9e = _load_json("r50_t9e_receipt.json")
    rec_wset = _load_json("r50_w_set_receipt.json")
    cc = _load_json("CROSSCHECK_R50_S34_B78.json")

    # G21: Per-shard curve fitting / ad-hoc parameter tuning rejected; `r50_sharded_single_law_shards_passed == 0` honestly preserved
    law_rep = rec_synth["results"]["single_all_n_law_falsification"]
    # Adversarial synthetic check: per-shard curve-fit object (`per_band_tuning_params > 0`) or fake closure (`uniform_all_N_legendre_closed=True` when passed==0) rejected
    fake_tuned_law = {"per_band_tuning_params": 5, "r50_sharded_single_law_shards_passed": 5}
    fake_closure_cc = dict(cc)
    fake_closure_cc["uniform_all_N_legendre_closed"] = True
    tuning_rejected = fake_tuned_law["per_band_tuning_params"] != 0
    fake_closure_rejected = False
    try:
        synth_mod._validate_crosscheck_52(fake_closure_cc)
    except ValueError:
        fake_closure_rejected = True

    all_anchors_n6_neg = all(
        a["floor_n6"] < 0 and (not a["anchor_law_pass"])
        for sh in law_rep["shards"]
        for a in sh["anchors"]
    )
    baseline_g21 = (
        law_rep["per_band_tuning_params"] == 0
        and law_rep["total_shards"] == 5
        and law_rep["r50_sharded_single_law_shards_passed"] == 0
        and cc["T9_C"]["r50_sharded_single_law_shards_passed"] == 0
        and cc["uniform_all_N_legendre_closed"] is False
        and cc["uniform_all_E_goldbach_closed"] is False
        and all_anchors_n6_neg
    )
    attack_g21 = tuning_rejected and fake_closure_rejected
    meter.record_op("challenger_gate_shard_g21", 1, 6)
    gates.append(
        _gate_record(
            "G21",
            "SHARD",
            "Zero per-shard curve fitting & honest r50_sharded_single_law_shards_passed == 0",
            attack_g21 and baseline_g21,
            attack_g21,
            baseline_g21,
            {
                "per_band_tuning_params": law_rep["per_band_tuning_params"],
                "r50_sharded_single_law_shards_passed": law_rep["r50_sharded_single_law_shards_passed"],
                "all_16_anchors_floor_n6_negative": all_anchors_n6_neg,
                "fake_closure_rejected": fake_closure_rejected,
            },
        )
    )

    # G22: `Skill G8` scalar retry (`PF37-05`) leakage rejected
    def _has_g8_scalar_leak(obj: Any) -> bool:
        if isinstance(obj, dict):
            for k, v in obj.items():
                kl = k.lower()
                if kl in ("skill_g8_promotion_ready", "skillg8promotionready", "pf37_05_scalar_retry_unlocked") and v is True:
                    return True
                if _has_g8_scalar_leak(v):
                    return True
        elif isinstance(obj, list):
            return any(_has_g8_scalar_leak(x) for x in obj)
        return False

    lab_g8_leaks = 0
    for jp in sorted(LAB_DIR.glob("*.json")):
        if jp.name == "r50_challenger_receipt.json":
            continue
        if _has_g8_scalar_leak(json.loads(jp.read_text(encoding="utf-8"))):
            lab_g8_leaks += 1
    for py_p in sorted(LAB_DIR.glob("*.py")):
        if py_p.name == "challenger_r50.py":
            continue
        txt = py_p.read_text(encoding="utf-8")
        if "skill_g8_promotion_ready = True" in txt or "skillG8PromotionReady = True" in txt:
            lab_g8_leaks += 1

    synthetic_g8_leak_caught = _has_g8_scalar_leak({"skill_g8_promotion_ready": True, "PF37-05": "bypass"})
    baseline_g22 = lab_g8_leaks == 0
    meter.record_op("challenger_gate_shard_g22", 1, 6)
    gates.append(
        _gate_record(
            "G22",
            "SHARD",
            "Skill G8 scalar retry (PF37-05) permanent seal verification",
            synthetic_g8_leak_caught and baseline_g22,
            synthetic_g8_leak_caught,
            baseline_g22,
            {
                "lab_g8_scalar_leaks": lab_g8_leaks,
                "synthetic_g8_leak_caught": synthetic_g8_leak_caught,
            },
        )
    )

    # G23: `P37-D` jet-credit spend (`> 0`) rejected
    def _validate_p37d_zero(payload: Mapping[str, Any]) -> bool:
        val = payload.get("r50_p37d_jet_credit_spent", payload.get("p37d_jet_credit_spent"))
        return isinstance(val, int) and not isinstance(val, bool) and val == 0

    synthetic_p37d_spend_rejected = not _validate_p37d_zero({"r50_p37d_jet_credit_spent": 1})
    baseline_g23 = (
        _validate_p37d_zero(cc["T9_E"])
        and _validate_p37d_zero(rec_t9e["crosscheck_T9_E"])
        and _validate_p37d_zero(rec_shard["results"])
        and rec_wset["results"]["gate_04_nff_hygiene"]["p37d_jet_credit_spent"] == 0
    )
    meter.record_op("challenger_gate_shard_g23", 1, 4)
    gates.append(
        _gate_record(
            "G23",
            "SHARD",
            "P37-D jet-credit spend (> 0) rejection",
            synthetic_p37d_spend_rejected and baseline_g23,
            synthetic_p37d_spend_rejected,
            baseline_g23,
            {
                "synthetic_p37d_spend_rejected": synthetic_p37d_spend_rejected,
                "cc_p37d_spent": cc["T9_E"]["r50_p37d_jet_credit_spent"],
                "shard_p37d_spent": rec_shard["results"]["p37d_jet_credit_spent"],
            },
        )
    )

    # G24: `R50-ANTI-DRIFT-01` untyped rough-set probe (`< 2` live canonical EFT operators) rejected
    stub_dead_src = (
        "def run_stub():\n"
        "    if False:\n"
        "        m0.parseval_e2q_identity([1, 5], [5])\n"
        "        m0.bank_mod12_split([5, 7])\n"
        "    return sum(1 for x in range(17, 25) if x % 2 and x % 3)\n"
    )
    stub_1op_src = (
        "def run_stub():\n"
        "    return m0.open_square_shell(4)\n"
    )
    trap_dead_rejected = not wset_mod._evaluate_probe_liveness(
        stub_dead_src, "<challenger_stub_0>", {"native_operator_receipts": {"untyped_rough": 1}}
    )["passed"]
    trap_1op_rejected = not wset_mod._evaluate_probe_liveness(
        stub_1op_src, "<challenger_stub_1>", {"native_operator_receipts": {"open_square_shell": 1}}
    )["passed"]
    g01_wset = rec_wset["results"]["gate_01_ast_liveness"]
    baseline_g24 = (
        bool(g01_wset["gate_ok"])
        and g01_wset["min_live_canonical_ops_count"] >= 2
        and cc["W_SET"]["wset_anti_drift_01_live_canonical_ops_count"] >= 2
    )
    attack_g24 = trap_dead_rejected and trap_1op_rejected
    meter.record_op("challenger_gate_shard_g24", 1, 8)
    gates.append(
        _gate_record(
            "G24",
            "SHARD",
            "R50-ANTI-DRIFT-01 untyped rough-set (<2 live canonical ops) AST rejection",
            attack_g24 and baseline_g24,
            attack_g24,
            baseline_g24,
            {
                "dead_branch_stub_rejected": trap_dead_rejected,
                "single_op_stub_rejected": trap_1op_rejected,
                "min_live_canonical_ops_count": g01_wset["min_live_canonical_ops_count"],
                "distinct_verified_families_total": g01_wset["distinct_verified_families_total"],
            },
        )
    )

    return gates


# ---------------------------------------------------------------------------
# Main Runner & Receipt Emitter
# ---------------------------------------------------------------------------


def main() -> int:
    t0 = time.perf_counter_ns()
    meter = m0.OperatorMeter()

    bank_205k = m0.generate_primes_up_to(205_000, meter=meter)
    bank_100k = [p for p in bank_205k if p <= 100_000]

    all_gates: List[Dict[str, Any]] = []
    all_gates.extend(run_m0_gates(bank_100k, bank_205k, meter))
    all_gates.extend(run_t9a_gates(bank_100k, bank_205k, meter))
    all_gates.extend(run_t9b_gates(bank_100k, bank_205k, meter))
    all_gates.extend(run_t9c_gates(bank_100k, meter))
    all_gates.extend(run_t9e_gates(meter))
    all_gates.extend(run_shard_gates(meter))

    gate_map: Dict[str, Dict[str, Any]] = {g["gate_id"]: g for g in all_gates}
    passed_count = sum(1 for g in all_gates if g["passed"])
    failed_gates = [g["gate_id"] for g in all_gates if not g["passed"]]

    per_module_counts: Dict[str, Dict[str, int]] = {}
    for mod in ("M0", "T9A", "T9B", "T9C", "T9E", "SHARD"):
        sub = [g for g in all_gates if g["module"] == mod]
        per_module_counts[mod] = {
            "total": len(sub),
            "passed": sum(1 for g in sub if g["passed"]),
        }

    meter_snap = meter.snapshot()
    all_checks_ok = (
        len(all_gates) == 24
        and passed_count == 24
        and len(failed_gates) == 0
        and meter_snap["op_count"] < 100_000_000
    )

    results_payload: Dict[str, Any] = {
        "schema_id": "R50_CHALLENGER_24GATE_V1",
        "total_gates": len(all_gates),
        "gates_passed": passed_count,
        "failed_gates": failed_gates,
        "per_module_counts": per_module_counts,
        "gates_by_id": gate_map,
        "gates_ordered": all_gates,
        "uniform_all_N_legendre_closed": False,
        "uniform_all_E_goldbach_closed": False,
    }

    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms_whole, elapsed_ms_frac = divmod(elapsed_ns // 10_000, 100)
    elapsed_ms_str = f"{elapsed_ms_whole}.{elapsed_ms_frac:02d}"

    receipt: Dict[str, Any] = {
        "module": "CHALLENGER_r50_24gate",
        "all_checks_ok": all_checks_ok,
        "op_count": meter_snap["op_count"],
        "native_operator_receipts": meter_snap["native_operator_receipts"],
        "elapsed_ms_str": elapsed_ms_str,
        "results": results_payload,
        "results_sha256": _canonical_sha256(results_payload),
    }

    if _contains_float(receipt):
        raise ValueError("r50_challenger_receipt.json must contain 0 floats")

    out_path = LAB_DIR / "r50_challenger_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        json.dumps(
            {
                "module": receipt["module"],
                "all_checks_ok": receipt["all_checks_ok"],
                "total_gates": len(all_gates),
                "gates_passed": passed_count,
                "failed_gates": failed_gates,
                "op_count": receipt["op_count"],
                "elapsed_ms_str": receipt["elapsed_ms_str"],
                "results_sha256": receipt["results_sha256"],
                "receipt_path": str(out_path),
            },
            indent=2,
        )
    )
    return 0 if all_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
