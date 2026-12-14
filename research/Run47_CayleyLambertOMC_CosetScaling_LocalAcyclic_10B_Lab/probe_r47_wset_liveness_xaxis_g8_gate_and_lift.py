#!/usr/bin/env python3
"""Run 47 Worker W_SET (Stage 2 Permanent Anti-Theater, Conserved X-Axis Gate,
Full Skill G8 Gate, Exact 45-Field CROSSCHECK_R47_S32 Lock, Standalone Zero-Import
Dynamic Reconstruction, & Cosmic 10^6..10^24 Lift Auditor).

Deliverables (STRICTLY 2 files inside this lab directory; READ-ONLY on W1/W2/W3,
Run46, Historical, .lean, SKILL.md; ZERO edits outside this lab directory;
ZERO imports from W1-W3, Run46, or EFT_Historical_Reciprocity_And_Phase_Replay):
  1. probe_r47_wset_liveness_xaxis_g8_gate_and_lift.py
  2. r47_wset_liveness_xaxis_g8_gate_and_lift_receipt.json

Strict NFF-LAW-2c+ Contract:
  - Pure Python-3 stdlib ONLY (`ast`, `collections`, `hashlib`, `json`, `os`, `pathlib`,
    `re`, `sys`, `typing`). ZERO `math`, `fractions`, `decimal`, `numpy`, `mpmath`, `sympy`,
    `csv`, `time`, `datetime`, `random`, `subprocess`.
  - Strictly enforces `python3 -B` (0 __pycache__).
  - ZERO floats in `.py` or `.json`, ZERO `/` (`ast.Div`), ZERO `**` (`ast.Pow`),
    ZERO `pow(...)`, ZERO runtime `gcd`/`lcm`/Euclidean `while`, ZERO stepped slices (`[::k]`),
    ZERO non-ASCII bytes in `.py` or `.json`, ZERO timing/date/ISO keys or strings,
    ZERO banned identifier names, ZERO dead unused top-level functions.
  - Every `native_operator_receipts` value strictly `int > 0`, including
    `pulse_016_evaluations > 0` (incremented ONLY inside `b_pulse_z`) and
    `raster_pure_addition_steps > 0`.
  - Canonical 5-step `native_layer_audit` (`1_absorb`, `2_resolve`, `3_eliminate`,
    `4_transfer`, `5_bound_residual`) AST-verified across ALL 4/4 workers (W1, W2, W3, W_SET).
  - 100% deterministic: 2x sequential `python3 -B` replays yield byte-identical SHA-256.
"""
from __future__ import annotations

import ast
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# =============================================================================
# 0. Paths, Custody Registry, Locked 45-Field Schema & Prospective Forecast
# =============================================================================

SCRIPT_PATH = Path(__file__).resolve()
LAB_DIR = SCRIPT_PATH.parent
RESEARCH_DIR = LAB_DIR.parent
EFT_ROOT = RESEARCH_DIR.parent
RECEIPT_PATH = LAB_DIR.joinpath("r47_wset_liveness_xaxis_g8_gate_and_lift_receipt.json")

SCHEMA_ID = "run47_wset_liveness_xaxis_g8_gate_and_lift_v1"
PROBE_ID = "R47-WSET"

WORKER_FILES: Dict[str, Tuple[str, str]] = {
    "W1": (
        "probe_r47_w1_cayley_omc_coset_scaling_mur_and_g8.py",
        "r47_w1_cayley_omc_coset_scaling_mur_and_g8_receipt.json",
    ),
    "W2": (
        "probe_r47_w2_linear_gram_weighted_weil_and_allk_dilation.py",
        "r47_w2_linear_gram_weighted_weil_and_allk_dilation_receipt.json",
    ),
    "W3": (
        "probe_r47_w3_bilat_10B_local_acyclic_faces_and_8cond_erh.py",
        "r47_w3_bilat_10B_local_acyclic_faces_and_8cond_erh_receipt.json",
    ),
}

PRODUCER_PREFIXES: Tuple[str, ...] = ("advance_", "run_track_", "spectral_")
PURE_ADVANCE_PREFIXES: Tuple[str, ...] = ("advance_",)

CANONICAL_5_STEP_KEYS: Tuple[str, ...] = (
    "1_absorb",
    "2_resolve",
    "3_eliminate",
    "4_transfer",
    "5_bound_residual",
)

CANONICAL_SIX_BUCKETS: Tuple[str, ...] = (
    "ALL_SCALE_SET_THEOREM",
    "ADVANCE_ZERO_ENUM_BOUND",
    "ADVANCE_PARTIALLY_ENUMERATED_BOUND",
    "RELAXATION_LIMITATION",
    "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND",
    "GENUINE_OBSTRUCTION_CONFIRMED",
)

CROSSCHECK_SECTIONS: Tuple[str, ...] = (
    "w1_cayley_omc_coset_scaling_mur_and_g8_gate",
    "w2_linear_gram_weighted_weil_and_allk_dilation",
    "w3_bilat_10B_wider_1B_local_forest_faces_and_8cond_erh",
    "w_set_audit_and_full_g8_gate",
)

EXPECTED_CROSSCHECK_R47_S32_ROOT: Set[str] = {
    "schema_id",
    "native_layer_omission_audit_passed",
    "w1_cayley_omc_coset_scaling_mur_and_g8_gate",
    "w2_linear_gram_weighted_weil_and_allk_dilation",
    "w3_bilat_10B_wider_1B_local_forest_faces_and_8cond_erh",
    "w_set_audit_and_full_g8_gate",
}

EXPECTED_CROSSCHECK_R47_S32_SECTIONS: Dict[str, Set[str]] = {
    "w1_cayley_omc_coset_scaling_mur_and_g8_gate": {
        "cayley47_four_way_ratio_and_lambert_eq_0_viol",
        "cayley47_shared_square_absorber_and_val_split_0_viol",
        "cayley47_unified_legendre_discriminant_and_bc_guard_0_viol",
        "cayley47_directional_fuss_recurrence_and_mod25_guard_0_viol",
        "hist47_typed_chiral_coset_and_power_qr_carry_0_viol",
        "coset47_sharp_4WN_square_inv_and_div_chain_0_viol",
        "coset47_multi_offset_KW_KA_and_affine_pn1_clock_0_viol",
        "g8_47_flog_all6_anchors_le_1e18_incl_A24",
        "g8_47_flog_beats_atanh_same_task_ops",
        "g8_47_live_carrier_fixed_point_law_found",
        "strip47_nonzero_singleton_cells_counted",
        "strip47_N1M_correlated_mur_macro_cap_over_R",
        "strip47_N1M_correlated_mur_macro_floor",
        "strip47_N1M_total_internal_ops",
        "strip47_N1M_breaks_pronic_saturation_nonsingleton",
        "strip47_N104300_and_N100k_zone3_controls_0_viol",
    },
    "w2_linear_gram_weighted_weil_and_allk_dilation": {
        "gram47_linear_OD_matvec_matches_OD2_exact_0_viol",
        "gram47_linear_OD_matvec_speedup_verified",
        "r1_47_B12_to_B3603600_onesided_PD_checked",
        "r1_47_max_all_dim_certified_Leff",
        "r1_47_min_all_dim_margin_after_tail",
        "r1_47_pole_cancelled_arch_tail_B2882880_le_1e16",
        "dilation47_allk_mobius_moment_stream_k2_to_k5_0_viol",
        "r1_47_uniform_all_B_symbolic_closure",
    },
    "w3_bilat_10B_wider_1B_local_forest_faces_and_8cond_erh": {
        "bilat47_omc_val_split_and_cubic_N3_receiver_0_viol",
        "bilat47_cofactor_horizon_and_2d_surface_0_viol",
        "bilat47_hard_E10B_sub_sqrtU_best_0pct_z1_floor",
        "bilat47_hard_E10B_breaks_zero_floor_sub_sqrtU_0pct_z1",
        "bilat47_wider_E1B_c499_nonempty_Ltail_floor",
        "bilat47_wider_E1B_c997_nonempty_Ltail_floor",
        "bilat47_wider_E1B_strictly_nonempty_Ltail_verified",
        "hist47_local_acyclic_graph_and_symbolic_empty_cycles_0_viol",
        "hist47_marked_source_faces_and_square_active_rank_0_viol",
        "hist47_row_local_disjoint_cutoff_E4194306_0_viol",
        "erh47_iterErfc_ibp_boundary_tail_bridge_0_viol",
        "erh47_eight_extreme_conductors_signed_cleared",
        "erh47_D3016843_comp_and_D3247003_prime_0_unweighted_sub",
        "erh47_all_D_uniform_symbolic_bound_closed",
    },
    "w_set_audit_and_full_g8_gate": {
        "coding_artifacts_remaining",
        "active_carrier_liveness_xaxis_and_layer_gate_passed",
        "independent_dynamic_reconstruction_0_discrepancies",
        "cosmic_intensional_lift_1e6_to_1e24_0_viol",
        "skill_g8_full_promotion_ready",
    },
}

LEAN_CUSTODY_FILES: Dict[str, str] = {
    "010_coord_grid": os.path.join("Topologies", "CoordinateGridTopology.lean"),
    "013_wave_shear_guard": os.path.join("Topologies", "FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean"),
    "014_modular_topologies": os.path.join("Topologies", "ModularTopologies.lean"),
    "026_indexed_rsc": os.path.join("ExactSpecies", "RSC_canonicalDefinitions.lean"),
    "027_exact_species_14": os.path.join("ExactSpecies", "ExactSpecies_canonicalDefinitions.lean"),
    "049_burau_gap_rep": os.path.join("FTDM_Orthogonal_WaveModulator", "BurauGapRepresentation.lean"),
    "053_exact_flicker": os.path.join("FlickerWaveform", "ExactFlicker.lean"),
    "067_omc5iber": os.path.join("Operations", "OMC", "OMC5iBER_Definition.lean"),
    "068_omc_pairwise": os.path.join("Operations", "OMC", "OMCPairwiseOperations.lean"),
    "085_complex_reciprocal_rules": os.path.join("Operations", "ReciprocityRules", "ComplexReciprocalRules.lean"),
    "150_fraction_pair": os.path.join("Topologies", "EuclideanFractionSignatures.lean"),
    "165_physical_support": os.path.join("LimitsAndBounds", "PrimeGaps", "PhysicalSupportAndPointwiseFlicker.lean"),
    "166_fapa_primorial_val": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "FAPAPrimorialContinuationAndValuationBridge.lean"
    ),
    "167_minimal_lock_gram": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "MinimalAnchorValuationLockAndMirroredGramBridge.lean"
    ),
    "168_promoted_cond_bonf": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "PromotedConditionalResidualAndAllDegreeBonferroniBridge.lean"
    ),
    "169_mirrored_gram_cofactor_surface": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge.lean"
    ),
    "41_m2a_onesided_weil_quotient_primeex": os.path.join(
        "RiemannHypothesis", "Research", "OneSidedFejerWeilAndQuotientFirstPrimeEXBridge.lean"
    ),
    "42_m1b_kflex_bilat_same_arm_lpf": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "KFlexRankAdaptiveBilateralAndSameArmLPFBridge.lean"
    ),
    "42_m2a_wave_segment_fejer_pole_weil": os.path.join(
        "RiemannHypothesis", "Research", "WaveSegmentFejerSlidingWindowAndPoleCancelledWeilBridge.lean"
    ),
    "43_m1a_geode_mane_lemniscate": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge.lean"
    ),
    "43_m1b_cofactor_surface_receipts": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "CofactorHorizonAndAsymmetricPrefixSurfaceReceiptsBridge.lean"
    ),
    "43_m2a_taper_smoothflicker_erh": os.path.join(
        "RiemannHypothesis", "Research", "TaperCauchySchwarzSmoothFlickerAllKAndAggregateERHBridge.lean"
    ),
    "cayley_triangles_pyelotomy": os.path.join("Goldbach", "CayleyTrianglesPyelotomy.lean"),
    "factorial_primorial_lighthouse": os.path.join("FlickerWaveform", "FactorialPrimorial_Anchor_Lighthouse.lean"),
    "pn_plus_one_evolution": os.path.join("FlickerWaveform", "Evolution", "PnPlusOneFlickerEvolution.lean"),
    "reciprocity_rules": os.path.join("Operations", "ReciprocityRules", "ReciprocityRules.lean"),
    "archive_curved_owner_credit_pincer": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "CurvedOwnerCreditAndPincerArchiveImport.lean"
    ),
    "archive_overlap_frontiers_forest_caps": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "OverlapFrontiersAndForestCapsArchiveImport.lean"
    ),
}

ERH_8_CONDUCTORS: Tuple[int, ...] = (
    656755,
    991027,
    1333963,
    2055307,
    2127283,
    2215987,
    3016843,
    3247003,
)

MOD24_UNITS: Tuple[int, ...] = (1, 5, 7, 11, 13, 17, 19, 23)
MOD24_UNIT_SET: Set[int] = set(MOD24_UNITS)

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "probe_id": PROBE_ID,
    "schema_id": SCHEMA_ID,
    "worker": "worker_r47_wset",
    "run": "Run47",
    "crosscheck_id": "CROSSCHECK_R47_S32",
    "contract": {
        "nff_law_2c_plus": True,
        "read_only_w1_w3_run46_historical_lean_skill_zero_edits": True,
        "zero_w1_w3_run46_or_historical_imports": True,
        "pure_stdlib_whitelist_only_no_time_math_fractions": True,
        "zero_ast_pow_pow_call_truediv_float_complex_stepped_slice": True,
        "zero_gcd_lcm_euclidean_while_flat_lpf_tables": True,
        "zero_non_ascii_code_and_json": True,
        "zero_clock_or_iso_fields_in_json": True,
        "zero_dead_unused_top_level_functions": True,
        "pulse_016_strictly_scoped_to_b_pulse_z": True,
    },
    "five_audit_parts": {
        "part_1": (
            "Forensic AST + receipt scan (W1, W2, W3, W_SET self): NFF-LAW-2c+, 0 floats/Div/Pow/pow/"
            "stepped-slices/gcd/lcm/5-pattern-Euclidean-while/non-ASCII/banned-cross-Saito-Historical imports/"
            "timing-ISO/dead-fns/hardcoded-prime-banks>=10/fixed-1e8-tols/unweighted-1-over-p+1/"
            "advance-bitmap-peeking/singleton-disguises (live singleton_cells_counted increment + 0 1->2 "
            "artificial n_st widening + strict_mur_widened_1to2_cells==0), plus SHA-256 and all_checks_ok."
        ),
        "part_2": (
            "ADV-R46-02 2-pass key-sensitive backward live-sink AST liveness across all W1/W2/W3 producers, "
            "6/6 negative + 1 positive synthetic anti-theater self-tests (incl. unread AugAssign, "
            "return-dict sidecar, inline return-dict carrier, 5/5 Euclidean-while detector self-tests, and "
            "BLK-R47-01 dead-zero/1->2-widening anti-disguise self-tests), Conserved X-Axis Gate (W1/W2/W3), "
            "and 4/4 canonical 5-step AST-backed native_layer_audit."
        ),
        "part_3": (
            "Full Skill G8 Gate evaluation (G-1 closed all 6 anchors incl. A=24 beating hoisted-r atanh ops "
            "504 vs 39125/10389/606; G-2 open -> skill_g8_full_promotion_ready=false, NARROW_G8_ONLY) + exact "
            "45-field CROSSCHECK_R47_S32 assembly and literal key-for-key schema lock."
        ),
        "part_4": (
            "Standalone zero-import DynamicPrimeBankSet & Hadamard reconstruction (0 discrepancies) across "
            "W1 (Cayley-Lambert, mod-25, val-split, 175/245, p|bc, 11vs41, n=63 d=8, 4*W_N, A*(4,4)=72, "
            "K_W/K_A, P_{n+1} clock, 31 vs 121, fLog A=24 pincer <= 1e-18 & hoisted-r ops, Zone-3 +126, "
            "N=104300, N=1M strict non-singleton MUR 1230715 ops), "
            "W2 (#169 O(D) vs O(D^2) matvec + LS-G16, CS L_eff 41/49, 2x2 W(1)=-3/2, all-k k=2..5 Mobius), "
            "W3 (E=10B, wider E=1B, #168 x=35, G[H_x] E=1B union-find, marked source faces alt-sum 64, "
            "E=4194306 prior 25640->3406 & +67/+49, fresh ERH D=3016843 & D=3247003 + O_D=1*sq P_D / IBP)."
        ),
        "part_5": (
            "Cosmic pure-integer intensional lift across all 7 scales 10^6..10^24 (0 violations) + "
            "cross-worker 100% 6-bucket epistemic guardrail audit across 24/24 W1+W2+W3+W_SET guardrails "
            "(ADVANCE_ZERO_ENUM_BOUND == 0, 0 dup IDs)."
        ),
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer Standalone Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "isqrt_int_calls": 0,
    "ipow_calls": 0,
    "ipow_mod_calls": 0,
    "pulse_016_evaluations": 0,
    "depth_049_evaluations": 0,
    "proper_flicker_165_evals": 0,
    "qr_grid_010_013_ops": 0,
    "fraction_pair_ops": 0,
    "raster_pure_addition_steps": 0,
    "korial_kflexp_evals": 0,
    "part1_ast_nodes_audited": 0,
    "part1_receipt_audits": 0,
    "part2_callgraph_producers_audited": 0,
    "part2_liveness_anti_theater_checks": 0,
    "part2_native_layer_omission_checks": 0,
    "part2_xaxis_invariant_checks": 0,
    "part3_g8_and_crosscheck_checks": 0,
    "part4_hadamard_poly_ops": 0,
    "part4_species_14_classifications": 0,
    "part4_w1_cayley_coset_g8_mur_checks": 0,
    "part4_w2_gram_weil_allk_checks": 0,
    "part4_w3_bilat_forest_erh_checks": 0,
    "part5_cosmic_lift_checks": 0,
    "self_audit_checks": 0,
}

PosPoly = Dict[Tuple[int, int], int]


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    return len(raw), sha256_bytes(raw)


def bisect_right_int(arr: Sequence[int], x: int) -> int:
    lo = 0
    hi = len(arr)
    while lo < hi:
        mid = (lo + hi) >> 1
        if x < arr[mid]:
            hi = mid
        else:
            lo = mid + 1
    return lo


def isqrt_int(n: int) -> int:
    """Exact pure-integer floor(sqrt(n)) via Newton iteration (ZERO math, ZERO float)."""
    OP_RECEIPTS["isqrt_int_calls"] += 1
    assert isinstance(n, int) and (not isinstance(n, bool)) and n >= 0
    if n < 2:
        return n
    r = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        nxt = (r + n // r) >> 1
        if nxt >= r:
            break
        r = nxt
    assert r * r <= n < (r + 1) * (r + 1)
    return r


def ceil_div_int(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def ipow(base: int, exp: int) -> int:
    """Exact integer exponentiation strictly via repeated `*` squaring (0 `**`, 0 `pow`)."""
    OP_RECEIPTS["ipow_calls"] += 1
    assert exp >= 0
    res = 1
    fac = base
    rem = exp
    while rem > 0:
        if (rem & 1) == 1:
            res *= fac
        fac *= fac
        rem >>= 1
    return res


def ipow_mod(base: int, exp: int, mod: int) -> int:
    """Exact modular exponentiation strictly via `*` and `%` (0 `pow`, 0 `**`, 0 `gcd`)."""
    OP_RECEIPTS["ipow_mod_calls"] += 1
    assert exp >= 0 and mod > 0
    res = 1 % mod
    fac = base % mod
    rem = exp
    while rem > 0:
        if (rem & 1) == 1:
            res = (res * fac) % mod
        fac = (fac * fac) % mod
        rem >>= 1
    return res


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k_eff = k if k <= n - k else (n - k)
    num = 1
    den = 1
    for j in range(1, k_eff + 1):
        num *= n - k_eff + j
        den *= j
    assert num % den == 0
    return num // den


def factorial_int(n: int) -> int:
    assert n >= 0
    acc = 1
    for j in range(2, n + 1):
        acc *= j
    return acc


def korial_int(a: int, length: int) -> int:
    """Consecutive rising-factorial K-orial K(a, L) = prod_{j=0}^{L-1} (a + j) (#125/#167)."""
    OP_RECEIPTS["korial_kflexp_evals"] += 1
    assert a >= 1 and length >= 0
    acc = 1
    for j in range(length):
        acc *= a + j
    return acc


def b_pulse_z(n: int, divisor: int) -> int:
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0.
    Strictly the ONLY site incrementing OP_RECEIPTS['pulse_016_evaluations'].
    """
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    return n // divisor - (n - 1) // divisor


def depth_pulse_indep(p: int, e: int, x: int) -> int:
    """#049 exact p-adic depthPulse: 1 iff p^e | x, else 0 (wired to b_pulse_z)."""
    OP_RECEIPTS["depth_049_evaluations"] += 1
    assert p >= 2 and e >= 0
    if e == 0 or x == 0:
        return 1
    ax = -x if x < 0 else x
    return b_pulse_z(ax, ipow(p, e))


def depth_band_indep(p: int, k: int, x: int) -> int:
    """#049 exact p-adic depthBand: B_{p,k}(x) = p * D_{p,k+1}(x) - D_{p,k}(x)."""
    return p * depth_pulse_indep(p, k + 1, x) - depth_pulse_indep(p, k, x)


def proper_flicker_indep(q: int, x: int) -> int:
    """#165 exact pointwise square-onset proper flicker: 1 iff q | x and q^2 <= x."""
    OP_RECEIPTS["proper_flicker_165_evals"] += 1
    assert q >= 2 and x >= 1
    return 1 if (x >= q * q and b_pulse_z(x, q) == 1) else 0


def vp_indep(p: int, x: int) -> int:
    """Exact p-adic valuation v_p(x) for x >= 1 via #049 depth_pulse_indep."""
    assert p >= 2 and x >= 1
    v = 0
    while depth_pulse_indep(p, v + 1, x) == 1:
        v += 1
    return v


def chi4_indep(x: int) -> int:
    r = x & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def qr_encode_indep(n: int, anchor_a: int) -> Tuple[int, int]:
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    assert anchor_a >= 1
    return divmod(n, anchor_a)


def qr_decode_indep(anchor_a: int, c: Tuple[int, int]) -> int:
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    return anchor_a * c[0] + c[1]


def qr_mul_indep(anchor_a: int, c1: Tuple[int, int], c2: Tuple[int, int]) -> Tuple[int, int]:
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    t1, r1 = c1
    t2, r2 = c2
    q_r, r_new = divmod(r1 * r2, anchor_a)
    t_new = anchor_a * t1 * t2 + t1 * r2 + t2 * r1 + q_r
    return (t_new, r_new)


def qr_sub_borrow_indep(anchor_a: int, c1: Tuple[int, int], c2: Tuple[int, int]) -> Tuple[int, int]:
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    t1, r1 = c1
    t2, r2 = c2
    if r1 >= r2:
        return (t1 - t2, r1 - r2)
    return (t1 - t2 - 1, r1 + anchor_a - r2)


def target_reflection_grid_borrow_indep(
    anchor_a: int, t_e: int, r_e: int, t_n: int, r_n: int
) -> Tuple[int, int, int]:
    """Exact #166 target_reflection_grid_borrow: E - n = A*(T - t - b) + (R + A*b - r)."""
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    b = 0 if r_e >= r_n else 1
    t_ref = t_e - t_n - b
    r_ref = r_e + anchor_a * b - r_n
    return t_ref, r_ref, anchor_a * t_ref + r_ref


def grid_coord_wave_shear_indep(anchor_a: int, divisor_d: int, n: int) -> Tuple[int, int, int, int]:
    """Exact #010/#013 GridCoord + WaveShearQuotientWitness (t_wave, r_slot, u_cof, rem)."""
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    assert anchor_a >= 1 and divisor_d >= 1
    t_wave, r_slot = divmod(n, anchor_a)
    u_cof, rem = divmod(n, divisor_d)
    assert anchor_a * t_wave + r_slot == divisor_d * u_cof + rem
    return t_wave, r_slot, u_cof, rem


def fp_make(u: int, v: int) -> Tuple[int, int]:
    assert isinstance(u, int) and (not isinstance(u, bool))
    assert isinstance(v, int) and (not isinstance(v, bool)) and v > 0
    return (u, v)


def fp_eq(a: Tuple[int, int], b: Tuple[int, int]) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a[0] * b[1] == b[0] * a[1]


def fp_le(a: Tuple[int, int], b: Tuple[int, int]) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a[0] * b[1] <= b[0] * a[1]


def fp_fmt(a: Tuple[int, int], digits: int = 6) -> str:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    neg = a[0] < 0
    au = -a[0] if neg else a[0]
    sc = ipow(10, digits)
    q, r = divmod(au * sc, a[1])
    if 2 * r >= a[1]:
        q += 1
    whole, frac = divmod(q, sc)
    prefix = "-" if (neg and q > 0) else ""
    return f"{prefix}{whole}.{str(frac).zfill(digits)}"


class DynamicPrimeBankSet:
    """Fresh standalone dynamic pure-addition prime generator sized from `isqrt_int(max_addr)`.
    ZERO imported prime tables, ZERO W1-W3, Run46, or Historical imports.
    """

    def __init__(self) -> None:
        self.primes: List[int] = []
        self.covered: int = 1

    def ensure_horizon(self, limit: int) -> None:
        if limit <= self.covered:
            return
        comp = bytearray(limit + 1)
        comp[0] = 1
        comp[1] = 1
        sq = isqrt_int(limit)
        steps = 0
        p = 2
        while p <= sq:
            if comp[p] == 0:
                m = p * p
                while m <= limit:
                    comp[m] = 1
                    m += p
                    steps += 1
            p += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps
        self.primes = [n for n in range(2, limit + 1) if comp[n] == 0]
        self.covered = limit
        if limit >= 25:
            assert b_pulse_z(25, 5) == 1 and b_pulse_z(23, 5) == 0

    def ensure_for_max_address(self, max_addr: int) -> int:
        sq = isqrt_int(max_addr)
        self.ensure_horizon(sq)
        return sq

    def through(self, limit: int) -> List[int]:
        if limit > self.covered:
            self.ensure_horizon(limit)
        return self.primes[: bisect_right_int(self.primes, limit)]

    def slice_range(self, lo_excl: int, hi_incl: int) -> List[int]:
        if hi_incl > self.covered:
            self.ensure_horizon(hi_incl)
        if hi_incl <= lo_excl:
            return []
        i0 = bisect_right_int(self.primes, lo_excl)
        i1 = bisect_right_int(self.primes, hi_incl)
        return self.primes[i0:i1]

    def factorize_exact(self, n: int) -> List[Tuple[int, int]]:
        assert n >= 1
        if n == 1:
            return []
        sq = isqrt_int(n)
        ps = self.through(sq)
        rem = n
        out: List[Tuple[int, int]] = []
        for p in ps:
            if p * p > rem:
                break
            if rem % p == 0:
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                out.append((p, e))
        if rem > 1:
            out.append((rem, 1))
        return out

    def is_prime(self, n: int) -> bool:
        if n < 2:
            return False
        facs = self.factorize_exact(n)
        return len(facs) == 1 and facs[0][1] == 1


# =============================================================================
# 2. Standalone Hadamard W_A Algebra, Exact Species, Bareiss, & Pure-Int FX
# =============================================================================


def poly_from_set_indep(
    anchor_a: int, elems: Iterable[int], weight_fn: Optional[Callable[[int], int]] = None
) -> PosPoly:
    assert anchor_a >= 1
    out: PosPoly = {}
    for n in elems:
        w = 1 if weight_fn is None else weight_fn(n)
        if w != 0:
            key = divmod(n, anchor_a)
            nv = out.get(key, 0) + w
            if nv != 0:
                out[key] = nv
            elif key in out:
                del out[key]
    OP_RECEIPTS["part4_hadamard_poly_ops"] += 1
    return out


def hadamard_mul_indep(pa: PosPoly, pb: PosPoly) -> PosPoly:
    OP_RECEIPTS["part4_hadamard_poly_ops"] += 1
    if len(pa) > len(pb):
        pa, pb = pb, pa
    out: PosPoly = {}
    for k, va in pa.items():
        vb = pb.get(k)
        if vb is not None:
            pr = va * vb
            if pr != 0:
                out[k] = pr
    return out


def poly_sub_indep(pa: PosPoly, pb: PosPoly) -> PosPoly:
    OP_RECEIPTS["part4_hadamard_poly_ops"] += 1
    out = dict(pa)
    for k, vb in pb.items():
        nv = out.get(k, 0) - vb
        if nv != 0:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def poly_diff_indep(pa: PosPoly, pb: PosPoly) -> PosPoly:
    return poly_sub_indep(pa, hadamard_mul_indep(pa, pb))


def poly_eval_1_1_indep(pa: PosPoly) -> int:
    OP_RECEIPTS["part4_hadamard_poly_ops"] += 1
    return sum(pa.values())


def classify_species_14_indep(factors: Sequence[Tuple[int, int]]) -> Tuple[str, int, int, Tuple[int, int, int]]:
    """Independent #026/#027 ExactSpecies14 + RSC classification returning (species, omega, Omega, (R, S, C))."""
    OP_RECEIPTS["part4_species_14_classifications"] += 1
    k_v = j_v = ell_v = s_v = b_v = big_om = 0
    r_part = 1
    s_part = 1
    c_part = 1
    for p, e in factors:
        big_om += e
        e_m2 = e & 1
        e_d2 = e >> 1
        cb = e_m2 if e_m2 <= e_d2 else e_d2
        lin = e_m2 - cb
        sqe = e_d2 - cb
        assert lin + 2 * sqe + 3 * cb == e
        if lin == 1:
            r_part *= p
        if sqe >= 1:
            s_part *= ipow(p, sqe)
        if cb >= 1:
            c_part *= ipow(p, cb)
        sq_i = 1 if sqe >= 1 else 0
        k_v += lin
        j_v += sq_i
        ell_v += cb
        s_v += sq_i * cb
        b_v += sqe
    j0_v = j_v - s_v
    if k_v == 0 and j_v == 0 and ell_v == 0:
        sp = "UNIT"
    elif j_v == 0 and ell_v == 0:
        sp = "P_A" if k_v == 1 else "P_B"
    elif k_v == 0 and ell_v == 0:
        sp = ("SQ_A" if b_v == 1 else "SQ_B") if j_v == 1 else "SQ_SQ"
    elif k_v == 0 and j0_v == 0:
        if ell_v == 1:
            sp = "C_A" if s_v == 0 else ("SQ_A_C_A" if b_v == 1 else "SQ_B_C_A")
        else:
            sp = "C_C"
    elif ell_v == 0:
        sp = "P_SQ"
    elif j0_v == 0:
        sp = "P_C"
    elif k_v == 0:
        sp = "SQ_C"
    else:
        sp = "P_SQ_C"
    return sp, len(factors), big_om, (r_part, s_part, c_part)


def bareiss_exact_rank_indep(mat: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss rank of an integer matrix (0 floats, 0 `/`, 0 gcd)."""
    rows = len(mat)
    cols = len(mat[0]) if rows > 0 else 0
    a = [list(row) for row in mat]
    rank = 0
    prev_piv = 1
    for c in range(cols):
        piv_r = -1
        for r in range(rank, rows):
            if a[r][c] != 0:
                piv_r = r
                break
        if piv_r == -1:
            continue
        if piv_r != rank:
            a[rank], a[piv_r] = a[piv_r], a[rank]
        piv = a[rank][c]
        for r in range(rank + 1, rows):
            arc = a[r][c]
            for j in range(c + 1, cols):
                num = piv * a[r][j] - arc * a[rank][j]
                assert num % prev_piv == 0
                a[r][j] = num // prev_piv
            a[r][c] = 0
        prev_piv = piv
        rank += 1
        if rank == rows:
            break
    return rank


def bareiss_sym_psd_indep(mat: Sequence[Sequence[int]]) -> bool:
    """Exact fraction-free symmetric PSD test via diagonal pivoting (0 floats, 0 `/`, 0 gcd)."""
    n = len(mat)
    a = [list(row) for row in mat]
    prev = 1
    active = list(range(n))
    for k in range(n):
        piv_pos = -1
        for idx in range(k, n):
            d_val = a[active[idx]][active[idx]]
            if d_val < 0:
                return False
            if d_val > 0 and piv_pos == -1:
                piv_pos = idx
        if piv_pos == -1:
            for idx_i in range(k, n):
                for idx_j in range(k, n):
                    if a[active[idx_i]][active[idx_j]] != 0:
                        return False
            return True
        if piv_pos != k:
            active[k], active[piv_pos] = active[piv_pos], active[k]
        rk = active[k]
        piv = a[rk][rk]
        for idx_i in range(k + 1, n):
            ri = active[idx_i]
            aik = a[rk][ri]
            for idx_j in range(idx_i, n):
                rj = active[idx_j]
                num = piv * a[ri][rj] - aik * a[rk][rj]
                assert num % prev == 0
                val = num // prev
                a[ri][rj] = val
                a[rj][ri] = val
        prev = piv
    return True


def kronecker_neg_d_prime_indep(d_val: int, p: int) -> int:
    """Standalone exact Kronecker symbol (-D / p) via Euler ipow_mod + #016 b_pulse_z."""
    if p == 2:
        if b_pulse_z(d_val, 2) == 1:
            return 0
        r8 = (-d_val) % 8
        return 1 if (r8 == 1 or r8 == 7) else -1
    if b_pulse_z(d_val, p) == 1:
        return 0
    ev = ipow_mod((-d_val) % p, (p - 1) >> 1, p)
    if ev == 1:
        return 1
    assert ev == p - 1
    return -1


def class_number_reduced_forms_indep(d_val: int) -> int:
    """Exact h(-D) for fundamental discriminant -D < -4 via reduced binary quadratic forms."""
    assert d_val > 4 and (d_val & 3) == 3
    a_max = isqrt_int(d_val // 3)
    h_cnt = 0
    for a in range(1, a_max + 1):
        a4 = a << 2
        b = -(a - 1)
        if (b & 1) == 0:
            b += 1
        while b <= a:
            num = b * b + d_val
            if num % a4 == 0:
                c = num // a4
                if c > a:
                    h_cnt += 1
                elif c == a and b >= 0:
                    h_cnt += 1
            b += 2
    return h_cnt


# Compact pure-integer fixed-point helpers (SCALE = 10^15, ZERO float, ZERO math, ZERO `/`)
FX_S: int = 1000000000000000


def fx_mul(a: int, b: int) -> int:
    return (a * b) // FX_S


def fx_div(a: int, b: int) -> int:
    assert b != 0
    return (a * FX_S) // b


def fx_sqrt(a: int) -> int:
    assert a >= 0
    return isqrt_int(a * FX_S)


def fx_exp_neg(x: int) -> int:
    assert x >= 0
    if x >= 42 * FX_S:
        return 0
    k_sh = 0
    y = x
    while y > (FX_S >> 2):
        y >>= 1
        k_sh += 1
    acc = FX_S
    term = FX_S
    for k in range(1, 24):
        term = (term * y) // (FX_S * k)
        if term == 0:
            break
        if (k & 1) == 1:
            acc -= term
        else:
            acc += term
    for _ in range(k_sh):
        acc = (acc * acc) // FX_S
    return acc


def fx_exp_pos(x: int) -> int:
    assert x >= 0
    if x == 0:
        return FX_S
    en = fx_exp_neg(x)
    assert en > 0
    return (FX_S * FX_S) // en


def _fx_atan_inv(m: int) -> int:
    acc = 0
    term = FX_S // m
    m2 = m * m
    k = 1
    sign = 1
    while term > 0:
        acc += sign * (term // k)
        term //= m2
        k += 2
        sign = -sign
    return acc


FX_PI: int = 16 * _fx_atan_inv(5) - 4 * _fx_atan_inv(239)
FX_SQRT_PI: int = fx_sqrt(FX_PI)
FX_INV_ZETA2: int = fx_div(6 * FX_S, fx_mul(FX_PI, FX_PI))


def fx_erfc_taylor(z: int) -> int:
    """Pure-integer fixed-point erfc(z) = 1 - (2/sqrt(pi)) * sum_{n>=0} (-1)^n z^{2n+1}/(n!(2n+1))."""
    assert 0 <= z <= 3 * FX_S
    z2 = fx_mul(z, z)
    acc = z
    term = z
    for n in range(1, 40):
        term = (term * z2) // (FX_S * n)
        delta = term // (2 * n + 1)
        if delta == 0:
            break
        if (n & 1) == 1:
            acc -= delta
        else:
            acc += delta
    erf_z = fx_div(2 * acc, FX_SQRT_PI)
    return FX_S - erf_z


# =============================================================================
# 3. Shared AST & Recursive JSON Inspection Helpers (Part 1 & Self-Audit)
# =============================================================================


def _expr_contains_mod(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Mod):
            return True
    return False


def _expr_var_names(node: ast.AST) -> Set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name)}


def _call_short_name(call_node: ast.Call) -> str:
    if isinstance(call_node.func, ast.Name):
        return call_node.func.id
    if isinstance(call_node.func, ast.Attribute):
        return call_node.func.attr
    return ""


def _detect_euclidean_while(while_node: ast.While) -> Optional[str]:
    """Detect all 5 Euclidean-loop patterns inside an AST while-loop body:
      1. tuple_swap:           `a, b = b, a % b` (incl. presaved alias `t = b; a, b = t, a % b`)
      2. temp_var (divmod):    `_, r = divmod(a, b); a, b = b, r`
      3. reverse_order_tmp:    `r = a % b; a = b; b = r`
      4. augassign_mod_swap:   `a %= b; a, b = b, a` (incl. 3-var temp swap after `a %= b`)
      5. presaved_temp_alias:  `t = b; b = a % b; a = t` (incl. `divmod` / `%=` in-place variants)
    Permits fixed-prime peeling (`while rem % p == 0: rem //= p`) with zero false positives.
    """
    rem_vars: Dict[str, Set[str]] = {}
    mod_aug_rhs: Dict[str, Set[str]] = {}
    simple_assigns: List[Tuple[str, str]] = []
    tuple_swaps: List[Tuple[List[str], List[ast.AST]]] = []

    def _collect(stmts: Sequence[ast.stmt]) -> None:
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1:
                tgt = st.targets[0]
                val = st.value
                if isinstance(tgt, ast.Name):
                    if isinstance(val, ast.Name):
                        simple_assigns.append((tgt.id, val.id))
                    elif isinstance(val, ast.BinOp) and isinstance(val.op, ast.Mod):
                        rem_vars[tgt.id] = _expr_var_names(val)
                elif isinstance(tgt, (ast.Tuple, ast.List)):
                    if isinstance(val, ast.Call):
                        fn_n = _call_short_name(val)
                        if fn_n in ("divmod", "pure_divmod", "shear_divmod") and len(val.args) >= 2:
                            if (
                                isinstance(val.args[0], ast.Name)
                                and isinstance(val.args[1], ast.Name)
                                and len(tgt.elts) >= 2
                                and isinstance(tgt.elts[1], ast.Name)
                            ):
                                rem_vars[tgt.elts[1].id] = {val.args[0].id, val.args[1].id}
                    elif isinstance(val, (ast.Tuple, ast.List)) and len(tgt.elts) == len(val.elts):
                        if all(isinstance(e, ast.Name) for e in tgt.elts):
                            tuple_swaps.append(
                                ([e.id for e in tgt.elts if isinstance(e, ast.Name)], list(val.elts))
                            )
            elif isinstance(st, ast.AugAssign) and isinstance(st.target, ast.Name):
                if isinstance(st.op, ast.Mod):
                    prev = mod_aug_rhs.get(st.target.id, set())
                    mod_aug_rhs[st.target.id] = prev | _expr_var_names(st.value)
            elif isinstance(st, ast.If):
                _collect(st.body)
                _collect(st.orelse)

    _collect(while_node.body)

    # Alias lookup: tmp -> original variable saved earlier (`t = b`)
    alias_sources: Dict[str, Set[str]] = {}
    for dst_v, src_v in simple_assigns:
        if dst_v != src_v:
            alias_sources.setdefault(dst_v, set()).add(src_v)

    for lhs_names, rhs_exprs in tuple_swaps:
        for i, tgt_a in enumerate(lhs_names):
            rhs_a = rhs_exprs[i]
            if not isinstance(rhs_a, ast.Name):
                continue
            cand_src_bs: List[str] = []
            if rhs_a.id != tgt_a and rhs_a.id in lhs_names:
                cand_src_bs.append(rhs_a.id)
            for orig_b in sorted(alias_sources.get(rhs_a.id, set())):
                if orig_b != tgt_a and orig_b in lhs_names and orig_b not in cand_src_bs:
                    cand_src_bs.append(orig_b)
            for src_b in cand_src_bs:
                rhs_b = rhs_exprs[lhs_names.index(src_b)]
                if _expr_contains_mod(rhs_b):
                    rv = _expr_var_names(rhs_b)
                    if tgt_a in rv or src_b in rv:
                        return f"tuple_euclidean_swap({tgt_a},{src_b})"
                if isinstance(rhs_b, ast.Name) and rhs_b.id in rem_vars:
                    args = rem_vars[rhs_b.id]
                    if tgt_a in args and src_b in args:
                        return f"divmod_euclidean_swap({tgt_a},{src_b})"
                # Pattern 4: `a %= b; a, b = b, a` (direct or symmetric swap after `%=`)
                if isinstance(rhs_b, ast.Name) and rhs_b.id == tgt_a:
                    if tgt_a in mod_aug_rhs and src_b in mod_aug_rhs[tgt_a]:
                        return f"augassign_mod_euclidean_swap({tgt_a},{src_b})"
                    if src_b in mod_aug_rhs and tgt_a in mod_aug_rhs[src_b]:
                        return f"augassign_mod_euclidean_swap({src_b},{tgt_a})"

    # Pattern 4b: sequential temp swap after `a %= b` (`t = a; a = b; b = t` or `t = b; b = a; a = t`)
    simple_set = set(simple_assigns)
    for x_var, rhs_set in mod_aug_rhs.items():
        for y_var in sorted(rhs_set):
            if y_var == x_var:
                continue
            for tmp_v, src_v in simple_assigns:
                if src_v == x_var and tmp_v not in (x_var, y_var):
                    if (x_var, y_var) in simple_set and (y_var, tmp_v) in simple_set:
                        return f"augassign_mod_temp_swap({x_var},{y_var})"
                if src_v == y_var and tmp_v not in (x_var, y_var):
                    if (y_var, x_var) in simple_set and (x_var, tmp_v) in simple_set:
                        return f"augassign_mod_temp_swap({x_var},{y_var})"
            # Also `t = b; b %= a; a = t`
            for tmp_v, src_v in simple_assigns:
                if src_v == x_var and tmp_v not in (x_var, y_var) and (y_var, tmp_v) in simple_set:
                    return f"augassign_presaved_temp_swap({y_var},{x_var})"

    for r_var, args in rem_vars.items():
        # Pattern 3: `r = a % b; a = b; b = r`
        receives_r = {t for (t, s) in simple_assigns if s == r_var}
        for tgt_b in receives_r:
            if tgt_b in args:
                for tgt_a, src in simple_assigns:
                    if src == tgt_b and tgt_a != tgt_b and tgt_a in args:
                        return f"sequential_euclidean_swap({tgt_a},{tgt_b})"
        # Pattern 5: `t = b; b = a % b; a = t` (presaved temp alias before in-place mod update)
        if r_var in args:
            for tmp_v, src_v in simple_assigns:
                if src_v == r_var and tmp_v != r_var:
                    for tgt_a, src_a in simple_assigns:
                        if src_a == tmp_v and tgt_a != r_var and tgt_a in args:
                            return f"presaved_temp_euclidean_swap({tgt_a},{r_var})"
    return None


def _find_dead_top_level_functions(tree: ast.Module) -> List[str]:
    """Return top-level function names not reachable from `main` or module-level init/classes."""
    top_defs: Dict[str, ast.FunctionDef] = {}
    call_edges: Dict[str, Set[str]] = {}
    root_refs: Set[str] = set()

    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            top_defs[node.name] = node
            refs: Set[str] = set()
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    cn = _call_short_name(sub)
                    if cn:
                        refs.add(cn)
                elif isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    refs.add(sub.id)
            call_edges[node.name] = refs
        else:
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    cn = _call_short_name(sub)
                    if cn:
                        root_refs.add(cn)
                elif isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    root_refs.add(sub.id)

    vis: Set[str] = set()
    dq: deque[str] = deque(list(root_refs) + (["main"] if "main" in top_defs else []))
    while dq:
        cur = dq.popleft()
        if cur in vis:
            continue
        vis.add(cur)
        for nxt in call_edges.get(cur, ()):
            if nxt not in vis:
                dq.append(nxt)
    return sorted(fn for fn in top_defs if fn not in vis)


def _check_pulse_016_strictly_in_b_pulse_z(tree: ast.Module) -> Tuple[bool, List[str]]:
    """Verify OP_RECEIPTS['pulse_016_evaluations'] is mutated strictly inside `b_pulse_z` ONLY."""
    bad_sites: List[str] = []
    found_in_b_pulse_z = False

    def _walk(node: ast.AST, cur_fn: str) -> None:
        nonlocal found_in_b_pulse_z
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for ch in node.body:
                _walk(ch, node.name)
            return
        if isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Subscript):
            sl = node.target.slice
            if isinstance(sl, ast.Constant) and sl.value == "pulse_016_evaluations":
                if cur_fn == "b_pulse_z":
                    found_in_b_pulse_z = True
                else:
                    bad_sites.append(f"{cur_fn or '<module>'}@L{node.lineno}")
        for ch in ast.iter_child_nodes(node):
            _walk(ch, cur_fn)

    for st in tree.body:
        _walk(st, "")
    return (found_in_b_pulse_z and len(bad_sites) == 0), bad_sites


def inspect_ast_nff_law_2c_plus(py_path: Path) -> Dict[str, Any]:
    """Full AST compliance check for NFF-LAW-2c+ on any Python file."""
    raw_bytes = py_path.read_bytes()
    non_ascii_bytes = sum(1 for b in raw_bytes if b >= 128)
    src = raw_bytes.decode("utf-8")
    tree = ast.parse(src, filename=str(py_path))

    banned_imports = {
        "ma" + "th",
        "frac" + "tions",
        "deci" + "mal",
        "num" + "py",
        "mp" + "math",
        "sym" + "py",
        "c" + "sv",
        "c" + "math",
        "ti" + "me",
        "date" + "time",
        "ran" + "dom",
        "sub" + "process",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
    }
    cross_saito_hist_frags = (
        "probe_r47_",
        "probe_r46_",
        "Run46_",
        "Saito_v",
        "EFT_Historical_Reciprocity_And_Phase_Replay",
        "geode31",
        "strip31",
        "spectral31",
        "bilateral31",
        "erh31",
        "audit31",
    )
    banned_attrs = {"g" + "cd", "l" + "cm", "to_" + "csv", "e" + "1"}
    banned_names = {
        "g" + "cd",
        "l" + "cm",
        "l" + "pf",
        "s" + "pf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "build_" + "spf",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "rosser_" + "iwaniec",
        "selberg_" + "F",
        "buchstab_" + "f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "Frac" + "tion",
    }

    ast_pow_cnt = 0
    pow_call_cnt = 0
    truediv_cnt = 0
    float_lit_cnt = 0
    float_call_cnt = 0
    complex_cnt = 0
    stepped_slice_cnt = 0
    euc_while_hits: List[str] = []
    banned_hits: List[str] = []
    cross_import_hits: List[str] = []
    nodes_walked = 0

    for node in ast.walk(tree):
        nodes_walked += 1
        if isinstance(node, ast.Pow):
            ast_pow_cnt += 1
        elif isinstance(node, ast.Div):
            truediv_cnt += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "p" + "ow":
                    pow_call_cnt += 1
                elif node.func.id == "fl" + "oat":
                    float_call_cnt += 1
                elif node.func.id == "com" + "plex":
                    complex_cnt += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_lit_cnt += 1
            elif isinstance(node.value, complex):
                complex_cnt += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                root = al.name.split(".")[0]
                if root in banned_imports:
                    banned_hits.append(f"import:{al.name}@L{node.lineno}")
                if any(f in al.name for f in cross_saito_hist_frags):
                    cross_import_hits.append(f"import:{al.name}@L{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root = mod.split(".")[0]
            if root in banned_imports:
                banned_hits.append(f"from:{mod}@L{node.lineno}")
            if any(f in mod for f in cross_saito_hist_frags):
                cross_import_hits.append(f"from:{mod}@L{node.lineno}")
            for al in node.names:
                if al.name in banned_names:
                    banned_hits.append(f"import_sym:{al.name}@L{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if node.attr in banned_attrs or node.attr in banned_names:
                banned_hits.append(f"attr:.{node.attr}@L{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in banned_names:
                banned_hits.append(f"name:{node.id}@L{node.lineno}")
        elif isinstance(node, ast.Slice):
            if node.step is not None:
                stepped_slice_cnt += 1
        elif isinstance(node, ast.While):
            reason = _detect_euclidean_while(node)
            if reason is not None:
                euc_while_hits.append(f"{reason}@L{node.lineno}")

    dead_fns = _find_dead_top_level_functions(tree)
    pulse_scoped_ok, pulse_bad_sites = _check_pulse_016_strictly_in_b_pulse_z(tree)
    OP_RECEIPTS["part1_ast_nodes_audited"] += nodes_walked
    passed = (
        non_ascii_bytes == 0
        and ast_pow_cnt == 0
        and pow_call_cnt == 0
        and truediv_cnt == 0
        and float_lit_cnt == 0
        and float_call_cnt == 0
        and complex_cnt == 0
        and stepped_slice_cnt == 0
        and len(euc_while_hits) == 0
        and len(banned_hits) == 0
        and len(cross_import_hits) == 0
        and len(dead_fns) == 0
        and pulse_scoped_ok
    )
    return {
        "audit_passed": passed,
        "nodes_walked": nodes_walked,
        "non_ascii_bytes": non_ascii_bytes,
        "ast_pow_count": ast_pow_cnt,
        "pow_call_count": pow_call_cnt,
        "truediv_count": truediv_cnt,
        "float_literal_count": float_lit_cnt,
        "float_call_count": float_call_cnt,
        "complex_count": complex_cnt,
        "stepped_slice_count": stepped_slice_cnt,
        "euclidean_while_hits": euc_while_hits,
        "banned_hits": banned_hits,
        "cross_saito_historical_import_hits": cross_import_hits,
        "dead_unused_top_level_functions": dead_fns,
        "pulse_016_strictly_in_b_pulse_z": pulse_scoped_ok,
        "pulse_016_bad_sites": pulse_bad_sites,
    }


def count_json_floats_recursive(obj: Any) -> int:
    if isinstance(obj, float):
        return 1
    if isinstance(obj, dict):
        return sum(count_json_floats_recursive(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_json_floats_recursive(v) for v in obj)
    return 0


def find_timing_artifacts_in_json(obj: Any) -> List[str]:
    hits: List[str] = []
    banned_frags = (
        "timestamp",
        "elapsed",
        "duration",
        "wall_clock",
        "wall_time",
        "runtime_s",
        "runtime_ms",
        "started_at",
        "finished_at",
        "created_at",
        "date_utc",
    )
    iso_re = re.compile(r"\b20\d{2}-\d{2}-\d{2}[T ]\d{2}:\d{2}")

    def _walk(node: Any, path: str) -> None:
        if isinstance(node, dict):
            for k, v in node.items():
                kl = str(k).lower()
                if any(f in kl for f in banned_frags):
                    hits.append(f"key:{path}.{k}")
                _walk(v, f"{path}.{k}")
        elif isinstance(node, (list, tuple)):
            for idx, item in enumerate(node):
                _walk(item, f"{path}[{idx}]")
        elif isinstance(node, str):
            if iso_re.search(node):
                hits.append(f"iso:{path}")

    _walk(obj, "$")
    return hits


def self_audit_nff_law_2c_plus(script_path: Path) -> Dict[str, Any]:
    OP_RECEIPTS["self_audit_checks"] += 1
    rep = inspect_ast_nff_law_2c_plus(script_path)
    assert rep["audit_passed"], f"Self-audit failed: {rep}"
    return rep


# =============================================================================
# 4. Part 1 -- Forensic AST + Receipt Scan (W1, W2, W3, W_SET self)
# =============================================================================


def _is_consecutive_prime_prefix(vals: Sequence[int], bank: DynamicPrimeBankSet) -> bool:
    if len(vals) < 10:
        return False
    ps_range = bank.slice_range(vals[0] - 1, vals[-1])
    return list(vals) == ps_range


def _audit_hardcoded_prime_banks(tree: ast.AST, bank: DynamicPrimeBankSet, worker_id: str) -> Dict[str, Any]:
    has_dynamic_bank_cls = any(
        isinstance(n, ast.ClassDef) and ("PrimeBank" in n.name) for n in ast.walk(tree)
    )
    hardcoded_banks: List[Dict[str, Any]] = []
    sparse_probe_tuples: List[Dict[str, Any]] = []

    for node in ast.walk(tree):
        if isinstance(node, (ast.List, ast.Tuple, ast.Set)) and len(node.elts) >= 5:
            if all(
                isinstance(e, ast.Constant) and isinstance(e.value, int) and (not isinstance(e.value, bool))
                for e in node.elts
            ):
                vals = [int(e.value) for e in node.elts]
                all_pos = all(v >= 2 for v in vals)
                strictly_inc = all(vals[i] < vals[i + 1] for i in range(len(vals) - 1))
                all_prime = all_pos and all(bank.is_prime(v) for v in vals)
                if all_prime and strictly_inc:
                    if len(vals) >= 10 and _is_consecutive_prime_prefix(vals, bank):
                        hardcoded_banks.append(
                            {"lineno": node.lineno, "length": len(vals), "first_5": vals[:5], "last": vals[-1]}
                        )
                    else:
                        sparse_probe_tuples.append(
                            {"lineno": node.lineno, "length": len(vals), "values": vals}
                        )

    artifact_found = (not has_dynamic_bank_cls) or (len(hardcoded_banks) > 0)
    return {
        "worker": worker_id,
        "has_dynamic_prime_bank_class": has_dynamic_bank_cls,
        "hardcoded_consecutive_prime_banks_ge10": hardcoded_banks,
        "benign_sparse_probe_or_wheel_tuples": sparse_probe_tuples,
        "artifact_found": artifact_found,
    }


def _is_positive_increment_rhs(expr: ast.AST) -> bool:
    if isinstance(expr, ast.Constant):
        return isinstance(expr.value, int) and (not isinstance(expr.value, bool)) and expr.value > 0
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        return False
    return True


def _audit_nonsingleton_ast_fn(
    fn_node: ast.FunctionDef,
    forbid_n_st_upward_mutation: bool,
) -> Dict[str, Any]:
    """BLK-R47-01 (G16) AST gate for strict non-singleton advance producers:
      1. `singleton_cells_counted` MUST have a genuine live increment (`+= 1` or positive add reassign)
         -- rejects vacuous `singleton_cells_counted = 0; assert singleton_cells_counted == 0` theater.
      2. `singleton_cells_counted` MUST be enforced by an `assert` or `if ... raise` zero-gate.
      3. When `forbid_n_st_upward_mutation=True`, rejects ANY artificial `1 -> 2` widening mutation of
         `n_st` / `nat_n_st` (`if n_st < 2: n_st = 2`, `n_st += 1`, `n_st = max(2, n_st)`, etc.).
    """
    live_singleton_increment_lines: List[int] = []
    has_singleton_zero_guard = False
    n_st_upward_mutation_hits: List[str] = []
    step_vars = ("n_st", "nat_n_st")

    for node in ast.walk(fn_node):
        if isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Name):
            if (
                node.target.id == "singleton_cells_counted"
                and isinstance(node.op, ast.Add)
                and _is_positive_increment_rhs(node.value)
            ):
                live_singleton_increment_lines.append(getattr(node, "lineno", 0))
            if (
                forbid_n_st_upward_mutation
                and node.target.id in step_vars
                and isinstance(node.op, ast.Add)
            ):
                n_st_upward_mutation_hits.append(f"augassign_add:{node.target.id}@L{getattr(node, 'lineno', 0)}")
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                if not isinstance(tgt, ast.Name):
                    continue
                if tgt.id == "singleton_cells_counted" and isinstance(node.value, ast.BinOp):
                    if isinstance(node.value.op, ast.Add):
                        lv, rv = node.value.left, node.value.right
                        if (
                            (isinstance(lv, ast.Name) and lv.id == "singleton_cells_counted" and _is_positive_increment_rhs(rv))
                            or (isinstance(rv, ast.Name) and rv.id == "singleton_cells_counted" and _is_positive_increment_rhs(lv))
                        ):
                            live_singleton_increment_lines.append(getattr(node, "lineno", 0))
                if forbid_n_st_upward_mutation and tgt.id in step_vars:
                    val = node.value
                    if isinstance(val, ast.Call) and _call_short_name(val) == "max":
                        n_st_upward_mutation_hits.append(f"max_clamp:{tgt.id}@L{getattr(node, 'lineno', 0)}")
                    elif isinstance(val, ast.BinOp) and isinstance(val.op, ast.Add):
                        if tgt.id in _expr_var_names(val):
                            n_st_upward_mutation_hits.append(f"binop_add:{tgt.id}@L{getattr(node, 'lineno', 0)}")
                    elif isinstance(val, ast.IfExp) and (tgt.id in _expr_var_names(val.test)):
                        n_st_upward_mutation_hits.append(f"ifexp_widen:{tgt.id}@L{getattr(node, 'lineno', 0)}")
        elif isinstance(node, ast.Assert):
            if "singleton_cells_counted" in _expr_var_names(node.test):
                has_singleton_zero_guard = True
        elif isinstance(node, ast.If):
            test_vars = _expr_var_names(node.test)
            if "singleton_cells_counted" in test_vars:
                if any(isinstance(sub, ast.Raise) for sub in ast.walk(node)):
                    has_singleton_zero_guard = True
            if forbid_n_st_upward_mutation:
                touched_sv = [sv for sv in step_vars if sv in test_vars]
                if touched_sv:
                    for branch in (node.body, node.orelse):
                        for st in branch:
                            for sub in ast.walk(st):
                                if isinstance(sub, ast.Assign):
                                    for t_s in sub.targets:
                                        if isinstance(t_s, ast.Name) and t_s.id in touched_sv:
                                            v_s = sub.value
                                            is_const_ge2 = (
                                                isinstance(v_s, ast.Constant)
                                                and isinstance(v_s.value, int)
                                                and (not isinstance(v_s.value, bool))
                                                and v_s.value >= 2
                                            )
                                            if is_const_ge2 or (t_s.id in _expr_var_names(v_s)):
                                                n_st_upward_mutation_hits.append(
                                                    f"if_branch_widen:{t_s.id}@L{getattr(sub, 'lineno', 0)}"
                                                )

    dedup_widen = sorted(set(n_st_upward_mutation_hits))
    has_live_inc = len(live_singleton_increment_lines) > 0
    passed = (
        has_live_inc
        and has_singleton_zero_guard
        and ((not forbid_n_st_upward_mutation) or len(dedup_widen) == 0)
    )
    return {
        "function": fn_node.name,
        "forbid_n_st_upward_mutation": forbid_n_st_upward_mutation,
        "has_live_singleton_increment": has_live_inc,
        "live_singleton_increment_lines": sorted(set(live_singleton_increment_lines)),
        "has_singleton_zero_guard": has_singleton_zero_guard,
        "n_st_upward_mutation_hits": dedup_widen,
        "passed": passed,
    }


def _audit_worker_forensic_specifics(
    tree: ast.Module,
    receipt: Dict[str, Any],
    worker_id: str,
) -> Dict[str, Any]:
    fn_and_cls_names = [
        n.name
        for n in ast.walk(tree)
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
    ]
    retired_and_sieve_frags = (
        "vandermonde",
        "row_weight_descent",
        "joukowsky",
        "haagerup",
        "sarason",
        "catalan_48",
        "lane_a",
        "lane_d",
        "beurling_selberg",
        "vaaler",
        "vaughan",
        "van_der_corput",
        "brun_titchmarsh",
        "jacobsthal",
    )
    retired_or_sieve_def_hits = [
        nm for nm in fn_and_cls_names if any(frag in nm.lower() for frag in retired_and_sieve_frags)
    ]

    fixed_owner_cap_hits: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            op = node.ops[0]
            rhs = node.comparators[0]
            if isinstance(op, (ast.Lt, ast.LtE)) and isinstance(rhs, ast.Constant) and rhs.value == 15001:
                fixed_owner_cap_hits.append(f"cap_15001@L{node.lineno}")
        elif isinstance(node, ast.Assign):
            for t in node.targets:
                if isinstance(t, ast.Name) and t.id.upper() in ("MAX_OWNER_PRIME", "OWNER_CAP", "PRIME_CAP"):
                    if isinstance(node.value, ast.Constant) and isinstance(node.value.value, int):
                        fixed_owner_cap_hits.append(f"{t.id}={node.value.value}@L{node.lineno}")

    owner_horizon_ok = True
    specific_violations: List[str] = []
    detail: Dict[str, Any] = {}
    singleton_disguise_count = 0

    fn_map = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}

    if worker_id == "W1":
        db = receipt["results"]["dynamic_prime_bank"]
        owner_horizon_ok = (db["dynamic_horizon"] >= isqrt_int(db["max_address"])) and (
            db["dynamic_horizon"] >= 1000000
        )

        cc_w1 = receipt["crosscheck_contrib"]["w1_cayley_omc_coset_scaling_mur_and_g8_gate"]
        t4b = receipt["results"]["track_4b_leg_quad_mur_47"]
        fn_fh = fn_map.get("advance_fullhead_and_correlated_mur_47")
        fn_z3 = fn_map.get("advance_zone3_nonsingleton_rstar_47")
        assert fn_fh is not None and fn_z3 is not None

        # BLK-R47-01 (G16): hardened non-vacuous singleton_cells_counted live-increment check
        # + zero artificial 1->2 upward mutation of n_st/nat_n_st inside strict fullhead MUR
        fh_ast = _audit_nonsingleton_ast_fn(fn_fh, forbid_n_st_upward_mutation=True)
        z3_ast = _audit_nonsingleton_ast_fn(fn_z3, forbid_n_st_upward_mutation=False)

        has_fh_blk_w_ge_48 = any(
            (isinstance(st, ast.Assert) and ("blk_w" in _expr_var_names(st.test)))
            or (
                isinstance(st, ast.If)
                and ("blk_w" in _expr_var_names(st.test))
                and any(isinstance(sub, ast.Raise) for sub in ast.walk(st))
            )
            for st in ast.walk(fn_fh)
        )

        # Allow pre_p1 = bisect_right_int(p1_24, qr) - bisect_left_int(p1_24, ql) strictly for
        # pre-widening singleton auditing (never feeding band_cap/cap_r1_comp/continue); forbid all
        # unwidened (ql, qr) bisects in cap counting or skip branches.
        unwidened_p1_bisect_hits: List[int] = []
        pre_p1_leaked_to_cap_or_skip = False
        for fn_chk in (fn_fh, fn_z3):
            allowed_pre_p1_call_ids: Set[int] = set()
            for sub_st in ast.walk(fn_chk):
                if (
                    isinstance(sub_st, ast.Assign)
                    and len(sub_st.targets) == 1
                    and isinstance(sub_st.targets[0], ast.Name)
                    and sub_st.targets[0].id == "pre_p1"
                ):
                    for c_nd in ast.walk(sub_st.value):
                        if (
                            isinstance(c_nd, ast.Call)
                            and _call_short_name(c_nd) in ("bisect_left_int", "bisect_right_int")
                            and len(c_nd.args) >= 2
                            and isinstance(c_nd.args[0], ast.Name)
                            and c_nd.args[0].id == "p1_24"
                        ):
                            allowed_pre_p1_call_ids.add(id(c_nd))
                if isinstance(sub_st, ast.AugAssign) and isinstance(sub_st.target, ast.Name):
                    if sub_st.target.id in ("band_cap", "cap_r1_comp") and ("pre_p1" in _expr_var_names(sub_st.value)):
                        pre_p1_leaked_to_cap_or_skip = True
                if isinstance(sub_st, ast.If) and ("pre_p1" in _expr_var_names(sub_st.test)):
                    if any(isinstance(x_c, ast.Continue) for x_c in ast.walk(sub_st)):
                        pre_p1_leaked_to_cap_or_skip = True
            for sub in ast.walk(fn_chk):
                if isinstance(sub, ast.Call) and _call_short_name(sub) in ("bisect_left_int", "bisect_right_int"):
                    if id(sub) in allowed_pre_p1_call_ids:
                        continue
                    if len(sub.args) >= 2 and isinstance(sub.args[0], ast.Name) and sub.args[0].id in ("p1_24", "arr"):
                        arg1 = sub.args[1]
                        if isinstance(arg1, ast.Name) and arg1.id in ("ql", "qr"):
                            unwidened_p1_bisect_hits.append(getattr(sub, "lineno", 0))

        mur_n1m = t4b["N1M_correlated_mur_macro_blocks"]
        z3_ctrl = t4b["zone3_N100k_plus126_control"]
        ch_ctrl = t4b["challenger_N104300_control"]
        diag_1to2 = mur_n1m.get("widened_1to2_diagnostic_only_not_nonsingleton", {})

        n1m_clean = (
            mur_n1m.get("singleton_cells_counted") == 0
            and mur_n1m.get("strict_mur_widened_1to2_cells") == 0
            and isinstance(diag_1to2, dict)
            and (diag_1to2.get("used_in_strict_nonsingleton_cap") is False)
            and int(mur_n1m.get("min_inner_block_width", 0)) >= 48
            and int(mur_n1m.get("post_open_blocks_soundness_violations", -1)) == 0
            and (mur_n1m.get("breaks_saturation") is False)
            and int(mur_n1m.get("floor", -1)) == 0
            and int(mur_n1m.get("total_internal_ops", 0)) == 1230715
            and z3_ctrl.get("singleton_cells_counted") == 0
            and z3_ctrl.get("pre_exact_singleton_nonzero") == 0
            and (z3_ctrl.get("preserves_zone3_plus126_floor") is True)
            and int(z3_ctrl.get("floor", 0)) == 126
            and int(ch_ctrl.get("violations", -1)) == 0
        )
        if not n1m_clean:
            singleton_disguise_count += 1
            specific_violations.append("W1:n1m_strict_nonsingleton_mur_or_controls_receipt_failed")
        if cc_w1.get("strip47_nonzero_singleton_cells_counted") != 0:
            singleton_disguise_count += 1
            specific_violations.append("W1:strip47_nonzero_singleton_cells_counted_nonzero")
        if unwidened_p1_bisect_hits or pre_p1_leaked_to_cap_or_skip:
            singleton_disguise_count += max(1, len(unwidened_p1_bisect_hits))
            specific_violations.append(
                f"W1:pre_widening_p1_24_bisect@{unwidened_p1_bisect_hits}_leak={pre_p1_leaked_to_cap_or_skip}"
            )
        ast_gates_ok = bool(fh_ast["passed"]) and bool(z3_ast["passed"]) and has_fh_blk_w_ge_48
        if not ast_gates_ok:
            singleton_disguise_count += 1
            specific_violations.append(
                f"W1:blk_r47_01_ast_gate_failed(fh={fh_ast},z3={z3_ast},blk_w48={has_fh_blk_w_ge_48})"
            )

        detail = {
            "singleton_strip_disguise_count": singleton_disguise_count,
            "strip47_nonzero_singleton_cells_counted": cc_w1.get("strip47_nonzero_singleton_cells_counted"),
            "strict_mur_widened_1to2_cells": mur_n1m.get("strict_mur_widened_1to2_cells"),
            "diag_1to2_used_in_strict_nonsingleton_cap": diag_1to2.get("used_in_strict_nonsingleton_cap"),
            "fh_nonsingleton_ast": fh_ast,
            "z3_nonsingleton_ast": z3_ast,
            "has_fh_blk_w_ge_48_guard": has_fh_blk_w_ge_48,
            "ast_fullhead_mur_zone3_nonsingleton_gates_ok": ast_gates_ok,
            "n1m_mur_and_controls_nonsingleton_clean": n1m_clean,
        }

    elif worker_id == "W2":
        db = receipt["results"]["dynamic_prime_bank_summary"]
        owner_horizon_ok = (db["covered_horizon"] >= 3603600) and (db.get("hardcoded_prime_limit_used") is False)

        fixed_1e8_hits: List[str] = []
        for top in tree.body:
            if isinstance(top, ast.FunctionDef) and top.name.startswith("self_audit"):
                continue
            for node in ast.walk(top):
                if isinstance(node, ast.BinOp) and isinstance(node.op, ast.FloorDiv):
                    if (
                        isinstance(node.right, ast.Constant)
                        and isinstance(node.right.value, int)
                        and node.right.value == 100000000
                        and isinstance(node.left, ast.Name)
                        and node.left.id in ("HI_SCALE", "GUARD_SCALE", "TICK_SCALE", "SCALE")
                    ):
                        fixed_1e8_hits.append(f"{node.left.id}//100000000@L{node.lineno}")

        nor_w2 = receipt["native_operator_receipts"]
        boole_suite = receipt["results"]["track_47_r1_explicit_cauchy_boole_and_hermite_tail"]
        boole_evals = int(nor_w2.get("boole_derivative_remainder_evals", 0))
        zero_1e8_ok = (
            len(fixed_1e8_hits) == 0
            and boole_evals > 0
            and (boole_suite.get("explicit_cauchy_boole_0_fixed_1e8_tols") is True)
            and (boole_suite.get("fixed_1e8_tolerances_used") == 0)
        )
        if not zero_1e8_ok:
            specific_violations.append(
                f"W2:fixed_1e8_check_failed(hits={fixed_1e8_hits},boole_evals={boole_evals})"
            )

        detail = {
            "hardcoded_prime_limit_used": db.get("hardcoded_prime_limit_used"),
            "covered_horizon": db.get("covered_horizon"),
            "fixed_1e8_ast_hits": fixed_1e8_hits,
            "fixed_1e8_tolerances_used": boole_suite.get("fixed_1e8_tolerances_used"),
            "boole_derivative_remainder_evals": boole_evals,
            "explicit_cauchy_boole_0_fixed_1e8_tols": boole_suite.get("explicit_cauchy_boole_0_fixed_1e8_tols"),
        }

    elif worker_id == "W3":
        pcb = receipt["results"]["track_47_gb_quad_controls_kw_omc_n3"]["physical_complete_bank_checks"]
        erh_res = receipt["results"]["track_47_r2_erh_ibp_bridge_and_8cond"]
        v21_d = erh_res["v21_guard01_max_D_check"]
        owner_horizon_ok = (
            all(bool(v.get("accepted")) and bool(v.get("horizon_ok")) for v in pcb.values())
            and bool(v21_d.get("accepted"))
            and int(v21_d.get("covered_horizon", 0)) >= 1801
        )

        fn_adv_gb = fn_map.get("advance_track_47_gb_quad_10B_and_wider_1B")
        fn_adv_rl = fn_map.get("advance_track_47_symbolic_empty_cycles_and_row_local_cutoffs")
        fn_erh = fn_map.get("run_track_47_r2_erh_ibp_bridge_and_8cond")
        fn_pi = fn_map.get("compute_aggregate_principal_integral_erh")
        assert fn_adv_gb is not None and fn_adv_rl is not None and fn_erh is not None and fn_pi is not None

        peek_hits: List[str] = []
        neg_min_mul_hits: List[str] = []
        sp_calls_in_adv: List[str] = []
        non_source_sp_calls: List[str] = []
        for fn_adv in (fn_adv_gb, fn_adv_rl):
            adv_names = {n.id for n in ast.walk(fn_adv) if isinstance(n, ast.Name)}
            for ph in sorted(
                adv_names.intersection(
                    {"head_hit", "own_l", "own_u", "r_live_idx", "w_exact", "facs_l", "facs_u", "global_bitmap"}
                )
            ):
                peek_hits.append(f"{fn_adv.name}:{ph}")
            for sub in ast.walk(fn_adv):
                if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Mult):
                    lhs_ids = _expr_var_names(sub.left)
                    rhs_ids = _expr_var_names(sub.right)
                    if any("minorant" in s.lower() or "floor" in s.lower() for s in (lhs_ids | rhs_ids)):
                        neg_min_mul_hits.append(f"{fn_adv.name}:mul_minorant@L{sub.lineno}")
                elif isinstance(sub, ast.Call) and _call_short_name(sub) == "classify_exact_species":
                    arg0 = sub.args[0] if sub.args else None
                    arg0_id = arg0.id if isinstance(arg0, ast.Name) else "<expr>"
                    sp_calls_in_adv.append(f"{fn_adv.name}@L{sub.lineno}:{arg0_id}")
                    if arg0_id not in ("q", "p", "p_o"):
                        non_source_sp_calls.append(f"{fn_adv.name}@L{sub.lineno}:{arg0_id}")

        unweighted_p_plus_1_hits: List[str] = []
        fixed_1e8_erh_hits: List[str] = []
        for fn_chk in (fn_erh, fn_pi):
            for sub in ast.walk(fn_chk):
                if isinstance(sub, ast.BinOp) and isinstance(sub.op, (ast.Div, ast.FloorDiv)):
                    if (
                        isinstance(sub.right, ast.BinOp)
                        and isinstance(sub.right.op, ast.Add)
                        and isinstance(sub.right.left, ast.Name)
                        and sub.right.left.id in ("p", "q")
                        and isinstance(sub.right.right, ast.Constant)
                        and sub.right.right.value == 1
                    ):
                        unweighted_p_plus_1_hits.append(f"div_p_plus_1@L{sub.lineno}")
                    if (
                        isinstance(sub.right, ast.Constant)
                        and isinstance(sub.right.value, int)
                        and sub.right.value == 100000000
                        and isinstance(sub.left, ast.Name)
                        and sub.left.id in ("TICK_SCALE", "SCALE", "HI_SCALE")
                    ):
                        fixed_1e8_erh_hits.append(f"{sub.left.id}//100000000@L{sub.lineno}")
                elif isinstance(sub, ast.Call) and _call_short_name(sub) in ("FractionPair", "iv_rat"):
                    if len(sub.args) >= 2:
                        den_arg = sub.args[1]
                        if (
                            isinstance(den_arg, ast.BinOp)
                            and isinstance(den_arg.op, ast.Add)
                            and isinstance(den_arg.left, ast.Name)
                            and den_arg.left.id in ("p", "q")
                            and isinstance(den_arg.right, ast.Constant)
                            and den_arg.right.value == 1
                        ):
                            unweighted_p_plus_1_hits.append(f"rat_p_plus_1@L{sub.lineno}")

        cc_w3 = receipt["crosscheck_contrib"]["w3_bilat_10B_wider_1B_local_forest_faces_and_8cond_erh"]
        lf_41m2a = erh_res["local_factor_41m2a_verification"]
        all_adv_no_bmp = all(
            bool(sl.get("advance_no_global_destination_bitmap"))
            for sl in receipt["results"]["track_47_gb_quad_10B_and_wider_1B_advance"]["slices"].values()
        ) and bool(
            receipt["results"]["track_47_local_forest_faces_advance"].get("advance_no_global_destination_bitmap")
        )
        all_cond_zero_1e8 = all(
            int(row["principal_integral"].get("fixed_1e8_tolerances_used", -1)) == 0
            for row in erh_res["conductors_8_rows"].values()
        )
        zero_unw_ok = (
            len(unweighted_p_plus_1_hits) == 0
            and (cc_w3.get("erh47_D3016843_comp_and_D3247003_prime_0_unweighted_sub") is True)
            and (lf_41m2a.get("zero_unweighted_1_over_p_plus_1_substitution") is True)
        )
        zero_1e8_w3_ok = len(fixed_1e8_erh_hits) == 0 and all_cond_zero_1e8
        if (
            len(peek_hits) > 0
            or len(neg_min_mul_hits) > 0
            or len(non_source_sp_calls) > 0
            or (not all_adv_no_bmp)
            or (not zero_unw_ok)
            or (not zero_1e8_w3_ok)
        ):
            specific_violations.append(
                f"W3:forensic_fail(peek={peek_hits},neg_mul={neg_min_mul_hits},"
                f"non_src_sp={non_source_sp_calls},no_bmp={all_adv_no_bmp},unw={zero_unw_ok},t1e8={zero_1e8_w3_ok})"
            )

        detail = {
            "advance_bitmap_peeking_hits": peek_hits,
            "advance_negative_minorant_mul_hits": neg_min_mul_hits,
            "advance_no_global_destination_bitmap_all_slices": all_adv_no_bmp,
            "advance_classify_exact_species_source_only_calls": sp_calls_in_adv,
            "non_source_species_calls_in_advance": non_source_sp_calls,
            "erh_unweighted_1_over_p_plus_1_ast_hits": unweighted_p_plus_1_hits,
            "zero_unweighted_1_over_p_plus_1_verified": zero_unw_ok,
            "erh_fixed_1e8_ast_hits": fixed_1e8_erh_hits,
            "erh_fixed_1e8_tolerances_used_all_zero": all_cond_zero_1e8,
        }

    artifact_found = (
        len(retired_or_sieve_def_hits) > 0
        or len(fixed_owner_cap_hits) > 0
        or (not owner_horizon_ok)
        or len(specific_violations) > 0
        or singleton_disguise_count > 0
    )
    return {
        "worker": worker_id,
        "retired_lane_or_textbook_sieve_defs": retired_or_sieve_def_hits,
        "fixed_owner_cap_hits": fixed_owner_cap_hits,
        "owner_horizon_ok": owner_horizon_ok,
        "specific_violations": specific_violations,
        "singleton_strip_disguise_count": singleton_disguise_count,
        "forensic_detail": detail,
        "artifact_found": artifact_found,
    }


def run_part_1_forensic_audit(
    bank: DynamicPrimeBankSet,
) -> Tuple[Dict[str, Any], Dict[str, ast.Module], Dict[str, Dict[str, Any]], Dict[str, Any]]:
    trees: Dict[str, ast.Module] = {}
    receipts: Dict[str, Dict[str, Any]] = {}
    worker_input_hashes: Dict[str, Any] = {}

    detected_coding_artifacts: List[Dict[str, Any]] = []
    artifacts_by_worker: Dict[str, int] = {"W1": 0, "W2": 0, "W3": 0}
    per_worker_table: Dict[str, Any] = {}
    singleton_disguise_total = 0

    for w_id, (py_name, rec_name) in WORKER_FILES.items():
        py_path = LAB_DIR.joinpath(py_name)
        rec_path = LAB_DIR.joinpath(rec_name)
        py_bytes, py_sha = sha256_file(py_path)
        rec_bytes, rec_sha = sha256_file(rec_path)
        worker_input_hashes[w_id] = {
            "script": py_name,
            "script_bytes": py_bytes,
            "script_sha256": py_sha,
            "receipt": rec_name,
            "receipt_bytes": rec_bytes,
            "receipt_sha256": rec_sha,
        }

        src = py_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_path))
        rec_raw_bytes = rec_path.read_bytes()
        rec_non_ascii = sum(1 for b in rec_raw_bytes if b >= 128)
        rec = json.loads(rec_raw_bytes.decode("utf-8"))
        OP_RECEIPTS["part1_receipt_audits"] += 1

        trees[w_id] = tree
        receipts[w_id] = rec

        ast_law = inspect_ast_nff_law_2c_plus(py_path)
        rec_floats = count_json_floats_recursive(rec)
        rec_timing = find_timing_artifacts_in_json(rec)
        nor = rec.get("native_operator_receipts", {})
        nor_ok = (
            isinstance(nor, dict)
            and len(nor) > 0
            and all(isinstance(v, int) and (not isinstance(v, bool)) and v > 0 for v in nor.values())
            and isinstance(nor.get("pulse_016_evaluations"), int)
            and nor.get("pulse_016_evaluations", 0) > 0
            and isinstance(nor.get("raster_pure_addition_steps"), int)
            and nor.get("raster_pure_addition_steps", 0) > 0
        )
        all_ok_flag = rec.get("all_checks_ok") is True
        pf_sha_ok = sha256_bytes(canonical_json_bytes(rec["prospective_forecast"])) == rec.get(
            "prospective_forecast_sha256"
        )
        res_sha_ok = sha256_bytes(canonical_json_bytes(rec["results"])) == rec.get("results_sha256")

        c1_prime_bank = _audit_hardcoded_prime_banks(tree, bank, w_id)
        c2_specifics = _audit_worker_forensic_specifics(tree, rec, w_id)
        singleton_disguise_total += int(c2_specifics["singleton_strip_disguise_count"])

        if c1_prime_bank["artifact_found"]:
            artifacts_by_worker[w_id] += 1
            detected_coding_artifacts.append(
                {"id": f"{w_id}-ART-PRIMEBANK", "worker": w_id, "detail": c1_prime_bank}
            )
        if c2_specifics["artifact_found"]:
            artifacts_by_worker[w_id] += 1
            detected_coding_artifacts.append(
                {"id": f"{w_id}-ART-FORENSIC-SPECIFIC", "worker": w_id, "detail": c2_specifics}
            )
        if (
            (not ast_law["audit_passed"])
            or (rec_floats > 0)
            or (rec_non_ascii > 0)
            or (len(rec_timing) > 0)
            or (not nor_ok)
            or (not all_ok_flag)
            or (not pf_sha_ok)
            or (not res_sha_ok)
        ):
            artifacts_by_worker[w_id] += 1
            detected_coding_artifacts.append(
                {
                    "id": f"{w_id}-ART-NFFLAW-OR-HASH",
                    "worker": w_id,
                    "detail": {
                        "ast_passed": ast_law["audit_passed"],
                        "rec_floats": rec_floats,
                        "rec_non_ascii": rec_non_ascii,
                        "rec_timing": rec_timing,
                        "nor_ok": nor_ok,
                        "all_checks_ok": all_ok_flag,
                        "pf_sha_ok": pf_sha_ok,
                        "res_sha_ok": res_sha_ok,
                    },
                }
            )

        per_worker_table[w_id] = {
            "script": py_name,
            "receipt": rec_name,
            "nff_law_2c_plus_ast": ast_law,
            "receipt_json_floats": rec_floats,
            "receipt_non_ascii_bytes": rec_non_ascii,
            "receipt_timing_hits": rec_timing,
            "native_operator_receipts_all_positive": nor_ok,
            "all_checks_ok": all_ok_flag,
            "prospective_and_results_sha256_verified": pf_sha_ok and res_sha_ok,
            "hardcoded_prime_bank_audit": c1_prime_bank,
            "worker_specific_forensic_audit": c2_specifics,
            "worker_artifact_count": artifacts_by_worker[w_id],
        }

    total_artifacts = len(detected_coding_artifacts)
    assert total_artifacts == sum(artifacts_by_worker.values())
    part1 = {
        "coding_artifacts_remaining": total_artifacts,
        "singleton_strip_disguise_count": singleton_disguise_total,
        "artifacts_by_worker": artifacts_by_worker,
        "detected_coding_artifacts": detected_coding_artifacts,
        "per_worker_audit": per_worker_table,
    }
    return part1, trees, receipts, worker_input_hashes


# =============================================================================
# 5. Part 2 -- Tightened ADV-R46-02 Key-Sensitive AST Data-Flow Liveness,
#    Conserved X-Axis Gate, & Canonical 5-Step Native-Layer Omission Gate
# =============================================================================


def _verify_carrier_body_nonstub(fn_node: ast.AST, kind: str) -> bool:
    if kind == "pulse_016":
        return any(isinstance(n, ast.FloorDiv) for n in ast.walk(fn_node)) and any(
            isinstance(n, ast.Sub) for n in ast.walk(fn_node)
        )
    if kind == "depth_049":
        return any(isinstance(n, ast.Call) for n in ast.walk(fn_node))
    if kind == "grid_qr":
        has_divmod_or_encode = any(
            isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("divmod", "qr_encode")
            for n in ast.walk(fn_node)
        )
        has_floordiv_mod = any(isinstance(n, ast.FloorDiv) for n in ast.walk(fn_node)) and any(
            isinstance(n, ast.Mod) for n in ast.walk(fn_node)
        )
        has_sub = any(isinstance(n, ast.Sub) for n in ast.walk(fn_node))
        return has_divmod_or_encode or has_floordiv_mod or has_sub
    if kind == "square_onset":
        return any(isinstance(n, ast.Mult) for n in ast.walk(fn_node)) and any(
            isinstance(n, (ast.Compare, ast.Call)) for n in ast.walk(fn_node)
        )
    if kind == "exact_species":
        strs = {n.value for n in ast.walk(fn_node) if isinstance(n, ast.Constant) and isinstance(n.value, str)}
        return ("P_A" in strs) and ("SQ_A" in strs) and ("C_A" in strs)
    if kind == "hadamard":
        return any(isinstance(n, ast.Attribute) and n.attr == "items" for n in ast.walk(fn_node)) and any(
            isinstance(n, ast.Mult) for n in ast.walk(fn_node)
        )
    return False


def _root_target_name(node: ast.AST) -> Optional[str]:
    cur: ast.AST = node
    while isinstance(cur, (ast.Subscript, ast.Attribute)):
        cur = cur.value
    return cur.id if isinstance(cur, ast.Name) else None


def _collect_load_names(node: ast.AST) -> Set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)}


def _is_non_container_compute(node: ast.AST) -> bool:
    return isinstance(
        node,
        (
            ast.BinOp,
            ast.Compare,
            ast.BoolOp,
            ast.UnaryOp,
            ast.IfExp,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        ),
    )


def _analyze_fn_carrier_liveness(
    fn_node: ast.AST,
    fn_label: str,
    check_pure_advance_factorize: bool,
    carrier_names: Set[str],
    pillar_map: Dict[str, Set[str]],
) -> Dict[str, Any]:
    """2-pass key-sensitive backward live-sink anti-theater analysis on a single function body
    (excluding nested defs), enforcing ADV-R46-02:
      - Unread/return-dict-only AugAssign accumulators (`UNREAD_AUGASSIGN`),
      - Return-dict-only & unread-dict-field sidecar variables (`RETURN_ONLY_SIDECAR`),
      - Direct inline carrier calls placed inside Return dict literals or unread dict fields,
      - Bare / underscore discards, UNREAD_DEAD, ASSERT_ONLY, and transitive advance factorize_exact.
    """
    OP_RECEIPTS["part2_liveness_anti_theater_checks"] += 1
    param_names: Set[str] = set()
    fn_args = getattr(fn_node, "args", None)
    if fn_args is not None:
        for arg_obj in list(getattr(fn_args, "posonlyargs", [])) + list(fn_args.args) + list(fn_args.kwonlyargs):
            param_names.add(arg_obj.arg)
        if fn_args.vararg is not None:
            param_names.add(fn_args.vararg.arg)
        if fn_args.kwarg is not None:
            param_names.add(fn_args.kwarg.arg)

    all_non_assert_loads: Set[str] = set()
    assert_loads: Set[str] = set()
    return_dict_loads: Set[str] = set()
    direct_return_names: Set[str] = set()
    dict_like_vars: Set[str] = set()
    non_dict_vars: Set[str] = set()
    non_str_keyed_dict_vars: Set[str] = set()
    live_str_keys_read: Set[str] = set()
    iterated_dict_vars: Set[str] = set()

    def _walk_p1(node: ast.AST, in_assert: bool, in_ret_dict: bool) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(node, ast.Assert):
            for ch in ast.iter_child_nodes(node):
                _walk_p1(ch, True, False)
            return
        if isinstance(node, ast.Return):
            if node.value is not None:
                if isinstance(node.value, ast.Dict):
                    _walk_p1(node.value, False, True)
                elif isinstance(node.value, ast.Name):
                    direct_return_names.add(node.value.id)
                    all_non_assert_loads.add(node.value.id)
                else:
                    _walk_p1(node.value, False, False)
            return
        if (not in_assert) and (not in_ret_dict):
            if (
                isinstance(node, ast.Subscript)
                and isinstance(node.slice, ast.Constant)
                and isinstance(node.slice.value, str)
                and isinstance(node.ctx, ast.Load)
            ):
                live_str_keys_read.add(node.slice.value)
            elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                if (
                    node.func.attr == "get"
                    and len(node.args) >= 1
                    and isinstance(node.args[0], ast.Constant)
                    and isinstance(node.args[0].value, str)
                ):
                    live_str_keys_read.add(node.args[0].value)
                elif node.func.attr in ("values", "items", "keys"):
                    rn_it = _root_target_name(node.func.value)
                    if rn_it is not None:
                        iterated_dict_vars.add(rn_it)
        if isinstance(node, ast.AugAssign):
            cur_t: ast.AST = node.target
            while isinstance(cur_t, (ast.Subscript, ast.Attribute)):
                if isinstance(cur_t, ast.Subscript):
                    _walk_p1(cur_t.slice, in_assert, in_ret_dict)
                cur_t = cur_t.value
            _walk_p1(node.value, in_assert, in_ret_dict)
            return
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    if isinstance(node.value, ast.Dict):
                        dict_like_vars.add(tgt.id)
                        if any(
                            (k_n is None) or (not (isinstance(k_n, ast.Constant) and isinstance(k_n.value, str)))
                            for k_n in node.value.keys
                        ):
                            non_str_keyed_dict_vars.add(tgt.id)
                    else:
                        non_dict_vars.add(tgt.id)
                elif isinstance(tgt, ast.Subscript):
                    rn_sub = _root_target_name(tgt)
                    if rn_sub is not None:
                        dict_like_vars.add(rn_sub)
                        if not (isinstance(tgt.slice, ast.Constant) and isinstance(tgt.slice.value, str)):
                            non_str_keyed_dict_vars.add(rn_sub)
                    cur_s: ast.AST = tgt
                    while isinstance(cur_s, (ast.Subscript, ast.Attribute)):
                        if isinstance(cur_s, ast.Subscript):
                            _walk_p1(cur_s.slice, in_assert, in_ret_dict)
                        cur_s = cur_s.value
            _walk_p1(node.value, in_assert, in_ret_dict)
            return
        if isinstance(node, ast.AnnAssign):
            if isinstance(node.target, ast.Name) and node.value is not None:
                if isinstance(node.value, ast.Dict):
                    dict_like_vars.add(node.target.id)
                    if any(
                        (k_n is None) or (not (isinstance(k_n, ast.Constant) and isinstance(k_n.value, str)))
                        for k_n in node.value.keys
                    ):
                        non_str_keyed_dict_vars.add(node.target.id)
                else:
                    non_dict_vars.add(node.target.id)
            if node.value is not None:
                _walk_p1(node.value, in_assert, in_ret_dict)
            return
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            if in_assert:
                assert_loads.add(node.id)
            else:
                all_non_assert_loads.add(node.id)
                if in_ret_dict:
                    return_dict_loads.add(node.id)
            return
        for ch in ast.iter_child_nodes(node):
            _walk_p1(ch, in_assert, in_ret_dict)

    for st in getattr(fn_node, "body", []):
        _walk_p1(st, False, False)

    str_keyed_dict_vars = (dict_like_vars - non_dict_vars) - non_str_keyed_dict_vars

    live_read_seeds: Set[str] = set()
    def_edges: Dict[str, Set[str]] = {}
    aug_targets: Set[str] = set()
    bare_expr_discard_hits: List[Dict[str, Any]] = []
    assigned_carrier_records: List[Tuple[int, List[str], List[str], str]] = []
    return_dict_inline_carrier_hits: List[Dict[str, Any]] = []
    direct_factorize_exact_hits: List[Dict[str, Any]] = []
    assert_direct_carrier_calls: List[Dict[str, Any]] = []
    direct_live_pillars: Set[str] = set()

    fac_names = {"factorize_exact", "factorize_exact_square_cutoff", "factorize_square_cutoff"}

    def _pillars_for_call(cname: str) -> Set[str]:
        return {pil for pil, names in pillar_map.items() if cname in names}

    def _scan_expr_calls(node: ast.AST, in_assert: bool, in_ret_dict: bool, in_live_sink: bool) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(node, ast.Call):
            cn = _call_short_name(node)
            if check_pure_advance_factorize and cn in fac_names:
                direct_factorize_exact_hits.append({"fn": fn_label, "lineno": node.lineno, "callee": cn})
            if cn in carrier_names:
                if in_assert:
                    assert_direct_carrier_calls.append(
                        {"fn": fn_label, "lineno": node.lineno, "callee": cn, "pillars": sorted(_pillars_for_call(cn))}
                    )
                elif in_ret_dict:
                    return_dict_inline_carrier_hits.append(
                        {
                            "fn": fn_label,
                            "lineno": node.lineno,
                            "callee": cn,
                            "reason": "RETURN_ONLY_SIDECAR",
                            "pillars": sorted(_pillars_for_call(cn)),
                        }
                    )
                elif in_live_sink:
                    direct_live_pillars.update(_pillars_for_call(cn))
        for ch in ast.iter_child_nodes(node):
            _scan_expr_calls(ch, in_assert, in_ret_dict, in_live_sink)

    def _collect_dict_rhs_key_sensitive(dict_node: ast.Dict, tgt_var: str) -> Set[str]:
        is_iter = tgt_var in iterated_dict_vars
        live_rhs_vars: Set[str] = set()
        for k_n, v_n in zip(dict_node.keys, dict_node.values):
            if k_n is not None:
                live_rhs_vars.update(_collect_load_names(k_n))
            if v_n is None:
                continue
            if (not is_iter) and isinstance(k_n, ast.Constant) and isinstance(k_n.value, str):
                if k_n.value in live_str_keys_read:
                    if isinstance(v_n, ast.Dict):
                        live_rhs_vars.update(_collect_dict_rhs_key_sensitive(v_n, tgt_var))
                    else:
                        live_rhs_vars.update(_collect_load_names(v_n))
                else:
                    return_dict_loads.update(_collect_load_names(v_n))
                    _scan_expr_calls(v_n, False, True, False)
            else:
                if isinstance(v_n, ast.Dict):
                    live_rhs_vars.update(_collect_dict_rhs_key_sensitive(v_n, tgt_var))
                else:
                    live_rhs_vars.update(_collect_load_names(v_n))
        return live_rhs_vars

    def _walk_stmt_p2(st: ast.stmt) -> None:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(st, ast.Assert):
            _scan_expr_calls(st.test, True, False, False)
            if st.msg is not None:
                _scan_expr_calls(st.msg, True, False, False)
            return
        if isinstance(st, ast.Return):
            if st.value is not None:
                if isinstance(st.value, ast.Dict):
                    _scan_expr_calls(st.value, False, True, False)
                elif isinstance(st.value, ast.Name):
                    if st.value.id not in str_keyed_dict_vars:
                        live_read_seeds.add(st.value.id)
                else:
                    live_read_seeds.update(_collect_load_names(st.value))
                    _scan_expr_calls(st.value, False, False, True)
            return
        if isinstance(st, (ast.If, ast.While)):
            live_read_seeds.update(_collect_load_names(st.test))
            _scan_expr_calls(st.test, False, False, True)
            for b_st in st.body:
                _walk_stmt_p2(b_st)
            for b_st in st.orelse:
                _walk_stmt_p2(b_st)
            return
        if isinstance(st, ast.For):
            live_read_seeds.update(_collect_load_names(st.iter))
            _scan_expr_calls(st.iter, False, False, True)
            for b_st in st.body:
                _walk_stmt_p2(b_st)
            for b_st in st.orelse:
                _walk_stmt_p2(b_st)
            return
        if isinstance(st, ast.Try):
            for b_st in st.body:
                _walk_stmt_p2(b_st)
            for h_obj in st.handlers:
                for b_st in h_obj.body:
                    _walk_stmt_p2(b_st)
            for b_st in st.orelse:
                _walk_stmt_p2(b_st)
            for b_st in st.finalbody:
                _walk_stmt_p2(b_st)
            return
        if isinstance(st, ast.With):
            for w_item in st.items:
                live_read_seeds.update(_collect_load_names(w_item.context_expr))
                _scan_expr_calls(w_item.context_expr, False, False, True)
            for b_st in st.body:
                _walk_stmt_p2(b_st)
            return
        if isinstance(st, ast.Raise):
            for ch in ast.iter_child_nodes(st):
                live_read_seeds.update(_collect_load_names(ch))
                _scan_expr_calls(ch, False, False, True)
            return
        if isinstance(st, ast.Expr):
            if isinstance(st.value, ast.Call):
                cn = _call_short_name(st.value)
                if cn in carrier_names:
                    bare_expr_discard_hits.append({"fn": fn_label, "lineno": st.lineno, "callee": cn})
                if check_pure_advance_factorize and cn in fac_names:
                    direct_factorize_exact_hits.append({"fn": fn_label, "lineno": st.lineno, "callee": cn})
                if isinstance(st.value.func, ast.Attribute):
                    recv = _root_target_name(st.value.func.value)
                    rhs_v: Set[str] = set()
                    for a_arg in st.value.args:
                        if isinstance(a_arg, ast.Dict) and recv is not None and recv not in param_names and (not recv.isupper()):
                            rhs_v.update(_collect_dict_rhs_key_sensitive(a_arg, recv))
                        else:
                            rhs_v.update(_collect_load_names(a_arg))
                    for kw_arg in st.value.keywords:
                        rhs_v.update(_collect_load_names(kw_arg.value))
                    if recv is not None:
                        if recv in param_names or recv.isupper():
                            live_read_seeds.update(rhs_v)
                            _scan_expr_calls(st.value, False, False, True)
                        else:
                            def_edges.setdefault(recv, set()).update(rhs_v)
                            rhs_cs_m = [
                                _call_short_name(sub)
                                for sub in ast.walk(st.value)
                                if isinstance(sub, ast.Call) and _call_short_name(sub) in carrier_names
                            ]
                            if rhs_cs_m:
                                assigned_carrier_records.append((st.lineno, [recv], rhs_cs_m, "method_mut"))
            return
        if isinstance(st, ast.AugAssign):
            tgt_a = _root_target_name(st.target)
            idx_vars_a: Set[str] = set()
            cur_a: ast.AST = st.target
            while isinstance(cur_a, (ast.Subscript, ast.Attribute)):
                if isinstance(cur_a, ast.Subscript):
                    idx_vars_a.update(_collect_load_names(cur_a.slice))
                cur_a = cur_a.value
            rhs_vars_a = _collect_load_names(st.value)
            rhs_cs_a: List[str] = []
            for sub in ast.walk(st.value):
                if isinstance(sub, ast.Call):
                    cn_a = _call_short_name(sub)
                    if cn_a in carrier_names:
                        rhs_cs_a.append(cn_a)
                    if check_pure_advance_factorize and cn_a in fac_names:
                        direct_factorize_exact_hits.append({"fn": fn_label, "lineno": sub.lineno, "callee": cn_a})
            if tgt_a is not None:
                if tgt_a in param_names or tgt_a.isupper():
                    live_read_seeds.update(rhs_vars_a | idx_vars_a)
                    _scan_expr_calls(st.value, False, False, True)
                else:
                    aug_targets.add(tgt_a)
                    def_edges.setdefault(tgt_a, set()).update(rhs_vars_a | idx_vars_a)
                    if rhs_cs_a:
                        assigned_carrier_records.append((st.lineno, [tgt_a], rhs_cs_a, "augassign"))
            return
        if isinstance(st, (ast.Assign, ast.AnnAssign)):
            val = st.value
            if val is None:
                return
            tgts = st.targets if isinstance(st, ast.Assign) else [st.target]
            t_names: List[str] = []
            idx_vars_s: Set[str] = set()
            for tgt in tgts:
                if isinstance(tgt, (ast.Subscript, ast.Attribute)):
                    rn_t = _root_target_name(tgt)
                    if rn_t is not None and rn_t != "_":
                        t_names.append(rn_t)
                    cur_s2: ast.AST = tgt
                    while isinstance(cur_s2, (ast.Subscript, ast.Attribute)):
                        if isinstance(cur_s2, ast.Subscript):
                            idx_vars_s.update(_collect_load_names(cur_s2.slice))
                        cur_s2 = cur_s2.value
                else:
                    for sub_t in ast.walk(tgt):
                        if isinstance(sub_t, ast.Name) and isinstance(sub_t.ctx, ast.Store) and sub_t.id != "_":
                            t_names.append(sub_t.id)
            calls_in_rhs: List[str] = []
            for sub in ast.walk(val):
                if isinstance(sub, ast.Call):
                    cn = _call_short_name(sub)
                    if cn in carrier_names:
                        calls_in_rhs.append(cn)
                    if check_pure_advance_factorize and cn in fac_names:
                        direct_factorize_exact_hits.append({"fn": fn_label, "lineno": sub.lineno, "callee": cn})
            if calls_in_rhs and len(t_names) == 0:
                bare_expr_discard_hits.append(
                    {"fn": fn_label, "lineno": st.lineno, "callee": calls_in_rhs[0], "kind": "underscore_discard"}
                )
                return
            for tn in t_names:
                if isinstance(val, ast.Dict):
                    rhs_vars_eff = _collect_dict_rhs_key_sensitive(val, tn)
                else:
                    rhs_vars_eff = _collect_load_names(val)
                if tn in param_names or tn.isupper():
                    live_read_seeds.update(rhs_vars_eff | idx_vars_s)
                    _scan_expr_calls(val, False, False, True)
                else:
                    def_edges.setdefault(tn, set()).update(rhs_vars_eff | idx_vars_s)
                    if (
                        (tn in all_non_assert_loads)
                        and (tn not in aug_targets)
                        and (len(calls_in_rhs) == 0)
                        and _is_non_container_compute(val)
                    ):
                        live_read_seeds.update(rhs_vars_eff | idx_vars_s)
            if calls_in_rhs and len(t_names) > 0 and (not isinstance(val, ast.Dict)):
                assigned_carrier_records.append((st.lineno, t_names, calls_in_rhs, "assign"))
            return
        for ch in ast.iter_child_nodes(st):
            if isinstance(ch, ast.stmt):
                _walk_stmt_p2(ch)

    for st in getattr(fn_node, "body", []):
        _walk_stmt_p2(st)

    return_sidecar_vars = set(return_dict_loads) | (direct_return_names & str_keyed_dict_vars)
    live_vars: Set[str] = set(live_read_seeds)
    dq_live: deque[str] = deque(live_read_seeds)
    while dq_live:
        v_cur = dq_live.popleft()
        for src_v in def_edges.get(v_cur, ()):
            if src_v not in live_vars:
                live_vars.add(src_v)
                dq_live.append(src_v)

    rev_edges: Dict[str, Set[str]] = {}
    for tgt_k, src_set in def_edges.items():
        for s_k in src_set:
            rev_edges.setdefault(s_k, set()).add(tgt_k)

    def _reaches_unread_aug(var_name: str) -> bool:
        vis_a: Set[str] = {var_name}
        q_a: deque[str] = deque([var_name])
        while q_a:
            u = q_a.popleft()
            if u in aug_targets and u not in live_vars:
                return True
            for nxt in rev_edges.get(u, ()):
                if nxt not in vis_a:
                    vis_a.add(nxt)
                    q_a.append(nxt)
        return False

    def _reaches_return_sidecar(var_name: str) -> bool:
        vis_r: Set[str] = {var_name}
        q_r: deque[str] = deque([var_name])
        while q_r:
            u = q_r.popleft()
            if u in return_sidecar_vars:
                return True
            for nxt in rev_edges.get(u, ()):
                if nxt not in vis_r:
                    vis_r.add(nxt)
                    q_r.append(nxt)
        return False

    live_pillars: Set[str] = set(direct_live_pillars)
    assert_only_or_dead_hits: List[Dict[str, Any]] = []
    unread_augassign_hits: List[Dict[str, Any]] = []
    return_only_sidecar_hits: List[Dict[str, Any]] = []

    for ln, t_names, c_calls, kind in assigned_carrier_records:
        live_targets = [nm for nm in t_names if nm in live_vars]
        if len(live_targets) > 0:
            for cn in c_calls:
                live_pillars.update(_pillars_for_call(cn))
        else:
            if kind == "augassign" or any((nm in aug_targets) or _reaches_unread_aug(nm) for nm in t_names):
                reason = "UNREAD_AUGASSIGN"
            elif any(_reaches_return_sidecar(nm) for nm in t_names):
                reason = "RETURN_ONLY_SIDECAR"
            elif any(nm in assert_loads for nm in t_names):
                reason = "ASSERT_ONLY"
            else:
                reason = "UNREAD_DEAD"
            hit_rec = {"fn": fn_label, "lineno": ln, "reason": reason, "targets": t_names, "callees": c_calls}
            assert_only_or_dead_hits.append(hit_rec)
            if reason == "UNREAD_AUGASSIGN":
                unread_augassign_hits.append(hit_rec)
            elif reason == "RETURN_ONLY_SIDECAR":
                return_only_sidecar_hits.append(hit_rec)

    fn_liveness_ok = (
        len(bare_expr_discard_hits) == 0
        and len(assert_only_or_dead_hits) == 0
        and len(return_dict_inline_carrier_hits) == 0
        and len(direct_factorize_exact_hits) == 0
    )
    return {
        "fn": fn_label,
        "carrier_assigns_checked": len(assigned_carrier_records),
        "bare_expr_discard_hits": bare_expr_discard_hits,
        "assert_only_or_dead_hits": assert_only_or_dead_hits,
        "unread_augassign_hits": unread_augassign_hits,
        "return_only_sidecar_hits": return_only_sidecar_hits,
        "return_dict_inline_carrier_hits": return_dict_inline_carrier_hits,
        "assert_direct_carrier_calls": assert_direct_carrier_calls,
        "direct_factorize_exact_hits": direct_factorize_exact_hits,
        "live_pillars": sorted(live_pillars),
        "fn_liveness_ok": fn_liveness_ok,
    }


def _extract_defined_and_called_symbols(tree: ast.Module) -> Tuple[Set[str], Set[str]]:
    defined: Set[str] = set()
    called: Set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            defined.add(node.name)
        elif isinstance(node, ast.Call):
            cn = _call_short_name(node)
            if cn:
                called.add(cn)
    return defined, called


def audit_native_layer_omission_gate_single(
    worker_id: str,
    nla: Dict[str, Any],
    defined_syms: Optional[Set[str]],
    called_syms: Optional[Set[str]],
) -> Dict[str, Any]:
    """Audit canonical 5-step `native_layer_audit` (`steps: {1_absorb..5_bound_residual}`),
    K-orial vs power-primorial disambiguation, justified `omitted_layers`, and strict AST
    defined-AND-called verification of every symbol in every step's `used_symbols`.
    """
    OP_RECEIPTS["part2_native_layer_omission_checks"] += 1
    failures: List[str] = []

    if not isinstance(nla, dict) or len(nla) == 0:
        return {
            "worker": worker_id,
            "passed": False,
            "failures": ["missing_native_layer_audit"],
            "steps_found": [],
            "total_used_symbols_verified": 0,
            "omitted_count": 0,
            "unjustified_omissions": 0,
        }

    steps_obj = nla.get("steps")
    if not isinstance(steps_obj, dict):
        return {
            "worker": worker_id,
            "passed": False,
            "failures": ["missing_steps_dict"],
            "steps_found": [],
            "total_used_symbols_verified": 0,
            "omitted_count": 0,
            "unjustified_omissions": 0,
        }

    expected_keys = set(CANONICAL_5_STEP_KEYS)
    found_keys = set(steps_obj.keys())
    missing_steps = sorted(expected_keys - found_keys)
    extra_steps = sorted(found_keys - expected_keys)
    if missing_steps:
        failures.append(f"missing_pipeline_steps:{missing_steps}")
    if extra_steps:
        failures.append(f"extra_pipeline_steps:{extra_steps}")

    korial_dis = nla.get("korial_vs_power_primorial_disambiguated") is True
    all_om_just = nla.get("all_omitted_layers_justified") is True
    zero_unj = nla.get("zero_unjustified_omissions") is True
    top_unj = nla.get("unjustified_omissions")
    if not korial_dis:
        failures.append("korial_vs_power_primorial_disambiguated_not_true")
    if not all_om_just:
        failures.append("all_omitted_layers_justified_not_true")
    if not zero_unj:
        failures.append("zero_unjustified_omissions_not_true")
    if top_unj != 0:
        failures.append(f"top_unjustified_omissions_nonzero:{top_unj}")

    omitted_total = 0
    unjustified_count = 0
    used_sym_verified_total = 0
    undefined_syms: List[str] = []
    uncalled_syms: List[str] = []

    for sk in CANONICAL_5_STEP_KEYS:
        sv = steps_obj.get(sk)
        if not isinstance(sv, dict):
            continue
        desc = str(sv.get("description", "")).strip()
        if len(desc) < 20:
            failures.append(f"empty_description:{sk}")
        if sv.get("unjustified_omissions") != 0:
            failures.append(f"step_unjustified_omissions_nonzero:{sk}")
        us = sv.get("used_symbols")
        if not isinstance(us, list) or len(us) == 0:
            failures.append(f"empty_used_symbols:{sk}")
        else:
            for sym in us:
                sym_s = str(sym).strip()
                if len(sym_s) == 0:
                    failures.append(f"blank_used_symbol:{sk}")
                    continue
                if defined_syms is not None and sym_s not in defined_syms:
                    undefined_syms.append(f"{sk}:{sym_s}")
                if called_syms is not None and sym_s not in called_syms:
                    uncalled_syms.append(f"{sk}:{sym_s}")
                used_sym_verified_total += 1
        om_list = sv.get("omitted_layers")
        if not isinstance(om_list, list) or len(om_list) == 0:
            failures.append(f"missing_omitted_layers:{sk}")
        else:
            for item in om_list:
                omitted_total += 1
                if not isinstance(item, dict):
                    unjustified_count += 1
                    failures.append(f"invalid_omitted_entry:{sk}")
                    continue
                lyr = str(item.get("layer", "")).strip()
                just = str(item.get("justification", "")).strip()
                if len(lyr) == 0 or len(just) < 15:
                    unjustified_count += 1
                    failures.append(f"unjustified_omission:{sk}:{lyr or '<blank>'}")

    if undefined_syms:
        failures.append(f"used_symbols_not_defined_in_ast:{undefined_syms}")
    if uncalled_syms:
        failures.append(f"used_symbols_not_called_in_ast:{uncalled_syms}")

    passed = len(failures) == 0
    return {
        "worker": worker_id,
        "passed": passed,
        "steps_found": sorted(found_keys),
        "exact_5_step_keys": found_keys == expected_keys,
        "korial_vs_power_primorial_disambiguated": korial_dis,
        "all_omitted_layers_justified": all_om_just,
        "zero_unjustified_omissions": zero_unj and (top_unj == 0),
        "total_used_symbols_verified": used_sym_verified_total,
        "undefined_symbols": undefined_syms,
        "uncalled_symbols": uncalled_syms,
        "omitted_count": omitted_total,
        "unjustified_omissions": unjustified_count,
        "failures": failures,
    }


def _run_synthetic_anti_theater_selftest(
    carrier_names: Set[str], pillar_map: Dict[str, Set[str]]
) -> Dict[str, Any]:
    """6/6 mandatory negative synthetic anti-theater self-tests (incl. ADV-R46-02 Case 6:
    return-dict-only sidecar + unread AugAssign accumulator + inline return-dict carrier call)
    + genuine live 4-pillar positive control (Case 7) + runtime Euclidean-while detector self-test.
    """
    required_4 = set(pillar_map.keys())
    code_cases: Dict[str, Tuple[str, str, bool]] = {
        "1_bare_and_underscore_discard_theater": (
            "def advance_bad_discard(x):\n"
            "    _ = qr_mul(24, (0, 5), (0, x))\n"
            "    return x\n",
            "advance_bad_discard",
            False,
        ),
        "2_unread_dead_carrier_var_theater": (
            "def advance_bad_unread(pa, pb):\n"
            "    unused_h = hadamard_mul(pa, pb)\n"
            "    return pa\n",
            "advance_bad_unread",
            False,
        ),
        "3_assert_only_carrier_var_theater": (
            "def advance_bad_assert_only(x):\n"
            "    sp = classify_exact_species(x)\n"
            "    assert sp == 'P_A'\n"
            "    return x\n",
            "advance_bad_assert_only",
            False,
        ),
        "4_transitive_advance_factorize_exact_theater": (
            "def _helper_hidden_fac(x, bank):\n"
            "    return len(bank.factorize_exact(x))\n"
            "def advance_bad_trans_fac(x, bank):\n"
            "    return _helper_hidden_fac(x, bank)\n",
            "advance_bad_trans_fac",
            False,
        ),
        "6_return_dict_sidecar_and_unread_augassign_theater": (
            "def advance_bad_sidecar_and_augassign(x):\n"
            "    acc = 0\n"
            "    acc += depth_band_049(5, 0, x)\n"
            "    carry_var = qr_mul(24, (0, 5), (0, x))\n"
            "    return {'acc': acc, 'sidecar': carry_var, 'inline_sp': classify_exact_species(x)}\n",
            "advance_bad_sidecar_and_augassign",
            False,
        ),
        "7_genuine_live_4pillar_positive_control": (
            "def advance_good_live_4pillar(x, pa, pb):\n"
            "    tw, rs, uc, rm = grid_coord_wave_shear(24, 5, x)\n"
            "    c_mul = qr_mul(24, (tw, rs), (0, 5))\n"
            "    db = depth_band_049(5, 0, x)\n"
            "    pf = proper_flicker_165(5, x)\n"
            "    sp = classify_exact_species(x)\n"
            "    inter = hadamard_mul(pa, pb)\n"
            "    score = c_mul[0] * 24 + c_mul[1] + len(inter)\n"
            "    if pf == 1 and db != 0 and sp == 'P_A':\n"
            "        score += uc + rm\n"
            "    if score < 0:\n"
            "        raise ValueError('negative score')\n"
            "    return {'score': score}\n",
            "advance_good_live_4pillar",
            True,
        ),
    }

    case_results: Dict[str, Any] = {}
    all_ok = True
    neg6_passed = 0

    for case_name, (code, entry_fn, expected_full_pass) in code_cases.items():
        mod = ast.parse(code, filename=f"<selftest:{case_name}>")
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        dcalls: Dict[str, Set[str]] = {}
        for nm, fn in fn_map.items():
            dcalls[nm] = {
                _call_short_name(c) for c in ast.walk(fn) if isinstance(c, ast.Call) and _call_short_name(c) in fn_map
            }
        vis: Set[str] = {entry_fn}
        dq: deque[str] = deque([entry_fn])
        while dq:
            cur = dq.popleft()
            for nxt in dcalls.get(cur, ()):
                if nxt not in vis:
                    vis.add(nxt)
                    dq.append(nxt)

        disc_hits: List[Dict[str, Any]] = []
        dead_hits: List[Dict[str, Any]] = []
        aug_hits: List[Dict[str, Any]] = []
        side_hits: List[Dict[str, Any]] = []
        inl_hits: List[Dict[str, Any]] = []
        fac_hits: List[Dict[str, Any]] = []
        live_pils: Set[str] = set()
        for nm in sorted(vis):
            rep = _analyze_fn_carrier_liveness(fn_map[nm], nm, True, carrier_names, pillar_map)
            disc_hits.extend(rep["bare_expr_discard_hits"])
            dead_hits.extend(rep["assert_only_or_dead_hits"])
            aug_hits.extend(rep["unread_augassign_hits"])
            side_hits.extend(rep["return_only_sidecar_hits"])
            inl_hits.extend(rep["return_dict_inline_carrier_hits"])
            fac_hits.extend(rep["direct_factorize_exact_hits"])
            live_pils.update(rep["live_pillars"])

        has_all_4 = required_4.issubset(live_pils)
        full_pass = (
            (len(disc_hits) == 0)
            and (len(dead_hits) == 0)
            and (len(inl_hits) == 0)
            and (len(fac_hits) == 0)
            and has_all_4
        )
        matched = full_pass == expected_full_pass
        if case_name == "1_bare_and_underscore_discard_theater":
            matched = matched and (len(disc_hits) == 1)
        elif case_name == "2_unread_dead_carrier_var_theater":
            matched = matched and (len(dead_hits) == 1) and (dead_hits[0]["reason"] == "UNREAD_DEAD")
        elif case_name == "3_assert_only_carrier_var_theater":
            matched = matched and (len(dead_hits) == 1) and (dead_hits[0]["reason"] == "ASSERT_ONLY")
        elif case_name == "4_transitive_advance_factorize_exact_theater":
            matched = matched and (len(fac_hits) == 1) and (fac_hits[0]["fn"] == "_helper_hidden_fac")
        elif case_name == "6_return_dict_sidecar_and_unread_augassign_theater":
            matched = (
                matched
                and (len(aug_hits) == 1)
                and (aug_hits[0]["reason"] == "UNREAD_AUGASSIGN")
                and (len(side_hits) == 1)
                and (side_hits[0]["reason"] == "RETURN_ONLY_SIDECAR")
                and (len(inl_hits) == 1)
                and (len(live_pils) == 0)
            )
        elif case_name == "7_genuine_live_4pillar_positive_control":
            matched = matched and has_all_4 and (len(dead_hits) == 0) and (len(inl_hits) == 0)

        if not matched:
            all_ok = False
        if case_name.startswith(("1_", "2_", "3_", "4_", "6_")) and matched:
            neg6_passed += 1
        case_results[case_name] = {
            "expected_full_gate_pass": expected_full_pass,
            "observed_full_gate_pass": full_pass,
            "selftest_case_passed": matched,
            "bare_or_underscore_discard_hits": len(disc_hits),
            "assert_only_or_dead_hits": len(dead_hits),
            "unread_augassign_hits": len(aug_hits),
            "return_only_sidecar_hits": len(side_hits),
            "return_dict_inline_carrier_hits": len(inl_hits),
            "transitive_factorize_hits": len(fac_hits),
            "live_pillars": sorted(live_pils),
        }

    # Case 5: Unjustified omitted layer + missing 4_transfer step + korial disambig false + undefined symbol
    bad_nla = {
        "korial_vs_power_primorial_disambiguated": False,
        "all_omitted_layers_justified": False,
        "zero_unjustified_omissions": False,
        "unjustified_omissions": 1,
        "steps": {
            "1_absorb": {
                "description": "Synthetic step 1 absorb test description.",
                "used_symbols": ["ghost_undefined_symbol"],
                "omitted_layers": [{"layer": "PadeLog", "justification": ""}],
                "unjustified_omissions": 1,
            },
            "2_resolve": {
                "description": "Synthetic step 2 resolve test description.",
                "used_symbols": ["qr_mul"],
                "omitted_layers": [{"layer": "NoneLayer", "justification": "Short"}],
                "unjustified_omissions": 0,
            },
            "3_eliminate": {
                "description": "Synthetic step 3 eliminate test description.",
                "used_symbols": ["b_pulse_z"],
                "omitted_layers": [{"layer": "Legacy", "justification": "Explicitly quarantined under LAW-4."}],
                "unjustified_omissions": 0,
            },
            "5_bound_residual": {
                "description": "Synthetic step 5 bound residual test description.",
                "used_symbols": ["hadamard_mul"],
                "omitted_layers": [{"layer": "Uniform", "justification": "Honest open symbolic boundary."}],
                "unjustified_omissions": 0,
            },
        },
    }
    bad_nla_res = audit_native_layer_omission_gate_single(
        "SYNTH_BAD_NLA", bad_nla, {"qr_mul", "b_pulse_z", "hadamard_mul"}, {"qr_mul", "b_pulse_z", "hadamard_mul"}
    )
    case5_ok = (
        (bad_nla_res["passed"] is False)
        and (bad_nla_res["unjustified_omissions"] >= 2)
        and any("missing_pipeline_steps" in f for f in bad_nla_res["failures"])
        and ("korial_vs_power_primorial_disambiguated_not_true" in bad_nla_res["failures"])
        and any("used_symbols_not_defined_in_ast" in f for f in bad_nla_res["failures"])
    )
    if case5_ok:
        neg6_passed += 1
    else:
        all_ok = False
    case_results["5_unjustified_omitted_layer_and_missing_step_theater"] = {
        "expected_full_gate_pass": False,
        "observed_full_gate_pass": bool(bad_nla_res["passed"]),
        "selftest_case_passed": case5_ok,
        "failures_detected": bad_nla_res["failures"],
    }

    # ADV-R47-03 (G17): 5/5 negative + 1 positive Euclidean-while detector self-tests
    euc_snippets: Dict[str, Tuple[str, bool]] = {
        "tuple_swap": ("while y:\n    x, y = y, x % y\n", True),
        "temp_var": ("while y:\n    _, r = divmod(x, y)\n    x, y = y, r\n", True),
        "reverse_order_tmp": ("while y:\n    r = x % y\n    x = y\n    y = r\n", True),
        "augassign_mod_swap": ("while b > 0:\n    a %= b\n    a, b = b, a\n", True),
        "presaved_temp_alias": ("while b != 0:\n    t = b\n    b = a % b\n    a = t\n", True),
        "positive_prime_peeling": ("while rem % p == 0:\n    rem //= p\n", False),
    }
    euc_cases: Dict[str, Any] = {}
    euc_neg_caught = 0
    euc_detector_ok = True
    for e_name, (e_src, exp_caught) in euc_snippets.items():
        w_node = ast.parse(e_src).body[0]
        assert isinstance(w_node, ast.While)
        hit = _detect_euclidean_while(w_node)
        caught = hit is not None
        ok_e = caught == exp_caught
        if exp_caught and caught:
            euc_neg_caught += 1
        if not ok_e:
            euc_detector_ok = False
        euc_cases[e_name] = {
            "expected_caught": exp_caught,
            "detected_tag": hit,
            "passed": ok_e,
        }
    if not euc_detector_ok or euc_neg_caught != 5:
        all_ok = False

    # BLK-R47-01 (G16): synthetic anti-disguise self-tests for dead-zero singleton_cells_counted & 1->2 widening
    ns_snippets: Dict[str, Tuple[str, bool]] = {
        "dead_zero_singleton_theater": (
            "def fake_dead_zero_mur():\n"
            "    singleton_cells_counted = 0\n"
            "    assert singleton_cells_counted == 0\n"
            "    return singleton_cells_counted\n",
            False,
        ),
        "artificial_1to2_if_widening_theater": (
            "def fake_widen_if_mur(n_st):\n"
            "    singleton_cells_counted = 0\n"
            "    if n_st < 2:\n"
            "        n_st = 2\n"
            "    if n_st < 2:\n"
            "        singleton_cells_counted += 1\n"
            "    if singleton_cells_counted != 0:\n"
            "        raise ValueError('bad')\n"
            "    return n_st\n",
            False,
        ),
        "artificial_1to2_augassign_theater": (
            "def fake_widen_aug_mur(n_st):\n"
            "    singleton_cells_counted = 0\n"
            "    if n_st == 1:\n"
            "        n_st += 1\n"
            "    if n_st < 2:\n"
            "        singleton_cells_counted += 1\n"
            "    assert singleton_cells_counted == 0\n"
            "    return n_st\n",
            False,
        ),
        "legitimate_live_nonsingleton_positive": (
            "def good_strict_mur(n_st):\n"
            "    singleton_cells_counted = 0\n"
            "    if n_st < 2:\n"
            "        singleton_cells_counted += 1\n"
            "        return 0\n"
            "    if singleton_cells_counted != 0:\n"
            "        raise ValueError('bad')\n"
            "    return n_st\n",
            True,
        ),
    }
    ns_cases: Dict[str, Any] = {}
    ns_neg_caught = 0
    ns_selftest_ok = True
    for ns_name, (ns_src, exp_pass) in ns_snippets.items():
        fn_nd = ast.parse(ns_src).body[0]
        assert isinstance(fn_nd, ast.FunctionDef)
        res_ns = _audit_nonsingleton_ast_fn(fn_nd, forbid_n_st_upward_mutation=True)
        ok_ns = bool(res_ns["passed"]) == exp_pass
        if (not exp_pass) and (not bool(res_ns["passed"])):
            ns_neg_caught += 1
        if not ok_ns:
            ns_selftest_ok = False
        ns_cases[ns_name] = {
            "expected_pass": exp_pass,
            "observed_pass": bool(res_ns["passed"]),
            "has_live_singleton_increment": bool(res_ns["has_live_singleton_increment"]),
            "n_st_upward_mutation_hits": res_ns["n_st_upward_mutation_hits"],
            "passed": ok_ns,
        }
    if not ns_selftest_ok or ns_neg_caught != 3:
        all_ok = False

    assert all_ok and neg6_passed == 6, f"Synthetic anti-theater selftest failed: {case_results}"
    return {
        "negative_selftests_caught": neg6_passed,
        "negative_selftests_total": 6,
        "negative_selftests_passed_6_of_6": neg6_passed == 6,
        "positive_control_passed": bool(case_results["7_genuine_live_4pillar_positive_control"]["selftest_case_passed"]),
        "euclidean_while_detector_selftest_passed": euc_detector_ok,
        "euclidean_while_negative_forms_caught": euc_neg_caught,
        "euclidean_while_negative_forms_total": 5,
        "euclidean_while_5_of_5_selftest_passed": euc_detector_ok and (euc_neg_caught == 5),
        "euclidean_while_cases": euc_cases,
        "nonsingleton_anti_disguise_negative_caught": ns_neg_caught,
        "nonsingleton_anti_disguise_negative_total": 3,
        "nonsingleton_anti_disguise_selftest_passed": ns_selftest_ok and (ns_neg_caught == 3),
        "nonsingleton_anti_disguise_cases": ns_cases,
        "selftest_all_passed": all_ok,
        "cases": case_results,
    }


def _audit_conserved_xaxis_invariant_gate(receipts: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Verify Conserved X-Axis Invariant & mandatory negative controls across W1, W2, W3:
      - W1: s=5,p=15 Z=10 mod 25, 175/245 marked Mane, p|bc Legendre guard, n=63 d=8,
            11 vs 41 mod 30, 4*W_N sharpness, A*(4,4)=72 nmid 24, 120+1=121
      - W2: conserved tile spans > 0 across all 10 anchors, S10 3x3 det = -35, LS-G16 det = -1
      - W3: #168 x = 35 incomplete-bank control, E = 4,194,306 row-local discovery-vs-replay split
    """
    OP_RECEIPTS["part2_xaxis_invariant_checks"] += 1
    w1_r = receipts["W1"]["results"]
    w2_r = receipts["W2"]["results"]
    w3_r = receipts["W3"]["results"]

    t1_adv = w1_r["track_1_cayley_omc_47"]["advance"]
    mod25 = t1_adv["directional_fuss_and_mod25_guard"]["mod25_negative_control"]
    bc_wits = t1_adv["unified_legendre_discriminant_and_bc_guard"]["bc_guard_witnesses"]
    t2_adv = w1_r["track_2_typed_chiral_powerqr_47"]["advance"]
    n63 = t2_adv["guarded_power_qr_carry"]["negative_control_63_d8"]
    tc_aff = t2_adv["typed_chiral_affine_cosets"]
    t3_adv = w1_r["track_3_coset_scaling_47"]["advance"]
    n_rows = t3_adv["factorial_primorial_scaling_N2_to_11"]
    div_ch = t3_adv["unified_divisibility_chain"]
    v121 = t3_adv["void_vs_prime_guard_31_vs_121"]
    t4a_po = w1_r["track_4a_g8_flog_and_carrier_gate_47"]["post_open_chiral_and_fixed_point_probe"]
    t4a_gate = w1_r["track_4a_g8_flog_and_carrier_gate_47"]["skill_g8_promotion_gate"]

    w1_xaxis_ok = (
        (mod25["s"] == 5 and mod25["p"] == 15 and mod25["E"] == 20 and mod25["W"] == 75 and mod25["spurious_Z"] == 10)
        and (mod25["reduced_roots_mod5_after_absorber_g5"] == [1, 3])
        and (t4a_po["marked_175_245_unmarked_sum"] == 0)
        and (t4a_gate["target_G2_live_carrier_fixed_point"]["marked_mane_175_245_control_preserved"] is True)
        and (len(bc_wits) == 3 and {w["case"] for w in bc_wits} == {
            "p_div_c_only", "p_div_b_only", "p_div_both_b_and_c_forces_p_div_T"
        })
        and (n63["n"] == 63 and n63["d"] == 8 and n63["forward_QR"] == [7, 7] and n63["reciprocal_QR"] == [9, 0])
        and (tc_aff["mod30_chi4_flip_control_ok"] is True and tc_aff["mod24_chi4_lock_ok"] is True)
        and (len(n_rows) == 10 and all(r["sharp_8WN_rem_at_a1_j2"] == 4 * r["W_N"] for r in n_rows))
        and (div_ch["sharp_control_Astar_4_4"] == 72 and div_ch["sharp_control_4_factorial"] == 24)
        and (div_ch["sharp_control_72_nmid_24"] is True)
        and (v121["x_31_proper_flicker_7"] == 0 and v121["x_121_proper_flicker_11"] == 1)
        and (v121["x_121_grid_120"] == [1, 1, 11, 0])
    )

    m_10b = w2_r["track_47_r1_all10B_mesh172_204_and_pole_tail"]
    m_lg = w2_r["track_47_linear_OD_mirrored_gram_matvec"]
    ls_g16 = m_lg["ls_g16_negative_controls"]
    w2_xaxis_ok = (
        (len(m_10b["per_anchor_tile_spans"]) == 10)
        and all(int(v) > 0 for v in m_10b["per_anchor_tile_spans"].values())
        and (m_10b["s10_odd_3x3_det_neg35_negative_control_ok"] is True)
        and (m_10b["s10_exact_congruence_violations"] == 0)
        and (m_10b["channel_mixing_violations"] == 0)
        and (ls_g16["E6_S24_p2_Gamma_12"] == [[-2, 1], [1, 0]])
        and (ls_g16["E6_S24_p2_det"] == -1)
        and (ls_g16["E6_S24_p2_is_PSD"] is False)
        and (ls_g16["controls_OD_matvec_discrepancies"] == 0)
        and (ls_g16["controls_verified"] is True)
    )

    x35 = w3_r["track_47_gb_quad_controls_kw_omc_n3"]["x35_bank_incompleteness_control"]
    e4m_adv = w3_r["track_47_local_forest_faces_advance"]["anchor_E4194306_row_local_forecast"]
    e4m_po = w3_r["track_47_local_forest_faces_verification_and_post_open"]["anchor_E4194306_post_open_audit"]
    w3_post = w3_r["track_47_gb_quad_post_open_audit"]
    w3_erh = w3_r["track_47_r2_erh_ibp_bridge_and_8cond"]

    w3_xaxis_ok = (
        (x35["x"] == 35 and x35["control_verified"] is True and x35["qr_mul_5_7_decoded"] == 35)
        and (x35["reflected_from_100"] == 65 and x35["proper_flicker_5_on_35"] is True)
        and (x35["proper_flicker_7_on_35"] is False and x35["hadamard_leaked_contains_35"] is True)
        and (e4m_adv["E"] == 4194306 and e4m_adv["rows_count"] == 226)
        and (e4m_adv["prior_checks_uncontracted"] == 25640 and e4m_adv["prior_checks_contracted"] == 3406)
        and (e4m_adv["discovery_scan_source_checks_through_997"] == 37516)
        and (e4m_adv["row_local_greedy"]["discovery_scan_source_checks_separated"] == 37516)
        and (e4m_adv["row_local_greedy"]["replay_source_checks"] == 6936)
        and (e4m_adv["row_local_greedy"]["floor"] == 49 and e4m_adv["uniform_curves"]["661"]["floor"] == 67)
        and (e4m_po["violations"] == 0 and e4m_po["supply_opened"] == 140336)
        and (w3_post["soundness_violations"] == 0 and w3_post["cofactor_rank_contraction_violations"] == 0)
        and (w3_erh["signed_flog_violations"] == 0)
    )

    gate_ok = w1_xaxis_ok and w2_xaxis_ok and w3_xaxis_ok
    return {
        "conserved_xaxis_gate_passed": gate_ok,
        "w1_mod25_175_bc_n63_mod30_4WN_Astar72_121_ok": w1_xaxis_ok,
        "w2_10B_tile_spans_s10_neg35_and_ls_g16_det_neg1_ok": w2_xaxis_ok,
        "w3_x35_and_E4194306_discovery_vs_replay_split_ok": w3_xaxis_ok,
    }


def run_part_2_liveness_xaxis_and_layer_gate(
    trees: Dict[str, ast.Module],
    receipts: Dict[str, Dict[str, Any]],
    wset_nla: Dict[str, Any],
    wset_tree: ast.Module,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    grid_010_013_names = {
        "grid_coord_wave_shear",
        "qr_grid",
        "native_wheel_product_lift_shear",
        "qr_mul",
        "qr_sub_borrow",
        "target_reflection_grid_borrow",
    }
    depth_049_flicker_names = {
        "depth_pulse",
        "depth_band",
        "depth_pulse_049",
        "depth_band_049",
        "band_pass_049",
        "reconstructed_pulse_049",
        "b_pulse_z",
        "proper_flicker",
        "proper_flicker_onset",
        "proper_square_onset_flicker",
        "proper_flicker_165",
        "proper_flicker_bit",
        "active_switch_165",
    }
    species_names = {
        "classify_exact_species",
        "classify_species_14",
        "classify_exact_species_026_027",
        "rsc_species_classify",
        "rsc_profile",
    }
    hadamard_names = {
        "hadamard_mul",
        "pos_poly_hadamard",
        "pos_poly_diff",
        "wa_poly_hadamard_mul",
        "poly_intersect",
        "poly_union",
        "poly_diff",
    }
    all_carrier_names = grid_010_013_names | depth_049_flicker_names | species_names | hadamard_names
    pillar_map: Dict[str, Set[str]] = {
        "grid_010_013": grid_010_013_names,
        "depth_049_flicker_165": depth_049_flicker_names,
        "exact_species": species_names,
        "hadamard": hadamard_names,
    }
    required_4_pillars = set(pillar_map.keys())

    selftest = _run_synthetic_anti_theater_selftest(all_carrier_names, pillar_map)
    xaxis_gate = _audit_conserved_xaxis_invariant_gate(receipts)

    matrix: Dict[str, Any] = {}
    layer_gate_per_worker: Dict[str, Any] = {}
    all_workers_liveness_passed = bool(selftest["selftest_all_passed"]) and bool(
        xaxis_gate["conserved_xaxis_gate_passed"]
    )
    total_producers = 0
    total_producers_passed = 0
    total_liveness_passed = 0

    for w_id, (py_name, _) in WORKER_FILES.items():
        tree = trees[w_id]
        fn_nodes: Dict[str, ast.AST] = {}
        short_to_qnames: Dict[str, List[str]] = {}
        parent_map: Dict[str, str] = {}

        def _collect(node: ast.AST, scope: str = "") -> None:
            for ch in ast.iter_child_nodes(node):
                if isinstance(ch, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    qn = f"{scope}.{ch.name}" if scope else ch.name
                    fn_nodes[qn] = ch
                    short_to_qnames.setdefault(ch.name, []).append(qn)
                    parent_map[qn] = scope
                    _collect(ch, qn)
                elif isinstance(ch, ast.ClassDef):
                    qn = f"{scope}.{ch.name}" if scope else ch.name
                    _collect(ch, qn)
                else:
                    _collect(ch, scope)

        _collect(tree)

        direct_calls: Dict[str, Set[str]] = {}
        for qn, fn in fn_nodes.items():
            raw_calls: Set[str] = set()

            def _walk_body(n: ast.AST) -> None:
                for ch in ast.iter_child_nodes(n):
                    if isinstance(ch, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                        continue
                    if isinstance(ch, ast.Call):
                        raw_calls.add(_call_short_name(ch))
                    _walk_body(ch)

            _walk_body(fn)
            resolved: Set[str] = set()
            for cname in raw_calls:
                child_qn = f"{qn}.{cname}"
                if child_qn in fn_nodes:
                    resolved.add(child_qn)
                elif parent_map[qn] and f"{parent_map[qn]}.{cname}" in fn_nodes:
                    resolved.add(f"{parent_map[qn]}.{cname}")
                elif cname in fn_nodes:
                    resolved.add(cname)
                elif cname in short_to_qnames:
                    for cand in short_to_qnames[cname]:
                        resolved.add(cand)
            direct_calls[qn] = resolved

        def _reachable(start_qn: str) -> Set[str]:
            vis: Set[str] = set()
            dq: deque[str] = deque([start_qn])
            while dq:
                cur = dq.popleft()
                for nxt in direct_calls.get(cur, ()):
                    if nxt not in vis:
                        vis.add(nxt)
                        dq.append(nxt)
            return vis

        carrier_body_checks: Dict[str, bool] = {}
        for qn, fn in fn_nodes.items():
            sh = qn.split(".")[-1]
            if sh == "b_pulse_z":
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "pulse_016")
            elif sh in ("depth_pulse", "depth_band", "depth_pulse_049", "depth_band_049", "band_pass_049"):
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "depth_049")
            elif sh in ("grid_coord_wave_shear", "qr_grid", "qr_mul", "qr_sub_borrow", "target_reflection_grid_borrow"):
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "grid_qr")
            elif sh in ("proper_flicker", "proper_flicker_onset", "proper_square_onset_flicker", "proper_flicker_165", "proper_flicker_bit"):
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "square_onset")
            elif sh in ("classify_exact_species", "classify_species_14", "classify_exact_species_026_027", "rsc_species_classify"):
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "exact_species")
            elif sh in ("hadamard_mul", "pos_poly_hadamard", "wa_poly_hadamard_mul", "poly_intersect"):
                direct_ok = _verify_carrier_body_nonstub(fn, "hadamard")
                if not direct_ok and sh == "poly_intersect":
                    callees = {
                        _call_short_name(sub)
                        for sub in ast.walk(fn)
                        if isinstance(sub, ast.Call)
                    }
                    direct_ok = any(
                        cn in ("hadamard_mul", "pos_poly_hadamard", "wa_poly_hadamard_mul")
                        and cn in fn_nodes
                        and _verify_carrier_body_nonstub(fn_nodes[cn], "hadamard")
                        for cn in callees
                    )
                    if not direct_ok:
                        direct_ok = any(isinstance(sub, ast.Attribute) and sub.attr == "items" for sub in ast.walk(fn))
                carrier_body_checks[qn] = direct_ok

        fn_liveness_cache: Dict[str, Dict[str, Any]] = {}
        for qn, fn in fn_nodes.items():
            sh = qn.split(".")[-1]
            if sh in all_carrier_names:
                continue
            fn_liveness_cache[qn] = _analyze_fn_carrier_liveness(
                fn, qn, True, all_carrier_names, pillar_map
            )

        producers = sorted(
            [qn for qn in fn_nodes if qn.split(".")[-1].startswith(PRODUCER_PREFIXES)],
            key=lambda qn: getattr(fn_nodes[qn], "lineno", 0),
        )
        main_reachable = _reachable("main") if "main" in fn_nodes else set()

        producer_rows: Dict[str, Any] = {}
        union_reachable_from_producers: Set[str] = set()
        worker_all_producers_pass = len(producers) > 0

        for prod_qn in producers:
            OP_RECEIPTS["part2_callgraph_producers_audited"] += 1
            total_producers += 1
            reach = _reachable(prod_qn)
            union_reachable_from_producers.update(reach)
            reach_with_self = reach | {prod_qn}
            short_reach = {x.split(".")[-1] for x in reach_with_self}

            grid_hits = sorted(short_reach.intersection(grid_010_013_names))
            depth_flk_hits = sorted(short_reach.intersection(depth_049_flicker_names))
            sp_hits = sorted(short_reach.intersection(species_names))
            had_hits = sorted(short_reach.intersection(hadamard_names))

            reaches_grid = bool(short_reach & {"grid_coord_wave_shear", "qr_grid"}) and bool(
                short_reach & {"qr_mul", "qr_sub_borrow", "target_reflection_grid_borrow", "qr_grid"}
            )
            reaches_049_flk = bool(
                short_reach & {"depth_pulse", "depth_band", "depth_pulse_049", "depth_band_049"}
            ) and bool(
                short_reach & {"proper_flicker", "proper_flicker_onset", "proper_square_onset_flicker", "proper_flicker_165", "proper_flicker_bit"}
            )
            reaches_sp = len(sp_hits) > 0
            reaches_had = len(had_hits) > 0
            reached_by_main = prod_qn in main_reachable

            bare_discards: List[Dict[str, Any]] = []
            dead_or_assert: List[Dict[str, Any]] = []
            unread_augassigns: List[Dict[str, Any]] = []
            return_only_sidecars: List[Dict[str, Any]] = []
            return_inline_carriers: List[Dict[str, Any]] = []
            assert_direct_calls: List[Dict[str, Any]] = []
            direct_fac_hits: List[Dict[str, Any]] = []
            live_pillars_trans: Set[str] = set()
            live_assigns_checked = 0

            is_pure_adv_prod = prod_qn.split(".")[-1].startswith(PURE_ADVANCE_PREFIXES)
            for fn_qn in sorted(reach_with_self):
                rep = fn_liveness_cache.get(fn_qn)
                if rep is None:
                    continue
                live_assigns_checked += rep["carrier_assigns_checked"]
                bare_discards.extend(rep["bare_expr_discard_hits"])
                dead_or_assert.extend(rep["assert_only_or_dead_hits"])
                unread_augassigns.extend(rep["unread_augassign_hits"])
                return_only_sidecars.extend(rep["return_only_sidecar_hits"])
                return_inline_carriers.extend(rep["return_dict_inline_carrier_hits"])
                assert_direct_calls.extend(rep["assert_direct_carrier_calls"])
                live_pillars_trans.update(rep["live_pillars"])
                if is_pure_adv_prod:
                    direct_fac_hits.extend(rep["direct_factorize_exact_hits"])

            missing_live_pillars = sorted(required_4_pillars - live_pillars_trans)
            assert_only_missing_pillar_calls = [
                h for h in assert_direct_calls if any(p in missing_live_pillars for p in h["pillars"])
            ]

            liveness_ok = (
                len(bare_discards) == 0
                and len(dead_or_assert) == 0
                and len(return_inline_carriers) == 0
                and len(direct_fac_hits) == 0
                and required_4_pillars.issubset(live_pillars_trans)
            )
            if liveness_ok:
                total_liveness_passed += 1

            prod_pass = (
                reaches_grid
                and reaches_049_flk
                and reaches_sp
                and reaches_had
                and reached_by_main
                and liveness_ok
            )
            if prod_pass:
                total_producers_passed += 1
            else:
                worker_all_producers_pass = False

            producer_rows[prod_qn] = {
                "lineno": getattr(fn_nodes[prod_qn], "lineno", 0),
                "direct_callee_count": len(direct_calls[prod_qn]),
                "transitive_callee_count": len(reach),
                "reachable_from_main": reached_by_main,
                "grid_010_013_callees": grid_hits,
                "depth_049_flicker_callees": depth_flk_hits,
                "exact_species_callees": sp_hits,
                "hadamard_callees": had_hits,
                "live_carrier_assigns_checked": live_assigns_checked,
                "live_pillars_transitive": sorted(live_pillars_trans),
                "missing_live_pillars": missing_live_pillars,
                "bare_expr_discard_hits": bare_discards,
                "assert_only_or_dead_hits": dead_or_assert,
                "unread_augassign_hits": unread_augassigns,
                "return_only_sidecar_hits": return_only_sidecars,
                "return_dict_inline_carrier_hits": return_inline_carriers,
                "assert_only_missing_pillar_calls": assert_only_missing_pillar_calls,
                "direct_factorize_exact_hits": direct_fac_hits,
                "liveness_anti_theater_passed": liveness_ok,
                "passed": prod_pass,
            }

        defined_core = sorted(qn for qn in fn_nodes if qn.split(".")[-1] in all_carrier_names)
        orphaned_core = [qn for qn in defined_core if qn not in union_reachable_from_producers]
        orphaned_from_main = [qn for qn in defined_core if qn not in main_reachable]
        all_nonstub = len(carrier_body_checks) >= 6 and all(carrier_body_checks.values())
        worker_gate_ok = (
            worker_all_producers_pass
            and all_nonstub
            and (len(orphaned_core) == 0)
            and (len(orphaned_from_main) == 0)
        )
        if not worker_gate_ok:
            all_workers_liveness_passed = False

        def_syms_w, call_syms_w = _extract_defined_and_called_symbols(tree)
        nla_rep = audit_native_layer_omission_gate_single(
            w_id, receipts[w_id].get("native_layer_audit", {}), def_syms_w, call_syms_w
        )
        layer_gate_per_worker[w_id] = nla_rep

        matrix[w_id] = {
            "script": py_name,
            "total_functions_parsed": len(fn_nodes),
            "producer_count": len(producers),
            "producers_passed": sum(1 for r in producer_rows.values() if r["passed"]),
            "producers_liveness_anti_theater_passed": sum(
                1 for r in producer_rows.values() if r["liveness_anti_theater_passed"]
            ),
            "carrier_nonstub_ast_checks": carrier_body_checks,
            "orphaned_core_carriers": orphaned_core,
            "worker_callgraph_gate_passed": worker_gate_ok,
            "producers": producer_rows,
        }

    wset_def_syms, wset_call_syms = _extract_defined_and_called_symbols(wset_tree)
    wset_nla_rep = audit_native_layer_omission_gate_single("W_SET", wset_nla, wset_def_syms, wset_call_syms)
    layer_gate_per_worker["W_SET"] = wset_nla_rep
    native_layer_omission_gate_passed = all(
        bool(layer_gate_per_worker[k]["passed"]) for k in ("W1", "W2", "W3", "W_SET")
    )

    summary = {
        "active_carrier_callgraph_and_xaxis_gate_passed": all_workers_liveness_passed,
        "native_layer_omission_gate_passed": native_layer_omission_gate_passed,
        "active_carrier_liveness_xaxis_and_layer_gate_passed": (
            all_workers_liveness_passed and native_layer_omission_gate_passed
        ),
        "total_producers_audited": total_producers,
        "total_producers_passed": total_producers_passed,
        "total_producers_liveness_anti_theater_passed": total_liveness_passed,
        "synthetic_anti_theater_selftest": selftest,
        "conserved_xaxis_invariant_gate": xaxis_gate,
        "native_layer_omission_gate_by_worker": layer_gate_per_worker,
        "per_worker_callgraph_passed": {w: matrix[w]["worker_callgraph_gate_passed"] for w in ("W1", "W2", "W3")},
    }
    return summary, matrix


# =============================================================================
# 6. Part 3 -- Full Skill G8 Gate Evaluation & Exact 45-Field
#    CROSSCHECK_R47_S32 Assembly + Literal Schema Lock
# =============================================================================


def _flatten_crosscheck_leaves_47(obj: Dict[str, Any]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in obj.items():
        if isinstance(v, dict) and k in CROSSCHECK_SECTIONS:
            for sk, sv in v.items():
                out[f"{k}.{sk}"] = sv
        else:
            out[k] = v
    return out


def _is_rat_pair_dict(obj: Any) -> bool:
    return (
        isinstance(obj, dict)
        and set(obj.keys()) == {"num", "den"}
        and isinstance(obj["num"], int)
        and (not isinstance(obj["num"], bool))
        and isinstance(obj["den"], int)
        and (not isinstance(obj["den"], bool))
        and obj["den"] > 0
    )


def run_part_3_g8_gate_and_crosscheck_45_lock(
    receipts: Dict[str, Dict[str, Any]],
    part1: Dict[str, Any],
    part2_summary: Dict[str, Any],
    recon_zero_disc: bool,
    lift_zero_viol: bool,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    OP_RECEIPTS["part3_g8_and_crosscheck_checks"] += 1

    # 1. Independently evaluate Full Skill G8 Gate strictly from W1 verified outputs + W_SET verification
    t4a = receipts["W1"]["results"]["track_4a_g8_flog_and_carrier_gate_47"]
    w1_gate = t4a["skill_g8_promotion_gate"]
    adv_flog = t4a["advance_flog"]
    po_g2 = t4a["post_open_chiral_and_fixed_point_probe"]
    w1_cc = receipts["W1"]["crosscheck_contrib"]["w1_cayley_omc_coset_scaling_mur_and_g8_gate"]

    g1_all6_le_1e18 = (
        (w1_cc.get("g8_47_flog_all6_anchors_le_1e18_incl_A24") is True)
        and (adv_flog.get("all6_anchors_le_1e18_incl_A24") is True)
        and (adv_flog.get("anchors_passed_le_1e18") == 6)
        and (len(adv_flog.get("flog_rows", [])) == 6)
        and all(bool(r.get("geode_1step_meets_1e18")) for r in adv_flog["flog_rows"])
    )
    g1_beats_atanh = (
        (w1_cc.get("g8_47_flog_beats_atanh_same_task_ops") is True)
        and (adv_flog.get("beats_atanh_same_task_ops") is True)
        and (int(adv_flog["total_ops_geode_1step"]) < int(adv_flog["total_ops_adaptive_atanh_bisection"]))
        and (int(adv_flog["total_ops_geode_1step"]) < int(adv_flog["total_ops_16term_atanh_bisection"]))
        and (int(adv_flog["total_ops_geode_1step"]) < int(adv_flog["total_ops_newton_atanh"]))
    )
    target_g1_closed = g1_all6_le_1e18 and g1_beats_atanh and recon_zero_disc

    g2_live_fp_found = bool(w1_cc.get("g8_47_live_carrier_fixed_point_law_found")) or bool(
        po_g2.get("live_carrier_fixed_point_law_found")
    )
    g2_controls_block = (
        (po_g2.get("marked_175_245_unmarked_sum") == 0)
        and any(r["A"] == 24 and r["unnormalized_pole_singular"] is True for r in po_g2["chiral_rows"])
    )
    # Run 47 has 0 .lean edits and G-2 finds no live carrier fixed-point law
    run47_lean_edits_verified = False
    skill_g8_full_promotion_ready = (
        target_g1_closed
        and g2_live_fp_found
        and (not g2_controls_block)
        and run47_lean_edits_verified
        and (int(part1["coding_artifacts_remaining"]) == 0)
        and bool(part2_summary["active_carrier_liveness_xaxis_and_layer_gate_passed"])
    )
    assert target_g1_closed is True
    assert g2_live_fp_found is False
    assert skill_g8_full_promotion_ready is False
    assert w1_gate["ready_for_full_G8"] is False
    assert w1_gate["verdict"] == "NARROW_G8_ONLY"

    g8_verification = {
        "skill_g8_full_promotion_ready": skill_g8_full_promotion_ready,
        "verdict": "NARROW_G8_ONLY",
        "target_G1_flog_inverse_closed": target_g1_closed,
        "target_G1_all6_anchors_le_1e18_incl_A24": g1_all6_le_1e18,
        "target_G1_beats_atanh_same_task_ops": g1_beats_atanh,
        "target_G1_ops_summary": {
            "geode_1step": int(adv_flog["total_ops_geode_1step"]),
            "adaptive_atanh_bisection": int(adv_flog["total_ops_adaptive_atanh_bisection"]),
            "bisection_16term": int(adv_flog["total_ops_16term_atanh_bisection"]),
            "newton_atanh": int(adv_flog["total_ops_newton_atanh"]),
        },
        "target_G2_live_carrier_fixed_point_law_found": g2_live_fp_found,
        "target_G2_controls_175_245_and_A24_M1_1_preserved": g2_controls_block,
        "run47_lean_edits_count": 0,
        "matches_w1_verdict_and_flag": (
            w1_gate["verdict"] == "NARROW_G8_ONLY" and w1_gate["ready_for_full_G8"] is False
        ),
        "blocking_reasons_holding_narrow_g8_only": [
            "Target G-2 open: g8_47_live_carrier_fixed_point_law_found is false (marked Mane 175/245 and A=24 M_1=1 pole controls still block an unproved physical prime-carrier fixed-point law).",
            "Run 47 executes strictly in research lab mode with 0 .lean edits.",
        ],
    }

    # 2. Assemble the exact 45-field consolidated CROSSCHECK_R47_S32 JSON
    w1_sec = dict(receipts["W1"]["crosscheck_contrib"]["w1_cayley_omc_coset_scaling_mur_and_g8_gate"])
    w2_sec = dict(receipts["W2"]["crosscheck_contrib"]["w2_linear_gram_weighted_weil_and_allk_dilation"])
    w3_sec = dict(receipts["W3"]["crosscheck_contrib"]["w3_bilat_10B_wider_1B_local_forest_faces_and_8cond_erh"])
    wset_sec = {
        "coding_artifacts_remaining": int(part1["coding_artifacts_remaining"]),
        "active_carrier_liveness_xaxis_and_layer_gate_passed": bool(
            part2_summary["active_carrier_liveness_xaxis_and_layer_gate_passed"]
        ),
        "independent_dynamic_reconstruction_0_discrepancies": bool(recon_zero_disc),
        "cosmic_intensional_lift_1e6_to_1e24_0_viol": bool(lift_zero_viol),
        "skill_g8_full_promotion_ready": bool(skill_g8_full_promotion_ready),
    }
    consolidated_cc: Dict[str, Any] = {
        "schema_id": "CROSSCHECK_R47_S32",
        "native_layer_omission_audit_passed": bool(part2_summary["native_layer_omission_gate_passed"]),
        "w1_cayley_omc_coset_scaling_mur_and_g8_gate": w1_sec,
        "w2_linear_gram_weighted_weil_and_allk_dilation": w2_sec,
        "w3_bilat_10B_wider_1B_local_forest_faces_and_8cond_erh": w3_sec,
        "w_set_audit_and_full_g8_gate": wset_sec,
    }

    # 3. Literal 45-field key-for-key set equality assertion (ZERO extra, ZERO missing, ZERO renamed!)
    root_actual = set(consolidated_cc.keys())
    extra_keys: List[str] = sorted(root_actual - EXPECTED_CROSSCHECK_R47_S32_ROOT)
    missing_keys: List[str] = sorted(EXPECTED_CROSSCHECK_R47_S32_ROOT - root_actual)

    section_counts: Dict[str, int] = {}
    for sec_name in CROSSCHECK_SECTIONS:
        exp_sub = EXPECTED_CROSSCHECK_R47_S32_SECTIONS[sec_name]
        act_sub = set(consolidated_cc[sec_name].keys())
        section_counts[sec_name] = len(act_sub)
        for ek in sorted(act_sub - exp_sub):
            extra_keys.append(f"{sec_name}.{ek}")
        for mk in sorted(exp_sub - act_sub):
            missing_keys.append(f"{sec_name}.{mk}")

    flat_leaves = _flatten_crosscheck_leaves_47(consolidated_cc)
    leaf_key_count = len(flat_leaves)

    # Strict type lock on all rational-pair and integer fields
    types_ok = (
        consolidated_cc["schema_id"] == "CROSSCHECK_R47_S32"
        and isinstance(consolidated_cc["native_layer_omission_audit_passed"], bool)
        and _is_rat_pair_dict(w1_sec["strip47_N1M_correlated_mur_macro_cap_over_R"])
        and _is_rat_pair_dict(w2_sec["r1_47_max_all_dim_certified_Leff"])
        and _is_rat_pair_dict(w2_sec["r1_47_min_all_dim_margin_after_tail"])
        and isinstance(w1_sec["strip47_nonzero_singleton_cells_counted"], int)
        and isinstance(w1_sec["strip47_N1M_correlated_mur_macro_floor"], int)
        and isinstance(w1_sec["strip47_N1M_total_internal_ops"], int)
        and isinstance(w3_sec["bilat47_hard_E10B_sub_sqrtU_best_0pct_z1_floor"], int)
        and isinstance(w3_sec["bilat47_wider_E1B_c499_nonempty_Ltail_floor"], int)
        and isinstance(w3_sec["bilat47_wider_E1B_c997_nonempty_Ltail_floor"], int)
        and isinstance(wset_sec["coding_artifacts_remaining"], int)
    )

    exact_45_field_schema_lock = (
        len(extra_keys) == 0
        and len(missing_keys) == 0
        and leaf_key_count == 45
        and section_counts["w1_cayley_omc_coset_scaling_mur_and_g8_gate"] == 16
        and section_counts["w2_linear_gram_weighted_weil_and_allk_dilation"] == 8
        and section_counts["w3_bilat_10B_wider_1B_local_forest_faces_and_8cond_erh"] == 14
        and section_counts["w_set_audit_and_full_g8_gate"] == 5
        and types_ok
    )
    assert exact_45_field_schema_lock, (
        f"45-field CROSSCHECK_R47_S32 schema mismatch: count={leaf_key_count}, extra={extra_keys}, missing={missing_keys}"
    )

    part3_summary = {
        "skill_g8_full_gate_verification": g8_verification,
        "crosscheck_45_field_schema_lock": {
            "exact_45_field_schema_lock": exact_45_field_schema_lock,
            "leaf_key_count": leaf_key_count,
            "root_scalar_count": 2,
            "section_key_counts": section_counts,
            "extra_keys": extra_keys,
            "missing_keys": missing_keys,
            "all_leaf_types_verified": types_ok,
        },
    }
    return part3_summary, consolidated_cc


# =============================================================================
# 7. Part 4 -- Standalone Zero-Import Dynamic Pure-`set` & Hadamard
#    Reconstruction (W1, W2, W3; 0 Discrepancies)
# =============================================================================


def _primorial_indep(n_v: int, bank: DynamicPrimeBankSet) -> int:
    acc = 1
    for p in bank.through(n_v):
        acc *= p
    return acc


def _head_only_min_anchor_indep(n_v: int, b_v: int, bank: DynamicPrimeBankSet) -> int:
    acc = 1
    for p in bank.through(n_v):
        pe = p
        while pe <= b_v:
            pe *= p
        acc *= pe
    return acc


def _are_coprime_prime_scan_indep(a: int, b: int, bank: DynamicPrimeBankSet) -> bool:
    """Exact coprimality check using prime factorization (ZERO gcd, ZERO Euclidean while)."""
    if a == 1 or b == 1:
        return True
    if (a & 1) == 0 and (b & 1) == 0:
        return False
    small = a if a <= b else b
    big = b if a <= b else a
    for p, _ in bank.factorize_exact(small):
        if big % p == 0:
            return False
    return True


def _recon_w1_cayley_coset_g8_mur(
    bank: DynamicPrimeBankSet, w1_receipt: Dict[str, Any]
) -> Dict[str, Any]:
    OP_RECEIPTS["part4_w1_cayley_coset_g8_mur_checks"] += 1
    discrepancies = 0
    t1 = w1_receipt["results"]["track_1_cayley_omc_47"]["advance"]
    t2 = w1_receipt["results"]["track_2_typed_chiral_powerqr_47"]["advance"]
    t3 = w1_receipt["results"]["track_3_coset_scaling_47"]["advance"]
    t4a = w1_receipt["results"]["track_4a_g8_flog_and_carrier_gate_47"]
    t4b = w1_receipt["results"]["track_4b_leg_quad_mur_47"]

    # 1. 4-Way Cayley/Lambert identities + k=2..5 branch + midpoint double root z=2
    OP_RECEIPTS["part4_w1_cayley_coset_g8_mur_checks"] += 1
    cayley_ok = True
    for s_v in range(1, 25):
        for p_v in range(s_v + 1, 32):
            e_v = s_v + p_v
            w_v = s_v * p_v
            # u = s/(s+p) = (1-t)/2 = x/(1+x) = lam/(2*(1+lam)), where t = (p-s)/(s+p), x = s/p, lam = 2*s/(p-s)
            u_pair = fp_make(s_v, e_v)
            one_m_t_half = fp_make(e_v - (p_v - s_v), 2 * e_v)
            x_over_1px = fp_make(s_v, p_v + s_v)
            lam_n, lam_d = 2 * s_v, p_v - s_v
            lam_expr = fp_make(lam_n, 2 * (lam_d + lam_n))
            # y = u*(1-u) = s*p/(s+p)^2 = (1-t^2)/4 = x/(1+x)^2 = lam*(lam+2)/(4*(1+lam)^2) = mu/(2*(1+mu))
            y_pair = fp_make(w_v, e_v * e_v)
            one_m_t2_q = fp_make(e_v * e_v - (p_v - s_v) * (p_v - s_v), 4 * e_v * e_v)
            lam_y = fp_make(lam_n * (lam_n + 2 * lam_d), 4 * (lam_d + lam_n) * (lam_d + lam_n))
            mu_n, mu_d = 2 * w_v, s_v * s_v + p_v * p_v
            mu_y = fp_make(mu_n, 2 * (mu_d + mu_n))
            # Lambert quadratic 1 - z + y*z^2 = 0 at z1 = E/p, z2 = E/s
            z1_ok = p_v * p_v - e_v * p_v + w_v == 0
            z2_ok = s_v * s_v - e_v * s_v + w_v == 0
            if not (
                fp_eq(u_pair, one_m_t_half)
                and fp_eq(u_pair, x_over_1px)
                and fp_eq(u_pair, lam_expr)
                and fp_eq(y_pair, one_m_t2_q)
                and fp_eq(y_pair, lam_y)
                and fp_eq(y_pair, mu_y)
                and z1_ok
                and z2_ok
            ):
                cayley_ok = False
    # Branch k=2..5 (s=1, p=k-1 => E=k, W=k-1, y=(k-1)/k^2, z1=k/(k-1), z2=k) + midpoint double root z=2 at k=2
    for idx_k, k_br in enumerate((2, 3, 4, 5)):
        rw_br = t1["four_way_and_lambert"]["lambert_branch_k2_to_5"][idx_k]
        if not (
            fp_eq((rw_br["y"]["num"], rw_br["y"]["den"]), (k_br - 1, k_br * k_br))
            and fp_eq((rw_br["z1"]["num"], rw_br["z1"]["den"]), (k_br, k_br - 1))
            and fp_eq((rw_br["z2"]["num"], rw_br["z2"]["den"]), (k_br, 1))
            and (rw_br["midpoint_double_root_z_eq_2"] == (k_br == 2))
        ):
            cayley_ok = False
    if not cayley_ok:
        discrepancies += 1

    # 2. s=5, p=15, Z=10 mod 25 negative control + #049 valuation split + directional Fuss recurrence
    OP_RECEIPTS["part4_w1_cayley_coset_g8_mur_checks"] += 1
    roots_m25 = [z for z in range(25) if (z * z - 20 * z + 75) % 25 == 0]
    red_roots_m5 = [z for z in range(5) if (z * z - 4 * z + 3) % 5 == 0]
    m25_w1 = t1["directional_fuss_and_mod25_guard"]["mod25_negative_control"]
    mod25_val_fuss_ok = (
        roots_m25 == [0, 5, 10, 15, 20] == m25_w1["all_roots_mod25"]
        and (10 * 10 - 20 * 10 + 75 == -25 == m25_w1["eval_Z2_minus_EZ_plus_W"])
        and red_roots_m5 == [1, 3] == m25_w1["reduced_roots_mod5_after_absorber_g5"]
    )
    # Valuation split & shared square absorber witnesses + directional Fuss recurrence N_{k+2}^+- = E*N_{k+1}^+- - W*N_k^+-
    for w_row in t1["shared_square_absorber_and_val_split"]["absorber_witnesses"]:
        sv, pv, ev, wv, gv = w_row["s"], w_row["p"], w_row["E"], w_row["W"], w_row["shared_square_absorber_g"]
        if sv + pv != ev or sv * pv != wv or sv % gv != 0 or pv % gv != 0:
            mod25_val_fuss_ok = False
        for q_p in (2, 3, 5, 7):
            vs, vp_v, ve, vw = vp_indep(q_p, sv), vp_indep(q_p, pv), vp_indep(q_p, ev), vp_indep(q_p, wv)
            min_sp = vs if vs <= vp_v else vp_v
            rhs_min = ve if ve <= (vw >> 1) else (vw >> 1)
            if min_sp != rhs_min:
                mod25_val_fuss_ok = False
            if vw < 2 * ve and ((vw & 1) != 0 or vs != vp_v):
                mod25_val_fuss_ok = False
        # Directional Fuss recurrence: N_k^+ = p^k * s, N_k^- = s^k * p? Check N_3^+ +- N_3^- = {E*W, 2*r*W}
        # Specifically N_2 = W, N_3^+ = p*W, N_3^- = s*W => N_3^+ + N_3^- = E*W, N_3^+ - N_3^- = (p - s)*W = 2*r*W!
        n3p, n3m = pv * wv, sv * wv
        n4p = ev * n3p - wv * wv
        n4m = ev * n3m - wv * wv
        if n3p + n3m != ev * wv or n3p - n3m != (pv - sv) * wv or n4p != pv * pv * wv or n4m != sv * sv * wv:
            mod25_val_fuss_ok = False
    if not mod25_val_fuss_ok:
        discrepancies += 1

    # 3. p | bc Legendre discriminant guard + 175/245 marked Mane + A=24 M_1=1 pole
    OP_RECEIPTS["part4_w1_cayley_coset_g8_mur_checks"] += 1
    bc_guard_ok = True
    for bw in t1["unified_legendre_discriminant_and_bc_guard"]["bc_guard_witnesses"]:
        bv, cv, qv, uv, nv, tv, pv = bw["b"], bw["c"], bw["q"], bw["u"], bw["n"], bw["T"], bw["p"]
        z1_v, z2_v = cv * qv, bv * uv
        disc_v = tv * tv - 4 * bv * cv * nv
        if not (
            qv * uv == nv
            and z1_v + z2_v == tv
            and z1_v == bw["Z1_cq"]
            and z2_v == bw["Z2_bu"]
            and disc_v == (z1_v - z2_v) * (z1_v - z2_v) == bw["disc"]
            and b_pulse_z(bv * cv, pv) == 1
            and b_pulse_z(nv, pv) == 0
            and ((b_pulse_z(tv, pv) == 1) == bw["p_div_T"])
        ):
            bc_guard_ok = False

    f175, f245 = bank.factorize_exact(175), bank.factorize_exact(245)
    sp175, _, om175, rsc175 = classify_species_14_indep(f175)
    sp245, _, om245, rsc245 = classify_species_14_indep(f245)
    mane_175_ok = (
        f175 == [(5, 2), (7, 1)]
        and f245 == [(5, 1), (7, 2)]
        and sp175 == "P_SQ"
        and sp245 == "P_SQ"
        and om175 == 3
        and om245 == 3
        and rsc175 == (7, 5, 1)
        and rsc245 == (5, 7, 1)
        and (chi4_indep(175) + chi4_indep(245) == 0 == t4a["post_open_chiral_and_fixed_point_probe"]["marked_175_245_unmarked_sum"])
    )
    # Verify unnormalized chiral M_1 at A = 24, 210 (A=24 pole 1-M1 = 0)
    chiral_w1 = {r["A"]: r for r in t4a["post_open_chiral_and_fixed_point_probe"]["chiral_rows"]}
    for anc_c, exp_m1 in ((24, 1), (210, 6)):
        tm: Counter[int] = Counter()
        for xv in range(1, 4 * anc_c + 1):
            cv = chi4_indep(xv)
            if cv == 0:
                continue
            _, _, om_v, _ = classify_species_14_indep(bank.factorize_exact(xv))
            tm[2 + om_v] += cv
        t_tot = sum(tm.values())
        m1_raw = sum((k - 1) * v for k, v in tm.items())
        if not (t_tot == 0 and m1_raw == exp_m1 == chiral_w1[anc_c]["M1_unnormalized"]):
            mane_175_ok = False
    if not (bc_guard_ok and mane_175_ok):
        discrepancies += 1

    # 4. Typed odd/chiral coset & 11 vs 41 mod 30 + Power-QR n=63, d=8 + mod-24 square quotient transport
    OP_RECEIPTS["part4_w1_cayley_coset_g8_mur_checks"] += 1
    typed_pqr_ok = (
        (11 % 30 == 41 % 30)
        and (chi4_indep(11) == -1 and chi4_indep(41) == 1)
        and all(chi4_indep(r + 24 * t) == chi4_indep(r) for r in MOD24_UNITS for t in range(5))
        and (divmod(63, 8) == (7, 7) and divmod(63, 7) == (9, 0))
        and (t2["guarded_power_qr_carry"]["negative_control_63_d8"]["forward_QR"] == [7, 7])
        and (t2["guarded_power_qr_carry"]["negative_control_63_d8"]["reciprocal_QR"] == [9, 0])
        and (t2["typed_chiral_affine_cosets"]["cases"] == 18432)
        and (t2["typed_chiral_affine_cosets"]["untyped_wrong"] == 6765)
        and (t2["typed_chiral_affine_cosets"]["halve_wrong"] == 3553)
        and (t2["typed_chiral_affine_cosets"]["unequal_chiral_populations"] == 3168)
    )
    # Spot-check mod-24 square quotient transport (24*t + r)*p^2
    ten12 = ipow(10, 12)
    for p_v in (5, 7, 11, 29, 97, 293):
        p2 = p_v * p_v
        for r_v in MOD24_UNITS:
            for t_v in (0, 1, 10, ten12):
                y_v = (24 * t_v + r_v) * p2
                if (y_v % 24 != r_v) or (y_v // 24 != (p2 * t_v + ((p2 - 1) * r_v) // 24)):
                    typed_pqr_ok = False
    if not typed_pqr_ok:
        discrepancies += 1

    # 5. 4*W_N sharp square-invariant lift + 8*W_N & p*W_N failures + A*(4,4)=72 nmid 24 + K_W/K_A + P_{n+1} clock + 31 vs 121
    OP_RECEIPTS["part4_w1_cayley_coset_g8_mur_checks"] += 1
    coset_ok = True
    n_rows_w1 = {r["N"]: r for r in t3["factorial_primorial_scaling_N2_to_11"]}
    for n_v in range(2, 12):
        a_n = factorial_int(n_v)
        w_n = _primorial_indep(n_v, bank)
        g_n = a_n // w_n
        p_le = bank.through(n_v)
        u_w = [r for r in range(1, w_n) if all(r % p != 0 for p in p_le)]
        mod_4w = 4 * w_n
        mod_8w = 8 * w_n
        # Verify 4*W_N invariance on u_w (first 8 j values)
        for a_u in u_w[:64]:
            a2 = (a_u * a_u) % mod_4w
            for j_w in range(min(g_n, 8)):
                if ((a_u + j_w * w_n) * (a_u + j_w * w_n)) % mod_4w != a2:
                    coset_ok = False
        # Universal 8*W_N failure at a=1, j=2 and p*W_N failure for odd p | Gamma_N at a=1, j=1
        rem_8w = ((1 + 2 * w_n) * (1 + 2 * w_n) - 1) % mod_8w
        if rem_8w != 4 * w_n:
            coset_ok = False
        odd_p_g = [p for p in p_le if p >= 3 and g_n % p == 0]
        for p_g in odd_p_g:
            if (((1 + w_n) * (1 + w_n) - 1) % (p_g * w_n)) == 0:
                coset_ok = False
        rw_n = n_rows_w1[n_v]
        if rw_n["A_N"] != a_n or rw_n["W_N"] != w_n or rw_n["Gamma_N"] != g_n or rw_n["phi_W_N"] != len(u_w):
            coset_ok = False
        if n_v <= 6:
            u_a_dir = [r for r in range(1, a_n) if all(r % p != 0 for p in p_le)]
            u_a_lft = [j_w * w_n + a_u for j_w in range(g_n) for a_u in u_w]
            pa_d = poly_from_set_indep(w_n, u_a_dir)
            pa_l = poly_from_set_indep(w_n, u_a_lft)
            if poly_eval_1_1_indep(poly_diff_indep(pa_d, pa_l)) != 0 or poly_eval_1_1_indep(hadamard_mul_indep(pa_d, pa_l)) != g_n * len(u_w):
                coset_ok = False

    # A*(4, 4) = 72 nmid 24 = 4! & B=3 control A*(6, 3) = 180 (120 nmid 180) + divisibility chain N>=2B, B>=4
    a_4_4 = _head_only_min_anchor_indep(4, 4, bank)
    a_6_3 = _head_only_min_anchor_indep(6, 3, bank)
    if a_4_4 != 72 or (factorial_int(4) % a_4_4 == 0) or a_6_3 != 180 or (a_6_3 % 120 == 0):
        coset_ok = False
    for b_v in (4, 5, 6):
        for n_v in range(2 * b_v, 14):
            w_n = _primorial_indep(n_v, bank)
            a_st = _head_only_min_anchor_indep(n_v, b_v, bank)
            if (a_st % (4 * w_n) != 0) or (factorial_int(n_v) % a_st != 0):
                coset_ok = False

    # Multi-offset K_W/K_A on N = 5 (W=30, A=120, Gamma=4) matching all 10 tuples in W1
    p_le5 = bank.through(5)
    for mrow in t3["multi_offset_overlap_N5_summary"]:
        h_tup = mrow["H"]
        kw_f = 1
        for pi in p_le5:
            kw_f *= pi - len({h % pi for h in h_tup})
        kw_e = sum(1 for r in range(30) if all((r + h) % pi != 0 for h in h_tup for pi in p_le5))
        ka_e = sum(1 for r in range(120) if all((r + h) % pi != 0 for h in h_tup for pi in p_le5))
        if kw_f != kw_e or kw_e != mrow["K_W"] or ka_e != 4 * kw_e or ka_e != mrow["K_A"]:
            coset_ok = False

    # Affine P_{n+1} clock (A=120, W=30, Gamma=4, q=7, a=1) -> t=[6,4,2,0] -> hits=[721, 511, 301, 91]
    inv_w30_7 = ipow_mod(30 % 7, 5, 7)
    inv_g4_7 = ipow_mod(4 % 7, 5, 7)
    t_hits_120 = [(inv_g4_7 * ((-inv_w30_7 - c_sub) % 7)) % 7 for c_sub in range(4)]
    x_hits_120 = [t_hits_120[c_sub] * 120 + c_sub * 30 + 1 for c_sub in range(4)]
    sp_cl = t3["affine_pn1_clock"]["spot_A120_W30_Gamma4_q7_a1"]
    if (
        t_hits_120 != [6, 4, 2, 0]
        or x_hits_120 != [721, 511, 301, 91]
        or t_hits_120 != sp_cl["t_values"]
        or x_hits_120 != sp_cl["hit_addresses"]
        or any(b_pulse_z(xh, 7) != 1 for xh in x_hits_120)
    ):
        coset_ok = False

    # Prime-power lock 30+4=34 vs 120+4=124 & Void-vs-prime 30+1=31 vs 120+1=121=11^2
    g121 = grid_coord_wave_shear_indep(120, 11, 121)
    if not (
        vp_indep(2, 34) == 1
        and vp_indep(2, 124) == 2
        and proper_flicker_indep(7, 31) == 0
        and proper_flicker_indep(11, 121) == 1
        and list(g121) == [1, 1, 11, 0]
        and classify_species_14_indep(bank.factorize_exact(31))[0] == "P_A"
        and classify_species_14_indep(bank.factorize_exact(121))[0] == "SQ_A"
    ):
        coset_ok = False
    if not coset_ok:
        discrepancies += 1

    # 6. fLog A = 24 (and all 6 anchors) 1-step Quartic Geode pincer <= 10^-18 independently certified!
    OP_RECEIPTS["part4_w1_cayley_coset_g8_mur_checks"] += 1
    q_dyad = 1 << 100
    ten18 = ipow(10, 18)

    def _atanh_outward_indep(z_iv: Tuple[int, int], n_terms: int) -> Tuple[int, int]:
        zl, zh = z_iv
        zl2, zh2 = (zl * zl) // q_dyad, ceil_div_int(zh * zh, q_dyad)
        pl, ph = zl, zh
        sl, sh = zl, zh
        for k_t in range(1, n_terms):
            pl = (pl * zl2) // q_dyad
            ph = ceil_div_int(ph * zh2, q_dyad)
            den_k = 2 * k_t + 1
            sl += pl // den_k
            sh += ceil_div_int(ph, den_k)
        pl_t = ceil_div_int(ph * zh2, q_dyad)
        tail_hi = ceil_div_int(pl_t * q_dyad, (2 * n_terms + 1) * (q_dyad - zh2))
        return (sl, sh + tail_hi)

    flog_w1_by_a = {r["A"]: r for r in t4a["advance_flog"]["flog_rows"]}
    flog_all6_ok = True
    for anc_f, n_min in ((24, 6), (210, 4), (2310, 3), (30030, 2), (510510, 2), (9699690, 1)):
        s_lo = q_dyad // (2 * anc_f)
        s_hi = ceil_div_int(q_dyad, 2 * anc_f)
        s_pt = s_lo
        u_pt = (s_pt * s_pt) // q_dyad
        q_pt = q_dyad - u_pt
        acc = 0
        for j in range(n_min - 1, 0, -1):
            acc = (acc * u_pt) // q_dyad + (q_dyad // (2 * j + 1))
        c0_pt = -((((s_pt * u_pt) // q_dyad) * acc) // q_dyad)
        h0_pt = (c0_pt * q_pt) // q_dyad
        t2_pt = (h0_pt * s_pt) // q_pt
        h0_sq = (h0_pt * h0_pt) // q_dyad
        q_sq = (q_pt * q_pt) // q_dyad
        t3_pt = (h0_sq * (q_dyad + 3 * u_pt)) // (3 * q_sq)
        corr = q_dyad - (t2_pt * (q_dyad - 2 * t2_pt)) // q_dyad - t3_pt
        z_hat = s_pt + (h0_pt * corr) // q_dyad
        val_iv = _atanh_outward_indep((z_hat, z_hat), n_min)
        err_g = max(abs(val_iv[0] - s_hi), abs(val_iv[1] - s_lo))
        zl_b = max(0, z_hat - err_g)
        zh_b = min(s_hi, z_hat + err_g)
        r_lo = ((q_dyad + zl_b) * q_dyad) // (q_dyad - zl_b)
        r_hi = ceil_div_int((q_dyad + zh_b) * q_dyad, q_dyad - zh_b)
        w1_rt = flog_w1_by_a[anc_f]["geode_1step_ratio_ticks"]
        # Independent forward-atanh containment check at endpoints + overlap with W1 + width <= 10^-18
        z_chk_lo = ((r_lo - q_dyad) * q_dyad) // (r_lo + q_dyad)
        z_chk_hi = ceil_div_int((r_hi - q_dyad) * q_dyad, r_hi + q_dyad)
        fwd_lo = _atanh_outward_indep((z_chk_lo, z_chk_lo), 12)
        fwd_hi = _atanh_outward_indep((z_chk_hi, z_chk_hi), 12)
        if not (
            (r_hi - r_lo) * ten18 <= q_dyad
            and fwd_lo[0] <= s_hi
            and fwd_hi[1] >= s_lo
            and r_lo <= w1_rt[1]
            and w1_rt[0] <= r_hi
        ):
            flog_all6_ok = False
    adv_flog_w1 = t4a["advance_flog"]
    flog_rows_w1 = adv_flog_w1["flog_rows"]
    flog_hoisted_ops_ok = (
        (adv_flog_w1.get("bisection_r_hoisted_outside_loop") is True)
        and all(r.get("bisection_r_hoisted_outside_loop") is True for r in flog_rows_w1)
        and int(adv_flog_w1["total_ops_geode_1step"]) == 504
        and sum(int(r["geode_1step_ops_total"]) for r in flog_rows_w1) == 504
        and int(adv_flog_w1["total_ops_adaptive_atanh_bisection"]) == 10389
        and sum(int(r["adaptive_atanh_bisection_ops_total"]) for r in flog_rows_w1) == 10389
        and int(adv_flog_w1["total_ops_16term_atanh_bisection"]) == 39125
        and sum(int(r["bisection_16term_ops_total"]) for r in flog_rows_w1) == 39125
        and int(adv_flog_w1["total_ops_newton_atanh"]) == 606
        and sum(int(r["newton_atanh_ops_total"]) for r in flog_rows_w1) == 606
    )
    if not (flog_all6_ok and flog_hoisted_ops_ok):
        discrepancies += 1

    # 7. Zone-3 N=100k (+126 control), Challenger N=104,300 (3889*2797273), & N=1M exact window check
    OP_RECEIPTS["part4_w1_cayley_coset_g8_mur_checks"] += 1
    # Challenger N=104,300
    ch_q, ch_u = 3889, 2797273
    ch_x = ch_q * ch_u
    c_ch = qr_mul_indep(840, qr_encode_indep(ch_q, 840), qr_encode_indep(ch_u, 840))
    ch_w1 = t4b["challenger_N104300_control"]
    challenger_ok = (
        bank.is_prime(ch_q)
        and bank.is_prime(ch_u)
        and (ch_q % 24 == 1 and ch_u % 24 == 1)
        and (ch_x == 10878594697 == ch_w1["counterexample_x"])
        and (list(c_ch) == [12950707, 817] == ch_w1["qr_mul_840_coord"])
        and (classify_species_14_indep([(ch_q, 1), (ch_u, 1)])[0] == "P_B")
    )

    # Zone-3 N=100k exact carrier R=1601 & R*=174 reconstruction
    a_z3, u_z3 = 10000085000, 10000114984
    w_z3 = u_z3 - a_z3 + 1
    comp_z3 = bytearray(w_z3)
    steps_z3 = 0
    for p in bank.through(w_z3):
        fa = a_z3 if (p * p <= a_z3) else (p * p)
        rem = fa % p
        st = fa if rem == 0 else (fa + p - rem)
        idx = st - a_z3
        while idx < w_z3:
            comp_z3[idx] = 1
            idx += p
            steps_z3 += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps_z3
    r_z3_set = {a_z3 + i for i in range(w_z3) if comp_z3[i] == 0}

    def _enum_a2_d_b2(d_c: int, req_odd_a: bool, req_opp: bool, req_ndiv3: bool) -> Set[int]:
        out_s: Set[int] = set()
        b_mx = isqrt_int(u_z3 // d_c)
        ul = isqrt_int(a_z3)
        uh = isqrt_int(u_z3)
        for bv in range(1, b_mx + 1):
            db2 = d_c * bv * bv
            rlo, rhi = a_z3 - db2, u_z3 - db2
            if rhi < 1:
                break
            while uh > 0 and uh * uh > rhi:
                uh -= 1
            while ul > 0 and (ul - 1) * (ul - 1) >= rlo:
                ul -= 1
            if ul * ul < rlo:
                ul += 1
            st_a = 1 if ul < 1 else ul
            for av in range(st_a, uh + 1):
                if req_odd_a and (av & 1) == 0:
                    continue
                if req_opp and ((av ^ bv) & 1) == 0:
                    continue
                if req_ndiv3 and (av % 3) == 0:
                    continue
                xv = av * av + db2
                if xv in r_z3_set and _are_coprime_prime_scan_indep(av, bv, bank):
                    out_s.add(xv)
        return out_s

    g4_z3 = _enum_a2_d_b2(1, False, True, False)
    g3_z3 = _enum_a2_d_b2(3, False, True, True)
    g8_z3 = _enum_a2_d_b2(2, True, False, False)
    r_star_z3 = r_z3_set & g4_z3 & g3_z3 & g8_z3
    z3_w1 = t4b["zone3_N100k_plus126_control"]
    zone3_ok = (
        len(r_z3_set) == 1601 == z3_w1["R"]
        and len(r_star_z3) == 174 == z3_w1["R_star"]
        and z3_w1["floor"] == 126
        and z3_w1["singleton_cells_counted"] == 0
        and z3_w1["pre_exact_singleton_nonzero"] == 0
    )

    # N=1M exact window [1000000998000, 1000001002000]: R=278, PA=156, comp=122, above q_curv=15811 comp=86
    a_1m, u_1m = 1000000998000, 1000001002000
    w_1m = u_1m - a_1m + 1
    comp_1m = bytearray(w_1m)
    for p in bank.through(w_1m):
        rem = a_1m % p
        idx = 0 if rem == 0 else (p - rem)
        while idx < w_1m:
            comp_1m[idx] = 1
            idx += p
    r_1m = {a_1m + i for i in range(w_1m) if comp_1m[i] == 0}
    comp_hit_1m: Dict[int, int] = {}
    for q in bank.slice_range(w_1m, 1000000):
        rem = a_1m % q
        x = a_1m if rem == 0 else (a_1m + q - rem)
        while x <= u_1m:
            if x in r_1m and x not in comp_hit_1m:
                comp_hit_1m[x] = q
            x += q
    above_curv_1m = sum(1 for q_o in comp_hit_1m.values() if q_o > 15811)
    n1m_w1 = t4b["N1M_correlated_mur_macro_blocks"]
    n1m_base_ops_sum = (
        int(n1m_w1["phase_mask_ops"])
        + int(n1m_w1["marginal_ops"])
        + int(n1m_w1["floor_descent_steps"])
        + int(n1m_w1["mur_arc_scan_ops"])
        + int(n1m_w1["mur_ops"])
    )
    n1m_hybrid_sum = (
        int(n1m_w1["marginal_raw_cap_below_q_curv"])
        + int(n1m_w1["marginal_raw_cap_straddling_q_curv"])
        + int(n1m_w1["strict_nonsingleton_above_q_curv_cap"])
    )
    n1m_above_expected = (
        int(n1m_w1["marginal_raw_cap_above_q_curv"])
        - int(n1m_w1["mur_strict_replaced_marginal_cap"])
        + int(n1m_w1["mur_strict_replaced_new_cap"])
    )
    diag_1to2_w1 = n1m_w1["widened_1to2_diagnostic_only_not_nonsingleton"]
    n1m_ok = (
        len(r_1m) == 278 == n1m_w1["R"]
        and (len(r_1m) - len(comp_hit_1m)) == 156 == n1m_w1["post_open_PA"]
        and len(comp_hit_1m) == 122 == n1m_w1["post_open_composites"]
        and above_curv_1m == 86 == n1m_w1["post_open_composites_above_q_curv"]
        and int(n1m_w1["singleton_cells_counted"]) == 0
        and int(n1m_w1["strict_mur_widened_1to2_cells"]) == 0
        and int(n1m_w1["total_internal_ops"]) == 1230715
        and n1m_base_ops_sum <= int(n1m_w1["total_internal_ops"]) <= n1m_base_ops_sum + int(n1m_w1["mod_inv_ops_included"])
        and int(n1m_w1["strict_nonsingleton_above_q_curv_cap"]) == 76617 == n1m_above_expected
        and int(n1m_w1["hybrid_correlated_raw_cap"]) == 77916 == n1m_hybrid_sum
        and int(n1m_w1["mur_strict_eligible_blocks"]) == 3
        and (diag_1to2_w1.get("used_in_strict_nonsingleton_cap") is False)
    )
    if not (challenger_ok and zone3_ok and n1m_ok):
        discrepancies += 1

    return {
        "discrepancies": discrepancies,
        "cayley_four_way_and_lambert_ok": cayley_ok,
        "mod25_val_split_and_fuss_ok": mod25_val_fuss_ok,
        "bc_guard_and_175_245_A24_pole_ok": bc_guard_ok and mane_175_ok,
        "typed_chiral_11vs41_n63_d8_and_mod24_sq_ok": typed_pqr_ok,
        "coset_4WN_sharp_Astar72_KW_KA_clock_31vs121_ok": coset_ok,
        "flog_all6_incl_A24_geode_pincer_le_1e18_ok": flog_all6_ok and flog_hoisted_ops_ok,
        "flog_hoisted_r_ops_504_vs_39125_10389_606_ok": flog_hoisted_ops_ok,
        "zone3_126_challenger_104300_and_N1M_exact_ok": challenger_ok and zone3_ok and n1m_ok,
    }


def _recon_w2_linear_gram_weil_allk(
    bank: DynamicPrimeBankSet, w2_receipt: Dict[str, Any]
) -> Dict[str, Any]:
    OP_RECEIPTS["part4_w2_gram_weil_allk_checks"] += 1
    discrepancies = 0
    r_lg = w2_receipt["results"]["track_47_linear_OD_mirrored_gram_matvec"]
    r_wt = w2_receipt["results"]["track_47_r1_weighted_tapers_and_cs_optimality"]
    r_10b = w2_receipt["results"]["track_47_r1_all10B_mesh172_204_and_pole_tail"]
    r_ak = w2_receipt["results"]["track_47_allk_signed_mobius_dilation_k2_to_k5"]

    # 1. #169 O(D) linear-work vs O(D^2) mirrored Gram matvec (D in {8, 32, 128} + D=512 speedup + LS-G16)
    def _vp_peel(p: int, n: int) -> int:
        if n == 0:
            return -1
        an = -n if n < 0 else n
        v = 0
        while an % p == 0:
            an //= p
            v += 1
        return v

    def _gram_od_indep(
        p: int, v: int, c_l: Sequence[int], d_l: Sequence[int], d_r: Sequence[int], x_v: Sequence[int]
    ) -> Tuple[List[int], int]:
        d_dim = len(x_v)
        pm1, pm2 = p - 1, p - 2
        muls = adds = 0
        px = [0] * (d_dim + 1)
        for i in range(d_dim):
            px[i + 1] = px[i] + x_v[i]
            adds += 1
        sr = [0] * (d_dim + 1)
        for i in range(d_dim - 1, -1, -1):
            sr[i] = sr[i + 1] + d_r[i] * x_v[i]
            muls += 1
            adds += 1
        if v < d_dim:
            s_a = pm1 * px[v] - x_v[v]
            muls += 1
            adds += 1
        else:
            s_a = pm1 * px[d_dim]
            muls += 1
        y_o = [0] * d_dim
        lim_l = v if v < d_dim else d_dim
        for k in range(lim_l):
            dk = d_l[k]
            y_o[k] = pm1 * (dk * px[k] + sr[k + 1]) + (pm1 * c_l[k] + pm2 * dk) * x_v[k]
            muls += 5
            adds += 3
        if v < d_dim:
            dv = d_l[v]
            y_o[v] = pm1 * dv * px[v] + (-c_l[v] - dv - d_r[v]) * x_v[v] - sr[v + 1]
            muls += 3
            adds += 4
        for k in range(v + 1, d_dim):
            y_o[k] = d_l[k] * s_a
            muls += 1
        return y_o, muls + adds

    def _build_carrier_vecs(p: int, e_t: int, s_set: Sequence[int], d_dim: int) -> Tuple[List[int], List[int], List[int], List[int], List[int]]:
        dl_diff = [0] * (d_dim + 2)
        dr_diff = [0] * (d_dim + 2)
        vl: List[int] = []
        vr: List[int] = []
        for x in s_set:
            vx = _vp_peel(p, x)
            vy = _vp_peel(p, e_t - x)
            vl.append(vx)
            vr.append(vy)
            dl_diff[0] += 1
            if 0 <= vx < d_dim:
                dl_diff[vx + 1] -= 1
            dr_diff[0] += 1
            if 0 <= vy < d_dim:
                dr_diff[vy + 1] -= 1
        cl = [0] * (d_dim + 1)
        cr = [0] * (d_dim + 1)
        rl = rr = 0
        for k in range(d_dim + 1):
            rl += dl_diff[k]
            rr += dr_diff[k]
            cl[k] = rl
            cr[k] = rr
        delta_l = [p * cl[k + 1] - cl[k] for k in range(d_dim)]
        delta_r = [p * cr[k + 1] - cr[k] for k in range(d_dim)]
        return cl[:d_dim], delta_l, delta_r, vl, vr

    gram_od_ok = True
    d512_speedup_ok = False
    for d_dim in (8, 32, 128, 512):
        x_probe = [((7 * k + 3) % 11) - 5 for k in range(d_dim)]
        pairs_pv = ((2, 0), (2, 1), (2, 3), (3, 2), (5, 2)) if d_dim <= 128 else ((2, 5),)
        for p_v, v_e in pairs_pv:
            OP_RECEIPTS["part4_w2_gram_weil_allk_checks"] += 1
            e_t = ipow(p_v, v_e) * 7
            # Build asymmetric & nontrivial carrier S with multiple valuations
            s_set = [1, p_v, p_v * p_v + 1, ipow(p_v, v_e + 1), e_t - p_v, e_t - 1, e_t + p_v * p_v]
            cl, dl, dr, vl, vr = _build_carrier_vecs(p_v, e_t, s_set, d_dim)
            y_od, ops_od = _gram_od_indep(p_v, v_e, cl, dl, dr, x_probe)
            # Naive O(D^2) reference
            g_mat = [[0] * d_dim for _ in range(d_dim)]
            pm1 = p_v - 1
            for vx, vy in zip(vl, vr):
                kl = d_dim if vx < 0 else min(vx + 1, d_dim)
                ll = d_dim if vy < 0 else min(vy + 1, d_dim)
                for k in range(kl):
                    bk = pm1 if (vx < 0 or k < vx) else -1
                    row_k = g_mat[k]
                    for l_i in range(ll):
                        row_k[l_i] += bk * (pm1 if (vy < 0 or l_i < vy) else -1)
            y_od2 = [sum(g_mat[k][l_i] * x_probe[l_i] for l_i in range(d_dim)) for k in range(d_dim)]
            if y_od != y_od2 or ops_od > 10 * d_dim + 10:
                gram_od_ok = False
            if d_dim == 512 and (2 * d_dim * d_dim) // ops_od >= 200:
                d512_speedup_ok = True

    # LS-G16 E=6, p=2: S={2,4} -> [[-2, 1], [1, 0]], det=-1; S={2} -> [[-1, 1], [0, 0]] + O(D) match
    def _build_vg_small(p: int, e_t: int, s_set: Sequence[int], ks: Sequence[int]) -> List[List[int]]:
        kl = len(ks)
        gm = [[0] * kl for _ in range(kl)]
        for x in s_set:
            bx = [depth_band_indep(p, k, x) for k in ks]
            by = [depth_band_indep(p, k, e_t - x) for k in ks]
            for i in range(kl):
                for j in range(kl):
                    gm[i][j] += bx[i] * by[j]
        return gm

    g_s24 = _build_vg_small(2, 6, (2, 4), (1, 2))
    g_s2 = _build_vg_small(2, 6, (2,), (1, 2))
    det_s24 = g_s24[0][0] * g_s24[1][1] - g_s24[0][1] * g_s24[1][0]
    ls_w2 = r_lg["ls_g16_negative_controls"]
    # Also check O(D) on E=6, S={2,4} with D=3 (k=0,1,2)
    cl_6, dl_6, dr_6, _, _ = _build_carrier_vecs(2, 6, (2, 4), 3)
    y_od_6, _ = _gram_od_indep(2, 1, cl_6, dl_6, dr_6, [0, 3, 5])
    g6_3 = _build_vg_small(2, 6, (2, 4), (0, 1, 2))
    y_od2_6 = [sum(g6_3[k][l_i] * [0, 3, 5][l_i] for l_i in range(3)) for k in range(3)]
    ls_g16_ok = (
        g_s24 == [[-2, 1], [1, 0]] == ls_w2["E6_S24_p2_Gamma_12"]
        and det_s24 == -1 == ls_w2["E6_S24_p2_det"]
        and (not bareiss_sym_psd_indep(g_s24))
        and g_s2 == [[-1, 1], [0, 0]] == ls_w2["E6_S2_p2_Gamma_12"]
        and y_od_6 == y_od2_6
        and bareiss_exact_rank_indep(g6_3) <= 3
    )
    if not (gram_od_ok and d512_speedup_ok and ls_g16_ok):
        discrepancies += 1

    # 2. Cauchy-Schwarz L_eff(c) <= (n+1)/2 (41/1, 49/1), 2x2 W(1)=-3/2 scope control, & B=2882880/3603600 tail
    OP_RECEIPTS["part4_w2_gram_weil_allk_checks"] += 1
    cs_ok = True
    for n in (7, 15):
        for fam, c_vec in (
            ("fejer_uniform", [1] * n),
            ("triangular_bartlett", [min(i + 1, n - i) for i in range(n)]),
            ("parabolic_smooth", [(i + 1) * (n - i) for i in range(n)]),
        ):
            norm2 = sum(ci * ci for ci in c_vec)
            sum_c = sum(c_vec)
            lag_lhs = n * norm2 - sum_c * sum_c
            lag_rhs = sum((c_vec[i] - c_vec[j]) * (c_vec[i] - c_vec[j]) for i in range(n) for j in range(i + 1, n))
            k_nums = [sum(c_vec[i] * c_vec[i + d] for i in range(n - d)) for d in range(n)]
            leff = fp_make(sum(k_nums), norm2)
            if not (lag_lhs == lag_rhs >= 0 and fp_eq(leff, (norm2 + sum_c * sum_c, 2 * norm2)) and fp_le(leff, (n + 1, 2))):
                cs_ok = False
            if (fam == "fejer_uniform") != (lag_lhs == 0):
                cs_ok = False

    cat_81_97 = r_wt["extended_n81_n97_taper_Leff_catalog"]
    sc2x2 = r_wt["scope_control_42_m2a_2x2"]
    cs_and_scope_ok = (
        cs_ok
        and fp_eq((cat_81_97["n_81"]["fejer_uniform"]["L_eff_one_sided"]["num"], cat_81_97["n_81"]["fejer_uniform"]["L_eff_one_sided"]["den"]), (41, 1))
        and fp_eq((cat_81_97["n_97"]["fejer_uniform"]["L_eff_one_sided"]["num"], cat_81_97["n_97"]["fejer_uniform"]["L_eff_one_sided"]["den"]), (49, 1))
        and bareiss_sym_psd_indep([[3, -3], [-3, 3]])
        and (not bareiss_sym_psd_indep([[2, -3], [-3, 2]]))
        and (sc2x2["scope_control_ok"] is True and sc2x2["untapered_W_is_PSD"] is False)
        and (r_10b["pole_cancelled_arch_tail_B2882880_le_1e16"] is True)
        and (r_10b["pole_cancelled_arch_tail_B3603600_le_1e16"] is True)
        and all(int(c["pole_cancelled_4x_ticks_1e18"]) <= 100 for c in r_10b["pole_cancelled_arch_tail_B2882880_cells"].values())
        and all(int(c["pole_cancelled_4x_ticks_1e18"]) <= 100 for c in r_10b["pole_cancelled_arch_tail_B3603600_cells"].values())
    )
    if not cs_and_scope_ok:
        discrepancies += 1

    # 3. All-k (k = 2, 3, 4, 5) signed Mobius dilation forward & inverse + rotor invariance in Z..Z[zeta_5]
    OP_RECEIPTS["part4_w2_gram_weil_allk_checks"] += 1
    x_dil = 1440
    ps_dil = bank.through(x_dil)
    mu_arr = [1] * (x_dil + 1)
    mu_arr[0] = 0
    om_arr = [0] * (x_dil + 1)
    max_e_arr = [0] * (x_dil + 1)
    for p in ps_dil:
        m = p
        while m <= x_dil:
            mu_arr[m] = -mu_arr[m]
            om_arr[m] += 1
            if max_e_arr[m] < 1:
                max_e_arr[m] = 1
            m += p
        pe = p * p
        el = 2
        while pe <= x_dil:
            m = pe
            while m <= x_dil:
                if el == 2:
                    mu_arr[m] = 0
                om_arr[m] += 1
                if max_e_arr[m] < el:
                    max_e_arr[m] = el
                m += pe
            pe *= p
            el += 1

    def _rot4(k_ord: int, om_v: int) -> Tuple[int, int, int, int]:
        r = om_v % k_ord
        if k_ord == 2:
            return (1, 0, 0, 0) if r == 0 else (-1, 0, 0, 0)
        if k_ord == 3:
            return ((1, 0, 0, 0), (0, 1, 0, 0), (-1, -1, 0, 0))[r]
        if k_ord == 4:
            return ((1, 0, 0, 0), (0, 1, 0, 0), (-1, 0, 0, 0), (0, -1, 0, 0))[r]
        return ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, -1, -1, -1))[r]

    w2_dil_map = {
        (int(r["D"]), int(r["k"]), str(r["stream"])): r for r in r_ak["allk_dilation_samples_X1440"]
    }
    dil_ok = True
    liouv = [0] + [1 if (om_arr[n] & 1) == 0 else -1 for n in range(1, x_dil + 1)]
    for d_v in (3, 7, 43):
        chi_arr = [1] * (x_dil + 1)
        chi_arr[0] = 0
        for p in ps_dil:
            cp = kronecker_neg_d_prime_indep(d_v, p)
            if cp == 1:
                continue
            pe = p
            while pe <= x_dil:
                m = pe
                while m <= x_dil:
                    chi_arr[m] *= cp
                    m += pe
                pe *= p
        streams = (
            ("r0_chi", chi_arr, True),
            ("r1_n_chi", [chi_arr[n] * n for n in range(x_dil + 1)], True),
            ("r2_n2_chi", [chi_arr[n] * n * n for n in range(x_dil + 1)], False),
            ("primeEX_liouville", [chi_arr[n] * liouv[n] for n in range(x_dil + 1)], False),
        )
        for k_ord in (2, 3, 4, 5):
            OP_RECEIPTS["part4_w2_gram_weil_allk_checks"] += 1
            rt_tbl = [(0, 0, 0, 0)] + [_rot4(k_ord, om_arr[n]) for n in range(1, x_dil + 1)]
            kf_tbl = [False] + [max_e_arr[n] < k_ord for n in range(1, x_dil + 1)]
            for s_nm, w_a, chk_rot in streams:
                f_sc = [0] * (x_dil + 1)
                g_sc = [0] * (x_dil + 1)
                fr = [[0] * (x_dil + 1) for _ in range(4)]
                gr = [[0] * (x_dil + 1) for _ in range(4)]
                for n in range(1, x_dil + 1):
                    wn = w_a[n]
                    f_sc[n] = f_sc[n - 1] + wn
                    g_sc[n] = g_sc[n - 1] + (wn if kf_tbl[n] else 0)
                    if chk_rot:
                        rt = rt_tbl[n]
                        for c_i in range(4):
                            wrc = wn * rt[c_i]
                            fr[c_i][n] = fr[c_i][n - 1] + wrc
                            gr[c_i][n] = gr[c_i][n - 1] + (wrc if kf_tbl[n] else 0)
                fwd_s = inv_s = 0
                fwd_r = [0, 0, 0, 0]
                inv_r = [0, 0, 0, 0]
                t = 1
                while True:
                    tk = ipow(t, k_ord)
                    if tk > x_dil:
                        break
                    if chk_rot and rt_tbl[tk] != (1, 0, 0, 0):
                        dil_ok = False
                    wtk = w_a[tk]
                    qx = x_dil // tk
                    fwd_s += wtk * g_sc[qx]
                    mt = mu_arr[t]
                    if mt != 0:
                        inv_s += mt * wtk * f_sc[qx]
                    if chk_rot:
                        for c_i in range(4):
                            fwd_r[c_i] += wtk * gr[c_i][qx]
                            if mt != 0:
                                inv_r[c_i] += mt * wtk * fr[c_i][qx]
                    t += 1
                if fwd_s != f_sc[x_dil] or inv_s != g_sc[x_dil]:
                    dil_ok = False
                if chk_rot:
                    f_r_end = [fr[c_i][x_dil] for c_i in range(4)]
                    g_r_end = [gr[c_i][x_dil] for c_i in range(4)]
                    if fwd_r != f_r_end or inv_r != g_r_end:
                        dil_ok = False
                    w2_row = w2_dil_map.get((d_v, k_ord, s_nm))
                    if w2_row is not None:
                        if not (
                            f_sc[x_dil] == w2_row["F_scalar"]
                            and g_sc[x_dil] == w2_row["G_k_scalar"]
                            and f_r_end == w2_row["F_rotor_4"]
                            and g_r_end == w2_row["G_k_rotor_4"]
                        ):
                            dil_ok = False
    if not dil_ok:
        discrepancies += 1

    return {
        "discrepancies": discrepancies,
        "linear_OD_gram_matches_OD2_and_D512_speedup_ok": gram_od_ok and d512_speedup_ok,
        "ls_g16_E6_det_neg1_and_OD_match_ok": ls_g16_ok,
        "cauchy_schwarz_Leff_41_49_2x2_scope_and_pole_tail_ok": cs_and_scope_ok,
        "allk_k2_to_k5_mobius_dilation_and_zeta5_ok": dil_ok,
    }


def _affine_bitmask_indep(
    n_len: int,
    start_x: int,
    step_q: int,
    p: int,
    target_res: int,
    inv_cache: Dict[Tuple[int, int], int],
    ap_cache: Dict[Tuple[int, int, int], int],
) -> int:
    q_mod = step_q % p
    if q_mod == 0:
        return ((1 << n_len) - 1) if (start_x % p == target_res) else 0
    key_inv = (q_mod, p)
    inv_q = inv_cache.get(key_inv)
    if inv_q is None:
        inv_q = ipow_mod(q_mod, p - 2, p)
        inv_cache[key_inv] = inv_q
    first_j = ((target_res - start_x) % p) * inv_q % p
    if first_j >= n_len:
        return 0
    key_ap = (n_len, p, first_j)
    mask = ap_cache.get(key_ap)
    if mask is None:
        cnt = (n_len - 1 - first_j) // p + 1
        m = 1
        span = 1
        while (span << 1) <= cnt:
            m |= m << (span * p)
            span <<= 1
        rem = cnt - span
        if rem > 0:
            m_rem = 0
            bit = 1
            while rem > 0:
                m_rem |= bit
                bit <<= p
                rem -= 1
            m |= m_rem << (span * p)
        mask = m << first_j
        ap_cache[key_ap] = mask
    return mask


def _clip_bitmask_indep(n_len: int, start_x: int, step_q: int, lo_x: int, hi_x: int) -> int:
    """Bitmask of indices j in [0, n_len) with lo_x <= start_x + step_q * j <= hi_x."""
    if lo_x > hi_x:
        return 0
    j_lo = 0 if lo_x <= start_x else ceil_div_int(lo_x - start_x, step_q)
    if j_lo >= n_len:
        return 0
    j_hi = (hi_x - start_x) // step_q
    if j_hi < 0:
        return 0
    if j_hi >= n_len:
        j_hi = n_len - 1
    if j_lo > j_hi:
        return 0
    return ((1 << (j_hi - j_lo + 1)) - 1) << j_lo


def _interval_mask_indep(n_len: int, j_lo: int, j_hi: int) -> int:
    lo = 0 if j_lo < 0 else j_lo
    hi = (n_len - 1) if j_hi >= n_len else j_hi
    if lo > hi:
        return 0
    return ((1 << (hi - lo + 1)) - 1) << lo


def _odd_rail_mask_indep(
    n_len: int,
    a_start: int,
    target_res: int,
    mod_m: int,
    ap_cache: Dict[Tuple[int, int, int], int],
) -> int:
    """Bitmask of j in [0, n_len) with (a_start + 2*j) == target_res (mod mod_m)."""
    rem = (target_res - a_start) % mod_m
    if (mod_m & 1) == 0:
        if (rem & 1) == 1:
            return 0
        first_j = rem >> 1
        step_j = mod_m >> 1
    else:
        first_j = (rem >> 1) if ((rem & 1) == 0) else ((rem + mod_m) >> 1)
        step_j = mod_m
    if first_j >= n_len:
        return 0
    key = (n_len, step_j, first_j)
    got = ap_cache.get(key)
    if got is None:
        cnt = (n_len - 1 - first_j) // step_j + 1
        m = 1
        span = 1
        while (span << 1) <= cnt:
            m |= m << (span * step_j)
            span <<= 1
        rem_b = cnt - span
        if rem_b > 0:
            m_rem = 0
            bit = 1
            while rem_b > 0:
                m_rem |= bit
                bit <<= step_j
                rem_b -= 1
            m |= m_rem << (span * step_j)
        got = m << first_j
        ap_cache[key] = got
    return got


def _marked_birth_indep(primes_arm: Sequence[int], q0: int) -> int:
    if len(primes_arm) == 0:
        return 2
    d_p = 1
    mx = 0
    for p in primes_arm:
        d_p *= p
        if p > mx:
            mx = p
    h2 = mx * mx
    if d_p >= h2:
        return d_p
    mn_m = ceil_div_int(h2, d_p)
    return d_p * (q0 if q0 >= mn_m else mn_m)


def _marked_rail_birth_indep(primes_arm: Sequence[int], q0: int, z_u: int) -> int:
    if len(primes_arm) == 0:
        return 2
    d_p = 1
    mx = 0
    for p in primes_arm:
        d_p *= p
        if p > mx:
            mx = p
    h2 = mx * mx
    mn_m = ceil_div_int(h2, d_p)
    m_res = (z_u * (d_p % 24)) % 24
    if mn_m <= 1 and m_res == 1:
        return d_p
    mc = q0 if q0 >= mn_m else mn_m
    mc += (m_res - mc) % 24
    return d_p * mc


def _marked_face_feasible_indep(
    labels: Sequence[Tuple[int, int]], e_val: int, a_lo: int, b_hi: int, q0: int, use_m24: bool
) -> bool:
    lp = [p for arm, p in labels if arm == 0]
    up = [p for arm, p in labels if arm == 1]
    bl = _marked_birth_indep(lp, q0)
    bu = _marked_birth_indep(up, q0)
    lo = a_lo if a_lo >= bl else bl
    hi = b_hi if b_hi <= (e_val - bu) else (e_val - bu)
    if lo > hi:
        return False
    if not use_m24:
        return True
    for z in MOD24_UNITS:
        w = (e_val - z) % 24
        if w not in MOD24_UNIT_SET:
            continue
        rbl = _marked_rail_birth_indep(lp, q0, z)
        rbu = _marked_rail_birth_indep(up, q0, w)
        ll = lo if lo >= rbl else rbl
        hh = hi if hi <= (e_val - rbu) else (e_val - rbu)
        if ll <= hh and ((hh - z) // 24 - (ll - 1 - z) // 24) > 0:
            return True
    return False


def _recon_w3_bilat_forest_erh(
    bank: DynamicPrimeBankSet, w3_receipt: Dict[str, Any]
) -> Dict[str, Any]:
    OP_RECEIPTS["part4_w3_bilat_forest_erh_checks"] += 1
    discrepancies = 0
    adv_gb = w3_receipt["results"]["track_47_gb_quad_10B_and_wider_1B_advance"]
    ctl_gb = w3_receipt["results"]["track_47_gb_quad_controls_kw_omc_n3"]
    adv_lf = w3_receipt["results"]["track_47_local_forest_faces_advance"]
    ver_lf = w3_receipt["results"]["track_47_local_forest_faces_verification_and_post_open"]
    erh_w3 = w3_receipt["results"]["track_47_r2_erh_ibp_bridge_and_8cond"]

    # 1. #168 x=35 incomplete-bank control + OMC valuation split & cubic N_3^+- + Round 2 K_W(E)
    OP_RECEIPTS["part4_w3_bilat_forest_erh_checks"] += 1
    x35_w3 = ctl_gb["x35_bank_incompleteness_control"]
    odd_3_41 = list(range(3, 42, 2))
    full_cl = [x for x in odd_3_41 if proper_flicker_indep(3, x) == 0 and proper_flicker_indep(5, x) == 0]
    inc_cl = [x for x in odd_3_41 if proper_flicker_indep(3, x) == 0 and proper_flicker_indep(7, x) == 0]
    leaked_p = poly_diff_indep(poly_from_set_indep(24, inc_cl), poly_from_set_indep(24, full_cl))
    t_100, r_100 = qr_encode_indep(100, 24)
    t_35, r_35 = qr_encode_indep(35, 24)
    _, _, ref_35 = target_reflection_grid_borrow_indep(24, t_100, r_100, t_35, r_35)
    x35_and_cubic_ok = (
        proper_flicker_indep(5, 35) == 1
        and proper_flicker_indep(7, 35) == 0
        and depth_band_indep(5, 0, 35) == 4 == x35_w3["depth_band_5_0_on_35"]
        and depth_pulse_indep(7, 1, 35) == 1 == x35_w3["depth_pulse_7_1_on_35"]
        and classify_species_14_indep(bank.factorize_exact(35))[0] == "P_B"
        and qr_decode_indep(24, qr_mul_indep(24, qr_encode_indep(5, 24), qr_encode_indep(7, 24))) == 35
        and ref_35 == 65 == x35_w3["reflected_from_100"]
        and (divmod(35, 24) in leaked_p)
    )
    # Cubic N_3^+- valuation inversion (2*v_p(N_3^-) - v_p(N_3^+)) // 3 == v_p(a)
    for row_c in ctl_gb["omc_val_split_and_cubic_n3_receiver"]["rows"]:
        ev, av, bv, rv = row_c["E"], row_c["a"], row_c["b"], row_c["r"]
        wv = av * bv
        n3p, n3m = bv * wv, av * wv
        if av + bv != ev or (bv - av) != 2 * rv or n3p + n3m != ev * wv or n3p - n3m != 2 * rv * wv:
            x35_and_cubic_ok = False
        for q_p in (2, 3, 5, 7, 11):
            va, vp_n3p, vp_n3m = vp_indep(q_p, av), vp_indep(q_p, n3p), vp_indep(q_p, n3m)
            if (2 * vp_n3m - vp_n3p) != 3 * va:
                x35_and_cubic_ok = False
    # Round 2 K_W(E): 3,960 on 13# (E=518,400) & 29,700 on 17# (E=10^10)
    kw_13 = 1
    for p in bank.through(13):
        kw_13 *= (p - 1) if (518400 % p == 0) else (p - 2)
    kw_17 = 1
    for p in bank.through(17):
        kw_17 *= (p - 1) if (10000000000 % p == 0) else (p - 2)
    if kw_13 != 3960 or kw_17 != 29700:
        x35_and_cubic_ok = False
    if not x35_and_cubic_ok:
        discrepancies += 1

    # 2. E=10^10 [510511, 600599] & Wider E=10^9 [1021021, 1201199] bilateral 0%-Z1 floors + PA_PA exact
    bilat_ok = True
    bilat_summary: Dict[str, Any] = {}
    bilat_specs = (
        ("E10B_hard_head_not_div_E", 10000000000, 510511, 600599, 17, (59, 97, 251, 499, 769), 5243, 537, 3000),
        ("WiderE1B_hard_head_not_div_E", 1000000000, 1021021, 1201199, 17, (59, 97, 251, 499, 769, 997), 10482, 1113, 31601),
    )
    inv_c: Dict[Tuple[int, int], int] = {}
    ap_c: Dict[Tuple[int, int, int], int] = {}

    for lbl, e_val, a_lo, b_hi, h_max, cuts_chk, exp_r, exp_pa, base_q_cap in bilat_specs:
        OP_RECEIPTS["part4_w3_bilat_forest_erh_checks"] += 1
        head_ps = bank.through(h_max)
        u_hi_max = e_val - a_lo
        sq_e = isqrt_int(u_hi_max)
        tail_ps = bank.slice_range(h_max, sq_e)

        # Pure-addition exact R and exact PA_PA on [a_lo, b_hi]
        hw = ((b_hi - a_lo) >> 1) + 1
        head_m = bytearray(hw)
        full_m = bytearray(hw)
        steps_b = 0
        for p in bank.through(sq_e):
            if p == 2:
                continue
            p2 = p * p
            is_hd = p <= h_max
            if p2 <= b_hi:
                lo_p = a_lo if a_lo >= p2 else p2
                ra = lo_p % p
                fa = lo_p if ra == 0 else (lo_p + p - ra)
                if (fa & 1) == 0:
                    fa += p
                il = (fa - a_lo) >> 1
                while il < hw:
                    full_m[il] = 1
                    if is_hd:
                        head_m[il] = 1
                    il += p
                    steps_b += 1
            if p2 <= u_hi_max:
                rb = u_hi_max % p
                iu = (rb >> 1) if ((rb & 1) == 0) else ((rb + p) >> 1)
                lx = e_val - p2
                mi = ((lx - a_lo) >> 1) if lx < b_hi else (hw - 1)
                while iu <= mi:
                    full_m[iu] = 1
                    if is_hd:
                        head_m[iu] = 1
                    iu += p
                    steps_b += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps_b
        r_head = hw - sum(head_m)
        pa_pa_exact = hw - sum(full_m)

        max_c = cuts_chk[-1]
        opp_tail_ps = [p for p in tail_ps if p <= max_c]
        raw_le: Dict[int, Dict[int, int]] = {0: {c: 0 for c in cuts_chk}, 1: {c: 0 for c in cuts_chk}}
        arm_le_opp: Dict[int, Dict[int, Dict[int, int]]] = {
            0: {cs: {co: 0 for co in cuts_chk} for cs in cuts_chk},
            1: {cs: {co: 0 for co in cuts_chk} for cs in cuts_chk},
        }
        arm_gt_opp: Dict[int, Dict[int, Dict[int, int]]] = {
            0: {cs: {co: 0 for co in cuts_chk} for cs in cuts_chk},
            1: {cs: {co: 0 for co in cuts_chk} for cs in cuts_chk},
        }
        horizon_mismatch = 0

        for idx_q, q in enumerate(tail_ps):
            q2 = q * q
            for arm in (0, 1):
                if arm == 0:
                    if q2 > b_hi:
                        continue
                    lo_x = a_lo if a_lo >= q2 else q2
                    hi_x = b_hi
                    res_q = 0
                    arm_u = b_hi
                else:
                    lo_x = a_lo
                    hi_x = b_hi if b_hi <= e_val - q2 else (e_val - q2)
                    res_q = e_val % q
                    arm_u = u_hi_max
                j_lo = ceil_div_int(lo_x - res_q, q)
                j_hi = (hi_x - res_q) // q
                n_len = j_hi - j_lo + 1
                if n_len <= 0:
                    continue
                start_x = res_q + q * j_lo
                z_mask = (1 << n_len) - 1
                for hp in head_ps:
                    z_mask &= ~_affine_bitmask_indep(n_len, start_x, q, hp, 0, inv_c, ap_c)
                    z_mask &= ~_affine_bitmask_indep(n_len, start_x, q, hp, e_val % hp, inv_c, ap_c)
                    if z_mask == 0:
                        break
                if z_mask == 0:
                    continue

                lim_h = isqrt_int(arm_u // q)
                if q - 1 < lim_h:
                    lim_h = q - 1
                p_end = bisect_right_int(tail_ps, lim_h)
                now_m = z_mask
                for p_pr in tail_ps[:p_end]:
                    pr_res = 0 if arm == 0 else (e_val % p_pr)
                    now_m &= ~_affine_bitmask_indep(n_len, start_x, q, p_pr, pr_res, inv_c, ap_c)
                    if now_m == 0:
                        break
                # Verify zero mismatch vs uncontracted baseline on matched scope
                if arm == 0 or q <= base_q_cap:
                    old_m = z_mask
                    for p_pr in tail_ps[:idx_q]:
                        pr_res = 0 if arm == 0 else (e_val % p_pr)
                        old_m &= ~_affine_bitmask_indep(n_len, start_x, q, p_pr, pr_res, inv_c, ap_c)
                        if old_m == 0:
                            break
                    if old_m != now_m:
                        horizon_mismatch += 1
                if now_m == 0:
                    continue

                cnt_raw = now_m.bit_count()
                for c2 in cuts_chk:
                    if q <= c2:
                        raw_le[arm][c2] += cnt_raw

                opp_m = now_m
                opp_arm = 1 - arm
                c_idx = 0
                for p_op in opp_tail_ps:
                    while c_idx < len(cuts_chk) and p_op > cuts_chk[c_idx]:
                        cv = cuts_chk[c_idx]
                        bc = opp_m.bit_count()
                        for cs in cuts_chk:
                            if q <= cs:
                                arm_le_opp[arm][cs][cv] += bc
                            else:
                                arm_gt_opp[arm][cs][cv] += bc
                        c_idx += 1
                    if opp_m != 0:
                        p2_op = p_op * p_op
                        if opp_arm == 0:
                            cl_m = _clip_bitmask_indep(n_len, start_x, q, max(a_lo, p2_op), b_hi)
                            o_res = 0
                        else:
                            cl_m = _clip_bitmask_indep(n_len, start_x, q, a_lo, min(b_hi, e_val - p2_op))
                            o_res = e_val % p_op
                        if cl_m != 0:
                            opp_m &= ~(cl_m & _affine_bitmask_indep(n_len, start_x, q, p_op, o_res, inv_c, ap_c))
                while c_idx < len(cuts_chk):
                    cv = cuts_chk[c_idx]
                    bc = opp_m.bit_count()
                    for cs in cuts_chk:
                        if q <= cs:
                            arm_le_opp[arm][cs][cv] += bc
                        else:
                            arm_gt_opp[arm][cs][cv] += bc
                    c_idx += 1

        def _cell_2d(c_l: int, c_u: int) -> Tuple[int, int, int, int]:
            f_sup = r_head - raw_le[0][c_l] - arm_le_opp[1][c_u][c_l]
            ol = arm_gt_opp[0][c_l][c_u]
            ou = arm_gt_opp[1][c_u][c_l]
            return f_sup, ol, ou, f_sup - ol - ou

        sl_ok = (r_head == exp_r) and (pa_pa_exact == exp_pa) and (horizon_mismatch == 0)
        if lbl == "E10B_hard_head_not_div_E":
            _, ol_499, _, fl_499 = _cell_2d(499, 499)
            _, ol_499_769, _, fl_499_769 = _cell_2d(499, 769)
            _, _, _, fl_59_251 = _cell_2d(59, 251)
            _, _, _, fl_97_97 = _cell_2d(97, 97)
            sl_ok = (
                sl_ok
                and (fl_499 == 469 and ol_499 == 127 > 0)
                and (fl_499_769 == 474 and ol_499_769 == 122 > 0)
                and (fl_59_251 == 24 and fl_97_97 == -16)
                and (fl_499 == adv_gb["bilat47_hard_E10B_1d_c499_floor"])
                and (fl_499_769 == adv_gb["bilat47_hard_E10B_2d_499_769_floor"])
            )
            bilat_summary[lbl] = {
                "R": r_head, "PA_PA": pa_pa_exact, "fl_499": fl_499, "ol_499": ol_499,
                "fl_499_769": fl_499_769, "ol_499_769": ol_499_769, "fl_59_251": fl_59_251, "fl_97_97": fl_97_97,
                "horizon_mismatch": horizon_mismatch, "ok": sl_ok,
            }
        else:
            _, ol_499, _, fl_499 = _cell_2d(499, 499)
            _, ol_997, _, fl_997 = _cell_2d(997, 997)
            _, _, _, fl_59_251 = _cell_2d(59, 251)
            _, _, _, fl_97_97 = _cell_2d(97, 97)
            all_ol_pos = all(_cell_2d(cc, cc)[1] > 0 for cc in cuts_chk)
            sl_ok = (
                sl_ok
                and all_ol_pos
                and (fl_499 == 907 and ol_499 == 426 > 0)
                and (fl_997 == 1098 and ol_997 == 30 > 0)
                and (fl_59_251 == 84 and fl_97_97 == 10)
                and (fl_499 == adv_gb["bilat47_wider_E1B_c499_nonempty_Ltail_floor"])
                and (fl_997 == adv_gb["bilat47_wider_E1B_c997_nonempty_Ltail_floor"])
            )
            bilat_summary[lbl] = {
                "R": r_head, "PA_PA": pa_pa_exact, "fl_499": fl_499, "ol_499": ol_499,
                "fl_997": fl_997, "ol_997": ol_997, "all_ol_pos": all_ol_pos,
                "horizon_mismatch": horizon_mismatch, "ok": sl_ok,
            }
        if not sl_ok:
            bilat_ok = False
    if not bilat_ok:
        discrepancies += 1

    # 3. G[H_x] addresswise union-find local acyclicity on E=1B [510511, 520511] (+59/64, +210 edges)
    #    & marked (arm, p) all-order source faces (585 - 1155 + 1110 - 710 + 305 - 85 + 15 - 1 = 64)
    OP_RECEIPTS["part4_w3_bilat_forest_erh_checks"] += 1
    e_1b, a_1b, b_1b, h_1b = 1000000000, 510511, 520511, 17
    n_1b = ((b_1b - a_1b) >> 1) + 1
    s_mask_1b = (1 << n_1b) - 1
    for p in bank.through(h_1b):
        if p == 2:
            continue
        s_mask_1b &= ~_odd_rail_mask_indep(n_1b, a_1b, 0, p, ap_c)
        s_mask_1b &= ~_odd_rail_mask_indep(n_1b, a_1b, e_1b % p, p, ap_c)
    tail_1b = bank.slice_range(h_1b, isqrt_int(e_1b - a_1b))
    q0_1b = tail_1b[0]
    a_unm: Dict[int, int] = {}
    a_mk: Dict[Tuple[int, int], int] = {}
    for p in tail_1b:
        p2 = p * p
        lm = s_mask_1b & _odd_rail_mask_indep(n_1b, a_1b, 0, p, ap_c) & _interval_mask_indep(n_1b, ceil_div_int(p2 - a_1b, 2), n_1b - 1)
        um = s_mask_1b & _odd_rail_mask_indep(n_1b, a_1b, e_1b % p, p, ap_c) & _interval_mask_indep(n_1b, 0, (e_1b - p2 - a_1b) >> 1)
        if lm != 0:
            a_mk[(0, p)] = lm
        if um != 0:
            a_mk[(1, p)] = um
        if (lm | um) != 0:
            a_unm[p] = lm | um

    k_1b = s_mask_1b.bit_count()
    inc_1b = sum(m.bit_count() for m in a_unm.values())
    nodes_1b = sorted(a_unm)
    edges_1b: List[Tuple[int, int, int]] = []
    for i in range(len(nodes_1b)):
        pi = nodes_1b[i]
        mi = a_unm[pi]
        for j in range(i + 1, len(nodes_1b)):
            pj = nodes_1b[j]
            wt = (mi & a_unm[pj]).bit_count()
            if wt > 0:
                edges_1b.append((wt, pi, pj))
    par_1b = {p: p for p in nodes_1b}

    def _rt1b(xp: int) -> int:
        while par_1b[xp] != xp:
            xp = par_1b[xp]
        return xp

    adj_1b: Dict[int, Set[int]] = {p: set() for p in nodes_1b}
    fc_1b = 0
    rest_1b: List[Tuple[int, int, int]] = []
    for wt, p, q in sorted(edges_1b, key=lambda it: (-it[0], it[1], it[2])):
        rx, ry = _rt1b(p), _rt1b(q)
        if rx != ry:
            par_1b[rx] = ry
            adj_1b[p].add(q)
            adj_1b[q].add(p)
            fc_1b += wt
        else:
            rest_1b.append((wt, p, q))

    def _lpath(pc: int, qt: int, mc: int, sv: Set[int]) -> bool:
        if mc == 0:
            return False
        if pc == qt:
            return True
        for vn in sorted(adj_1b[pc]):
            if vn not in sv and _lpath(vn, qt, mc & a_unm[vn], sv | {vn}):
                return True
        return False

    lc_1b = fc_1b
    ex_e_1b = 0
    for wt, p, q in rest_1b:
        if not _lpath(p, q, a_unm[p] & a_unm[q], {p}):
            adj_1b[p].add(q)
            adj_1b[q].add(p)
            lc_1b += wt
            ex_e_1b += 1

    # Addresswise union-find check across all 585 live x
    uf_viol_1b = 0
    w_exact_1b = 0
    for j_idx in range(n_1b):
        if ((s_mask_1b >> j_idx) & 1) == 0:
            continue
        hx = [p for p in nodes_1b if ((a_unm[p] >> j_idx) & 1) == 1]
        if len(hx) == 0:
            w_exact_1b += 1
            continue
        hx_s = set(hx)
        uf = {p: p for p in hx}
        for p in hx:
            for q in adj_1b[p] & hx_s:
                if p < q:
                    rp, rq = p, q
                    while uf[rp] != rp:
                        rp = uf[rp]
                    while uf[rq] != rq:
                        rq = uf[rq]
                    if rp == rq:
                        uf_viol_1b += 1
                    else:
                        uf[rp] = rq

    # Marked (arm, p) all-order source faces on E=1B [510511, 520511]
    mk_labels = sorted(a_mk)
    mk_moms: Dict[int, int] = {1: sum(m.bit_count() for m in a_mk.values())}
    mk_adj: Dict[Tuple[int, int], Set[Tuple[int, int]]] = {lb: set() for lb in mk_labels}
    mk_pairs: Dict[Tuple[Tuple[int, int], Tuple[int, int]], int] = {}
    b_emp = m24_emp = 0
    for i in range(len(mk_labels)):
        li = mk_labels[i]
        mi = a_mk[li]
        for j in range(i + 1, len(mk_labels)):
            lj = mk_labels[j]
            if not _marked_face_feasible_indep((li, lj), e_1b, a_1b, b_1b, q0_1b, False):
                b_emp += 1
                continue
            if not _marked_face_feasible_indep((li, lj), e_1b, a_1b, b_1b, q0_1b, True):
                m24_emp += 1
                continue
            im = mi & a_mk[lj]
            if im != 0:
                mk_adj[li].add(lj)
                mk_pairs[(li, lj)] = im
    mk_moms[2] = sum(m.bit_count() for m in mk_pairs.values())

    def _ext_mk(deg: int, m_c: int, cands: Set[Tuple[int, int]]) -> None:
        for vl in sorted(cands):
            mn = m_c & a_mk[vl]
            if mn != 0:
                mk_moms[deg] = mk_moms.get(deg, 0) + mn.bit_count()
                _ext_mk(deg + 1, mn, cands & mk_adj[vl])

    for (li, lj), mp in mk_pairs.items():
        ci = mk_adj[li] & mk_adj[lj]
        if ci:
            _ext_mk(3, mp, ci)

    alt_1b = k_1b + sum((-v if (d & 1) == 1 else v) for d, v in mk_moms.items())
    fl3_1b = k_1b - mk_moms[1] + mk_moms[2] - mk_moms[3]
    fl5_1b = fl3_1b + mk_moms[4] - mk_moms[5]
    w3_g1b = ver_lf["local_support_acyclic_graphs"]["E1B_hist"]
    w3_f1b = ver_lf["marked_all_order_source_faces"]["E1B_faces"]
    local_forest_faces_ok = (
        uf_viol_1b == 0
        and k_1b == 585 == w3_g1b["carrier_R"]
        and (k_1b - inc_1b + fc_1b) == -183 == w3_g1b["global_forest_floor"]
        and (k_1b - inc_1b + lc_1b) == 59 == w3_g1b["local_acyclic_floor"]
        and w_exact_1b == 64 == w3_g1b["actual_PA_PA"]
        and ex_e_1b == 210 == w3_g1b["extra_edges_admitted"]
        and (lc_1b - fc_1b) == 242 == w3_g1b["local_acyclic_extra_credit"]
        and len(mk_labels) == 476 == w3_f1b["nonempty_marked_labels"]
        and b_emp == 11323 == w3_f1b["ops"]["birth_empty"]
        and m24_emp == 921 == w3_f1b["ops"]["mod24_empty"]
        and mk_moms == {1: 1155, 2: 1110, 3: 710, 4: 305, 5: 85, 6: 15, 7: 1}
        and alt_1b == 64 == w3_f1b["alternating_sum"]
        and fl3_1b == -170 == w3_f1b["floor3"]
        and fl5_1b == 50 == w3_f1b["floor5"]
    )
    if not local_forest_faces_ok:
        discrepancies += 1

    # 4. E = 4,194,306 row-local prior contraction 25,640 -> 3,406 & +67 / +49 cap verification
    OP_RECEIPTS["part4_w3_bilat_forest_erh_checks"] += 1
    m_4m = 2097153
    e_4m = 2 * m_4m
    h_4m = m_4m - 1
    cuts_4m = (31, 97, 251, 499, 659, 661, 769, 997)
    cuts_4m_set = set(cuts_4m)
    ps_4m = bank.through(isqrt_int(h_4m))
    qs_4m = [q for q in ps_4m if 5 <= q <= 997]
    rows_4m: List[Dict[str, Any]] = []
    prior_unc = prior_con = 0
    for p in ps_4m:
        if p < 5 or b_pulse_z(e_4m, p) == 1:
            continue
        hi_k = h_4m // p
        nb = ((hi_k - p) >> 1) + 1
        if nb <= 0:
            continue
        rails = [z for z in MOD24_UNITS if (e_4m - p * z) % 24 in MOD24_UNIT_SET]
        zm = 0
        for zr in rails:
            zm |= _odd_rail_mask_indep(nb, p, zr, 24, ap_c)
        prev_p = [q for q in ps_4m if 3 < q < p]
        short_p = [q for q in prev_p if q * q <= hi_k]
        for q in short_p:
            zm &= ~_odd_rail_mask_indep(nb, p, 0, q, ap_c)
        prior_unc += len(prev_p)
        prior_con += len(short_p)
        jc = zm.bit_count()
        um = 0
        vals_p: Dict[int, int] = {}
        costs_p: Dict[int, int] = {}
        for idx_q, q in enumerate(qs_4m, 1):
            if p != q:
                hi_q = (e_4m - q * q) // p
                if hi_k < hi_q:
                    hi_q = hi_k
                ej = (hi_q - p) >> 1
                if ej >= 0:
                    hm = _interval_mask_indep(nb, 0, ej)
                    inv_pq = inv_c.get((p % q, q))
                    if inv_pq is None:
                        inv_pq = ipow_mod(p % q, q - 2, q)
                        inv_c[(p % q, q)] = inv_pq
                    r_ref = (e_4m * inv_pq) % q
                    um |= zm & _odd_rail_mask_indep(nb, p, r_ref, q, ap_c) & hm
            if q in cuts_4m_set:
                vals_p[q] = jc - um.bit_count()
                costs_p[q] = idx_q
        rows_4m.append({"values": vals_p, "costs": costs_p})

    cap_661 = sum(r["values"][661] for r in rows_4m)
    chk_661 = sum(r["costs"][661] for r in rows_4m)
    disc_997 = sum(r["costs"][997] for r in rows_4m)
    # Exact pure-integer greedy allocation on rows_4m
    cs_g = [31] * len(rows_4m)
    tot_g = sum(r["values"][31] for r in rows_4m)
    while tot_g >= 140336:
        best_g: Optional[Tuple[int, int, int, int]] = None
        for i, row in enumerate(rows_4m):
            oc = cs_g[i]
            ov = row["values"][oc]
            ok_c = row["costs"][oc]
            for c in cuts_4m:
                if c <= oc:
                    continue
                gn = ov - row["values"][c]
                dc = row["costs"][c] - ok_c
                if gn > 0 and dc > 0:
                    if best_g is None:
                        best_g = (gn, dc, i, c)
                    else:
                        bg, bdc, bi, bc = best_g
                        if gn * bdc > bg * dc or (gn * bdc == bg * dc and (gn, -dc, -i, -c) > (bg, -bdc, -bi, -bc)):
                            best_g = (gn, dc, i, c)
        if best_g is None:
            break
        tot_g -= best_g[0]
        cs_g[best_g[2]] = best_g[3]
    fl_greedy_4m = 140336 - tot_g
    rep_chk_4m = sum(rows_4m[i]["costs"][cs_g[i]] for i in range(len(rows_4m)))
    w3_4m = adv_lf["anchor_E4194306_row_local_forecast"]
    e4m_ok = (
        len(rows_4m) == 226 == w3_4m["rows_count"]
        and prior_unc == 25640 == w3_4m["prior_checks_uncontracted"]
        and prior_con == 3406 == w3_4m["prior_checks_contracted"]
        and cap_661 == 140269 == w3_4m["uniform_curves"]["661"]["cap"]
        and (140336 - cap_661) == 67 == w3_4m["uniform_curves"]["661"]["floor"]
        and chk_661 == 26894 == w3_4m["uniform_curves"]["661"]["source_checks"]
        and disc_997 == 37516 == w3_4m["discovery_scan_source_checks_through_997"]
        and fl_greedy_4m == 49 == w3_4m["row_local_greedy"]["floor"]
        and rep_chk_4m == 6936 == w3_4m["row_local_greedy"]["replay_source_checks"]
    )
    if not e4m_ok:
        discrepancies += 1

    # 5. Fresh ERH conductors D = 3,016,843 = 509*5927 & D = 3,247,003 (prime, inert<=31)
    #    + all 8 conductors factorization/h/inert + discrete O_D = 1 *sq P_D + discrete Abel + finite-seam IBP!
    OP_RECEIPTS["part4_w3_bilat_forest_erh_checks"] += 1
    erh_rows_w3 = erh_w3["conductors_8_rows"]
    erh_ok = True
    erh_summary: List[Dict[str, Any]] = []
    tol_fx = FX_S // 500  # 2e-3 tolerance for independent Simpson check vs certified Boole pincer

    # Finite-seam T0=1, y=1/2 IBP identity check (k in {0, 2, 4}):
    #   k=0: erfc(1/2) == erfc(e^{1/2}/2) + (1/(2*sqrt(pi))) int_0^1 e^{t/2} e^{-e^t/4} dt
    #   k>=1: (1/(k-1)!) int_0^1 t^{k-1} erfc(e^{t/2}/2) dt == (1/k!) erfc(e^{1/2}/2) + (1/(2*sqrt(pi)*k!)) int_0^1 t^k e^{t/2} e^{-e^t/4} dt
    ibp_ok = True
    n_ibp = 64
    h_ibp = FX_S // n_ibp
    y_half = FX_S >> 1
    e_h1 = fx_exp_pos(y_half)
    erfc_bnd = fx_erfc_taylor(fx_mul(y_half, e_h1))
    erfc_y0 = fx_erfc_taylor(y_half)
    for idx_k, (k_v, fac, fac_m1) in enumerate(((0, 1, 1), (2, 2, 1), (4, 24, 6))):
        rhs_s = lhs_s = 0
        for j in range(n_ibp + 1):
            ws = 1 if (j == 0 or j == n_ibp) else (4 if (j & 1) == 1 else 2)
            tj = j * h_ibp
            eh = fx_exp_pos(tj >> 1)
            et = fx_exp_pos(tj)
            tk = FX_S if k_v == 0 else (fx_mul(tj, tj) if k_v == 2 else fx_mul(fx_mul(tj, tj), fx_mul(tj, tj)))
            fr = fx_mul(fx_mul(tk, eh), fx_exp_neg(et >> 2))
            rhs_s += ws * fr
            if k_v >= 1:
                tkm1 = tj if k_v == 2 else fx_mul(fx_mul(tj, tj), tj)
                fl = fx_mul(tkm1, fx_erfc_taylor(fx_mul(y_half, eh)))
                lhs_s += ws * fl
        rhs_int = fx_div(fx_mul(y_half, fx_mul(rhs_s, h_ibp) // 3), FX_SQRT_PI) // fac
        bnd_k = erfc_bnd // fac
        lhs_val = erfc_y0 if k_v == 0 else ((fx_mul(lhs_s, h_ibp) // 3) // fac_m1)
        if abs(lhs_val - (bnd_k + rhs_int)) > (FX_S // 1000000) or bnd_k <= (FX_S // 100):
            ibp_ok = False
        w3_ibp_row = erh_w3["iterErfc_finite_seam_T0_1_ibp_bridge"]["rows"][idx_k]
        if not (w3_ibp_row["ibp_identity_overlap_ok"] and w3_ibp_row["boundary_term_strictly_load_bearing"]):
            ibp_ok = False

    for d_val in ERH_8_CONDUCTORS:
        OP_RECEIPTS["part4_w3_bilat_forest_erh_checks"] += 1
        facs = bank.factorize_exact(d_val)
        is_prime_d = len(facs) == 1 and facs[0][1] == 1
        h_ex = class_number_reduced_forms_indep(d_val)
        inert_31 = all(kronecker_neg_d_prime_indep(d_val, p) == -1 for p in bank.through(31))
        fni = fs = 0
        for p in bank.through(200):
            cp = kronecker_neg_d_prime_indep(d_val, p)
            if cp != -1 and fni == 0:
                fni = p
            if cp == 1 and fs == 0:
                fs = p
                break
        rw_d = erh_rows_w3[str(d_val)]
        ok_d = (
            ([[p, e] for p, e in facs] == rw_d["factors"])
            and (is_prime_d == rw_d["is_prime_conductor"])
            and (h_ex == rw_d["h_exact"])
            and (inert_31 == rw_d["inert_through_31"])
            and (fni == rw_d["first_non_inert"])
            and (fs == rw_d["first_split"])
        )

        # Full Euler-product P_D, O_D = 1 *sq P_D rearrangement, discrete Abel, & Simpson principal integral
        # on the two fresh Run 47 conductors D=3,016,843 & D=3,247,003 (plus D=656,755 historical anchor!)
        if d_val in (656755, 3016843, 3247003):
            sqrt_d = fx_sqrt(d_val * FX_S)
            c_fx = fx_div(2 * FX_PI, sqrt_d)
            u_lim = (40 * FX_S) // c_fx + 1
            p_d = [0] * (u_lim + 1)
            p_d[1] = 1
            for p in bank.through(u_lim):
                cp = kronecker_neg_d_prime_indep(d_val, p)
                if cp == -1:
                    continue
                if cp == 0:
                    for m in range(u_lim // p, 0, -1):
                        vm = p_d[m]
                        if vm != 0:
                            p_d[m * p] += vm
                else:
                    nz_m = [(m, p_d[m]) for m in range(1, u_lim // p + 1) if p_d[m] != 0]
                    pe = p
                    while pe <= u_lim:
                        lim_m = u_lim // pe
                        for m, vm in nz_m:
                            if m > lim_m:
                                break
                            p_d[m * pe] += 2 * vm
                        pe *= p
            o_d = [0] * (u_lim + 1)
            for d_s in range(1, isqrt_int(u_lim) + 1):
                d2 = d_s * d_s
                q_m = 1
                n_m = d2
                while n_m <= u_lim:
                    pq = p_d[q_m]
                    if pq != 0:
                        o_d[n_m] += pq
                    q_m += 1
                    n_m += d2
            # Verify 43-M2a O_D = 1 *sq P_D exponential rearrangement & discrete Abel at t = 0
            q0_fx = fx_exp_neg(c_fx)
            # Direct A_O(q0) vs sum_{m} P_D(m) sum_{m*d^2<=U} q0^{m*d^2}
            nz_px = [(n, p_d[n]) for n in range(1, u_lim + 1) if p_d[n] != 0]
            nz_ord = [(n, o_d[n]) for n in range(1, u_lim + 1) if o_d[n] != 0]
            ao_dir = sum(an * fx_exp_neg(n * c_fx) for n, an in nz_ord if n * c_fx < 42 * FX_S)
            ao_rearr = 0
            for m, pm in nz_px:
                if m * c_fx >= 42 * FX_S:
                    break
                d_s = 1
                sub_s = 0
                while m * d_s * d_s <= u_lim and m * d_s * d_s * c_fx < 42 * FX_S:
                    sub_s += fx_exp_neg(m * d_s * d_s * c_fx)
                    d_s += 1
                ao_rearr += pm * sub_s
            # Discrete Abel summation check on P_D at t = 0:
            # sum_{n=1}^U P_D(n) q^n == S_P(U) q^U + (1 - q) sum_{n=1}^{U-1} S_P(n) q^n
            ap_dir = sum(an * fx_exp_neg(n * c_fx) for n, an in nz_px if n * c_fx < 42 * FX_S)
            sp_run = 0
            abel_bulk = 0
            for n in range(1, u_lim):
                sp_run += p_d[n]
                if n * c_fx < 42 * FX_S:
                    abel_bulk += sp_run * fx_exp_neg(n * c_fx)
            sp_u = sp_run + p_d[u_lim]
            ap_abel = sp_u * fx_exp_neg(u_lim * c_fx) + fx_mul(FX_S - q0_fx, abel_bulk)
            if abs(ao_dir - ao_rearr) > (FX_S // 100000) or abs(ap_dir - ap_abel) > (FX_S // 100000):
                ok_d = False

            # Composite Simpson over [0, 10] with N = 160 for aggregate principal integral margins
            n_q = 160
            h_t = (10 * FX_S) // n_q
            acc_px = [0, 0, 0]
            acc_ord = [0, 0, 0]
            for j in range(n_q + 1):
                ws = 1 if (j == 0 or j == n_q) else (4 if (j & 1) == 1 else 2)
                tj = j * h_t
                c_et = fx_mul(c_fx, fx_exp_pos(tj))
                if c_et >= 42 * FX_S:
                    continue
                ehalf = fx_exp_pos(tj >> 1)
                t2 = fx_mul(tj, tj)
                t4 = fx_mul(t2, t2)
                a_px = sum(an * fx_exp_neg(n * c_et) for n, an in nz_px if n * c_et < 42 * FX_S)
                a_ord = sum(an * fx_exp_neg(n * c_et) for n, an in nz_ord if n * c_et < 42 * FX_S)
                gp = fx_mul(ehalf, a_px)
                go = fx_mul(ehalf, a_ord)
                acc_px[0] += ws * gp
                acc_px[1] += ws * fx_mul(t2, gp)
                acc_px[2] += ws * fx_mul(t4, gp)
                acc_ord[0] += ws * go
                acc_ord[1] += ws * fx_mul(t2, go)
                acc_ord[2] += ws * fx_mul(t4, go)
            deb_px = [(2 * fx_mul(acc_px[0], h_t)) // 3, fx_mul(acc_px[1], h_t) // 3, fx_mul(acc_px[2], h_t) // 36]
            deb_ord = [(2 * fx_mul(acc_ord[0], h_t)) // 3, fx_mul(acc_ord[1], h_t) // 3, fx_mul(acc_ord[2], h_t) // 36]
            ord_m = [2 * h_ex * FX_S - deb_ord[0], 8 * h_ex * FX_S - deb_ord[1], 32 * h_ex * FX_S - deb_ord[2]]
            px_m = [
                fx_mul(2 * h_ex * FX_S, FX_INV_ZETA2) - deb_px[0],
                fx_mul(8 * h_ex * FX_S, FX_INV_ZETA2) - deb_px[1],
                fx_mul(32 * h_ex * FX_S, FX_INV_ZETA2) - deb_px[2],
            ]
            ord_s = ["+" if m > 0 else "-" for m in ord_m]
            px_s = ["+" if m > 0 else "-" for m in px_m]
            for idx_k in range(3):
                w3_o = rw_d["principal_integral"]["ordinary_rows"][idx_k]["margin_pincer"]
                w3_p = rw_d["principal_integral"]["px_rows"][idx_k]["margin_pincer"]
                o_lo = (int(w3_o["lo_rat"]["num"]) * FX_S) // int(w3_o["lo_rat"]["den"])
                o_hi = ceil_div_int(int(w3_o["hi_rat"]["num"]) * FX_S, int(w3_o["hi_rat"]["den"]))
                p_lo = (int(w3_p["lo_rat"]["num"]) * FX_S) // int(w3_p["lo_rat"]["den"])
                p_hi = ceil_div_int(int(w3_p["hi_rat"]["num"]) * FX_S, int(w3_p["hi_rat"]["den"]))
                if not ((o_lo - tol_fx <= ord_m[idx_k] <= o_hi + tol_fx) and (p_lo - tol_fx <= px_m[idx_k] <= p_hi + tol_fx)):
                    ok_d = False
            if ord_s != rw_d["ord_k0_k2_k4_signs"] or px_s != rw_d["px_k0_k2_k4_signs"]:
                ok_d = False
        if not ok_d:
            erh_ok = False
        erh_summary.append({"D": d_val, "factors": [[p, e] for p, e in facs], "h_exact": h_ex, "inert_31": inert_31, "ok": ok_d})

    if not (erh_ok and ibp_ok):
        discrepancies += 1

    return {
        "discrepancies": discrepancies,
        "x35_omc_val_split_cubic_N3_and_KW_ok": x35_and_cubic_ok,
        "bilat_E10B_and_wider_E1B_exact_ok": bilat_ok,
        "bilat_summary": bilat_summary,
        "local_acyclic_E1B_union_find_and_marked_faces_64_ok": local_forest_faces_ok,
        "row_local_E4194306_contraction_and_67_49_ok": e4m_ok,
        "erh_8cond_D3016843_D3247003_and_ibp_abel_ok": erh_ok and ibp_ok,
        "erh_8cond_summary": erh_summary,
    }


def run_part_4_standalone_reconstruction(
    bank: DynamicPrimeBankSet, receipts: Dict[str, Dict[str, Any]]
) -> Dict[str, Any]:
    r_w1 = _recon_w1_cayley_coset_g8_mur(bank, receipts["W1"])
    r_w2 = _recon_w2_linear_gram_weil_allk(bank, receipts["W2"])
    r_w3 = _recon_w3_bilat_forest_erh(bank, receipts["W3"])
    total_disc = r_w1["discrepancies"] + r_w2["discrepancies"] + r_w3["discrepancies"]
    return {
        "total_discrepancies": total_disc,
        "independent_dynamic_reconstruction_0_discrepancies": total_disc == 0,
        "w1_cayley_coset_g8_mur": r_w1,
        "w2_linear_gram_weil_allk": r_w2,
        "w3_bilat_10B_forest_erh": r_w3,
    }


# =============================================================================
# 8. Part 5 -- Cosmic Pure-Integer Intensional Lift (10^6..10^24)
#    & Cross-Worker 6-Bucket Epistemic Guardrail Audit (0 Duplicate IDs)
# =============================================================================


def run_part_5_cosmic_intensional_lift(bank: DynamicPrimeBankSet) -> Dict[str, Any]:
    """Pure integer-multiplication intensional checks across all 7 cosmic scales
    N in {10^6, 10^9, 10^12, 63^8, 64^8, 10^18, 10^24} (0 `**`, 0 `pow`, 0 floats):
      1. Sharp 4*W_N square-invariant lift + universal 8*W_N & odd-prime p*W_N failures
      2. Power-QR Carry at cosmic N + 1 (incl. 10^24 + 1) & mod-24 square quotient transport
      3. Cayley/Lambert 4-way ratio + #049 valuation split + directional Fuss recurrence
      4. #169 Cofactor square-horizon contraction p <= min(q - 1, isqrt(U // q))
      5. Marked-source birth B(P, q0) + mod-24 unit-rail D^2==1 + #010/#013 GridCoord/qr_mul/qr_sub_borrow
      6. Cauchy-Schwarz L_eff(c) <= (n+1)/2 Lagrange defect + K-orial vs power-primorial lock + 41-M2a U//(z+1)^2
    """
    s10_3 = 1000
    s10_6 = s10_3 * s10_3
    s10_9 = s10_6 * s10_3
    s10_11 = s10_9 * 100
    s10_12 = s10_6 * s10_6
    s63_2 = 63 * 63
    s63_4 = s63_2 * s63_2
    s63_8 = s63_4 * s63_4
    s64_2 = 64 * 64
    s64_4 = s64_2 * s64_2
    s64_8 = s64_4 * s64_4
    s10_18 = s10_9 * s10_9
    s10_24 = s10_12 * s10_12

    assert s63_8 == 248155780267521
    assert s64_8 == 281474976710656

    cosmic_scales: Tuple[Tuple[str, int], ...] = (
        ("10^6", s10_6),
        ("10^9", s10_9),
        ("10^12", s10_12),
        ("63^8", s63_8),
        ("64^8", s64_8),
        ("10^18", s10_18),
        ("10^24", s10_24),
    )

    a_star_13_12 = _head_only_min_anchor_indep(13, 12, bank)
    w_7 = _primorial_indep(7, bank)   # 210
    w_11 = _primorial_indep(11, bank) # 2310
    w_19 = _primorial_indep(19, bank) # 9699690

    scale_rows: List[Dict[str, Any]] = []
    total_lift_viol = 0

    for label, nv in cosmic_scales:
        OP_RECEIPTS["part5_cosmic_lift_checks"] += 1
        s = isqrt_int(nv)
        e_cos = 2 * nv
        scale_viol = 0

        # 1. Sharp 4*W_N square-invariant lift at cosmic shift j = nv + 1, plus 8*W_N & p*W_N failures
        sq_4wn_ok = True
        for w_base, odd_p_fail in ((w_7, 3), (w_11, 5)):
            m4w = 4 * w_base
            m8w = 8 * w_base
            for a_u in (1, 13, 17, 19, 23):
                if ((a_u + (nv + 1) * w_base) * (a_u + (nv + 1) * w_base)) % m4w != (a_u * a_u) % m4w:
                    sq_4wn_ok = False
            if (((1 + 2 * w_base) * (1 + 2 * w_base) - 1) % m8w) != m4w:
                sq_4wn_ok = False
            if (((1 + w_base) * (1 + w_base) - 1) % (odd_p_fail * w_base)) == 0:
                sq_4wn_ok = False
        if not sq_4wn_ok:
            scale_viol += 1

        # 2. Power-QR Carry at cosmic N + 1 (explicitly including 10^24 + 1) & mod-24 square quotient transport
        pqr_cos_ok = True
        n_p1 = nv + 1
        for d_base in (5, 7, 11, 13, 17, 23):
            q_d, r_d = divmod(n_p1, d_base)
            # Power-grid transport: (d*q + r) * p^2 = d*(q*p^2 + (r*p^2)//d) + (r*p^2)%d
            p_tr = 29
            p2_tr = p_tr * p_tr
            lhs_q, lhs_r = divmod(n_p1 * p2_tr, d_base)
            rhs_q = q_d * p2_tr + (r_d * p2_tr) // d_base
            rhs_r = (r_d * p2_tr) % d_base
            if lhs_q != rhs_q or lhs_r != rhs_r:
                pqr_cos_ok = False
        for r_u in MOD24_UNITS:
            y_m24 = (24 * nv + r_u) * 49
            if y_m24 % 24 != r_u or y_m24 // 24 != (49 * nv + 2 * r_u):
                pqr_cos_ok = False
        if not pqr_cos_ok:
            scale_viol += 1

        # 3. Cayley/Lambert 4-way ratio + #049 valuation split + directional Fuss recurrence at cosmic scale
        s_c = 15 * (nv // 30) + 5
        p_c = 15 * (nv // 30) + 15
        e_c = s_c + p_c
        w_c = s_c * p_c
        lam_n, lam_d = 2 * s_c, p_c - s_c
        cayley_cos_ok = (
            fp_eq((s_c, e_c), (lam_n, 2 * (lam_d + lam_n)))
            and fp_eq((w_c, e_c * e_c), (2 * w_c, 2 * (s_c * s_c + p_c * p_c + 2 * w_c)))
            and (p_c * w_c + s_c * w_c == e_c * w_c)
            and (p_c * w_c - s_c * w_c == (p_c - s_c) * w_c)
        )
        for q_p in (2, 3, 5, 7):
            vs, vp_v, ve, vw = vp_indep(q_p, s_c), vp_indep(q_p, p_c), vp_indep(q_p, e_c), vp_indep(q_p, w_c)
            min_sp = vs if vs <= vp_v else vp_v
            rhs_min = ve if ve <= (vw >> 1) else (vw >> 1)
            if min_sp != rhs_min:
                cayley_cos_ok = False
        if not cayley_cos_ok:
            scale_viol += 1

        # 4. #169 Cofactor square-horizon contraction p <= min(q - 1, isqrt(U // q)) at cosmic U = nv
        q_cos = isqrt_int(s) + 17
        u_max_q = nv // q_cos
        lim_h = isqrt_int(u_max_q)
        bound_h = (q_cos - 1) if (q_cos - 1) < lim_h else lim_h
        p_wit = 11 if 11 <= bound_h else 3
        u_wit = p_wit * (u_max_q // p_wit)
        q_hi = s // 3
        if q_hi < 23:
            q_hi = 23
        lim_hi = isqrt_int(nv // q_hi)
        cof_ok = (
            q_cos <= u_wit <= u_max_q
            and q_cos * u_wit <= nv
            and (u_wit % p_wit == 0)
            and (p_wit <= bound_h)
            and (lim_hi < q_hi - 1)
        )
        if not cof_ok:
            scale_viol += 1

        # 5. Marked-source birth B(P, q0) & mod-24 unit-rail D^2==1 + #010/#013 GridCoord / qr_mul / qr_sub_borrow
        birth_grid_ok = True
        q0_c = 19
        p_pair_c = (19, 23, 29)
        b_raw_c = _marked_birth_indep(p_pair_c, q0_c)
        d_prod_c = 19 * 23 * 29
        if (d_prod_c * d_prod_c) % 24 != 1 or b_raw_c != d_prod_c:
            birth_grid_ok = False
        for z_u in MOD24_UNITS:
            rb_c = _marked_rail_birth_indep(p_pair_c, q0_c, z_u)
            if rb_c % 24 != z_u or rb_c < b_raw_c:
                birth_grid_ok = False
        for anc in (24, 120, 720, 840):
            ca = qr_encode_indep(nv + 11, anc)
            cb = qr_encode_indep(nv + 29, anc)
            if qr_decode_indep(anc, qr_mul_indep(anc, ca, cb)) != (nv + 11) * (nv + 29):
                birth_grid_ok = False
            if qr_decode_indep(anc, qr_sub_borrow_indep(anc, cb, ca)) != 18:
                birth_grid_ok = False
            t_e, r_e = qr_encode_indep(e_cos, anc)
            t_n, r_n = qr_encode_indep(s + 19, anc)
            _, _, ref_v = target_reflection_grid_borrow_indep(anc, t_e, r_e, t_n, r_n)
            if ref_v != e_cos - (s + 19):
                birth_grid_ok = False
            gw = grid_coord_wave_shear_indep(anc, 7, nv + 11)
            if anc * gw[0] + gw[1] != 7 * gw[2] + gw[3]:
                birth_grid_ok = False
        if not birth_grid_ok:
            scale_viol += 1

        # 6. Cauchy-Schwarz L_eff(c) <= (n+1)/2 Lagrange defect + K-orial vs power-primorial lock + 41-M2a U//(z+1)^2
        n_cs = 5
        c_cos = [nv + comb_int(n_cs, i) for i in range(n_cs)]
        norm2_c = sum(ci * ci for ci in c_cos)
        sum_c = sum(c_cos)
        lag_l = n_cs * norm2_c - sum_c * sum_c
        lag_r = sum((c_cos[i] - c_cos[j]) * (c_cos[i] - c_cos[j]) for i in range(n_cs) for j in range(i + 1, n_cs))
        leff_c = fp_make(norm2_c + sum_c * sum_c, 2 * norm2_c)
        cs_cos_ok = (lag_l == lag_r > 0) and fp_le(leff_c, (n_cs + 1, 2))
        k_cos = korial_int(nv + 3, 24)
        lock_ok = (k_cos % factorial_int(24) == 0) and (vp_indep(5, nv * a_star_13_12 + 5) == 1)
        # Power-primorial carry contrast: 5 | W_19 with v_5(W_19) = 1 -> exists t with v_5(t*W_19 + 5) > 1
        t_brk = 1
        w19_d5 = w_19 // 5
        while (t_brk * w19_d5 + 1) % 5 != 0:
            t_brk += 1
        lock_ok = lock_ok and (vp_indep(5, t_brk * w_19 + 5) > 1)
        qf_ok = (nv // ((s + 1) * (s + 1)) == 0)
        if nv == s10_24:
            qf_ok = qf_ok and (nv // ((s10_11 + 1) * (s10_11 + 1)) == 99) and (nv // ((s10_12 + 1) * (s10_12 + 1)) == 0)
        if not (cs_cos_ok and lock_ok and qf_ok):
            scale_viol += 1

        total_lift_viol += scale_viol
        scale_rows.append(
            {
                "label": label,
                "N_str": str(nv),
                "isqrt_N_str": str(s),
                "sharp_4WN_and_counterexamples_ok": sq_4wn_ok,
                "power_qr_carry_and_mod24_transport_ok": pqr_cos_ok,
                "cayley_lambert_val_split_fuss_ok": cayley_cos_ok,
                "cofactor_square_horizon_ok": cof_ok,
                "marked_birth_mod24_and_grid_ok": birth_grid_ok,
                "cauchy_schwarz_Leff_korial_and_qf_ok": cs_cos_ok and lock_ok and qf_ok,
                "leff_cosmic_dec": fp_fmt(leff_c, 6),
                "scale_violations": scale_viol,
            }
        )

    return {
        "cosmic_intensional_lift_1e6_to_1e24_0_viol": total_lift_viol == 0,
        "total_lift_violations": total_lift_viol,
        "scales_verified": [lbl for lbl, _ in cosmic_scales],
        "per_scale_verifications": scale_rows,
    }


def audit_six_bucket_guardrails(
    receipts: Dict[str, Dict[str, Any]], wset_guardrails: Sequence[Dict[str, str]]
) -> Dict[str, Any]:
    canonical_set = set(CANONICAL_SIX_BUCKETS)
    all_pairs = (
        ("W1", receipts["W1"].get("guardrails", [])),
        ("W2", receipts["W2"].get("guardrails", [])),
        ("W3", receipts["W3"].get("guardrails", [])),
        ("W_SET", list(wset_guardrails)),
    )
    seen_ids: Set[str] = set()
    dup_ids: List[str] = []
    bad_buckets: List[Dict[str, str]] = []
    missing_fields: List[str] = []
    hist: Dict[str, int] = {b: 0 for b in CANONICAL_SIX_BUCKETS}
    per_worker_counts: Dict[str, int] = {}
    total = 0

    for w_tag, g_list in all_pairs:
        per_worker_counts[w_tag] = len(g_list)
        for g in g_list:
            total += 1
            gid = str(g.get("id", "")).strip()
            bk = str(g.get("epistemic_bucket", "")).strip()
            if len(gid) == 0 or len(str(g.get("title", "")).strip()) == 0 or len(str(g.get("detail", "")).strip()) == 0:
                missing_fields.append(f"{w_tag}:{gid or '<blank>'}")
            if gid in seen_ids:
                dup_ids.append(gid)
            seen_ids.add(gid)
            if bk not in canonical_set:
                bad_buckets.append({"worker": w_tag, "id": gid, "bucket": bk})
            else:
                hist[bk] += 1

    passed = (
        (total == 24)
        and (len(bad_buckets) == 0)
        and (len(dup_ids) == 0)
        and (len(missing_fields) == 0)
        and (hist["ADVANCE_ZERO_ENUM_BOUND"] == 0)
    )
    assert passed, (
        f"Guardrail 6-bucket audit failed: total={total}, hist={hist}, bad={bad_buckets}, "
        f"dup={dup_ids}, missing={missing_fields}"
    )
    return {
        "passed": passed,
        "total_guardrails_audited": total,
        "per_worker_counts": per_worker_counts,
        "bad_bucket_count": len(bad_buckets),
        "duplicate_id_count": len(dup_ids),
        "missing_field_count": len(missing_fields),
        "advance_zero_enum_bound_count_is_zero": hist["ADVANCE_ZERO_ENUM_BOUND"] == 0,
        "bucket_histogram": hist,
    }


# =============================================================================
# 9. Canonical 5-Step W_SET Native-Layer Audit, Custody & Deterministic Main
# =============================================================================


def build_wset_native_layer_audit() -> Dict[str, Any]:
    return {
        "korial_vs_power_primorial_disambiguated": True,
        "all_omitted_layers_justified": True,
        "zero_unjustified_omissions": True,
        "unjustified_omissions": 0,
        "steps": {
            "1_absorb": {
                "description": (
                    "Absorb prime horizons, primorial/factorial scaling, and valuation locks via standalone "
                    "DynamicPrimeBankSet, consecutive rising-factorial K-orial K(a, L) (`korial_int`), and "
                    "head-only minimal anchor A*(N, B) (`_head_only_min_anchor_indep`), explicitly disambiguated "
                    "from power-primorials (P_n#)^k."
                ),
                "used_symbols": [
                    "DynamicPrimeBankSet",
                    "korial_int",
                    "factorial_int",
                    "_primorial_indep",
                    "_head_only_min_anchor_indep",
                ],
                "omitted_layers": [
                    {
                        "layer": "Direct Python imports from W1/W2/W3, Run46, or Historical replay labs",
                        "justification": (
                            "Strictly prohibited by zero-import Stage-2 auditor isolation contract; "
                            "all peer scripts are inspected read-only via AST and reconstructed from scratch."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "2_resolve": {
                "description": (
                    "Resolve exact coordinates, chiral signs, valuation splits, and species via #010/#013 "
                    "GridCoord/WaveShear (`grid_coord_wave_shear_indep`, `qr_mul_indep`, `qr_sub_borrow_indep`, "
                    "`target_reflection_grid_borrow_indep`), #026/#027 ExactSpecies14 (`classify_species_14_indep`), "
                    "`vp_indep`, `chi4_indep`, and exact Kronecker / reduced-form `h(-D)`."
                ),
                "used_symbols": [
                    "grid_coord_wave_shear_indep",
                    "qr_encode_indep",
                    "qr_decode_indep",
                    "qr_mul_indep",
                    "qr_sub_borrow_indep",
                    "target_reflection_grid_borrow_indep",
                    "classify_species_14_indep",
                    "vp_indep",
                    "chi4_indep",
                    "kronecker_neg_d_prime_indep",
                    "class_number_reduced_forms_indep",
                ],
                "omitted_layers": [
                    {
                        "layer": "Unmarked scalar Mane fixed-point carrier substitution for EFT prime carriers",
                        "justification": (
                            "Held at NARROW_G8_ONLY: Target G-1 (fLog inverse) is closed across all 6 anchors, "
                            "while Target G-2 remains open due to 175/245 chiral cancellation and A=24 M_1=1 pole."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "3_eliminate": {
                "description": (
                    "Eliminate composites and redundant phase checks via #016 `b_pulse_z`, #049 "
                    "`depth_pulse_indep`/`depth_band_indep`, #165 `proper_flicker_indep`, sparse W_A Hadamard "
                    "algebra (`poly_from_set_indep`, `hadamard_mul_indep`, `poly_diff_indep`), square-clipped "
                    "cofactor-horizon bitmasks (`_affine_bitmask_indep`, `_clip_bitmask_indep`), and marked-source "
                    "birth/mod-24 rail feasibility (`_marked_face_feasible_indep`)."
                ),
                "used_symbols": [
                    "b_pulse_z",
                    "depth_pulse_indep",
                    "depth_band_indep",
                    "proper_flicker_indep",
                    "poly_from_set_indep",
                    "hadamard_mul_indep",
                    "poly_diff_indep",
                    "poly_eval_1_1_indep",
                    "_affine_bitmask_indep",
                    "_clip_bitmask_indep",
                    "_marked_face_feasible_indep",
                ],
                "omitted_layers": [
                    {
                        "layer": "Legacy ES_Zeros / FiberSpace / FiveUP, flat lpf/spf tables, and runtime Euclidean gcd",
                        "justification": (
                            "Permanently quarantined and banned under LAW-4 and NFF-LAW-2c+; replaced by "
                            "exact #016/#049/#165 discrete flicker, pure-addition banks, and Fermat ipow_mod."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "4_transfer": {
                "description": (
                    "Transfer mirrored-Gram, weighted-Weil, and ERH Abel/IBP certificates via exact "
                    "fraction-free Bareiss (`bareiss_exact_rank_indep`, `bareiss_sym_psd_indep`), exact "
                    "FractionPair comparisons (`fp_eq`, `fp_le`, `fp_fmt`), and pure-integer fixed-point "
                    "`fx_exp_neg`/`fx_exp_pos`/`fx_erfc_taylor`."
                ),
                "used_symbols": [
                    "bareiss_exact_rank_indep",
                    "bareiss_sym_psd_indep",
                    "fp_eq",
                    "fp_le",
                    "fp_fmt",
                    "fx_exp_neg",
                    "fx_exp_pos",
                    "fx_sqrt",
                    "fx_erfc_taylor",
                ],
                "omitted_layers": [
                    {
                        "layer": "Floating-point math/mpmath/numpy/fractions libraries and wall-clock timers",
                        "justification": (
                            "Strictly forbidden by Run 47 NFF-LAW-2c+ pure-integer stdlib contract; "
                            "all transcendental checks use deterministic pure-integer fixed-point arithmetic."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "5_bound_residual": {
                "description": (
                    "Certify permanent ADV-R46-02 AST data-flow liveness, Conserved X-Axis Gate, 4/4 canonical "
                    "5-step native-layer omission gate, Full Skill G8 gate honesty (`NARROW_G8_ONLY`), exact "
                    "45-field `CROSSCHECK_R47_S32` schema lock, 0-discrepancy standalone reconstruction, cosmic "
                    "10^6..10^24 intensional lift, and 100% 6-bucket guardrail taxonomy."
                ),
                "used_symbols": [
                    "run_part_1_forensic_audit",
                    "run_part_2_liveness_xaxis_and_layer_gate",
                    "run_part_3_g8_gate_and_crosscheck_45_lock",
                    "run_part_4_standalone_reconstruction",
                    "run_part_5_cosmic_intensional_lift",
                    "audit_six_bucket_guardrails",
                ],
                "omitted_layers": [
                    {
                        "layer": "Unconditional uniform all-N / all-B / all-E / all-(-D) symbolic closures and Lean edits",
                        "justification": (
                            "Honest open mathematical boundaries preserved without overclaiming; Run 47 "
                            "performs 0 .lean edits and holds Skill G8 at NARROW_G8_ONLY pending Target G-2."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
        },
    }


def fingerprint_custody(worker_input_hashes: Dict[str, Any]) -> Dict[str, Any]:
    lean_map: Dict[str, Any] = {}
    for lbl, rel in sorted(LEAN_CUSTODY_FILES.items()):
        full = EFT_ROOT.joinpath(rel)
        assert full.is_file(), f"Missing Lean custody file: {full}"
        nb, dig = sha256_file(full)
        lean_map[lbl] = {"relative_path": rel, "bytes": nb, "sha256": dig}
    combined = {"lean_files": lean_map, "audited_w1_w3_inputs": worker_input_hashes}
    return {
        "lean_files": lean_map,
        "audited_w1_w3_inputs": worker_input_hashes,
        "bundle_sha256": sha256_bytes(canonical_json_bytes(combined)),
    }


def main() -> int:
    # 1. Seal PROSPECTIVE_FORECAST BEFORE auditing external files
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R47-WSET] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Strict NFF-LAW-2c+ AST self-audit (0 dead top-level fns, 0 non-ASCII, pulse_016 strictly in b_pulse_z)
    self_audit = self_audit_nff_law_2c_plus(SCRIPT_PATH)
    wset_tree = ast.parse(SCRIPT_PATH.read_text(encoding="utf-8"), filename=str(SCRIPT_PATH))
    print("[R47-WSET] Self-audit NFF-LAW-2c+ (0 dead fns, 0 non-ASCII, pulse_016 scoped): PASS", flush=True)

    # 3. Standalone DynamicPrimeBankSet sized from isqrt_int(max_addr) (max_n = 1,000,000)
    max_n = 1000000
    max_addr = (max_n + 1) * (max_n + 1) - 1
    bank = DynamicPrimeBankSet()
    dyn_h = bank.ensure_for_max_address(max_addr)
    assert dyn_h == max_n and len(bank.primes) == 78498
    print(
        f"[R47-WSET] Standalone DynamicPrimeBankSet ready: {len(bank.primes)} primes <= {bank.covered}",
        flush=True,
    )

    # 4. Part 1 -- Forensic AST + Receipt Scan (W1, W2, W3)
    part1, trees, receipts, worker_input_hashes = run_part_1_forensic_audit(bank)
    print(
        f"[R47-WSET] Part 1 Forensic Audit: coding_artifacts_remaining={part1['coding_artifacts_remaining']}, "
        f"singleton_strip_disguise_count={part1['singleton_strip_disguise_count']}",
        flush=True,
    )

    # 5. Part 2 -- ADV-R46-02 AST Data-Flow Liveness, Conserved X-Axis, & 4/4 Native-Layer Gate
    wset_nla = build_wset_native_layer_audit()
    part2_summary, callgraph_matrix = run_part_2_liveness_xaxis_and_layer_gate(
        trees, receipts, wset_nla, wset_tree
    )
    print(
        f"[R47-WSET] Part 2 Liveness/X-Axis/Layer Gate: "
        f"producers={part2_summary['total_producers_passed']}/{part2_summary['total_producers_audited']}, "
        f"selftest_6_of_6={part2_summary['synthetic_anti_theater_selftest']['negative_selftests_passed_6_of_6']}, "
        f"xaxis={part2_summary['conserved_xaxis_invariant_gate']['conserved_xaxis_gate_passed']}, "
        f"layer_4_of_4={part2_summary['native_layer_omission_gate_passed']}",
        flush=True,
    )

    # 6. Part 4 -- Standalone Zero-Import Dynamic Pure-set & Hadamard Reconstruction
    part4 = run_part_4_standalone_reconstruction(bank, receipts)
    recon_zero_disc = bool(part4["independent_dynamic_reconstruction_0_discrepancies"])
    print(
        f"[R47-WSET] Part 4 Standalone Reconstruction: total_discrepancies={part4['total_discrepancies']}",
        flush=True,
    )

    # 7. Part 5 -- Cosmic Pure-Integer Intensional Lift (10^6..10^24)
    part5_lift = run_part_5_cosmic_intensional_lift(bank)
    lift_zero_viol = bool(part5_lift["cosmic_intensional_lift_1e6_to_1e24_0_viol"])
    print(
        f"[R47-WSET] Part 5 Cosmic Lift (10^6..10^24): violations={part5_lift['total_lift_violations']}",
        flush=True,
    )

    # 8. Part 3 -- Full Skill G8 Gate & Exact 45-Field CROSSCHECK_R47_S32 Schema Lock
    part3, consolidated_cc = run_part_3_g8_gate_and_crosscheck_45_lock(
        receipts, part1, part2_summary, recon_zero_disc, lift_zero_viol
    )
    print(
        f"[R47-WSET] Part 3 Full G8 Gate & 45-Field Lock: "
        f"g8_full_ready={consolidated_cc['w_set_audit_and_full_g8_gate']['skill_g8_full_promotion_ready']}, "
        f"45field_lock={part3['crosscheck_45_field_schema_lock']['exact_45_field_schema_lock']}",
        flush=True,
    )

    # 9. Custody Fingerprinting
    custody_rec = fingerprint_custody(worker_input_hashes)

    # 10. Blocking Defects, Guardrails (R47-GUARD-WSET-01..04) & 6-Bucket Audit across ALL 4 workers
    art_cnt = int(part1["coding_artifacts_remaining"])
    sing_cnt = int(part1["singleton_strip_disguise_count"])
    layer_gate_passed = bool(part2_summary["native_layer_omission_gate_passed"])
    liveness_gate_passed = bool(part2_summary["active_carrier_liveness_xaxis_and_layer_gate_passed"])
    g8_full_ready = bool(consolidated_cc["w_set_audit_and_full_g8_gate"]["skill_g8_full_promotion_ready"])

    blocking_defects: List[Dict[str, Any]] = []
    for art in part1["detected_coding_artifacts"]:
        blocking_defects.append({"category": "PART1_CODING_ARTIFACT", **art})
    for w_id in ("W1", "W2", "W3"):
        for prod_qn, prow in callgraph_matrix[w_id]["producers"].items():
            if not prow["passed"]:
                blocking_defects.append(
                    {
                        "category": "PART2_LIVENESS_BLOCKER",
                        "id": f"R47-{w_id}-LIVENESS-BLOCKER",
                        "worker": w_id,
                        "script": WORKER_FILES[w_id][0],
                        "producer": prod_qn,
                        "lineno": prow["lineno"],
                        "live_pillars_transitive": prow["live_pillars_transitive"],
                        "missing_live_pillars": prow["missing_live_pillars"],
                        "bare_expr_discard_hits": prow["bare_expr_discard_hits"],
                        "assert_only_or_dead_hits": prow["assert_only_or_dead_hits"],
                        "unread_augassign_hits": prow["unread_augassign_hits"],
                        "return_only_sidecar_hits": prow["return_only_sidecar_hits"],
                        "return_dict_inline_carrier_hits": prow["return_dict_inline_carrier_hits"],
                        "direct_factorize_exact_hits": prow["direct_factorize_exact_hits"],
                    }
                )
        if not part2_summary["native_layer_omission_gate_by_worker"][w_id]["passed"]:
            blocking_defects.append(
                {
                    "category": "PART2_NATIVE_LAYER_OMISSION",
                    "worker": w_id,
                    "detail": part2_summary["native_layer_omission_gate_by_worker"][w_id],
                }
            )

    wset_guardrails: List[Dict[str, str]] = [
        {
            "id": "R47-GUARD-WSET-01",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "status": "CLEARED_0_ARTIFACTS" if (art_cnt == 0 and sing_cnt == 0) else "ACTION_REQUIRED",
            "title": "Part 1 Forensic AST + Receipt Scan: 0 Coding Artifacts, 0 5-Pattern Euclidean Loops, 0 Singleton/1->2 Disguises",
            "detail": (
                f"Programmatic AST + receipt audit across W1, W2, W3 yields coding_artifacts_remaining={art_cnt} "
                f"and singleton_strip_disguise_count={sing_cnt}: 0 floats, 0 `/`, 0 `**`/pow, 0 runtime gcd/lcm/"
                "5-pattern Euclidean while (incl. augassign-mod-swap and presaved-temp-alias), 0 stepped slices, "
                "0 non-ASCII, 0 banned/cross/Saito/Historical imports, 0 timing/ISO keys, 0 dead top-level functions, "
                "pulse_016 strictly scoped to b_pulse_z, 0 hardcoded prime banks >= 10 (W2 hardcoded_prime_limit_used=false), "
                "W1 live singleton_cells_counted increment + 0 1->2 artificial n_st widening + strict_mur_widened_1to2_cells==0 "
                "(1230715 internal ops, widened diagnostic quarantined with used_in_strict_nonsingleton_cap=false), "
                "W2/W3 fixed_1e8_tolerances_used == 0, W3 0 unweighted 1/(p+1) or advance bitmap peeking, "
                "and 3/3 SHA-256 + all_checks_ok verified."
            ),
        },
        {
            "id": "R47-GUARD-WSET-02",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "status": (
                f"VERIFIED_{part2_summary['total_producers_passed']}_OF_{part2_summary['total_producers_audited']}_PRODUCERS"
                if (liveness_gate_passed and layer_gate_passed)
                else "REMEDIATION_REQUIRED"
            ),
            "title": (
                f"Part 2 ADV-R46-02 AST Liveness ({part2_summary['total_producers_passed']}/"
                f"{part2_summary['total_producers_audited']} Producers), 6/6+5/5+3/3 Self-Tests, X-Axis & 4/4 Native-Layer Gate"
            ),
            "detail": (
                f"6/6 negative + 1 positive synthetic anti-theater self-tests (incl. unread AugAssign, "
                f"return-dict sidecar, inline return-dict carrier), 5/5 negative + 1 positive Euclidean-while "
                f"detector self-tests (tuple_swap, temp_var, reverse_order_tmp, augassign_mod_swap, presaved_temp_alias), "
                f"3/3 negative + 1 positive BLK-R47-01 dead-zero/1->2-widening anti-disguise self-tests, "
                f"Conserved X-Axis Gate (mod-25 Z=10, 175/245, p|bc, n=63 d=8, 11 vs 41 mod 30, 4*W_N sharpness, "
                f"A*(4,4)=72 nmid 24, 120+1=121, S10 det=-35, LS-G16 det=-1, #168 x=35, E=4,194,306 split), "
                f"and canonical 5-step AST-backed native_layer_audit passed across 4/4 workers. "
                f"Key-sensitive transitive AST Data-Flow Liveness: "
                f"W1={callgraph_matrix['W1']['producers_passed']}/{callgraph_matrix['W1']['producer_count']}, "
                f"W2={callgraph_matrix['W2']['producers_passed']}/{callgraph_matrix['W2']['producer_count']}, "
                f"W3={callgraph_matrix['W3']['producers_passed']}/{callgraph_matrix['W3']['producer_count']}."
            ),
        },
        {
            "id": "R47-GUARD-WSET-03",
            "epistemic_bucket": "RELAXATION_LIMITATION",
            "status": "NARROW_G8_ONLY_G1_CLOSED_G2_OPEN",
            "title": "Part 3 Full Skill G8 Gate Held at NARROW_G8_ONLY (G-1 Closed, G-2 Open) & Exact 45-Field CROSSCHECK_R47_S32 Lock",
            "detail": (
                f"Target G-1 (fLog inverse) is CLOSED across all 6/6 anchors incl. A=24 to <= 10^-18 beating "
                f"hoisted-r 16-term/adaptive atanh bisection and Newton ops (504 vs 39125/10389/606). Target G-2 remains "
                f"honestly OPEN (g8_47_live_carrier_fixed_point_law_found=false, 175/245 & A=24 M_1=1 controls "
                f"preserved, 0 .lean edits), holding skill_g8_full_promotion_ready={str(g8_full_ready).lower()} "
                "(NARROW_G8_ONLY). Consolidated CROSSCHECK_R47_S32 locked with literal 45-field key parity (0 extra, 0 missing)."
            ),
        },
        {
            "id": "R47-GUARD-WSET-04",
            "epistemic_bucket": "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND",
            "status": "VERIFIED_0_DISC_0_VIOL" if (recon_zero_disc and lift_zero_viol) else "ACTION_REQUIRED",
            "title": "Parts 4 & 5 Zero-Import Reconstruction (0 Discrepancies), Cosmic 10^6..10^24 Lift (0 Viol) & 6-Bucket Audit",
            "detail": (
                "Fresh standalone DynamicPrimeBankSet (78,498 primes <= 1,000,000, 0 imports from W1-W3/Run46/Historical) "
                "achieved 0 discrepancies across W1 (Cayley-Lambert, mod-25, val-split, 175/245, p|bc, 11vs41, n=63 d=8, "
                "4*W_N, A*(4,4)=72, K_W/K_A, P_{n+1} clock, 31 vs 121, fLog A=24 <= 1e-18 & hoisted-r ops 504 vs "
                "39125/10389/606, Zone-3 +126, N=104300, N=1M strict non-singleton MUR 1230715 ops), "
                "W2 (#169 O(D) vs O(D^2) matvec + LS-G16, CS L_eff 41/49, 2x2 W(1)=-3/2, all-k k=2..5 Mobius), and "
                "W3 (E=10B +469/+474, wider E=1B +907/+1098, #168 x=35, G[H_x] E=1B +59/64 & +210 edges, marked faces "
                "alt-sum 64, E=4,194,306 25640->3406 & +67/+49, ERH D=3,016,843 & D=3,247,003 + O_D=1*sq P_D / IBP). "
                "Cosmic lift verified 0 violations across 10^6..10^24 and 24/24 guardrails show ADVANCE_ZERO_ENUM_BOUND=0 "
                "while uniform all-scale/all-B/all-D bounds remain open."
            ),
        },
    ]

    six_bucket_audit = audit_six_bucket_guardrails(receipts, wset_guardrails)

    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    checks: Dict[str, bool] = {
        "self_audit_nff_law_2c_plus_passed": bool(self_audit["audit_passed"]),
        "prospective_forecast_unmodified": forecast_unmodified,
        "standalone_dynamic_prime_bank_ready": (bank.covered == max_n) and (len(bank.primes) == 78498),
        "pulse_016_and_raster_steps_strictly_positive": (
            OP_RECEIPTS["pulse_016_evaluations"] > 0 and OP_RECEIPTS["raster_pure_addition_steps"] > 0
        ),
        "part_1_zero_coding_artifacts_and_zero_singleton_disguises": (art_cnt == 0 and sing_cnt == 0),
        "part_2_synthetic_6_of_6_plus_positive_and_euc_selftest_passed": bool(
            part2_summary["synthetic_anti_theater_selftest"]["selftest_all_passed"]
        ),
        "part_2_euclidean_while_5_of_5_selftest_passed": bool(
            part2_summary["synthetic_anti_theater_selftest"]["euclidean_while_5_of_5_selftest_passed"]
        ),
        "part_2_blk_r47_01_nonsingleton_anti_disguise_selftest_passed": bool(
            part2_summary["synthetic_anti_theater_selftest"]["nonsingleton_anti_disguise_selftest_passed"]
        ),
        "part_2_conserved_xaxis_gate_passed": bool(
            part2_summary["conserved_xaxis_invariant_gate"]["conserved_xaxis_gate_passed"]
        ),
        "part_2_canonical_5step_native_layer_audit_4_of_4_passed": layer_gate_passed,
        "part_3_skill_g8_gate_honest_narrow_only": (g8_full_ready is False),
        "part_3_exact_45_field_crosscheck_r47_s32_lock": bool(
            part3["crosscheck_45_field_schema_lock"]["exact_45_field_schema_lock"]
        ),
        "part_4_independent_dynamic_reconstruction_0_discrepancies": recon_zero_disc,
        "part_5_cosmic_intensional_lift_1e6_to_1e24_0_viol": lift_zero_viol,
        "part_5_all_guardrails_in_canonical_6_buckets_0_dups": bool(six_bucket_audit["passed"]),
        "part_5_zero_advance_zero_enum_bound_across_24_guardrails": (
            int(six_bucket_audit["bucket_histogram"]["ADVANCE_ZERO_ENUM_BOUND"]) == 0
            and int(six_bucket_audit["total_guardrails_audited"]) == 24
        ),
    }
    all_checks_ok = all(bool(v) for v in checks.values())
    assert all_checks_ok, f"W_SET check failure: {[k for k, v in checks.items() if not v]}"

    all_gates_pass = (
        art_cnt == 0
        and sing_cnt == 0
        and liveness_gate_passed
        and layer_gate_passed
        and recon_zero_disc
        and lift_zero_viol
        and (g8_full_ready is False)
        and bool(part3["crosscheck_45_field_schema_lock"]["exact_45_field_schema_lock"])
        and bool(six_bucket_audit["passed"])
        and len(blocking_defects) == 0
    )
    overall_gate_verdict = "PASS" if all_gates_pass else "FAIL_REMEDIATION_REQUIRED"

    draft_notes: List[str] = [
        (
            f"Run 47 Stage 3 hardened forensic & liveness verdict: {overall_gate_verdict} with "
            f"{part2_summary['total_producers_passed']}/{part2_summary['total_producers_audited']} producers "
            f"(W1={callgraph_matrix['W1']['producers_passed']}/{callgraph_matrix['W1']['producer_count']}, "
            f"W2={callgraph_matrix['W2']['producers_passed']}/{callgraph_matrix['W2']['producer_count']}, "
            f"W3={callgraph_matrix['W3']['producers_passed']}/{callgraph_matrix['W3']['producer_count']}) "
            f"passing ADV-R46-02 key-sensitive transitive 4-pillar AST data-flow liveness, BLK-R47-01 live "
            f"singleton/zero-1->2-widening AST gate, ADV-R47-03 5/5 Euclidean-while detector, and "
            f"coding_artifacts_remaining={art_cnt}."
        ),
        (
            "Skill G8 gate split confirmed independently: Target G-1 (1-step Quartic Geode fLog inverse chart "
            "with c_1 = 1/(1-s^2) guard) is CLOSED across all 6/6 anchors incl. A=24 to <= 10^-18 beating "
            "hoisted-r atanh bisection & Newton ops (504 vs 39125/10389/606), while Target G-2 remains honestly "
            "OPEN (no non-circular physical prime-carrier fixed-point law, 175/245 & A=24 M_1=1 controls intact, "
            "0 .lean edits), keeping skill_g8_full_promotion_ready=false (NARROW_G8_ONLY)."
        ),
        (
            "Exact 45-field CROSSCHECK_R47_S32 locked with literal root + 4-section key parity (2 + 16 + 8 + 14 + 5 = 45, "
            "strip47_N1M_total_internal_ops=1230715), 0 discrepancies across standalone zero-import DynamicPrimeBankSet "
            "reconstruction of W1/W2/W3, 0 violations across cosmic 10^6..10^24 pure-integer intensional lift, and "
            "24/24 guardrails in canonical 6 epistemic buckets with ADVANCE_ZERO_ENUM_BOUND=0 and 0 duplicates."
        ),
    ]

    results: Dict[str, Any] = {
        "standalone_prime_bank_summary": {
            "max_address": max_addr,
            "covered_horizon": bank.covered,
            "prime_count": len(bank.primes),
        },
        "part_1_forensic_coding_artifact_audit": part1,
        "part_2_liveness_xaxis_and_layer_gate": part2_summary,
        "active_carrier_callgraph_matrix": callgraph_matrix,
        "blocking_defects_for_remediation": blocking_defects,
        "part_3_g8_gate_and_crosscheck_45_lock": part3,
        "part_4_standalone_dynamic_reconstruction": part4,
        "part_5_cosmic_intensional_lift": part5_lift,
        "part_5_epistemic_6_bucket_audit": six_bucket_audit,
        "checks": checks,
    }
    results_sha = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "schema_id": SCHEMA_ID,
        "probe_id": PROBE_ID,
        "all_checks_ok": all_checks_ok,
        "overall_gate_verdict": overall_gate_verdict,
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "results": results,
        "results_sha256": results_sha,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "native_layer_audit": wset_nla,
        "lean_custody_sha256": custody_rec,
        "guardrails": wset_guardrails,
        "draft_notes": draft_notes,
        "self_audit_nff_law_2c_plus": self_audit,
        "CROSSCHECK_R47_S32": consolidated_cc,
    }

    json_float_cnt = count_json_floats_recursive(receipt)
    timing_hits = find_timing_artifacts_in_json(receipt)
    assert json_float_cnt == 0, f"Found {json_float_cnt} JSON floats!"
    assert len(timing_hits) == 0, f"Found timing artifacts in JSON: {timing_hits}"

    json_text = json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    non_ascii_cnt = sum(1 for ch in json_text if ord(ch) >= 128)
    assert non_ascii_cnt == 0, f"Found {non_ascii_cnt} non-ASCII chars in receipt!"
    RECEIPT_PATH.write_text(json_text, encoding="ascii")

    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R47-WSET] Verdict: {overall_gate_verdict}", flush=True)
    print(f"[R47-WSET] CROSSCHECK_R47_S32: {json.dumps(consolidated_cc, sort_keys=True)}", flush=True)
    print(
        f"[R47-WSET] Checks: {len(checks)}/{len(checks)} OK | JSON floats: {json_float_cnt} | "
        f"Timing hits: {len(timing_hits)} | pulse_016: {OP_RECEIPTS['pulse_016_evaluations']} | "
        f"raster_steps: {OP_RECEIPTS['raster_pure_addition_steps']}",
        flush=True,
    )
    print(f"[R47-WSET] Receipt: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R47-WSET] Canonical results_sha256: {results_sha}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
