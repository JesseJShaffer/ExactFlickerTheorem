#!/usr/bin/env python3
"""
Emit all three GRH21-B Lean 4.36 Row-0 Degrees d = 9, 10, 11, 12 (and bundled 1 <= d <= 12)
Jensen Hyperbolicity theorems:
  1. XiRow0Deg9To12JensenTheorem.lean     (Riemann xi(s): 4 windows x N=850, B=1.36, h=0.0002)
  2. Chi4Row0Deg9To12JensenTheorem.lean   (Dirichlet L(s, chi_{-4}): 1 window N=2100, B=2.10, h=0.0005)
  3. Chi12Row0Deg9To12JensenTheorem.lean  (Dirichlet L(s, chi_{+12}): 2 windows x N=900, B=2.70, h=0.00075)

Bit-exact mirror of FixedPoint36SimpsonEngine, XiP36WindowNodeAndM4Engine, XiP36BandCertEngine,
Chi4P36NodeAndM4Engine, Chi4P36BandCertEngine, Chi12P36WindowNodeAndM4Engine,
Chi12P36BandCertEngine, and HigherDegJensenHyperbolicityBridge!
"""
import math
import os
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
sys.path.insert(0, SCRIPT_DIR)

from probe_grh12_p36_cert import (
    P36, PI_LO36, PI_HI36, PI4_LO36, ceil_div, lo_mul36, hi_mul36,
    lo_sq36, hi_sq36, hi_pow36, exp_pos36_small, exp_pos36_any, exp_neg36_bracket,
)
from probe_grh12_tangent_p36 import chi4_m4_hi36, chi4_err_simp_hi36
from emit_chi4_prefix_bands import build_simpson_tree, collect_leaves, build_tree_term
from emit_grh12_xi_deg4to8_cert import xi_m4_hi36_py
from emit_grh15_xi_prefix_bands import xi_band_packed36_win
from emit_grh12_chi4_deg4to8_cert import chi4_band_packed36_py
from emit_grh16_chi12_prefix_bands import (
    PI12_LO36, chi12_band_packed36_win, chi12_scaled_m4_check_and_hi36,
    chi12_err_simp_hi36, chi12_err_left_hi36, chi12_err_right_hi36,
    format_nat_list, format_pair_list,
)
from emit_grh17a_chi12_row0_deg4_to_8 import check_jensen_sign_alt36


def xi_err_right_hi36_py(k, bN, cNum, cDen, xBLoN, e45BHiN, eNegxBHiN):
    rateLoN = 2 * xBLoN - ((9 * P36) // 2 + ceil_div(2 * k * P36 * P36, bN))
    assert rateLoN > 0, f"xi rateLoN <= 0 at k={k}"
    bcPow = hi_pow36(8, ceil_div(cDen * bN, cNum), 2 * k)
    num = 125 * hi_mul36(hi_mul36(bcPow, e45BHiN), eNegxBHiN)
    return ceil_div(num * P36, rateLoN)


def build_xi_deg9_to_12():
    print("\n=== [1/3] Computing P36 Row-0 k=0..12 for Riemann xi(s) (4 windows x N=850, B=1.36) ===")
    m = 13
    n_win = 4
    N_win = 850
    N_tot = n_win * N_win  # 3400
    bCent = 136
    bN = bCent * (P36 // 100)
    wCent = 34
    hN = 20 * (P36 // 100000)      # 0.0002 * P36
    half_hN = 10 * (P36 // 100000) # 0.0001 * P36
    assert bN == 2 * N_tot * hN and 2 * half_hN == hN and 8 * N_win < (1 << 13)
    fuel = 11       # 2^11 = 2048 >= 1701 = 2*850 + 1
    leaf_fuel = 6   # 32 leaves/win of <= 54? Wait: 1701/32 ~ 53 nodes/leaf; let's use leaf_fuel=5 -> 64 leaves of <= 27 nodes!
    leaf_fuel = 5
    eL, eH = exp_pos36_small(half_hN, half_hN)
    e2tLo, e2tHi = exp_pos36_any(P36, P36)

    wins = []
    for w in range(n_win):
        aC = w * wCent
        bC = (w + 1) * wCent
        aN = aC * (P36 // 100)
        eA12L, eA12H = exp_pos36_any(aN // 2, (aN + 1) // 2)
        eA2L, eA2H = exp_pos36_any(2 * aN, 2 * aN)
        g_vals = [
            xi_band_packed36_win(0, m, aN, hN, 1, 1, eA12L, eA12H, eA2L, eA2H, eL, eH, i)
            for i in range(2 * N_win + 1)
        ]
        tree = build_simpson_tree(N_win, g_vals, fuel, 0, 2 * N_win + 1, leaf_fuel)
        leaves = []
        collect_leaves(tree, leaves)
        wins.append({
            "w": w, "aC": aC, "bC": bC, "aN": aN,
            "eA12": (eA12L, eA12H), "eA2": (eA2L, eA2H),
            "tree": tree, "leaves": leaves, "sumVec": tree["val"],
        })
        print(f"  xi win {w} [{aC/100:.2f}, {bC/100:.2f}]: {len(leaves)} leaves")

    xBLoN = lo_mul36(PI_LO36, exp_pos36_any(2 * bN, 2 * bN)[0])
    e45BHiN = exp_pos36_any((9 * bN) // 2, (9 * bN + 1) // 2)[1]
    eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]

    u0s, e2s, moms = [], [], []
    e2_cache = {u0: exp_pos36_any(2 * (u0 * (P36 // 100)), 2 * (u0 * (P36 // 100))) for u0 in range(50, 125, 5)}
    for k in range(m):
        best_err = best_u0 = best_e2 = None
        for u0 in range(50, 125, 5):
            u0N = u0 * (P36 // 100)
            e2 = e2_cache[u0]
            twoA = 2 * lo_mul36(PI_LO36, e2[0])
            expoHi = hi_mul36(PI_HI36, hi_mul36(2 * u0N - P36, e2[1]))
            if twoA <= (25 * P36) // 2 or expoHi > 128 * P36:
                continue
            m4 = xi_m4_hi36_py(k, u0N, e2[0], e2[1], e2tLo)
            err = ceil_div(hi_mul36(hi_mul36(m4, bN), hi_sq36(hi_sq36(hN))), 180)
            if best_err is None or err < best_err:
                best_err, best_u0, best_e2 = err, u0, e2
        errR = xi_err_right_hi36_py(k, bN, 1, 1, xBLoN, e45BHiN, eNegxBHiN)
        # Sum the 4 window sLo / sHi directly!
        sLo = sum((wn["sumVec"][k] * hN) // (3 * P36) for wn in wins)
        sHi = sum((wn["sumVec"][m + k] * hN + (3 * P36 - 1)) // (3 * P36) for wn in wins)
        assert best_err < sLo, f"xi k={k}: best_err >= sLo"
        mL, mH = sLo - best_err, sHi + best_err + errR
        print(f"  xi k={k:2d}: u0={best_u0:3d} rel={(mH-mL)/mL:.2e} (errS={best_err/P36:.2e}, errR={errR/P36:.2e})")
        u0s.append(best_u0)
        e2s.append(best_e2)
        moms.append((mL, mH))

    nodes_map = {
        9:  [(122, 1), (109, 1), (93, 1), (80, 1), (67, 1), (56, 1), (44, 1), (33, 1), (21, 1), (0, 1)],
        10: [(128, 1), (116, 1), (100, 1), (87, 1), (74, 1), (63, 1), (52, 1), (42, 1), (31, 1), (20, 1), (0, 1)],
        11: [(134, 1), (122, 1), (106, 1), (93, 1), (81, 1), (70, 1), (59, 1), (49, 1), (39, 1), (29, 1), (19, 1), (0, 1)],
        12: [(140, 1), (128, 1), (113, 1), (99, 1), (88, 1), (77, 1), (66, 1), (56, 1), (47, 1), (37, 1), (28, 1), (18, 1), (0, 1)],
    }
    for d, rns in nodes_map.items():
        mr = check_jensen_sign_alt36(d, moms[: d + 1], rns)
        print(f"  VERIFIED xi Row-0 d={d:2d} PASS! min_margin={mr:.3e}")

    out_path = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research", "XiRow0Deg9To12JensenTheorem.lean")
    lines = [
        "module",
        "",
        "public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge",
        "public import RiemannHypothesis.Research.XiP36BandCertEngine",
        "public import RiemannHypothesis.Research.XiRow0Deg4To8JensenTheorem",
        "",
        "set_option autoImplicit false",
        "",
        "namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiRow0Deg9To12JensenTheorem",
        "",
        "open MeasureTheory Filter Set Topology",
        "open scoped Classical BigOperators",
        "open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36NodeAndM4Engine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36BandCertEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.XiRow0Deg4To8JensenTheorem",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge",
        "",
        "@[expose] public section",
        "",
        "-- ============================================================================",
        "-- SECTION 1: 4-WINDOW `P36` SIMPSON LEAVES FOR `ξ(s)` (`k = 0..12, B = 1.36, 4×850`)",
        "-- ============================================================================",
        "",
        "private theorem simpRangeVecSum_pair {N fuel start len : ℕ} {g : ℕ → List ℕ} {vl vr : List ℕ}",
        "    (h0 : (len == 0) = false) (h1 : (len == 1) = false)",
        "    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)",
        "    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :",
        "    simpRangeVecSum N g (fuel + 1) start len = vecAdd vl vr := by",
        "  unfold simpRangeVecSum",
        "  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]",
        "  rw [hl, hr]",
        "",
        "private theorem compositeSimpsonAB_add_adjacent (f : ℝ → ℝ) (A M B : ℝ) (N1 N2 : ℕ)",
        "    (hN1 : 0 < N1) (_hN2 : 0 < N2)",
        "    (hh1 : (M - A) / (2 * (N1 : ℝ)) = (B - A) / (2 * ((N1 + N2 : ℕ) : ℝ)))",
        "    (hh2 : (B - M) / (2 * (N2 : ℝ)) = (B - A) / (2 * ((N1 + N2 : ℕ) : ℝ))) :",
        "    compositeSimpsonAB f A M N1 + compositeSimpsonAB f M B N2 = compositeSimpsonAB f A B (N1 + N2) := by",
        "  unfold compositeSimpsonAB CubicTuranBrascampLiebEngine.compositeSimpson",
        "  dsimp only",
        "  set h := (B - A) / (2 * ((N1 + N2 : ℕ) : ℝ))",
        "  have hM : M = A + 2 * (N1 : ℝ) * h := by",
        "    have hN1R : (0 : ℝ) < (N1 : ℝ) := Nat.cast_pos.mpr hN1",
        "    have h1 : M - A = h * (2 * (N1 : ℝ)) := (div_eq_iff (by positivity)).mp hh1",
        "    linarith",
        "  rw [hh1, hh2, Finset.sum_range_add]",
        "  congr 1",
        "  refine Finset.sum_congr rfl fun j _ => ?_",
        "  have hpt : ∀ c : ℝ, M + (2 * (j : ℝ) + c) * h = A + (2 * ((N1 + j : ℕ) : ℝ) + c) * h := fun c => by",
        "    rw [hM]; push_cast; ring",
        "  have hpt0 : M + 2 * (j : ℝ) * h = A + 2 * ((N1 + j : ℕ) : ℝ) * h := by rw [hM]; push_cast; ring",
        "  rw [hpt0, hpt 1, hpt 2]",
        "",
        f"private def xi12_bN : ℕ := {bN}",
        f"private def xi12_halfHN : ℕ := {half_hN}",
        f"private def xi12_hN : ℕ := {hN}",
        f"private def xi12_eL : ℕ := {eL}",
        f"private def xi12_eH : ℕ := {eH}",
        "private theorem xi12_eHalf_eq : expPos36_small xi12_halfHN xi12_halfHN = (xi12_eL, xi12_eH) := rfl",
        "",
    ]

    for wn in wins:
        w = wn["w"]
        eA12L, eA12H = wn["eA12"]
        eA2L, eA2H = wn["eA2"]
        lines.extend([
            f"private def xi12_aN{w} : ℕ := {wn['aN']}",
            f"private def xi12_eA12L{w} : ℕ := {eA12L}",
            f"private def xi12_eA12H{w} : ℕ := {eA12H}",
            f"private def xi12_eA2L{w} : ℕ := {eA2L}",
            f"private def xi12_eA2H{w} : ℕ := {eA2H}",
            f"private theorem xi12_eA12_eq{w} : expPos36_any (xi12_aN{w} / 2) ((xi12_aN{w} + 1) / 2) = (xi12_eA12L{w}, xi12_eA12H{w}) := rfl",
            f"private theorem xi12_eA2_eq{w} : expPos36_any (2 * xi12_aN{w}) (2 * xi12_aN{w}) = (xi12_eA2L{w}, xi12_eA2H{w}) := rfl",
            f"private abbrev xi12_g{w} : ℕ → List ℕ :=",
            f"  xiBandPacked36Win 0 13 xi12_aN{w} xi12_hN 1 1 xi12_eA12L{w} xi12_eA12H{w} xi12_eA2L{w} xi12_eA2H{w} xi12_eL xi12_eH",
        ])
        for lf in wn["leaves"]:
            idx = lf["leaf_idx"]
            lines.append(
                f"private theorem xi12_w{w}_L{idx:02d} : simpRangeVecSum {N_win} xi12_g{w} {lf['fuel']} {lf['start']} {lf['len']} = {format_nat_list(lf['val'])} := rfl"
            )
        lines.extend([
            f"private def xi12_sv{w} : List ℕ := {format_nat_list(wn['sumVec'])}",
            f"private theorem xi12_sum_eq{w} : simpRangeVecSum {N_win} xi12_g{w} {fuel} 0 {2 * N_win + 1} = xi12_sv{w} :=",
            f"  ({build_tree_term(f'xi12_w{w}', wn['tree'])}).trans rfl",
            "",
        ])

    lines.extend([
        f"private def xi12_e2tLo : ℕ := {e2tLo}",
        f"private def xi12_e2tHi : ℕ := {e2tHi}",
        "private theorem xi12_e2t_eq : expPos36_any P36 P36 = (xi12_e2tLo, xi12_e2tHi) := rfl",
        f"private def xi12_xBLoN : ℕ := {xBLoN}",
        f"private def xi12_e45BHiN : ℕ := {e45BHiN}",
        f"private def xi12_eNegxBHiN : ℕ := {eNegxBHiN}",
        "private theorem xi12_bVals_eq : (loMul36 PI_LO36 (expPos36_any (2 * xi12_bN) (2 * xi12_bN)).1,",
        "    (expPos36_any ((9 * xi12_bN) / 2) ((9 * xi12_bN + 1) / 2)).2) = (xi12_xBLoN, xi12_e45BHiN) := rfl",
        "private theorem xi12_eNeg_eq : (expNeg36_bracket xi12_xBLoN (xi12_xBLoN + 1)).2 = xi12_eNegxBHiN := rfl",
        f"private def xi12_u0s : List ℕ := {format_nat_list(u0s)}",
        f"private def xi12_e2s : List (ℕ × ℕ) := {format_pair_list(e2s)}",
        "private theorem xi12_e2s_eq : expPosList36 xi12_u0s = xi12_e2s := rfl",
        f"private def xi12_moms13 : List (ℕ × ℕ) := {format_pair_list(moms)}",
        "",
        "private def xi12_sLoK (k : ℕ) : ℕ :=",
        "  (xi12_sv0.getD k 0 * xi12_hN) / (3 * P36) + (xi12_sv1.getD k 0 * xi12_hN) / (3 * P36) +",
        "  (xi12_sv2.getD k 0 * xi12_hN) / (3 * P36) + (xi12_sv3.getD k 0 * xi12_hN) / (3 * P36)",
        "private def xi12_sHiK (k : ℕ) : ℕ :=",
        "  (xi12_sv0.getD (13 + k) 0 * xi12_hN + (3 * P36 - 1)) / (3 * P36) +",
        "  (xi12_sv1.getD (13 + k) 0 * xi12_hN + (3 * P36 - 1)) / (3 * P36) +",
        "  (xi12_sv2.getD (13 + k) 0 * xi12_hN + (3 * P36 - 1)) / (3 * P36) +",
        "  (xi12_sv3.getD (13 + k) 0 * xi12_hN + (3 * P36 - 1)) / (3 * P36)",
        "",
        "private def xi12_checkK (k : ℕ) : Bool :=",
        "  let u0N := xi12_u0s.getD k 0 * (P36 / 100)",
        "  let e2 := xi12_e2s.getD k (0, 0)",
        "  let errS := chi4ErrSimpHi36 (xiM4Hi36 k u0N e2.1 e2.2 xi12_e2tLo) xi12_bN xi12_hN",
        "  let errR := xiErrRightHi36 k xi12_bN 1 1 xi12_xBLoN xi12_e45BHiN xi12_eNegxBHiN",
        "  let sLo := xi12_sLoK k",
        "  let sHi := xi12_sHiK k",
        "  let m4Ok := xiM4Check36 k u0N e2.1 e2.2 xi12_e2tLo",
        "  let rateOk := Nat.blt ((9 * P36) / 2 + ceilDiv (2 * k * P36 * P36) xi12_bN) (2 * xi12_xBLoN)",
        "  let b := xi12_moms13.getD k (0, 0)",
        "  m4Ok && rateOk && Nat.blt errS sLo && (b.1 == sLo - errS) && (b.2 == sHi + errS + errR)",
        "",
        "private theorem expPosList36_getD_xi12 :",
        "    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →",
        "      (expPosList36 xs).getD r (0, 0) =",
        "        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))",
        "  | [], _, hr => absurd hr (Nat.not_lt_zero _)",
        "  | _ :: _, 0, _ => rfl",
        "  | _ :: xs, r + 1, hr => expPosList36_getD_xi12 xs r (Nat.lt_of_succ_lt_succ hr)",
        "",
    ])
    for k in range(m):
        lines.append(f"private theorem xi12_chk_{k} : xi12_checkK {k} = true := rfl")
    lines.extend([
        "",
        "private theorem xi12_moms13_sound : ∀ k : ℕ, k ≤ 12 →",
        "    (((xi12_moms13.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ xiPolyaMoments k ∧",
        "    xiPolyaMoments k ≤ (((xi12_moms13.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := by",
        f"  have hB : ({bCent} / 100 : ℝ) = (xi12_bN : ℝ) / (P36 : ℝ) := by unfold xi12_bN P36; norm_num",
        "  have hA : (0 : ℝ) = ((0 : ℕ) : ℝ) / (P36 : ℝ) := by simp",
        f"  have hh_tot : (({bCent} / 100 : ℝ) - 0) / (2 * ({N_tot} : ℝ)) = (xi12_hN : ℝ) / (P36 : ℝ) := by unfold xi12_hN P36; norm_num",
        "  have hABn : 0 < xi12_bN := by unfold xi12_bN; norm_num",
        "  have hb3 : xi12_bN ≤ 3 * P36 := by unfold xi12_bN P36; norm_num",
        "  have heh := expPos36_small_sound (wLo := xi12_halfHN) (wHi := xi12_halfHN) (w := (xi12_halfHN : ℝ) / (P36 : ℝ))",
        "    (by unfold xi12_halfHN P36; norm_num) le_rfl le_rfl",
        "  rw [xi12_eHalf_eq] at heh",
    ])
    for wn in wins:
        w = wn["w"]
        aC = wn["aC"]
        aExpr = "(0 : ℝ)" if aC == 0 else f"({aC} / 100 : ℝ)"
        lines.extend([
            f"  have heA12_s{w} := expPos36_any_sound (xLo := xi12_aN{w} / 2) (xHi := (xi12_aN{w} + 1) / 2) (x := {aExpr} / 2)",
            f"    (by unfold xi12_aN{w} P36; norm_num) (by unfold xi12_aN{w} P36; norm_num) (by unfold xi12_aN{w} P36; norm_num)",
            f"  rw [xi12_eA12_eq{w}] at heA12_s{w}",
            f"  have heA2_s{w} := expPos36_any_sound (xLo := 2 * xi12_aN{w}) (xHi := 2 * xi12_aN{w}) (x := 2 * {aExpr})",
            f"    (by unfold xi12_aN{w} P36; norm_num) (by unfold xi12_aN{w} P36; norm_num) (by unfold xi12_aN{w} P36; norm_num)",
            f"  rw [xi12_eA2_eq{w}] at heA2_s{w}",
        ])
    lines.extend([
        "  obtain ⟨hxB, he45⟩ := Prod.mk.inj xi12_bVals_eq",
        "  have h1c : ∀ k : ℕ, (fun u : ℝ => (u / (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) ^ (2 * k) * polyaKernelPhi u) =",
        "      fun u => u ^ (2 * k) * polyaKernelPhi u := fun k => by ext u; simp",
        "  have hstep : ∀ k : ℕ, k ≤ 12 → xi12_checkK k = true →",
        "      (((xi12_moms13.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ xiPolyaMoments k ∧",
        "      xiPolyaMoments k ≤ (((xi12_moms13.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk12 hck => by",
        "    unfold xi12_checkK at hck; dsimp only at hck",
        "    obtain ⟨hck, hb2_b⟩ := bool_and_split hck",
        "    obtain ⟨hck, hb1_b⟩ := bool_and_split hck",
        "    obtain ⟨hck, hsLo_b⟩ := bool_and_split hck",
        "    obtain ⟨hm4_b, hrate_b⟩ := bool_and_split hck",
        "    have hk13 : k < 13 := by linarith",
    ])
    for wn in wins:
        w, aC, bC = wn["w"], wn["aC"], wn["bC"]
        aArg = "0" if aC == 0 else f"{aC} / 100"
        lines.extend([
            f"    have hs{w} := xi_band_packed_simpson_bracket36 (kStart := 0) (m := 13) (N := {N_win}) (fuel := {fuel})",
            f"      (aN := xi12_aN{w}) (half_hN := xi12_halfHN) (cNum := 1) (cDen := 1) (r := k) (A := {aArg}) (B := {bC} / 100)",
            f"      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk13",
            f"      (by unfold xi12_aN{w} P36; norm_num) (by unfold xi12_halfHN P36; norm_num)",
            f"      heA12_s{w}.2.1 heA12_s{w}.2.2 heA2_s{w}.2.1 heA2_s{w}.2.2 heh.2.1 heh.2.2",
            f"    dsimp only at hs{w}; rw [Nat.zero_add, h1c k, show 2 * {N_win} + 1 = {2 * N_win + 1} from rfl, show 2 * xi12_halfHN = xi12_hN from rfl, xi12_sum_eq{w}] at hs{w}",
        ])
    lines.extend([
        f"    have hadd01 := compositeSimpsonAB_add_adjacent (fun u => u ^ (2 * k) * polyaKernelPhi u) 0 (34 / 100) (68 / 100) {N_win} {N_win} (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"    have hadd23 := compositeSimpsonAB_add_adjacent (fun u => u ^ (2 * k) * polyaKernelPhi u) (68 / 100) (102 / 100) (136 / 100) {N_win} {N_win} (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"    have hadd03 := compositeSimpsonAB_add_adjacent (fun u => u ^ (2 * k) * polyaKernelPhi u) 0 (68 / 100) (136 / 100) {2 * N_win} {2 * N_win} (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"    have hsimp_lo : (xi12_sLoK k : ℝ) / (P36 : ℝ) ≤ compositeSimpsonAB (fun u => u ^ (2 * k) * polyaKernelPhi u) 0 ({bCent} / 100) {N_tot} := by",
        "      unfold xi12_sLoK; push_cast; repeat rw [add_div]",
        "      linarith only [hs0.1, hs1.1, hs2.1, hs3.1, hadd01, hadd23, hadd03]",
        f"    have hsimp_hi : compositeSimpsonAB (fun u => u ^ (2 * k) * polyaKernelPhi u) 0 ({bCent} / 100) {N_tot} ≤ (xi12_sHiK k : ℝ) / (P36 : ℝ) := by",
        "      unfold xi12_sHiK; push_cast; repeat rw [add_div]",
        "      linarith only [hs0.2, hs1.2, hs2.2, hs3.2, hadd01, hadd23, hadd03]",
        "    have he2_k : expPos36_any (2 * (xi12_u0s.getD k 0 * (P36 / 100))) (2 * (xi12_u0s.getD k 0 * (P36 / 100))) =",
        "        ((xi12_e2s.getD k (0, 0)).1, (xi12_e2s.getD k (0, 0)).2) := by",
        "      rw [Prod.mk.eta, ← xi12_e2s_eq]; exact (expPosList36_getD_xi12 xi12_u0s k hk13).symm",
        f"    have hM4 := xi_M4_simpson_err_sound (k := k) (N := {N_tot}) (bN := xi12_bN) (hN := xi12_hN) (B := {bCent} / 100)",
        "      (by norm_num) hm4_b he2_k xi12_e2t_eq hB hh_tot",
        f"    have htails := xi_scaled_window_tails_nat36 (k := k) (aN := 0) (bN := xi12_bN) (cNum := 1) (cDen := 1)",
        f"      (A := 0) (B := {bCent} / 100) (by norm_num) (by norm_num) hABn hb3 (by linarith)",
        "      hA hB (by rw [hxB]; exact Nat.le_of_ble_eq_true hrate_b)",
        "    dsimp only at htails; rw [hxB, he45, xi12_eNeg_eq, h1c k] at htails",
        "    have hleft0 : xiErrLeftHi36 k 0 1 1 = 0 := rfl",
        "    rw [hleft0, Nat.cast_zero, zero_div] at htails",
        "    have hs_abs := abs_le.mp hM4",
        "    have hlt := Nat.le_of_ble_eq_true hsLo_b",
        "    have hb1 := eq_of_beq hb1_b; have hb2 := eq_of_beq hb2_b",
        "    unfold xiPolyaMoments",
        "    rw [htails.1, hb1, hb2]",
        "    constructor",
        "    · rw [Nat.cast_sub (Nat.le_of_succ_le hlt), sub_div]; linarith [hsimp_lo, hs_abs.1, htails.2.1, htails.2.2.2.1]",
        "    · rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; linarith [hsimp_hi, hs_abs.2, htails.2.2.1, htails.2.2.2.2]",
        "  intro k hk",
        "  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'",
    ])
    for k in range(m):
        lines.append(f"  · exact hstep {k} (by norm_num) xi12_chk_{k}")
    lines.extend([
        "  · exfalso; linarith",
        "",
        "-- ============================================================================",
        "-- SECTION 2 (`GRH21-B.1`): UNCONDITIONAL ROW-0 DEGREES `d = 9, 10, 11, 12` FOR `ξ(s)`",
        "-- ============================================================================",
        "",
        "private theorem xi12_moms_take_sound (d : ℕ) (hd : d ≤ 12) :",
        "    ∀ k : ℕ, k ≤ d →",
        "      ((((xi12_moms13.take (d + 1)).getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ xiPolyaMoments k ∧",
        "      xiPolyaMoments k ≤ ((((xi12_moms13.take (d + 1)).getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk => by",
        "  have htake : (xi12_moms13.take (d + 1)).getD k (0, 0) = xi12_moms13.getD k (0, 0) := by",
        "    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_of_le hk, ↓reduceIte]",
        "  rw [htake]; exact xi12_moms13_sound k (hk.trans hd)",
        "",
    ])
    names = {9: "Nonic", 10: "Decic", 11: "Undecic", 12: "Dodecic"}
    for d in [9, 10, 11, 12]:
        lines.extend([
            f"/-- **`GRH21-B` (Unconditional Row-0 Degree-{d} {names[d]} Jensen Hyperbolicity for Riemann `ξ(s)`):** -/",
            f"theorem xi_deg{d}_jensen_hyperbolic_row0 :",
            f"    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma {d} 0) :=",
            "  jensenPoly_row0_hyperbolic_of_signAlt36",
            f"    (M := xiPolyaMoments) (moms := xi12_moms13.take {d + 1}) (rNodes := {format_pair_list(nodes_map[d])})",
            f"    (fun _ _ => rfl) (xi12_moms_take_sound {d} (by norm_num)) rfl",
            "",
        ])
    lines.extend([
        "/-- **`GRH21-B.1` CAPSTONE (Unconditional Row-0 Degrees `1 ≤ d ≤ 12` Jensen Hyperbolicity for Riemann `ξ(s)`):** -/",
        "theorem xi_all_deg_le_12_jensen_hyperbolic_row0 :",
        "    ∀ d : ℕ, 1 ≤ d → d ≤ 12 → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0) := by",
        "  intro d hd1 hd12",
        "  by_cases h8 : d ≤ 8",
        "  · exact xi_all_deg_le_8_jensen_hyperbolic_row0 d hd1 h8",
        "  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d'",
        "    all_goals first | exact xi_deg9_jensen_hyperbolic_row0 | exact xi_deg10_jensen_hyperbolic_row0 | exact xi_deg11_jensen_hyperbolic_row0 | exact xi_deg12_jensen_hyperbolic_row0 | (exfalso; linarith)",
        "",
        "end",
        "",
        "#print axioms xi_deg9_jensen_hyperbolic_row0",
        "#print axioms xi_deg10_jensen_hyperbolic_row0",
        "#print axioms xi_deg11_jensen_hyperbolic_row0",
        "#print axioms xi_deg12_jensen_hyperbolic_row0",
        "#print axioms xi_all_deg_le_12_jensen_hyperbolic_row0",
        "",
        "end ExactFlickerTheorem.RiemannHypothesis.Research.XiRow0Deg9To12JensenTheorem",
        "",
    ])
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"  Wrote {out_path} ({len(lines)} lines)")


def build_chi4_deg9_to_12():
    print("\n=== [2/3] Computing P36 Row-0 k=0..12 for L(s, chi_{-4}) (B=2.10, N=2100, h=0.0005) ===")
    kStart, m = 0, 13
    aN = 0
    bCent = 210
    bN = bCent * (P36 // 100)
    N = 2100
    hN = 5 * (P36 // 10000)  # 0.0005 * P36
    assert bN - aN == 2 * N * hN
    cNum, cDen = 1, 1
    fuel = 13      # 2^13 = 8192 >= 4201 = 2*2100 + 1
    leaf_fuel = 5  # 256 leaves of <= 17 nodes each!

    g_vals = [chi4_band_packed36_py(kStart, m, aN, hN, cNum, cDen, i) for i in range(2 * N + 1)]
    tree = build_simpson_tree(N, g_vals, fuel, 0, 2 * N + 1, leaf_fuel)
    leaves = []
    collect_leaves(tree, leaves)
    sumVec = tree["val"]
    print(f"  chi4: N={N}, B={bCent/100:.2f}, {len(leaves)} leaves")

    xBLoN = lo_mul36(PI4_LO36, exp_pos36_any(2 * bN, 2 * bN)[0])
    e15BHiN = exp_pos36_any((3 * bN) // 2, (3 * bN + 1) // 2)[1]
    eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]

    u0s_1to12, uts_1to12, e2s_1to12, e2ts_1to12, moms = [], [], [], [], []
    # k = 0: 650000 * 2.10 * (0.0005)^4 / 180 = 4.739583e-10 <= 48 * 10^25 / P36
    err0_N = 48 * 10**25
    assert 650000 * bCent * (5**4) * P36 <= err0_N * 100 * (10000**4) * 180
    rateLo0 = 2 * xBLoN - ((3 * P36) // 2 + ceil_div(0, bN))
    tail0_N = ceil_div(8 * hi_mul36(hi_mul36(hi_pow36(8, bN, 0), e15BHiN), eNegxBHiN) * P36, rateLo0)
    sLo0 = (sumVec[0] * hN) // (3 * P36)
    sHi0 = (sumVec[m + 0] * hN + (3 * P36 - 1)) // (3 * P36)
    assert err0_N < sLo0
    moms.append((sLo0 - err0_N, sHi0 + err0_N + tail0_N))
    print(f"  chi4 k= 0: rel={(moms[0][1]-moms[0][0])/moms[0][0]:.2e} (err0={err0_N/P36:.2e}, tail0={tail0_N/P36:.2e})")

    e2_cache = {u0: exp_pos36_any(2 * (u0 * (P36 // 100)), 2 * (u0 * (P36 // 100))) for u0 in range(100, 190, 5)}
    e2t_60 = exp_pos36_any(2 * (60 * (P36 // 100)), 2 * (60 * (P36 // 100)))
    for k in range(1, m):
        best = best_u0 = None
        for u0 in range(100, 190, 5):
            u0N = u0 * (P36 // 100)
            utN = 60 * (P36 // 100)
            m4 = chi4_m4_hi36(k, cNum, cDen, u0N, utN)
            err = chi4_err_simp_hi36(m4, bN - aN, hN)
            if best is None or err < best:
                best, best_u0 = err, u0
        u0s_1to12.append(best_u0)
        uts_1to12.append(60)
        e2s_1to12.append(e2_cache[best_u0])
        e2ts_1to12.append(e2t_60)
        rateLo = 2 * xBLoN - ((3 * P36) // 2 + ceil_div(2 * k * P36 * P36, bN))
        assert rateLo > 0
        tailK = ceil_div(8 * hi_mul36(hi_mul36(hi_pow36(8, bN, 2 * k), e15BHiN), eNegxBHiN) * P36, rateLo)
        sLo = (sumVec[k] * hN) // (3 * P36)
        sHi = (sumVec[m + k] * hN + (3 * P36 - 1)) // (3 * P36)
        assert best < sLo
        mL, mH = sLo - best, sHi + best + tailK
        print(f"  chi4 k={k:2d}: u0={best_u0:3d} rel={(mH-mL)/mL:.2e} (errS={best/P36:.2e}, errR={tailK/P36:.2e})")
        moms.append((mL, mH))

    nodes_map = {
        9:  [(58, 1), (50, 1), (41, 1), (34, 1), (27, 1), (21, 1), (16, 1), (11, 1), (6, 1), (0, 1)],
        10: [(62, 1), (54, 1), (45, 1), (38, 1), (31, 1), (25, 1), (20, 1), (14, 1), (10, 1), (5, 1), (0, 1)],
        11: [(66, 1), (57, 1), (49, 1), (41, 1), (35, 1), (29, 1), (23, 1), (18, 1), (14, 1), (9, 1), (5, 1), (0, 1)],
        12: [(69, 1), (61, 1), (52, 1), (45, 1), (38, 1), (32, 1), (27, 1), (22, 1), (17, 1), (13, 1), (9, 1), (5, 1), (0, 1)],
    }
    for d, rns in nodes_map.items():
        mr = check_jensen_sign_alt36(d, moms[: d + 1], rns)
        print(f"  VERIFIED chi4 Row-0 d={d:2d} PASS! min_margin={mr:.3e}")

    out_path = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research", "Chi4Row0Deg9To12JensenTheorem.lean")
    lines = [
        "module",
        "",
        "public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge",
        "public import RiemannHypothesis.Research.Chi4P36BandCertEngine",
        "public import RiemannHypothesis.Research.Chi4Row0Deg4To8JensenTheorem",
        "",
        "set_option autoImplicit false",
        "",
        "namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Row0Deg9To12JensenTheorem",
        "",
        "open MeasureTheory Filter Set Topology",
        "open scoped Classical BigOperators",
        "open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Row0Deg4To8JensenTheorem",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge",
        "",
        "@[expose] public section",
        "",
        "-- ============================================================================",
        f"-- SECTION 1: `k = 0` UNIFORM 4TH-DERIVATIVE SIMPSON ERROR ON `[0, {bCent/100:.2f}]`",
        "-- ============================================================================",
        "",
        f"private theorem chi4_k0_simpsonAB_err_{N} :",
        f"    |(∫ u in (0 : ℝ)..({bCent} / 100 : ℝ), ((u / ((1 : ℕ) / (1 : ℕ))) ^ (2 * 0) * chi4Phi u)) -",
        f"      compositeSimpsonAB (fun u => (u / ((1 : ℕ) / (1 : ℕ))) ^ (2 * 0) * chi4Phi u) 0 ({bCent} / 100) {N}| ≤",
        f"      ({err0_N} : ℝ) / (P36 : ℝ) := by",
        "  have hfun : (fun u : ℝ => (u / ((1 : ℕ) / (1 : ℕ))) ^ (2 * 0) * chi4Phi u) = chi4Phi := by ext u; simp",
        "  rw [hfun]",
        "  have hdb := chi4_deriv4_exp_envelope",
        "  have he2_lo : (738 / 100 : ℝ) ≤ Real.exp (2 * (1 : ℝ)) := by",
        "    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 7",
        "    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,",
        "      pow_zero, pow_one, div_one, zero_add] at hs",
        "    norm_num at hs",
        "    have hsq : Real.exp (2 * (1 : ℝ)) = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf",
        "    rw [hsq]; exact (by norm_num : (738 / 100 : ℝ) ≤ (2718 / 1000) ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 2)",
        "  have he_half_hi : Real.exp (1 / 2 : ℝ) ≤ 1649 / 1000 := by",
        "    have hbd := Real.exp_bound (x := (1 / 2 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 7) (by norm_num)",
        "    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,",
        "      pow_zero, pow_one, div_one, zero_add] at hbd",
        "    have h1 := (abs_le.mp hbd).2",
        "    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1; norm_num at h1; linarith",
        "  have he2_hi : Real.exp (2 * (1 : ℝ)) ≤ 74 / 10 := by",
        "    have h4 : Real.exp (2 * (1 : ℝ)) = (Real.exp (1 / 2 : ℝ)) ^ 4 := by rw [← Real.exp_natCast_mul]; congr 1; norm_num",
        "    rw [h4]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he_half_hi 4).trans (by norm_num)",
        "  have hexp6_hi : Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ))) ≤ 405 := by",
        "    have harg : (Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ)) ≤ 6 := by nlinarith [Real.pi_lt_d4]",
        "    have h1 : Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ))) ≤ (Real.exp (1 / 2 : ℝ)) ^ 12 := by",
        "      rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by linarith)",
        "    exact h1.trans ((pow_le_pow_left₀ (Real.exp_pos _).le he_half_hi 12).trans (by norm_num))",
        "  have hmain_bd : ∀ a : ℝ, a ≤ 19 / 2 → ∀ u : ℝ, 0 ≤ u →",
        "      Real.exp (a * u - (Real.pi / 4) * Real.exp (2 * u)) ≤ 405 := fun a ha u hu => by",
        "    have hlam : 0 < 2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a := by nlinarith [Real.pi_gt_d4]",
        "    have he_le1 : Real.exp (-((2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a) * u)) ≤ 1 :=",
        "      Real.exp_le_one_iff.mpr (by nlinarith)",
        "    have h2 : Real.exp (a * u - (Real.pi / 4) * Real.exp (2 * u)) ≤",
        "        Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ))) * 1 := by",
        "      have hexp : Real.exp (2 * (1 : ℝ)) * (1 + 2 * (u - 1)) ≤ Real.exp (2 * u) := by",
        "        have h0 := Real.add_one_le_exp (2 * (u - 1))",
        "        have hm := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (2 * 1)).le",
        "        rw [← Real.exp_add, show 2 * (1 : ℝ) + 2 * (u - 1) = 2 * u by ring] at hm; linarith",
        "      have htan : (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) * (1 + 2 * (u - 1)) ≤ (Real.pi / 4) * Real.exp (2 * u) := by",
        "        have hm := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ Real.pi / 4); linarith",
        "      have hex : a * u - (Real.pi / 4) * Real.exp (2 * u) ≤",
        "          (Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ)) - (2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a) * u := by linarith",
        "      have hle := Real.exp_le_exp.mpr hex",
        "      have hsplit : Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ)) -",
        "          (2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a) * u) =",
        "          Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ))) *",
        "          Real.exp (-((2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a) * u)) := by rw [sub_eq_add_neg, Real.exp_add]",
        "      rw [hsplit] at hle; exact hle.trans (mul_le_mul_of_nonneg_left he_le1 (Real.exp_pos _).le)",
        "    linarith",
        "  have htail_bd : ∀ u : ℝ, 0 ≤ u → Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) ≤ 1 / 40 := fun u hu => by",
        "    have h1 : (375 / 100 : ℝ) ≤ 5 * (Real.pi / 4) * Real.exp (2 * u) := by",
        "      nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]",
        "    have h2 : Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) ≤ Real.exp (-(375 / 100 : ℝ)) := Real.exp_le_exp.mpr (by linarith)",
        "    have h3 : (40 : ℝ) ≤ Real.exp (375 / 100 : ℝ) := by",
        "      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 375 / 100) 11",
        "      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,",
        "        pow_zero, pow_one, div_one, zero_add] at hs",
        "      norm_num at hs; linarith",
        "    rw [Real.exp_neg (375 / 100 : ℝ)] at h2; exact h2.trans ((inv_anti₀ (by norm_num) h3).trans (by norm_num))",
        f"  have hcap : ∀ u ∈ Set.Icc (0 : ℝ) ({bCent} / 100), |chi4WSeries chi4WP4 u| ≤ 650000 := fun u hu => by",
        "    have h4 := hdb.2.2.2.2.2.2.2.2 u hu.1",
        "    have hp4 : Real.pi / 4 ≤ 79 / 100 := by linarith [Real.pi_lt_d4]",
        "    have hp4_nn : 0 ≤ Real.pi / 4 := by positivity",
        "    have hp2 : (Real.pi / 4) ^ 2 ≤ (79 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hp4_nn hp4 2",
        "    have hp3 : (Real.pi / 4) ^ 3 ≤ (79 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hp4_nn hp4 3",
        "    have hp44 : (Real.pi / 4) ^ 4 ≤ (79 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hp4_nn hp4 4",
        "    have e0 := hmain_bd (3 / 2) (by norm_num) u hu.1",
        "    have e1 := hmain_bd (7 / 2) (by norm_num) u hu.1",
        "    have e2 := hmain_bd (11 / 2) (by norm_num) u hu.1",
        "    have e3 := hmain_bd (15 / 2) (by norm_num) u hu.1",
        "    have e4 := hmain_bd (19 / 2) (by norm_num) u hu.1",
        "    have et := htail_bd u hu.1",
        "    have m1 := mul_le_mul hp4 e1 (Real.exp_pos _).le (by norm_num)",
        "    have m2 := mul_le_mul hp2 e2 (Real.exp_pos _).le (by norm_num)",
        "    have m3 := mul_le_mul hp3 e3 (Real.exp_pos _).le (by norm_num)",
        "    have m4 := mul_le_mul hp44 e4 (Real.exp_pos _).le (by norm_num)",
        "    linarith",
        f"  have herr := composite_simpsonAB_error_bound (M4 := 650000) (by norm_num) (by norm_num : 1 ≤ {N})",
        "    (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u) hcap",
        "  refine herr.trans ?_; unfold P36; norm_num",
        "",
        "-- ============================================================================",
        f"-- SECTION 2: PACKED `P36` SIMPSON LEAVES (`k = 0..12, B = {bCent/100:.2f}, N = {N}`)",
        "-- ============================================================================",
        "",
        f"private def c4d12_bN : ℕ := {bN}",
        f"private def c4d12_hN : ℕ := {hN}",
        "private abbrev c4d12_g : ℕ → List ℕ := chi4BandPacked36 0 13 0 c4d12_hN 1 1",
        "",
    ]
    for lf in leaves:
        idx = lf["leaf_idx"]
        lines.append(
            f"private theorem c4d12_L{idx:02d} : simpRangeVecSum {N} c4d12_g {lf['fuel']} {lf['start']} {lf['len']} = {format_nat_list(lf['val'])} := rfl"
        )
    lines.extend([
        "",
        "private theorem simpRangeVecSum_pair {N fuel start len : ℕ} {g : ℕ → List ℕ} {vl vr : List ℕ}",
        "    (h0 : (len == 0) = false) (h1 : (len == 1) = false)",
        "    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)",
        "    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :",
        "    simpRangeVecSum N g (fuel + 1) start len = vecAdd vl vr := by",
        "  unfold simpRangeVecSum",
        "  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]",
        "  rw [hl, hr]",
        "",
        f"private def c4d12_sumVec : List ℕ := {format_nat_list(sumVec)}",
        f"private theorem c4d12_sum_eq : simpRangeVecSum {N} c4d12_g {fuel} 0 {2 * N + 1} = c4d12_sumVec :=",
        f"  ({build_tree_term('c4d12', tree)}).trans rfl",
        "",
        f"private def c4d12_xBLoN : ℕ := {xBLoN}",
        f"private def c4d12_e15BHiN : ℕ := {e15BHiN}",
        f"private def c4d12_eNegxBHiN : ℕ := {eNegxBHiN}",
        "private theorem c4d12_bVals_eq : (loMul36 PI4_LO36 (expPos36_any (2 * c4d12_bN) (2 * c4d12_bN)).1,",
        "    (expPos36_any ((3 * c4d12_bN) / 2) ((3 * c4d12_bN + 1) / 2)).2) = (c4d12_xBLoN, c4d12_e15BHiN) := rfl",
        "private theorem c4d12_eNeg_eq : (expNeg36_bracket c4d12_xBLoN (c4d12_xBLoN + 1)).2 = c4d12_eNegxBHiN := rfl",
        f"private def c4d12_u0s : List ℕ := {format_nat_list(u0s_1to12)}",
        f"private def c4d12_uts : List ℕ := {format_nat_list(uts_1to12)}",
        f"private def c4d12_e2s : List (ℕ × ℕ) := {format_pair_list(e2s_1to12)}",
        f"private def c4d12_e2ts : List (ℕ × ℕ) := {format_pair_list(e2ts_1to12)}",
        "private theorem c4d12_e2s_eq : expPosList36 c4d12_u0s = c4d12_e2s := rfl",
        "private theorem c4d12_e2ts_eq : expPosList36 c4d12_uts = c4d12_e2ts := rfl",
        f"private def c4d12_moms13 : List (ℕ × ℕ) := {format_pair_list(moms)}",
        "",
        "private def c4d12_checkK (k : ℕ) : Bool :=",
        "  let r := k - 1",
        "  let u0N := c4d12_u0s.getD r 0 * (P36 / 100)",
        "  let utN := c4d12_uts.getD r 0 * (P36 / 100)",
        "  let e2 := c4d12_e2s.getD r (0, 0)",
        "  let e2t := c4d12_e2ts.getD r (0, 0)",
        "  let errS := chi4ErrSimpHi36 (chi4M4Hi36 k 1 1 u0N utN e2.1 e2.2 e2t.1 e2t.2) c4d12_bN c4d12_hN",
        "  let errR := chi4ErrRightHi36 k c4d12_bN 1 1 c4d12_xBLoN c4d12_e15BHiN c4d12_eNegxBHiN",
        "  let sLo := (c4d12_sumVec.getD k 0 * c4d12_hN) / (3 * P36)",
        "  let sHi := (c4d12_sumVec.getD (13 + k) 0 * c4d12_hN + (3 * P36 - 1)) / (3 * P36)",
        "  let rateOk := Nat.blt ((3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) c4d12_bN) (2 * c4d12_xBLoN)",
        "  let m4Ok := chi4M4Check36 k 1 1 u0N utN e2.1 e2.2 e2t.1 e2t.2",
        "  let b := c4d12_moms13.getD k (0, 0)",
        "  m4Ok && rateOk && Nat.blt errS sLo && (b.1 == sLo - errS) && (b.2 == sHi + errS + errR)",
        "",
        "private theorem expPosList36_getD_c4d12 :",
        "    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →",
        "      (expPosList36 xs).getD r (0, 0) =",
        "        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))",
        "  | [], _, hr => absurd hr (Nat.not_lt_zero _)",
        "  | _ :: _, 0, _ => rfl",
        "  | _ :: xs, r + 1, hr => expPosList36_getD_c4d12 xs r (Nat.lt_of_succ_lt_succ hr)",
        "",
    ])
    for k in range(1, m):
        lines.append(f"private theorem c4d12_chk_{k} : c4d12_checkK {k} = true := rfl")
    lines.extend([
        "",
        "private theorem chi4_moms13_sound : ∀ k : ℕ, k ≤ 12 →",
        "    (((c4d12_moms13.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ∧",
        "    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ≤ (((c4d12_moms13.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := by",
        f"  have hB : ({bCent} / 100 : ℝ) = (c4d12_bN : ℝ) / (P36 : ℝ) := by unfold c4d12_bN P36; norm_num",
        "  have hA : (0 : ℝ) = ((0 : ℕ) : ℝ) / (P36 : ℝ) := by simp",
        f"  have hh : (({bCent} / 100 : ℝ) - 0) / (2 * ({N} : ℝ)) = (c4d12_hN : ℝ) / (P36 : ℝ) := by unfold c4d12_hN P36; norm_num",
        f"  have hu_le : 0 + 2 * {N} * c4d12_hN ≤ 3 * P36 := by unfold c4d12_hN P36; norm_num",
        f"  have hfuel : 2 * {N} + 1 ≤ 2 ^ {fuel} := by norm_num",
        "  have hABn : 0 < c4d12_bN := by unfold c4d12_bN; norm_num",
        "  have hb3 : c4d12_bN ≤ 3 * P36 := by unfold c4d12_bN P36; norm_num",
        "  obtain ⟨hxB, he15⟩ := Prod.mk.inj c4d12_bVals_eq",
        "  have h1c : ∀ k : ℕ, (fun u : ℝ => (u / (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) ^ (2 * k) * chi4Phi u) =",
        "      fun u => u ^ (2 * k) * chi4Phi u := fun k => by ext u; simp",
        "  have hstep_k : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → c4d12_checkK k = true →",
        "      (((c4d12_moms13.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ∧",
        "      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ≤ (((c4d12_moms13.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk1 hk12 hck => by",
        "    unfold c4d12_checkK at hck; dsimp only at hck",
        "    obtain ⟨hck, hb2_b⟩ := bool_and_split hck",
        "    obtain ⟨hck, hb1_b⟩ := bool_and_split hck",
        "    obtain ⟨hck, hsLo_b⟩ := bool_and_split hck",
        "    obtain ⟨hm4_b, hrate_b⟩ := bool_and_split hck",
        f"    have hsimp := chi4_band_packed_simpson_bracket36 (kStart := 0) (m := 13) (N := {N}) (fuel := {fuel})",
        f"      (aN := 0) (hN := c4d12_hN) (cNum := 1) (cDen := 1) (r := k) (A := 0) (B := {bCent} / 100)",
        "      (by norm_num) hfuel (by norm_num) (by norm_num) (by norm_num) (by linarith) hA hh hu_le",
        "    dsimp only at hsimp; rw [Nat.zero_add] at hsimp",
        f"    rw [show 2 * {N} + 1 = {2 * N + 1} from rfl, c4d12_sum_eq] at hsimp",
        "    have hr_lt : k - 1 < 12 := Nat.sub_lt_left_of_lt_add hk1 (by linarith)",
        "    have he2_r : expPos36_any (2 * (c4d12_u0s.getD (k - 1) 0 * (P36 / 100))) (2 * (c4d12_u0s.getD (k - 1) 0 * (P36 / 100))) =",
        "        ((c4d12_e2s.getD (k - 1) (0, 0)).1, (c4d12_e2s.getD (k - 1) (0, 0)).2) := by",
        "      rw [Prod.mk.eta, ← c4d12_e2s_eq]; exact (expPosList36_getD_c4d12 c4d12_u0s (k - 1) hr_lt).symm",
        "    have he2t_r : expPos36_any (2 * (c4d12_uts.getD (k - 1) 0 * (P36 / 100))) (2 * (c4d12_uts.getD (k - 1) 0 * (P36 / 100))) =",
        "        ((c4d12_e2ts.getD (k - 1) (0, 0)).1, (c4d12_e2ts.getD (k - 1) (0, 0)).2) := by",
        "      rw [Prod.mk.eta, ← c4d12_e2ts_eq]; exact (expPosList36_getD_c4d12 c4d12_uts (k - 1) hr_lt).symm",
        f"    have hM4 := chi4_scaled_M4_simpson_err_sound (k := k) (N := {N}) (aN := 0) (bN := c4d12_bN) (hN := c4d12_hN)",
        f"      (cNum := 1) (cDen := 1) (A := 0) (B := {bCent} / 100) (by norm_num) hm4_b he2_r he2t_r hA hB hABn.le hh",
        "    dsimp only at hM4; rw [Nat.sub_zero] at hM4",
        f"    have htails := chi4_scaled_window_tails_nat36 (k := k) (aN := 0) (bN := c4d12_bN) (cNum := 1) (cDen := 1)",
        f"      (A := 0) (B := {bCent} / 100) (by norm_num) (by norm_num) hABn hb3 (by linarith) hA hB (by rw [hxB]; exact Nat.le_of_ble_eq_true hrate_b)",
        "    dsimp only at htails; rw [hxB, he15, c4d12_eNeg_eq] at htails",
        "    have hs_abs := abs_le.mp hM4",
        "    have hlt := Nat.le_of_ble_eq_true hsLo_b",
        "    have hb1 := eq_of_beq hb1_b; have hb2 := eq_of_beq hb2_b",
        "    have hleft0 : chi4ErrLeftHi36 k 0 1 1 = 0 := rfl",
        "    rw [hleft0, Nat.cast_zero, zero_div] at htails",
        "    rw [← h1c k, htails.1, hb1, hb2]",
        "    constructor",
        "    · rw [Nat.cast_sub (Nat.le_of_succ_le hlt), sub_div]; linarith [hsimp.1, hs_abs.1, htails.2.1, htails.2.2.2.1]",
        "    · rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; linarith [hsimp.2, hs_abs.2, htails.2.2.1, htails.2.2.2.2]",
        "  intro k hk",
        "  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'",
        "  · -- `k = 0`",
        f"    have hsimp := chi4_band_packed_simpson_bracket36 (kStart := 0) (m := 13) (N := {N}) (fuel := {fuel})",
        f"      (aN := 0) (hN := c4d12_hN) (cNum := 1) (cDen := 1) (r := 0) (A := 0) (B := {bCent} / 100)",
        "      (by norm_num) hfuel (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hh hu_le",
        "    dsimp only at hsimp; rw [Nat.zero_add] at hsimp",
        f"    rw [show 2 * {N} + 1 = {2 * N + 1} from rfl, c4d12_sum_eq] at hsimp",
        "    have hrate0 : (3 * P36) / 2 + ceilDiv (2 * 0 * P36 * P36) c4d12_bN < 2 * c4d12_xBLoN := by",
        "      unfold P36 c4d12_bN c4d12_xBLoN ceilDiv; norm_num",
        f"    have htails := chi4_scaled_window_tails_nat36 (k := 0) (aN := 0) (bN := c4d12_bN) (cNum := 1) (cDen := 1)",
        f"      (A := 0) (B := {bCent} / 100) (by norm_num) (by norm_num) hABn hb3 (by norm_num) hA hB (by rw [hxB]; exact hrate0)",
        "    dsimp only at htails; rw [hxB, he15, c4d12_eNeg_eq] at htails",
        "    have hleft0 : chi4ErrLeftHi36 0 0 1 1 = 0 := rfl",
        "    rw [hleft0, Nat.cast_zero, zero_div] at htails",
        f"    have hs_abs := abs_le.mp chi4_k0_simpsonAB_err_{N}",
        f"    have hb1_eq : (c4d12_moms13.getD 0 (0, 0)).1 = (c4d12_sumVec.getD 0 0 * c4d12_hN) / (3 * P36) - {err0_N} := rfl",
        f"    have hb2_eq : (c4d12_moms13.getD 0 (0, 0)).2 = (c4d12_sumVec.getD (13 + 0) 0 * c4d12_hN + (3 * P36 - 1)) / (3 * P36) + {err0_N} +",
        "        chi4ErrRightHi36 0 c4d12_bN 1 1 c4d12_xBLoN c4d12_e15BHiN c4d12_eNegxBHiN := rfl",
        f"    have hlt0 : {err0_N} ≤ (c4d12_sumVec.getD 0 0 * c4d12_hN) / (3 * P36) := by",
        f"      have : (c4d12_sumVec.getD 0 0 * c4d12_hN) / (3 * P36) = {sLo0} := rfl",
        "      rw [this]; norm_num",
        "    rw [← h1c 0, htails.1, hb1_eq, hb2_eq]",
        "    constructor",
        "    · rw [Nat.cast_sub hlt0, sub_div]; linarith [hsimp.1, hs_abs.1, htails.2.1, htails.2.2.2.1]",
        f"    · rw [Nat.cast_add, Nat.cast_add, add_div, add_div, show (({err0_N} : ℕ) : ℝ) = {err0_N} by norm_num]",
        "      linarith [hsimp.2, hs_abs.2, htails.2.2.1, htails.2.2.2.2]",
    ])
    for k in range(1, m):
        lines.append(f"  · exact hstep_k {k} (by norm_num) (by norm_num) c4d12_chk_{k}")
    lines.extend([
        "  · exfalso; linarith",
        "",
        "-- ============================================================================",
        "-- SECTION 3 (`GRH21-B.2`): UNCONDITIONAL ROW-0 DEGREES `d = 9, 10, 11, 12` FOR `χ_{-4}`",
        "-- ============================================================================",
        "",
        "private theorem c4d12_moms_take_sound (d : ℕ) (hd : d ≤ 12) :",
        "    ∀ k : ℕ, k ≤ d →",
        "      ((((c4d12_moms13.take (d + 1)).getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤",
        "        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ∧",
        "      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ≤",
        "        ((((c4d12_moms13.take (d + 1)).getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk => by",
        "  have htake : (c4d12_moms13.take (d + 1)).getD k (0, 0) = c4d12_moms13.getD k (0, 0) := by",
        "    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_of_le hk, ↓reduceIte]",
        "  rw [htake]; exact chi4_moms13_sound k (hk.trans hd)",
        "",
    ])
    names = {9: "Nonic", 10: "Decic", 11: "Undecic", 12: "Dodecic"}
    for d in [9, 10, 11, 12]:
        lines.extend([
            f"/-- **`GRH21-B` (Unconditional Row-0 Degree-{d} {names[d]} Jensen Hyperbolicity for `L(s, χ_{{-4}})`):** -/",
            f"theorem chi4_deg{d}_jensen_hyperbolic_row0 :",
            f"    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) {d} 0) :=",
            "  jensenPoly_row0_hyperbolic_of_signAlt36",
            "    (M := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u)",
            f"    (moms := c4d12_moms13.take {d + 1}) (rNodes := {format_pair_list(nodes_map[d])})",
            f"    (fun _ _ => rfl) (c4d12_moms_take_sound {d} (by norm_num)) rfl",
            "",
        ])
    lines.extend([
        "/-- **`GRH21-B.2` CAPSTONE (Unconditional Row-0 Degrees `1 ≤ d ≤ 12` Jensen Hyperbolicity for `L(s, χ_{-4})`):** -/",
        "theorem chi4_all_deg_le_12_jensen_hyperbolic_row0 :",
        "    ∀ d : ℕ, 1 ≤ d → d ≤ 12 →",
        "      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d 0) := by",
        "  intro d hd1 hd12",
        "  by_cases h8 : d ≤ 8",
        "  · exact chi4_all_deg_le_8_jensen_hyperbolic_row0 d hd1 h8",
        "  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d'",
        "    all_goals first | exact chi4_deg9_jensen_hyperbolic_row0 | exact chi4_deg10_jensen_hyperbolic_row0 | exact chi4_deg11_jensen_hyperbolic_row0 | exact chi4_deg12_jensen_hyperbolic_row0 | (exfalso; linarith)",
        "",
        "end",
        "",
        "#print axioms chi4_deg9_jensen_hyperbolic_row0",
        "#print axioms chi4_deg10_jensen_hyperbolic_row0",
        "#print axioms chi4_deg11_jensen_hyperbolic_row0",
        "#print axioms chi4_deg12_jensen_hyperbolic_row0",
        "#print axioms chi4_all_deg_le_12_jensen_hyperbolic_row0",
        "",
        "end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Row0Deg9To12JensenTheorem",
        "",
    ])
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"  Wrote {out_path} ({len(lines)} lines)")


def build_chi12_deg9_to_12():
    print("\n=== [3/3] Computing P36 Row-0 k=0..12 for L(s, chi_{+12}) (2 windows x N=900, B=2.70) ===")
    kStart, m = 0, 13
    cNum, cDen = 1, 1
    n_win = 2
    N_win = 900
    N_tot = n_win * N_win  # 1800
    bCent = 270
    wCent = 135
    bN = bCent * (P36 // 100)
    hN = 75 * (P36 // 100000)      # 0.00075 * P36
    half_hN = 375 * (P36 // 1000000) # 0.000375 * P36
    assert bN == 2 * N_tot * hN and 2 * half_hN == hN
    fuel = 11       # 2^11 = 2048 >= 1801 = 2*900 + 1
    leaf_fuel = 4   # 128 leaves/win of <= 15 nodes each -> 256 total leaves!
    assert 2 * N_win + 1 <= (1 << fuel) and 8 * N_win < (1 << 13) and half_hN <= P36 // 16

    eL, eH = exp_pos36_small(half_hN, half_hN)
    wins = []
    for w in range(n_win):
        aC = w * wCent
        bC = (w + 1) * wCent
        aN = aC * (P36 // 100)
        eA12L, eA12H = exp_pos36_any(aN // 2, (aN + 1) // 2)
        eA2L, eA2H = exp_pos36_any(2 * aN, 2 * aN)
        g_vals = [
            chi12_band_packed36_win(kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, i)
            for i in range(2 * N_win + 1)
        ]
        tree = build_simpson_tree(N_win, g_vals, fuel, 0, 2 * N_win + 1, leaf_fuel)
        leaves = []
        collect_leaves(tree, leaves)
        wins.append({
            "w": w, "aC": aC, "bC": bC, "aN": aN,
            "eA12": (eA12L, eA12H), "eA2": (eA2L, eA2H),
            "tree": tree, "leaves": leaves, "sumVec": tree["val"],
        })
        print(f"  chi12 win {w} [{aC/100:.2f}, {bC/100:.2f}]: {len(leaves)} leaves")

    e2BLo = exp_pos36_any(2 * bN, 2 * bN)[0]
    xBLoN = lo_mul36(PI12_LO36, e2BLo)
    e05BHiN = exp_pos36_any(bN // 2, (bN + 1) // 2)[1]
    eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]

    e2_cache = {u: exp_pos36_any(2 * u * (P36 // 100), 2 * u * (P36 // 100)) for u in range(140, 260, 4)}
    e2t_cache = {u: exp_pos36_any(2 * u * (P36 // 100), 2 * u * (P36 // 100)) for u in range(50, 160, 5)}

    u0s, uts, e2s, e2ts, moms = [], [], [], [], []
    for k in range(m):
        sLo = sum((wn["sumVec"][k] * hN) // (3 * P36) for wn in wins)
        sHi = sum((wn["sumVec"][m + k] * hN + (3 * P36 - 1)) // (3 * P36) for wn in wins)
        best = None
        for u0 in range(140, 260, 4):
            u0N = u0 * (P36 // 100)
            e2 = e2_cache[u0]
            for ut in range(50, 160, 5):
                utN = ut * (P36 // 100)
                e2t = e2t_cache[ut]
                ok, M4Hi = chi12_scaled_m4_check_and_hi36(k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
                if not ok:
                    continue
                errS = chi12_err_simp_hi36(M4Hi, bN, hN)
                if best is None or errS < best[0]:
                    best = (errS, u0, ut, e2, e2t)
        assert best is not None, f"No valid (u0, ut) at k={k}"
        errS, u0, ut, e2, e2t = best
        errR = chi12_err_right_hi36(k, bN, cNum, cDen, xBLoN, e05BHiN, eNegxBHiN)
        assert errS < sLo
        mL, mH = sLo - errS, sHi + errS + errR
        print(f"  chi12 k={k:2d}: u0={u0:3d} ut={ut:3d} rel={(mH-mL)/mL:.2e} (errS={errS/P36:.2e}, errR={errR/P36:.2e})")
        u0s.append(u0)
        uts.append(ut)
        e2s.append(e2)
        e2ts.append(e2t)
        moms.append((mL, mH))

    nodes_map = {
        9:  [(37, 1), (30, 1), (24, 1), (19, 1), (15, 1), (11, 1), (8, 1), (5, 1), (3, 1), (0, 1)],
        10: [(39, 1), (33, 1), (27, 1), (22, 1), (18, 1), (14, 1), (11, 1), (7, 1), (5, 1), (2, 1), (0, 1)],
        11: [(42, 1), (35, 1), (29, 1), (24, 1), (20, 1), (16, 1), (13, 1), (10, 1), (7, 1), (4, 1), (2, 1), (0, 1)],
        12: [(44, 1), (38, 1), (32, 1), (27, 1), (23, 1), (19, 1), (15, 1), (12, 1), (9, 1), (6, 1), (4, 1), (2, 1), (0, 1)],
    }
    for d, rns in nodes_map.items():
        mr = check_jensen_sign_alt36(d, moms[: d + 1], rns)
        print(f"  VERIFIED chi12 Row-0 d={d:2d} PASS! min_margin={mr:.3e}")

    out_path = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research", "Chi12Row0Deg9To12JensenTheorem.lean")
    lines = [
        "module",
        "",
        "public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge",
        "public import RiemannHypothesis.Research.Chi12P36BandCertEngine",
        "public import RiemannHypothesis.Research.Chi12Row0Deg4To8JensenTheorem",
        "",
        "set_option autoImplicit false",
        "",
        "namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12Row0Deg9To12JensenTheorem",
        "",
        "open MeasureTheory Filter Set Topology",
        "open scoped Classical BigOperators",
        "open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12WindowedDeriv4AndTailBounds",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36WindowNodeAndM4Engine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36BandCertEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12Row0Deg4To8JensenTheorem",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge",
        "",
        "@[expose] public section",
        "",
        "-- ============================================================================",
        "-- SECTION 1: 2-WINDOW `P36` SIMPSON LEAVES FOR `L(s, χ_{+12})` (`k = 0..12, B = 2.70, 2×900`)",
        "-- ============================================================================",
        "",
        "private theorem simpRangeVecSum_pair {N fuel start len : ℕ} {g : ℕ → List ℕ} {vl vr : List ℕ}",
        "    (h0 : (len == 0) = false) (h1 : (len == 1) = false)",
        "    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)",
        "    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :",
        "    simpRangeVecSum N g (fuel + 1) start len = vecAdd vl vr := by",
        "  unfold simpRangeVecSum",
        "  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]",
        "  rw [hl, hr]",
        "",
        "private theorem compositeSimpsonAB_add_adjacent (f : ℝ → ℝ) (A M B : ℝ) (N1 N2 : ℕ)",
        "    (hN1 : 0 < N1) (_hN2 : 0 < N2)",
        "    (hh1 : (M - A) / (2 * (N1 : ℝ)) = (B - A) / (2 * ((N1 + N2 : ℕ) : ℝ)))",
        "    (hh2 : (B - M) / (2 * (N2 : ℝ)) = (B - A) / (2 * ((N1 + N2 : ℕ) : ℝ))) :",
        "    compositeSimpsonAB f A M N1 + compositeSimpsonAB f M B N2 = compositeSimpsonAB f A B (N1 + N2) := by",
        "  unfold compositeSimpsonAB CubicTuranBrascampLiebEngine.compositeSimpson",
        "  dsimp only",
        "  set h := (B - A) / (2 * ((N1 + N2 : ℕ) : ℝ))",
        "  have hM : M = A + 2 * (N1 : ℝ) * h := by",
        "    have hN1R : (0 : ℝ) < (N1 : ℝ) := Nat.cast_pos.mpr hN1",
        "    have h1 : M - A = h * (2 * (N1 : ℝ)) := (div_eq_iff (by positivity)).mp hh1",
        "    linarith",
        "  rw [hh1, hh2, Finset.sum_range_add]",
        "  congr 1",
        "  refine Finset.sum_congr rfl fun j _ => ?_",
        "  have hpt : ∀ c : ℝ, M + (2 * (j : ℝ) + c) * h = A + (2 * ((N1 + j : ℕ) : ℝ) + c) * h := fun c => by",
        "    rw [hM]; push_cast; ring",
        "  have hpt0 : M + 2 * (j : ℝ) * h = A + 2 * ((N1 + j : ℕ) : ℝ) * h := by rw [hM]; push_cast; ring",
        "  rw [hpt0, hpt 1, hpt 2]",
        "",
        f"private def c12d12_bN : ℕ := {bN}",
        f"private def c12d12_halfHN : ℕ := {half_hN}",
        f"private def c12d12_hN : ℕ := {hN}",
        f"private def c12d12_eL : ℕ := {eL}",
        f"private def c12d12_eH : ℕ := {eH}",
        "private theorem c12d12_eH_eq : expPos36_small c12d12_halfHN c12d12_halfHN = (c12d12_eL, c12d12_eH) := rfl",
        "",
    ]

    for wn in wins:
        w = wn["w"]
        eA12L, eA12H = wn["eA12"]
        eA2L, eA2H = wn["eA2"]
        lines.extend([
            f"private def c12d12_aN{w} : ℕ := {wn['aN']}",
            f"private def c12d12_eA12L{w} : ℕ := {eA12L}",
            f"private def c12d12_eA12H{w} : ℕ := {eA12H}",
            f"private def c12d12_eA2L{w} : ℕ := {eA2L}",
            f"private def c12d12_eA2H{w} : ℕ := {eA2H}",
            f"private theorem c12d12_eA12_eq{w} : expPos36_any (c12d12_aN{w} / 2) ((c12d12_aN{w} + 1) / 2) = (c12d12_eA12L{w}, c12d12_eA12H{w}) := rfl",
            f"private theorem c12d12_eA2_eq{w} : expPos36_any (2 * c12d12_aN{w}) (2 * c12d12_aN{w}) = (c12d12_eA2L{w}, c12d12_eA2H{w}) := rfl",
            f"private abbrev c12d12_g{w} : ℕ → List ℕ :=",
            f"  chi12BandPacked36Win 0 13 c12d12_aN{w} c12d12_hN 1 1 c12d12_eA12L{w} c12d12_eA12H{w} c12d12_eA2L{w} c12d12_eA2H{w} c12d12_eL c12d12_eH",
        ])
        for lf in wn["leaves"]:
            idx = lf["leaf_idx"]
            lines.append(
                f"private theorem c12d12_w{w}_L{idx:03d} : simpRangeVecSum {N_win} c12d12_g{w} {lf['fuel']} {lf['start']} {lf['len']} = {format_nat_list(lf['val'])} := rfl"
            )
        # Note: build_tree_term uses :02d formatting — let's format leaf indices cleanly!
        lines.extend([
            f"private def c12d12_sv{w} : List ℕ := {format_nat_list(wn['sumVec'])}",
            "",
        ])

    # Fix leaf naming format to match build_tree_term (`{prefix}_L{idx:02d}`)!
    lines = [ln.replace("_L0", "_L") if "_L0" in ln and "L00" not in ln and len(ln.split("_L")[1].split(" ")[0]) == 3 else ln for ln in lines]
    # Actually let's re-emit cleanly using exact {idx:02d} just like build_tree_term!
    lines_clean = []
    for ln in lines:
        if "private theorem c12d12_w" in ln and "_L" in ln:
            parts = ln.split("_L", 1)
            rest = parts[1]
            num_s, tail = rest.split(" ", 1)
            idx_n = int(num_s)
            ln = f"{parts[0]}_L{idx_n:02d} {tail}"
        lines_clean.append(ln)
    lines = lines_clean
    for wn in wins:
        w = wn["w"]
        lines.extend([
            f"private theorem c12d12_sum_eq{w} : simpRangeVecSum {N_win} c12d12_g{w} {fuel} 0 {2 * N_win + 1} = c12d12_sv{w} :=",
            f"  ({build_tree_term(f'c12d12_w{w}', wn['tree'])}).trans rfl",
        ])

    lines.extend([
        "",
        f"private def c12d12_xBLoN : ℕ := {xBLoN}",
        f"private def c12d12_e05BHiN : ℕ := {e05BHiN}",
        f"private def c12d12_eNegxBHiN : ℕ := {eNegxBHiN}",
        "private theorem c12d12_bVals_eq : (loMul36 PI12_LO36 (expPos36_any (2 * c12d12_bN) (2 * c12d12_bN)).1,",
        "    (expPos36_any (c12d12_bN / 2) ((c12d12_bN + 1) / 2)).2) = (c12d12_xBLoN, c12d12_e05BHiN) := rfl",
        "private theorem c12d12_eNeg_eq : (expNeg36_bracket c12d12_xBLoN (c12d12_xBLoN + 1)).2 = c12d12_eNegxBHiN := rfl",
        f"private def c12d12_u0s : List ℕ := {format_nat_list(u0s)}",
        f"private def c12d12_uts : List ℕ := {format_nat_list(uts)}",
        f"private def c12d12_e2s : List (ℕ × ℕ) := {format_pair_list(e2s)}",
        f"private def c12d12_e2ts : List (ℕ × ℕ) := {format_pair_list(e2ts)}",
        "private theorem c12d12_e2s_eq : expPosList36 c12d12_u0s = c12d12_e2s := rfl",
        "private theorem c12d12_e2ts_eq : expPosList36 c12d12_uts = c12d12_e2ts := rfl",
        f"private def c12d12_moms13 : List (ℕ × ℕ) := {format_pair_list(moms)}",
        "",
        "private def c12d12_sLoK (k : ℕ) : ℕ :=",
        "  (c12d12_sv0.getD k 0 * c12d12_hN) / (3 * P36) + (c12d12_sv1.getD k 0 * c12d12_hN) / (3 * P36)",
        "private def c12d12_sHiK (k : ℕ) : ℕ :=",
        "  (c12d12_sv0.getD (13 + k) 0 * c12d12_hN + (3 * P36 - 1)) / (3 * P36) +",
        "  (c12d12_sv1.getD (13 + k) 0 * c12d12_hN + (3 * P36 - 1)) / (3 * P36)",
        "",
        "private def c12d12_checkK (k : ℕ) : Bool :=",
        "  let u0N := c12d12_u0s.getD k 0 * (P36 / 100)",
        "  let utN := c12d12_uts.getD k 0 * (P36 / 100)",
        "  let e2 := c12d12_e2s.getD k (0, 0)",
        "  let e2t := c12d12_e2ts.getD k (0, 0)",
        "  let errS := chi4ErrSimpHi36 (chi12ScaledM4Hi36 k 1 1 u0N utN e2.1 e2.2 e2t.1 e2t.2) c12d12_bN c12d12_hN",
        "  let errR := chi12ErrRightHi36 k c12d12_bN 1 1 c12d12_xBLoN c12d12_e05BHiN c12d12_eNegxBHiN",
        "  let sLo := c12d12_sLoK k",
        "  let sHi := c12d12_sHiK k",
        "  let m4Ok := chi12ScaledM4Check36 k 1 1 u0N utN e2.1 e2.2 e2t.1 e2t.2",
        "  let rateOk := Nat.blt (P36 / 2 + ceilDiv (2 * k * P36 * P36) c12d12_bN) (2 * c12d12_xBLoN)",
        "  let b := c12d12_moms13.getD k (0, 0)",
        "  m4Ok && rateOk && Nat.blt errS sLo && (b.1 == sLo - errS) && (b.2 == sHi + errS + errR)",
        "",
        "private theorem expPosList36_getD_c12d12 :",
        "    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →",
        "      (expPosList36 xs).getD r (0, 0) =",
        "        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))",
        "  | [], _, hr => absurd hr (Nat.not_lt_zero _)",
        "  | _ :: _, 0, _ => rfl",
        "  | _ :: xs, r + 1, hr => expPosList36_getD_c12d12 xs r (Nat.lt_of_succ_lt_succ hr)",
        "",
    ])
    for k in range(m):
        lines.append(f"private theorem c12d12_chk_{k} : c12d12_checkK {k} = true := rfl")
    lines.extend([
        "",
        "private theorem chi12_moms13_sound : ∀ k : ℕ, k ≤ 12 →",
        "    (((c12d12_moms13.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ∧",
        "    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ≤ (((c12d12_moms13.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := by",
        f"  have hB : ({bCent} / 100 : ℝ) = (c12d12_bN : ℝ) / (P36 : ℝ) := by unfold c12d12_bN P36; norm_num",
        "  have hA : (0 : ℝ) = ((0 : ℕ) : ℝ) / (P36 : ℝ) := by simp",
        f"  have hh_tot : (({bCent} / 100 : ℝ) - 0) / (2 * ({N_tot} : ℝ)) = (c12d12_hN : ℝ) / (P36 : ℝ) := by unfold c12d12_hN P36; norm_num",
        "  have hABn : 0 < c12d12_bN := by unfold c12d12_bN; norm_num",
        "  have hb3 : c12d12_bN ≤ 3 * P36 := by unfold c12d12_bN P36; norm_num",
        "  have heH_s := expPos36_small_sound (wLo := c12d12_halfHN) (wHi := c12d12_halfHN)",
        "    (w := (c12d12_halfHN : ℝ) / (P36 : ℝ)) (by unfold c12d12_halfHN P36; norm_num) le_rfl le_rfl",
        "  rw [c12d12_eH_eq] at heH_s",
    ])
    for wn in wins:
        w, aC = wn["w"], wn["aC"]
        aExpr = "(0 : ℝ)" if aC == 0 else f"({aC} / 100 : ℝ)"
        lines.extend([
            f"  have heA12_s{w} := expPos36_any_sound (xLo := c12d12_aN{w} / 2) (xHi := (c12d12_aN{w} + 1) / 2) (x := {aExpr} / 2)",
            f"    (by unfold c12d12_aN{w} P36; norm_num) (by unfold c12d12_aN{w} P36; norm_num) (by unfold c12d12_aN{w} P36; norm_num)",
            f"  rw [c12d12_eA12_eq{w}] at heA12_s{w}",
            f"  have heA2_s{w} := expPos36_any_sound (xLo := 2 * c12d12_aN{w}) (xHi := 2 * c12d12_aN{w}) (x := 2 * {aExpr})",
            f"    (by unfold c12d12_aN{w} P36; norm_num) (by unfold c12d12_aN{w} P36; norm_num) (by unfold c12d12_aN{w} P36; norm_num)",
            f"  rw [c12d12_eA2_eq{w}] at heA2_s{w}",
        ])
    lines.extend([
        "  obtain ⟨hxB, he05⟩ := Prod.mk.inj c12d12_bVals_eq",
        "  have h1c : ∀ k : ℕ, (fun u : ℝ => (u / (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) ^ (2 * k) * chi12Phi u) =",
        "      fun u => u ^ (2 * k) * chi12Phi u := fun k => by ext u; simp",
        "  have hstep_k : ∀ k : ℕ, k < 13 → c12d12_checkK k = true →",
        "      (((c12d12_moms13.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ∧",
        "      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ≤ (((c12d12_moms13.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk13 hck => by",
        "    unfold c12d12_checkK at hck; dsimp only at hck",
        "    obtain ⟨hck, hb2_b⟩ := bool_and_split hck",
        "    obtain ⟨hck, hb1_b⟩ := bool_and_split hck",
        "    obtain ⟨hck, hsLo_b⟩ := bool_and_split hck",
        "    obtain ⟨hm4_b, hrate_b⟩ := bool_and_split hck",
    ])
    for wn in wins:
        w, aC, bC = wn["w"], wn["aC"], wn["bC"]
        aArg = "0" if aC == 0 else f"{aC} / 100"
        lines.extend([
            f"    have hs{w} := chi12_band_packed_simpson_bracket36 (kStart := 0) (m := 13) (N := {N_win}) (fuel := {fuel})",
            f"      (aN := c12d12_aN{w}) (half_hN := c12d12_halfHN) (cNum := 1) (cDen := 1) (r := k) (A := {aArg}) (B := {bC} / 100)",
            f"      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk13",
            f"      (by unfold c12d12_aN{w} P36; norm_num) (by unfold c12d12_halfHN P36; norm_num)",
            f"      heA12_s{w}.2.1 heA12_s{w}.2.2 heA2_s{w}.2.1 heA2_s{w}.2.2 heH_s.2.1 heH_s.2.2",
            f"    dsimp only at hs{w}; rw [Nat.zero_add, h1c k, show 2 * {N_win} + 1 = {2 * N_win + 1} from rfl, show 2 * c12d12_halfHN = c12d12_hN from rfl, c12d12_sum_eq{w}] at hs{w}",
        ])
    lines.extend([
        f"    have hadd01 := compositeSimpsonAB_add_adjacent (fun u => u ^ (2 * k) * chi12Phi u) 0 (135 / 100) (270 / 100) {N_win} {N_win} (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"    have hsimp_lo : (c12d12_sLoK k : ℝ) / (P36 : ℝ) ≤ compositeSimpsonAB (fun u => u ^ (2 * k) * chi12Phi u) 0 ({bCent} / 100) {N_tot} := by",
        "      unfold c12d12_sLoK; push_cast; rw [add_div]; linarith only [hs0.1, hs1.1, hadd01]",
        f"    have hsimp_hi : compositeSimpsonAB (fun u => u ^ (2 * k) * chi12Phi u) 0 ({bCent} / 100) {N_tot} ≤ (c12d12_sHiK k : ℝ) / (P36 : ℝ) := by",
        "      unfold c12d12_sHiK; push_cast; rw [add_div]; linarith only [hs0.2, hs1.2, hadd01]",
        "    have he2_r : expPos36_any (2 * (c12d12_u0s.getD k 0 * (P36 / 100))) (2 * (c12d12_u0s.getD k 0 * (P36 / 100))) =",
        "        ((c12d12_e2s.getD k (0, 0)).1, (c12d12_e2s.getD k (0, 0)).2) := by",
        "      rw [Prod.mk.eta, ← c12d12_e2s_eq]; exact (expPosList36_getD_c12d12 c12d12_u0s k hk13).symm",
        "    have he2t_r : expPos36_any (2 * (c12d12_uts.getD k 0 * (P36 / 100))) (2 * (c12d12_uts.getD k 0 * (P36 / 100))) =",
        "        ((c12d12_e2ts.getD k (0, 0)).1, (c12d12_e2ts.getD k (0, 0)).2) := by",
        "      rw [Prod.mk.eta, ← c12d12_e2ts_eq]; exact (expPosList36_getD_c12d12 c12d12_uts k hk13).symm",
        f"    have hM4 := chi12_scaled_M4_simpson_err_sound (k := k) (N := {N_tot}) (aN := 0) (bN := c12d12_bN) (hN := c12d12_hN)",
        f"      (cNum := 1) (cDen := 1) (A := 0) (B := {bCent} / 100) (by norm_num) hm4_b he2_r he2t_r hA hB hABn.le hh_tot",
        "    dsimp only at hM4; rw [Nat.sub_zero, h1c k] at hM4",
        f"    have htails := chi12_scaled_window_tails_nat36 (k := k) (aN := 0) (bN := c12d12_bN) (cNum := 1) (cDen := 1)",
        f"      (A := 0) (B := {bCent} / 100) (by norm_num) (by norm_num) hABn hb3 (by linarith)",
        "      hA hB (by rw [hxB]; exact Nat.le_of_ble_eq_true hrate_b)",
        "    dsimp only at htails; rw [hxB, he05, c12d12_eNeg_eq, h1c k] at htails",
        "    have hleft0 : chi12ErrLeftHi36 k 0 1 1 = 0 := rfl",
        "    rw [hleft0, Nat.cast_zero, zero_div] at htails",
        "    have hs_abs := abs_le.mp hM4",
        "    have hlt := Nat.le_of_ble_eq_true hsLo_b",
        "    have hb1 := eq_of_beq hb1_b; have hb2 := eq_of_beq hb2_b",
        "    rw [htails.1, hb1, hb2]",
        "    constructor",
        "    · rw [Nat.cast_sub (Nat.le_of_succ_le hlt), sub_div]; linarith [hsimp_lo, hs_abs.1, htails.2.1, htails.2.2.2.1]",
        "    · rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; linarith [hsimp_hi, hs_abs.2, htails.2.2.1, htails.2.2.2.2]",
        "  intro k hk",
        "  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'",
    ])
    for k in range(m):
        lines.append(f"  · exact hstep_k {k} (by norm_num) c12d12_chk_{k}")
    lines.extend([
        "  · exfalso; linarith",
        "",
        "-- ============================================================================",
        "-- SECTION 2 (`GRH21-B.3`): UNCONDITIONAL ROW-0 DEGREES `d = 9, 10, 11, 12` FOR `χ_{+12}`",
        "-- ============================================================================",
        "",
        "private theorem c12d12_moms_take_sound (d : ℕ) (hd : d ≤ 12) :",
        "    ∀ k : ℕ, k ≤ d →",
        "      ((((c12d12_moms13.take (d + 1)).getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤",
        "        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ∧",
        "      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ≤",
        "        ((((c12d12_moms13.take (d + 1)).getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk => by",
        "  have htake : (c12d12_moms13.take (d + 1)).getD k (0, 0) = c12d12_moms13.getD k (0, 0) := by",
        "    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_of_le hk, ↓reduceIte]",
        "  rw [htake]; exact chi12_moms13_sound k (hk.trans hd)",
        "",
    ])
    names = {9: "Nonic", 10: "Decic", 11: "Undecic", 12: "Dodecic"}
    for d in [9, 10, 11, 12]:
        lines.extend([
            f"/-- **`GRH21-B` (Unconditional Row-0 Degree-{d} {names[d]} Jensen Hyperbolicity for `L(s, χ_{{+12}})`):** -/",
            f"theorem chi12_deg{d}_jensen_hyperbolic_row0 :",
            f"    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) {d} 0) :=",
            "  jensenPoly_row0_hyperbolic_of_signAlt36",
            "    (M := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u)",
            f"    (moms := c12d12_moms13.take {d + 1}) (rNodes := {format_pair_list(nodes_map[d])})",
            f"    (fun _ _ => rfl) (c12d12_moms_take_sound {d} (by norm_num)) rfl",
            "",
        ])
    lines.extend([
        "/-- **`GRH21-B.3` CAPSTONE (Unconditional Row-0 Degrees `1 ≤ d ≤ 12` Jensen Hyperbolicity for `L(s, χ_{+12})`):** -/",
        "theorem chi12_all_deg_le_12_jensen_hyperbolic_row0 :",
        "    ∀ d : ℕ, 1 ≤ d → d ≤ 12 →",
        "      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d 0) := by",
        "  intro d hd1 hd12",
        "  by_cases h8 : d ≤ 8",
        "  · exact chi12_all_deg_le_8_jensen_hyperbolic_row0 d hd1 h8",
        "  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d'",
        "    all_goals first | exact chi12_deg9_jensen_hyperbolic_row0 | exact chi12_deg10_jensen_hyperbolic_row0 | exact chi12_deg11_jensen_hyperbolic_row0 | exact chi12_deg12_jensen_hyperbolic_row0 | (exfalso; linarith)",
        "",
        "end",
        "",
        "#print axioms chi12_deg9_jensen_hyperbolic_row0",
        "#print axioms chi12_deg10_jensen_hyperbolic_row0",
        "#print axioms chi12_deg11_jensen_hyperbolic_row0",
        "#print axioms chi12_deg12_jensen_hyperbolic_row0",
        "#print axioms chi12_all_deg_le_12_jensen_hyperbolic_row0",
        "",
        "end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12Row0Deg9To12JensenTheorem",
        "",
    ])
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"  Wrote {out_path} ({len(lines)} lines)")


def main():
    build_xi_deg9_to_12()
    build_chi4_deg9_to_12()
    build_chi12_deg9_to_12()


if __name__ == "__main__":
    main()
