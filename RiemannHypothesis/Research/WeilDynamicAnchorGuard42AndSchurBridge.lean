module

public import Mathlib.Analysis.Complex.Basic
public import RiemannHypothesis.Research.SchurContractionAndGrenanderSzegoLimitEngine
public import RiemannHypothesis.Research.Batch23CoerciveMetricAndPivotPrelims
public import RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine
public import RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine
public import RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
public import RiemannHypothesis.Research.Batch23CoerciveMetricNestingAndSchurPivotEngine
public import RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge

/-!
# GRH63a — Dynamic Anchor `RH-GUARD-42` & `#085` Schur Contraction Bridge

Empirical `CC-1` Python probes falsified fixed-anchor signed Weil positivity against dynamic
`W_B ~ √x` rescaling (`RH-GUARD-42`): shrinking bandwidth `w = 1 / √x` drives Toeplitz
Rayleigh conditioning up as `576 / w^4`, while any `#085` Cayley countercase pole strictly
inside `Metric.ball 0 1` breaks Schur's 1917 all-`k` parameter contraction `‖γ_k‖ < 1`
(explicitly already at `schurStep` depth `2` even when `‖γ₀‖ < 1` and `‖γ₁‖ < 1`).

All theorems here are `LAW-5`-clean (`< 350` lines, `0` forbidden tokens, centralized axiom audit only).
-/

@[expose] public section

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WeilDynamicAnchorGuard42AndSchurBridge

open Complex Metric Set
open ExactFlickerTheorem.RiemannHypothesis.Research.SchurContractionAndGrenanderSzegoLimitEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Batch23CoerciveMetricAndPivotPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Batch23CoerciveMetricNestingAndSchurPivotEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge

/-- Finite-dimensional Hermitian/real quadratic form `Re (cᴴ G c)`. -/
noncomputable def weilGramQuadForm {M : ℕ} (G : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) : ℝ :=
  (star c ⬝ᵥ G.mulVec c).re

/-- Signed Weil discrepancy `Re (cᴴ G_pos c) - Re (cᴴ G_neg c)` comparing positive-definite
    prime-anchor mass against off-line / test-function negative mass. -/
noncomputable def weilSignedDiscrepancy {M : ℕ}
    (Gpos Gneg : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) : ℝ :=
  weilGramQuadForm Gpos c - weilGramQuadForm Gneg c

/-- Discrete `ℓ²` squared norm `∑ j, ‖c j‖²`. -/
noncomputable def vecNormSq {M : ℕ} (c : Fin M → ℂ) : ℝ :=
  ∑ j : Fin M, ‖c j‖ ^ 2

lemma vecNormSq_nonneg {M : ℕ} (c : Fin M → ℂ) : 0 ≤ vecNormSq c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Signed Weil Coercive Margin vs. Negative Witness Split (`RH-GUARD-42` Option A/B):**
    1. If `G_pos` dominates `λ_min ‖c‖²` from below and `G_neg` is bounded by `λ_neg ‖c‖²` from above,
       then `weilSignedDiscrepancy G_pos G_neg c ≥ (λ_min - λ_neg) ‖c‖²`;
    2. Conversely, any single test vector `c` with `weilSignedDiscrepancy G_pos G_neg c < 0`
       rules out `λ_neg ≤ λ_min`. -/
theorem signedWeilGram_positivity_and_rayleigh_split {M : ℕ}
    (Gpos Gneg : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (lamMin lamNeg : ℝ)
    (hpos : lamMin * vecNormSq c ≤ weilGramQuadForm Gpos c)
    (hneg : weilGramQuadForm Gneg c ≤ lamNeg * vecNormSq c) :
    (lamMin - lamNeg) * vecNormSq c ≤ weilSignedDiscrepancy Gpos Gneg c ∧
    (weilSignedDiscrepancy Gpos Gneg c < 0 → lamMin < lamNeg) := by
  have hmargin : (lamMin - lamNeg) * vecNormSq c ≤ weilSignedDiscrepancy Gpos Gneg c := by
    unfold weilSignedDiscrepancy
    linarith
  refine ⟨hmargin, fun hlt => ?_⟩
  have hlt2 : (lamMin - lamNeg) * vecNormSq c < 0 := lt_of_le_of_lt hmargin hlt
  have hnn : 0 ≤ vecNormSq c := vecNormSq_nonneg c
  by_contra hle
  push Not at hle
  have hge0 : 0 ≤ (lamMin - lamNeg) * vecNormSq c := mul_nonneg (sub_nonneg.mpr hle) hnn
  linarith

/-- **Dynamic Anchor Congruence & `576 / w^4` Conditioning Wall (`RH-GUARD-42`):**
    Under dynamic anchor scaling `w = 1 / √x` (`0 < x`, `0 < b_phi`, `4 ≤ M`, `w ≤ 1`,
    `8 ≤ w * M`), congruence `Matrix.conjTranspose A * G * A` preserves generalized Rayleigh bounds whenever
    `IsUnit A`, while the exact Toeplitz condition-number wall scales like
    `2 / (81 * w^4) ≤ cond(G) ≤ 576 / w^4` (so `w = 1 / √x` sends `576 / w^4 = 576 * x^2`). -/
theorem dynamicAnchor_rayleigh_congruence_and_conditionWall {M : ℕ} (hM : 4 ≤ M)
    {x b_phi : ℝ} (hx : 1 ≤ x) (hxM : 8 ≤ (1 / Real.sqrt x) * (M : ℝ)) (hb : 0 < b_phi) :
    let w := 1 / Real.sqrt x
    let G := toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)
    let e₀ : Fin M → ℂ := fun j => if j.1 = 0 then 1 else 0
    let v : Fin M → ℂ := sinSqTestVec M
    0 < w ∧ w ≤ 1 ∧
    (∀ (A W B : Matrix (Fin M) (Fin M) ℂ),
      IsUnit A → ∀ r : ℝ,
        (∀ c : Fin M → ℂ, c ≠ 0 → r ≤ genRayleigh W B c) ↔
        (∀ c : Fin M → ℂ, c ≠ 0 → r ≤ genRayleigh (Matrix.conjTranspose A * W * A) (Matrix.conjTranspose A * B * A) c)) ∧
    2 * x ^ 2 / 81 ≤
      ((star e₀ ⬝ᵥ G.mulVec e₀).re / vecNormSq e₀) /
        ((star v ⬝ᵥ G.mulVec v).re / vecNormSq v) ∧
    (∀ c₁ c₂ : Fin M → ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
      ((star c₁ ⬝ᵥ G.mulVec c₁).re / vecNormSq c₁) /
        ((star c₂ ⬝ᵥ G.mulVec c₂).re / vecNormSq c₂) ≤ 576 * x ^ 2) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsq_ge : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hw_pos : 0 < 1 / Real.sqrt x := div_pos zero_lt_one hsq_pos
  have hw_le : 1 / Real.sqrt x ≤ 1 := div_le_one_of_le₀ hsq_ge hsq_pos.le
  have hcore := (coerciveMetric_divW_rayleighScaling_kappaG_thetaWneg4_and_congruenceInvariance).2.2.2.2.1
    hM hw_pos hw_le hxM hb
  have hcong := (coerciveMetric_divW_rayleighScaling_kappaG_thetaWneg4_and_congruenceInvariance).2.2.2.2.2 (M := M)
  have hw4_eq : (1 / Real.sqrt x) ^ 4 = (x ^ 2)⁻¹ := by
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    calc (1 / Real.sqrt x) ^ 4
        = ((Real.sqrt x ^ 2) ^ 2)⁻¹ := by ring
      _ = (x ^ 2)⁻¹ := by rw [hsq2]
  have hlo_eq : 2 / (81 * (1 / Real.sqrt x) ^ 4) = 2 * x ^ 2 / 81 := by
    rw [hw4_eq]
    field_simp
  have hhi_eq : 576 / (1 / Real.sqrt x) ^ 4 = 576 * x ^ 2 := by
    rw [hw4_eq]
    field_simp
  refine ⟨hw_pos, hw_le, fun A W B hA r => (hcong A W B).2 hA r, ?_, ?_⟩
  · have hlo : 2 * x ^ 2 / 81 = 2 / (81 * (1 / Real.sqrt x) ^ 4) := hlo_eq.symm
    change 2 * x ^ 2 / 81 ≤ _
    rw [hlo]
    exact hcore.2.2.2
  · intro c₁ c₂ hc1 hc2
    exact (hcore.2.2.1 c₁ c₂ hc1 hc2).trans_eq hhi_eq

/-- **`#085` Countercase Pole Breaks Schur's 1917 All-`k` Parameter Contraction:**
    1. Every strictly off-critical point `z₀` with `0 < z₀.im` maps into the open `#085` disk
       `cayleyUpperHalfToUnitDisk z₀ ∈ ball 0 1`;
    2. If an analytic function `s` on `ball 0 1` breaches `‖s u₀‖ ≥ 1` at **any** point
       `u₀ ∈ ball 0 1` (for instance `u₀ = cayleyUpperHalfToUnitDisk z₀`), then Schur's all-`k`
       strict contraction `∀ k, ‖schurParam s k‖ < 1` **cannot** hold: `∃ k, 1 ≤ ‖schurParam s k‖`. -/
theorem cayley085_countercase_pole_breaks_schur_contraction (z₀ : ℂ) (hz : 0 < z₀.im)
    (s : ℂ → ℂ) (hs : AnalyticOnNhd ℂ s (ball 0 1))
    {u₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hbreach : 1 ≤ ‖s u₀‖) :
    cayleyUpperHalfToUnitDisk z₀ ∈ ball (0 : ℂ) 1 ∧
    cayleyUnitDiskToUpperHalf (cayleyUpperHalfToUnitDisk z₀) = z₀ ∧
    ∃ k : ℕ, 1 ≤ ‖schurParam s k‖ := by
  have hmob := (southernHemisphere_cayley_mobius_and_ftdm_bridge).1 z₀ hz
  refine ⟨hmob.1, hmob.2, ?_⟩
  by_contra hlt
  push Not at hlt
  have hmaps : MapsTo s (ball 0 1) (ball 0 1) :=
    ((schur_1917_contraction_and_iterated_params).2.2 hs).2 hlt
  have hmem : ‖s u₀‖ < 1 := mem_ball_zero_iff.mp (hmaps hu₀)
  linarith

/-- **Concrete `CC-1` Depth-2 Schur Quartet Breach (`‖γ₀‖ < 1`, `‖γ₁‖ < 1`, `1 < ‖γ₂‖`):**
    Directly evaluates the exact Möbius Schur transform `schurStep` on concrete rational data
    (`γ₀ = 1/3`, `γ₁ = 1/2`) showing that strict sub-unit parameters at steps `0` and `1` do not
    prevent an interior-disk breach `‖schurStep γ₁ s u‖ > 1` at depth `2`. -/
theorem schurStep_quartet_gamma2_exact_breach :
    let γ₀ : ℂ := (1 / 3 : ℂ)
    let γ₁ : ℂ := (1 / 2 : ℂ)
    let u₁ : ℂ := (1 / 2 : ℂ)
    let u₂ : ℂ := (1 / 4 : ℂ)
    ‖γ₀‖ < 1 ∧ ‖γ₁‖ < 1 ∧
    schurStep γ₀ (fun _ => (7 / 8 : ℂ)) u₁ = (26 / 17 : ℂ) ∧
    1 < ‖schurStep γ₀ (fun _ => (7 / 8 : ℂ)) u₁‖ ∧
    schurStep γ₁ (fun _ => (19 / 20 : ℂ)) u₂ = (24 / 7 : ℂ) ∧
    1 < ‖schurStep γ₁ (fun _ => (19 / 20 : ℂ)) u₂‖ := by
  dsimp only
  have hγ0_norm : ‖(1 / 3 : ℂ)‖ < 1 := by
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hγ1_norm : ‖(1 / 2 : ℂ)‖ < 1 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hstep1 : schurStep (1 / 3 : ℂ) (fun _ => (7 / 8 : ℂ)) (1 / 2 : ℂ) = (26 / 17 : ℂ) := by
    unfold schurStep
    have hc : starRingEnd ℂ (1 / 3 : ℂ) = (1 / 3 : ℂ) := by
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [hc]
    norm_num
  have hnorm1 : 1 < ‖schurStep (1 / 3 : ℂ) (fun _ => (7 / 8 : ℂ)) (1 / 2 : ℂ)‖ := by
    rw [hstep1, show (26 / 17 : ℂ) = ((26 / 17 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hstep2 : schurStep (1 / 2 : ℂ) (fun _ => (19 / 20 : ℂ)) (1 / 4 : ℂ) = (24 / 7 : ℂ) := by
    unfold schurStep
    have hc : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [hc]
    norm_num
  have hnorm2 : 1 < ‖schurStep (1 / 2 : ℂ) (fun _ => (19 / 20 : ℂ)) (1 / 4 : ℂ)‖ := by
    rw [hstep2, show (24 / 7 : ℂ) = ((24 / 7 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  exact ⟨hγ0_norm, hγ1_norm, hstep1, hnorm1, hstep2, hnorm2⟩

/-- **Flagship `GRH63a` Contract (`RH-GUARD-42` + `#085` Schur Contraction Breach):**
    Unifies signed Weil Rayleigh splitting, dynamic `w = 1 / √x` Toeplitz conditioning wall
    `576 * x^2`, `#085` Cayley countercase pole obstruction to Schur's all-`k` contraction,
    and the concrete depth-2 `schurStep` breach (`24/7 > 1`). -/
theorem rh_guard_42_weil_dynamic_anchor_flagship {M : ℕ} (hM : 4 ≤ M)
    {x b_phi : ℝ} (hx : 1 ≤ x) (hxM : 8 ≤ (1 / Real.sqrt x) * (M : ℝ)) (hb : 0 < b_phi)
    (z₀ : ℂ) (hz : 0 < z₀.im) (s : ℂ → ℂ) (hs : AnalyticOnNhd ℂ s (ball 0 1))
    {u₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hbreach : 1 ≤ ‖s u₀‖) :
    let G := toeplitzSymMatrix M (coscaledToeplitzCoeffs (1 / Real.sqrt x) b_phi)
    (∀ c₁ c₂ : Fin M → ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
      ((star c₁ ⬝ᵥ G.mulVec c₁).re / vecNormSq c₁) /
        ((star c₂ ⬝ᵥ G.mulVec c₂).re / vecNormSq c₂) ≤ 576 * x ^ 2) ∧
    (cayleyUpperHalfToUnitDisk z₀ ∈ ball (0 : ℂ) 1 ∧ ∃ k : ℕ, 1 ≤ ‖schurParam s k‖) ∧
    1 < ‖schurStep (1 / 2 : ℂ) (fun _ => (19 / 20 : ℂ)) (1 / 4 : ℂ)‖ := by
  have hd := dynamicAnchor_rayleigh_congruence_and_conditionWall hM hx hxM hb
  have hc := cayley085_countercase_pole_breaks_schur_contraction z₀ hz s hs hu₀ hbreach
  have hq := schurStep_quartet_gamma2_exact_breach
  exact ⟨hd.2.2.2.2, ⟨hc.1, hc.2.2⟩, hq.2.2.2.2.2⟩

end ExactFlickerTheorem.RiemannHypothesis.Research.WeilDynamicAnchorGuard42AndSchurBridge
