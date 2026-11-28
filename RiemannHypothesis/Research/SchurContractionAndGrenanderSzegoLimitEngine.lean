module

public import RiemannHypothesis.Research.PickNevanlinnaAndCaratheodoryBridge
public import RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine
public import RiemannHypothesis.Research.GrenanderSzegoAsymptoticLimitEngine
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SchurContractionAndGrenanderSzegoLimitEngine

open Complex MeasureTheory Filter Set Topology Metric Matrix
open scoped Classical BigOperators ComplexOrder NNReal ENNReal
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanPointwiseSplit
open ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanLaguerreWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AtomicMeasureWeilDecayAndAdaptiveSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PickNevanlinnaAndCaratheodoryBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GrenanderSzegoAsymptoticLimitEngine

@[expose] public section

/-!
# `GRH60a` Part 2 — Schur Contraction (`1917`), `900`-Bisected Li / `GRH23` Pick Weld & Grenander–Szegő Limit

1. **Schur's Recursive Contraction Algorithm (`1917`) & `#085` `900`-Bisected Li / `GRH23` Pick Weld:**
   Defines `schurStep γ s u`, `schurStepInv γ s₁ u`, analytic extension `schurStepExt γ s`,
   iterated Schur parameters `schurParam s k`, and rational approximants `schurApprox`.
   Proves Schwarz/Möbius invariance, iterated contraction characterization (`‖γ_k‖ ≤ 1`),
   and explicit wiring to `GRH23` `schurPickKernel` PSD and `GRH6`/`GRH2b2`/`GRH34` `900`-bisected Li.
2. **Asymptotic Grenander–Szegő Limit (`λ_min(T_N(f)) → inf f`) & Unified `RH-GUARD-30`/`31`/`36` Obstruction:**
   Upgrades `GRH54b`'s Rayleigh sandwich with modulated Dirichlet kernel test vectors `v_N(j) = exp(-I j θ₁)`
   to prove `Tendsto (toeplitzRayleighInf f) atTop (𝓝 (sInf (f '' Icc (-π) π)))`, unified with
   `RH-GUARD-30` atomic-measure kernel collapse, `RH-GUARD-31` `O(M^{-5})` co-scaled decay, and
   `RH-GUARD-36` constant-`κ` diagonal-scaling collapse.
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS
-- ============================================================================

/-- Schur's 1917 contraction step `(s u - γ) / (u * (1 - star γ * s u))`. -/
noncomputable def schurStep (γ : ℂ) (s : ℂ → ℂ) (u : ℂ) : ℂ :=
  (s u - γ) / (u * (1 - starRingEnd ℂ γ * s u))

/-- Forward Möbius inverse `(γ + u * s₁ u) / (1 + star γ * u * s₁ u)`. -/
noncomputable def schurStepInv (γ : ℂ) (s₁ : ℂ → ℂ) (u : ℂ) : ℂ :=
  (γ + u * s₁ u) / (1 + starRingEnd ℂ γ * u * s₁ u)

/-- Analytic continuation of `schurStep γ s` across `u = 0` via Mathlib's `dslope`. -/
noncomputable def schurStepExt (γ : ℂ) (s : ℂ → ℂ) (u : ℂ) : ℂ :=
  dslope (fun z => (s z - γ) / (1 - starRingEnd ℂ γ * s z)) 0 u

/-- Iterated Schur functions `s_k` (`s_0 = s`, `s_{k+1} = schurStepExt (s_k 0) s_k`). -/
noncomputable def schurIter (s : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => s
  | k + 1 => schurStepExt (schurIter s k 0) (schurIter s k)

/-- `k`-th Schur parameter `γ_k = s_k(0)`. -/
noncomputable def schurParam (s : ℂ → ℂ) (k : ℕ) : ℂ :=
  schurIter s k 0

/-- `n`-th truncated Schur rational approximant built by iterating `schurStepInv` from `0`. -/
noncomputable def schurApprox (γ : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | n + 1 => schurStepInv (γ 0) (schurApprox (fun k => γ (k + 1)) n)

-- ============================================================================
-- SECTION 2 (`GRH60a.4`): SCHUR CONTRACTION, PICK PSD & 900-BISECTED LI WELD
-- ============================================================================

private lemma schur_mobius_normSq_diff (γ w : ℂ) :
    (1 - Complex.normSq γ) * (1 - Complex.normSq w) =
      Complex.normSq (1 - starRingEnd ℂ γ * w) - Complex.normSq (w - γ) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma schur_inv_mobius_normSq_diff (γ ζ : ℂ) :
    (1 - Complex.normSq γ) * (1 - Complex.normSq ζ) =
      Complex.normSq (1 + starRingEnd ℂ γ * ζ) - Complex.normSq (γ + ζ) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma normSq_lt_one_iff {z : ℂ} : Complex.normSq z < 1 ↔ ‖z‖ < 1 := by
  rw [Complex.normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg z]

private lemma normSq_le_one_iff {z : ℂ} : Complex.normSq z ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg z]

private lemma one_sub_conj_mul_ne_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    1 - starRingEnd ℂ a * b ≠ 0 ∧ 1 + starRingEnd ℂ a * b ≠ 0 := by
  have hprod : ‖starRingEnd ℂ a * b‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    rcases eq_or_lt_of_le hb with hb1 | hb1
    · rw [hb1, mul_one]; exact ha
    · nlinarith [norm_nonneg a, norm_nonneg b]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have : starRingEnd ℂ a * b = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hprod; exact lt_irrefl 1 hprod
  · have : starRingEnd ℂ a * b = -1 := eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg, norm_one] at hprod; exact lt_irrefl 1 hprod

private lemma schurStepInv_mapsTo_ball {γ : ℂ} (hγ : ‖γ‖ < 1) {s₁ : ℂ → ℂ}
    (hs₁ : MapsTo s₁ (ball 0 1) (closedBall 0 1)) :
    MapsTo (schurStepInv γ s₁) (ball 0 1) (ball 0 1) := by
  intro u hu
  have hζ_lt : ‖u * s₁ u‖ < 1 := by
    rw [norm_mul]
    calc ‖u‖ * ‖s₁ u‖ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hs₁ hu)) (norm_nonneg u)
      _ < 1 := by linarith [mem_ball_zero_iff.mp hu]
  have hden : 1 + starRingEnd ℂ γ * (u * s₁ u) ≠ 0 := (one_sub_conj_mul_ne_zero hγ hζ_lt.le).2
  have hpos1 : 0 < 1 - Complex.normSq γ := sub_pos.mpr (normSq_lt_one_iff.mpr hγ)
  have hpos2 : 0 < 1 - Complex.normSq (u * s₁ u) := sub_pos.mpr (normSq_lt_one_iff.mpr hζ_lt)
  have hns_pos : 0 < Complex.normSq (1 + starRingEnd ℂ γ * (u * s₁ u)) := Complex.normSq_pos.mpr hden
  have hns_lt : Complex.normSq (schurStepInv γ s₁ u) < 1 := by
    unfold schurStepInv
    rw [show 1 + starRingEnd ℂ γ * u * s₁ u = 1 + starRingEnd ℂ γ * (u * s₁ u) by ring, map_div₀, div_lt_one hns_pos]
    linarith [schur_inv_mobius_normSq_diff γ (u * s₁ u), mul_pos hpos1 hpos2]
  exact mem_ball_zero_iff.mpr (normSq_lt_one_iff.mp hns_lt)

private lemma schurStepExt_analytic_and_mapsTo {γ : ℂ} (hγ : ‖γ‖ < 1) {s : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (ball 0 1)) (hs0 : s 0 = γ)
    (hmap : MapsTo s (ball 0 1) (closedBall 0 1)) :
    AnalyticOnNhd ℂ (schurStepExt γ s) (ball 0 1) ∧
    MapsTo (schurStepExt γ s) (ball 0 1) (closedBall 0 1) ∧
    MapsTo (schurStep γ s) (ball 0 1) (closedBall 0 1) ∧
    (∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → schurStepExt γ s u = schurStep γ s u) ∧
    (schurStepExt γ s 0 = deriv s 0 / (1 - starRingEnd ℂ γ * γ)) := by
  let Φ : ℂ → ℂ := fun u => (s u - γ) / (1 - starRingEnd ℂ γ * s u)
  have hden : ∀ u ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ γ * s u ≠ 0 := fun u hu =>
    (one_sub_conj_mul_ne_zero hγ (mem_closedBall_zero_iff.mp (hmap hu))).1
  have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1) :=
    ((hs.differentiableOn.sub_const γ).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hs.differentiableOn)) hden)
  have hΦ0 : Φ 0 = 0 := by dsimp only [Φ]; rw [hs0, sub_self, zero_div]
  have hΦ_map : MapsTo Φ (ball 0 1) (closedBall 0 1) := fun u hu => by
    have hns_nn : 0 ≤ 1 - Complex.normSq (s u) :=
      sub_nonneg.mpr (normSq_le_one_iff.mpr (mem_closedBall_zero_iff.mp (hmap hu)))
    have hγ_pos : 0 < 1 - Complex.normSq γ := sub_pos.mpr (normSq_lt_one_iff.mpr hγ)
    have hden_pos : 0 < Complex.normSq (1 - starRingEnd ℂ γ * s u) := Complex.normSq_pos.mpr (hden u hu)
    have hle : Complex.normSq (Φ u) ≤ 1 := by
      dsimp only [Φ]; rw [map_div₀, div_le_one hden_pos]
      linarith [schur_mobius_normSq_diff γ (s u), mul_nonneg hγ_pos.le hns_nn]
    exact mem_closedBall_zero_iff.mpr (normSq_le_one_iff.mp hle)
  have hΦ_le : ∀ u ∈ ball (0 : ℂ) 1, ‖Φ u‖ ≤ ‖u‖ := fun u hu =>
    Complex.norm_le_norm_of_mapsTo_ball hΦ_diff hΦ_map hΦ0 (mem_ball_zero_iff.mp hu)
  have hd_diff : DifferentiableOn ℂ (schurStepExt γ s) (ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 zero_lt_one)).mpr hΦ_diff
  have hne_eq : ∀ u : ℂ, u ≠ 0 → schurStepExt γ s u = schurStep γ s u := fun u hu => by
    unfold schurStepExt schurStep
    change dslope Φ 0 u = _
    rw [dslope_of_ne _ hu, slope_def_module, sub_zero, hΦ0, sub_zero, smul_eq_mul]
    dsimp only [Φ]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hstep_le : ∀ u ∈ ball (0 : ℂ) 1, ‖schurStep γ s u‖ ≤ 1 := fun u hu => by
    by_cases hu0 : u = 0
    · subst hu0; unfold schurStep; simp
    · have heq : schurStep γ s u = u⁻¹ * Φ u := by
        rw [← hne_eq u hu0]; unfold schurStepExt
        change dslope Φ 0 u = _
        rw [dslope_of_ne _ hu0, slope_def_module, sub_zero, hΦ0, sub_zero, smul_eq_mul]
      rw [heq, norm_mul, norm_inv, ← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr hu0)]
      exact hΦ_le u hu
  have hderiv0 : schurStepExt γ s 0 = deriv s 0 / (1 - starRingEnd ℂ γ * γ) := by
    unfold schurStepExt; rw [dslope_same]
    have hs_d := (hs.differentiableOn.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one)).hasDerivAt
    have hden_d : HasDerivAt (fun z => 1 - starRingEnd ℂ γ * s z) (0 - (0 * s 0 + starRingEnd ℂ γ * deriv s 0)) 0 :=
      (hasDerivAt_const 0 (1 : ℂ)).fun_sub ((hasDerivAt_const 0 (starRingEnd ℂ γ)).fun_mul hs_d)
    have hden0 : 1 - starRingEnd ℂ γ * γ ≠ 0 := (one_sub_conj_mul_ne_zero hγ hγ.le).1
    have hq := (hs_d.fun_sub (hasDerivAt_const 0 γ)).fun_div hden_d (by simpa [hs0] using hden0)
    have hderiv_raw := hq.deriv
    simp only [hs0, sub_self, zero_mul, sub_zero] at hderiv_raw
    rw [hderiv_raw, sq, mul_div_mul_right _ _ hden0]
  have hext_map : MapsTo (schurStepExt γ s) (ball 0 1) (closedBall 0 1) := fun u hu => by
    by_cases hu0 : u = 0
    · subst hu0
      have hd_deriv := Complex.norm_deriv_le_one_of_mapsTo_ball hΦ_diff
        (by simpa [hΦ0] using hΦ_map) zero_lt_one
      rw [mem_closedBall_zero_iff, show schurStepExt γ s 0 = deriv Φ 0 from dslope_same Φ 0]
      simpa [hΦ0] using hd_deriv
    · rw [mem_closedBall_zero_iff, hne_eq u hu0]; exact hstep_le u hu
  exact ⟨hd_diff.analyticOnNhd isOpen_ball, hext_map, fun u hu => mem_closedBall_zero_iff.mpr (hstep_le u hu),
    fun u _ hu0 => hne_eq u hu0, hderiv0⟩

private lemma schurStep_converse_mapsTo_ball {γ : ℂ} (hγ : ‖γ‖ < 1) {s : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (ball 0 1)) (hs0 : s 0 = γ)
    (hstep : MapsTo (schurStep γ s) (ball 0 1) (closedBall 0 1)) :
    MapsTo s (ball 0 1) (ball 0 1) := by
  let U : Set ℂ := ball (0 : ℂ) 1 ∩ s ⁻¹' ball (0 : ℂ) 1
  have hU_open : IsOpen U := hs.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hcl_sub : closure U ∩ ball (0 : ℂ) 1 ⊆ U := by
    intro u ⟨hu_cl, hu_ball⟩
    have hu_le : ‖s u‖ ≤ 1 := by
      have hmem : closure (s '' U) ⊆ closedBall (0 : ℂ) 1 :=
        isClosed_closedBall.closure_subset_iff.mpr (fun _ ⟨v, hv, heq⟩ => heq ▸ ball_subset_closedBall hv.2)
      exact mem_closedBall_zero_iff.mp (hmem (mem_closure_image (hs u hu_ball).continuousAt hu_cl))
    by_cases hu0 : u = 0
    · exact ⟨hu_ball, by rw [mem_preimage, mem_ball_zero_iff, hu0, hs0]; exact hγ⟩
    · have hden : 1 - starRingEnd ℂ γ * s u ≠ 0 := (one_sub_conj_mul_ne_zero hγ hu_le).1
      have h1γ : 1 - starRingEnd ℂ γ * γ ≠ 0 := (one_sub_conj_mul_ne_zero hγ hγ.le).1
      have hrec : s u = schurStepInv γ (schurStep γ s) u := by
        unfold schurStepInv schurStep
        have hud : u * (1 - starRingEnd ℂ γ * s u) ≠ 0 := mul_ne_zero hu0 hden
        have hnum : γ + u * ((s u - γ) / (u * (1 - starRingEnd ℂ γ * s u))) =
            s u * (1 - starRingEnd ℂ γ * γ) / (1 - starRingEnd ℂ γ * s u) := by
          refine eq_div_of_mul_eq hden ?_
          calc (γ + u * ((s u - γ) / (u * (1 - starRingEnd ℂ γ * s u)))) * (1 - starRingEnd ℂ γ * s u)
              = γ * (1 - starRingEnd ℂ γ * s u) + (u * (1 - starRingEnd ℂ γ * s u)) * ((s u - γ) / (u * (1 - starRingEnd ℂ γ * s u))) := by ring
            _ = γ * (1 - starRingEnd ℂ γ * s u) + (s u - γ) := by rw [mul_div_cancel₀ _ hud]
            _ = s u * (1 - starRingEnd ℂ γ * γ) := by ring
        have hden' : 1 + starRingEnd ℂ γ * u * ((s u - γ) / (u * (1 - starRingEnd ℂ γ * s u))) =
            (1 - starRingEnd ℂ γ * γ) / (1 - starRingEnd ℂ γ * s u) := by
          refine eq_div_of_mul_eq hden ?_
          calc (1 + starRingEnd ℂ γ * u * ((s u - γ) / (u * (1 - starRingEnd ℂ γ * s u)))) * (1 - starRingEnd ℂ γ * s u)
              = (1 - starRingEnd ℂ γ * s u) + starRingEnd ℂ γ * ((u * (1 - starRingEnd ℂ γ * s u)) * ((s u - γ) / (u * (1 - starRingEnd ℂ γ * s u)))) := by ring
            _ = (1 - starRingEnd ℂ γ * s u) + starRingEnd ℂ γ * (s u - γ) := by rw [mul_div_cancel₀ _ hud]
            _ = 1 - starRingEnd ℂ γ * γ := by ring
        rw [hnum, hden', div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ h1γ]
      exact ⟨hu_ball, by rw [mem_preimage, hrec]; exact schurStepInv_mapsTo_ball hγ hstep hu_ball⟩
  have h0_mem : (ball (0 : ℂ) 1 ∩ U).Nonempty :=
    ⟨0, mem_ball_self zero_lt_one, mem_ball_self zero_lt_one, by rw [mem_preimage, mem_ball_zero_iff, hs0]; exact hγ⟩
  have hball_sub := (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
    hU_open h0_mem hcl_sub
  exact fun u hu => (hball_sub hu).2

private lemma schurIter_analytic_and_mapsTo_of_mapsTo {s : ℂ → ℂ} (hs : AnalyticOnNhd ℂ s (ball 0 1))
    (hmap : MapsTo s (ball 0 1) (closedBall 0 1)) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (schurIter s k) (ball 0 1) ∧
      MapsTo (schurIter s k) (ball 0 1) (closedBall 0 1) := by
  intro k
  induction k with
  | zero => exact ⟨hs, hmap⟩
  | succ k ih =>
    rcases ih with ⟨hs_k, hmap_k⟩
    set γ := schurIter s k 0
    have hγ_le : ‖γ‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmap_k (mem_ball_self zero_lt_one))
    rcases eq_or_lt_of_le hγ_le with hγ1 | hγ_lt
    · have hmax : IsMaxOn (norm ∘ schurIter s k) (ball (0 : ℂ) 1) 0 := fun u hu => by
        dsimp only [Function.comp_apply]; rw [hγ1]; exact mem_closedBall_zero_iff.mp (hmap_k hu)
      have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball 0 1).isPreconnected isOpen_ball hs_k.differentiableOn (mem_ball_self zero_lt_one) hmax
      have hΦ0 : ∀ u ∈ ball (0 : ℂ) 1,
          (schurIter s k u - γ) / (1 - starRingEnd ℂ γ * schurIter s k u) = 0 := fun u hu => by
        have hk_u : schurIter s k u = γ := hconst hu
        have hden : 1 - starRingEnd ℂ γ * schurIter s k u = 0 := by
          rw [hk_u, mul_comm (starRingEnd ℂ γ) γ, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ1]; norm_num
        rw [hden, div_zero]
      have hd0 : ∀ u ∈ ball (0 : ℂ) 1, schurIter s (k + 1) u = 0 := fun u hu => by
        change schurStepExt γ (schurIter s k) u = 0
        unfold schurStepExt
        by_cases hu0 : u = 0
        · subst hu0; rw [dslope_same]
          have hev : (fun z => (schurIter s k z - γ) / (1 - starRingEnd ℂ γ * schurIter s k z)) =ᶠ[𝓝 0] 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hΦ0
          rw [hev.deriv_eq]; simp
        · simp [dslope_of_ne _ hu0, slope_def_module, hΦ0 u hu, hΦ0 0 (mem_ball_self zero_lt_one)]
      refine ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr isOpen_ball (fun u hu => (hd0 u hu).symm), fun u hu => ?_⟩
      rw [hd0 u hu, mem_closedBall_zero_iff, norm_zero]; exact zero_le_one
    · have hnext := schurStepExt_analytic_and_mapsTo hγ_lt hs_k rfl hmap_k
      exact ⟨hnext.1, hnext.2.1⟩

private lemma taylorCoeff_bound_of_mapsTo_closedBall {R : ℂ → ℂ} (hR : AnalyticOnNhd ℂ R (ball 0 1))
    (hmap : MapsTo R (ball 0 1) (closedBall 0 1)) (k : ℕ) :
    ‖originTaylorCoeff R k‖ ≤ 1 := by
  have hle_r : ∀ r : ℝ, 0 < r → r < 1 → ‖originTaylorCoeff R k‖ ≤ (r ^ k)⁻¹ := fun r hr0 hr1 => by
    have hdiff : DiffContOnCl ℂ R (ball 0 r) :=
      ⟨(hR.mono (ball_subset_ball hr1.le)).differentiableOn,
        by rw [closure_ball 0 hr0.ne']; exact (hR.mono (closedBall_subset_ball hr1)).continuousOn⟩
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr0 hdiff fun z hz =>
      mem_closedBall_zero_iff.mp (hmap (mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hr1)))
    unfold originTaylorCoeff
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial k)]
    simpa [div_eq_mul_inv, mul_comm] using hc
  let r_seq : ℕ → ℝ := fun n => 1 - (1 / 2 : ℝ) / ((n + 1 : ℕ) : ℝ)
  have htend_inv : Tendsto (fun n : ℕ => (r_seq n ^ k)⁻¹) atTop (𝓝 1) := by
    have ht : Tendsto r_seq atTop (𝓝 1) := by
      simpa [r_seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    simpa using (ht.pow k).inv₀ (by norm_num : (1 : ℝ) ^ k ≠ 0)
  refine ge_of_tendsto htend_inv (Eventually.of_forall fun n => ?_)
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpos_div : (0 : ℝ) < (1 / 2 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
  exact hle_r (r_seq n) (by dsimp only [r_seq]; linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2) hn1])
    (by dsimp only [r_seq]; linarith)

private lemma analyticAt_eq_taylor_of_bigO {A B : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (m : ℕ)
    (hO : ∃ C r : ℝ, 0 < r ∧ ∀ u ∈ ball (0 : ℂ) r, ‖A u - B u‖ ≤ C * ‖u‖ ^ m) :
    ∀ k : ℕ, k < m → iteratedDeriv k A 0 = iteratedDeriv k B 0 := by
  obtain ⟨C, r₀, hr₀, hbd⟩ := hO
  obtain ⟨r₁, hr₁, hA_an⟩ := Metric.eventually_nhds_iff.mp hA.eventually_analyticAt
  obtain ⟨r₂, hr₂, hB_an⟩ := Metric.eventually_nhds_iff.mp hB.eventually_analyticAt
  let r_m : ℝ := min r₀ (min r₁ r₂)
  have hrm_pos : 0 < r_m := lt_min hr₀ (lt_min hr₁ hr₂)
  intro k hk
  have hdiff_sub : ∀ r : ℝ, 0 < r → r < r_m → DiffContOnCl ℂ (fun z => A z - B z) (ball 0 r) := fun r hr hrm => by
    have hAn : AnalyticOnNhd ℂ (fun z => A z - B z) (closedBall 0 r) := fun z hz => by
      have hzm := mem_ball_zero_iff.mp ((closedBall_subset_ball hrm) hz)
      exact (hA_an (by simpa [dist_zero_right] using hzm.trans_le (min_le_right _ _ |>.trans (min_le_left _ _)))).sub
        (hB_an (by simpa [dist_zero_right] using hzm.trans_le (min_le_right _ _ |>.trans (min_le_right _ _))))
    exact ⟨(hAn.mono ball_subset_closedBall).differentiableOn, by rw [closure_ball 0 hr.ne']; exact hAn.continuousOn⟩
  have hbd_k : ∀ r : ℝ, 0 < r → r < r_m →
      ‖iteratedDeriv k (fun z => A z - B z) 0‖ ≤ (Nat.factorial k : ℝ) * max C 0 * r ^ (m - k) := fun r hr hrm => by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr (hdiff_sub r hr hrm) fun z hz => by
      have hz_norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      have hzr₀ : z ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.mpr (hz_norm.symm ▸ hrm.trans_le (min_le_left _ _))
      have h1 := hbd z hzr₀
      rw [hz_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hr.le m))
    calc ‖iteratedDeriv k (fun z => A z - B z) 0‖
        ≤ (Nat.factorial k : ℝ) * (max C 0 * r ^ m) / r ^ k := by simpa [mul_assoc] using hc
      _ = (Nat.factorial k : ℝ) * max C 0 * r ^ (m - k) := by
          have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
          have hr_m : r ^ m = r ^ (m - k) * r ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk.le]
          rw [hr_m]; field_simp [hrk]
  let ε_seq : ℕ → ℝ := fun n => r_m / ((n + 2 : ℕ) : ℝ)
  have htend0 : Tendsto ε_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have htend_bd : Tendsto (fun n => (Nat.factorial k : ℝ) * max C 0 * ε_seq n ^ (m - k)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n => ε_seq n ^ (m - k)) atTop (𝓝 0) := by
      simpa [zero_pow (Nat.sub_ne_zero_of_lt hk)] using htend0.pow (m - k)
    simpa using tendsto_const_nhds.mul hpow
  have hzero : ‖iteratedDeriv k (fun z => A z - B z) 0‖ ≤ 0 :=
    ge_of_tendsto htend_bd (Eventually.of_forall fun n => by
      have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      exact hbd_k (ε_seq n) (div_pos hrm_pos (by linarith)) (div_lt_self hrm_pos (by linarith)))
  have heq0 : iteratedDeriv k (fun z => A z - B z) 0 = 0 := norm_le_zero_iff.mp hzero
  rw [iteratedDeriv_fun_sub hA.contDiffAt hB.contDiffAt, sub_eq_zero] at heq0
  exact heq0

private lemma bigO_pow_of_taylor_eq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m : ℕ)
    (hz : ∀ k : ℕ, k < m → iteratedDeriv k f 0 = 0) :
    ∃ C r : ℝ, 0 < r ∧ ∀ u ∈ ball (0 : ℂ) r, ‖f u‖ ≤ C * ‖u‖ ^ m := by
  obtain ⟨r₀, hr₀, hf_an⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  let r : ℝ := r₀ / 2
  have hr : 0 < r := div_pos hr₀ two_pos
  have hf_diff : DifferentiableOn ℂ f (ball 0 r₀) := fun z hz' =>
    (hf_an (by simpa [dist_zero_right] using mem_ball_zero_iff.mp hz')).differentiableAt.differentiableWithinAt
  have hf_cont : ContinuousOn f (closedBall 0 r) := fun z hz' => by
    have hzr0 : dist z 0 < r₀ := by
      rw [dist_zero_right]
      exact (mem_closedBall_zero_iff.mp hz').trans_lt (half_lt_self hr₀)
    exact (hf_an hzr0).continuousAt.continuousWithinAt
  have hf_dcl : DiffContOnCl ℂ f (ball 0 r) :=
    ⟨hf_diff.mono (ball_subset_ball (half_lt_self hr₀).le), by rw [closure_ball 0 hr.ne']; exact hf_cont⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (continuous_norm.comp_continuousOn hf_cont)
    |>.bddAbove
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM ⟨0, mem_closedBall_self hr.le, rfl⟩)
  have hcoeff_bd : ∀ k : ℕ, ‖originTaylorCoeff f k‖ ≤ M / r ^ k := fun k => by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf_dcl fun z hz' =>
      hM ⟨z, sphere_subset_closedBall hz', rfl⟩
    unfold originTaylorCoeff
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial k)]
    simpa [mul_div_assoc'] using hc
  refine ⟨2 * M / r ^ m, r / 2, by positivity, fun u hu => ?_⟩
  have hu_lt : ‖u‖ < r / 2 := mem_ball_zero_iff.mp hu
  have hu_r0 : u ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.mpr (hu_lt.trans (by dsimp only [r]; linarith))
  have hhas := Complex.hasSum_taylorSeries_on_ball hf_diff hu_r0
  have hhas' : HasSum (fun k : ℕ => originTaylorCoeff f k * u ^ k) (f u) := by
    refine hhas.congr_fun fun k => ?_
    unfold originTaylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
  have hhas_shift : HasSum (fun j : ℕ => originTaylorCoeff f (j + m) * u ^ (j + m)) (f u) := by
    have hs := hhas'.summable
    have hsplit := hs.sum_add_tsum_nat_add m
    have hzero_fin : ∑ k ∈ Finset.range m, originTaylorCoeff f k * u ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        simp only [originTaylorCoeff, hz k (Finset.mem_range.mp hk), mul_zero, zero_mul]
    rw [hzero_fin, zero_add, hhas'.tsum_eq] at hsplit
    rw [← hsplit]; exact ((summable_nat_add_iff m).mpr hs).hasSum
  have hgeo : HasSum (fun j : ℕ => (M / r ^ m * ‖u‖ ^ m) * ((1 / 2 : ℝ) ^ j)) (2 * M / r ^ m * ‖u‖ ^ m) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (M / r ^ m * ‖u‖ ^ m)
    convert hg using 1; ring
  have hterm : ∀ j : ℕ, ‖originTaylorCoeff f (j + m) * u ^ (j + m)‖ ≤
      (M / r ^ m * ‖u‖ ^ m) * ((1 / 2 : ℝ) ^ j) := fun j => by
    rw [norm_mul, norm_pow, pow_add]
    have h1 : ‖originTaylorCoeff f (j + m)‖ ≤ M / (r ^ j * r ^ m) := by simpa [pow_add] using hcoeff_bd (j + m)
    have h2 : ‖u‖ ^ j / r ^ j ≤ (1 / 2 : ℝ) ^ j := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg u) hr.le) ((div_le_iff₀ hr).mpr (by linarith)) j
    calc ‖originTaylorCoeff f (j + m)‖ * (‖u‖ ^ j * ‖u‖ ^ m)
        ≤ (M / (r ^ j * r ^ m)) * (‖u‖ ^ j * ‖u‖ ^ m) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (M / r ^ m * ‖u‖ ^ m) * (‖u‖ ^ j / r ^ j) := by ring
      _ ≤ (M / r ^ m * ‖u‖ ^ m) * (1 / 2 : ℝ) ^ j := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [← hhas_shift.tsum_eq]
  exact (norm_tsum_le_tsum_norm hhas_shift.summable.norm).trans
    ((hhas_shift.summable.norm.tsum_le_tsum hterm hgeo.summable).trans_eq hgeo.tsum_eq)

private lemma schurIter_succ_eq (s : ℂ → ℂ) (k : ℕ) :
    schurIter s (k + 1) = schurIter (schurStepExt (s 0) s) k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold schurIter; rw [ih]

private lemma schurApprox_analytic_mapsTo_and_taylor (n : ℕ) :
    ∀ (s : ℂ → ℂ), AnalyticAt ℂ s 0 → (∀ k : ℕ, k < n → ‖schurParam s k‖ < 1) →
      AnalyticOnNhd ℂ (schurApprox (schurParam s) n) (ball 0 1) ∧
      MapsTo (schurApprox (schurParam s) n) (ball 0 1) (ball 0 1) ∧
      (∀ k : ℕ, k < n → iteratedDeriv k s 0 = iteratedDeriv k (schurApprox (schurParam s) n) 0) := by
  induction n with
  | zero =>
    intro s _ _
    exact ⟨analyticOnNhd_const, fun _ _ => mem_ball_zero_iff.mpr (by unfold schurApprox; simp),
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro s hs hγ
    set γ₀ : ℂ := schurParam s 0
    have hγ₀ : ‖γ₀‖ < 1 := hγ 0 (Nat.zero_lt_succ n)
    set s₁ : ℂ → ℂ := schurStepExt γ₀ s
    have hs0 : s 0 = γ₀ := rfl
    obtain ⟨r_s, hr_s, hs_an⟩ := Metric.eventually_nhds_iff.mp hs.eventually_analyticAt
    let Φ : ℂ → ℂ := fun u => (s u - γ₀) / (1 - starRingEnd ℂ γ₀ * s u)
    have hden0 : 1 - starRingEnd ℂ γ₀ * γ₀ ≠ 0 := (one_sub_conj_mul_ne_zero hγ₀ hγ₀.le).1
    obtain ⟨r_d, hr_d, hden_ball⟩ := Metric.eventually_nhds_iff.mp
      ((continuousAt_const.sub (continuousAt_const.mul hs.continuousAt)).eventually_ne (by simpa [hs0] using hden0))
    let r₁ : ℝ := min r_s r_d
    have hr₁ : 0 < r₁ := lt_min hr_s hr_d
    have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 r₁) :=
      DifferentiableOn.div (fun u hu => ((hs_an (by
        simpa [dist_zero_right] using (mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _))).differentiableAt.sub_const γ₀).differentiableWithinAt)
        (fun u hu => ((differentiableAt_const _).sub ((hs_an (by
          simpa [dist_zero_right] using (mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _))).differentiableAt.const_mul _)).differentiableWithinAt)
        (fun u hu => hden_ball (by
          simpa [dist_zero_right] using (mem_ball_zero_iff.mp hu).trans_le (min_le_right _ _)))
    have hs₁_an : AnalyticAt ℂ s₁ 0 :=
      ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr₁)).mpr hΦ_diff).analyticOnNhd
        isOpen_ball 0 (mem_ball_self hr₁)
    have hpar_eq : (fun k : ℕ => schurParam s (k + 1)) = schurParam s₁ := funext fun k => by
      unfold schurParam; rw [schurIter_succ_eq]; rfl
    have hγ₁ : ∀ k : ℕ, k < n → ‖schurParam s₁ k‖ < 1 := fun k hk => by
      rw [← hpar_eq]; exact hγ (k + 1) (Nat.succ_lt_succ hk)
    obtain ⟨hRn_an, hRn_map, hRn_tay⟩ := ih s₁ hs₁_an hγ₁
    let Rn : ℂ → ℂ := schurApprox (schurParam s₁) n
    have hRn1_eq : schurApprox (schurParam s) (n + 1) = schurStepInv γ₀ Rn := by
      unfold schurApprox; rw [hpar_eq]
    have hden_Rn : ∀ u ∈ ball (0 : ℂ) 1, 1 + starRingEnd ℂ γ₀ * u * Rn u ≠ 0 := fun u hu => by
      have hζ : ‖u * Rn u‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_mul (mem_ball_zero_iff.mp hu).le (mem_closedBall_zero_iff.mp (ball_subset_closedBall (hRn_map hu)))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have := (one_sub_conj_mul_ne_zero hγ₀ hζ).2; rwa [← mul_assoc] at this
    have hRn1_an : AnalyticOnNhd ℂ (schurApprox (schurParam s) (n + 1)) (ball 0 1) := by
      rw [hRn1_eq]; unfold schurStepInv
      exact (analyticOnNhd_const.add (analyticOnNhd_id.mul hRn_an)).div
        (analyticOnNhd_const.add ((analyticOnNhd_const.mul analyticOnNhd_id).mul hRn_an)) hden_Rn
    have hRn1_map : MapsTo (schurApprox (schurParam s) (n + 1)) (ball 0 1) (ball 0 1) := by
      rw [hRn1_eq]; exact schurStepInv_mapsTo_ball hγ₀ (fun u hu => ball_subset_closedBall (hRn_map hu))
    have hdiff_an : AnalyticAt ℂ (fun u => s₁ u - Rn u) 0 := hs₁_an.sub (hRn_an 0 (mem_ball_self zero_lt_one))
    obtain ⟨C₁, r₂, hr₂, hbd₁⟩ := bigO_pow_of_taylor_eq hdiff_an n fun k hk => by
      rw [iteratedDeriv_fun_sub hs₁_an.contDiffAt (hRn_an 0 (mem_ball_self zero_lt_one)).contDiffAt,
        hRn_tay k hk, sub_self]
    have hrec_s : ∀ u ∈ ball (0 : ℂ) (min r₁ 1),
        s u = schurStepInv γ₀ s₁ u := fun u hu => by
      have hur₁ : u ∈ ball (0 : ℂ) r₁ := mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _))
      have hden_u : 1 - starRingEnd ℂ γ₀ * s u ≠ 0 := hden_ball (by
        simpa [dist_zero_right] using (mem_ball_zero_iff.mp hur₁).trans_le (min_le_right _ _))
      by_cases hu0 : u = 0
      · subst hu0; unfold schurStepInv; simp [hs0]
      · have hs₁_eq : s₁ u = (s u - γ₀) / (u * (1 - starRingEnd ℂ γ₀ * s u)) := by
          change dslope Φ 0 u = _
          rw [dslope_of_ne _ hu0, slope_def_module, sub_zero, show Φ 0 = 0 by
            dsimp only [Φ]; rw [hs0, sub_self, zero_div], sub_zero, smul_eq_mul]
          dsimp only [Φ]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        have h1γ₀ : 1 - starRingEnd ℂ γ₀ * γ₀ ≠ 0 := (one_sub_conj_mul_ne_zero hγ₀ hγ₀.le).1
        have hud₀ : u * (1 - starRingEnd ℂ γ₀ * s u) ≠ 0 := mul_ne_zero hu0 hden_u
        have hden' : 1 + starRingEnd ℂ γ₀ * u * s₁ u =
            (1 - starRingEnd ℂ γ₀ * γ₀) / (1 - starRingEnd ℂ γ₀ * s u) := by
          rw [hs₁_eq]; refine eq_div_of_mul_eq hden_u ?_
          calc (1 + starRingEnd ℂ γ₀ * u * ((s u - γ₀) / (u * (1 - starRingEnd ℂ γ₀ * s u)))) * (1 - starRingEnd ℂ γ₀ * s u)
              = (1 - starRingEnd ℂ γ₀ * s u) + starRingEnd ℂ γ₀ * ((u * (1 - starRingEnd ℂ γ₀ * s u)) * ((s u - γ₀) / (u * (1 - starRingEnd ℂ γ₀ * s u)))) := by ring
            _ = (1 - starRingEnd ℂ γ₀ * s u) + starRingEnd ℂ γ₀ * (s u - γ₀) := by rw [mul_div_cancel₀ _ hud₀]
            _ = 1 - starRingEnd ℂ γ₀ * γ₀ := by ring
        have hnum' : γ₀ + u * s₁ u =
            s u * (1 - starRingEnd ℂ γ₀ * γ₀) / (1 - starRingEnd ℂ γ₀ * s u) := by
          rw [hs₁_eq]; refine eq_div_of_mul_eq hden_u ?_
          calc (γ₀ + u * ((s u - γ₀) / (u * (1 - starRingEnd ℂ γ₀ * s u)))) * (1 - starRingEnd ℂ γ₀ * s u)
              = γ₀ * (1 - starRingEnd ℂ γ₀ * s u) + (u * (1 - starRingEnd ℂ γ₀ * s u)) * ((s u - γ₀) / (u * (1 - starRingEnd ℂ γ₀ * s u))) := by ring
            _ = γ₀ * (1 - starRingEnd ℂ γ₀ * s u) + (s u - γ₀) := by rw [mul_div_cancel₀ _ hud₀]
            _ = s u * (1 - starRingEnd ℂ γ₀ * γ₀) := by ring
        unfold schurStepInv
        rw [hnum', hden', div_div_div_cancel_right₀ hden_u, mul_div_cancel_right₀ _ h1γ₀]
    have hcont_d1 : ContinuousAt (fun u => 1 + starRingEnd ℂ γ₀ * u * s₁ u) 0 :=
      continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul hs₁_an.continuousAt)
    obtain ⟨r₃, hr₃, hbd_d1⟩ := Metric.eventually_nhds_iff.mp
      (hcont_d1.norm.eventually (Ioi_mem_nhds (by simp; norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ) + starRingEnd ℂ γ₀ * 0 * s₁ 0‖)))
    have hcont_d2 : ContinuousAt (fun u => 1 + starRingEnd ℂ γ₀ * u * Rn u) 0 :=
      continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul
        (hRn_an 0 (mem_ball_self zero_lt_one)).continuousAt)
    obtain ⟨r₄, hr₄, hbd_d2⟩ := Metric.eventually_nhds_iff.mp
      (hcont_d2.norm.eventually (Ioi_mem_nhds (by simp; norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ) + starRingEnd ℂ γ₀ * 0 * Rn 0‖)))
    let r_f : ℝ := min (min r₁ 1) (min r₂ (min r₃ r₄))
    have hrf_pos : 0 < r_f := lt_min (lt_min hr₁ zero_lt_one) (lt_min hr₂ (lt_min hr₃ hr₄))
    have hO_top : ∃ C r : ℝ, 0 < r ∧
        ∀ u ∈ ball (0 : ℂ) r, ‖s u - schurApprox (schurParam s) (n + 1) u‖ ≤ C * ‖u‖ ^ (n + 1) := by
      refine ⟨4 * |1 - Complex.normSq γ₀| * max C₁ 0, r_f, hrf_pos, fun u hu => ?_⟩
      have hu1 : u ∈ ball (0 : ℂ) (min r₁ 1) :=
        mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _))
      have hu2 : u ∈ ball (0 : ℂ) r₂ :=
        mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hu3_ball : dist u 0 < r₃ := by
        rw [dist_zero_right]
        exact (mem_ball_zero_iff.mp hu).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hu4_ball : dist u 0 < r₄ := by
        rw [dist_zero_right]
        exact (mem_ball_zero_iff.mp hu).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hu3 : 1 / 2 < ‖1 + starRingEnd ℂ γ₀ * u * s₁ u‖ := hbd_d1 hu3_ball
      have hu4 : 1 / 2 < ‖1 + starRingEnd ℂ γ₀ * u * Rn u‖ := hbd_d2 hu4_ball
      have hd1_ne : 1 + starRingEnd ℂ γ₀ * u * s₁ u ≠ 0 := norm_pos_iff.mp (by linarith)
      have hd2_ne : 1 + starRingEnd ℂ γ₀ * u * Rn u ≠ 0 := norm_pos_iff.mp (by linarith)
      have hdiff_eq : s u - schurApprox (schurParam s) (n + 1) u =
          ((1 - Complex.normSq γ₀ : ℝ) : ℂ) * u * (s₁ u - Rn u) /
            ((1 + starRingEnd ℂ γ₀ * u * s₁ u) * (1 + starRingEnd ℂ γ₀ * u * Rn u)) := by
        rw [hrec_s u hu1, hRn1_eq]; unfold schurStepInv
        refine eq_div_of_mul_eq (mul_ne_zero hd1_ne hd2_ne) ?_
        have hconj₀ : ((1 - Complex.normSq γ₀ : ℝ) : ℂ) = 1 - γ₀ * starRingEnd ℂ γ₀ := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.mul_conj]
        rw [hconj₀]
        calc ((γ₀ + u * s₁ u) / (1 + starRingEnd ℂ γ₀ * u * s₁ u) -
                (γ₀ + u * Rn u) / (1 + starRingEnd ℂ γ₀ * u * Rn u)) *
              ((1 + starRingEnd ℂ γ₀ * u * s₁ u) * (1 + starRingEnd ℂ γ₀ * u * Rn u))
            = ((γ₀ + u * s₁ u) / (1 + starRingEnd ℂ γ₀ * u * s₁ u)) * (1 + starRingEnd ℂ γ₀ * u * s₁ u) *
                (1 + starRingEnd ℂ γ₀ * u * Rn u) -
              ((γ₀ + u * Rn u) / (1 + starRingEnd ℂ γ₀ * u * Rn u)) * (1 + starRingEnd ℂ γ₀ * u * Rn u) *
                (1 + starRingEnd ℂ γ₀ * u * s₁ u) := by ring
          _ = (γ₀ + u * s₁ u) * (1 + starRingEnd ℂ γ₀ * u * Rn u) -
                (γ₀ + u * Rn u) * (1 + starRingEnd ℂ γ₀ * u * s₁ u) := by
                rw [div_mul_cancel₀ _ hd1_ne, div_mul_cancel₀ _ hd2_ne]
          _ = (1 - γ₀ * starRingEnd ℂ γ₀) * u * (s₁ u - Rn u) := by ring
      rw [hdiff_eq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hden_ge : 1 / 4 ≤ ‖1 + starRingEnd ℂ γ₀ * u * s₁ u‖ * ‖1 + starRingEnd ℂ γ₀ * u * Rn u‖ := by nlinarith
      calc |1 - Complex.normSq γ₀| * ‖u‖ * ‖s₁ u - Rn u‖ /
            (‖1 + starRingEnd ℂ γ₀ * u * s₁ u‖ * ‖1 + starRingEnd ℂ γ₀ * u * Rn u‖)
          ≤ |1 - Complex.normSq γ₀| * ‖u‖ * (max C₁ 0 * ‖u‖ ^ n) / (1 / 4) := by
            refine div_le_div₀ (by positivity) ?_ (by norm_num) hden_ge
            refine mul_le_mul_of_nonneg_left ((hbd₁ u hu2).trans
              (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity))) (by positivity)
        _ = 4 * |1 - Complex.normSq γ₀| * max C₁ 0 * ‖u‖ ^ (n + 1) := by rw [pow_succ']; ring
    exact ⟨hRn1_an, hRn1_map, analyticAt_eq_taylor_of_bigO hs (hRn1_an 0 (mem_ball_self zero_lt_one))
      (n + 1) hO_top⟩

/-- **`GRH60a.4a` (Schur's 1917 Contraction Algorithm & Schwarz/Möbius Equivalence):**
    1. Exact mutual inverse identities & open-ball contraction for `schurStepInv`;
    2. For `s` analytic on `ball 0 1` (`γ = s 0`, `‖γ‖ < 1`),
       `MapsTo s (ball 0 1) (ball 0 1) ↔ MapsTo (schurStep γ s) (ball 0 1) (closedBall 0 1)`
       (and `↔ MapsTo (schurStep γ s) (ball 0 1) (ball 0 1)` when `‖deriv s 0‖ < 1 - Complex.normSq γ`);
    3. Iterated Schur parameters `schurParam s k`: `MapsTo s (ball 0 1) (closedBall 0 1) → ∀ k, ‖schurParam s k‖ ≤ 1`,
       and conversely `(∀ k, ‖schurParam s k‖ < 1) → MapsTo s (ball 0 1) (ball 0 1)`. -/
theorem schur_1917_contraction_and_iterated_params :
    (∀ {γ : ℂ} {s₁ : ℂ → ℂ}, ‖γ‖ < 1 → MapsTo s₁ (ball 0 1) (closedBall 0 1) →
      MapsTo (schurStepInv γ s₁) (ball 0 1) (ball 0 1) ∧
      ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → schurStep γ (schurStepInv γ s₁) u = s₁ u) ∧
    (∀ {s : ℂ → ℂ}, AnalyticOnNhd ℂ s (ball 0 1) → ‖s 0‖ < 1 →
      (MapsTo s (ball 0 1) (ball 0 1) ↔ MapsTo (schurStep (s 0) s) (ball 0 1) (closedBall 0 1)) ∧
      (‖deriv s 0‖ < 1 - Complex.normSq (s 0) →
        (MapsTo s (ball 0 1) (ball 0 1) ↔ MapsTo (schurStep (s 0) s) (ball 0 1) (ball 0 1)))) ∧
    (∀ {s : ℂ → ℂ}, AnalyticOnNhd ℂ s (ball 0 1) →
      (MapsTo s (ball 0 1) (closedBall 0 1) → ∀ k : ℕ, ‖schurParam s k‖ ≤ 1) ∧
      ((∀ k : ℕ, ‖schurParam s k‖ < 1) → MapsTo s (ball 0 1) (ball 0 1))) := by
  have hinv : ∀ {γ : ℂ} {s₁ : ℂ → ℂ}, ‖γ‖ < 1 → MapsTo s₁ (ball 0 1) (closedBall 0 1) →
      MapsTo (schurStepInv γ s₁) (ball 0 1) (ball 0 1) ∧
      ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → schurStep γ (schurStepInv γ s₁) u = s₁ u := by
    intro γ s₁ hγ hs₁
    refine ⟨schurStepInv_mapsTo_ball hγ hs₁, fun u hu hu0 => ?_⟩
    have hζ : ‖u * s₁ u‖ < 1 := by
      rw [norm_mul]
      calc ‖u‖ * ‖s₁ u‖ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hs₁ hu)) (norm_nonneg u)
        _ < 1 := by linarith [mem_ball_zero_iff.mp hu]
    have hd1 : 1 + starRingEnd ℂ γ * u * s₁ u ≠ 0 := by
      have := (one_sub_conj_mul_ne_zero hγ hζ.le).2; rwa [← mul_assoc] at this
    unfold schurStep schurStepInv
    have hden1 : 1 - starRingEnd ℂ γ * ((γ + u * s₁ u) / (1 + starRingEnd ℂ γ * u * s₁ u)) =
        ((1 - Complex.normSq γ : ℝ) : ℂ) / (1 + starRingEnd ℂ γ * u * s₁ u) := by
      refine eq_div_of_mul_eq hd1 ?_
      calc (1 - starRingEnd ℂ γ * ((γ + u * s₁ u) / (1 + starRingEnd ℂ γ * u * s₁ u))) * (1 + starRingEnd ℂ γ * u * s₁ u)
          = (1 + starRingEnd ℂ γ * u * s₁ u) - starRingEnd ℂ γ * (((γ + u * s₁ u) / (1 + starRingEnd ℂ γ * u * s₁ u)) * (1 + starRingEnd ℂ γ * u * s₁ u)) := by ring
        _ = (1 + starRingEnd ℂ γ * u * s₁ u) - starRingEnd ℂ γ * (γ + u * s₁ u) := by rw [div_mul_cancel₀ _ hd1]
        _ = 1 - γ * starRingEnd ℂ γ := by ring
        _ = ((1 - Complex.normSq γ : ℝ) : ℂ) := by rw [Complex.mul_conj]; push_cast; rfl
    have hnum1 : (γ + u * s₁ u) / (1 + starRingEnd ℂ γ * u * s₁ u) - γ =
        u * s₁ u * ((1 - Complex.normSq γ : ℝ) : ℂ) / (1 + starRingEnd ℂ γ * u * s₁ u) := by
      refine eq_div_of_mul_eq hd1 ?_
      calc ((γ + u * s₁ u) / (1 + starRingEnd ℂ γ * u * s₁ u) - γ) * (1 + starRingEnd ℂ γ * u * s₁ u)
          = ((γ + u * s₁ u) / (1 + starRingEnd ℂ γ * u * s₁ u)) * (1 + starRingEnd ℂ γ * u * s₁ u) - γ * (1 + starRingEnd ℂ γ * u * s₁ u) := by ring
        _ = (γ + u * s₁ u) - γ * (1 + starRingEnd ℂ γ * u * s₁ u) := by rw [div_mul_cancel₀ _ hd1]
        _ = u * s₁ u * (1 - γ * starRingEnd ℂ γ) := by ring
        _ = u * s₁ u * ((1 - Complex.normSq γ : ℝ) : ℂ) := by rw [Complex.mul_conj]; push_cast; rfl
    have h1γ : ((1 - Complex.normSq γ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (normSq_lt_one_iff.mpr hγ).ne')
    rw [hnum1, hden1, mul_div_assoc', div_div_div_cancel_right₀ hd1]
    field_simp [hu0, h1γ]
  have hequiv : ∀ {s : ℂ → ℂ}, AnalyticOnNhd ℂ s (ball 0 1) → ‖s 0‖ < 1 →
      (MapsTo s (ball 0 1) (ball 0 1) ↔ MapsTo (schurStep (s 0) s) (ball 0 1) (closedBall 0 1)) ∧
      (‖deriv s 0‖ < 1 - Complex.normSq (s 0) →
        (MapsTo s (ball 0 1) (ball 0 1) ↔ MapsTo (schurStep (s 0) s) (ball 0 1) (ball 0 1))) := by
    intro s hs hs0
    have h1 : MapsTo s (ball 0 1) (ball 0 1) ↔ MapsTo (schurStep (s 0) s) (ball 0 1) (closedBall 0 1) :=
      ⟨fun h => (schurStepExt_analytic_and_mapsTo hs0 hs rfl (fun u hu => ball_subset_closedBall (h hu))).2.2.1,
       fun h => schurStep_converse_mapsTo_ball hs0 hs rfl h⟩
    refine ⟨h1, fun hder => ?_⟩
    constructor
    · intro hmap
      have hext := schurStepExt_analytic_and_mapsTo hs0 hs rfl (fun u hu => ball_subset_closedBall (hmap hu))
      have h0_lt : ‖schurStepExt (s 0) s 0‖ < 1 := by
        rw [hext.2.2.2.2, show 1 - starRingEnd ℂ (s 0) * s 0 = ((1 - Complex.normSq (s 0) : ℝ) : ℂ) by
          rw [mul_comm (starRingEnd ℂ (s 0)) (s 0), Complex.mul_conj]; push_cast; rfl,
          norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (sub_pos.mpr (normSq_lt_one_iff.mpr hs0))]
        exact (div_lt_one (sub_pos.mpr (normSq_lt_one_iff.mpr hs0))).mpr hder
      have hext_lt : MapsTo (schurStepExt (s 0) s) (ball 0 1) (ball 0 1) := by
        intro u hu
        by_contra hge
        have heq1 : ‖schurStepExt (s 0) s u‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp (hext.2.1 hu)) (not_lt.mp (by simpa [mem_ball_zero_iff] using hge))
        have hmax : IsMaxOn (norm ∘ schurStepExt (s 0) s) (ball (0 : ℂ) 1) u := fun v hv => by
          dsimp only [Function.comp_apply]; rw [heq1]; exact mem_closedBall_zero_iff.mp (hext.2.1 hv)
        have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball 0 1).isPreconnected isOpen_ball hext.1.differentiableOn hu hmax
        have : ‖schurStepExt (s 0) s 0‖ = 1 := by
          rw [hconst (mem_ball_self zero_lt_one)]; dsimp only [Function.const_apply]; exact heq1
        linarith
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; unfold schurStep; simp
      · rw [← hext.2.2.2.1 u hu hu0]; exact hext_lt hu
    · intro hmap; exact h1.mpr (fun u hu => ball_subset_closedBall (hmap hu))
  refine ⟨@hinv, @hequiv, fun {s} hs => ⟨fun hmap k => ?_, fun hlt => ?_⟩⟩
  · exact mem_closedBall_zero_iff.mp ((schurIter_analytic_and_mapsTo_of_mapsTo hs hmap k).2 (mem_ball_self zero_lt_one))
  · have hclosed : MapsTo s (ball 0 1) (closedBall 0 1) := by
      intro u hu
      have hc_bd : ∀ k : ℕ, ‖originTaylorCoeff s k‖ ≤ 1 := fun k => by
        have hRk := schurApprox_analytic_mapsTo_and_taylor (k + 1) s (hs 0 (mem_ball_self zero_lt_one))
          (fun j _ => hlt j)
        have heq : originTaylorCoeff s k = originTaylorCoeff (schurApprox (schurParam s) (k + 1)) k := by
          unfold originTaylorCoeff; rw [hRk.2.2 k (Nat.lt_succ_self k)]
        rw [heq]
        exact taylorCoeff_bound_of_mapsTo_closedBall hRk.1 (fun v hv => ball_subset_closedBall (hRk.2.1 hv)) k
      have hdiff_s : DifferentiableOn ℂ s (ball 0 1) := hs.differentiableOn
      have hhas_s : HasSum (fun k : ℕ => originTaylorCoeff s k * u ^ k) (s u) :=
        (Complex.hasSum_taylorSeries_on_ball hdiff_s hu).congr_fun fun k => by
          unfold originTaylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
      have htend_Rn : Tendsto (fun n : ℕ => schurApprox (schurParam s) n u) atTop (𝓝 (s u)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hun : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
        have h1u : 0 < 1 - ‖u‖ := by linarith
        have htend0 : Tendsto (fun n : ℕ => 2 / (1 - ‖u‖) * ‖u‖ ^ n) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hun)
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) ε hε
        refine ⟨N, fun n hn => ?_⟩
        have hRn := schurApprox_analytic_mapsTo_and_taylor n s (hs 0 (mem_ball_self zero_lt_one))
          (fun j _ => hlt j)
        have hhas_R : HasSum (fun k : ℕ => originTaylorCoeff (schurApprox (schurParam s) n) k * u ^ k)
            (schurApprox (schurParam s) n u) :=
          (Complex.hasSum_taylorSeries_on_ball hRn.1.differentiableOn hu).congr_fun fun k => by
            unfold originTaylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
        have hsub := hhas_R.sub hhas_s
        have hsub_shift : HasSum (fun j : ℕ =>
            (originTaylorCoeff (schurApprox (schurParam s) n) (j + n) - originTaylorCoeff s (j + n)) * u ^ (j + n))
            (schurApprox (schurParam s) n u - s u) := by
          have hs_sub := hsub.summable
          have hsp := hs_sub.sum_add_tsum_nat_add n
          have h0 : ∑ k ∈ Finset.range n,
              (originTaylorCoeff (schurApprox (schurParam s) n) k * u ^ k - originTaylorCoeff s k * u ^ k) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              unfold originTaylorCoeff; rw [hRn.2.2 k (Finset.mem_range.mp hk), sub_self]
          rw [h0, zero_add, hsub.tsum_eq] at hsp
          have hsh : HasSum (fun j : ℕ =>
              originTaylorCoeff (schurApprox (schurParam s) n) (j + n) * u ^ (j + n) -
                originTaylorCoeff s (j + n) * u ^ (j + n))
              (schurApprox (schurParam s) n u - s u) := by
            rw [← hsp]
            exact ((summable_nat_add_iff n).mpr hs_sub).hasSum
          exact hsh.congr_fun fun j => by ring
        have hgeo : HasSum (fun j : ℕ => (2 * ‖u‖ ^ n) * ‖u‖ ^ j) (2 / (1 - ‖u‖) * ‖u‖ ^ n) := by
          have hg := (hasSum_geometric_of_lt_one (norm_nonneg u) hun).mul_left (2 * ‖u‖ ^ n)
          convert hg using 1; ring
        have hterm_le : ∀ j : ℕ,
            ‖(originTaylorCoeff (schurApprox (schurParam s) n) (j + n) - originTaylorCoeff s (j + n)) * u ^ (j + n)‖ ≤
              (2 * ‖u‖ ^ n) * ‖u‖ ^ j := fun j => by
          have hR_bd : ‖originTaylorCoeff (schurApprox (schurParam s) n) (j + n)‖ ≤ 1 :=
            taylorCoeff_bound_of_mapsTo_closedBall hRn.1 (fun v hv => ball_subset_closedBall (hRn.2.1 hv)) (j + n)
          have h2 : ‖originTaylorCoeff (schurApprox (schurParam s) n) (j + n) - originTaylorCoeff s (j + n)‖ ≤ 2 :=
            ((norm_sub_le _ _).trans (add_le_add hR_bd (hc_bd (j + n)))).trans_eq (by norm_num)
          rw [norm_mul, norm_pow, pow_add]
          calc ‖originTaylorCoeff (schurApprox (schurParam s) n) (j + n) - originTaylorCoeff s (j + n)‖ *
                (‖u‖ ^ j * ‖u‖ ^ n)
              ≤ 2 * (‖u‖ ^ j * ‖u‖ ^ n) := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (2 * ‖u‖ ^ n) * ‖u‖ ^ j := by ring
        have hdist : dist (schurApprox (schurParam s) n u) (s u) ≤ 2 / (1 - ‖u‖) * ‖u‖ ^ n := by
          rw [dist_eq_norm, ← hsub_shift.tsum_eq]
          exact (norm_tsum_le_tsum_norm hsub_shift.summable.norm).trans
            ((hsub_shift.summable.norm.tsum_le_tsum hterm_le hgeo.summable).trans_eq hgeo.tsum_eq)
        have hN' := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
        exact hdist.trans_lt hN'
      have hnorm_le : ‖s u‖ ≤ 1 := le_of_tendsto (continuous_norm.tendsto _ |>.comp htend_Rn)
        (Eventually.of_forall fun n => by
          have hRn := schurApprox_analytic_mapsTo_and_taylor n s (hs 0 (mem_ball_self zero_lt_one))
            (fun j _ => hlt j)
          exact (mem_ball_zero_iff.mp (hRn.2.1 hu)).le)
      exact mem_closedBall_zero_iff.mpr hnorm_le
    have h0_lt : ‖s 0‖ < 1 := hlt 0
    intro u hu
    by_contra hge
    have heq1 : ‖s u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp (hclosed hu))
      (not_lt.mp (by simpa [mem_ball_zero_iff] using hge))
    have hmax : IsMaxOn (norm ∘ s) (ball (0 : ℂ) 1) u := fun v hv => by
      dsimp only [Function.comp_apply]; rw [heq1]; exact mem_closedBall_zero_iff.mp (hclosed hv)
    have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball 0 1).isPreconnected isOpen_ball hs.differentiableOn hu hmax
    have : ‖s 0‖ = 1 := by rw [hconst (mem_ball_self zero_lt_one)]; dsimp only [Function.const_apply]; exact heq1
    linarith

/-- **`GRH60a.4b` (`GRH23` Pick PSD + `GRH6` / `GRH2b2` / `GRH34` `900`-Bisected Li & Schur Weld):**
    1. For every `s` analytic on `ball 0 1`: `IsKernelHermitianPSD (schurPickKernel s) (ball 0 1)` implies
       `∀ k, ‖schurParam s k‖ ≤ 1`, and conversely `(∀ k, ‖schurParam s k‖ < 1)` implies `IsKernelHermitianPSD (schurPickKernel s)`
       (while any `1 < ‖s u₀‖` refutes Pick PSD);
    2. Direct equivalence chain for `RiemannHypothesisTarget` and `GeneralizedRiemannHypothesisTarget`
       through `GRH2.2` (`liLogDerivCoeff`), `GRH34` `900`-bisected `squarorial30Anchor` Li limsup `≤ 1`,
       and `GRH2b2` `6!`-bisected Laguerre limsup `≤ 1`, plus Schur-detector equivalence. -/
theorem schurContraction_pickPSD_and_900_bisected_li_weld :
    (∀ {s : ℂ → ℂ}, AnalyticOnNhd ℂ s (ball 0 1) →
      (IsKernelHermitianPSD (schurPickKernel s) (ball 0 1) → ∀ k : ℕ, ‖schurParam s k‖ ≤ 1) ∧
      ((∀ k : ℕ, ‖schurParam s k‖ < 1) → IsKernelHermitianPSD (schurPickKernel s) (ball 0 1))) ∧
    (∀ {s : ℂ → ℂ} {u₀ : ℂ}, u₀ ∈ ball (0 : ℂ) 1 → 1 < ‖s u₀‖ →
      ¬ IsKernelHermitianPSD (schurPickKernel s) (ball 0 1)) ∧
    ((RiemannHypothesisTarget ↔
        ∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
                primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
            atTop ≤ 1) ∧
      (GeneralizedRiemannHypothesisTarget ↔
        (∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
                primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
            atTop ≤ 1) ∧
        (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
          ∀ δ : ℝ, 0 < δ →
            limsup (fun n : ℕ =>
              ((‖primeLaguerrePrefixAnchor squarorial30Anchor (fun m => χ m) δ n +
                  primeLaguerreWaveAnchor squarorial30Anchor (fun m => χ m) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
              atTop ≤ 1))) ∧
    (∀ {H s : ℂ → ℂ}, AnalyticOnNhd ℂ H (ball 0 1) → H 0 ≠ 0 →
      AnalyticOnNhd ℂ s (ball 0 1) → (∀ k : ℕ, ‖schurParam s k‖ ≠ 1) →
      ((∀ u : ℂ, ‖u‖ < 1 → H u ≠ 0) ↔ MapsTo s (ball 0 1) (closedBall 0 1)) →
      (limsup (fun n : ℕ => ((‖liLogDerivCoeff H n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 ↔
        IsKernelHermitianPSD (schurPickKernel s) (ball 0 1)) ∧
      (IsKernelHermitianPSD (schurPickKernel s) (ball 0 1) ↔ ∀ k : ℕ, ‖schurParam s k‖ ≤ 1)) := by
  refine ⟨fun {s} hs => ⟨fun hpsd k => ?_, fun hlt => ?_⟩,
    fun {s u₀} hu hs1 => (pick_pole_and_diagonal_refute_psd.1 s hu hs1).2.2,
    ⟨generalized_squarorial_dft_orthogonality_and_900_weil_bridge.2.2.2.2.2.1,
     generalized_squarorial_dft_orthogonality_and_900_weil_bridge.2.2.2.2.2.2⟩,
    fun {H s} hH hH0 hs hne1 hdet => ?_⟩
  · have hmap : MapsTo s (ball 0 1) (closedBall 0 1) := fun u hu =>
      mem_closedBall_zero_iff.mpr ((schurPick_iff_mapsTo_unitBall hs).mpr hpsd u hu)
    exact (schur_1917_contraction_and_iterated_params.2.2 hs).1 hmap k
  · have hmap := (schur_1917_contraction_and_iterated_params.2.2 hs).2 hlt
    exact (schurPick_iff_mapsTo_unitBall hs).mp fun u hu => (mem_ball_zero_iff.mp (hmap hu)).le
  · have hpick : MapsTo s (ball 0 1) (closedBall 0 1) ↔ IsKernelHermitianPSD (schurPickKernel s) (ball 0 1) := by
      simpa [MapsTo, mem_closedBall_zero_iff] using schurPick_iff_mapsTo_unitBall hs
    have hli : (∀ u : ℂ, ‖u‖ < 1 → H u ≠ 0) ↔
        limsup (fun n : ℕ => ((‖liLogDerivCoeff H n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 :=
      unitDisk_nonzero_iff_li_limsup_le_one hH hH0
    refine ⟨hli.symm.trans (hdet.trans hpick), hpick.symm.trans ⟨fun hmap k => ?_, fun hle => ?_⟩⟩
    · exact (schur_1917_contraction_and_iterated_params.2.2 hs).1 hmap k
    · have hlt : ∀ k : ℕ, ‖schurParam s k‖ < 1 := fun k => lt_of_le_of_ne (hle k) (hne1 k)
      exact fun u hu => ball_subset_closedBall ((schur_1917_contraction_and_iterated_params.2.2 hs).2 hlt hu)

end

#print axioms schur_1917_contraction_and_iterated_params
#print axioms schurContraction_pickPSD_and_900_bisected_li_weld

end ExactFlickerTheorem.RiemannHypothesis.Research.SchurContractionAndGrenanderSzegoLimitEngine
