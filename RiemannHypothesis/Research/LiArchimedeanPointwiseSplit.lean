module

public import RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanPointwiseSplit

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators NNReal ENNReal
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion

@[expose] public section

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS (SHIFTED ABSORBERS, ARCHIMEDEAN DIGAMMA,
--            POLE-CLEAR COEFFICIENTS & 6! = 720 BISECTED LAGUERRE CHANNELS)
-- ============================================================================

/-- Taylor coefficient `(n!)⁻¹ * f^{(n)}(0)` of any `f : ℂ → ℂ` at the origin. -/
noncomputable def originTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((Nat.factorial n : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0

/-- Shifted unit-disk completed Riemann Xi absorber `H_{ξ,δ}(u) = ξ(δ + 1/(1-u))`,
    mapping `Re(s) > 1/2 + δ` bijectively onto `Metric.ball 0 1` with `H_{ξ,δ}(0) = ξ(1+δ) ≠ 0`. -/
noncomputable def shiftedXiUnitDiskH (δ : ℝ) (u : ℂ) : ℂ :=
  completedXiAbsorber (shiftedMobiusS δ u * (1 - shiftedMobiusS δ u))

/-- Shifted unit-disk completed character absorber `H_{χ,δ}(u) = generalCharAbsorber N χ (δ + 1/(1-u))`,
    mapping `Re(s) > 1/2 + δ` bijectively onto `Metric.ball 0 1` with `H_{χ,δ}(0) ≠ 0`. -/
noncomputable def shiftedCharUnitDiskH (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (δ : ℝ) (u : ℂ) : ℂ :=
  generalCharAbsorber N χ (shiftedMobiusS δ u)

/-- Exact Archimedean logarithmic-derivative term for a primitive character `χ mod N`
    with parity `a ∈ {0, 1}` at shift `δ > 0`:
    `(1/(1-u)^2) * ((1/2) * (log N - log π) + (1/2) * digamma ((δ + 1/(1-u) + a)/2))`. -/
noncomputable def archimedeanCharLogDeriv (N : ℕ) (a : ℂ) (δ : ℝ) (u : ℂ) : ℂ :=
  (1 / (1 - u) ^ 2) *
    ((1 / 2 : ℂ) * (Complex.log (N : ℂ) - Complex.log (Real.pi : ℂ)) +
      (1 / 2 : ℂ) * Complex.digamma ((shiftedMobiusS δ u + a) / 2))

/-- Exact pole-free Archimedean logarithmic-derivative term for `shiftedXiUnitDiskH δ`
    (combining `1/s`, `-log(π)/2`, and `digamma(s/2)/2`, separating out `1/(s-1)` cleanly). -/
noncomputable def archimedeanXiLogDerivNoPole (δ : ℝ) (u : ℂ) : ℂ :=
  (1 / (1 - u) ^ 2) *
    (1 / shiftedMobiusS δ u - (1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) +
      (1 / 2 : ℂ) * Complex.digamma (shiftedMobiusS δ u / 2))

/-- Exact closed-form Taylor coefficient of the pole-clearing factor
    `1 / ((shiftedMobiusS δ u - 1) * (1 - u)^2) = ∑_{n ≥ 0} (1 - (-(1-δ)/δ)^{n+1}) u^n`,
    explicitly isolating the `RH-GUARD-08` pole cancellation on `ζ(s)`. -/
noncomputable def xiPoleClearCoeff (δ : ℝ) (n : ℕ) : ℂ :=
  1 - (-((1 - (δ : ℂ)) / (δ : ℂ))) ^ (n + 1)

/-- Aggregated `n`-th prime-power Laguerre coefficient `∑' m, regulatedFTDMLaguerreCoeff w δ n m`. -/
noncomputable def primeLaguerreTotalCoeff (w : ℕ → ℂ) (δ : ℝ) (n : ℕ) : ℂ :=
  ∑' m : ℕ, regulatedFTDMLaguerreCoeff w δ n m

/-- Jesse's `6! = 720` Lighthouse prefix `[0, 720)` contribution to the `n`-th Laguerre coefficient. -/
noncomputable def primeLaguerrePrefix6Fact (w : ℕ → ℂ) (δ : ℝ) (n : ℕ) : ℂ :=
  ftdmPrefixSum lighthouseFactorial6Anchor (regulatedFTDMLaguerreCoeff w δ n)

/-- Jesse's `6! = 720` Lighthouse wave tail `[720, ∞)` contribution to the `n`-th Laguerre coefficient. -/
noncomputable def primeLaguerreWave6Fact (w : ℕ → ℂ) (δ : ℝ) (n : ℕ) : ℂ :=
  ftdmWaveTailSum lighthouseFactorial6Anchor (regulatedFTDMLaguerreCoeff w δ n)

-- ============================================================================
-- SECTION 2 (`GRH2b.1`): SHIFTED ABSORBER ANALYTICITY & ALL-`δ` GRH / RH IFF
-- ============================================================================

private theorem norm_lt_one_iff_one_div_one_sub_re_gt_half {u : ℂ} (hu1 : u ≠ 1) :
    ‖u‖ < 1 ↔ (1 / 2 : ℝ) < (1 / (1 - u)).re := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  set s : ℂ := 1 / (1 - u)
  have hs0 : s ≠ 0 := div_ne_zero one_ne_zero h1u
  have hu_eq : mobiusUnitDiskU s = u := by
    unfold mobiusUnitDiskU; dsimp only [s]; field_simp [h1u]; ring
  have hns_iff : ‖u‖ < 1 ↔ Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg u]
  rw [hns_iff, ← hu_eq]
  exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.symm

private theorem shiftedMobiusS_re_gt_half_add_delta {δ : ℝ} {u : ℂ} (hu : ‖u‖ < 1) :
    1 / 2 + δ < (shiftedMobiusS δ u).re := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  have hre := (norm_lt_one_iff_one_div_one_sub_re_gt_half hu1).mp hu
  unfold shiftedMobiusS
  rw [Complex.add_re, Complex.ofReal_re]
  linarith

private theorem hasDerivAt_shiftedMobiusS (δ : ℝ) {u : ℂ} (h1u : 1 - u ≠ 0) :
    HasDerivAt (shiftedMobiusS δ) (1 / (1 - u) ^ 2) u := by
  unfold shiftedMobiusS
  have hsub : HasDerivAt (fun z : ℂ => 1 - z) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℂ)
  have hdiv : HasDerivAt (fun z : ℂ => (1 : ℂ) / (1 - z)) (1 / (1 - u) ^ 2) u := by
    have hd := (hasDerivAt_const u (1 : ℂ)).div hsub h1u
    convert hd using 1
    ring
  simpa using hdiv.const_add (δ : ℂ)

/-- Subdisk convergence bound: `‖u‖ < δ / (1 + δ)` implies `1 < Re(shiftedMobiusS δ u)` and `‖u‖ < 1`. -/
theorem shiftedMobiusS_re_gt_one_of_ball {δ : ℝ} (hδ : 0 < δ) {u : ℂ}
    (hu : ‖u‖ < δ / (1 + δ)) :
    1 < (shiftedMobiusS δ u).re ∧ ‖u‖ < 1 := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hu1 : ‖u‖ < 1 := lt_trans hu ((div_lt_one h1δ_pos).mpr (by linarith))
  have h1u_pos : 0 < 1 - ‖u‖ := by linarith
  have h1u_le : 1 - ‖u‖ ≤ ‖1 - u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at htri; exact htri
  have h1u_ne : 1 - u ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1u_le; linarith
  have hratio_lt : ‖u / (1 - u)‖ < δ := by
    rw [norm_div]
    have hdiv_le : ‖u‖ / ‖1 - u‖ ≤ ‖u‖ / (1 - ‖u‖) :=
      div_le_div_of_nonneg_left (norm_nonneg u) h1u_pos h1u_le
    have hlt_d : ‖u‖ / (1 - ‖u‖) < δ := by
      rw [div_lt_iff₀ h1u_pos]
      have hmul := (lt_div_iff₀ h1δ_pos).mp hu
      linarith
    exact lt_of_le_of_lt hdiv_le hlt_d
  have hsplit : shiftedMobiusS δ u = ((1 + δ : ℝ) : ℂ) + u / (1 - u) := by
    unfold shiftedMobiusS; push_cast; field_simp [h1u_ne]; ring
  have hre : (shiftedMobiusS δ u).re = 1 + δ + (u / (1 - u)).re := by
    rw [hsplit, Complex.add_re, Complex.ofReal_re]
  have hre_ge : -‖u / (1 - u)‖ ≤ (u / (1 - u)).re :=
    neg_le.mp ((Complex.re_le_norm (-(u / (1 - u)))).trans (by rw [norm_neg]))
  exact ⟨by linarith, hu1⟩

/-- **`GRH2b.1` (Shifted-Disk Analyticity & Exact All-`δ > 0` RH / GRH Li Equivalences):**
    1. For every `δ > 0`, `shiftedXiUnitDiskH δ` and every primitive `shiftedCharUnitDiskH N χ δ`
       are analytic on `Metric.ball 0 1` and nonzero at `0`;
    2. `RiemannHypothesisTarget` holds iff for EVERY `δ > 0`,
       `limsup ‖liLogDerivCoeff (shiftedXiUnitDiskH δ) n‖^{1/n} ≤ 1`;
    3. For every `N ≥ 2` and primitive `χ`, `GRH(χ)` holds iff for EVERY `δ > 0`,
       `limsup ‖liLogDerivCoeff (shiftedCharUnitDiskH N χ δ) n‖^{1/n} ≤ 1`. -/
theorem shifted_absorbers_analytic_and_grh_iff_all_delta_limsup :
    (∀ {δ : ℝ}, 0 < δ →
      AnalyticOnNhd ℂ (shiftedXiUnitDiskH δ) (Metric.ball 0 1) ∧
      shiftedXiUnitDiskH δ 0 ≠ 0) ∧
    (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ∀ {δ : ℝ}, 0 < δ →
        AnalyticOnNhd ℂ (shiftedCharUnitDiskH N χ δ) (Metric.ball 0 1) ∧
        shiftedCharUnitDiskH N χ δ 0 ≠ 0) ∧
    (RiemannHypothesisTarget ↔
      ∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ => ((‖liLogDerivCoeff (shiftedXiUnitDiskH δ) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ∧
    (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ↔
        ∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖liLogDerivCoeff (shiftedCharUnitDiskH N χ δ) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1)) := by
  have hxi_an : ∀ {δ : ℝ}, 0 < δ →
      AnalyticOnNhd ℂ (shiftedXiUnitDiskH δ) (Metric.ball 0 1) ∧ shiftedXiUnitDiskH δ 0 ≠ 0 := by
    intro δ hδ
    have hdiff_xi : Differentiable ℂ completedXiAbsorber := xiUnitDiskH_analyticOn_unitDisk.1
    have han : AnalyticOnNhd ℂ (shiftedXiUnitDiskH δ) (Metric.ball 0 1) := by
      refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) Metric.isOpen_ball
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => by
        have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
        rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hs := (hasDerivAt_shiftedMobiusS δ h1u).differentiableAt
      have hpoly := hs.mul ((differentiableAt_const (1 : ℂ)).sub hs)
      exact ((hdiff_xi _).comp u hpoly).differentiableWithinAt
    have h0_ne : shiftedXiUnitDiskH δ 0 ≠ 0 := by
      unfold shiftedXiUnitDiskH shiftedMobiusS
      rw [sub_zero, div_one]
      set s0 : ℂ := (δ : ℂ) + 1
      have hs0_re : 1 < s0.re := by dsimp only [s0]; simp [hδ]
      have hs0_ne0 : s0 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0_re; linarith
      have hs0_ne1 : s0 ≠ 1 := fun h => by rw [h, Complex.one_re] at hs0_re; linarith
      rw [completedXiAbsorber_eq_completedRiemannZeta hs0_ne0 hs0_ne1]
      have hz_ne : riemannZeta s0 ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs0_re.le
      have hc_ne : completedRiemannZeta s0 ≠ 0 := fun h0 => hz_ne (by
        rw [riemannZeta_def_of_ne_zero hs0_ne0, h0, zero_div])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0_ne0) (sub_ne_zero.mpr hs0_ne1)) hc_ne
    exact ⟨han, h0_ne⟩
  have hchar_an : ∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ∀ {δ : ℝ}, 0 < δ →
        AnalyticOnNhd ℂ (shiftedCharUnitDiskH N χ δ) (Metric.ball 0 1) ∧
        shiftedCharUnitDiskH N χ δ 0 ≠ 0 := by
    intro N _ hN2 χ h_prim δ hδ
    have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hχ_ne1 : χ ≠ 1 := fun h => by
      rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
    have hdiff_c := (generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 h_prim).1
    have han : AnalyticOnNhd ℂ (shiftedCharUnitDiskH N χ δ) (Metric.ball 0 1) := by
      refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) Metric.isOpen_ball
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => by
        have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
        rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
      exact ((hdiff_c _).comp u (hasDerivAt_shiftedMobiusS δ h1u).differentiableAt).differentiableWithinAt
    have h0_ne : shiftedCharUnitDiskH N χ δ 0 ≠ 0 := by
      unfold shiftedCharUnitDiskH shiftedMobiusS
      rw [sub_zero, div_one]
      set s0 : ℂ := (δ : ℂ) + 1
      have hs0_re : 1 < s0.re := by dsimp only [s0]; simp [hδ]
      have hs0_ne0 : s0 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0_re; linarith
      rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim s0).1]
      have hL_ne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hs0_re.le
      have hc_ne : DirichletCharacter.completedLFunction χ s0 ≠ 0 := fun h0 => hL_ne (by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s0 (Or.inl hs0_ne0), h0, zero_div])
      exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_c0) hc_ne
    exact ⟨han, h0_ne⟩
  refine ⟨hxi_an, hchar_an, ?_, ?_⟩
  · constructor
    · intro hRH δ hδ
      rw [← unitDisk_nonzero_iff_li_limsup_le_one (hxi_an hδ).1 (hxi_an hδ).2]
      intro u hu
      have hs_re : 1 / 2 + δ < (shiftedMobiusS δ u).re := shiftedMobiusS_re_gt_half_add_delta hu
      set s : ℂ := shiftedMobiusS δ u
      have hs_half : 1 / 2 < s.re := by linarith
      have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_half; linarith
      have hu0_lt : ‖mobiusUnitDiskU s‖ < 1 := by
        have hns := (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mp hs_half
        rw [Complex.normSq_eq_norm_sq] at hns; nlinarith [norm_nonneg (mobiusUnitDiskU s)]
      have hnz := (riemannHypothesisTarget_iff_unitDisk_nonzero.mp hRH) (mobiusUnitDiskU s) hu0_lt
      rw [xiUnitDiskH_origin_and_circle_ray.2.1 s hs0] at hnz
      exact hnz
    · intro hall
      rw [riemannHypothesisTarget_iff_unitDisk_nonzero]
      intro u hu
      by_cases hu0 : u = 0
      · rw [hu0]; exact xiUnitDiskH_analyticOn_unitDisk.2.2.2
      · have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
        have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
        set s : ℂ := 1 / (1 - u)
        have hs0 : s ≠ 0 := div_ne_zero one_ne_zero h1u
        have hs_re : 1 / 2 < s.re := (norm_lt_one_iff_one_div_one_sub_re_gt_half hu1).mp hu
        set δ : ℝ := (s.re - 1 / 2) / 2
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        have hsd_re : 1 / 2 < (s - (δ : ℂ)).re := by
          rw [Complex.sub_re, Complex.ofReal_re]; dsimp only [δ]; linarith
        have hsd_ne0 : s - (δ : ℂ) ≠ 0 := fun h => by rw [h, Complex.zero_re] at hsd_re; linarith
        set v : ℂ := shiftedMobiusU δ s
        have hv1 : v ≠ 1 := by
          dsimp only [v, shiftedMobiusU]
          intro h1
          have h0 : 1 / (s - (δ : ℂ)) = 0 := by linear_combination -h1
          exact div_ne_zero one_ne_zero hsd_ne0 h0
        have hv_lt : ‖v‖ < 1 := by
          rw [norm_lt_one_iff_one_div_one_sub_re_gt_half hv1]
          have h1v : 1 / (1 - v) = s - (δ : ℂ) := by
            dsimp only [v, shiftedMobiusU]
            rw [show (1 : ℂ) - (1 - 1 / (s - (δ : ℂ))) = 1 / (s - (δ : ℂ)) by ring, one_div_one_div]
          rw [h1v]; exact hsd_re
        have hnz := (unitDisk_nonzero_iff_li_limsup_le_one (hxi_an hδ).1 (hxi_an hδ).2).mpr (hall δ hδ) v hv_lt
        have hsv : shiftedMobiusS δ v = s := by
          dsimp only [v, shiftedMobiusS, shiftedMobiusU]
          rw [show (1 : ℂ) - (1 - 1 / (s - (δ : ℂ))) = 1 / (s - (δ : ℂ)) by ring, one_div_one_div]; ring
        have hu_eq : mobiusUnitDiskU s = u := by
          unfold mobiusUnitDiskU; dsimp only [s]; field_simp [h1u]; ring
        rw [← hu_eq, xiUnitDiskH_origin_and_circle_ray.2.1 s hs0]
        unfold shiftedXiUnitDiskH at hnz
        rw [hsv] at hnz
        exact hnz
  · intro N _ hN2 χ h_prim
    rw [generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero.1 N hN2 χ h_prim]
    constructor
    · intro hdisk δ hδ
      rw [← unitDisk_nonzero_iff_li_limsup_le_one (hchar_an hN2 h_prim hδ).1 (hchar_an hN2 h_prim hδ).2]
      intro u hu
      have hs_re : 1 / 2 + δ < (shiftedMobiusS δ u).re := shiftedMobiusS_re_gt_half_add_delta hu
      set s : ℂ := shiftedMobiusS δ u
      have hs_half : 1 / 2 < s.re := by linarith
      have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_half; linarith
      have hu0_lt : ‖mobiusUnitDiskU s‖ < 1 := by
        have hns := (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mp hs_half
        rw [Complex.normSq_eq_norm_sq] at hns; nlinarith [norm_nonneg (mobiusUnitDiskU s)]
      have hnz := hdisk (mobiusUnitDiskU s) hu0_lt
      unfold generalCharUnitDiskH at hnz
      rw [show 1 / (1 - mobiusUnitDiskU s) = s by unfold mobiusUnitDiskU; field_simp [hs0]; ring] at hnz
      exact hnz
    · intro hall u hu
      have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
      set s : ℂ := 1 / (1 - u)
      have hs_re : 1 / 2 < s.re := (norm_lt_one_iff_one_div_one_sub_re_gt_half hu1).mp hu
      set δ : ℝ := (s.re - 1 / 2) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hsd_re : 1 / 2 < (s - (δ : ℂ)).re := by
        rw [Complex.sub_re, Complex.ofReal_re]; dsimp only [δ]; linarith
      have hsd_ne0 : s - (δ : ℂ) ≠ 0 := fun h => by rw [h, Complex.zero_re] at hsd_re; linarith
      set v : ℂ := shiftedMobiusU δ s
      have hv1 : v ≠ 1 := by
        dsimp only [v, shiftedMobiusU]
        intro h1
        have h0 : 1 / (s - (δ : ℂ)) = 0 := by linear_combination -h1
        exact div_ne_zero one_ne_zero hsd_ne0 h0
      have hv_lt : ‖v‖ < 1 := by
        rw [norm_lt_one_iff_one_div_one_sub_re_gt_half hv1]
        have h1v : 1 / (1 - v) = s - (δ : ℂ) := by
          dsimp only [v, shiftedMobiusU]
          rw [show (1 : ℂ) - (1 - 1 / (s - (δ : ℂ))) = 1 / (s - (δ : ℂ)) by ring, one_div_one_div]
        rw [h1v]; exact hsd_re
      have hnz := (unitDisk_nonzero_iff_li_limsup_le_one (hchar_an hN2 h_prim hδ).1
        (hchar_an hN2 h_prim hδ).2).mpr (hall δ hδ) v hv_lt
      have hsv : shiftedMobiusS δ v = s := by
        dsimp only [v, shiftedMobiusS, shiftedMobiusU]
        rw [show (1 : ℂ) - (1 - 1 / (s - (δ : ℂ))) = 1 / (s - (δ : ℂ)) by ring, one_div_one_div]; ring
      unfold shiftedCharUnitDiskH at hnz
      rw [hsv] at hnz
      exact hnz

-- ============================================================================
-- SECTION 3 (`GRH2b.2`): ARCHIMEDEAN DIGAMMA ANALYTICITY ON THE FULL UNIT DISK
-- ============================================================================

private theorem differentiableOn_digamma_re_pos :
    DifferentiableOn ℂ Complex.digamma {w : ℂ | 0 < w.re} := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hnot_neg : ∀ w ∈ {w : ℂ | 0 < w.re}, ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro w hw m heq
    have hre : w.re = -(m : ℝ) := by rw [heq]; simp
    have hpos : 0 < w.re := hw
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_diff : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} :=
    fun w hw => (Complex.differentiableAt_Gamma w (hnot_neg w hw)).differentiableWithinAt
  have hG'_diff : DifferentiableOn ℂ (deriv Complex.Gamma) {w : ℂ | 0 < w.re} :=
    hG_diff.deriv hopen
  intro w hw
  exact (hG'_diff w hw).div (hG_diff w hw) (Complex.Gamma_ne_zero (hnot_neg w hw))

/-- **`GRH2b.2` (Archimedean Digamma Pole-Freedom on the Open Unit Disk):**
    Every pole of `digamma ((δ + 1/(1-u) + a)/2)` sits on `(1, ∞)` outside `Metric.ball 0 1`.
    Hence BOTH `archimedeanCharLogDeriv N (a : ℂ) δ` (`0 ≤ a`) and `archimedeanXiLogDerivNoPole δ`
    are unconditionally `AnalyticOnNhd` on ALL of `Metric.ball 0 1` for every `δ > 0`! -/
theorem archimedean_digamma_analyticOn_unitDisk {δ : ℝ} (hδ : 0 < δ) :
    (∀ (N : ℕ) {a : ℝ}, 0 ≤ a →
      AnalyticOnNhd ℂ (archimedeanCharLogDeriv N (a : ℂ) δ) (Metric.ball 0 1)) ∧
    AnalyticOnNhd ℂ (archimedeanXiLogDerivNoPole δ) (Metric.ball 0 1) := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  constructor
  · intro N a ha
    refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) Metric.isOpen_ball
    have hu_lt : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hu_lt; exact lt_irrefl 1 hu_lt
    have hs_re : 1 / 2 + δ < (shiftedMobiusS δ u).re := shiftedMobiusS_re_gt_half_add_delta hu_lt
    have hw_re : 0 < ((shiftedMobiusS δ u + (a : ℂ)) / 2).re := by
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]; linarith
    have hdig_at : DifferentiableAt ℂ Complex.digamma ((shiftedMobiusS δ u + (a : ℂ)) / 2) :=
      differentiableOn_digamma_re_pos.differentiableAt (hopen.mem_nhds hw_re)
    have hs_at : DifferentiableAt ℂ (shiftedMobiusS δ) u := (hasDerivAt_shiftedMobiusS δ h1u).differentiableAt
    have harg_at : DifferentiableAt ℂ (fun z => (shiftedMobiusS δ z + (a : ℂ)) / 2) u :=
      (hs_at.add (differentiableAt_const _)).div_const 2
    have hfac_at : DifferentiableAt ℂ (fun z : ℂ => 1 / (1 - z) ^ 2) u :=
      (differentiableAt_const (1 : ℂ)).div (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2)
        (pow_ne_zero 2 h1u)
    exact (hfac_at.mul ((differentiableAt_const _).add
      ((differentiableAt_const _).mul (hdig_at.comp u harg_at)))).differentiableWithinAt
  · refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) Metric.isOpen_ball
    have hu_lt : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hu_lt; exact lt_irrefl 1 hu_lt
    have hs_re : 1 / 2 + δ < (shiftedMobiusS δ u).re := shiftedMobiusS_re_gt_half_add_delta hu_lt
    have hs_ne0 : shiftedMobiusS δ u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_re; linarith
    have hw_re : 0 < (shiftedMobiusS δ u / 2).re := by
      simp only [Complex.div_ofNat_re]; linarith
    have hdig_at : DifferentiableAt ℂ Complex.digamma (shiftedMobiusS δ u / 2) :=
      differentiableOn_digamma_re_pos.differentiableAt (hopen.mem_nhds hw_re)
    have hs_at : DifferentiableAt ℂ (shiftedMobiusS δ) u := (hasDerivAt_shiftedMobiusS δ h1u).differentiableAt
    have hfac_at : DifferentiableAt ℂ (fun z : ℂ => 1 / (1 - z) ^ 2) u :=
      (differentiableAt_const (1 : ℂ)).div (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2)
        (pow_ne_zero 2 h1u)
    have hinv_s : DifferentiableAt ℂ (fun z => 1 / shiftedMobiusS δ z) u :=
      (differentiableAt_const (1 : ℂ)).div hs_at hs_ne0
    exact (hfac_at.mul ((hinv_s.sub (differentiableAt_const _)).add
      ((differentiableAt_const _).mul (hdig_at.comp u (hs_at.div_const 2))))).differentiableWithinAt

-- ============================================================================
-- SECTION 4 (`GRH2b.3`): POINTWISE LOG-DERIVATIVE SPLIT & POLE-CLEAR SERIES
-- ============================================================================

private theorem logDeriv_eq_of_eventuallyEq {f g : ℂ → ℂ} {s : ℂ} (h : f =ᶠ[𝓝 s] g) :
    logDeriv f s = logDeriv g s := by
  rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

private theorem logDeriv_const_cpow_affine {c : ℂ} (hc : c ≠ 0) (k b s : ℂ) :
    logDeriv (fun z : ℂ => c ^ (k * z + b)) s = k * Complex.log c := by
  have hd : HasDerivAt (fun z : ℂ => k * z + b) k s := by
    simpa using ((hasDerivAt_id s).const_mul k).add_const b
  have hcp := hd.const_cpow (Or.inl hc)
  have hne : c ^ (k * s + b) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hc
  rw [logDeriv_apply, hcp.deriv]
  field_simp [hne]

private theorem logDeriv_Gammaℝ_shift {a s : ℂ} (hre : 0 < (s + a).re) :
    logDeriv (fun z : ℂ => Complex.Gammaℝ (z + a)) s =
      -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma ((s + a) / 2) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnot_neg : ∀ m : ℕ, (s + a) / 2 ≠ -(m : ℂ) := by
    intro m hm
    have h1 : ((s + a) / 2).re = -(m : ℝ) := by rw [hm]; simp
    have h2 : 0 < ((s + a) / 2).re := by simp only [Complex.div_ofNat_re]; linarith
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfun : (fun z : ℂ => Complex.Gammaℝ (z + a)) =
      fun z : ℂ => ((Real.pi : ℂ) ^ ((-(1 / 2 : ℂ)) * z + (-(a / 2)))) * Complex.Gamma ((z + a) / 2) := by
    funext z; rw [Complex.Gammaℝ_def]; congr 2; ring
  rw [hfun]
  have hf_ne : (Real.pi : ℂ) ^ ((-(1 / 2 : ℂ)) * s + (-(a / 2))) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hpi_ne
  have hg_ne : Complex.Gamma ((s + a) / 2) ≠ 0 := Complex.Gamma_ne_zero hnot_neg
  have hf_diff : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ ((-(1 / 2 : ℂ)) * z + (-(a / 2)))) s :=
    (((differentiableAt_id.const_mul _).add (differentiableAt_const _)).const_cpow (Or.inl hpi_ne))
  have hg_hd : HasDerivAt (fun z : ℂ => (z + a) / 2) (1 / 2 : ℂ) s := by
    simpa using ((hasDerivAt_id s).add_const a).div_const (2 : ℂ)
  have hg_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z + a) / 2)) s :=
    (Complex.differentiableAt_Gamma _ hnot_neg).comp s hg_hd.differentiableAt
  rw [logDeriv_fun_mul s hf_ne hg_ne hf_diff hg_diff,
    logDeriv_const_cpow_affine hpi_ne (-(1 / 2 : ℂ)) (-(a / 2)) s,
    hg_hd.logDeriv_Gamma hnot_neg]

/-- **`GRH2b.3` (Exact Pointwise Completed-Absorber Log-Derivative Split & Pole-Clearing Series):**
    For every `δ > 0` and every `u` in `‖u‖ < δ / (1 + δ)`:
    1. **Primitive Character `χ` (`2 ≤ N`, `a := if χ.Even then 0 else 1`):**
       `deriv (shiftedCharUnitDiskH N χ δ) u / shiftedCharUnitDiskH N χ δ u
          = archimedeanCharLogDeriv N a δ u + ∑' m, regulatedFTDMChannelTerm (fun m => χ m) δ u m`;
    2. **Principal `ξ` (`ζ(s)`):**
       `deriv (shiftedXiUnitDiskH δ) u / shiftedXiUnitDiskH δ u
          = archimedeanXiLogDerivNoPole δ u + 1 / ((shiftedMobiusS δ u - 1) * (1 - u)^2)
            + ∑' m, regulatedFTDMChannelTerm (fun _ => 1) δ u m`;
    3. **Exact Pole-Clearing Geometric Power Series on `‖u‖ < δ / (1 + δ)`:**
       `HasSum (fun n => xiPoleClearCoeff δ n * u ^ n) (1 / ((shiftedMobiusS δ u - 1) * (1 - u)^2))`. -/
theorem shifted_logDeriv_exact_pointwise_decomposition
    {δ : ℝ} (hδ : 0 < δ) {u : ℂ} (hu : ‖u‖ < δ / (1 + δ)) :
    (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      let a : ℂ := if χ.Even then 0 else 1
      deriv (shiftedCharUnitDiskH N χ δ) u / shiftedCharUnitDiskH N χ δ u =
        archimedeanCharLogDeriv N a δ u +
          ∑' m : ℕ, regulatedFTDMChannelTerm (fun m => χ m) δ u m) ∧
    (deriv (shiftedXiUnitDiskH δ) u / shiftedXiUnitDiskH δ u =
      archimedeanXiLogDerivNoPole δ u +
        1 / ((shiftedMobiusS δ u - 1) * (1 - u) ^ 2) +
        ∑' m : ℕ, regulatedFTDMChannelTerm (fun _ => 1) δ u m) ∧
    HasSum (fun n : ℕ => xiPoleClearCoeff δ n * u ^ n)
      (1 / ((shiftedMobiusS δ u - 1) * (1 - u) ^ 2)) := by
  obtain ⟨hs_re, hu1⟩ := shiftedMobiusS_re_gt_one_of_ball hδ hu
  set s : ℂ := shiftedMobiusS δ u
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hu1; exact lt_irrefl 1 hu1
  have hs_ne0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_re; linarith
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs_re; linarith
  have hds := hasDerivAt_shiftedMobiusS δ h1u
  have hagg := regulated_ftdm_laguerre_channel_aggregation_and_bisection hδ hu (fun _ => 1) (fun _ => by simp) 0
  refine ⟨?_, ?_, ?_⟩
  · intro N _ hN2 χ h_prim
    dsimp only
    set a : ℂ := if χ.Even then 0 else 1
    have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hχ_ne1 : χ ≠ 1 := fun h => by
      rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
    have ha_re : 0 ≤ a.re := by dsimp only [a]; split_ifs <;> norm_num
    have hsa_re : 0 < (s + a).re := by rw [Complex.add_re]; linarith
    have hL_ne : DirichletCharacter.LFunction χ s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hs_re.le
    have hL_diff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
      (DirichletCharacter.differentiable_LFunction hχ_ne1) s
    have hgam_eq : ∀ z : ℂ, χ.gammaFactor z = Complex.Gammaℝ (z + a) := fun z => by
      rcases χ.even_or_odd with he | ho
      · have ha0 : a = 0 := by dsimp only [a]; simp [he]
        rw [he.gammaFactor_def, ha0, add_zero]
      · have ha1 : a = 1 := by dsimp only [a]; simp [ho.not_even]
        rw [ho.gammaFactor_def, ha1]
    have hgam_ne : Complex.Gammaℝ (s + a) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsa_re
    have hgam_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ (z + a)) s := by
      have hnot_neg : ∀ m : ℕ, (s + a) / 2 ≠ -(m : ℂ) := fun m hm => by
        have h1 : ((s + a) / 2).re = -(m : ℝ) := by rw [hm]; simp
        have h2 : 0 < ((s + a) / 2).re := by simp only [Complex.div_ofNat_re]; linarith
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [show (fun z : ℂ => Complex.Gammaℝ (z + a)) =
          fun z => (Real.pi : ℂ) ^ (-(z + a) / 2) * Complex.Gamma ((z + a) / 2) from funext fun _ => Complex.Gammaℝ_def _]
      exact ((((differentiableAt_id.add (differentiableAt_const _)).neg.div_const 2).const_cpow (Or.inl hpi_ne)).mul
        ((Complex.differentiableAt_Gamma _ hnot_neg).comp s ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)))
    have hpow_ne : (N : ℂ) ^ ((1 / 2 : ℂ) * s + a / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_c0
    have hpow_diff : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ ((1 / 2 : ℂ) * z + a / 2)) s :=
      (((differentiableAt_id.const_mul _).add (differentiableAt_const _)).const_cpow (Or.inl hN_c0))
    have hgen_ev : generalCharAbsorber N χ =ᶠ[𝓝 s]
        fun z : ℂ => ((N : ℂ) ^ ((1 / 2 : ℂ) * z + a / 2)) *
          (Complex.Gammaℝ (z + a) * DirichletCharacter.LFunction χ z) := by
      filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by linarith : 0 < s.re)] with z hz
      have hz_pos : 0 < z.re := hz
      have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz_pos; linarith
      have hga_ne : χ.gammaFactor z ≠ 0 := by
        rw [hgam_eq z]
        exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re]; linarith)
      rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim z).1,
        show (z + a) / 2 = (1 / 2 : ℂ) * z + a / 2 by ring]
      congr 1
      have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0)
      rw [hgam_eq z] at hL hga_ne
      rw [hL, mul_div_cancel₀ _ hga_ne]
    have hlog_s : logDeriv (generalCharAbsorber N χ) s =
        (1 / 2 : ℂ) * (Complex.log (N : ℂ) - Complex.log (Real.pi : ℂ)) +
          (1 / 2 : ℂ) * Complex.digamma ((s + a) / 2) +
          deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
      have hgl_ne : Complex.Gammaℝ (s + a) * DirichletCharacter.LFunction χ s ≠ 0 :=
        mul_ne_zero hgam_ne hL_ne
      rw [logDeriv_eq_of_eventuallyEq hgen_ev,
        logDeriv_fun_mul (f := fun z : ℂ => (N : ℂ) ^ ((1 / 2 : ℂ) * z + a / 2))
          (g := fun z : ℂ => Complex.Gammaℝ (z + a) * DirichletCharacter.LFunction χ z)
          s hpow_ne hgl_ne hpow_diff (hgam_diff.mul hL_diff),
        logDeriv_fun_mul (f := fun z : ℂ => Complex.Gammaℝ (z + a))
          (g := DirichletCharacter.LFunction χ) s hgam_ne hL_ne hgam_diff hL_diff,
        logDeriv_const_cpow_affine hN_c0 (1 / 2 : ℂ) (a / 2) s,
        logDeriv_Gammaℝ_shift hsa_re, logDeriv_apply]
      ring
    have hcomp : deriv (shiftedCharUnitDiskH N χ δ) u / shiftedCharUnitDiskH N χ δ u =
        logDeriv (generalCharAbsorber N χ) s * (1 / (1 - u) ^ 2) := by
      have hdiff_g := (generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 h_prim).1 s
      have hd_comp : deriv (shiftedCharUnitDiskH N χ δ) u =
          deriv (generalCharAbsorber N χ) s * (1 / (1 - u) ^ 2) := by
        change deriv ((generalCharAbsorber N χ) ∘ shiftedMobiusS δ) u = _
        rw [deriv_comp u hdiff_g hds.differentiableAt, hds.deriv]
      rw [hd_comp, logDeriv_apply]
      unfold shiftedCharUnitDiskH
      ring
    rw [hcomp, hlog_s, hagg.2.2.2.2 χ]
    unfold archimedeanCharLogDeriv
    dsimp only [s, a]
    ring
  · have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hgam_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hgam_diff : DifferentiableAt ℂ Complex.Gammaℝ s := by
      have hnot_neg : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm => by
        have h1 : (s / 2).re = -(m : ℝ) := by rw [hm]; simp
        have h2 : 0 < (s / 2).re := by simp only [Complex.div_ofNat_re]; linarith
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [show Complex.Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Complex.Gammaℝ_def]
      exact (((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi_ne)).mul
        ((Complex.differentiableAt_Gamma _ hnot_neg).comp s (differentiableAt_id.div_const 2)))
    have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
    have hz_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs_ne1
    let ξs : ℂ → ℂ := fun z => completedXiAbsorber (z * (1 - z))
    have hξ_ev : ξs =ᶠ[𝓝 s] fun z : ℂ =>
        (1 / 2 : ℂ) * (z * ((z - 1) * (Complex.Gammaℝ z * riemannZeta z))) := by
      filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs_re] with z hz
      have hz_re : 1 < z.re := hz
      have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz_re; linarith
      have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz_re; linarith
      have hgz_ne : Complex.Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      dsimp only [ξs]
      rw [completedXiAbsorber_eq_completedRiemannZeta hz0 hz1, riemannZeta_def_of_ne_zero hz0,
        mul_div_cancel₀ _ hgz_ne]
      ring
    have hlog_ξs : logDeriv ξs s =
        1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) +
          (1 / 2 : ℂ) * Complex.digamma (s / 2) + deriv riemannZeta s / riemannZeta s := by
      have h1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub (differentiableAt_const 1)
      have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      have hgz_ne : Complex.Gammaℝ s * riemannZeta s ≠ 0 := mul_ne_zero hgam_ne hz_ne
      have h1gz_ne : (s - 1) * (Complex.Gammaℝ s * riemannZeta s) ≠ 0 := mul_ne_zero hs1_ne hgz_ne
      rw [logDeriv_eq_of_eventuallyEq hξ_ev,
        logDeriv_const_mul s (1 / 2 : ℂ) (by norm_num),
        logDeriv_fun_mul (f := fun z : ℂ => z)
          (g := fun z : ℂ => (z - 1) * (Complex.Gammaℝ z * riemannZeta z))
          s hs_ne0 h1gz_ne differentiableAt_id (h1.mul (hgam_diff.mul hz_diff)),
        logDeriv_fun_mul (f := fun z : ℂ => z - 1)
          (g := fun z : ℂ => Complex.Gammaℝ z * riemannZeta z)
          s hs1_ne hgz_ne h1 (hgam_diff.mul hz_diff),
        logDeriv_fun_mul (f := Complex.Gammaℝ) (g := riemannZeta)
          s hgam_ne hz_ne hgam_diff hz_diff]
      have hl_id : logDeriv (fun z : ℂ => z) s = 1 / s := by rw [logDeriv_apply, deriv_id'', one_div]
      have hl_sub : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
        rw [logDeriv_apply, ((hasDerivAt_id' s).sub_const (1 : ℂ)).deriv, one_div]
      have hl_gam : logDeriv Complex.Gammaℝ s =
          -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
        have h := logDeriv_Gammaℝ_shift (a := 0) (s := s) (by simp; linarith)
        simpa only [add_zero] using h
      rw [hl_id, hl_sub, hl_gam, logDeriv_apply]
      ring
    have hdiff_ξs : DifferentiableAt ℂ ξs s :=
      (xiUnitDiskH_analyticOn_unitDisk.1 _).comp s
        (differentiableAt_id.mul ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id))
    have hcomp : deriv (shiftedXiUnitDiskH δ) u / shiftedXiUnitDiskH δ u =
        logDeriv ξs s * (1 / (1 - u) ^ 2) := by
      have hd_comp : deriv (shiftedXiUnitDiskH δ) u = deriv ξs s * (1 / (1 - u) ^ 2) := by
        change deriv (ξs ∘ shiftedMobiusS δ) u = _
        rw [deriv_comp u hdiff_ξs hds.differentiableAt, hds.deriv]
      rw [hd_comp, logDeriv_apply]
      change deriv ξs s * (1 / (1 - u) ^ 2) / ξs s = _
      ring
    have h1s : (1 / (s - 1)) * (1 / (1 - u) ^ 2) = 1 / ((s - 1) * (1 - u) ^ 2) :=
      one_div_mul_one_div (s - 1) ((1 - u) ^ 2)
    rw [hcomp, hlog_ξs, hagg.2.2.2.1]
    unfold archimedeanXiLogDerivNoPole
    rw [show (1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma (s / 2) + deriv riemannZeta s / riemannZeta s) *
        (1 / (1 - u) ^ 2) =
      (1 / (1 - u) ^ 2) * (1 / s - (1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma (s / 2)) +
      (1 / (s - 1)) * (1 / (1 - u) ^ 2) +
      deriv riemannZeta s / riemannZeta s * (1 / (1 - u) ^ 2) by ring, h1s]
  · set q : ℂ := -((1 - (δ : ℂ)) / (δ : ℂ))
    have hq_norm : ‖q * u‖ < 1 := by
      rw [norm_mul]
      have hq_eq : ‖q‖ = |1 - δ| / δ := by
        dsimp only [q]
        rw [norm_neg, norm_div, show (1 - (δ : ℂ)) = ((1 - δ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
      rw [hq_eq]
      have habs_lt : |1 - δ| < 1 + δ := by
        rw [abs_lt]; constructor <;> linarith
      calc |1 - δ| / δ * ‖u‖
          ≤ |1 - δ| / δ * (δ / (1 + δ)) := by
            exact mul_le_mul_of_nonneg_left hu.le (div_nonneg (abs_nonneg _) hδ.le)
        _ = |1 - δ| / (1 + δ) := by field_simp [hδ.ne']
        _ < 1 := (div_lt_one (by linarith)).mpr habs_lt
    have hs1 : HasSum (fun n : ℕ => u ^ n) (1 - u)⁻¹ := hasSum_geometric_of_norm_lt_one hu1
    have hs2 : HasSum (fun n : ℕ => q * (q * u) ^ n) (q * (1 - q * u)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hq_norm).mul_left q
    have hdiff := hs1.sub hs2
    have hδC_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have h1qu_ne : 1 - q * u ≠ 0 := by
      intro h0; have : q * u = 1 := by linear_combination -h0
      rw [this, norm_one] at hq_norm; exact lt_irrefl 1 hq_norm
    have hden_eq : (s - 1) * (1 - u) ^ 2 = (1 - u) * ((δ : ℂ) * (1 - q * u)) := by
      dsimp only [s, shiftedMobiusS, q]
      field_simp [h1u, hδC_ne]
      ring
    have hlin : (δ : ℂ) * ((1 - q * u) - q * (1 - u)) = 1 := by
      dsimp only [q]
      field_simp [hδC_ne]
      ring
    have hsum_eq : (1 - u)⁻¹ - q * (1 - q * u)⁻¹ = 1 / ((s - 1) * (1 - u) ^ 2) := by
      rw [hden_eq]
      have hden_ne : (1 - u) * ((δ : ℂ) * (1 - q * u)) ≠ 0 :=
        mul_ne_zero h1u (mul_ne_zero hδC_ne h1qu_ne)
      rw [eq_div_iff hden_ne, sub_mul, inv_mul_cancel_left₀ h1u]
      have h2 : q * (1 - q * u)⁻¹ * ((1 - u) * ((δ : ℂ) * (1 - q * u))) =
          (δ : ℂ) * (q * (1 - u)) := by
        calc q * (1 - q * u)⁻¹ * ((1 - u) * ((δ : ℂ) * (1 - q * u)))
            = (δ : ℂ) * (q * (1 - u)) * ((1 - q * u)⁻¹ * (1 - q * u)) := by ring
          _ = (δ : ℂ) * (q * (1 - u)) * 1 := by rw [inv_mul_cancel₀ h1qu_ne]
          _ = (δ : ℂ) * (q * (1 - u)) := mul_one _
      rw [h2]
      linear_combination hlin
    rw [hsum_eq] at hdiff
    refine hdiff.congr_fun fun n => ?_
    unfold xiPoleClearCoeff
    rw [mul_pow, pow_succ']
    ring

end

#print axioms shiftedMobiusS_re_gt_one_of_ball
#print axioms shifted_absorbers_analytic_and_grh_iff_all_delta_limsup
#print axioms archimedean_digamma_analyticOn_unitDisk
#print axioms shifted_logDeriv_exact_pointwise_decomposition

end ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanPointwiseSplit
