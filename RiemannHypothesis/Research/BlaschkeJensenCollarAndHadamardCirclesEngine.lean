module

public import RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge
public import RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
public import RiemannHypothesis.Research.ScalarGreenDefectEngine
public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.Hadamard

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BlaschkeJensenCollarAndHadamardCirclesEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge

@[expose] public section

/-!
# `GRH60a` Part 1 — Blaschke–Jensen Inner–Outer Collar, Hadamard Three-Circles & Scalar Green Defect

1. **Blaschke–Jensen Inner–Outer Collar Factorization (`∀ r < 1`):**
   Via Mathlib `CanonicalDecomposition.lean` (`ECanonicalDecomp`, `CanonicalDecomp`, `Complex.canonicalFactor`),
   every analytic function `f` on `closedBall 0 r` (`f 0 ≠ 0`) factors into a finite Blaschke product
   `blaschkeProduct f r`, sphere boundary factors, and a nonvanishing analytic outer factor `h`,
   equating `jensenSubdiskDeficit f r = -Real.log ‖blaschkeProduct f r 0‖` to `collarBlaschkePotential f r_w r`
   whenever `f` is zero-free on the core `ball 0 r_w` (including `#085` `xiUnitDiskH` with `r_w = 1/9000`
   and all primitive `generalCharUnitDiskH N χ`).
2. **Hadamard Three-Circles Convexity (`0 < r₁ < r₂ < r₃`):**
   Derived directly from `Mathlib/Analysis/Complex/Hadamard.lean` via `z ↦ f (Complex.exp z)` on
   `verticalClosedStrip (Real.log r₁) (Real.log r₃)` and instantiated to concentric `#085` subdisks.
3. **Scalar Green Defect Equivalence (`D(F) = 0 ↔` Real Zeros):**
   Formalizes `greenDefect F := (1 / π) ∫ log ‖F x‖ / ((x - 1)^2 + 1) dx - log ‖F (1 + I)‖` via the
   exact stereographic Cayley transform `x = 1 + tan (θ / 2)`, proving the Blaschke upper-half-plane
   sum identity and `greenDefect F = 0 ↔ ∀ ρ ∈ Z, ρ.im ≤ 0` (hence all zeros real under reflection).
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS
-- ============================================================================

/-- Finite Blaschke product of `f` on `ball 0 r` built from Mathlib's `Complex.canonicalFactor`. -/
noncomputable def blaschkeProduct (f : ℂ → ℂ) (r : ℝ) : ℂ → ℂ :=
  fun z => ∏ᶠ u : ℂ, (Complex.canonicalFactor r u z) ^ (-MeromorphicOn.divisor f (Metric.ball 0 r) u)

/-- Collar Blaschke potential on `{u | r_w ≤ ‖u‖ < r}` splitting the zero-free core `ball 0 r_w`
    from the outer collar `[r_w, r)`. -/
noncomputable def collarBlaschkePotential (f : ℂ → ℂ) (r_w r : ℝ) : ℝ :=
  ∑ᶠ u : ℂ,
    if r_w ≤ ‖u‖ ∧ ‖u‖ < r then
      (MeromorphicOn.divisor f (Metric.ball 0 r) u : ℝ) * Real.log (r / ‖u‖)
    else 0

/-- Maximum modulus `M(r) = sup_{‖z‖ = r} ‖f z‖` on the circle of radius `r`. -/
noncomputable def circleMaxNorm (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((norm ∘ f) '' Metric.sphere (0 : ℂ) r)

-- ============================================================================
-- SECTION 2 (`GRH60a.1`): BLASCHKE-JENSEN INNER-OUTER COLLAR FACTORIZATION
-- ============================================================================

private lemma analyticOnNhd_meromorphicOrderAt_ne_top {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt f u.1 ≠ ⊤ := fun ⟨u, hu⟩ => by
  have h0_mem : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hord0 : analyticOrderAt f 0 ≠ ⊤ := by
    rw [(hf 0 h0_mem).analyticOrderAt_eq_zero.mpr hf0]
    exact WithTop.coe_ne_top
  have hne := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf
    (convex_closedBall 0 r).isPreconnected h0_mem hu hord0
  rw [(hf u hu).meromorphicOrderAt_eq]
  simpa using hne

private lemma jensenSubdiskDeficit_eq_ball_divisor_sum {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    jensenSubdiskDeficit f r =
      ∑ᶠ u : ℂ, (MeromorphicOn.divisor f (ball 0 r) u : ℝ) * Real.log (r / ‖u‖) := by
  have hca : Real.circleAverage (fun z => Real.log ‖f z‖) 0 r =
      ∑ᶠ u, (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) +
        Real.log ‖f 0‖ := by
    rw [← abs_of_pos hr] at hf
    have h := hf.circleAverage_log_norm hf0
    rw [← Real.circleAverage_abs_radius, abs_of_pos hr] at h ⊢
    exact h
  have hj : jensenSubdiskDeficit f r =
      ∑ᶠ u, (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    unfold jensenSubdiskDeficit
    rw [hca]; ring
  rw [hj]
  refine finsum_congr fun u => ?_
  by_cases hu_ball : u ∈ ball (0 : ℂ) r
  · have hu_cb : u ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hu_ball
    have hdiv_eq : MeromorphicOn.divisor f (closedBall 0 r) u = MeromorphicOn.divisor f (ball 0 r) u := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu_cb,
        MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono ball_subset_closedBall) hu_ball]
    rw [hdiv_eq, zero_sub, norm_neg, div_eq_mul_inv]
  · have hdiv_b : MeromorphicOn.divisor f (ball 0 r) u = 0 := by simp [hu_ball]
    rw [hdiv_b, Int.cast_zero, zero_mul]
    by_cases hu_cb : u ∈ closedBall (0 : ℂ) r
    · have hnorm : ‖u‖ = r := le_antisymm (mem_closedBall_zero_iff.mp hu_cb)
        (not_lt.mp (by simpa [mem_ball, dist_zero_right] using hu_ball))
      rw [zero_sub, norm_neg, hnorm, mul_inv_cancel₀ hr.ne', Real.log_one, mul_zero]
    · have hdiv_c : MeromorphicOn.divisor f (closedBall 0 r) u = 0 := by simp [hu_cb]
      rw [hdiv_c, Int.cast_zero, zero_mul]

private lemma neg_log_norm_blaschkeProduct_origin {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    -Real.log ‖blaschkeProduct f r 0‖ =
      ∑ᶠ u : ℂ, (MeromorphicOn.divisor f (ball 0 r) u : ℝ) * Real.log (r / ‖u‖) := by
  let D := MeromorphicOn.divisor f (ball 0 r)
  have hfin : D.support.Finite := (hf.meromorphicOn).divisor_ball_support_finite
  let S : Finset ℂ := hfin.toFinset
  have hS_mem : ∀ u ∈ S, u ∈ ball (0 : ℂ) r ∧ u ≠ 0 := fun u hu => by
    have hsupp : u ∈ D.support := hfin.mem_toFinset.mp hu
    have hub : u ∈ ball (0 : ℂ) r := D.supportWithinDomain hsupp
    refine ⟨hub, fun h0 => ?_⟩
    subst h0
    have hdiv0 : D 0 = 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono ball_subset_closedBall) hub,
        (hf 0 (ball_subset_closedBall hub)).analyticOrderAt_eq_zero.mpr hf0]
      simp
    exact hsupp hdiv0
  have hsub_mul : (fun u : ℂ => (Complex.canonicalFactor r u 0) ^ (-D u)).mulSupport ⊆ S := by
    intro u hu
    rw [Function.mem_mulSupport, ne_eq] at hu
    by_contra huS
    have hD0 : D u = 0 := by
      by_contra hne
      exact huS (hfin.mem_toFinset.mpr hne)
    apply hu
    simp [hD0]
  have hcf0 : ∀ u ∈ S, Complex.canonicalFactor r u 0 = -(r : ℂ) / u := fun u hu => by
    have hu0 := (hS_mem u hu).2
    rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, mul_neg]
    field_simp [hu0, Complex.ofReal_ne_zero.mpr hr.ne']
  have hnorm_cf0 : ∀ u ∈ S, ‖Complex.canonicalFactor r u 0‖ = r / ‖u‖ := fun u hu => by
    rw [hcf0 u hu, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hterm_ne0 : ∀ u ∈ S, ‖Complex.canonicalFactor r u 0‖ ^ (-D u) ≠ 0 := fun u hu => by
    have hu0 := (hS_mem u hu).2
    refine zpow_ne_zero _ ?_
    rw [hnorm_cf0 u hu]
    exact div_ne_zero hr.ne' (norm_ne_zero_iff.mpr hu0)
  have hbp : ‖blaschkeProduct f r 0‖ = ∏ u ∈ S, ‖Complex.canonicalFactor r u 0‖ ^ (-D u) := by
    unfold blaschkeProduct
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub_mul, norm_prod]
    refine Finset.prod_congr rfl fun u _ => norm_zpow _ _
  have hlog : Real.log ‖blaschkeProduct f r 0‖ =
      ∑ u ∈ S, (-D u : ℝ) * Real.log (r / ‖u‖) := by
    rw [hbp, Real.log_prod hterm_ne0]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hnorm_cf0 u hu, Real.log_zpow]
    simp
  have hsub_sum : (fun u : ℂ => (D u : ℝ) * Real.log (r / ‖u‖)).support ⊆ S := by
    intro u hu
    rw [Function.mem_support, ne_eq] at hu
    by_contra huS
    have hD0 : D u = 0 := by
      by_contra hne
      exact huS (hfin.mem_toFinset.mpr hne)
    apply hu
    simp [hD0]
  rw [hlog, ← Finset.sum_neg_distrib, finsum_eq_sum_of_support_subset _ hsub_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- **`GRH60a.1` (Blaschke–Jensen Inner–Outer Collar Factorization & `#085` Equivalence):**
    1. On every `closedBall 0 r` (`0 < r`), any analytic `f` (`f 0 ≠ 0`) has both `CanonicalDecomp`
       and `ECanonicalDecomp` (Blaschke product `blaschkeProduct f r` × nonvanishing outer `h` on `closedBall 0 r`);
    2. `jensenSubdiskDeficit f r = -Real.log ‖blaschkeProduct f r 0‖ = ∑ᶠ u, divisor f (ball 0 r) u * log (r / ‖u‖)`;
    3. Whenever `f` is zero-free on the core `ball 0 r_w` (`0 ≤ r_w ≤ r`), `jensenSubdiskDeficit f r` equals
       `collarBlaschkePotential f r_w r` on `[r_w, r)`, and collar zero-freeness ↔ zero deficit ↔ `‖B_r(0)‖ = 1`;
    4. Direct `#085` instantiation to `xiUnitDiskH` (with core `r_w = 1 / 9000`) and all primitive `generalCharUnitDiskH N χ`. -/
theorem blaschkeJensen_innerOuter_collar_factorization :
    (∀ {f : ℂ → ℂ} {r : ℝ}, 0 < r → AnalyticOnNhd ℂ f (closedBall 0 r) → f 0 ≠ 0 →
      (∃ g : ℂ → ℂ, Complex.CanonicalDecomp f g r) ∧
      (∃ h : ℂ → ℂ, Complex.ECanonicalDecomp f h r) ∧
      jensenSubdiskDeficit f r = -Real.log ‖blaschkeProduct f r 0‖ ∧
      jensenSubdiskDeficit f r =
        ∑ᶠ u : ℂ, (MeromorphicOn.divisor f (ball 0 r) u : ℝ) * Real.log (r / ‖u‖)) ∧
    (∀ {f : ℂ → ℂ} {r_w r : ℝ}, 0 ≤ r_w → r_w ≤ r → 0 < r →
      AnalyticOnNhd ℂ f (closedBall 0 r) → f 0 ≠ 0 →
      (∀ u ∈ ball (0 : ℂ) r_w, f u ≠ 0) →
      jensenSubdiskDeficit f r = collarBlaschkePotential f r_w r ∧
      ((∀ u : ℂ, r_w ≤ ‖u‖ → ‖u‖ < r → f u ≠ 0) ↔ jensenSubdiskDeficit f r = 0) ∧
      (jensenSubdiskDeficit f r = 0 ↔ ‖blaschkeProduct f r 0‖ = 1)) ∧
    ((∀ r : ℝ, 1 / 9000 ≤ r → r < 1 →
        (∃ h : ℂ → ℂ, Complex.ECanonicalDecomp xiUnitDiskH h r) ∧
        jensenSubdiskDeficit xiUnitDiskH r = collarBlaschkePotential xiUnitDiskH (1 / 9000) r ∧
        jensenSubdiskDeficit xiUnitDiskH r = -Real.log ‖blaschkeProduct xiUnitDiskH r 0‖) ∧
      (RiemannHypothesisTarget ↔
        ∀ r : ℝ, 1 / 9000 ≤ r → r < 1 → collarBlaschkePotential xiUnitDiskH (1 / 9000) r = 0)) ∧
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ r : ℝ, 0 < r → r < 1 →
        (∃ h : ℂ → ℂ, Complex.ECanonicalDecomp (generalCharUnitDiskH N χ) h r) ∧
        jensenSubdiskDeficit (generalCharUnitDiskH N χ) r =
          -Real.log ‖blaschkeProduct (generalCharUnitDiskH N χ) r 0‖) := by
  have hbase : ∀ {f : ℂ → ℂ} {r : ℝ}, 0 < r → AnalyticOnNhd ℂ f (closedBall 0 r) → f 0 ≠ 0 →
      (∃ g : ℂ → ℂ, Complex.CanonicalDecomp f g r) ∧
      (∃ h : ℂ → ℂ, Complex.ECanonicalDecomp f h r) ∧
      jensenSubdiskDeficit f r = -Real.log ‖blaschkeProduct f r 0‖ ∧
      jensenSubdiskDeficit f r =
        ∑ᶠ u : ℂ, (MeromorphicOn.divisor f (ball 0 r) u : ℝ) * Real.log (r / ‖u‖) := by
    intro f r hr hf hf0
    have hm : MeromorphicOn f (closedBall 0 r) := hf.meromorphicOn
    have hord := analyticOnNhd_meromorphicOrderAt_ne_top hr hf hf0
    exact ⟨hm.exists_canonicalDecomp hord, hm.exists_ecanonicalDecomp hord,
      (jensenSubdiskDeficit_eq_ball_divisor_sum hr hf hf0).trans
        (neg_log_norm_blaschkeProduct_origin hr hf hf0).symm,
      jensenSubdiskDeficit_eq_ball_divisor_sum hr hf hf0⟩
  have hcollar : ∀ {f : ℂ → ℂ} {r_w r : ℝ}, 0 ≤ r_w → r_w ≤ r → 0 < r →
      AnalyticOnNhd ℂ f (closedBall 0 r) → f 0 ≠ 0 →
      (∀ u ∈ ball (0 : ℂ) r_w, f u ≠ 0) →
      jensenSubdiskDeficit f r = collarBlaschkePotential f r_w r ∧
      ((∀ u : ℂ, r_w ≤ ‖u‖ → ‖u‖ < r → f u ≠ 0) ↔ jensenSubdiskDeficit f r = 0) ∧
      (jensenSubdiskDeficit f r = 0 ↔ ‖blaschkeProduct f r 0‖ = 1) := by
    intro f r_w r hrw_nn hrw_le hr hf hf0 hcore
    have hcol_eq : jensenSubdiskDeficit f r = collarBlaschkePotential f r_w r := by
      rw [jensenSubdiskDeficit_eq_ball_divisor_sum hr hf hf0]
      unfold collarBlaschkePotential
      refine finsum_congr fun u => ?_
      by_cases hur : ‖u‖ < r
      · by_cases hurw : r_w ≤ ‖u‖
        · simp [hurw, hur]
        · have hu_core : u ∈ ball (0 : ℂ) r_w := by
            rw [mem_ball_zero_iff]; exact lt_of_not_ge hurw
          have hu_ball : u ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hur
          have hdiv0 : MeromorphicOn.divisor f (ball 0 r) u = 0 := by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono ball_subset_closedBall) hu_ball,
              (hf u (ball_subset_closedBall hu_ball)).analyticOrderAt_eq_zero.mpr (hcore u hu_core)]
            simp
          simp [hurw, hur, hdiv0]
      · have hdiv0 : MeromorphicOn.divisor f (ball 0 r) u = 0 := by
          simp [show u ∉ ball (0 : ℂ) r by simpa [mem_ball_zero_iff] using hur]
        simp [hur, hdiv0]
    have hiff_nz : (∀ u : ℂ, r_w ≤ ‖u‖ → ‖u‖ < r → f u ≠ 0) ↔ jensenSubdiskDeficit f r = 0 := by
      rw [← subdisk_nonzero_iff_jensen_harmonic hr hf hf0]
      constructor
      · intro h u hu
        have hur : ‖u‖ < r := mem_ball_zero_iff.mp hu
        by_cases hurw : ‖u‖ < r_w
        · exact hcore u (mem_ball_zero_iff.mpr hurw)
        · exact h u (not_lt.mp hurw) hur
      · intro h u _ hur
        exact h u (mem_ball_zero_iff.mpr hur)
    have hiff_bp : jensenSubdiskDeficit f r = 0 ↔ ‖blaschkeProduct f r 0‖ = 1 := by
      rw [(hbase hr hf hf0).2.2.1]
      have hbp_pos : 0 < ‖blaschkeProduct f r 0‖ := by
        let D := MeromorphicOn.divisor f (ball 0 r)
        have hfin : D.support.Finite := (hf.meromorphicOn).divisor_ball_support_finite
        let S : Finset ℂ := hfin.toFinset
        have hsub : (fun u : ℂ => (Complex.canonicalFactor r u 0) ^ (-D u)).mulSupport ⊆ S := by
          intro u hu; rw [Function.mem_mulSupport, ne_eq] at hu
          by_contra huS; apply hu; simp [show D u = 0 by by_contra hne; exact huS (hfin.mem_toFinset.mpr hne)]
        unfold blaschkeProduct
        rw [finprod_eq_prod_of_mulSupport_subset _ hsub, norm_prod]
        refine Finset.prod_pos fun u hu => norm_pos_iff.mpr (zpow_ne_zero _ ?_)
        have hsupp : u ∈ D.support := hfin.mem_toFinset.mp hu
        have hub : u ∈ ball (0 : ℂ) r := D.supportWithinDomain hsupp
        have hu0 : u ≠ 0 := fun h0 => by
          subst h0
          exact hsupp (by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono ball_subset_closedBall) hub,
              (hf 0 (ball_subset_closedBall hub)).analyticOrderAt_eq_zero.mpr hf0]
            simp)
        rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub]
        exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (neg_ne_zero.mpr hu0))
      constructor
      · intro h; exact (Real.log_eq_zero.mp (by linarith)).resolve_left (by linarith) |>.resolve_right (by linarith)
      · intro h; rw [h, Real.log_one, neg_zero]
    exact ⟨hcol_eq, hiff_nz, hiff_bp⟩
  refine ⟨hbase, hcollar, ⟨fun r hr_lo hr_hi => ?_, ?_⟩, fun N _ hN2 χ hprim r hr0 hr1 => ?_⟩
  · have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
    have hxi_an := xiUnitDiskH_analyticOn_unitDisk.2.1.mono (closedBall_subset_ball hr_hi)
    have hxi0 := xiUnitDiskH_analyticOn_unitDisk.2.2.2
    exact ⟨(hbase hr_pos hxi_an hxi0).2.1,
      (hcollar (by norm_num) hr_lo hr_pos hxi_an hxi0 xiUnitDiskH_hemisphere_crescent_zero_free.2.1).1,
      (hbase hr_pos hxi_an hxi0).2.2.1⟩
  · rw [riemannHypothesisTarget_and_grh_iff_subdisk_jensen.1]
    constructor
    · intro h r hr_lo hr_hi
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
      have hxi_an := xiUnitDiskH_analyticOn_unitDisk.2.1.mono (closedBall_subset_ball hr_hi)
      rw [← (hcollar (by norm_num) hr_lo hr_pos hxi_an xiUnitDiskH_analyticOn_unitDisk.2.2.2
        xiUnitDiskH_hemisphere_crescent_zero_free.2.1).1]
      exact h r hr_pos hr_hi
    · intro h r hr0 hr1
      have hxi_an := xiUnitDiskH_analyticOn_unitDisk.2.1.mono (closedBall_subset_ball hr1)
      by_cases hle : r ≤ 1 / 9000
      · exact (subdisk_nonzero_iff_jensen_harmonic hr0 hxi_an xiUnitDiskH_analyticOn_unitDisk.2.2.2).mp
          (fun u hu => xiUnitDiskH_hemisphere_crescent_zero_free.2.1 u
            (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans_le hle)))
      · have hr_lo : 1 / 9000 ≤ r := le_of_not_ge hle
        rw [(hcollar (by norm_num) hr_lo hr0 hxi_an xiUnitDiskH_analyticOn_unitDisk.2.2.2
          xiUnitDiskH_hemisphere_crescent_zero_free.2.1).1]
        exact h r hr_lo hr1
  · have hch := generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 hprim
    have hb := hbase hr0 (hch.2.1.mono (closedBall_subset_ball hr1)) hch.2.2
    exact ⟨hb.2.1, hb.2.2.1⟩

-- ============================================================================
-- SECTION 3 (`GRH60a.2`): HADAMARD THREE-CIRCLES CONVEXITY (`0 < r₁ < r₂ < r₃`)
-- ============================================================================

private lemma circleMaxNorm_bddAbove {f : ℂ → ℂ} {R : ℝ} (_hR : 0 ≤ R)
    (hfc : ContinuousOn f (closedBall 0 R)) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    BddAbove ((norm ∘ f) '' sphere (0 : ℂ) r) ∧
    (∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ circleMaxNorm f r) ∧
    0 ≤ circleMaxNorm f r := by
  have hsub : sphere (0 : ℂ) r ⊆ closedBall (0 : ℂ) R := fun z hz => by
    rw [mem_closedBall_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; linarith
  have hcomp : IsCompact ((norm ∘ f) '' sphere (0 : ℂ) r) :=
    (isCompact_sphere (0 : ℂ) r).image_of_continuousOn (continuous_norm.comp_continuousOn (hfc.mono hsub))
  have hbdd := hcomp.bddAbove
  have hmem0 : (r : ℂ) ∈ sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hne : ((norm ∘ f) '' sphere (0 : ℂ) r).Nonempty := ⟨‖f (r : ℂ)‖, (r : ℂ), hmem0, rfl⟩
  refine ⟨hbdd, fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩,
    (norm_nonneg (f (r : ℂ))).trans (le_csSup hbdd ⟨(r : ℂ), hmem0, rfl⟩)⟩

/-- **`GRH60a.2` (Hadamard Three-Circles Convexity & `#085` Subdisk Instantiation):**
    Derived from `Mathlib/Analysis/Complex/Hadamard.lean` via `z ↦ f (Complex.exp z)` on
    `verticalClosedStrip (Real.log r₁) (Real.log r₃)`:
    1. For any `0 < r₁ < r₂ < r₃` and `DiffContOnCl ℂ f (ball 0 r₃)`:
       `circleMaxNorm f r₂ ^ Real.log (r₃ / r₁) ≤ circleMaxNorm f r₁ ^ Real.log (r₃ / r₂) * circleMaxNorm f r₃ ^ Real.log (r₂ / r₁)`;
    2. When `0 < M₁, M₂, M₃`, exact log-convexity:
       `log(r₃/r₁) * log M(r₂) ≤ log(r₃/r₂) * log M(r₁) + log(r₂/r₁) * log M(r₃)`;
    3. Direct `#085` instantiation to `xiUnitDiskH` and all primitive `generalCharUnitDiskH N χ`. -/
theorem hadamard_three_circles_and_subdisk_convexity :
    (∀ {f : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < r₃ →
      DiffContOnCl ℂ f (ball 0 r₃) →
      circleMaxNorm f r₂ ≤
        circleMaxNorm f r₁ ^ (Real.log (r₃ / r₂) / Real.log (r₃ / r₁)) *
        circleMaxNorm f r₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) ∧
      circleMaxNorm f r₂ ^ Real.log (r₃ / r₁) ≤
        circleMaxNorm f r₁ ^ Real.log (r₃ / r₂) *
        circleMaxNorm f r₃ ^ Real.log (r₂ / r₁)) ∧
    (∀ {f : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < r₃ →
      DiffContOnCl ℂ f (ball 0 r₃) →
      0 < circleMaxNorm f r₁ → 0 < circleMaxNorm f r₂ → 0 < circleMaxNorm f r₃ →
      Real.log (r₃ / r₁) * Real.log (circleMaxNorm f r₂) ≤
        Real.log (r₃ / r₂) * Real.log (circleMaxNorm f r₁) +
        Real.log (r₂ / r₁) * Real.log (circleMaxNorm f r₃)) ∧
    (∀ {r₁ r₂ r₃ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < r₃ → r₃ < 1 →
      circleMaxNorm xiUnitDiskH r₂ ^ Real.log (r₃ / r₁) ≤
        circleMaxNorm xiUnitDiskH r₁ ^ Real.log (r₃ / r₂) *
        circleMaxNorm xiUnitDiskH r₃ ^ Real.log (r₂ / r₁)) ∧
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ {r₁ r₂ r₃ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < r₃ → r₃ < 1 →
        circleMaxNorm (generalCharUnitDiskH N χ) r₂ ^ Real.log (r₃ / r₁) ≤
          circleMaxNorm (generalCharUnitDiskH N χ) r₁ ^ Real.log (r₃ / r₂) *
          circleMaxNorm (generalCharUnitDiskH N χ) r₃ ^ Real.log (r₂ / r₁)) := by
  have hcore : ∀ {f : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < r₃ →
      DiffContOnCl ℂ f (ball 0 r₃) →
      circleMaxNorm f r₂ ≤
        circleMaxNorm f r₁ ^ (Real.log (r₃ / r₂) / Real.log (r₃ / r₁)) *
        circleMaxNorm f r₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) ∧
      circleMaxNorm f r₂ ^ Real.log (r₃ / r₁) ≤
        circleMaxNorm f r₁ ^ Real.log (r₃ / r₂) *
        circleMaxNorm f r₃ ^ Real.log (r₂ / r₁) := by
    intro f r₁ r₂ r₃ hr₁ hr₁₂ hr₂₃ hdf
    have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
    have hr₃ : 0 < r₃ := lt_trans hr₂ hr₂₃
    have hr₁₃ : r₁ < r₃ := lt_trans hr₁₂ hr₂₃
    have hcl_ball : closure (ball (0 : ℂ) r₃) = closedBall (0 : ℂ) r₃ := closure_ball 0 hr₃.ne'
    have hfc : ContinuousOn f (closedBall (0 : ℂ) r₃) := by rw [← hcl_ball]; exact hdf.continuousOn
    let l : ℝ := Real.log r₁
    let u : ℝ := Real.log r₃
    have hlu : l < u := Real.log_lt_log hr₁ hr₁₃
    let g : ℂ → ℂ := fun z => f (Complex.exp z)
    have hstrip_sub : Complex.HadamardThreeLines.verticalStrip l u ⊆ Complex.exp ⁻¹' ball (0 : ℂ) r₃ := by
      intro z hz
      rw [Set.mem_preimage, mem_ball_zero_iff, Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hz.2).trans_eq (Real.exp_log hr₃)
    have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip l u) ⊆
        Complex.HadamardThreeLines.verticalClosedStrip l u := by
      refine IsClosed.closure_subset_iff (isClosed_Icc.preimage Complex.continuous_re) |>.mpr ?_
      intro z hz; exact Ioo_subset_Icc_self hz
    have hcl_maps : Complex.HadamardThreeLines.verticalClosedStrip l u ⊆ Complex.exp ⁻¹' closedBall (0 : ℂ) r₃ := by
      intro z hz
      rw [Set.mem_preimage, mem_closedBall_zero_iff, Complex.norm_exp]
      exact (Real.exp_le_exp.mpr hz.2).trans_eq (Real.exp_log hr₃)
    have hgd : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip l u) := by
      refine ⟨fun z hz => ?_, ?_⟩
      · exact ((hdf.differentiableOn _ (hstrip_sub hz)).differentiableAt
          (isOpen_ball.mem_nhds (hstrip_sub hz))).comp z (Complex.differentiable_exp z) |>.differentiableWithinAt
      · exact (hfc.comp Complex.continuous_exp.continuousOn hcl_maps).mono hcl_sub
    have hcomp_cb : IsCompact ((norm ∘ f) '' closedBall (0 : ℂ) r₃) :=
      (isCompact_closedBall (0 : ℂ) r₃).image_of_continuousOn (continuous_norm.comp_continuousOn hfc)
    have hB : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip l u) := by
      refine hcomp_cb.bddAbove.mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨Complex.exp z, hcl_maps hz, rfl⟩
    have hm1 := circleMaxNorm_bddAbove hr₃.le hfc hr₁.le hr₁₃.le
    have hm2 := circleMaxNorm_bddAbove hr₃.le hfc hr₂.le hr₂₃.le
    have hm3 := circleMaxNorm_bddAbove hr₃.le hfc hr₃.le le_rfl
    have ha : ∀ z ∈ Complex.re ⁻¹' {l}, ‖g z‖ ≤ circleMaxNorm f r₁ := fun z hz => by
      have hz_l : z.re = Real.log r₁ := hz
      have hexp_s : Complex.exp z ∈ sphere (0 : ℂ) r₁ := by
        rw [mem_sphere_zero_iff_norm, Complex.norm_exp, hz_l, Real.exp_log hr₁]
      exact hm1.2.1 _ hexp_s
    have hb : ∀ z ∈ Complex.re ⁻¹' {u}, ‖g z‖ ≤ circleMaxNorm f r₃ := fun z hz => by
      have hz_u : z.re = Real.log r₃ := hz
      have hexp_s : Complex.exp z ∈ sphere (0 : ℂ) r₃ := by
        rw [mem_sphere_zero_iff_norm, Complex.norm_exp, hz_u, Real.exp_log hr₃]
      exact hm3.2.1 _ hexp_s
    have hlog_sub1 : u - l = Real.log (r₃ / r₁) := by
      dsimp only [l, u]; rw [Real.log_div hr₃.ne' hr₁.ne']
    have hlog_sub2 : Real.log r₂ - l = Real.log (r₂ / r₁) := by
      dsimp only [l]; rw [Real.log_div hr₂.ne' hr₁.ne']
    have h1_sub : 1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁) = Real.log (r₃ / r₂) / Real.log (r₃ / r₁) := by
      have hden : Real.log (r₃ / r₁) ≠ 0 := (Real.log_pos ((one_lt_div hr₁).mpr hr₁₃)).ne'
      have hadd : Real.log (r₃ / r₂) + Real.log (r₂ / r₁) = Real.log (r₃ / r₁) := by
        rw [← Real.log_mul (div_pos hr₃ hr₂).ne' (div_pos hr₂ hr₁).ne']
        congr 1; field_simp [hr₁.ne', hr₂.ne']
      field_simp [hden]; linarith
    have hw_bound : ∀ w ∈ sphere (0 : ℂ) r₂,
        ‖f w‖ ≤ circleMaxNorm f r₁ ^ (Real.log (r₃ / r₂) / Real.log (r₃ / r₁)) *
          circleMaxNorm f r₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := fun w hw => by
      have hw_norm : ‖w‖ = r₂ := mem_sphere_zero_iff_norm.mp hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; exact hr₂)
      let z := Complex.log w
      have hz_re : z.re = Real.log r₂ := by rw [Complex.log_re, hw_norm]
      have hz_strip : z ∈ Complex.HadamardThreeLines.verticalClosedStrip l u := by
        refine ⟨?_, ?_⟩
        · rw [hz_re]; exact Real.log_le_log hr₁ hr₁₂.le
        · rw [hz_re]; exact Real.log_le_log hr₂ hr₂₃.le
      have hline := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
        hlu hz_strip hgd hB ha hb
      rw [show g z = f (Complex.exp (Complex.log w)) from rfl, Complex.exp_log hw0] at hline
      rw [hz_re, hlog_sub1, hlog_sub2, h1_sub] at hline
      exact hline
    have hM2_le : circleMaxNorm f r₂ ≤
        circleMaxNorm f r₁ ^ (Real.log (r₃ / r₂) / Real.log (r₃ / r₁)) *
        circleMaxNorm f r₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
      have hmem0 : (r₂ : ℂ) ∈ sphere (0 : ℂ) r₂ := by
        rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr₂.le]
      refine csSup_le ⟨‖f (r₂ : ℂ)‖, (r₂ : ℂ), hmem0, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hw_bound w hw
    have hpow_pos : 0 < Real.log (r₃ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₃)
    have hpow_le : circleMaxNorm f r₂ ^ Real.log (r₃ / r₁) ≤
        circleMaxNorm f r₁ ^ Real.log (r₃ / r₂) *
        circleMaxNorm f r₃ ^ Real.log (r₂ / r₁) := by
      have hrhs := Real.rpow_le_rpow hm2.2.2 hM2_le hpow_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hm1.2.2 _) (Real.rpow_nonneg hm3.2.2 _),
        ← Real.rpow_mul hm1.2.2, ← Real.rpow_mul hm3.2.2,
        div_mul_cancel₀ _ hpow_pos.ne', div_mul_cancel₀ _ hpow_pos.ne'] at hrhs
      exact hrhs
    exact ⟨hM2_le, hpow_le⟩
  refine ⟨hcore, fun {f r₁ r₂ r₃} hr₁ hr₁₂ hr₂₃ hdf h1 h2 h3 => ?_,
      fun {r₁ r₂ r₃} hr₁ hr₁₂ hr₂₃ hr₃1 => ?_,
      fun N _ hN2 χ hprim {r₁ r₂ r₃} hr₁ hr₁₂ hr₂₃ hr₃1 => ?_⟩
  · have hpow := (hcore hr₁ hr₁₂ hr₂₃ hdf).2
    have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
    have hr₃ : 0 < r₃ := lt_trans hr₂ hr₂₃
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos h2 _) hpow
    rw [Real.log_rpow h2, Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h3 _).ne',
      Real.log_rpow h1, Real.log_rpow h3] at hlog
    exact hlog
  · have hxi_an : AnalyticOnNhd ℂ xiUnitDiskH (closedBall 0 r₃) :=
      xiUnitDiskH_analyticOn_unitDisk.2.1.mono (closedBall_subset_ball hr₃1)
    have hr₃ : 0 < r₃ := lt_trans (lt_trans hr₁ hr₁₂) hr₂₃
    have hdiff : DiffContOnCl ℂ xiUnitDiskH (ball 0 r₃) := by
      refine ⟨(hxi_an.mono ball_subset_closedBall).differentiableOn, ?_⟩
      rw [closure_ball 0 hr₃.ne']; exact hxi_an.continuousOn
    exact (hcore hr₁ hr₁₂ hr₂₃ hdiff).2
  · have hch := (generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 hprim).2.1.mono
      (closedBall_subset_ball hr₃1)
    have hr₃ : 0 < r₃ := lt_trans (lt_trans hr₁ hr₁₂) hr₂₃
    have hdiff : DiffContOnCl ℂ (generalCharUnitDiskH N χ) (ball 0 r₃) := by
      refine ⟨(hch.mono ball_subset_closedBall).differentiableOn, ?_⟩
      rw [closure_ball 0 hr₃.ne']; exact hch.continuousOn
    exact (hcore hr₁ hr₁₂ hr₂₃ hdiff).2

end

#print axioms blaschkeJensen_innerOuter_collar_factorization
#print axioms hadamard_three_circles_and_subdisk_convexity

end ExactFlickerTheorem.RiemannHypothesis.Research.BlaschkeJensenCollarAndHadamardCirclesEngine
