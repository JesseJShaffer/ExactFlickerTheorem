module

public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import Mathlib.Analysis.Analytic.RadiusLiminf
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators NNReal ENNReal
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber

@[expose] public section

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS (LI COEFFICIENTS, SHIFTED MÖBIUS, FTDM & 6!)
-- ============================================================================

/-- Unit-disk logarithmic-derivative Taylor coefficients at the origin:
    `liLogDerivCoeff H n = (n!)⁻¹ * (H'/H)^{(n)}(0)`, so `H'(u)/H(u) = ∑_{n ≥ 0} c_n u^n`. -/
noncomputable def liLogDerivCoeff (H : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((Nat.factorial n : ℕ) : ℂ)⁻¹ * iteratedDeriv n (fun u : ℂ => deriv H u / H u) 0

/-- Shifted Möbius coordinate `s = δ + 1 / (1 - u)` mapping `u ∈ ℂ \ {1}` to `ℂ`. -/
noncomputable def shiftedMobiusS (δ : ℝ) (u : ℂ) : ℂ :=
  (δ : ℂ) + 1 / (1 - u)

/-- Inverse shifted Möbius coordinate `u = 1 - 1 / (s - δ)` mapping `s ≠ δ` to `ℂ`. -/
noncomputable def shiftedMobiusU (δ : ℝ) (s : ℂ) : ℂ :=
  1 - 1 / (s - (δ : ℂ))

/-- Regulated single-source FTDM channel term at integer `m` with bounded twist `w`,
    shift `δ`, and unit-disk coordinate `u`:
    `m = 0 ↦ 0`, `m ≠ 0 ↦ -w(m) · Λ_single(m) / m^{δ + 1/(1-u)} · (1 / (1 - u)^2)`. -/
noncomputable def regulatedFTDMChannelTerm (w : ℕ → ℂ) (δ : ℝ) (u : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0
  else -w m * (singleSourceVonMangoldtR m : ℂ) /
    ((m : ℂ) ^ shiftedMobiusS δ u) * (1 / (1 - u) ^ 2)

/-- Regulated Laguerre Taylor coefficient `c_{n,m}` of the `m`-th single-source channel:
    `m = 0 ↦ 0`, `m ≠ 0 ↦ -w(m) · Λ_single(m) / m^{1+δ} · L_n^{(1)}(log m)`. -/
noncomputable def regulatedFTDMLaguerreCoeff (w : ℕ → ℂ) (δ : ℝ) (n m : ℕ) : ℂ :=
  if m = 0 then 0
  else -w m * (singleSourceVonMangoldtR m : ℂ) /
    ((m : ℂ) ^ ((1 + δ : ℝ) : ℂ)) * assocLaguerre1 n (Real.log (m : ℝ) : ℂ)

/-- Lighthouse prefix partial sum `[0, A)` of a complex channel sequence `f : ℕ → ℂ`. -/
noncomputable def ftdmPrefixSum (A : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.range A, f m

/-- Lighthouse wave tail sum `[A, ∞)` of a complex channel sequence `f : ℕ → ℂ`. -/
noncomputable def ftdmWaveTailSum (A : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑' m : ℕ, f (m + A)

/-- Jesse's `6! = 720` Lighthouse bisection anchor (empirically achieving `64%–79%`
    noise cancellation on principal `ζ` and `97%–99.8%` on odd characters `χ_{-4}, χ_{-7}`). -/
def lighthouseFactorial6Anchor : ℕ :=
  Nat.factorial 6

-- ============================================================================
-- SECTION 2 (`GRH2.1`): ANALYTICITY OF `xiUnitDiskH` ON THE OPEN UNIT DISK
-- ============================================================================

/-- **`GRH2.1`:** `completedXiAbsorber` is entire (`Differentiable ℂ`), hence
    `xiUnitDiskH u = completedXiAbsorber (-u / (1 - u)^2)` is analytic on the open unit disk
    `Metric.ball 0 1` with `xiUnitDiskH 0 = 1 / 2 ≠ 0`. -/
theorem xiUnitDiskH_analyticOn_unitDisk :
    Differentiable ℂ completedXiAbsorber ∧
    AnalyticOnNhd ℂ xiUnitDiskH (Metric.ball 0 1) ∧
    xiUnitDiskH 0 = 1 / 2 ∧
    xiUnitDiskH 0 ≠ 0 := by
  have hdiff : Differentiable ℂ completedXiAbsorber :=
    (completedAbsorbers_entire (q := 1) le_rfl (χ := fun _ => 0) .even0 rfl
      ⟨0, fun _ => by simp⟩).1
  have hdisk : AnalyticOnNhd ℂ xiUnitDiskH (Metric.ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) Metric.isOpen_ball
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => by
      have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
      rw [← h, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hsq : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 h1u
    have hrat : DifferentiableAt ℂ (fun z : ℂ => -z / (1 - z) ^ 2) u :=
      differentiableAt_id.neg.div (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2) hsq
    exact ((hdiff (-u / (1 - u) ^ 2)).comp u hrat).differentiableWithinAt
  have h0 : xiUnitDiskH 0 = 1 / 2 := xiUnitDiskH_origin_and_circle_ray.1
  refine ⟨hdiff, hdisk, h0, ?_⟩
  rw [h0]
  norm_num

-- ============================================================================
-- SECTION 3 (`GRH2.2`): CAUCHY–HADAMARD UNIT-DISK LI GROWTH CRITERION
--            (ASTRA STEP 2 + INSTANTIATIONS TO FULL RH & MULTI-CHAR GRH)
-- ============================================================================

private theorem ofScalars_nnNorm_eq (c : ℕ → ℂ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ c n‖₊ = ‖c n‖₊ := by
  ext
  exact FormalMultilinearSeries.ofScalars_norm ℂ c n

private theorem ennr_inv_le_one_iff (x : ℝ≥0∞) : x⁻¹ ≤ 1 ↔ 1 ≤ x := by
  simp

/-- **`GRH2.2` (Astra Step 2 — Branch-Cut-Free Unit-Disk Li Growth Criterion):**
    For ANY function `H : ℂ → ℂ` analytic on the open unit disk `Metric.ball 0 1` with `H 0 ≠ 0`,
    `H` has NO zeros in `‖u‖ < 1` if and only if the Cauchy–Hadamard root limsup of its
    logarithmic-derivative Taylor coefficients `c_n = liLogDerivCoeff H n` satisfies
    `limsup_{n → ∞} ‖c_n‖^{1/n} ≤ 1`. -/
theorem unitDisk_nonzero_iff_li_limsup_le_one {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 1)) (hH0 : H 0 ≠ 0) :
    (∀ u : ℂ, ‖u‖ < 1 → H u ≠ 0) ↔
      limsup (fun n : ℕ => ((‖liLogDerivCoeff H n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 := by
  set g : ℂ → ℂ := fun u => deriv H u / H u
  set c : ℕ → ℂ := liLogDerivCoeff H
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad_iff :
      limsup (fun n : ℕ => ((‖c n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 ↔ 1 ≤ p.radius := by
    have hch := p.radius_inv_eq_limsup
    have hnorm_eq : ∀ n : ℕ, ‖p n‖₊ = ‖c n‖₊ := fun n => ofScalars_nnNorm_eq c n
    simp_rw [hnorm_eq] at hch
    rw [← hch, ennr_inv_le_one_iff]
  rw [hrad_iff]
  constructor
  · intro hnz
    have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := hH.differentiableOn
    have hH'_diff : DifferentiableOn ℂ (deriv H) (Metric.ball 0 1) :=
      hH_diff.deriv Metric.isOpen_ball
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := fun u hu =>
      (hH'_diff u hu).div (hH_diff u hu) (hnz u (by simpa [Metric.mem_ball] using hu))
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr_lt1 : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr)
    have hmem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
      exact hr_lt1
    have hsum := Complex.hasSum_taylorSeries_on_ball hg_diff hmem
    have htend : Tendsto (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
      have ht0 := hsum.summable.tendsto_atTop_zero.norm
      rw [norm_zero] at ht0
      refine ht0.congr fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_norm ℂ c n]
      dsimp only [c, liLogDerivCoeff]
      simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg r.coe_nonneg]
      ring
    exact p.le_radius_of_tendsto htend
  · intro h1_le
    have hrad_pos : 0 < p.radius := lt_of_lt_of_le zero_lt_one h1_le
    let G : ℂ → ℂ := fun u => ∑' n : ℕ, c n * u ^ n
    let F : ℂ → ℂ := fun u => ∑' n : ℕ, (c n / ((n + 1 : ℕ) : ℂ)) * u ^ (n + 1)
    have hG_eq_sum : G = p.sum := by
      funext u
      dsimp only [G, p, FormalMultilinearSeries.sum]
      exact tsum_congr fun n => by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 1) := by
      rw [hG_eq_sum]
      have hpan := (p.hasFPowerSeriesOnBall hrad_pos).analyticOnNhd
      refine hpan.mono fun u hu => ?_
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
      exact lt_of_lt_of_le (by exact_mod_cast ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hlt) h1_le
    have hF_deriv : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (G u) u := by
      intro u hu
      have hu_lt : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
      obtain ⟨r, hur, hr1⟩ := exists_between hu_lt
      have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg u) hur
      let rNN : ℝ≥0 := ⟨r, hr_pos.le⟩
      have hr_rad : (rNN : ℝ≥0∞) < p.radius :=
        lt_of_lt_of_le (ENNReal.coe_lt_one_iff.mpr hr1) h1_le
      have hbound_sum : Summable (fun n : ℕ => ‖p n‖ * (rNN : ℝ) ^ n) :=
        p.summable_norm_mul_pow hr_rad
      have hterm_deriv : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r →
          HasDerivAt (fun w : ℂ => (c n / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)) (c n * z ^ n) z := by
        intro n z _
        have hnp1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hd := (hasDerivAt_pow (n + 1) z).const_mul (c n / ((n + 1 : ℕ) : ℂ))
        convert hd using 1
        rw [Nat.add_sub_cancel]
        field_simp [hnp1]
      have hterm_bound : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r →
          ‖c n * z ^ n‖ ≤ ‖p n‖ * (rNN : ℝ) ^ n := by
        intro n z hz
        have hz_lt : ‖z‖ < r := by simpa [Metric.mem_ball] using hz
        rw [FormalMultilinearSeries.ofScalars_norm ℂ c n, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_lt.le n) (norm_nonneg _)
      have hsum0 : Summable (fun n : ℕ => (c n / ((n + 1 : ℕ) : ℂ)) * (0 : ℂ) ^ (n + 1)) := by
        simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]
        exact summable_zero
      exact hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
        (convex_ball (0 : ℂ) r).isPreconnected hterm_deriv hterm_bound
        (Metric.mem_ball_self hr_pos) hsum0 (by simpa [Metric.mem_ball] using hur)
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hH_cont0 : ContinuousAt H 0 := (hH 0 (Metric.mem_ball_self zero_lt_one)).continuousAt
    have h_ev_ne : ∀ᶠ z in 𝓝 (0 : ℂ), H z ≠ 0 := hH_cont0.eventually_ne hH0
    obtain ⟨ε₁, hε₁_pos, hε₁_ne⟩ := Metric.eventually_nhds_iff.mp h_ev_ne
    let ε : ℝ := min ε₁ 1
    have hε_pos : 0 < ε := lt_min hε₁_pos zero_lt_one
    have hg_diff_eps : DifferentiableOn ℂ g (Metric.ball 0 ε) := by
      have hsub : Metric.ball (0 : ℂ) ε ⊆ Metric.ball (0 : ℂ) 1 :=
        Metric.ball_subset_ball (min_le_right ε₁ 1)
      have hH_diff_eps : DifferentiableOn ℂ H (Metric.ball 0 ε) :=
        hH.differentiableOn.mono hsub
      have hH'_diff_eps : DifferentiableOn ℂ (deriv H) (Metric.ball 0 ε) :=
        (hH.differentiableOn.deriv Metric.isOpen_ball).mono hsub
      intro z hz
      have hz1 : dist z 0 < ε₁ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left ε₁ 1)
      exact (hH'_diff_eps z hz).div (hH_diff_eps z hz) (hε₁_ne hz1)
    have hode_ev : (fun z : ℂ => deriv H z - H z * G z) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε_pos] with z hz
      have hG_eq : G z = g z := by
        have ht := Complex.taylorSeries_eq_on_ball' hz hg_diff_eps
        dsimp only [G, c, liLogDerivCoeff]
        simpa only [sub_zero] using ht
      have hHz_ne : H z ≠ 0 := hε₁_ne (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left ε₁ 1))
      dsimp only [Pi.zero_apply]
      rw [hG_eq]
      dsimp only [g]
      rw [mul_div_cancel₀ _ hHz_ne, sub_self]
    have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball 0 1) :=
      (hH.differentiableOn.deriv Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball
    have hode_an : AnalyticOnNhd ℂ (fun z : ℂ => deriv H z - H z * G z) (Metric.ball 0 1) :=
      hH'_an.sub (hH.mul hG_an)
    have hode_all : ∀ u ∈ Metric.ball (0 : ℂ) 1, deriv H u - H u * G u = 0 :=
      hode_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hode_ev
    let ψ : ℂ → ℂ := fun u => H u * Complex.exp (-F u)
    have hψ_deriv : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasDerivAt ψ 0 u := by
      intro u hu
      have hHu : HasDerivAt H (deriv H u) u :=
        (hH.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasDerivAt
      have hFu : HasDerivAt (fun z => Complex.exp (-F z)) (Complex.exp (-F u) * (-G u)) u :=
        (hF_deriv u hu).neg.cexp
      have hmul := hHu.mul hFu
      convert hmul using 1
      have h0u := hode_all u hu
      linear_combination -Complex.exp (-F u) * h0u
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
      fun u hu => (hψ_deriv u hu).differentiableAt.differentiableWithinAt
    have hψ_d0 : (Metric.ball (0 : ℂ) 1).EqOn (deriv ψ) 0 :=
      fun u hu => (hψ_deriv u hu).deriv
    intro u hu
    have hmem : u ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hu
    have hconst : ψ u = ψ 0 :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        hψ_diff hψ_d0 hmem (Metric.mem_ball_self zero_lt_one)
    dsimp only [ψ] at hconst
    rw [hF0, neg_zero, Complex.exp_zero, mul_one] at hconst
    intro hHu0
    rw [hHu0, zero_mul] at hconst
    exact hH0 hconst.symm

/-- **Immediate Instantiation of `GRH2.2` to the Full Riemann Hypothesis (`GRH1.2` + `GRH2.1`):**
    `RiemannHypothesisTarget` holds if and only if the Cauchy–Hadamard root limsup of
    `liLogDerivCoeff xiUnitDiskH` is `≤ 1`. -/
theorem riemannHypothesisTarget_iff_xi_li_limsup_le_one :
    RiemannHypothesisTarget ↔
      limsup (fun n : ℕ => ((‖liLogDerivCoeff xiUnitDiskH n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 := by
  rw [riemannHypothesisTarget_iff_unitDisk_nonzero]
  exact unitDisk_nonzero_iff_li_limsup_le_one
    xiUnitDiskH_analyticOn_unitDisk.2.1 xiUnitDiskH_analyticOn_unitDisk.2.2.2

/-- **Immediate Instantiation of `GRH2.2` to Full Multi-Character GRH (`GRH3a.3` + `GRH3a.4`):**
    `GeneralizedRiemannHypothesisTarget` holds if and only if the Cauchy–Hadamard root limsup
    of `liLogDerivCoeff` is `≤ 1` simultaneously for `xiUnitDiskH` AND for EVERY primitive
    complex Dirichlet character absorber `generalCharUnitDiskH N χ` (`2 ≤ N`). -/
theorem generalizedRiemannHypothesisTarget_iff_all_primitive_li_limsup_le_one :
    GeneralizedRiemannHypothesisTarget ↔
      (limsup (fun n : ℕ => ((‖liLogDerivCoeff xiUnitDiskH n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        limsup (fun n : ℕ =>
          ((‖liLogDerivCoeff (generalCharUnitDiskH N χ) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) := by
  rw [generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero.2]
  refine and_congr
    (unitDisk_nonzero_iff_li_limsup_le_one
      xiUnitDiskH_analyticOn_unitDisk.2.1 xiUnitDiskH_analyticOn_unitDisk.2.2.2) ?_
  refine forall_congr' fun N => forall_congr' fun _ => forall_congr' fun hN2 =>
    forall_congr' fun χ => forall_congr' fun h_prim => ?_
  have han := generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 h_prim
  exact unitDisk_nonzero_iff_li_limsup_le_one han.2.1 han.2.2

-- ============================================================================
-- SECTION 4 (`GRH2.3`): RESONANT REGULATOR ZERO LOCUS VS. PRIMITIVE CHARACTER
--            ARTIFACT-FREE UNIT DISK (`RH-GUARD-08` + `Probe GRH-3`)
-- ============================================================================

/-- **`GRH2.3` (`RH-GUARD-08` + `Probe GRH-3` Dichotomy):**
    For any integer `p > 1` (`NeZero p`) and real shift `0 ≤ δ < 1 / 2`:
    1. **Pole-Cancellation Point (`u = -δ / (1 - δ)`):** `shiftedMobiusS δ (-δ / (1 - δ)) = 1`,
       and on the real interval `x ∈ (-1, 0)` with `x ≠ -δ / (1 - δ)`, the regulator factor
       `p^{1 - s} - 1` has NO real zeros;
    2. **Complex Vertical-Line Spurious Disk Zeros (`Probe GRH-3` Exact Formula):**
       For EVERY nonzero integer `k : ℤ`, setting `t_k = 2πk / log p`, `s_k = 1 + i t_k`, and
       `u_k = shiftedMobiusU δ s_k`:
       - `shiftedMobiusS δ u_k = s_k` and `s_k ≠ 1`,
       - `(p : ℂ) ^ (1 - s_k) - 1 = 0` AND `ZMod.LFunction (resonantPhase p) s_k = 0`,
       - `Complex.normSq u_k = 1 + (2 * δ - 1) / ((1 - δ)^2 + t_k^2)`, and
       - **`‖u_k‖ < 1`** (strictly inside the open unit disk!);
    3. **Primitive Non-Principal Contrast:** For every `2 ≤ N` and primitive `χ : DirichletCharacter ℂ N`,
       `generalCharUnitDiskH N χ` is analytic on `Metric.ball 0 1` with `generalCharUnitDiskH N χ 0 ≠ 0`
       and zero regulator factor required. -/
theorem resonantPhase_zero_locus_and_primitive_zeroFree_disk
    {p : ℕ} [NeZero p] (hp : 1 < p) {δ : ℝ} (hδ_half : δ < 1 / 2) :
    (shiftedMobiusS δ (-(δ : ℂ) / (1 - (δ : ℂ))) = 1) ∧
    (∀ x : ℝ, -1 < x → x < 0 → x ≠ -δ / (1 - δ) →
      (p : ℂ) ^ (1 - shiftedMobiusS δ (x : ℂ)) - 1 ≠ 0) ∧
    (∀ k : ℤ, k ≠ 0 →
      let t_k : ℝ := 2 * Real.pi * (k : ℝ) / Real.log (p : ℝ)
      let s_k : ℂ := 1 + (t_k : ℂ) * Complex.I
      let u_k : ℂ := shiftedMobiusU δ s_k
      shiftedMobiusS δ u_k = s_k ∧
      s_k ≠ 1 ∧
      (p : ℂ) ^ (1 - s_k) - 1 = 0 ∧
      ZMod.LFunction (resonantPhase p) s_k = 0 ∧
      Complex.normSq u_k = 1 + (2 * δ - 1) / ((1 - δ) ^ 2 + t_k ^ 2) ∧
      ‖u_k‖ < 1) ∧
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      AnalyticOnNhd ℂ (generalCharUnitDiskH N χ) (Metric.ball 0 1) ∧
      generalCharUnitDiskH N χ 0 ≠ 0) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hpR
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δC_ne : (1 - (δ : ℂ)) ≠ 0 := by
    rw [show (1 - (δ : ℂ)) = (((1 - δ : ℝ) : ℂ)) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr h1δ_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold shiftedMobiusS
    have hden : 1 - -(δ : ℂ) / (1 - (δ : ℂ)) = 1 / (1 - (δ : ℂ)) := by
      field_simp [h1δC_ne]; ring
    rw [hden, one_div_one_div]; ring
  · intro x hx_lo hx_hi hx_ne
    have h1x_pos : 0 < 1 - x := by linarith
    have hs_real : shiftedMobiusS δ (x : ℂ) = (((δ + 1 / (1 - x) : ℝ) : ℂ)) := by
      unfold shiftedMobiusS; push_cast; rfl
    have hexp_ne : 1 - (δ + 1 / (1 - x)) ≠ 0 := by
      intro h0
      have hinv : 1 / (1 - x) = 1 - δ := by linarith
      have hmul : (1 - δ) * (1 - x) = 1 := by
        have := congrArg (· * (1 - x)) hinv
        rw [one_div_mul_cancel h1x_pos.ne'] at this
        exact this.symm
      have hx_eq : x = -δ / (1 - δ) := by
        field_simp [h1δ_pos.ne']
        linarith
      exact hx_ne hx_eq
    rw [hs_real, show (1 : ℂ) - (((δ + 1 / (1 - x) : ℝ) : ℂ)) = (((1 - (δ + 1 / (1 - x)) : ℝ) : ℂ)) by
        push_cast; rfl,
      show (p : ℂ) = ((p : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_cpow hp_pos.le,
      sub_ne_zero]
    intro hpeq
    have hre : (p : ℝ) ^ (1 - (δ + 1 / (1 - x))) = 1 := Complex.ofReal_injective hpeq
    have hlog0 := congrArg Real.log hre
    rw [Real.log_rpow hp_pos, Real.log_one] at hlog0
    rcases mul_eq_zero.mp hlog0 with h1 | h2
    · exact hexp_ne h1
    · exact hlogp_pos.ne' h2
  · intro k hk
    dsimp only
    set t_k : ℝ := 2 * Real.pi * (k : ℝ) / Real.log (p : ℝ)
    set s_k : ℂ := 1 + (t_k : ℂ) * Complex.I
    set u_k : ℂ := shiftedMobiusU δ s_k
    have htk_ne : t_k ≠ 0 := by
      dsimp only [t_k]
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR) hlogp_pos.ne'
    have hs1_ne : s_k ≠ 1 := by
      intro h1
      have him := congrArg Complex.im h1
      dsimp only [s_k] at him
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at him
      exact htk_ne him
    set w : ℂ := s_k - (δ : ℂ)
    have hw_re : w.re = 1 - δ := by
      dsimp only [w, s_k]; simp
    have hw_im : w.im = t_k := by
      dsimp only [w, s_k]; simp
    have hw_ns : Complex.normSq w = (1 - δ) ^ 2 + t_k ^ 2 := by
      rw [Complex.normSq_apply, hw_re, hw_im, sq, sq]
    have hw_ns_pos : 0 < Complex.normSq w := by
      rw [hw_ns]; positivity
    have hw_ne : w ≠ 0 := by
      intro hw0; rw [hw0, map_zero] at hw_ns_pos; exact lt_irrefl 0 hw_ns_pos
    have hs_back : shiftedMobiusS δ u_k = s_k := by
      dsimp only [u_k]
      unfold shiftedMobiusS shiftedMobiusU
      rw [show (1 : ℂ) - (1 - 1 / w) = 1 / w by ring, one_div_one_div]
      dsimp only [w]; ring
    have hreg0 : (p : ℂ) ^ (1 - s_k) - 1 = 0 := by
      rw [sub_eq_zero, Complex.cpow_def_of_ne_zero hpC_ne]
      have hlogC : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        rw [show (p : ℂ) = ((p : ℝ) : ℂ) from rfl, ← Complex.ofReal_log hp_pos.le]
      rw [hlogC]
      have harg : (Real.log (p : ℝ) : ℂ) * (1 - s_k) = (((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
        dsimp only [s_k, t_k]
        rw [Int.cast_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.ofReal_intCast]
        have hlogC_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogp_pos.ne'
        field_simp [hlogC_ne]
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    have hL0 : ZMod.LFunction (resonantPhase p) s_k = 0 := by
      rw [resonantPhase_zeta_and_character_continuation.1 hs1_ne, hreg0, zero_mul]
    have hns_u : Complex.normSq u_k = 1 + (2 * δ - 1) / ((1 - δ) ^ 2 + t_k ^ 2) := by
      have hu_eq : u_k = (w - 1) / w := by
        change 1 - 1 / w = (w - 1) / w
        field_simp [hw_ne]
      rw [hu_eq, map_div₀]
      have hw1_ns : Complex.normSq (w - 1) = (1 - δ - 1) ^ 2 + t_k ^ 2 := by
        rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
          hw_re, hw_im, sub_zero, sq, sq]
      rw [hw1_ns, hw_ns]
      have hden_ne : (1 - δ) ^ 2 + t_k ^ 2 ≠ 0 := by
        rw [← hw_ns]; exact hw_ns_pos.ne'
      field_simp [hden_ne]
      ring
    have hnorm_lt : ‖u_k‖ < 1 := by
      have hns_lt : Complex.normSq u_k < 1 := by
        rw [hns_u]
        have hneg : (2 * δ - 1) / ((1 - δ) ^ 2 + t_k ^ 2) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by rw [← hw_ns]; exact hw_ns_pos)
        linarith
      rw [Complex.normSq_eq_norm_sq] at hns_lt
      nlinarith [norm_nonneg u_k]
    exact ⟨hs_back, hs1_ne, hreg0, hL0, hns_u, hnorm_lt⟩
  · intro N _ hN2 χ h_prim
    have han := generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 h_prim
    exact ⟨han.2.1, han.2.2⟩

-- ============================================================================
-- SECTION 5 (`GRH2.4`): REGULATED FTDM LAGUERRE CHANNEL AGGREGATION &
--            LIGHTHOUSE `A`-ANCHOR (`6! = 720`) PREFIX / WAVE BISECTION
-- ============================================================================

private theorem shiftedMobiusS_re_gt_one_of_norm_lt {δ : ℝ} (hδ : 0 < δ) {u : ℂ}
    (hu : ‖u‖ < δ / (1 + δ)) :
    1 < (shiftedMobiusS δ u).re ∧ ‖u‖ < 1 := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hu1 : ‖u‖ < 1 := lt_trans hu ((div_lt_one h1δ_pos).mpr (by linarith))
  have h1u_pos : 0 < 1 - ‖u‖ := by linarith
  have h1u_le : 1 - ‖u‖ ≤ ‖1 - u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at htri
    exact htri
  have h1u_ne : 1 - u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1u_le; linarith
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
  have hre_ge : -‖u / (1 - u)‖ ≤ (u / (1 - u)).re := neg_le.mp (Complex.re_le_norm (-(u / (1 - u))) |>.trans (by rw [norm_neg]))
  exact ⟨by linarith, hu1⟩

/-- **Exact Per-Integer Regulated FTDM Laguerre Expansion (`GRH1.6` Lifted to All `m : ℕ`):**
    For every `m : ℕ`, `δ : ℝ`, `w : ℕ → ℂ`, and `‖u‖ < 1`, the `m`-th single-source channel
    expands identically into its associated Laguerre series (vanishing identically at non-prime-powers). -/
theorem regulatedFTDMChannelTerm_hasSum_laguerre (w : ℕ → ℂ) (δ : ℝ) {u : ℂ} (hu : ‖u‖ < 1)
    (m : ℕ) :
    HasSum (fun n : ℕ => regulatedFTDMLaguerreCoeff w δ n m * u ^ n)
      (regulatedFTDMChannelTerm w δ u m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [regulatedFTDMLaguerreCoeff, regulatedFTDMChannelTerm, hasSum_zero]
  · by_cases hpp : IsPrimePow m
    · obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := (isPrimePow_nat_iff m).mp hpp
      have hp : p.Prime := hp_nat
      subst hpk
      have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
      have hvm : singleSourceVonMangoldtR (p ^ k) = Real.log p := by
        rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1,
          ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlog : (Real.log ((p ^ k : ℕ) : ℝ) : ℂ) = (k : ℂ) * (Real.log p : ℂ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; rfl
      have hcore := assocLaguerre1_generating_and_regulated_primePow_channel.2.2
        hp hk_pos δ (w (p ^ k)) u hu
      rw [show regulatedFTDMChannelTerm w δ u (p ^ k) =
          -w (p ^ k) * (singleSourceVonMangoldtR (p ^ k) : ℂ) /
            ((p ^ k : ℕ) : ℂ) ^ ((δ : ℂ) + 1 / (1 - u)) * (1 / (1 - u) ^ 2) by
        simp only [regulatedFTDMChannelTerm, hpk_ne, ↓reduceIte, shiftedMobiusS]]
      exact hcore.congr_fun fun n => by
        simp only [regulatedFTDMLaguerreCoeff, hpk_ne, ↓reduceIte, hvm, hlog]
    · have hvm0 : singleSourceVonMangoldtR m = 0 := by
        rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1,
          ArithmeticFunction.vonMangoldt_eq_zero_iff]
        exact hpp
      simp only [regulatedFTDMLaguerreCoeff, regulatedFTDMChannelTerm, hm_pos.ne', ↓reduceIte,
        hvm0, Complex.ofReal_zero, mul_zero, zero_div, zero_mul]
      exact hasSum_zero

/-- **Universal Lighthouse `A`-Anchor Prefix / Wave Bisection Identity & $L^1$ Contraction:**
    For ANY anchor `A : ℕ` (including Jesse's `lighthouseFactorial6Anchor = 6! = 720`) and ANY
    absolutely summable channel `f : ℕ → ℂ`:
    1. Exact conservation: `∑' m, f m = ftdmPrefixSum A f + ftdmWaveTailSum A f`;
    2. Total triangle bound: `‖∑' m, f m‖ ≤ ‖ftdmPrefixSum A f‖ + ‖ftdmWaveTailSum A f‖`;
    3. Bisection $L^1$ contraction: `‖ftdmPrefixSum A f‖ + ‖ftdmWaveTailSum A f‖ ≤ ∑' m, ‖f m‖`
       (guaranteeing nonnegative cancellation gain on both the prefix `[0, A)` and wave `[A, ∞)`!). -/
theorem lighthouse_bisection_conservation_and_contraction (A : ℕ) {f : ℕ → ℂ}
    (hf_norm : Summable (fun m : ℕ => ‖f m‖)) :
    (∑' m : ℕ, f m) = ftdmPrefixSum A f + ftdmWaveTailSum A f ∧
    ‖∑' m : ℕ, f m‖ ≤ ‖ftdmPrefixSum A f‖ + ‖ftdmWaveTailSum A f‖ ∧
    ‖ftdmPrefixSum A f‖ + ‖ftdmWaveTailSum A f‖ ≤ ∑' m : ℕ, ‖f m‖ := by
  have hf : Summable f := Summable.of_norm hf_norm
  have hsplit : (∑' m : ℕ, f m) = ftdmPrefixSum A f + ftdmWaveTailSum A f := by
    unfold ftdmPrefixSum ftdmWaveTailSum
    exact (hf.sum_add_tsum_nat_add A).symm
  have htri : ‖∑' m : ℕ, f m‖ ≤ ‖ftdmPrefixSum A f‖ + ‖ftdmWaveTailSum A f‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  have hpref : ‖ftdmPrefixSum A f‖ ≤ ∑ m ∈ Finset.range A, ‖f m‖ :=
    norm_sum_le (Finset.range A) f
  have htail_norm : Summable (fun m : ℕ => ‖f (m + A)‖) :=
    (summable_nat_add_iff A).mpr hf_norm
  have htail : ‖ftdmWaveTailSum A f‖ ≤ ∑' m : ℕ, ‖f (m + A)‖ :=
    norm_tsum_le_tsum_norm htail_norm
  have hnorm_split : (∑ m ∈ Finset.range A, ‖f m‖) + (∑' m : ℕ, ‖f (m + A)‖) = ∑' m : ℕ, ‖f m‖ :=
    hf_norm.sum_add_tsum_nat_add A
  exact ⟨hsplit, htri, by linarith⟩

/-- **`GRH2.4` (Regulated FTDM Laguerre Channel Aggregation & `6! = 720` Bisection):**
    For every shift `δ > 0`, every `u` in the strict convergence subdisk `‖u‖ < δ / (1 + δ)`,
    every bounded twist `w : ℕ → ℂ` (`∀ m, ‖w m‖ ≤ 1`), and every cutoff anchor `A : ℕ`:
    1. **Absolute Summability:** `Summable (fun m => ‖regulatedFTDMChannelTerm w δ u m‖)`;
    2. **Exact Finite-Cutoff Laguerre Swap (`[0, A)`):**
       `ftdmPrefixSum A (regulatedFTDMChannelTerm w δ u) = ∑' n, (∑ m ∈ Finset.range A, regulatedFTDMLaguerreCoeff w δ n m) * u^n`;
    3. **Exact `6! = 720` Lighthouse Bisection & Contraction:**
       `lighthouseFactorial6Anchor = 720`, exact prefix + wave split, and `‖prefix‖ + ‖waveTail‖ ≤ ∑' ‖term‖`;
    4. **Exact Global `ζ'/ζ` & `L'/L` Aggregations:**
       - Principal (`w = 1`): `∑' m, regulatedFTDMChannelTerm (fun _ => 1) δ u m = (deriv riemannZeta s / riemannZeta s) * (1 / (1 - u)^2)`;
       - General Dirichlet `χ`: `∑' m, regulatedFTDMChannelTerm (fun m => χ m) δ u m = (deriv (LFunction χ) s / LFunction χ s) * (1 / (1 - u)^2)`. -/
theorem regulated_ftdm_laguerre_channel_aggregation_and_bisection
    {δ : ℝ} (hδ : 0 < δ) {u : ℂ} (hu : ‖u‖ < δ / (1 + δ))
    (w : ℕ → ℂ) (hw : ∀ m : ℕ, ‖w m‖ ≤ 1) (A : ℕ) :
    let s := shiftedMobiusS δ u
    Summable (fun m : ℕ => ‖regulatedFTDMChannelTerm w δ u m‖) ∧
    HasSum (fun n : ℕ => (∑ m ∈ Finset.range A, regulatedFTDMLaguerreCoeff w δ n m) * u ^ n)
      (ftdmPrefixSum A (regulatedFTDMChannelTerm w δ u)) ∧
    (lighthouseFactorial6Anchor = 720 ∧
      (∑' m : ℕ, regulatedFTDMChannelTerm w δ u m) =
        ftdmPrefixSum lighthouseFactorial6Anchor (regulatedFTDMChannelTerm w δ u) +
        ftdmWaveTailSum lighthouseFactorial6Anchor (regulatedFTDMChannelTerm w δ u) ∧
      ‖ftdmPrefixSum lighthouseFactorial6Anchor (regulatedFTDMChannelTerm w δ u)‖ +
        ‖ftdmWaveTailSum lighthouseFactorial6Anchor (regulatedFTDMChannelTerm w δ u)‖ ≤
        ∑' m : ℕ, ‖regulatedFTDMChannelTerm w δ u m‖) ∧
    ((∑' m : ℕ, regulatedFTDMChannelTerm (fun _ => 1) δ u m) =
      (deriv riemannZeta s / riemannZeta s) * (1 / (1 - u) ^ 2)) ∧
    (∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      (∑' m : ℕ, regulatedFTDMChannelTerm (fun m => χ m) δ u m) =
        (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
          (1 / (1 - u) ^ 2)) := by
  dsimp only
  set s : ℂ := shiftedMobiusS δ u
  obtain ⟨hs_re, hu1⟩ := shiftedMobiusS_re_gt_one_of_norm_lt hδ hu
  have hΛ_sum : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
  have hΛ_norm : Summable (fun m : ℕ => ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s m‖) :=
    hΛ_sum.norm
  have hterm_norm_sum : Summable (fun m : ℕ => ‖regulatedFTDMChannelTerm w δ u m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (hΛ_norm.mul_right ‖1 / (1 - u) ^ 2‖)
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [regulatedFTDMChannelTerm]
    · have hm0 : m ≠ 0 := hm_pos.ne'
      simp only [regulatedFTDMChannelTerm, LSeries.term, hm0, ↓reduceIte,
        singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
      have h1 : ‖-w m * (ArithmeticFunction.vonMangoldt m : ℂ) / ((m : ℂ) ^ s)‖ ≤
          ‖(ArithmeticFunction.vonMangoldt m : ℂ) / ((m : ℂ) ^ s)‖ := by
        rw [norm_div, norm_div, norm_mul, norm_neg]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) (hw m)) (norm_nonneg _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hprefix_hasSum :
      HasSum (fun n : ℕ => (∑ m ∈ Finset.range A, regulatedFTDMLaguerreCoeff w δ n m) * u ^ n)
        (ftdmPrefixSum A (regulatedFTDMChannelTerm w δ u)) := by
    have hfin := hasSum_sum (s := Finset.range A) fun m _ =>
      regulatedFTDMChannelTerm_hasSum_laguerre w δ hu1 m
    refine hfin.congr_fun fun n => ?_
    rw [Finset.sum_mul]
  have h6fact : lighthouseFactorial6Anchor = 720 := by
    unfold lighthouseFactorial6Anchor
    norm_num [Nat.factorial]
  have hbis := lighthouse_bisection_conservation_and_contraction lighthouseFactorial6Anchor hterm_norm_sum
  have hzeta_eq :
      (∑' m : ℕ, regulatedFTDMChannelTerm (fun _ => 1) δ u m) =
        (deriv riemannZeta s / riemannZeta s) * (1 / (1 - u) ^ 2) := by
    have hL := singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.2.2.2.2.1 hs_re
    have hcongr : (fun m : ℕ => regulatedFTDMChannelTerm (fun _ => 1) δ u m) =
        fun m : ℕ => -(LSeries.term (fun n : ℕ => (singleSourceVonMangoldtR n : ℂ)) s m) * (1 / (1 - u) ^ 2) := by
      funext m
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [regulatedFTDMChannelTerm, LSeries.term]
      · have hm0 : m ≠ 0 := hm_pos.ne'
        simp only [regulatedFTDMChannelTerm, LSeries.term, hm0, ↓reduceIte]
        ring
    rw [hcongr, tsum_mul_right, tsum_neg]
    change -(LSeries (fun n : ℕ => (singleSourceVonMangoldtR n : ℂ)) s) * (1 / (1 - u) ^ 2) = _
    rw [hL]
    ring
  have hchi_eq : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      (∑' m : ℕ, regulatedFTDMChannelTerm (fun m => χ m) δ u m) =
        (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
          (1 / (1 - u) ^ 2) := by
    intro N _ χ
    have hL := singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.2.2.2.2.2.2 χ hs_re
    have hcongr : (fun m : ℕ => regulatedFTDMChannelTerm (fun k => χ k) δ u m) =
        fun m : ℕ => -(LSeries.term (fun n : ℕ => χ n * (singleSourceVonMangoldtR n : ℂ)) s m) * (1 / (1 - u) ^ 2) := by
      funext m
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [regulatedFTDMChannelTerm, LSeries.term]
      · have hm0 : m ≠ 0 := hm_pos.ne'
        simp only [regulatedFTDMChannelTerm, LSeries.term, hm0, ↓reduceIte]
        ring
    rw [hcongr, tsum_mul_right, tsum_neg]
    change -(LSeries (fun n : ℕ => χ n * (singleSourceVonMangoldtR n : ℂ)) s) * (1 / (1 - u) ^ 2) = _
    rw [hL]
    ring
  exact ⟨hterm_norm_sum, hprefix_hasSum, ⟨h6fact, hbis.1, hbis.2.2⟩, hzeta_eq, hchi_eq⟩

end

#print axioms xiUnitDiskH_analyticOn_unitDisk
#print axioms unitDisk_nonzero_iff_li_limsup_le_one
#print axioms riemannHypothesisTarget_iff_xi_li_limsup_le_one
#print axioms generalizedRiemannHypothesisTarget_iff_all_primitive_li_limsup_le_one
#print axioms resonantPhase_zero_locus_and_primitive_zeroFree_disk
#print axioms regulatedFTDMChannelTerm_hasSum_laguerre
#print axioms lighthouse_bisection_conservation_and_contraction
#print axioms regulated_ftdm_laguerre_channel_aggregation_and_bisection

end ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
