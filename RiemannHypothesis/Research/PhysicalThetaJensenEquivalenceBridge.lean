module

public import RiemannHypothesis.Research.RealZeroJensenTransferEngine
public import RiemannHypothesis.Research.SquareDiskZeroProductsEngine
public import RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge
public import RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge

open Polynomial Filter Topology Set Metric MeasureTheory
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolyaKernelAndXiMomentsBridge HigherDegJensenHyperbolicityBridge
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge XiP36Deriv4AndTailBounds
open CertifiedSiegelFixedPointEngine CertifiedHeegner163AndHardDiscriminants
open DirichletChi4TuranJensenTheorem DirichletMultiCharTuranTheorems
open RealThetaKernelAndAntiderivFTC PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open scoped Classical
open RealZeroJensenTransferEngine SquareDiskZeroProductsEngine SouthernHemisphereSubdiskJensenBridge

@[expose] public section

private noncomputable def timeExponent : CharParity → ℝ
  | .even0 => 1/2
  | .odd1 => 3/2

/-- The arithmetic theta source at positive time is bounded by a double exponential. -/
theorem family_envelope (f : Family) : ∃ A a c : ℝ, 0 ≤ A ∧ 0 ≤ a ∧ 0 < c ∧
    ∀ u : ℝ, 0 ≤ u → |f.kernel u| ≤ A * Real.exp (a*u-c*Real.exp (2*u)) := by
  have hchar {D : ℕ} (hD : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
      (hlift : IsRealCharLift D χ χZ) (e : CharParity) :
      ∃ A a c : ℝ, 0 ≤ A ∧ 0 ≤ a ∧ 0 < c ∧ ∀ u : ℝ, 0 ≤ u →
        |charPolyaKernel D χZ e u| ≤ A * Real.exp (a*u-c*Real.exp (2*u)) := by
    have habs := (isRealCharLift_props hD hlift).2.2.1
    have hdpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (by lia)
    let K := 2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2
    refine ⟨2*K, 3/2, Real.pi/D, by dsimp [K]; positivity, by norm_num, by positivity, ?_⟩
    intro u hu
    have ht := (realParityTheta_continuousOn_and_exp_bound (by lia : 1 ≤ D) habs e).2
      (Real.one_le_exp (by linarith : 0 ≤ 2*u))
    let α := timeExponent e
    have hαle : α ≤ 3/2 := by cases e <;> norm_num [α, timeExponent]
    simp only [charPolyaKernel, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc 2 * |realParityTheta D χZ e (Real.exp (2*u))| * Real.exp (α*u)
        ≤ 2 * (K * Real.exp (-Real.pi * Real.exp (2*u) / D)) * Real.exp ((3/2)*u) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num))
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hαle hu)) (Real.exp_pos _).le (by dsimp [K]; positivity)
      _ = 2*K*Real.exp (3/2*u-Real.pi/D*Real.exp (2*u)) := by rw [show 3/2*u-Real.pi/D*Real.exp (2*u) = -Real.pi*Real.exp (2*u)/D + 3/2*u by ring, Real.exp_add]; ring
  cases f with
  | xi =>
    refine ⟨12*Real.pi+8*Real.pi^2+53, 9/2, Real.pi, by positivity, by norm_num, Real.pi_pos, ?_⟩
    intro u hu
    have h1 := xi_deriv4_exp_envelope.2.2.2.2.1 u hu
    have hp := mul_pos Real.pi_pos (Real.exp_pos (2*u))
    have he₁ : Real.exp (5/2*u-Real.pi*Real.exp (2*u)) ≤
        Real.exp (9/2*u-Real.pi*Real.exp (2*u)) := Real.exp_le_exp.mpr (by linarith)
    have he₂ : Real.exp (-(7/4*Real.pi*Real.exp (2*u))) ≤
        Real.exp (9/2*u-Real.pi*Real.exp (2*u)) := Real.exp_le_exp.mpr (by linarith)
    exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left he₁ (by positivity : 0 ≤ 12*Real.pi)])
  | chi4 =>
    have h4 : CertifiedNoSiegelZero 4 _ chi4Z := certified_all_nine_heegner_discriminants.2.1
    exact hchar (by norm_num) h4.2.2.2.1 .odd1
  | chi12 => exact hchar (by norm_num) certified_noSiegelZero_d12.2.2.2.1 .even0

/-- Evaluate the square coordinate on the same reflected kernel that defines each moment. -/
theorem family_integral_and_summability (f : Family) :
    (∀ w : ℂ, jensenLimitFn f.gamma (w^2) =
      ∫ u in Ioi (0:ℝ), (f.kernel u : ℂ) * Complex.cosh (w*u)) ∧
    ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |f.gamma k| * R^k / k.factorial) := by
  have hchar {D : ℕ} [NeZero D] (hD : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
      (hlift : IsRealCharLift D χ χZ) (e : CharParity) (he : e = if χ.Even then .even0 else .odd1) :=
    completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD hlift e he
  cases f with
  | chi4 =>
    have hc : CertifiedNoSiegelZero 4 _ chi4Z := certified_all_nine_heegner_discriminants.2.1
    have h := hchar (by norm_num) hc.2.2.2.1 .odd1
      (by simp [char4_char8_primitive_and_lifts.1.2.2.1.not_even])
    exact ⟨fun w => (h.2.1 w).symm.trans (h.1 w), h.2.2⟩
  | chi12 =>
    have h := hchar (by norm_num) certified_noSiegelZero_d12.2.2.2.1 .even0
      (by simp [char12EvenC_primitive_and_lift.2.2.1])
    exact ⟨fun w => (h.2.1 w).symm.trans (h.1 w), h.2.2⟩
  | xi =>
    constructor
    · intro w
      have h := completedXiAbsorber_eq_polyaIntegral_and_gamma_series w
      simpa only [Family.gamma, Family.kernel, jensenLimitFn, pow_mul] using h.2.tsum_eq.trans h.1
    · intro R hR
      have hs := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series (Real.sqrt R)).2
      apply (Complex.reCLM.hasSum hs).summable.congr
      intro k
      have hw : ((Real.sqrt R : ℂ) ^ (2*k)) = ((R^k : ℝ) : ℂ) := by
        rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hR.le, Complex.ofReal_pow]
      rw [hw, abs_of_pos (Family.xi.positive k)]
      change (((xiPolyaJensenGamma k : ℂ) / (k.factorial : ℂ)) * ((R^k:ℝ):ℂ)).re = _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
      change _ = xiPolyaJensenGamma k * R^k / _; ring

private theorem envelope_integral {K : ℝ → ℝ} {A a c η : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hc : 0 < c) (hη : 0 < η)
    (hk : ∀ u, 0 ≤ u → |K u| ≤ A*Real.exp (a*u-c*Real.exp (2*u))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ,
      ‖∫ u in Ioi (0:ℝ), (K u : ℂ)*Complex.cosh (w*u)‖ ≤ C*Real.exp (η*‖w‖^2) := by
  let b := 1 / (4*η)
  let H := a+1+2*b
  let J := H^2/(4*c)
  refine ⟨A*Real.exp J, by positivity, fun w => ?_⟩
  let C := A * Real.exp J * Real.exp (η*‖w‖^2)
  have hmajor (u : ℝ) (hu : 0 ≤ u) :
      a*u-c*Real.exp (2*u)+‖w‖*u ≤ J + η*‖w‖^2 - u := by
    have h₂ := Real.pow_div_factorial_le_exp u hu 2
    norm_num at h₂
    have he := Real.add_one_le_exp u
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hgauss : ‖w‖*u ≤ η*‖w‖^2 + b*u^2 := by
      dsimp [b]; field_simp; nlinarith [sq_nonneg (2*η*‖w‖-u)]
    have hquad : H*Real.exp u - c*(Real.exp u)^2 ≤ J := by
      dsimp [J]; rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (2*c*Real.exp u-H)]
    have hlin := mul_le_mul_of_nonneg_left (show u ≤ Real.exp u by linarith) (show 0 ≤ a+1 by linarith)
    have hpow := mul_le_mul_of_nonneg_left (show u^2 ≤ 2*Real.exp u by linarith) hb
    rw [two_mul, Real.exp_add, ← sq]
    dsimp [H] at hquad
    nlinarith
  have hdom : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      ‖(K u : ℂ) * Complex.cosh (w*u)‖ ≤ C*Real.exp (-u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hnorm : ‖w*(u:ℂ)‖ = ‖w‖*u := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    have hcosh : ‖Complex.cosh (w*u)‖ ≤ Real.exp (‖w‖*u) := by
      rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have h₁ := norm_add_le (Complex.exp (w*u)) (Complex.exp (-(w*u)))
      rw [Complex.norm_exp, Complex.norm_exp] at h₁
      have h₂ := Real.exp_le_exp.mpr ((Complex.re_le_norm (w*u)).trans hnorm.le)
      have h₃ := Real.exp_le_exp.mpr ((Complex.re_le_norm (-(w*u))).trans (by rw [norm_neg, hnorm]))
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |K u| * ‖Complex.cosh (w*u)‖ ≤ A*Real.exp (a*u-c*Real.exp (2*u))*Real.exp (‖w‖*u) := by gcongr; exact hk u hu.le
      _ = A*Real.exp (a*u-c*Real.exp (2*u)+‖w‖*u) := by rw [Real.exp_add]; ring
      _ ≤ A*Real.exp (J+η*‖w‖^2-u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hmajor u hu.le)) hA
      _ = C * Real.exp (-u) := by simp [C, sub_eq_add_neg, Real.exp_add, mul_assoc]
  have hi := norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul C) hdom
  rwa [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hi

/-- Sublinear logarithmic growth in the square coordinate, using the physical kernel. -/
theorem family_small_exponential_type (f : Family) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖jensenLimitFn f.gamma z‖ ≤ C * Real.exp (η*‖z‖) := by
  obtain ⟨A, a, c, hA, ha, hc, hK⟩ := family_envelope f
  obtain ⟨C, hC, hbound⟩ := envelope_integral hA ha hc hη hK
  refine ⟨C, hC, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  rw [(family_integral_and_summability f).1, norm_pow]
  exact hbound w

private theorem map_zero (γ : ℕ → ℝ) : jensenLimitFn γ 0 = (γ 0 : ℂ) := by
  unfold jensenLimitFn
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp

/-- For the three native source sequences the all-degree, all-shift contract is
    equivalent to real zeros of their square-coordinate generating function. -/
theorem all_jensen_iff_real_zeros (f : Family) : AllJensenHyperbolicContract f.gamma ↔
    ∀ z : ℂ, jensenLimitFn f.gamma z = 0 → z.im = 0 := by
  let F := jensenLimitFn f.gamma
  let c := f.gamma 0
  have hc : 0 < c := f.positive 0
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h0 : F 0 = (c : ℂ) := map_zero _
  have hs := (family_integral_and_summability f).2
  have hJ := jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hs
  constructor
  · exact fun h => hJ.2.2 ⟨0, by change F 0 ≠ 0; rw [h0]; exact hc'⟩ (fun d hd => h d 0 hd)
  intro hz
  let G := fun z => F z / (c : ℂ)
  have hG0 : G 0 = 1 := by simp [G, h0, hc']
  obtain ⟨P, hP0, hPr, hlim⟩ := exists_real_polynomial_limit (hJ.1.div_const (c : ℂ)) hG0
    (fun z h => hz z ((div_eq_zero_iff.mp h).resolve_right hc')) (by
      intro ε hε
      obtain ⟨K, hK, hbd⟩ := family_small_exponential_type f (ε/4) (by positivity)
      let R := 2 + 2*(K/c)/ε
      have hKc : 0 ≤ K/c := div_nonneg hK hc.le
      have hR : 2 ≤ R := by dsimp [R]; linarith [div_nonneg (show 0 ≤ 2*(K/c) by positivity) hε.le]
      refine ⟨R, hR, fun z hz => ?_⟩
      have hn : ‖z‖ = 2*R := mem_sphere_zero_iff_norm.mp hz
      have hcoef : K/c ≤ Real.exp (ε*R/2) := by
        apply le_trans _ (Real.add_one_le_exp _)
        dsimp [R]; field_simp; nlinarith
      change ‖F z/(c : ℂ)‖ ≤ _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      calc ‖F z‖ / c ≤ (K*Real.exp (ε/4*‖z‖))/c := div_le_div_of_nonneg_right (hbd z) hc.le
        _ = (K/c)*Real.exp (ε*R/2) := by rw [hn, show ε/4*(2*R) = ε*R/2 by ring]; ring
        _ ≤ Real.exp (ε*R/2)*Real.exp (ε*R/2) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring)
  apply all_jensen_of_local_polynomial_limit (fun k => (f.positive k).ne')
    (by simpa using hs 1 (by norm_num)) (fun k => Polynomial.C c * P k)
  · intro k z h
    rw [map_mul, aeval_C] at h
    exact hPr k z ((mul_eq_zero.mp h).resolve_left hc')
  · intro k
    simpa [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero (P k), hP0] using hc.ne'
  · have hcont : UniformContinuous (fun v : ℂ => (c : ℂ)*v) := uniformContinuous_const_smul (c : ℂ)
    have hh := (hcont.comp_tendstoUniformlyOn hlim).tendstoLocallyUniformlyOn
    simpa [Function.comp_def, G, mul_div_cancel₀, hc', mul_div_assoc', F] using hh

/-- The two arithmetic nonvanishing statements give every degree and shift for
    each physical family, including every finite prefix. -/
theorem all_jensen_of_arithmetic_zero_theorems
    (hzeta : RiemannHypothesis)
    (hdir : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0)
    (f : Family) : AllJensenHyperbolicContract f.gamma :=
  (all_jensen_iff_real_zeros f).mpr fun _ h => (family_zero_locations hzeta hdir f h).1

/-- Logarithmic contribution of an individual square address, with its vanishing order. -/
noncomputable def radialMassAt (F : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℝ :=
  (MeromorphicOn.divisor F (closedBall 0 R) z : ℝ) * Real.log (R / ‖z‖)

private theorem disk_mass_sum {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 R)) (h0 : F 0 ≠ 0) :
    ∃ D : Finset ℂ, (∀ z, radialMassAt F R z ≠ 0 → z ∈ D) ∧
      (∀ z, 0 ≤ radialMassAt F R z) ∧
      (∀ z ∈ D, F z = 0) ∧ jensenSubdiskDeficit F R = ∑ z ∈ D, radialMassAt F R z := by
  let d := MeromorphicOn.divisor F (closedBall 0 R)
  let hfin := d.finiteSupport (isCompact_closedBall (0:ℂ) R)
  let D := hfin.toFinset
  have hsup (z : ℂ) (hz : radialMassAt F R z ≠ 0) : z ∈ D := by
    apply hfin.mem_toFinset.mpr
    intro heq
    exact hz (by dsimp [radialMassAt]; change (d z : ℝ)*_ = 0; rw [heq]; simp)
  refine ⟨D, hsup, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · have hd := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
      by_cases h : z = 0
      · simp [radialMassAt, h]
      · exact mul_nonneg (by exact_mod_cast hd)
          (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr h)).mpr (mem_closedBall_zero_iff.mp hz)))
    · simp [radialMassAt, hz]
  · intro z hz
    have hdz := hfin.mem_toFinset.mp hz
    have hin := d.supportWithinDomain hdz
    by_contra h
    apply hdz
    rw [show d z = _ from MeromorphicOn.AnalyticOnNhd.divisor_apply hf hin,
      (hf z hin).analyticOrderAt_eq_zero.mpr h]; rfl
  · have hj := (show AnalyticOnNhd ℂ F (closedBall 0 |R|) by rwa [abs_of_pos hR]).circleAverage_log_norm h0
    unfold jensenSubdiskDeficit
    rw [abs_of_pos hR] at hj
    simp only [zero_sub, norm_neg, ← div_eq_mul_inv] at hj
    rw [hj, add_sub_cancel_right]
    exact finsum_eq_sum_of_support_subset _ (fun z hz => hsup z hz)

private theorem zero_mass_lower {F : ℂ → ℂ} {R : ℝ} {z : ℂ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 R)) (h0 : F 0 ≠ 0)
    (hz : z ∈ closedBall 0 R) (hFz : F z = 0) :
    Real.log (R/‖z‖) ≤ radialMassAt F R z := by
  have hm := mem_closedBall_self (x := (0:ℂ)) hR.le
  have hord : analyticOrderAt F 0 ≠ ⊤ := by
    rw [(hf 0 hm).analyticOrderAt_eq_zero.mpr h0]; exact WithTop.coe_ne_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 R).isPreconnected hm hz hord)
  have hk0 : k ≠ 0 := fun he => ((hf z hz).analyticOrderAt_eq_zero.mp (by rw [← hk, he]; rfl)) hFz
  have hdiv : MeromorphicOn.divisor F (closedBall 0 R) z = (k : ℤ) := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, ← hk]; simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => h0 (e ▸ hFz))
  unfold radialMassAt
  rw [hdiv]
  exact le_mul_of_one_le_left
    (Real.log_nonneg ((one_le_div hn).mpr (mem_closedBall_zero_iff.mp hz)))
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0)

/-- The pair debit also excludes zeros outside a symmetric angular band, even when
    the credited zeros inside it have unknown individual locations. -/
theorem finite_angular_exclusion (f : Family) {S R δ : ℝ} (hS : 0 < S) (hSR : S < R)
    (hδ : 0 ≤ δ)
    (C : Finset ℂ) (credit : ℂ → ℝ)
    (hc : ∀ z ∈ C, |z.im| ≤ δ*‖z‖ ∧ credit z ≤ radialMassAt (jensenLimitFn f.gamma) R z)
    (hbudget : jensenSubdiskDeficit (jensenLimitFn f.gamma) R - ∑ z ∈ C, credit z < 2*Real.log (R/S))
    {z : ℂ} (hsz : ‖z‖ ≤ S) (hzero : jensenLimitFn f.gamma z = 0) : |z.im| ≤ δ*‖z‖ := by
  let F := jensenLimitFn f.gamma
  have hd := (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz (family_integral_and_summability f).2).1
  have han (R : ℝ) : AnalyticOnNhd ℂ F (closedBall 0 R) := fun z _ => hd.analyticAt z
  have h0 : F 0 ≠ 0 := by rw [show F 0 = _ from map_zero f.gamma]; exact Complex.ofReal_ne_zero.mpr (f.positive 0).ne'
  by_contra hout
  have him : z.im ≠ 0 := fun he => hout (by rw [he, abs_zero]; exact mul_nonneg hδ (norm_nonneg _))
  let w := (starRingEnd ℂ) z
  have hwim : w.im = -z.im := Complex.conj_im z
  have hwz : z ≠ w := fun e => him (by linarith [congrArg Complex.im e])
  have hnorm : ‖w‖ = ‖z‖ := Complex.norm_conj _
  have hzw : F w = 0 := by
    have h := congrArg (starRingEnd ℂ) hzero
    simpa [F, w, jensenLimitFn, Complex.conj_tsum] using h
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => h0 (e ▸ hzero))
  have hRz := lt_of_le_of_lt hsz hSR
  have hR := hpos.trans hRz
  obtain ⟨D, hsup, hnn, _, hsum⟩ := disk_mass_sum hR (han R) h0
  have hzl := zero_mass_lower hR (han R) h0 (mem_closedBall_zero_iff.mpr hRz.le) hzero
  have hwl := zero_mass_lower hR (han R) h0 (z := w) (mem_closedBall_zero_iff.mpr (hnorm.trans_le hRz.le)) hzw
  rw [hnorm] at hwl
  have hzc : z ∉ C := fun h => hout (hc z h).1
  have hwc : w ∉ C := fun h => hout (by simpa only [hwim, abs_neg, hnorm] using (hc w h).1)
  let J := radialMassAt F R
  have hsub : ∑ u ∈ insert z (insert w C), J u ≤ ∑ u ∈ D, J u := by
    let U := insert z (insert w C) ∪ D
    have hsumU : ∑ u ∈ D, J u = ∑ u ∈ U, J u :=
      Finset.sum_subset (Finset.subset_union_right) (fun i _ hi => by
        by_contra h; exact hi (hsup i h))
    exact hsumU ▸ Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hnn i)
  rw [Finset.sum_insert (show z ∉ insert w C by simp [hwz, hzc]), Finset.sum_insert hwc] at hsub
  have hcredits := Finset.sum_le_sum (s := C) (fun u hu => (hc u hu).2)
  change jensenSubdiskDeficit F R - _ < _ at hbudget
  rw [hsum] at hbudget
  have hlog : Real.log (R/S) ≤ Real.log (R/‖z‖) :=
    Real.log_le_log (div_pos hR hS) (div_le_div_of_nonneg_left hR.le hpos hsz)
  dsimp only [J, F] at *
  linarith

/-- A real-address inventory gives the zero-width angular certificate. -/
theorem finite_radial_exclusion (f : Family) {S R : ℝ} (hS : 0 < S) (hSR : S < R)
    (C : Finset ℂ) (credit : ℂ → ℝ)
    (hc : ∀ z ∈ C, z.im = 0 ∧ credit z ≤ radialMassAt (jensenLimitFn f.gamma) R z)
    (hbudget : jensenSubdiskDeficit (jensenLimitFn f.gamma) R - ∑ z ∈ C, credit z < 2*Real.log (R/S))
    {z : ℂ} (hsz : ‖z‖ ≤ S) (hzero : jensenLimitFn f.gamma z = 0) : z.im = 0 := by
  simpa using finite_angular_exclusion f hS hSR (δ := 0) le_rfl C credit
    (fun u hu => ⟨by simp [(hc u hu).1], (hc u hu).2⟩) hbudget hsz hzero

/-- A disk enclosing several zeros supplies a single credit from its total order
    and its outer modulus bound. The individual addresses need no separation. -/
theorem cluster_radial_credit {F : ℂ → ℂ} {R B M : ℝ} (hB : 0 < B) (hBR : B ≤ R)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 R)) (C : Finset ℂ)
    (hC : ∀ z ∈ C, 0 < ‖z‖ ∧ ‖z‖ ≤ B)
    (hM : M ≤ ∑ z ∈ C, (MeromorphicOn.divisor F (closedBall 0 R) z : ℝ)) :
    M * Real.log (R/B) ≤ ∑ z ∈ C, radialMassAt F R z := by
  have hR : 0 < R := lt_of_lt_of_le hB hBR
  have hlog : 0 ≤ Real.log (R/B) := Real.log_nonneg ((one_le_div hB).mpr hBR)
  apply (mul_le_mul_of_nonneg_right hM hlog).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  have horder := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF z
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hR hB)
    (div_le_div_of_nonneg_left hR.le (hC z hz).1 (hC z hz).2)) (by exact_mod_cast horder)

/-- A receipt at physical height T can use the linear debit for a target height t. -/
theorem finite_height_exclusion (f : Family) {t T U : ℝ} (ht : 0 < t) (htT : t < T)
    (C : Finset ℂ) (credit : ℂ → ℝ)
    (hc : ∀ z ∈ C, z.im = 0 ∧ credit z ≤ radialMassAt (jensenLimitFn f.gamma) (T^2) z)
    (hb : jensenSubdiskDeficit (jensenLimitFn f.gamma) (T^2) - ∑ z ∈ C, credit z ≤ U)
    (hU : U < 4*(1-t/T)) {z : ℂ} (hz : ‖z‖ ≤ t^2) (hzero : jensenLimitFn f.gamma z = 0) :
    z.im = 0 := by
  have hT := ht.trans htT
  apply finite_radial_exclusion f (sq_pos_of_pos ht) (by nlinarith [sq_nonneg (T-t)])
    C credit hc (hb.trans_lt (hU.trans_le ?_)) hz hzero
  have h := Real.log_le_sub_one_of_pos (div_pos ht hT)
  rw [Real.log_div ht.ne' hT.ne'] at h
  rw [Real.log_div (sq_pos_of_pos hT).ne' (sq_pos_of_pos ht).ne', Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- A possibly incomplete physical inventory at larger radii suffices if its unspent
    logarithmic mass is strictly below the cost of a conjugate pair. -/
theorem all_jensen_iff_radial_credit (f : Family) :
    AllJensenHyperbolicContract f.gamma ↔
    ∀ S : ℝ, 0 < S → ∃ R : ℝ, S < R ∧ ∃ (C : Finset ℂ) (credit : ℂ → ℝ),
      (∀ z ∈ C, z.im = 0 ∧ credit z ≤ radialMassAt (jensenLimitFn f.gamma) R z) ∧
      jensenSubdiskDeficit (jensenLimitFn f.gamma) R - ∑ z ∈ C, credit z < 2*Real.log (R/S) := by
  rw [all_jensen_iff_real_zeros]
  let F := jensenLimitFn f.gamma
  have hd := (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz (family_integral_and_summability f).2).1
  have han (R : ℝ) : AnalyticOnNhd ℂ F (closedBall 0 R) := fun z _ => hd.analyticAt z
  have h0 : F 0 ≠ 0 := by rw [show F 0 = _ from map_zero f.gamma]; exact Complex.ofReal_ne_zero.mpr (f.positive 0).ne'
  constructor
  · intro hreal S hS
    obtain ⟨D, _, _, hzeros, hsum⟩ := disk_mass_sum (R := 2*S) (by positivity) (han _) h0
    refine ⟨2*S, by linarith, D, radialMassAt F (2*S),
      fun z hz => ⟨hreal z (hzeros z hz), le_rfl⟩, ?_⟩
    change jensenSubdiskDeficit F _ - _ < _
    rw [hsum, sub_self]
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hS).mpr (by linarith)))
  intro supply z hzero
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => h0 (e ▸ hzero))
  obtain ⟨R, hR, C, credit, hc, hb⟩ := supply ‖z‖ hpos
  exact finite_radial_exclusion f hpos hR C credit hc hb le_rfl hzero

/-- For prescribed physical receipts, unbounded additive savings against four times
    the logarithm of height suffice, even at the limiting logarithmic coefficient. -/
theorem all_jensen_of_unbounded_log_saving (f : Family) (T U : ℕ → ℝ)
    (C : ℕ → Finset ℂ) (credit : ℕ → ℂ → ℝ)
    (hT : ∀ j, 0 < T j) (hU : ∀ j, 0 ≤ U j)
    (hc : ∀ j z, z ∈ C j → z.im = 0 ∧ credit j z ≤ radialMassAt (jensenLimitFn f.gamma) (T j^2) z)
    (hb : ∀ j, jensenSubdiskDeficit (jensenLimitFn f.gamma) (T j^2) - ∑ z ∈ C j, credit j z ≤ U j)
    (hsave : ∀ b : ℝ, ∃ j, b < 4*Real.log (T j)-U j) : AllJensenHyperbolicContract f.gamma := by
  apply (all_jensen_iff_radial_credit f).mpr
  intro S hS
  obtain ⟨j, hj⟩ := hsave (2*Real.log S)
  have hR := sq_pos_of_pos (hT j)
  have hscale : Real.log (T j^2) = 2*Real.log (T j) := by rw [Real.log_pow]; norm_num
  have hSR : S < T j^2 := by
    by_contra! h
    linarith [Real.log_le_log hR h, hU j]
  refine ⟨T j^2, hSR, C j, credit j, hc j, (hb j).trans_lt ?_⟩
  rw [Real.log_div hR.ne' hS.ne', hscale]
  linarith

/-- On the same samples the angular apertures may shrink and the logarithmic savings
    may grow arbitrarily slowly. Counts include zeros with any finite order. -/
theorem all_jensen_of_angular_savings (f : Family) (T U δ : ℕ → ℝ)
    (C : ℕ → Finset ℂ) (credit : ℕ → ℂ → ℝ)
    (hT : ∀ j, 0 < T j) (hU : ∀ j, 0 ≤ U j) (hδ : ∀ j, 0 ≤ δ j)
    (hc : ∀ j z, z ∈ C j → |z.im| ≤ δ j * ‖z‖ ∧
      credit j z ≤ radialMassAt (jensenLimitFn f.gamma) (T j^2) z)
    (hb : ∀ j, jensenSubdiskDeficit (jensenLimitFn f.gamma) (T j^2) - ∑ z ∈ C j, credit j z ≤ U j)
    (hsupply : ∀ b ε : ℝ, 0 < ε → ∃ j, δ j < ε ∧ b < 4*Real.log (T j)-U j) :
    AllJensenHyperbolicContract f.gamma := by
  apply (all_jensen_iff_real_zeros f).mpr
  intro z hz
  by_contra him
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => him (by simp [h]))
  obtain ⟨j, hj, hg⟩ := hsupply (2*Real.log ‖z‖) (|z.im|/‖z‖) (div_pos (abs_pos.mpr him) hn)
  have hR := sq_pos_of_pos (hT j)
  have hscale : Real.log (T j^2) = 2*Real.log (T j) := by rw [Real.log_pow]; norm_num
  have hi : ‖z‖ < T j^2 := by
    by_contra! h
    linarith [Real.log_le_log hR h, hU j]
  have hbudget : U j < 2*Real.log (T j^2 / ‖z‖) := by
    rw [Real.log_div hR.ne' hn.ne', hscale]; linarith
  exact (not_lt_of_ge (finite_angular_exclusion f hn hi (hδ j) (C j) (credit j)
    (hc j) ((hb j).trans_lt hbudget) le_rfl hz)) ((lt_div_iff₀ hn).mp hj)

private theorem annular_mass_inside {F : ℂ → ℂ} {S R : ℝ} {z : ℂ}
    (hS : 0 < S) (hSR : S < R) (hz : ‖z‖ ≤ S) (hn : z ≠ 0)
    (hF : ∀ r : ℝ, AnalyticOnNhd ℂ F (closedBall 0 r)) :
    radialMassAt F R z - radialMassAt F S z =
      (MeromorphicOn.divisor F (closedBall 0 R) z : ℝ) * Real.log (R/S) := by
  have hi := mem_closedBall_zero_iff.mpr hz
  have ho := mem_closedBall_zero_iff.mpr (hz.trans hSR.le)
  have he : MeromorphicOn.divisor F (closedBall 0 S) z =
      MeromorphicOn.divisor F (closedBall 0 R) z := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hF S) hi,
        MeromorphicOn.AnalyticOnNhd.divisor_apply (hF R) ho]
  simp only [radialMassAt, he, Real.log_div (hS.trans hSR).ne' (norm_ne_zero_iff.mpr hn),
    Real.log_div hS.ne' (norm_ne_zero_iff.mpr hn), Real.log_div (hS.trans hSR).ne' hS.ne']
  ring

/-- A nonreal conjugate pair outside a reflection-invariant set spends two annular weights. -/
theorem finite_annular_support (f : Family) {S R : ℝ} (hS : 0 < S) (hSR : S < R)
    (eligible : ℂ → Prop) (hreflect : ∀ z, eligible ((starRingEnd ℂ) z) → eligible z)
    (C : Finset ℂ) (credit : ℂ → ℝ)
    (hc : ∀ z ∈ C, eligible z ∧ credit z ≤
      radialMassAt (jensenLimitFn f.gamma) R z - radialMassAt (jensenLimitFn f.gamma) S z)
    (hb : jensenSubdiskDeficit (jensenLimitFn f.gamma) R -
      jensenSubdiskDeficit (jensenLimitFn f.gamma) S - ∑ z ∈ C, credit z < 2*Real.log (R/S))
    {z : ℂ} (hz : ‖z‖ ≤ S) (hzf : jensenLimitFn f.gamma z = 0) : z.im = 0 ∨ eligible z := by
  let F := jensenLimitFn f.gamma
  have hd := (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz (family_integral_and_summability f).2).1
  have han (r : ℝ) : AnalyticOnNhd ℂ F (closedBall 0 r) := fun v _ => hd.analyticAt v
  have h0 : F 0 ≠ 0 := by rw [show F 0 = _ from map_zero f.gamma]; exact Complex.ofReal_ne_zero.mpr (f.positive 0).ne'
  obtain ⟨A, ha, _, _, hA⟩ := disk_mass_sum hS (han S) h0
  obtain ⟨B, hbs, hnon, _, hB⟩ := disk_mass_sum (hS.trans hSR) (han R) h0
  let J := fun v => radialMassAt F R v - radialMassAt F S v
  have hlog := Real.log_pos ((one_lt_div hS).mpr hSR)
  have hnn (v : ℂ) : 0 ≤ J v := by
    by_cases hin : ‖v‖ ≤ S
    · by_cases hv : v = 0
      · simp [J, radialMassAt, hv]
      · rw [show J v = _ from annular_mass_inside hS hSR hin hv han]
        exact mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg (han R) v) hlog.le
    · have hv : v ∉ closedBall (0 : ℂ) S := fun h => hin (mem_closedBall_zero_iff.mp h)
      simpa [J, radialMassAt, hv] using hnon v
  have hunit (v : ℂ) (hin : ‖v‖ ≤ S) (hv : F v = 0) : Real.log (R/S) ≤ J v := by
    have hn : v ≠ 0 := fun he => h0 (he ▸ hv)
    have hpos := Real.log_pos ((one_lt_div (norm_pos_iff.mpr hn)).mpr (hin.trans_lt hSR))
    have hmass := zero_mass_lower (hS.trans hSR) (han R) h0
      (mem_closedBall_zero_iff.mpr (hin.trans hSR.le)) hv
    unfold radialMassAt at hmass
    rw [show J v = _ from annular_mass_inside hS hSR hin hn han]
    apply le_mul_of_one_le_left hlog.le
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h hpos]
  by_contra hfail
  obtain ⟨him, hout⟩ := not_or.mp hfail
  let w := (starRingEnd ℂ) z
  have hwim : w.im = -z.im := Complex.conj_im z
  have hwz : z ≠ w := fun e => him (by linarith [congrArg Complex.im e])
  have hw : F w = 0 := by
    have he := congrArg (starRingEnd ℂ) hzf
    simpa [F, w, jensenLimitFn, Complex.conj_tsum] using he
  let P := insert z (insert w C)
  let D := P ∪ (A ∪ B)
  have hAD : A ⊆ D := fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx)
  have hBD : B ⊆ D := fun x hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have sa := Finset.sum_subset (f := radialMassAt F S) hAD (fun i _ hi => by
    by_contra h; exact hi (ha i h))
  have sb := Finset.sum_subset (f := radialMassAt F R) hBD (fun i _ hi => by
    by_contra h; exact hi (hbs i h))
  have hpartial : ∑ u ∈ P, J u ≤ ∑ u ∈ D, J u :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hnn i)
  have hzc : z ∉ C := fun h => hout (hc z h).1
  have hwc : w ∉ C := fun h => hout (hreflect z (hc w h).1)
  dsimp only [P] at hpartial
  rw [Finset.sum_insert (show z ∉ insert w C by simp [hwz, hzc]), Finset.sum_insert hwc] at hpartial
  have hsum : ∑ u ∈ D, J u = jensenSubdiskDeficit F R - jensenSubdiskDeficit F S := by
    simp only [J, Finset.sum_sub_distrib, hA, hB, sa, sb]
  rw [hsum] at hpartial
  have hcredit : ∑ u ∈ C, credit u ≤ ∑ u ∈ C, J u := Finset.sum_le_sum (fun u hu => (hc u hu).2)
  change jensenSubdiskDeficit F R - jensenSubdiskDeficit F S - _ < _ at hb
  linarith [hunit z hz hzf, hunit w ((Complex.norm_conj _).trans_le hz) hw]

/-- A conjugate pair outside an angular band spends two full annular weights. -/
theorem finite_annular_angular_exclusion (f : Family) {S R δ : ℝ} (hS : 0 < S) (hSR : S < R)
    (hδ : 0 ≤ δ) (C : Finset ℂ) (credit : ℂ → ℝ)
    (hc : ∀ z ∈ C, |z.im| ≤ δ*‖z‖ ∧ credit z ≤
      radialMassAt (jensenLimitFn f.gamma) R z - radialMassAt (jensenLimitFn f.gamma) S z)
    (hb : jensenSubdiskDeficit (jensenLimitFn f.gamma) R -
      jensenSubdiskDeficit (jensenLimitFn f.gamma) S - ∑ z ∈ C, credit z < 2*Real.log (R/S))
    {z : ℂ} (hz : ‖z‖ ≤ S) (hzf : jensenLimitFn f.gamma z = 0) : |z.im| ≤ δ*‖z‖ := by
  rcases finite_annular_support f hS hSR (fun u => |u.im| ≤ δ*‖u‖)
    (fun u h => by simpa only [Complex.conj_im, abs_neg, Complex.norm_conj] using h)
    C credit hc hb hz hzf with hr | h
  · simpa [hr] using mul_nonneg hδ (norm_nonneg z)
  · exact h

/-- Physical strips of arbitrarily small absolute width suffice for every Jensen row. -/
theorem all_jensen_of_transverse_credits (f : Family)
    (supply : ∀ b ε : ℝ, 0 < ε → ∃ S R : ℝ, b < S ∧ 0 < S ∧ S < R ∧
      ∃ (C : Finset ℂ) (credit : ℂ → ℝ),
      (∀ z ∈ C, ‖z‖+z.re ≤ 2*ε^2 ∧ credit z ≤ radialMassAt (jensenLimitFn f.gamma) R z -
        radialMassAt (jensenLimitFn f.gamma) S z) ∧
      jensenSubdiskDeficit (jensenLimitFn f.gamma) R - jensenSubdiskDeficit (jensenLimitFn f.gamma) S -
        ∑ z ∈ C, credit z < 2*Real.log (R/S)) : AllJensenHyperbolicContract f.gamma := by
  apply (all_jensen_iff_real_zeros f).mpr
  intro z hz
  by_contra him
  have hp : 0 < ‖z‖+z.re := by
    by_contra! h
    have hle : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
    have he : ‖z‖ = -z.re := by linarith
    have hsq := Complex.sq_norm z
    rw [he, Complex.normSq_apply] at hsq
    nlinarith [sq_pos_of_ne_zero him]
  let ε := Real.sqrt ((‖z‖+z.re)/4)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨S, R, hs, hS, hSR, C, credit, hc, hb⟩ := supply ‖z‖ ε hε
  have h := finite_annular_support f hS hSR (fun u => ‖u‖+u.re ≤ 2*ε^2)
    (fun u hu => by simpa only [Complex.conj_re, Complex.norm_conj] using hu)
    C credit hc hb hs.le hz
  have hlim := h.resolve_left him
  dsimp only [ε] at hlim
  nlinarith [Real.sq_sqrt (show 0 ≤ (‖z‖+z.re)/4 by linarith)]

/-- At aperture zero all credited addresses are real. -/
theorem finite_annular_exclusion (f : Family) {S R : ℝ} (hS : 0 < S) (hSR : S < R)
    (C : Finset ℂ) (credit : ℂ → ℝ)
    (hc : ∀ z ∈ C, z.im = 0 ∧ credit z ≤
      radialMassAt (jensenLimitFn f.gamma) R z - radialMassAt (jensenLimitFn f.gamma) S z)
    (hb : jensenSubdiskDeficit (jensenLimitFn f.gamma) R -
      jensenSubdiskDeficit (jensenLimitFn f.gamma) S - ∑ z ∈ C, credit z < 2*Real.log (R/S))
    {z : ℂ} (hz : ‖z‖ ≤ S) (hzf : jensenLimitFn f.gamma z = 0) : z.im = 0 := by
  simpa using finite_annular_angular_exclusion f hS hSR (δ := 0) le_rfl C credit
    (fun u hu => ⟨by simp [(hc u hu).1], (hc u hu).2⟩) hb hz hzf

/-- Clusters may carry their full orders if the certified band narrows cofinally. -/
theorem all_jensen_of_annular_angular_credits (f : Family)
    (supply : ∀ b ε : ℝ, 0 < ε → ∃ S R : ℝ, b < S ∧ 0 < S ∧ S < R ∧
      ∃ (C : Finset ℂ) (credit : ℂ → ℝ),
      (∀ z ∈ C, |z.im| ≤ ε*‖z‖ ∧ credit z ≤ radialMassAt (jensenLimitFn f.gamma) R z -
        radialMassAt (jensenLimitFn f.gamma) S z) ∧
      jensenSubdiskDeficit (jensenLimitFn f.gamma) R - jensenSubdiskDeficit (jensenLimitFn f.gamma) S -
        ∑ z ∈ C, credit z < 2*Real.log (R/S)) : AllJensenHyperbolicContract f.gamma := by
  apply (all_jensen_iff_real_zeros f).mpr
  intro z hz
  by_contra him
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun he => him (by simp [he]))
  have hε : 0 < |z.im|/(2*‖z‖) := div_pos (abs_pos.mpr him) (by positivity)
  obtain ⟨S, R, hsz, hS, hSR, C, credit, hc, hb⟩ := supply ‖z‖ _ hε
  have hh := finite_annular_angular_exclusion f hS hSR hε.le C credit hc hb hsz.le hz
  have half : |z.im|/(2*‖z‖)*‖z‖ = |z.im|/2 := by field_simp
  linarith [half, abs_pos.mpr him]

/-- A passing annulus above every prescribed inner radius supplies all degrees and shifts. -/
theorem all_jensen_of_annular_credits (f : Family)
    (supply : ∀ b : ℝ, ∃ S R : ℝ, b < S ∧ 0 < S ∧ S < R ∧ ∃ (C : Finset ℂ) (credit : ℂ → ℝ),
      (∀ z ∈ C, z.im = 0 ∧ credit z ≤ radialMassAt (jensenLimitFn f.gamma) R z -
        radialMassAt (jensenLimitFn f.gamma) S z) ∧
      jensenSubdiskDeficit (jensenLimitFn f.gamma) R - jensenSubdiskDeficit (jensenLimitFn f.gamma) S -
        ∑ z ∈ C, credit z < 2*Real.log (R/S)) : AllJensenHyperbolicContract f.gamma := by
  apply (all_jensen_iff_real_zeros f).mpr
  intro z hz
  obtain ⟨S, R, hsz, hS, hSR, C, credit, hc, hb⟩ := supply ‖z‖
  exact finite_annular_exclusion f hS hSR C credit hc hb hsz.le hz

end

#print axioms finite_annular_exclusion
#print axioms finite_annular_support
#print axioms all_jensen_of_transverse_credits
#print axioms finite_annular_angular_exclusion
#print axioms all_jensen_of_annular_angular_credits
#print axioms all_jensen_of_annular_credits
#print axioms family_envelope
#print axioms family_integral_and_summability
#print axioms family_small_exponential_type
#print axioms all_jensen_iff_real_zeros
#print axioms all_jensen_of_arithmetic_zero_theorems
#print axioms finite_radial_exclusion
#print axioms finite_height_exclusion
#print axioms all_jensen_iff_radial_credit
#print axioms all_jensen_of_unbounded_log_saving
#print axioms finite_angular_exclusion
#print axioms cluster_radial_credit
#print axioms all_jensen_of_angular_savings

end ExactFlickerTheorem.RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge
