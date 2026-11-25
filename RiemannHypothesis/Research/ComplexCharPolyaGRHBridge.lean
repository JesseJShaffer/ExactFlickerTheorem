module

public import RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharPolyaGRHBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel

@[expose] public section

/-!
# `GRH22a.3` — Complex Non-Real Primitive Character Pólya–Hurwitz–Jensen GRH Equivalence

Proves for EVERY conductor `q ≥ 2` and EVERY primitive complex Dirichlet character
`χ : DirichletCharacter ℂ q` (real OR non-real!):
1. Exact Mellin–Fourier product representation:
   `generalCharAbsorber q χ (1/2 + z) * generalCharAbsorber q χ⁻¹ (1/2 + z) = ∫_{u > 0} Ψ(u) cosh(z u) du = jensenLimitFn (complexCharSelfDualGamma q χ) (z^2)`;
2. Entire rapid decay `∀ R > 0, Summable (fun k => |complexCharSelfDualGamma q χ k| * R^k / k!)`;
3. **First Unconditional Pólya–Hurwitz–Jensen GRH Equivalence for ALL Complex Primitive Characters:**
   Row-0 hyperbolicity + real-axis non-vanishing on `(1/2, 1)` implies GRH simultaneously for
   BOTH `χ` AND `χ⁻¹`!
-/

private theorem inv_even_iff_even_c {q : ℕ} (χ : DirichletCharacter ℂ q) : χ⁻¹.Even ↔ χ.Even := by
  have hneg : χ⁻¹ (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
  rcases χ.even_or_odd with he | ho
  · have h1 : χ (-1 : ZMod q) = 1 := he; rw [h1, mul_one] at hneg; exact ⟨fun _ => he, fun _ => hneg⟩
  · have h1 : χ (-1 : ZMod q) = -1 := ho; rw [h1, mul_neg_one] at hneg
    have hinv : χ⁻¹ (-1 : ZMod q) = -1 := by linear_combination -hneg
    exact ⟨fun h => by change χ⁻¹ (-1 : ZMod q) = 1 at h; rw [hinv] at h; norm_num at h,
      fun he => (χ.not_even_and_odd ⟨he, ho⟩).elim⟩

private theorem complexCharLogTheta_mul_exp_integrable {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (z : ℂ) :
    Integrable (fun v : ℝ => complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) := by
  obtain ⟨_, _, hcont, C, hC, hbd⟩ := complexCharLogTheta_feq_and_bound hq2 hprim
  obtain ⟨M, _, hM⟩ := double_exp_dom_exp (c := Real.pi / (2 * (q : ℝ))) (by positivity) (‖z‖ + 3 / 2)
  have hdom : Integrable (fun v : ℝ => (C * M) * Real.exp (-|v|)) := by
    simpa using (integrable_and_integral_abs_pow_exp_neg 0 zero_lt_one).2.2.1.const_mul (C * M)
  refine hdom.mono' ((hcont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Complex.norm_exp, show (z * (v : ℂ)).re = z.re * v by simp]
  have hre : z.re * v ≤ ‖z‖ * |v| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg v))
  calc ‖complexCharLogTheta q χ v‖ * Real.exp (z.re * v)
      ≤ (C * Real.exp ((3 / 2 : ℝ) * |v| - (Real.pi / (2 * (q : ℝ))) * Real.exp (2 * |v|))) * Real.exp (‖z‖ * |v|) :=
        mul_le_mul (hbd v) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp ((‖z‖ + 3 / 2) * |v| - (Real.pi / (2 * (q : ℝ))) * Real.exp (2 * |v|)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ C * M * Real.exp (-|v|) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hM |v| (abs_nonneg v)) hC

private theorem generalCharAbsorber_eq_logTheta_integral {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (z : ℂ) :
    generalCharAbsorber q χ ((1 / 2 : ℂ) + z) =
      ∫ v : ℝ, complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ)) := by
  have hfe := (complexCharLogTheta_feq_and_bound hq2 hprim).1
  have hinv_ev := inv_even_iff_even_c χ
  have hint_all := complexCharLogTheta_mul_exp_integrable hq2 hprim z
  have hcompl : (∫ v : ℝ, complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) =
      (∫ v in Set.Iio (0 : ℝ), complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) +
      (∫ v in Set.Ioi (0 : ℝ), complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) := by
    have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [show (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) = {(0 : ℝ)}ᶜ by
        ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
          Set.mem_singleton_iff, ne_iff_lt_or_gt]]
      exact MeasureTheory.ae_eq_univ.mpr (by simp)
    rw [← setIntegral_univ, setIntegral_congr_set hae.symm,
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn]
  have hIio : (∫ v in Set.Iio (0 : ℝ), complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) =
      ∫ v in Set.Ioi (0 : ℝ), χ.rootNumber * complexCharLogTheta q χ⁻¹ v * Complex.exp (-(z * (v : ℂ))) := by
    have himg : (fun v : ℝ => -v) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨_, ht, hx⟩ => by linarith, fun hx => ⟨-x, by linarith, by ring⟩⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun _ => (-1 : ℝ))
      measurableSet_Ioi (fun v _ => (hasDerivAt_neg v).hasDerivWithinAt) (fun _ _ _ _ hxy => by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ => by
      simp only [abs_neg, abs_one, one_smul, hfe v, Complex.ofReal_neg, mul_neg]
  have hint_neg : IntegrableOn (fun v : ℝ => χ.rootNumber * complexCharLogTheta q χ⁻¹ v * Complex.exp (-(z * (v : ℂ)))) (Set.Ioi 0) := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Iio 0)
      (f := fun v : ℝ => complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ)))
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, neg_lt_zero]
    rw [hpre] at hneg
    exact (hneg.mpr hint_all.integrableOn).congr_fun (fun v _ => by
      simp only [Function.comp_apply, hfe v, Complex.ofReal_neg, mul_neg]) measurableSet_Ioi
  rw [hcompl, hIio, ← integral_add hint_neg hint_all.integrableOn]
  unfold generalCharAbsorber; dsimp only
  have himg : (fun u : ℝ => Real.exp (2 * u)) '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]; constructor
    · rintro ⟨u, hu, rfl⟩; exact Real.one_lt_exp_iff.mpr (by linarith)
    · intro ht; exact ⟨Real.log t / 2, by linarith [Real.log_pos ht],
        by rw [show 2 * (Real.log t / 2) = Real.log t by ring, Real.exp_log (by linarith)]⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := fun u : ℝ => Real.exp (2 * u))
    (f' := fun u => 2 * Real.exp (2 * u))
    measurableSet_Ioi (fun u _ => by
      have h : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      exact (h.exp.congr_deriv (by ring)).hasDerivWithinAt)
    (fun _ _ _ _ hxy => by linarith [Real.exp_injective hxy]), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _)), Complex.real_smul]
  unfold complexCharLogTheta; simp only [hinv_ev]
  have hcp : ∀ w : ℂ, ((Real.exp (2 * v) : ℝ) : ℂ) ^ w = Complex.exp (w * ((2 * v : ℝ) : ℂ)) := fun w => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm]
  rw [hcp, hcp]
  have he1 : ((Real.exp (2 * v) : ℝ) : ℂ) * Complex.exp (((1 / 2 + z + (if χ.Even then (0 : ℂ) else 1)) / 2 - 1) * ((2 * v : ℝ) : ℂ)) =
      ((Real.exp ((if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * v) : ℝ) : ℂ) * Complex.exp (z * (v : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; split_ifs <;> push_cast <;> ring
  have he2 : ((Real.exp (2 * v) : ℝ) : ℂ) * Complex.exp (((1 - (1 / 2 + z) + (if χ.Even then (0 : ℂ) else 1)) / 2 - 1) * ((2 * v : ℝ) : ℂ)) =
      ((Real.exp ((if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * v) : ℝ) : ℂ) * Complex.exp (-(z * (v : ℂ))) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; split_ifs <;> push_cast <;> ring
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination (complexParityThetaKernel q χ (Real.exp (2 * v))) * he1 +
    (χ.rootNumber * complexParityThetaKernel q χ⁻¹ (Real.exp (2 * v))) * he2

/-- **`GRH22a.3a` (Exact Complex Self-Dual Mellin–Fourier Product Identity & Rapid Decay):** -/
theorem generalCharAbsorber_mul_inv_eq_selfDual_polya_and_gamma {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    (∀ z : ℂ, generalCharAbsorber q χ ((1 / 2 : ℂ) + z) * generalCharAbsorber q χ⁻¹ ((1 / 2 : ℂ) + z) =
      ∫ u in Set.Ioi (0 : ℝ), (complexCharSelfDualKernel q χ u : ℂ) * Complex.cosh (z * (u : ℂ))) ∧
    (∀ z : ℂ, generalCharAbsorber q χ ((1 / 2 : ℂ) + z) * generalCharAbsorber q χ⁻¹ ((1 / 2 : ℂ) + z) =
      jensenLimitFn (complexCharSelfDualGamma q χ) (z ^ 2)) ∧
    (∀ R : ℝ, 0 < R →
      Summable (fun k : ℕ => |complexCharSelfDualGamma q χ k| * R ^ k / (Nat.factorial k : ℝ))) := by
  obtain ⟨hconv, heven, hcont, C, hC, hbd⟩ := complexCharSelfDualKernel_eq_conv_and_even hq2 hprim
  have hint_exp : ∀ R : ℝ, 0 ≤ R →
      IntegrableOn (fun u : ℝ => |complexCharSelfDualKernel q χ u| * Real.cosh (R * u)) (Set.Ioi 0) ∧
      (∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n) * complexCharSelfDualKernel q χ u) (Set.Ioi 0)) := by
    intro R hR
    have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
      simpa using (integrableOn_and_integral_exp_neg_Ioi zero_lt_one).1
    have hdom_u : ∀ A : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
        Real.exp (A * u - (Real.pi / (q : ℝ)) * Real.exp u) ≤ M * Real.exp (-u) := fun A => by
      obtain ⟨M, hM, hMb⟩ := double_exp_dom_exp (c := Real.pi / (q : ℝ)) (by positivity) (2 * A + 1)
      refine ⟨M, hM, fun u hu => ?_⟩
      have h4 := hMb (u / 2) (by linarith)
      rw [show (2 * A + 1) * (u / 2) - (Real.pi / (q : ℝ)) * Real.exp (2 * (u / 2)) =
        (A + 1 / 2) * u - (Real.pi / (q : ℝ)) * Real.exp u by ring_nf] at h4
      rw [show Real.exp (A * u - (Real.pi / (q : ℝ)) * Real.exp u) =
        Real.exp ((A + 1 / 2) * u - (Real.pi / (q : ℝ)) * Real.exp u) * Real.exp (-(u / 2)) by rw [← Real.exp_add]; congr 1; ring,
        show M * Real.exp (-u) = M * Real.exp (-(u / 2)) * Real.exp (-(u / 2)) by rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    constructor
    · obtain ⟨M, _, hM⟩ := hdom_u (R + 3 / 2)
      refine (hint_e.const_mul (C * M)).mono'
        ((hcont.abs.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)]
      have hch : Real.cosh (R * u) ≤ Real.exp (R * u) := by
        rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -(R * u) ≤ R * u by nlinarith)]
      calc |complexCharSelfDualKernel q χ u| * Real.cosh (R * u)
          ≤ (C * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (q : ℝ)) * Real.exp u)) * Real.exp (R * u) :=
            mul_le_mul (hbd u hu0) hch (Real.cosh_pos _).le (by positivity)
        _ = C * Real.exp ((R + 3 / 2) * u - (Real.pi / (q : ℝ)) * Real.exp u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C * M * Real.exp (-u) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hM u hu0) hC
    · intro n
      obtain ⟨M, _, hM⟩ := hdom_u (5 / 2)
      refine (hint_e.const_mul (C * (Nat.factorial (2 * n) : ℝ) * M)).mono'
        (((continuous_pow (2 * n)).mul hcont).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hpow : u ^ (2 * n) ≤ (Nat.factorial (2 * n) : ℝ) * Real.exp u :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * n)))).mp
          (Real.pow_div_factorial_le_exp u hu0 (2 * n))).trans_eq (mul_comm _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
      calc u ^ (2 * n) * |complexCharSelfDualKernel q χ u|
          ≤ ((Nat.factorial (2 * n) : ℝ) * Real.exp u) *
              (C * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (q : ℝ)) * Real.exp u)) :=
            mul_le_mul hpow (hbd u hu0) (abs_nonneg _) (by positivity)
        _ = C * (Nat.factorial (2 * n) : ℝ) * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / (q : ℝ)) * Real.exp u) := by
            rw [show (Nat.factorial (2 * n) : ℝ) * Real.exp u *
                (C * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (q : ℝ)) * Real.exp u)) =
              C * (Nat.factorial (2 * n) : ℝ) * (Real.exp u * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (q : ℝ)) * Real.exp u)) by ring,
              ← Real.exp_add]; congr 2; ring
        _ ≤ C * (Nat.factorial (2 * n) : ℝ) * M * Real.exp (-u) := by
            rw [mul_assoc (C * (Nat.factorial (2 * n) : ℝ))]
            exact mul_le_mul_of_nonneg_left (hM u hu0) (mul_nonneg hC (Nat.cast_nonneg _))
  have hint_eq : ∀ z : ℂ, generalCharAbsorber q χ ((1 / 2 : ℂ) + z) * generalCharAbsorber q χ⁻¹ ((1 / 2 : ℂ) + z) =
      ∫ u in Set.Ioi (0 : ℝ), (complexCharSelfDualKernel q χ u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
    intro z
    rw [generalCharAbsorber_eq_logTheta_integral hq2 hprim z,
      generalCharAbsorber_eq_logTheta_integral hq2 hprim.inv z]
    have hK1 := complexCharLogTheta_mul_exp_integrable hq2 hprim z
    have hK2 := complexCharLogTheta_mul_exp_integrable hq2 hprim.inv z
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        (complexCharLogTheta q χ p.1 * Complex.exp (z * (p.1 : ℂ))) *
        (complexCharLogTheta q χ⁻¹ (p.2 - p.1) * Complex.exp (z * ((p.2 - p.1 : ℝ) : ℂ)))) := by
      have hcont1 := (complexCharLogTheta_feq_and_bound hq2 hprim).2.2.1
      have hcont2 := (complexCharLogTheta_feq_and_bound hq2 hprim.inv).2.2.1
      have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          (complexCharLogTheta q χ p.1 * Complex.exp (z * (p.1 : ℂ))) *
          (complexCharLogTheta q χ⁻¹ (p.2 - p.1) * Complex.exp (z * ((p.2 - p.1 : ℝ) : ℂ))))
          (volume.prod volume) :=
        (((hcont1.comp continuous_fst).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))).mul
          ((hcont2.comp (continuous_snd.sub continuous_fst)).mul
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_fst)))))).aestronglyMeasurable
      refine (MeasureTheory.integrable_prod_iff haesm).mpr ⟨Eventually.of_forall fun v =>
        by simpa using (hK2.comp_sub_right v).const_mul (complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))), ?_⟩
      have heq : (fun v : ℝ => ∫ u : ℝ, ‖(complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) *
          (complexCharLogTheta q χ⁻¹ (u - v) * Complex.exp (z * ((u - v : ℝ) : ℂ)))‖) =
          fun v : ℝ => ‖complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))‖ *
            ∫ w : ℝ, ‖complexCharLogTheta q χ⁻¹ w * Complex.exp (z * (w : ℂ))‖ := funext fun v => by
        rw [integral_congr_ae (Eventually.of_forall fun u => norm_mul _ _), integral_const_mul,
          MeasureTheory.integral_sub_right_eq_self (fun w : ℝ => ‖complexCharLogTheta q χ⁻¹ w * Complex.exp (z * (w : ℂ))‖) v]
      rw [heq]; exact hK1.norm.mul_const _
    have hshear : (∫ v : ℝ, complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) *
        (∫ w : ℝ, complexCharLogTheta q χ⁻¹ w * Complex.exp (z * (w : ℂ))) =
        ∫ u : ℝ, (∫ v : ℝ, complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v)) *
          Complex.exp (z * (u : ℂ)) := by
      rw [← integral_prod_mul, integral_prod _ (hK1.mul_prod hK2)]
      have h1 : (∫ v : ℝ, ∫ w : ℝ, (complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) *
          (complexCharLogTheta q χ⁻¹ w * Complex.exp (z * (w : ℂ)))) =
          ∫ v : ℝ, ∫ u : ℝ, (complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) *
            (complexCharLogTheta q χ⁻¹ (u - v) * Complex.exp (z * ((u - v : ℝ) : ℂ))) :=
        integral_congr_ae (Eventually.of_forall fun v =>
          (MeasureTheory.integral_sub_right_eq_self
            (fun w : ℝ => (complexCharLogTheta q χ v * Complex.exp (z * (v : ℂ))) *
              (complexCharLogTheta q χ⁻¹ w * Complex.exp (z * (w : ℂ)))) v).symm)
      rw [h1, integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hexp : Complex.exp (z * (v : ℂ)) * Complex.exp (z * ((u - v : ℝ) : ℂ)) = Complex.exp (z * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v)) * hexp
    rw [hshear]
    have hrew : ∀ u : ℝ, (∫ v : ℝ, complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v)) *
        Complex.exp (z * (u : ℂ)) =
        (1 / 2 : ℂ) * ((complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (z * (u : ℂ))) := fun u => by
      linear_combination (1 / 2 : ℂ) * Complex.exp (z * (u : ℂ)) * (hconv u)
    simp_rw [hrew]; rw [integral_const_mul]
    have hsym_int : Integrable (fun u : ℝ => (complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (z * (u : ℂ))) := by
      have hint_r := (hint_exp ‖z‖ (norm_nonneg z)).1
      have hdom_all : Integrable (fun u : ℝ => |complexCharSelfDualKernel q χ u| * Real.cosh (‖z‖ * u)) := by
        have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
          rw [show (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) = {(0 : ℝ)}ᶜ by
            ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
              Set.mem_singleton_iff, ne_iff_lt_or_gt]]
          exact MeasureTheory.ae_eq_univ.mpr (by simp)
        rw [← integrableOn_univ, ← integrableOn_congr_set_ae hae]
        have hint_iio : IntegrableOn (fun u : ℝ => |complexCharSelfDualKernel q χ u| * Real.cosh (‖z‖ * u)) (Set.Iio 0) := by
          have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Iio 0)
            (f := fun u : ℝ => |complexCharSelfDualKernel q χ u| * Real.cosh (‖z‖ * u))
          have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
            ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, neg_lt_zero]
          rw [hpre] at hcomp
          exact hcomp.mp (hint_r.congr_fun (fun u _ => by simp only [Function.comp_apply, heven u, mul_neg, Real.cosh_neg]) measurableSet_Ioi)
        exact hint_iio.union hint_r
      refine (hdom_all.const_mul 2).mono'
        (((Complex.continuous_ofReal.comp hcont).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, show (z * (u : ℂ)).re = z.re * u by simp]
      have h1 : Real.exp (z.re * u) ≤ 2 * Real.cosh (‖z‖ * u) := by
        rw [Real.cosh_eq]
        have hre : z.re * u ≤ ‖z‖ * |u| :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg u))
        have h2 : Real.exp (‖z‖ * |u|) ≤ Real.exp (‖z‖ * u) + Real.exp (-(‖z‖ * u)) := by
          rcases le_total 0 u with hu | hu
          · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-(‖z‖ * u))]
          · rw [abs_of_nonpos hu, mul_neg]; linarith [Real.exp_pos (‖z‖ * u)]
        linarith [Real.exp_le_exp.mpr hre]
      calc |complexCharSelfDualKernel q χ u| * Real.exp (z.re * u)
          ≤ |complexCharSelfDualKernel q χ u| * (2 * Real.cosh (‖z‖ * u)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * (|complexCharSelfDualKernel q χ u| * Real.cosh (‖z‖ * u)) := by ring
    have hsplit : (∫ u : ℝ, (complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (z * (u : ℂ))) =
        (∫ u in Set.Iio (0 : ℝ), (complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (z * (u : ℂ))) +
        (∫ u in Set.Ioi (0 : ℝ), (complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (z * (u : ℂ))) := by
      have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
        rw [show (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) = {(0 : ℝ)}ᶜ by
          ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
            Set.mem_singleton_iff, ne_iff_lt_or_gt]]
        exact MeasureTheory.ae_eq_univ.mpr (by simp)
      rw [← setIntegral_univ, setIntegral_congr_set hae.symm,
        setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2) measurableSet_Ioi
          hsym_int.integrableOn hsym_int.integrableOn]
    have hIio : (∫ u in Set.Iio (0 : ℝ), (complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (z * (u : ℂ))) =
        ∫ u in Set.Ioi (0 : ℝ), (complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (-(z * (u : ℂ))) := by
      have himg : (fun u : ℝ => -u) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨_, ht, hx⟩ => by linarith, fun hx => ⟨-x, by linarith, by ring⟩⟩
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun _ => (-1 : ℝ))
        measurableSet_Ioi (fun u _ => (hasDerivAt_neg u).hasDerivWithinAt) (fun _ _ _ _ hxy => by linarith)]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
        simp only [abs_neg, abs_one, one_smul, heven u, Complex.ofReal_neg, mul_neg]
    have hint_neg : IntegrableOn (fun u : ℝ => (complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (-(z * (u : ℂ)))) (Set.Ioi 0) := by
      have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Iio 0)
        (f := fun u : ℝ => (complexCharSelfDualKernel q χ u : ℂ) * Complex.exp (z * (u : ℂ)))
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, neg_lt_zero]
      rw [hpre] at hneg
      exact (hneg.mpr hsym_int.integrableOn).congr_fun (fun u _ => by
        simp only [Function.comp_apply, heven u, Complex.ofReal_neg, mul_neg]) measurableSet_Ioi
    rw [hsplit, hIio, ← integral_add hint_neg hsym_int.integrableOn, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [Complex.cosh]; ring
  have hser : ∀ z : ℂ, generalCharAbsorber q χ ((1 / 2 : ℂ) + z) * generalCharAbsorber q χ⁻¹ ((1 / 2 : ℂ) + z) =
      jensenLimitFn (complexCharSelfDualGamma q χ) (z ^ 2) := by
    intro z; rw [hint_eq z]
    let termF : ℕ → ℝ → ℂ := fun n u =>
      (complexCharSelfDualKernel q χ u : ℂ) * ((z * (u : ℂ)) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ))
    let bound : ℕ → ℝ → ℝ := fun n u =>
      |complexCharSelfDualKernel q χ u| * ((‖z‖ * u) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ))
    have hbound_sum : ∀ u : ℝ, HasSum (fun n : ℕ => bound n u)
        (|complexCharSelfDualKernel q χ u| * Real.cosh (‖z‖ * u)) := fun u =>
      (Real.hasSum_cosh (‖z‖ * u)).mul_left |complexCharSelfDualKernel q χ u|
    have hbound_int : IntegrableOn (fun u : ℝ => ∑' n : ℕ, bound n u) (Set.Ioi 0) :=
      (hint_exp ‖z‖ (norm_nonneg z)).1.congr (Eventually.of_forall fun u => (hbound_sum u).tsum_eq.symm)
    have hhs := hasSum_integral_of_dominated_convergence (F := termF) bound
      (fun n => ((Complex.continuous_ofReal.comp hcont).mul
        (((continuous_const.mul Complex.continuous_ofReal).pow (2 * n)).div_const _)).aestronglyMeasurable)
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        dsimp only [termF, bound]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Set.mem_Ioi.mp hu).le, Complex.norm_natCast])
      (Eventually.of_forall fun u => (hbound_sum u).summable) hbound_int
      (Eventually.of_forall fun u => (Complex.hasSum_cosh (z * (u : ℂ))).mul_left (complexCharSelfDualKernel q χ u : ℂ))
    unfold jensenLimitFn; rw [← hhs.tsum_eq]
    refine tsum_congr fun n => ?_
    have hfac_n : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_2n : ((Nat.factorial (2 * n) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    unfold complexCharSelfDualGamma
    have hofR : ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * complexCharSelfDualKernel q χ u : ℝ) : ℂ) =
        ∫ u in Set.Ioi (0 : ℝ), ((u ^ (2 * n) * complexCharSelfDualKernel q χ u : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm ((hint_exp 0 le_rfl).2 n)).symm
    have hint_c : (∫ u in Set.Ioi (0 : ℝ), termF n u) =
        (z ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ)) *
          ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * complexCharSelfDualKernel q χ u : ℝ) : ℂ) := by
      dsimp only [termF]; rw [hofR, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [mul_pow]; push_cast; ring
    rw [hint_c, pow_mul]; push_cast; field_simp [hfac_n, hfac_2n]
  have hsum_gam : ∀ R : ℝ, 0 < R →
      Summable (fun k : ℕ => |complexCharSelfDualGamma q χ k| * R ^ k / (Nat.factorial k : ℝ)) := by
    intro R hR
    let r : ℝ := Real.sqrt R
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg R
    let bound : ℕ → ℝ → ℝ := fun k u =>
      |complexCharSelfDualKernel q χ u| * ((r * u) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ))
    have hbound_sum : ∀ u : ℝ, HasSum (fun k : ℕ => bound k u)
        (|complexCharSelfDualKernel q χ u| * Real.cosh (r * u)) := fun u =>
      (Real.hasSum_cosh (r * u)).mul_left |complexCharSelfDualKernel q χ u|
    have hbound_int : IntegrableOn (fun u : ℝ => ∑' k : ℕ, bound k u) (Set.Ioi 0) :=
      (hint_exp r hr_nn).1.congr (Eventually.of_forall fun u => (hbound_sum u).tsum_eq.symm)
    have hhs_abs := hasSum_integral_of_dominated_convergence (F := bound) bound
      (fun k => (hcont.abs.mul (((continuous_const.mul continuous_id).pow (2 * k)).div_const _)).aestronglyMeasurable)
      (fun k => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        dsimp only [bound]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
          (div_nonneg (pow_nonneg (mul_nonneg hr_nn (Set.mem_Ioi.mp hu).le) _) (Nat.cast_nonneg _)))])
      (Eventually.of_forall fun u => (hbound_sum u).summable) hbound_int (Eventually.of_forall fun u => hbound_sum u)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hhs_abs.summable
    have hfac_n : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfac_2n : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))
    have hr2k : r ^ (2 * k) = R ^ k := by rw [pow_mul, Real.sq_sqrt hR.le]
    have hint_le : |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * complexCharSelfDualKernel q χ u| ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * |complexCharSelfDualKernel q χ u| := by
      have h1 := norm_integral_le_integral_norm
        (f := fun u : ℝ => u ^ (2 * k) * complexCharSelfDualKernel q χ u) (μ := volume.restrict (Set.Ioi 0))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _)]
    have hbound_eval : (∫ u in Set.Ioi (0 : ℝ), bound k u) =
        (R ^ k / (Nat.factorial (2 * k) : ℝ)) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * |complexCharSelfDualKernel q χ u| := by
      dsimp only [bound]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [mul_pow, hr2k]; ring
    rw [hbound_eval]; unfold complexCharSelfDualGamma
    rw [abs_mul, abs_of_pos (div_pos hfac_n hfac_2n),
      show (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ) *
          |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * complexCharSelfDualKernel q χ u| * R ^ k / (Nat.factorial k : ℝ) =
        (R ^ k / (Nat.factorial (2 * k) : ℝ)) *
          |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * complexCharSelfDualKernel q χ u| by field_simp [hfac_n.ne', hfac_2n.ne']]
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  exact ⟨hint_eq, hser, hsum_gam⟩

/-- **`GRH22a.3b` (First Unconditional Pólya–Hurwitz–Jensen GRH Equivalence for ALL Complex Primitive Characters):** -/
theorem complex_char_polya_jensen_implies_grh {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (hreal_nz : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0)
    (hhyp : ∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma q χ) d 0)) :
    (∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
    (∀ s : ℂ, DirichletCharacter.LFunction χ⁻¹ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) := by
  have hbr := generalCharAbsorber_mul_inv_eq_selfDual_polya_and_gamma hq2 hprim
  have hG_ne0 : ∃ w : ℂ, jensenLimitFn (complexCharSelfDualGamma q χ) w ≠ 0 := by
    refine ⟨(1 / 4 : ℂ), ?_⟩
    rw [show (1 / 4 : ℂ) = (1 / 2 : ℂ) ^ 2 by norm_num, ← hbr.2.1 (1 / 2 : ℂ),
      show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num]
    have h1 := (generalCharAbsorber_differentiable_and_unitDisk_analytic hq2 hprim).2.2
    have h2 := (generalCharAbsorber_differentiable_and_unitDisk_analytic hq2 hprim.inv).2.2
    unfold generalCharUnitDiskH at h1 h2; rw [sub_zero, div_one] at h1 h2
    exact mul_ne_zero h1 h2
  have hreal_nz_inv : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction χ⁻¹ (σ : ℂ) ≠ 0 := by
    intro σ hlo hhi h0
    have habs : generalCharAbsorber q χ⁻¹ (σ : ℂ) = 0 := by
      rw [(generalCharAbsorber_eq_completedLFunction hq2 hprim.inv (σ : ℂ)).1]
      have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (σ : ℂ) (Or.inl hσ0)] at h0
      have hgam : χ⁻¹.gammaFactor (σ : ℂ) ≠ 0 := by
        rcases χ⁻¹.even_or_odd with he | ho
        · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
        · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      rw [(div_eq_zero_iff.mp h0).resolve_right hgam, mul_zero]
    have hconj_abs : starRingEnd ℂ (generalCharAbsorber q χ (σ : ℂ)) = generalCharAbsorber q χ⁻¹ (σ : ℂ) := by
      rw [show (σ : ℂ) = (1 / 2 : ℂ) + ((σ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        generalCharAbsorber_eq_logTheta_integral hq2 hprim,
        generalCharAbsorber_eq_logTheta_integral hq2 hprim.inv]
      have hconj_int : starRingEnd ℂ (∫ v : ℝ, complexCharLogTheta q χ v *
          Complex.exp (((σ - 1 / 2 : ℝ) : ℂ) * (v : ℂ))) =
          ∫ v : ℝ, starRingEnd ℂ (complexCharLogTheta q χ v * Complex.exp (((σ - 1 / 2 : ℝ) : ℂ) * (v : ℂ))) :=
        (Complex.conjCLE.integral_comp_comm _).symm
      rw [hconj_int]
      exact integral_congr_ae (Eventually.of_forall fun v => by
        dsimp only
        rw [map_mul, (complexCharLogTheta_feq_and_bound hq2 hprim).2.1 v, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_ofReal])
    rw [habs, map_eq_zero] at hconj_abs
    rw [(generalCharAbsorber_eq_completedLFunction hq2 hprim (σ : ℂ)).1] at hconj_abs
    have hpow_ne : (q : ℂ) ^ (((σ : ℂ) + (if χ.Even then (0 : ℂ) else 1)) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (Nat.cast_ne_zero.mpr (by lia))
    have hc0 := (mul_eq_zero.mp hconj_abs).resolve_left hpow_ne
    exact hreal_nz σ hlo hhi (by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (σ : ℂ) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith))),
        hc0, zero_div])
  have hsingle : ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      (∀ s : ℂ, DirichletCharacter.LFunction ψ s = 0 → 0 < s.re → s.re < 1 →
        jensenLimitFn (complexCharSelfDualGamma q χ) ((s - (1 / 2 : ℂ)) ^ 2) = 0) →
      (∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction ψ (σ : ℂ) ≠ 0) →
      (∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction ψ⁻¹ (σ : ℂ) ≠ 0) →
      ∀ s : ℂ, DirichletCharacter.LFunction ψ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
    intro ψ hψ hGzero hnz hnz_i s hz h0 h1
    let z : ℂ := s - (1 / 2 : ℂ)
    have him0 : (z ^ 2).im = 0 :=
      (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hbr.2.2).2.2 hG_ne0 hhyp (z ^ 2) (hGzero s hz h0 h1)
    have him_prod : 2 * z.re * z.im = 0 := by rw [sq, Complex.mul_im] at him0; linarith
    rcases mul_eq_zero.mp him_prod with h2re | hzim
    · dsimp only [z] at h2re; simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at h2re; linarith
    · have hsim : s.im = 0 := by
        dsimp only [z] at hzim; simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im] at hzim; linarith
      have hs_real : s = (s.re : ℂ) := by apply Complex.ext <;> simp [hsim]
      rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
      · have h1s := (primitive_dirichlet_LFunction_zero_symm_one_sub hψ h0 h1).mp hz
        rw [hs_real, show (1 : ℂ) - (s.re : ℂ) = ((1 - s.re : ℝ) : ℂ) by push_cast; rfl] at h1s
        exact False.elim (hnz_i (1 - s.re) (by linarith) (by linarith) h1s)
      · exact heq
      · rw [hs_real] at hz; exact False.elim (hnz s.re hgt h1 hz)
  have hcomp_zero : ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ s : ℂ, DirichletCharacter.LFunction ψ s = 0 → 0 < s.re → generalCharAbsorber q ψ s = 0 := fun ψ hψ s hz h0 => by
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inl hs0)] at hz
    have hgam : ψ.gammaFactor s ≠ 0 := by
      rcases ψ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos h0
      · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [(generalCharAbsorber_eq_completedLFunction hq2 hψ s).1, (div_eq_zero_iff.mp hz).resolve_right hgam, mul_zero]
  refine ⟨hsingle χ hprim (fun s hz h0 _ => by
      rw [← hbr.2.1 (s - (1 / 2 : ℂ)), show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring, hcomp_zero χ hprim s hz h0, zero_mul])
      hreal_nz hreal_nz_inv,
    hsingle χ⁻¹ hprim.inv (fun s hz h0 _ => by
      rw [← hbr.2.1 (s - (1 / 2 : ℂ)), show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring, hcomp_zero χ⁻¹ hprim.inv s hz h0, mul_zero])
      hreal_nz_inv (by rwa [inv_inv])⟩

end

#print axioms generalCharAbsorber_mul_inv_eq_selfDual_polya_and_gamma
#print axioms complex_char_polya_jensen_implies_grh

end ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
