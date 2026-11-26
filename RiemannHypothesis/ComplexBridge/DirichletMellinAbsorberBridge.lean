module

public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

/-!
# Module #152 — `RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge`

Quarantined Stage 10 (`ComplexBridge`, `v1.15.2`) Hurwitz–Mellin functional-equation bridge
split out of `#123` (`SpectralPositivityAndSiegelGate`) so every canonical module (`152/152`)
stays strictly under `900` lines with zero breaking changes to downstream importers.
-/

private def intResidueEquiv (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + (N : ℤ) * p.2
  invFun n := ((n : ZMod N), n / (N : ℤ))
  left_inv := by
    rintro ⟨j, m⟩
    have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Nat.cast_nonneg j.val
    have hjN : (j.val : ℤ) < (N : ℤ) := Nat.cast_lt.mpr j.val_lt
    ext
    · dsimp only
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
    · dsimp only
      rw [Int.add_mul_ediv_left _ _ hN_pos.ne', Int.ediv_eq_zero_of_lt hj0 hjN, zero_add]
  right_inv n := by
    dsimp only
    rw [ZMod.val_intCast, Int.emod_add_mul_ediv]

private theorem int_sumByResidueClasses {N : ℕ} [NeZero N] {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ j : ZMod N, ∑' m : ℤ, f ((j.val : ℤ) + (N : ℤ) * m) := by
  rw [← (intResidueEquiv N).tsum_eq f, Summable.tsum_prod, tsum_fintype]
  · rfl
  · exact hf.comp_injective (intResidueEquiv N).injective

private theorem parityThetaKernel_even_eq_hurwitz_sum {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) {t : ℝ} (ht : 0 < t) :
    parityThetaKernel N χZ .even0 t =
      ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmaj := (HurwitzZeta.hasSum_int_evenKernel 0 (div_pos ht hN_pos)).summable
  have hsum : Summable (fun n : ℤ =>
      (χZ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
    refine Summable.of_norm_bounded hmaj fun n => ?_
    rw [hχZ n, norm_mul, Complex.norm_exp]
    have hre : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))).re =
        -Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) := by
      have hc : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
          ((-Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hre]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (χ.norm_le_one _)
  unfold parityThetaKernel
  rw [int_sumByResidueClasses (N := N) hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_inner := (Complex.hasSum_ofReal.mpr
    (HurwitzZeta.hasSum_int_evenKernel ((j.val : ℝ) / (N : ℝ)) (mul_pos hN_pos ht))).mul_left (χ j)
  rw [← ZMod.toAddCircle_apply j] at h_inner
  rw [← h_inner.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [hχZ ((j.val : ℤ) + (N : ℤ) * m)]
  have hj_mod : (((j.val : ℤ) + (N : ℤ) * m : ℤ) : ZMod N) = j := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  rw [hj_mod, Complex.ofReal_exp]
  congr 1
  congr 1
  push_cast
  field_simp [hN_c0]
  ring

private theorem parityThetaKernel_odd_eq_hurwitz_sum {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) {t : ℝ} (ht : 0 < t) :
    parityThetaKernel N χZ .odd1 t =
      (N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmaj := (HurwitzZeta.hasSum_int_oddKernel 0 (div_pos ht hN_pos)).summable.norm
  have hsum : Summable (fun n : ℤ =>
      (χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
    refine Summable.of_norm_bounded hmaj fun n => ?_
    rw [hχZ n, norm_mul, norm_mul, Complex.norm_exp, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hre : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))).re =
        -Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) := by
      have hc : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
          ((-Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hre, add_zero]
    have hn_abs : ‖(n : ℂ)‖ = |(n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hn_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)) (Real.exp_pos _).le
  unfold parityThetaKernel
  rw [int_sumByResidueClasses (N := N) hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_inner := (Complex.hasSum_ofReal.mpr
    (HurwitzZeta.hasSum_int_oddKernel ((j.val : ℝ) / (N : ℝ)) (mul_pos hN_pos ht))).mul_left
      ((N : ℂ) * χ j)
  rw [← ZMod.toAddCircle_apply j] at h_inner
  rw [← mul_assoc, ← h_inner.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [hχZ ((j.val : ℤ) + (N : ℤ) * m)]
  have hj_mod : (((j.val : ℤ) + (N : ℤ) * m : ℤ) : ZMod N) = j := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  rw [hj_mod, Complex.ofReal_mul, Complex.ofReal_exp]
  have hexp_eq :
      Complex.exp (-((Real.pi : ℂ) * (((j.val : ℤ) + (N : ℤ) * m : ℤ) : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
      Complex.exp (((-Real.pi * ((m : ℝ) + (j.val : ℝ) / (N : ℝ)) ^ 2 * ((N : ℝ) * t) : ℝ) : ℂ)) := by
    congr 1; push_cast; field_simp [hN_c0]; ring
  rw [hexp_eq]
  push_cast
  field_simp [hN_c0]
  ring

private theorem parityThetaKernel_even_feq {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_even : χ.Even) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) {t : ℝ} (ht : 0 < t) :
    parityThetaKernel N χZ .even0 (1 / t) =
      ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * parityThetaKernel N χZ .even0 t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_half_ne : (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hc_pow : (N : ℂ) ^ (1 / 2 : ℂ) = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hN_pos.le]
  have hg_val : gaussSum χ ZMod.stdAddChar = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hr := h_root; unfold DirichletCharacter.rootNumber at hr
    simp only [h_even, ↓reduceIte, pow_zero, div_one, hc_pow] at hr
    exact (div_eq_one_iff_eq hN_half_ne).mp hr
  rw [parityThetaKernel_even_eq_hurwitz_sum hχZ (one_div_pos.mpr ht)]
  have h_cos_sum : ∀ j : ZMod N, HasSum (fun n : ℤ => χ j * (ZMod.stdAddChar (-(j * (-(n : ZMod N)))) *
      (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
      (χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := fun j => by
    have hc := (HurwitzZeta.hasSum_int_cosKernel ((j.val : ℝ) / (N : ℝ)) (div_pos ht hN_pos)).mul_left (χ j)
    rw [← ZMod.toAddCircle_apply j] at hc
    refine hc.congr_fun fun n => ?_; congr 2
    have hstd := ZMod.stdAddChar_coe (N := N) ((j.val : ℤ) * n)
    have hmod : (((j.val : ℤ) * n : ℤ) : ZMod N) = -(j * (-(n : ZMod N))) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, neg_neg]
    rw [hmod] at hstd; rw [hstd]; congr 1; push_cast; ring
  have h_tot_eq : HasSum (fun n : ℤ => (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((χZ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))))
      (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine (hasSum_sum (s := Finset.univ) fun j _ => h_cos_sum j).congr_fun fun n => (?_ : _ = _).symm
    have hdft : (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * (-(n : ZMod N))))) =
        (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (χZ n : ℂ) := by
      rw [show (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * (-(n : ZMod N))))) = ZMod.dft χ (-(n : ZMod N)) by
        rw [ZMod.dft_apply]; refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_comm],
        h_prim.fourierTransform_eq_inv_mul_gaussSum, neg_neg, h_inv, hg_val, hχZ n, mul_comm]
    calc (∑ i : ZMod N, χ i * (ZMod.stdAddChar (-(i * -(n : ZMod N))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
        = (∑ i : ZMod N, χ i * ZMod.stdAddChar (-(i * -(n : ZMod N)))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((χZ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
          rw [hdft, Complex.ofReal_exp, mul_assoc]; congr 3; push_cast; ring
  have h_fe_sum : (∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ)) =
      (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [HurwitzZeta.evenKernel_functional_equation]
    have hdiv1 : 1 / ((N : ℝ) * (1 / t)) = t / (N : ℝ) := by field_simp [ht.ne', hN_pos.ne']
    have hrpow : (1 / (((N : ℝ) * (1 / t)) ^ (1 / 2 : ℝ)) : ℝ) = t ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_div, ← Real.inv_rpow (mul_pos hN_pos (one_div_pos.mpr ht)).le, ← one_div, hdiv1, Real.div_rpow ht.le hN_pos.le]
    rw [hdiv1, hrpow, Complex.ofReal_mul, Complex.ofReal_div]; ring
  rw [h_fe_sum, ← h_tot_eq.tsum_eq, tsum_mul_left]; unfold parityThetaKernel
  calc (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ((((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _)
      = ((((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _) := by ring
    _ = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _ := by rw [div_self hN_half_ne, one_mul]

private theorem parityThetaKernel_odd_feq {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_odd : χ.Odd) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) {t : ℝ} (ht : 0 < t) :
    parityThetaKernel N χZ .odd1 (1 / t) =
      ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * parityThetaKernel N χZ .odd1 t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_half_ne : (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hN_32_ne : (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hc_pow : (N : ℂ) ^ (1 / 2 : ℂ) = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hN_pos.le]
  have hg_val : gaussSum χ ZMod.stdAddChar = Complex.I * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hr := h_root; unfold DirichletCharacter.rootNumber at hr
    simp only [h_odd.not_even, ↓reduceIte, pow_one, hc_pow] at hr
    have h1 := (div_eq_one_iff_eq hN_half_ne).mp hr
    linear_combination (div_eq_iff Complex.I_ne_zero).mp h1
  rw [parityThetaKernel_odd_eq_hurwitz_sum hχZ (one_div_pos.mpr ht)]
  have h_sin_sum : ∀ j : ZMod N, HasSum (fun n : ℤ => χ j * (-Complex.I * (n : ℂ) * ZMod.stdAddChar (-(j * (-(n : ZMod N)))) *
      (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
      (χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := fun j => by
    have hs := (HurwitzZeta.hasSum_int_sinKernel ((j.val : ℝ) / (N : ℝ)) (div_pos ht hN_pos)).mul_left (χ j)
    rw [← ZMod.toAddCircle_apply j] at hs
    refine hs.congr_fun fun n => ?_; congr 1; congr 1; congr 1
    have hstd := ZMod.stdAddChar_coe (N := N) ((j.val : ℤ) * n)
    have hmod : (((j.val : ℤ) * n : ℤ) : ZMod N) = -(j * (-(n : ZMod N))) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, neg_neg]
    rw [hmod] at hstd; rw [hstd]; congr 1; push_cast; ring
  have h_tot_eq : HasSum (fun n : ℤ => (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))))
      (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine (hasSum_sum (s := Finset.univ) fun j _ => h_sin_sum j).congr_fun fun n => (?_ : _ = _).symm
    have hdft : (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * (-(n : ZMod N))))) =
        Complex.I * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (χZ n : ℂ) := by
      rw [show (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * (-(n : ZMod N))))) = ZMod.dft χ (-(n : ZMod N)) by
        rw [ZMod.dft_apply]; refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_comm],
        h_prim.fourierTransform_eq_inv_mul_gaussSum, neg_neg, h_inv, hg_val, hχZ n]; ring
    calc (∑ i : ZMod N, χ i * (-Complex.I * (n : ℂ) * ZMod.stdAddChar (-(i * -(n : ZMod N))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
        = (-Complex.I * (n : ℂ)) * (∑ i : ZMod N, χ i * ZMod.stdAddChar (-(i * -(n : ZMod N)))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
          rw [hdft, Complex.ofReal_exp]
          have hI : (-Complex.I * (n : ℂ)) * (Complex.I * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (χZ n : ℂ)) =
              (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((χZ n : ℂ) * (n : ℂ)) := by
            calc (-Complex.I * (n : ℂ)) * (Complex.I * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (χZ n : ℂ))
                = -(Complex.I * Complex.I) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((χZ n : ℂ) * (n : ℂ)) := by ring
              _ = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((χZ n : ℂ) * (n : ℂ)) := by rw [Complex.I_mul_I]; ring
          rw [hI, mul_assoc]; congr 3; push_cast; ring
  have h_fe_sum : (∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ)) =
      (((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
        (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [HurwitzZeta.oddKernel_functional_equation]
    have hdiv1 : 1 / ((N : ℝ) * (1 / t)) = t / (N : ℝ) := by field_simp [ht.ne', hN_pos.ne']
    have hrpow : (1 / (((N : ℝ) * (1 / t)) ^ (3 / 2 : ℝ)) : ℝ) = t ^ (3 / 2 : ℝ) / (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [one_div, ← Real.inv_rpow (mul_pos hN_pos (one_div_pos.mpr ht)).le, ← one_div, hdiv1, Real.div_rpow ht.le hN_pos.le]
    rw [hdiv1, hrpow, Complex.ofReal_mul, Complex.ofReal_div]; ring
  have hN_pow_id : (N : ℂ) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    have hr : (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    exact_mod_cast hr
  rw [h_fe_sum, ← h_tot_eq.tsum_eq, tsum_mul_left]; unfold parityThetaKernel
  calc (N : ℂ) * ((((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          ((((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _))
      = (((N : ℂ) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          (((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _) := by ring
    _ = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _ := by rw [hN_pow_id, div_self hN_32_ne, one_mul]

private theorem strongFEPair_mellin_eq_two_mul_cosh_Ioi1
    (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (hg : P.g = P.f) (hε : P.ε = 1) (s : ℂ) :
    let w : ℂ := (s + ((P.k : ℂ) - 1 / 2)) / 2
    let expPow : ℂ := (P.k : ℂ) / 2 - 1
    mellin P.f w =
      2 * ∫ t in Set.Ioi (1 : ℝ),
        P.f t * ((t : ℂ) ^ expPow) *
          absorberCoshKernel (s * (1 - s)) ((1 / 2 : ℂ) * (Real.log t : ℂ)) := by
  intro w expPow
  let h_top : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator P.f
  have hf_Ioo : ∀ t : ℝ, 0 < t → t < 1 → P.f t = (t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹ := by
    intro t ht0 ht1
    have hinv_gt1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
    have hfe := P.h_feq t⁻¹ (Set.mem_Ioi.mpr (inv_pos.mpr ht0))
    rw [one_div, inv_inv, hε, one_mul, hg, smul_eq_mul] at hfe
    have hcp : (((t⁻¹ : ℝ) ^ P.k : ℝ) : ℂ) = (t : ℂ) ^ (-(P.k : ℂ)) := by
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, Complex.ofReal_cpow ht0.le, Complex.ofReal_neg]
    rw [hfe, hcp]
    simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr hinv_gt1)]
  have hmellin_top : ∀ z : ℂ, MellinConvergent h_top z ∧
      mellin h_top z = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * P.f t := by
    intro z
    have hint1 := ((hP.hasMellin z).1).mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hint_htop : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) • h_top t) (Set.Ioi (0 : ℝ)) := by
      rw [show (fun t : ℝ => (t : ℂ) ^ (z - 1) • h_top t) =
          (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (z - 1) • P.f t) by
        ext t; by_cases ht : 1 < t
        · simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        · simp [h_top, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt ht))],
        IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
      exact hint1
    refine ⟨hint_htop, ?_⟩
    unfold mellin
    rw [show (fun t : ℝ => (t : ℂ) ^ (z - 1) • h_top t) =
        (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (z - 1) * P.f t) by
      ext t; by_cases ht : 1 < t
      · simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      · simp [h_top, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt ht))],
      setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  have hmellin_bot : mellin (fun t : ℝ => (t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹) w =
      mellin h_top ((P.k : ℂ) - w) := by
    have hshift : mellin (fun t : ℝ => (t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹) w =
        mellin (fun t : ℝ => h_top t⁻¹) (w - (P.k : ℂ)) := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
      simp only [smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ htc]; congr 2; ring
    rw [hshift, mellin_comp_inv]; congr 1; ring
  have hmc_bot : MellinConvergent (fun t : ℝ => (t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹) w := by
    have hint_oo : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • P.f t) (Set.Ioo (0 : ℝ) 1) :=
      ((hP.hasMellin w).1).mono_set Set.Ioo_subset_Ioi_self
    change IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • ((t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹)) (Set.Ioi (0 : ℝ))
    rw [show (fun t : ℝ => (t : ℂ) ^ (w - 1) • ((t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) • P.f t) by
      ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem ht, hf_Ioo t ht.1 ht.2]
      · rw [Set.indicator_of_notMem ht]
        have hnot : t⁻¹ ∉ Set.Ioi (1 : ℝ) := fun hgt => by
          have ht0 : 0 < t := inv_pos.mp (by linarith [Set.mem_Ioi.mp hgt])
          exact ht ⟨ht0, (one_lt_inv₀ ht0).mp (Set.mem_Ioi.mp hgt)⟩
        simp [h_top, Set.indicator_of_notMem hnot],
      IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact hint_oo
  have hf_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (t : ℂ) ^ (w - 1) • P.f t =
        (t : ℂ) ^ (w - 1) • h_top t +
          (t : ℂ) ^ (w - 1) • ((t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))] with t ht ht1
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · have h1 : h_top t = 0 := Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le) _
      rw [hf_Ioo t (Set.mem_Ioi.mp ht) hlt, h1, smul_zero, zero_add]
    · have h2 : h_top t⁻¹ = 0 := Set.indicator_of_notMem (Set.notMem_Ioi.mpr (inv_lt_one_of_one_lt₀ hgt).le) _
      rw [h2, mul_zero, smul_zero, add_zero]
      simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
  have hsplit : mellin P.f w = mellin h_top w + mellin h_top ((P.k : ℂ) - w) := by
    rw [← hmellin_bot]; unfold mellin
    rw [integral_congr_ae hf_ae, integral_add (hmellin_top w).1 hmc_bot]
  rw [hsplit, (hmellin_top w).2, (hmellin_top ((P.k : ℂ) - w)).2]
  have hint_mk : ∀ z : ℂ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * P.f t) (Set.Ioi (1 : ℝ)) := fun z =>
    ((hmellin_top z).1.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t ht => by simp [h_top, Set.indicator_of_mem ht]) measurableSet_Ioi
  rw [← integral_add (hint_mk w) (hint_mk ((P.k : ℂ) - w)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  rw [(spectralAbsorberA_critical_line_and_siegel_window s 0 0).1.symm, absorberCoshKernel_eq_cosh, Complex.cosh]
  have hlog_c : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
  have hexp_p : Complex.exp ((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log t : ℂ))) = (t : ℂ) ^ ((s - 1 / 2) / 2) := by
    rw [Complex.cpow_def_of_ne_zero htc, hlog_c]; congr 1; ring
  have hexp_m : Complex.exp (-((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log t : ℂ)))) = (t : ℂ) ^ (-((s - 1 / 2) / 2)) := by
    rw [Complex.cpow_def_of_ne_zero htc, hlog_c]; congr 1; ring
  have hpow1 : (t : ℂ) ^ expPow * (t : ℂ) ^ ((s - 1 / 2) / 2) = (t : ℂ) ^ (w - 1) := by
    rw [← Complex.cpow_add _ _ htc]; congr 1; dsimp only [expPow, w]; ring
  have hpow2 : (t : ℂ) ^ expPow * (t : ℂ) ^ (-((s - 1 / 2) / 2)) = (t : ℂ) ^ ((P.k : ℂ) - w - 1) := by
    rw [← Complex.cpow_add _ _ htc]; congr 1; dsimp only [expPow, w]; ring
  rw [hexp_p, hexp_m]
  calc (t : ℂ) ^ (w - 1) * P.f t + (t : ℂ) ^ ((P.k : ℂ) - w - 1) * P.f t
      = P.f t * ((t : ℂ) ^ expPow * (t : ℂ) ^ ((s - 1 / 2) / 2) +
          (t : ℂ) ^ expPow * (t : ℂ) ^ (-((s - 1 / 2) / 2))) := by
        rw [hpow1, hpow2]; ring
    _ = 2 * (P.f t * (t : ℂ) ^ expPow *
          (((t : ℂ) ^ ((s - 1 / 2) / 2) + (t : ℂ) ^ (-((s - 1 / 2) / 2))) / 2)) := by ring

private theorem continuousOn_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {U : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) : ContinuousOn (fun t => ∑ i ∈ s, f i t) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))).congr fun _ _ => Finset.sum_insert ha

private theorem integrable_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Integrable (fun u => ∑ i ∈ s, f i u) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun u => ∑ i ∈ insert a s, f i u) = (f a + fun u => ∑ i ∈ s, f i u) :=
      funext fun _ => Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem integral_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (∫ u in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Set.Ioi (0 : ℝ), f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_sum_local s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [show (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u from
        funext fun _ => Finset.sum_insert ha,
      integral_add h1 h2, Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem isBigO_comp_pos_mul {f : ℝ → ℂ} {N : ℝ} (hN : 0 < N) {r : ℝ}
    (hf : f =O[atTop] fun x : ℝ => x ^ r) :
    (fun t : ℝ => f (N * t)) =O[atTop] fun t : ℝ => t ^ r := by
  refine (hf.comp_tendsto (Filter.Tendsto.const_mul_atTop hN tendsto_id)).trans
    (Asymptotics.IsBigO.of_bound (N ^ r) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (mul_pos hN ht) r),
    abs_of_pos (Real.rpow_pos_of_pos ht r), Real.mul_rpow hN.le ht.le]

/-- **`HYP-RH-03a` Core Bridge (Even Parity):** Global identity linking `completedCharAbsorber`
    to Mathlib's `DirichletCharacter.completedLFunction`. -/
theorem completedCharAbsorber_even_eq_completedLFunction_bridge {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_even : χ.Even) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) (s : ℂ) :
    completedCharAbsorber N χZ .even0 (s * (1 - s)) =
      (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hχ_ne1 : χ ≠ 1 := fun h => by
    rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
  have hχ0 : χ 0 = 0 := χ.map_zero' (by linarith)
  let K : ℝ → ℂ := fun u => ∑ j : ZMod N, χ j *
    ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
      (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)
  have hK_eq_theta : ∀ t : ℝ, 0 < t → K ((N : ℝ) * t) = parityThetaKernel N χZ .even0 t := fun t ht => by
    rw [parityThetaKernel_even_eq_hurwitz_sum hχZ ht]
    dsimp only [K, HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hzero : (∑ x : ZMod N, χ x * (if ZMod.toAddCircle x = 0 then (1 : ℂ) else 0)) = 0 := by
      simp only [ZMod.toAddCircle_eq_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hχ0]
    rw [hzero, sub_zero]
  have hcont_theta : ContinuousOn (parityThetaKernel N χZ .even0) (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.congr (f := fun t => ∑ j : ZMod N,
        χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)) ?_
      (fun t ht => parityThetaKernel_even_eq_hurwitz_sum hχZ (Set.mem_Ioi.mp ht))
    refine continuousOn_sum_local Finset.univ fun j _ => ContinuousOn.mul continuousOn_const ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      ((HurwitzZeta.continuousOn_evenKernel (ZMod.toAddCircle j)).comp
        (continuous_const.mul continuous_id).continuousOn
        (fun t ht => Set.mem_Ioi.mpr (mul_pos hN_pos (Set.mem_Ioi.mp ht))))
  have htop_theta : ∀ r : ℝ, (fun t : ℝ => parityThetaKernel N χZ .even0 t - 0) =O[atTop] (· ^ r) := fun r => by
    have hsum_o := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (ZMod N))) fun j _ =>
      ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hf_top r).const_mul_left (χ j)
    have hK_top : K =O[atTop] (· ^ r) :=
      hsum_o.congr' (Eventually.of_forall fun u => Finset.sum_apply u Finset.univ _) .rfl
    refine (isBigO_comp_pos_mul (f := K) hN_pos hK_top).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hK_eq_theta t ht).trans (sub_zero _).symm
  let PΘ : WeakFEPair ℂ := {
    f := parityThetaKernel N χZ .even0, g := parityThetaKernel N χZ .even0,
    k := 1 / 2, ε := 1, f₀ := 0, g₀ := 0,
    hf_int := hcont_theta.locallyIntegrableOn measurableSet_Ioi,
    hg_int := hcont_theta.locallyIntegrableOn measurableSet_Ioi,
    hk := by norm_num, hε := one_ne_zero,
    h_feq := fun x hx => by
      rw [one_mul, smul_eq_mul]
      exact parityThetaKernel_even_feq h_prim h_even h_inv h_root hχZ (Set.mem_Ioi.mp hx),
    hf_top := htop_theta, hg_top := htop_theta }
  have hStrong : IsStrongFEPair PΘ := ⟨rfl, rfl⟩
  let LHS : ℂ → ℂ := fun z => completedCharAbsorber N χZ .even0 (z * (1 - z))
  let RHS : ℂ → ℂ := fun z => (N : ℂ) ^ (z / 2) * DirichletCharacter.completedLFunction χ z
  have hχZ0 : χZ 0 = 0 := by have h1 := hχZ 0; rw [Int.cast_zero, hχ0] at h1; exact_mod_cast h1
  have hB : ∃ C : ℝ, ∀ n : ℤ, |(χZ n : ℝ)| ≤ C := ⟨1, fun n => by
    have h1 : ‖(χZ n : ℂ)‖ ≤ 1 := by rw [hχZ n]; exact χ.norm_le_one _
    rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at h1⟩
  have hLHS_diff : Differentiable ℂ LHS :=
    ((completedAbsorbers_entire (by linarith : 1 ≤ N) .even0 hχZ0 hB).2).comp
      (differentiable_id.mul ((differentiable_const (1 : ℂ)).sub differentiable_id))
  have hRHS_diff : Differentiable ℂ RHS :=
    ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hN_c0)).mul
      (DirichletCharacter.differentiable_completedLFunction hχ_ne1)
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → LHS z = RHS z := fun z hz => by
    have hsplit := strongFEPair_mellin_eq_two_mul_cosh_Ioi1 PΘ hStrong rfl rfl z
    dsimp only [PΘ] at hsplit
    rw [show (z + ((1 / 2 : ℝ) - 1 / 2)) / 2 = z / 2 by push_cast; ring,
      show ((1 / 2 : ℝ) : ℂ) / 2 - 1 = -(3 / 4 : ℂ) by push_cast; ring] at hsplit
    have hm_resc : mellin (parityThetaKernel N χZ .even0) (z / 2) = (N : ℂ) ^ (-(z / 2)) * mellin K (z / 2) := by
      have hcongr : mellin (parityThetaKernel N χZ .even0) (z / 2) = mellin (fun t => K ((N : ℝ) * t)) (z / 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          dsimp only; rw [← hK_eq_theta t (Set.mem_Ioi.mp ht)]
      rw [hcongr, mellin_comp_mul_left K (z / 2) hN_pos, Complex.ofReal_natCast, smul_eq_mul]
    have hz2 : (1 / 2 : ℝ) < (z / 2).re := by simp only [Complex.div_ofNat_re]; linarith
    have hmK : mellin K (z / 2) =
        2 * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) z := by
      unfold mellin K
      have hint_j : ∀ j ∈ (Finset.univ : Finset (ZMod N)), Integrable (fun u : ℝ =>
          (u : ℂ) ^ (z / 2 - 1) • (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀))) (volume.restrict (Set.Ioi (0 : ℝ))) := fun j _ => by
        have hm_j := ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hasMellin hz2).1
        change Integrable _ _ at hm_j
        exact (hm_j.const_mul (χ j)).congr
          (Eventually.of_forall fun _ => by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_left_comm])
      rw [show (fun u : ℝ => (u : ℂ) ^ (z / 2 - 1) • ∑ j : ZMod N,
          χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)) =
          fun u : ℝ => ∑ j : ZMod N, (u : ℂ) ^ (z / 2 - 1) •
            (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
              (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)) from funext fun _ => Finset.smul_sum,
        integral_sum_local Finset.univ hint_j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm_j := ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hasMellin hz2).2
      have hpull : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z / 2 - 1) •
          (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀))) =
          χ j * mellin (fun u => (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀) (z / 2) := by
        unfold mellin; rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [smul_eq_mul, mul_left_comm]
      rw [hpull, hm_j, HurwitzZeta.completedHurwitzZetaEven]; ring
    dsimp only [LHS, RHS]
    rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_even h_even.to_fun]
    have hpow_N : (N : ℂ) ^ (-(z / 2)) * (N : ℂ) ^ z = (N : ℂ) ^ (z / 2) := by
      rw [← Complex.cpow_add _ _ hN_c0]; congr 1; ring
    have hN_cancel : (N : ℂ) ^ z * (N : ℂ) ^ (-z) = 1 := by
      rw [← Complex.cpow_add _ _ hN_c0, add_neg_cancel, Complex.cpow_zero]
    refine mul_left_cancel₀ two_ne_zero ?_
    dsimp only [completedCharAbsorber]
    rw [← hsplit, hm_resc, hmK]
    set S := ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) z
    calc (N : ℂ) ^ (-(z / 2)) * (2 * S)
        = 2 * ((N : ℂ) ^ (-(z / 2)) * (((N : ℂ) ^ z * (N : ℂ) ^ (-z)) * S)) := by rw [hN_cancel]; ring
      _ = 2 * (((N : ℂ) ^ (-(z / 2)) * (N : ℂ) ^ z) * ((N : ℂ) ^ (-z) * S)) := by ring
      _ = 2 * ((N : ℂ) ^ (z / 2) * ((N : ℂ) ^ (-z) * S)) := by rw [hpow_N]
  rw [← analyticOnNhd_univ_iff_differentiable] at hLHS_diff hRHS_diff
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  exact congr_fun (hLHS_diff.eq_of_eventuallyEq hRHS_diff (eventually_of_mem hV heq_gt1)) s

/-- **`HYP-RH-03a` Core Bridge (Odd Parity):** Global identity linking `completedCharAbsorber`
    to Mathlib's `DirichletCharacter.completedLFunction`. -/
theorem completedCharAbsorber_odd_eq_completedLFunction_bridge {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_odd : χ.Odd) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) (s : ℂ) :
    completedCharAbsorber N χZ .odd1 (s * (1 - s)) =
      (N : ℂ) ^ ((s + 1) / 2) * DirichletCharacter.completedLFunction χ s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  let K : ℝ → ℂ := fun u =>
    (N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u
  have hK_eq_theta : ∀ t : ℝ, 0 < t → K ((N : ℝ) * t) = parityThetaKernel N χZ .odd1 t := fun t ht => by
    rw [parityThetaKernel_odd_eq_hurwitz_sum hχZ ht]
    dsimp only [K, HurwitzZeta.hurwitzOddFEPair, Function.comp_apply]
  have hcont_theta : ContinuousOn (parityThetaKernel N χZ .odd1) (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.congr (f := fun t => (N : ℂ) * ∑ j : ZMod N,
        χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)) ?_
      (fun t ht => parityThetaKernel_odd_eq_hurwitz_sum hχZ (Set.mem_Ioi.mp ht))
    refine ContinuousOn.mul continuousOn_const
      (continuousOn_sum_local Finset.univ fun j _ => ContinuousOn.mul continuousOn_const ?_)
    exact Complex.continuous_ofReal.comp_continuousOn
      ((HurwitzZeta.continuousOn_oddKernel (ZMod.toAddCircle j)).comp
        (continuous_const.mul continuous_id).continuousOn
        (fun t ht => Set.mem_Ioi.mpr (mul_pos hN_pos (Set.mem_Ioi.mp ht))))
  have htop_theta : ∀ r : ℝ, (fun t : ℝ => parityThetaKernel N χZ .odd1 t - 0) =O[atTop] (· ^ r) := fun r => by
    have hsum_o := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (ZMod N))) fun j _ => by
      have hj := (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).hf_top r
      simp only [HurwitzZeta.hurwitzOddFEPair_f₀, sub_zero] at hj
      exact hj.const_mul_left (χ j)
    have hK_top : K =O[atTop] (· ^ r) :=
      (hsum_o.const_mul_left (N : ℂ)).congr'
        (Eventually.of_forall fun u => by dsimp only [K]; rw [Finset.sum_apply]) .rfl
    refine (isBigO_comp_pos_mul (f := K) hN_pos hK_top).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hK_eq_theta t ht).trans (sub_zero _).symm
  let PΘ : WeakFEPair ℂ := {
    f := parityThetaKernel N χZ .odd1, g := parityThetaKernel N χZ .odd1,
    k := 3 / 2, ε := 1, f₀ := 0, g₀ := 0,
    hf_int := hcont_theta.locallyIntegrableOn measurableSet_Ioi,
    hg_int := hcont_theta.locallyIntegrableOn measurableSet_Ioi,
    hk := by norm_num, hε := one_ne_zero,
    h_feq := fun x hx => by
      rw [one_mul, smul_eq_mul]
      exact parityThetaKernel_odd_feq h_prim h_odd h_inv h_root hχZ (Set.mem_Ioi.mp hx),
    hf_top := htop_theta, hg_top := htop_theta }
  have hStrong : IsStrongFEPair PΘ := ⟨rfl, rfl⟩
  have hsplit := strongFEPair_mellin_eq_two_mul_cosh_Ioi1 PΘ hStrong rfl rfl s
  dsimp only [PΘ] at hsplit
  rw [show (s + ((3 / 2 : ℝ) - 1 / 2)) / 2 = (s + 1) / 2 by push_cast; ring,
    show ((3 / 2 : ℝ) : ℂ) / 2 - 1 = -(1 / 4 : ℂ) by push_cast; ring] at hsplit
  have hm_resc : mellin (parityThetaKernel N χZ .odd1) ((s + 1) / 2) =
      (N : ℂ) ^ (-((s + 1) / 2)) * mellin K ((s + 1) / 2) := by
    have hcongr : mellin (parityThetaKernel N χZ .odd1) ((s + 1) / 2) =
        mellin (fun t => K ((N : ℝ) * t)) ((s + 1) / 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        dsimp only; rw [← hK_eq_theta t (Set.mem_Ioi.mp ht)]
    rw [hcongr, mellin_comp_mul_left K ((s + 1) / 2) hN_pos, Complex.ofReal_natCast, smul_eq_mul]
  have hmK : mellin K ((s + 1) / 2) =
      2 * (N : ℂ) * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s := by
    unfold mellin K
    have hint_j : ∀ j ∈ (Finset.univ : Finset (ZMod N)), Integrable (fun u : ℝ =>
        (u : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) (volume.restrict (Set.Ioi (0 : ℝ))) := fun j _ => by
      have hm_j := ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin ((s + 1) / 2)).1
      change Integrable _ _ at hm_j
      exact (hm_j.const_mul (χ j)).congr
        (Eventually.of_forall fun _ => by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_left_comm])
    have hsum_fn : (fun u : ℝ => (u : ℂ) ^ ((s + 1) / 2 - 1) •
        ((N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) =
        fun u : ℝ => (N : ℂ) * ∑ j : ZMod N, (u : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u) := by
      ext u; simp only [smul_eq_mul]; rw [← mul_assoc, mul_comm ((u : ℂ) ^ _), mul_assoc, Finset.mul_sum]
    have hint_pull : (∫ u in Set.Ioi (0 : ℝ), (N : ℂ) * ∑ j : ZMod N, (u : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) =
        (N : ℂ) * ∫ u in Set.Ioi (0 : ℝ), ∑ j : ZMod N, (u : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u) :=
      integral_const_mul (N : ℂ) _
    rw [hsum_fn, hint_pull, integral_sum_local Finset.univ hint_j,
      show 2 * (N : ℂ) * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s =
        (N : ℂ) * ∑ j : ZMod N, 2 * (χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s) by
        rw [mul_comm (2 : ℂ) (N : ℂ), mul_assoc, Finset.mul_sum]]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hm_j := ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin ((s + 1) / 2)).2
    have hpull : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((s + 1) / 2 - 1) •
        (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) =
        χ j * mellin (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f ((s + 1) / 2) := by
      unfold mellin; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [smul_eq_mul, mul_left_comm]
    rw [hpull, hm_j, HurwitzZeta.completedHurwitzZetaOdd]; ring
  rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_odd h_odd.to_fun]
  have hpow_N : (N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ s = (N : ℂ) ^ ((s + 1) / 2) := by
    calc (N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ s
        = (N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) ^ (1 : ℂ) * (N : ℂ) ^ s := by rw [Complex.cpow_one]
      _ = (N : ℂ) ^ ((s + 1) / 2) := by
        rw [← Complex.cpow_add _ _ hN_c0, ← Complex.cpow_add _ _ hN_c0]; congr 1; ring
  have hN_cancel : (N : ℂ) ^ s * (N : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ hN_c0, add_neg_cancel, Complex.cpow_zero]
  refine mul_left_cancel₀ two_ne_zero ?_
  dsimp only [completedCharAbsorber]
  rw [← hsplit, hm_resc, hmK]
  set S := ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s
  calc (N : ℂ) ^ (-((s + 1) / 2)) * (2 * (N : ℂ) * S)
      = 2 * ((N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) * (((N : ℂ) ^ s * (N : ℂ) ^ (-s)) * S)) := by rw [hN_cancel]; ring
    _ = 2 * (((N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ s) * ((N : ℂ) ^ (-s) * S)) := by ring
    _ = 2 * ((N : ℂ) ^ ((s + 1) / 2) * ((N : ℂ) ^ (-s) * S)) := by rw [hpow_N]

end

#print axioms completedCharAbsorber_even_eq_completedLFunction_bridge
#print axioms completedCharAbsorber_odd_eq_completedLFunction_bridge

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge
