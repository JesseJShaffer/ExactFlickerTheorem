module

public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
public import Mathlib.NumberTheory.GaussSum

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge

@[expose] public section

-- ============================================================================
-- SECTION 1: GENERAL COMPLEX PRIMITIVE CHARACTER THETA KERNEL & ABSORBER
-- ============================================================================

/-- General parity-indexed theta kernel `Θ_χ(t)` for ANY complex Dirichlet character
    `χ : DirichletCharacter ℂ N` (dropping `#123`'s real-character `χZ : ℤ → ℤ` restriction):
    - Even `χ`: `∑_{n ∈ ℤ} χ(n) exp(-π n^2 t / N)`,
    - Odd `χ`:  `∑_{n ∈ ℤ} χ(n) n exp(-π n^2 t / N)`. -/
noncomputable def complexParityThetaKernel (N : ℕ) (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ :=
  if χ.Even then
    ∑' n : ℤ, χ (n : ZMod N) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))
  else
    ∑' n : ℤ, χ (n : ZMod N) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))

/-- General pole-free completed character absorber for ANY primitive complex Dirichlet character
    `χ : DirichletCharacter ℂ N` (`N ≥ 2`), with asymmetric dual term `χ.rootNumber * Θ_{χ⁻¹}`:
    `generalCharAbsorber N χ s = (1/2) ∫_{t > 1} (Θ_χ(t) t^{(s+a)/2 - 1} + ε_χ Θ_{χ⁻¹}(t) t^{(1-s+a)/2 - 1}) dt`. -/
noncomputable def generalCharAbsorber (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  let a : ℂ := if χ.Even then 0 else 1
  (1 / 2 : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
    (complexParityThetaKernel N χ t * (t : ℂ) ^ ((s + a) / 2 - 1) +
      χ.rootNumber * complexParityThetaKernel N χ⁻¹ t * (t : ℂ) ^ ((1 - s + a) / 2 - 1))

/-- Unit-disk Möbius transform `H_χ(u) = generalCharAbsorber N χ (1 / (1 - u))` for ANY
    complex primitive character `χ`, mapping `Re(s) > 1/2` bijectively onto `‖u‖ < 1`. -/
noncomputable def generalCharUnitDiskH (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (u : ℂ) : ℂ :=
  generalCharAbsorber N χ (1 / (1 - u))

-- ============================================================================
-- SECTION 2: PARITY, HURWITZ DECOMPOSITION & GENERAL THETA MODULARITY (`GRH3a.1`)
-- ============================================================================

private theorem inv_even_iff_even {N : ℕ} (χ : DirichletCharacter ℂ N) :
    χ⁻¹.Even ↔ χ.Even := by
  have hneg : χ⁻¹ (-1 : ZMod N) * χ (-1 : ZMod N) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
  rcases χ.even_or_odd with he | ho
  · have h1 : χ (-1 : ZMod N) = 1 := he
    rw [h1, mul_one] at hneg
    exact ⟨fun _ => he, fun _ => hneg⟩
  · have h1 : χ (-1 : ZMod N) = -1 := ho
    rw [h1, mul_neg_one] at hneg
    have hinv : χ⁻¹ (-1 : ZMod N) = -1 := by linear_combination -hneg
    exact ⟨fun h => by change χ⁻¹ (-1 : ZMod N) = 1 at h; rw [hinv] at h; norm_num at h,
      fun he => (χ.not_even_and_odd ⟨he, ho⟩).elim⟩

private theorem zmod_add_mul_cast {N : ℕ} [NeZero N] (j : ZMod N) (m : ℤ) :
    (((j.val : ℤ) + (N : ℤ) * m : ℤ) : ZMod N) = j := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]

private theorem natCast_cpow_halfC {N : ℕ} [NeZero N] :
    (N : ℂ) ^ (1 / 2 : ℂ) = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (Nat.cast_nonneg N)]

private theorem stdAddChar_neg_mul_neg {N : ℕ} [NeZero N] (j : ZMod N) (n : ℤ) :
    ZMod.stdAddChar (-(j * -(n : ZMod N))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((j.val : ℝ) / (N : ℝ) : ℂ)) := by
  have hstd := ZMod.stdAddChar_coe (N := N) ((j.val : ℤ) * n)
  have hmod : (((j.val : ℤ) * n : ℤ) : ZMod N) = -(j * -(n : ZMod N)) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, neg_neg]
  rw [hmod] at hstd; rw [hstd]; congr 1; push_cast; ring

private theorem dft_neg_prim {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (h_prim : χ.IsPrimitive) (n : ℤ) :
    (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * -(n : ZMod N)))) =
      gaussSum χ ZMod.stdAddChar * χ⁻¹ (n : ZMod N) := by
  rw [show (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * -(n : ZMod N)))) = ZMod.dft χ (-(n : ZMod N)) by
    rw [ZMod.dft_apply]; exact Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_comm],
    h_prim.fourierTransform_eq_inv_mul_gaussSum, neg_neg, mul_comm]

private def intResidueEquivC (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + (N : ℤ) * p.2
  invFun n := ((n : ZMod N), n / (N : ℤ))
  left_inv := by
    rintro ⟨j, m⟩
    have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
    ext
    · exact zmod_add_mul_cast j m
    · dsimp only
      rw [Int.add_mul_ediv_left _ _ hN_pos.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg j.val) (Nat.cast_lt.mpr j.val_lt), zero_add]
  right_inv n := by dsimp only; rw [ZMod.val_intCast, Int.emod_add_mul_ediv]

private theorem int_sumByResidueClassesC {N : ℕ} [NeZero N] {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ j : ZMod N, ∑' m : ℤ, f ((j.val : ℤ) + (N : ℤ) * m) := by
  rw [← (intResidueEquivC N).tsum_eq f, Summable.tsum_prod, tsum_fintype]
  · rfl
  · exact hf.comp_injective (intResidueEquivC N).injective

private theorem complexParityThetaKernel_even_eq_hurwitz {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (h_even : χ.Even) {t : ℝ} (ht : 0 < t) :
    complexParityThetaKernel N χ t =
      ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : Summable (fun n : ℤ =>
      χ (n : ZMod N) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
    refine Summable.of_norm_bounded (HurwitzZeta.hasSum_int_evenKernel 0 (div_pos ht hN_pos)).summable fun n => ?_
    rw [norm_mul, Complex.norm_exp,
      show (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
        ((-Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (χ.norm_le_one _)
  unfold complexParityThetaKernel; simp only [h_even, ↓reduceIte]
  rw [int_sumByResidueClassesC (N := N) hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_inner := (Complex.hasSum_ofReal.mpr
    (HurwitzZeta.hasSum_int_evenKernel ((j.val : ℝ) / (N : ℝ)) (mul_pos hN_pos ht))).mul_left (χ j)
  rw [← ZMod.toAddCircle_apply j] at h_inner; rw [← h_inner.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [zmod_add_mul_cast, Complex.ofReal_exp]; congr 2; push_cast; field_simp [hN_c0]; ring

private theorem complexParityThetaKernel_odd_eq_hurwitz {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (h_odd : χ.Odd) {t : ℝ} (ht : 0 < t) :
    complexParityThetaKernel N χ t =
      (N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : Summable (fun n : ℤ =>
      χ (n : ZMod N) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
    refine Summable.of_norm_bounded (HurwitzZeta.hasSum_int_oddKernel 0 (div_pos ht hN_pos)).summable.norm fun n => ?_
    rw [norm_mul, norm_mul, Complex.norm_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
        ((-Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, add_zero, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)) (Real.exp_pos _).le
  unfold complexParityThetaKernel; simp only [h_odd.not_even, ↓reduceIte]
  rw [int_sumByResidueClassesC (N := N) hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_inner := (Complex.hasSum_ofReal.mpr
    (HurwitzZeta.hasSum_int_oddKernel ((j.val : ℝ) / (N : ℝ)) (mul_pos hN_pos ht))).mul_left ((N : ℂ) * χ j)
  rw [← ZMod.toAddCircle_apply j] at h_inner; rw [← mul_assoc, ← h_inner.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [zmod_add_mul_cast, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [show Complex.exp (-((Real.pi : ℂ) * (((j.val : ℤ) + (N : ℤ) * m : ℤ) : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
      Complex.exp (((-Real.pi * ((m : ℝ) + (j.val : ℝ) / (N : ℝ)) ^ 2 * ((N : ℝ) * t) : ℝ) : ℂ)) by
    congr 1; push_cast; field_simp [hN_c0]; ring]
  push_cast; field_simp [hN_c0]; ring

private theorem complexParityThetaKernel_even_feq {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (h_even : χ.Even) {t : ℝ} (ht : 0 < t) :
    complexParityThetaKernel N χ (1 / t) =
      χ.rootNumber * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * complexParityThetaKernel N χ⁻¹ t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_half_ne : (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hg_val : gaussSum χ ZMod.stdAddChar = χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    unfold DirichletCharacter.rootNumber
    simp only [h_even, ↓reduceIte, pow_zero, div_one, natCast_cpow_halfC]
    exact (div_mul_cancel₀ _ hN_half_ne).symm
  rw [complexParityThetaKernel_even_eq_hurwitz h_even (one_div_pos.mpr ht)]
  have h_cos : ∀ j : ZMod N, HasSum (fun n : ℤ => χ j * (ZMod.stdAddChar (-(j * -(n : ZMod N))) *
      (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
      (χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := fun j => by
    have hc := (HurwitzZeta.hasSum_int_cosKernel ((j.val : ℝ) / (N : ℝ)) (div_pos ht hN_pos)).mul_left (χ j)
    rw [← ZMod.toAddCircle_apply j] at hc
    exact hc.congr_fun fun n => by congr 2; rw [stdAddChar_neg_mul_neg]; congr 1; push_cast; ring
  have h_tot : HasSum (fun n : ℤ => (χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
      (χ⁻¹ (n : ZMod N) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))))
      (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine (hasSum_sum (s := Finset.univ) fun j _ => h_cos j).congr_fun fun n => (?_ : _ = _).symm
    calc (∑ i : ZMod N, χ i * (ZMod.stdAddChar (-(i * -(n : ZMod N))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
        = (∑ i : ZMod N, χ i * ZMod.stdAddChar (-(i * -(n : ZMod N)))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = (χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            (χ⁻¹ (n : ZMod N) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
          rw [dft_neg_prim h_prim, hg_val, Complex.ofReal_exp, mul_assoc]; congr 3; push_cast; ring
  have h_fe : (∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ)) =
      (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [HurwitzZeta.evenKernel_functional_equation]
    have hdiv1 : 1 / ((N : ℝ) * (1 / t)) = t / (N : ℝ) := by field_simp [ht.ne', hN_pos.ne']
    have hrpow : (1 / (((N : ℝ) * (1 / t)) ^ (1 / 2 : ℝ)) : ℝ) = t ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_div, ← Real.inv_rpow (mul_pos hN_pos (one_div_pos.mpr ht)).le, ← one_div, hdiv1, Real.div_rpow ht.le hN_pos.le]
    rw [hdiv1, hrpow, Complex.ofReal_mul, Complex.ofReal_div]; ring
  rw [h_fe, ← h_tot.tsum_eq, tsum_mul_left]
  unfold complexParityThetaKernel; simp only [(inv_even_iff_even χ).mpr h_even, ↓reduceIte]
  set S : ℂ := ∑' n : ℤ, χ⁻¹ (n : ZMod N) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))
  calc (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ((χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * S)
      = ((((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          (χ.rootNumber * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * S) := by ring
    _ = χ.rootNumber * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * S := by rw [div_self hN_half_ne, one_mul]

private theorem complexParityThetaKernel_odd_feq {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (h_odd : χ.Odd) {t : ℝ} (ht : 0 < t) :
    complexParityThetaKernel N χ (1 / t) =
      χ.rootNumber * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * complexParityThetaKernel N χ⁻¹ t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_half_ne : (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hN_32_ne : (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hg_val : gaussSum χ ZMod.stdAddChar =
      Complex.I * χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    unfold DirichletCharacter.rootNumber
    simp only [h_odd.not_even, ↓reduceIte, pow_one, natCast_cpow_halfC]
    field_simp [Complex.I_ne_zero, hN_half_ne]
  rw [complexParityThetaKernel_odd_eq_hurwitz h_odd (one_div_pos.mpr ht)]
  have h_sin : ∀ j : ZMod N, HasSum (fun n : ℤ => χ j * (-Complex.I * (n : ℂ) * ZMod.stdAddChar (-(j * -(n : ZMod N))) *
      (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
      (χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := fun j => by
    have hs := (HurwitzZeta.hasSum_int_sinKernel ((j.val : ℝ) / (N : ℝ)) (div_pos ht hN_pos)).mul_left (χ j)
    rw [← ZMod.toAddCircle_apply j] at hs
    exact hs.congr_fun fun n => by congr 3; rw [stdAddChar_neg_mul_neg]; congr 1; push_cast; ring
  have h_tot : HasSum (fun n : ℤ => (χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
      (χ⁻¹ (n : ZMod N) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))))
      (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine (hasSum_sum (s := Finset.univ) fun j _ => h_sin j).congr_fun fun n => (?_ : _ = _).symm
    calc (∑ i : ZMod N, χ i * (-Complex.I * (n : ℂ) * ZMod.stdAddChar (-(i * -(n : ZMod N))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
        = (-Complex.I * (n : ℂ)) * (∑ i : ZMod N, χ i * ZMod.stdAddChar (-(i * -(n : ZMod N)))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ) := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = (χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            (χ⁻¹ (n : ZMod N) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
          rw [dft_neg_prim h_prim, hg_val, Complex.ofReal_exp]
          have hI : (-Complex.I * (n : ℂ)) * (Complex.I * χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * χ⁻¹ (n : ZMod N)) =
              (χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * (χ⁻¹ (n : ZMod N) * (n : ℂ)) := by
            linear_combination -(χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * χ⁻¹ (n : ZMod N) * (n : ℂ)) * Complex.I_mul_I
          rw [hI, mul_assoc]; congr 3; push_cast; ring
  have h_fe : (∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ)) =
      (((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
        (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [HurwitzZeta.oddKernel_functional_equation]
    have hdiv1 : 1 / ((N : ℝ) * (1 / t)) = t / (N : ℝ) := by field_simp [ht.ne', hN_pos.ne']
    have hrpow : (1 / (((N : ℝ) * (1 / t)) ^ (3 / 2 : ℝ)) : ℝ) = t ^ (3 / 2 : ℝ) / (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [one_div, ← Real.inv_rpow (mul_pos hN_pos (one_div_pos.mpr ht)).le, ← one_div, hdiv1, Real.div_rpow ht.le hN_pos.le]
    rw [hdiv1, hrpow, Complex.ofReal_mul, Complex.ofReal_div]; ring
  have hN_pow : (N : ℂ) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    have hr : (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    exact_mod_cast hr
  rw [h_fe, ← h_tot.tsum_eq, tsum_mul_left]
  have hnot : ¬ χ⁻¹.Even := fun he => χ.not_even_and_odd ⟨(inv_even_iff_even χ).mp he, h_odd⟩
  unfold complexParityThetaKernel; simp only [hnot, ↓reduceIte]
  set S : ℂ := ∑' n : ℤ, χ⁻¹ (n : ZMod N) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))
  calc (N : ℂ) * ((((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          ((χ.rootNumber * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * S))
      = (((N : ℂ) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          (χ.rootNumber * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * S) := by ring
    _ = χ.rootNumber * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * S := by rw [hN_pow, div_self hN_32_ne, one_mul]

/-- **`GRH3a.1`:** General Complex Theta Modularity, Unimodular Root Number (`‖ε_χ‖ = 1`),
    and the 1-Line Real-Character Gauss-Sum Sign Criterion (`Θ_χ(1) ≠ 0 → χ.rootNumber = 1`)! -/
theorem complexParityThetaKernel_feq_and_rootNumber_norm {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) :
    (∀ {t : ℝ}, 0 < t →
      complexParityThetaKernel N χ (1 / t) =
        χ.rootNumber * ((t ^ (if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) : ℝ) : ℂ) *
          complexParityThetaKernel N χ⁻¹ t) ∧
    χ⁻¹.rootNumber = starRingEnd ℂ χ.rootNumber ∧
    χ.rootNumber * χ⁻¹.rootNumber = 1 ∧
    ‖χ.rootNumber‖ = 1 ∧
    (χ⁻¹ = χ → complexParityThetaKernel N χ 1 ≠ 0 → χ.rootNumber = 1) := by
  have hfeq : ∀ {t : ℝ}, 0 < t →
      complexParityThetaKernel N χ (1 / t) =
        χ.rootNumber * ((t ^ (if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) : ℝ) : ℂ) *
          complexParityThetaKernel N χ⁻¹ t := by
    intro t ht
    rcases χ.even_or_odd with he | ho
    · simp only [he, ↓reduceIte]; exact complexParityThetaKernel_even_feq h_prim he ht
    · simp only [ho.not_even, ↓reduceIte]; exact complexParityThetaKernel_odd_feq h_prim ho ht
  have hconj : χ⁻¹.rootNumber = starRingEnd ℂ χ.rootNumber := by
    unfold DirichletCharacter.rootNumber
    rw [gaussSum_inv_eq_conj, natCast_cpow_halfC]
    rcases χ.even_or_odd with he | ho
    · have h1 : χ (-1 : ZMod N) = 1 := he
      simp only [he, (inv_even_iff_even χ).mpr he, ↓reduceIte, pow_zero, div_one, h1, one_mul,
        map_div₀, Complex.conj_ofReal]
    · have h1 : χ (-1 : ZMod N) = -1 := ho
      have hnot : ¬ χ⁻¹.Even := fun h => χ.not_even_and_odd ⟨(inv_even_iff_even χ).mp h, ho⟩
      simp only [ho.not_even, hnot, ↓reduceIte, pow_one, h1, map_div₀, Complex.conj_I, Complex.conj_ofReal]
      field_simp [Complex.I_ne_zero]
  have hprod : χ.rootNumber * χ⁻¹.rootNumber = 1 := by
    have hfe1 := h_prim.completedLFunction_one_sub (2 : ℂ)
    have hfe2 := h_prim.inv.completedLFunction_one_sub (1 - (2 : ℂ))
    rw [sub_sub_cancel, inv_inv, hfe1] at hfe2
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpow_mul : (N : ℂ) ^ ((1 - (2 : ℂ)) - 1 / 2) * (N : ℂ) ^ ((2 : ℂ) - 1 / 2) = 1 := by
      rw [← Complex.cpow_add _ _ hN_ne, show (1 - (2 : ℂ)) - 1 / 2 + ((2 : ℂ) - 1 / 2) = 0 by ring, Complex.cpow_zero]
    have hL2_ne : DirichletCharacter.completedLFunction χ⁻¹ (2 : ℂ) ≠ 0 := by
      have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr (by norm_num : (2 : ℂ) ≠ 1)) (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (2 : ℂ) (Or.inl (by norm_num))] at hL
      exact (div_ne_zero_iff.mp hL).1
    have hmul : (χ⁻¹.rootNumber * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ (2 : ℂ) =
        1 * DirichletCharacter.completedLFunction χ⁻¹ (2 : ℂ) := by
      calc (χ⁻¹.rootNumber * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ (2 : ℂ)
          = ((N : ℂ) ^ ((1 - (2 : ℂ)) - 1 / 2) * (N : ℂ) ^ ((2 : ℂ) - 1 / 2)) *
              (χ⁻¹.rootNumber * χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ (2 : ℂ)) := by rw [hpow_mul, one_mul]
        _ = (N : ℂ) ^ ((1 - (2 : ℂ)) - 1 / 2) * χ⁻¹.rootNumber *
              ((N : ℂ) ^ ((2 : ℂ) - 1 / 2) * χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ (2 : ℂ)) := by ring
        _ = 1 * DirichletCharacter.completedLFunction χ⁻¹ (2 : ℂ) := by rw [← hfe2, one_mul]
    rw [mul_comm]; exact mul_right_cancel₀ hL2_ne hmul
  have hnorm : ‖χ.rootNumber‖ = 1 := by
    have hnsR : Complex.normSq χ.rootNumber = 1 := by
      exact_mod_cast (show (Complex.normSq χ.rootNumber : ℂ) = 1 by
        rw [Complex.normSq_eq_conj_mul_self, ← hconj, mul_comm, hprod])
    rw [Complex.normSq_eq_norm_sq] at hnsR; nlinarith [norm_nonneg χ.rootNumber]
  refine ⟨hfeq, hconj, hprod, hnorm, fun hinv hne => ?_⟩
  have h1 := hfeq (t := 1) zero_lt_one
  rw [div_one, Real.one_rpow, Complex.ofReal_one, mul_one, hinv] at h1
  exact (mul_right_cancel₀ hne ((one_mul _).trans h1)).symm

-- ============================================================================
-- SECTION 3: GENERAL COMPLEX ABSORBER ↔ COMPLETED L-FUNCTION (`GRH3a.2`–`3`)
-- ============================================================================

private theorem strongFEPair_mellin_eq_asymmetric_Ioi1
    (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (w : ℂ) :
    mellin P.f w =
      ∫ t in Set.Ioi (1 : ℝ),
        ((t : ℂ) ^ (w - 1) * P.f t + P.ε * (t : ℂ) ^ ((P.k : ℂ) - w - 1) * P.g t) := by
  let hf_top : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator P.f
  let hg_top : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator P.g
  have hf_Ioo : ∀ t : ℝ, 0 < t → t < 1 → P.f t = P.ε * (t : ℂ) ^ (-(P.k : ℂ)) * hg_top t⁻¹ := by
    intro t ht0 ht1
    have hinv_gt1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
    have hfe := P.h_feq t⁻¹ (Set.mem_Ioi.mpr (inv_pos.mpr ht0))
    rw [one_div, inv_inv, smul_eq_mul] at hfe
    have hcp : (((t⁻¹ : ℝ) ^ P.k : ℝ) : ℂ) = (t : ℂ) ^ (-(P.k : ℂ)) := by
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, Complex.ofReal_cpow ht0.le, Complex.ofReal_neg]
    rw [hfe, hcp]
    simp [hg_top, Set.indicator_of_mem (Set.mem_Ioi.mpr hinv_gt1)]
  have hmellin_top : ∀ (Q : WeakFEPair ℂ), IsStrongFEPair Q → ∀ z : ℂ,
      MellinConvergent ((Set.Ioi (1 : ℝ)).indicator Q.f) z ∧
      mellin ((Set.Ioi (1 : ℝ)).indicator Q.f) z = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * Q.f t := by
    intro Q hQ z
    have hint1 := ((hQ.hasMellin z).1).mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have h_ind : (fun t : ℝ => (t : ℂ) ^ (z - 1) • (Set.Ioi (1 : ℝ)).indicator Q.f t) =
        (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (z - 1) • Q.f t) := by
      ext t; by_cases ht : 1 < t
      · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      · simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt ht))]
    refine ⟨?_, ?_⟩
    · change IntegrableOn _ (Set.Ioi (0 : ℝ))
      rw [h_ind, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
      exact hint1
    · unfold mellin
      rw [h_ind, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
      rfl
  have hmellin_bot : mellin (fun t : ℝ => P.ε * (t : ℂ) ^ (-(P.k : ℂ)) * hg_top t⁻¹) w =
      P.ε * mellin hg_top ((P.k : ℂ) - w) := by
    have hpull : mellin (fun t : ℝ => P.ε * (t : ℂ) ^ (-(P.k : ℂ)) * hg_top t⁻¹) w =
        P.ε * mellin (fun t : ℝ => hg_top t⁻¹) (w - (P.k : ℂ)) := by
      unfold mellin; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
      simp only [smul_eq_mul]
      calc (t : ℂ) ^ (w - 1) * (P.ε * (t : ℂ) ^ (-(P.k : ℂ)) * hg_top t⁻¹)
          = P.ε * (((t : ℂ) ^ (w - 1) * (t : ℂ) ^ (-(P.k : ℂ))) * hg_top t⁻¹) := by ring
        _ = P.ε * ((t : ℂ) ^ (w - (P.k : ℂ) - 1) * hg_top t⁻¹) := by
            rw [← Complex.cpow_add _ _ htc]; congr 3; ring
    rw [hpull, mellin_comp_inv]; congr 2; ring
  have hmc_bot : MellinConvergent (fun t : ℝ => P.ε * (t : ℂ) ^ (-(P.k : ℂ)) * hg_top t⁻¹) w := by
    have hint_oo : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • P.f t) (Set.Ioo (0 : ℝ) 1) :=
      ((hP.hasMellin w).1).mono_set Set.Ioo_subset_Ioi_self
    change IntegrableOn _ (Set.Ioi (0 : ℝ))
    rw [show (fun t : ℝ => (t : ℂ) ^ (w - 1) • (P.ε * (t : ℂ) ^ (-(P.k : ℂ)) * hg_top t⁻¹)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) • P.f t) by
      ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem ht, hf_Ioo t ht.1 ht.2]
      · rw [Set.indicator_of_notMem ht]
        have hnot : t⁻¹ ∉ Set.Ioi (1 : ℝ) := fun hgt => by
          have ht0 : 0 < t := inv_pos.mp (by linarith [Set.mem_Ioi.mp hgt])
          exact ht ⟨ht0, (one_lt_inv₀ ht0).mp (Set.mem_Ioi.mp hgt)⟩
        simp [hg_top, Set.indicator_of_notMem hnot],
      IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact hint_oo
  have hf_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (t : ℂ) ^ (w - 1) • P.f t =
        (t : ℂ) ^ (w - 1) • hf_top t +
          (t : ℂ) ^ (w - 1) • (P.ε * (t : ℂ) ^ (-(P.k : ℂ)) * hg_top t⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))] with t ht ht1
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · dsimp only [hf_top]
      rw [hf_Ioo t (Set.mem_Ioi.mp ht) hlt, Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le), smul_zero, zero_add]
    · dsimp only [hf_top, hg_top]
      rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (inv_lt_one_of_one_lt₀ hgt).le), mul_zero, smul_zero, add_zero,
        Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
  have hsplit : mellin P.f w = mellin hf_top w + P.ε * mellin hg_top ((P.k : ℂ) - w) := by
    rw [← hmellin_bot]; unfold mellin
    rw [integral_congr_ae hf_ae, integral_add (hmellin_top P hP w).1 hmc_bot]
  have htop_f := hmellin_top P hP w
  have htop_g := hmellin_top P.symm hP.symm ((P.k : ℂ) - w)
  have hint_f : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) * P.f t) (Set.Ioi (1 : ℝ)) :=
    (htop_f.1.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t ht => by simp [Set.indicator_of_mem ht]) measurableSet_Ioi
  have hint_g : IntegrableOn (fun t : ℝ => P.ε * ((t : ℂ) ^ ((P.k : ℂ) - w - 1) * P.g t)) (Set.Ioi (1 : ℝ)) :=
    IntegrableOn.congr_fun ((htop_g.1.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul P.ε)
      (fun t ht => by simp [WeakFEPair.symm, Set.indicator_of_mem ht]) measurableSet_Ioi
  rw [hsplit, htop_f.2, show mellin hg_top ((P.k : ℂ) - w) = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((P.k : ℂ) - w - 1) * P.g t from htop_g.2,
    ← integral_const_mul, ← integral_add hint_f hint_g]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring

private theorem continuousOn_sum_localC {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {U : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) : ContinuousOn (fun t => ∑ i ∈ s, f i t) U := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))).congr fun _ _ => Finset.sum_insert ha

private theorem integrable_sum_localC {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Integrable (fun u => ∑ i ∈ s, f i u) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun u => ∑ i ∈ insert a s, f i u) = (f a + fun u => ∑ i ∈ s, f i u) from funext fun _ => Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem integral_sum_localC {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (∫ u in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Set.Ioi (0 : ℝ), f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u from funext fun _ => Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_localC s (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem isBigO_comp_pos_mulC {f : ℝ → ℂ} {N : ℝ} (hN : 0 < N) {r : ℝ}
    (hf : f =O[atTop] fun x : ℝ => x ^ r) :
    (fun t : ℝ => f (N * t)) =O[atTop] fun t : ℝ => t ^ r := by
  refine (hf.comp_tendsto (Filter.Tendsto.const_mul_atTop hN tendsto_id)).trans
    (Asymptotics.IsBigO.of_bound (N ^ r) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (mul_pos hN ht) r),
    abs_of_pos (Real.rpow_pos_of_pos ht r), Real.mul_rpow hN.le ht.le]

private theorem evenHurwitz_sub_eq_complexTheta {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_even : χ.Even) {t : ℝ} (ht : 0 < t) :
    (∑ j : ZMod N, χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f ((N : ℝ) * t) -
      (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)) = complexParityThetaKernel N χ t := by
  rw [complexParityThetaKernel_even_eq_hurwitz h_even ht]
  dsimp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h0 : (∑ x : ZMod N, χ x * (if ZMod.toAddCircle x = 0 then (1 : ℂ) else 0)) = 0 := by
    simp only [ZMod.toAddCircle_eq_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, χ.map_zero' (by linarith)]
  rw [h0, sub_zero]

private theorem complexTheta_cont_and_rapid_decay {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (χ : DirichletCharacter ℂ N) :
    ContinuousOn (complexParityThetaKernel N χ) (Set.Ioi (0 : ℝ)) ∧
    (∀ r : ℝ, (fun t : ℝ => complexParityThetaKernel N χ t - 0) =O[atTop] (· ^ r)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by linarith)
  rcases χ.even_or_odd with he | ho
  · refine ⟨ContinuousOn.congr (f := fun t => ∑ j : ZMod N,
        χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ))
      (continuousOn_sum_localC Finset.univ fun j _ => ContinuousOn.mul continuousOn_const
        (Complex.continuous_ofReal.comp_continuousOn ((HurwitzZeta.continuousOn_evenKernel (ZMod.toAddCircle j)).comp
          (continuous_const.mul continuous_id).continuousOn (fun t ht => Set.mem_Ioi.mpr (mul_pos hN_pos (Set.mem_Ioi.mp ht))))))
      (fun t ht => complexParityThetaKernel_even_eq_hurwitz he (Set.mem_Ioi.mp ht)), fun r => ?_⟩
    let K : ℝ → ℂ := fun u => ∑ j : ZMod N, χ j *
      ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u - (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)
    have hK_top : K =O[atTop] (· ^ r) :=
      (Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (ZMod N))) fun j _ =>
        ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hf_top r).const_mul_left (χ j)).congr'
        (Eventually.of_forall fun u => Finset.sum_apply u Finset.univ _) .rfl
    refine (isBigO_comp_pos_mulC (f := K) hN_pos hK_top).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (evenHurwitz_sub_eq_complexTheta hN2 he ht).trans (sub_zero _).symm
  · refine ⟨ContinuousOn.congr (f := fun t => (N : ℂ) * ∑ j : ZMod N,
        χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ))
      (ContinuousOn.mul continuousOn_const (continuousOn_sum_localC Finset.univ fun j _ =>
        ContinuousOn.mul continuousOn_const (Complex.continuous_ofReal.comp_continuousOn
          ((HurwitzZeta.continuousOn_oddKernel (ZMod.toAddCircle j)).comp
            (continuous_const.mul continuous_id).continuousOn (fun t ht => Set.mem_Ioi.mpr (mul_pos hN_pos (Set.mem_Ioi.mp ht)))))))
      (fun t ht => complexParityThetaKernel_odd_eq_hurwitz ho (Set.mem_Ioi.mp ht)), fun r => ?_⟩
    let K : ℝ → ℂ := fun u => (N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u
    have hsum_o := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (ZMod N))) fun j _ => by
      have hj := (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).hf_top r
      simp only [HurwitzZeta.hurwitzOddFEPair_f₀, sub_zero] at hj; exact hj.const_mul_left (χ j)
    refine (isBigO_comp_pos_mulC (f := K) hN_pos ((hsum_o.const_mul_left (N : ℂ)).congr'
      (Eventually.of_forall fun u => by dsimp only [K]; rw [Finset.sum_apply]) .rfl)).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [complexParityThetaKernel_odd_eq_hurwitz ho ht, sub_zero]; rfl

private theorem mellin_const_mul_pullC (c : ℂ) (f : ℝ → ℂ) (w : ℂ) :
    (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) • (c * f u)) = c * mellin f w := by
  unfold mellin; rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [smul_eq_mul, mul_left_comm]

private theorem generalCharAbsorber_eq_completedLFunction_core {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (s : ℂ) :
    generalCharAbsorber N χ s =
      (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) * DirichletCharacter.completedLFunction χ s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hχ_ne1 : χ ≠ 1 := fun h => by
    rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
  have h1 := complexTheta_cont_and_rapid_decay hN2 χ
  have h2 := complexTheta_cont_and_rapid_decay hN2 χ⁻¹
  let kVal : ℝ := if χ.Even then 1 / 2 else 3 / 2
  let aVal : ℂ := if χ.Even then 0 else 1
  let PΘ : WeakFEPair ℂ := {
    f := complexParityThetaKernel N χ, g := complexParityThetaKernel N χ⁻¹,
    k := kVal, ε := χ.rootNumber, f₀ := 0, g₀ := 0,
    hf_int := h1.1.locallyIntegrableOn measurableSet_Ioi,
    hg_int := h2.1.locallyIntegrableOn measurableSet_Ioi,
    hk := by dsimp only [kVal]; split_ifs <;> norm_num,
    hε := primitive_dirichlet_rootNumber_ne_zero h_prim,
    h_feq := fun x hx => by
      rw [smul_eq_mul]; exact (complexParityThetaKernel_feq_and_rootNumber_norm h_prim).1 (Set.mem_Ioi.mp hx),
    hf_top := h1.2, hg_top := h2.2 }
  have hStrong : IsStrongFEPair PΘ := ⟨rfl, rfl⟩
  have h_gen_eq_Λ : ∀ z : ℂ, generalCharAbsorber N χ z = (1 / 2 : ℂ) * PΘ.Λ ((z + aVal) / 2) := fun z => by
    have hkw : (PΘ.k : ℂ) - (z + aVal) / 2 - 1 = (1 - z + aVal) / 2 - 1 := by
      dsimp only [PΘ, kVal, aVal]; split_ifs <;> push_cast <;> ring
    rw [← (hStrong.hasMellin ((z + aVal) / 2)).2, strongFEPair_mellin_eq_asymmetric_Ioi1 PΘ hStrong _, hkw]
    unfold generalCharAbsorber; dsimp only [PΘ, aVal]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  have hLHS_diff : Differentiable ℂ (generalCharAbsorber N χ) := by
    rw [show generalCharAbsorber N χ = fun z => (1 / 2 : ℂ) * PΘ.Λ ((z + aVal) / 2) from funext h_gen_eq_Λ]
    exact (differentiable_const _).mul (hStrong.differentiable_Λ.comp ((differentiable_id.add (differentiable_const _)).div_const 2))
  have hRHS_diff : Differentiable ℂ (fun z => (N : ℂ) ^ ((z + aVal) / 2) * DirichletCharacter.completedLFunction χ z) :=
    (((differentiable_id.add (differentiable_const _)).div_const 2).const_cpow (Or.inl hN_c0)).mul (DirichletCharacter.differentiable_completedLFunction hχ_ne1)
  have heq_gt1 : ∀ z : ℂ, 1 < z.re →
      generalCharAbsorber N χ z = (N : ℂ) ^ ((z + aVal) / 2) * DirichletCharacter.completedLFunction χ z := fun z hz => by
    rw [h_gen_eq_Λ z, ← (hStrong.hasMellin ((z + aVal) / 2)).2]
    have hN_c : (N : ℂ) ^ z * (N : ℂ) ^ (-z) = 1 := by
      rw [← Complex.cpow_add _ _ hN_c0, add_neg_cancel, Complex.cpow_zero]
    rcases χ.even_or_odd with he | ho
    · have ha0 : aVal = 0 := by dsimp only [aVal]; simp [he]
      rw [ha0, add_zero]
      let K : ℝ → ℂ := fun u => ∑ j : ZMod N, χ j *
        ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u - (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)
      have hm_resc : mellin (complexParityThetaKernel N χ) (z / 2) = (N : ℂ) ^ (-(z / 2)) * mellin K (z / 2) := by
        have hc : mellin (complexParityThetaKernel N χ) (z / 2) = mellin (fun t => K ((N : ℝ) * t)) (z / 2) :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht => by
            dsimp only [K]; rw [evenHurwitz_sub_eq_complexTheta hN2 he (Set.mem_Ioi.mp ht)]
        rw [hc, mellin_comp_mul_left K (z / 2) hN_pos, Complex.ofReal_natCast, smul_eq_mul]
      have hz2 : (1 / 2 : ℝ) < (z / 2).re := by simp only [Complex.div_ofNat_re]; linarith
      have hmK : mellin K (z / 2) = 2 * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) z := by
        unfold mellin K
        have hint_j : ∀ j ∈ (Finset.univ : Finset (ZMod N)), Integrable (fun u : ℝ => (u : ℂ) ^ (z / 2 - 1) •
            (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u - (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)))
            (volume.restrict (Set.Ioi (0 : ℝ))) := fun j _ =>
          ((((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hasMellin hz2).1).const_mul (χ j)).congr
            (Eventually.of_forall fun _ => by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_left_comm])
        rw [show (fun u : ℝ => (u : ℂ) ^ (z / 2 - 1) • ∑ j : ZMod N, χ j *
              ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u - (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)) =
            fun u : ℝ => ∑ j : ZMod N, (u : ℂ) ^ (z / 2 - 1) • (χ j *
              ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u - (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀))
            from funext fun _ => Finset.smul_sum, integral_sum_localC Finset.univ hint_j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mellin_const_mul_pullC, ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hasMellin hz2).2,
          HurwitzZeta.completedHurwitzZetaEven]; ring
      rw [hm_resc, hmK, DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_even he.to_fun]
      have hpow_N : (N : ℂ) ^ (-(z / 2)) * (N : ℂ) ^ z = (N : ℂ) ^ (z / 2) := by
        rw [← Complex.cpow_add _ _ hN_c0]; congr 1; ring
      set S := ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) z
      calc (1 / 2 : ℂ) * ((N : ℂ) ^ (-(z / 2)) * (2 * S))
          = ((N : ℂ) ^ (-(z / 2)) * (N : ℂ) ^ z) * ((N : ℂ) ^ (-z) * S) := by
            linear_combination -((N : ℂ) ^ (-(z / 2)) * S) * hN_c
        _ = (N : ℂ) ^ (z / 2) * ((N : ℂ) ^ (-z) * S) := by rw [hpow_N]
    · have ha1 : aVal = 1 := by dsimp only [aVal]; simp [ho.not_even]
      rw [ha1]
      let K : ℝ → ℂ := fun u => (N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u
      have hm_resc : mellin (complexParityThetaKernel N χ) ((z + 1) / 2) =
          (N : ℂ) ^ (-((z + 1) / 2)) * mellin K ((z + 1) / 2) := by
        have hc : mellin (complexParityThetaKernel N χ) ((z + 1) / 2) = mellin (fun t => K ((N : ℝ) * t)) ((z + 1) / 2) :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht => by
            dsimp only [K]; rw [complexParityThetaKernel_odd_eq_hurwitz ho (Set.mem_Ioi.mp ht)]; rfl
        rw [hc, mellin_comp_mul_left K ((z + 1) / 2) hN_pos, Complex.ofReal_natCast, smul_eq_mul]
      have hmK : mellin K ((z + 1) / 2) =
          2 * (N : ℂ) * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) z := by
        unfold mellin K
        have hint_j : ∀ j ∈ (Finset.univ : Finset (ZMod N)), Integrable (fun u : ℝ =>
            (u : ℂ) ^ ((z + 1) / 2 - 1) • (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u))
            (volume.restrict (Set.Ioi (0 : ℝ))) := fun j _ =>
          ((((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin ((z + 1) / 2)).1).const_mul (χ j)).congr
            (Eventually.of_forall fun _ => by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_left_comm])
        rw [show (fun u : ℝ => (u : ℂ) ^ ((z + 1) / 2 - 1) • ((N : ℂ) * ∑ j : ZMod N,
              χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) =
            fun u : ℝ => (N : ℂ) * ∑ j : ZMod N, (u : ℂ) ^ ((z + 1) / 2 - 1) •
              (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u) by
            ext u; simp only [smul_eq_mul]; rw [← mul_assoc, mul_comm ((u : ℂ) ^ _), mul_assoc, Finset.mul_sum],
          integral_const_mul, integral_sum_localC Finset.univ hint_j,
          show 2 * (N : ℂ) * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) z =
            (N : ℂ) * ∑ j : ZMod N, 2 * (χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) z) by
            rw [mul_comm (2 : ℂ) (N : ℂ), mul_assoc, Finset.mul_sum]]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [mellin_const_mul_pullC, ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin ((z + 1) / 2)).2,
          HurwitzZeta.completedHurwitzZetaOdd]; ring
      rw [hm_resc, hmK, DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_odd ho.to_fun]
      have hpow_N : (N : ℂ) ^ (-((z + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ z = (N : ℂ) ^ ((z + 1) / 2) := by
        calc (N : ℂ) ^ (-((z + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ z
            = (N : ℂ) ^ (-((z + 1) / 2)) * (N : ℂ) ^ (1 : ℂ) * (N : ℂ) ^ z := by rw [Complex.cpow_one]
          _ = (N : ℂ) ^ ((z + 1) / 2) := by
            rw [← Complex.cpow_add _ _ hN_c0, ← Complex.cpow_add _ _ hN_c0]; congr 1; ring
      set S := ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) z
      calc (1 / 2 : ℂ) * ((N : ℂ) ^ (-((z + 1) / 2)) * (2 * (N : ℂ) * S))
          = ((N : ℂ) ^ (-((z + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ z) * ((N : ℂ) ^ (-z) * S) := by
            linear_combination -((N : ℂ) ^ (-((z + 1) / 2)) * (N : ℂ) * S) * hN_c
        _ = (N : ℂ) ^ ((z + 1) / 2) * ((N : ℂ) ^ (-z) * S) := by rw [hpow_N]
  rw [← analyticOnNhd_univ_iff_differentiable] at hLHS_diff hRHS_diff
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  exact congr_fun (hLHS_diff.eq_of_eventuallyEq hRHS_diff (eventually_of_mem hV heq_gt1)) s

/-- **`GRH3a.2` (General Complex Primitive Character Absorber Bridge — HideoKuze Step 4):**
    For EVERY primitive complex Dirichlet character `χ : DirichletCharacter ℂ N` (`2 ≤ N`) and ALL `s : ℂ`:
    1. Exact Mellin-completed L-function identity:
       `generalCharAbsorber N χ s = N^{(s + a)/2} * completedLFunction χ s` (`a = 0` even, `1` odd);
    2. Exact functional equation:
       `generalCharAbsorber N χ (1 - s) = χ.rootNumber * generalCharAbsorber N χ⁻¹ s`;
    3. Exact backward compatibility with `#123` `completedCharAbsorber` for real self-inverse `χ`! -/
theorem generalCharAbsorber_eq_completedLFunction {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (s : ℂ) :
    let a : ℂ := if χ.Even then 0 else 1
    generalCharAbsorber N χ s = (N : ℂ) ^ ((s + a) / 2) * DirichletCharacter.completedLFunction χ s ∧
    generalCharAbsorber N χ (1 - s) = χ.rootNumber * generalCharAbsorber N χ⁻¹ s ∧
    (∀ (χZ : ℤ → ℤ), χ⁻¹ = χ → χ.rootNumber = 1 → (∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) →
      generalCharAbsorber N χ s =
        completedCharAbsorber N χZ (if χ.Even then .even0 else .odd1) (s * (1 - s))) := by
  dsimp only
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hmain := generalCharAbsorber_eq_completedLFunction_core hN2 h_prim s
  refine ⟨hmain, ?_, fun χZ hinv hroot hχZ => ?_⟩
  · have h1 := generalCharAbsorber_eq_completedLFunction_core hN2 h_prim (1 - s)
    have h2 := generalCharAbsorber_eq_completedLFunction_core hN2 h_prim.inv s
    simp only [inv_even_iff_even] at h2
    rw [h1, h2, h_prim.completedLFunction_one_sub s]
    have hpow : (N : ℂ) ^ (((1 - s) + (if χ.Even then (0 : ℂ) else 1)) / 2) * (N : ℂ) ^ (s - 1 / 2) =
        (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) := by
      rw [← Complex.cpow_add _ _ hN_c0]; congr 1; ring
    calc (N : ℂ) ^ ((1 - s + (if χ.Even then (0 : ℂ) else 1)) / 2) *
          ((N : ℂ) ^ (s - 1 / 2) * χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ s)
        = χ.rootNumber * (((N : ℂ) ^ ((1 - s + (if χ.Even then (0 : ℂ) else 1)) / 2) *
            (N : ℂ) ^ (s - 1 / 2)) * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring
      _ = χ.rootNumber * ((N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) *
            DirichletCharacter.completedLFunction χ⁻¹ s) := by rw [hpow]
  · rw [hmain]
    rcases χ.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, add_zero]
      exact (completedCharAbsorber_even_eq_completedLFunction hN2 h_prim he hinv hroot hχZ s).symm
    · simp only [ho.not_even, ↓reduceIte]
      exact (completedCharAbsorber_odd_eq_completedLFunction hN2 h_prim ho hinv hroot hχZ s).symm

/-- **`GRH3a.3`:** Entireness of `generalCharAbsorber N χ`, Analyticity of `generalCharUnitDiskH N χ`
    on `Metric.ball 0 1`, and Non-Vanishing at the Origin `generalCharUnitDiskH N χ 0 ≠ 0`. -/
theorem generalCharAbsorber_differentiable_and_unitDisk_analytic {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) :
    Differentiable ℂ (generalCharAbsorber N χ) ∧
    AnalyticOnNhd ℂ (generalCharUnitDiskH N χ) (Metric.ball 0 1) ∧
    generalCharUnitDiskH N χ 0 ≠ 0 := by
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hχ_ne1 : χ ≠ 1 := fun h => by
    rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
  have hdiff : Differentiable ℂ (generalCharAbsorber N χ) := by
    rw [show generalCharAbsorber N χ = fun s => (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) *
        DirichletCharacter.completedLFunction χ s from funext fun s => (generalCharAbsorber_eq_completedLFunction hN2 h_prim s).1]
    exact (((differentiable_id.add (differentiable_const _)).div_const 2).const_cpow (Or.inl hN_c0)).mul
      (DirichletCharacter.differentiable_completedLFunction hχ_ne1)
  have hdisk : AnalyticOnNhd ℂ (generalCharUnitDiskH N χ) (Metric.ball 0 1) :=
    DifferentiableOn.analyticOnNhd (fun u hu => by
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => by
        have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
        rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
      exact ((hdiff (1 / (1 - u))).comp u ((differentiableAt_const (1 : ℂ)).div
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1u)).differentiableWithinAt) Metric.isOpen_ball
  have h0_ne : generalCharUnitDiskH N χ 0 ≠ 0 := by
    unfold generalCharUnitDiskH
    rw [sub_zero, div_one, (generalCharAbsorber_eq_completedLFunction hN2 h_prim 1).1]
    have hL1 : DirichletCharacter.LFunction χ 1 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (by norm_num)
    exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_c0) fun h0 =>
      hL1 (by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inl one_ne_zero), h0, zero_div])
  exact ⟨hdiff, hdisk, h0_ne⟩

-- ============================================================================
-- SECTION 4: SCHWARZ REFLECTION & FULL `GeneralizedRiemannHypothesisTarget`
--            UNIT-DISK EQUIVALENCE (`GRH3a.4`)
-- ============================================================================

private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ d) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h_t_conj : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa [map_zero] using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h0 => ht ((map_eq_zero (starRingEnd ℂ)).mp h0)
  have hcomp := (Complex.continuous_conj.continuousAt (x := d)).tendsto.comp (hf.comp h_t_conj)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp only [Function.comp_apply, smul_eq_mul]
  rw [map_mul, map_inv₀, map_sub, Complex.conj_conj, map_add]

private theorem schwarz_reflection_dirichlet_LFunction {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ s)) =
      DirichletCharacter.LFunction χ⁻¹ s := by
  have hχinv : χ⁻¹ ≠ 1 := fun h => hχ (by rw [← inv_inv χ, h, inv_one])
  have hdiff_L : Differentiable ℂ (fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z))) :=
    fun z => (hasDerivAt_conj_comp_conj
      (DirichletCharacter.differentiable_LFunction hχ (starRingEnd ℂ z)).hasDerivAt).differentiableAt
  have hdiff_R : Differentiable ℂ (DirichletCharacter.LFunction χ⁻¹) :=
    DirichletCharacter.differentiable_LFunction hχinv
  have heq_gt1 : ∀ z : ℂ, 1 < z.re →
      starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)) = DirichletCharacter.LFunction χ⁻¹ z := fun z hz => by
    have hz' : 1 < (starRingEnd ℂ z).re := by simpa using hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz', DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz]
    unfold LSeries
    have hsum := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz').hasSum
    have hmap := hsum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
    have hts : (∑' n : ℕ, starRingEnd ℂ (LSeries.term (fun x => χ x) (starRingEnd ℂ z) n)) =
        starRingEnd ℂ (∑' n : ℕ, LSeries.term (fun x => χ x) (starRingEnd ℂ z) n) := hmap.tsum_eq
    rw [← hts]
    refine tsum_congr fun n => ?_
    dsimp only [LSeries.term]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, map_div₀]
      have hχs : starRingEnd ℂ (χ (n : ZMod N)) = χ⁻¹ (n : ZMod N) := by
        by_cases hu : IsUnit (n : ZMod N)
        · have hmul : χ⁻¹ (n : ZMod N) * χ (n : ZMod N) = 1 := by
            rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
          have hne : χ (n : ZMod N) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
          have h1 : ‖χ (n : ZMod N)‖ = 1 := by
            have hnm : ‖χ⁻¹ (n : ZMod N)‖ * ‖χ (n : ZMod N)‖ = 1 := by rw [← norm_mul, hmul, norm_one]
            nlinarith [χ.norm_le_one (n : ZMod N), χ⁻¹.norm_le_one (n : ZMod N), norm_nonneg (χ (n : ZMod N)), norm_nonneg (χ⁻¹ (n : ZMod N))]
          have hns : starRingEnd ℂ (χ (n : ZMod N)) * χ (n : ZMod N) = 1 := by
            rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]; norm_num
          exact mul_right_cancel₀ hne (hns.trans hmul.symm)
        · rw [χ.map_nonunit hu, χ⁻¹.map_nonunit hu, map_zero]
      have hcp : starRingEnd ℂ ((n : ℂ) ^ (starRingEnd ℂ z)) = (n : ℂ) ^ z := by
        have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rw [Complex.cpow_def_of_ne_zero hnc, Complex.cpow_def_of_ne_zero hnc, ← Complex.exp_conj,
          map_mul, Complex.conj_conj, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log (Nat.cast_nonneg n), Complex.conj_ofReal]
      rw [hχs, hcp]
  rw [← analyticOnNhd_univ_iff_differentiable] at hdiff_L hdiff_R
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  exact congr_fun (hdiff_L.eq_of_eventuallyEq hdiff_R (eventually_of_mem hV heq_gt1)) s

private theorem norm_lt_one_iff_normSq_lt_oneC (u : ℂ) : ‖u‖ < 1 ↔ Complex.normSq u < 1 := by
  rw [Complex.normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg u]

private theorem eulerFactor_ne_zero_of_re_pos {p : ℕ} (hp : p.Prime) {c s : ℂ}
    (hc : ‖c‖ ≤ 1) (hs : 0 < s.re) : 1 - c * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, show (p : ℂ) = ((p : ℝ) : ℂ) from rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hp1), Complex.neg_re]
    calc ‖c‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith) _)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  intro hsub; have h1eq : c * (p : ℂ) ^ (-s) = 1 := by linear_combination -hsub
  rw [h1eq, norm_one] at hnorm; exact lt_irrefl 1 hnorm

/-- **`GRH3a.4` (FULL Multi-Character `GeneralizedRiemannHypothesisTarget` Unit-Disk Equivalence):**
    1. For EVERY individual complex primitive character `χ : DirichletCharacter ℂ N` (`2 ≤ N`):
       `GRH(χ) ↔ ∀ u : ℂ, ‖u‖ < 1 → generalCharUnitDiskH N χ u ≠ 0`;
    2. For ALL Dirichlet characters (primitive or imprimitive, real or complex, ALL `N ≥ 1`):
       `GeneralizedRiemannHypothesisTarget` holds if and only if `xiUnitDiskH` AND every
       primitive `generalCharUnitDiskH N χ` (`2 ≤ N`) are non-vanishing on `‖u‖ < 1`! -/
theorem generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero :
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ↔
        ∀ u : ℂ, ‖u‖ < 1 → generalCharUnitDiskH N χ u ≠ 0)) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      (∀ u : ℂ, ‖u‖ < 1 → xiUnitDiskH u ≠ 0) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        ∀ u : ℂ, ‖u‖ < 1 → generalCharUnitDiskH N χ u ≠ 0)) := by
  have hsingle : ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ↔
        ∀ u : ℂ, ‖u‖ < 1 → generalCharUnitDiskH N χ u ≠ 0) := by
    intro N _ hN2 χ h_prim
    have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hχ_ne1 : χ ≠ 1 := fun h => by
      rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
    have hgam_ne : ∀ s : ℂ, 0 < s.re → χ.gammaFactor s ≠ 0 := fun s hs => by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hs
      · rw [ho.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
    have hdisk_contra : (∀ u : ℂ, ‖u‖ < 1 → generalCharUnitDiskH N χ u ≠ 0) →
        ∀ z : ℂ, 1 / 2 < z.re → DirichletCharacter.LFunction χ z = 0 → False := by
      intro hdisk z hz_re hz0
      have hz_ne0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz_re; linarith
      have hc0 : DirichletCharacter.completedLFunction χ z = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz_ne0)] at hz0
        exact (div_eq_zero_iff.mp hz0).resolve_right (hgam_ne z (by linarith))
      have hu_lt : ‖mobiusUnitDiskU z‖ < 1 :=
        (norm_lt_one_iff_normSq_lt_oneC _).mpr ((mobiusUnitInversion_criticalLine_iff_unitCircle hz_ne0).2.2.2.mp hz_re)
      refine hdisk _ hu_lt ?_
      unfold generalCharUnitDiskH
      rw [show 1 / (1 - mobiusUnitDiskU z) = z by unfold mobiusUnitDiskU; field_simp [hz_ne0]; ring,
        (generalCharAbsorber_eq_completedLFunction hN2 h_prim z).1, hc0, mul_zero]
    constructor
    · intro hGRH u hu
      have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
      set s : ℂ := 1 / (1 - u)
      have hs0 : s ≠ 0 := div_ne_zero one_ne_zero h1u
      have hs_half : 1 / 2 < s.re := (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mpr
        (by rw [show mobiusUnitDiskU s = u by unfold mobiusUnitDiskU; dsimp only [s]; field_simp [h1u]; ring]
            exact (norm_lt_one_iff_normSq_lt_oneC u).mp hu)
      unfold generalCharUnitDiskH; change generalCharAbsorber N χ s ≠ 0
      rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim s).1]
      have hpow_ne : (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_c0
      have hL_ne : DirichletCharacter.LFunction χ s ≠ 0 := by
        by_cases hge1 : 1 ≤ s.re
        · exact dirichlet_LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hge1
        · intro hz0; linarith [hGRH s hz0 (by linarith) (not_le.mp hge1)]
      exact mul_ne_zero hpow_ne fun h0 => hL_ne (by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), h0, zero_div])
    · intro hdisk s hz h0 h1
      rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
      · have h1s := (primitive_dirichlet_LFunction_zero_symm_one_sub h_prim h0 h1).mp hz
        have hsch := schwarz_reflection_dirichlet_LFunction hχ_ne1 (1 - s)
        rw [h1s] at hsch
        exact False.elim (hdisk_contra hdisk (starRingEnd ℂ (1 - s))
          (by simp only [Complex.conj_re, Complex.sub_re, Complex.one_re]; linarith)
          ((map_eq_zero (starRingEnd ℂ)).mp hsch))
      · exact heq
      · exact False.elim (hdisk_contra hdisk s hgt hz)
  refine ⟨hsingle, ⟨fun hGRH => ⟨riemannHypothesisTarget_iff_unitDisk_nonzero.mp (grh_implies_riemannHypothesisTarget hGRH),
    fun N _ hN2 χ h_prim => (hsingle N hN2 χ h_prim).mp (fun s hz h0 h1 => hGRH N χ s hz h0 h1)⟩, ?_⟩⟩
  rintro ⟨hxi, hprim_all⟩ N _ χ s hz h0 h1
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set M := χ.conductor; set ψ : DirichletCharacter ℂ M := χ.primitiveCharacter
  have hchange := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inr hs1)
  rw [χ.changeLevel_primitiveCharacter] at hchange
  have hψ0 : DirichletCharacter.LFunction ψ s = 0 := by
    rw [hchange] at hz
    exact (mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.mpr fun p hp =>
      eulerFactor_ne_zero_of_re_pos (Nat.prime_of_mem_primeFactors hp) (ψ.norm_le_one _) h0)
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) with hM1 | hM2
  · rw [DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hM1.symm] at hz
    change DirichletCharacter.LFunctionTrivChar N s = 0 at hz
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1] at hz
    have htriv_ne : (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by
        simpa using eulerFactor_ne_zero_of_re_pos (Nat.prime_of_mem_primeFactors hp) (c := 1) (by simp) h0
    exact (riemannHypothesisTarget_iff_unitDisk_nonzero.mpr hxi) s ((mul_eq_zero.mp hz).resolve_left htriv_ne) h0 h1
  · exact ((hsingle M hM2 ψ χ.primitiveCharacter_isPrimitive).mpr (hprim_all M hM2 ψ χ.primitiveCharacter_isPrimitive))
      s hψ0 h0 h1

end

#print axioms complexParityThetaKernel_feq_and_rootNumber_norm
#print axioms generalCharAbsorber_eq_completedLFunction
#print axioms generalCharAbsorber_differentiable_and_unitDisk_analytic
#print axioms generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero

end ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
