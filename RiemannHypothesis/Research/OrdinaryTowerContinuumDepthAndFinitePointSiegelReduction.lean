module

public import RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
public import RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
public import RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine

@[expose] public section

/-!
# `GRH48a` — Ordinary Epstein Tower Continuum Depth & All-`D` Finite-Point Siegel Reduction

Completes Pillar 1 (`Siegel-Formalizer`) for the ordinary iterated Epstein tower `M_D^{(k+1)}(v)`:
1. **`exactFlickerMDTower_eq_exact_series`:** Unconditional dominated-convergence induction proving the
   exact all-order series representation for `exactFlickerMDTower k D h wD χZ v` (`∀ k : ℕ, v > 0`),
   preserving the full leading term `(2 : ℝ)^k * (2 * h) * √v` (no `ζ(2)⁻¹` factor).
2. **`exactFlickerMDTower_uniform_continuum_positivity`:** Universal continuum positivity
   `∀ v ∈ (0, 1], 0 < M_D^{(k+1)}(v)` for general `δ > 1/2`, explicit `δ = 1` (`2^k` threshold),
   and explicit `δ = 2` (`4^k` threshold). Honestly reflects why ordinary `r_D(p^2) = 1` retains
   factor `9`, whereas `GRH47a`'s Native-EFT Split-Desert PrimeEX collapses inert squares to `1 + 9 / P_split`.
3. **`universal_siegel_zero_finite_point_reduction_all_D`:** Wires `GRH42.1` + `GRH42.2b` +
   `exactFlickerMDTower_uniform_continuum_positivity` to reduce **all-`D` Siegel-zero exclusion on
   `[1/2, 1)`** unconditionally to checking finitely many (`K + 1`) real boundary points at `v = 1`.
-/

-- ============================================================================
-- SECTION 1: ALL-ORDER UNTRUNCATED ORDINARY `M_D^{(k+1)}(v)` SERIES IDENTITY
-- ============================================================================

private lemma ord_sqrt_exp (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) :=
  (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos t).le (Real.exp_pos (t / 2)).le).mpr
    (by rw [← Real.exp_add]; congr 1; ring)

private lemma ord_scale_exp_neg_image {v : ℝ} (hv : 0 < v) :
    (fun t : ℝ => v * Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) v := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mul_pos hv (Real.exp_pos _), by nlinarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]⟩
  · rintro ⟨hu0, huv⟩
    refine ⟨-Real.log (u / v), by linarith [Real.log_neg (div_pos hu0 hv) ((div_lt_one hv).mpr huv)],
      by rw [neg_neg, Real.exp_log (div_pos hu0 hv), mul_div_cancel₀ _ hv.ne']⟩

private lemma ord_scale_exp_neg_deriv {v : ℝ} :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ => v * Real.exp (-s)) (-(v * Real.exp (-t))) (Set.Ioi 0) t :=
  fun t _ => ((hasDerivAt_neg t).exp.const_mul v).hasDerivWithinAt.congr_deriv (by ring)

private lemma ord_scale_exp_neg_injOn {v : ℝ} (hv : 0 < v) :
    Set.InjOn (fun s : ℝ => v * Real.exp (-s)) (Set.Ioi 0) :=
  fun _ _ _ _ ht => by linarith [Real.exp_injective (mul_left_cancel₀ hv.ne' ht)]

private lemma ord_integral_Ioc_div_eq_Ioi_scale {g : ℝ → ℝ} {v : ℝ} (hv : 0 < v) :
    (∫ u in Set.Ioc (0 : ℝ) v, g u / u) = ∫ t in Set.Ioi (0 : ℝ), g (v * Real.exp (-t)) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← ord_scale_exp_neg_image hv,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      ord_scale_exp_neg_deriv (ord_scale_exp_neg_injOn hv)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hve : 0 < v * Real.exp (-t) := mul_pos hv (Real.exp_pos _)
  rw [abs_neg, abs_of_pos hve, smul_eq_mul, mul_div_cancel₀ _ hve.ne']

private lemma ord_logIterIntegralStep_const_mul_sqrt (A v : ℝ) (hv : 0 < v) :
    logIterIntegralStep (fun u => A * Real.sqrt u) v = (2 * A) * Real.sqrt v := by
  unfold logIterIntegralStep
  rw [ord_integral_Ioc_div_eq_Ioi_scale hv]
  have heq : (∫ t in Set.Ioi (0 : ℝ), A * Real.sqrt (v * Real.exp (-t))) =
      (A * Real.sqrt v) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.sqrt_mul hv.le, ord_sqrt_exp, show -(1 / 2 : ℝ) * t = (-t) / 2 by ring]; ring
  rw [heq, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]
  norm_num; ring

private lemma ord_lin_le_inv_mul_exp (δ t : ℝ) (hδ : 0 < δ) (_ : 0 ≤ t) :
    t ≤ (1 / δ) * Real.exp (δ * t) := by
  have h0 := Real.add_one_le_exp (δ * t)
  have h1' : δ * t ≤ Real.exp (δ * t) := by linarith
  calc t = (1 / δ) * (δ * t) := by field_simp [hδ.ne']
    _ ≤ (1 / δ) * Real.exp (δ * t) := mul_le_mul_of_nonneg_left h1' (by positivity)

private lemma ord_summable_exp_neg_succ (α : ℝ) (hα : 0 < α) :
    Summable (fun n : ℕ => Real.exp (-α * ((n + 1 : ℕ) : ℝ))) := by
  have hq : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-α)).le hq
  refine hg.mul_left (Real.exp (-α)) |>.congr fun n => ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

private lemma abs_epsteinDivisorSum_le_self {χZ : ℤ → ℤ} (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    |(epsteinDivisorSum χZ n : ℝ)| ≤ (n : ℝ) := by
  unfold epsteinDivisorSum
  rw [Int.cast_sum]
  have hcard : n.divisors.card ≤ n := by
    have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
    calc n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
      _ = n := by simp
  calc |∑ d ∈ n.divisors, (χZ (d : ℤ) : ℝ)|
      ≤ ∑ d ∈ n.divisors, |(χZ (d : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ => habs (d : ℤ)
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast hcard

private noncomputable def ordStepCv (D : ℕ) (v : ℝ) : ℝ :=
  2 * Real.pi / (v * Real.sqrt (D : ℝ))

private noncomputable def ordStepC0 : ℝ :=
  (2 / Real.sqrt Real.pi) * Real.exp 1

private noncomputable def ordStepTerm (m D : ℕ) (χZ : ℤ → ℤ) (v : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
    iterErfcR m (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) * Real.exp (t / 2))

private noncomputable def ordStepBound (m D : ℕ) (v : ℝ) (n : ℕ) : ℝ :=
  (ordStepC0 / (ordStepCv D v) ^ m) *
    ((16 / (ordStepCv D v) ^ 2) * Real.exp (-(ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)))

private lemma exactFlickerMDTower_series_summable (m : ℕ) {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) {v : ℝ} (hv : 0 < v) :
    Summable (fun n : ℕ => ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      iterErfcR m (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hC₀_nn : 0 ≤ ordStepC0 := by unfold ordStepC0; positivity
  have hcv_pos : 0 < ordStepCv D v := by unfold ordStepCv; positivity
  have hdom : Summable (fun n : ℕ => (ordStepC0 / (ordStepCv D v) ^ m) * (16 / (ordStepCv D v) ^ 2) *
      Real.exp (-(ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ))) :=
    (ord_summable_exp_neg_succ (ordStepCv D v / 2) (by positivity)).mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hsr1 : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; exact hn1
  set y_n : ℝ := Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))
  have hy_pos : 0 < y_n := by dsimp only [y_n]; positivity
  have hy_sq : y_n ^ 2 = ordStepCv D v * ((n + 1 : ℕ) : ℝ) := by
    dsimp only [y_n]; unfold ordStepCv; rw [Real.sq_sqrt (by positivity)]; ring
  have hy_pow : (ordStepCv D v) ^ m ≤ y_n ^ (2 * m) := by
    rw [pow_mul, hy_sq]; exact pow_le_pow_left₀ hcv_pos.le (le_mul_of_one_le_right hcv_pos.le hn1) m
  have her_bd := (iterErfcR_nonneg_cont_exp_bound_and_logStep m).2.2.1 y_n hy_pos
  have her_le : iterErfcR m y_n ≤ (ordStepC0 / (ordStepCv D v) ^ m) * Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ)) := by
    refine le_trans her_bd (mul_le_mul (div_le_div_of_nonneg_left hC₀_nn (pow_pos hcv_pos m) hy_pow)
      (Real.exp_le_exp.mpr (by rw [hy_sq]; ring_nf; rfl)) (Real.exp_pos _).le
      (div_nonneg hC₀_nn (pow_pos hcv_pos m).le))
  have hfrac : |(epsteinDivisorSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    calc |(epsteinDivisorSum χZ (n + 1) : ℝ)|
        ≤ ((n + 1 : ℕ) : ℝ) := abs_epsteinDivisorSum_le_self habs (Nat.succ_pos n)
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hsr1
  have hl := ord_lin_le_inv_mul_exp (ordStepCv D v / 4) ((n + 1 : ℕ) : ℝ) (by positivity) (by positivity)
  have hsq_exp : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (16 / (ordStepCv D v) ^ 2) *
      Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by
    calc ((n + 1 : ℕ) : ℝ) ^ 2
        ≤ ((1 / (ordStepCv D v / 4)) * Real.exp ((ordStepCv D v / 4) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hl 2
      _ = (16 / (ordStepCv D v) ^ 2) * (Real.exp ((ordStepCv D v / 4) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp ((ordStepCv D v / 4) * ((n + 1 : ℕ) : ℝ))) := by ring
      _ = (16 / (ordStepCv D v) ^ 2) * Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hexp_n : Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) *
        Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ)) =
      Real.exp (-(ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    abs_of_nonneg ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 y_n hy_pos)]
  calc (|(epsteinDivisorSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ)) * iterErfcR m y_n
      ≤ ((16 / (ordStepCv D v) ^ 2) * Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ))) *
          ((ordStepC0 / (ordStepCv D v) ^ m) * Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul (le_trans hfrac hsq_exp) her_le ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 y_n hy_pos)
          (by positivity)
    _ = (ordStepC0 / (ordStepCv D v) ^ m) * (16 / (ordStepCv D v) ^ 2) *
          (Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ))) := by ring
    _ = (ordStepC0 / (ordStepCv D v) ^ m) * (16 / (ordStepCv D v) ^ 2) *
          Real.exp (-(ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by rw [hexp_n]

private lemma exactFlickerMDTower_series_step_bound (m D : ℕ) (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) {v : ℝ} (hv : 0 < v) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    ‖ordStepTerm m D χZ v n t‖ ≤ ordStepBound m D v n * Real.exp (-(ordStepCv D v) * t) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hC₀_nn : 0 ≤ ordStepC0 := by unfold ordStepC0; positivity
  have hcv_pos : 0 < ordStepCv D v := by unfold ordStepCv; positivity
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hsr1 : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; exact hn1
  set y_nt : ℝ := Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) * Real.exp (t / 2)
  have hy_pos : 0 < y_nt := by dsimp only [y_nt]; positivity
  have hy_sq : y_nt ^ 2 = ordStepCv D v * ((n + 1 : ℕ) : ℝ) * Real.exp t := by
    dsimp only [y_nt]; unfold ordStepCv
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show Real.exp (t / 2) ^ 2 = Real.exp t by rw [sq, ← Real.exp_add, add_halves]]
    ring
  have hcv_le_y : ordStepCv D v ≤ y_nt ^ 2 := by
    rw [hy_sq]
    have h1n : 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.exp t := one_le_mul_of_one_le_of_one_le hn1 (Real.one_le_exp ht0)
    calc ordStepCv D v = ordStepCv D v * 1 := (mul_one _).symm
      _ ≤ ordStepCv D v * (((n + 1 : ℕ) : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left h1n hcv_pos.le
      _ = ordStepCv D v * ((n + 1 : ℕ) : ℝ) * Real.exp t := by ring
  have hy_pow : (ordStepCv D v) ^ m ≤ y_nt ^ (2 * m) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hcv_pos.le hcv_le_y m
  have hexp_split : ordStepCv D v * ((n + 1 : ℕ) : ℝ) + ordStepCv D v * t ≤ y_nt ^ 2 := by
    rw [hy_sq]
    have h1et : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hcvt : ordStepCv D v * t ≤ ordStepCv D v * ((n + 1 : ℕ) : ℝ) * t :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hcv_pos.le hn1) ht0
    have hmul_et : ordStepCv D v * ((n + 1 : ℕ) : ℝ) * (1 + t) ≤
        ordStepCv D v * ((n + 1 : ℕ) : ℝ) * Real.exp t :=
      mul_le_mul_of_nonneg_left h1et (by positivity)
    calc ordStepCv D v * ((n + 1 : ℕ) : ℝ) + ordStepCv D v * t
        ≤ ordStepCv D v * ((n + 1 : ℕ) : ℝ) + ordStepCv D v * ((n + 1 : ℕ) : ℝ) * t := by linarith
      _ = ordStepCv D v * ((n + 1 : ℕ) : ℝ) * (1 + t) := by ring
      _ ≤ ordStepCv D v * ((n + 1 : ℕ) : ℝ) * Real.exp t := hmul_et
  have her_bd : iterErfcR m y_nt ≤ (ordStepC0 / y_nt ^ (2 * m)) * Real.exp (-(y_nt ^ 2)) :=
    (iterErfcR_nonneg_cont_exp_bound_and_logStep m).2.2.1 y_nt hy_pos
  have her_le : iterErfcR m y_nt ≤
      (ordStepC0 / (ordStepCv D v) ^ m) * Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ)) *
        Real.exp (-(ordStepCv D v) * t) := by
    calc iterErfcR m y_nt
        ≤ (ordStepC0 / y_nt ^ (2 * m)) * Real.exp (-(y_nt ^ 2)) := her_bd
      _ ≤ (ordStepC0 / (ordStepCv D v) ^ m) * Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ) + -(ordStepCv D v) * t) :=
          mul_le_mul (div_le_div_of_nonneg_left hC₀_nn (pow_pos hcv_pos m) hy_pow)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (div_nonneg hC₀_nn (pow_pos hcv_pos m).le)
      _ = (ordStepC0 / (ordStepCv D v) ^ m) * Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(ordStepCv D v) * t) := by rw [Real.exp_add, mul_assoc]
  have hfrac : |(epsteinDivisorSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    calc |(epsteinDivisorSum χZ (n + 1) : ℝ)|
        ≤ ((n + 1 : ℕ) : ℝ) := abs_epsteinDivisorSum_le_self habs (Nat.succ_pos n)
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hsr1
  have hl := ord_lin_le_inv_mul_exp (ordStepCv D v / 4) ((n + 1 : ℕ) : ℝ) (by positivity) (by positivity)
  have hsq_exp : ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      (16 / (ordStepCv D v) ^ 2) * Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by
    calc ((n + 1 : ℕ) : ℝ) ^ 2
        ≤ ((1 / (ordStepCv D v / 4)) * Real.exp ((ordStepCv D v / 4) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hl 2
      _ = (16 / (ordStepCv D v) ^ 2) * (Real.exp ((ordStepCv D v / 4) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp ((ordStepCv D v / 4) * ((n + 1 : ℕ) : ℝ))) := by ring
      _ = (16 / (ordStepCv D v) ^ 2) * Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hexp_n : Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) *
        Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ)) =
      Real.exp (-(ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  unfold ordStepTerm ordStepBound
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    abs_of_nonneg ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 y_nt hy_pos)]
  calc (|(epsteinDivisorSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ)) * iterErfcR m y_nt
      ≤ ((16 / (ordStepCv D v) ^ 2) * Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ))) *
          ((ordStepC0 / (ordStepCv D v) ^ m) * Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(ordStepCv D v) * t)) :=
        mul_le_mul (le_trans hfrac hsq_exp) her_le
          ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 y_nt hy_pos) (by positivity)
    _ = (ordStepC0 / (ordStepCv D v) ^ m) * ((16 / (ordStepCv D v) ^ 2) *
          (Real.exp ((ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(ordStepCv D v) * ((n + 1 : ℕ) : ℝ)))) *
          Real.exp (-(ordStepCv D v) * t) := by ring
    _ = (ordStepC0 / (ordStepCv D v) ^ m) *
          ((16 / (ordStepCv D v) ^ 2) * Real.exp (-(ordStepCv D v / 2) * ((n + 1 : ℕ) : ℝ))) *
          Real.exp (-(ordStepCv D v) * t) := by rw [hexp_n]

private lemma exactFlickerMDTower_series_tsum_comm (m D : ℕ) (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => ∑' n : ℕ, ordStepTerm m D χZ v n t) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, ordStepTerm m D χZ v n t) =
        ∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ), ordStepTerm m D χZ v n t := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hcv_pos : 0 < ordStepCv D v := by unfold ordStepCv; positivity
  have hb_sum : Summable (ordStepBound m D v) := by
    have h0 := (ord_summable_exp_neg_succ (ordStepCv D v / 2) (by positivity)).mul_left (16 / (ordStepCv D v) ^ 2)
    exact h0.mul_left (ordStepC0 / (ordStepCv D v) ^ m)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (ordStepTerm m D χZ v n) (volume.restrict (Set.Ioi 0)) := fun n =>
    (continuousOn_const.mul ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).2.1.comp
      (continuousOn_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn)
      (fun t _ => Set.mem_Ioi.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))))).aestronglyMeasurable measurableSet_Ioi
  have hF_bd : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖ordStepTerm m D χZ v n t‖ ≤ ordStepBound m D v n * Real.exp (-(ordStepCv D v) * t) := fun n =>
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      exactFlickerMDTower_series_step_bound m D hD2 habs hv n ht
  have hB_sum_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      Summable (fun n : ℕ => ordStepBound m D v n * Real.exp (-(ordStepCv D v) * t)) :=
    Eventually.of_forall fun t => hb_sum.mul_right (Real.exp (-(ordStepCv D v) * t))
  have hB_int : Integrable (fun t : ℝ => ∑' n : ℕ, ordStepBound m D v n * Real.exp (-(ordStepCv D v) * t))
      (volume.restrict (Set.Ioi 0)) := by
    rw [show (fun t : ℝ => ∑' n : ℕ, ordStepBound m D v n * Real.exp (-(ordStepCv D v) * t)) =
        fun t : ℝ => (∑' n : ℕ, ordStepBound m D v n) * Real.exp (-(ordStepCv D v) * t) from
      funext fun t => tsum_mul_right]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hcv_pos) 0).const_mul _
  have hF_sum : ∀ t : ℝ, Summable (fun n : ℕ => ordStepTerm m D χZ v n t) := fun t => by
    have hv_t : 0 < v * Real.exp (-t) := mul_pos hv (Real.exp_pos _)
    refine (exactFlickerMDTower_series_summable m hD2 habs hv_t).congr fun n => ?_
    unfold ordStepTerm; congr 2
    have heq : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((v * Real.exp (-t)) * Real.sqrt (D : ℝ)) =
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) * Real.exp t := by
      rw [Real.exp_neg]; field_simp [hv.ne', hsrD.ne', (Real.exp_pos t).ne']
    rw [heq, Real.sqrt_mul (by positivity), ord_sqrt_exp]
  have hhs := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioi 0))
    (F := ordStepTerm m D χZ v) (fun n t => ordStepBound m D v n * Real.exp (-(ordStepCv D v) * t))
    hF_meas hF_bd hB_sum_ae hB_int (Eventually.of_forall fun t => (hF_sum t).hasSum)
  have htail_int : IntegrableOn (fun t : ℝ => ∑' n : ℕ, ordStepTerm m D χZ v n t) (Set.Ioi 0) :=
    hB_int.mono' (AEStronglyMeasurable.tsum hF_meas)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have hnorm_sum : Summable (fun n => ‖ordStepTerm m D χZ v n t‖) :=
          (hb_sum.mul_right (Real.exp (-(ordStepCv D v) * t))).of_nonneg_of_le (fun _ => norm_nonneg _)
            fun n => exactFlickerMDTower_series_step_bound m D hD2 habs hv n ht
        have hts := norm_tsum_le_tsum_norm hnorm_sum
        refine hts.trans (le_trans (Summable.tsum_le_tsum (fun n =>
          exactFlickerMDTower_series_step_bound m D hD2 habs hv n ht) hnorm_sum
          (hb_sum.mul_right _)) ?_)
        rw [tsum_mul_right])
  exact ⟨htail_int, hhs.tsum_eq.symm⟩

private lemma ord_iterErfcR_succ_eq_integral (m : ℕ) (y : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), iterErfcR m (y * Real.exp (t / 2))) = iterErfcR (m + 1) y := rfl

private lemma exactFlickerMDTower_series_step (m : ℕ) {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) (h wD : ℝ)
    (ih : ∀ {u : ℝ}, 0 < u →
      exactFlickerMDTower m D h wD χZ u =
        (2 : ℝ) ^ m * (2 * h) * Real.sqrt u -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
            ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
              iterErfcR m (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (u * Real.sqrt (D : ℝ)))))
    {v : ℝ} (hv : 0 < v) :
    exactFlickerMDTower (m + 1) D h wD χZ v =
      (2 : ℝ) ^ (m + 1) * (2 * h) * Real.sqrt v -
        (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            iterErfcR (m + 1) (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  change logIterIntegralStep (exactFlickerMDTower m D h wD χZ) v = _
  set A : ℝ := (2 : ℝ) ^ m * (2 * h)
  set cP : ℝ := wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2
  obtain ⟨htail_int, htail_comm⟩ := exactFlickerMDTower_series_tsum_comm m D hD2 habs hv
  have hlead_int : IntegrableOn (fun t : ℝ => A * Real.sqrt (v * Real.exp (-t))) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul (A * Real.sqrt v))
      (fun t _ => by
        rw [Real.sqrt_mul hv.le, ord_sqrt_exp, show -(1 / 2 : ℝ) * t = -t / 2 by ring]; ring) measurableSet_Ioi
  have hscale_eq : Set.EqOn (fun t : ℝ => exactFlickerMDTower m D h wD χZ (v * Real.exp (-t)))
      (fun t : ℝ => A * Real.sqrt (v * Real.exp (-t)) - cP * ∑' n : ℕ, ordStepTerm m D χZ v n t)
      (Set.Ioi 0) := fun t _ => by
    have hv_t : 0 < v * Real.exp (-t) := mul_pos hv (Real.exp_pos _)
    dsimp only
    rw [ih hv_t]
    dsimp only [A, cP]
    congr 2; refine tsum_congr fun n => ?_; unfold ordStepTerm; congr 2
    have heq : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((v * Real.exp (-t)) * Real.sqrt (D : ℝ)) =
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) * Real.exp t := by
      rw [Real.exp_neg]; field_simp [hv.ne', hsrD.ne', (Real.exp_pos t).ne']
    rw [heq, Real.sqrt_mul (by positivity), ord_sqrt_exp]
  have hlead_val : (∫ t in Set.Ioi (0 : ℝ), A * Real.sqrt (v * Real.exp (-t))) =
      (2 : ℝ) ^ (m + 1) * (2 * h) * Real.sqrt v := by
    have h1' := ord_logIterIntegralStep_const_mul_sqrt A v hv
    unfold logIterIntegralStep at h1'
    rw [ord_integral_Ioc_div_eq_Ioi_scale hv] at h1'
    rw [h1']; dsimp only [A]; rw [pow_succ]; ring
  have htail_val : (∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ), ordStepTerm m D χZ v n t) =
      ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        iterErfcR (m + 1) (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) := by
    refine tsum_congr fun n => ?_
    unfold ordStepTerm
    rw [integral_const_mul, ord_iterErfcR_succ_eq_integral]
  unfold logIterIntegralStep
  rw [ord_integral_Ioc_div_eq_Ioi_scale hv, setIntegral_congr_fun measurableSet_Ioi hscale_eq,
    integral_sub hlead_int (htail_int.const_mul cP), hlead_val, integral_const_mul, htail_comm, htail_val]

/-- **All-Order Untruncated Ordinary `M_D^{(k+1)}(v)` Exact Series Identity (`GRH48a.1`):** -/
theorem exactFlickerMDTower_eq_exact_series (k : ℕ) {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (_h1 : χZ 1 = 1) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) (h wD : ℝ) :
    ∀ {v : ℝ}, 0 < v →
      let tail_k := ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
      Summable (fun n : ℕ => ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ∧
      exactFlickerMDTower k D h wD χZ v =
        (2 : ℝ) ^ k * (2 * h) * Real.sqrt v -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * tail_k := by
  induction k with
  | zero =>
    intro v hv
    refine ⟨exactFlickerMDTower_series_summable 0 hD2 habs hv, ?_⟩
    simp [exactFlickerMDTower, logIterIntegral, exactFlickerMD, iterErfcR]
  | succ m ih =>
    intro v hv
    exact ⟨exactFlickerMDTower_series_summable (m + 1) hD2 habs hv,
      exactFlickerMDTower_series_step m hD2 habs h wD (fun {u} hu => (ih hu).2) hv⟩

-- ============================================================================
-- SECTION 2: ORDINARY CONTINUUM DEPTH (`δ > 1/2`, `δ = 1`, `δ = 2`)
-- ============================================================================

private lemma ord_epsteinClassNumber_scale_relation {D : ℕ} (hD2 : 2 ≤ D) (wD L1 h : ℝ)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi)) :
    2 * h = (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * (2 / Real.sqrt Real.pi) * L1 /
      Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hD_q : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (D : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, Real.sqrt_eq_rpow]; norm_num
  have hD4_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hsrD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hsrpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsrx : Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) =
      Real.sqrt 2 * Real.sqrt Real.pi / (D : ℝ) ^ (1 / 4 : ℝ) := by
    have hsq_sqD : Real.sqrt (Real.sqrt (D : ℝ)) = (D : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le]; norm_num
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), hsq_sqD]
  rw [hL1_eq, hsrx]
  field_simp [hsrD_pos.ne', hsrpi_pos.ne', hsr2_pos.ne', hD4_pos.ne']
  rw [hD_q, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
  ring

private lemma ordinary_continuum_envelope_of_dirichletBound (k D : ℕ) (hD2 : 2 ≤ D)
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {h wD L1 δ B_dir : ℝ} (_hh : 0 < h) (hwD : 0 < wD) (_hL1 : 0 < L1) (hδ : 1 / 2 < δ)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi))
    (hB_sum : Summable (fun n : ℕ =>
      ((epsteinDivisorSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2)))))
    (hB_le : (∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) *
      ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2)))) ≤ B_dir)
    (hcond : (Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ * B_dir *
      (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - δ) / (2 * δ) ^ k < L1) :
    ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < exactFlickerMDTower k D h wD χZ v := by
  intro v ⟨hv0, hv1⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hδ0 : 0 < δ := lt_trans (by norm_num) hδ
  set xD : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ)
  have hxD_pos : 0 < xD := by dsimp only [xD]; positivity
  set M_k : ℝ := ((δ / Real.exp 1) ^ δ / δ ^ k) * (xD ^ (-δ)) * Real.sqrt v
  have hM_nn : 0 ≤ M_k := by dsimp only [M_k]; positivity
  have hterm_le : ∀ n : ℕ,
      ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) ≤
        M_k * ((epsteinDivisorSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) := fun n => by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hr_nn : 0 ≤ (epsteinDivisorSum χZ (n + 1) : ℝ) := by
      exact_mod_cast (epsteinDivisorSum_global_nonneg_sq_pos_inert_zero hχ).1 (n + 1) (Nat.succ_pos n)
    set y_n : ℝ := Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))
    have hy_pos : 0 < y_n := by dsimp only [y_n]; positivity
    have hy_sq : y_n ^ 2 = ((n + 1 : ℕ) : ℝ) * xD / v := by
      dsimp only [y_n, xD]; rw [Real.sq_sqrt (by positivity)]; ring
    have her := iterErfcR_power_majorant_all_delta k hδ0 hy_pos
    have hy_rpow : (y_n ^ 2) ^ (-δ) = ((n + 1 : ℕ) : ℝ) ^ (-δ) * xD ^ (-δ) * v ^ δ := by
      rw [hy_sq, Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hv0.le δ,
        Real.mul_rpow hn_pos.le hxD_pos.le, inv_div, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hxD_pos.le]
      ring
    have hv_pow : v ^ δ ≤ Real.sqrt v := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hv0 hv1 hδ.le
    have hn_comb : ((n + 1 : ℕ) : ℝ) ^ (-δ) / Real.sqrt ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; ring
    rw [hy_rpow] at her
    calc ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * iterErfcR k y_n
        ≤ ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (((δ / Real.exp 1) ^ δ / δ ^ k) * (((n + 1 : ℕ) : ℝ) ^ (-δ) * xD ^ (-δ) * v ^ δ)) :=
          mul_le_mul_of_nonneg_left her (div_nonneg hr_nn (Real.sqrt_nonneg _))
      _ ≤ ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (((δ / Real.exp 1) ^ δ / δ ^ k) * (((n + 1 : ℕ) : ℝ) ^ (-δ) * xD ^ (-δ) * Real.sqrt v)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hv_pow (by positivity)) (by positivity))
            (div_nonneg hr_nn (Real.sqrt_nonneg _))
      _ = M_k * ((epsteinDivisorSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) := by
          dsimp only [M_k]; rw [← hn_comb]; ring
  have hser := exactFlickerMDTower_eq_exact_series k hD2 hχ.map_one habs h wD hv0
  have hsum_le : (∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ≤
      M_k * B_dir := by
    refine (hser.1.tsum_le_tsum hterm_le (hB_sum.mul_left M_k)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hB_le hM_nn
  have hpref_pos : 0 < wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by positivity
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have halg := ord_epsteinClassNumber_scale_relation hD2 wD L1 h hL1_eq
  have hL_eq : (2 : ℝ) ^ k * (2 * h) * Real.sqrt v =
      (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * Real.sqrt v *
        ((2 : ℝ) ^ k * (2 / Real.sqrt Real.pi) * L1 / Real.sqrt xD) := by
    rw [halg]; dsimp only [xD]; ring
  have hR_eq : (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * (M_k * B_dir) =
      (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * Real.sqrt v *
        (((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ)) := by
    dsimp only [M_k]; ring
  have hgap : ((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ) <
      (2 : ℝ) ^ k * (2 / Real.sqrt Real.pi) * L1 / Real.sqrt xD := by
    have hcoeff_pos : 0 < (2 : ℝ) ^ k * (2 / Real.sqrt Real.pi) / Real.sqrt xD := by positivity
    have hx_split : xD ^ (1 / 2 - δ) = Real.sqrt xD * xD ^ (-δ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxD_pos, sub_eq_add_neg]
    have hmul_lt := mul_lt_mul_of_pos_left hcond hcoeff_pos
    have hLHS_eq : ((2 : ℝ) ^ k * (2 / Real.sqrt Real.pi) / Real.sqrt xD) *
        ((Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ * B_dir *
          xD ^ (1 / 2 - δ) / (2 * δ) ^ k) =
        ((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ) := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hdk : δ ^ k ≠ 0 := pow_ne_zero _ hδ0.ne'
      have hsrx0 : Real.sqrt xD ≠ 0 := (Real.sqrt_pos.mpr hxD_pos).ne'
      rw [hx_split, mul_pow]
      calc ((2 : ℝ) ^ k * (2 / Real.sqrt Real.pi) / Real.sqrt xD) *
            ((Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ * B_dir *
              (Real.sqrt xD * xD ^ (-δ)) / ((2 : ℝ) ^ k * δ ^ k))
          = ((2 : ℝ) ^ k / (2 : ℝ) ^ k) *
              ((2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2)) * (Real.sqrt xD / Real.sqrt xD) *
              (((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ)) := by ring
        _ = ((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ) := by
            rw [div_self h2k, div_self hsrx0, show (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 by
              field_simp [hsqpi.ne']]
            ring
    rw [hLHS_eq] at hmul_lt
    exact hmul_lt.trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_left hsum_le hpref_pos.le
  have h2 := mul_lt_mul_of_pos_left hgap (mul_pos hpref_pos (Real.sqrt_pos.mpr hv0))
  linarith [hser.2, hL_eq, hR_eq]

/-- **Ordinary Tower Universal Continuum Positivity (`GRH48a.2`):**
    Proves `0 < exactFlickerMDTower k D h wD χZ v` uniformly on `v ∈ (0, 1]` for general `δ > 1/2`,
    plus explicit `δ = 1` (`2^k` decay) and `δ = 2` (`4^k` decay, with factor `9` since ordinary
    `r_D(p^2) = 1` retains inert prime squares). -/
theorem exactFlickerMDTower_uniform_continuum_positivity (k D : ℕ) (hD2 : 2 ≤ D)
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {h wD L1 : ℝ} (hh : 0 < h) (hwD : 0 < wD) (hL1 : 0 < L1)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi)) :
    (∀ {δ : ℝ}, 1 / 2 < δ →
      (Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ *
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) ^ 2 *
        (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - δ) / (2 * δ) ^ k < L1 →
      ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < exactFlickerMDTower k D h wD χZ v) ∧
    (9 * (Real.sqrt Real.pi / 2) /
        (Real.exp 1 * L1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) < (2 : ℝ) ^ k →
      ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < exactFlickerMDTower k D h wD χZ v) ∧
    (9 * (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 *
        (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) / L1 < (4 : ℝ) ^ k →
      ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < exactFlickerMDTower k D h wD χZ v) := by
  have hgen : ∀ {δ : ℝ}, 1 / 2 < δ →
      (Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ *
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) ^ 2 *
        (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - δ) / (2 * δ) ^ k < L1 →
      ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < exactFlickerMDTower k D h wD χZ v := fun {δ} hδ hcond => by
    have htau := tsum_tau_div_rpow_le_sq (by linarith : 1 < δ + 1 / 2)
    have hr_sum : Summable (fun n : ℕ =>
        (epsteinDivisorSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) := by
      refine htau.1.of_nonneg_of_le (fun n => by
        have := (epsteinDivisorSum_global_nonneg_sq_pos_inert_zero hχ).1 (n + 1) (Nat.succ_pos n)
        exact mul_nonneg (by exact_mod_cast this) (by positivity)) fun n => ?_
      have hdom := completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau hχ habs (Nat.succ_pos n)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdom.2.2) (by positivity)
    have hr_le : (∑' n : ℕ, (epsteinDivisorSum χZ (n + 1) : ℝ) *
        ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) ≤
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) ^ 2 := by
      refine (hr_sum.tsum_le_tsum (fun n => ?_) htau.1).trans htau.2
      have hdom := completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau hχ habs (Nat.succ_pos n)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdom.2.2) (by positivity)
    exact ordinary_continuum_envelope_of_dirichletBound k D hD2 hχ habs hh hwD hL1 hδ hL1_eq hr_sum hr_le hcond
  have hτ_le9 : (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2))) ^ 2 ≤ 9 := by
    have hle3 : ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2)) ≤ 3 := by
      have h32 : ∀ a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2)) = ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        fun a => by congr 1; norm_num
      simp_rw [h32]
      exact tsum_inv_rpow_three_halves_le_three.2
    have hnn : 0 ≤ ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2)) := tsum_nonneg fun _ => by positivity
    nlinarith
  have hτ_52_le9 : (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) ^ 2 ≤ 9 := by
    have h32 := tsum_inv_rpow_three_halves_le_three.2
    have hmono : ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2)) ≤
        ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hs1 : Summable (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) :=
        ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2 + 1 / 2)).comp_injective
          Nat.succ_injective).congr fun a => by rw [Function.comp_apply, Real.rpow_neg (by positivity)]
      refine hs1.tsum_le_tsum (fun a => ?_) tsum_inv_rpow_three_halves_le_three.1
      have ha1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have hnn : 0 ≤ ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2)) := tsum_nonneg fun _ => by positivity
    nlinarith [hmono.trans h32]
  have hxD_pos : 0 < 2 * Real.pi / Real.sqrt (D : ℝ) := by positivity
  refine ⟨hgen, fun hk => ?_, fun hk2 => ?_⟩
  · have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hrhs : (Real.sqrt Real.pi / 2) * ((1 : ℝ) / Real.exp 1) ^ (1 : ℝ) *
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2))) ^ 2 *
        (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - (1 : ℝ)) / (2 * (1 : ℝ)) ^ k ≤
        9 * (Real.sqrt Real.pi / 2) /
          ((Real.exp 1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) * (2 : ℝ) ^ k) := by
      rw [Real.rpow_one, show (1 / 2 - (1 : ℝ)) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hxD_pos.le,
        ← Real.sqrt_eq_rpow, show (2 * (1 : ℝ)) ^ k = (2 : ℝ) ^ k by norm_num]
      have hstep1 : (Real.sqrt Real.pi / 2) * (1 / Real.exp 1) *
          (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2))) ^ 2 * (Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)))⁻¹ ≤
          (Real.sqrt Real.pi / 2) * (1 / Real.exp 1) * 9 *
            (Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)))⁻¹ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le9 (by positivity)) (by positivity)
      refine (div_le_div_of_nonneg_right hstep1 h2k_pos.le).trans_eq ?_
      ring
    have hk_lt : 9 * (Real.sqrt Real.pi / 2) /
        ((Real.exp 1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) * (2 : ℝ) ^ k) < L1 := by
      have hden_pos : 0 < Real.exp 1 * L1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) := by positivity
      have hmul := (div_lt_iff₀ hden_pos).mp hk
      have hden2 : 0 < (Real.exp 1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) * (2 : ℝ) ^ k := by positivity
      exact (div_lt_iff₀ hden2).mpr (by linarith [hmul])
    exact hgen (by norm_num : (1 / 2 : ℝ) < 1) (lt_of_le_of_lt hrhs hk_lt)
  · have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hrhs2 : (Real.sqrt Real.pi / 2) * ((2 : ℝ) / Real.exp 1) ^ (2 : ℝ) *
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) ^ 2 *
        (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - (2 : ℝ)) / (2 * (2 : ℝ)) ^ k ≤
        9 * (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 *
          (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) / (4 : ℝ) ^ k := by
      rw [show (2 : ℝ) * (2 : ℝ) = 4 by norm_num, show (1 / 2 - (2 : ℝ)) = -(3 / 2 : ℝ) by norm_num, Real.rpow_two]
      have hstep1 : (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 *
          (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) ^ 2 *
          (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) ≤
          9 * (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 *
            (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) := by
        have hmul1 : (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 *
            (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) ^ 2 ≤
            (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 * 9 :=
          mul_le_mul_of_nonneg_left hτ_52_le9 (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1
          (Real.rpow_nonneg hxD_pos.le (-(3 / 2 : ℝ)))
        exact hmul2.trans_eq (by ring)
      exact div_le_div_of_nonneg_right hstep1 h4k_pos.le
    have hk_lt2 : 9 * (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 *
        (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) / (4 : ℝ) ^ k < L1 := by
      have h1 := (div_lt_iff₀ hL1).mp hk2
      exact (div_lt_iff₀ h4k_pos).mpr (by linarith [h1])
    exact hgen (by norm_num : (1 / 2 : ℝ) < 2) (lt_of_le_of_lt hrhs2 hk_lt2)

-- ============================================================================
-- SECTION 3: ALL-`D` FINITE-POINT BOUNDARY REDUCTION (`[1/2, 1)` EXCLUSION)
-- ============================================================================

private lemma ord_quadMultCharZ_of_lift {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) :
    QuadMultCharZ χZ := by
  have hprops := isRealCharLift_props hD2 hlift
  refine ⟨hprops.2.1, fun a b => ?_, fun p _ => ?_⟩
  · have ha := hlift.1 (a : ℤ)
    have hb := hlift.1 (b : ℤ)
    have hab' := hlift.1 ((a * b : ℕ) : ℤ)
    have hmulZ : (((a * b : ℕ) : ℤ) : ZMod D) = ((a : ℤ) : ZMod D) * ((b : ℤ) : ZMod D) := by
      push_cast; ring
    have hC : ((χZ ((a * b : ℕ) : ℤ) : ℤ) : ℂ) = ((χZ (a : ℤ) * χZ (b : ℤ) : ℤ) : ℂ) := by
      rw [hab', hmulZ, map_mul, ← ha, ← hb]
      push_cast; rfl
    exact Int.cast_injective hC
  · have hab : |(χZ (p : ℤ) : ℝ)| ≤ 1 := hprops.2.2.1 (p : ℤ)
    have hZ : -1 ≤ χZ (p : ℤ) ∧ χZ (p : ℤ) ≤ 1 := by
      rw [abs_le] at hab
      exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
    lia

/-- **Universal All-`D` Finite-Point Siegel-Zero Reduction (`GRH48a.3`):**
    1. For EVERY odd real primitive lift `(D, χ, χZ)` with `0 < wD`, `0 < (LFunction χ 1).re`, and ANY
       `K : ℕ` exceeding either the `δ = 1` (`2^{2K+1}`) or `δ = 2` (`4^{2K+1}`) continuum threshold,
       verifying ONLY the **`K + 1` real boundary values at `v = 1`** (`0 < M_D(1)` and
       `∀ j ∈ Finset.range (K + 1), 0 ≤ M_D^{(2j+1)}(1)`) unconditionally rules out ALL Siegel zeros on `[1/2, 1)`.
    2. **Existential Finiteness (`∀ D`):** Such a finite depth `K : ℕ` exists unconditionally for EVERY `D`. -/
theorem universal_siegel_zero_finite_point_reduction_all_D {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD)
    (hL1 : 0 < (DirichletCharacter.LFunction χ 1).re) :
    let h_D := epsteinClassNumberH D wD χZ
    (∀ (K : ℕ),
      (9 * (Real.sqrt Real.pi / 2) /
          (Real.exp 1 * (DirichletCharacter.LFunction χ 1).re *
            Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) < (2 : ℝ) ^ (2 * K + 1) ∨
       9 * (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 *
          (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) /
            (DirichletCharacter.LFunction χ 1).re < (4 : ℝ) ^ (2 * K + 1)) →
      0 < exactFlickerMD D h_D wD χZ 1 →
      (∀ j ∈ Finset.range (K + 1), 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) →
      ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
    (∃ K : ℕ,
      (0 < exactFlickerMD D h_D wD χZ 1 →
       (∀ j ∈ Finset.range (K + 1), 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) →
       ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
         0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0)) := by
  intro h_D
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hprops := isRealCharLift_props hD2 hlift
  have hqm : QuadMultCharZ χZ := ord_quadMultCharZ_of_lift hD2 hlift
  have hdisc := epsteinThetaZeroSlackContract_unconditional_discharge hD2 hprim hodd hinv hroot hlift hwD
  have hh_eq : h_D = wD * Real.sqrt (D : ℝ) * (DirichletCharacter.LFunction χ 1).re / (2 * Real.pi) :=
    hdisc.2
  have hh_pos : 0 < h_D := by rw [hh_eq]; positivity
  have hgate := (exactFlicker_MD2_and_even_tower_siegel_zero_gate hD2 hprim hodd hinv hroot hlift hwD).1
  have hpart1 : ∀ (K : ℕ),
      (9 * (Real.sqrt Real.pi / 2) /
          (Real.exp 1 * (DirichletCharacter.LFunction χ 1).re *
            Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) < (2 : ℝ) ^ (2 * K + 1) ∨
       9 * (Real.sqrt Real.pi / 2) * (2 / Real.exp 1) ^ 2 *
          (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) /
            (DirichletCharacter.LFunction χ 1).re < (4 : ℝ) ^ (2 * K + 1)) →
      0 < exactFlickerMD D h_D wD χZ 1 →
      (∀ j ∈ Finset.range (K + 1), 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) →
      ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
    intro K hthresh hMD1 hpts
    have hcont := exactFlickerMDTower_uniform_continuum_positivity (2 * K + 1) D hD2 hqm hprops.2.2.1
      hh_pos hwD hL1 hh_eq
    have hpos_Ioc : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < exactFlickerMDTower (2 * K + 1) D h_D wD χZ u := by
      rcases hthresh with hk1 | hk2
      · exact hcont.2.1 hk1
      · exact hcont.2.2 hk2
    exact hgate K hMD1 hpts fun u hu => (hpos_Ioc u hu).le
  refine ⟨hpart1, ?_⟩
  set C : ℝ := 9 * (Real.sqrt Real.pi / 2) /
    (Real.exp 1 * (DirichletCharacter.LFunction χ 1).re * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)))
  obtain ⟨K, hK_nat⟩ := exists_nat_gt C
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ (4 : ℝ) ^ n := fun n => by
    induction n with
    | zero => norm_num
    | succ m ih =>
      have h4m : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; linarith
  have hK : C < (4 : ℝ) ^ K := lt_of_lt_of_le hK_nat (hpow K)
  have h2K : C < (2 : ℝ) ^ (2 * K + 1) := by
    have h4eq : (2 : ℝ) ^ (2 * K + 1) = 2 * (4 : ℝ) ^ K := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h4nn : 0 ≤ (4 : ℝ) ^ K := by positivity
    linarith [hK, h4eq]
  exact ⟨K, hpart1 K (Or.inl h2K)⟩

end

#print axioms exactFlickerMDTower_eq_exact_series
#print axioms exactFlickerMDTower_uniform_continuum_positivity
#print axioms universal_siegel_zero_finite_point_reduction_all_D

end ExactFlickerTheorem.RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
