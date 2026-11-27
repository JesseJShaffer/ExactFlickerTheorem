module

public import RiemannHypothesis.Research.CompletePrimeExIteratedTowerAndCollarEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerAndCollarEngine

@[expose] public section

/-!
# `GRH46` — Complete PrimeEX All-Order Iterated Mellin Collar, Two-Sided Cancellation & Adaptive Depth

Completes the `GRH45` Stage-10 PrimeEX program:

1. **All-Order Iterated `RH-GUARD-28` Mellin Collar Identity (`completePrimeExMDTower_oneSided_mellin_collar_identity`):**
   Extends `completePrimeExMD_oneSided_mellin_collar_identity` (`k = 0`) cleanly to **EVERY tower depth `k : ℕ`**,
   expressing `∫_{Ioi 0} e^{α x} M_D^{PX,(k+1)}(e^{-x}) dx` as `((ζ(2σ))⁻¹).re` times the raw
   `M_D^{(k+1)}` Mellin integral minus the exact Möbius-weighted `[0, 2 log d]` boundary collar sum.
2. **Exact Zero-Collar Two-Sided Cancellation (`twoSided_moebius_mellin_collar_cancellation`):**
   Proves over `(-∞, ∞)` that whenever `F(e^{-t})` has two-sided exponential decay `≤ K e^{-|t|/2}`,
   the Möbius transport sum commutes unconditionally with `∫ x : ℝ` (`integral_tsum`) and **cancels the
   collar identically to `0`**: `∫ ℝ e^{α x} G(e^{-x}) dx = ((ζ(2σ))⁻¹).re ∫ ℝ e^{α t} F(e^{-t}) dt`.
3. **All-`k` Geometric `2^{-k} iterErfcR k y` Decay & Adaptive-Depth `k(D)` Gate (`iterErfcR_twoPow_geometric_decay_and_adaptive_depth_gate`):**
   Proves `iterErfcR k y / 2^k ≤ ((2/√π) e / (2 y^2)^k) e^{-y^2}`, `Tendsto → 0` (`y > 1 / √2`),
   and proves that for every `L₁ > 0` there exists adaptive depth `k₀` clearing `RH-GUARD-27`, welded
   into `GRH43a` + `GRH42.2`'s unconditional Siegel gate.
-/

-- ============================================================================
-- SECTION 1: ALL-ORDER ONE-SIDED MELLIN COLLAR IDENTITY (`RH-GUARD-28`)
-- ============================================================================

private lemma abs_moebius_le_one_c (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, le_refl]
  · simp [ArithmeticFunction.moebius, hsq]

private lemma summable_one_div_succ_sq_c :
    Summable (fun d : ℕ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective

private lemma exp_neg_add_two_log_c (t : ℝ) {d : ℕ} :
    Real.exp (-t) / ((d + 1 : ℕ) : ℝ) ^ 2 = Real.exp (-(t + 2 * Real.log ((d + 1 : ℕ) : ℝ))) := by
  have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  rw [neg_add, Real.exp_add, Real.exp_neg (2 * Real.log ((d + 1 : ℕ) : ℝ)),
    show (2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) by norm_num,
    Real.exp_natCast_mul, Real.exp_log hd, div_eq_mul_inv]

private lemma oneSided_moebius_mellin_collar_of_reg {F₀ G₀ : ℝ → ℝ}
    (hF₀ : ExpHalfDecayReg F₀)
    (hrel : ∀ {x : ℝ}, 0 ≤ x →
      G₀ (Real.exp (-x)) = ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        F₀ (Real.exp (-x) / ((d + 1 : ℕ) : ℝ) ^ 2))
    {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_lt : σ < 1) :
    let α := σ - 1 / 2
    Summable (fun d : ℕ => ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
        Real.exp (α * t) * F₀ (Real.exp (-t))) ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (α * x) * G₀ (Real.exp (-x))) =
      ((riemannZeta (2 * (σ : ℂ)))⁻¹).re *
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * F₀ (Real.exp (-t))) -
      ∑' d : ℕ, ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * F₀ (Real.exp (-t)) := by
  intro α
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 / 2 := by dsimp only [α]; linarith
  have h2σ_gt1 : 1 < 2 * σ := by linarith
  have hz2σ := tsum_moebius_div_rpow_eq_inv_zeta_of_one_lt h2σ_gt1
  have hcont0 : Continuous (fun t : ℝ => F₀ (Real.exp (-t))) := hF₀.hcont
  obtain ⟨K, hK, hKb⟩ := hF₀.hbound
  have hraw_int : IntegrableOn (fun t : ℝ => Real.exp (α * t) * F₀ (Real.exp (-t))) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 - α) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul K
    refine hdom.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont0).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (α * t) * |F₀ (Real.exp (-t))|
        ≤ Real.exp (α * t) * (K * Real.exp (-(t / 2))) :=
          mul_le_mul_of_nonneg_left (hKb t (Set.mem_Ioi.mp ht).le) (Real.exp_pos _).le
      _ = K * Real.exp (-(1 / 2 - α) * t) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hcol_bound : ∀ d : ℕ,
      |∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * F₀ (Real.exp (-t))| ≤ K / (1 / 2 - α) := fun d => by
    have hL_nn : 0 ≤ 2 * Real.log ((d + 1 : ℕ) : ℝ) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos d))
    have hIoc_int : IntegrableOn (fun t : ℝ => Real.exp (α * t) * F₀ (Real.exp (-t)))
        (Set.Ioc 0 (2 * Real.log ((d + 1 : ℕ) : ℝ))) := hraw_int.mono_set Set.Ioc_subset_Ioi_self
    have hnorm_le : |∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * F₀ (Real.exp (-t))| ≤
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)), K * Real.exp (-(1 / 2 - α) * t) := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun t : ℝ => Real.exp (α * t) * F₀ (Real.exp (-t)))
        (μ := volume.restrict (Set.Ioc 0 (2 * Real.log ((d + 1 : ℕ) : ℝ))))
      rw [Real.norm_eq_abs] at h1
      have hdom_ioc : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 - α) * t))
          (Set.Ioc 0 (2 * Real.log ((d + 1 : ℕ) : ℝ))) :=
        IntegrableOn.mono_set
          ((integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul K)
          Set.Ioc_subset_Ioi_self
      have hle_pt : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          ‖Real.exp (α * t) * F₀ (Real.exp (-t))‖ ≤ K * Real.exp (-(1 / 2 - α) * t) := fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (α * t) * |F₀ (Real.exp (-t))|
            ≤ Real.exp (α * t) * (K * Real.exp (-(t / 2))) :=
              mul_le_mul_of_nonneg_left (hKb t ht.1.le) (Real.exp_pos _).le
          _ = K * Real.exp (-(1 / 2 - α) * t) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      exact h1.trans (setIntegral_mono_on hIoc_int.norm hdom_ioc measurableSet_Ioc hle_pt)
    have hIoc_le_Ioi : (∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)), K * Real.exp (-(1 / 2 - α) * t)) ≤
        ∫ t in Set.Ioi (0 : ℝ), K * Real.exp (-(1 / 2 - α) * t) := by
      have hdom0 : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 - α) * t)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul K
      have hunion : (∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)), K * Real.exp (-(1 / 2 - α) * t)) +
          (∫ t in Set.Ioi (2 * Real.log ((d + 1 : ℕ) : ℝ)), K * Real.exp (-(1 / 2 - α) * t)) =
          ∫ t in Set.Ioi (0 : ℝ), K * Real.exp (-(1 / 2 - α) * t) := by
        rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hdom0.mono_set Set.Ioc_subset_Ioi_self) (hdom0.mono_set (Set.Ioi_subset_Ioi hL_nn)),
          Set.Ioc_union_Ioi_eq_Ioi hL_nn]
      have hrem_nn : 0 ≤ ∫ t in Set.Ioi (2 * Real.log ((d + 1 : ℕ) : ℝ)), K * Real.exp (-(1 / 2 - α) * t) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg hK (Real.exp_pos _).le
      linarith
    have hval : (∫ t in Set.Ioi (0 : ℝ), K * Real.exp (-(1 / 2 - α) * t)) = K / (1 / 2 - α) := by
      have hne : (1 / 2 - α : ℝ) ≠ 0 := by linarith
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0,
        mul_zero, Real.exp_zero]
      field_simp
    linarith
  have hcol_sum : Summable (fun d : ℕ => ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
        Real.exp (α * t) * F₀ (Real.exp (-t))) := by
    have hdom := (Real.summable_one_div_nat_rpow.mpr h2σ_gt1).comp_injective Nat.succ_injective
    refine Summable.of_norm_bounded (hdom.mul_right (K / (1 / 2 - α))) fun d => ?_
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg hd.le _)]
    calc (|(ArithmeticFunction.moebius (d + 1) : ℝ)| / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
          |∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)), Real.exp (α * t) * F₀ (Real.exp (-t))|
        ≤ (1 / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) * (K / (1 / 2 - α)) :=
          mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one_c _) (Real.rpow_nonneg hd.le _))
            (hcol_bound d) (abs_nonneg _) (by positivity)
      _ = (1 / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) * (K / (1 / 2 - α)) := rfl
  refine ⟨hcol_sum, ?_⟩
  let F : ℕ → ℝ → ℝ := fun d x => Real.exp (α * x) *
    ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
      F₀ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ)))))
  let b : ℕ → ℝ := fun d => K / ((d + 1 : ℕ) : ℝ) ^ 2
  have hb_sum : Summable b := (summable_one_div_succ_sq_c.mul_left K).congr fun d => by dsimp only [b]; ring
  have hpt_bd : ∀ (d : ℕ) {x : ℝ}, 0 ≤ x → ‖F d x‖ ≤ b d * Real.exp (-(1 / 2 - α) * x) := fun d x hx => by
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    have harg_nn : 0 ≤ x + 2 * Real.log ((d + 1 : ℕ) : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast Nat.succ_pos d : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))]
    have hexp_half : Real.exp (α * x) * Real.exp (-((x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2)) =
        Real.exp (-(1 / 2 - α) * x) / ((d + 1 : ℕ) : ℝ) := by
      rw [show -((x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2) = (-x / 2) + (-Real.log ((d + 1 : ℕ) : ℝ)) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hd, div_eq_mul_inv, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    dsimp only [F, b]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_div, abs_of_pos hd]
    calc Real.exp (α * x) * ((|(ArithmeticFunction.moebius (d + 1) : ℝ)| / ((d + 1 : ℕ) : ℝ)) *
          |F₀ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))|)
        ≤ Real.exp (α * x) * ((1 / ((d + 1 : ℕ) : ℝ)) *
            (K * Real.exp (-((x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one_c _) hd.le)
            (hKb _ harg_nn) (abs_nonneg _) (by positivity)) (Real.exp_pos _).le
      _ = (K / ((d + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(1 / 2 - α) * x) := by
          calc Real.exp (α * x) * ((1 / ((d + 1 : ℕ) : ℝ)) *
                (K * Real.exp (-((x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2))))
              = (K / ((d + 1 : ℕ) : ℝ)) *
                  (Real.exp (α * x) * Real.exp (-((x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2))) := by ring
            _ = (K / ((d + 1 : ℕ) : ℝ)) * (Real.exp (-(1 / 2 - α) * x) / ((d + 1 : ℕ) : ℝ)) := by rw [hexp_half]
            _ = (K / ((d + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(1 / 2 - α) * x) := by ring
  have hF_meas : ∀ d : ℕ, AEStronglyMeasurable (F d) (volume.restrict (Set.Ioi 0)) := fun d =>
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (hcont0.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
  have hF_bd : ∀ d : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ‖F d x‖ ≤ b d * Real.exp (-(1 / 2 - α) * x) :=
    fun d => (ae_restrict_mem measurableSet_Ioi).mono fun x hx => hpt_bd d (Set.mem_Ioi.mp hx).le
  have hB_sum_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), Summable (fun d => b d * Real.exp (-(1 / 2 - α) * x)) :=
    Eventually.of_forall fun x => hb_sum.mul_right _
  have hB_int : Integrable (fun x : ℝ => ∑' d : ℕ, b d * Real.exp (-(1 / 2 - α) * x))
      (volume.restrict (Set.Ioi 0)) := by
    rw [show (fun x : ℝ => ∑' d : ℕ, b d * Real.exp (-(1 / 2 - α) * x)) =
        fun x => (∑' d : ℕ, b d) * Real.exp (-(1 / 2 - α) * x) from funext fun x => tsum_mul_right]
    exact (integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul _
  have hF_sum : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), HasSum (fun d => F d x) (∑' d : ℕ, F d x) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      ((hb_sum.mul_right (Real.exp (-(1 / 2 - α) * x))).of_norm_bounded fun d =>
        hpt_bd d (Set.mem_Ioi.mp hx).le).hasSum
  have hhs := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioi 0))
    (F := F) (fun d x => b d * Real.exp (-(1 / 2 - α) * x)) hF_meas hF_bd hB_sum_ae hB_int hF_sum
  have hpx_eq : Set.EqOn (fun x : ℝ => Real.exp (α * x) * G₀ (Real.exp (-x)))
      (fun x : ℝ => ∑' d : ℕ, F d x) (Set.Ioi 0) := fun x hx => by
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hsum_d : Summable (fun d : ℕ => (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        F₀ (Real.exp (-x) / ((d + 1 : ℕ) : ℝ) ^ 2)) := by
      have hdom : Summable (fun d : ℕ => b d * Real.exp (-(1 / 2 - α) * x) / Real.exp (α * x)) :=
        (hb_sum.mul_right (Real.exp (-(1 / 2 - α) * x))).div_const (Real.exp (α * x))
      refine Summable.of_norm_bounded hdom fun d => ?_
      have hpt := hpt_bd d hx0
      dsimp only [F] at hpt
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (α * x)), ← exp_neg_add_two_log_c x] at hpt
      exact (le_div_iff₀' (Real.exp_pos (α * x))).mpr hpt
    dsimp only
    rw [hrel hx0, ← hsum_d.tsum_mul_left]
    refine tsum_congr fun d => ?_
    dsimp only [F]; congr 2; rw [exp_neg_add_two_log_c x]
  rw [setIntegral_congr_fun measurableSet_Ioi hpx_eq, hhs.tsum_eq.symm]
  have hterm_eq : ∀ d : ℕ, (∫ x in Set.Ioi (0 : ℝ), F d x) =
      ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * F₀ (Real.exp (-t))) -
      ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        (∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * F₀ (Real.exp (-t))) := fun d => by
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    set L_d : ℝ := 2 * Real.log ((d + 1 : ℕ) : ℝ)
    have hL_nn : 0 ≤ L_d := mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos d))
    have hpow_eq : (1 / ((d + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α)) =
        1 / ((d + 1 : ℕ) : ℝ) ^ (2 * σ) := by
      have hr1 : ((d + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α)) =
          ((d + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_add hd]; congr 1; dsimp only [α]; ring
      rw [Real.rpow_neg_one, Real.rpow_neg hd.le, Real.rpow_neg hd.le] at hr1
      rw [one_div, one_div, Real.rpow_neg hd.le]
      exact hr1
    have hpull_coeff : (fun x : ℝ => F d x) = fun x : ℝ =>
        ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
          (Real.exp (α * (x + L_d)) * F₀ (Real.exp (-(x + L_d)))) := funext fun x => by
      have hexp_shift : Real.exp (α * x) = Real.exp (α * (x + L_d)) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α)) := by
        have hL : Real.exp (-(α * L_d)) = ((d + 1 : ℕ) : ℝ) ^ (-(2 * α)) := by
          dsimp only [L_d]
          rw [show -(α * (2 * Real.log ((d + 1 : ℕ) : ℝ))) = Real.log ((d + 1 : ℕ) : ℝ) * (-(2 * α)) by ring,
            Real.exp_mul, Real.exp_log hd]
        rw [← hL, ← Real.exp_add]; congr 1; ring
      dsimp only [F, L_d]
      rw [hexp_shift]
      calc (Real.exp (α * (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α))) *
            ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
              F₀ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ)))))
          = (ArithmeticFunction.moebius (d + 1) : ℝ) *
              ((1 / ((d + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α))) *
              (Real.exp (α * (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) *
                F₀ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))) := by ring
        _ = ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
              (Real.exp (α * (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) *
                F₀ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))) := by rw [hpow_eq]; ring
    have hsub_img : (fun x : ℝ => x + L_d) '' Set.Ioi 0 = Set.Ioi L_d := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨x, hx, hx_eq⟩ => by linarith, fun ht => ⟨t - L_d, by linarith, by ring⟩⟩
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => x + L_d) (f' := fun _ => (1 : ℝ))
      (g := fun t : ℝ => Real.exp (α * t) * F₀ (Real.exp (-t)))
      measurableSet_Ioi (fun x _ => ((hasDerivAt_id x).add_const L_d).hasDerivWithinAt)
      (fun _ _ _ _ h => by linarith)
    rw [hsub_img] at himg
    simp only [abs_one, one_smul] at himg
    have hshift_eq : (∫ x in Set.Ioi (0 : ℝ), Real.exp (α * (x + L_d)) * F₀ (Real.exp (-(x + L_d)))) =
        ∫ t in Set.Ioi L_d, Real.exp (α * t) * F₀ (Real.exp (-t)) := himg.symm
    have hsplit : (∫ t in Set.Ioc (0 : ℝ) L_d, Real.exp (α * t) * F₀ (Real.exp (-t))) +
        (∫ t in Set.Ioi L_d, Real.exp (α * t) * F₀ (Real.exp (-t))) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * F₀ (Real.exp (-t)) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hraw_int.mono_set Set.Ioc_subset_Ioi_self) (hraw_int.mono_set (Set.Ioi_subset_Ioi hL_nn)),
        Set.Ioc_union_Ioi_eq_Ioi hL_nn]
    rw [hpull_coeff, integral_const_mul, hshift_eq, show (∫ t in Set.Ioi L_d,
        Real.exp (α * t) * F₀ (Real.exp (-t))) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * F₀ (Real.exp (-t))) -
        ∫ t in Set.Ioc (0 : ℝ) L_d, Real.exp (α * t) * F₀ (Real.exp (-t)) by linarith]
    ring
  rw [tsum_congr hterm_eq]
  have hglob_sum : Summable (fun d : ℕ => ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * F₀ (Real.exp (-t)))) := hz2σ.1.mul_right _
  rw [hglob_sum.tsum_sub hcol_sum, tsum_mul_right, hz2σ.2]
  have h2σc : ((2 * σ : ℝ) : ℂ) = 2 * (σ : ℂ) := by push_cast; rfl
  rw [h2σc]

/-- **All-Order `RH-GUARD-28` One-Sided PrimeEX Mellin Collar Identity (`GRH46.1`):**
    Valid cleanly for **EVERY tower depth `k : ℕ`**, `D ≥ 2`, multiplicative bounded `χZ`, and `σ ∈ (1/2, 1)`. -/
theorem completePrimeExMDTower_oneSided_mellin_collar_identity (k : ℕ) {D : ℕ} (hD2 : 2 ≤ D)
    {χZ : ℤ → ℤ} (h1 : χZ 1 = 1) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) (h wD : ℝ)
    {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_lt : σ < 1) :
    let α := σ - 1 / 2
    Summable (fun d : ℕ => ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
        Real.exp (α * t) * exactFlickerMDTower k D h wD χZ (Real.exp (-t))) ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (α * x) * completePrimeExMDTower k D h wD χZ (Real.exp (-x))) =
      ((riemannZeta (2 * (σ : ℂ)))⁻¹).re *
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * exactFlickerMDTower k D h wD χZ (Real.exp (-t))) -
      ∑' d : ℕ, ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * exactFlickerMDTower k D h wD χZ (Real.exp (-t)) := by
  have hm := completePrimeExMDTower_eq_moebius_tsum k hD2 h1 habs h wD
  exact oneSided_moebius_mellin_collar_of_reg hm.1 (fun {x} hx => hm.2 hx) hσ_lo hσ_lt

-- ============================================================================
-- SECTION 2: TWO-SIDED MELLIN ZERO-COLLAR CANCELLATION (`GRH46.2`)
-- ============================================================================

/-- **Exact Two-Sided Mellin Zero-Collar Cancellation Theorem (`GRH46.2`):**
    Whenever `F(e^{-t})` is continuous with two-sided exponential decay `≤ K e^{-|t|/2}` on `(-∞, ∞)`
    and `G(e^{-x}) = ∑' d, (μ(d+1)/(d+1)) F(e^{-x}/(d+1)^2)` globally on `ℝ`:
    the boundary collar disappears identically (`0`), yielding exact
    `∫ x : ℝ, e^{α x} G(e^{-x}) = ((ζ(2σ))⁻¹).re * ∫ t : ℝ, e^{α t} F(e^{-t})` ∀ `σ ∈ (1/2, 1)`. -/
theorem twoSided_moebius_mellin_collar_cancellation
    (F G : ℝ → ℝ) {K : ℝ} (_hK : 0 ≤ K)
    (hcont : Continuous (fun t : ℝ => F (Real.exp (-t))))
    (hdecay : ∀ t : ℝ, |F (Real.exp (-t))| ≤ K * Real.exp (-|t| / 2))
    (hrel : ∀ x : ℝ, G (Real.exp (-x)) = ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
      F (Real.exp (-x) / ((d + 1 : ℕ) : ℝ) ^ 2))
    {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_lt : σ < 1) :
    let α := σ - 1 / 2
    Integrable (fun t : ℝ => Real.exp (α * t) * F (Real.exp (-t))) ∧
    (∫ x : ℝ, Real.exp (α * x) * G (Real.exp (-x))) =
      ((riemannZeta (2 * (σ : ℂ)))⁻¹).re *
        (∫ t : ℝ, Real.exp (α * t) * F (Real.exp (-t))) := by
  intro α
  have h2σ_gt1 : 1 < 2 * σ := by linarith
  have hz2σ := tsum_moebius_div_rpow_eq_inv_zeta_of_one_lt h2σ_gt1
  let H : ℝ → ℝ := fun t => Real.exp (α * t) * F (Real.exp (-t))
  have hH_cont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont
  have hH_ici : IntegrableOn H (Set.Ici 0) := by
    have hdom : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 - α) * t)) (Set.Ici 0) :=
      IntegrableOn.congr_set_ae
        ((integrableOn_exp_mul_Ioi (by dsimp only [α]; linarith : -(1 / 2 - α) < 0) 0).const_mul K)
        Ioi_ae_eq_Ici.symm
    refine hdom.mono' hH_cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ici).mono fun t ht => ?_)
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (α * t) * |F (Real.exp (-t))|
        ≤ Real.exp (α * t) * (K * Real.exp (-|t| / 2)) :=
          mul_le_mul_of_nonneg_left (hdecay t) (Real.exp_pos _).le
      _ = K * Real.exp (-(1 / 2 - α) * t) := by
          rw [abs_of_nonneg ht0, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hH_iio : IntegrableOn H (Set.Iio 0) := by
    have hpre : (fun x : ℝ => K * Real.exp (-(1 / 2 + α) * x)) =
        (fun t : ℝ => K * Real.exp ((1 / 2 + α) * t)) ∘ Neg.neg := by
      ext x; dsimp only [Function.comp]; congr 2; ring
    have himg : IntegrableOn (fun t : ℝ => K * Real.exp ((1 / 2 + α) * t)) (Set.Iio 0) := by
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      have hset : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by ext x; simp
      rw [hset]
      have hcomp : ((fun t : ℝ => K * Real.exp ((1 / 2 + α) * t)) ∘ Neg.neg) =
          fun x : ℝ => K * Real.exp (-(1 / 2 + α) * x) := hpre.symm
      rw [hcomp]
      exact (integrableOn_exp_mul_Ioi (by dsimp only [α]; linarith : -(1 / 2 + α) < 0) 0).const_mul K
    refine himg.mono' hH_cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Iio).mono fun t ht => ?_)
    have ht0 : t ≤ 0 := (Set.mem_Iio.mp ht).le
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (α * t) * |F (Real.exp (-t))|
        ≤ Real.exp (α * t) * (K * Real.exp (-|t| / 2)) :=
          mul_le_mul_of_nonneg_left (hdecay t) (Real.exp_pos _).le
      _ = K * Real.exp ((1 / 2 + α) * t) := by
          rw [abs_of_nonpos ht0, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hH_int : Integrable H := by
    rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ), integrableOn_union]
    exact ⟨hH_iio, hH_ici⟩
  refine ⟨hH_int, ?_⟩
  let Fd : ℕ → ℝ → ℝ := fun d x => Real.exp (α * x) *
    ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
      F (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ)))))
  have hFd_coeff : ∀ (d : ℕ) (x : ℝ),
      Fd d x = ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        H (x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) := fun d x => by
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    set L_d : ℝ := 2 * Real.log ((d + 1 : ℕ) : ℝ)
    have hpow_eq : (1 / ((d + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α)) =
        1 / ((d + 1 : ℕ) : ℝ) ^ (2 * σ) := by
      have hr1 : ((d + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α)) =
          ((d + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_add hd]; congr 1; dsimp only [α]; ring
      rw [Real.rpow_neg_one, Real.rpow_neg hd.le, Real.rpow_neg hd.le] at hr1
      rw [one_div, one_div, Real.rpow_neg hd.le]
      exact hr1
    have hexp_shift : Real.exp (α * x) = Real.exp (α * (x + L_d)) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α)) := by
      have hL : Real.exp (-(α * L_d)) = ((d + 1 : ℕ) : ℝ) ^ (-(2 * α)) := by
        dsimp only [L_d]
        rw [show -(α * (2 * Real.log ((d + 1 : ℕ) : ℝ))) = Real.log ((d + 1 : ℕ) : ℝ) * (-(2 * α)) by ring,
          Real.exp_mul, Real.exp_log hd]
      rw [← hL, ← Real.exp_add]; congr 1; ring
    dsimp only [Fd, H, L_d]
    rw [hexp_shift]
    calc (Real.exp (α * (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α))) *
          ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
            F (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ)))))
        = (ArithmeticFunction.moebius (d + 1) : ℝ) *
            ((1 / ((d + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α))) *
            (Real.exp (α * (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) *
              F (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))) := by ring
      _ = ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
            (Real.exp (α * (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) *
              F (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))) := by rw [hpow_eq]; ring
  have hFd_int : ∀ d : ℕ, Integrable (Fd d) := fun d => by
    rw [show Fd d = fun x => ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        H (x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) from funext (hFd_coeff d)]
    exact (hH_int.comp_add_right (2 * Real.log ((d + 1 : ℕ) : ℝ))).const_mul _
  have hFd_meas : ∀ d : ℕ, AEStronglyMeasurable (Fd d) volume := fun d => (hFd_int d).aestronglyMeasurable
  have hnorm_sum_real : Summable (fun d : ℕ =>
      (1 / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) * ∫ t : ℝ, ‖H t‖) :=
    ((Real.summable_one_div_nat_rpow.mpr h2σ_gt1).comp_injective Nat.succ_injective).mul_right _
  have htsum_ne_top : (∑' d : ℕ, ∫⁻ x : ℝ, ‖Fd d x‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hnorm_sum_real.tsum_ofReal_ne_top (tsum_le_tsum fun d => ?_)
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hFd_int d)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq_norm : (∫ x : ℝ, ‖Fd d x‖) =
        (|(ArithmeticFunction.moebius (d + 1) : ℝ)| / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) * ∫ t : ℝ, ‖H t‖ := by
      have hfn : (fun x : ℝ => ‖Fd d x‖) = fun x : ℝ =>
          (|(ArithmeticFunction.moebius (d + 1) : ℝ)| / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
            ‖H (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))‖ := funext fun x => by
        rw [hFd_coeff d x, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_nonneg (Real.rpow_nonneg hd.le _), Real.norm_eq_abs]
      rw [hfn, integral_const_mul, integral_add_right_eq_self (fun t => ‖H t‖) (2 * Real.log ((d + 1 : ℕ) : ℝ))]
    rw [heq_norm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_moebius_le_one_c _) (Real.rpow_nonneg hd.le _))
      (integral_nonneg fun _ => norm_nonneg _)
  have hsum_rel : ∀ x : ℝ, Real.exp (α * x) * G (Real.exp (-x)) = ∑' d : ℕ, Fd d x := fun x => by
    have hsum_d : Summable (fun d : ℕ => (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        F (Real.exp (-x) / ((d + 1 : ℕ) : ℝ) ^ 2)) := by
      have hdom : Summable (fun d : ℕ => (K * Real.exp (|x| / 2)) * (1 / ((d + 1 : ℕ) : ℝ) ^ 2)) :=
        summable_one_div_succ_sq_c.mul_left _
      refine Summable.of_norm_bounded hdom fun d => ?_
      have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have hL_nn : 0 ≤ 2 * Real.log ((d + 1 : ℕ) : ℝ) := mul_nonneg (by norm_num) (Real.log_nonneg hd1)
      have htri : -( |x + 2 * Real.log ((d + 1 : ℕ) : ℝ)| / 2) ≤
          |x| / 2 - Real.log ((d + 1 : ℕ) : ℝ) := by
        have h1 : 2 * Real.log ((d + 1 : ℕ) : ℝ) ≤ |x| + |x + 2 * Real.log ((d + 1 : ℕ) : ℝ)| := by
          have h2 : |2 * Real.log ((d + 1 : ℕ) : ℝ)| ≤ |x + 2 * Real.log ((d + 1 : ℕ) : ℝ)| + |-x| :=
            abs_add_le (x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) (-x) |> fun h => by
              simpa [add_assoc] using h
          rw [abs_of_nonneg hL_nn, abs_neg] at h2
          linarith
        linarith
      rw [exp_neg_add_two_log_c x, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hd]
      calc (|(ArithmeticFunction.moebius (d + 1) : ℝ)| / ((d + 1 : ℕ) : ℝ)) *
            |F (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))|
          ≤ (1 / ((d + 1 : ℕ) : ℝ)) * (K * Real.exp (-|x + 2 * Real.log ((d + 1 : ℕ) : ℝ)| / 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one_c _) hd.le)
              (by simpa [neg_div] using hdecay (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) (abs_nonneg _) (by positivity)
        _ ≤ (1 / ((d + 1 : ℕ) : ℝ)) * (K * (Real.exp (|x| / 2) / ((d + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
              calc Real.exp (-|x + 2 * Real.log ((d + 1 : ℕ) : ℝ)| / 2)
                  ≤ Real.exp (|x| / 2 - Real.log ((d + 1 : ℕ) : ℝ)) := by
                    apply Real.exp_le_exp.mpr; linarith
                _ = Real.exp (|x| / 2) / ((d + 1 : ℕ) : ℝ) := by
                    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hd, ← div_eq_mul_inv])
              _hK) (by positivity)
        _ = (K * Real.exp (|x| / 2)) * (1 / ((d + 1 : ℕ) : ℝ) ^ 2) := by ring
    rw [hrel x, ← hsum_d.tsum_mul_left]
    refine tsum_congr fun d => ?_
    dsimp only [Fd]; congr 2; rw [exp_neg_add_two_log_c x]
  rw [show (fun x : ℝ => Real.exp (α * x) * G (Real.exp (-x))) = fun x => ∑' d : ℕ, Fd d x from
      funext hsum_rel,
    MeasureTheory.integral_tsum hFd_meas htsum_ne_top]
  have hterm : ∀ d : ℕ, (∫ x : ℝ, Fd d x) =
      ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) * ∫ t : ℝ, H t := fun d => by
    rw [show Fd d = fun x => ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        H (x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) from funext (hFd_coeff d),
      integral_const_mul, integral_add_right_eq_self H (2 * Real.log ((d + 1 : ℕ) : ℝ))]
  rw [tsum_congr hterm, tsum_mul_right, hz2σ.2]
  have h2σc : ((2 * σ : ℝ) : ℂ) = 2 * (σ : ℂ) := by push_cast; rfl
  rw [h2σc]

-- ============================================================================
-- SECTION 3: GEOMETRIC `iterErfcR k y / 2^k` DECAY & ADAPTIVE DEPTH GATE
-- ============================================================================

/-- **Geometric `2^{-k} iterErfcR k y` Decay & Adaptive-Depth Siegel Gate (`GRH46.3`):**
    1. For EVERY `k : ℕ` and `y > 0`, `iterErfcR k y / 2^k ≤ ((2/√π) e / (2 y^2)^k) e^{-y^2}`;
    2. For EVERY `1 / √2 < y`, the all-`k` `n = 1` threshold converges strictly to `0` (`Tendsto → 0`);
    3. Hence for EVERY `L₁ > 0` and `(2π / y^2)^2 < D`, there exists adaptive depth `k₀` clearing
       `RH-GUARD-27`'s single-term `n = 1` obstruction (`≤ L₁`), paired with `GRH45b`'s unconditional
       Tier-(A) Siegel gate. -/
theorem iterErfcR_twoPow_geometric_decay_and_adaptive_depth_gate :
    (∀ (k : ℕ) {y : ℝ}, 0 < y →
      iterErfcR k y / (2 : ℝ) ^ k ≤
        (((2 / Real.sqrt Real.pi) * Real.exp 1) / (2 * y ^ 2) ^ k) * Real.exp (-(y ^ 2))) ∧
    (∀ {y : ℝ}, 1 / Real.sqrt 2 < y →
      Filter.Tendsto (fun k : ℕ =>
        (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (y * iterErfcR k y / (2 : ℝ) ^ k))
        Filter.atTop (𝓝 0)) ∧
    (∀ {y : ℝ}, 1 / Real.sqrt 2 < y → ∀ {L1 : ℝ}, 0 < L1 →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (y * iterErfcR k y / (2 : ℝ) ^ k) ≤ L1) ∧
    (∀ {D : ℕ} [NeZero D], 2 ≤ D →
      ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
        χ.IsPrimitive → χ.Odd → χ⁻¹ = χ → χ.rootNumber = 1 → IsRealCharLift D χ χZ →
        ∀ {wD : ℝ}, 0 < wD → ∀ (K : ℕ) {σ : ℝ}, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ 1 →
        (∀ j ∈ Finset.range (K + 1),
          0 ≤ exactFlickerMDTower (2 * j) D (epsteinClassNumberH D wD χZ) wD χZ 1) →
        (∀ u ∈ Set.Ioc (0 : ℝ) 1,
          0 ≤ exactFlickerMDTower (2 * K + 1) D (epsteinClassNumberH D wD χZ) wD χZ u) →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) := by
  have hbd : ∀ (k : ℕ) {y : ℝ}, 0 < y →
      iterErfcR k y / (2 : ℝ) ^ k ≤
        (((2 / Real.sqrt Real.pi) * Real.exp 1) / (2 * y ^ 2) ^ k) * Real.exp (-(y ^ 2)) := fun k y hy => by
    have hcore := (iterErfcR_nonneg_cont_exp_bound_and_logStep k).2.2.1 y hy
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hle := div_le_div_of_nonneg_right hcore h2k.le
    calc iterErfcR k y / (2 : ℝ) ^ k
        ≤ (((2 / Real.sqrt Real.pi) * Real.exp 1 / y ^ (2 * k)) * Real.exp (-(y ^ 2))) / (2 : ℝ) ^ k := hle
      _ = (((2 / Real.sqrt Real.pi) * Real.exp 1) / (2 * y ^ 2) ^ k) * Real.exp (-(y ^ 2)) := by
          rw [mul_pow, pow_mul]; ring
  have htend : ∀ {y : ℝ}, 1 / Real.sqrt 2 < y →
      Filter.Tendsto (fun k : ℕ =>
        (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (y * iterErfcR k y / (2 : ℝ) ^ k))
        Filter.atTop (𝓝 0) := by
    intro y hy
    have hy0 : 0 < y := lt_trans (by positivity) hy
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hinv_sq2 : 1 / 2 < y ^ 2 := by
      have h1 : (1 / Real.sqrt 2) ^ 2 < y ^ 2 := pow_lt_pow_left₀ hy (by positivity) (by norm_num)
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
      exact h1
    have h2y2 : 1 < 2 * y ^ 2 := by linarith
    have hr_nn : 0 ≤ (2 * y ^ 2)⁻¹ := by positivity
    have hr_lt1 : (2 * y ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2y2
    have ht0 : Filter.Tendsto (fun k : ℕ => ((2 * y ^ 2)⁻¹) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1
    let M : ℝ := |(riemannZeta 2).re| * (Real.sqrt Real.pi / 2) * y *
      (((2 / Real.sqrt Real.pi) * Real.exp 1) * Real.exp (-(y ^ 2)))
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have htM : Filter.Tendsto (fun k : ℕ => M * ((2 * y ^ 2)⁻¹) ^ k) Filter.atTop (𝓝 0) := by
      simpa using ht0.const_mul M
    refine squeeze_zero_norm ?_ htM
    intro k
    have hnn := (iterErfcR_nonneg_cont_exp_bound_and_logStep k).1 y hy0
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt Real.pi / 2),
      abs_of_nonneg (div_nonneg (mul_nonneg hy0.le hnn) (by positivity))]
    have hsub : y * iterErfcR k y / (2 : ℝ) ^ k ≤
        y * ((((2 / Real.sqrt Real.pi) * Real.exp 1) / (2 * y ^ 2) ^ k) * Real.exp (-(y ^ 2))) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hbd k hy0) hy0.le
    calc |(riemannZeta 2).re| * (Real.sqrt Real.pi / 2) * (y * iterErfcR k y / (2 : ℝ) ^ k)
        ≤ |(riemannZeta 2).re| * (Real.sqrt Real.pi / 2) *
            (y * ((((2 / Real.sqrt Real.pi) * Real.exp 1) / (2 * y ^ 2) ^ k) * Real.exp (-(y ^ 2)))) :=
          mul_le_mul_of_nonneg_left hsub (mul_nonneg (abs_nonneg _) (by positivity))
      _ = M * ((2 * y ^ 2)⁻¹) ^ k := by
          dsimp only [M]; rw [inv_pow, div_eq_mul_inv]; ring
  refine ⟨hbd, htend, fun {y} hy {L1} hL1 => ?_, ?_⟩
  · have hev := (htend hy).eventually (eventually_le_nhds hL1)
    exact Filter.eventually_atTop.mp hev
  · intro D _ hD2 χ χZ hprim hodd hinv hroot hlift wD hwD K σ hσ_lo hσ_lt h1 hpts hnn
    exact (completePrimeEx_allOrder_tower_siegel_gate_and_scope hD2 hprim hodd hinv hroot hlift hwD).1
      K hσ_lo hσ_lt |>.2 h1 hpts hnn

end

#print axioms completePrimeExMDTower_oneSided_mellin_collar_identity
#print axioms twoSided_moebius_mellin_collar_cancellation
#print axioms iterErfcR_twoPow_geometric_decay_and_adaptive_depth_gate

end ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine
