module

public import RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerAndCollarEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine

@[expose] public section

/-!
# `GRH45b` — Iterated Möbius Transport, `RH-GUARD-28` Mellin Collar & All-Order Siegel Gate

Completes `GRH45` atop `CompletePrimeExIteratedTowerEngine` (`GRH45a`):

1. **All-Order Iterated Möbius Square-Transport (`completePrimeExMDTower_eq_moebius_tsum`, `GRH45.3a`):**
   For every tower depth `k : ℕ` and every `x ≥ 0` (`v = e^{-x} ∈ (0, 1]`):
   `completePrimeExMDTower k D h wD χZ (exp(-x)) = ∑_{d ≥ 1} (μ(d)/d) exactFlickerMDTower k D h wD χZ (exp(-x) / d^2)`.
2. **`RH-GUARD-28` Exact One-Sided PrimeEX Mellin Collar Identity (`completePrimeExMD_oneSided_mellin_collar_identity`, `GRH45.3b`):**
   Proves `tsum_moebius_div_rpow_eq_inv_zeta_two_mul` (`∑ μ(d)/d^{2σ} = ((ζ(2σ))⁻¹).re` ∀ `σ > 1/2`),
   and proves for `σ ∈ (1/2, 1)` (`α = σ - 1/2`):
   `∫_{Ioi 0} e^{α x} M_D^{PX}(e^{-x}) dx = ((ζ(2σ))⁻¹).re ∫_{Ioi 0} e^{α t} M_D(e^{-t}) dt - ∑_{d ≥ 1} (μ(d)/d^{2σ}) ∫_{Ioc 0 (2 log d)} e^{α t} M_D(e^{-t}) dt`.
3. **Tier-(A) All-Order Tower Gate & All-`k` Tier-(B) Scope Boundary (`GRH45.4`, `RH-GUARD-27`):**
   Combines `GRH43a` + `GRH42.2` unconditionally across all `K : ℕ`, and proves the all-`k` `n = 1`
   dip threshold `L₁ < (ζ(2)).re (√π / 2) (y · iterErfcR k y / 2^k)`.
-/

-- ============================================================================
-- SECTION 1: LOCAL HELPERS & ALL-ORDER MÖBIUS SQUARE TRANSPORT (`GRH45.3a`)
-- ============================================================================

private lemma abs_moebius_le_one_b (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, le_refl]
  · simp [ArithmeticFunction.moebius, hsq]

private lemma summable_one_div_succ_sq_b :
    Summable (fun d : ℕ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective

private lemma integral_Ioc_div_eq_Ioi_scale_b {g : ℝ → ℝ} {v : ℝ} (hv : 0 < v) :
    (∫ u in Set.Ioc (0 : ℝ) v, g u / u) = ∫ t in Set.Ioi (0 : ℝ), g (v * Real.exp (-t)) := by
  have himg : (fun t : ℝ => v * Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) v := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mul_pos hv (Real.exp_pos _), by nlinarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]⟩
    · rintro ⟨hu0, huv⟩
      refine ⟨-Real.log (u / v), by linarith [Real.log_neg (div_pos hu0 hv) ((div_lt_one hv).mpr huv)],
        by rw [neg_neg, Real.exp_log (div_pos hu0 hv), mul_div_cancel₀ _ hv.ne']⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ => v * Real.exp (-s)) (-(v * Real.exp (-t))) (Set.Ioi 0) t :=
    fun t _ => ((hasDerivAt_neg t).exp.const_mul v).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : Set.InjOn (fun s : ℝ => v * Real.exp (-s)) (Set.Ioi 0) :=
    fun _ _ _ _ ht => by linarith [Real.exp_injective (mul_left_cancel₀ hv.ne' ht)]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hve : 0 < v * Real.exp (-t) := mul_pos hv (Real.exp_pos _)
  rw [abs_neg, abs_of_pos hve, smul_eq_mul, mul_div_cancel₀ _ hve.ne']

private lemma exp_neg_add_two_log_b (t : ℝ) {d : ℕ} :
    Real.exp (-t) / ((d + 1 : ℕ) : ℝ) ^ 2 = Real.exp (-(t + 2 * Real.log ((d + 1 : ℕ) : ℝ))) := by
  have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  rw [neg_add, Real.exp_add, Real.exp_neg (2 * Real.log ((d + 1 : ℕ) : ℝ)),
    show (2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) by norm_num,
    Real.exp_natCast_mul, Real.exp_log hd, div_eq_mul_inv]

private lemma expHalfDecayReg_logIterIntegralStep_b {F : ℝ → ℝ} (hF : ExpHalfDecayReg F) :
    (∀ x : ℝ, logIterIntegralStep F (Real.exp (-x)) = ∫ t in Set.Ioi x, F (Real.exp (-t))) ∧
    ExpHalfDecayReg (logIterIntegralStep F) := by
  have hIoi_eq : ∀ x : ℝ, logIterIntegralStep F (Real.exp (-x)) = ∫ t in Set.Ioi x, F (Real.exp (-t)) := fun x => by
    unfold logIterIntegralStep
    rw [integral_Ioc_div_eq_Ioi_scale_b (Real.exp_pos (-x))]
    have hsub : (fun y : ℝ => x + y) '' Set.Ioi 0 = Set.Ioi x := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨y, hy, hy_eq⟩ => by linarith, fun ht => ⟨t - x, by linarith, by ring⟩⟩
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := fun y : ℝ => x + y) (f' := fun _ => (1 : ℝ))
      (g := fun t : ℝ => F (Real.exp (-t))) measurableSet_Ioi
      (fun y _ => ((hasDerivAt_id y).const_add x).hasDerivWithinAt) (fun _ _ _ _ h => by linarith)
    rw [hsub] at himg
    simp only [abs_one, one_smul] at himg
    have hcongr : (∫ t in Set.Ioi (0 : ℝ), F (Real.exp (-x) * Real.exp (-t))) =
        ∫ y in Set.Ioi (0 : ℝ), F (Real.exp (-(x + y))) :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ => by rw [← Real.exp_add, neg_add]
    exact hcongr.trans himg.symm
  have hIoi_int : ∀ a : ℝ, IntegrableOn (fun t : ℝ => F (Real.exp (-t))) (Set.Ioi a) := fun a => by
    obtain ⟨K, _, hKb⟩ := hF.hbound
    have h0 : IntegrableOn (fun t : ℝ => F (Real.exp (-t))) (Set.Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul K).mono'
        hF.hcont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
          rw [Real.norm_eq_abs, show -(1 / 2 : ℝ) * t = -(t / 2) by ring]
          exact hKb t (Set.mem_Ioi.mp ht).le)
    rcases le_total 0 a with ha0 | ha0
    · exact h0.mono_set (Set.Ioi_subset_Ioi ha0)
    · rw [← Set.Ioc_union_Ioi_eq_Ioi ha0]
      exact (hF.hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).union h0
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => logIterIntegralStep F (Real.exp (-t))) (-F (Real.exp (-x))) x := fun x => by
    rw [show (fun t : ℝ => logIterIntegralStep F (Real.exp (-t))) = fun t => ∫ s in Set.Ioi t, F (Real.exp (-s)) from
      funext hIoi_eq]
    have hsplit : ∀ t : ℝ, (∫ s in Set.Ioi t, F (Real.exp (-s))) =
        (∫ s in Set.Ioi x, F (Real.exp (-s))) - ∫ s in x..t, F (Real.exp (-s)) := fun t => by
      rcases le_total x t with hxt | htx
      · have h1 : (∫ s in Set.Ioc x t, F (Real.exp (-s))) + (∫ s in Set.Ioi t, F (Real.exp (-s))) =
            ∫ s in Set.Ioi x, F (Real.exp (-s)) := by
          rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hF.hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (hIoi_int t),
            Set.Ioc_union_Ioi_eq_Ioi hxt]
        rw [intervalIntegral.integral_of_le hxt]; linarith
      · have h1 : (∫ s in Set.Ioc t x, F (Real.exp (-s))) + (∫ s in Set.Ioi x, F (Real.exp (-s))) =
            ∫ s in Set.Ioi t, F (Real.exp (-s)) := by
          rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hF.hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (hIoi_int x),
            Set.Ioc_union_Ioi_eq_Ioi htx]
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htx]; linarith
    rw [show (fun t : ℝ => ∫ s in Set.Ioi t, F (Real.exp (-s))) =
        fun t : ℝ => (∫ s in Set.Ioi x, F (Real.exp (-s))) - ∫ s in x..t, F (Real.exp (-s)) from funext hsplit]
    have hd_int := intervalIntegral.integral_hasDerivAt_right (hF.hcont.intervalIntegrable x x)
      (hF.hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hF.hcont.continuousAt
    exact ((hasDerivAt_const x _).sub hd_int).congr_deriv (by ring)
  obtain ⟨K, _, hKb⟩ := hF.hbound
  refine ⟨hIoi_eq, continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt, ⟨2 * K, by positivity, fun x hx => ?_⟩⟩
  rw [hIoi_eq x]
  have hnorm := MeasureTheory.norm_integral_le_integral_norm (f := fun t : ℝ => F (Real.exp (-t)))
    (μ := volume.restrict (Set.Ioi x))
  rw [Real.norm_eq_abs] at hnorm
  have hdom : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi x) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) x).const_mul K
  have hle : (∫ t in Set.Ioi x, ‖F (Real.exp (-t))‖) ≤ ∫ t in Set.Ioi x, K * Real.exp (-(1 / 2 : ℝ) * t) :=
    setIntegral_mono_on (hIoi_int x).norm hdom measurableSet_Ioi fun t ht => by
      rw [Real.norm_eq_abs, show -(1 / 2 : ℝ) * t = -(t / 2) by ring]
      exact hKb t (le_trans hx (Set.mem_Ioi.mp ht).le)
  have heval : (∫ t in Set.Ioi x, K * Real.exp (-(1 / 2 : ℝ) * t)) = 2 * K * Real.exp (-(x / 2)) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) x]
    rw [show -(1 / 2 : ℝ) * x = -(x / 2) by ring]; ring
  linarith

/-- **All-Order Iterated Möbius Square-Transport Identity (`GRH45.3a`):**
    For EVERY tower depth `k : ℕ`, `D ≥ 2`, and `x ≥ 0` (`v = e^{-x} ∈ (0, 1]`):
    `completePrimeExMDTower k D h wD χZ (exp(-x)) = ∑' d, (μ(d+1)/(d+1)) * exactFlickerMDTower k D h wD χZ (exp(-x) / (d+1)^2)`,
    and `ExpHalfDecayReg (exactFlickerMDTower k D h wD χZ)` holds. -/
theorem completePrimeExMDTower_eq_moebius_tsum (k : ℕ) {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) (h wD : ℝ) :
    ExpHalfDecayReg (exactFlickerMDTower k D h wD χZ) ∧
    ∀ {x : ℝ}, 0 ≤ x →
      completePrimeExMDTower k D h wD χZ (Real.exp (-x)) =
        ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
          exactFlickerMDTower k D h wD χZ (Real.exp (-x) / ((d + 1 : ℕ) : ℝ) ^ 2) := by
  have hbase_bd := exactFlickerMD_eq_Ioi_integral_and_bound hD2 h1 habs h wD
  have hF0 : ExpHalfDecayReg (exactFlickerMD D h wD χZ) :=
    ⟨continuous_iff_continuousAt.mpr fun x => (hbase_bd.2.1 x).continuousAt, hbase_bd.2.2⟩
  have hraw_reg : ∀ m : ℕ, ExpHalfDecayReg (exactFlickerMDTower m D h wD χZ) := fun m => by
    induction m with
    | zero => exact hF0
    | succ m ih => exact (expHalfDecayReg_logIterIntegralStep_b ih).2
  have hstep : ∀ m : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      completePrimeExMDTower m D h wD χZ (Real.exp (-x)) =
        ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
          exactFlickerMDTower m D h wD χZ (Real.exp (-x) / ((d + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    induction m with
    | zero => intro x _; rfl
    | succ m ih =>
      intro x hx
      obtain ⟨K, hK, hKb⟩ := (hraw_reg m).hbound
      have hreg_step := expHalfDecayReg_logIterIntegralStep_b (hraw_reg m)
      change logIterIntegralStep (completePrimeExMDTower m D h wD χZ) (Real.exp (-x)) = _
      unfold logIterIntegralStep
      rw [integral_Ioc_div_eq_Ioi_scale_b (Real.exp_pos (-x))]
      have hshift_sum : Set.EqOn
          (fun t : ℝ => completePrimeExMDTower m D h wD χZ (Real.exp (-x) * Real.exp (-t)))
          (fun t : ℝ => ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
            exactFlickerMDTower m D h wD χZ (Real.exp (-(x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ)))))
          (Set.Ioi 0) := fun t ht => by
        have hxt : 0 ≤ x + t := by linarith [Set.mem_Ioi.mp ht]
        dsimp only
        rw [← Real.exp_add, show -x + -t = -(x + t) by ring, ih hxt]
        refine tsum_congr fun d => ?_; congr 2
        rw [← exp_neg_add_two_log_b (x + t)]
      rw [setIntegral_congr_fun measurableSet_Ioi hshift_sum]
      let F : ℕ → ℝ → ℝ := fun d t => (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        exactFlickerMDTower m D h wD χZ (Real.exp (-(x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ))))
      let b : ℕ → ℝ := fun d => K / ((d + 1 : ℕ) : ℝ) ^ 2
      have hb_sum : Summable b := (summable_one_div_succ_sq_b.mul_left K).congr fun d => by
        dsimp only [b]; ring
      have hpt_bd : ∀ (d : ℕ) {t : ℝ}, 0 ≤ t → ‖F d t‖ ≤ b d * Real.exp (-(1 / 2 : ℝ) * t) := fun d t ht0 => by
        have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
        have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
        have harg_nn : 0 ≤ x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ) := by linarith [Real.log_nonneg hd1]
        have hexp_half : Real.exp (-((x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2)) ≤
            Real.exp (-(1 / 2 : ℝ) * t) / ((d + 1 : ℕ) : ℝ) := by
          rw [show -((x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2) =
              (-x / 2) + (-(1 / 2 : ℝ) * t) + (-Real.log ((d + 1 : ℕ) : ℝ)) by ring,
            Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hd]
          calc Real.exp (-x / 2) * Real.exp (-(1 / 2 : ℝ) * t) * ((d + 1 : ℕ) : ℝ)⁻¹
              ≤ 1 * Real.exp (-(1 / 2 : ℝ) * t) * ((d + 1 : ℕ) : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le) (by positivity)
            _ = Real.exp (-(1 / 2 : ℝ) * t) / ((d + 1 : ℕ) : ℝ) := by ring
        dsimp only [F, b]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hd]
        calc (|(ArithmeticFunction.moebius (d + 1) : ℝ)| / ((d + 1 : ℕ) : ℝ)) *
              |exactFlickerMDTower m D h wD χZ (Real.exp (-(x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ))))|
            ≤ (1 / ((d + 1 : ℕ) : ℝ)) *
                (K * Real.exp (-((x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2))) :=
              mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one_b _) hd.le)
                (hKb _ harg_nn) (abs_nonneg _) (by positivity)
          _ ≤ (1 / ((d + 1 : ℕ) : ℝ)) * (K * (Real.exp (-(1 / 2 : ℝ) * t) / ((d + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_half hK) (by positivity)
          _ = (K / ((d + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
      have hF_meas : ∀ d : ℕ, AEStronglyMeasurable (F d) (volume.restrict (Set.Ioi 0)) := fun d =>
        (continuous_const.mul ((hraw_reg m).hcont.comp
          ((continuous_const.add continuous_id).add continuous_const))).aestronglyMeasurable
      have hF_bd : ∀ d : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F d t‖ ≤ b d * Real.exp (-(1 / 2 : ℝ) * t) :=
        fun d => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hpt_bd d (Set.mem_Ioi.mp ht).le
      have hB_sum_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), Summable (fun d => b d * Real.exp (-(1 / 2 : ℝ) * t)) :=
        Eventually.of_forall fun t => hb_sum.mul_right _
      have hB_int : Integrable (fun t : ℝ => ∑' d : ℕ, b d * Real.exp (-(1 / 2 : ℝ) * t))
          (volume.restrict (Set.Ioi 0)) := by
        rw [show (fun t : ℝ => ∑' d : ℕ, b d * Real.exp (-(1 / 2 : ℝ) * t)) =
            fun t => (∑' d : ℕ, b d) * Real.exp (-(1 / 2 : ℝ) * t) from funext fun t => tsum_mul_right]
        exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
      have hF_sum : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), HasSum (fun d => F d t) (∑' d : ℕ, F d t) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
          ((hb_sum.mul_right (Real.exp (-(1 / 2 : ℝ) * t))).of_norm_bounded fun d =>
            hpt_bd d (Set.mem_Ioi.mp ht).le).hasSum
      have hhs := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioi 0))
        (F := F) (fun d t => b d * Real.exp (-(1 / 2 : ℝ) * t)) hF_meas hF_bd hB_sum_ae hB_int hF_sum
      rw [hhs.tsum_eq.symm]
      refine tsum_congr fun d => ?_
      dsimp only [F]
      rw [integral_const_mul]
      congr 1
      have hsub_img : (fun t : ℝ => x + 2 * Real.log ((d + 1 : ℕ) : ℝ) + t) '' Set.Ioi 0 =
          Set.Ioi (x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) := by
        ext s; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨t, ht, ht_eq⟩ => by linarith, fun hs => ⟨s - (x + 2 * Real.log ((d + 1 : ℕ) : ℝ)), by linarith, by ring⟩⟩
      have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Set.Ioi (0 : ℝ)) (f := fun t : ℝ => x + 2 * Real.log ((d + 1 : ℕ) : ℝ) + t)
        (f' := fun _ => (1 : ℝ)) (g := fun s : ℝ => exactFlickerMDTower m D h wD χZ (Real.exp (-s)))
        measurableSet_Ioi (fun t _ => ((hasDerivAt_id t).const_add _).hasDerivWithinAt) (fun _ _ _ _ h => by linarith)
      rw [hsub_img] at himg
      simp only [abs_one, one_smul] at himg
      have hshift_eq : (∫ t in Set.Ioi (0 : ℝ), exactFlickerMDTower m D h wD χZ
          (Real.exp (-(x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ))))) =
          ∫ s in Set.Ioi (x + 2 * Real.log ((d + 1 : ℕ) : ℝ)), exactFlickerMDTower m D h wD χZ (Real.exp (-s)) := by
        have hcongr : (∫ t in Set.Ioi (0 : ℝ), exactFlickerMDTower m D h wD χZ
            (Real.exp (-(x + t + 2 * Real.log ((d + 1 : ℕ) : ℝ))))) =
            ∫ t in Set.Ioi (0 : ℝ), exactFlickerMDTower m D h wD χZ
              (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ) + t))) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 2; ring
        exact hcongr.trans himg.symm
      rw [hshift_eq, ← hreg_step.1 (x + 2 * Real.log ((d + 1 : ℕ) : ℝ)), ← exp_neg_add_two_log_b x]
      rfl
  exact ⟨hraw_reg k, hstep k⟩

-- ============================================================================
-- SECTION 2: `RH-GUARD-28` ONE-SIDED MELLIN COLLAR IDENTITY (`GRH45.3b`)
-- ============================================================================

/-- Exact inverse-zeta Dirichlet series identity for arbitrary real `r > 1`:
    `∑' d : ℕ, μ(d + 1) / (d + 1)^r = ((riemannZeta r)⁻¹).re`. -/
theorem tsum_moebius_div_rpow_eq_inv_zeta_of_one_lt {r : ℝ} (hr : 1 < r) :
    Summable (fun d : ℕ => (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ r) ∧
    (∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ r) =
      ((riemannZeta (r : ℂ))⁻¹).re := by
  have hsum_rpow : Summable (fun d : ℕ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ r) :=
    (Real.summable_one_div_nat_rpow.mpr hr).comp_injective Nat.succ_injective
  have hsumR : Summable (fun d : ℕ =>
      (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ r) := by
    refine Summable.of_norm_bounded hsum_rpow fun d => ?_
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hd.le _)]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one_b _) (Real.rpow_nonneg hd.le _)
  refine ⟨hsumR, ?_⟩
  have hsr : 1 < (r : ℂ).re := by simpa using hr
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hsr
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsr] at hmul
  have hL_eq : LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) (r : ℂ) = (riemannZeta (r : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have hts : (fun d : ℕ => LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) (r : ℂ) (d + 1)) =
      fun d : ℕ => (((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ r : ℝ) : ℂ) := by
    ext d
    simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
    have hcp : (((d + 1 : ℕ) : ℂ) ^ (r : ℂ)) = (((((d + 1 : ℕ) : ℝ) ^ r) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow (Nat.cast_nonneg (d + 1)) r).symm
    rw [hcp]; push_cast; rfl
  have hsum0 : Summable (LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) (r : ℂ)) :=
    (summable_nat_add_iff 1).mp (by rw [hts]; exact Complex.summable_ofReal.mpr hsumR)
  have h0 : LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) (r : ℂ) 0 = 0 := by simp [LSeries.term]
  have hL_c : LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) (r : ℂ) =
      ∑' d : ℕ, (((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ r : ℝ) : ℂ) := by
    rw [LSeries, hsum0.tsum_eq_zero_add, h0, zero_add, tsum_congr (fun d => congrFun hts d)]
  have hre_L : (LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) (r : ℂ)).re =
      ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ r := by
    rw [hL_c, Complex.re_tsum (Complex.summable_ofReal.mpr hsumR)]
    exact tsum_congr fun d => Complex.ofReal_re _
  linarith [congrArg Complex.re hL_eq, hre_L]

/-- **`RH-GUARD-28` Exact One-Sided PrimeEX Mellin Collar Identity (`GRH45.3b`):**
    For EVERY `D ≥ 2`, multiplicative bounded `χZ`, and `σ ∈ (1/2, 1)` (`α = σ - 1/2`, `1 < 2σ`):
    `∫_{Ioi 0} e^{α x} M_D^{PX}(e^{-x}) dx = ((ζ(2σ))⁻¹).re ∫_{Ioi 0} e^{α t} M_D(e^{-t}) dt - ∑_{d ≥ 1} (μ(d)/d^{2σ}) ∫_{Ioc 0 (2 log d)} e^{α t} M_D(e^{-t}) dt`. -/
theorem completePrimeExMD_oneSided_mellin_collar_identity {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) (h wD : ℝ)
    {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_lt : σ < 1) :
    let α := σ - 1 / 2
    Summable (fun d : ℕ => ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
        Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (α * x) * completePrimeExMD D h wD χZ (Real.exp (-x))) =
      ((riemannZeta (2 * (σ : ℂ)))⁻¹).re *
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) -
      ∑' d : ℕ, ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)) := by
  intro α
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 / 2 := by dsimp only [α]; linarith
  have h2σ_gt1 : 1 < 2 * σ := by linarith
  have hz2σ := tsum_moebius_div_rpow_eq_inv_zeta_of_one_lt h2σ_gt1
  have hbase_bd := exactFlickerMD_eq_Ioi_integral_and_bound hD2 h1 habs h wD
  have hcont0 : Continuous (fun t : ℝ => exactFlickerMD D h wD χZ (Real.exp (-t))) :=
    continuous_iff_continuousAt.mpr fun t => (hbase_bd.2.1 t).continuousAt
  obtain ⟨K, hK, hKb⟩ := hbase_bd.2.2
  have hraw_int : IntegrableOn (fun t : ℝ => Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)))
      (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 - α) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul K
    refine hdom.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont0).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (α * t) * |exactFlickerMD D h wD χZ (Real.exp (-t))|
        ≤ Real.exp (α * t) * (K * Real.exp (-(t / 2))) :=
          mul_le_mul_of_nonneg_left (hKb t (Set.mem_Ioi.mp ht).le) (Real.exp_pos _).le
      _ = K * Real.exp (-(1 / 2 - α) * t) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hcol_bound : ∀ d : ℕ,
      |∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))| ≤ K / (1 / 2 - α) := fun d => by
    have hL_nn : 0 ≤ 2 * Real.log ((d + 1 : ℕ) : ℝ) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos d))
    have hIoc_int : IntegrableOn (fun t : ℝ => Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)))
        (Set.Ioc 0 (2 * Real.log ((d + 1 : ℕ) : ℝ))) :=
      hraw_int.mono_set Set.Ioc_subset_Ioi_self
    have hnorm_le : |∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))| ≤
        ∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)), K * Real.exp (-(1 / 2 - α) * t) := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun t : ℝ => Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)))
        (μ := volume.restrict (Set.Ioc 0 (2 * Real.log ((d + 1 : ℕ) : ℝ))))
      rw [Real.norm_eq_abs] at h1
      have hdom_ioc : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 - α) * t))
          (Set.Ioc 0 (2 * Real.log ((d + 1 : ℕ) : ℝ))) :=
        IntegrableOn.mono_set
          ((integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul K)
          Set.Ioc_subset_Ioi_self
      have hle_pt : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          ‖Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))‖ ≤ K * Real.exp (-(1 / 2 - α) * t) := fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (α * t) * |exactFlickerMD D h wD χZ (Real.exp (-t))|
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
        Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) := by
    have hdom := (Real.summable_one_div_nat_rpow.mpr h2σ_gt1).comp_injective Nat.succ_injective
    refine Summable.of_norm_bounded (hdom.mul_right (K / (1 / 2 - α))) fun d => ?_
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg hd.le _)]
    calc (|(ArithmeticFunction.moebius (d + 1) : ℝ)| / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
          |∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
              Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))|
        ≤ (1 / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) * (K / (1 / 2 - α)) :=
          mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one_b _) (Real.rpow_nonneg hd.le _))
            (hcol_bound d) (abs_nonneg _) (by positivity)
      _ = (1 / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) * (K / (1 / 2 - α)) := rfl
  refine ⟨hcol_sum, ?_⟩
  let F : ℕ → ℝ → ℝ := fun d x => Real.exp (α * x) *
    ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
      exactFlickerMD D h wD χZ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ)))))
  let b : ℕ → ℝ := fun d => K / ((d + 1 : ℕ) : ℝ) ^ 2
  have hb_sum : Summable b := (summable_one_div_succ_sq_b.mul_left K).congr fun d => by
    dsimp only [b]; ring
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
          |exactFlickerMD D h wD χZ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))|)
        ≤ Real.exp (α * x) * ((1 / ((d + 1 : ℕ) : ℝ)) *
            (K * Real.exp (-((x + 2 * Real.log ((d + 1 : ℕ) : ℝ)) / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one_b _) hd.le)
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
  have hpx_eq : Set.EqOn (fun x : ℝ => Real.exp (α * x) * completePrimeExMD D h wD χZ (Real.exp (-x)))
      (fun x : ℝ => ∑' d : ℕ, F d x) (Set.Ioi 0) := fun x hx => by
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hsum_d : Summable (fun d : ℕ => (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        exactFlickerMD D h wD χZ (Real.exp (-x) / ((d + 1 : ℕ) : ℝ) ^ 2)) := by
      have hdom : Summable (fun d : ℕ => b d * Real.exp (-(1 / 2 - α) * x) / Real.exp (α * x)) :=
        (hb_sum.mul_right (Real.exp (-(1 / 2 - α) * x))).div_const (Real.exp (α * x))
      refine Summable.of_norm_bounded hdom fun d => ?_
      have hpt := hpt_bd d hx0
      dsimp only [F] at hpt
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (α * x)), ← exp_neg_add_two_log_b x] at hpt
      exact (le_div_iff₀' (Real.exp_pos (α * x))).mpr hpt
    dsimp only
    unfold completePrimeExMD
    rw [← hsum_d.tsum_mul_left]
    refine tsum_congr fun d => ?_
    dsimp only [F]; congr 2; rw [exp_neg_add_two_log_b x]
  rw [setIntegral_congr_fun measurableSet_Ioi hpx_eq, hhs.tsum_eq.symm]
  have hterm_eq : ∀ d : ℕ, (∫ x in Set.Ioi (0 : ℝ), F d x) =
      ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) -
      ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
        (∫ t in Set.Ioc (0 : ℝ) (2 * Real.log ((d + 1 : ℕ) : ℝ)),
          Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) := fun d => by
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
          (Real.exp (α * (x + L_d)) * exactFlickerMD D h wD χZ (Real.exp (-(x + L_d)))) := funext fun x => by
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
              exactFlickerMD D h wD χZ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ)))))
          = (ArithmeticFunction.moebius (d + 1) : ℝ) *
              ((1 / ((d + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) ^ (-(2 * α))) *
              (Real.exp (α * (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) *
                exactFlickerMD D h wD χZ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))) := by ring
        _ = ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
              (Real.exp (α * (x + 2 * Real.log ((d + 1 : ℕ) : ℝ))) *
                exactFlickerMD D h wD χZ (Real.exp (-(x + 2 * Real.log ((d + 1 : ℕ) : ℝ))))) := by
            rw [hpow_eq]; ring
    have hsub_img : (fun x : ℝ => x + L_d) '' Set.Ioi 0 = Set.Ioi L_d := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨x, hx, hx_eq⟩ => by linarith, fun ht => ⟨t - L_d, by linarith, by ring⟩⟩
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => x + L_d) (f' := fun _ => (1 : ℝ))
      (g := fun t : ℝ => Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)))
      measurableSet_Ioi (fun x _ => ((hasDerivAt_id x).add_const L_d).hasDerivWithinAt)
      (fun _ _ _ _ h => by linarith)
    rw [hsub_img] at himg
    simp only [abs_one, one_smul] at himg
    have hshift_eq : (∫ x in Set.Ioi (0 : ℝ), Real.exp (α * (x + L_d)) * exactFlickerMD D h wD χZ (Real.exp (-(x + L_d)))) =
        ∫ t in Set.Ioi L_d, Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)) := himg.symm
    have hsplit : (∫ t in Set.Ioc (0 : ℝ) L_d, Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) +
        (∫ t in Set.Ioi L_d, Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hraw_int.mono_set Set.Ioc_subset_Ioi_self) (hraw_int.mono_set (Set.Ioi_subset_Ioi hL_nn)),
        Set.Ioc_union_Ioi_eq_Ioi hL_nn]
    rw [hpull_coeff, integral_const_mul, hshift_eq, show (∫ t in Set.Ioi L_d,
        Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t))) -
        ∫ t in Set.Ioc (0 : ℝ) L_d, Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)) by linarith]
    ring
  rw [tsum_congr hterm_eq]
  have hglob_sum : Summable (fun d : ℕ => ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (2 * σ)) *
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * exactFlickerMD D h wD χZ (Real.exp (-t)))) :=
    hz2σ.1.mul_right _
  rw [hglob_sum.tsum_sub hcol_sum, tsum_mul_right, hz2σ.2]
  have h2σc : ((2 * σ : ℝ) : ℂ) = 2 * (σ : ℂ) := by push_cast; rfl
  rw [h2σc]

-- ============================================================================
-- SECTION 3: TIER-(A) ALL-ORDER SIEGEL GATE & ALL-`k` TIER-(B) `n = 1` SCOPE
-- ============================================================================

/-- **All-Order PrimeEX Siegel Gate (`GRH45.4`, Tier (A) + All-`k` Tier (B) `RH-GUARD-27`):**
    1. **Tier (A):** Unconditionally welds `GRH43a` (`0 < ((ζ(2σ))⁻¹).re` & `(ζ(s)/ζ(2s)) L(s, χ)`),
       `completePrimeExMDTower_eq_exact_series`, and `GRH42.2`'s all-order `M_D^{(2K+2)}` zero-slack
       identity & Siegel gate across ALL odd real primitive `(D, χ, χZ)` and ALL `K : ℕ`.
    2. **Tier (B) (`RH-GUARD-27` All-`k`):** For EVERY `k : ℕ`, `y > 0`, and `(2π / y^2)^2 < D`,
       `L₁ < (ζ(2)).re * (√π / 2) * (y * iterErfcR k y / 2^k)` forces `completePrimeExMDTower k D h wD χZ v0 < 0`
       at `v₀ = (1 / y^2)(2π / √D) ∈ (0, 1)` from `n = 1` alone. -/
theorem completePrimeEx_allOrder_tower_siegel_gate_and_scope {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD) :
    let h_D := epsteinClassNumberH D wD χZ
    (∀ (K : ℕ) {σ : ℝ}, (1 / 2 : ℝ) ≤ σ → σ < 1 →
      ((1 / 2 : ℝ) < σ → 0 < ((riemannZeta (2 * (σ : ℂ)))⁻¹).re) ∧
      (0 < exactFlickerMD D h_D wD χZ 1 →
        (∀ j ∈ Finset.range (K + 1), 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) →
        (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ exactFlickerMDTower (2 * K + 1) D h_D wD χZ u) →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0)) ∧
    (∀ (k : ℕ) {y : ℝ}, 0 < y → (2 * Real.pi / y ^ 2) ^ 2 < (D : ℝ) →
      ∀ L1 : ℝ, L1 < (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (y * iterErfcR k y / (2 : ℝ) ^ k) →
      let v0 : ℝ := (1 / y ^ 2) * (2 * Real.pi / Real.sqrt (D : ℝ))
      let h : ℝ := wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi)
      0 < v0 ∧ v0 < 1 ∧ completePrimeExMDTower k D h wD χZ v0 < 0) := by
  intro h_D
  have hprops := isRealCharLift_props hD2 hlift
  have hqm : QuadMultCharZ χZ := by
    refine ⟨hprops.2.1, fun a b => ?_, fun p _ => ?_⟩
    · have ha := hlift.1 (a : ℤ); have hb := hlift.1 (b : ℤ); have hab := hlift.1 ((a * b : ℕ) : ℤ)
      have hmulZ : (((a * b : ℕ) : ℤ) : ZMod D) = ((a : ℤ) : ZMod D) * ((b : ℤ) : ZMod D) := by push_cast; ring
      exact Int.cast_injective (by rw [hab, hmulZ, map_mul, ← ha, ← hb]; push_cast; rfl)
    · have hab := hprops.2.2.1 (p : ℤ); rw [abs_le] at hab
      have hZ : -1 ≤ χZ (p : ℤ) ∧ χZ (p : ℤ) ≤ 1 := ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
      lia
  have hweld := inv_zeta_two_mul_re_pos_and_siegel_weld hD2 hprim hodd hinv hroot hlift
  have hgate := (exactFlicker_MD2_and_even_tower_siegel_zero_gate hD2 hprim hodd hinv hroot hlift hwD).1
  refine ⟨fun K σ hσ_lo hσ_lt => ⟨fun hgt => (hweld.1 σ hgt).2.2.2,
    fun h1 hpts hnn => hgate K h1 hpts hnn σ hσ_lo hσ_lt⟩, fun k y hy hD_gt L1 hL1_small => ?_⟩
  · intro v0 h
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_le_of_lt (sq_nonneg _) hD_gt
    have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
    have hsqD_gt : 2 * Real.pi / y ^ 2 < Real.sqrt (D : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]; exact hD_gt
    have hv0_pos : 0 < v0 := by dsimp only [v0]; positivity
    have hv0_lt1 : v0 < 1 := by
      dsimp only [v0]
      rw [show (1 / y ^ 2) * (2 * Real.pi / Real.sqrt (D : ℝ)) = (2 * Real.pi / y ^ 2) / Real.sqrt (D : ℝ) by ring,
        div_lt_one hsqD_pos]
      exact hsqD_gt
    refine ⟨hv0_pos, hv0_lt1, ?_⟩
    have hex := completePrimeExMDTower_eq_exact_series k hD2 hprops.2.1 hprops.2.2.1 h wD hv0_pos
    rw [hex.2]
    have hD_nat_pos : 0 < D := by lia
    have halg := scaleInvariant_MD_algebra (L1 := L1) hD_nat_pos hwD (by positivity : (0 : ℝ) < 1 / y ^ 2)
    dsimp only at halg
    have hpref_pos : 0 < wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by positivity
    have hterm_nn : ∀ n : ℕ, 0 ≤ ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v0 * Real.sqrt (D : ℝ)))) := fun n => by
      have hrnn := (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hqm).1 (n + 1) (Nat.succ_pos n)
      exact mul_nonneg (div_nonneg (by exact_mod_cast hrnn) (Real.sqrt_nonneg _))
        ((iterErfcR_nonneg_cont_exp_bound_and_logStep k).1 _ (Real.sqrt_pos.mpr (by positivity)))
    have hn1_le : iterErfcR k y ≤
        ∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v0 * Real.sqrt (D : ℝ)))) := by
      have h0le := Summable.le_tsum hex.1 0 (fun n _ => hterm_nn n)
      have ha0 : 2 * Real.pi * 1 / (v0 * Real.sqrt (D : ℝ)) = y ^ 2 := by
        have h2 := halg.2 0
        rw [show (1 / y ^ 2) * (2 * Real.pi / Real.sqrt (D : ℝ)) = v0 from rfl] at h2
        simpa [one_div_one_div] using h2
      have h0eq : ((completePrimeExEpsteinSum χZ (0 + 1) : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ)) *
          iterErfcR k (Real.sqrt (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / (v0 * Real.sqrt (D : ℝ)))) = iterErfcR k y := by
        rw [zero_add, completePrimeExEpsteinSum_one hqm, Int.cast_one, Nat.cast_one, Real.sqrt_one, div_one, one_mul,
          ha0, Real.sqrt_sq hy.le]
      linarith [h0le, h0eq]
    have hz2 := tsum_moebius_div_sq_eq_inv_zetaTwo
    have hlead_eq : (2 : ℝ) ^ k * (2 * h * ((riemannZeta 2)⁻¹).re) * Real.sqrt v0 =
        (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          ((2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 * (1 / y)) := by
      have hs1 := halg.1
      rw [show (1 / y ^ 2) * (2 * Real.pi / Real.sqrt (D : ℝ)) = v0 from rfl] at hs1
      have hsq_inv : Real.sqrt (1 / y ^ 2) = 1 / y := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hy.le]
      rw [hsq_inv] at hs1
      calc (2 : ℝ) ^ k * (2 * h * ((riemannZeta 2)⁻¹).re) * Real.sqrt v0
          = (2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 * h * Real.sqrt v0) := by ring
        _ = (2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re *
              (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 * (2 / Real.sqrt Real.pi * L1 * (1 / y))) := by rw [hs1]
        _ = (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
              ((2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 * (1 / y)) := by ring
    have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    have hinv_pos : 0 < ((riemannZeta 2)⁻¹).re := hz2.2.2.1
    have hinv_mul : ((riemannZeta 2)⁻¹).re * (riemannZeta 2).re = 1 := hz2.2.2.2
    have hbr_lt : (2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 * (1 / y) <
        iterErfcR k y := by
      have hmul_pos : 0 < (2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * (1 / y) := by positivity
      calc (2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 * (1 / y)
          = ((2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * (1 / y)) * L1 := by ring
        _ < ((2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * (1 / y)) *
              ((riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (y * iterErfcR k y / (2 : ℝ) ^ k)) :=
            mul_lt_mul_of_pos_left hL1_small hmul_pos
        _ = (((riemannZeta 2)⁻¹).re * (riemannZeta 2).re) *
              (((2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2)) *
                (((2 : ℝ) ^ k / (2 : ℝ) ^ k) * ((1 / y) * y))) * iterErfcR k y := by ring
        _ = iterErfcR k y := by
            have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
            rw [hinv_mul]
            field_simp [hsqpi.ne', h2k, hy.ne']
    rw [hlead_eq]
    have hlt := mul_lt_mul_of_pos_left (lt_of_lt_of_le hbr_lt hn1_le) hpref_pos
    linarith [hlt]

end

#print axioms completePrimeExMDTower_eq_moebius_tsum
#print axioms tsum_moebius_div_rpow_eq_inv_zeta_of_one_lt
#print axioms completePrimeExMD_oneSided_mellin_collar_identity
#print axioms completePrimeEx_allOrder_tower_siegel_gate_and_scope

end ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerAndCollarEngine
