module

public import RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
public import RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
public import RiemannHypothesis.Research.PrimeExMonotoneCollarContinuationAndAbelGate

@[expose] public section

/-!
# Scalar Kernel Point-to-Ray Propagation, `J_k(y)` Recurrence & Mirrored Ramified-Inclusion (`GRH50a`)

Formalizes Batch 18 Track T3 results under Native-EFT fidelity (importing the Batch 18 engine
`ScalarKernelGammaAndMlrCrossingEngine`):
1. `scalarKernelF_pointToRay_step_and_allEvenOrder_siegel_weld`:
   - `F_{m+2}(x_D) ≤ 4 F_m(x_D)` propagates to `∀ k ≥ m, ∀ x ≥ x_D, F_{k+2}(x) ≤ 4 F_k(x)`;
   - Normalized ordinary tower monotonicity `M_{o,k}(1)/2^k ≤ M_{o,k+2}(1)/2^{k+2}`;
   - All-even-order `GRH48a` Siegel-zero exclusion weld (`m = 2`).
2. `collarKernelJ_closedForm_recurrence_and_mass_decay`:
   - `J_0(y) = 2 (e^{-y} / √(π y) - F_0(y))`, `J_{k+1}(y) = 2 (J_k(y) - F_{k+1}(y))`,
     `0 < J_k(y)`, and strict normalized decay `J_{k+1}(y)/2^{k+1} < J_k(y)/2^k`.
3. `primeEx_firstNonInert_ramified_inclusion_and_mirrored_abel_identity`:
   - Ramified inclusion `χZ p = 0 → r_D^{PX}(p) = 1`, non-inert Split-Desert below `P`,
     `37 ∣ 85507 ∧ 37 < 61`, mirrored `Model-B` `-1` triangle cap, and Abel factor `(1 - α b^{-s})`.
-/

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence

open MeasureTheory Filter Set Topology
open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
open ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExMonotoneCollarContinuationAndAbelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine

-- ============================================================================
-- SECTION 1: POINT-TO-RAY PROPAGATION & ALL-EVEN-ORDER `GRH48a` SIEGEL WELD
-- ============================================================================

private lemma scalarKernelF_pointToRay_base {m : ℕ} (hm : 1 ≤ m) {xD : ℝ} (hxD : 0 < xD)
    (hcross : scalarKernelF (m + 2) xD ≤ 4 * scalarKernelF m xD) :
    ∀ {x : ℝ}, xD ≤ x → scalarKernelF (m + 2) x ≤ 4 * scalarKernelF m x := fun {x} hx => by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact hcross
  · have hrat := scalarKernelF_ratio_strictAntitone hm hxD hlt
    have hrat_xD : scalarKernelF (m + 2) xD / scalarKernelF m xD ≤ 4 :=
      (div_le_iff₀ (scalarKernelF_pos hxD)).mpr hcross
    have hrat_x : scalarKernelF (m + 2) x / scalarKernelF m x < 4 := lt_of_lt_of_le hrat hrat_xD
    exact (div_lt_iff₀ (scalarKernelF_pos (lt_trans hxD hlt))).mp hrat_x |>.le

private lemma scalarKernelF_pointToRay_step {m : ℕ} (hm : 1 ≤ m) {xD : ℝ} (hxD : 0 < xD)
    (hcross : scalarKernelF (m + 2) xD ≤ 4 * scalarKernelF m xD) :
    ∀ (j : ℕ) {x : ℝ}, xD ≤ x → scalarKernelF (m + j + 2) x ≤ 4 * scalarKernelF (m + j) x := by
  intro j; induction j with
  | zero => exact fun {x} hx => scalarKernelF_pointToRay_base hm hxD hcross hx
  | succ j ih =>
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hxD hx
    rw [show m + (j + 1) + 2 = (m + j + 2) + 1 by ring,
      show m + (j + 1) = (m + j) + 1 by ring,
      scalarKernelF_step hx0.le, scalarKernelF_step hx0.le, ← integral_const_mul]
    refine setIntegral_mono_on (scalarKernelF_integrableOn hx0)
      ((scalarKernelF_integrableOn hx0).const_mul 4) measurableSet_Ioi fun t ht => ?_
    exact ih (le_trans hx (le_mul_of_one_le_right hx0.le (Real.one_le_exp (Set.mem_Ioi.mp ht).le)))

/-- **Point-to-Ray Propagation & All-Even-Order `GRH48a` Siegel-Zero Weld (`GRH50a.2`):** -/
theorem scalarKernelF_pointToRay_step_and_allEvenOrder_siegel_weld :
    (∀ {m : ℕ}, 1 ≤ m → ∀ {xD : ℝ}, 0 < xD →
      scalarKernelF (m + 2) xD ≤ 4 * scalarKernelF m xD →
      ∀ (k : ℕ), m ≤ k → ∀ {x : ℝ}, xD ≤ x →
        scalarKernelF (k + 2) x ≤ 4 * scalarKernelF k x) ∧
    (∀ {m D : ℕ}, 2 ≤ D → ∀ {χZ : ℤ → ℤ},
      QuadMultCharZ χZ → (∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) →
      ∀ {h wD : ℝ}, 0 ≤ wD →
      scalarKernelF (m + 2) (2 * Real.pi / Real.sqrt (D : ℝ)) ≤
        4 * scalarKernelF m (2 * Real.pi / Real.sqrt (D : ℝ)) →
      1 ≤ m → ∀ (k : ℕ), m ≤ k →
        exactFlickerMDTower k D h wD χZ 1 / (2 : ℝ) ^ k ≤
          exactFlickerMDTower (k + 2) D h wD χZ 1 / (2 : ℝ) ^ (k + 2)) ∧
    (∀ {D : ℕ} [NeZero D], 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      χ.IsPrimitive → χ.Odd → χ⁻¹ = χ →
      χ.rootNumber = 1 → IsRealCharLift D χ χZ →
      ∀ {wD : ℝ}, 0 < wD → 0 < (DirichletCharacter.LFunction χ 1).re →
      let h_D := epsteinClassNumberH D wD χZ
      scalarKernelF 4 (2 * Real.pi / Real.sqrt (D : ℝ)) ≤
        4 * scalarKernelF 2 (2 * Real.pi / Real.sqrt (D : ℝ)) →
      0 < exactFlickerMD D h_D wD χZ 1 →
      0 ≤ exactFlickerMDTower 2 D h_D wD χZ 1 →
      (∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) ∧
      (∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0)) := by
  have hray : ∀ {m : ℕ}, 1 ≤ m → ∀ {xD : ℝ}, 0 < xD →
      scalarKernelF (m + 2) xD ≤ 4 * scalarKernelF m xD →
      ∀ (k : ℕ), m ≤ k → ∀ {x : ℝ}, xD ≤ x →
        scalarKernelF (k + 2) x ≤ 4 * scalarKernelF k x := fun {m} hm {xD} hxD hcross k hmk {x} hx => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
    exact scalarKernelF_pointToRay_step hm hxD hcross j hx
  have hmono : ∀ {m D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ},
      QuadMultCharZ χZ → (∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) →
      ∀ {h wD : ℝ}, 0 ≤ wD →
      scalarKernelF (m + 2) (2 * Real.pi / Real.sqrt (D : ℝ)) ≤
        4 * scalarKernelF m (2 * Real.pi / Real.sqrt (D : ℝ)) →
      1 ≤ m → ∀ (k : ℕ), m ≤ k →
        exactFlickerMDTower k D h wD χZ 1 / (2 : ℝ) ^ k ≤
          exactFlickerMDTower (k + 2) D h wD χZ 1 / (2 : ℝ) ^ (k + 2) := by
    intro m D hD2 χZ hχ habs h wD hwD hcross hm k hmk
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
    let xD : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ)
    have hxD : 0 < xD := div_pos (by positivity) (Real.sqrt_pos.mpr hD_pos)
    have hser_k := exactFlickerMDTower_eq_exact_series k hD2 hχ.map_one habs h wD one_pos
    have hser_k2 := exactFlickerMDTower_eq_exact_series (k + 2) hD2 hχ.map_one habs h wD one_pos
    have hsum_cmp :
        (∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          iterErfcR (k + 2) (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (1 * Real.sqrt (D : ℝ))))) /
            (2 : ℝ) ^ (k + 2) ≤
        (∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (1 * Real.sqrt (D : ℝ))))) /
            (2 : ℝ) ^ k := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_right]
      refine Summable.tsum_le_tsum ?_ (hser_k2.1.mul_right _) (hser_k.1.mul_right _)
      intro n
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have harg_eq : 2 * (Real.pi * ((n + 1 : ℕ) : ℝ)) / (1 * Real.sqrt (D : ℝ)) =
          ((n + 1 : ℕ) : ℝ) * xD := by dsimp only [xD]; ring
      have hF_le := hray hm hxD hcross k hmk (le_mul_of_one_le_left hxD.le hn1)
      have hr_nn : 0 ≤ (epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        div_nonneg (by exact_mod_cast (epsteinDivisorSum_global_nonneg_sq_pos_inert_zero hχ).1 (n + 1) (Nat.succ_pos n))
          (Real.sqrt_nonneg _)
      have h2pow : ((2 : ℝ) ^ (k + 2))⁻¹ = ((2 : ℝ) ^ k)⁻¹ * 4⁻¹ := by
        rw [pow_add, mul_inv]; norm_num
      have hF_div : scalarKernelF (k + 2) (((n + 1 : ℕ) : ℝ) * xD) * ((2 : ℝ) ^ (k + 2))⁻¹ ≤
          scalarKernelF k (((n + 1 : ℕ) : ℝ) * xD) * ((2 : ℝ) ^ k)⁻¹ := by
        rw [h2pow, ← mul_assoc]
        calc scalarKernelF (k + 2) (((n + 1 : ℕ) : ℝ) * xD) * ((2 : ℝ) ^ k)⁻¹ * 4⁻¹
            ≤ (4 * scalarKernelF k (((n + 1 : ℕ) : ℝ) * xD)) * ((2 : ℝ) ^ k)⁻¹ * 4⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF_le (by positivity)) (by positivity)
          _ = scalarKernelF k (((n + 1 : ℕ) : ℝ) * xD) * ((2 : ℝ) ^ k)⁻¹ := by ring
      simpa only [scalarKernelF, harg_eq, mul_assoc] using mul_le_mul_of_nonneg_left hF_div hr_nn
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k2_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    have hC_nn : 0 ≤ wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by positivity
    rw [hser_k.2, hser_k2.2, Real.sqrt_one, mul_one, mul_one,
      sub_div, sub_div, mul_div_cancel_left₀ _ h2k_pos.ne', mul_div_cancel_left₀ _ h2k2_pos.ne']
    have hsub := mul_le_mul_of_nonneg_left hsum_cmp hC_nn
    rw [← mul_div_assoc, ← mul_div_assoc] at hsub
    linarith
  refine ⟨hray, hmono, ?_⟩
  intro D _ hD2 χ χZ hprim hodd hinv hroot hlift wD hwD hL1 h_D hcross4 hM0 hM2
  have hprops := isRealCharLift_props hD2 hlift
  have hχ : QuadMultCharZ χZ := ⟨hprops.2.1, hprops.2.2.2.2.2, fun p _ => by
    rcases hlift.2 p with h0 | h1 | hm1
    · exact Or.inr (Or.inr h0)
    · exact Or.inl h1
    · exact Or.inr (Or.inl hm1)⟩
  have habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1 := hprops.2.2.1
  have heven : ∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1 := fun j => by
    induction j with
    | zero =>
      have h0 : exactFlickerMDTower 0 D h_D wD χZ 1 = exactFlickerMD D h_D wD χZ 1 := by
        simp [exactFlickerMDTower, logIterIntegral]
      rw [h0]; exact hM0.le
    | succ j ih =>
      rcases j with _ | j
      · exact hM2
      · have hstep := hmono (h := h_D) hD2 hχ habs hwD.le hcross4 (by norm_num : 1 ≤ 2) (2 * (j + 1)) (by lia)
        have hnext_div : 0 ≤ exactFlickerMDTower (2 * (j + 1) + 2) D h_D wD χZ 1 / (2 : ℝ) ^ (2 * (j + 1) + 2) :=
          le_trans (div_nonneg ih (by positivity)) hstep
        have hnext : 0 ≤ exactFlickerMDTower (2 * (j + 1) + 2) D h_D wD χZ 1 :=
          (div_nonneg_iff.mp hnext_div).elim (fun h => h.1) fun h =>
            absurd h.2 (not_le_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (j + 1) + 2)))
        simpa [Nat.mul_add] using hnext
  obtain ⟨K, hK_red⟩ := (universal_siegel_zero_finite_point_reduction_all_D hD2 hprim hodd hinv hroot hlift hwD hL1).2
  exact ⟨heven, hK_red hM0 (fun j _ => heven j)⟩

-- ============================================================================
-- SECTION 2: COLLAR KERNEL `J_k(y)` CLOSED FORM, RECURRENCE & DECAY
-- ============================================================================

/-- Collar weighting kernel `J_k(y) := ∫_0^∞ e^{t/2} F_k(y e^t) dt` (`y > 0`). -/
noncomputable def collarKernelJ (k : ℕ) (y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (t / 2) * scalarKernelF k (y * Real.exp t)

private lemma integral_u_mul_exp_neg_sq {r : ℝ} :
    (∫ u in Set.Ioi r, u * Real.exp (-(u ^ 2))) = (1 / 2 : ℝ) * Real.exp (-(r ^ 2)) := by
  let F : ℝ → ℝ := fun u => -(1 / 2 : ℝ) * Real.exp (-(u ^ 2))
  have hFd : ∀ u ∈ Set.Ici r, HasDerivAt F (u * Real.exp (-(u ^ 2))) u := fun u _ => by
    have h1 : HasDerivAt (fun z : ℝ => -(z ^ 2)) (-2 * u) u :=
      ((hasDerivAt_neg (u ^ 2)).comp u (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
    exact (h1.exp.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-(u ^ 2))) (Set.Ioi r) := by
    refine ((integrableOn_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp 1)).mono'
      (continuous_id.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |u| ≤ Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2) := by
      calc |u| ≤ 1 + (1 / 2 : ℝ) * u ^ 2 + 1 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
        _ ≤ Real.exp (1 + (1 / 2 : ℝ) * u ^ 2) := Real.add_one_le_exp _
        _ = Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2) := Real.exp_add 1 _
    calc |u| * Real.exp (-(u ^ 2)) ≤ (Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2)) * Real.exp (-(u ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))
    simpa [F] using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hexp_lim
  linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hFd hint hlim,
    show (0 : ℝ) - F r = (1 / 2 : ℝ) * Real.exp (-(r ^ 2)) by dsimp only [F]; ring]

private lemma exp_half_mul_exp_neg_quarter_le {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    Real.exp (t / 2) * Real.exp (-(y / 4) * Real.exp t) ≤ 4 / y := by
  have hlin : (y / 4) * Real.exp t ≤ Real.exp ((y / 4) * Real.exp t) := by
    linarith [Real.add_one_le_exp ((y / 4) * Real.exp t)]
  calc Real.exp (t / 2) * Real.exp (-(y / 4) * Real.exp t)
      ≤ Real.exp t * ((y / 4) * Real.exp t)⁻¹ :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (by rw [neg_mul, Real.exp_neg]; exact inv_anti₀ (by positivity) hlin) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 4 / y := by field_simp [hy.ne', (Real.exp_pos t).ne']

private lemma collarKernelJ_0_eq {y : ℝ} (hy : 0 < y) :
    collarKernelJ 0 y = 2 * (Real.exp (-y) / Real.sqrt (Real.pi * y) - scalarKernelF 0 y) := by
  let T_sub : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ Real.sqrt y * Real.exp (p.1 / 2) < p.2}
  let H : ℝ × ℝ → ℝ := T_sub.indicator (fun p : ℝ × ℝ => Real.exp (p.1 / 2) * Real.exp (-(p.2 ^ 2)))
  let H2 : ℝ → ℝ → ℝ := Function.curry H
  have hT_meas : MeasurableSet T_sub :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt ((Real.continuous_exp.comp (continuous_fst.div_const 2)).const_mul _).measurable
        measurable_snd)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (p.1 / 2) * Real.exp (-(p.2 ^ 2))) T_sub :=
    (Real.continuous_exp.comp (continuous_fst.div_const 2)).continuousOn.mul
      (Real.continuous_exp.comp (continuous_snd.pow 2).neg).continuousOn
  have hg1 : Integrable ((Set.Ioi (0 : ℝ)).indicator fun t : ℝ => (4 / y) * Real.exp (-(y / 4) * t)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (by linarith : -(y / 4) < 0) 0).const_mul (4 / y))
  have hg2 : Integrable ((Set.Ioi (0 : ℝ)).indicator fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) (r := 0))
  have hH_int : Integrable H (volume.prod volume) := by
    refine (hg1.mul_prod hg2).mono ((aestronglyMeasurable_indicator_iff hT_meas).mpr
      (hH_cont.aestronglyMeasurable hT_meas)) (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ T_sub
    · have hp1 : 0 < p.1 := hp.1
      have hp2_sq : y * Real.exp p.1 < p.2 ^ 2 := by
        have hsq := sq_lt_sq' (by linarith [mul_pos (Real.sqrt_pos.mpr hy) (Real.exp_pos (p.1 / 2)), hp.2]) hp.2
        have hl : (Real.sqrt y * Real.exp (p.1 / 2)) ^ 2 = y * Real.exp p.1 := by
          rw [mul_pow, Real.sq_sqrt hy.le, sq, ← Real.exp_add, add_halves]
        linarith
      have hp2 : 0 < p.2 := lt_trans (mul_pos (Real.sqrt_pos.mpr hy) (Real.exp_pos _)) hp.2
      have h1 := exp_half_mul_exp_neg_quarter_le hy hp1.le
      have h2 : Real.exp (-(y / 4) * Real.exp p.1) ≤ Real.exp (-(y / 4) * p.1) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.add_one_le_exp p.1])
      have h3 : Real.exp (-(p.2 ^ 2)) ≤ Real.exp (-(y / 2) * Real.exp p.1) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp (-(y / 2) * Real.exp p.1) =
          Real.exp (-(y / 4) * Real.exp p.1) * Real.exp (-(y / 4) * Real.exp p.1) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [H]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp1, Set.indicator_of_mem hp2,
        Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
        Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (Real.exp_pos _))]
      calc Real.exp (p.1 / 2) * Real.exp (-(p.2 ^ 2))
          ≤ Real.exp (p.1 / 2) * (Real.exp (-(y / 2) * Real.exp p.1) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = (Real.exp (p.1 / 2) * Real.exp (-(y / 4) * Real.exp p.1)) * Real.exp (-(y / 4) * Real.exp p.1) *
              Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by rw [h4]; ring
        _ ≤ (4 / y) * Real.exp (-(y / 4) * p.1) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
    · dsimp only [H]; rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
  have hH2_eq : Function.uncurry H2 = H := by ext ⟨_, _⟩; rfl
  have hswap := MeasureTheory.integral_integral_swap (hH2_eq.symm ▸ hH_int)
  have hlhs_eq : (2 / Real.sqrt Real.pi) * (∫ t : ℝ, ∫ u : ℝ, H2 t u) = collarKernelJ 0 y := by
    have hinner : ∀ t : ℝ, (∫ u : ℝ, H2 t u) =
        (Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (t / 2) * ∫ u in Set.Ioi (Real.sqrt y * Real.exp (t / 2)),
          Real.exp (-(u ^ 2))) t := fun t => by
      by_cases ht : 0 < t
      · have hind : (fun u : ℝ => H2 t u) = (Set.Ioi (Real.sqrt y * Real.exp (t / 2))).indicator
            (fun u : ℝ => Real.exp (t / 2) * Real.exp (-(u ^ 2))) := by
          ext u; by_cases hu : Real.sqrt y * Real.exp (t / 2) < u <;> simp [H2, H, T_sub, ht, hu]
        rw [Set.indicator_of_mem ht, hind, integral_indicator measurableSet_Ioi, integral_const_mul]
      · have hz : ∀ u : ℝ, H2 t u = 0 := fun u => by
          dsimp only [H2, H]; exact Set.indicator_of_notMem (fun (h : (t, u) ∈ T_sub) => ht h.1) _
        rw [Set.indicator_of_notMem ht, integral_congr_ae (Eventually.of_forall hz), integral_zero]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Ioi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    unfold scalarKernelF ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine.iterErfcR
      ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge.erfcR
    rw [sqrt_mul_exp_half hy.le]; ring
  have hrhs_eq : (2 / Real.sqrt Real.pi) * (∫ u : ℝ, ∫ t : ℝ, H2 t u) =
      2 * (Real.exp (-y) / Real.sqrt (Real.pi * y) - scalarKernelF 0 y) := by
    have hinner : ∀ u : ℝ, (∫ t : ℝ, H2 t u) =
        (Set.Ioi (Real.sqrt y)).indicator (fun u => 2 * (u / Real.sqrt y - 1) * Real.exp (-(u ^ 2))) u := fun u => by
      by_cases hu : Real.sqrt y < u
      · have hlog_pos : 0 < 2 * Real.log (u / Real.sqrt y) :=
          mul_pos (by norm_num) (Real.log_pos ((one_lt_div (Real.sqrt_pos.mpr hy)).mpr hu))
        have hind : (fun t : ℝ => H2 t u) = (Set.Ioo (0 : ℝ) (2 * Real.log (u / Real.sqrt y))).indicator
            (fun t : ℝ => Real.exp (t / 2) * Real.exp (-(u ^ 2))) := by
          ext t
          have hiff : Real.sqrt y * Real.exp (t / 2) < u ↔ t < 2 * Real.log (u / Real.sqrt y) := by
            rw [← lt_div_iff₀' (Real.sqrt_pos.mpr hy),
              ← Real.lt_log_iff_exp_lt (div_pos (lt_trans (Real.sqrt_pos.mpr hy) hu) (Real.sqrt_pos.mpr hy))]
            constructor <;> intro h <;> linarith
          by_cases ht0 : 0 < t <;> by_cases ht2 : t < 2 * Real.log (u / Real.sqrt y) <;>
            simp [H2, H, T_sub, ht0, ht2, hiff]
        rw [Set.indicator_of_mem hu, hind, integral_indicator measurableSet_Ioo,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_mul_const,
          ← intervalIntegral.integral_of_le hlog_pos.le]
        have hftc : (∫ t in (0 : ℝ)..(2 * Real.log (u / Real.sqrt y)), Real.exp (t / 2)) =
            2 * (u / Real.sqrt y - 1) := by
          have hd : ∀ t ∈ Set.uIcc 0 (2 * Real.log (u / Real.sqrt y)),
              HasDerivAt (fun z : ℝ => 2 * Real.exp (z / 2)) (Real.exp (t / 2)) t := fun t _ =>
            (((hasDerivAt_id t).div_const 2).exp.const_mul 2).congr_deriv (by simp [id]; ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((Real.continuous_exp.comp (continuous_id.div_const 2)).intervalIntegrable _ _)]
          have hlog_eq : Real.exp (2 * Real.log (u / Real.sqrt y) / 2) = u / Real.sqrt y := by
            rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
              Real.exp_log (div_pos (lt_trans (Real.sqrt_pos.mpr hy) hu) (Real.sqrt_pos.mpr hy))]
          rw [hlog_eq, zero_div, Real.exp_zero]; ring
        rw [hftc]
      · have hz : ∀ t : ℝ, H2 t u = 0 := fun t => by
          dsimp only [H2, H]
          exact Set.indicator_of_notMem (fun (h : (t, u) ∈ T_sub) => by
            have hge : Real.sqrt y ≤ Real.sqrt y * Real.exp (t / 2) :=
              le_mul_of_one_le_right (Real.sqrt_nonneg y) (Real.one_le_exp (by linarith [h.1]))
            exact hu (lt_of_le_of_lt hge h.2)) _
        rw [Set.indicator_of_notMem hu, integral_congr_ae (Eventually.of_forall hz), integral_zero]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Ioi]
    have hsplit_fun : (fun u : ℝ => 2 * (u / Real.sqrt y - 1) * Real.exp (-(u ^ 2))) =
        fun u : ℝ => (2 / Real.sqrt y) * (u * Real.exp (-(u ^ 2))) - 2 * Real.exp (-(u ^ 2)) := by ext u; ring
    have hint1 : IntegrableOn (fun u : ℝ => (2 / Real.sqrt y) * (u * Real.exp (-(u ^ 2)))) (Set.Ioi (Real.sqrt y)) := by
      refine (((integrableOn_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp 1)).const_mul
        (2 / Real.sqrt y)).mono' ((continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
          (continuous_id.pow 2).neg))).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 ≤ u := le_trans (Real.sqrt_nonneg y) (Set.mem_Ioi.mp hu).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : u ≤ Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2) := by
        calc u ≤ 1 + (1 / 2 : ℝ) * u ^ 2 + 1 := by nlinarith [sq_nonneg (u - 1)]
          _ ≤ Real.exp (1 + (1 / 2 : ℝ) * u ^ 2) := Real.add_one_le_exp _
          _ = Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2) := Real.exp_add 1 _
      calc (2 / Real.sqrt y) * (u * Real.exp (-(u ^ 2)))
          ≤ (2 / Real.sqrt y) * ((Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2)) * Real.exp (-(u ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)
        _ = (2 / Real.sqrt y) * (Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
            rw [mul_assoc (Real.exp 1), ← Real.exp_add]; congr 2; ring
    have hint2 : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(u ^ 2))) (Set.Ioi (Real.sqrt y)) := by
      have hbase : IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2))) (Set.Ioi (Real.sqrt y)) := by
        simpa [one_mul] using integrableOn_exp_neg_mul_sq one_pos (r := Real.sqrt y)
      exact hbase.const_mul 2
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => congrFun hsplit_fun u),
      integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      integral_u_mul_exp_neg_sq, Real.sq_sqrt hy.le]
    have hsq_pi_y : Real.sqrt (Real.pi * y) = Real.sqrt Real.pi * Real.sqrt y := Real.sqrt_mul Real.pi_pos.le y
    have hF0 : scalarKernelF 0 y = (2 / Real.sqrt Real.pi) * ∫ u in Set.Ioi (Real.sqrt y), Real.exp (-(u ^ 2)) := rfl
    rw [hsq_pi_y, hF0]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hy).ne']
  linarith [congrArg ((2 / Real.sqrt Real.pi) * ·) hswap]

private lemma collarKernelJ_step_integrableOn {k : ℕ} {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => Real.exp (t / 2) * scalarKernelF k (y * Real.exp t)) (Set.Ioi 0) := by
  have hbd : ∀ t ∈ Set.Ioi (0 : ℝ), ‖Real.exp (t / 2) * scalarKernelF k (y * Real.exp t)‖ ≤
      ((2 / Real.sqrt Real.pi) * Real.exp 1 / (Real.sqrt y) ^ (2 * k)) * ((4 / y) * Real.exp (-(y / 4) * t)) := fun t ht => by
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have hyet : 0 < y * Real.exp t := mul_pos hy (Real.exp_pos t)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (scalarKernelF_nonneg hyet))]
    have hraw := (iterErfcR_nonneg_cont_exp_bound_and_logStep k).2.2.1
      (Real.sqrt (y * Real.exp t)) (Real.sqrt_pos.mpr hyet)
    have hpow_ge : (Real.sqrt y) ^ (2 * k) ≤ (Real.sqrt (y * Real.exp t)) ^ (2 * k) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg y) (Real.sqrt_le_sqrt (le_mul_of_one_le_right hy.le (Real.one_le_exp ht0))) _
    have hsq : (Real.sqrt (y * Real.exp t)) ^ 2 = y * Real.exp t := Real.sq_sqrt hyet.le
    have h1 := exp_half_mul_exp_neg_quarter_le hy ht0
    have h2 : Real.exp (-(y / 4) * Real.exp t) ≤ Real.exp (-(y / 4) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.add_one_le_exp t])
    have h3 : Real.exp (-((Real.sqrt (y * Real.exp t)) ^ 2)) ≤
        Real.exp (-(y / 4) * Real.exp t) * Real.exp (-(y / 4) * Real.exp t) := by
      rw [hsq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos t])
    have hC0 : 0 ≤ (2 / Real.sqrt Real.pi) * Real.exp 1 := by positivity
    calc Real.exp (t / 2) * scalarKernelF k (y * Real.exp t)
        ≤ Real.exp (t / 2) * (((2 / Real.sqrt Real.pi) * Real.exp 1 / (Real.sqrt y) ^ (2 * k)) *
            Real.exp (-((Real.sqrt (y * Real.exp t)) ^ 2))) :=
          mul_le_mul_of_nonneg_left (hraw.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hC0 (pow_pos (Real.sqrt_pos.mpr hy) _) hpow_ge) (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ ≤ ((2 / Real.sqrt Real.pi) * Real.exp 1 / (Real.sqrt y) ^ (2 * k)) *
            ((Real.exp (t / 2) * Real.exp (-(y / 4) * Real.exp t)) * Real.exp (-(y / 4) * Real.exp t)) := by
          have hm := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (t / 2)).le
          nlinarith [div_nonneg hC0 (pow_nonneg (Real.sqrt_nonneg y) (2 * k))]
      _ ≤ ((2 / Real.sqrt Real.pi) * Real.exp 1 / (Real.sqrt y) ^ (2 * k)) * ((4 / y) * Real.exp (-(y / 4) * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) (by positivity)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (t / 2) * scalarKernelF k (y * Real.exp t))
      (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.mul
      (scalarKernelF_continuousOn.comp (continuousOn_const.mul Real.continuous_exp.continuousOn)
        (fun t _ => mul_pos hy (Real.exp_pos t)))).aestronglyMeasurable measurableSet_Ioi
  exact (((integrableOn_exp_mul_Ioi (by linarith : -(y / 4) < 0) 0).const_mul (4 / y)).const_mul _).mono'
    hmeas ((ae_restrict_mem measurableSet_Ioi).mono hbd)

private lemma collarKernelJ_step_recurrence (k : ℕ) {y : ℝ} (hy : 0 < y) :
    collarKernelJ (k + 1) y = 2 * (collarKernelJ k y - scalarKernelF (k + 1) y) := by
  unfold collarKernelJ
  have hrew : (∫ t in Set.Ioi (0 : ℝ), Real.exp (t / 2) * scalarKernelF (k + 1) (y * Real.exp t)) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (t / 2) * scalarKernelF k (y * Real.exp (t + u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [scalarKernelF_step (mul_pos hy (Real.exp_pos t)).le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [Real.exp_add, mul_assoc]
  rw [hrew]
  let f : ℝ → ℝ → ℝ := fun t u => Real.exp (t / 2) * scalarKernelF k (y * Real.exp (t + u))
  let S_prod : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hS_meas : MeasurableSet S_prod := measurableSet_Ioi.prod measurableSet_Ioi
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) S_prod :=
    (Real.continuous_exp.comp (continuous_fst.div_const 2)).continuousOn.mul
      (scalarKernelF_continuousOn.comp
        (continuousOn_const.mul (Real.continuous_exp.comp (continuous_fst.add continuous_snd)).continuousOn)
        (fun _ _ => mul_pos hy (Real.exp_pos _)))
  let C : ℝ := (2 / Real.sqrt Real.pi) * Real.exp 1 / (Real.sqrt y) ^ (2 * k)
  have hC : 0 ≤ C := by positivity
  have hg1 : Integrable ((Set.Ioi (0 : ℝ)).indicator fun t : ℝ => C * (4 / y) * Real.exp (-(y / 4) * t)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (by linarith : -(y / 4) < 0) 0).const_mul (C * (4 / y)))
  have hg2 : Integrable ((Set.Ioi (0 : ℝ)).indicator fun u : ℝ => Real.exp (-(y / 2) * u)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (by linarith : -(y / 2) < 0) 0)
  have hf_int : Integrable (S_prod.indicator (fun p : ℝ × ℝ => f p.1 p.2)) (volume.prod volume) := by
    refine (hg1.mul_prod hg2).mono ((aestronglyMeasurable_indicator_iff hS_meas).mpr
      (hf_cont.aestronglyMeasurable hS_meas)) (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ S_prod
    · have hp1 : 0 < p.1 := Set.mem_Ioi.mp hp.1
      have hp2 : 0 < p.2 := Set.mem_Ioi.mp hp.2
      have hyp : 0 < y * Real.exp (p.1 + p.2) := mul_pos hy (Real.exp_pos _)
      have hraw := (iterErfcR_nonneg_cont_exp_bound_and_logStep k).2.2.1
        (Real.sqrt (y * Real.exp (p.1 + p.2))) (Real.sqrt_pos.mpr hyp)
      have hpow_ge : (Real.sqrt y) ^ (2 * k) ≤ (Real.sqrt (y * Real.exp (p.1 + p.2))) ^ (2 * k) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg y)
          (Real.sqrt_le_sqrt (le_mul_of_one_le_right hy.le (Real.one_le_exp (add_pos hp1 hp2).le))) _
      have hsq : (Real.sqrt (y * Real.exp (p.1 + p.2))) ^ 2 = y * Real.exp (p.1 + p.2) := Real.sq_sqrt hyp.le
      have hab : Real.exp p.1 + Real.exp p.2 ≤ 2 * Real.exp (p.1 + p.2) := by
        rw [Real.exp_add]
        have ha1 : 1 ≤ Real.exp p.1 := Real.one_le_exp hp1.le
        have hb1 : 1 ≤ Real.exp p.2 := Real.one_le_exp hp2.le
        nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1), show 1 ≤ Real.exp p.1 * Real.exp p.2 by nlinarith]
      have hexp_split : Real.exp (-(y * Real.exp (p.1 + p.2))) ≤
          (Real.exp (-(y / 4) * Real.exp p.1) * Real.exp (-(y / 4) * Real.exp p.1)) * Real.exp (-(y / 2) * p.2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.add_one_le_exp p.2])
      have h1 := exp_half_mul_exp_neg_quarter_le hy hp1.le
      have h2 : Real.exp (-(y / 4) * Real.exp p.1) ≤ Real.exp (-(y / 4) * p.1) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.add_one_le_exp p.1])
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (scalarKernelF_nonneg hyp)),
        Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (Real.exp_pos _))]
      calc Real.exp (p.1 / 2) * scalarKernelF k (y * Real.exp (p.1 + p.2))
          ≤ Real.exp (p.1 / 2) * (C * Real.exp (-(y * Real.exp (p.1 + p.2)))) :=
            mul_le_mul_of_nonneg_left (hraw.trans (by
              rw [hsq]
              exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
                (pow_pos (Real.sqrt_pos.mpr hy) _) hpow_ge) (Real.exp_pos _).le)) (Real.exp_pos _).le
        _ ≤ C * ((Real.exp (p.1 / 2) * Real.exp (-(y / 4) * Real.exp p.1)) *
              Real.exp (-(y / 4) * Real.exp p.1) * Real.exp (-(y / 2) * p.2)) := by
            have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split hC) (Real.exp_pos (p.1 / 2)).le
            linarith [show C * ((Real.exp (p.1 / 2) * Real.exp (-(y / 4) * Real.exp p.1)) *
              Real.exp (-(y / 4) * Real.exp p.1) * Real.exp (-(y / 2) * p.2)) =
              Real.exp (p.1 / 2) * (C * ((Real.exp (-(y / 4) * Real.exp p.1) *
              Real.exp (-(y / 4) * Real.exp p.1)) * Real.exp (-(y / 2) * p.2))) by ring]
        _ ≤ C * ((4 / y) * Real.exp (-(y / 4) * p.1) * Real.exp (-(y / 2) * p.2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le) hC
        _ = C * (4 / y) * Real.exp (-(y / 4) * p.1) * Real.exp (-(y / 2) * p.2) := by ring
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
  rw [tonelli_conv_Ioi f hf_cont hf_int]
  have hinner : ∀ s ∈ Set.Ioi (0 : ℝ), (∫ t in Set.Ioc (0 : ℝ) s, f t (s - t)) =
      2 * (Real.exp (s / 2) - 1) * scalarKernelF k (y * Real.exp s) := fun s hs => by
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    have hrew_f : (∫ t in Set.Ioc (0 : ℝ) s, f t (s - t)) =
        scalarKernelF k (y * Real.exp s) * ∫ t in Set.Ioc (0 : ℝ) s, Real.exp (t / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => by
        dsimp only [f]; rw [show t + (s - t) = s by ring, mul_comm]
    have hftc : (∫ t in Set.Ioc (0 : ℝ) s, Real.exp (t / 2)) = 2 * (Real.exp (s / 2) - 1) := by
      rw [← intervalIntegral.integral_of_le hs0.le]
      have hd : ∀ t ∈ Set.uIcc 0 s, HasDerivAt (fun z : ℝ => 2 * Real.exp (z / 2)) (Real.exp (t / 2)) t := fun t _ =>
        (((hasDerivAt_id t).div_const 2).exp.const_mul 2).congr_deriv (by simp [id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_id.div_const 2)).intervalIntegrable _ _)]
      rw [zero_div, Real.exp_zero]; ring
    rw [hrew_f, hftc]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hsplit : (fun s : ℝ => 2 * (Real.exp (s / 2) - 1) * scalarKernelF k (y * Real.exp s)) =
      fun s : ℝ => 2 * (Real.exp (s / 2) * scalarKernelF k (y * Real.exp s)) - 2 * scalarKernelF k (y * Real.exp s) := by
    ext s; ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => congrFun hsplit s),
    integral_sub ((collarKernelJ_step_integrableOn hy).const_mul 2) ((scalarKernelF_integrableOn hy).const_mul 2),
    integral_const_mul, integral_const_mul, ← scalarKernelF_step hy.le]
  ring

private lemma collarKernelJ_pos (k : ℕ) {y : ℝ} (hy : 0 < y) : 0 < collarKernelJ k y := by
  unfold collarKernelJ
  exact setIntegral_Ioi_pos_of_sub (collarKernelJ_step_integrableOn hy)
    (fun t _ => mul_nonneg (Real.exp_pos _).le (scalarKernelF_nonneg (mul_pos hy (Real.exp_pos t))))
    le_rfl zero_lt_one (scalarKernelF_pos (mul_pos hy (Real.exp_pos 1))) fun t ht => by
      have h1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith [ht.1])
      have h2 := scalarKernelF_antitone k (mul_pos hy (Real.exp_pos t))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hy.le)
      calc scalarKernelF k (y * Real.exp 1)
          = 1 * scalarKernelF k (y * Real.exp 1) := (one_mul _).symm
        _ ≤ Real.exp (t / 2) * scalarKernelF k (y * Real.exp t) :=
            mul_le_mul h1 h2 (scalarKernelF_pos (mul_pos hy (Real.exp_pos 1))).le (Real.exp_pos _).le

/-- **Collar Kernel `J_k(y)` Closed Form, Exact Recurrence & Strict Normalized Decay (`GRH50a.3`):** -/
theorem collarKernelJ_closedForm_recurrence_and_mass_decay :
    (∀ {y : ℝ}, 0 < y →
      collarKernelJ 0 y = 2 * (Real.exp (-y) / Real.sqrt (Real.pi * y) - scalarKernelF 0 y)) ∧
    (∀ (k : ℕ) {y : ℝ}, 0 < y →
      collarKernelJ (k + 1) y = 2 * (collarKernelJ k y - scalarKernelF (k + 1) y)) ∧
    (∀ (k : ℕ) {y : ℝ}, 0 < y →
      0 < collarKernelJ k y ∧
      collarKernelJ (k + 1) y / (2 : ℝ) ^ (k + 1) < collarKernelJ k y / (2 : ℝ) ^ k) := by
  refine ⟨fun hy => collarKernelJ_0_eq hy, fun k y hy => collarKernelJ_step_recurrence k hy, fun k y hy => ?_⟩
  refine ⟨collarKernelJ_pos k hy, ?_⟩
  have hrec := collarKernelJ_step_recurrence k hy
  have hF_pos : 0 < scalarKernelF (k + 1) y := scalarKernelF_pos hy
  have hlt : collarKernelJ (k + 1) y < 2 * collarKernelJ k y := by linarith
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  rw [pow_succ']
  calc collarKernelJ (k + 1) y / (2 * (2 : ℝ) ^ k)
      < (2 * collarKernelJ k y) / (2 * (2 : ℝ) ^ k) := div_lt_div_of_pos_right hlt (by positivity)
    _ = collarKernelJ k y / (2 : ℝ) ^ k := mul_div_mul_left _ _ (by norm_num)

-- ============================================================================
-- SECTION 3: RAMIFIED INCLUSION & MIRRORED / ABEL DEHYDRATION (`GRH50a.4`)
-- ============================================================================

/-- **Ramified-Prime First Non-Inert Inclusion, `D = 85,507` Calibration, Mirrored `Model-B` `-1`
    & Exact Abel Dehydration Scaling (`GRH50a.4`):** -/
theorem primeEx_firstNonInert_ramified_inclusion_and_mirrored_abel_identity :
    (∀ {χZ : ℤ → ℤ}, QuadMultCharZ χZ → ∀ {p : ℕ}, Nat.Prime p →
      χZ (p : ℤ) = 0 →
      completePrimeExEpsteinSum χZ p = 1 ∧ 0 < completePrimeExEpsteinSum χZ p) ∧
    (∀ {χZ : ℤ → ℤ}, QuadMultCharZ χZ → ∀ P : ℕ,
      (∀ q : ℕ, Nat.Prime q → q < P → χZ (q : ℤ) = -1) →
      ∀ n : ℕ, 1 < n → n < P → completePrimeExEpsteinSum χZ n = 0) ∧
    (37 ∣ 85507 ∧ 37 < 61) ∧
    (∀ (χZ : ℤ → ℤ) (ind : ℕ → ℝ) (n : ℕ),
      2 * ((χZ (n : ℤ) : ℝ) * ind n) = (χZ (n : ℤ) : ℝ) + (χZ (n : ℤ) : ℝ) * (2 * ind n - 1)) ∧
    (∀ (S : Finset ℕ) (a b : ℕ → ℝ),
      |∑ n ∈ S, (a n + b n)| ≤ |∑ n ∈ S, a n| + |∑ n ∈ S, b n|) ∧
    (∀ (A : ℝ → ℝ) (α b s : ℝ),
      1 ≤ b → 0 < s → (∀ u : ℝ, u < 1 → A u = 0) →
      IntegrableOn (fun t : ℝ => A t * t ^ (-s - 1)) (Set.Ioi 1) →
      IntegrableOn (fun t : ℝ => (A t - α * A (t / b)) * t ^ (-s - 1)) (Set.Ioi 1) ∧
      (∫ t in Set.Ioi (1 : ℝ), (A t - α * A (t / b)) * t ^ (-s - 1)) =
        (1 - α * b ^ (-s)) * ∫ t in Set.Ioi (1 : ℝ), A t * t ^ (-s - 1)) := by
  refine ⟨?_, ?_, by norm_num, fun χZ ind n => by ring, fun S a b => ?_, ?_⟩
  · intro χZ hχ p hp hram
    have hpow := (completePrimeExEpsteinSum_primePow hχ hp le_rfl).2.2.2 hram
    simp only [pow_one, ↓reduceIte] at hpow
    exact ⟨hpow, by linarith⟩
  · intro χZ hχ P hP n hn1 hnP
    exact (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).2.2.2 P hP n hn1 hnP
  · rw [Finset.sum_add_distrib]; exact abs_add_le _ _
  · intro A α b s hb1 hs hA0 hint
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
    have hf_sub : (fun t : ℝ => A (t / b) * t ^ (-s - 1)) =
        fun t : ℝ => (b ^ (-s - 1)) * (A (t / b) * (t / b) ^ (-s - 1)) := by
      ext t
      by_cases ht : 0 ≤ t
      · have hmul : (t / b) ^ (-s - 1) = t ^ (-s - 1) * (b ^ (-s - 1))⁻¹ := by
          rw [div_eq_mul_inv, Real.mul_rpow ht (inv_nonneg.mpr hb_pos.le), Real.inv_rpow hb_pos.le]
        rw [hmul]; field_simp [(Real.rpow_pos_of_pos hb_pos _).ne']
      · have htb : t / b < 1 := (div_lt_one hb_pos).mpr (by linarith [lt_of_not_ge ht, hb1])
        rw [hA0 (t / b) htb]
        simp
    have hIoi_b_int : IntegrableOn (fun t : ℝ => A (t / b) * t ^ (-s - 1)) (Set.Ioi b) := by
      have himg_eq : (fun u : ℝ => b * u) '' Set.Ioi 1 = Set.Ioi b := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi]
        refine ⟨fun ⟨u, hu, he⟩ => he ▸ by nlinarith, fun ht => ⟨t / b, (one_lt_div hb_pos).mpr ht, mul_div_cancel₀ t hb_pos.ne'⟩⟩
      have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_Ioi (a := (1 : ℝ)))
        (fun u _ => (((hasDerivAt_id u).const_mul b).congr_deriv (by ring)).hasDerivWithinAt)
        (fun _ _ _ _ hxy => mul_left_cancel₀ hb_pos.ne' hxy)
        (fun t : ℝ => A (t / b) * t ^ (-s - 1))
      dsimp only [id] at hiff
      rw [himg_eq] at hiff
      refine hiff.mpr ?_
      have hcongr : EqOn (fun u : ℝ => |b| • (A ((b * u) / b) * (b * u) ^ (-s - 1)))
          (fun u : ℝ => (b * b ^ (-s - 1)) * (A u * u ^ (-s - 1))) (Set.Ioi 1) := fun u hu => by
        dsimp only
        have hu1 : 0 < u := lt_trans zero_lt_one (Set.mem_Ioi.mp hu)
        rw [smul_eq_mul, abs_of_pos hb_pos, mul_div_cancel_left₀ u hb_pos.ne',
          Real.mul_rpow hb_pos.le hu1.le]; ring
      exact IntegrableOn.congr_fun_ae (hint.const_mul (b * b ^ (-s - 1)))
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hcongr hu).symm)
    have hIoc_zero : IntegrableOn (fun t : ℝ => A (t / b) * t ^ (-s - 1)) (Set.Ioc 1 b) ∧
        (∫ t in Set.Ioc (1 : ℝ) b, A (t / b) * t ^ (-s - 1)) = 0 := by
      have hae : (fun t : ℝ => A (t / b) * t ^ (-s - 1)) =ᵐ[volume.restrict (Set.Ioc (1 : ℝ) b)] (fun _ => (0 : ℝ)) := by
        have hne_b : ∀ᵐ t ∂(volume.restrict (Set.Ioc (1 : ℝ) b)), t ≠ b := by
          rw [ae_iff]
          have hset : {t : ℝ | ¬t ≠ b} = {b} := by ext t; simp
          rw [hset, Measure.restrict_apply (MeasurableSet.singleton b)]
          exact measure_mono_null Set.inter_subset_left Real.volume_singleton
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_b] with t ht hne
        have hlt : t / b < 1 := (div_lt_one hb_pos).mpr (lt_of_le_of_ne ht.2 hne)
        rw [hA0 (t / b) hlt, zero_mul]
      exact ⟨integrableOn_zero.congr_fun_ae hae.symm, by rw [integral_congr_ae hae, integral_zero]⟩
    have hIoi1_int : IntegrableOn (fun t : ℝ => A (t / b) * t ^ (-s - 1)) (Set.Ioi 1) := by
      have hunion : Set.Ioc (1 : ℝ) b ∪ Set.Ioi b = Set.Ioi 1 := Set.Ioc_union_Ioi_eq_Ioi hb1
      rw [← hunion]; exact hIoc_zero.1.union hIoi_b_int
    have hcomb_int : IntegrableOn (fun t : ℝ => (A t - α * A (t / b)) * t ^ (-s - 1)) (Set.Ioi 1) := by
      have hrew : (fun t : ℝ => (A t - α * A (t / b)) * t ^ (-s - 1)) =
          fun t : ℝ => A t * t ^ (-s - 1) - α * (A (t / b) * t ^ (-s - 1)) := by ext t; ring
      exact hrew ▸ hint.sub (hIoi1_int.const_mul α)
    refine ⟨hcomb_int, ?_⟩
    have heval_b : (∫ t in Set.Ioi b, A (t / b) * t ^ (-s - 1)) =
        b ^ (-s) * ∫ u in Set.Ioi (1 : ℝ), A u * u ^ (-s - 1) := by
      have himg_eq : (fun u : ℝ => b * u) '' Set.Ioi 1 = Set.Ioi b := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi]
        refine ⟨fun ⟨u, hu, he⟩ => he ▸ by nlinarith, fun ht => ⟨t / b, (one_lt_div hb_pos).mpr ht, mul_div_cancel₀ t hb_pos.ne'⟩⟩
      have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (1 : ℝ)))
        (fun u _ => (((hasDerivAt_id u).const_mul b).congr_deriv (by ring)).hasDerivWithinAt)
        (fun _ _ _ _ hxy => mul_left_cancel₀ hb_pos.ne' hxy)
        (g := fun t : ℝ => A (t / b) * t ^ (-s - 1))
      dsimp only [id] at himg
      rw [himg_eq] at himg
      have hcongr : (∫ u in Set.Ioi (1 : ℝ), |b| • (A ((b * u) / b) * (b * u) ^ (-s - 1))) =
          (b * b ^ (-s - 1)) * ∫ u in Set.Ioi (1 : ℝ), A u * u ^ (-s - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu1 : 0 < u := lt_trans zero_lt_one (Set.mem_Ioi.mp hu)
        rw [smul_eq_mul, abs_of_pos hb_pos, mul_div_cancel_left₀ u hb_pos.ne',
          Real.mul_rpow hb_pos.le hu1.le]; ring
      have hpow_b : b * b ^ (-s - 1) = b ^ (-s) := by
        calc b * b ^ (-s - 1) = b ^ (1 : ℝ) * b ^ (-s - 1) := by rw [Real.rpow_one]
          _ = b ^ (1 + (-s - 1)) := (Real.rpow_add hb_pos 1 (-s - 1)).symm
          _ = b ^ (-s) := by ring_nf
      rw [himg, hcongr, hpow_b]
    have hIoi1_eval : (∫ t in Set.Ioi (1 : ℝ), A (t / b) * t ^ (-s - 1)) =
        b ^ (-s) * ∫ u in Set.Ioi (1 : ℝ), A u * u ^ (-s - 1) := by
      have hdisj : Disjoint (Set.Ioc (1 : ℝ) b) (Set.Ioi b) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      have hunion : Set.Ioc (1 : ℝ) b ∪ Set.Ioi b = Set.Ioi 1 := Set.Ioc_union_Ioi_eq_Ioi hb1
      conv_lhs => rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hIoc_zero.1 hIoi_b_int]
      rw [hIoc_zero.2, zero_add, heval_b]
    have hrew : (fun t : ℝ => (A t - α * A (t / b)) * t ^ (-s - 1)) =
        fun t : ℝ => A t * t ^ (-s - 1) - α * (A (t / b) * t ^ (-s - 1)) := by ext t; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => congrFun hrew t),
      integral_sub hint (hIoi1_int.const_mul α), integral_const_mul, hIoi1_eval]
    ring

#print axioms scalarKernelF_pointToRay_step_and_allEvenOrder_siegel_weld
#print axioms collarKernelJ_closedForm_recurrence_and_mass_decay
#print axioms primeEx_firstNonInert_ramified_inclusion_and_mirrored_abel_identity

end ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence
