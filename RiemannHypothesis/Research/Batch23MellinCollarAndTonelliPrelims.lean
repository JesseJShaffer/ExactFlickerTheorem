module

public import RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine
public import RiemannHypothesis.Research.WaveZeroPvenDipoleAndWheelBackboneEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Batch23MellinCollarAndTonelliPrelims

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthStirlingAndKernelPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine

@[expose] public section

/-!
# `GRH60c` Prelims — Batch 21–23 Mellin Collar Kernels, Zeta Monotonicity & Split-`t` Tonelli Helpers

Companion prelims module (`< 650`L) supporting `Batch23AllDepthMellinCollarAndDipoleEngine`:
1. Finite Pven wheel & `riemannZeta` real-axis series helpers (`finset_prod_lt_prod_of_nonempty`, `zeta_real_eq_tsum`);
2. Inverse-kernel bounds `normScalarF_le_inv_twoPow` and `oneSidedCollarInt_nonneg_and_le_inv`;
3. Integer-shift periodicity `periodic_add_mul_int`;
4. Split-`t = exp(δ T)` super-polynomial tail decay (`splitTonelli_exp_superpoly_tendsto`) and `k + 1`
   adaptive debit upper bound (`adaptiveDebit_succ_upper`).
-/

/-- Finite Pven wheel pole multiplier `P_W(s) = ∏_{p ∈ W} (1 - p^{-s})`. -/
noncomputable def wheelPoleMult (W : Finset ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ W, (1 - (p : ℝ) ^ (-s))

/-- Complete PrimeEX pole multiplier `P_{PX}(s) = ((riemannZeta (s : ℂ))⁻¹).re`. -/
noncomputable def primeExPoleMult (s : ℝ) : ℝ :=
  ((riemannZeta (s : ℂ))⁻¹).re

/-- Euler collar pole coefficient `c_σ(P) = (P(2σ) - P(2)) / ((1 - σ) * P(2))`. -/
noncomputable def collarPoleCoeff (P2 P2sig σ : ℝ) : ℝ :=
  (P2sig - P2) / ((1 - σ) * P2)

/-- Normalized Mellin collar tower
    `T_{A,k}(α) = (√(π x) / (2 L P(2))) * ∑_{n ≥ 1} (a(n) / √n) * I_k(α, n x)`. -/
noncomputable def normCollarTower (k : ℕ) (x L P2 : ℝ) (a : ℕ → ℝ) (α : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * x) / (2 * L * P2)) *
    ∑' n : ℕ, (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      oneSidedCollarInt k α (((n + 1 : ℕ) : ℝ) * x)

/-- Reindexed normalized one-sided collar
    `C_{A,k}(σ) = c_σ - (P(2σ) / P(2)) * T_{o,k}(σ - 1/2) + T_{A,k}(σ - 1/2)`. -/
noncomputable def reindexedNormCollar (k : ℕ) (x L P2 P2sig σ : ℝ) (a_o a_A : ℕ → ℝ) : ℝ :=
  collarPoleCoeff P2 P2sig σ -
    (P2sig / P2) * normCollarTower k x L 1 a_o (σ - 1 / 2) +
    normCollarTower k x L P2 a_A (σ - 1 / 2)

/-- Batch 23 geometric collar constant `K_A = √π * ζ(3/2)^2 / (4 √x L P(2))`. -/
noncomputable def collarEnvelopeK (x L P2 : ℝ) : ℝ :=
  Real.sqrt Real.pi * ((riemannZeta (3 / 2 : ℂ)).re) ^ 2 / (4 * Real.sqrt x * L * P2)

/-- Batch 21 Tonelli split cutoff `t_split = exp(δ T)`. -/
noncomputable def splitTonelliTime (δ T : ℝ) : ℝ :=
  Real.exp (δ * T)

/-- Adaptive integration depth `k = ⌈c log D⌉`. -/
noncomputable def adaptiveDepthK (c : ℝ) (D : ℕ) : ℕ :=
  Nat.ceil (c * Real.log (D : ℝ))

lemma finset_prod_lt_prod_of_nonempty {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 < f x) (hfg : ∀ x ∈ s, f x < g x) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty =>
    rcases hs with ⟨x, hx⟩
    simp at hx
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have ha_lt : f a < g a := hfg a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using ha_lt
    · have ih' := ih hs' (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
      have hprod_pos : 0 < ∏ x ∈ s, f x :=
        Finset.prod_pos fun x hx => hf x (Finset.mem_insert_of_mem hx)
      calc (f a) * ∏ x ∈ s, f x < (g a) * ∏ x ∈ s, f x :=
            mul_lt_mul_of_pos_right ha_lt hprod_pos
        _ < (g a) * ∏ x ∈ s, g x :=
            mul_lt_mul_of_pos_left ih' (lt_trans ha_pos ha_lt)

lemma summable_one_div_succ_rpow {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-r)) := by
  refine ((Real.summable_nat_rpow_inv.mpr hr).comp_injective Nat.succ_injective).congr fun n => ?_
  rw [Function.comp_apply, Real.rpow_neg (by positivity)]

lemma zeta_real_eq_tsum {r : ℝ} (hr : 1 < r) :
    riemannZeta (r : ℂ) = ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-r) : ℝ) : ℂ) ∧
    1 < ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-r) ∧
    ((riemannZeta (r : ℂ))⁻¹).re = (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-r))⁻¹ := by
  have hsr : 1 < (r : ℂ).re := by simpa using hr
  have hsumR := summable_one_div_succ_rpow hr
  set ζr : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-r)
  have hζr_gt1 : 1 < ζr := by
    have hsum2 : ∑ n ∈ ({0, 1} : Finset ℕ), ((n + 1 : ℕ) : ℝ) ^ (-r) ≤ ζr :=
      hsumR.sum_le_tsum {0, 1} (fun _ _ => by positivity)
    have h01 : ∑ n ∈ ({0, 1} : Finset ℕ), ((n + 1 : ℕ) : ℝ) ^ (-r) = 1 + (2 : ℝ) ^ (-r) := by
      rw [Finset.sum_pair (by norm_num)]
      norm_num
    have hrp : 0 < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hζ_eq : riemannZeta (r : ℂ) = (ζr : ℂ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsr, LSeries]
    have hts : (fun d : ℕ => LSeries.term (fun k => ((ArithmeticFunction.zeta k : ℕ) : ℂ)) (r : ℂ) (d + 1)) =
        fun d : ℕ => ((((d + 1 : ℕ) : ℝ) ^ (-r) : ℝ) : ℂ) := by
      ext d
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one]
      have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hcp : (((d + 1 : ℕ) : ℂ) ^ (r : ℂ)) = (((((d + 1 : ℕ) : ℝ) ^ r) : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow hd_pos.le r).symm
      rw [hcp, ← Complex.ofReal_one, ← Complex.ofReal_div, one_div, ← Real.rpow_neg hd_pos.le]
    have hsum0 : Summable (LSeries.term (fun k => ((ArithmeticFunction.zeta k : ℕ) : ℂ)) (r : ℂ)) :=
      (summable_nat_add_iff 1).mp (by rw [hts]; exact Complex.summable_ofReal.mpr hsumR)
    have h0 : LSeries.term (fun k => ((ArithmeticFunction.zeta k : ℕ) : ℂ)) (r : ℂ) 0 = 0 := by
      simp [LSeries.term]
    rw [hsum0.tsum_eq_zero_add, h0, zero_add, tsum_congr (fun d => congrFun hts d)]
    dsimp only [ζr]
    exact Eq.symm (Complex.ofReal_tsum (fun d : ℕ => ((d + 1 : ℕ) : ℝ) ^ (-r)))
  have hinv_re : ((riemannZeta (r : ℂ))⁻¹).re = ζr⁻¹ := by
    rw [hζ_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact ⟨hζ_eq, hζr_gt1, hinv_re⟩

private lemma integral_u_mul_exp_neg_sq_loc {r : ℝ} :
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

lemma normScalarF_le_inv_twoPow (j : ℕ) {y : ℝ} (hy : 0 < y) :
    normScalarF j y ≤ 1 / ((2 : ℝ) ^ (j + 1) * y) := by
  induction j generalizing y with
  | zero =>
    unfold normScalarF scalarKernelF CompletePrimeExIteratedTowerEngine.iterErfcR erfcR
    simp only [pow_zero, div_one, zero_add, pow_one]
    set a : ℝ := Real.sqrt y
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hy
    have ha_sq : a ^ 2 = y := Real.sq_sqrt hy.le
    have hint1 : IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2))) (Set.Ioi a) :=
      (integrableOn_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr_fun
        (fun u _ => by dsimp only; ring) measurableSet_Ioi
    have hint2 : IntegrableOn (fun u : ℝ => (1 / a) * (u * Real.exp (-(u ^ 2)))) (Set.Ioi a) := by
      refine ((integrableOn_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        ((1 / a) * Real.exp 1)).mono'
        (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
          (continuous_id.pow 2).neg))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 ≤ u := le_trans ha_pos.le (Set.mem_Ioi.mp hu).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : u ≤ Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2) := by
        calc u ≤ 1 + (1 / 2 : ℝ) * u ^ 2 + 1 := by nlinarith [sq_nonneg (u - 1)]
          _ ≤ Real.exp (1 + (1 / 2 : ℝ) * u ^ 2) := Real.add_one_le_exp _
          _ = Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2) := Real.exp_add 1 _
      calc (1 / a) * (u * Real.exp (-(u ^ 2)))
          ≤ (1 / a) * ((Real.exp 1 * Real.exp ((1 / 2 : ℝ) * u ^ 2)) * Real.exp (-(u ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)
        _ = (1 / a) * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
            rw [mul_assoc (Real.exp 1), ← Real.exp_add, mul_assoc]; congr 2; ring
    have hmono : (∫ u in Set.Ioi a, Real.exp (-(u ^ 2))) ≤
        ∫ u in Set.Ioi a, (1 / a) * (u * Real.exp (-(u ^ 2))) := by
      refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun u hu => ?_
      have hau : a ≤ u := (Set.mem_Ioi.mp hu).le
      calc Real.exp (-(u ^ 2)) = 1 * Real.exp (-(u ^ 2)) := (one_mul _).symm
        _ ≤ (u / a) * Real.exp (-(u ^ 2)) :=
            mul_le_mul_of_nonneg_right ((one_le_div ha_pos).mpr hau) (Real.exp_pos _).le
        _ = (1 / a) * (u * Real.exp (-(u ^ 2))) := by ring
    rw [integral_const_mul, integral_u_mul_exp_neg_sq_loc, ha_sq] at hmono
    have h2sq_le : 2 * a ≤ Real.exp y := by
      have hlin : 2 * a ≤ 1 + y := by nlinarith [sq_nonneg (a - 1), ha_sq]
      linarith [Real.add_one_le_exp y]
    have ha_exp : a * Real.exp (-y) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      calc a * (Real.exp y)⁻¹ ≤ a * (2 * a)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2sq_le) ha_pos.le
        _ = 1 / 2 := by field_simp [ha_pos.ne']
    have hpi_gt1 : 1 ≤ Real.sqrt Real.pi := by
      rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    calc (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi a, Real.exp (-(t ^ 2))
        ≤ (2 / Real.sqrt Real.pi) * ((1 / a) * ((1 / 2 : ℝ) * Real.exp (-y))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (a * Real.exp (-y)) / (Real.sqrt Real.pi * y) := by
          have ha2 : a * a = y := Real.mul_self_sqrt hy.le
          field_simp [hpi_pos.ne', ha_pos.ne', hy.ne']
          linarith [ha2]
      _ ≤ (1 / 2) / (1 * y) :=
          div_le_div₀ (by positivity) ha_exp (by positivity) (mul_le_mul_of_nonneg_right hpi_gt1 hy.le)
      _ = 1 / (2 * y) := by ring
  | succ j ih =>
    have hstep : normScalarF (j + 1) y =
        (1 / 2 : ℝ) * ∫ s in Set.Ioi (0 : ℝ), normScalarF j (y * Real.exp s) := by
      unfold normScalarF
      rw [scalarKernelF_step hy.le, pow_succ, ← integral_div]
      have heq : (fun s : ℝ => scalarKernelF j (y * Real.exp s) / ((2 : ℝ) ^ j * 2)) =
          fun s : ℝ => (1 / 2 : ℝ) * (scalarKernelF j (y * Real.exp s) / (2 : ℝ) ^ j) := by
        ext s; ring
      rw [heq, integral_const_mul]
    have hmeas : AEStronglyMeasurable (fun s : ℝ => normScalarF j (y * Real.exp s))
        (volume.restrict (Set.Ioi 0)) := by
      unfold normScalarF
      exact ((scalarKernelF_continuousOn.comp (continuous_const.mul Real.continuous_exp).continuousOn
        (fun s _ => Set.mem_Ioi.mpr (mul_pos hy (Real.exp_pos s)))).div_const _).aestronglyMeasurable
        measurableSet_Ioi
    have hdom_int : IntegrableOn (fun s : ℝ => (1 / ((2 : ℝ) ^ (j + 1) * y)) * Real.exp (-(1 : ℝ) * s))
        (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0).const_mul _
    have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
        normScalarF j (y * Real.exp s) ≤ (1 / ((2 : ℝ) ^ (j + 1) * y)) * Real.exp (-(1 : ℝ) * s) := fun s _ => by
      have h1 := ih (mul_pos hy (Real.exp_pos s))
      refine h1.trans_eq ?_
      rw [neg_one_mul, Real.exp_neg]
      field_simp [hy.ne', (Real.exp_pos s).ne']
    have hint_f : IntegrableOn (fun s : ℝ => normScalarF j (y * Real.exp s)) (Set.Ioi 0) :=
      hdom_int.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
        dsimp only [normScalarF]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (scalarKernelF_nonneg (mul_pos hy (Real.exp_pos s))) (by positivity))]
        exact hpt s hs)
    have hmono := setIntegral_mono_on hint_f hdom_int measurableSet_Ioi hpt
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0] at hmono
    have hev : (1 / ((2 : ℝ) ^ (j + 1) * y)) * (-Real.exp (-(1 : ℝ) * 0) / -(1 : ℝ)) =
        1 / ((2 : ℝ) ^ (j + 1) * y) := by simp
    rw [hev] at hmono
    rw [hstep]
    calc (1 / 2 : ℝ) * ∫ s in Set.Ioi (0 : ℝ), normScalarF j (y * Real.exp s)
        ≤ (1 / 2 : ℝ) * (1 / ((2 : ℝ) ^ (j + 1) * y)) := mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 1 / ((2 : ℝ) ^ (j + 1 + 1) * y) := by rw [pow_succ]; ring

lemma oneSidedCollarInt_nonneg_and_le_inv (k : ℕ) {α y : ℝ} (hy : 0 < y) (hα : α < 1) :
    0 ≤ oneSidedCollarInt k α y ∧
    oneSidedCollarInt k α y ≤ 1 / ((1 - α) * (2 : ℝ) ^ (k + 1) * y) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (α * t) * normScalarF k (y * Real.exp t))
      (volume.restrict (Set.Ioi 0)) := by
    unfold normScalarF
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((scalarKernelF_continuousOn.comp (continuous_const.mul Real.continuous_exp).continuousOn
        (fun t _ => Set.mem_Ioi.mpr (mul_pos hy (Real.exp_pos t)))).div_const _)).aestronglyMeasurable
      measurableSet_Ioi
  have hdom : IntegrableOn (fun t : ℝ => (1 / ((2 : ℝ) ^ (k + 1) * y)) * Real.exp ((α - 1) * t))
      (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith : α - 1 < 0) 0).const_mul _
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (α * t) * normScalarF k (y * Real.exp t) ≤
        (1 / ((2 : ℝ) ^ (k + 1) * y)) * Real.exp ((α - 1) * t) := fun t _ => by
    have h1 := normScalarF_le_inv_twoPow k (mul_pos hy (Real.exp_pos t))
    calc Real.exp (α * t) * normScalarF k (y * Real.exp t)
        ≤ Real.exp (α * t) * (1 / ((2 : ℝ) ^ (k + 1) * (y * Real.exp t))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (1 / ((2 : ℝ) ^ (k + 1) * y)) * Real.exp ((α - 1) * t) := by
          rw [show (α - 1) * t = α * t + (-t) by ring, Real.exp_add, Real.exp_neg]
          field_simp [hy.ne', (Real.exp_pos t).ne']
  have hnn : 0 ≤ oneSidedCollarInt k α y := by
    unfold oneSidedCollarInt
    refine setIntegral_nonneg measurableSet_Ioi fun t _ => ?_
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (scalarKernelF_nonneg (mul_pos hy (Real.exp_pos t))) (by positivity))
  have hint : IntegrableOn (fun t : ℝ => Real.exp (α * t) * normScalarF k (y * Real.exp t)) (Set.Ioi 0) :=
    hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      dsimp only [normScalarF]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (div_nonneg (scalarKernelF_nonneg (mul_pos hy (Real.exp_pos t))) (by positivity)))]
      exact hpt t ht)
  have hmono := setIntegral_mono_on hint hdom measurableSet_Ioi hpt
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : α - 1 < 0) 0] at hmono
  have hev : (1 / ((2 : ℝ) ^ (k + 1) * y)) * (-Real.exp ((α - 1) * 0) / (α - 1)) =
      1 / ((1 - α) * (2 : ℝ) ^ (k + 1) * y) := by
    have hne1 : α - 1 ≠ 0 := by linarith
    have hne2 : 1 - α ≠ 0 := by linarith
    rw [mul_zero, Real.exp_zero]
    field_simp [hne1, hne2, hy.ne', (pow_ne_zero (k + 1) (by norm_num : (2 : ℝ) ≠ 0))]
    ring
  rw [hev] at hmono
  exact ⟨hnn, hmono⟩

lemma periodic_add_mul_int (D : ℕ) (χZ : ℤ → ℤ)
    (hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) (k s : ℤ) :
    χZ (s + k * (D : ℤ)) = χZ s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc, hper, ih]
  | pred k ih =>
    have h := hper (s + (-(k : ℤ) - 1) * (D : ℤ))
    have hrew : s + (-(k : ℤ) - 1) * (D : ℤ) + (D : ℤ) = s + -(k : ℤ) * (D : ℤ) := by ring
    rw [hrew, ih] at h
    exact h.symm

lemma splitTonelli_exp_superpoly_tendsto {δ lam_val M : ℝ} (hδ : 0 < δ) (hlam : 0 < lam_val) :
    Tendsto (fun D : ℕ =>
      (D : ℝ) ^ M * Real.exp (-lam_val * splitTonelliTime δ (Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ))))))
      atTop (𝓝 0) := by
  set N : ℕ := Nat.ceil ((max M 0 + 1) / (δ / 2)) + 1
  have hN_ge : max M 0 + 1 ≤ (N : ℝ) * (δ / 2) := by
    have h1 : (max M 0 + 1) / (δ / 2) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ / 2)
    rwa [div_mul_cancel₀ _ (by positivity : δ / 2 ≠ 0)] at h2
  set c₀ : ℝ := lam_val * (2 * Real.pi) ^ (-δ)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity [Real.pi_pos]
  set C_fac : ℝ := (Nat.factorial N : ℝ) / c₀ ^ N
  have hC_nn : 0 ≤ C_fac := by positivity
  have hinv_tend : Tendsto (fun D : ℕ => C_fac * ((D : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C_fac
  refine squeeze_zero_norm' ?_ hinv_tend
  refine eventually_atTop.mpr ⟨40, fun D hD => ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by lia : 0 < D)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by lia : 1 ≤ D)
  have hts_eq : splitTonelliTime δ (Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ)))) =
      (2 * Real.pi) ^ (-δ) * (D : ℝ) ^ (δ / 2) := by
    unfold splitTonelliTime
    have harg : 1 / (2 * Real.pi / Real.sqrt (D : ℝ)) = Real.sqrt (D : ℝ) / (2 * Real.pi) := by
      rw [one_div_div]
    rw [harg, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hD_pos, ← Real.exp_add]
    congr 1
    rw [Real.log_div (Real.sqrt_pos.mpr hD_pos).ne' (by positivity [Real.pi_pos]),
      Real.sqrt_eq_rpow, Real.log_rpow hD_pos]
    ring
  set u : ℝ := c₀ * (D : ℝ) ^ (δ / 2)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hpow_le : u ^ N ≤ (Nat.factorial N : ℝ) * Real.exp u :=
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
      (Real.pow_div_factorial_le_exp u hu_pos.le N)).trans_eq (mul_comm _ _)
  have hexp_le : Real.exp (-u) ≤ (Nat.factorial N : ℝ) / u ^ N := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos N), inv_mul_le_iff₀ (Real.exp_pos u)]
    linarith
  have hmain_le : (D : ℝ) ^ M * Real.exp (-u) ≤ C_fac * (D : ℝ)⁻¹ := by
    have huN : u ^ N = c₀ ^ N * (D : ℝ) ^ ((N : ℝ) * (δ / 2)) := by
      dsimp only [u]
      rw [mul_pow, ← Real.rpow_natCast ((D : ℝ) ^ (δ / 2)) N, ← Real.rpow_mul hD_pos.le]
      congr 2; ring
    have hexp_split : (D : ℝ) ^ M * ((D : ℝ) ^ ((N : ℝ) * (δ / 2)))⁻¹ ≤ (D : ℝ)⁻¹ := by
      rw [← Real.rpow_neg hD_pos.le, ← Real.rpow_add hD_pos, ← Real.rpow_neg_one (D : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith [le_max_left M 0])
    calc (D : ℝ) ^ M * Real.exp (-u)
        ≤ (D : ℝ) ^ M * ((Nat.factorial N : ℝ) / u ^ N) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hD_pos.le _)
      _ = C_fac * ((D : ℝ) ^ M * ((D : ℝ) ^ ((N : ℝ) * (δ / 2)))⁻¹) := by
          rw [huN]; dsimp only [C_fac]; ring
      _ ≤ C_fac * (D : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hexp_split hC_nn
  have heq_u : -lam_val * splitTonelliTime δ (Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ)))) = -u := by
    rw [hts_eq]; dsimp only [u, c₀]; ring
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hD_pos _) (Real.exp_pos _)), heq_u]
  exact hmain_le

lemma adaptiveDebit_succ_upper (C_a : ℝ) (a : ℕ → ℝ) (c δ : ℝ)
    (hCa : 0 < C_a) (hc : 1 / 4 < c) (hδ0 : 0 < δ) (hδ1 : δ < 4 * c - 1)
    (ha_bd : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n ∧ a n ≤ (n.divisors.card : ℝ)) :
    ∃ c_hi' : ℝ, 0 < c_hi' ∧
      ∀ᶠ D : ℕ in atTop,
        let x := 2 * Real.pi / Real.sqrt (D : ℝ)
        let k := adaptiveDepthK c D
        normalizedAdaptiveDebit C_a x a (k + 1) ≤
          c_hi' * ((D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ))) := by
  set M_int : ℕ := Nat.ceil (8 * c + 1)
  have hM_ge : 8 * c + 1 ≤ (M_int : ℝ) := Nat.le_ceil _
  have hc_pos : 0 < c := by linarith
  obtain ⟨_, B_hi, _, _, hst_all⟩ :=
    exp_k_log_ratio_sandwich (1 - Real.log (4 * c)) c (-2 * c * Real.log (2 * Real.pi)) hc_pos
  set th1 := Real.exp ((2 * (1 + |(-2 * c * Real.log (2 * Real.pi))|) + 2) / c + 1)
  set th2 := (2 * Real.pi * Real.exp 1) ^ 2 + 1
  set th3 := Real.exp (max (4 * Real.log (2 * Real.pi) + 4) (2 / c + 4))
  set E_th := max th1 (max th2 th3)
  have hIc_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) := by
    have hi := integrableOn_rpow_sub_half_add_nat_exp M_int
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun u hu => lt_of_lt_of_le zero_lt_one hu.1
    have hmin : (1 / Real.exp 2 : ℝ) ≤ ∫ u in Set.Icc (1 : ℝ) 2, (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) := by
      have hcon : ∫ _ in Set.Icc (1 : ℝ) 2, (1 / Real.exp 2 : ℝ) ≤
          ∫ u in Set.Icc (1 : ℝ) 2, (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hi.mono_set hsub) measurableSet_Icc fun u hu => ?_
        have hpow1 : 1 ≤ u ^ M_int := one_le_pow₀ hu.1
        have hrnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hu.1).le _
        have hexp1 : 1 / Real.exp 2 ≤ Real.exp (-u) := by
          rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith [hu.2])
        calc 1 / Real.exp 2 = 1 * (1 / Real.exp 2) := (one_mul _).symm
          _ ≤ (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) :=
              mul_le_mul (by linarith) hexp1 (by positivity) (by positivity)
      have hvol : ∫ _ in Set.Icc (1 : ℝ) 2, (1 / Real.exp 2 : ℝ) = 1 / Real.exp 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
          intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      linarith
    have hset : ∫ u in Set.Icc (1 : ℝ) 2, (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) ≤
        ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) :=
      setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
        mul_nonneg (add_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _)
          (pow_nonneg (Set.mem_Ioi.mp hu).le _)) (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hu => hsub hu)
    linarith [show (0 : ℝ) < 1 / Real.exp 2 by positivity]
  obtain ⟨hs_zeta, htsum_tau⟩ := tsum_tau_div_rpow_le_sq (show 1 < (1 : ℝ) + (c - 1 / 4) by linarith)
  set I_c := ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u)
  set Z_c := (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + (c - 1 / 4)))) ^ 2
  set c_hi' := C_a * Real.sqrt (2 * Real.pi) * (I_c * max 1 Z_c / Real.sqrt Real.pi) *
    (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c))
  refine ⟨c_hi', by positivity, ?_⟩
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt E_th
  refine eventually_atTop.mpr ⟨max D₀ 16, fun D hD => ?_⟩
  dsimp only
  have hD_E : E_th < (D : ℝ) := lt_of_lt_of_le hD₀ (by exact_mod_cast le_trans (le_max_left _ _) hD)
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_E.le
  set x := 2 * Real.pi / Real.sqrt (D : ℝ)
  set k := adaptiveDepthK c D
  have hx_pos : 0 < x := by positivity [Real.pi_pos]
  have hx_e1 : x ≤ Real.exp (-1) := by
    have hgt : (2 * Real.pi * Real.exp 1) ^ 2 < (D : ℝ) :=
      lt_of_lt_of_le (by linarith [le_max_left th2 th3]) (le_trans (le_max_right th1 (max th2 th3)) hD_E.le)
    have hsq : 2 * Real.pi * Real.exp 1 < Real.sqrt (D : ℝ) := (Real.lt_sqrt (by positivity)).mpr hgt
    have h1 : 2 * Real.pi / Real.sqrt (D : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hD_pos), mul_comm (Real.exp 1)⁻¹]
      have h2 := mul_le_mul_of_nonneg_right hsq.le (inv_nonneg.mpr (Real.exp_pos 1).le)
      rwa [mul_inv_cancel_right₀ (Real.exp_pos 1).ne'] at h2
    rwa [← Real.exp_neg] at h1
  have hx1 : x < 1 := lt_of_le_of_lt hx_e1 (Real.exp_lt_one_iff.mpr (by norm_num))
  have hT_eq : Real.log (1 / x) = (1 / 2 : ℝ) * Real.log (D : ℝ) - Real.log (2 * Real.pi) := by
    have hinv : 1 / x = Real.sqrt (D : ℝ) / (2 * Real.pi) := by dsimp only [x]; rw [one_div_div]
    rw [hinv, Real.log_div (Real.sqrt_pos.mpr hD_pos).ne' (by positivity), Real.sqrt_eq_rpow, Real.log_rpow hD_pos]
  have hD_st : th1 ≤ (D : ℝ) := le_trans (le_max_left _ _) hD_E.le
  obtain ⟨hk1, _, _, hst_hi⟩ := hst_all D hD_st
  have hL_ge : max (4 * Real.log (2 * Real.pi) + 4) (2 / c + 4) ≤ Real.log (D : ℝ) :=
    (Real.le_log_iff_exp_le hD_pos).mpr (le_trans (le_trans (le_max_right th2 th3) (le_max_right th1 _)) hD_E.le)
  have hL_pi : 4 * Real.log (2 * Real.pi) + 4 ≤ Real.log (D : ℝ) := le_trans (le_max_left _ _) hL_ge
  have hL_c : 2 / c + 4 ≤ Real.log (D : ℝ) := le_trans (le_max_right _ _) hL_ge
  have hL_pos : 0 < Real.log (D : ℝ) := by linarith [show 0 ≤ 2 / c by positivity]
  have hT_pos : 0 < Real.log (1 / x) := Real.log_pos ((one_lt_div hx_pos).mpr hx1)
  have hT_ge : (1 / 4 : ℝ) * Real.log (D : ℝ) ≤ Real.log (1 / x) := by rw [hT_eq]; linarith
  have hT_ge1 : 1 ≤ Real.log (1 / x) := by linarith
  have hT_le : Real.log (1 / x) ≤ (1 / 2 : ℝ) * Real.log (D : ℝ) := by
    have hpi1 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    rw [hT_eq]; linarith
  have hk_ge_cL : c * Real.log (D : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le_2cL : (k : ℝ) ≤ 2 * c * Real.log (D : ℝ) := by
    have hk_lt : (k : ℝ) < c * Real.log (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ c * Real.log (D : ℝ) := by
      have h2c : 2 / c ≤ Real.log (D : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h2c hc_pos.le
      rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
      linarith
    linarith
  have hbisect : (1 + δ) * Real.log (1 / x) < 2 * ((k + 1 : ℕ) : ℝ) := by
    have hpi_gt1 : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    have hT_lt : Real.log (1 / x) < (1 / 2 : ℝ) * Real.log (D : ℝ) := by rw [hT_eq]; linarith
    have h1d : (1 + δ) * Real.log (1 / x) < (4 * c) * ((1 / 2 : ℝ) * Real.log (D : ℝ)) := by
      calc (1 + δ) * Real.log (1 / x) ≤ (4 * c) * Real.log (1 / x) :=
            mul_le_mul_of_nonneg_right (by linarith) hT_pos.le
        _ < (4 * c) * ((1 / 2 : ℝ) * Real.log (D : ℝ)) :=
            mul_lt_mul_of_pos_left hT_lt (by positivity)
    have h2c : (4 * c) * ((1 / 2 : ℝ) * Real.log (D : ℝ)) = 2 * (c * Real.log (D : ℝ)) := by ring
    have hkp1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    linarith
  have hT_div_lt1 : (Real.log (1 / x) / 2) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    have h1 : Real.log (1 / x) < 2 * ((k + 1 : ℕ) : ℝ) := by
      have hle : Real.log (1 / x) ≤ (1 + δ) * Real.log (1 / x) := by nlinarith
      linarith
    rw [div_le_one (by positivity)]; linarith
  have hT_half_eq : Real.log (1 / x) / 2 =
      (c * Real.log (D : ℝ) + (-2 * c * Real.log (2 * Real.pi))) / (4 * c) := by
    rw [hT_eq]; field_simp [hc_pos.ne']; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hbase_eq : Real.exp (1 - Real.log (4 * c)) * (c * Real.log (D : ℝ) + (-2 * c * Real.log (2 * Real.pi))) / (k : ℝ) =
      (Real.log (1 / x) / 2) / ((k : ℝ) / Real.exp 1) := by
    rw [hT_half_eq, Real.exp_sub, Real.exp_log (by positivity)]
    field_simp [hc_pos.ne', hk_pos.ne']
  have hsqrt_k_lo : Real.sqrt c * Real.sqrt (Real.log (D : ℝ)) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_mul hc_pos.le]; exact Real.sqrt_le_sqrt hk_ge_cL
  obtain ⟨hf_lo, _⟩ := factorial_stirling_twoSided k hk1
  have hst_main_hi : (Real.log (1 / x) / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
      B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
        ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))) := by
    have hstep_fac : (Real.log (1 / x) / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
        (Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have heq : (Real.log (1 / x) / 2) ^ k * (Real.log (1 / x) / 2) / (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) =
          ((Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ)) * ((Real.log (1 / x) / 2) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      rw [heq]
      exact mul_le_of_le_one_right (by positivity) hT_div_lt1
    change (Real.exp (1 - Real.log (4 * c)) * (c * Real.log (D : ℝ) + (-2 * c * Real.log (2 * Real.pi))) / (k : ℝ)) ^ k ≤
      B_hi * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) at hst_hi
    rw [hbase_eq, div_pow] at hst_hi
    have hdiv_le : (Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ) ≤
        ((Real.log (1 / x) / 2) ^ k / ((k : ℝ) / Real.exp 1) ^ k) / (Real.exp (3 / 4 : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) k)
        (mul_pos (pow_pos (div_pos hk_pos (Real.exp_pos _)) k) (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hk_pos)))
        (by linarith)
    have hden_ge : Real.exp (3 / 4 : ℝ) * Real.sqrt c * Real.sqrt (Real.log (D : ℝ)) ≤
        Real.exp (3 / 4 : ℝ) * Real.sqrt (k : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_k_lo (Real.exp_pos (3 / 4 : ℝ)).le
    have h1 : ((Real.log (1 / x) / 2) ^ k / ((k : ℝ) / Real.exp 1) ^ k) / (Real.exp (3 / 4 : ℝ) * Real.sqrt (k : ℝ)) ≤
        B_hi * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) / (Real.exp (3 / 4 : ℝ) * Real.sqrt c * Real.sqrt (Real.log (D : ℝ))) :=
      div_le_div₀ (by positivity) hst_hi (by positivity) hden_ge
    calc (Real.log (1 / x) / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
        ≤ (Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ) := hstep_fac
      _ ≤ _ := hdiv_le.trans h1
      _ = B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
            ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))) := by ring
  have halpha_ub : ((k + 1 : ℕ) : ℝ) / Real.log (1 / x) ≤ (M_int : ℝ) := by
    have hk_div : (k : ℝ) / Real.log (1 / x) ≤ 8 * c := by
      have h1 := div_le_div₀ (by positivity) hk_le_2cL (by positivity) hT_ge
      have h2 : (2 * c * Real.log (D : ℝ)) / ((1 / 4 : ℝ) * Real.log (D : ℝ)) = 8 * c := by
        field_simp [hL_pos.ne']; ring
      linarith
    have h1T : (1 : ℝ) / Real.log (1 / x) ≤ 1 := div_le_one_of_le₀ hT_ge1 hT_pos.le
    have hsplit : ((k + 1 : ℕ) : ℝ) / Real.log (1 / x) = (k : ℝ) / Real.log (1 / x) + 1 / Real.log (1 / x) := by
      push_cast; ring
    linarith
  have halpha_lb : (1 / 2 : ℝ) + (c - 1 / 4) ≤ ((k + 1 : ℕ) : ℝ) / Real.log (1 / x) := by
    have h1 : (c * Real.log (D : ℝ)) / ((1 / 2 : ℝ) * Real.log (D : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / Real.log (1 / x) :=
      div_le_div₀ (by positivity) (by push_cast; linarith) hT_pos hT_le
    have h2 : (c * Real.log (D : ℝ)) / ((1 / 2 : ℝ) * Real.log (D : ℝ)) = 2 * c := by
      field_simp [hL_pos.ne']
    linarith
  set pref := (Real.log (1 / x) / 2) ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ) * Real.sqrt Real.pi)
  have hs_sum := debit_series_summable (k + 1) hx_pos a ha_bd
  have hterm_ub : ∀ n : ℕ, (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        (scalarKernelF (k + 1) (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ (k + 1)) ≤
      (pref * I_c) * (((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + (c - 1 / 4)))) := fun n => by
    have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hF_up := scalarKernelF_exp_upper (by lia : 1 ≤ k + 1) (Nat.succ_pos n) hx_pos hx1 halpha_ub
    dsimp only at hF_up
    have ha_hi := (ha_bd (n + 1) (Nat.succ_pos n)).2
    have hrp_le : ((n + 1 : ℕ) : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / Real.log (1 / x))) ≤
        ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (c - 1 / 4))) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h1 : (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (scalarKernelF (k + 1) (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ (k + 1)) ≤
        (((n + 1).divisors.card : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          (pref * ((n + 1 : ℕ) : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / Real.log (1 / x))) * I_c) :=
      mul_le_mul (div_le_div_of_nonneg_right ha_hi (by positivity)) hF_up
        (by have := scalarKernelF_nonneg (k := k + 1) (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * x); positivity)
        (by positivity)
    have hsq_eq : (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (c - 1 / 4))) =
        ((n + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + (c - 1 / 4))) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
      congr 1; ring
    calc (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (scalarKernelF (k + 1) (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ (k + 1))
        ≤ (((n + 1).divisors.card : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (pref * ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (c - 1 / 4))) * I_c) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrp_le (by positivity)) (by positivity)) (by positivity))
      _ = (pref * I_c) * (((n + 1).divisors.card : ℝ) *
            ((1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (c - 1 / 4))))) := by
          rw [div_eq_mul_inv]; ring
      _ = (pref * I_c) * (((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + (c - 1 / 4)))) := by
          rw [hsq_eq]
  have hts_le : ∑' n : ℕ, (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        (scalarKernelF (k + 1) (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ (k + 1)) ≤ (pref * I_c) * Z_c := by
    have h1 := Summable.tsum_le_tsum hterm_ub hs_sum (hs_zeta.mul_left (pref * I_c))
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htsum_tau (by positivity))
  have hpref_le : pref * I_c * Z_c ≤ (I_c * max 1 Z_c / Real.sqrt Real.pi) *
      (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
        ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ)))) := by
    have hpref_eq : pref = ((Real.log (1 / x) / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) / Real.sqrt Real.pi := by
      dsimp only [pref]; rw [div_div]
    calc pref * I_c * Z_c ≤ pref * I_c * max 1 Z_c := mul_le_mul_of_nonneg_left (le_max_right 1 Z_c) (by positivity)
      _ = (I_c * max 1 Z_c / Real.sqrt Real.pi) * ((Real.log (1 / x) / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
          rw [hpref_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hst_main_hi (by positivity)
  have hsqrt_x : Real.sqrt x = Real.sqrt (2 * Real.pi) * (D : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [x]
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (Real.sqrt (D : ℝ)),
      Real.sqrt_eq_rpow (D : ℝ), ← Real.rpow_mul hD_pos.le, div_eq_mul_inv, ← Real.rpow_neg hD_pos.le]
    norm_num
  have hpsi_pow : (D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) = (D : ℝ) ^ psiAdaptive c := by
    rw [← Real.rpow_add hD_pos]; rfl
  have hmul := mul_le_mul_of_nonneg_left (hts_le.trans hpref_le) (by positivity : 0 ≤ C_a * Real.sqrt x)
  calc normalizedAdaptiveDebit C_a x a (k + 1)
      ≤ C_a * Real.sqrt x * ((I_c * max 1 Z_c / Real.sqrt Real.pi) *
          (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
            ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))))) := hmul
    _ = C_a * (Real.sqrt (2 * Real.pi) * (D : ℝ) ^ (-(1 / 4 : ℝ))) *
          ((I_c * max 1 Z_c / Real.sqrt Real.pi) *
            (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
              ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))))) := by rw [hsqrt_x]
    _ = c_hi' * ((D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ))) := by
          rw [← hpsi_pow]; dsimp only [c_hi']; ring

end

end ExactFlickerTheorem.RiemannHypothesis.Research.Batch23MellinCollarAndTonelliPrelims
