module

public import RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
public import RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine
public import RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExMonotoneCollarContinuationAndAbelGate

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerAndCollarEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine

@[expose] public section

/-!
# `GRH49a` — All-Order Monotone Tonelli Collar Continuation, Abel Real-Axis Gate & `RH-GUARD-28`

Formalizes Pillar 1 (`Siegel-Formalizer`) from Batch 17 (`ARITHMETIC_IDENTITIES_Batch17.md` §1) and
wires directly to `GRH47a` (`1 + 9 / P_split` Split-Desert `4^{-k}` bound):

1. **`normalizedDebit_step_recurrence_and_tonelli_mass_decay`:**
   Defines Batch 17's normalized debit operator `normalizedDebitStep B t := (1/2) ∫_0^∞ e^{-u/2} B(t+u) du`
   and iterated tower `normalizedDebitTower k B`. Proves `0 ≤ B_k(t)`, supremum nonincrease, exact
   Tonelli mass-decay identity `∫_0^∞ B_{k+1}(t) dt = ∫_0^∞ (1 - e^{-s/2}) B_k(s) ds ≤ ∫_0^∞ B_k(s) ds`,
   and the exact `iterErfcR` normalized kernel recurrence linking `M_D^{PX,(k+1)}` directly to
   `normalizedDebitStep`.
2. **`jensen_zetaRatio_bound_and_allOrder_collar_sign_continuation`:**
   Proves the convexity inequality `exp(-(2 β μ)) ≤ 1 - 2 β (1 - exp(-μ))` (`0 ≤ μ`, `0 ≤ β ≤ 1/2`),
   establishing that a single certified mass bound `∫_0^∞ B_{k₀}(t) dt < 2 (1 - exp(-μ))` below
   Jensen's threshold forces `0 < b < A_{p, k₀ + n}(σ)` and strict negative signed collar ratio
   `b * A_o / A_{p, k₀ + n} - 1 < 0` for **EVERY later order `n : ℕ`** and **EVERY `σ ∈ (1/2, 1)`**;
   paired with `GRH47a`'s Split-Desert (`δ = 2`) total-mass envelope `(2/3) * U_{p,k}^{SD}(2)`.
3. **`abel_characterSum_realAxis_positivity_gate`:**
   Formalizes Batch 17's tower-independent Abel character-sum gate (`L/σ = I_fin + h T^{-σ}/σ + E_tail`,
   `|E_tail| ≤ B T^{-σ-1}`) and quadratic midpoint linear-interpolation floor
   `min m₀ m₁ - M₂ (s₁ - s₀)^2 / 8 ≤ f s` on `[s₀, s₁]` over closed `[1/2, 1]`.
4. **`rh_guard28_denom_sign_flip_and_even_reflection_obstruction`:**
   Formalizes `RH-GUARD-28` denominator zero-crossing (`intermediate_value_Icc` for `A_p` changing sign
   on `[σ₁, σ₂]`, as at `D = 462,883, k = 0`) and exact two-sided even-reflection collar defect.
-/

-- ============================================================================
-- SECTION 1: MONOTONE TONELLI DEBIT CONTINUATION & `iterErfcR` KERNEL
-- ============================================================================

/-- Batch 17 normalized debit step operator `T(B)(t) = (1 / 2) ∫_{u ∈ Ioi 0} e^{-u/2} B(t + u) du`. -/
noncomputable def normalizedDebitStep (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u / 2)) * B (t + u)

/-- Iterated normalized debit tower `B_k` starting from `B₀ = B`. -/
noncomputable def normalizedDebitTower : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, B => B
  | k + 1, B => normalizedDebitStep (normalizedDebitTower k B)

private lemma integrableOn_exp_half_mul_Ioi :
    IntegrableOn (fun u : ℝ => Real.exp (-(u / 2))) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
  refine h.congr_fun (fun u _ => by dsimp only; rw [show -(1 / 2 : ℝ) * u = -(u / 2) by ring]) measurableSet_Ioi

private lemma integral_exp_half_Ioi :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u / 2))) = 2 := by
  have h := integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
  have heq : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u / 2))) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [show -(u / 2) = -(1 / 2 : ℝ) * u by ring]
  rw [heq, h]; norm_num

private lemma debitStep_bounded_and_nonneg {B : ℝ → ℝ} {M : ℝ}
    (hcont : ContinuousOn B (Set.Ici 0))
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ B t)
    (hbd : ∀ t : ℝ, 0 ≤ t → B t ≤ M) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ normalizedDebitStep B t ∧ normalizedDebitStep B t ≤ M) ∧
    IntegrableOn (fun u : ℝ => Real.exp (-(u / 2)) * B u) (Set.Ioi 0) := by
  have hM : 0 ≤ M := (hnn 0 le_rfl).trans (hbd 0 le_rfl)
  have hmeas0 : AEStronglyMeasurable (fun u : ℝ => Real.exp (-(u / 2)) * B u)
      (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_id.div_const 2).neg).continuousOn.mul
      (hcont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  have hint0 : IntegrableOn (fun u : ℝ => Real.exp (-(u / 2)) * B u) (Set.Ioi 0) :=
    (integrableOn_exp_half_mul_Ioi.const_mul M).mono' hmeas0
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (hnn u (Set.mem_Ioi.mp hu).le)]
        calc Real.exp (-(u / 2)) * B u ≤ Real.exp (-(u / 2)) * M :=
              mul_le_mul_of_nonneg_left (hbd u (Set.mem_Ioi.mp hu).le) (Real.exp_pos _).le
          _ = M * Real.exp (-(u / 2)) := by ring)
  refine ⟨fun t ht => ?_, hint0⟩
  have hmeas_t : AEStronglyMeasurable (fun u : ℝ => Real.exp (-(u / 2)) * B (t + u))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont_t : ContinuousOn (fun u : ℝ => B (t + u)) (Set.Ioi 0) :=
      hcont.comp (continuous_const.add continuous_id).continuousOn fun u hu =>
        Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hu])
    exact ((Real.continuous_exp.comp (continuous_id.div_const 2).neg).continuousOn.mul
      hcont_t).aestronglyMeasurable measurableSet_Ioi
  have hint_t : IntegrableOn (fun u : ℝ => Real.exp (-(u / 2)) * B (t + u)) (Set.Ioi 0) :=
    (integrableOn_exp_half_mul_Ioi.const_mul M).mono' hmeas_t
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
        have htu : 0 ≤ t + u := by linarith [Set.mem_Ioi.mp hu]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hnn _ htu)]
        calc Real.exp (-(u / 2)) * B (t + u) ≤ Real.exp (-(u / 2)) * M :=
              mul_le_mul_of_nonneg_left (hbd _ htu) (Real.exp_pos _).le
          _ = M * Real.exp (-(u / 2)) := by ring)
  have hnn_step : 0 ≤ normalizedDebitStep B t := by
    unfold normalizedDebitStep
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_)
    exact mul_nonneg (Real.exp_pos _).le (hnn _ (by linarith [Set.mem_Ioi.mp hu]))
  have hle_step : normalizedDebitStep B t ≤ M := by
    unfold normalizedDebitStep
    have hmono : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u / 2)) * B (t + u)) ≤
        ∫ u in Set.Ioi (0 : ℝ), M * Real.exp (-(u / 2)) := by
      refine setIntegral_mono_on hint_t (integrableOn_exp_half_mul_Ioi.const_mul M) measurableSet_Ioi
        fun u hu => ?_
      calc Real.exp (-(u / 2)) * B (t + u) ≤ Real.exp (-(u / 2)) * M :=
            mul_le_mul_of_nonneg_left (hbd _ (by linarith [Set.mem_Ioi.mp hu])) (Real.exp_pos _).le
        _ = M * Real.exp (-(u / 2)) := by ring
    rw [integral_const_mul, integral_exp_half_Ioi] at hmono
    linarith
  exact ⟨hnn_step, hle_step⟩

private lemma debitStep_continuousOn {B : ℝ → ℝ} {M : ℝ}
    (hcont : ContinuousOn B (Set.Ici 0))
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ B t)
    (hbd : ∀ t : ℝ, 0 ≤ t → B t ≤ M) :
    ContinuousOn (normalizedDebitStep B) (Set.Ici 0) := by
  intro t₀ ht₀
  have hM : 0 ≤ M := (hnn 0 le_rfl).trans (hbd 0 le_rfl)
  have hcont_int : ContinuousWithinAt (fun t : ℝ => ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u / 2)) * B (t + u))
      (Set.Ici 0) t₀ := by
    refine continuousWithinAt_of_dominated
      (μ := volume.restrict (Set.Ioi 0))
      (F := fun t u => Real.exp (-(u / 2)) * B (t + u))
      (bound := fun u => M * Real.exp (-(u / 2))) ?_ ?_ (integrableOn_exp_half_mul_Ioi.const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hcont_t : ContinuousOn (fun u : ℝ => B (t + u)) (Set.Ioi 0) :=
        hcont.comp (continuous_const.add continuous_id).continuousOn fun u hu =>
          Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ht, Set.mem_Ioi.mp hu])
      exact ((Real.continuous_exp.comp (continuous_id.div_const 2).neg).continuousOn.mul
        hcont_t).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have htu : 0 ≤ t + u := by linarith [Set.mem_Ici.mp ht, Set.mem_Ioi.mp hu]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hnn _ htu)]
      calc Real.exp (-(u / 2)) * B (t + u) ≤ Real.exp (-(u / 2)) * M :=
            mul_le_mul_of_nonneg_left (hbd _ htu) (Real.exp_pos _).le
        _ = M * Real.exp (-(u / 2)) := by ring
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hcont_u : ContinuousWithinAt (fun t : ℝ => B (t + u)) (Set.Ici 0) t₀ := by
        have hadd : ContinuousWithinAt (fun t : ℝ => t + u) (Set.Ici 0) t₀ :=
          (continuous_id.add continuous_const).continuousWithinAt
        exact ContinuousWithinAt.comp (g := B) (f := fun t : ℝ => t + u)
          (hcont (t₀ + u) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ht₀, Set.mem_Ioi.mp hu])))
          hadd
          (fun t ht => Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ht, Set.mem_Ioi.mp hu]))
      exact continuousWithinAt_const.mul hcont_u
  exact continuousWithinAt_const.mul hcont_int

private lemma debitStep_mass_identity {B : ℝ → ℝ}
    (hcont : ContinuousOn B (Set.Ici 0))
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ B t)
    (hint : IntegrableOn B (Set.Ioi 0)) :
    IntegrableOn (normalizedDebitStep B) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), normalizedDebitStep B t) =
      ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-(s / 2))) * B s := by
  let Bpos : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator B
  let w : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-(u / 2)))
  have hBpos_int : Integrable Bpos := (integrable_indicator_iff measurableSet_Ioi).mpr hint
  have hw_int : Integrable w :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_half_mul_Ioi.const_mul (1 / 2 : ℝ))
  have hBpos_nn : ∀ s : ℝ, 0 ≤ Bpos s := fun s => by
    dsimp only [Bpos, Set.indicator]; split_ifs with hs
    · exact hnn s (Set.mem_Ioi.mp hs).le
    · exact le_rfl
  have hw_nn : ∀ u : ℝ, 0 ≤ w u := fun u => by
    dsimp only [w, Set.indicator]; split_ifs
    · positivity
    · exact le_rfl
  let T_tri : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
  have hT_open : IsOpen T_tri :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  have hT_meas : MeasurableSet T_tri := hT_open.measurableSet
  let G : ℝ × ℝ → ℝ := T_tri.indicator (fun q : ℝ × ℝ => (1 / 2 : ℝ) * Real.exp (-(q.1 / 2)) * B q.2)
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ => (1 / 2 : ℝ) * Real.exp (-(q.1 / 2)) * B q.2) T_tri :=
    (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_fst.div_const 2).neg).continuousOn).mul
      (hcont.comp continuous_snd.continuousOn fun q hq => Set.mem_Ici.mpr (lt_trans hq.1 hq.2).le)
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hT_meas).mpr (hG_cont.aestronglyMeasurable hT_meas)
  have hG_prod : Integrable G (volume.prod volume) := by
    refine (hw_int.mul_prod hBpos_int).mono' hG_meas (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ T_tri
    · have hq1 : 0 < q.1 := hq.1
      have hq2 : 0 < q.2 := lt_trans hq.1 hq.2
      dsimp only [G, w, Bpos]
      rw [Set.indicator_of_mem hq,
        Set.indicator_of_mem (Set.mem_Ioi.mpr hq1) (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-(u / 2))),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hq2) B,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hnn q.2 hq2.le))]
    · dsimp only [G]
      rw [Set.indicator_of_notMem hq, norm_zero]
      exact mul_nonneg (hw_nn q.1) (hBpos_nn q.2)
  let S_prod : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hS_meas : MeasurableSet S_prod := measurableSet_Ioi.prod measurableSet_Ioi
  let F : ℝ × ℝ → ℝ := S_prod.indicator (fun p : ℝ × ℝ => (1 / 2 : ℝ) * Real.exp (-(p.2 / 2)) * B (p.1 + p.2))
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => (1 / 2 : ℝ) * Real.exp (-(p.2 / 2)) * B (p.1 + p.2)) S_prod :=
    (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_snd.div_const 2).neg).continuousOn).mul
      (hcont.comp (continuous_fst.add continuous_snd).continuousOn fun p hp =>
        Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hp.1, Set.mem_Ioi.mp hp.2]))
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hS_meas).mpr (hF_cont.aestronglyMeasurable hS_meas)
  have hFG_eq : ∀ t u : ℝ, F (t, u) = G (u, t + u) := fun t u => by
    by_cases h1 : (t, u) ∈ S_prod
    · have h2 : (u, t + u) ∈ T_tri := ⟨h1.2, by linarith [Set.mem_Ioi.mp h1.1]⟩
      dsimp only [F, G]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h2 : (u, t + u) ∉ T_tri := fun h => h1 ⟨Set.mem_Ioi.mpr (by linarith [h.2]), Set.mem_Ioi.mpr h.1⟩
      dsimp only [F, G]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  let G2 : ℝ → ℝ → ℝ := fun u s => G (u, s)
  let F2 : ℝ → ℝ → ℝ := fun t u => F (t, u)
  have hG2_eq : Function.uncurry G2 = G := by ext ⟨_, _⟩; rfl
  have hF2_eq : Function.uncurry F2 = F := by ext ⟨_, _⟩; rfl
  have hG2_prod : Integrable (Function.uncurry G2) (volume.prod volume) := hG2_eq.symm ▸ hG_prod
  have hF2_prod : Integrable (Function.uncurry F2) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff' (hF2_eq.symm ▸ hF_meas)]
    have hGs := (MeasureTheory.integrable_prod_iff (hG2_eq.symm ▸ hG_meas)).mp hG2_prod
    refine ⟨hGs.1.mono fun u hu => ?_, ?_⟩
    · exact (hu.comp_add_right u).congr (Eventually.of_forall fun t => by
        dsimp only [Function.uncurry, F2, G2]; exact (hFG_eq t u).symm)
    · refine hGs.2.congr (Eventually.of_forall fun u => ?_)
      dsimp only [Function.uncurry, F2, G2]
      rw [← MeasureTheory.integral_add_right_eq_self (fun s : ℝ => ‖G (u, s)‖) u]
      exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hFG_eq t u])
  have hF_left_eq : ∀ t ∈ Set.Ioi (0 : ℝ), (∫ u : ℝ, F (t, u)) = normalizedDebitStep B t := fun t ht => by
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hind : (fun u : ℝ => F (t, u)) =
        (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-(u / 2)) * B (t + u)) := by
      ext u; dsimp only [F, S_prod, Set.indicator, Set.mem_prod, Set.mem_Ioi]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.2 h2
      · exact absurd ⟨ht0, h2⟩ h1
      · rfl
    rw [hind, integral_indicator measurableSet_Ioi, normalizedDebitStep, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  have hstep_int : IntegrableOn (normalizedDebitStep B) (Set.Ioi 0) :=
    hF2_prod.integral_prod_left.integrableOn.congr_fun hF_left_eq measurableSet_Ioi
  have hlhs : (∫ t in Set.Ioi (0 : ℝ), normalizedDebitStep B t) = ∫ t : ℝ, ∫ u : ℝ, F2 t u := by
    have hind : (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => ∫ u : ℝ, F (t, u)) =
        fun t : ℝ => ∫ u : ℝ, F (t, u) := by
      ext t; dsimp only [Set.indicator, Set.mem_Ioi]
      split_ifs with ht
      · rfl
      · have hz : ∀ u : ℝ, F (t, u) = 0 := fun u => by
          have hnot : (t, u) ∉ S_prod := fun h1 => ht h1.1
          dsimp only [F]; exact Set.indicator_of_notMem hnot _
        rw [integral_congr_ae (Eventually.of_forall hz), integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hF_left_eq t ht).symm),
      ← integral_indicator measurableSet_Ioi, hind]
  have hmid : (∫ u : ℝ, ∫ t : ℝ, F2 t u) = ∫ u : ℝ, ∫ s : ℝ, G2 u s := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [F2, G2]
    rw [← MeasureTheory.integral_add_right_eq_self (fun s : ℝ => G (u, s)) u]
    exact integral_congr_ae (Eventually.of_forall fun t => hFG_eq t u)
  have hrhs : (∫ s : ℝ, ∫ u : ℝ, G2 u s) =
      ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-(s / 2))) * B s := by
    have hind : (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => ∫ u : ℝ, G (u, s)) =
        fun s : ℝ => ∫ u : ℝ, G (u, s) := by
      ext s; dsimp only [Set.indicator, Set.mem_Ioi]
      split_ifs with hs
      · rfl
      · have hz : ∀ u : ℝ, G (u, s) = 0 := fun u => by
          have hnot : (u, s) ∉ T_tri := fun h1 => hs (lt_trans h1.1 h1.2)
          dsimp only [G]; exact Set.indicator_of_notMem hnot _
        rw [integral_congr_ae (Eventually.of_forall hz), integral_zero]
    rw [← hind, integral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    have hG_ind : (fun u : ℝ => G (u, s)) =
        (Set.Ioo 0 s).indicator (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-(u / 2)) * B s) := by
      ext u; dsimp only [G, T_tri, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioo]
      rfl
    rw [hG_ind, integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hmul_c : (∫ u in Set.Ioc (0 : ℝ) s, (1 / 2 : ℝ) * Real.exp (-(u / 2)) * B s) =
        B s * ∫ u in Set.Ioc (0 : ℝ) s, (1 / 2 : ℝ) * Real.exp (-(u / 2)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ => by ring
    have hftc : (∫ u in Set.Ioc (0 : ℝ) s, (1 / 2 : ℝ) * Real.exp (-(u / 2))) =
        1 - Real.exp (-(s / 2)) := by
      rw [← intervalIntegral.integral_of_le hs0.le]
      have hd : ∀ u ∈ Set.uIcc 0 s,
          HasDerivAt (fun x : ℝ => -Real.exp (-(1 / 2 : ℝ) * x)) ((1 / 2 : ℝ) * Real.exp (-(u / 2))) u := fun u _ => by
        have hlin : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) u := by
          simpa using (hasDerivAt_id u).const_mul (-(1 / 2 : ℝ))
        have h1 := hlin.exp.neg
        exact h1.congr_deriv (by rw [show -(1 / 2 : ℝ) * u = -(u / 2) by ring]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2).neg)).intervalIntegrable 0 s),
        show -(1 / 2 : ℝ) * s = -(s / 2) by ring]
      norm_num; ring
    rw [hmul_c, hftc]; ring
  exact ⟨hstep_int, hlhs.trans ((MeasureTheory.integral_integral_swap hF2_prod).trans
    (hmid.trans ((MeasureTheory.integral_integral_swap hG2_prod).trans hrhs)))⟩

/-- **All-Order Monotone Tonelli Collar Continuation & `iterErfcR` Kernel Identity (`GRH49a.1`):**
    1. Every normalized debit tower `normalizedDebitTower k B` stays nonnegative (`0 ≤ B_k(t)`),
       uniformly bounded by `M`, continuous on `[0, ∞)`, and integrable on `(0, ∞)`;
    2. Exact Tonelli mass-decay identity at every step:
       `∫_0^∞ B_{k+1}(t) dt = ∫_0^∞ (1 - e^{-s/2}) B_k(s) ds ≤ ∫_0^∞ B_k(s) ds`, hence
       `∫_0^∞ B_{k₀ + n}(t) dt ≤ ∫_0^∞ B_{k₀}(t) dt` for ALL `k₀, n : ℕ`;
    3. Exact `iterErfcR` normalized kernel recurrence linking `M_D^{PX,(k+1)}(e^{-t})` to `normalizedDebitStep`. -/
theorem normalizedDebit_step_recurrence_and_tonelli_mass_decay :
    (∀ (k₀ n : ℕ) (B : ℝ → ℝ) {M : ℝ},
      ContinuousOn B (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ B t ∧ B t ≤ M) →
      IntegrableOn B (Set.Ioi 0) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ normalizedDebitTower (k₀ + n) B t ∧ normalizedDebitTower (k₀ + n) B t ≤ M) ∧
      IntegrableOn (normalizedDebitTower (k₀ + n) B) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (k₀ + 1) B t) =
        (∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-(s / 2))) * normalizedDebitTower k₀ B s) ∧
      (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (k₀ + n) B t) ≤
        ∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower k₀ B t) ∧
    (∀ (k : ℕ) (y t : ℝ),
      Real.exp (t / 2) / (2 : ℝ) ^ (k + 1) * iterErfcR (k + 1) (y * Real.exp (t / 2)) =
        normalizedDebitStep
          (fun s => Real.exp (s / 2) / (2 : ℝ) ^ k * iterErfcR k (y * Real.exp (s / 2))) t) := by
  have hbase : ∀ (m : ℕ) (B : ℝ → ℝ) {M : ℝ},
      ContinuousOn B (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → 0 ≤ B t ∧ B t ≤ M) → IntegrableOn B (Set.Ioi 0) →
      ContinuousOn (normalizedDebitTower m B) (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ normalizedDebitTower m B t ∧ normalizedDebitTower m B t ≤ M) ∧
      IntegrableOn (normalizedDebitTower m B) (Set.Ioi 0) := by
    intro m B M hc hbm hint0
    induction m with
    | zero => exact ⟨hc, hbm, hint0⟩
    | succ r ih =>
      obtain ⟨hcr, hbr, hintr⟩ := ih
      have hc' := debitStep_continuousOn hcr (fun t ht => (hbr t ht).1) (fun t ht => (hbr t ht).2)
      have hb' := (debitStep_bounded_and_nonneg hcr (fun t ht => (hbr t ht).1) (fun t ht => (hbr t ht).2)).1
      have hi' := (debitStep_mass_identity hcr (fun t ht => (hbr t ht).1) hintr).1
      exact ⟨hc', hb', hi'⟩
  have hstep_mass : ∀ (m : ℕ) (B : ℝ → ℝ) {M : ℝ},
      ContinuousOn B (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → 0 ≤ B t ∧ B t ≤ M) → IntegrableOn B (Set.Ioi 0) →
      (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (m + 1) B t) =
        (∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-(s / 2))) * normalizedDebitTower m B s) ∧
      (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (m + 1) B t) ≤
        ∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower m B t := by
    intro m B M hc hbm hint0
    obtain ⟨hcm, hbm', hintm⟩ := hbase m B hc hbm hint0
    have hid := (debitStep_mass_identity hcm (fun t ht => (hbm' t ht).1) hintm).2
    have hid' : (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (m + 1) B t) =
        ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-(s / 2))) * normalizedDebitTower m B s := hid
    refine ⟨hid', ?_⟩
    rw [hid']
    have hmul_int : IntegrableOn (fun s : ℝ => (1 - Real.exp (-(s / 2))) * normalizedDebitTower m B s) (Set.Ioi 0) :=
      hintm.mono' ((continuous_const.sub (Real.continuous_exp.comp (continuous_id.div_const 2).neg)).aestronglyMeasurable.mul
        (hcm.mono Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi))
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
          have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
          have hex : 0 ≤ 1 - Real.exp (-(s / 2)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          have hle1 : 1 - Real.exp (-(s / 2)) ≤ 1 := by linarith [Real.exp_pos (-(s / 2))]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hex, abs_of_nonneg (hbm' s hs0).1]
          exact mul_le_of_le_one_left (hbm' s hs0).1 hle1)
    refine setIntegral_mono_on hmul_int hintm measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    have hle1 : 1 - Real.exp (-(s / 2)) ≤ 1 := by linarith [Real.exp_pos (-(s / 2))]
    exact mul_le_of_le_one_left (hbm' s hs0).1 hle1
  refine ⟨fun k₀ n B {M} hc hbm hint0 => ?_, fun k y t => ?_⟩
  · obtain ⟨_, hbd_kn, hint_kn⟩ := hbase (k₀ + n) B hc hbm hint0
    have hdec_aux : ∀ m : ℕ,
        (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (k₀ + m) B t) ≤
          ∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower k₀ B t := fun m => by
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [← add_assoc]
        exact le_trans (hstep_mass (k₀ + r) B hc hbm hint0).2 ihr
    exact ⟨hbd_kn, hint_kn, (hstep_mass k₀ B hc hbm hint0).1, hdec_aux n⟩
  · unfold normalizedDebitStep
    rw [pow_succ, show Real.exp (t / 2) / ((2 : ℝ) ^ k * 2) =
      (1 / 2 : ℝ) * (Real.exp (t / 2) / (2 : ℝ) ^ k) by ring, mul_assoc]
    congr 1
    conv_lhs => unfold iterErfcR
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have hex : Real.exp (-(u / 2)) * Real.exp ((t + u) / 2) = Real.exp (t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have harg : (y * Real.exp (t / 2)) * Real.exp (u / 2) = y * Real.exp ((t + u) / 2) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [harg, show Real.exp (-(u / 2)) * (Real.exp ((t + u) / 2) / (2 : ℝ) ^ k *
        iterErfcR k (y * Real.exp ((t + u) / 2))) =
      ((Real.exp (-(u / 2)) * Real.exp ((t + u) / 2)) / (2 : ℝ) ^ k) *
        iterErfcR k (y * Real.exp ((t + u) / 2)) by ring, hex]

-- ============================================================================
-- SECTION 2: JENSEN COLLAR THRESHOLD, ALL-ORDER CONTINUATION & SPLIT-DESERT
-- ============================================================================

/-- **Convexity Inequality & All-`k ≥ k₀`, All-`σ ∈ (1/2, 1)` Collar Sign Continuation (`GRH49a.2`):**
    1. `∀ μ ≥ 0, ∀ β ∈ [0, 1/2], exp(-2 β μ) ≤ 1 - 2 β (1 - exp(-μ))`;
    2. If `∫_0^∞ B_{k₀}(t) dt < 2 (1 - exp(-μ))` below Jensen's threshold, then for EVERY later
       depth `k₀ + n` (`∀ n : ℕ`) and EVERY interior `σ ∈ (1/2, 1)`:
       `0 < b < A_{p, k₀ + n}(σ)` and strict negative collar ratio `b * A_o / A_{p, k₀ + n} - 1 < 0`;
    3. `GRH47a` Split-Desert (`δ = 2`) total debit mass bound `∫_0^∞ B(t) dt ≤ (2/3) * U_SD(2)`. -/
theorem jensen_zetaRatio_bound_and_allOrder_collar_sign_continuation :
    (∀ {μ β : ℝ}, 0 ≤ μ → 0 ≤ β → β ≤ 1 / 2 →
      Real.exp (-(2 * β * μ)) ≤ 1 - 2 * β * (1 - Real.exp (-μ))) ∧
    (∀ (k₀ : ℕ) (B₀ : ℝ → ℝ) {M μ : ℝ},
      ContinuousOn B₀ (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ B₀ t ∧ B₀ t ≤ M) →
      IntegrableOn B₀ (Set.Ioi 0) →
      0 ≤ μ →
      (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower k₀ B₀ t) < 2 * (1 - Real.exp (-μ)) →
      ∀ (n : ℕ) {σ b A_o : ℝ}, 1 / 2 < σ → σ < 1 →
        0 < b → b ≤ Real.exp (-(2 * (1 - σ) * μ)) → A_o ≤ 1 →
        let β := 1 - σ
        let A_p := 1 - β * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(β * t)) * normalizedDebitTower (k₀ + n) B₀ t
        0 < A_p ∧ b < A_p ∧ b * A_o / A_p - 1 < 0) ∧
    (∀ (B : ℝ → ℝ) (U_SD : ℝ), 0 ≤ U_SD →
      AEStronglyMeasurable B (volume.restrict (Set.Ioi 0)) →
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ B t ∧ B t ≤ U_SD * Real.exp (-(3 / 2 : ℝ) * t)) →
      (∫ t in Set.Ioi (0 : ℝ), B t) ≤ (2 / 3 : ℝ) * U_SD) := by
  have hconv_ineq : ∀ {μ β : ℝ}, 0 ≤ μ → 0 ≤ β → β ≤ 1 / 2 →
      Real.exp (-(2 * β * μ)) ≤ 1 - 2 * β * (1 - Real.exp (-μ)) := by
    intro μ β _hμ hβ0 hβ1
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-μ))
      (by linarith : 0 ≤ 1 - 2 * β) (by linarith : 0 ≤ 2 * β) (by ring : (1 - 2 * β) + 2 * β = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    rw [show -(2 * β * μ) = 2 * β * -μ by ring,
      show 1 - 2 * β * (1 - Real.exp (-μ)) = (1 - 2 * β) + 2 * β * Real.exp (-μ) by ring]
    exact hc
  refine ⟨hconv_ineq, ?_, fun B U_SD hU hmeas hbd => ?_⟩
  · intro k₀ B₀ M μ hc hbm hint0 hμ hmass n σ b A_o hσ_lo hσ_lt hb0 hb_le hAo β A_p
    have hcont := normalizedDebit_step_recurrence_and_tonelli_mass_decay.1 k₀ n B₀ hc hbm hint0
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    have hβ_le : β ≤ 1 / 2 := by dsimp only [β]; linarith
    have hkn_int : IntegrableOn (fun t : ℝ => Real.exp (-(β * t)) * normalizedDebitTower (k₀ + n) B₀ t) (Set.Ioi 0) := by
      refine hcont.2.1.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul
        hcont.2.1.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hcont.1 t ht0).1]
      exact mul_le_of_le_one_left (hcont.1 t ht0).1 (Real.exp_le_one_iff.mpr (by nlinarith))
    have hweighted_le : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(β * t)) * normalizedDebitTower (k₀ + n) B₀ t) ≤
        ∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (k₀ + n) B₀ t := by
      refine setIntegral_mono_on hkn_int hcont.2.1 measurableSet_Ioi fun t ht => ?_
      exact mul_le_of_le_one_left (hcont.1 t (Set.mem_Ioi.mp ht).le).1
        (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht]))
    have hmass_kn : (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (k₀ + n) B₀ t) < 2 * (1 - Real.exp (-μ)) :=
      lt_of_le_of_lt hcont.2.2.2 hmass
    have hβm : β * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(β * t)) * normalizedDebitTower (k₀ + n) B₀ t) <
        2 * β * (1 - Real.exp (-μ)) := by
      calc β * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(β * t)) * normalizedDebitTower (k₀ + n) B₀ t)
          ≤ β * (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (k₀ + n) B₀ t) :=
            mul_le_mul_of_nonneg_left hweighted_le hβ_pos.le
        _ < β * (2 * (1 - Real.exp (-μ))) := mul_lt_mul_of_pos_left hmass_kn hβ_pos
        _ = 2 * β * (1 - Real.exp (-μ)) := by ring
    have hconv := hconv_ineq hμ hβ_pos.le hβ_le
    have hb_lt_Ap : b < A_p := by
      dsimp only [A_p]
      linarith [hb_le, hconv, hβm]
    have hAp_pos : 0 < A_p := lt_trans hb0 hb_lt_Ap
    have hratio : b * A_o / A_p - 1 < 0 := by
      have hmul : b * A_o ≤ b * 1 := mul_le_mul_of_nonneg_left hAo hb0.le
      have hdiv : b * A_o / A_p ≤ b / A_p := div_le_div_of_nonneg_right (by linarith) hAp_pos.le
      have hb_div : b / A_p < 1 := (div_lt_one hAp_pos).mpr hb_lt_Ap
      linarith
    exact ⟨hAp_pos, hb_lt_Ap, hratio⟩
  · have hdom : IntegrableOn (fun t : ℝ => U_SD * Real.exp (-(3 / 2 : ℝ) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) 0).const_mul U_SD
    have hintB : IntegrableOn B (Set.Ioi 0) :=
      hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbd t ht).1]; exact (hbd t ht).2)
    have hle := setIntegral_mono_on hintB hdom measurableSet_Ioi fun t ht => (hbd t ht).2
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) 0] at hle
    norm_num at hle
    linarith

-- ============================================================================
-- SECTION 3: TOWER-INDEPENDENT ABEL GATE & `RH-GUARD-28` CROSSING
-- ============================================================================

/-- **Tower-Independent Abel Character-Sum Positivity Gate & Interpolation (`GRH49a.3`):**
    1. On closed `σ ∈ [1/2, 1]`, `L_val / σ = I_fin + h T^{-σ}/σ + E_tail` with `|E_tail| ≤ B T^{-σ-1}`
       and `0 < I_fin + h T^{-σ}/σ - B T^{-σ-1}` guarantees `0 < L_val ∧ L_val ≠ 0`;
    2. Linear interpolation + uniform second-derivative margin `(1/8) M₂ (s₁ - s₀)^2` certifies positivity
       across the entire closed subinterval `[s₀, s₁]`. -/
theorem abel_characterSum_realAxis_positivity_gate :
    (∀ {σ T h B L_val I_fin E_tail : ℝ},
      (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ T → 0 < h → 0 ≤ B →
      L_val / σ = I_fin + h * T ^ (-σ) / σ + E_tail →
      |E_tail| ≤ B * T ^ (-σ - 1) →
      0 < I_fin + h * T ^ (-σ) / σ - B * T ^ (-σ - 1) →
      0 < L_val ∧ L_val ≠ 0) ∧
    (∀ {s₀ s₁ m₀ m₁ M₂ : ℝ} (f : ℝ → ℝ),
      s₀ < s₁ → m₀ ≤ f s₀ → m₁ ≤ f s₁ → 0 ≤ M₂ →
      (∀ s ∈ Set.Icc s₀ s₁,
        (1 - (s - s₀) / (s₁ - s₀)) * f s₀ + ((s - s₀) / (s₁ - s₀)) * f s₁ -
          M₂ * (s - s₀) * (s₁ - s) / 2 ≤ f s) →
      ∀ s ∈ Set.Icc s₀ s₁, min m₀ m₁ - M₂ * (s₁ - s₀) ^ 2 / 8 ≤ f s) := by
  refine ⟨fun {σ T h B L_val I_fin E_tail} hσ _ _ _ _ heq hE hpos => ?_,
    fun {s₀ s₁ m₀ m₁ M₂} f hlt hm₀ hm₁ hM₂ hquad s hs => ?_⟩
  · have hσ_pos : 0 < σ := by linarith
    have hE_lo : -(B * T ^ (-σ - 1)) ≤ E_tail := (abs_le.mp hE).1
    have hdiv_pos : 0 < L_val / σ := by linarith
    have hL_pos : 0 < L_val := (div_pos_iff_of_pos_right hσ_pos).mp hdiv_pos
    exact ⟨hL_pos, hL_pos.ne'⟩
  · have hs_lo : 0 ≤ s - s₀ := sub_nonneg.mpr hs.1
    have hs_hi : 0 ≤ s₁ - s := sub_nonneg.mpr hs.2
    have hden : 0 < s₁ - s₀ := sub_pos.mpr hlt
    set θ : ℝ := (s - s₀) / (s₁ - s₀)
    have hθ0 : 0 ≤ θ := div_nonneg hs_lo hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith [hs.2])
    have hlin_min : min m₀ m₁ ≤ (1 - θ) * f s₀ + θ * f s₁ := by
      have h1 : (1 - θ) * min m₀ m₁ ≤ (1 - θ) * f s₀ :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) hm₀) (by linarith)
      have h2 : θ * min m₀ m₁ ≤ θ * f s₁ :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) hm₁) hθ0
      linarith
    have hquad_prod : (s - s₀) * (s₁ - s) ≤ (s₁ - s₀) ^ 2 / 4 := by
      have hsq : 0 ≤ ((s - s₀) - (s₁ - s)) ^ 2 := sq_nonneg _
      nlinarith
    have hrem_le : M₂ * (s - s₀) * (s₁ - s) / 2 ≤ M₂ * (s₁ - s₀) ^ 2 / 8 := by
      have h1 : M₂ * ((s - s₀) * (s₁ - s)) ≤ M₂ * ((s₁ - s₀) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hquad_prod hM₂
      linarith
    linarith [hquad s hs]

/-- **`RH-GUARD-28` Denominator Zero-Crossing & Even-Reflection Collar Defect (`GRH49a.4`):**
    1. Whenever `A_p` is continuous on `[σ₁, σ₂]` with `A_p σ₁ < 0 < A_p σ₂`, `∃ σ_* ∈ [σ₁, σ₂], A_p σ_* = 0`
       (explaining the genuine signed-collar pole at `D = 462,883, k = 0` between `5/8` and `3/4`);
    2. Exact two-sided vs. one-sided even-reflection collar defect identity. -/
theorem rh_guard28_denom_sign_flip_and_even_reflection_obstruction :
    (∀ {σ₁ σ₂ : ℝ} (A_p : ℝ → ℝ), σ₁ ≤ σ₂ →
      ContinuousOn A_p (Set.Icc σ₁ σ₂) → A_p σ₁ < 0 → 0 < A_p σ₂ →
      ∃ σ_star ∈ Set.Icc σ₁ σ₂, A_p σ_star = 0) ∧
    (∀ (I_px I_raw C_oneSide ζ_inv : ℝ),
      I_px = ζ_inv * I_raw - C_oneSide →
      |2 * I_px - ζ_inv * (2 * I_raw)| = 2 * |C_oneSide|) := by
  refine ⟨fun {σ₁ σ₂} A_p hle hcont hneg hpos => ?_, fun I_px I_raw C ζ_inv hrel => ?_⟩
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (A_p σ₁) (A_p σ₂) := ⟨hneg.le, hpos.le⟩
    exact intermediate_value_Icc hle hcont h0_mem
  · rw [hrel, show 2 * (ζ_inv * I_raw - C) - ζ_inv * (2 * I_raw) = -(2 * C) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num)]

end

#print axioms normalizedDebit_step_recurrence_and_tonelli_mass_decay
#print axioms jensen_zetaRatio_bound_and_allOrder_collar_sign_continuation
#print axioms abel_characterSum_realAxis_positivity_gate
#print axioms rh_guard28_denom_sign_flip_and_even_reflection_obstruction

end ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExMonotoneCollarContinuationAndAbelGate
