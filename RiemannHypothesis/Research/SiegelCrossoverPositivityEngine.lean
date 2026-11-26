module

public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
public import TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SiegelCrossoverPositivityEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

@[expose] public section

-- ============================================================================
-- SECTION 1: TIER A POINTWISE MONOTONE-DOMINANCE POSITIVITY (`GRH3b.2`)
-- ============================================================================

/-- **`GRH3b.2` (Tier A Pointwise Monotone Dominance Criterion — Zero Integrals, Zero Boxes):**
    If at threshold `t₀ > 0` the finite negative-channel sum (cutoff `M`) plus exact geometric tail
    is `< 1`, then `0 < realParityTheta D χZ ε t` for ALL `t ≥ t₀`.
    In particular, when `t₀ = 1`, this immediately discharges `NoSiegelZeroPositivityContract`! -/
theorem tierA_monotone_dominance_positivity {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (M : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    let w : ℕ → ℝ := fun n => match ε with | .even0 => 1 | .odd1 => (n : ℝ)
    let A : ℕ := M + 2
    let q : ℝ := Real.exp (-Real.pi * ((2 * A + 1 : ℕ) : ℝ) * t₀ / (D : ℝ))
    let E0 : ℝ := Real.exp (-Real.pi * ((A : ℝ) ^ 2 - 1) * t₀ / (D : ℝ))
    let tail : ℝ := match ε with | .even0 => E0 / (1 - q) | .odd1 => E0 * ((A : ℝ) / (1 - q) + q / (1 - q) ^ 2)
    (∑ k ∈ Finset.range M, (if χZ (k + 2 : ℕ) = -1 then w (k + 2) else 0) *
      Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ))) + tail < 1 →
    (∀ t : ℝ, t₀ ≤ t → 0 < realParityTheta D χZ ε t) ∧
    (t₀ = 1 → NoSiegelZeroPositivityContract (completedCharAbsorber D χZ ε)) := by
  dsimp only
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨_, h1, habs, _, _, _⟩ := isRealCharLift_props hD2 hlift
  set ε : CharParity := if χ.Even then .even0 else .odd1
  set w : ℕ → ℝ := fun n => match ε with | .even0 => 1 | .odd1 => (n : ℝ)
  set A : ℕ := M + 2
  set q : ℝ := Real.exp (-Real.pi * ((2 * A + 1 : ℕ) : ℝ) * t₀ / (D : ℝ))
  set E0 : ℝ := Real.exp (-Real.pi * ((A : ℝ) ^ 2 - 1) * t₀ / (D : ℝ))
  set tail : ℝ := match ε with | .even0 => E0 / (1 - q) | .odd1 => E0 * ((A : ℝ) / (1 - q) + q / (1 - q) ^ 2)
  have hw_le_self : ∀ n : ℕ, 1 ≤ n → w n ≤ (n : ℝ) := fun n hn => by
    by_cases he : χ.Even <;> simp only [w, ε, he, ↓reduceIte]
    · exact_mod_cast hn
    · exact le_rfl
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n => by
    by_cases he : χ.Even <;> simp only [w, ε, he, ↓reduceIte]
    · norm_num
    · exact Nat.cast_nonneg n
  intro hlt
  have hpos_all : ∀ t : ℝ, t₀ ≤ t → 0 < realParityTheta D χZ ε t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hmatch : realParityTheta D χZ ε t = 2 * ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * w (n + 1) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := by
      by_cases he : χ.Even <;> simp only [realParityTheta, w, ε, he, ↓reduceIte, mul_one]
    rw [hmatch]
    have hsum : Summable (fun n : ℕ => (χZ (n + 1 : ℕ) : ℝ) * w (n + 1) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) := by
      refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht_pos) hD_pos) 1) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hw_nn _), pow_one,
        show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * t / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (habs _) (hw_le_self _ (Nat.succ_pos n)) (hw_nn _) zero_le_one).trans (by rw [one_mul]))
        (Real.exp_pos _).le
    rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have hterm0 : (χZ (0 + 1 : ℕ) : ℝ) * w (0 + 1) * Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) =
        Real.exp (-Real.pi * t / (D : ℝ)) := by
      have hw1 : w 1 = 1 := by by_cases he : χ.Even <;> simp [w, ε, he]
      have hχ1 : χZ ((0 + 1 : ℕ) : ℤ) = 1 := by simpa using h1
      rw [hχ1, zero_add, hw1, Int.cast_one, Nat.cast_one, one_mul, one_mul, one_pow, mul_one]
    rw [hterm0]
    let negT : ℕ → ℝ := fun k => (if χZ (k + 2 : ℕ) = -1 then w (k + 2) else 0) *
      Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ))
    have hneg_sum : Summable negT := by
      refine Summable.of_nonneg_of_le (fun k => by
        dsimp only [negT]; split_ifs <;> [exact mul_nonneg (hw_nn _) (Real.exp_pos _).le; simp])
        (fun k => ?_) ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht₀) hD_pos) 1).comp_injective
          (add_left_injective 1) |>.mul_left (Real.exp (Real.pi * t₀ / (D : ℝ))))
      dsimp only [negT, Function.comp_apply]
      have hfactor : Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) =
          Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((k + 1 + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hw : (if χZ (k + 2 : ℕ) = -1 then w (k + 2) else 0) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
        split_ifs
        · exact hw_le_self (k + 2) (by linarith)
        · exact Nat.cast_nonneg _
      rw [hfactor, pow_one]
      calc (if χZ (k + 2 : ℕ) = -1 then w (k + 2) else 0) *
              (Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((k + 1 + 1 : ℕ) : ℝ) ^ 2))
          ≤ ((k + 1 + 1 : ℕ) : ℝ) *
              (Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((k + 1 + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hw (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (Real.pi * t₀ / (D : ℝ)) *
              (((k + 1 + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((k + 1 + 1 : ℕ) : ℝ) ^ 2)) := by ring
    have hdom : (∑' k : ℕ, negT k) < 1 := by
      rw [← hneg_sum.sum_add_tsum_nat_add M]
      have htail_le : (∑' j : ℕ, negT (j + M)) ≤ tail := by
        have hwt := weighted_gaussian_tail_bound hD1 A 1 t₀ (by dsimp only [A]; linarith) ht₀
        have hbound_j : ∀ j : ℕ, negT (j + M) ≤ w (A + j) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) := fun j => by
          dsimp only [negT]; rw [show j + M + 2 = A + j by dsimp only [A]; ring]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          split_ifs; exact le_rfl; exact hw_nn _
        have hsum_rhs : Summable (fun j : ℕ => w (A + j) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ))) := by
          refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hw_nn _) (Real.exp_pos _).le) (fun j => ?_)
            ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht₀) hD_pos) 1).comp_injective
              (add_left_injective (M + 1)) |>.mul_left (Real.exp (Real.pi * t₀ / (D : ℝ))))
          dsimp only [Function.comp_apply]
          have hfac : Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) =
              Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((j + (M + 1) + 1 : ℕ) : ℝ) ^ 2) := by
            rw [← Real.exp_add]; congr 1; dsimp only [A]; push_cast; ring
          have hw : w (A + j) ≤ ((j + (M + 1) + 1 : ℕ) : ℝ) := by
            rw [show A + j = j + (M + 1) + 1 by dsimp only [A]; ring]
            exact hw_le_self _ (Nat.succ_pos _)
          rw [hfac, pow_one]
          calc w (A + j) * (Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((j + (M + 1) + 1 : ℕ) : ℝ) ^ 2))
              ≤ ((j + (M + 1) + 1 : ℕ) : ℝ) *
                  (Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((j + (M + 1) + 1 : ℕ) : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hw (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = Real.exp (Real.pi * t₀ / (D : ℝ)) *
                  (((j + (M + 1) + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((j + (M + 1) + 1 : ℕ) : ℝ) ^ 2)) := by ring
        refine (Summable.tsum_le_tsum hbound_j (hneg_sum.comp_injective (add_left_injective M)) hsum_rhs).trans ?_
        by_cases he : χ.Even
        · simp only [w, tail, ε, he, ↓reduceIte, one_mul]; exact hwt.1
        · simp only [w, tail, ε, he, ↓reduceIte]; exact hwt.2
      linarith
    have hlow_k : ∀ k : ℕ, -Real.exp (-Real.pi * t / (D : ℝ)) * negT k ≤
        (χZ (k + 1 + 1 : ℕ) : ℝ) * w (k + 1 + 1) * Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := fun k => by
      dsimp only [negT]
      have hexp_split : Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) =
          Real.exp (-Real.pi * t / (D : ℝ)) * Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t / (D : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_mono : Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t / (D : ℝ)) ≤
          Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq1 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by
          have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by linarith : 2 ≤ k + 2)
          nlinarith
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (mul_nonneg Real.pi_pos.le hsq1)) hD_pos.le
        linarith [show -Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t / (D : ℝ) = -(Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t / (D : ℝ)) by ring,
          show -Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ) = -(Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) by ring]
      change _ ≤ (χZ (k + 2 : ℕ) : ℝ) * w (k + 2) * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
      rw [hexp_split]
      rcases hlift.2 ((k + 2 : ℕ) : ℤ) with hc | hc | hc
      · simp only [hc, Int.cast_zero, zero_mul, show ¬ ((0 : ℤ) = -1) by norm_num, ↓reduceIte, mul_zero]; exact le_rfl
      · simp only [hc, Int.cast_one, one_mul, show ¬ ((1 : ℤ) = -1) by norm_num, ↓reduceIte, zero_mul, mul_zero]
        exact mul_nonneg (hw_nn _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      · simp only [hc, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_mono (hw_nn (k + 2)))
          (Real.exp_pos (-Real.pi * t / (D : ℝ))).le
        have hmul : w (k + 2) * (Real.exp (-(Real.pi * t) / (D : ℝ)) * Real.exp (-(Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t) / (D : ℝ))) ≤
            Real.exp (-(Real.pi * t) / (D : ℝ)) * (w (k + 2) * Real.exp (-(Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀) / (D : ℝ))) := by
          simpa only [neg_mul, mul_left_comm] using hstep
        exact neg_le_neg hmul
    have hts_ge := Summable.tsum_le_tsum hlow_k (hneg_sum.mul_left (-Real.exp (-Real.pi * t / (D : ℝ))))
      (hsum.comp_injective (add_left_injective 1))
    rw [tsum_mul_left] at hts_ge
    nlinarith [Real.exp_pos (-Real.pi * t / (D : ℝ))]
  refine ⟨hpos_all, fun ht1 A hA0 hA14 => ?_⟩
  subst ht1
  have ⟨hintR, hre_eq⟩ := (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).2.1 hA0 hA14
  rw [hre_eq]
  set f : ℝ → ℝ := fun t => realParityTheta D χZ ε t * t ^ (match ε with | .even0 => -(3 / 4 : ℝ) | .odd1 => -(1 / 4 : ℝ)) *
    Real.cosh (Real.sqrt (1 / 4 - A) * ((1 / 2 : ℝ) * Real.log t))
  have hf_pos : ∀ t : ℝ, 1 ≤ t → 0 < f t := fun t ht =>
    mul_pos (mul_pos (hpos_all t ht) (Real.rpow_pos_of_pos (by linarith) _)) (Real.cosh_pos _)
  have hcont_f : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht => Set.mem_Ioi.mpr (by linarith [ht.1])
    exact (((realParityTheta_continuousOn_and_exp_bound hD1 habs ε).1.mono hsub).mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne')).mul
      (Real.continuous_cosh.comp_continuousOn (continuousOn_const.mul (continuousOn_const.mul
        (Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne'))))
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont_f
  have hc_pos : 0 < f t_min := hf_pos t_min ht_min_mem.1
  have hle_Ioc : f t_min ≤ ∫ t in Set.Ioc (1 : ℝ) 2, f t := by
    have hconst : (∫ _ in Set.Ioc (1 : ℝ) 2, f t_min) = f t_min := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hintR.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1)) measurableSet_Ioc fun t ht => ht_min ⟨ht.1.le, ht.2⟩
  have hle_Ioi : (∫ t in Set.Ioc (1 : ℝ) 2, f t) ≤ ∫ t in Set.Ioi (1 : ℝ), f t :=
    setIntegral_mono_set hintR
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hf_pos t (Set.mem_Ioi.mp ht).le).le)
      (Eventually.of_forall fun t ht => Set.mem_Ioi.mpr ht.1)
  change 0 < ∫ t in Set.Ioi (1 : ℝ), f t
  linarith

-- ============================================================================
-- SECTION 2: TIER B UNIVERSAL A-ELIMINATION & 4TH-POWER RATIONAL BOX ENGINE
-- ============================================================================

/-- **`GRH3b.3a` (`m = 2` Scaled Sign Certificate for Odd Negative Boxes):** -/
theorem oddTheta_nonpos_on_Icc_of_m2_cert {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (hχ2 : χZ 2 = -1) (M : ℕ) (hM : 2 ≤ M) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    let A : ℕ := M + 1
    let q : ℝ := Real.exp (-Real.pi * ((2 * A + 1 : ℕ) : ℝ) * a / (D : ℝ))
    let E0 : ℝ := Real.exp (-Real.pi * ((A : ℝ) ^ 2 - 4) * a / (D : ℝ))
    let tail : ℝ := E0 * ((A : ℝ) / (1 - q) + q / (1 - q) ^ 2)
    let ub : ℝ := Real.exp (3 * Real.pi * b / (D : ℝ)) - 2 +
      (∑ n ∈ Finset.Icc 3 M,
        if χZ (n : ℤ) = 1 then (n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * a / (D : ℝ))
        else if χZ (n : ℤ) = -1 then -((n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * b / (D : ℝ)))
        else 0) + tail
    (ub ≤ 0 → ∀ t ∈ Set.Icc a b, realParityTheta D χZ .odd1 t ≤ 0) ∧
    (ub < 0 → ∀ t ∈ Set.Icc a b, realParityTheta D χZ .odd1 t < 0) := by
  dsimp only
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨_, h1, habs, _, _, _⟩ := isRealCharLift_props hD2 hlift
  set A : ℕ := M + 1
  set q : ℝ := Real.exp (-Real.pi * ((2 * A + 1 : ℕ) : ℝ) * a / (D : ℝ))
  set E0 : ℝ := Real.exp (-Real.pi * ((A : ℝ) ^ 2 - 4) * a / (D : ℝ))
  set tail : ℝ := E0 * ((A : ℝ) / (1 - q) + q / (1 - q) ^ 2)
  set ub : ℝ := Real.exp (3 * Real.pi * b / (D : ℝ)) - 2 +
    (∑ n ∈ Finset.Icc 3 M,
      if χZ (n : ℤ) = 1 then (n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * a / (D : ℝ))
      else if χZ (n : ℤ) = -1 then -((n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * b / (D : ℝ)))
      else 0) + tail
  have hkey : ∀ t ∈ Set.Icc a b, realParityTheta D χZ .odd1 t ≤ 2 * Real.exp (-4 * Real.pi * t / (D : ℝ)) * ub := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    set E4 : ℝ := Real.exp (-4 * Real.pi * t / (D : ℝ))
    let scaled : ℕ → ℝ := fun n => (χZ (n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ))
    have hsum_sc : Summable scaled := by
      refine Summable.of_norm_bounded ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht_pos) hD_pos) 1).mul_left
        (Real.exp (4 * Real.pi * t / (D : ℝ)))) fun n => ?_
      dsimp only [scaled]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _), pow_one,
        show Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ)) =
          Real.exp (4 * Real.pi * t / (D : ℝ)) * Real.exp (-(Real.pi * t / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]
      calc |(χZ (n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) *
              (Real.exp (4 * Real.pi * t / (D : ℝ)) * Real.exp (-(Real.pi * t / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2))
          ≤ 1 * ((n + 1 : ℕ) : ℝ) *
              (Real.exp (4 * Real.pi * t / (D : ℝ)) * Real.exp (-(Real.pi * t / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (habs _) (Nat.cast_nonneg _))
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (4 * Real.pi * t / (D : ℝ)) *
              (((n + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * t / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by ring
    have hth_eq : realParityTheta D χZ .odd1 t = 2 * E4 * ∑' n : ℕ, scaled n := by
      unfold realParityTheta
      rw [show (∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) = E4 * ∑' n : ℕ, scaled n by
        rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
        dsimp only [scaled, E4]
        have hexp : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) =
            Real.exp (-4 * Real.pi * t / (D : ℝ)) * Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring]
      ring
    rw [hth_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← hsum_sc.sum_add_tsum_nat_add M]
    have hsplitM : (∑ n ∈ Finset.range M, scaled n) = scaled 0 + scaled 1 + ∑ n ∈ Finset.Icc 3 M, scaled (n - 1) := by
      have hsub : Finset.range M = insert 0 (insert 1 ((Finset.Icc 3 M).image (· - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
        constructor
        · intro hk; rcases k with _ | _ | k
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨k + 3, ⟨by linarith, by linarith⟩, by simp⟩)
        · rintro (rfl | rfl | ⟨n, ⟨hn3, hnM⟩, rfl⟩)
          · linarith
          · linarith
          · have := Nat.sub_add_cancel (by linarith : 1 ≤ n); linarith
      have h0not : 0 ∉ insert 1 ((Finset.Icc 3 M).image (· - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
        exact ⟨by norm_num, fun n ⟨hn3, _⟩ h0 => by have := Nat.sub_add_cancel (by linarith : 1 ≤ n); linarith⟩
      have h1not : 1 ∉ (Finset.Icc 3 M).image (· - 1) := by
        simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
        exact fun n ⟨hn3, _⟩ h1 => by have := Nat.sub_add_cancel (by linarith : 1 ≤ n); linarith
      have hinj : Set.InjOn (· - 1) (Finset.Icc 3 M : Set ℕ) := fun x hx y hy hxy => by
        have hx1 := Nat.sub_add_cancel (by linarith [(Finset.mem_Icc.mp hx).1] : 1 ≤ x)
        have hy1 := Nat.sub_add_cancel (by linarith [(Finset.mem_Icc.mp hy).1] : 1 ≤ y)
        linarith
      rw [hsub, Finset.sum_insert h0not, Finset.sum_insert h1not, Finset.sum_image hinj, add_assoc]
    have hs0 : scaled 0 ≤ Real.exp (3 * Real.pi * b / (D : ℝ)) := by
      dsimp only [scaled]
      have hχ1 : χZ ((0 + 1 : ℕ) : ℤ) = 1 := by simpa using h1
      rw [hχ1, zero_add, Nat.cast_one]; simp only [Int.cast_one, one_mul, one_pow]
      refine Real.exp_le_exp.mpr ?_
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity : (0 : ℝ) ≤ 3 * Real.pi)) hD_pos.le
      linarith [show -Real.pi * (1 - 4) * t / (D : ℝ) = 3 * Real.pi * t / (D : ℝ) by ring]
    have hs1 : scaled 1 = -2 := by
      dsimp only [scaled]; rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat, hχ2]; norm_num
    have hmid : (∑ n ∈ Finset.Icc 3 M, scaled (n - 1)) ≤ ∑ n ∈ Finset.Icc 3 M,
        (if χZ (n : ℤ) = 1 then (n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * a / (D : ℝ))
         else if χZ (n : ℤ) = -1 then -((n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * b / (D : ℝ)))
         else 0) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
      have hsq4 : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 4 := by
        have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        nlinarith
      dsimp only [scaled]; rw [Nat.sub_add_cancel (by linarith)]
      rcases hlift.2 (n : ℤ) with hc | hc | hc
      · simp [hc]
      · simp only [hc, Int.cast_one, one_mul, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 (mul_nonneg Real.pi_pos.le hsq4)) hD_pos.le
        linarith [show -Real.pi * ((n : ℝ) ^ 2 - 4) * t / (D : ℝ) = -(Real.pi * ((n : ℝ) ^ 2 - 4) * t / (D : ℝ)) by ring,
          show -Real.pi * ((n : ℝ) ^ 2 - 4) * a / (D : ℝ) = -(Real.pi * ((n : ℝ) ^ 2 - 4) * a / (D : ℝ)) by ring]
      · simp only [hc, show ¬ ((-1 : ℤ) = 1) by norm_num, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        have hexp : Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * b / (D : ℝ)) ≤
            Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * t / (D : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg Real.pi_pos.le hsq4)) hD_pos.le
          linarith [show -Real.pi * ((n : ℝ) ^ 2 - 4) * b / (D : ℝ) = -(Real.pi * ((n : ℝ) ^ 2 - 4) * b / (D : ℝ)) by ring,
            show -Real.pi * ((n : ℝ) ^ 2 - 4) * t / (D : ℝ) = -(Real.pi * ((n : ℝ) ^ 2 - 4) * t / (D : ℝ)) by ring]
        have hmul := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg (α := ℝ) n)
        exact neg_le_neg (by simpa only [neg_mul] using hmul)
    have htail : (∑' j : ℕ, scaled (j + M)) ≤ tail := by
      have hwt := (weighted_gaussian_tail_bound hD1 A 4 a (by dsimp only [A]; linarith) ha).2
      have hle_j : ∀ j : ℕ, scaled (j + M) ≤ ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) := fun j => by
        dsimp only [scaled]; rw [show j + M + 1 = A + j by dsimp only [A]; ring]
        have hsq4 : (0 : ℝ) ≤ ((A + j : ℕ) : ℝ) ^ 2 - 4 := by
          have : (3 : ℝ) ≤ ((A + j : ℕ) : ℝ) := by dsimp only [A]; exact_mod_cast (by linarith : 3 ≤ M + 1 + j)
          nlinarith
        have hexp : Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ)) ≤
            Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 (mul_nonneg Real.pi_pos.le hsq4)) hD_pos.le
          linarith [show -Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ) = -(Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ)) by ring,
            show -Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ) = -(Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) by ring]
        calc (χZ (A + j : ℕ) : ℝ) * ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ))
            ≤ 1 * ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (habs _)) (Nat.cast_nonneg _)) (Real.exp_pos _).le
          _ ≤ ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
      have hsum_rhs : Summable (fun j : ℕ => ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ))) :=
        ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ha) hD_pos) 1).comp_injective
          (add_left_injective M) |>.mul_left (Real.exp (4 * Real.pi * a / (D : ℝ)))).congr fun j => by
            dsimp only [Function.comp_apply]
            rw [pow_one, show j + M + 1 = A + j by dsimp only [A]; ring, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
            congr 2; ring
      exact (Summable.tsum_le_tsum hle_j (hsum_sc.comp_injective (add_left_injective M)) hsum_rhs).trans hwt
    dsimp only [ub]; linarith
  exact ⟨fun hub t ht => (hkey t ht).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hub),
    fun hub t ht => (hkey t ht).trans_lt (mul_neg_of_pos_of_neg (by positivity) hub)⟩

/-- **`GRH3b.3b` (Tight Gap Lower Bound for Odd Theta on `[a, b]`):** -/
theorem oddTheta_ge_neg_on_Icc_of_cutoff {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (M : ℕ) (hM : 1 ≤ M) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    let A : ℕ := M + 1
    let q : ℝ := Real.exp (-Real.pi * ((2 * A + 1 : ℕ) : ℝ) * a / (D : ℝ))
    let E0 : ℝ := Real.exp (-Real.pi * (A : ℝ) ^ 2 * a / (D : ℝ))
    let tail : ℝ := E0 * ((A : ℝ) / (1 - q) + q / (1 - q) ^ 2)
    let M_gap : ℝ := 2 * ((∑ n ∈ Finset.Icc 1 M,
      if χZ (n : ℤ) = -1 then (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * a / (D : ℝ)) else 0) +
      tail - (∑ n ∈ Finset.Icc 1 M,
      if χZ (n : ℤ) = 1 then (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * b / (D : ℝ)) else 0))
    ∀ t ∈ Set.Icc a b, -M_gap ≤ realParityTheta D χZ .odd1 t := by
  dsimp only
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨_, _, habs, _, _, _⟩ := isRealCharLift_props hD2 hlift
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  let term : ℕ → ℝ := fun n => (χZ (n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
  have hsum : Summable term := by
    refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht_pos) hD_pos) 1) fun n => ?_
    dsimp only [term]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _), pow_one,
      show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * t / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (habs _)) (Real.exp_pos _).le
  unfold realParityTheta
  change _ ≤ 2 * ∑' n : ℕ, term n
  rw [← hsum.sum_add_tsum_nat_add M]
  have hfin : (∑ n ∈ Finset.Icc 1 M, if χZ (n : ℤ) = 1 then (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * b / (D : ℝ)) else 0) -
      (∑ n ∈ Finset.Icc 1 M, if χZ (n : ℤ) = -1 then (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * a / (D : ℝ)) else 0) ≤
      ∑ n ∈ Finset.range M, term n := by
    rw [← Finset.sum_sub_distrib,
      show (∑ n ∈ Finset.range M, term n) = ∑ n ∈ Finset.Icc 1 M, term (n - 1) by
        refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by linarith, by linarith [Finset.mem_range.mp hk]⟩)
          (fun _ _ _ _ h => by linarith) (fun n hn => ⟨n - 1, Finset.mem_range.mpr (by
            have h1 := Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1; linarith [(Finset.mem_Icc.mp hn).2]),
            Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1⟩) (fun k _ => by simp)]
    refine Finset.sum_le_sum fun n hn => ?_
    dsimp only [term]; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1]
    rcases hlift.2 (n : ℤ) with hc | hc | hc
    · simp [hc]
    · simp only [hc, ↓reduceIte, show ¬ ((1 : ℤ) = -1) by norm_num, sub_zero, Int.cast_one, one_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg Real.pi_pos.le (sq_nonneg (n : ℝ)))) hD_pos.le
      linarith [show -Real.pi * (n : ℝ) ^ 2 * b / (D : ℝ) = -(Real.pi * (n : ℝ) ^ 2 * b / (D : ℝ)) by ring,
        show -Real.pi * (n : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * (n : ℝ) ^ 2 * t / (D : ℝ)) by ring]
    · simp only [hc, show ¬ ((-1 : ℤ) = 1) by norm_num, ↓reduceIte, zero_sub, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      have hexp : Real.exp (-Real.pi * (n : ℝ) ^ 2 * t / (D : ℝ)) ≤
          Real.exp (-Real.pi * (n : ℝ) ^ 2 * a / (D : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 (mul_nonneg Real.pi_pos.le (sq_nonneg (n : ℝ)))) hD_pos.le
        linarith [show -Real.pi * (n : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * (n : ℝ) ^ 2 * t / (D : ℝ)) by ring,
          show -Real.pi * (n : ℝ) ^ 2 * a / (D : ℝ) = -(Real.pi * (n : ℝ) ^ 2 * a / (D : ℝ)) by ring]
      have hmul := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg (α := ℝ) n)
      exact neg_le_neg (by simpa only [neg_mul] using hmul)
  have hwt := (weighted_gaussian_tail_bound hD1 (M + 1) 0 a (by linarith) ha).2
  simp only [sub_zero] at hwt
  have htail_ge : -(∑' j : ℕ, ((M + 1 + j : ℕ) : ℝ) * Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ))) ≤
      ∑' j : ℕ, term (j + M) := by
    rw [← tsum_neg]
    have hsum_rhs : Summable (fun j : ℕ => ((M + 1 + j : ℕ) : ℝ) * Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ))) :=
      (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ha) hD_pos) 1).comp_injective
        (add_left_injective M) |>.congr fun j => by
          dsimp only [Function.comp_apply]
          rw [pow_one, show j + M + 1 = M + 1 + j by ring]; congr 2; ring
    refine Summable.tsum_le_tsum (fun j => ?_) hsum_rhs.neg (hsum.comp_injective (add_left_injective M))
    dsimp only [term]; rw [show j + M + 1 = M + 1 + j by ring]
    have hch : -1 ≤ (χZ (M + 1 + j : ℕ) : ℝ) := (abs_le.mp (habs _)).1
    have hexp : Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤
        Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1
        (mul_nonneg Real.pi_pos.le (sq_nonneg ((M + 1 + j : ℕ) : ℝ)))) hD_pos.le
      linarith [show -Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) by ring,
        show -Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ) = -(Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ)) by ring]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg (α := ℝ) (M + 1 + j)))
      (Real.exp_pos (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ))).le
    have h2 := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg (α := ℝ) (M + 1 + j))
    linarith
  linarith

private theorem oddTheta_tw_integrable {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D}
    {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) :
    ContinuousOn (fun t : ℝ => realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun t : ℝ => realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) (Set.Ioi (1 : ℝ)) := by
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  have hce := realParityTheta_continuousOn_and_exp_bound hD1 habs .odd1
  have hcont : ContinuousOn (fun t : ℝ => realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) (Set.Ioi (0 : ℝ)) :=
    hce.1.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (Set.mem_Ioi.mp ht).ne')
  refine ⟨hcont, ?_⟩
  let C : ℝ := 2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos Real.pi_pos hD_pos)) 1).const_mul C).mono'
    ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
  calc |realParityTheta D χZ .odd1 t| * t ^ (-(1 / 4 : ℝ))
      ≤ (C * Real.exp (-Real.pi * t / (D : ℝ))) * 1 :=
        mul_le_mul (hce.2 ht1) (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num))
          (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = C * Real.exp (-(Real.pi / (D : ℝ)) * t) := by rw [mul_one]; congr 2; ring

/-- **`GRH3b.3c` (Universal `A`-Elimination Crossover-Split Engine + 4th-Power Rational Box Evaluators):** -/
theorem tierB_odd_crossover_box_positivity_engine {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (hodd : χ.Odd) :
    (∀ {r_a r_b : ℝ}, 1 ≤ r_a → r_a ≤ r_b →
      (∀ t ∈ Set.Icc (r_a ^ 4) (r_b ^ 4), realParityTheta D χZ .odd1 t ≤ 0) →
      (1 / r_a) * (oddThetaAntideriv D χZ (r_a ^ 4) - oddThetaAntideriv D χZ (r_b ^ 4)) ≤
        ∫ t in Set.Ioc (r_a ^ 4) (r_b ^ 4), realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) ∧
    (∀ {r_a r_b : ℝ}, 1 ≤ r_a → r_a ≤ r_b →
      (∀ t ∈ Set.Icc (r_a ^ 4) (r_b ^ 4), 0 ≤ realParityTheta D χZ .odd1 t) →
      (1 / r_b) * (oddThetaAntideriv D χZ (r_a ^ 4) - oddThetaAntideriv D χZ (r_b ^ 4)) ≤
        ∫ t in Set.Ioc (r_a ^ 4) (r_b ^ 4), realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) ∧
    (∀ {r₁ r₀ M_gap L_neg L_pos : ℝ}, 1 ≤ r₁ → r₁ ≤ r₀ → 0 ≤ M_gap →
      (∀ t ∈ Set.Icc (1 : ℝ) (r₁ ^ 4), realParityTheta D χZ .odd1 t ≤ 0) →
      (∀ t ∈ Set.Icc (r₁ ^ 4) (r₀ ^ 4), -M_gap ≤ realParityTheta D χZ .odd1 t) →
      (∀ t : ℝ, r₀ ^ 4 ≤ t → 0 ≤ realParityTheta D χZ .odd1 t) →
      L_neg ≤ (∫ t in Set.Ioc (1 : ℝ) (r₁ ^ 4), realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) →
      L_pos ≤ (∫ t in Set.Ioi (r₀ ^ 4), realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) →
      0 < L_neg - M_gap * ((4 / 3 : ℝ) * (r₀ ^ 3 - r₁ ^ 3)) + L_pos →
      NoSiegelZeroPositivityContract (completedCharAbsorber D χZ .odd1)) := by
  have hD1 : 1 ≤ D := by linarith
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  have hbr := realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift
  have ⟨hcont_tw, hint_tw_Ioi⟩ := oddTheta_tw_integrable hD2 hlift
  have hpow4_inv : ∀ r : ℝ, 0 < r → (r ^ 4) ^ (-(1 / 4 : ℝ)) = 1 / r := fun r hr => by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr.le, show ((4 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  refine ⟨?_, ?_, ?_⟩
  · intro r_a r_b hra hrab hneg
    have ha0 : 0 < r_a ^ 4 := by positivity
    have hab : r_a ^ 4 ≤ r_b ^ 4 := pow_le_pow_left₀ (by linarith) hrab 4
    rw [← hbr.2.2.2.1 ha0 hab, ← integral_const_mul]
    have hsub : Set.Icc (r_a ^ 4) (r_b ^ 4) ⊆ Set.Ioi (0 : ℝ) := fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le ha0 ht.1)
    have hint_l : IntegrableOn (fun t : ℝ => (1 / r_a) * realParityTheta D χZ .odd1 t) (Set.Ioc (r_a ^ 4) (r_b ^ 4)) :=
      (((realParityTheta_continuousOn_and_exp_bound hD1 habs .odd1).1.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _
    have hint_r : IntegrableOn (fun t : ℝ => realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) (Set.Ioc (r_a ^ 4) (r_b ^ 4)) :=
      (hcont_tw.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun t ht => ?_
    have hle_w : t ^ (-(1 / 4 : ℝ)) ≤ 1 / r_a := by
      rw [← hpow4_inv r_a (by linarith)]; exact Real.rpow_le_rpow_of_nonpos ha0 ht.1.le (by norm_num)
    nlinarith [hneg t ⟨ht.1.le, ht.2⟩]
  · intro r_a r_b hra hrab hpos
    have ha0 : 0 < r_a ^ 4 := by positivity
    have hab : r_a ^ 4 ≤ r_b ^ 4 := pow_le_pow_left₀ (by linarith) hrab 4
    rw [← hbr.2.2.2.1 ha0 hab, ← integral_const_mul]
    have hsub : Set.Icc (r_a ^ 4) (r_b ^ 4) ⊆ Set.Ioi (0 : ℝ) := fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le ha0 ht.1)
    have hint_l : IntegrableOn (fun t : ℝ => (1 / r_b) * realParityTheta D χZ .odd1 t) (Set.Ioc (r_a ^ 4) (r_b ^ 4)) :=
      (((realParityTheta_continuousOn_and_exp_bound hD1 habs .odd1).1.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _
    have hint_r : IntegrableOn (fun t : ℝ => realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) (Set.Ioc (r_a ^ 4) (r_b ^ 4)) :=
      (hcont_tw.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun t ht => ?_
    have hle_w : 1 / r_b ≤ t ^ (-(1 / 4 : ℝ)) := by
      rw [← hpow4_inv r_b (by linarith)]; exact Real.rpow_le_rpow_of_nonpos (lt_trans ha0 ht.1) ht.2 (by norm_num)
    nlinarith [hpos t ⟨ht.1.le, ht.2⟩]
  · intro r₁ r₀ M_gap L_neg L_pos hr1 hr10 hM0 hneg hgap hpos hLn hLp htot A hA0 hA14
    have hbr_A := hbr.2.1 hA0 hA14
    simp only [hodd.not_even, ↓reduceIte] at hbr_A
    rw [hbr_A.2]
    set r : ℝ := Real.sqrt (1 / 4 - A); set t₁ : ℝ := r₁ ^ 4; set t₀ : ℝ := r₀ ^ 4
    have ht1_ge : 1 ≤ t₁ := one_le_pow₀ hr1
    have ht10 : t₁ ≤ t₀ := pow_le_pow_left₀ (by linarith) hr10 4
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    set c₀ : ℝ := Real.cosh (r * ((1 / 2 : ℝ) * Real.log t₀))
    have hc₀_pos : 0 < c₀ := Real.cosh_pos _
    have hcosh_mono : ∀ {x y : ℝ}, 1 ≤ x → x ≤ y →
        Real.cosh (r * ((1 / 2 : ℝ) * Real.log x)) ≤ Real.cosh (r * ((1 / 2 : ℝ) * Real.log y)) := fun {x y} hx hxy => by
      rw [Real.cosh_eq, Real.cosh_eq]
      set X := Real.exp (r * ((1 / 2 : ℝ) * Real.log x)); set Y := Real.exp (r * ((1 / 2 : ℝ) * Real.log y))
      have hX1 : 1 ≤ X := Real.one_le_exp (mul_nonneg hr_nn (mul_nonneg (by norm_num) (Real.log_nonneg hx)))
      have hXY : X ≤ Y := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hxy) (by norm_num)) hr_nn)
      have hXpos : 0 < X := by linarith
      have hYpos : 0 < Y := by linarith
      rw [Real.exp_neg, Real.exp_neg]
      have hdiff : (Y + Y⁻¹) - (X + X⁻¹) = (Y - X) * (X * Y - 1) / (X * Y) := by field_simp [hXpos.ne', hYpos.ne']; ring
      have hnn : 0 ≤ (Y - X) * (X * Y - 1) / (X * Y) := div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos hXpos hYpos).le
      linarith
    set g : ℝ → ℝ := fun t => realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t))
    have hg_int : IntegrableOn g (Set.Ioi (1 : ℝ)) := hbr_A.1
    have hsplit1 : (∫ t in Set.Ioi (1 : ℝ), g t) = (∫ t in Set.Ioc (1 : ℝ) t₁, g t) + (∫ t in Set.Ioi t₁, g t) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1)) (hg_int.mono_set (Set.Ioi_subset_Ioi ht1_ge)),
        Set.Ioc_union_Ioi_eq_Ioi ht1_ge]
    have hsplit2 : (∫ t in Set.Ioi t₁, g t) = (∫ t in Set.Ioc t₁ t₀, g t) + (∫ t in Set.Ioi t₀, g t) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_of_le_of_lt ht1_ge ht.1)))
        (hg_int.mono_set (Set.Ioi_subset_Ioi (le_trans ht1_ge ht10))), Set.Ioc_union_Ioi_eq_Ioi ht10]
    have hI1 : c₀ * (∫ t in Set.Ioc (1 : ℝ) t₁, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) ≤
        ∫ t in Set.Ioc (1 : ℝ) t₁, g t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint_tw_Ioi.mono_set (s := Set.Ioc (1 : ℝ) t₁) (fun t ht => Set.mem_Ioi.mpr ht.1)).const_mul c₀)
        (hg_int.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1)) measurableSet_Ioc fun t ht => ?_
      have hth_np : realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hneg t ⟨ht.1.le, ht.2⟩) (Real.rpow_nonneg (by linarith [ht.1]) _)
      have hc_le : Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ c₀ := hcosh_mono ht.1.le (le_trans ht.2 ht10)
      dsimp only [g]; nlinarith
    have hI2 : -(c₀ * M_gap * ((4 / 3 : ℝ) * (r₀ ^ 3 - r₁ ^ 3))) ≤ ∫ t in Set.Ioc t₁ t₀, g t := by
      have hcont_rp : ContinuousOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Set.Icc t₁ t₀) :=
        ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1, ht1_ge] : (0 : ℝ) < t).ne'
      have hgap_int : (∫ t in Set.Ioc t₁ t₀, t ^ (-(1 / 4 : ℝ))) = (4 / 3 : ℝ) * (r₀ ^ 3 - r₁ ^ 3) := by
        rw [← intervalIntegral.integral_of_le ht10]
        have hder : ∀ x ∈ Set.uIcc t₁ t₀, HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * t ^ (3 / 4 : ℝ)) (x ^ (-(1 / 4 : ℝ))) x := by
          intro x hx; rw [Set.uIcc_of_le ht10] at hx
          have hx0 : x ≠ 0 := (by linarith [hx.1, ht1_ge] : (0 : ℝ) < x).ne'
          refine ((Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl hx0)).const_mul (4 / 3 : ℝ)).congr_deriv ?_
          rw [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num]; ring
        have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          (by rw [← Set.uIcc_of_le ht10] at hcont_rp; exact hcont_rp.intervalIntegrable)
        have h34 : ∀ x : ℝ, 0 < x → (x ^ 4) ^ (3 / 4 : ℝ) = x ^ 3 := fun x hx => by
          rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le, show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        rw [hval]; dsimp only [t₀, t₁]; rw [h34 r₀ (by linarith), h34 r₁ (by linarith)]; ring
      have hint_rp : IntegrableOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Set.Ioc t₁ t₀) :=
        hcont_rp.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← hgap_int, ← neg_mul, ← integral_const_mul]
      refine setIntegral_mono_on (hint_rp.const_mul (-(c₀ * M_gap)))
        (hg_int.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_of_le_of_lt ht1_ge ht.1))) measurableSet_Ioc fun t ht => ?_
      have hc_le : Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ c₀ := hcosh_mono (le_trans ht1_ge ht.1.le) ht.2
      have htw_pos : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith [ht.1, ht1_ge]) _
      have h1 := mul_le_mul_of_nonneg_right (hgap t ⟨ht.1.le, ht.2⟩) htw_pos
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.cosh_pos (r * ((1 / 2 : ℝ) * Real.log t))).le
      dsimp only [g]; nlinarith [mul_nonneg hM0 htw_pos]
    have hI3 : c₀ * (∫ t in Set.Ioi t₀, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) ≤
        ∫ t in Set.Ioi t₀, g t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint_tw_Ioi.mono_set (Set.Ioi_subset_Ioi (le_trans ht1_ge ht10))).const_mul c₀)
        (hg_int.mono_set (Set.Ioi_subset_Ioi (le_trans ht1_ge ht10))) measurableSet_Ioi fun t ht => ?_
      have hth_nn : 0 ≤ realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) :=
        mul_nonneg (hpos t (Set.mem_Ioi.mp ht).le) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht, ht1_ge, ht10]) _)
      have hc_ge : c₀ ≤ Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) := hcosh_mono (le_trans ht1_ge ht10) (Set.mem_Ioi.mp ht).le
      dsimp only [g]; nlinarith
    rw [hsplit1, hsplit2]; nlinarith

/-- Box-chaining helper for `Ioc` and `Ioi` lower bounds in `GRH3c`. -/
theorem oddTheta_weight_integral_split_and_tail_drop {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) :
    (∀ {a b c : ℝ}, 1 ≤ a → a ≤ b → b ≤ c →
      (∫ t in Set.Ioc a c, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) =
        (∫ t in Set.Ioc a b, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) +
        (∫ t in Set.Ioc b c, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ)))) ∧
    (∀ {a b : ℝ}, 1 ≤ a → a ≤ b →
      (∀ t : ℝ, b ≤ t → 0 ≤ realParityTheta D χZ .odd1 t) →
      (∫ t in Set.Ioc a b, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) ≤
        ∫ t in Set.Ioi a, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) := by
  have hint_Ioi := (oddTheta_tw_integrable hD2 hlift).2
  refine ⟨fun {a b c} ha hab hbc => ?_, fun {a b} ha hab hpos => ?_⟩
  · rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_Ioi.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_of_le_of_lt ha ht.1)))
      (hint_Ioi.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_of_le_of_lt (le_trans ha hab) ht.1))),
      Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  · have hsplit : (∫ t in Set.Ioi a, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) =
        (∫ t in Set.Ioc a b, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) +
        (∫ t in Set.Ioi b, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ))) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_Ioi.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_of_le_of_lt ha ht.1)))
        (hint_Ioi.mono_set (Set.Ioi_subset_Ioi (le_trans ha hab))), Set.Ioc_union_Ioi_eq_Ioi hab]
    have hnn : 0 ≤ ∫ t in Set.Ioi b, realParityTheta D χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (hpos t (Set.mem_Ioi.mp ht).le) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht, ha, hab]) _)
    linarith

-- ============================================================================
-- SECTION 3: ONE-WAY GATE 4 ↔ STAGE 10 SIEGEL PARITY WELD (`GRH3.4`)
-- ============================================================================

/-- **`GRH3b.5` (`GRH3.4` One-Way Cross-Conjecture Weld: Twin Primes Gate 4 ↔ Stage 10 `#119` & `#123`):** -/
theorem gate4_korial3_inert_champion_to_siegelZeroParityInterface_weld
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_inv : χ⁻¹ = χ) (hlift : IsRealCharLift D χ χZ)
    (S_mm : Finset ℕ) {q hi gap L_mm : ℕ}
    (hq2 : 2 ≤ q) (hhi : hi + gap < q ^ 3) (hLmm : L_mm ≤ S_mm.card)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χZ n = -1 ∧ χZ (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + gap))) :
    let χN : ℕ → ℤ := fun n => χZ n
    let P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χN p = 1)
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χN r = -1)
    let S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))
    let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
    let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + gap))).filter (fun n => (n + gap).minFac = r)).card
    (P_split.card ≤ splitPrimeCountUpTo χN ((hi + gap) / q)) ∧
    (splitPrimeCountUpTo χN (Nat.sqrt (hi + gap)) = 0 →
      InertSmall_lo + InertSmall_hi < L_mm + S_bothComp.card →
      ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap)) ∧
    (∀ {β₀ : ℝ}, 1 / 2 < β₀ → β₀ < 1 →
      ((realParityTheta D χZ (if χ.Even then .even0 else .odd1) 1 ≠ 0 ∧
          NoSiegelZeroPositivityContract (completedCharAbsorber D χZ (if χ.Even then .even0 else .odd1))) ∨
        (splitPrimeCountUpTo χN (Nat.sqrt (hi + gap)) = 0 ∧
          InertSmall_lo + InertSmall_hi < L_mm + S_bothComp.card)) →
      ∃ I : SiegelZeroParityInterface D χN,
        I.betaLower = β₀ ∧
        I.noExceptionalZero = (∀ σ : ℝ, β₀ ≤ σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
        I.parityBypassWitness = (∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap))) := by
  dsimp only
  obtain ⟨_, h1, _, _, _, hmul⟩ := isRealCharLift_props hD2 hlift
  have hdisc : IsDiscreteQuadChar (fun n : ℕ => χZ n) :=
    ⟨by simpa using h1, hmul, fun n => by
      rcases hlift.2 (n : ℤ) with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
  have hP_le : ((Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χZ p = 1)).card ≤
      splitPrimeCountUpTo (fun n : ℕ => χZ n) ((hi + gap) / q) := by
    unfold splitPrimeCountUpTo
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hI, hpr, h1⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hq2 (Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2⟩, hpr, h1⟩
  have hinert_surv : splitPrimeCountUpTo (fun n : ℕ => χZ n) (Nat.sqrt (hi + gap)) = 0 →
      (∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χZ r = -1),
        ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card) +
      (∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χZ r = -1),
        ((S_mm.filter (fun n => ¬ Nat.Prime (n + gap))).filter (fun n => (n + gap).minFac = r)).card) <
        L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))).card →
      ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap) := by
    intro hzero hlt
    have hno_sp : ∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + gap) → Nat.Prime p → χZ p ≠ 1 := fun p hqp hpsq hpr h1 => by
      have hmem : p ∈ (Finset.Icc 2 (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χZ r = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hq2 hqp, hpsq⟩, hpr, h1⟩
      unfold splitPrimeCountUpTo at hzero
      rw [Finset.card_eq_zero] at hzero; rw [hzero] at hmem; exact Finset.notMem_empty p hmem
    exact ((gate3b_gate4_korial3_origin_pinned_twin_survival_bridge S_mm hdisc hq2 hhi hLmm hS).2 hno_sp).2.2 hlt
  refine ⟨hP_le, hinert_surv, fun {β₀} hlo hhi hbranch => ?_⟩
  refine ⟨{
    betaLower := β₀,
    h_window := ⟨hlo, hhi⟩,
    noExceptionalZero := ∀ σ : ℝ, β₀ ≤ σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0,
    parityBypassWitness := ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap),
    h_dichotomy := by
      rcases hbranch with ⟨hth1, hpos⟩ | ⟨hzero, hlt⟩
      · exact Or.inl fun σ hβ h1 =>
          (unconditional_noSiegelZero_of_realTheta_cert hD2 h_prim h_inv hlift hth1 hpos).2.2.1 σ (lt_of_lt_of_le hlo hβ) h1
      · exact Or.inr (hinert_surv hzero hlt) }, rfl, rfl, rfl⟩

end

#print axioms tierA_monotone_dominance_positivity
#print axioms oddTheta_nonpos_on_Icc_of_m2_cert
#print axioms oddTheta_ge_neg_on_Icc_of_cutoff
#print axioms tierB_odd_crossover_box_positivity_engine
#print axioms oddTheta_weight_integral_split_and_tail_drop
#print axioms gate4_korial3_inert_champion_to_siegelZeroParityInterface_weld

end ExactFlickerTheorem.RiemannHypothesis.Research.SiegelCrossoverPositivityEngine
