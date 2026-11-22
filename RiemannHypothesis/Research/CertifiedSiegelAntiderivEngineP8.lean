module

public import RiemannHypothesis.Research.CertifiedSiegelFixedPointEngineP8

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelAntiderivEngineP8

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.SiegelCrossoverPositivityEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngineP8

@[expose] public section

private theorem two_mul_add_one_le_sq_p8 {n : ℕ} (h3 : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by
  rw [sq]; nlinarith

-- ============================================================================
-- SECTION 1: `m = 2` SCALED NEGATIVE-BOX SIGN CERTIFIER AT `P = 10^8`
-- ============================================================================

/-- Pure-constructor `m = 2` scaled term evaluator at `P = 10^8` for kernel `rfl`. -/
def m2Term8 (ehb hia lob : ℕ) (vals : List ℤ) : ℕ → ℤ
  | 0 => ((hiPow8 10 ehb 3 : ℕ) : ℤ)
  | 1 => -200000000
  | k + 2 =>
    intSignSelect (vals.getD (k + 2) 0)
      (((k + 3) * hiPow8 10 hia ((k + 3) ^ 2 - 4) : ℕ) : ℤ)
      (-(((k + 3) * loPow8 10 lob ((k + 3) ^ 2 - 4) : ℕ) : ℤ))

/-- Upgraded `P = 10^8` `m = 2` scaled negative-box sign certifier (`Θ_odd(t) < 0` on `[a, b]`),
    using `eh_b ≥ exp(π b / D)` directly from `exp_neg_bracket_p8`. -/
theorem m2_neg_box_p8 {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (hχ2 : χZ 2 = -1) (M : ℕ) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024)
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (hia lob ehb : ℕ) (sHiZ : ℤ) (e0m qm : ℕ)
    (hhia : Real.exp (-Real.pi * a / (D : ℝ)) ≤ (hia : ℝ) / 100000000)
    (hlob : (lob : ℝ) / 100000000 ≤ Real.exp (-Real.pi * b / (D : ℝ)))
    (hehb : Real.exp (Real.pi * b / (D : ℝ)) ≤ (ehb : ℝ) / 100000000)
    (vals : List ℤ) (hvals : ∀ n : ℕ, 1 ≤ n → n ≤ M → χZ (n : ℤ) = vals.getD (n - 1) 0)
    (hs : sumIntLoop (m2Term8 ehb hia lob vals) M = sHiZ)
    (he0 : hiPow8 10 hia ((M + 1) ^ 2 - 4) = e0m)
    (hq : hiPow8 10 hia (2 * M + 3) = qm) (hq_lt : (qm : ℝ) < 100000000)
    (hneg : (sHiZ : ℝ) / 100000000 + ((e0m : ℝ) / 100000000) *
      (((M + 1 : ℕ) : ℝ) / (1 - (qm : ℝ) / 100000000) + ((qm : ℝ) / 100000000) / (1 - (qm : ℝ) / 100000000) ^ 2) < 0) :
    ∀ t ∈ Set.Icc a b, realParityTheta D χZ .odd1 t < 0 := by
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨_, h1, habs, _, _, _⟩ := isRealCharLift_props hD2 hlift
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have hea_nn : 0 ≤ Real.exp (-Real.pi * a / (D : ℝ)) := (Real.exp_pos _).le
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hscale_pos : 0 < Real.exp (4 * Real.pi * t / (D : ℝ)) := Real.exp_pos _
  suffices hscaled : Real.exp (4 * Real.pi * t / (D : ℝ)) *
      (∑' i : ℕ, (χZ (i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) < 0 by
    unfold realParityTheta; nlinarith
  have hsum : Summable (fun i : ℕ => (χZ (i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) := by
    refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht_pos) hD_pos) 1) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _), pow_one,
      show -Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * t / (D : ℝ)) * ((i + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (habs _) (Nat.cast_nonneg _)).trans (by rw [one_mul])) (Real.exp_pos _).le
  rw [← tsum_mul_left, ← (hsum.mul_left _).sum_add_tsum_nat_add M]
  have hmul_eq : ∀ i : ℕ, Real.exp (4 * Real.pi * t / (D : ℝ)) *
      ((χZ (i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) =
      (χZ (i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ)) := fun i => by
    rw [show Real.exp (4 * Real.pi * t / (D : ℝ)) *
        ((χZ (i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) =
        (χZ (i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) *
        (Real.exp (4 * Real.pi * t / (D : ℝ)) * Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) by ring,
      ← Real.exp_add]; congr 2; ring
  simp_rw [hmul_eq]
  have hexp_mono : ∀ (m : ℕ) {x y : ℝ}, x ≤ y →
      Real.exp (-Real.pi * (m : ℝ) * y / (D : ℝ)) ≤ Real.exp (-Real.pi * (m : ℝ) * x / (D : ℝ)) := fun m {x y} hxy => by
    refine Real.exp_le_exp.mpr ?_
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg m))) hD_pos.le
    linarith [show -Real.pi * (m : ℝ) * y / (D : ℝ) = -(Real.pi * (m : ℝ) * y / (D : ℝ)) by ring,
      show -Real.pi * (m : ℝ) * x / (D : ℝ) = -(Real.pi * (m : ℝ) * x / (D : ℝ)) by ring]
  have hfin : (∑ i ∈ Finset.range M, (χZ (i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ))) ≤ (sHiZ : ℝ) / 100000000 := by
    rw [← hs, sumIntLoop_eq_real_p8, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiM := Finset.mem_range.mp hi
    rcases i with _ | _ | k
    · simp only [m2Term8, Int.cast_natCast]
      have hχ1 : χZ ((0 + 1 : ℕ) : ℤ) = 1 := by simpa using h1
      rw [hχ1]; norm_num
      have he3 : Real.exp (Real.pi * 3 * t / (D : ℝ)) = (Real.exp (Real.pi * t / (D : ℝ))) ^ 3 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [he3]
      have hle_b : Real.exp (Real.pi * t / (D : ℝ)) ≤ Real.exp (Real.pi * b / (D : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le) hD_pos.le)
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hle_b 3).trans
        (hiPow8_ge 10 ehb 3 (by norm_num) (Real.exp_pos _).le hehb)
    · simp only [m2Term8]
      have hχ2' : χZ ((1 + 1 : ℕ) : ℤ) = -1 := by simpa using hχ2
      rw [hχ2']; norm_num
    · simp only [m2Term8]
      set i : ℕ := k + 2
      have hi3 : k + 3 = i + 1 := rfl
      rw [hi3]
      have hi2 : 2 ≤ i := Nat.le_add_left 2 k
      have h4le : 4 ≤ (i + 1) ^ 2 := by rw [sq]; nlinarith
      have hcast : (((i + 1) ^ 2 - 4 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) ^ 2 - 4 := by
        rw [Nat.cast_sub h4le]; push_cast; rfl
      have hlt10 : (i + 1) ^ 2 - 4 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt)
      rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel, ← hcast]
      by_cases hv1 : vals.getD i 0 = 1
      · rw [hv1, intSignSelect_one]; simp only [Int.cast_one, one_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show (((i + 1 : ℕ) : ℝ) * (hiPow8 10 hia ((i + 1) ^ 2 - 4) : ℝ)) / 100000000 =
            ((i + 1 : ℕ) : ℝ) * ((hiPow8 10 hia ((i + 1) ^ 2 - 4) : ℝ) / 100000000) by ring]
        have h1 : Real.exp (-Real.pi * (((i + 1) ^ 2 - 4 : ℕ) : ℝ) * t / (D : ℝ)) ≤
            (hiPow8 10 hia ((i + 1) ^ 2 - 4) : ℝ) / 100000000 :=
          (hexp_mono ((i + 1) ^ 2 - 4) ht.1).trans (by rw [exp_neg_mul_eq_pow_p8]; exact hiPow8_ge 10 hia _ hlt10 hea_nn hhia)
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      · by_cases hvm1 : vals.getD i 0 = -1
        · rw [hvm1, intSignSelect_neg_one]; simp only [Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
          rw [show -(((i + 1 : ℕ) : ℝ) * (loPow8 10 lob ((i + 1) ^ 2 - 4) : ℝ)) / 100000000 =
              -(((i + 1 : ℕ) : ℝ) * ((loPow8 10 lob ((i + 1) ^ 2 - 4) : ℝ) / 100000000)) by ring,
            show (-1 : ℝ) * ((i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * (((i + 1) ^ 2 - 4 : ℕ) : ℝ) * t / (D : ℝ)) =
              -(((i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * (((i + 1) ^ 2 - 4 : ℕ) : ℝ) * t / (D : ℝ))) by ring]
          have h1 : (loPow8 10 lob ((i + 1) ^ 2 - 4) : ℝ) / 100000000 ≤
              Real.exp (-Real.pi * (((i + 1) ^ 2 - 4 : ℕ) : ℝ) * t / (D : ℝ)) :=
            (loPow8_le 10 lob _ hlt10 hlob).trans (by rw [← exp_neg_mul_eq_pow_p8]; exact hexp_mono _ ht.2)
          exact neg_le_neg (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        · have hv0 : vals.getD i 0 = 0 := by
            rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
          rw [hv0, intSignSelect_zero]; norm_num
  have hwt := (weighted_gaussian_tail_bound hD1 (M + 1) 4 a (by linarith) ha).2
  have h23 : 2 * (M + 1) + 1 = 2 * M + 3 := by ring
  rw [h23] at hwt
  have hsum_maj : Summable (fun j : ℕ => ((M + 1 + j : ℕ) : ℝ) *
      Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ha) hD_pos) 1).comp_injective
        (add_left_injective M) |>.mul_left (Real.exp (4 * Real.pi * a / (D : ℝ))))
    dsimp only [Function.comp_apply]
    have hfac : Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) =
        Real.exp (4 * Real.pi * a / (D : ℝ)) * Real.exp (-(Real.pi * a / (D : ℝ)) * ((j + M + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; rw [show M + 1 + j = j + M + 1 by ring]; ring
    rw [hfac, pow_one, show M + 1 + j = j + M + 1 by ring]; ring_nf; exact le_rfl
  have hts_le : (∑' j : ℕ, (χZ (j + M + 1 : ℕ) : ℝ) * ((j + M + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * (((j + M + 1 : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ))) ≤
      ∑' j : ℕ, ((M + 1 + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) := by
    refine Summable.tsum_le_tsum (fun j => ?_) ((hsum.mul_left _).congr hmul_eq |>.comp_injective (add_left_injective M)) hsum_maj
    rw [show j + M + 1 = M + 1 + j by ring]
    have hch : (χZ (M + 1 + j : ℕ) : ℝ) ≤ 1 := (abs_le.mp (habs _)).2
    have hge2 : 2 ≤ M + 1 + j := by linarith
    have h4le : 4 ≤ (M + 1 + j) ^ 2 := by rw [sq]; nlinarith
    have hcast : (((M + 1 + j) ^ 2 - 4 : ℕ) : ℝ) = ((M + 1 + j : ℕ) : ℝ) ^ 2 - 4 := by
      rw [Nat.cast_sub h4le]; push_cast; rfl
    have hexp : Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 4) * t / (D : ℝ)) ≤
        Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) := by
      rw [← hcast]; exact hexp_mono _ ht.1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg _)) (Real.exp_pos _).le).trans
      (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
  have h4leM : 4 ≤ (M + 1) ^ 2 := by rw [sq]; nlinarith
  have he0_le : Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) ≤ (e0m : ℝ) / 100000000 := by
    have hcast : (((M + 1) ^ 2 - 4 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) ^ 2 - 4 := by rw [Nat.cast_sub h4leM]; push_cast; rfl
    rw [← hcast, exp_neg_mul_eq_pow_p8, ← he0]
    exact hiPow8_ge 10 hia _ (by rw [h1024]; exact lt_of_le_of_lt (Nat.sub_le _ _) hM_lt) hea_nn hhia
  have hq_le : Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * a / (D : ℝ)) ≤ (qm : ℝ) / 100000000 := by
    rw [exp_neg_mul_eq_pow_p8, ← hq]
    exact hiPow8_ge 10 hia _ (by rw [h1024, ← h23]; exact lt_of_le_of_lt (two_mul_add_one_le_sq_p8 (by linarith)) hM_lt) hea_nn hhia
  set qR : ℝ := Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * a / (D : ℝ))
  have hden_pos : 0 < 1 - (qm : ℝ) / 100000000 := by linarith
  have hden_le : 1 - (qm : ℝ) / 100000000 ≤ 1 - qR := by linarith
  have h1qR_pos : 0 < 1 - qR := lt_of_lt_of_le hden_pos hden_le
  have htail_le : Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) *
      (((M + 1 : ℕ) : ℝ) / (1 - qR) + qR / (1 - qR) ^ 2) ≤
      ((e0m : ℝ) / 100000000) * (((M + 1 : ℕ) : ℝ) / (1 - (qm : ℝ) / 100000000) +
        ((qm : ℝ) / 100000000) / (1 - (qm : ℝ) / 100000000) ^ 2) :=
    mul_le_mul he0_le (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le)
      (div_le_div₀ (by positivity) hq_le (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)))
      (by positivity) (by positivity)
  linarith

-- ============================================================================
-- SECTION 2: EVEN ANTIDERIVATIVE FTC, UNIVERSAL `A`-ELIMINATION (`t^{-3/4}`)
--            AND `P = 10^8` EVEN & ODD ANTIDERIVATIVE CERTIFIERS
-- ============================================================================

/-- Exact termwise antiderivative `F_{even}(t)` satisfying `F_{even}'(t) = -realParityTheta D χZ .even0 t`. -/
noncomputable def evenThetaAntideriv (D : ℕ) (χZ : ℤ → ℤ) (t : ℝ) : ℝ :=
  (2 * (D : ℝ) / Real.pi) *
    ∑' n : ℕ, ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))

/-- Exact FTC, geometric tail bound, `t^{-3/4}` positive box bound, and universal `A`-elimination
    gap+tail crossover positivity engine for EVEN characters (e.g. `d = +53`, `RH-GUARD-10b`). -/
theorem even_gap_tail_crossover_engine {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (heven : χ.Even) :
    (∀ (M : ℕ) {t : ℝ}, 1 ≤ M → 0 < t →
      |evenThetaAntideriv D χZ t - (2 * (D : ℝ) / Real.pi) *
        ∑ n ∈ Finset.range M, ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))| ≤
      (2 * (D : ℝ) / Real.pi) * (1 / ((M + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) /
        (1 - Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ)))) ∧
    (∀ {r_a r_b : ℝ}, 1 ≤ r_a → r_a ≤ r_b →
      (∀ t ∈ Set.Icc (r_a ^ 4) (r_b ^ 4), 0 ≤ realParityTheta D χZ .even0 t) →
      (1 / r_b ^ 3) * (evenThetaAntideriv D χZ (r_a ^ 4) - evenThetaAntideriv D χZ (r_b ^ 4)) ≤
        ∫ t in Set.Ioc (r_a ^ 4) (r_b ^ 4), realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) ∧
    (∀ {a b c : ℝ}, 1 ≤ a → a ≤ b → b ≤ c →
      (∫ t in Set.Ioc a c, realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) =
        (∫ t in Set.Ioc a b, realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) +
        (∫ t in Set.Ioc b c, realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ)))) ∧
    (∀ {a b : ℝ}, 1 ≤ a → a ≤ b → (∀ t : ℝ, b ≤ t → 0 ≤ realParityTheta D χZ .even0 t) →
      (∫ t in Set.Ioc a b, realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) ≤
        ∫ t in Set.Ioi a, realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) ∧
    (∀ {r₀ M_gap L_pos : ℝ}, 1 ≤ r₀ → 0 ≤ M_gap →
      (∀ t ∈ Set.Icc (1 : ℝ) (r₀ ^ 4), -M_gap ≤ realParityTheta D χZ .even0 t) →
      (∀ t : ℝ, r₀ ^ 4 ≤ t → 0 ≤ realParityTheta D χZ .even0 t) →
      L_pos ≤ (∫ t in Set.Ioi (r₀ ^ 4), realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) →
      0 < L_pos - M_gap * (4 * (r₀ - 1)) →
      NoSiegelZeroPositivityContract (completedCharAbsorber D χZ .even0)) := by
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  have hce := realParityTheta_continuousOn_and_exp_bound hD1 habs .even0
  have hderiv : ∀ {t : ℝ}, 0 < t → HasDerivAt (evenThetaAntideriv D χZ) (-realParityTheta D χZ .even0 t) t := by
    intro t₀ ht₀
    let a : ℝ := t₀ / 2
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have ha_lt : a < t₀ := by dsimp only [a]; linarith
    let f : ℕ → ℝ → ℝ := fun n t => ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
    let f' : ℕ → ℝ → ℝ := fun n t => -(Real.pi / (D : ℝ)) * (χZ (n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
    have hfd : ∀ (n : ℕ) (t : ℝ), HasDerivAt (f n) (f' n t) t := fun n t => by
      have hm_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have he : HasDerivAt (fun x : ℝ => -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x / (D : ℝ))
          (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / (D : ℝ)) t :=
        ((hasDerivAt_id t).const_mul (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)).div_const (D : ℝ) |>.congr_deriv (by ring)
      refine (he.exp.const_mul ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)).congr_deriv ?_
      dsimp only [f']; field_simp [hm_ne, hD_pos.ne']
    let u : ℕ → ℝ := fun n => (Real.pi / (D : ℝ)) * Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2)
    have hu_sum : Summable u :=
      ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ha_pos) hD_pos) 0).mul_left (Real.pi / (D : ℝ))).congr
        fun n => by dsimp only [u]; rw [pow_zero, one_mul]
    have hbd : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioi a → ‖f' n t‖ ≤ u n := fun n t ht => by
      dsimp only [f', u]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos hD_pos), abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤
          Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hta : a ≤ t := (Set.mem_Ioi.mp ht).le
        have hle : Real.pi * a * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t := by
          have := mul_le_mul_of_nonneg_left hta (mul_nonneg Real.pi_pos.le (sq_nonneg ((n + 1 : ℕ) : ℝ)))
          linarith
        have hdiv := div_le_div_of_nonneg_right hle hD_pos.le
        linarith [show -(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi * a * ((n + 1 : ℕ) : ℝ) ^ 2 / (D : ℝ)) by ring,
          show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) by ring]
      calc (Real.pi / (D : ℝ)) * |(χZ (n + 1 : ℕ) : ℝ)| * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
          ≤ (Real.pi / (D : ℝ)) * 1 * Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (habs _) (by positivity)) hexp (Real.exp_pos _).le (by positivity)
        _ = (Real.pi / (D : ℝ)) * Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
    have hf_sum : Summable (fun n => f n t₀) := by
      refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht₀) hD_pos) 0) fun n => ?_
      dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_sq, abs_of_pos (Real.exp_pos _), pow_zero, one_mul,
        show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t₀ / (D : ℝ) = -(Real.pi * t₀ / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
      have h1sq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
      exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one (by positivity)).mpr ((habs _).trans h1sq))
    have hts := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi (convex_Ioi a).isPreconnected
      (fun n t _ => hfd n t) hbd (Set.mem_Ioi.mpr ha_lt) hf_sum (Set.mem_Ioi.mpr ha_lt)
    refine (hts.const_mul (2 * (D : ℝ) / Real.pi)).congr_deriv ?_
    unfold realParityTheta
    set S : ℝ := ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t₀ / (D : ℝ))
    rw [show (∑' n : ℕ, f' n t₀) = -(Real.pi / (D : ℝ)) * S by
      rw [← tsum_mul_left]; exact tsum_congr fun n => by dsimp only [f']; ring]
    field_simp [Real.pi_ne_zero, hD_pos.ne']
  have hftc : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫ t in Set.Ioc a b, realParityTheta D χZ .even0 t) = evenThetaAntideriv D χZ a - evenThetaAntideriv D χZ b := by
    intro a b ha hab
    rw [← intervalIntegral.integral_of_le hab]
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => by rw [Set.uIcc_of_le hab] at hx; simpa using (hderiv (lt_of_lt_of_le ha hx.1)).neg)
      ((hce.1.mono (by rw [Set.uIcc_of_le hab]; intro x hx; exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha hx.1))).intervalIntegrable)
    simp only [Pi.neg_apply, sub_neg_eq_add] at hval; linarith
  have hcont_tw : ContinuousOn (fun t : ℝ => realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) (Set.Ioi (0 : ℝ)) :=
    hce.1.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (Set.mem_Ioi.mp ht).ne')
  have hint_tw_Ioi : IntegrableOn (fun t : ℝ => realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) (Set.Ioi (1 : ℝ)) := by
    let C : ℝ := 2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos Real.pi_pos hD_pos)) 1).const_mul C).mono'
      ((hcont_tw.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    calc |realParityTheta D χZ .even0 t| * t ^ (-(3 / 4 : ℝ))
        ≤ (C * Real.exp (-Real.pi * t / (D : ℝ))) * 1 :=
          mul_le_mul (hce.2 ht1) (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num))
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = C * Real.exp (-(Real.pi / (D : ℝ)) * t) := by rw [mul_one]; congr 2; ring
  have htail : ∀ (M : ℕ) {t : ℝ}, 1 ≤ M → 0 < t →
      |evenThetaAntideriv D χZ t - (2 * (D : ℝ) / Real.pi) *
        ∑ n ∈ Finset.range M, ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))| ≤
      (2 * (D : ℝ) / Real.pi) * (1 / ((M + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) /
        (1 - Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ))) := by
    intro M t _ ht
    set g : ℕ → ℝ := fun n => ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
    have hg_sum : Summable g := by
      refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht) hD_pos) 0) fun n => ?_
      dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_sq, abs_of_pos (Real.exp_pos _), pow_zero, one_mul,
        show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * t / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
      have h1sq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
      exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one (by positivity)).mpr ((habs _).trans h1sq))
    have hsplit := hg_sum.sum_add_tsum_nat_add M
    unfold evenThetaAntideriv
    rw [← mul_sub, show (∑' n : ℕ, g n) - ∑ n ∈ Finset.range M, g n = ∑' j : ℕ, g (j + M) by linarith,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * (D : ℝ) / Real.pi)]
    have hwt := (weighted_gaussian_tail_bound hD1 (M + 1) 0 t (Nat.succ_pos M) ht).1
    simp only [sub_zero, show 2 * (M + 1) + 1 = 2 * M + 3 by ring] at hwt
    have hns := (hg_sum.comp_injective (add_left_injective M)).norm
    have hnorm := norm_tsum_le_tsum_norm hns
    rw [Real.norm_eq_abs] at hnorm
    have hmaj : Summable (fun j : ℕ => (1 / ((M + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) :=
      ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht) hD_pos) 0).comp_injective
        (add_left_injective M) |>.mul_left (1 / ((M + 1 : ℕ) : ℝ) ^ 2)).congr fun j => by
          dsimp only [Function.comp_apply]
          rw [pow_zero, one_mul, show j + M + 1 = M + 1 + j by ring]; congr 2; ring
    have hle_j : ∀ j : ℕ, ‖g (j + M)‖ ≤ (1 / ((M + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := fun j => by
      dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_sq, abs_of_pos (Real.exp_pos _),
        show j + M + 1 = M + 1 + j by ring]
      have hsq : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ ((M + 1 + j : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by linarith : M + 1 ≤ M + 1 + j)) 2
      exact mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one (habs _) (by positivity) hsq) (Real.exp_pos _).le
    have hts_le : |∑' j : ℕ, g (j + M)| ≤ (1 / ((M + 1 : ℕ) : ℝ) ^ 2) *
        (Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) /
          (1 - Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ)))) :=
      hnorm.trans ((Summable.tsum_le_tsum hle_j hns hmaj).trans (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hwt (by positivity)))
    calc (2 * (D : ℝ) / Real.pi) * |∑' j : ℕ, g (j + M)|
        ≤ (2 * (D : ℝ) / Real.pi) * ((1 / ((M + 1 : ℕ) : ℝ) ^ 2) *
          (Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) /
            (1 - Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ))))) :=
          mul_le_mul_of_nonneg_left hts_le (by positivity)
      _ = _ := by ring
  have hpow4_m3 : ∀ r : ℝ, 0 < r → (r ^ 4) ^ (-(3 / 4 : ℝ)) = 1 / r ^ 3 := fun r hr => by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr.le, show ((4 : ℕ) : ℝ) * -(3 / 4 : ℝ) = -3 by norm_num,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast, one_div]
  refine ⟨htail, ?_, ?_, ?_, ?_⟩
  · intro r_a r_b hra hrab hpos
    have ha0 : 0 < r_a ^ 4 := by positivity
    have hab : r_a ^ 4 ≤ r_b ^ 4 := pow_le_pow_left₀ (by linarith) hrab 4
    rw [← hftc ha0 hab, ← integral_const_mul]
    have hsub : Set.Icc (r_a ^ 4) (r_b ^ 4) ⊆ Set.Ioi (0 : ℝ) := fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le ha0 ht.1)
    refine setIntegral_mono_on
      (((hce.1.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
      ((hcont_tw.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hle_w : 1 / r_b ^ 3 ≤ t ^ (-(3 / 4 : ℝ)) := by
      rw [← hpow4_m3 r_b (by linarith)]; exact Real.rpow_le_rpow_of_nonpos (lt_trans ha0 ht.1) ht.2 (by norm_num)
    nlinarith [hpos t ⟨ht.1.le, ht.2⟩]
  · intro a b c ha hab hbc
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_tw_Ioi.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_of_le_of_lt ha ht.1)))
      (hint_tw_Ioi.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_of_le_of_lt (le_trans ha hab) ht.1))),
      Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  · intro a b ha hab hpos
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_tw_Ioi.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_of_le_of_lt ha ht.1)))
      (hint_tw_Ioi.mono_set (Set.Ioi_subset_Ioi (le_trans ha hab)))]
    have hnn : 0 ≤ ∫ t in Set.Ioi b, realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ)) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (hpos t (Set.mem_Ioi.mp ht).le) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _)
    linarith
  · intro r₀ M_gap L_pos hr0 hM0 hgap hpos hLp htot A hA0 hA14
    have hbr_A := (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).2.1 hA0 hA14
    simp only [heven, ↓reduceIte] at hbr_A
    rw [hbr_A.2]
    set r : ℝ := Real.sqrt (1 / 4 - A); set t₀ : ℝ := r₀ ^ 4
    have ht0_ge : 1 ≤ t₀ := one_le_pow₀ hr0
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
    set g : ℝ → ℝ := fun t => realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ)) * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t))
    have hg_int : IntegrableOn g (Set.Ioi (1 : ℝ)) := hbr_A.1
    have hsplit : (∫ t in Set.Ioi (1 : ℝ), g t) = (∫ t in Set.Ioc (1 : ℝ) t₀, g t) + (∫ t in Set.Ioi t₀, g t) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht0_ge, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1)) (hg_int.mono_set (Set.Ioi_subset_Ioi ht0_ge))]
    have hI1 : -(c₀ * M_gap * (4 * (r₀ - 1))) ≤ ∫ t in Set.Ioc (1 : ℝ) t₀, g t := by
      have hcont_rp : ContinuousOn (fun t : ℝ => t ^ (-(3 / 4 : ℝ))) (Set.Icc (1 : ℝ) t₀) :=
        ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne'
      have hgap_int : (∫ t in Set.Ioc (1 : ℝ) t₀, t ^ (-(3 / 4 : ℝ))) = 4 * (r₀ - 1) := by
        rw [← intervalIntegral.integral_of_le ht0_ge]
        have hder : ∀ x ∈ Set.uIcc (1 : ℝ) t₀, HasDerivAt (fun t : ℝ => 4 * t ^ (1 / 4 : ℝ)) (x ^ (-(3 / 4 : ℝ))) x := by
          intro x hx; rw [Set.uIcc_of_le ht0_ge] at hx
          have hx0 : x ≠ 0 := (by linarith [hx.1] : (0 : ℝ) < x).ne'
          refine ((Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hx0)).const_mul 4).congr_deriv ?_
          rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          (hcont_rp.mono (by rw [Set.uIcc_of_le ht0_ge])).intervalIntegrable]
        have hp14 : t₀ ^ (1 / 4 : ℝ) = r₀ := by
          dsimp only [t₀]; rw [← Real.rpow_natCast r₀ 4, ← Real.rpow_mul (by linarith)]
          norm_num
        rw [hp14, Real.one_rpow]; ring
      rw [← hgap_int, show -(c₀ * M_gap * ∫ t in Set.Ioc (1 : ℝ) t₀, t ^ (-(3 / 4 : ℝ))) =
          (-(c₀ * M_gap)) * ∫ t in Set.Ioc (1 : ℝ) t₀, t ^ (-(3 / 4 : ℝ)) by ring, ← integral_const_mul]
      refine setIntegral_mono_on ((hcont_rp.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
        (hg_int.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1)) measurableSet_Ioc fun t ht => ?_
      have hc_le : Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ c₀ := hcosh_mono ht.1.le ht.2
      have hc_pos : 0 < Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) := Real.cosh_pos _
      have hrp_nn : 0 ≤ t ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by linarith [ht.1]) _
      have h1 : -M_gap * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤
          realParityTheta D χZ .even0 t * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) :=
        mul_le_mul_of_nonneg_right (hgap t ⟨ht.1.le, ht.2⟩) hc_pos.le
      have h2 : -(c₀ * M_gap) ≤ -M_gap * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) := by nlinarith
      dsimp only [g]
      calc -(c₀ * M_gap) * t ^ (-(3 / 4 : ℝ))
          ≤ realParityTheta D χZ .even0 t * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) * t ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_trans h2 h1) hrp_nn
        _ = _ := by ring
    have hI2 : c₀ * (∫ t in Set.Ioi t₀, realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) ≤
        ∫ t in Set.Ioi t₀, g t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint_tw_Ioi.mono_set (Set.Ioi_subset_Ioi ht0_ge)).const_mul c₀)
        (hg_int.mono_set (Set.Ioi_subset_Ioi ht0_ge)) measurableSet_Ioi fun t ht => ?_
      have ht_ge : t₀ ≤ t := (Set.mem_Ioi.mp ht).le
      have hth_nn : 0 ≤ realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ)) :=
        mul_nonneg (hpos t ht_ge) (Real.rpow_nonneg (by linarith) _)
      have hc_ge : c₀ ≤ Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) := hcosh_mono ht0_ge ht_ge
      dsimp only [g]; nlinarith
    have hsum_ge : c₀ * (L_pos - M_gap * (4 * (r₀ - 1))) ≤ ∫ t in Set.Ioi (1 : ℝ), g t := by
      have hLp' : c₀ * L_pos ≤ c₀ * (∫ t in Set.Ioi t₀, realParityTheta D χZ .even0 t * t ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hLp hc₀_pos.le
      rw [hsplit]; linarith
    exact lt_of_lt_of_le (mul_pos hc₀_pos htot) hsum_ge

/-- List-driven `P = 10^8` two-sided bracket for `evenThetaAntideriv D χZ t` (uses `L / (i+1)^2`). -/
theorem even_antideriv_p8 {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (heven : χ.Even)
    (M L : ℕ) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024) (hL_pos : 0 < L)
    (hL_dvd : ∀ i : ℕ, i < M → (i + 1) ^ 2 ∣ L)
    {t : ℝ} (ht : 0 < t) (loe hie : ℕ) (fLoZ fHiZ : ℤ) (e0F qF : ℕ)
    (hloe : (loe : ℝ) / 100000000 ≤ Real.exp (-Real.pi * t / (D : ℝ)))
    (hhie : Real.exp (-Real.pi * t / (D : ℝ)) ≤ (hie : ℝ) / 100000000)
    (vals : List ℤ) (hvals : ∀ n : ℕ, 1 ≤ n → n ≤ M → χZ (n : ℤ) = vals.getD (n - 1) 0)
    (hflo : sumIntLoop (fun i =>
      intSignSelect (vals.getD i 0)
        (((L / (i + 1) ^ 2) * loPow8 10 loe ((i + 1) ^ 2) : ℕ) : ℤ)
        (-(((L / (i + 1) ^ 2) * hiPow8 10 hie ((i + 1) ^ 2) : ℕ) : ℤ))) M = fLoZ)
    (hfhi : sumIntLoop (fun i =>
      intSignSelect (vals.getD i 0)
        (((L / (i + 1) ^ 2) * hiPow8 10 hie ((i + 1) ^ 2) : ℕ) : ℤ)
        (-(((L / (i + 1) ^ 2) * loPow8 10 loe ((i + 1) ^ 2) : ℕ) : ℤ))) M = fHiZ)
    (he0 : hiPow8 10 hie ((M + 1) ^ 2) = e0F)
    (hq : hiPow8 10 hie (2 * M + 3) = qF) (hq_lt : (qF : ℝ) < 100000000) :
    let err : ℝ := (1 / ((M + 1 : ℕ) : ℝ) ^ 2) * ((e0F : ℝ) / 100000000) / (1 - (qF : ℝ) / 100000000)
    (2 * (D : ℝ) / Real.pi) * ((fLoZ : ℝ) / ((L : ℝ) * 100000000) - err) ≤ evenThetaAntideriv D χZ t ∧
    evenThetaAntideriv D χZ t ≤ (2 * (D : ℝ) / Real.pi) * ((fHiZ : ℝ) / ((L : ℝ) * 100000000) + err) := by
  dsimp only
  have hbr := (even_gap_tail_crossover_engine hD2 hlift heven).1 M (by linarith) ht
  have hfac_pos : 0 < 2 * (D : ℝ) / Real.pi := by positivity
  have hL_posR : 0 < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have he0_nn : 0 ≤ Real.exp (-Real.pi * t / (D : ℝ)) := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have hdiv_cast : ∀ i : ℕ, i < M → ((L / (i + 1) ^ 2 : ℕ) : ℝ) / (L : ℝ) = 1 / ((i + 1 : ℕ) : ℝ) ^ 2 := fun i hi => by
    have hsq_ne : (((i + 1) ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 (Nat.succ_ne_zero i))
    rw [Nat.cast_div (hL_dvd i hi) hsq_ne, Nat.cast_pow]
    field_simp [hL_posR.ne', (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]
  have hfin_br : (fLoZ : ℝ) / ((L : ℝ) * 100000000) ≤
      (∑ i ∈ Finset.range M, ((χZ (i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) ∧
      (∑ i ∈ Finset.range M, ((χZ (i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) ≤ (fHiZ : ℝ) / ((L : ℝ) * 100000000) := by
    constructor
    · rw [← hflo, sumIntLoop_eq_real_p8, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiM := Finset.mem_range.mp hi
      rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel]
      have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
      by_cases hv1 : vals.getD i 0 = 1
      · rw [hv1, intSignSelect_one]; simp only [Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show ((L / (i + 1) ^ 2 : ℕ) : ℝ) * (loPow8 10 loe ((i + 1) ^ 2) : ℝ) / ((L : ℝ) * 100000000) =
            (((L / (i + 1) ^ 2 : ℕ) : ℝ) / (L : ℝ)) * ((loPow8 10 loe ((i + 1) ^ 2) : ℝ) / 100000000) by ring,
          hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8]
        exact mul_le_mul_of_nonneg_left (loPow8_le 10 loe _ hlt10 hloe) (by positivity)
      · by_cases hvm1 : vals.getD i 0 = -1
        · rw [hvm1, intSignSelect_neg_one]; simp only [Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
          rw [show -(((L / (i + 1) ^ 2 : ℕ) : ℝ) * (hiPow8 10 hie ((i + 1) ^ 2) : ℝ)) / ((L : ℝ) * 100000000) =
              -((((L / (i + 1) ^ 2 : ℕ) : ℝ) / (L : ℝ)) * ((hiPow8 10 hie ((i + 1) ^ 2) : ℝ) / 100000000)) by ring,
            hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8,
            neg_div, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (hiPow8_ge 10 hie _ hlt10 he0_nn hhie) (by positivity))
        · have hv0 : vals.getD i 0 = 0 := by
            rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
          rw [hv0, intSignSelect_zero]; norm_num
    · rw [← hfhi, sumIntLoop_eq_real_p8, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiM := Finset.mem_range.mp hi
      rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel]
      have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
      by_cases hv1 : vals.getD i 0 = 1
      · rw [hv1, intSignSelect_one]; simp only [Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show ((L / (i + 1) ^ 2 : ℕ) : ℝ) * (hiPow8 10 hie ((i + 1) ^ 2) : ℝ) / ((L : ℝ) * 100000000) =
            (((L / (i + 1) ^ 2 : ℕ) : ℝ) / (L : ℝ)) * ((hiPow8 10 hie ((i + 1) ^ 2) : ℝ) / 100000000) by ring,
          hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8]
        exact mul_le_mul_of_nonneg_left (hiPow8_ge 10 hie _ hlt10 he0_nn hhie) (by positivity)
      · by_cases hvm1 : vals.getD i 0 = -1
        · rw [hvm1, intSignSelect_neg_one]; simp only [Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
          rw [show -(((L / (i + 1) ^ 2 : ℕ) : ℝ) * (loPow8 10 loe ((i + 1) ^ 2) : ℝ)) / ((L : ℝ) * 100000000) =
              -((((L / (i + 1) ^ 2 : ℕ) : ℝ) / (L : ℝ)) * ((loPow8 10 loe ((i + 1) ^ 2) : ℝ) / 100000000)) by ring,
            hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8,
            neg_div, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (loPow8_le 10 loe _ hlt10 hloe) (by positivity))
        · have hv0 : vals.getD i 0 = 0 := by
            rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
          rw [hv0, intSignSelect_zero]; norm_num
  have he0_le : Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤ (e0F : ℝ) / 100000000 := by
    rw [show ((M + 1 : ℕ) : ℝ) ^ 2 = (((M + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8, ← he0]
    exact hiPow8_ge 10 hie _ (by rw [h1024]; exact hM_lt) he0_nn hhie
  have hq_le : Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ)) ≤ (qF : ℝ) / 100000000 := by
    rw [exp_neg_mul_eq_pow_p8, ← hq]
    have h23 : 2 * M + 3 = 2 * (M + 1) + 1 := by ring
    exact hiPow8_ge 10 hie _ (by rw [h1024, h23]; exact lt_of_le_of_lt (two_mul_add_one_le_sq_p8 (by linarith)) hM_lt) he0_nn hhie
  set qR : ℝ := Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ))
  have hden_pos : 0 < 1 - (qF : ℝ) / 100000000 := by linarith
  have hden_le : 1 - (qF : ℝ) / 100000000 ≤ 1 - qR := by linarith
  have herr_le : (1 / ((M + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) / (1 - qR) ≤
      (1 / ((M + 1 : ℕ) : ℝ) ^ 2) * ((e0F : ℝ) / 100000000) / (1 - (qF : ℝ) / 100000000) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he0_le (by positivity)) hden_pos hden_le
  have habs_b := abs_le.mp hbr
  have hmul_err : (2 * (D : ℝ) / Real.pi) * (1 / ((M + 1 : ℕ) : ℝ) ^ 2) *
      Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) / (1 - qR) ≤
      (2 * (D : ℝ) / Real.pi) * ((1 / ((M + 1 : ℕ) : ℝ) ^ 2) * ((e0F : ℝ) / 100000000) / (1 - (qF : ℝ) / 100000000)) := by
    rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left herr_le hfac_pos.le
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hfin_br.1 hfac_pos.le, mul_le_mul_of_nonneg_left hfin_br.2 hfac_pos.le]

/-- List-driven `P = 10^8` two-sided bracket for `oddThetaAntideriv D χZ t` (covers `M ≤ 30`, including `d = -163`). -/
theorem odd_antideriv_p8 {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (M L : ℕ) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024) (hL_pos : 0 < L)
    (hL_dvd : ∀ i : ℕ, i < M → (i + 1) ∣ L)
    {t : ℝ} (ht : 0 < t) (loe hie : ℕ) (fLoZ fHiZ : ℤ) (e0F qF : ℕ)
    (hloe : (loe : ℝ) / 100000000 ≤ Real.exp (-Real.pi * t / (D : ℝ)))
    (hhie : Real.exp (-Real.pi * t / (D : ℝ)) ≤ (hie : ℝ) / 100000000)
    (vals : List ℤ) (hvals : ∀ n : ℕ, 1 ≤ n → n ≤ M → χZ (n : ℤ) = vals.getD (n - 1) 0)
    (hflo : sumIntLoop (fun i =>
      intSignSelect (vals.getD i 0)
        (((L / (i + 1)) * loPow8 10 loe ((i + 1) ^ 2) : ℕ) : ℤ)
        (-(((L / (i + 1)) * hiPow8 10 hie ((i + 1) ^ 2) : ℕ) : ℤ))) M = fLoZ)
    (hfhi : sumIntLoop (fun i =>
      intSignSelect (vals.getD i 0)
        (((L / (i + 1)) * hiPow8 10 hie ((i + 1) ^ 2) : ℕ) : ℤ)
        (-(((L / (i + 1)) * loPow8 10 loe ((i + 1) ^ 2) : ℕ) : ℤ))) M = fHiZ)
    (he0 : hiPow8 10 hie ((M + 1) ^ 2) = e0F)
    (hq : hiPow8 10 hie (2 * M + 3) = qF) (hq_lt : (qF : ℝ) < 100000000) :
    let err : ℝ := (1 / ((M + 1 : ℕ) : ℝ)) * ((e0F : ℝ) / 100000000) / (1 - (qF : ℝ) / 100000000)
    (2 * (D : ℝ) / Real.pi) * ((fLoZ : ℝ) / ((L : ℝ) * 100000000) - err) ≤ oddThetaAntideriv D χZ t ∧
    oddThetaAntideriv D χZ t ≤ (2 * (D : ℝ) / Real.pi) * ((fHiZ : ℝ) / ((L : ℝ) * 100000000) + err) := by
  dsimp only
  have hbr := (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).2.2.2.2 M (by linarith) ht
  have hfac_pos : 0 < 2 * (D : ℝ) / Real.pi := by positivity
  have hL_posR : 0 < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have he0_nn : 0 ≤ Real.exp (-Real.pi * t / (D : ℝ)) := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have hdiv_cast : ∀ i : ℕ, i < M → ((L / (i + 1) : ℕ) : ℝ) / (L : ℝ) = 1 / ((i + 1 : ℕ) : ℝ) := fun i hi => by
    rw [Nat.cast_div (hL_dvd i hi) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]
    field_simp [hL_posR.ne', (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]
  have hfin_br : (fLoZ : ℝ) / ((L : ℝ) * 100000000) ≤
      (∑ i ∈ Finset.range M, ((χZ (i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) ∧
      (∑ i ∈ Finset.range M, ((χZ (i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) ≤ (fHiZ : ℝ) / ((L : ℝ) * 100000000) := by
    constructor
    · rw [← hflo, sumIntLoop_eq_real_p8, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiM := Finset.mem_range.mp hi
      rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel]
      have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
      by_cases hv1 : vals.getD i 0 = 1
      · rw [hv1, intSignSelect_one]; simp only [Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show ((L / (i + 1) : ℕ) : ℝ) * (loPow8 10 loe ((i + 1) ^ 2) : ℝ) / ((L : ℝ) * 100000000) =
            (((L / (i + 1) : ℕ) : ℝ) / (L : ℝ)) * ((loPow8 10 loe ((i + 1) ^ 2) : ℝ) / 100000000) by ring,
          hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8]
        exact mul_le_mul_of_nonneg_left (loPow8_le 10 loe _ hlt10 hloe) (by positivity)
      · by_cases hvm1 : vals.getD i 0 = -1
        · rw [hvm1, intSignSelect_neg_one]; simp only [Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
          rw [show -(((L / (i + 1) : ℕ) : ℝ) * (hiPow8 10 hie ((i + 1) ^ 2) : ℝ)) / ((L : ℝ) * 100000000) =
              -((((L / (i + 1) : ℕ) : ℝ) / (L : ℝ)) * ((hiPow8 10 hie ((i + 1) ^ 2) : ℝ) / 100000000)) by ring,
            hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8,
            neg_div, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (hiPow8_ge 10 hie _ hlt10 he0_nn hhie) (by positivity))
        · have hv0 : vals.getD i 0 = 0 := by
            rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
          rw [hv0, intSignSelect_zero]; norm_num
    · rw [← hfhi, sumIntLoop_eq_real_p8, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiM := Finset.mem_range.mp hi
      rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel]
      have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
      by_cases hv1 : vals.getD i 0 = 1
      · rw [hv1, intSignSelect_one]; simp only [Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show ((L / (i + 1) : ℕ) : ℝ) * (hiPow8 10 hie ((i + 1) ^ 2) : ℝ) / ((L : ℝ) * 100000000) =
            (((L / (i + 1) : ℕ) : ℝ) / (L : ℝ)) * ((hiPow8 10 hie ((i + 1) ^ 2) : ℝ) / 100000000) by ring,
          hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8]
        exact mul_le_mul_of_nonneg_left (hiPow8_ge 10 hie _ hlt10 he0_nn hhie) (by positivity)
      · by_cases hvm1 : vals.getD i 0 = -1
        · rw [hvm1, intSignSelect_neg_one]; simp only [Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
          rw [show -(((L / (i + 1) : ℕ) : ℝ) * (loPow8 10 loe ((i + 1) ^ 2) : ℝ)) / ((L : ℝ) * 100000000) =
              -((((L / (i + 1) : ℕ) : ℝ) / (L : ℝ)) * ((loPow8 10 loe ((i + 1) ^ 2) : ℝ) / 100000000)) by ring,
            hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8,
            neg_div, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (loPow8_le 10 loe _ hlt10 hloe) (by positivity))
        · have hv0 : vals.getD i 0 = 0 := by
            rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
          rw [hv0, intSignSelect_zero]; norm_num
  have he0_le : Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤ (e0F : ℝ) / 100000000 := by
    rw [show ((M + 1 : ℕ) : ℝ) ^ 2 = (((M + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8, ← he0]
    exact hiPow8_ge 10 hie _ (by rw [h1024]; exact hM_lt) he0_nn hhie
  have hq_le : Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ)) ≤ (qF : ℝ) / 100000000 := by
    rw [exp_neg_mul_eq_pow_p8, ← hq]
    have h23 : 2 * M + 3 = 2 * (M + 1) + 1 := by ring
    exact hiPow8_ge 10 hie _ (by rw [h1024, h23]; exact lt_of_le_of_lt (two_mul_add_one_le_sq_p8 (by linarith)) hM_lt) he0_nn hhie
  set qR : ℝ := Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ))
  have hden_pos : 0 < 1 - (qF : ℝ) / 100000000 := by linarith
  have hden_le : 1 - (qF : ℝ) / 100000000 ≤ 1 - qR := by linarith
  have herr_le : (1 / ((M + 1 : ℕ) : ℝ)) * Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) / (1 - qR) ≤
      (1 / ((M + 1 : ℕ) : ℝ)) * ((e0F : ℝ) / 100000000) / (1 - (qF : ℝ) / 100000000) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he0_le (by positivity)) hden_pos hden_le
  have habs_b := abs_le.mp hbr
  have hmul_err : (2 * (D : ℝ) / Real.pi) * (1 / ((M + 1 : ℕ) : ℝ)) *
      Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) / (1 - qR) ≤
      (2 * (D : ℝ) / Real.pi) * ((1 / ((M + 1 : ℕ) : ℝ)) * ((e0F : ℝ) / 100000000) / (1 - (qF : ℝ) / 100000000)) := by
    rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left herr_le hfac_pos.le
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hfin_br.1 hfac_pos.le, mul_le_mul_of_nonneg_left hfin_br.2 hfac_pos.le]

/-- `π < 3.141593` surplus combiner for both odd (`L_neg - pen + L_pos`) and even (`L_pos - pen`) crossover proofs. -/
theorem tierB_combine_pos_p8 {D : ℕ} (hD : 1 ≤ D) {s_lo pen L_tot : ℝ}
    (hs_nn : 0 ≤ s_lo)
    (hLsum : (2 * (D : ℝ) / Real.pi) * s_lo ≤ L_tot)
    (hnum : 0 < (2 * (D : ℝ) / (3141593 / 1000000 : ℝ)) * s_lo - pen) :
    0 < L_tot - pen := by
  have hpi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hfac : 2 * (D : ℝ) / (3141593 / 1000000 : ℝ) ≤ 2 * (D : ℝ) / Real.pi :=
    div_le_div_of_nonneg_left (by positivity) Real.pi_pos hpi_lt.le
  have := mul_le_mul_of_nonneg_right hfac hs_nn
  linarith

end

#print axioms m2_neg_box_p8
#print axioms even_gap_tail_crossover_engine
#print axioms even_antideriv_p8
#print axioms odd_antideriv_p8
#print axioms tierB_combine_pos_p8

end ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelAntiderivEngineP8
