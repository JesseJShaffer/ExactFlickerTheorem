module

public import RiemannHypothesis.Research.XiMGFExponentialLowerBound

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe50CubicTailTheorem

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiLogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.XiCramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.XiMGFExponentialLowerBound

@[expose] public section

-- ============================================================================
-- SECTION 1: EXACT TURÁN-DEFICIT FORMULA & MOMENT-RATIO STEP UPPER BOUND
-- ============================================================================

private theorem xi_turanDeficit_formula (n : ℕ) :
    let M : ℕ → ℝ := xiPolyaMoments
    turanDeficit xiPolyaJensenGamma n =
      (2 - ((2 * n + 1 : ℕ) : ℝ) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1)) / ((2 * n + 3 : ℕ) : ℝ) := by
  dsimp only
  let M : ℕ → ℝ := xiPolyaMoments
  have hγ : ∀ k : ℕ, xiPolyaJensenGamma k =
      ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * M k := fun _ => rfl
  have hMn1_ne : M (n + 1) ≠ 0 := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1.ne'
  have hfk_pos : ∀ k : ℕ, (0 : ℝ) < (Nat.factorial k : ℝ) := fun k => Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac_ratio :
      (((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
        ((Nat.factorial (n + 2) : ℝ) / (Nat.factorial (2 * (n + 2)) : ℝ))) /
        ((Nat.factorial (n + 1) : ℝ) / (Nat.factorial (2 * (n + 1)) : ℝ)) ^ 2 =
      ((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ) := by
    have hf1 : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hf2 : (Nat.factorial (n + 2) : ℝ) = ((n + 2 : ℕ) : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have h21 : (Nat.factorial (2 * (n + 1)) : ℝ) =
        ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * (Nat.factorial (2 * n) : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have h22 : (Nat.factorial (2 * (n + 2)) : ℝ) =
        ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * (Nat.factorial (2 * (n + 1)) : ℝ) := by
      rw [show 2 * (n + 2) = (2 * n + 3) + 1 by ring, Nat.factorial_succ,
        show 2 * n + 3 = (2 * (n + 1)) + 1 by ring, Nat.factorial_succ]
      push_cast; ring
    have hne : (Nat.factorial n : ℝ) ≠ 0 ∧ (Nat.factorial (2 * n) : ℝ) ≠ 0 ∧
        ((n + 1 : ℕ) : ℝ) ≠ 0 ∧ ((2 * n + 1 : ℕ) : ℝ) ≠ 0 ∧ ((2 * n + 2 : ℕ) : ℝ) ≠ 0 ∧
        ((2 * n + 3 : ℕ) : ℝ) ≠ 0 ∧ ((2 * n + 4 : ℕ) : ℝ) ≠ 0 :=
      ⟨(hfk_pos n).ne', (hfk_pos (2 * n)).ne', by positivity, by positivity, by positivity, by positivity, by positivity⟩
    rw [hf2, hf1, h22, h21]
    field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2]
    push_cast; ring
  unfold turanDeficit turanRatio
  rw [hγ n, hγ (n + 1), hγ (n + 2)]
  have hrew : ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) * M n *
      ((Nat.factorial (n + 2) : ℝ) / (Nat.factorial (2 * (n + 2)) : ℝ) * M (n + 2))) /
      ((Nat.factorial (n + 1) : ℝ) / (Nat.factorial (2 * (n + 1)) : ℝ) * M (n + 1)) ^ 2 =
      (((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) *
        ((Nat.factorial (n + 2) : ℝ) / (Nat.factorial (2 * (n + 2)) : ℝ))) /
        ((Nat.factorial (n + 1) : ℝ) / (Nat.factorial (2 * (n + 1)) : ℝ)) ^ 2) *
      (M n * M (n + 2) / M (n + 1) ^ 2) := by
    field_simp [(hfk_pos (2 * n)).ne', (hfk_pos (2 * (n + 1))).ne', (hfk_pos (2 * (n + 2))).ne',
      (hfk_pos (n + 1)).ne', hMn1_ne]
  rw [hrew, hfac_ratio]
  have h23 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  set R := M n * M (n + 2) / M (n + 1) ^ 2
  field_simp [h23]; push_cast; ring

private theorem xi_y_step_upper (n : ℕ) :
    let M : ℕ → ℝ := xiPolyaMoments
    Real.sqrt (M (n + 2) / M (n + 1)) ≤
      Real.sqrt (M (n + 1) / M n) * (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) := by
  dsimp only
  let M : ℕ → ℝ := xiPolyaMoments
  have ht := (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic n).2.1
  have hγ1 : 0 < xiPolyaJensenGamma (n + 1) :=
    (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic (n + 1)).1
  have hdef : 0 ≤ turanDeficit xiPolyaJensenGamma n := by
    unfold turanDeficit turanRatio
    have hdiv : xiPolyaJensenGamma n * xiPolyaJensenGamma (n + 2) / xiPolyaJensenGamma (n + 1) ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hγ1)).mpr ht
    linarith
  rw [xi_turanDeficit_formula n] at hdef
  have h23 : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
  have hnum : 0 ≤ 2 - ((2 * n + 1 : ℕ) : ℝ) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) := by
    rcases div_nonneg_iff.mp hdef with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hratio : M n * M (n + 2) / M (n + 1) ^ 2 ≤ ((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
    have h21 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ h21]; push_cast at hnum ⊢; linarith
  have hMn : 0 < M n := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1 : 0 < M (n + 1) := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  have hy_step : M (n + 2) / M (n + 1) ≤ (M (n + 1) / M n) * (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) ^ 2 := by
    have hsq_ge : ((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤ (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) ^ 2 := by
      have h21 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
      have hexp : (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) ^ 2 - ((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) =
          1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by field_simp [h21.ne']; push_cast; ring
      linarith [show (0 : ℝ) ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 by positivity]
    have hrat_eq : M (n + 2) / M (n + 1) = (M (n + 1) / M n) * (M n * M (n + 2) / M (n + 1) ^ 2) := by
      field_simp [hMn.ne', hMn1.ne']
    rw [hrat_eq]
    exact mul_le_mul_of_nonneg_left (hratio.trans hsq_ge) (div_nonneg hMn1.le hMn.le)
  have hsr := Real.sqrt_le_sqrt hy_step
  rw [Real.sqrt_mul (div_nonneg hMn1.le hMn.le), Real.sqrt_sq (by positivity)] at hsr
  exact hsr

-- ============================================================================
-- SECTION 2: MATCHED-`9 y_n` TWO-SIDED `R_0, R_1` REDUCTION FOR `n ≥ 50`
-- ============================================================================

/-- Part 1a: Matched-`9 y_n` Cramér–Rao lower bounds on `(2n+1) R_0` and `(2n+3) R_1`
    with common base `q = 4 / (1 + 2 √y_n + 9 y_n / (2n + 3)) ≤ 100/89`. -/
private theorem xi_R0_R1_lower {n : ℕ} (hn : 50 ≤ n) :
    let M : ℕ → ℝ := xiPolyaMoments
    let s := Real.sqrt (M (n + 1) / M n)
    let q := 4 / (1 + 2 * s + 9 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ))
    (0 < q ∧ q ≤ 100 / 89) ∧
    q - (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ∧
    q - (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) * (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1) := by
  dsimp only
  let M : ℕ → ℝ := xiPolyaMoments
  have hs0_sand := xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n
  have hs1_sand := xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)
  have hmono := xi_y_mono_and_ge_128 hn
  set s := Real.sqrt (M (n + 1) / M n)
  set s1 := Real.sqrt (M (n + 2) / M (n + 1))
  have hs_ge : (128 / 100 : ℝ) ≤ s := hmono.1
  have hs_pos : 0 < s := by linarith only [hs_ge]
  have hs_sq : s ^ 2 = M (n + 1) / M n := Real.sq_sqrt hs0_sand.2.1.le
  have hs1_ge : s ≤ s1 := Real.sqrt_le_sqrt hmono.2
  have hs1_pos : 0 < s1 := lt_of_lt_of_le hs_pos hs1_ge
  have hs1_le : s1 ≤ s * (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) := xi_y_step_upper n
  have hs1_sq : s1 ^ 2 = M (n + 2) / M (n + 1) := Real.sq_sqrt hs1_sand.2.1.le
  have h21_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have h23_pos : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
  have h101 : (101 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    have : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith only [this]
  have h103 : (103 : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) := by
    have : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith only [this]
  set B := 1 + 2 * s + 9 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ)
  have hB_ge : 1 + 2 * s ≤ B := by dsimp only [B]; linarith [show (0 : ℝ) ≤ 9 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ) by positivity]
  have hB_pos : 0 < B := by linarith only [hB_ge, hs_pos]
  set q := 4 / B
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 100 / 89 := by
    dsimp only [q]; rw [div_le_iff₀ hB_pos]; linarith only [hs_ge, hB_ge]
  have hR0_lo : q - (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤
      ((2 * n + 1 : ℕ) : ℝ) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) := by
    have hcr := hs0_sand.2.2.1
    rw [← hs_sq, Real.sqrt_sq hs_pos.le] at hcr
    have hden_pos : 0 < ((2 * n + 2 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * s + 9 * s ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcr h21_pos.le
    refine le_trans ?_ hmul
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    set E0 := 1 + 2 * s + 18 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ)
    have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; positivity
    have hrew : ((2 * n + 2 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * s + 9 * s ^ 2 =
        ((2 * n + 1 : ℕ) : ℝ) * B + E0 := by
      dsimp only [B, E0]; field_simp [h23_pos.ne']; push_cast; ring
    rw [hrew]
    have h18_le : 18 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ) ≤ (18 / 103 : ℝ) * s ^ 2 := by
      rw [div_le_iff₀ h23_pos]; nlinarith only [h103, sq_nonneg s]
    have hA0_le : 4 * E0 ≤ (13 / 10 : ℝ) * B ^ 2 := by
      have hB2 : (1 + 2 * s) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hB_ge 2
      have hpoly : 4 * (1 + 2 * s + (18 / 103 : ℝ) * s ^ 2) ≤ (13 / 10 : ℝ) * (1 + 2 * s) ^ 2 := by
        have hdiff : (13 / 10 : ℝ) * (1 + 2 * s) ^ 2 - 4 * (1 + 2 * s + (18 / 103 : ℝ) * s ^ 2) =
            (2318 / 515 : ℝ) * (s - 128 / 100) ^ 2 + (112302 / 12875 : ℝ) * (s - 128 / 100) + (701939 / 643750 : ℝ) := by ring
        have hnn : 0 ≤ (2318 / 515 : ℝ) * (s - 128 / 100) ^ 2 + (112302 / 12875 : ℝ) * (s - 128 / 100) + (701939 / 643750 : ℝ) := by
          have : 0 ≤ s - 128 / 100 := by linarith only [hs_ge]
          positivity
        linarith only [hdiff, hnn]
      dsimp only [E0]; nlinarith
    have h1 : (q - (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) * (((2 * n + 1 : ℕ) : ℝ) * B + E0) =
        4 * ((2 * n + 1 : ℕ) : ℝ) + (4 * E0 - (13 / 10 : ℝ) * B ^ 2) / B -
          (13 / 10 : ℝ) * E0 / ((2 * n + 1 : ℕ) : ℝ) := by
      dsimp only [q]; field_simp [h21_pos.ne', hB_pos.ne']; ring
    rw [h1]
    have ht1 : (4 * E0 - (13 / 10 : ℝ) * B ^ 2) / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hA0_le]) hB_pos.le
    have ht2 : 0 ≤ (13 / 10 : ℝ) * E0 / ((2 * n + 1 : ℕ) : ℝ) := by positivity
    linarith only [ht1, ht2]
  have hR1_lo : q - (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) ≤
      ((2 * n + 3 : ℕ) : ℝ) * (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1) := by
    have hcr := hs1_sand.2.2.1
    rw [← hs1_sq, Real.sqrt_sq hs1_pos.le] at hcr
    have hden_ub : ((2 * (n + 1) + 2 : ℕ) : ℝ) + ((4 * (n + 1) + 4 : ℕ) : ℝ) * s1 + 9 * s1 ^ 2 ≤
        ((2 * n + 3 : ℕ) : ℝ) * B + (1 + 5 * s + (9 / 50 : ℝ) * s ^ 2) := by
      have hsq1 : s1 ^ 2 ≤ s ^ 2 * (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ hs1_pos.le hs1_le 2; rwa [mul_pow] at this
      have hinv : 1 / ((2 * n + 1 : ℕ) : ℝ) ≤ 1 / 101 := one_div_le_one_div_of_le (by norm_num) h101
      have hfac_sq : (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) ^ 2 ≤ 51 / 50 := by
        nlinarith only [hinv, show (0 : ℝ) ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) by positivity]
      have h9s1 : 9 * s1 ^ 2 ≤ 9 * s ^ 2 + (9 / 50 : ℝ) * s ^ 2 := by
        have h1 : 9 * s1 ^ 2 ≤ 9 * (s ^ 2 * (51 / 50)) :=
          mul_le_mul_of_nonneg_left (hsq1.trans (mul_le_mul_of_nonneg_left hfac_sq (sq_nonneg s))) (by norm_num)
        linarith only [h1]
      have h48 : ((4 * (n + 1) + 4 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤ 3 := by
        rw [div_le_iff₀ h21_pos]
        have : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; linarith only [this]
      have hcoef : ((4 * (n + 1) + 4 : ℕ) : ℝ) * (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) ≤ ((4 * n + 6 : ℕ) : ℝ) + 5 := by
        rw [mul_add, mul_one, mul_one_div]
        have h2 : ((4 * (n + 1) + 4 : ℕ) : ℝ) = ((4 * n + 6 : ℕ) : ℝ) + 2 := by push_cast; ring
        linarith only [h48, h2]
      have hlin1 : ((4 * (n + 1) + 4 : ℕ) : ℝ) * s1 ≤ ((4 * n + 6 : ℕ) : ℝ) * s + 5 * s := by
        calc ((4 * (n + 1) + 4 : ℕ) : ℝ) * s1
            ≤ ((4 * (n + 1) + 4 : ℕ) : ℝ) * (s * (1 + 1 / ((2 * n + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hs1_le (by positivity)
          _ = (((4 * (n + 1) + 4 : ℕ) : ℝ) * (1 + 1 / ((2 * n + 1 : ℕ) : ℝ))) * s := by ring
          _ ≤ (((4 * n + 6 : ℕ) : ℝ) + 5) * s := mul_le_mul_of_nonneg_right hcoef hs_pos.le
          _ = ((4 * n + 6 : ℕ) : ℝ) * s + 5 * s := by ring
      have h23_B : ((2 * n + 3 : ℕ) : ℝ) * B = ((2 * n + 3 : ℕ) : ℝ) + ((4 * n + 6 : ℕ) : ℝ) * s + 9 * s ^ 2 := by
        dsimp only [B]; field_simp [h23_pos.ne']; push_cast; ring
      have h24 : ((2 * (n + 1) + 2 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h23_B, h24]; linarith only [h9s1, hlin1]
    have hden_pos : 0 < ((2 * (n + 1) + 2 : ℕ) : ℝ) + ((4 * (n + 1) + 4 : ℕ) : ℝ) * s1 + 9 * s1 ^ 2 := by positivity
    set E1 := 1 + 5 * s + (9 / 50 : ℝ) * s ^ 2
    have hE1_nn : 0 ≤ E1 := by dsimp only [E1]; positivity
    have hcr' : 4 / (((2 * n + 3 : ℕ) : ℝ) * B + E1) ≤ M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1 :=
      (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ub).trans hcr
    have hmul := mul_le_mul_of_nonneg_left hcr' h23_pos.le
    refine le_trans ?_ hmul
    have hD_pos : 0 < ((2 * n + 3 : ℕ) : ℝ) * B + E1 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hD_pos]
    have hA1_le : 4 * E1 ≤ (5 / 2 : ℝ) * B ^ 2 := by
      have hB2 : (1 + 2 * s) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hB_ge 2
      have hpoly : 4 * (1 + 5 * s + (9 / 50 : ℝ) * s ^ 2) ≤ (5 / 2 : ℝ) * (1 + 2 * s) ^ 2 := by
        have hdiff : (5 / 2 : ℝ) * (1 + 2 * s) ^ 2 - 4 * (1 + 5 * s + (9 / 50 : ℝ) * s ^ 2) =
            (232 / 25 : ℝ) * (s - 128 / 100) ^ 2 + (8598 / 625 : ℝ) * (s - 128 / 100) + (28261 / 31250 : ℝ) := by ring
        have hnn : 0 ≤ (232 / 25 : ℝ) * (s - 128 / 100) ^ 2 + (8598 / 625 : ℝ) * (s - 128 / 100) + (28261 / 31250 : ℝ) := by
          have : 0 ≤ s - 128 / 100 := by linarith only [hs_ge]
          positivity
        linarith only [hdiff, hnn]
      dsimp only [E1]; nlinarith
    have h1 : (q - (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) * (((2 * n + 3 : ℕ) : ℝ) * B + E1) =
        4 * ((2 * n + 3 : ℕ) : ℝ) + (4 * E1 - (5 / 2 : ℝ) * B ^ 2) / B -
          (5 / 2 : ℝ) * E1 / ((2 * n + 3 : ℕ) : ℝ) := by
      dsimp only [q]; field_simp [h23_pos.ne', hB_pos.ne']; ring
    rw [h1]
    have ht1 : (4 * E1 - (5 / 2 : ℝ) * B ^ 2) / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hA1_le]) hB_pos.le
    have ht2 : 0 ≤ (5 / 2 : ℝ) * E1 / ((2 * n + 3 : ℕ) : ℝ) := by positivity
    linarith only [ht1, ht2]
  exact ⟨⟨hq_pos, hq_le⟩, hR0_lo, hR1_lo⟩

/-- Part 1b: Matched-`9 y_n` Brascamp–Lieb + MGF upper bounds on `(2n+1) R_0` and `(2n+3) R_1`. -/
private theorem xi_R0_R1_upper {n : ℕ} (hn : 50 ≤ n) {c0 c1 K : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hK : 0 < K)
    (hcurv0 : ∀ u : ℝ, 0 < u → c0 ≤ 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u))
    (hcurv1 : ∀ u : ℝ, 0 < u → c1 ≤ 2 * ((n + 1 : ℕ) : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u))
    (h4c0 : c0 ≤ 4 * ((2 * n + 1 : ℕ) : ℝ) - 9) (h4c1 : c1 ≤ 4 * ((2 * n + 3 : ℕ) : ℝ) - 9)
    (hprod0 : 1 ≤ (1 + K / Real.sqrt (n : ℝ)) * (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - 4 / c0))
    (hprod1 : 1 ≤ (1 + K / Real.sqrt (n : ℝ)) * (1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) * (1 - 4 / c1)) :
    let M : ℕ → ℝ := xiPolyaMoments
    let s := Real.sqrt (M (n + 1) / M n)
    let q := 4 / (1 + 2 * s + 9 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ))
    let C := 1 + K / Real.sqrt (n : ℝ)
    ((2 * n + 1 : ℕ) : ℝ) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ≤ C * q ∧
    ((2 * n + 3 : ℕ) : ℝ) * (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1) ≤ C * q := by
  dsimp only
  let M : ℕ → ℝ := xiPolyaMoments
  have hs0_sand := xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n
  have hs1_sand := xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)
  have hmono := xi_y_mono_and_ge_128 hn
  set s := Real.sqrt (M (n + 1) / M n)
  set s1 := Real.sqrt (M (n + 2) / M (n + 1))
  have hs_pos : 0 < s := by linarith only [hmono.1]
  have hs_sq : s ^ 2 = M (n + 1) / M n := Real.sq_sqrt hs0_sand.2.1.le
  have hs1_ge : s ≤ s1 := Real.sqrt_le_sqrt hmono.2
  have hs1_pos : 0 < s1 := lt_of_lt_of_le hs_pos hs1_ge
  have hs1_sq : s1 ^ 2 = M (n + 2) / M (n + 1) := Real.sq_sqrt hs1_sand.2.1.le
  have h21_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have h23_pos : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
  set B := 1 + 2 * s + 9 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set q := 4 / B
  set C := 1 + K / Real.sqrt (n : ℝ)
  have hR0_hi : ((2 * n + 1 : ℕ) : ℝ) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ≤ C * q := by
    have hbl := hs0_sand.2.2.2 (by linarith)
    have he0_pos : 0 < 1 - 4 / c0 := by
      by_contra hle; push Not at hle
      have hf_pos : 0 < 1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ)))) := by
        have h50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1 : 2 / (n : ℝ) ≤ 2 / 50 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h50
        have h2 : 1 / (6 * Real.sqrt (2 * (n : ℝ))) ≤ 1 / 60 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Real.le_sqrt_of_sq_le (show (10 : ℝ) ^ 2 ≤ 2 * (n : ℝ) by linarith)])
        linarith only [h1, h2]
      have hnp : C * (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - 4 / c0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith only [hprod0, hnp]
    have hc04 : 4 ≤ c0 := ((div_lt_one hc0).mp (by linarith only [he0_pos])).le
    have hmgf := (xi_pi_y_exp_ge_mgf (n := n) (by linarith) hc04 hcurv0).2
    have hden_ge : ((2 * n + 1 : ℕ) : ℝ) * B * (1 - 4 / c0) ≤
        2 * (n : ℝ) + 4 * Real.pi * (M (n + 1) / M n) * Real.exp (2 * s) := by
      have h2n_aux : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c0) + (9 / c0) * (1 - 4 / c0) ≤ 2 * (n : ℝ) := by
        have h1 : 1 ≤ (4 * ((2 * n + 1 : ℕ) : ℝ) - 9) / c0 := (one_le_div hc0).mpr h4c0
        have h2 : (9 / c0) * (1 - 4 / c0) ≤ 9 / c0 := by
          have : 0 ≤ (9 / c0) * (4 / c0) := by positivity
          linarith
        have hexp : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c0) + 9 / c0 =
            2 * (n : ℝ) + (1 - (4 * ((2 * n + 1 : ℕ) : ℝ) - 9) / c0) := by
          field_simp [hc0.ne']; push_cast; ring
        linarith
      have h9B : ((2 * n + 1 : ℕ) : ℝ) * (9 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ)) ≤ 9 * s ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ h23_pos]; push_cast; nlinarith [sq_nonneg s]
      have hB_le : ((2 * n + 1 : ℕ) : ℝ) * B ≤ ((2 * n + 1 : ℕ) : ℝ) + ((4 * n + 2 : ℕ) : ℝ) * s + 9 * s ^ 2 := by
        have hexp : ((2 * n + 1 : ℕ) : ℝ) * B = ((2 * n + 1 : ℕ) : ℝ) + ((4 * n + 2 : ℕ) : ℝ) * s +
            ((2 * n + 1 : ℕ) : ℝ) * (9 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ)) := by dsimp only [B]; push_cast; ring
        linarith only [hexp, h9B]
      have hmulB := mul_le_mul_of_nonneg_right hB_le he0_pos.le
      rw [← hs_sq, Real.sqrt_sq hs_pos.le] at hmgf
      have hdist : (((2 * n + 1 : ℕ) : ℝ) + ((4 * n + 2 : ℕ) : ℝ) * s + 9 * s ^ 2) * (1 - 4 / c0) =
          (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c0) + (9 / c0) * (1 - 4 / c0)) +
          (((4 * n + 2 : ℕ) : ℝ) * s + 9 * (s ^ 2 - 1 / c0)) * (1 - 4 / c0) := by ring
      rw [← hs_sq]; linarith only [hmulB, hdist, h2n_aux, hmgf]
    have hden_pos : 0 < ((2 * n + 1 : ℕ) : ℝ) * B * (1 - 4 / c0) := by positivity
    have hbl' : (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ≤
        4 / (((2 * n + 1 : ℕ) : ℝ) * B * (1 - 4 / c0)) :=
      hbl.trans (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge)
    have hmul := mul_le_mul_of_nonneg_left hbl' (show 0 ≤ C * ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c0) by positivity)
    have hRnn : 0 ≤ M n * M (n + 2) / M (n + 1) ^ 2 - 1 := by
      have hcr := hs0_sand.2.2.1
      have hpos : 0 < 4 / (((2 * n + 2 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * s + 9 * (M (n + 1) / M n)) :=
        div_pos (by norm_num) (by linarith only [hs0_sand.2.1, hs_pos, show (0 : ℝ) < ((2 * n + 2 : ℕ) : ℝ) by positivity, show (0 : ℝ) < ((4 * n + 4 : ℕ) : ℝ) * s by positivity])
      linarith only [hcr, hpos]
    have hL : ((2 * n + 1 : ℕ) : ℝ) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ≤
        (C * ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c0)) *
          ((1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1)) := by
      have heq : (C * ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c0)) *
            ((1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1)) =
          (C * (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - 4 / c0)) *
            (((2 * n + 1 : ℕ) : ℝ) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1)) := by ring
      rw [heq]; exact le_mul_of_one_le_left (mul_nonneg (by positivity) hRnn) hprod0
    have hR : (C * ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c0)) *
        (4 / (((2 * n + 1 : ℕ) : ℝ) * B * (1 - 4 / c0))) = C * q := by
      dsimp only [q]; rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (mul_pos (mul_pos h21_pos hB_pos) he0_pos).ne' hB_pos.ne']; ring
    exact hL.trans (hmul.trans_eq hR)
  have hR1_hi : ((2 * n + 3 : ℕ) : ℝ) * (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1) ≤ C * q := by
    have hbl := hs1_sand.2.2.2 (by linarith)
    have he1_pos : 0 < 1 - 4 / c1 := by
      by_contra hle; push Not at hle
      have hf_pos : 0 < 1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)))) := by
        have h51 : (51 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hn 1
        have h1 : 2 / ((n + 1 : ℕ) : ℝ) ≤ 2 / 51 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h51
        have h2 : 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ≤ 1 / 60 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Real.le_sqrt_of_sq_le (show (10 : ℝ) ^ 2 ≤ 2 * ((n + 1 : ℕ) : ℝ) by linarith)])
        linarith only [h1, h2]
      have hnp : C * (1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) * (1 - 4 / c1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith only [hprod1, hnp]
    have hc14 : 4 ≤ c1 := ((div_lt_one hc1).mp (by linarith only [he1_pos])).le
    have hmgf := (xi_pi_y_exp_ge_mgf (n := n + 1) (by linarith) hc14 hcurv1).2
    have hden_ge : ((2 * n + 3 : ℕ) : ℝ) * B * (1 - 4 / c1) ≤
        2 * ((n + 1 : ℕ) : ℝ) + 4 * Real.pi * (M (n + 2) / M (n + 1)) * Real.exp (2 * s1) := by
      have h2n_aux : ((2 * n + 3 : ℕ) : ℝ) * (1 - 4 / c1) + (9 / c1) * (1 - 4 / c1) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
        have h1 : 1 ≤ (4 * ((2 * n + 3 : ℕ) : ℝ) - 9) / c1 := (one_le_div hc1).mpr h4c1
        have h2 : (9 / c1) * (1 - 4 / c1) ≤ 9 / c1 := by
          have : 0 ≤ (9 / c1) * (4 / c1) := by positivity
          linarith
        have hexp : ((2 * n + 3 : ℕ) : ℝ) * (1 - 4 / c1) + 9 / c1 =
            2 * ((n + 1 : ℕ) : ℝ) + (1 - (4 * ((2 * n + 3 : ℕ) : ℝ) - 9) / c1) := by
          field_simp [hc1.ne']; push_cast; ring
        linarith
      have hs2_le : s ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ hs_pos.le hs1_ge 2
      have hB_eq : ((2 * n + 3 : ℕ) : ℝ) * B = ((2 * n + 3 : ℕ) : ℝ) + ((4 * (n + 1) + 2 : ℕ) : ℝ) * s + 9 * s ^ 2 := by
        dsimp only [B]; field_simp [h23_pos.ne']; push_cast; ring
      have hmono_in : ((4 * (n + 1) + 2 : ℕ) : ℝ) * s + 9 * (s ^ 2 - 1 / c1) ≤
          ((4 * (n + 1) + 2 : ℕ) : ℝ) * s1 + 9 * (s1 ^ 2 - 1 / c1) := by
        have h1 := mul_le_mul_of_nonneg_left hs1_ge (by positivity : (0 : ℝ) ≤ ((4 * (n + 1) + 2 : ℕ) : ℝ))
        linarith
      have hmul_in := mul_le_mul_of_nonneg_right hmono_in he1_pos.le
      rw [← hs1_sq, Real.sqrt_sq hs1_pos.le] at hmgf
      have hcomb := hmul_in.trans hmgf
      have hdist : (((2 * n + 3 : ℕ) : ℝ) + ((4 * (n + 1) + 2 : ℕ) : ℝ) * s + 9 * s ^ 2) * (1 - 4 / c1) =
          (((2 * n + 3 : ℕ) : ℝ) * (1 - 4 / c1) + (9 / c1) * (1 - 4 / c1)) +
          (((4 * (n + 1) + 2 : ℕ) : ℝ) * s + 9 * (s ^ 2 - 1 / c1)) * (1 - 4 / c1) := by ring
      rw [hB_eq, ← hs1_sq]; linarith only [hdist, h2n_aux, hcomb]
    have hden_pos : 0 < ((2 * n + 3 : ℕ) : ℝ) * B * (1 - 4 / c1) := by positivity
    have hbl' : (1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) *
        (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1) ≤
        4 / (((2 * n + 3 : ℕ) : ℝ) * B * (1 - 4 / c1)) :=
      hbl.trans (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge)
    have hmul := mul_le_mul_of_nonneg_left hbl' (show 0 ≤ C * ((2 * n + 3 : ℕ) : ℝ) * (1 - 4 / c1) by positivity)
    have hRnn : 0 ≤ M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1 := by
      have hcr := hs1_sand.2.2.1
      have hpos : 0 < 4 / (((2 * (n + 1) + 2 : ℕ) : ℝ) + ((4 * (n + 1) + 4 : ℕ) : ℝ) * s1 + 9 * (M (n + 2) / M (n + 1))) :=
        div_pos (by norm_num) (by linarith only [hs1_sand.2.1, hs1_pos, show (0 : ℝ) < ((2 * (n + 1) + 2 : ℕ) : ℝ) by positivity, show (0 : ℝ) < ((4 * (n + 1) + 4 : ℕ) : ℝ) * s1 by positivity])
      linarith only [hcr, hpos]
    have hL : ((2 * n + 3 : ℕ) : ℝ) * (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1) ≤
        (C * ((2 * n + 3 : ℕ) : ℝ) * (1 - 4 / c1)) *
          ((1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) *
            (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1)) := by
      have heq : (C * ((2 * n + 3 : ℕ) : ℝ) * (1 - 4 / c1)) *
            ((1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) *
              (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1)) =
          (C * (1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) * (1 - 4 / c1)) *
            (((2 * n + 3 : ℕ) : ℝ) * (M (n + 1) * M (n + 3) / M (n + 2) ^ 2 - 1)) := by ring
      rw [heq]; exact le_mul_of_one_le_left (mul_nonneg (by positivity) hRnn) hprod1
    have hR : (C * ((2 * n + 3 : ℕ) : ℝ) * (1 - 4 / c1)) *
        (4 / (((2 * n + 3 : ℕ) : ℝ) * B * (1 - 4 / c1))) = C * q := by
      dsimp only [q]; rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (mul_pos (mul_pos h23_pos hB_pos) he1_pos).ne' hB_pos.ne']; ring
    exact hL.trans (hmul.trans_eq hR)
  exact ⟨hR0_hi, hR1_hi⟩

/-- Master algebraic reduction for `ξ(s)` on `n ≥ 50`. -/
private theorem xi_deg3_of_K_bound {n : ℕ} (hn : 50 ≤ n) {c0 c1 K s0 r23 s21 s23 sa sb : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hK : 0 < K) (hs0 : 0 < s0) (hsa : 0 < sa) (hsb : 0 < sb)
    (hs21 : 0 < s21) (hs23 : 0 < s23)
    (hcurv0 : ∀ u : ℝ, 0 < u → c0 ≤ 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u))
    (hcurv1 : ∀ u : ℝ, 0 < u → c1 ≤ 2 * ((n + 1 : ℕ) : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u))
    (h4c0 : c0 ≤ 4 * ((2 * n + 1 : ℕ) : ℝ) - 9) (h4c1 : c1 ≤ 4 * ((2 * n + 3 : ℕ) : ℝ) - 9)
    (hprod0 : 1 ≤ (1 + K / Real.sqrt (n : ℝ)) * (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - 4 / c0))
    (hprod1 : 1 ≤ (1 + K / Real.sqrt (n : ℝ)) * (1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) * (1 - 4 / c1))
    (hs_ge : s0 ≤ Real.sqrt (n : ℝ))
    (hr23_ge : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt (n : ℝ) ≤ r23)
    (hs21_le : s21 * Real.sqrt ((2 * n + 3 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ))
    (hs23_le : s23 ≤ Real.sqrt ((2 * n + 3 : ℕ) : ℝ))
    (hsa_le : sa ^ 2 ≤ 2 - (1 + K / s0) * (100 / 89 : ℝ))
    (hsb_le : sb ^ 2 ≤ 2 - (100 / 89 : ℝ))
    (hup : 1 / (s23 * sa) + (r23 * K * (100 / 89 : ℝ) + (13 / 10 : ℝ) / s21) / (sa * sb * (sa + sb)) ≤ 1)
    (hdn : (r23 * K * (100 / 89 : ℝ) + (5 / 2 : ℝ) / s23) / (sa * sb * (sa + sb)) ≤ 1) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 3 n) := by
  let M : ℕ → ℝ := xiPolyaMoments
  let γ := xiPolyaJensenGamma
  obtain ⟨⟨hq_pos, hq_le⟩, hR0_lo, hR1_lo⟩ := xi_R0_R1_lower hn
  obtain ⟨hR0_hi, hR1_hi⟩ := xi_R0_R1_upper hn hc0 hc1 hK hcurv0 hcurv1 h4c0 h4c1 hprod0 hprod1
  set s := Real.sqrt (M (n + 1) / M n)
  set q := 4 / (1 + 2 * s + 9 * s ^ 2 / ((2 * n + 3 : ℕ) : ℝ))
  set C := 1 + K / Real.sqrt (n : ℝ)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hC_le : C ≤ 1 + K / s0 := by dsimp only [C]; linarith [div_le_div_of_nonneg_left hK.le hs0 hs_ge]
  have ha_ge : sa ^ 2 ≤ 2 - C * q := by
    have hCq : C * q ≤ (1 + K / s0) * (100 / 89) := mul_le_mul hC_le hq_le hq_pos.le (by positivity)
    linarith
  have ha_pos : 0 < 2 - C * q := lt_of_lt_of_le (sq_pos_of_pos hsa) ha_ge
  have hb_ge : sb ^ 2 ≤ 2 - q := by linarith
  have hb_pos : 0 < 2 - q := lt_of_lt_of_le (sq_pos_of_pos hsb) hb_ge
  set a := 2 - C * q
  set b0 := 2 - q + (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)
  set b1 := 2 - q + (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ)
  have hb0_pos : 0 < b0 := by dsimp only [b0]; linarith [show (0 : ℝ) < (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) by positivity]
  have hb1_pos : 0 < b1 := by dsimp only [b1]; linarith [show (0 : ℝ) < (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) by positivity]
  have hL0_le : a / ((2 * n + 3 : ℕ) : ℝ) ≤ turanDeficit γ n := by
    rw [xi_turanDeficit_formula n]
    exact div_le_div_of_nonneg_right (by dsimp only [a]; linarith) (by positivity)
  have hU0_ge : turanDeficit γ n ≤ b0 / ((2 * n + 3 : ℕ) : ℝ) := by
    rw [xi_turanDeficit_formula n]
    exact div_le_div_of_nonneg_right (by dsimp only [b0]; linarith) (by positivity)
  have hL1_le : a / ((2 * n + 5 : ℕ) : ℝ) ≤ turanDeficit γ (n + 1) := by
    rw [xi_turanDeficit_formula (n + 1)]
    have h23 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; ring
    have h25 : ((2 * (n + 1) + 3 : ℕ) : ℝ) = ((2 * n + 5 : ℕ) : ℝ) := by push_cast; ring
    rw [h23, h25]; exact div_le_div_of_nonneg_right (by dsimp only [a]; linarith) (by positivity)
  have hU1_ge : turanDeficit γ (n + 1) ≤ b1 / ((2 * n + 5 : ℕ) : ℝ) := by
    rw [xi_turanDeficit_formula (n + 1)]
    have h23 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; ring
    have h25 : ((2 * (n + 1) + 3 : ℕ) : ℝ) = ((2 * n + 5 : ℕ) : ℝ) := by push_cast; ring
    rw [h23, h25]; exact div_le_div_of_nonneg_right (by dsimp only [b1]; linarith) (by positivity)
  have hsa_a : sa ≤ Real.sqrt a := Real.le_sqrt_of_sq_le ha_ge
  have hsb_b0 : sb ≤ Real.sqrt b0 := Real.le_sqrt_of_sq_le (by dsimp only [b0]; linarith [show (0 : ℝ) < (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) by positivity])
  have hsb_b1 : sb ≤ Real.sqrt b1 := Real.le_sqrt_of_sq_le (by dsimp only [b1]; linarith [show (0 : ℝ) < (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) by positivity])
  have hinv_diff : ∀ {b : ℝ}, sb ≤ Real.sqrt b → a ≤ b →
      1 / Real.sqrt a - 1 / Real.sqrt b ≤ (b - a) / (sa * sb * (sa + sb)) := fun {b} hsb_b hab => by
    have hsb_pos : 0 < Real.sqrt b := lt_of_lt_of_le hsb hsb_b
    have hsa_pos : 0 < Real.sqrt a := lt_of_lt_of_le hsa hsa_a
    have hid : 1 / Real.sqrt a - 1 / Real.sqrt b = (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
      have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt (ha_pos.trans_le hab).le
      field_simp [hsa_pos.ne', hsb_pos.ne', (add_pos hsa_pos hsb_pos).ne']
      nlinarith only [ha2, hb2]
    rw [hid]
    exact div_le_div_of_nonneg_left (by linarith only [hab]) (by positivity)
      (mul_le_mul (mul_le_mul hsa_a hsb_b hsb.le hsa_pos.le) (add_le_add hsa_a hsb_b) (by positivity) (by positivity))
  have hj1 : 1 / Real.sqrt (a / ((2 * n + 5 : ℕ) : ℝ)) - 1 / Real.sqrt (b0 / ((2 * n + 3 : ℕ) : ℝ)) ≤ 1 := by
    rw [Real.sqrt_div ha_pos.le, Real.sqrt_div hb0_pos.le, one_div_div, one_div_div]
    have hsplit : Real.sqrt ((2 * n + 5 : ℕ) : ℝ) / Real.sqrt a - Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt b0 =
        (Real.sqrt ((2 * n + 5 : ℕ) : ℝ) - Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) / Real.sqrt a +
        Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * (1 / Real.sqrt a - 1 / Real.sqrt b0) := by ring
    rw [hsplit]
    have hs23_pos : 0 < Real.sqrt ((2 * n + 3 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hs25_pos : 0 < Real.sqrt ((2 * n + 5 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hdiff_s : Real.sqrt ((2 * n + 5 : ℕ) : ℝ) - Real.sqrt ((2 * n + 3 : ℕ) : ℝ) ≤ 1 / s23 := by
      have hid : Real.sqrt ((2 * n + 5 : ℕ) : ℝ) - Real.sqrt ((2 * n + 3 : ℕ) : ℝ) =
          2 / (Real.sqrt ((2 * n + 5 : ℕ) : ℝ) + Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) := by
        have h1 : Real.sqrt ((2 * n + 5 : ℕ) : ℝ) ^ 2 = ((2 * n + 5 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) ^ 2 = ((2 * n + 3 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        rw [eq_div_iff (add_pos hs25_pos hs23_pos).ne']; push_cast at h1 h2 ⊢; nlinarith only [h1, h2]
      rw [hid]
      have hge2 : 2 * s23 ≤ Real.sqrt ((2 * n + 5 : ℕ) : ℝ) + Real.sqrt ((2 * n + 3 : ℕ) : ℝ) := by
        have hle : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) ≤ Real.sqrt ((2 * n + 5 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by push_cast; linarith)
        linarith only [hs23_le, hle]
      calc 2 / (Real.sqrt ((2 * n + 5 : ℕ) : ℝ) + Real.sqrt ((2 * n + 3 : ℕ) : ℝ))
          ≤ 2 / (2 * s23) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hge2
        _ = 1 / s23 := by field_simp [hs23.ne']
    have ht1 : (Real.sqrt ((2 * n + 5 : ℕ) : ℝ) - Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) / Real.sqrt a ≤ 1 / (s23 * sa) := by
      calc (Real.sqrt ((2 * n + 5 : ℕ) : ℝ) - Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) / Real.sqrt a
          ≤ (1 / s23) / sa := div_le_div₀ (by positivity) hdiff_s hsa hsa_a
        _ = 1 / (s23 * sa) := by field_simp [hs23.ne', hsa.ne']
    have hr23_nn : 0 ≤ r23 := (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hr23_ge
    have hb0_sub : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * (b0 - a) ≤ r23 * K * (100 / 89 : ℝ) + (13 / 10 : ℝ) / s21 := by
      have hsub_eq : b0 - a = (K / Real.sqrt (n : ℝ)) * q + (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by dsimp only [b0, a, C]; ring
      rw [hsub_eq, mul_add]
      have hp1 : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((K / Real.sqrt (n : ℝ)) * q) ≤ r23 * K * (100 / 89 : ℝ) := by
        have hrew : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((K / Real.sqrt (n : ℝ)) * q) =
            (Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) * K * q := by ring
        rw [hrew]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hr23_ge hK.le) hq_le hq_pos.le (mul_nonneg hr23_nn hK.le)
      have hp2 : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) ≤ (13 / 10 : ℝ) / s21 := by
        have h21_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ h21_pos hs21]
        linarith only [hs21_le]
      linarith only [hp1, hp2]
    have hab0 : a ≤ b0 := by
      have hsub : b0 - a = (K / Real.sqrt (n : ℝ)) * q + (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by dsimp only [b0, a, C]; ring
      have hpos : 0 ≤ (K / Real.sqrt (n : ℝ)) * q + (13 / 10 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by positivity
      linarith only [hsub, hpos]
    have ht2 : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * (1 / Real.sqrt a - 1 / Real.sqrt b0) ≤
        (r23 * K * (100 / 89 : ℝ) + (13 / 10 : ℝ) / s21) / (sa * sb * (sa + sb)) := by
      have h1 := mul_le_mul_of_nonneg_left (hinv_diff hsb_b0 hab0) hs23_pos.le
      rw [← mul_div_assoc] at h1
      exact h1.trans (div_le_div_of_nonneg_right hb0_sub (by positivity))
    linarith only [ht1, ht2, hup]
  have hj2 : 1 / Real.sqrt (a / ((2 * n + 3 : ℕ) : ℝ)) - 1 / Real.sqrt (b1 / ((2 * n + 5 : ℕ) : ℝ)) ≤ 1 := by
    rw [Real.sqrt_div ha_pos.le, Real.sqrt_div hb1_pos.le, one_div_div, one_div_div]
    have hs23_pos : 0 < Real.sqrt ((2 * n + 3 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hs23_le25 : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) ≤ Real.sqrt ((2 * n + 5 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hdrop : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt a - Real.sqrt ((2 * n + 5 : ℕ) : ℝ) / Real.sqrt b1 ≤
        Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * (1 / Real.sqrt a - 1 / Real.sqrt b1) := by
      have hdiv : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt b1 ≤ Real.sqrt ((2 * n + 5 : ℕ) : ℝ) / Real.sqrt b1 :=
        div_le_div_of_nonneg_right hs23_le25 (Real.sqrt_nonneg _)
      have heq : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * (1 / Real.sqrt a - 1 / Real.sqrt b1) =
          Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt a - Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt b1 := by ring
      linarith only [hdiv, heq]
    have hr23_nn : 0 ≤ r23 := (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hr23_ge
    have hb1_sub : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * (b1 - a) ≤ r23 * K * (100 / 89 : ℝ) + (5 / 2 : ℝ) / s23 := by
      have hsub_eq : b1 - a = (K / Real.sqrt (n : ℝ)) * q + (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) := by dsimp only [b1, a, C]; ring
      rw [hsub_eq, mul_add]
      have hp1 : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((K / Real.sqrt (n : ℝ)) * q) ≤ r23 * K * (100 / 89 : ℝ) := by
        have hrew : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((K / Real.sqrt (n : ℝ)) * q) =
            (Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) * K * q := by ring
        rw [hrew]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hr23_ge hK.le) hq_le hq_pos.le (mul_nonneg hr23_nn hK.le)
      have hp2 : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) ≤ (5 / 2 : ℝ) / s23 := by
        have hsq : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * Real.sqrt ((2 * n + 3 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        have hrew : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) =
            (5 / 2 : ℝ) / Real.sqrt ((2 * n + 3 : ℕ) : ℝ) := by
          calc Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ))
              = Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * ((5 / 2 : ℝ) / (Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * Real.sqrt ((2 * n + 3 : ℕ) : ℝ))) := by
                rw [hsq]
            _ = (5 / 2 : ℝ) / Real.sqrt ((2 * n + 3 : ℕ) : ℝ) := by field_simp [hs23_pos.ne']
        rw [hrew]; exact div_le_div_of_nonneg_left (by norm_num) hs23 hs23_le
      linarith only [hp1, hp2]
    have hab1 : a ≤ b1 := by
      have hsub : b1 - a = (K / Real.sqrt (n : ℝ)) * q + (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) := by dsimp only [b1, a, C]; ring
      have hpos : 0 ≤ (K / Real.sqrt (n : ℝ)) * q + (5 / 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) := by positivity
      linarith only [hsub, hpos]
    have ht2 : Real.sqrt ((2 * n + 3 : ℕ) : ℝ) * (1 / Real.sqrt a - 1 / Real.sqrt b1) ≤
        (r23 * K * (100 / 89 : ℝ) + (5 / 2 : ℝ) / s23) / (sa * sb * (sa + sb)) := by
      have h1 := mul_le_mul_of_nonneg_left (hinv_diff hsb_b1 hab1) hs23_pos.le
      rw [← mul_div_assoc] at h1
      exact h1.trans (div_le_div_of_nonneg_right hb1_sub (by positivity))
    linarith only [hdrop, ht2, hdn]
  have hg0 : 0 < γ n := (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic n).1
  have hg1 : 0 < γ (n + 1) := (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic (n + 1)).1
  have hg2 : 0 < γ (n + 2) := (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic (n + 2)).1
  have hg3 : 0 < γ (n + 3) := (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic (n + 3)).1
  have he0_pos : 0 < turanDeficit γ n := lt_of_lt_of_le (div_pos ha_pos (by positivity)) hL0_le
  have he1_pos : 0 < turanDeficit γ (n + 1) := lt_of_lt_of_le (div_pos ha_pos (by positivity)) hL1_le
  exact (jensenPoly_deg3_hyperbolic_iff_turan_deficit_jump hg0 hg1 hg2 hg3 he0_pos he1_pos).2.2
    (a / ((2 * n + 3 : ℕ) : ℝ)) (b0 / ((2 * n + 3 : ℕ) : ℝ))
    (a / ((2 * n + 5 : ℕ) : ℝ)) (b1 / ((2 * n + 5 : ℕ) : ℝ))
    (div_pos ha_pos (by positivity)) hL0_le hU0_ge
    (div_pos ha_pos (by positivity)) hL1_le hU1_ge hj1 hj2

-- ============================================================================
-- SECTION 3: 3-CASE PARTITION CLOSING ALL `n ≥ 50` UNCONDITIONALLY
-- ============================================================================

private theorem xi_fac_sub_le_alpha_div_sqrt {n : ℕ} (hn : 1 ≤ n) {s0 α : ℝ} (hs0 : 0 < s0)
    (hs_ge : s0 ≤ Real.sqrt (n : ℝ)) (hα : 2 / s0 + 118 / 1000 ≤ α) :
    2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))) ≤ α / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h2n : 2 / (n : ℝ) = (2 / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
    rw [div_div, Real.mul_self_sqrt hn_pos.le]
  have hr2 : 1 / (6 * Real.sqrt (2 * (n : ℝ))) ≤ (118 / 1000 : ℝ) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hsn_pos)) hsn_pos]
    have hsq2 : (1000 / 708 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  have h2s : 2 / Real.sqrt (n : ℝ) ≤ 2 / s0 := div_le_div_of_nonneg_left (by norm_num) hs0 hs_ge
  rw [h2n]
  have h1 : (2 / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) ≤ (2 / s0) / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right h2s hsn_pos.le
  calc (2 / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ)))
      ≤ (2 / s0) / Real.sqrt (n : ℝ) + (118 / 1000 : ℝ) / Real.sqrt (n : ℝ) := add_le_add h1 hr2
    _ = (2 / s0 + 118 / 1000) / Real.sqrt (n : ℝ) := (add_div _ _ _).symm
    _ ≤ α / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hα hsn_pos.le

private theorem xi_prod_ge_one_of_endpoints {K α slo shi s : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hslo : 0 < slo) (hs_lo : slo ≤ s) (hs_hi : s ≤ shi)
    (hlo : 1 ≤ (1 + K / slo) * (1 - α / slo) * (47 / 48 : ℝ))
    (hhi : 1 ≤ (1 + K / shi) * (1 - α / shi) * (47 / 48 : ℝ)) :
    1 ≤ (1 + K / s) * (1 - α / s) * (47 / 48 : ℝ) := by
  have hs_pos : 0 < s := lt_of_lt_of_le hslo hs_lo
  have hshi_pos : 0 < shi := lt_of_lt_of_le hs_pos hs_hi
  set u := 1 / s; set u0 := 1 / shi; set u1 := 1 / slo
  have hu0 : u0 ≤ u := one_div_le_one_div_of_le hs_pos hs_hi
  have hu1 : u ≤ u1 := one_div_le_one_div_of_le hslo hs_lo
  have heq : ∀ t : ℝ, 0 < t → (1 + K / t) * (1 - α / t) * (47 / 48 : ℝ) - 1 =
      (47 / 48 : ℝ) * (-K * α * (1 / t) ^ 2 + (K - α) * (1 / t) - 1 / 47) := fun t ht => by
    field_simp [ht.ne']; ring
  have hq0 : 0 ≤ -K * α * u0 ^ 2 + (K - α) * u0 - 1 / 47 := by have := heq shi hshi_pos; linarith
  have hq1 : 0 ≤ -K * α * u1 ^ 2 + (K - α) * u1 - 1 / 47 := by have := heq slo hslo; linarith
  have hquad : 0 ≤ -K * α * u ^ 2 + (K - α) * u - 1 / 47 := by
    by_cases hlen : u0 = u1
    · have : u = u0 := le_antisymm (hu1.trans_eq hlen.symm) hu0
      rw [this]; exact hq0
    · have hlen_pos : 0 < u1 - u0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm hlen)).symm
      have hconv : (-K * α * u ^ 2 + (K - α) * u - 1 / 47) * (u1 - u0) =
          (u1 - u) * (-K * α * u0 ^ 2 + (K - α) * u0 - 1 / 47) +
          (u - u0) * (-K * α * u1 ^ 2 + (K - α) * u1 - 1 / 47) +
          K * α * (u1 - u0) * (u - u0) * (u1 - u) := by ring
      have hrhs : 0 ≤ (u1 - u) * (-K * α * u0 ^ 2 + (K - α) * u0 - 1 / 47) +
          (u - u0) * (-K * α * u1 ^ 2 + (K - α) * u1 - 1 / 47) +
          K * α * (u1 - u0) * (u - u0) * (u1 - u) := by
        have h1 : 0 ≤ (u1 - u) * (-K * α * u0 ^ 2 + (K - α) * u0 - 1 / 47) := mul_nonneg (by linarith) hq0
        have h2 : 0 ≤ (u - u0) * (-K * α * u1 ^ 2 + (K - α) * u1 - 1 / 47) := mul_nonneg (by linarith) hq1
        have h3 : 0 ≤ K * α * (u1 - u0) * (u - u0) * (u1 - u) := by
          have : 0 ≤ u - u0 := by linarith
          have : 0 ≤ u1 - u := by linarith
          positivity
        linarith
      nlinarith
  have := heq s hs_pos; linarith

/-- **`GRH15.2` (UNCONDITIONAL ALL-`n ≥ 50` DEGREE-3 CUBIC JENSEN HYPERBOLICITY FOR RIEMANN `ξ(s)`):**
    For EVERY integer `n ≥ 50`, the degree-3 Jensen polynomial `J^{3,n}_ξ(X)` of the
    Riemann `ξ`-function is unconditionally hyperbolic (all 3 roots strictly real)! -/
theorem xi_all_n_ge_50_deg3_jensen_hyperbolic (n : ℕ) (hn : 50 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 3 n) := by
  have hmono_fac : 1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ)))) ≤
      1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)))) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have h1 : 2 / ((n + 1 : ℕ) : ℝ) ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_left (by norm_num) hn_pos hle
    have h2 : 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ≤ 1 / (6 * Real.sqrt (2 * (n : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
    linarith
  have hs21_of_n0 : ∀ {n0 : ℕ} {s21 : ℝ}, n0 ≤ n → 0 < s21 →
      s21 ^ 2 * ((2 * n0 + 3 : ℕ) : ℝ) ≤ ((2 * n0 + 1 : ℕ) : ℝ) ^ 2 →
      s21 * Real.sqrt ((2 * n + 3 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := fun {n0 s21} hn0 hs21 hsq => by
    have hR : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    have hmono_q : s21 ^ 2 * ((2 * n + 3 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
      have hratio : ((2 * n0 + 1 : ℕ) : ℝ) ^ 2 * ((2 * n + 3 : ℕ) : ℝ) ≤
          ((2 * n + 1 : ℕ) : ℝ) ^ 2 * ((2 * n0 + 3 : ℕ) : ℝ) := by
        have hdiff : ((2 * n + 1 : ℕ) : ℝ) ^ 2 * ((2 * n0 + 3 : ℕ) : ℝ) -
            ((2 * n0 + 1 : ℕ) : ℝ) ^ 2 * ((2 * n + 3 : ℕ) : ℝ) =
            2 * ((n : ℝ) - (n0 : ℝ)) * (4 * (n : ℝ) * (n0 : ℝ) + 6 * ((n : ℝ) + (n0 : ℝ)) + 5) := by
          push_cast; ring
        have hnn : 0 ≤ 2 * ((n : ℝ) - (n0 : ℝ)) * (4 * (n : ℝ) * (n0 : ℝ) + 6 * ((n : ℝ) + (n0 : ℝ)) + 5) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      nlinarith [show (0 : ℝ) < ((2 * n0 + 3 : ℕ) : ℝ) by positivity, show (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) by positivity]
    have hsq' : (s21 * Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) ^ 2 ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hmono_q
    nlinarith [show (0 : ℝ) ≤ s21 * Real.sqrt ((2 * n + 3 : ℕ) : ℝ) by positivity,
      show (0 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) by positivity]
  have hr23_of_n0 : ∀ {n0 : ℕ} {r23 : ℝ}, 1 ≤ n0 → n0 ≤ n → 0 < r23 →
      ((2 * n0 + 3 : ℕ) : ℝ) ≤ r23 ^ 2 * (n0 : ℝ) →
      Real.sqrt ((2 * n + 3 : ℕ) : ℝ) / Real.sqrt (n : ℝ) ≤ r23 := fun {n0 r23} hn01 hn0 hr23 hsq => by
    have hR : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    have hn0_pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hn01
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hsn_pos]
    have hsq' : ((2 * n + 3 : ℕ) : ℝ) ≤ (r23 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : 2 + 3 / (n : ℝ) ≤ 2 + 3 / (n0 : ℝ) := by
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hn0_pos hR]
      have h2 : 2 + 3 / (n0 : ℝ) ≤ r23 ^ 2 := by
        have hdiv : ((2 * n0 + 3 : ℕ) : ℝ) / (n0 : ℝ) = 2 + 3 / (n0 : ℝ) := by
          field_simp [hn0_pos.ne']; push_cast; ring
        have hle := (div_le_iff₀ hn0_pos).mpr hsq
        linarith
      have h3 : ((2 * n + 3 : ℕ) : ℝ) = (2 + 3 / (n : ℝ)) * (n : ℝ) := by
        field_simp [(by positivity : (0 : ℝ) < (n : ℝ)).ne']; push_cast; ring
      rw [h3]; nlinarith [show (0 : ℝ) < (n : ℝ) by positivity]
    exact (Real.sqrt_le_sqrt hsq').trans_eq (Real.sqrt_sq (by positivity))
  by_cases h110 : n ≤ 110
  · -- Case 1: `50 ≤ n ≤ 110` (`c = 192`, `K = 67/100`)
    have hs_lo : (707 / 100 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by
      have : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      norm_num; linarith)
    have hs_hi : Real.sqrt (n : ℝ) ≤ 1049 / 100 := (Real.sqrt_le_sqrt (by
      have : (n : ℝ) ≤ 110 := by exact_mod_cast h110
      linarith)).trans ((Real.sqrt_le_sqrt (by norm_num : (110 : ℝ) ≤ (1049 / 100) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num)))
    have hfac := xi_fac_sub_le_alpha_div_sqrt (n := n) (by linarith) (by norm_num : (0 : ℝ) < 707 / 100) hs_lo (by norm_num : 2 / (707 / 100 : ℝ) + 118 / 1000 ≤ 41 / 100)
    have hp0 : 1 ≤ (1 + (67 / 100 : ℝ) / Real.sqrt (n : ℝ)) * (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - 4 / 192) := by
      have hbase := xi_prod_ge_one_of_endpoints (K := 67 / 100) (α := 41 / 100) (slo := 707 / 100) (shi := 1049 / 100)
        (by norm_num) (by norm_num) (by norm_num) hs_lo hs_hi (by norm_num) (by norm_num)
      have h47 : (1 - 4 / 192 : ℝ) = 47 / 48 := by norm_num
      rw [h47]
      exact hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num))
    have hp1 : 1 ≤ (1 + (67 / 100 : ℝ) / Real.sqrt (n : ℝ)) *
        (1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) * (1 - 4 / 192) :=
      hp0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono_fac (by positivity)) (by norm_num))
    exact xi_deg3_of_K_bound hn (c0 := 192) (c1 := 192) (K := 67 / 100) (s0 := 707 / 100)
      (r23 := 144 / 100) (s21 := 995 / 100) (s23 := 1014 / 100) (sa := 87 / 100) (sb := 93 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => xi_curvature_ge_192 hn hu) (fun u hu => xi_curvature_ge_192 (by linarith) hu)
      (by have : (50 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; push_cast; linarith)
      (by have : (50 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; push_cast; linarith)
      hp0 hp1 hs_lo (hr23_of_n0 (n0 := 50) (by norm_num) hn (by norm_num) (by norm_num))
      (hs21_of_n0 (n0 := 50) hn (by norm_num) (by norm_num))
      (Real.le_sqrt_of_sq_le (by have : (50 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; push_cast; norm_num; linarith))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hgt110 : 110 ≤ n := le_of_not_ge h110
    by_cases h260 : n ≤ 260
    · -- Case 2: `110 ≤ n ≤ 260` (`c = 192`, `K = 67/100`)
      have hs_lo : (1048 / 100 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by
        have : (110 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt110
        norm_num; linarith)
      have hs_hi : Real.sqrt (n : ℝ) ≤ 1613 / 100 := (Real.sqrt_le_sqrt (by
        have : (n : ℝ) ≤ 260 := by exact_mod_cast h260
        linarith)).trans ((Real.sqrt_le_sqrt (by norm_num : (260 : ℝ) ≤ (1613 / 100) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num)))
      have hfac := xi_fac_sub_le_alpha_div_sqrt (n := n) (by linarith) (by norm_num : (0 : ℝ) < 1048 / 100) hs_lo (by norm_num : 2 / (1048 / 100 : ℝ) + 118 / 1000 ≤ 31 / 100)
      have hp0 : 1 ≤ (1 + (67 / 100 : ℝ) / Real.sqrt (n : ℝ)) * (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - 4 / 192) := by
        have hbase := xi_prod_ge_one_of_endpoints (K := 67 / 100) (α := 31 / 100) (slo := 1048 / 100) (shi := 1613 / 100)
          (by norm_num) (by norm_num) (by norm_num) hs_lo hs_hi (by norm_num) (by norm_num)
        have h47 : (1 - 4 / 192 : ℝ) = 47 / 48 := by norm_num
        rw [h47]
        exact hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num))
      have hp1 : 1 ≤ (1 + (67 / 100 : ℝ) / Real.sqrt (n : ℝ)) *
          (1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) * (1 - 4 / 192) :=
        hp0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono_fac (by positivity)) (by norm_num))
      exact xi_deg3_of_K_bound hn (c0 := 192) (c1 := 192) (K := 67 / 100) (s0 := 1048 / 100)
        (r23 := 143 / 100) (s21 := 1479 / 100) (s23 := 1493 / 100) (sa := 89 / 100) (sb := 93 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun u hu => xi_curvature_ge_192 hn hu) (fun u hu => xi_curvature_ge_192 (by linarith) hu)
        (by have : (110 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hgt110; push_cast; linarith)
        (by have : (110 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hgt110; push_cast; linarith)
        hp0 hp1 hs_lo (hr23_of_n0 (n0 := 110) (by norm_num) hgt110 (by norm_num) (by norm_num))
        (hs21_of_n0 (n0 := 110) hgt110 (by norm_num) (by norm_num))
        (Real.le_sqrt_of_sq_le (by have : (110 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hgt110; push_cast; norm_num; linarith))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · -- Case 3: `260 ≤ n` (`c = 12 √n`, `K = 65/100`, holds ALL the way to `∞`!)
      have hgt260 : 260 ≤ n := le_of_not_ge h260
      have hs_lo : (1612 / 100 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by
        have : (260 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt260
        norm_num; linarith)
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le (by norm_num) hs_lo
      have hfac := xi_fac_sub_le_alpha_div_sqrt (n := n) (by linarith) (by norm_num : (0 : ℝ) < 1612 / 100) hs_lo (by norm_num : 2 / (1612 / 100 : ℝ) + 118 / 1000 ≤ 25 / 100)
      have he_eq : 1 - 4 / (12 * Real.sqrt (n : ℝ)) = 1 - (1 / 3 : ℝ) / Real.sqrt (n : ℝ) := by field_simp [hsn_pos.ne']; ring
      have hp0 : 1 ≤ (1 + (65 / 100 : ℝ) / Real.sqrt (n : ℝ)) *
          (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - 4 / (12 * Real.sqrt (n : ℝ))) := by
        rw [he_eq]
        set u := 1 / Real.sqrt (n : ℝ)
        have hu_pos : 0 < u := by positivity
        have hu_le : u ≤ 100 / 1612 := (one_div_le_one_div_of_le (by norm_num) hs_lo).trans (by norm_num)
        have h1 : 1 - (25 / 100 : ℝ) * u ≤ 1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ)))) := by
          dsimp only [u]; rw [mul_one_div]; linarith
        have h2 : 1 - (7 / 12 : ℝ) * u ≤ (1 - (25 / 100 : ℝ) * u) * (1 - (1 / 3 : ℝ) * u) := by
          have hsq : 0 ≤ (25 / 100 : ℝ) * (1 / 3 : ℝ) * u ^ 2 := by positivity
          nlinarith
        have h3 : 1 ≤ (1 + (65 / 100 : ℝ) * u) * (1 - (7 / 12 : ℝ) * u) := by nlinarith
        have hrew1 : (1 + (65 / 100 : ℝ) / Real.sqrt (n : ℝ)) = 1 + (65 / 100 : ℝ) * u := by dsimp only [u]; ring
        have hrew2 : (1 - (1 / 3 : ℝ) / Real.sqrt (n : ℝ)) = 1 - (1 / 3 : ℝ) * u := by dsimp only [u]; ring
        rw [hrew1, hrew2]
        have h4 : (1 + (65 / 100 : ℝ) * u) * ((1 - (25 / 100 : ℝ) * u) * (1 - (1 / 3 : ℝ) * u)) ≤
            (1 + (65 / 100 : ℝ) * u) * ((1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - (1 / 3 : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by nlinarith)) (by positivity)
        have h5 : (1 + (65 / 100 : ℝ) * u) * (1 - (7 / 12 : ℝ) * u) ≤
            (1 + (65 / 100 : ℝ) * u) * ((1 - (25 / 100 : ℝ) * u) * (1 - (1 / 3 : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith [h3.trans (h5.trans h4), show (1 + (65 / 100 : ℝ) * u) * ((1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - (1 / 3 : ℝ) * u)) =
          (1 + (65 / 100 : ℝ) * u) * (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (1 - (1 / 3 : ℝ) * u) by ring]
      have hp1 : 1 ≤ (1 + (65 / 100 : ℝ) / Real.sqrt (n : ℝ)) *
          (1 - (2 / ((n + 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))) * (1 - 4 / (12 * Real.sqrt (n : ℝ))) :=
        hp0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono_fac (by positivity))
          (by rw [he_eq, div_eq_mul_one_div]; have : 1 / Real.sqrt (n : ℝ) ≤ 100 / 1612 := (one_div_le_one_div_of_le (by norm_num) hs_lo).trans (by norm_num); linarith))
      have h4c0 : 12 * Real.sqrt (n : ℝ) ≤ 4 * ((2 * n + 1 : ℕ) : ℝ) - 9 := by
        have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 16 := by
          rw [le_div_iff₀ (by norm_num)]
          have h1 : (260 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt260
          have h2 : (16 * Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
          nlinarith [Real.sqrt_nonneg (n : ℝ)]
        have h1 : (260 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt260
        push_cast; linarith
      exact xi_deg3_of_K_bound hn (c0 := 12 * Real.sqrt (n : ℝ)) (c1 := 12 * Real.sqrt (n : ℝ))
        (K := 65 / 100) (s0 := 1612 / 100) (r23 := 142 / 100) (s21 := 227 / 10) (s23 := 2286 / 100)
        (sa := 91 / 100) (sb := 93 / 100)
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun u hu => xi_curvature_ge_12sqrt (by linarith) hu)
        (fun u hu => (xi_curvature_ge_12sqrt (by linarith) hu).trans (by
          have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg u)
          linarith))
        h4c0 (by push_cast at h4c0 ⊢; linarith) hp0 hp1 hs_lo
        (hr23_of_n0 (n0 := 260) (by norm_num) hgt260 (by norm_num) (by norm_num))
        (hs21_of_n0 (n0 := 260) hgt260 (by norm_num) (by norm_num))
        (Real.le_sqrt_of_sq_le (by have : (260 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hgt260; push_cast; norm_num; linarith))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end

#print axioms xi_all_n_ge_50_deg3_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe50CubicTailTheorem
