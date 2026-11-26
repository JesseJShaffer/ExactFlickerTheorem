module

public import RiemannHypothesis.Research.Chi4FourthMomentAndV3Bounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticTailEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4CramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4MGFExponentialLowerBound
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4SharpBLAndMGFBoost
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4FourthMomentAndV3Bounds

@[expose] public section

-- ============================================================================
-- SECTION 1: 7 VERIFIED CURVATURE FLOORS & BOOSTED MGF `√y_n` LOWER BOUNDS
-- ============================================================================

private theorem chi4_curv_pair {n n0 : ℕ} {c uA uB eALo eAHi eBLo : ℝ}
    (hn : n0 ≤ n) (huA : 0 < uA) (huAB : uA < uB)
    (heALo : eALo ≤ Real.exp (2 * uA)) (heAHi : Real.exp (2 * uA) ≤ eAHi) (heBLo : eBLo ≤ Real.exp (2 * uB))
    (hslopeA : 2 * (31416 / 10000 : ℝ) * eAHi ≤ 4 * (n0 : ℝ) / uA ^ 3)
    (hvalMid : c ≤ 2 * (n0 : ℝ) / uB ^ 2 + (31415 / 10000 : ℝ) * eALo)
    (hslopeB : 4 * (n0 : ℝ) / uB ^ 3 ≤ 2 * (31415 / 10000 : ℝ) * eBLo) :
    ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) :=
  curvature_ge_of_tangent_pair_gen (α := Real.pi) (αLo := 31415 / 10000) (αHi := 31416 / 10000)
    hn (by norm_num) (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_lt_d4])
    huA huAB heALo heAHi heBLo hslopeA hvalMid hslopeB

theorem chi4_curv_168 {n : ℕ} (hn : 119 ≤ n) :
    ∀ u : ℝ, 0 < u → (168 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) :=
  chi4_curv_pair (n0 := 119) (uA := 1527 / 1000) (uB := 191 / 125)
    (eALo := 21199 / 1000) (eAHi := 21201 / 1000) (eBLo := 10621 / 500) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8' (bLo := 36621 / 25000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8' (bHi := 29297 / 20000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8' (bLo := 146521 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi4_curv_169 {n : ℕ} (hn : 120 ≤ n) :
    ∀ u : ℝ, 0 < u → (169 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) :=
  chi4_curv_pair (n0 := 120) (uA := 153 / 100) (uB := 1531 / 1000)
    (eALo := 10663 / 500) (eAHi := 21329 / 1000) (eBLo := 2137 / 100) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8' (bLo := 73297 / 50000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8' (bHi := 29319 / 20000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8' (bLo := 146631 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi4_curv_193 {n : ℕ} (hn : 149 ≤ n) :
    ∀ u : ℝ, 0 < u → (193 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) :=
  chi4_curv_pair (n0 := 149) (uA := 317 / 200) (uB := 793 / 500)
    (eALo := 23807 / 1000) (eAHi := 23809 / 1000) (eBLo := 11927 / 500) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8' (bLo := 9289 / 6250) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8' (bHi := 1189 / 800) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8' (bLo := 148661 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi4_curv_231 {n : ℕ} (hn : 199 ≤ n) :
    ∀ u : ℝ, 0 < u → (231 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) :=
  chi4_curv_pair (n0 := 199) (uA := 83 / 50) (uB := 1661 / 1000)
    (eALo := 1383 / 50) (eAHi := 13831 / 500) (eBLo := 13857 / 500) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8' (bLo := 151437 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8' (bHi := 75719 / 50000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8' (bLo := 75737 / 50000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi4_curv_305 {n : ℕ} (hn : 309 ≤ n) :
    ∀ u : ℝ, 0 < u → (305 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) :=
  chi4_curv_pair (n0 := 309) (uA := 1777 / 1000) (uB := 889 / 500)
    (eALo := 4369 / 125) (eAHi := 6991 / 200) (eBLo := 17511 / 500) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8' (bLo := 38983 / 25000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8' (bHi := 155933 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8' (bLo := 155971 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi4_curv_416 {n : ℕ} (hn : 499 ≤ n) :
    ∀ u : ℝ, 0 < u → (416 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) :=
  chi4_curv_pair (n0 := 499) (uA := 1909 / 1000) (uB := 191 / 100)
    (eALo := 45511 / 1000) (eAHi := 22757 / 500) (eBLo := 22801 / 500) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8' (bLo := 161163 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8' (bHi := 40291 / 25000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8' (bLo := 161203 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi4_curv_496 {n : ℕ} (hn : 650 ≤ n) :
    ∀ u : ℝ, 0 < u → (496 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) :=
  chi4_curv_pair (n0 := 650) (uA := 248 / 125) (uB := 397 / 200)
    (eALo := 13219 / 250) (eAHi := 52879 / 1000) (eBLo := 6623 / 125) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8' (bLo := 164213 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8' (bHi := 82107 / 50000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8' (bLo := 32851 / 20000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

/-- Boosted MGF lower bound on `√(M_{n+1}/M_n)` for `L(s, χ_{-4})` (`n ≥ n0 ≥ 75`). -/
theorem chi4_sy_ge_of_mgf_boost {n n0 : ℕ} {c sy0 eHi : ℝ}
    (hn0 : 75 ≤ n0) (hn : n0 ≤ n) (hc : 4 < c) (_hsy0_pos : 0 < sy0)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u))
    (heHi : Real.exp (2 * sy0) ≤ eHi)
    (hchk : (31416 / 10000 : ℝ) * eHi <
      (((4 * n0 + 2 : ℕ) : ℝ) / sy0 + 23 / 9 - (23 / 9) / (c * (193 / 100 : ℝ) ^ 2)) * (1 - 4 / c)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    sy0 ≤ Real.sqrt (M (n + 1) / M n) := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  set y := M (n + 1) / M n
  set sy := Real.sqrt y
  have hy_pos : 0 < y := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hsy_pos : 0 < sy := Real.sqrt_pos.mpr hy_pos
  have hsy193 : (193 / 100 : ℝ) ≤ sy := (chi4_y_mono_and_ge_193 (hn0.trans hn)).1
  have hy193 : (193 / 100 : ℝ) ^ 2 ≤ y := by
    have hsq : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
    rw [← hsq]; exact pow_le_pow_left₀ (by norm_num) hsy193 2
  have hmgf := chi4_pi_y_exp_ge_mgf_boost (by linarith : 1 ≤ n) hc hcurv
  dsimp only at hmgf
  have hdiv : (((4 * n + 2 : ℕ) : ℝ) / sy + 23 / 9 - (23 / 9) / (c * y)) * (1 - 4 / c) ≤
      Real.pi * Real.exp (2 * sy) := by
    have h1 := div_le_div_of_nonneg_right hmgf hy_pos.le
    have hsy_y : sy / y = 1 / sy := by
      rw [div_eq_div_iff hy_pos.ne' hsy_pos.ne', one_mul, Real.mul_self_sqrt hy_pos.le]
    have hL : (((4 * n + 2 : ℕ) : ℝ) * sy + (23 / 9 : ℝ) * (y - 1 / c)) * (1 - 4 / c) / y =
        (((4 * n + 2 : ℕ) : ℝ) / sy + 23 / 9 - (23 / 9) / (c * y)) * (1 - 4 / c) := by
      calc (((4 * n + 2 : ℕ) : ℝ) * sy + (23 / 9 : ℝ) * (y - 1 / c)) * (1 - 4 / c) / y
          = (((4 * n + 2 : ℕ) : ℝ) * (sy / y) + (23 / 9 : ℝ) * (y / y) - (23 / 9 : ℝ) / (c * y)) * (1 - 4 / c) := by
            field_simp [hy_pos.ne', (show 0 < c by linarith).ne']; ring
        _ = (((4 * n + 2 : ℕ) : ℝ) / sy + 23 / 9 - (23 / 9) / (c * y)) * (1 - 4 / c) := by
            rw [hsy_y, div_self hy_pos.ne']; ring
    have hR : Real.pi * y * Real.exp (2 * sy) / y = Real.pi * Real.exp (2 * sy) := by field_simp [hy_pos.ne']
    rwa [hL, hR] at h1
  by_contra hlt; push Not at hlt
  have h1m_nn : 0 ≤ 1 - 4 / c := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h42_le : ((4 * n0 + 2 : ℕ) : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by linarith : 4 * n0 + 2 ≤ 4 * n + 2)
  have hterm1 : ((4 * n0 + 2 : ℕ) : ℝ) / sy0 ≤ ((4 * n + 2 : ℕ) : ℝ) / sy :=
    div_le_div₀ (by positivity) h42_le hsy_pos hlt.le
  have hterm3 : (23 / 9 : ℝ) / (c * y) ≤ (23 / 9 : ℝ) / (c * (193 / 100 : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hy193 (by linarith))
  have hlhs_le : (((4 * n0 + 2 : ℕ) : ℝ) / sy0 + 23 / 9 - (23 / 9) / (c * (193 / 100 : ℝ) ^ 2)) * (1 - 4 / c) ≤
      Real.pi * Real.exp (2 * sy) :=
    (mul_le_mul_of_nonneg_right (by linarith) h1m_nn).trans hdiv
  have he_lt : Real.exp (2 * sy) ≤ eHi := (Real.exp_le_exp.mpr (by linarith)).trans heHi
  have hpi_le : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hub : Real.pi * Real.exp (2 * sy) ≤ (31416 / 10000 : ℝ) * eHi :=
    mul_le_mul hpi_le he_lt (Real.exp_pos _).le (by norm_num)
  linarith

-- ============================================================================
-- SECTION 2: SHARP `V_2`, `H`, TWO-SIDED `V_3` & REGIME WRAPPERS
-- ============================================================================

theorem chi4_N_V2_le_sharp {n nLo : ℕ} {c sy_lo inv_sq2n B_hi : ℝ}
    (hnLo : 1 ≤ nLo) (hn : nLo ≤ n) (hc : 4 < c) (hsy_pos : 0 < sy_lo) (hinv_nn : 0 ≤ inv_sq2n)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u))
    (hsy_ge : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)))
    (h4c : c ≤ 4 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hinv2n : 1 ≤ 36 * inv_sq2n ^ 2 * (2 * (nLo : ℝ)))
    (hbl_pos : 0 < 1 - 2 / (nLo : ℝ) - inv_sq2n)
    (hB_chk : 4 ≤ B_hi * ((1 + 2 * sy_lo) * (1 - 4 / c) * (1 - 2 / (nLo : ℝ) - inv_sq2n))) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    ((2 * n + 1 : ℕ) : ℝ) * (M (n + 2) / (M n * y ^ 2) - 1) ≤ B_hi := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  set y : ℝ := M (n + 1) / M n
  set sy : ℝ := Real.sqrt y
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  have hN_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsand := chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n
  have hMn_pos : 0 < M n := hsand.1
  have hMn1_pos : 0 < M (n + 1) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  have hV2_eq : V2 = M n * M (n + 2) / M (n + 1) ^ 2 - 1 := by
    dsimp only [V2, y]; field_simp [hMn_pos.ne', hMn1_pos.ne']
  have hV2_nn : 0 ≤ V2 := by
    rw [hV2_eq]
    have hcr := hsand.2.2.1
    have hsy_p : 0 < sy := lt_of_lt_of_le hsy_pos hsy_ge
    have hy_p : 0 < y := hsand.2.1
    have hpos : 0 < 4 / (((2 * n + 1 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * sy + 5 * y) := by positivity
    linarith only [hcr, hpos]
  have hbl := chi4_bl_turan_upper_sharp (hnLo.trans hn)
  dsimp only at hbl; rw [← hV2_eq] at hbl
  have hmgf := chi4_pi_y_exp_ge_mgf (hnLo.trans hn) (by linarith) hcurv
  dsimp only at hmgf
  have h1m_pos : 0 < 1 - 4 / c := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hden_ge : ((2 * n + 1 : ℕ) : ℝ) * (1 + 2 * sy_lo) * (1 - 4 / c) ≤
      2 * (n : ℝ) + Real.pi * y * Real.exp (2 * sy) := by
    have h4c_n : c ≤ 4 * ((2 * n + 1 : ℕ) : ℝ) := h4c.trans (by exact_mod_cast (by linarith : 4 * (2 * nLo + 1) ≤ 4 * (2 * n + 1)))
    have h2n : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) ≤ 2 * (n : ℝ) := by
      have h4div : 1 ≤ ((2 * n + 1 : ℕ) : ℝ) * (4 / c) := by rw [mul_div_assoc', one_le_div (by linarith)]; linarith
      push_cast at h4div ⊢; linarith
    have hsy_m : ((4 * n + 2 : ℕ) : ℝ) * sy_lo * (1 - 4 / c) ≤ ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy_ge (by positivity)) h1m_pos.le
    have hexp : ((2 * n + 1 : ℕ) : ℝ) * (1 + 2 * sy_lo) * (1 - 4 / c) =
        ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) + ((4 * n + 2 : ℕ) : ℝ) * sy_lo * (1 - 4 / c) := by push_cast; ring
    linarith only [hmgf, h2n, hsy_m, hexp]
  have hbl_fac_le : 1 - 2 / (nLo : ℝ) - inv_sq2n ≤ 1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ)))) := by
    have hn_le : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnLo_pos : (0 : ℝ) < (nLo : ℝ) := Nat.cast_pos.mpr (by linarith)
    have h2 : 2 / (n : ℝ) ≤ 2 / (nLo : ℝ) := div_le_div_of_nonneg_left (by norm_num) hnLo_pos hn_le
    have hsq_le : 1 / (6 * Real.sqrt (2 * (n : ℝ))) ≤ inv_sq2n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hnLo_pos hn_le
      have hs_pos : 0 < 6 * Real.sqrt (2 * (n : ℝ)) := by positivity
      rw [div_le_iff₀ hs_pos]
      have hsq : 1 ≤ (inv_sq2n * (6 * Real.sqrt (2 * (n : ℝ)))) ^ 2 := by
        have hr : (inv_sq2n * (6 * Real.sqrt (2 * (n : ℝ)))) ^ 2 = 36 * inv_sq2n ^ 2 * (2 * (n : ℝ)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hr]; exact hinv2n.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      nlinarith only [hsq, mul_nonneg hinv_nn hs_pos.le]
    linarith only [h2, hsq_le]
  have hden_pos : 0 < ((2 * n + 1 : ℕ) : ℝ) * (1 + 2 * sy_lo) * (1 - 4 / c) := by positivity
  have hL_le : (1 - 2 / (nLo : ℝ) - inv_sq2n) * V2 ≤
      4 / (((2 * n + 1 : ℕ) : ℝ) * (1 + 2 * sy_lo) * (1 - 4 / c)) :=
    (mul_le_mul_of_nonneg_right hbl_fac_le hV2_nn).trans
      (hbl.trans (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge))
  have hmul := mul_le_mul_of_nonneg_left hL_le (show 0 ≤ ((2 * n + 1 : ℕ) : ℝ) * ((1 + 2 * sy_lo) * (1 - 4 / c)) by positivity)
  have hR_eq : ((2 * n + 1 : ℕ) : ℝ) * ((1 + 2 * sy_lo) * (1 - 4 / c)) *
      (4 / (((2 * n + 1 : ℕ) : ℝ) * (1 + 2 * sy_lo) * (1 - 4 / c))) = 4 := by
    have h12 : (0 : ℝ) < 1 + 2 * sy_lo := by positivity
    field_simp [hN_pos.ne', h12.ne', h1m_pos.ne']
  rw [hR_eq] at hmul
  have hfac_pos : 0 < (1 + 2 * sy_lo) * (1 - 4 / c) * (1 - 2 / (nLo : ℝ) - inv_sq2n) := by positivity
  have hL_eq : ((2 * n + 1 : ℕ) : ℝ) * ((1 + 2 * sy_lo) * (1 - 4 / c)) * ((1 - 2 / (nLo : ℝ) - inv_sq2n) * V2) =
      (((2 * n + 1 : ℕ) : ℝ) * V2) * ((1 + 2 * sy_lo) * (1 - 4 / c) * (1 - 2 / (nLo : ℝ) - inv_sq2n)) := by ring
  rw [hL_eq] at hmul
  exact le_of_mul_le_mul_right (hmul.trans hB_chk) hfac_pos

theorem chi4_H_spec_theta {n nLo : ℕ} {c θ sy_lo sy_hi psiN : ℝ}
    (hnLo : 1 ≤ nLo) (hn : nLo ≤ n) (hc : 4 < c) (hθ0 : 0 < θ) (hθsy_lo : 1 < θ * sy_lo)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u))
    (hsy_lo : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)))
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) ≤ sy_hi)
    (hexp_cond : Real.exp (2 * (1 - θ) * Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u))) ≤
      θ ^ 2 * Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) *
      (θ * Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) - 1) * (1 - 4 / c))
    (hpsi_chk : 8 * ((2 * nLo + 1 : ℕ) : ℝ) * θ ^ 4 * (θ * sy_hi - 1) ≤ psiN * (nLo : ℝ) * (θ * sy_hi + 1)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    ∃ H : ℝ, 0 < H ∧
      (∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + Real.pi * Real.exp (2 * u) / u ^ 2) ∧
      16 * ((2 * n + 1 : ℕ) : ℝ) ≤ psiN * (y ^ 2 * H) := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  set y : ℝ := M (n + 1) / M n
  set sy : ℝ := Real.sqrt y
  have hy_pos : 0 < y := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hθsy : 1 < θ * sy := lt_of_lt_of_le hθsy_lo (mul_le_mul_of_nonneg_left hsy_lo hθ0.le)
  have hθsy_hi : 1 < θ * sy_hi := lt_of_lt_of_le hθsy (mul_le_mul_of_nonneg_left hsy_hi hθ0.le)
  refine ⟨(2 * (n : ℝ) / (θ ^ 4 * y ^ 2)) * ((θ * sy + 1) / (θ * sy - 1)), ?_,
    chi4_h_inf_theta (hnLo.trans hn) hc hθ0 hcurv hθsy hexp_cond, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
    have : 0 < θ * sy - 1 := by linarith
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
    have hnLo_pos : (0 : ℝ) < (nLo : ℝ) := Nat.cast_pos.mpr (by linarith)
    have hy2H : y ^ 2 * ((2 * (n : ℝ) / (θ ^ 4 * y ^ 2)) * ((θ * sy + 1) / (θ * sy - 1))) =
        2 * (n : ℝ) / θ ^ 4 * ((θ * sy + 1) / (θ * sy - 1)) := by field_simp [hy_pos.ne', hθ0.ne']
    rw [hy2H]
    have hfrac_mono : (θ * sy_hi + 1) / (θ * sy_hi - 1) ≤ (θ * sy + 1) / (θ * sy - 1) := by
      have h1 : (θ * sy_hi + 1) / (θ * sy_hi - 1) = 1 + 2 / (θ * sy_hi - 1) := by field_simp [(show 0 < θ * sy_hi - 1 by linarith).ne']; ring
      have h2 : (θ * sy + 1) / (θ * sy - 1) = 1 + 2 / (θ * sy - 1) := by field_simp [(show 0 < θ * sy - 1 by linarith).ne']; ring
      rw [h1, h2]
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (show 0 < θ * sy - 1 by linarith)
        (by linarith [mul_le_mul_of_nonneg_left hsy_hi hθ0.le] : θ * sy - 1 ≤ θ * sy_hi - 1)]
    have hpsi_nn : 0 ≤ psiN := by
      have hposL : 0 < 8 * ((2 * nLo + 1 : ℕ) : ℝ) * θ ^ 4 * (θ * sy_hi - 1) := by
        have : 0 < θ * sy_hi - 1 := by linarith
        positivity
      have hposR : 0 < (nLo : ℝ) * (θ * sy_hi + 1) := by positivity
      by_contra hlt; push Not at hlt; linarith [mul_neg_of_neg_of_pos hlt hposR]
    have hn_ratio : ((2 * n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ((2 * nLo + 1 : ℕ) : ℝ) / (nLo : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hnLo_pos]
      have : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith only [this]
    have hstep1 : 16 * ((2 * n + 1 : ℕ) : ℝ) ≤ psiN * (2 * (n : ℝ) / θ ^ 4 * ((θ * sy_hi + 1) / (θ * sy_hi - 1))) := by
      have h2 := (div_le_iff₀ hn_pos).mp hn_ratio
      have h3 : 8 * ((2 * nLo + 1 : ℕ) : ℝ) / (nLo : ℝ) ≤ psiN / θ ^ 4 * ((θ * sy_hi + 1) / (θ * sy_hi - 1)) := by
        rw [div_le_iff₀ hnLo_pos]
        have heq : psiN / θ ^ 4 * ((θ * sy_hi + 1) / (θ * sy_hi - 1)) * (nLo : ℝ) =
            (psiN * (nLo : ℝ) * (θ * sy_hi + 1)) / (θ ^ 4 * (θ * sy_hi - 1)) := by
          field_simp [hθ0.ne', (show 0 < θ * sy_hi - 1 by linarith).ne']
        rw [heq, le_div_iff₀ (mul_pos (pow_pos hθ0 4) (by linarith))]
        linarith only [hpsi_chk]
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * (n : ℝ) by positivity)
      have hL : 16 * ((2 * n + 1 : ℕ) : ℝ) ≤ 8 * ((2 * nLo + 1 : ℕ) : ℝ) / (nLo : ℝ) * (2 * (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 16)
        linarith [show 8 * ((2 * nLo + 1 : ℕ) : ℝ) / (nLo : ℝ) * (2 * (n : ℝ)) =
          16 * (((2 * nLo + 1 : ℕ) : ℝ) / (nLo : ℝ) * (n : ℝ)) by ring]
      linarith [show psiN / θ ^ 4 * ((θ * sy_hi + 1) / (θ * sy_hi - 1)) * (2 * (n : ℝ)) =
        psiN * (2 * (n : ℝ) / θ ^ 4 * ((θ * sy_hi + 1) / (θ * sy_hi - 1))) by ring]
    exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac_mono (by positivity)) hpsi_nn)

theorem chi4_deg4_tail_regime {n nLo : ℕ} {c sy_lo inv_sq2n t0 B_hi psiN spsi s1 s3 : ℝ}
    (hnLo : 1 ≤ nLo) (hn : nLo ≤ n) (hc : 4 < c)
    (hsy_pos : 0 < sy_lo) (hinv_nn : 0 ≤ inv_sq2n) (ht0_pos : 0 < t0)
    (hBhi_pos : 0 < B_hi) (hspsi_nn : 0 ≤ spsi) (hspsi_sq : psiN ≤ spsi ^ 2)
    (hs1_neg : s1 < 0) (hs3_pos : 0 < s3)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u))
    (hsy_ge : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)))
    (h4c : c ≤ 4 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hinv2n : 1 ≤ 36 * inv_sq2n ^ 2 * (2 * (nLo : ℝ)))
    (hbl_pos : 0 < 1 - 2 / (nLo : ℝ) - inv_sq2n)
    (hB_chk : 4 ≤ B_hi * ((1 + 2 * sy_lo) * (1 - 4 / c) * (1 - 2 / (nLo : ℝ) - inv_sq2n)))
    (ht0_chk : 1 ≤ t0 ^ 2 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hs1_gt6 : 6 * t0 < -s1) (hs3_lt : s3 * t0 < 1)
    (hmid : B_hi * (((2 * nLo + 1 : ℕ) : ℝ) + 6) ^ 2 < ((2 * nLo + 1 : ℕ) : ℝ) * (((2 * nLo + 1 : ℕ) : ℝ) + 2))
    (hH_spec : ∃ H : ℝ, 0 < H ∧
      (∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + Real.pi * Real.exp (2 * u) / u ^ 2) ∧
      16 * ((2 * n + 1 : ℕ) : ℝ) ≤ psiN * (((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) ^ 2 * H))
    (hp1_0 : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → quarticOuterPoly 0 psiN spsi s1 true t < 0)
    (hp1_hi : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → quarticOuterPoly B_hi psiN spsi s1 true t < 0)
    (hp3_0 : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → quarticOuterPoly 0 psiN spsi s3 false t < 0)
    (hp3_hi : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → quarticOuterPoly B_hi psiN spsi s3 false t < 0) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set y : ℝ := M (n + 1) / M n
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
  obtain ⟨H, hH_pos, hH_lb, hH_psi⟩ := hH_spec
  obtain ⟨hMn, hMn1, hMn4, hV2_nn, hV4_ge, hV3_cs, hV4_H⟩ := chi4_fourth_moment_bound (hnLo.trans hn) hH_pos hH_lb
  have hV2_ub : N * V2 ≤ B_hi := chi4_N_V2_le_sharp hnLo hn hc hsy_pos hinv_nn hcurv hsy_ge h4c hinv2n hbl_pos hB_chk
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hV4_ub : N ^ 2 * (V4 - V2 ^ 2) ≤ psiN * (N * V2) := by
    have h1 := mul_le_mul_of_nonneg_left hV4_H (sq_nonneg N)
    have h2 : 16 * N / (y ^ 2 * H) ≤ psiN := (div_le_iff₀ (mul_pos (sq_pos_of_pos hy_pos) hH_pos)).mpr hH_psi
    have h3 : N ^ 2 * ((16 / (y ^ 2 * H)) * V2) = (16 * N / (y ^ 2 * H)) * (N * V2) := by ring
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hN_pos.le hV2_nn))
  have hV3_abs : (N * Real.sqrt N * V3) ^ 2 ≤ (spsi * (N * V2)) ^ 2 := by
    have hr2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
    have hL : (N * Real.sqrt N * V3) ^ 2 = N * (N ^ 2 * V3 ^ 2) := by
      calc (N * Real.sqrt N * V3) ^ 2 = N ^ 2 * Real.sqrt N ^ 2 * V3 ^ 2 := by ring
        _ = N ^ 2 * N * V3 ^ 2 := by rw [hr2]
        _ = N * (N ^ 2 * V3 ^ 2) := by ring
    have h1 : N ^ 2 * V3 ^ 2 ≤ V2 * (N ^ 2 * (V4 - V2 ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hV3_cs (sq_nonneg N); linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left hV4_ub hV2_nn
    have h3 : N * (V2 * (psiN * (N * V2))) = psiN * (N * V2) ^ 2 := by ring
    rw [hL, mul_pow]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) hN_pos.le).trans (by rw [h3]; exact mul_le_mul_of_nonneg_right hspsi_sq (sq_nonneg _))
  have hnn_spsi : 0 ≤ spsi * (N * V2) := mul_nonneg hspsi_nn (mul_nonneg hN_pos.le hV2_nn)
  have hV3_left : N * Real.sqrt N * V3 ≤ spsi * (N * V2) := by nlinarith only [hV3_abs, hnn_spsi]
  have hV3_right : -(spsi * (N * V2)) ≤ N * Real.sqrt N * V3 := by nlinarith only [hV3_abs, hnn_spsi]
  have hN_ge : ((2 * nLo + 1 : ℕ) : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by linarith : 2 * nLo + 1 ≤ 2 * n + 1)
  have ht_le : 1 / Real.sqrt N ≤ t0 := by
    have hr_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    rw [div_le_iff₀ hr_pos]
    have hsq : 1 ≤ (t0 * Real.sqrt N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]; exact ht0_chk.trans (mul_le_mul_of_nonneg_left hN_ge (sq_nonneg t0))
    nlinarith only [hsq, mul_nonneg ht0_pos.le hr_pos.le]
  have hs1_n : 6 / Real.sqrt N < -s1 := by
    have : 6 / Real.sqrt N ≤ 6 * t0 := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left ht_le (by norm_num)
    linarith only [this, hs1_gt6]
  have hs3_n : s3 < Real.sqrt N := by
    have hr_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have h1 : s3 * (1 / Real.sqrt N) ≤ s3 * t0 := mul_le_mul_of_nonneg_left ht_le hs3_pos.le
    rw [mul_one_div] at h1
    exact (div_lt_one hr_pos).mp (lt_of_le_of_lt h1 hs3_lt)
  have hmid_n : B_hi * (N + 6) ^ 2 < N * (N + 2) := mid_ratio_mono' (Nat.cast_pos.mpr (Nat.succ_pos _)) hN_ge hmid
  have ht_nn : 0 ≤ 1 / Real.sqrt N := by positivity
  exact jensenPoly_deg4_hyperbolic_of_two_sided_V3 (γ := charPolyaJensenGamma 4 chi4Z .odd1) (M := M)
    (fun _ _ => rfl) hMn hMn1 hMn4 rfl rfl rfl hBhi_pos hs1_neg hs3_pos hs1_n hs3_n hmid_n
    hV2_nn hV2_ub hV4_ge hV4_ub hV3_left hV3_right
    (hp1_0 _ ht_nn ht_le) (hp1_hi _ ht_nn ht_le) (hp3_0 _ ht_nn ht_le) (hp3_hi _ ht_nn ht_le)

/-- Pure algebraic convexity helper for `C_n(s) ≤ R_max * D_p(s)` on `[sy_lo, sy_hi]`. -/
private theorem chi4_quad_ratio_le {NLo NHi c sy_lo sy_hi sy η R_max F_p : ℝ}
    (hsy_lo : sy_lo ≤ sy) (hsy_hi : sy ≤ sy_hi) (hsy_lt_hi : sy_lo < sy_hi)
    (ha2_nn : 0 ≤ 5 / NLo - R_max * F_p * (23 / 9 : ℝ) * η ^ 2 / NHi)
    (hR_lo : 1 + (2 + 2 / NLo) * sy_lo + (5 / NLo) * sy_lo ^ 2 ≤
      R_max * (((1 - 2 / NLo) * (1 + 2 * η * sy_lo) + (23 / 9 : ℝ) * (η ^ 2 * sy_lo ^ 2 - 1 / c) / NHi) * F_p))
    (hR_hi : 1 + (2 + 2 / NLo) * sy_hi + (5 / NLo) * sy_hi ^ 2 ≤
      R_max * (((1 - 2 / NLo) * (1 + 2 * η * sy_hi) + (23 / 9 : ℝ) * (η ^ 2 * sy_hi ^ 2 - 1 / c) / NHi) * F_p)) :
    1 + (2 + 2 / NLo) * sy + (5 / NLo) * sy ^ 2 ≤
      R_max * (((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * F_p) := by
  let Q : ℝ → ℝ := fun s =>
    (1 + (2 + 2 / NLo) * s + (5 / NLo) * s ^ 2) -
    R_max * (((1 - 2 / NLo) * (1 + 2 * η * s) + (23 / 9 : ℝ) * (η ^ 2 * s ^ 2 - 1 / c) / NHi) * F_p)
  set a2 : ℝ := 5 / NLo - R_max * F_p * (23 / 9 : ℝ) * η ^ 2 / NHi
  have hQ_lo : Q sy_lo ≤ 0 := by dsimp only [Q]; linarith only [hR_lo]
  have hQ_hi : Q sy_hi ≤ 0 := by dsimp only [Q]; linarith only [hR_hi]
  have hconv : (sy_hi - sy_lo) * Q sy =
      (sy_hi - sy) * Q sy_lo + (sy - sy_lo) * Q sy_hi - (sy_hi - sy_lo) * a2 * (sy - sy_lo) * (sy_hi - sy) := by
    dsimp only [Q, a2]; ring
  have h1 : (sy_hi - sy) * Q sy_lo ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hsy_hi]) hQ_lo
  have h2 : (sy - sy_lo) * Q sy_hi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hsy_lo]) hQ_hi
  have h3 : 0 ≤ (sy_hi - sy_lo) * a2 * (sy - sy_lo) * (sy_hi - sy) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hsy_lt_hi]) ha2_nn) (by linarith only [hsy_lo])) (by linarith only [hsy_hi])
  have hQ_np : Q sy ≤ 0 := by nlinarith only [hconv, h1, h2, h3, hsy_lt_hi]
  dsimp only [Q] at hQ_np; linarith only [hQ_np]

/-- Helper: right-tail bound `-(K3_right * (N * V2)) ≤ N * √N * V3` via `V_2(n) - V_2(n-1) ≤ V_3(n)`. -/
private theorem chi4_V3_right_bound
    {n nLo nHi : ℕ} {c sy_lo sy_hi sy_prev_lo inv_sq2n_p sqN_hi B_prev η R_max K3_right : ℝ}
    (hnLo : 2 ≤ nLo) (hn_lo : nLo ≤ n) (hn_hi : n ≤ nHi) (hc : 4 < c)
    (hsy_lt_hi : sy_lo < sy_hi) (hsyp_ge1 : 1 ≤ sy_prev_lo)
    (hinvp_nn : 0 ≤ inv_sq2n_p) (hsqN_nn : 0 ≤ sqN_hi) (hη_pos : 0 < η) (hR_ge1 : 1 ≤ R_max)
    (hcurv_prev : ∀ u : ℝ, 0 < u → c ≤ 2 * ((n - 1 : ℕ) : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u))
    (hsy_lo : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)))
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) ≤ sy_hi)
    (hsyp_lo : sy_prev_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)))
    (h4c_prev : c ≤ 4 * ((2 * (nLo - 1) + 1 : ℕ) : ℝ))
    (hinv2n_p : 1 ≤ 36 * inv_sq2n_p ^ 2 * (2 * ((nLo - 1 : ℕ) : ℝ)))
    (hblp_pos : 0 < 1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p)
    (hBp_chk : 4 ≤ B_prev * ((1 + 2 * sy_prev_lo) * (1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p)))
    (hη_chk : η ^ 2 * (1 + B_prev / ((2 * (nLo - 1) + 1 : ℕ) : ℝ)) ≤ 1)
    (ha2_nn : 0 ≤ 5 / ((2 * nLo + 1 : ℕ) : ℝ) -
      R_max * ((1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p)) * (23 / 9 : ℝ) * η ^ 2 / ((2 * nHi + 1 : ℕ) : ℝ))
    (hR_lo : 1 + (2 + 2 / ((2 * nLo + 1 : ℕ) : ℝ)) * sy_lo + (5 / ((2 * nLo + 1 : ℕ) : ℝ)) * sy_lo ^ 2 ≤
      R_max * (((1 - 2 / ((2 * nLo + 1 : ℕ) : ℝ)) * (1 + 2 * η * sy_lo) +
        (23 / 9 : ℝ) * (η ^ 2 * sy_lo ^ 2 - 1 / c) / ((2 * nHi + 1 : ℕ) : ℝ)) *
        ((1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p))))
    (hR_hi : 1 + (2 + 2 / ((2 * nLo + 1 : ℕ) : ℝ)) * sy_hi + (5 / ((2 * nLo + 1 : ℕ) : ℝ)) * sy_hi ^ 2 ≤
      R_max * (((1 - 2 / ((2 * nLo + 1 : ℕ) : ℝ)) * (1 + 2 * η * sy_hi) +
        (23 / 9 : ℝ) * (η ^ 2 * sy_hi ^ 2 - 1 / c) / ((2 * nHi + 1 : ℕ) : ℝ)) *
        ((1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p))))
    (hsqN_chk : ((2 * nHi + 1 : ℕ) : ℝ) ≤ sqN_hi ^ 2)
    (hK3R_chk : sqN_hi * (R_max - 1) ≤ K3_right) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1;
    -(K3_right * (N * V2)) ≤ N * Real.sqrt N * V3 := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set NLo : ℝ := ((2 * nLo + 1 : ℕ) : ℝ)
  set NHi : ℝ := ((2 * nHi + 1 : ℕ) : ℝ)
  set y : ℝ := M (n + 1) / M n
  set sy : ℝ := Real.sqrt y
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V2_prev : ℝ := M (n - 1) * M (n + 1) / M n ^ 2 - 1
  set y_prev : ℝ := M n / M (n - 1)
  set sy_prev : ℝ := Real.sqrt y_prev
  have hn1 : 1 ≤ n := by linarith
  have hnLo1 : 1 ≤ nLo - 1 := Nat.le_sub_of_add_le hnLo
  have hnm1_add : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
  have hnm1_2 : (n - 1) + 2 = n + 1 := by linarith [hnm1_add]
  have hMn : 0 < M n := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1 : 0 < M (n + 1) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  have hMnm1 : 0 < M (n - 1) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n - 1)).1
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hyp_pos : 0 < y_prev := div_pos hMn hMnm1
  have hsyp_pos : 0 < sy_prev := Real.sqrt_pos.mpr hyp_pos
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hNlo_pos : 0 < NLo := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hNhi_pos : 0 < NHi := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_ge : NLo ≤ N := by dsimp only [N, NLo]; exact_mod_cast (by linarith : 2 * nLo + 1 ≤ 2 * n + 1)
  have hN_le : N ≤ NHi := by dsimp only [N, NHi]; exact_mod_cast (by linarith : 2 * n + 1 ≤ 2 * nHi + 1)
  have hc_pos : 0 < c := by linarith
  have h1m_pos : 0 < 1 - 4 / c := by rw [sub_pos, div_lt_one hc_pos]; linarith
  have hV2_eq : V2 = M n * M (n + 2) / M (n + 1) ^ 2 - 1 := by dsimp only [V2, y]; field_simp [hMn.ne', hMn1.ne']
  have hV2_nn : 0 ≤ V2 := by
    rw [hV2_eq]
    have hcr := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.2.1
    have hpos : 0 < 4 / (((2 * n + 1 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * sy + 5 * y) := by positivity
    linarith only [hcr, hpos]
  have hV2p_nn : 0 ≤ V2_prev := by
    have hcr := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n - 1)).2.2.1
    dsimp only at hcr; rw [hnm1_add, hnm1_2] at hcr
    have hpos : 0 < 4 / (((2 * (n - 1) + 1 : ℕ) : ℝ) + ((4 * (n - 1) + 4 : ℕ) : ℝ) * Real.sqrt (M n / M (n - 1)) +
        5 * (M n / M (n - 1))) := by positivity
    dsimp only [V2_prev]; linarith only [hcr, hpos]
  have htel : V2 - V2_prev ≤ V3 := chi4_V3_ge_V2_sub_V2_prev hn1
  have hV2p_eq : M ((n - 1) + 2) / (M (n - 1) * (M ((n - 1) + 1) / M (n - 1)) ^ 2) - 1 = V2_prev := by
    rw [hnm1_add, hnm1_2]; dsimp only [V2_prev]; field_simp [hMnm1.ne', hMn.ne']
  have hN_V2p_le : ((2 * (n - 1) + 1 : ℕ) : ℝ) * V2_prev ≤ B_prev := by
    have h := chi4_N_V2_le_sharp (n := n - 1) (nLo := nLo - 1) (c := c) (sy_lo := sy_prev_lo)
      (inv_sq2n := inv_sq2n_p) (B_hi := B_prev)
      hnLo1 (Nat.sub_le_sub_right hn_lo 1) hc (by linarith) hinvp_nn hcurv_prev
      (by simpa [hnm1_add] using hsyp_lo) h4c_prev hinv2n_p hblp_pos hBp_chk
    dsimp only at h; rwa [hV2p_eq] at h
  have hη_sy_le : η * sy ≤ sy_prev := by
    have hNp_ge : ((2 * (nLo - 1) + 1 : ℕ) : ℝ) ≤ ((2 * (n - 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (nLo - 1) + 1 ≤ 2 * (n - 1) + 1 by linarith [Nat.sub_le_sub_right hn_lo 1])
    have hV2p_le : V2_prev ≤ B_prev / ((2 * (nLo - 1) + 1 : ℕ) : ℝ) := by
      have h1 : ((2 * (nLo - 1) + 1 : ℕ) : ℝ) * V2_prev ≤ B_prev :=
        (mul_le_mul_of_nonneg_right hNp_ge hV2p_nn).trans hN_V2p_le
      exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr (by linarith)
    have hy_rat : y = y_prev * (1 + V2_prev) := by
      dsimp only [y, y_prev, V2_prev]; field_simp [hMnm1.ne', hMn.ne']; ring
    have hsq : (η * sy) ^ 2 ≤ sy_prev ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hy_pos.le, Real.sq_sqrt hyp_pos.le, hy_rat]
      calc η ^ 2 * (y_prev * (1 + V2_prev)) = y_prev * (η ^ 2 * (1 + V2_prev)) := by ring
        _ ≤ y_prev * (η ^ 2 * (1 + B_prev / ((2 * (nLo - 1) + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg η)) hyp_pos.le
        _ ≤ y_prev * 1 := mul_le_mul_of_nonneg_left hη_chk hyp_pos.le
        _ = y_prev := mul_one _
    nlinarith only [hsq, mul_nonneg hη_pos.le (Real.sqrt_nonneg y), hsyp_pos]
  set F_p : ℝ := (1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p)
  have hFp_pos : 0 < F_p := mul_pos h1m_pos hblp_pos
  have hbl_p : (1 - (2 / ((n - 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n - 1 : ℕ) : ℝ))))) * V2_prev ≤
      4 / (2 * ((n - 1 : ℕ) : ℝ) + Real.pi * y_prev * Real.exp (2 * sy_prev)) := by
    have h := chi4_bl_turan_upper_sharp (n := n - 1) (Nat.le_sub_of_add_le (hnLo.trans hn_lo))
    dsimp only at h; rw [hnm1_add, hnm1_2] at h; exact h
  have hmgf_p : (((4 * (n - 1) + 2 : ℕ) : ℝ) * sy_prev + (23 / 9 : ℝ) * (y_prev - 1 / c)) * (1 - 4 / c) ≤
      Real.pi * y_prev * Real.exp (2 * sy_prev) := by
    have h := chi4_pi_y_exp_ge_mgf_boost (n := n - 1) (Nat.le_sub_of_add_le (hnLo.trans hn_lo)) hc hcurv_prev
    dsimp only at h; rw [hnm1_add] at h; exact h
  have hbl_fac_p : 1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p ≤
      1 - (2 / ((n - 1 : ℕ) : ℝ) + 1 / (6 * Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))) := by
    have hle : ((nLo - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hn_lo 1
    have hpos_lo : (0 : ℝ) < ((nLo - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hnLo1
    have h2 : 2 / ((n - 1 : ℕ) : ℝ) ≤ 2 / ((nLo - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by norm_num) hpos_lo hle
    have hsq_le : 1 / (6 * Real.sqrt (2 * ((n - 1 : ℕ) : ℝ))) ≤ inv_sq2n_p := by
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.le_sub_of_add_le (hnLo.trans hn_lo))
      have hs_pos : 0 < 6 * Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) := by positivity
      rw [div_le_iff₀ hs_pos]
      have hsq : 1 ≤ (inv_sq2n_p * (6 * Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))) ^ 2 := by
        have hr : (inv_sq2n_p * (6 * Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))) ^ 2 =
            36 * inv_sq2n_p ^ 2 * (2 * ((n - 1 : ℕ) : ℝ)) := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hr]; exact hinv2n_p.trans (mul_le_mul_of_nonneg_left (by linarith only [hle]) (by positivity))
      nlinarith only [hsq, mul_nonneg hinvp_nn hs_pos.le]
    linarith only [h2, hsq_le]
  have hNp_eq : ((2 * (n - 1) + 1 : ℕ) : ℝ) = N - 2 := by
    dsimp only [N]
    have hcast : ((2 * (n - 1) + 1 : ℕ) : ℝ) + 2 = ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by linarith only [hnm1_add])
    linarith only [hcast]
  have h2nm1 : ((2 * (n - 1) + 1 : ℕ) : ℝ) * (1 - 4 / c) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    have h4c_np : c ≤ 4 * ((2 * (n - 1) + 1 : ℕ) : ℝ) :=
      h4c_prev.trans (by exact_mod_cast (show 4 * (2 * (nLo - 1) + 1) ≤ 4 * (2 * (n - 1) + 1) by linarith [Nat.sub_le_sub_right hn_lo 1]))
    have h4div : 1 ≤ ((2 * (n - 1) + 1 : ℕ) : ℝ) * (4 / c) := by rw [mul_div_assoc', one_le_div hc_pos]; linarith only [h4c_np]
    have hpush : ((2 * (n - 1) + 1 : ℕ) : ℝ) = 2 * ((n - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith only [h4div, hpush, show ((2 * (n - 1) + 1 : ℕ) : ℝ) * (1 - 4 / c) =
      ((2 * (n - 1) + 1 : ℕ) : ℝ) - ((2 * (n - 1) + 1 : ℕ) : ℝ) * (4 / c) by ring]
  have hden_p : (((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * (1 - 4 / c)) * N ≤
      2 * ((n - 1 : ℕ) : ℝ) + Real.pi * y_prev * Real.exp (2 * sy_prev) := by
    have hrat_N : 1 - 2 / NLo ≤ (N - 2) / N := by
      have h1 : (N - 2) / N = 1 - 2 / N := by field_simp [hN_pos.ne']
      rw [h1]; linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hNlo_pos hN_ge]
    have htermA : (1 - 2 / NLo) * (1 + 2 * η * sy) * N ≤ (N - 2) * (1 + 2 * sy_prev) := by
      have h1 : (1 - 2 / NLo) * N ≤ N - 2 := by
        have := mul_le_mul_of_nonneg_right hrat_N hN_pos.le; rwa [div_mul_cancel₀ _ hN_pos.ne'] at this
      have hN2_nn : 0 ≤ N - 2 := by linarith only [hNp_eq, show (0 : ℝ) < ((2 * (n - 1) + 1 : ℕ) : ℝ) by positivity]
      have hmul := mul_le_mul h1 (by linarith only [hη_sy_le] : 1 + 2 * η * sy ≤ 1 + 2 * sy_prev) (by positivity) hN2_nn
      linarith only [hmul, show (1 - 2 / NLo) * (1 + 2 * η * sy) * N = (1 - 2 / NLo) * N * (1 + 2 * η * sy) by ring]
    have htermB : (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi * N ≤ (23 / 9 : ℝ) * (y_prev - 1 / c) := by
      have hη2y : η ^ 2 * sy ^ 2 ≤ y_prev := by
        have := pow_le_pow_left₀ (by positivity) hη_sy_le 2; rwa [mul_pow, Real.sq_sqrt hyp_pos.le] at this
      have hy_sub_nn : 0 ≤ y_prev - 1 / c := by
        have hy1 : (1 : ℝ) ≤ y_prev := by
          have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (hsyp_ge1.trans hsyp_lo) 2
          rw [Real.sq_sqrt hyp_pos.le] at h1; linarith only [h1]
        linarith only [hy1, (div_le_one hc_pos).mpr (by linarith only [hc] : (1 : ℝ) ≤ c)]
      have hNN : N / NHi ≤ 1 := (div_le_one hNhi_pos).mpr hN_le
      have h1 : (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) * (N / NHi) ≤ (23 / 9 : ℝ) * (y_prev - 1 / c) * 1 := by
        by_cases hposB : 0 ≤ η ^ 2 * sy ^ 2 - 1 / c
        · exact mul_le_mul (by linarith only [hη2y]) hNN (by positivity) (by positivity)
        · push Not at hposB
          have hneg : (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) * (N / NHi) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith only [hposB]) (by positivity)
          linarith only [hneg, mul_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 9) hy_sub_nn]
      linarith only [h1, show (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi * N = (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) * (N / NHi) by ring]
    have hexp_p : ((N - 2) * (1 + 2 * sy_prev) + (23 / 9 : ℝ) * (y_prev - 1 / c)) * (1 - 4 / c) =
        ((2 * (n - 1) + 1 : ℕ) : ℝ) * (1 - 4 / c) +
        (((4 * (n - 1) + 2 : ℕ) : ℝ) * sy_prev + (23 / 9 : ℝ) * (y_prev - 1 / c)) * (1 - 4 / c) := by
      rw [← hNp_eq]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_right (by linarith only [htermA, htermB] :
      ((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * N ≤
      (N - 2) * (1 + 2 * sy_prev) + (23 / 9 : ℝ) * (y_prev - 1 / c)) h1m_pos.le
    linarith only [hmul, hexp_p, h2nm1, hmgf_p,
      show (((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * (1 - 4 / c)) * N =
        ((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * N * (1 - 4 / c) by ring]
  set D_p : ℝ := ((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * F_p
  set C_n : ℝ := 1 + (2 + 2 / NLo) * sy + (5 / NLo) * sy ^ 2
  have hCn_le_RDp : C_n ≤ R_max * D_p :=
    chi4_quad_ratio_le hsy_lo hsy_hi hsy_lt_hi ha2_nn hR_lo hR_hi
  have hCn_pos : 0 < C_n := by dsimp only [C_n]; positivity
  have hDp_pos : 0 < D_p := by nlinarith only [hCn_pos, hCn_le_RDp, hR_ge1]
  have hBL_prod : D_p * N * V2_prev ≤ 4 := by
    have hden_pos : 0 < (((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * (1 - 4 / c)) * N := by
      have hDN : 0 < D_p * N := mul_pos hDp_pos hN_pos
      have hfac_eq : D_p * N = (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p) *
          ((((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * (1 - 4 / c)) * N) := by
        dsimp only [D_p, F_p]; ring
      nlinarith only [hfac_eq, hDN, hblp_pos]
    have h1 : (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p) * V2_prev ≤
        4 / ((((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * (1 - 4 / c)) * N) :=
      (mul_le_mul_of_nonneg_right hbl_fac_p hV2p_nn).trans
        (hbl_p.trans (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_p))
    have h2 := (le_div_iff₀ hden_pos).mp h1
    exact (by dsimp only [D_p, F_p]; ring : D_p * N * V2_prev =
      (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p) * V2_prev *
        ((((1 - 2 / NLo) * (1 + 2 * η * sy) + (23 / 9 : ℝ) * (η ^ 2 * sy ^ 2 - 1 / c) / NHi) * (1 - 4 / c)) * N)).trans_le h2
  have hCR_prod : 4 ≤ C_n * N * V2 := by
    have hcr : 4 / (N + (2 * N + 2) * sy + 5 * y) ≤ V2 := by
      have h := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.2.1
      dsimp only at h
      have h4n : ((4 * n + 4 : ℕ) : ℝ) = 2 * N + 2 := by dsimp only [N]; push_cast; ring
      rw [← hV2_eq, h4n] at h; exact h
    have hcr_den_pos : 0 < N + (2 * N + 2) * sy + 5 * y :=
      add_pos (add_pos hN_pos (mul_nonneg (by linarith only [hN_pos]) (Real.sqrt_nonneg y) |>.lt_of_ne' (by
        have hsy_pos : 0 < sy := Real.sqrt_pos.mpr hy_pos
        exact (mul_pos (by linarith only [hN_pos]) hsy_pos).ne'))) (mul_pos (by norm_num) hy_pos)
    have hcr_den_le : N + (2 * N + 2) * sy + 5 * y ≤ C_n * N := by
      have hsy2 : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
      have hNdiv : (1 : ℝ) ≤ N / NLo := (one_le_div hNlo_pos).mpr hN_ge
      have h2_le : 2 * sy ≤ (2 / NLo) * sy * N := by
        have hm := mul_le_mul_of_nonneg_left hNdiv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg y))
        rw [mul_one] at hm; exact hm.trans_eq (by ring)
      have h5_le : 5 * y ≤ (5 / NLo) * sy ^ 2 * N := by
        have hm := mul_le_mul_of_nonneg_left hNdiv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hy_pos.le)
        rw [mul_one] at hm; rw [hsy2]; exact hm.trans_eq (by ring)
      have hCexp : C_n * N = N + 2 * N * sy + (2 / NLo) * sy * N + (5 / NLo) * sy ^ 2 * N := by dsimp only [C_n]; ring
      rw [hCexp]; linarith only [h2_le, h5_le]
    exact ((div_le_iff₀ hcr_den_pos).mp hcr).trans ((mul_le_mul_of_nonneg_left hcr_den_le hV2_nn).trans_eq (mul_comm _ _))
  have hV2p_le_R : V2_prev ≤ R_max * V2 := by
    have h1 : C_n * N * V2 ≤ (R_max * D_p) * N * V2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCn_le_RDp hN_pos.le) hV2_nn
    have hchain : D_p * N * V2_prev ≤ D_p * N * (R_max * V2) := by
      linarith only [hBL_prod, hCR_prod, h1, show (R_max * D_p) * N * V2 = D_p * N * (R_max * V2) by ring]
    exact le_of_mul_le_mul_left hchain (mul_pos hDp_pos hN_pos)
  have hrN_le : Real.sqrt N ≤ sqN_hi := Real.sqrt_le_iff.mpr ⟨hsqN_nn, hN_le.trans hsqN_chk⟩
  have hdiff_le : -V3 ≤ (R_max - 1) * V2 := by linarith only [htel, hV2p_le_R]
  have h1 : -(N * Real.sqrt N * V3) ≤ Real.sqrt N * ((R_max - 1) * (N * V2)) := by
    have hm := mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hN_pos.le (Real.sqrt_nonneg N))
    linarith only [hm, show N * Real.sqrt N * (-V3) = -(N * Real.sqrt N * V3) by ring,
      show N * Real.sqrt N * ((R_max - 1) * V2) = Real.sqrt N * ((R_max - 1) * (N * V2)) by ring]
  have h2 : Real.sqrt N * ((R_max - 1) * (N * V2)) ≤ sqN_hi * ((R_max - 1) * (N * V2)) :=
    mul_le_mul_of_nonneg_right hrN_le (mul_nonneg (by linarith only [hR_ge1]) (mul_nonneg hN_pos.le hV2_nn))
  have h3 : sqN_hi * (R_max - 1) * (N * V2) ≤ K3_right * (N * V2) :=
    mul_le_mul_of_nonneg_right hK3R_chk (mul_nonneg hN_pos.le hV2_nn)
  linarith only [h1, h2, h3, show sqN_hi * ((R_max - 1) * (N * V2)) = sqN_hi * (R_max - 1) * (N * V2) by ring]

/-- **Two-Sided `V_3` Box Regime Wrapper for `L(s, χ_{-4})`:** -/
theorem chi4_deg4_box_regime
    {n nLo nHi : ℕ}
    {c sy_lo sy_hi sy_prev_lo inv_sq2n inv_sq2n_p sqN_hi t_lo t_hi B_hi B_prev η R_max psiN K3_left K3_right s1 s3 : ℝ}
    (hnLo : 2 ≤ nLo) (hn_lo : nLo ≤ n) (hn_hi : n ≤ nHi) (hc : 4 < c)
    (hsy_ge1 : 1 ≤ sy_lo) (hsy_lt_hi : sy_lo < sy_hi) (hsyp_ge1 : 1 ≤ sy_prev_lo)
    (hinv_nn : 0 ≤ inv_sq2n) (hinvp_nn : 0 ≤ inv_sq2n_p) (hsqN_nn : 0 ≤ sqN_hi)
    (hη_pos : 0 < η) (hR_ge1 : 1 ≤ R_max) (hthi_pos : 0 < t_hi) (hBhi_pos : 0 < B_hi)
    (hs1_neg : s1 < 0) (hs3_pos : 0 < s3)
    (hcurv_prev : ∀ u : ℝ, 0 < u → c ≤ 2 * ((n - 1 : ℕ) : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u))
    (hsy_lo : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)))
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) ≤ sy_hi)
    (hsyp_lo : sy_prev_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)))
    (h4c_prev : c ≤ 4 * ((2 * (nLo - 1) + 1 : ℕ) : ℝ))
    (hinv2n : 1 ≤ 36 * inv_sq2n ^ 2 * (2 * (nLo : ℝ)))
    (hbl_pos : 0 < 1 - 2 / (nLo : ℝ) - inv_sq2n)
    (hB_chk : 4 ≤ B_hi * ((1 + 2 * sy_lo) * (1 - 4 / c) * (1 - 2 / (nLo : ℝ) - inv_sq2n)))
    (hinv2n_p : 1 ≤ 36 * inv_sq2n_p ^ 2 * (2 * ((nLo - 1 : ℕ) : ℝ)))
    (hblp_pos : 0 < 1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p)
    (hBp_chk : 4 ≤ B_prev * ((1 + 2 * sy_prev_lo) * (1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p)))
    (hη_chk : η ^ 2 * (1 + B_prev / ((2 * (nLo - 1) + 1 : ℕ) : ℝ)) ≤ 1)
    (ha2_nn : 0 ≤ 5 / ((2 * nLo + 1 : ℕ) : ℝ) -
      R_max * ((1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p)) * (23 / 9 : ℝ) * η ^ 2 / ((2 * nHi + 1 : ℕ) : ℝ))
    (hR_lo : 1 + (2 + 2 / ((2 * nLo + 1 : ℕ) : ℝ)) * sy_lo + (5 / ((2 * nLo + 1 : ℕ) : ℝ)) * sy_lo ^ 2 ≤
      R_max * (((1 - 2 / ((2 * nLo + 1 : ℕ) : ℝ)) * (1 + 2 * η * sy_lo) +
        (23 / 9 : ℝ) * (η ^ 2 * sy_lo ^ 2 - 1 / c) / ((2 * nHi + 1 : ℕ) : ℝ)) *
        ((1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p))))
    (hR_hi : 1 + (2 + 2 / ((2 * nLo + 1 : ℕ) : ℝ)) * sy_hi + (5 / ((2 * nLo + 1 : ℕ) : ℝ)) * sy_hi ^ 2 ≤
      R_max * (((1 - 2 / ((2 * nLo + 1 : ℕ) : ℝ)) * (1 + 2 * η * sy_hi) +
        (23 / 9 : ℝ) * (η ^ 2 * sy_hi ^ 2 - 1 / c) / ((2 * nHi + 1 : ℕ) : ℝ)) *
        ((1 - 4 / c) * (1 - 2 / ((nLo - 1 : ℕ) : ℝ) - inv_sq2n_p))))
    (htlo_chk : t_lo ^ 2 * ((2 * nHi + 1 : ℕ) : ℝ) ≤ 1)
    (hthi_chk : 1 ≤ t_hi ^ 2 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hsqN_chk : ((2 * nHi + 1 : ℕ) : ℝ) ≤ sqN_hi ^ 2)
    (hden_pos : 0 < (1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ))
    (hK3L_chk : sqN_hi * (4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (31 / 18 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) ≤
      K3_left * ((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)))
    (hK3R_chk : sqN_hi * (R_max - 1) ≤ K3_right)
    (hs1_gt6 : 6 * t_hi < -s1) (hs3_lt : s3 * t_hi < 1)
    (hmid : B_hi * (((2 * nLo + 1 : ℕ) : ℝ) + 6) ^ 2 < ((2 * nLo + 1 : ℕ) : ℝ) * (((2 * nLo + 1 : ℕ) : ℝ) + 2))
    (hH_spec : ∃ H : ℝ, 0 < H ∧
      (∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + Real.pi * Real.exp (2 * u) / u ^ 2) ∧
      16 * ((2 * n + 1 : ℕ) : ℝ) ≤ psiN * (((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) ^ 2 * H))
    (hp1_0 : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → quarticOuterPoly 0 psiN K3_left s1 true t < 0)
    (hp1_hi : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → quarticOuterPoly B_hi psiN K3_left s1 true t < 0)
    (hp3_0 : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → quarticOuterPoly 0 psiN K3_right s3 false t < 0)
    (hp3_hi : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → quarticOuterPoly B_hi psiN K3_right s3 false t < 0) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set NLo : ℝ := ((2 * nLo + 1 : ℕ) : ℝ)
  set NHi : ℝ := ((2 * nHi + 1 : ℕ) : ℝ)
  set y : ℝ := M (n + 1) / M n
  set sy : ℝ := Real.sqrt y
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
  have hn1 : 1 ≤ n := by linarith
  have hnLo_sub : (nLo - 1) + 1 = nLo := Nat.sub_add_cancel (by linarith)
  have hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) := fun u hu => by
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have h1 : 2 * ((n - 1 : ℕ) : ℝ) / u ^ 2 ≤ 2 * (n : ℝ) / u ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
    linarith [hcurv_prev u hu]
  have h4c : c ≤ 4 * NLo := h4c_prev.trans (by dsimp only [NLo]; exact_mod_cast (by linarith [hnLo_sub] : 4 * (2 * (nLo - 1) + 1) ≤ 4 * (2 * nLo + 1)))
  obtain ⟨H, hH_pos, hH_lb, hH_psi⟩ := hH_spec
  obtain ⟨hMn, hMn1, hMn4, hV2_nn, hV4_ge, _, hV4_H⟩ := chi4_fourth_moment_bound hn1 hH_pos hH_lb
  have hV2_ub : N * V2 ≤ B_hi := chi4_N_V2_le_sharp (by linarith) hn_lo hc (by linarith) hinv_nn hcurv hsy_lo h4c hinv2n hbl_pos hB_chk
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hNlo_pos : 0 < NLo := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_ge : NLo ≤ N := by dsimp only [N, NLo]; exact_mod_cast (by linarith : 2 * nLo + 1 ≤ 2 * n + 1)
  have hN_le : N ≤ NHi := by dsimp only [N, NHi]; exact_mod_cast (by linarith : 2 * n + 1 ≤ 2 * nHi + 1)
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hc_pos : 0 < c := by linarith
  have h1m_pos : 0 < 1 - 4 / c := by rw [sub_pos, div_lt_one hc_pos]; linarith
  have hsy_hi_nn : 0 ≤ sy_hi := by linarith
  have hV4_ub : N ^ 2 * (V4 - V2 ^ 2) ≤ psiN * (N * V2) := by
    have h1 := mul_le_mul_of_nonneg_left hV4_H (sq_nonneg N)
    have h2 : 16 * N / (y ^ 2 * H) ≤ psiN := (div_le_iff₀ (mul_pos (sq_pos_of_pos hy_pos) hH_pos)).mpr hH_psi
    have h3 : N ^ 2 * ((16 / (y ^ 2 * H)) * V2) = (16 * N / (y ^ 2 * H)) * (N * V2) := by ring
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hN_pos.le hV2_nn))
  have hrN_le : Real.sqrt N ≤ sqN_hi := Real.sqrt_le_iff.mpr ⟨hsqN_nn, hN_le.trans hsqN_chk⟩
  have hV3_left : N * Real.sqrt N * V3 ≤ K3_left * (N * V2) := by
    have hden_ge_N : (1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo ≤
        (1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy / N := by
      have h1 : (1 - 4 / c) * (1 / 2 + sy_lo) ≤ (1 - 4 / c) * (1 / 2 + sy) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsy_lo]) h1m_pos.le
      have h2 : (31 / 36 : ℝ) * sy / N ≤ (31 / 36 : ℝ) * sy_hi / NLo :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsy_hi (by norm_num)) hNlo_pos hN_ge
      linarith only [h1, h2]
    have hBlo_nn : 0 ≤ N * (1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy := by
      have hmul := mul_le_mul_of_nonneg_left (hden_pos.le.trans hden_ge_N) hN_pos.le
      have heq : N * ((1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy / N) =
          N * (1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy := by field_simp [hN_pos.ne']
      linarith only [hmul, heq]
    have hv3_raw := chi4_V3_upper_bound hn1 hc hcurv (hsy_ge1.trans hsy_lo) hBlo_nn
    dsimp only at hv3_raw
    rcases le_or_gt V3 0 with hV3_np | hV3_pos
    · have hnum_nn : 0 ≤ sqN_hi * (4 / NLo + 4 / c + (31 / 18 : ℝ) * sy_hi / NLo) := by positivity
      have hK3_nn : 0 ≤ K3_left := by
        by_contra hlt; push Not at hlt; linarith only [hnum_nn, hK3L_chk, mul_neg_of_neg_of_pos hlt hden_pos]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hV3_np).trans (mul_nonneg hK3_nn (mul_nonneg hN_pos.le hV2_nn))
    · have hdiv_v3 : ((1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy / N) * V3 ≤
          (4 / N + 4 / c + (31 / 18 : ℝ) * sy / N) * V2 := by
        have h1 := div_le_div_of_nonneg_right hv3_raw hN_pos.le
        have hL : (N * (1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy) * V3 / N =
            ((1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy / N) * V3 := by field_simp [hN_pos.ne']
        have hR : (4 + N * (4 / c) + (31 / 18 : ℝ) * sy) * V2 / N =
            (4 / N + 4 / c + (31 / 18 : ℝ) * sy / N) * V2 := by field_simp [hN_pos.ne']
        linarith only [h1, hL, hR]
      have hnum_le : 4 / N + 4 / c + (31 / 18 : ℝ) * sy / N ≤ 4 / NLo + 4 / c + (31 / 18 : ℝ) * sy_hi / NLo := by
        have h1 : 4 / N ≤ 4 / NLo := div_le_div_of_nonneg_left (by norm_num) hNlo_pos hN_ge
        have h2 : (31 / 18 : ℝ) * sy / N ≤ (31 / 18 : ℝ) * sy_hi / NLo :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsy_hi (by norm_num)) hNlo_pos hN_ge
        linarith only [h1, h2]
      have hstep : ((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo) * V3 ≤
          (4 / NLo + 4 / c + (31 / 18 : ℝ) * sy_hi / NLo) * V2 :=
        (mul_le_mul_of_nonneg_right hden_ge_N hV3_pos.le).trans (hdiv_v3.trans (mul_le_mul_of_nonneg_right hnum_le hV2_nn))
      have hnum_V2_nn : 0 ≤ (4 / NLo + 4 / c + (31 / 18 : ℝ) * sy_hi / NLo) * V2 := by positivity
      have hmul1 : ((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo) * (Real.sqrt N * V3) ≤
          sqN_hi * (4 / NLo + 4 / c + (31 / 18 : ℝ) * sy_hi / NLo) * V2 := by
        have h1 := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg N)
        have h2 := mul_le_mul_of_nonneg_right hrN_le hnum_V2_nn
        linarith only [h1, h2,
          show Real.sqrt N * (((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo) * V3) =
            ((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo) * (Real.sqrt N * V3) by ring,
          show sqN_hi * ((4 / NLo + 4 / c + (31 / 18 : ℝ) * sy_hi / NLo) * V2) =
            sqN_hi * (4 / NLo + 4 / c + (31 / 18 : ℝ) * sy_hi / NLo) * V2 by ring]
      have hmul2 : ((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo) * (Real.sqrt N * V3) ≤
          ((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo) * (K3_left * V2) := by
        have hm := mul_le_mul_of_nonneg_right hK3L_chk hV2_nn
        linarith only [hmul1, hm,
          show K3_left * ((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo) * V2 =
            ((1 - 4 / c) * (1 / 2 + sy_lo) - (31 / 36 : ℝ) * sy_hi / NLo) * (K3_left * V2) by ring]
      have hrV3 : Real.sqrt N * V3 ≤ K3_left * V2 := le_of_mul_le_mul_left hmul2 hden_pos
      have hmN := mul_le_mul_of_nonneg_left hrV3 hN_pos.le
      linarith only [hmN, show N * Real.sqrt N * V3 = N * (Real.sqrt N * V3) by ring,
        show K3_left * (N * V2) = N * (K3_left * V2) by ring]
  have hV3_right : -(K3_right * (N * V2)) ≤ N * Real.sqrt N * V3 :=
    chi4_V3_right_bound hnLo hn_lo hn_hi hc hsy_lt_hi hsyp_ge1 hinvp_nn hsqN_nn hη_pos hR_ge1
      hcurv_prev hsy_lo hsy_hi hsyp_lo h4c_prev hinv2n_p hblp_pos hBp_chk hη_chk ha2_nn hR_lo hR_hi hsqN_chk hK3R_chk
  have hr_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have ht_ge : t_lo ≤ 1 / Real.sqrt N := by
    rw [le_div_iff₀ hr_pos]
    have hsq : (t_lo * Real.sqrt N) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]; exact (mul_le_mul_of_nonneg_left hN_le (sq_nonneg t_lo)).trans htlo_chk
    nlinarith only [hsq]
  have ht_le : 1 / Real.sqrt N ≤ t_hi := by
    rw [div_le_iff₀ hr_pos]
    have hsq : 1 ≤ (t_hi * Real.sqrt N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]; exact hthi_chk.trans (mul_le_mul_of_nonneg_left hN_ge (sq_nonneg t_hi))
    nlinarith only [hsq, mul_nonneg hthi_pos.le hr_pos.le]
  have hs1_n : 6 / Real.sqrt N < -s1 := by
    have : 6 / Real.sqrt N ≤ 6 * t_hi := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left ht_le (by norm_num)
    linarith only [this, hs1_gt6]
  have hs3_n : s3 < Real.sqrt N := by
    have h1 : s3 * (1 / Real.sqrt N) ≤ s3 * t_hi := mul_le_mul_of_nonneg_left ht_le hs3_pos.le
    rw [mul_one_div] at h1
    exact (div_lt_one hr_pos).mp (lt_of_le_of_lt h1 hs3_lt)
  have hmid_n : B_hi * (N + 6) ^ 2 < N * (N + 2) := mid_ratio_mono' hNlo_pos hN_ge hmid
  exact jensenPoly_deg4_hyperbolic_of_two_sided_V3 (γ := charPolyaJensenGamma 4 chi4Z .odd1) (M := M)
    (fun _ _ => rfl) hMn hMn1 hMn4 rfl rfl rfl hBhi_pos hs1_neg hs3_pos hs1_n hs3_n hmid_n
    hV2_nn hV2_ub hV4_ge hV4_ub hV3_left hV3_right
    (hp1_0 _ ht_ge ht_le) (hp1_hi _ ht_ge ht_le) (hp3_0 _ ht_ge ht_le) (hp3_hi _ ht_ge ht_le)

end

#print axioms chi4_curv_168
#print axioms chi4_curv_496
#print axioms chi4_sy_ge_of_mgf_boost
#print axioms chi4_N_V2_le_sharp
#print axioms chi4_H_spec_theta
#print axioms chi4_deg4_tail_regime
#print axioms chi4_deg4_box_regime

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticTailEngine
