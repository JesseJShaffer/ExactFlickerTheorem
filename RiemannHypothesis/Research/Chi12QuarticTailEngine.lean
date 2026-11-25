module

public import RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
public import RiemannHypothesis.Research.Chi12FourthMomentAndV3Bounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12QuarticTailEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12CramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebMGFEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12MGFExponentialLowerBound
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebFourthMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12FourthMomentAndV3Bounds
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge

@[expose] public section

-- ============================================================================
-- SECTION 1: `div8` EXPONENTIAL BRACKETS, 5 CURVATURE FLOORS & `√y_n` FLOORS
-- ============================================================================

theorem exp_ge_of_div8 {y bLo lo : ℝ} (hy0 : 0 ≤ y) (hb0 : 0 ≤ bLo)
    (hb : bLo ≤ ∑ k ∈ Finset.range 9, (y / 8) ^ k / (Nat.factorial k : ℝ))
    (hpow : lo ≤ bLo ^ 8) : lo ≤ Real.exp y := by
  have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ y / 8 by linarith) 9
  have h8 : Real.exp y = (Real.exp (y / 8)) ^ 8 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h8]; exact hpow.trans (pow_le_pow_left₀ hb0 (hb.trans hs) 8)

theorem exp_le_of_div8 {y bHi hi : ℝ} (hy0 : 0 ≤ y) (hy8 : y ≤ 8)
    (hb : (∑ k ∈ Finset.range 9, (y / 8) ^ k / (Nat.factorial k : ℝ)) +
      (y / 8) ^ 9 * ((9 + 1 : ℕ) / ((Nat.factorial 9 : ℝ) * 9)) ≤ bHi)
    (hpow : bHi ^ 8 ≤ hi) : Real.exp y ≤ hi := by
  have hx0 : 0 ≤ y / 8 := by linarith
  have hbd := Real.exp_bound (x := y / 8) (by rw [abs_of_nonneg hx0]; linarith) (n := 9) (by norm_num)
  have h1 := (abs_le.mp hbd).2
  rw [abs_of_nonneg hx0] at h1
  have h8 : Real.exp y = (Real.exp (y / 8)) ^ 8 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h8]; exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 8).trans hpow

private theorem tan_inv_q {u u0 : ℝ} (hu : 0 < u) (hu0 : 0 < u0) :
    1 / u0 ^ 2 - 2 * (u - u0) / u0 ^ 3 ≤ 1 / u ^ 2 := by
  have hdiff : 1 / u ^ 2 - (1 / u0 ^ 2 - 2 * (u - u0) / u0 ^ 3) =
      (u - u0) ^ 2 * (2 * u + u0) / (u ^ 2 * u0 ^ 3) := by field_simp [hu.ne', hu0.ne']; ring
  have hnn : 0 ≤ (u - u0) ^ 2 * (2 * u + u0) / (u ^ 2 * u0 ^ 3) := by positivity
  linarith

private theorem tan_exp_q (u u0 : ℝ) :
    Real.exp (2 * u0) * (1 + 2 * (u - u0)) ≤ Real.exp (2 * u) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * (u - u0))) (Real.exp_pos (2 * u0)).le
  rw [← Real.exp_add, show 2 * u0 + 2 * (u - u0) = 2 * u by ring] at h
  linarith

theorem chi12_curvature_ge_of_tangent_pair {n n0 : ℕ} {c uA uB eALo eAHi eBLo : ℝ}
    (hn : n0 ≤ n) (huA : 0 < uA) (huAB : uA < uB)
    (heALo : eALo ≤ Real.exp (2 * uA)) (heAHi : Real.exp (2 * uA) ≤ eAHi) (heBLo : eBLo ≤ Real.exp (2 * uB))
    (hslopeA : (2 * (31416 / 10000 : ℝ) / 3) * eAHi ≤ 4 * (n0 : ℝ) / uA ^ 3)
    (hvalMid : c ≤ 2 * (n0 : ℝ) / uB ^ 2 + ((31415 / 10000 : ℝ) / 3) * eALo)
    (hslopeB : 4 * (n0 : ℝ) / uB ^ 3 ≤ (2 * (31415 / 10000 : ℝ) / 3) * eBLo) :
    ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) := fun u hu => by
  have huB : 0 < uB := huA.trans huAB
  have hn_r : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_cast : 2 * (n0 : ℝ) / u ^ 2 ≤ 2 * (n : ℝ) / u ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
  have hpi_lo : (31415 / 10000 : ℝ) / 3 ≤ Real.pi / 3 := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi / 3 ≤ (31416 / 10000 : ℝ) / 3 := by linarith [Real.pi_lt_d4]
  have heAB : Real.exp (2 * uA) ≤ Real.exp (2 * uB) := Real.exp_le_exp.mpr (by linarith)
  have hinv_AB : 2 * (n0 : ℝ) / uB ^ 2 ≤ 2 * (n0 : ℝ) / uA ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos huA) (pow_le_pow_left₀ huA.le huAB.le 2)
  have heALo_pos : 0 ≤ Real.exp (2 * uA) := (Real.exp_pos _).le
  have hpiA : ((31415 / 10000 : ℝ) / 3) * eALo ≤ (Real.pi / 3) * Real.exp (2 * uA) := by
    have h1 := mul_le_mul_of_nonneg_left heALo (by norm_num : (0 : ℝ) ≤ (31415 / 10000) / 3)
    have h2 := mul_le_mul_of_nonneg_right hpi_lo heALo_pos
    linarith
  rcases le_or_gt u uA with hle1 | hgt1
  · have hinv := mul_le_mul_of_nonneg_left (tan_inv_q hu huA) (show 0 ≤ 2 * (n0 : ℝ) by positivity)
    have hexp := mul_le_mul_of_nonneg_left (tan_exp_q u uA) (by positivity : (0 : ℝ) ≤ Real.pi / 3)
    have hslope : (2 * Real.pi / 3) * Real.exp (2 * uA) ≤ 4 * (n0 : ℝ) / uA ^ 3 := by
      have h1 : (2 * Real.pi / 3) * Real.exp (2 * uA) ≤ (2 * (31416 / 10000 : ℝ) / 3) * eAHi :=
        mul_le_mul (by linarith) heAHi heALo_pos (by norm_num)
      linarith
    have hprod_nn : 0 ≤ ((2 * Real.pi / 3) * Real.exp (2 * uA) - 4 * (n0 : ℝ) / uA ^ 3) * (u - uA) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hL : 2 * (n0 : ℝ) * (1 / uA ^ 2 - 2 * (u - uA) / uA ^ 3) =
        2 * (n0 : ℝ) / uA ^ 2 - (4 * (n0 : ℝ) / uA ^ 3) * (u - uA) := by ring
    have hR : 2 * (n0 : ℝ) * (1 / u ^ 2) = 2 * (n0 : ℝ) / u ^ 2 := by ring
    have hE : (Real.pi / 3) * (Real.exp (2 * uA) * (1 + 2 * (u - uA))) =
        (Real.pi / 3) * Real.exp (2 * uA) + (2 * Real.pi / 3) * Real.exp (2 * uA) * (u - uA) := by ring
    linarith
  · rcases le_or_gt u uB with hle2 | hgt2
    · have hinv : 2 * (n0 : ℝ) / uB ^ 2 ≤ 2 * (n0 : ℝ) / u ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hu) (pow_le_pow_left₀ hu.le hle2 2)
      have hexp : Real.exp (2 * uA) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
      have hpi_u : (Real.pi / 3) * Real.exp (2 * uA) ≤ (Real.pi / 3) * Real.exp (2 * u) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith
    · have hinv := mul_le_mul_of_nonneg_left (tan_inv_q hu huB) (show 0 ≤ 2 * (n0 : ℝ) by positivity)
      have hexp := mul_le_mul_of_nonneg_left (tan_exp_q u uB) (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      have hslope : 4 * (n0 : ℝ) / uB ^ 3 ≤ (2 * Real.pi / 3) * Real.exp (2 * uB) := by
        have h1 : (2 * (31415 / 10000 : ℝ) / 3) * eBLo ≤ (2 * Real.pi / 3) * Real.exp (2 * uB) := by
          have h1a := mul_le_mul_of_nonneg_left heBLo (by norm_num : (0 : ℝ) ≤ 2 * (31415 / 10000) / 3)
          have h1b := mul_le_mul_of_nonneg_right (by linarith : 2 * (31415 / 10000 : ℝ) / 3 ≤ 2 * Real.pi / 3) (Real.exp_pos (2 * uB)).le
          linarith
        linarith
      have hprod_nn : 0 ≤ ((2 * Real.pi / 3) * Real.exp (2 * uB) - 4 * (n0 : ℝ) / uB ^ 3) * (u - uB) :=
        mul_nonneg (by linarith) (by linarith)
      have hpiB : (Real.pi / 3) * Real.exp (2 * uA) ≤ (Real.pi / 3) * Real.exp (2 * uB) :=
        mul_le_mul_of_nonneg_left heAB (by positivity)
      have hL : 2 * (n0 : ℝ) * (1 / uB ^ 2 - 2 * (u - uB) / uB ^ 3) =
          2 * (n0 : ℝ) / uB ^ 2 - (4 * (n0 : ℝ) / uB ^ 3) * (u - uB) := by ring
      have hR : 2 * (n0 : ℝ) * (1 / u ^ 2) = 2 * (n0 : ℝ) / u ^ 2 := by ring
      have hE : (Real.pi / 3) * (Real.exp (2 * uB) * (1 + 2 * (u - uB))) =
          (Real.pi / 3) * Real.exp (2 * uB) + (2 * Real.pi / 3) * Real.exp (2 * uB) * (u - uB) := by ring
      linarith

theorem chi12_curv_112 {n : ℕ} (hn : 120 ≤ n) :
    ∀ u : ℝ, 0 < u → (112 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) :=
  chi12_curvature_ge_of_tangent_pair (n0 := 120) (uA := 1819 / 1000) (uB := 91 / 50)
    (eALo := 38013 / 1000) (eAHi := 4752 / 125) (eBLo := 38091 / 1000) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8 (bLo := 157577 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8 (bHi := 78789 / 50000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8 (bLo := 157617 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi12_curv_121 {n : ℕ} (hn : 135 ≤ n) :
    ∀ u : ℝ, 0 < u → (121 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) :=
  chi12_curvature_ge_of_tangent_pair (n0 := 135) (uA := 1851 / 1000) (uB := 463 / 250)
    (eALo := 40527 / 1000) (eAHi := 4053 / 100) (eBLo := 5076 / 125) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8 (bLo := 158843 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8 (bHi := 39711 / 25000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8 (bLo := 158883 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi12_curv_129 {n : ℕ} (hn : 150 ≤ n) :
    ∀ u : ℝ, 0 < u → (129 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) :=
  chi12_curvature_ge_of_tangent_pair (n0 := 150) (uA := 1881 / 1000) (uB := 941 / 500)
    (eALo := 43033 / 1000) (eAHi := 10759 / 250) (eBLo := 43119 / 1000) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8 (bLo := 160039 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8 (bHi := 4001 / 2500) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8 (bLo := 160079 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi12_curv_156 {n : ℕ} (hn : 200 ≤ n) :
    ∀ u : ℝ, 0 < u → (156 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) :=
  chi12_curvature_ge_of_tangent_pair (n0 := 200) (uA := 1961 / 1000) (uB := 981 / 500)
    (eALo := 101 / 2) (eAHi := 50503 / 1000) (eBLo := 50601 / 1000) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8 (bLo := 20409 / 12500) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8 (bHi := 163273 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8 (bLo := 163313 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi12_curv_205 {n : ℕ} (hn : 300 ≤ n) :
    ∀ u : ℝ, 0 < u → (205 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) :=
  chi12_curvature_ge_of_tangent_pair (n0 := 300) (uA := 1039 / 500) (uB := 2079 / 1000)
    (eALo := 63813 / 1000) (eAHi := 63817 / 1000) (eBLo := 63941 / 1000) hn (by norm_num) (by norm_num)
    (exp_ge_of_div8 (bLo := 84059 / 50000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_le_of_div8 (bHi := 168119 / 100000) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (exp_ge_of_div8 (bLo := 1051 / 625) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem chi12_sy_ge_of_mgf {n n0 : ℕ} {c sy0 eHi : ℝ}
    (hn0 : 1 ≤ n0) (hn : n0 ≤ n) (hc : 4 < c) (hsy0_pos : 0 < sy0)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u))
    (heHi : Real.exp (2 * sy0) ≤ eHi)
    (hchk : ((31416 / 10000 : ℝ) / 3) * sy0 * eHi < ((4 * n0 + 2 : ℕ) : ℝ) * (1 - 4 / c)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    sy0 ≤ Real.sqrt (M (n + 1) / M n) := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  set y := M (n + 1) / M n
  set sy := Real.sqrt y
  have hy_pos : 0 < y := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hsy_pos : 0 < sy := Real.sqrt_pos.mpr hy_pos
  have hmgf := chi12_pi3_y_exp_ge_mgf (n := n) (hn0.trans hn) (by linarith) hcurv
  dsimp only at hmgf
  have hdiv : ((4 * n0 + 2 : ℕ) : ℝ) * (1 - 4 / c) ≤ (Real.pi / 3) * sy * Real.exp (2 * sy) := by
    have h42_le : ((4 * n0 + 2 : ℕ) : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by linarith : 4 * n0 + 2 ≤ 4 * n + 2)
    have h1m : 0 < 1 - 4 / c := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hlow : ((4 * n0 + 2 : ℕ) : ℝ) * (1 - 4 / c) * sy ≤ ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h42_le h1m.le) hsy_pos.le
      linarith
    have hsq : sy * sy = y := Real.mul_self_sqrt hy_pos.le
    have hR : (Real.pi / 3) * y * Real.exp (2 * sy) = ((Real.pi / 3) * sy * Real.exp (2 * sy)) * sy := by
      rw [← hsq]; ring
    exact le_of_mul_le_mul_right (by linarith [hmgf, hlow, hR]) hsy_pos
  by_contra hlt; push Not at hlt
  have he_lt : Real.exp (2 * sy) ≤ eHi := (Real.exp_le_exp.mpr (by linarith)).trans heHi
  have hpi3 : Real.pi / 3 ≤ (31416 / 10000 : ℝ) / 3 := by linarith [Real.pi_lt_d4]
  have hub : (Real.pi / 3) * sy * Real.exp (2 * sy) ≤ ((31416 / 10000 : ℝ) / 3) * sy0 * eHi :=
    mul_le_mul (mul_le_mul hpi3 hlt.le hsy_pos.le (by norm_num)) he_lt (Real.exp_pos _).le (by positivity)
  linarith

-- ============================================================================
-- SECTION 2: MASTER REGIME WRAPPERS (`V_2`, `H`, TAIL & BOX 3-POINT REDUCTION)
-- ============================================================================

theorem chi12_N_V2_le {n nLo : ℕ} {c sy_lo inv_sq2n B_hi : ℝ}
    (hnLo : 1 ≤ nLo) (hn : nLo ≤ n) (hc : 4 < c) (hsy_pos : 0 < sy_lo) (hinv_nn : 0 ≤ inv_sq2n)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u))
    (hsy_ge : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)))
    (h4c : c ≤ 4 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hinv2n : 1 ≤ inv_sq2n ^ 2 * (2 * (nLo : ℝ)))
    (hbl_pos : 0 < 1 - 2 / (nLo : ℝ) - inv_sq2n)
    (hB_chk : 4 ≤ B_hi * ((1 + 2 * sy_lo) * (1 - 4 / c) * (1 - 2 / (nLo : ℝ) - inv_sq2n))) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    let y : ℝ := M (n + 1) / M n
    ((2 * n + 1 : ℕ) : ℝ) * (M (n + 2) / (M n * y ^ 2) - 1) ≤ B_hi := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  set y : ℝ := M (n + 1) / M n
  set sy : ℝ := Real.sqrt y
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  have hN_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsand := chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n
  have hMn_pos : 0 < M n := hsand.1
  have hMn1_pos : 0 < M (n + 1) := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  have hV2_eq : V2 = M n * M (n + 2) / M (n + 1) ^ 2 - 1 := by
    dsimp only [V2, y]; field_simp [hMn_pos.ne', hMn1_pos.ne']
  have hV2_nn : 0 ≤ V2 := by
    rw [hV2_eq]
    have hcr := hsand.2.2.1
    have hsy_p : 0 < sy := lt_of_lt_of_le hsy_pos hsy_ge
    have hy_p : 0 < y := hsand.2.1
    have hpos : 0 < 4 / (((2 * n + 1 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * sy + 2 * y) := by positivity
    linarith only [hcr, hpos]
  have hbl := hsand.2.2.2 (hnLo.trans hn)
  rw [← hV2_eq] at hbl
  have hmgf := chi12_pi3_y_exp_ge_mgf (hnLo.trans hn) (by linarith) hcurv
  dsimp only at hmgf
  have h1m_pos : 0 < 1 - 4 / c := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hden_ge : ((2 * n + 1 : ℕ) : ℝ) * (1 + 2 * sy_lo) * (1 - 4 / c) ≤
      2 * (n : ℝ) + (Real.pi / 3) * y * Real.exp (2 * sy) := by
    have h4c_n : c ≤ 4 * ((2 * n + 1 : ℕ) : ℝ) := h4c.trans (by exact_mod_cast (by linarith : 4 * (2 * nLo + 1) ≤ 4 * (2 * n + 1)))
    have h2n : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) ≤ 2 * (n : ℝ) := by
      have h4div : 1 ≤ ((2 * n + 1 : ℕ) : ℝ) * (4 / c) := by rw [mul_div_assoc', one_le_div (by linarith)]; linarith
      push_cast at h4div ⊢; linarith
    have hsy_m : ((4 * n + 2 : ℕ) : ℝ) * sy_lo * (1 - 4 / c) ≤ ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy_ge (by positivity)) h1m_pos.le
    have hexp : ((2 * n + 1 : ℕ) : ℝ) * (1 + 2 * sy_lo) * (1 - 4 / c) =
        ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) + ((4 * n + 2 : ℕ) : ℝ) * sy_lo * (1 - 4 / c) := by push_cast; ring
    linarith only [hmgf, h2n, hsy_m, hexp]
  have hbl_fac_le : 1 - 2 / (nLo : ℝ) - inv_sq2n ≤ 1 - (2 / (n : ℝ) + 1 / Real.sqrt (2 * (n : ℝ))) := by
    have hn_le : (nLo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnLo_pos : (0 : ℝ) < (nLo : ℝ) := Nat.cast_pos.mpr (by linarith)
    have h2 : 2 / (n : ℝ) ≤ 2 / (nLo : ℝ) := div_le_div_of_nonneg_left (by norm_num) hnLo_pos hn_le
    have hsq_le : 1 / Real.sqrt (2 * (n : ℝ)) ≤ inv_sq2n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hnLo_pos hn_le
      have hs_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hs_pos]
      have hsq : 1 ≤ (inv_sq2n * Real.sqrt (2 * (n : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hinv2n.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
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

theorem chi12_H_spec_theta {n nLo : ℕ} {c θ sy_lo sy_hi psiN : ℝ}
    (hnLo : 1 ≤ nLo) (hn : nLo ≤ n) (hc : 4 < c) (hθ0 : 0 < θ) (hθsy_lo : 1 < θ * sy_lo)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u))
    (hsy_lo : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)))
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) ≤ sy_hi)
    (hexp_cond : Real.exp (2 * (1 - θ) * Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u))) ≤
      θ ^ 2 * Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) *
      (θ * Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) - 1) * (1 - 4 / c))
    (hpsi_chk : 8 * ((2 * nLo + 1 : ℕ) : ℝ) * θ ^ 4 * (θ * sy_hi - 1) ≤ psiN * (nLo : ℝ) * (θ * sy_hi + 1)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    let y : ℝ := M (n + 1) / M n
    ∃ H : ℝ, 0 < H ∧
      (∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + (Real.pi / 3) * Real.exp (2 * u) / u ^ 2) ∧
      16 * ((2 * n + 1 : ℕ) : ℝ) ≤ psiN * (y ^ 2 * H) := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  set y : ℝ := M (n + 1) / M n
  set sy : ℝ := Real.sqrt y
  have hy_pos : 0 < y := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hθsy : 1 < θ * sy := lt_of_lt_of_le hθsy_lo (mul_le_mul_of_nonneg_left hsy_lo hθ0.le)
  have hθsy_hi : 1 < θ * sy_hi := lt_of_lt_of_le hθsy (mul_le_mul_of_nonneg_left hsy_hi hθ0.le)
  refine ⟨(2 * (n : ℝ) / (θ ^ 4 * y ^ 2)) * ((θ * sy + 1) / (θ * sy - 1)), ?_,
    chi12_h_inf_theta (hnLo.trans hn) hc hθ0 hcurv hθsy hexp_cond, ?_⟩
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

private theorem mid_ratio_mono {N0 N B_hi : ℝ} (hN0 : 0 < N0) (hN : N0 ≤ N)
    (hmid : B_hi * (N0 + 6) ^ 2 < N0 * (N0 + 2)) : B_hi * (N + 6) ^ 2 < N * (N + 2) := by
  have hN_pos : 0 < N := lt_of_lt_of_le hN0 hN
  have hratio : N0 * (N0 + 2) / (N0 + 6) ^ 2 ≤ N * (N + 2) / (N + 6) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity))]
    have hdiff : N * (N + 2) * (N0 + 6) ^ 2 - N0 * (N0 + 2) * (N + 6) ^ 2 =
        (N - N0) * (10 * N * N0 + 36 * N + 36 * N0 + 72) := by ring
    have hnn : 0 ≤ (N - N0) * (10 * N * N0 + 36 * N + 36 * N0 + 72) :=
      mul_nonneg (by linarith) (by positivity)
    linarith only [hdiff, hnn]
  have hB_lt : B_hi < N0 * (N0 + 2) / (N0 + 6) ^ 2 := (lt_div_iff₀ (sq_pos_of_pos (by positivity))).mpr hmid
  exact (lt_div_iff₀ (sq_pos_of_pos (by positivity))).mp (lt_of_lt_of_le hB_lt hratio)

theorem chi12_deg4_tail_regime {n nLo : ℕ} {c sy_lo inv_sq2n t0 B_hi psiN spsi s1 s3 : ℝ}
    (hnLo : 1 ≤ nLo) (hn : nLo ≤ n) (hc : 4 < c)
    (hsy_pos : 0 < sy_lo) (hinv_nn : 0 ≤ inv_sq2n) (ht0_pos : 0 < t0)
    (hBhi_pos : 0 < B_hi) (hspsi_nn : 0 ≤ spsi) (hspsi_sq : psiN ≤ spsi ^ 2)
    (hs1_neg : s1 < 0) (hs3_pos : 0 < s3)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u))
    (hsy_ge : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)))
    (h4c : c ≤ 4 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hinv2n : 1 ≤ inv_sq2n ^ 2 * (2 * (nLo : ℝ)))
    (hbl_pos : 0 < 1 - 2 / (nLo : ℝ) - inv_sq2n)
    (hB_chk : 4 ≤ B_hi * ((1 + 2 * sy_lo) * (1 - 4 / c) * (1 - 2 / (nLo : ℝ) - inv_sq2n)))
    (ht0_chk : 1 ≤ t0 ^ 2 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hs1_gt6 : 6 * t0 < -s1) (hs3_lt : s3 * t0 < 1)
    (hmid : B_hi * (((2 * nLo + 1 : ℕ) : ℝ) + 6) ^ 2 < ((2 * nLo + 1 : ℕ) : ℝ) * (((2 * nLo + 1 : ℕ) : ℝ) + 2))
    (hH_spec : ∃ H : ℝ, 0 < H ∧
      (∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + (Real.pi / 3) * Real.exp (2 * u) / u ^ 2) ∧
      16 * ((2 * n + 1 : ℕ) : ℝ) ≤ psiN * (((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) ^ 2 * H))
    (hp1_0 : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → quarticOuterPoly 0 psiN spsi s1 true t < 0)
    (hp1_hi : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → quarticOuterPoly B_hi psiN spsi s1 true t < 0)
    (hp3_0 : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → quarticOuterPoly 0 psiN spsi s3 false t < 0)
    (hp3_hi : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → quarticOuterPoly B_hi psiN spsi s3 false t < 0) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set y : ℝ := M (n + 1) / M n
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
  obtain ⟨H, hH_pos, hH_lb, hH_psi⟩ := hH_spec
  obtain ⟨hMn, hMn1, hMn4, hV2_nn, hV4_ge, hV3_cs, hV4_H⟩ := chi12_fourth_moment_bound (hnLo.trans hn) hH_pos hH_lb
  have hV2_ub : N * V2 ≤ B_hi := chi12_N_V2_le hnLo hn hc hsy_pos hinv_nn hcurv hsy_ge h4c hinv2n hbl_pos hB_chk
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hV4_ub : N ^ 2 * (V4 - V2 ^ 2) ≤ psiN * (N * V2) := by
    have h1 := mul_le_mul_of_nonneg_left hV4_H (sq_nonneg N)
    have h2 : 16 * N / (y ^ 2 * H) ≤ psiN := (div_le_iff₀ (mul_pos (sq_pos_of_pos hy_pos) hH_pos)).mpr hH_psi
    have h3 : N ^ 2 * ((16 / (y ^ 2 * H)) * V2) = (16 * N / (y ^ 2 * H)) * (N * V2) := by ring
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hN_pos.le hV2_nn))
  have hV3_left : N * Real.sqrt N * V3 ≤ spsi * (N * V2) := by
    have hsq : (N * Real.sqrt N * V3) ^ 2 ≤ (spsi * (N * V2)) ^ 2 := by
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
    have hnn : 0 ≤ spsi * (N * V2) := mul_nonneg hspsi_nn (mul_nonneg hN_pos.le hV2_nn)
    nlinarith only [hsq, hnn]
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
  have hmid_n : B_hi * (N + 6) ^ 2 < N * (N + 2) := mid_ratio_mono (Nat.cast_pos.mpr (Nat.succ_pos _)) hN_ge hmid
  have ht_nn : 0 ≤ 1 / Real.sqrt N := by positivity
  exact jensenPoly_deg4_hyperbolic_of_moment_bounds (γ := charPolyaJensenGamma 12 chi12Z .even0) (M := M)
    (fun _ _ => rfl) hMn hMn1 hMn4 rfl rfl rfl hBhi_pos hspsi_nn hspsi_sq hs1_neg hs3_pos hs1_n hs3_n hmid_n
    hV2_nn hV2_ub hV4_ge hV4_ub hV3_cs hV3_left
    (hp1_0 _ ht_nn ht_le) (hp1_hi _ ht_nn ht_le) (hp3_0 _ ht_nn ht_le) (hp3_hi _ ht_nn ht_le)

theorem chi12_deg4_box_regime {n nLo nHi : ℕ} {c sy_lo sy_hi inv_sq2n sqN_hi t_lo t_hi B_hi psiN spsi K3_left s1 s3 : ℝ}
    (hnLo : 1 ≤ nLo) (hn_lo : nLo ≤ n) (hn_hi : n ≤ nHi) (hc : 4 < c)
    (hsy_ge1 : 1 ≤ sy_lo) (hinv_nn : 0 ≤ inv_sq2n) (hsqN_nn : 0 ≤ sqN_hi) (_htlo_nn : 0 ≤ t_lo) (hthi_pos : 0 < t_hi)
    (hBhi_pos : 0 < B_hi) (hspsi_nn : 0 ≤ spsi) (hspsi_sq : psiN ≤ spsi ^ 2)
    (hs1_neg : s1 < 0) (hs3_pos : 0 < s3)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u))
    (hsy_lo : sy_lo ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)))
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) ≤ sy_hi)
    (h4c : c ≤ 4 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hinv2n : 1 ≤ inv_sq2n ^ 2 * (2 * (nLo : ℝ)))
    (hbl_pos : 0 < 1 - 2 / (nLo : ℝ) - inv_sq2n)
    (hB_chk : 4 ≤ B_hi * ((1 + 2 * sy_lo) * (1 - 4 / c) * (1 - 2 / (nLo : ℝ) - inv_sq2n)))
    (htlo_chk : t_lo ^ 2 * ((2 * nHi + 1 : ℕ) : ℝ) ≤ 1)
    (hthi_chk : 1 ≤ t_hi ^ 2 * ((2 * nLo + 1 : ℕ) : ℝ))
    (hsqN_chk : ((2 * nHi + 1 : ℕ) : ℝ) ≤ sqN_hi ^ 2)
    (hden_pos : 0 < (1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ))
    (hK3_chk : sqN_hi * (4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) ≤
      K3_left * ((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)))
    (hs1_gt6 : 6 * t_hi < -s1) (hs3_lt : s3 * t_hi < 1)
    (hmid : B_hi * (((2 * nLo + 1 : ℕ) : ℝ) + 6) ^ 2 < ((2 * nLo + 1 : ℕ) : ℝ) * (((2 * nLo + 1 : ℕ) : ℝ) + 2))
    (hH_spec : ∃ H : ℝ, 0 < H ∧
      (∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + (Real.pi / 3) * Real.exp (2 * u) / u ^ 2) ∧
      16 * ((2 * n + 1 : ℕ) : ℝ) ≤ psiN * (((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) ^ 2 * H))
    (hp1_0 : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → quarticOuterPoly 0 psiN K3_left s1 true t < 0)
    (hp1_hi : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → quarticOuterPoly B_hi psiN K3_left s1 true t < 0)
    (hp3_0 : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → quarticOuterPoly 0 psiN spsi s3 false t < 0)
    (hp3_hi : ∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → quarticOuterPoly B_hi psiN spsi s3 false t < 0) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set y : ℝ := M (n + 1) / M n
  set sy : ℝ := Real.sqrt y
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
  obtain ⟨H, hH_pos, hH_lb, hH_psi⟩ := hH_spec
  obtain ⟨hMn, hMn1, hMn4, hV2_nn, hV4_ge, hV3_cs, hV4_H⟩ := chi12_fourth_moment_bound (hnLo.trans hn_lo) hH_pos hH_lb
  have hV2_ub : N * V2 ≤ B_hi := chi12_N_V2_le hnLo hn_lo hc (by linarith) hinv_nn hcurv hsy_lo h4c hinv2n hbl_pos hB_chk
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hNlo_pos : (0 : ℝ) < ((2 * nLo + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_ge : ((2 * nLo + 1 : ℕ) : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by linarith : 2 * nLo + 1 ≤ 2 * n + 1)
  have hN_le : N ≤ ((2 * nHi + 1 : ℕ) : ℝ) := by dsimp only [N]; exact_mod_cast (by linarith : 2 * n + 1 ≤ 2 * nHi + 1)
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hc_pos : 0 < c := by linarith
  have hsy_hi_nn : 0 ≤ sy_hi := by linarith [hsy_ge1, hsy_lo, hsy_hi]
  have hV4_ub : N ^ 2 * (V4 - V2 ^ 2) ≤ psiN * (N * V2) := by
    have h1 := mul_le_mul_of_nonneg_left hV4_H (sq_nonneg N)
    have h2 : 16 * N / (y ^ 2 * H) ≤ psiN := (div_le_iff₀ (mul_pos (sq_pos_of_pos hy_pos) hH_pos)).mpr hH_psi
    have h3 : N ^ 2 * ((16 / (y ^ 2 * H)) * V2) = (16 * N / (y ^ 2 * H)) * (N * V2) := by ring
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hN_pos.le hV2_nn))
  have hV3_left : N * Real.sqrt N * V3 ≤ K3_left * (N * V2) := by
    have h1m_pos : 0 < 1 - 4 / c := by rw [sub_pos, div_lt_one hc_pos]; linarith
    have hden_ge_N : (1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ) ≤
        (1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy / N := by
      have h1 : (1 - 4 / c) * (1 / 2 + sy_lo) ≤ (1 - 4 / c) * (1 / 2 + sy) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsy_lo]) h1m_pos.le
      have h2 : (27 / 98 : ℝ) * sy / N ≤ (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsy_hi (by norm_num)) hNlo_pos hN_ge
      linarith only [h1, h2]
    have hBlo_nn : 0 ≤ N * (1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy := by
      have hmul := mul_le_mul_of_nonneg_left (hden_pos.le.trans hden_ge_N) hN_pos.le
      have heq : N * ((1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy / N) =
          N * (1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy := by field_simp [hN_pos.ne']
      linarith only [hmul, heq]
    have hv3_raw := chi12_V3_upper_bound (hnLo.trans hn_lo) hc hcurv (hsy_ge1.trans hsy_lo) hBlo_nn
    dsimp only at hv3_raw
    rcases le_or_gt V3 0 with hV3_np | hV3_pos
    · have hnum_nn : 0 ≤ sqN_hi * (4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) := by positivity
      have hK3_nn : 0 ≤ K3_left := by
        by_contra hlt; push Not at hlt; linarith only [hnum_nn, hK3_chk, mul_neg_of_neg_of_pos hlt hden_pos]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hV3_np).trans (mul_nonneg hK3_nn (mul_nonneg hN_pos.le hV2_nn))
    · have hdiv_v3 : ((1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy / N) * V3 ≤
          (4 / N + 4 / c + (54 / 98 : ℝ) * sy / N) * V2 := by
        have h1 := div_le_div_of_nonneg_right hv3_raw hN_pos.le
        have hL : (N * (1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy) * V3 / N =
            ((1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy / N) * V3 := by field_simp [hN_pos.ne']
        have hR : (4 + N * (4 / c) + (54 / 98 : ℝ) * sy) * V2 / N =
            (4 / N + 4 / c + (54 / 98 : ℝ) * sy / N) * V2 := by field_simp [hN_pos.ne']
        linarith only [h1, hL, hR]
      have hnum_le : 4 / N + 4 / c + (54 / 98 : ℝ) * sy / N ≤
          4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ) := by
        have h1 : 4 / N ≤ 4 / ((2 * nLo + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by norm_num) hNlo_pos hN_ge
        have h2 : (54 / 98 : ℝ) * sy / N ≤ (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsy_hi (by norm_num)) hNlo_pos hN_ge
        linarith only [h1, h2]
      have hstep : ((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * V3 ≤
          (4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * V2 :=
        (mul_le_mul_of_nonneg_right hden_ge_N hV3_pos.le).trans (hdiv_v3.trans (mul_le_mul_of_nonneg_right hnum_le hV2_nn))
      have hrN_le : Real.sqrt N ≤ sqN_hi := Real.sqrt_le_iff.mpr ⟨hsqN_nn, hN_le.trans hsqN_chk⟩
      have hnum_V2_nn : 0 ≤ (4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * V2 := by positivity
      have hmul1 : ((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * (Real.sqrt N * V3) ≤
          sqN_hi * (4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * V2 := by
        have h1 := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg N)
        have h2 := mul_le_mul_of_nonneg_right hrN_le hnum_V2_nn
        have hA : Real.sqrt N * (((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * V3) =
            ((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * (Real.sqrt N * V3) := by ring
        have hB : sqN_hi * ((4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * V2) =
            sqN_hi * (4 / ((2 * nLo + 1 : ℕ) : ℝ) + 4 / c + (54 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * V2 := by ring
        linarith only [h1, h2, hA, hB]
      have hmul2 : ((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * (Real.sqrt N * V3) ≤
          ((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * (K3_left * V2) := by
        have hm := mul_le_mul_of_nonneg_right hK3_chk hV2_nn
        have hC : K3_left * ((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * V2 =
            ((1 - 4 / c) * (1 / 2 + sy_lo) - (27 / 98 : ℝ) * sy_hi / ((2 * nLo + 1 : ℕ) : ℝ)) * (K3_left * V2) := by ring
        linarith only [hmul1, hm, hC]
      have hrV3 : Real.sqrt N * V3 ≤ K3_left * V2 := le_of_mul_le_mul_left hmul2 hden_pos
      have hmN := mul_le_mul_of_nonneg_left hrV3 hN_pos.le
      have hL : N * Real.sqrt N * V3 = N * (Real.sqrt N * V3) := by ring
      have hR : K3_left * (N * V2) = N * (K3_left * V2) := by ring
      linarith only [hmN, hL, hR]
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
  have hmid_n : B_hi * (N + 6) ^ 2 < N * (N + 2) := mid_ratio_mono hNlo_pos hN_ge hmid
  exact jensenPoly_deg4_hyperbolic_of_moment_bounds (γ := charPolyaJensenGamma 12 chi12Z .even0) (M := M)
    (fun _ _ => rfl) hMn hMn1 hMn4 rfl rfl rfl hBhi_pos hspsi_nn hspsi_sq hs1_neg hs3_pos hs1_n hs3_n hmid_n
    hV2_nn hV2_ub hV4_ge hV4_ub hV3_cs hV3_left
    (hp1_0 _ ht_ge ht_le) (hp1_hi _ ht_ge ht_le) (hp3_0 _ ht_ge ht_le) (hp3_hi _ ht_ge ht_le)

theorem exp_cond_of_anti {θ c sy_lo : ℝ} (sy_hi : ℝ) {sy eHi : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (h1 : 1 < θ * sy_lo)
    (hlo : sy_lo ≤ sy) (hhi : sy ≤ sy_hi)
    (hq_lo : 2 * (1 - θ) * θ * sy_lo ^ 2 - 2 * sy_lo + 1 ≤ 0)
    (hq_hi : 2 * (1 - θ) * θ * sy_hi ^ 2 - 2 * sy_hi + 1 ≤ 0)
    (heHi : Real.exp (2 * (1 - θ) * sy_lo) ≤ eHi)
    (hchk : eHi ≤ θ ^ 2 * sy_lo * (θ * sy_lo - 1) * (1 - 4 / c)) :
    Real.exp (2 * (1 - θ) * sy) ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) := by
  have hanti := exp_div_quad_antitone hθ0 hθ1 h1 hlo hhi hq_lo hq_hi
  have hsy_pos : 0 < sy := by nlinarith
  have hθsy : 1 < θ * sy := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hlo hθ0.le)
  have hsy_lo_pos : 0 < sy_lo := by nlinarith
  have hstep : Real.exp (2 * (1 - θ) * sy) / (sy * (θ * sy - 1)) ≤ θ ^ 2 * (1 - 4 / c) := by
    have h1' : Real.exp (2 * (1 - θ) * sy_lo) / (sy_lo * (θ * sy_lo - 1)) ≤ eHi / (sy_lo * (θ * sy_lo - 1)) :=
      div_le_div_of_nonneg_right heHi (mul_nonneg hsy_lo_pos.le (by linarith))
    have h2' : eHi / (sy_lo * (θ * sy_lo - 1)) ≤ θ ^ 2 * (1 - 4 / c) := by
      rw [div_le_iff₀ (mul_pos hsy_lo_pos (by linarith))]; linarith
    exact hanti.trans (h1'.trans h2')
  have hmul := (div_le_iff₀ (mul_pos hsy_pos (by linarith))).mp hstep
  linarith

theorem exp_cond_of_box {θ c sy_lo : ℝ} (sy_hi : ℝ) {sy eHi : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (h1 : 1 < θ * sy_lo) (hc : 4 < c)
    (hlo : sy_lo ≤ sy) (hhi : sy ≤ sy_hi)
    (heHi : Real.exp (2 * (1 - θ) * sy_hi) ≤ eHi)
    (hchk : eHi ≤ θ ^ 2 * sy_lo * (θ * sy_lo - 1) * (1 - 4 / c)) :
    Real.exp (2 * (1 - θ) * sy) ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) := by
  have hsy_lo_pos : 0 < sy_lo := by nlinarith
  have h1m : 0 < 1 - 4 / c := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have he : Real.exp (2 * (1 - θ) * sy) ≤ eHi :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans heHi
  have hmono : sy_lo * (θ * sy_lo - 1) ≤ sy * (θ * sy - 1) :=
    mul_le_mul hlo (by nlinarith) (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (sq_nonneg θ)) h1m.le
  linarith

end

#print axioms chi12_curv_112
#print axioms chi12_curv_205
#print axioms chi12_deg4_tail_regime
#print axioms chi12_deg4_box_regime

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12QuarticTailEngine
