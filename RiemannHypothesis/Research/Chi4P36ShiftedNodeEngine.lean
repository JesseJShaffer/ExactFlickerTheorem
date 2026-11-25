module

public import RiemannHypothesis.Research.Chi4P36QuarticBandCertEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36ShiftedNodeEngine

open MeasureTheory Filter Set Topology Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36QuarticBandCertEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: RELATIVE `χ_{-4}` INNER SERIES SPLIT & `e^{S0}`-SHIFTED NODE ENGINE
-- ============================================================================

private theorem nat_sub_div_le36_c4w {a b : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : ((a : ℝ) - (b : ℝ)) / (P36 : ℝ) ≤ s) :
    ((a - b : ℕ) : ℝ) / (P36 : ℝ) ≤ s := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]; exact hs

private theorem le_nat_sub_div36_c4w {a b : ℕ} {s : ℝ} (h : s ≤ ((a : ℝ) - (b : ℝ)) / (P36 : ℝ)) :
    s ≤ ((a - b : ℕ) : ℝ) / (P36 : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]
    exact h.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) P36_posR.le)

private theorem loMul36_ge_left_of_ge_P36_c4 {a b : ℕ} (hb : P36 ≤ b) : a ≤ loMul36 a b := by
  unfold loMul36
  exact (Nat.mul_div_cancel a (by unfold P36; norm_num)).symm.le.trans (Nat.div_le_div_right (Nat.mul_le_mul_left a hb))

private theorem loPow36_ge_P36_c4 {e : ℕ} (he : P36 ≤ e) : ∀ (fuel n : ℕ), P36 ≤ loPow36 fuel e n
  | 0, _ => le_rfl
  | fuel + 1, n => by
      unfold loPow36; cases hn0 : (n == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hih := loPow36_ge_P36_c4 he fuel (n / 2)
        have hsq : P36 ≤ loSq36 (loPow36 fuel e (n / 2)) := by rw [loSq36_eq]; exact hih.trans (loMul36_ge_left_of_ge_P36_c4 hih)
        cases hmod : (n % 2 == 1)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hsq
        · simp only [↓reduceIte]; exact hsq.trans (loMul36_ge_left_of_ge_P36_c4 he)
      · simp only [↓reduceIte]; exact le_rfl

/-- Base-128 split lower power (`k < 2^14`): caps kernel recursion depth at 7 bits (`≤ 14` ops). -/
def loPow36Split (eL e128L k : ℕ) : ℕ :=
  loMul36 (loPow36 7 e128L (k / 128)) (loPow36 7 eL (k % 128))

/-- Base-128 split upper power (`k < 2^14`): caps kernel recursion depth at 7 bits (`≤ 14` ops). -/
def hiPow36Split (eH e128H k : ℕ) : ℕ :=
  hiMul36 (hiPow36 7 e128H (k / 128)) (hiPow36 7 eH (k % 128))

theorem loPow36Split_le {eL e128L k : ℕ} {x : ℝ} (hk : k < 2 ^ 14)
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ x) (he128L : (e128L : ℝ) / (P36 : ℝ) ≤ x ^ 128) :
    ((loPow36Split eL e128L k : ℕ) : ℝ) / (P36 : ℝ) ≤ x ^ k := by
  have heq : x ^ k = (x ^ 128) ^ (k / 128) * x ^ (k % 128) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [heq]; exact loMul36_mono (loPow36_le 7 e128L (k / 128) (Nat.div_lt_of_lt_mul hk) he128L)
    (loPow36_le 7 eL (k % 128) (Nat.mod_lt k (by norm_num)) heL)

theorem hiPow36Split_ge {eH e128H k : ℕ} {x : ℝ} (hk : k < 2 ^ 14) (hx : 0 ≤ x)
    (heH : x ≤ (eH : ℝ) / (P36 : ℝ)) (he128H : x ^ 128 ≤ (e128H : ℝ) / (P36 : ℝ)) :
    x ^ k ≤ ((hiPow36Split eH e128H k : ℕ) : ℝ) / (P36 : ℝ) := by
  have heq : x ^ k = (x ^ 128) ^ (k / 128) * x ^ (k % 128) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [heq]; exact hiMul36_mono (by positivity) (by positivity)
    (hiPow36_ge 7 e128H (k / 128) (Nat.div_lt_of_lt_mul hk) (by positivity) he128H)
    (hiPow36_ge 7 eH (k % 128) (Nat.mod_lt k (by norm_num)) hx heH)

theorem loPow36Split_ge_P36 {eL e128L k : ℕ} (heL : P36 ≤ eL) (he128L : P36 ≤ e128L) :
    P36 ≤ loPow36Split eL e128L k :=
  (loPow36_ge_P36_c4 he128L 7 (k / 128)).trans (loMul36_ge_left_of_ge_P36_c4 (loPow36_ge_P36_c4 heL 7 (k % 128)))

theorem loPow36_ge_P36_all {e : ℕ} (he : P36 ≤ e) (fuel n : ℕ) : P36 ≤ loPow36 fuel e n :=
  loPow36_ge_P36_c4 he fuel n

private theorem exp_neg_90_le_inv_P36_c4 : Real.exp (-90 : ℝ) ≤ (1 : ℝ) / (P36 : ℝ) := by
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 10
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs; linarith
  have h90 : (P36 : ℝ) ≤ Real.exp 90 := by
    rw [show Real.exp (90 : ℝ) = (Real.exp 3) ^ 30 by rw [← Real.exp_natCast_mul]; norm_num]
    exact (by unfold P36; norm_num : (P36 : ℝ) ≤ (20 : ℝ) ^ 30).trans (pow_le_pow_left₀ (by norm_num) h20 30)
  rw [Real.exp_neg, one_div]; exact inv_anti₀ P36_posR h90

/-- Relative `P36` inner series split for `χ_{-4}`: `n = 1, 3, 5, 7, 9` exact + `|r| ≤ exp(-116 x)` for all `u ≥ 0`. -/
theorem chi4_inner_series_split36_rel {u : ℝ} (hu : 0 ≤ u) :
    ∃ r : ℝ, |r| ≤ Real.exp (-(116 * charXVar 4 u)) ∧
      chi4Phi u = 4 * Real.exp ((3 / 2 : ℝ) * u) *
        (Real.exp (-charXVar 4 u) - 3 * Real.exp (-(9 * charXVar 4 u)) +
          5 * Real.exp (-(25 * charXVar 4 u)) - 7 * Real.exp (-(49 * charXVar 4 u)) +
          9 * Real.exp (-(81 * charXVar 4 u)) + r) := by
  have hlift : IsRealCharLift 4 char4C chi4Z := certified_all_nine_heegner_discriminants.2.1.2.2.2.1
  have hχ_abs : ∀ m : ℤ, |(chi4Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
  have hx_ge : (785 / 1000 : ℝ) ≤ charXVar 4 u := by
    unfold charXVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  have hS_in : Summable (fun n : ℕ =>
      (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 10) fun n => ?_
    set k : ℝ := ((n + 1 : ℕ) : ℝ)
    set z : ℝ := k ^ 2 * charXVar 4 u
    have hk1 : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast Nat.succ_pos n
    have hz0 : 0 ≤ z := by dsimp only [z]; positivity
    have hk_le : k ≤ 2 * z := by dsimp only [z]; nlinarith
    have hsplit : Real.exp (-z) = Real.exp (-(1 / 12 * z)) * Real.exp (-(11 / 12 * z)) := by rw [← Real.exp_add]; congr 1; ring
    have hpk : z * Real.exp (-(1 / 12 * z)) ≤ 5 := by
      have h := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 12) hz0; norm_num at h; linarith
    have hz_n : (n : ℝ) ≤ 11 / 12 * z := by
      have hsq : 2 * (n : ℝ) + 1 ≤ k ^ 2 := by dsimp only [k]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have htail : Real.exp (-(11 / 12 * z)) ≤ (1 / 2 : ℝ) ^ n := by
      have h1 : Real.exp (-(11 / 12 * z)) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by rw [← Real.exp_natCast_mul]; congr 1; ring
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by simpa using (exp_neg_le_pow 1 le_rfl).trans (by norm_num)
      rw [h2] at h1; exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le he1 n)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)), abs_of_pos (Real.exp_pos _)]
    change |(chi4Z ((n + 1 : ℕ) : ℤ) : ℝ)| * k * Real.exp (-z) ≤ _
    calc |(chi4Z ((n + 1 : ℕ) : ℤ) : ℝ)| * k * Real.exp (-z)
        ≤ 1 * k * Real.exp (-z) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hχ_abs _) (by linarith only [hk1])) (Real.exp_pos _).le
      _ = k * Real.exp (-(1 / 12 * z)) * Real.exp (-(11 / 12 * z)) := by rw [one_mul, hsplit, mul_assoc]
      _ ≤ (2 * (z * Real.exp (-(1 / 12 * z)))) * Real.exp (-(11 / 12 * z)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc k * Real.exp (-(1 / 12 * z)) ≤ (2 * z) * Real.exp (-(1 / 12 * z)) := mul_le_mul_of_nonneg_right hk_le (Real.exp_pos _).le
            _ = 2 * (z * Real.exp (-(1 / 12 * z))) := by ring
      _ ≤ (2 * 5) * (1 / 2 : ℝ) ^ n := mul_le_mul (by linarith) htail (Real.exp_pos _).le (by norm_num)
      _ = 10 * (1 / 2 : ℝ) ^ n := by ring
  have hphi_eq : chi4Phi u = 4 * Real.exp ((3 / 2 : ℝ) * u) *
      ∑' n : ℕ, (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u)) := by
    change charPolyaKernel 4 chi4Z .odd1 u = _
    rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift (show chi4Z 1 = 1 from rfl) .odd1 u,
      hS_in.tsum_eq_zero_add, mul_add, mul_add, mul_one]
    have h0 : charT0 4 .odd1 u = 4 * Real.exp ((3 / 2 : ℝ) * u) *
        ((chi4Z ((0 + 1 : ℕ) : ℤ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * Real.exp (-(((0 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))) := by
      rw [show chi4Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl]; unfold charT0 charAlpha charXVar; push_cast; ring
    rw [h0]; congr 1; unfold charRSeries; rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show chi4Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl]
    unfold charRTerm charWeight charAShift charXVar; simp only [polyaEPoly]
    have hexp : Real.exp (-(((0 + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (4 : ℝ) * Real.exp (2 * u)))) *
        Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi / (4 : ℝ) * Real.exp (2 * u)))) =
        Real.exp (-(((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (4 : ℝ) * Real.exp (2 * u)))) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [show k + 1 + 1 = k + 2 from rfl]; simp only [Nat.cast_ofNat]
    linear_combination 4 * (chi4Z ((k + 2 : ℕ) : ℤ) : ℝ) * ((k + 2 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * hexp
  rw [← hS_in.sum_add_tsum_nat_add 10] at hphi_eq
  set r := ∑' m : ℕ, (chi4Z ((m + 10 + 1 : ℕ) : ℤ) : ℝ) * ((m + 10 + 1 : ℕ) : ℝ) *
    Real.exp (-(((m + 10 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))
  refine ⟨r, ?_, ?_⟩
  · set C0 : ℝ := (23 / 8 : ℝ) * (1000 / 2718 : ℝ) ^ 2 * Real.exp (-(116 * charXVar 4 u))
    have hq : Summable (fun m : ℕ => C0 * (1 / 10000 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C0
    have hle_m : ∀ m : ℕ, ‖(chi4Z ((m + 10 + 1 : ℕ) : ℤ) : ℝ) * ((m + 10 + 1 : ℕ) : ℝ) *
        Real.exp (-(((m + 10 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))‖ ≤ C0 * (1 / 10000 : ℝ) ^ m := fun m => by
      set k := m + 11; set z := (k : ℝ) ^ 2 * charXVar 4 u
      have hk11 : (11 : ℝ) ≤ (k : ℝ) := by dsimp only [k]; exact_mod_cast (by linarith : 11 ≤ m + 11)
      have hz0 : 0 ≤ z := by dsimp only [z]; positivity
      have hk_le_z8 : (k : ℝ) ≤ (1 / 8 : ℝ) * z := by dsimp only [z]; nlinarith
      have hsplit : Real.exp (-z) = Real.exp (-(1 / 60 * z)) * Real.exp (-(59 / 60 * z)) := by rw [← Real.exp_add]; congr 1; ring
      have hpk : z * Real.exp (-(1 / 60 * z)) ≤ 23 := by
        have h := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 60) hz0; norm_num at h; linarith
      have htail_e : Real.exp (-(59 / 60 * z)) ≤
          Real.exp (-(116 * charXVar 4 u)) * (1000 / 2718 : ℝ) ^ 2 * (1 / 10000 : ℝ) ^ m := by
        have hsq : 121 + 22 * (m : ℝ) ≤ (k : ℝ) ^ 2 := by dsimp only [k]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hz_lb : 116 * charXVar 4 u + 2 + 15 * (m : ℝ) ≤ 59 / 60 * z := by dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : Real.exp (-(59 / 60 * z)) ≤ Real.exp (-(116 * charXVar 4 u)) * Real.exp (-2) * (Real.exp (-15)) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have ha : Real.exp (-2) ≤ (1000 / 2718 : ℝ) ^ 2 := exp_neg_le_pow 2 le_rfl
        have hb : Real.exp (-15) ≤ 1 / 10000 := by
          refine (exp_neg_le_pow 15 le_rfl).trans ?_
          rw [show (15 : ℕ) = 5 * 3 from rfl, pow_mul]
          exact (pow_le_pow_left₀ (by positivity) (by norm_num : (1000 / 2718 : ℝ) ^ 5 ≤ 68 / 10000) 3).trans (by norm_num)
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
          (pow_le_pow_left₀ (Real.exp_pos _).le hb m) (pow_nonneg (Real.exp_pos _).le m) (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 10 + 1)), abs_of_pos (Real.exp_pos _)]
      calc |(chi4Z ((m + 10 + 1 : ℕ) : ℤ) : ℝ)| * ((m + 10 + 1 : ℕ) : ℝ) * Real.exp (-(((m + 10 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))
          ≤ 1 * (k : ℝ) * Real.exp (-z) := by
            dsimp only [k, z]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hχ_abs _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
        _ = (k : ℝ) * Real.exp (-(1 / 60 * z)) * Real.exp (-(59 / 60 * z)) := by rw [one_mul, hsplit, mul_assoc]
        _ ≤ ((1 / 8 : ℝ) * (z * Real.exp (-(1 / 60 * z)))) * Real.exp (-(59 / 60 * z)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            calc (k : ℝ) * Real.exp (-(1 / 60 * z)) ≤ ((1 / 8 : ℝ) * z) * Real.exp (-(1 / 60 * z)) := mul_le_mul_of_nonneg_right hk_le_z8 (Real.exp_pos _).le
              _ = (1 / 8 : ℝ) * (z * Real.exp (-(1 / 60 * z))) := by ring
        _ ≤ ((1 / 8 : ℝ) * 23) * (Real.exp (-(116 * charXVar 4 u)) * (1000 / 2718 : ℝ) ^ 2 * (1 / 10000 : ℝ) ^ m) :=
            mul_le_mul (by linarith) htail_e (Real.exp_pos _).le (by norm_num)
        _ = C0 * (1 / 10000 : ℝ) ^ m := by dsimp only [C0]; ring
    rw [← Real.norm_eq_abs]
    have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hcoeff : (23 / 8 : ℝ) * (1000 / 2718 : ℝ) ^ 2 * (1 - 1 / 10000 : ℝ)⁻¹ ≤ 1 := by norm_num
    have hrearr : C0 * (1 - 1 / 10000 : ℝ)⁻¹ =
        ((23 / 8 : ℝ) * (1000 / 2718 : ℝ) ^ 2 * (1 - 1 / 10000 : ℝ)⁻¹) * Real.exp (-(116 * charXVar 4 u)) := by
      dsimp only [C0]; ring
    rw [hrearr]; nlinarith [Real.exp_pos (-(116 * charXVar 4 u))]
  · rw [hphi_eq]; congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show chi4Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl, show chi4Z ((1 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((2 + 1 : ℕ) : ℤ) = -1 from rfl, show chi4Z ((3 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((4 + 1 : ℕ) : ℤ) = 1 from rfl, show chi4Z ((5 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((6 + 1 : ℕ) : ℤ) = -1 from rfl, show chi4Z ((7 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((8 + 1 : ℕ) : ℤ) = 1 from rfl, show chi4Z ((9 + 1 : ℕ) : ℤ) = 0 from rfl]
    push_cast; ring_nf

/-- Flat zero-DAG 5-term `P36` enclosure for `exp(S0) * chi4Phi (A + i * h)` when `S0 * P36 ≤ xL`.
    Uses base-128 split powers (`loPow36Split`/`hiPow36Split`) for shallow kernel depth (`≤ 14` ops). -/
def chi4PhiNode36Shift (S0 eA32L eA32H eA2L eA2H eL eH e128L e128H i : ℕ) : ℕ × ℕ :=
  let e32L := loMul36 eA32L (loPow36Split eL e128L (3 * i))
  let e32H := hiMul36 eA32H (hiPow36Split eH e128H (3 * i))
  let e2L := loMul36 eA2L (loPow36Split eL e128L (4 * i))
  let e2H := hiMul36 eA2H (hiPow36Split eH e128H (4 * i))
  let xL := loMul36 PI4_LO36 e2L
  let xH := hiMul36 PI4_HI36 e2H
  let e1 := expNeg36_bracket (xL - S0 * P36) (xH - S0 * P36)
  let e9 := expNeg36_bracket (9 * xL - S0 * P36) (9 * xH - S0 * P36)
  let e25 := expNeg36_bracket (25 * xL - S0 * P36) (25 * xH - S0 * P36)
  let e49 := expNeg36_bracket (49 * xL - S0 * P36) (49 * xH - S0 * P36)
  let e81 := expNeg36_bracket (81 * xL - S0 * P36) (81 * xH - S0 * P36)
  (4 * loMul36 e32L ((e1.1 + 5 * e25.1 + 9 * e81.1) - (3 * e9.2 + 7 * e49.2 + 1)),
   4 * hiMul36 e32H ((e1.2 + 5 * e25.2 + 9 * e81.2 + 1) - (3 * e9.1 + 7 * e49.1)))

private theorem expNeg36_shift_mul_sound_c4 {S0 k xL xH : ℕ} {x : ℝ}
    (hk1 : 1 ≤ k) (hS0xL : S0 * P36 ≤ xL)
    (hxL : (xL : ℝ) / (P36 : ℝ) ≤ x) (hxH : x ≤ (xH : ℝ) / (P36 : ℝ)) :
    let p := expNeg36_bracket (k * xL - S0 * P36) (k * xH - S0 * P36)
    (p.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-((k : ℝ) * x)) ∧
    Real.exp (S0 : ℝ) * Real.exp (-((k : ℝ) * x)) ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  have hxLH : xL ≤ xH := by exact_mod_cast (div_le_div_iff_of_pos_right P36_posR).mp (hxL.trans hxH)
  have h1 : S0 * P36 ≤ k * xL := hS0xL.trans (Nat.le_mul_of_pos_left xL hk1)
  have h2 : S0 * P36 ≤ k * xH := h1.trans (Nat.mul_le_mul_left k hxLH)
  have heq : Real.exp (S0 : ℝ) * Real.exp (-((k : ℝ) * x)) = Real.exp (-((k : ℝ) * x - (S0 : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  refine expNeg36_bracket_sound ?_ ?_
  · rw [Nat.cast_sub h1, sub_div, Nat.cast_mul, Nat.cast_mul, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']
    linarith [mul_le_mul_of_nonneg_left hxL (Nat.cast_nonneg k)]
  · rw [Nat.cast_sub h2, sub_div, Nat.cast_mul, Nat.cast_mul, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']
    linarith [mul_le_mul_of_nonneg_left hxH (Nat.cast_nonneg k)]

private theorem chi4Phi_pos_all {u : ℝ} (hu : 0 ≤ u) : 0 < chi4Phi u := by
  have h4 := certified_all_nine_heegner_discriminants.2.1
  exact ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1
    (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
    (fun _ ht => chi4_one_add_R_pos_all ht)).1 u (by linarith only [hu])).1

private theorem chi4PhiNode36Shift_combine
    {S0 e32L e32H : ℕ} {ex1 ex9 ex25 ex49 ex81 : ℕ × ℕ} {u x : ℝ}
    (hu0 : 0 ≤ u) (hx_eq : x = (Real.pi / 4) * Real.exp (2 * u)) (hS0_le_x : (S0 : ℝ) ≤ x)
    (he32L : (e32L : ℝ) / (P36 : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * u))
    (he32H : Real.exp ((3 / 2 : ℝ) * u) ≤ (e32H : ℝ) / (P36 : ℝ))
    (hex1 : (ex1.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-x) ∧ Real.exp (S0 : ℝ) * Real.exp (-x) ≤ (ex1.2 : ℝ) / (P36 : ℝ))
    (hex9 : (ex9.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(9 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(9 * x)) ≤ (ex9.2 : ℝ) / (P36 : ℝ))
    (hex25 : (ex25.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(25 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(25 * x)) ≤ (ex25.2 : ℝ) / (P36 : ℝ))
    (hex49 : (ex49.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(49 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(49 * x)) ≤ (ex49.2 : ℝ) / (P36 : ℝ))
    (hex81 : (ex81.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(81 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(81 * x)) ≤ (ex81.2 : ℝ) / (P36 : ℝ)) :
    let posL := ex1.1 + 5 * ex25.1 + 9 * ex81.1
    let posH := ex1.2 + 5 * ex25.2 + 9 * ex81.2 + 1
    let negL := 3 * ex9.1 + 7 * ex49.1
    let negH := 3 * ex9.2 + 7 * ex49.2 + 1
    ((4 * loMul36 e32L (posL - negH) : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * chi4Phi u ∧
    Real.exp (S0 : ℝ) * chi4Phi u ≤ ((4 * hiMul36 e32H (posH - negL) : ℕ) : ℝ) / (P36 : ℝ) := by
  dsimp only
  have hex116 : Real.exp (S0 : ℝ) * Real.exp (-(116 * x)) ≤ (1 : ℝ) / (P36 : ℝ) := by
    rw [← Real.exp_add]
    have hx_ge : (31415 / 10000 : ℝ) / 4 ≤ x := by
      rw [hx_eq]
      have he1 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith only [hu0])
      nlinarith only [Real.pi_gt_d4, he1]
    have h90 : (90 : ℝ) ≤ 116 * x - (S0 : ℝ) := by linarith only [hS0_le_x, hx_ge]
    exact (Real.exp_le_exp.mpr (by linarith only [h90])).trans exp_neg_90_le_inv_P36_c4
  obtain ⟨r, hr_abs, hphi_split⟩ := chi4_inner_series_split36_rel hu0
  have hcx : charXVar 4 u = x := by rw [hx_eq]; unfold charXVar; norm_num
  rw [hcx] at hr_abs hphi_split
  set innerS := Real.exp (S0 : ℝ) * (Real.exp (-x) - 3 * Real.exp (-(9 * x)) +
    5 * Real.exp (-(25 * x)) - 7 * Real.exp (-(49 * x)) + 9 * Real.exp (-(81 * x)) + r)
  have hphi_pos : 0 < chi4Phi u := chi4Phi_pos_all hu0
  have hphi_shift_eq : Real.exp (S0 : ℝ) * chi4Phi u = 4 * Real.exp ((3 / 2 : ℝ) * u) * innerS := by
    rw [hphi_split]; dsimp only [innerS]; ring
  have hinner_nn : 0 ≤ innerS := by
    have h4e : 0 < 4 * Real.exp ((3 / 2 : ℝ) * u) := by positivity
    have hpos : 0 < 4 * Real.exp ((3 / 2 : ℝ) * u) * innerS := hphi_shift_eq ▸ mul_pos (Real.exp_pos _) hphi_pos
    nlinarith only [h4e, hpos]
  have hrS_bd : -((1 : ℝ) / (P36 : ℝ)) ≤ Real.exp (S0 : ℝ) * r ∧ Real.exp (S0 : ℝ) * r ≤ (1 : ℝ) / (P36 : ℝ) :=
    abs_le.mp (by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact (mul_le_mul_of_nonneg_left hr_abs (Real.exp_pos _).le).trans hex116)
  have hinner_expand : innerS = Real.exp (S0 : ℝ) * Real.exp (-x) - 3 * (Real.exp (S0 : ℝ) * Real.exp (-(9 * x))) +
      5 * (Real.exp (S0 : ℝ) * Real.exp (-(25 * x))) - 7 * (Real.exp (S0 : ℝ) * Real.exp (-(49 * x))) +
      9 * (Real.exp (S0 : ℝ) * Real.exp (-(81 * x))) + Real.exp (S0 : ℝ) * r := by
    dsimp only [innerS]; ring
  have hlo_in : (((ex1.1 + 5 * ex25.1 + 9 * ex81.1) - (3 * ex9.2 + 7 * ex49.2 + 1) : ℕ) : ℝ) / (P36 : ℝ) ≤ innerS :=
    nat_sub_div_le36_c4w hinner_nn (by
      rw [hinner_expand]; push_cast; rw [sub_div]; repeat rw [add_div]
      repeat rw [mul_div_assoc]
      linarith only [hex1.1, hex9.2, hex25.1, hex49.2, hex81.1, hrS_bd.1])
  have hhi_in : innerS ≤ (((ex1.2 + 5 * ex25.2 + 9 * ex81.2 + 1) - (3 * ex9.1 + 7 * ex49.1) : ℕ) : ℝ) / (P36 : ℝ) :=
    le_nat_sub_div36_c4w (by
      rw [hinner_expand]; push_cast; rw [sub_div]; repeat rw [add_div]
      repeat rw [mul_div_assoc]
      linarith only [hex1.2, hex9.1, hex25.2, hex49.1, hex81.2, hrS_bd.2])
  have h1 := mul_le_mul_of_nonneg_left (loMul36_mono he32L hlo_in) (by norm_num : (0 : ℝ) ≤ 4)
  have h2 := mul_le_mul_of_nonneg_left (hiMul36_mono (Real.exp_pos _).le hinner_nn he32H hhi_in) (by norm_num : (0 : ℝ) ≤ 4)
  rw [hphi_shift_eq]
  refine ⟨?_, ?_⟩
  · calc ((4 * loMul36 e32L ((ex1.1 + 5 * ex25.1 + 9 * ex81.1) - (3 * ex9.2 + 7 * ex49.2 + 1)) : ℕ) : ℝ) / (P36 : ℝ)
        = 4 * (((loMul36 e32L ((ex1.1 + 5 * ex25.1 + 9 * ex81.1) - (3 * ex9.2 + 7 * ex49.2 + 1)) : ℕ) : ℝ) / (P36 : ℝ)) := by push_cast; ring
      _ ≤ 4 * (Real.exp ((3 / 2 : ℝ) * u) * innerS) := h1
      _ = 4 * Real.exp ((3 / 2 : ℝ) * u) * innerS := by ring
  · calc 4 * Real.exp ((3 / 2 : ℝ) * u) * innerS
        = 4 * (Real.exp ((3 / 2 : ℝ) * u) * innerS) := by ring
      _ ≤ 4 * (((hiMul36 e32H ((ex1.2 + 5 * ex25.2 + 9 * ex81.2 + 1) - (3 * ex9.1 + 7 * ex49.1)) : ℕ) : ℝ) / (P36 : ℝ)) := h2
      _ = ((4 * hiMul36 e32H ((ex1.2 + 5 * ex25.2 + 9 * ex81.2 + 1) - (3 * ex9.1 + 7 * ex49.1)) : ℕ) : ℝ) / (P36 : ℝ) := by push_cast; ring

theorem chi4PhiNode36Shift_sound {S0 eA32L eA32H eA2L eA2H eL eH e128L e128H half_hN i : ℕ} {A : ℝ}
    (ha0 : 0 ≤ A) (hi : 4 * i < 2 ^ 14) (heL_ge : P36 ≤ eL) (he128L_ge : P36 ≤ e128L)
    (hS0_le : S0 * P36 ≤ loMul36 PI4_LO36 eA2L)
    (heA32L : (eA32L : ℝ) / (P36 : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * A))
    (heA32H : Real.exp ((3 / 2 : ℝ) * A) ≤ (eA32H : ℝ) / (P36 : ℝ))
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * A))
    (heA2H : Real.exp (2 * A) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ)))
    (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ))
    (he128L : (e128L : ℝ) / (P36 : ℝ) ≤ (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128)
    (he128H : (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128 ≤ (e128H : ℝ) / (P36 : ℝ)) :
    let u := A + (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    let p := chi4PhiNode36Shift S0 eA32L eA32H eA2L eA2H eL eH e128L e128H i
    (p.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * chi4Phi u ∧
    Real.exp (S0 : ℝ) * chi4Phi u ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  dsimp only; set u := A + (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have he32_eq : Real.exp ((3 / 2 : ℝ) * u) = Real.exp ((3 / 2 : ℝ) * A) * (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ (3 * i) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have he2_eq : Real.exp (2 * u) = Real.exp (2 * A) * (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ (4 * i) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have hi3_le : 3 * i < 2 ^ 14 := by linarith only [hi]
  have he32L : ((loMul36 eA32L (loPow36Split eL e128L (3 * i)) : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * u) :=
    he32_eq ▸ loMul36_mono heA32L (loPow36Split_le hi3_le heL he128L)
  have he32H : Real.exp ((3 / 2 : ℝ) * u) ≤ ((hiMul36 eA32H (hiPow36Split eH e128H (3 * i)) : ℕ) : ℝ) / (P36 : ℝ) :=
    he32_eq ▸ hiMul36_mono (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _) heA32H (hiPow36Split_ge hi3_le (Real.exp_pos _).le heH he128H)
  have he2L : ((loMul36 eA2L (loPow36Split eL e128L (4 * i)) : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * u) :=
    he2_eq ▸ loMul36_mono heA2L (loPow36Split_le hi heL he128L)
  have he2H : Real.exp (2 * u) ≤ ((hiMul36 eA2H (hiPow36Split eH e128H (4 * i)) : ℕ) : ℝ) / (P36 : ℝ) :=
    he2_eq ▸ hiMul36_mono (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _) heA2H (hiPow36Split_ge hi (Real.exp_pos _).le heH he128H)
  set x := (Real.pi / 4) * Real.exp (2 * u)
  set xL := loMul36 PI4_LO36 (loMul36 eA2L (loPow36Split eL e128L (4 * i)))
  set xH := hiMul36 PI4_HI36 (hiMul36 eA2H (hiPow36Split eH e128H (4 * i)))
  have hxL : (xL : ℝ) / (P36 : ℝ) ≤ x := loMul36_mono pi_div_four_bracket36.1 he2L
  have hxH : x ≤ (xH : ℝ) / (P36 : ℝ) := hiMul36_mono (by positivity) (Real.exp_pos _).le pi_div_four_bracket36.2 he2H
  have he2L_ge : eA2L ≤ loMul36 eA2L (loPow36Split eL e128L (4 * i)) := loMul36_ge_left_of_ge_P36_c4 (loPow36Split_ge_P36 heL_ge he128L_ge)
  have hxL_ge : S0 * P36 ≤ xL := hS0_le.trans (Nat.div_le_div_right (Nat.mul_le_mul_left PI4_LO36 he2L_ge))
  have hS0_le_x : (S0 : ℝ) ≤ x := ((le_div_iff₀ P36_posR).mpr (by exact_mod_cast hxL_ge)).trans hxL
  have hex1 := expNeg36_shift_mul_sound_c4 (S0 := S0) (k := 1) le_rfl hxL_ge hxL hxH
  have hex9 := expNeg36_shift_mul_sound_c4 (S0 := S0) (k := 9) (by norm_num) hxL_ge hxL hxH
  have hex25 := expNeg36_shift_mul_sound_c4 (S0 := S0) (k := 25) (by norm_num) hxL_ge hxL hxH
  have hex49 := expNeg36_shift_mul_sound_c4 (S0 := S0) (k := 49) (by norm_num) hxL_ge hxL hxH
  have hex81 := expNeg36_shift_mul_sound_c4 (S0 := S0) (k := 81) (by norm_num) hxL_ge hxL hxH
  norm_num at hex1 hex9 hex25 hex49 hex81
  exact chi4PhiNode36Shift_combine hu0 rfl hS0_le_x he32L he32H hex1 hex9 hex25 hex49 hex81

def chi4BandPacked36Shift (S0 kStart m aN hN cNum cDen eA32L eA32H eA2L eA2H eL eH e128L e128H i : ℕ) : List ℕ :=
  let uN := aN + i * hN
  let phi := chi4PhiNode36Shift S0 eA32L eA32H eA2L eA2H eL eH e128L e128H i
  let wLo := (cDen * uN) / cNum; let wHi := ceilDiv (cDen * uN) cNum
  powMulListLo36 (loSq36 wLo) phi.1 m (loPow36 8 wLo (2 * kStart)) ++
    powMulListHi36 (hiSq36 wHi) phi.2 m (hiPow36 8 wHi (2 * kStart))

private theorem powMulListLo36_len_c4w (w2Lo phiLo : ℕ) : ∀ (m pLo : ℕ), (powMulListLo36 w2Lo phiLo m pLo).length = m
  | 0, _ => rfl
  | m + 1, pLo => by simp [powMulListLo36, powMulListLo36_len_c4w w2Lo phiLo m]

private theorem powMulListLo36_sound_c4w {w2Lo phiLo : ℕ} {w2 phi : ℝ}
    (hw2 : (w2Lo : ℝ) / (P36 : ℝ) ≤ w2) (hphi : (phiLo : ℝ) / (P36 : ℝ) ≤ phi) :
    ∀ (m r pLo : ℕ) {p : ℝ}, r < m → (pLo : ℝ) / (P36 : ℝ) ≤ p →
      (((powMulListLo36 w2Lo phiLo m pLo).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤ p * w2 ^ r * phi
  | 0, _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pLo, p, _, hp => by simp only [powMulListLo36, List.getD_cons_zero, pow_zero, mul_one]; exact loMul36_mono hp hphi
  | m + 1, r + 1, pLo, p, hr, hp => by
      simp only [powMulListLo36, List.getD_cons_succ]
      exact (powMulListLo36_sound_c4w hw2 hphi m r (loMul36 pLo w2Lo) (Nat.lt_of_succ_lt_succ hr) (loMul36_mono hp hw2)).trans_eq
        (by rw [pow_succ']; ring)

private theorem powMulListHi36_sound_c4w {w2Hi phiHi : ℕ} {w2 phi : ℝ} (hw20 : 0 ≤ w2) (hphi0 : 0 ≤ phi)
    (hw2 : w2 ≤ (w2Hi : ℝ) / (P36 : ℝ)) (hphi : phi ≤ (phiHi : ℝ) / (P36 : ℝ)) :
    ∀ (m r pHi : ℕ) {p : ℝ}, r < m → 0 ≤ p → p ≤ (pHi : ℝ) / (P36 : ℝ) →
      p * w2 ^ r * phi ≤ (((powMulListHi36 w2Hi phiHi m pHi).getD r 0 : ℕ) : ℝ) / (P36 : ℝ)
  | 0, _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pHi, p, _, hp0, hp => by simp only [powMulListHi36, List.getD_cons_zero, pow_zero, mul_one]; exact hiMul36_mono hp0 hphi0 hp hphi
  | m + 1, r + 1, pHi, p, hr, hp0, hp => by
      simp only [powMulListHi36, List.getD_cons_succ]
      have h1 := powMulListHi36_sound_c4w hw20 hphi0 hw2 hphi m r (hiMul36 pHi w2Hi) (Nat.lt_of_succ_lt_succ hr)
        (mul_nonneg hp0 hw20) (hiMul36_mono hp0 hw20 hp hw2)
      exact (show p * w2 ^ (r + 1) * phi = (p * w2) * w2 ^ r * phi by rw [pow_succ']; ring) ▸ h1

theorem chi4_band_packed_simpson_bracket36_shift
    {S0 kStart m N fuel aN half_hN cNum cDen eA32L eA32H eA2L eA2H eL eH e128L e128H r : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hfuel : 2 * N + 1 ≤ 2 ^ fuel) (h8N : 8 * N < 2 ^ 14)
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hk256 : 2 * kStart < 256) (hr : r < m)
    (heL_ge : P36 ≤ eL) (he128L_ge : P36 ≤ e128L) (hS0_le : S0 * P36 ≤ loMul36 PI4_LO36 eA2L)
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hh : (B - A) / (2 * (N : ℝ)) = ((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    (heA32L : (eA32L : ℝ) / (P36 : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * A)) (heA32H : Real.exp ((3 / 2 : ℝ) * A) ≤ (eA32H : ℝ) / (P36 : ℝ))
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * A)) (heA2H : Real.exp (2 * A) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ))) (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ))
    (he128L : (e128L : ℝ) / (P36 : ℝ) ≤ (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128)
    (he128H : (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128 ≤ (e128H : ℝ) / (P36 : ℝ)) :
    let hN := 2 * half_hN; let c : ℝ := (cNum : ℝ) / (cDen : ℝ); let k := kStart + r
    let sv := simpRangeVecSum N (chi4BandPacked36Shift S0 kStart m aN hN cNum cDen eA32L eA32H eA2L eA2H eL eH e128L e128H) fuel 0 (2 * N + 1)
    let sLo := (sv.getD r 0 * hN) / (3 * P36)
    let sHi := (sv.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
    (sLo : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N ∧
    Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N ≤ (sHi : ℝ) / (P36 : ℝ) := by
  dsimp only
  set hN := 2 * half_hN; set g := chi4BandPacked36Shift S0 kStart m aN hN cNum cDen eA32L eA32H eA2L eA2H eL eH e128L e128H
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ); have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hphi_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.exp (S0 : ℝ) * chi4Phi u := fun u hu => mul_nonneg (Real.exp_pos _).le (chi4Phi_pos_all hu).le
  have hpts : ∀ i ≤ 2 * N,
      (((g i).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤
        ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * chi4Phi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ)))) ∧
      ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * chi4Phi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ)))) ≤
        ((((g i).drop m).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) := fun i hi => by
    set uN := aN + i * hN; set u := A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))
    have hu_eq : u = (uN : ℝ) / (P36 : ℝ) := by dsimp only [u, uN]; rw [hA]; push_cast; ring
    have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
    have hphi := chi4PhiNode36Shift_sound hA0 (by linarith only [hi, h8N] : 4 * i < 2 ^ 14) heL_ge he128L_ge hS0_le heA32L heA32H heA2L heA2H heL heH he128L he128H
    have hw_eq : u / c = ((cDen * uN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
      rw [hu_eq]; dsimp only [c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
    have hwLo : (((cDen * uN) / cNum : ℕ) : ℝ) / (P36 : ℝ) ≤ u / c := by
      rw [hw_eq, div_le_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact floorDiv_le_real _ _ hcNum
    have hwHi : u / c ≤ ((ceilDiv (cDen * uN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hw_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact le_ceilDiv_real hcNum
    have hw0 : 0 ≤ u / c := div_nonneg hu0 hc_pos.le
    have hw2Lo : ((loSq36 ((cDen * uN) / cNum) : ℕ) : ℝ) / (P36 : ℝ) ≤ (u / c) ^ 2 := by rw [loSq36_eq, sq]; exact loMul36_mono hwLo hwLo
    have hw2Hi : (u / c) ^ 2 ≤ ((hiSq36 (ceilDiv (cDen * uN) cNum) : ℕ) : ℝ) / (P36 : ℝ) := by rw [hiSq36_eq, sq]; exact hiMul36_mono hw0 hw0 hwHi hwHi
    have hp0Lo := loPow36_le 8 ((cDen * uN) / cNum) (2 * kStart) (by norm_num; linarith) hwLo
    have hp0Hi := hiPow36_ge 8 (ceilDiv (cDen * uN) cNum) (2 * kStart) (by norm_num; linarith) hw0 hwHi
    have hpow_split : (u / c) ^ (2 * (kStart + r)) = (u / c) ^ (2 * kStart) * ((u / c) ^ 2) ^ r := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hlen := powMulListLo36_len_c4w (loSq36 ((cDen * uN) / cNum)) (chi4PhiNode36Shift S0 eA32L eA32H eA2L eA2H eL eH e128L e128H i).1 m
      (loPow36 8 ((cDen * uN) / cNum) (2 * kStart))
    dsimp only [g, chi4BandPacked36Shift]; rw [hpow_split]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hr), ← List.getD_eq_getElem?_getD]
      exact powMulListLo36_sound_c4w hw2Lo hphi.1 m r _ hr hp0Lo
    · rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _),
        hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact powMulListHi36_sound_c4w (sq_nonneg _) (hphi_nn u hu0) hw2Hi hphi.2 m r _ hr (pow_nonneg hw0 _) hp0Hi
  have hbr := compositeSimpsonAB_bracket36 (f := fun u => (u / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * chi4Phi u))
    hN1 hfuel hh g (fun i => (g i).drop m) hpts
  dsimp only at hbr
  have hdrop_eq : (simpRangeVecSum N (fun i => (g i).drop m) fuel 0 (2 * N + 1)).getD r 0 =
      (simpRangeVecSum N g fuel 0 (2 * N + 1)).getD (m + r) 0 := by
    rw [simpRangeVecSum_getD, simpRangeVecSum_getD]; congr 1; ext i; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hsimp_pull : compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * chi4Phi u)) A B N =
      Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * chi4Phi u) A B N := by
    unfold compositeSimpsonAB compositeSimpson; dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdrop_eq, hsimp_pull] at hbr; exact hbr

-- ============================================================================
-- SECTION 2: `wide512` `e^{S0}`-SHIFTED `M4` SIMPSON ERROR ENGINE (`k ≥ 2`)
-- ============================================================================

private theorem tangentPow36_sound_c4w {pwr lamLo36 : ℕ} {lam : ℝ}
    (hpwr : pwr < 256) (hlam_pos : 0 < lamLo36) (hlam : (lamLo36 : ℝ) / (P36 : ℝ) ≤ lam) :
    ((pwr : ℝ) / (lam * (2718 / 1000 : ℝ))) ^ pwr ≤ ((tangentPow36 pwr lamLo36 : ℕ) : ℝ) / (P36 : ℝ) := by
  unfold tangentPow36
  by_cases hp0 : pwr = 0
  · subst hp0; simp [div_self P36_posR.ne']
  · have hpb : (pwr == 0) = false := beq_false_of_ne hp0
    simp only [hpb, Bool.false_eq_true, ↓reduceIte]
    have hlamR : (0 : ℝ) < (lamLo36 : ℝ) := Nat.cast_pos.mpr hlam_pos
    have hbase : (pwr : ℝ) / (lam * (2718 / 1000 : ℝ)) ≤
        ((ceilDiv (1000 * pwr * P36 * P36) (2718 * lamLo36) : ℕ) : ℝ) / (P36 : ℝ) := by
      have hc := le_ceilDiv_real (a := 1000 * pwr * P36 * P36) (b := 2718 * lamLo36) (Nat.mul_pos (by norm_num) hlam_pos)
      have h1 : (pwr : ℝ) / (lam * (2718 / 1000 : ℝ)) ≤ (pwr : ℝ) / (((lamLo36 : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (div_pos hlamR P36_posR) (by norm_num))
          (mul_le_mul_of_nonneg_right hlam (by norm_num))
      have h2 : (pwr : ℝ) / (((lamLo36 : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ)) =
          ((1000 * pwr * P36 * P36 : ℕ) : ℝ) / ((2718 * lamLo36 : ℕ) : ℝ) / (P36 : ℝ) := by
        push_cast; field_simp [hlamR.ne', P36_posR.ne']
      exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right hc P36_posR.le))
    have hlam_posR : 0 < lam := lt_of_lt_of_le (div_pos hlamR P36_posR) hlam
    exact hiPow36_ge 8 _ _ ((show (2 : ℕ) ^ 8 = 256 from rfl) ▸ hpwr) (by positivity) hbase

def chi4ScaledM4Check36Wide (S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ) : Bool :=
  let twoA := 2 * loMul36 PI4_LO36 e2Lo
  let expoHi := hiMul36 PI4_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + S0 * P36
  let lamT := 10 * loMul36 PI4_LO36 e2tLo
  let tailExpoHi := 5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2tHi) + S0 * P36
  Nat.ble 2 k && Nat.blt 0 cNum && Nat.blt 0 cDen && Nat.blt (2 * k) 256 &&
    Nat.ble (P36 / 2) u0N && Nat.ble u0N (3 * P36) &&
    Nat.ble (P36 / 2) utN && Nat.ble utN (3 * P36) &&
    Nat.blt ((19 * P36) / 2) twoA && Nat.ble expoHi (512 * P36) &&
    Nat.blt 0 lamT && Nat.ble tailExpoHi (512 * P36)

def chi4ScaledM4Hi36Wide (S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ) : ℕ :=
  let twoA := 2 * loMul36 PI4_LO36 e2Lo
  let lam0 := twoA - (3 * P36) / 2; let lam1 := twoA - (7 * P36) / 2; let lam2 := twoA - (11 * P36) / 2
  let lam3 := twoA - (15 * P36) / 2; let lam4 := twoA - (19 * P36) / 2
  let expoHi := hiMul36 PI4_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + S0 * P36
  let prefMain := hiSq36 (hiSq36 (expPos36_any 0 (ceilDiv expoHi 4)).2)
  let lamT := 10 * loMul36 PI4_LO36 e2tLo
  let tailExpoHi := 5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2tHi) + S0 * P36
  let prefTail := hiSq36 (hiSq36 (expPos36_any 0 (ceilDiv tailExpoHi 4)).2)
  let pi1 := PI4_HI36; let pi2 := hiSq36 pi1; let pi3 := hiMul36 pi2 pi1; let pi4 := hiSq36 pi2
  let f0 := fun p => hiMul36 prefMain (4 * tangentPow36 p lam0) + hiMul36 prefTail (tangentPow36 p lamT)
  let f1 := fun p => hiMul36 prefMain (6 * tangentPow36 p lam0 + 8 * hiMul36 pi1 (tangentPow36 p lam1)) + hiMul36 prefTail (10 * tangentPow36 p lamT)
  let f2 := fun p => hiMul36 prefMain (9 * tangentPow36 p lam0 + 40 * hiMul36 pi1 (tangentPow36 p lam1) + 16 * hiMul36 pi2 (tangentPow36 p lam2)) + hiMul36 prefTail (220 * tangentPow36 p lamT)
  let f3 := fun p => hiMul36 prefMain (ceilDiv (27 * tangentPow36 p lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 p lam1) + 168 * hiMul36 pi2 (tangentPow36 p lam2) + 32 * hiMul36 pi3 (tangentPow36 p lam3)) + hiMul36 prefTail (6500 * tangentPow36 p lamT)
  let f4 := fun p => hiMul36 prefMain (ceilDiv (81 * tangentPow36 p lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 p lam1) + 1240 * hiMul36 pi2 (tangentPow36 p lam2) + 576 * hiMul36 pi3 (tangentPow36 p lam3) + 64 * hiMul36 pi4 (tangentPow36 p lam4)) + hiMul36 prefTail (260000 * tangentPow36 p lamT)
  let m := 2 * k
  let raw := m * (m - 1) * (m - 2) * (m - 3) * f0 (m - 4) + 4 * m * (m - 1) * (m - 2) * f1 (m - 3) + 6 * m * (m - 1) * f2 (m - 2) + 4 * m * f3 (m - 1) + f4 m
  ceilDiv (raw * cDen ^ m) (cNum ^ m)

private theorem exp_quad_cap512_ge {E : ℝ} {eHi : ℕ} (hE_nn : 0 ≤ E) (heCap : eHi ≤ 512 * P36)
    (hE_le : E ≤ (eHi : ℝ) / (P36 : ℝ)) :
    Real.exp E ≤ ((hiSq36 (hiSq36 (expPos36_any 0 (ceilDiv eHi 4)).2) : ℕ) : ℝ) / (P36 : ℝ) := by
  have hq_cap : ceilDiv eHi 4 ≤ 128 * P36 := by
    unfold ceilDiv
    calc (eHi + 3) / 4 ≤ (512 * P36 + 3) / 4 := Nat.div_le_div_right (Nat.add_le_add_right heCap 3)
      _ = (3 + 4 * (128 * P36)) / 4 := by rw [Nat.add_comm, show 512 * P36 = 4 * (128 * P36) by ring]
      _ = 3 / 4 + 128 * P36 := Nat.add_mul_div_left 3 (128 * P36) (by norm_num)
      _ = 128 * P36 := by simp only [Nat.reduceDiv, zero_add]
  have hE4_le : E / 4 ≤ ((ceilDiv eHi 4 : ℕ) : ℝ) / (P36 : ℝ) := by
    have hcd := le_ceilDiv_real (a := eHi) (b := 4) (by norm_num)
    calc E / 4 ≤ ((eHi : ℝ) / (P36 : ℝ)) / 4 := div_le_div_of_nonneg_right hE_le (by norm_num)
      _ = ((eHi : ℝ) / 4) / (P36 : ℝ) := by ring
      _ ≤ ((ceilDiv eHi 4 : ℕ) : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le
  set qM := (expPos36_any 0 (ceilDiv eHi 4)).2
  have hqM := (expPos36_any_sound (x := E / 4) hq_cap (by rw [Nat.cast_zero, zero_div]; linarith only [hE_nn]) hE4_le).2.2
  have hq2 : (Real.exp (E / 4)) ^ 2 ≤ ((hiSq36 qM : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hiSq36_eq, sq]; exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le hqM hqM
  have hq4 : (Real.exp (E / 4)) ^ 4 ≤ ((hiSq36 (hiSq36 qM) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact hiMul36_mono (by positivity) (by positivity) hq2 hq2
  have hE_eq : Real.exp E = (Real.exp (E / 4)) ^ 4 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hE_eq]; exact hq4

theorem chi4_scaled_M4_simpson_err_sound_wide {S0 k N aN bN hN cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hchk : chi4ScaledM4Check36Wide S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi = true)
    (he2_eq : expPos36_any (2 * u0N) (2 * u0N) = (e2Lo, e2Hi))
    (he2t_eq : expPos36_any (2 * utN) (2 * utN) = (e2tLo, e2tHi))
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hB : B = (bN : ℝ) / (P36 : ℝ)) (hABn : aN ≤ bN)
    (hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ)) :
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    Real.exp (S0 : ℝ) * |(∫ u in A..B, (u / c) ^ (2 * k) * chi4Phi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N| ≤
      (chi4ErrSimpHi36 (chi4ScaledM4Hi36Wide S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi) (bN - aN) hN : ℝ) / (P36 : ℝ) := by
  dsimp only
  unfold chi4ScaledM4Check36Wide at hchk; dsimp only at hchk
  obtain ⟨hchk, htailE_b⟩ := bool_and_split hchk; obtain ⟨hchk, hlamT_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hexpo_b⟩ := bool_and_split hchk; obtain ⟨hchk, htwoA_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hut_hi_b⟩ := bool_and_split hchk; obtain ⟨hchk, hut_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0_hi_b⟩ := bool_and_split hchk; obtain ⟨hchk, hu0_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hk256_b⟩ := bool_and_split hchk; obtain ⟨hchk, hcDen_b⟩ := bool_and_split hchk
  obtain ⟨hk2_b, hcNum_b⟩ := bool_and_split hchk
  have hk2 : 2 ≤ k := Nat.le_of_ble_eq_true hk2_b; have hcNum : 0 < cNum := Nat.le_of_ble_eq_true hcNum_b
  have hcDen : 0 < cDen := Nat.le_of_ble_eq_true hcDen_b; have hk256 : 2 * k < 256 := Nat.le_of_ble_eq_true hk256_b
  have hu0_lo : P36 / 2 ≤ u0N := Nat.le_of_ble_eq_true hu0_lo_b; have hu0_hi : u0N ≤ 3 * P36 := Nat.le_of_ble_eq_true hu0_hi_b
  have hut_lo : P36 / 2 ≤ utN := Nat.le_of_ble_eq_true hut_lo_b; have hut_hi : utN ≤ 3 * P36 := Nat.le_of_ble_eq_true hut_hi_b
  have htwoA_gt : (19 * P36) / 2 < 2 * loMul36 PI4_LO36 e2Lo := Nat.le_of_ble_eq_true htwoA_b
  have hexpo_le : hiMul36 PI4_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + S0 * P36 ≤ 512 * P36 := Nat.le_of_ble_eq_true hexpo_b
  have hlamT_pos : 0 < 10 * loMul36 PI4_LO36 e2tLo := Nat.le_of_ble_eq_true hlamT_b
  have htailE_le : 5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2tHi) + S0 * P36 ≤ 512 * P36 := Nat.le_of_ble_eq_true htailE_b
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have h2u0_ge : P36 ≤ 2 * u0N := by linarith
  have h2ut_ge : P36 ≤ 2 * utN := by linarith
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ); have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAB : A ≤ B := by rw [hA, hB]; exact div_le_div_of_nonneg_right (by exact_mod_cast hABn) P36_posR.le
  set u0 : ℝ := (u0N : ℝ) / (P36 : ℝ); set ut : ℝ := (utN : ℝ) / (P36 : ℝ)
  have h2u0_eq : ((2 * u0N : ℕ) : ℝ) / (P36 : ℝ) = 2 * u0 := by dsimp only [u0]; push_cast; ring
  have he2 := expPos36_any_sound (x := 2 * u0) (by linarith : 2 * u0N ≤ 128 * P36) h2u0_eq.le h2u0_eq.ge; rw [he2_eq] at he2
  have h2ut_eq : ((2 * utN : ℕ) : ℝ) / (P36 : ℝ) = 2 * ut := by dsimp only [ut]; push_cast; ring
  have he2t := expPos36_any_sound (x := 2 * ut) (by linarith : 2 * utN ≤ 128 * P36) h2ut_eq.le h2ut_eq.ge; rw [he2t_eq] at he2t
  set twoA := 2 * loMul36 PI4_LO36 e2Lo
  have htwoA_le : (twoA : ℝ) / (P36 : ℝ) ≤ 2 * (Real.pi / 4) * ((e2Lo : ℝ) / (P36 : ℝ)) := by
    dsimp only [twoA]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (loMul36_mono pi_div_four_bracket36.1 le_rfl) (by norm_num)
  set expoHi := hiMul36 PI4_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + S0 * P36
  set prefMain := hiSq36 (hiSq36 (expPos36_any 0 (ceilDiv expoHi 4)).2)
  have hprefMain_ge : Real.exp (S0 : ℝ) * Real.exp (-((Real.pi / 4) * Real.exp (2 * u0) * (1 - 2 * u0))) ≤ (prefMain : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * u0 - 1 = ((2 * u0N - P36 : ℕ) : ℝ) / (P36 : ℝ) := by rw [Nat.cast_sub h2u0_ge, sub_div, div_self P36_posR.ne', h2u0_eq]
    have hm1 := hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2.2.2
    have hexp_le := hiMul36_mono (by positivity) (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_div_four_bracket36.2 hm1
    set E := (Real.pi / 4) * ((2 * u0 - 1) * Real.exp (2 * u0)) + (S0 : ℝ)
    have hE_nn : 0 ≤ E := add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le)) (Nat.cast_nonneg S0)
    have hE_le : E ≤ (expoHi : ℝ) / (P36 : ℝ) := by dsimp only [E, expoHi]; rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hexp_le]
    rw [show Real.exp (S0 : ℝ) * Real.exp (-((Real.pi / 4) * Real.exp (2 * u0) * (1 - 2 * u0))) = Real.exp E by rw [← Real.exp_add]; congr 1; dsimp only [E]; ring]
    exact exp_quad_cap512_ge hE_nn hexpo_le hE_le
  set lamT := 10 * loMul36 PI4_LO36 e2tLo
  have hlamT_le : (lamT : ℝ) / (P36 : ℝ) ≤ 2 * (5 * (Real.pi / 4)) * ((e2tLo : ℝ) / (P36 : ℝ)) - 0 := by
    dsimp only [lamT]; push_cast; rw [mul_div_assoc, sub_zero]; linarith [loMul36_mono pi_div_four_bracket36.1 (le_rfl : (e2tLo : ℝ) / (P36 : ℝ) ≤ (e2tLo : ℝ) / (P36 : ℝ))]
  set tailExpoHi := 5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2tHi) + S0 * P36
  set prefTail := hiSq36 (hiSq36 (expPos36_any 0 (ceilDiv tailExpoHi 4)).2)
  have hprefTail_ge : Real.exp (S0 : ℝ) * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * ut) * (1 - 2 * ut))) ≤ (prefTail : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * ut - 1 = ((2 * utN - P36 : ℕ) : ℝ) / (P36 : ℝ) := by rw [Nat.cast_sub h2ut_ge, sub_div, div_self P36_posR.ne', h2ut_eq]
    have hm1 := hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2t.2.2
    have hexp_le := hiMul36_mono (by positivity) (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_div_four_bracket36.2 hm1
    set Et := 5 * ((Real.pi / 4) * ((2 * ut - 1) * Real.exp (2 * ut))) + (S0 : ℝ)
    have hEt_nn : 0 ≤ Et := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le))) (Nat.cast_nonneg S0)
    have hEt_le : Et ≤ (tailExpoHi : ℝ) / (P36 : ℝ) := by dsimp only [Et, tailExpoHi]; push_cast; rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hexp_le]
    rw [show Real.exp (S0 : ℝ) * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * ut) * (1 - 2 * ut))) = Real.exp Et by rw [← Real.exp_add]; congr 1; dsimp only [Et]; ring]
    exact exp_quad_cap512_ge hEt_nn htailE_le hEt_le
  have hmain_term : ∀ (p cB : ℕ), p < 256 → cB ≤ 19 → ∀ u : ℝ, 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - (Real.pi / 4) * Real.exp (2 * u))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ)) := fun p cB hp hcB u hu => by
    have hcBP : (cB * P36) / 2 ≤ (19 * P36) / 2 := Nat.div_le_div_right (Nat.mul_le_mul_right P36 hcB)
    have hlam_pos : 0 < twoA - (cB * P36) / 2 := Nat.sub_pos_of_lt (lt_of_le_of_lt hcBP htwoA_gt)
    have hlam_le : ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ 2 * (Real.pi / 4) * ((e2Lo : ℝ) / (P36 : ℝ)) - (cB : ℝ) / 2 := by
      have hdiv2 : (((cB * P36) / 2 : ℕ) : ℝ) = (cB : ℝ) / 2 * (P36 : ℝ) := by
        have h2 : 2 * (cB * (P36 / 2)) = cB * P36 := by calc 2 * (cB * (P36 / 2)) = cB * (2 * (P36 / 2)) := by ring
          _ = cB * P36 := by rw [hP36_2]
        have hP2 : ((P36 / 2 : ℕ) : ℝ) = (P36 : ℝ) / 2 := by
          have : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith only [hP36_2])
          linarith only [this]
        rw [show (cB * P36) / 2 = cB * (P36 / 2) by rw [← h2, Nat.mul_div_cancel_left _ (by norm_num)], Nat.cast_mul, hP2]; ring
      rw [Nat.cast_sub (hcBP.trans htwoA_gt.le), sub_div, hdiv2, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [htwoA_le]
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := (cB : ℝ) / 2) (α := Real.pi / 4)
      (u0 := u0) (e2Lo := (e2Lo : ℝ) / (P36 : ℝ)) (lam := ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ))
      (pref := Real.exp (-((Real.pi / 4) * Real.exp (2 * u0) * (1 - 2 * u0)))) (by positivity)
      (div_pos (Nat.cast_pos.mpr hlam_pos) P36_posR) he2.2.1 hlam_le le_rfl hu
    calc Real.exp (S0 : ℝ) * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - (Real.pi / 4) * Real.exp (2 * u)))
        ≤ (Real.exp (S0 : ℝ) * Real.exp (-((Real.pi / 4) * Real.exp (2 * u0) * (1 - 2 * u0)))) *
            ((p : ℝ) / (((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) ^ p :=
          (mul_le_mul_of_nonneg_left htb (Real.exp_pos (S0 : ℝ)).le).trans_eq (by ring)
      _ ≤ ((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ)) :=
          mul_le_mul hprefMain_ge (tangentPow36_sound_c4w hp hlam_pos le_rfl) (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
  have htail_term : ∀ (p : ℕ), p < 256 → ∀ u : ℝ, 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := fun p hp u hu => by
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := 0) (α := 5 * (Real.pi / 4))
      (u0 := ut) (e2Lo := (e2tLo : ℝ) / (P36 : ℝ)) (lam := (lamT : ℝ) / (P36 : ℝ))
      (pref := Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * ut) * (1 - 2 * ut)))) (by positivity)
      (div_pos (Nat.cast_pos.mpr hlamT_pos) P36_posR) he2t.2.1 hlamT_le le_rfl hu
    simp only [zero_mul, zero_sub] at htb
    calc Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))))
        ≤ (Real.exp (S0 : ℝ) * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * ut) * (1 - 2 * ut)))) *
            ((p : ℝ) / ((lamT : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) ^ p :=
          (mul_le_mul_of_nonneg_left htb (Real.exp_pos (S0 : ℝ)).le).trans_eq (by ring)
      _ ≤ ((prefTail : ℝ) / (P36 : ℝ)) * (((tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) :=
          mul_le_mul hprefTail_ge (tangentPow36_sound_c4w hp hlamT_pos le_rfl) (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
  set pi1 := PI4_HI36; set pi2 := hiSq36 pi1; set pi3 := hiMul36 pi2 pi1; set pi4 := hiSq36 pi2
  have hpi1 : Real.pi / 4 ≤ (pi1 : ℝ) / (P36 : ℝ) := pi_div_four_bracket36.2
  have hpi2 : (Real.pi / 4) ^ 2 ≤ (pi2 : ℝ) / (P36 : ℝ) := by dsimp only [pi2]; rw [hiSq36_eq, sq]; exact hiMul36_mono (by positivity) (by positivity) hpi1 hpi1
  have hpi3 : (Real.pi / 4) ^ 3 ≤ (pi3 : ℝ) / (P36 : ℝ) := by dsimp only [pi3]; rw [pow_succ]; exact hiMul36_mono (by positivity) (by positivity) hpi2 hpi1
  have hpi4 : (Real.pi / 4) ^ 4 ≤ (pi4 : ℝ) / (P36 : ℝ) := by dsimp only [pi4]; rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hpi2 hpi2
  set lam0 := twoA - (3 * P36) / 2; set lam1 := twoA - (7 * P36) / 2; set lam2 := twoA - (11 * P36) / 2
  set lam3 := twoA - (15 * P36) / 2; set lam4 := twoA - (19 * P36) / 2
  have hterm_pi : ∀ {p cB piN d : ℕ} {u : ℝ}, p < 256 → cB ≤ 19 → 0 ≤ u → (Real.pi / 4) ^ d ≤ (piN : ℝ) / (P36 : ℝ) →
      (Real.pi / 4) ^ d * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - (Real.pi / 4) * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((hiMul36 piN (tangentPow36 p (twoA - (cB * P36) / 2)) : ℕ) : ℝ) / (P36 : ℝ)) := by
    intro p cB piN d u hp hcB hu hpid
    have h1 := mul_le_mul hpid (hmain_term p cB hp hcB u hu) (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
    have h2 : ((piN : ℝ) / (P36 : ℝ)) * (((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) =
        ((prefMain : ℝ) / (P36 : ℝ)) * (((piN : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_hiMul36 _ _) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  have hcomb : ∀ {a b : ℕ} {x y : ℝ}, x ≤ ((prefMain : ℝ) / (P36 : ℝ)) * ((a : ℝ) / (P36 : ℝ)) →
      y ≤ ((prefTail : ℝ) / (P36 : ℝ)) * ((b : ℝ) / (P36 : ℝ)) →
      x + y ≤ ((hiMul36 prefMain a + hiMul36 prefTail b : ℕ) : ℝ) / (P36 : ℝ) := fun {a b x y} hx hy => by
    rw [Nat.cast_add, add_div]; exact add_le_add (hx.trans (le_hiMul36 prefMain a)) (hy.trans (le_hiMul36 prefTail b))
  have hscale : ∀ (s : ℝ) {x A B : ℝ}, 0 ≤ s → x ≤ A * B → s * x ≤ A * (s * B) := fun s {_ A B} hs hx =>
    (mul_le_mul_of_nonneg_left hx hs).trans_eq (by ring)
  have hdb := chi4_deriv4_exp_envelope
  have hf0_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi4Phi u|) ≤ ((hiMul36 prefMain (4 * tangentPow36 p lam0) + hiMul36 prefTail (tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.1 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have htt := htail_term p hp u hu
    have hmain : 4 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((4 * tangentPow36 p lam0 : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; rw [mul_div_assoc]; exact hscale 4 (by norm_num) ht0
    exact h0.trans ((le_of_eq (by ring)).trans (hcomb hmain htt))
  have hf1_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi4WSeries chi4WP1 u|) ≤ ((hiMul36 prefMain (6 * tangentPow36 p lam0 + 8 * hiMul36 pi1 (tangentPow36 p lam1)) + hiMul36 prefTail (10 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.1 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have ht1 := hterm_pi (d := 1) hp (cB := 7) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have htt := htail_term p hp u hu
    have hmain : 6 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
        8 * ((Real.pi / 4) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((6 * tangentPow36 p lam0 + 8 * hiMul36 pi1 (tangentPow36 p lam1) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; rw [add_div, mul_add, mul_div_assoc, mul_div_assoc]
      exact add_le_add (hscale 6 (by norm_num) ht0) (hscale 8 (by norm_num) ht1)
    have htl : 10 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((10 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 10 (by norm_num) htt
    exact h1.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf2_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi4WSeries chi4WP2 u|) ≤ ((hiMul36 prefMain (9 * tangentPow36 p lam0 + 40 * hiMul36 pi1 (tangentPow36 p lam1) + 16 * hiMul36 pi2 (tangentPow36 p lam2)) + hiMul36 prefTail (220 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.1 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have ht1 := hterm_pi (d := 1) hp (cB := 7) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 11) (by norm_num) hu hpi2; norm_num at ht2
    have htt := htail_term p hp u hu
    have hmain : 9 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
        40 * ((Real.pi / 4) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
        16 * ((Real.pi / 4) ^ 2 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((9 * tangentPow36 p lam0 + 40 * hiMul36 pi1 (tangentPow36 p lam1) + 16 * hiMul36 pi2 (tangentPow36 p lam2) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (hscale 9 (by norm_num) ht0) (hscale 40 (by norm_num) ht1)) (hscale 16 (by norm_num) ht2)
    have htl : 220 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((220 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 220 (by norm_num) htt
    exact h2.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf3_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi4WSeries chi4WP3 u|) ≤ ((hiMul36 prefMain (ceilDiv (27 * tangentPow36 p lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 p lam1) + 168 * hiMul36 pi2 (tangentPow36 p lam2) + 32 * hiMul36 pi3 (tangentPow36 p lam3)) + hiMul36 prefTail (6500 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.1 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have hcd0 : (27 / 2 : ℝ) * ((tangentPow36 p lam0 : ℕ) : ℝ) ≤ ((ceilDiv (27 * tangentPow36 p lam0) 2 : ℕ) : ℝ) := by
      have := le_ceilDiv_real (a := 27 * tangentPow36 p lam0) (b := 2) (by norm_num); push_cast at this; linarith only [this]
    have ht0' : (27 / 2 : ℝ) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((ceilDiv (27 * tangentPow36 p lam0) 2 : ℕ) : ℝ) / (P36 : ℝ)) := by
      have h1 := hscale (27 / 2 : ℝ) (by norm_num) ht0
      have h2 : (27 / 2 : ℝ) * (((tangentPow36 p lam0 : ℕ) : ℝ) / (P36 : ℝ)) ≤ ((ceilDiv (27 * tangentPow36 p lam0) 2 : ℕ) : ℝ) / (P36 : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcd0 P36_posR.le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
    have ht1 := hterm_pi (d := 1) hp (cB := 7) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 11) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 15) (by norm_num) hu hpi3; norm_num at ht3
    have htt := htail_term p hp u hu
    have hmain : (27 / 2 : ℝ) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
        158 * ((Real.pi / 4) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
        168 * ((Real.pi / 4) ^ 2 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
        32 * ((Real.pi / 4) ^ 3 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((ceilDiv (27 * tangentPow36 p lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 p lam1) + 168 * hiMul36 pi2 (tangentPow36 p lam2) + 32 * hiMul36 pi3 (tangentPow36 p lam3) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add ht0' (hscale 158 (by norm_num) ht1)) (hscale 168 (by norm_num) ht2)) (hscale 32 (by norm_num) ht3)
    have htl : 6500 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((6500 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 6500 (by norm_num) htt
    exact h3.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf4_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi4WSeries chi4WP4 u|) ≤ ((hiMul36 prefMain (ceilDiv (81 * tangentPow36 p lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 p lam1) + 1240 * hiMul36 pi2 (tangentPow36 p lam2) + 576 * hiMul36 pi3 (tangentPow36 p lam3) + 64 * hiMul36 pi4 (tangentPow36 p lam4)) + hiMul36 prefTail (260000 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.2 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have hcd0 : (81 / 4 : ℝ) * ((tangentPow36 p lam0 : ℕ) : ℝ) ≤ ((ceilDiv (81 * tangentPow36 p lam0) 4 : ℕ) : ℝ) := by
      have := le_ceilDiv_real (a := 81 * tangentPow36 p lam0) (b := 4) (by norm_num); push_cast at this; linarith only [this]
    have ht0' : (81 / 4 : ℝ) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((ceilDiv (81 * tangentPow36 p lam0) 4 : ℕ) : ℝ) / (P36 : ℝ)) := by
      have h1 := hscale (81 / 4 : ℝ) (by norm_num) ht0
      have h2 : (81 / 4 : ℝ) * (((tangentPow36 p lam0 : ℕ) : ℝ) / (P36 : ℝ)) ≤ ((ceilDiv (81 * tangentPow36 p lam0) 4 : ℕ) : ℝ) / (P36 : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcd0 P36_posR.le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
    have ht1 := hterm_pi (d := 1) hp (cB := 7) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 11) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 15) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp (cB := 19) (by norm_num) hu hpi4; norm_num at ht4
    have htt := htail_term p hp u hu
    have hmain : (81 / 4 : ℝ) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
        580 * ((Real.pi / 4) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
        1240 * ((Real.pi / 4) ^ 2 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
        576 * ((Real.pi / 4) ^ 3 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
        64 * ((Real.pi / 4) ^ 4 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((19 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((ceilDiv (81 * tangentPow36 p lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 p lam1) + 1240 * hiMul36 pi2 (tangentPow36 p lam2) + 576 * hiMul36 pi3 (tangentPow36 p lam3) + 64 * hiMul36 pi4 (tangentPow36 p lam4) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (add_le_add ht0' (hscale 580 (by norm_num) ht1)) (hscale 1240 (by norm_num) ht2)) (hscale 576 (by norm_num) ht3)) (hscale 64 (by norm_num) ht4)
    have htl : 260000 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((260000 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 260000 (by norm_num) htt
    exact h4.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  set M4N := chi4ScaledM4Hi36Wide S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi
  have hraw_to_M4 : ∀ raw : ℕ, M4N = ceilDiv (raw * cDen ^ (2 * k)) (cNum ^ (2 * k)) →
      (raw : ℝ) / (P36 : ℝ) ≤ c ^ (2 * k) * ((M4N : ℝ) / (P36 : ℝ)) := fun raw hM4 => by
    rw [hM4]
    have hcd := le_ceilDiv_real (a := raw * cDen ^ (2 * k)) (b := cNum ^ (2 * k)) (pow_pos hcNum _)
    have heq : (raw : ℝ) / (P36 : ℝ) = c ^ (2 * k) * (((raw * cDen ^ (2 * k) : ℕ) : ℝ) / ((cNum ^ (2 * k) : ℕ) : ℝ) / (P36 : ℝ)) := by
      have hcNumR : (0 : ℝ) < (cNum : ℝ) := Nat.cast_pos.mpr hcNum
      have hcDenR : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
      dsimp only [c]; rw [div_pow]; push_cast
      field_simp [(pow_pos hcNumR (2 * k)).ne', (pow_pos hcDenR (2 * k)).ne', P36_posR.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcd P36_posR.le) (pow_nonneg hc_pos.le _)
  have hsimp_err : |(∫ u in A..B, (u / c) ^ (2 * k) * chi4Phi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N| ≤
      (((M4N : ℝ) / (P36 : ℝ)) / Real.exp (S0 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
    refine scaled_uPow_simpsonAB_error_ge2 (f0 := chi4Phi) (f1 := chi4WSeries chi4WP1)
      (f2 := chi4WSeries chi4WP2) (f3 := chi4WSeries chi4WP3) (f4 := chi4WSeries chi4WP4)
      hc_pos hA0 hAB hN1 hk2 (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u)
      fun u hu => ?_
    have hu0 : 0 ≤ u := hA0.trans hu.1
    set m := 2 * k
    have h0 := hf0_bd (m - 4) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
    have h1 := hf1_bd (m - 3) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
    have h2 := hf2_bd (m - 2) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
    have h3 := hf3_bd (m - 1) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
    have h4 := hf4_bd m u hk256 hu0
    set F0 := hiMul36 prefMain (4 * tangentPow36 (m - 4) lam0) + hiMul36 prefTail (tangentPow36 (m - 4) lamT)
    set F1 := hiMul36 prefMain (6 * tangentPow36 (m - 3) lam0 + 8 * hiMul36 pi1 (tangentPow36 (m - 3) lam1)) + hiMul36 prefTail (10 * tangentPow36 (m - 3) lamT)
    set F2 := hiMul36 prefMain (9 * tangentPow36 (m - 2) lam0 + 40 * hiMul36 pi1 (tangentPow36 (m - 2) lam1) + 16 * hiMul36 pi2 (tangentPow36 (m - 2) lam2)) + hiMul36 prefTail (220 * tangentPow36 (m - 2) lamT)
    set F3 := hiMul36 prefMain (ceilDiv (27 * tangentPow36 (m - 1) lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 (m - 1) lam1) + 168 * hiMul36 pi2 (tangentPow36 (m - 1) lam2) + 32 * hiMul36 pi3 (tangentPow36 (m - 1) lam3)) + hiMul36 prefTail (6500 * tangentPow36 (m - 1) lamT)
    set F4 := hiMul36 prefMain (ceilDiv (81 * tangentPow36 m lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 m lam1) + 1240 * hiMul36 pi2 (tangentPow36 m lam2) + 576 * hiMul36 pi3 (tangentPow36 m lam3) + 64 * hiMul36 pi4 (tangentPow36 m lam4)) + hiMul36 prefTail (260000 * tangentPow36 m lamT)
    set raw := m * (m - 1) * (m - 2) * (m - 3) * F0 + 4 * m * (m - 1) * (m - 2) * F1 + 6 * m * (m - 1) * F2 + 4 * m * F3 + F4
    have hsum : Real.exp (S0 : ℝ) * (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi4Phi u| +
        4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi4WSeries chi4WP1 u| +
        6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi4WSeries chi4WP2 u| +
        4 * (m : ℝ) * u ^ (m - 1) * |chi4WSeries chi4WP3 u| + u ^ m * |chi4WSeries chi4WP4 u|) ≤ (raw : ℝ) / (P36 : ℝ) := by
      have ht0 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (m * (m - 1) * (m - 2) * (m - 3)))
      have ht1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) by positivity)
      have ht2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * ((m * (m - 1) : ℕ) : ℝ) by positivity)
      have ht3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * (m : ℝ) by positivity)
      dsimp only [raw]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div, add_div]
      have heq0 : ((m * (m - 1) * (m - 2) * (m - 3) * F0 : ℕ) : ℝ) / (P36 : ℝ) =
          ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * ((F0 : ℝ) / (P36 : ℝ)) := by rw [Nat.cast_mul, mul_div_assoc]
      have heq1 : ((4 * m * (m - 1) * (m - 2) * F1 : ℕ) : ℝ) / (P36 : ℝ) =
          (4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ)) * ((F1 : ℝ) / (P36 : ℝ)) := by push_cast; ring
      have heq2 : ((6 * m * (m - 1) * F2 : ℕ) : ℝ) / (P36 : ℝ) =
          (6 * ((m * (m - 1) : ℕ) : ℝ)) * ((F2 : ℝ) / (P36 : ℝ)) := by push_cast; ring
      have heq3 : ((4 * m * F3 : ℕ) : ℝ) / (P36 : ℝ) =
          (4 * (m : ℝ)) * ((F3 : ℝ) / (P36 : ℝ)) := by push_cast; ring
      rw [heq0, heq1, heq2, heq3]
      have hLHS : Real.exp (S0 : ℝ) * (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi4Phi u| +
          4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi4WSeries chi4WP1 u| +
          6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi4WSeries chi4WP2 u| +
          4 * (m : ℝ) * u ^ (m - 1) * |chi4WSeries chi4WP3 u| + u ^ m * |chi4WSeries chi4WP4 u|) =
          ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * (Real.exp (S0 : ℝ) * (u ^ (m - 4) * |chi4Phi u|)) +
          (4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ)) * (Real.exp (S0 : ℝ) * (u ^ (m - 3) * |chi4WSeries chi4WP1 u|)) +
          (6 * ((m * (m - 1) : ℕ) : ℝ)) * (Real.exp (S0 : ℝ) * (u ^ (m - 2) * |chi4WSeries chi4WP2 u|)) +
          (4 * (m : ℝ)) * (Real.exp (S0 : ℝ) * (u ^ (m - 1) * |chi4WSeries chi4WP3 u|)) +
          Real.exp (S0 : ℝ) * (u ^ m * |chi4WSeries chi4WP4 u|) := by ring
      rw [hLHS]; exact add_le_add (add_le_add (add_le_add (add_le_add ht0 ht1) ht2) ht3) h4
    have hM4 := hraw_to_M4 raw (by dsimp only [M4N]; unfold chi4ScaledM4Hi36Wide; rfl)
    have hcomb2 : Real.exp (S0 : ℝ) * (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi4Phi u| +
        4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi4WSeries chi4WP1 u| +
        6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi4WSeries chi4WP2 u| +
        4 * (m : ℝ) * u ^ (m - 1) * |chi4WSeries chi4WP3 u| + u ^ m * |chi4WSeries chi4WP4 u|) ≤
        c ^ (2 * k) * ((M4N : ℝ) / (P36 : ℝ)) := hsum.trans hM4
    have heS_pos : 0 < Real.exp (S0 : ℝ) := Real.exp_pos _
    dsimp only
    exact le_of_mul_le_mul_left (by
      calc Real.exp (S0 : ℝ) * (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi4Phi u| +
              4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi4WSeries chi4WP1 u| +
              6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi4WSeries chi4WP2 u| +
              4 * (m : ℝ) * u ^ (m - 1) * |chi4WSeries chi4WP3 u| + u ^ m * |chi4WSeries chi4WP4 u|)
          ≤ c ^ (2 * k) * ((M4N : ℝ) / (P36 : ℝ)) := hcomb2
        _ = Real.exp (S0 : ℝ) * (c ^ (2 * k) * (((M4N : ℝ) / (P36 : ℝ)) / Real.exp (S0 : ℝ))) := by
              field_simp [heS_pos.ne']) heS_pos
  have hmul_err : Real.exp (S0 : ℝ) * |(∫ u in A..B, (u / c) ^ (2 * k) * chi4Phi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N| ≤
      ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
    have h1 := mul_le_mul_of_nonneg_left hsimp_err (Real.exp_pos (S0 : ℝ)).le
    have heq : Real.exp (S0 : ℝ) * ((((M4N : ℝ) / (P36 : ℝ)) / Real.exp (S0 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180) =
        ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
      field_simp [(Real.exp_pos (S0 : ℝ)).ne']
    rwa [heq] at h1
  refine hmul_err.trans ?_
  unfold chi4ErrSimpHi36; dsimp only
  have hBA : B - A = ((bN - aN : ℕ) : ℝ) / (P36 : ℝ) := by rw [hA, hB, ← sub_div, Nat.cast_sub hABn]
  have hh2 : ((hN : ℝ) / (P36 : ℝ)) ^ 2 ≤ ((hiSq36 hN : ℕ) : ℝ) / (P36 : ℝ) := by rw [hiSq36_eq, sq]; exact le_hiMul36 hN hN
  have hh4 : ((hN : ℝ) / (P36 : ℝ)) ^ 4 ≤ ((hiSq36 (hiSq36 hN) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hh2 hh2
  have h1 : ((M4N : ℝ) / (P36 : ℝ)) * (B - A) ≤ ((hiMul36 M4N (bN - aN) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hBA]; exact le_hiMul36 M4N (bN - aN)
  have h2 : ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 ≤
      ((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hh]; exact hiMul36_mono (by positivity) (by positivity) h1 hh4
  have hcd := le_ceilDiv_real (a := hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN))) (b := 180) (by norm_num)
  calc ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180
      ≤ (((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / (P36 : ℝ)) / 180 :=
        div_le_div_of_nonneg_right h2 (by norm_num)
    _ = ((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / 180 / (P36 : ℝ) := by ring
    _ ≤ ((ceilDiv (hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN))) 180 : ℕ) : ℝ) / (P36 : ℝ) :=
        div_le_div_of_nonneg_right hcd P36_posR.le

end

#print axioms chi4_inner_series_split36_rel
#print axioms chi4PhiNode36Shift_sound
#print axioms chi4_band_packed_simpson_bracket36_shift
#print axioms chi4_scaled_M4_simpson_err_sound_wide

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36ShiftedNodeEngine
