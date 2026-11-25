module

public import RiemannHypothesis.Research.Chi12P36QuarticBandCertEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36ShiftedNodeEngine

open MeasureTheory Filter Set Topology Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36WindowNodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36QuarticBandCertEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: `e^{S0}`-SHIFTED `P36` NODE & PACKED SIMPSON ENGINE (`S0 : ℕ`)
-- ============================================================================

private theorem nat_sub_div_le36_w {a b : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : ((a : ℝ) - (b : ℝ)) / (P36 : ℝ) ≤ s) :
    ((a - b : ℕ) : ℝ) / (P36 : ℝ) ≤ s := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]; exact hs

private theorem le_nat_sub_div36_w {a b : ℕ} {s : ℝ} (h : s ≤ ((a : ℝ) - (b : ℝ)) / (P36 : ℝ)) :
    s ≤ ((a - b : ℕ) : ℝ) / (P36 : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]
    exact h.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) P36_posR.le)

private theorem loMul36_ge_left_of_ge_P36 {a b : ℕ} (hb : P36 ≤ b) : a ≤ loMul36 a b := by
  unfold loMul36
  have h1 : a * P36 ≤ a * b := Nat.mul_le_mul_left a hb
  have h2 : a = (a * P36) / P36 := (Nat.mul_div_cancel a (by unfold P36; norm_num)).symm
  calc a = (a * P36) / P36 := h2
    _ ≤ (a * b) / P36 := Nat.div_le_div_right h1

private theorem loMul36_mono_right {a b c : ℕ} (h : b ≤ c) : loMul36 a b ≤ loMul36 a c :=
  Nat.div_le_div_right (Nat.mul_le_mul_left a h)

private theorem loPow36_ge_P36 {e : ℕ} (he : P36 ≤ e) : ∀ (fuel n : ℕ), P36 ≤ loPow36 fuel e n
  | 0, _ => le_rfl
  | fuel + 1, n => by
      unfold loPow36
      cases hn0 : (n == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hih := loPow36_ge_P36 he fuel (n / 2)
        have hsq : P36 ≤ loSq36 (loPow36 fuel e (n / 2)) := by
          rw [loSq36_eq]; exact hih.trans (loMul36_ge_left_of_ge_P36 hih)
        cases hmod : (n % 2 == 1)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hsq
        · simp only [↓reduceIte]; exact hsq.trans (loMul36_ge_left_of_ge_P36 he)
      · simp only [↓reduceIte]; exact le_rfl

private theorem exp_neg_90_le_inv_P36_w : Real.exp (-90 : ℝ) ≤ (1 : ℝ) / (P36 : ℝ) := by
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 10
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs; norm_num at hs; linarith
  have h90 : (P36 : ℝ) ≤ Real.exp 90 := by
    have heq : Real.exp (90 : ℝ) = (Real.exp 3) ^ 30 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [heq]
    exact (by unfold P36; norm_num : (P36 : ℝ) ≤ (20 : ℝ) ^ 30).trans (pow_le_pow_left₀ (by norm_num) h20 30)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ P36_posR h90

/-- Flat zero-DAG 6-term `P36` enclosure for `exp(S0) * chi12Phi (A + i * h)` when `S0 * P36 ≤ xL`.
    Shifting the exponent by `S0` lowers the `1/P36` quantization floor by `e^{S0}` on high-`k` bands. -/
def chi12PhiNode36Shift (S0 eA12L eA12H eA2L eA2H eL eH i : ℕ) : ℕ × ℕ :=
  let e12L := loMul36 eA12L (loPow36 13 eL i)
  let e12H := hiMul36 eA12H (hiPow36 13 eH i)
  let e2L := loMul36 eA2L (loPow36 13 eL (4 * i))
  let e2H := hiMul36 eA2H (hiPow36 13 eH (4 * i))
  let xL := loMul36 PI12_LO36 e2L
  let xH := hiMul36 PI12_HI36 e2H
  let sN := S0 * P36
  let ex1 := expNeg36_bracket (xL - sN) (xH - sN)
  let ex25 := expNeg36_bracket (25 * xL - sN) (25 * xH - sN)
  let ex49 := expNeg36_bracket (49 * xL - sN) (49 * xH - sN)
  let ex121 := expNeg36_bracket (121 * xL - sN) (121 * xH - sN)
  let ex169 := expNeg36_bracket (169 * xL - sN) (169 * xH - sN)
  let ex289 := expNeg36_bracket (289 * xL - sN) (289 * xH - sN)
  let posL := ex1.1 + ex121.1 + ex169.1
  let posH := ex1.2 + ex121.2 + ex169.2 + 1
  let negL := ex25.1 + ex49.1 + ex289.1
  let negH := ex25.2 + ex49.2 + ex289.2 + 1
  (4 * loMul36 e12L (posL - negH), 4 * hiMul36 e12H (posH - negL))

private theorem expNeg36_shift_mul_sound {S0 k xL xH : ℕ} {x : ℝ}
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

private theorem chi12PhiNode36Shift_combine
    {S0 e12L e12H : ℕ} {ex1 ex25 ex49 ex121 ex169 ex289 : ℕ × ℕ} {u x : ℝ}
    (hu0 : 0 ≤ u) (hx_eq : x = (Real.pi / 12) * Real.exp (2 * u)) (hS0_le_x : (S0 : ℝ) ≤ x)
    (he12L : (e12L : ℝ) / (P36 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * u))
    (he12H : Real.exp ((1 / 2 : ℝ) * u) ≤ (e12H : ℝ) / (P36 : ℝ))
    (hex1 : (ex1.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-x) ∧ Real.exp (S0 : ℝ) * Real.exp (-x) ≤ (ex1.2 : ℝ) / (P36 : ℝ))
    (hex25 : (ex25.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(25 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(25 * x)) ≤ (ex25.2 : ℝ) / (P36 : ℝ))
    (hex49 : (ex49.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(49 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(49 * x)) ≤ (ex49.2 : ℝ) / (P36 : ℝ))
    (hex121 : (ex121.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(121 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(121 * x)) ≤ (ex121.2 : ℝ) / (P36 : ℝ))
    (hex169 : (ex169.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(169 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(169 * x)) ≤ (ex169.2 : ℝ) / (P36 : ℝ))
    (hex289 : (ex289.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-(289 * x)) ∧ Real.exp (S0 : ℝ) * Real.exp (-(289 * x)) ≤ (ex289.2 : ℝ) / (P36 : ℝ)) :
    let posL := ex1.1 + ex121.1 + ex169.1
    let posH := ex1.2 + ex121.2 + ex169.2 + 1
    let negL := ex25.1 + ex49.1 + ex289.1
    let negH := ex25.2 + ex49.2 + ex289.2 + 1
    ((4 * loMul36 e12L (posL - negH) : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * chi12Phi u ∧
    Real.exp (S0 : ℝ) * chi12Phi u ≤ ((4 * hiMul36 e12H (posH - negL) : ℕ) : ℝ) / (P36 : ℝ) := by
  dsimp only
  have hex360 : Real.exp (S0 : ℝ) * Real.exp (-(360 * x)) ≤ (1 : ℝ) / (P36 : ℝ) := by
    rw [← Real.exp_add]
    have hx_ge : (31415 / 10000 : ℝ) / 12 ≤ x := by
      rw [hx_eq]
      have he1 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith only [hu0])
      nlinarith only [Real.pi_gt_d4, he1]
    have h90 : (90 : ℝ) ≤ 360 * x - (S0 : ℝ) := by linarith only [hS0_le_x, hx_ge]
    exact (Real.exp_le_exp.mpr (by linarith only [h90])).trans exp_neg_90_le_inv_P36_w
  obtain ⟨r, hr_abs, hphi_split⟩ := chi12_inner_series_split36_rel hu0
  rw [← hx_eq] at hr_abs hphi_split
  set innerS := Real.exp (S0 : ℝ) * (Real.exp (-x) - Real.exp (-(25 * x)) - Real.exp (-(49 * x)) +
    Real.exp (-(121 * x)) + Real.exp (-(169 * x)) - Real.exp (-(289 * x)) + r)
  have hphi_pos : 0 < chi12Phi u := by
    have h12c := certified_noSiegelZero_d12; have h12p := char12EvenC_primitive_and_lift
    exact ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) h12c.1 h12c.2.1 h12c.2.2.1 h12c.2.2.2.1
      (Or.inl ⟨rfl, h12p.2.2.1⟩) (show chi12Z 1 = 1 from rfl) (fun _ ht => chi12_one_add_R_pos_all ht)).1 u (by linarith only [hu0])).1
  have hphi_shift_eq : Real.exp (S0 : ℝ) * chi12Phi u = 4 * Real.exp ((1 / 2 : ℝ) * u) * innerS := by
    rw [hphi_split]; dsimp only [innerS]; ring
  have hinner_nn : 0 ≤ innerS := by
    have h4e : 0 < 4 * Real.exp ((1 / 2 : ℝ) * u) := by positivity
    have hpos : 0 < 4 * Real.exp ((1 / 2 : ℝ) * u) * innerS := hphi_shift_eq ▸ mul_pos (Real.exp_pos _) hphi_pos
    nlinarith only [h4e, hpos]
  have hrS_bd : -((1 : ℝ) / (P36 : ℝ)) ≤ Real.exp (S0 : ℝ) * r ∧ Real.exp (S0 : ℝ) * r ≤ (1 : ℝ) / (P36 : ℝ) :=
    abs_le.mp (by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact (mul_le_mul_of_nonneg_left hr_abs (Real.exp_pos _).le).trans hex360)
  have hinner_expand : innerS = Real.exp (S0 : ℝ) * Real.exp (-x) - Real.exp (S0 : ℝ) * Real.exp (-(25 * x)) -
      Real.exp (S0 : ℝ) * Real.exp (-(49 * x)) + Real.exp (S0 : ℝ) * Real.exp (-(121 * x)) +
      Real.exp (S0 : ℝ) * Real.exp (-(169 * x)) - Real.exp (S0 : ℝ) * Real.exp (-(289 * x)) + Real.exp (S0 : ℝ) * r := by
    dsimp only [innerS]; ring
  have hlo_in : (((ex1.1 + ex121.1 + ex169.1) - (ex25.2 + ex49.2 + ex289.2 + 1) : ℕ) : ℝ) / (P36 : ℝ) ≤ innerS :=
    nat_sub_div_le36_w hinner_nn (by
      rw [hinner_expand]; push_cast; rw [sub_div]; repeat rw [add_div]
      linarith only [hex1.1, hex121.1, hex169.1, hex25.2, hex49.2, hex289.2, hrS_bd.1])
  have hhi_in : innerS ≤ (((ex1.2 + ex121.2 + ex169.2 + 1) - (ex25.1 + ex49.1 + ex289.1) : ℕ) : ℝ) / (P36 : ℝ) :=
    le_nat_sub_div36_w (by
      rw [hinner_expand]; push_cast; rw [sub_div]; repeat rw [add_div]
      linarith only [hex1.2, hex121.2, hex169.2, hex25.1, hex49.1, hex289.1, hrS_bd.2])
  have h1 := mul_le_mul_of_nonneg_left (loMul36_mono he12L hlo_in) (by norm_num : (0 : ℝ) ≤ 4)
  have h2 := mul_le_mul_of_nonneg_left (hiMul36_mono (Real.exp_pos _).le hinner_nn he12H hhi_in) (by norm_num : (0 : ℝ) ≤ 4)
  rw [hphi_shift_eq]
  refine ⟨?_, ?_⟩
  · calc ((4 * loMul36 e12L ((ex1.1 + ex121.1 + ex169.1) - (ex25.2 + ex49.2 + ex289.2 + 1)) : ℕ) : ℝ) / (P36 : ℝ)
        = 4 * (((loMul36 e12L ((ex1.1 + ex121.1 + ex169.1) - (ex25.2 + ex49.2 + ex289.2 + 1)) : ℕ) : ℝ) / (P36 : ℝ)) := by push_cast; ring
      _ ≤ 4 * (Real.exp ((1 / 2 : ℝ) * u) * innerS) := h1
      _ = 4 * Real.exp ((1 / 2 : ℝ) * u) * innerS := by ring
  · calc 4 * Real.exp ((1 / 2 : ℝ) * u) * innerS
        = 4 * (Real.exp ((1 / 2 : ℝ) * u) * innerS) := by ring
      _ ≤ 4 * (((hiMul36 e12H ((ex1.2 + ex121.2 + ex169.2 + 1) - (ex25.1 + ex49.1 + ex289.1)) : ℕ) : ℝ) / (P36 : ℝ)) := h2
      _ = ((4 * hiMul36 e12H ((ex1.2 + ex121.2 + ex169.2 + 1) - (ex25.1 + ex49.1 + ex289.1)) : ℕ) : ℝ) / (P36 : ℝ) := by push_cast; ring

theorem chi12PhiNode36Shift_sound {S0 eA12L eA12H eA2L eA2H eL eH half_hN i : ℕ} {A : ℝ}
    (ha0 : 0 ≤ A) (hi : 4 * i < 2 ^ 13) (heL_ge : P36 ≤ eL) (hS0_le : S0 * P36 ≤ loMul36 PI12_LO36 eA2L)
    (heA12L : (eA12L : ℝ) / (P36 : ℝ) ≤ Real.exp (A / 2))
    (heA12H : Real.exp (A / 2) ≤ (eA12H : ℝ) / (P36 : ℝ))
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * A))
    (heA2H : Real.exp (2 * A) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ)))
    (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ)) :
    let u := A + (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    let p := chi12PhiNode36Shift S0 eA12L eA12H eA2L eA2H eL eH i
    (p.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * chi12Phi u ∧
    Real.exp (S0 : ℝ) * chi12Phi u ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  dsimp only
  set u := A + (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have he12_eq : Real.exp ((1 / 2 : ℝ) * u) = Real.exp (A / 2) * (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ i := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have he2_eq : Real.exp (2 * u) = Real.exp (2 * A) * (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ (4 * i) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have hi_le : i < 2 ^ 13 := by linarith only [hi]
  have he12L : ((loMul36 eA12L (loPow36 13 eL i) : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * u) :=
    he12_eq ▸ loMul36_mono heA12L (loPow36_le 13 eL i hi_le heL)
  have he12H : Real.exp ((1 / 2 : ℝ) * u) ≤ ((hiMul36 eA12H (hiPow36 13 eH i) : ℕ) : ℝ) / (P36 : ℝ) :=
    he12_eq ▸ hiMul36_mono (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _) heA12H (hiPow36_ge 13 eH i hi_le (Real.exp_pos _).le heH)
  have he2L : ((loMul36 eA2L (loPow36 13 eL (4 * i)) : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * u) :=
    he2_eq ▸ loMul36_mono heA2L (loPow36_le 13 eL (4 * i) hi heL)
  have he2H : Real.exp (2 * u) ≤ ((hiMul36 eA2H (hiPow36 13 eH (4 * i)) : ℕ) : ℝ) / (P36 : ℝ) :=
    he2_eq ▸ hiMul36_mono (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _) heA2H (hiPow36_ge 13 eH (4 * i) hi (Real.exp_pos _).le heH)
  set x := (Real.pi / 12) * Real.exp (2 * u)
  set xL := loMul36 PI12_LO36 (loMul36 eA2L (loPow36 13 eL (4 * i)))
  set xH := hiMul36 PI12_HI36 (hiMul36 eA2H (hiPow36 13 eH (4 * i)))
  have hxL : (xL : ℝ) / (P36 : ℝ) ≤ x := loMul36_mono pi_div_twelve_bracket36.1 he2L
  have hxH : x ≤ (xH : ℝ) / (P36 : ℝ) := hiMul36_mono (by positivity) (Real.exp_pos _).le pi_div_twelve_bracket36.2 he2H
  have he2L_ge : eA2L ≤ loMul36 eA2L (loPow36 13 eL (4 * i)) := loMul36_ge_left_of_ge_P36 (loPow36_ge_P36 heL_ge 13 (4 * i))
  have hxL_ge : S0 * P36 ≤ xL := hS0_le.trans (loMul36_mono_right he2L_ge)
  have hS0_le_x : (S0 : ℝ) ≤ x := by
    have h1 : (S0 : ℝ) ≤ (xL : ℝ) / (P36 : ℝ) := by rw [le_div_iff₀ P36_posR]; exact_mod_cast hxL_ge
    exact h1.trans hxL
  have hex1 : ((expNeg36_bracket (xL - S0 * P36) (xH - S0 * P36)).1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-x) ∧
      Real.exp (S0 : ℝ) * Real.exp (-x) ≤ ((expNeg36_bracket (xL - S0 * P36) (xH - S0 * P36)).2 : ℝ) / (P36 : ℝ) := by
    have hxLH : xL ≤ xH := by exact_mod_cast (div_le_div_iff_of_pos_right P36_posR).mp (hxL.trans hxH)
    have h2 : S0 * P36 ≤ xH := hxL_ge.trans hxLH
    have heq : Real.exp (S0 : ℝ) * Real.exp (-x) = Real.exp (-(x - (S0 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    refine expNeg36_bracket_sound ?_ ?_
    · rw [Nat.cast_sub hxL_ge, sub_div, Nat.cast_mul, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hxL]
    · rw [Nat.cast_sub h2, sub_div, Nat.cast_mul, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hxH]
  have hex25 := expNeg36_shift_mul_sound (S0 := S0) (k := 25) (by norm_num) hxL_ge hxL hxH
  have hex49 := expNeg36_shift_mul_sound (S0 := S0) (k := 49) (by norm_num) hxL_ge hxL hxH
  have hex121 := expNeg36_shift_mul_sound (S0 := S0) (k := 121) (by norm_num) hxL_ge hxL hxH
  have hex169 := expNeg36_shift_mul_sound (S0 := S0) (k := 169) (by norm_num) hxL_ge hxL hxH
  have hex289 := expNeg36_shift_mul_sound (S0 := S0) (k := 289) (by norm_num) hxL_ge hxL hxH
  norm_num at hex25 hex49 hex121 hex169 hex289
  exact chi12PhiNode36Shift_combine hu0 rfl hS0_le_x he12L he12H hex1 hex25 hex49 hex121 hex169 hex289

def chi12BandPacked36Shift (S0 kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH i : ℕ) : List ℕ :=
  let uN := aN + i * hN
  let phi := chi12PhiNode36Shift S0 eA12L eA12H eA2L eA2H eL eH i
  let wLo := (cDen * uN) / cNum
  let wHi := ceilDiv (cDen * uN) cNum
  let w2Lo := loSq36 wLo
  let w2Hi := hiSq36 wHi
  let p0Lo := loPow36 8 wLo (2 * kStart)
  let p0Hi := hiPow36 8 wHi (2 * kStart)
  powMulListLo36 w2Lo phi.1 m p0Lo ++ powMulListHi36 w2Hi phi.2 m p0Hi

private theorem powMulListLo36_len_w (w2Lo phiLo : ℕ) : ∀ (m pLo : ℕ), (powMulListLo36 w2Lo phiLo m pLo).length = m
  | 0, _ => rfl
  | m + 1, pLo => by simp [powMulListLo36, powMulListLo36_len_w w2Lo phiLo m]

private theorem powMulListLo36_sound_w {w2Lo phiLo : ℕ} {w2 phi : ℝ}
    (hw2 : (w2Lo : ℝ) / (P36 : ℝ) ≤ w2) (hphi : (phiLo : ℝ) / (P36 : ℝ) ≤ phi) :
    ∀ (m r pLo : ℕ) {p : ℝ}, r < m → (pLo : ℝ) / (P36 : ℝ) ≤ p →
      (((powMulListLo36 w2Lo phiLo m pLo).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤ p * w2 ^ r * phi
  | 0, _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pLo, p, _, hp => by simp only [powMulListLo36, List.getD_cons_zero, pow_zero, mul_one]; exact loMul36_mono hp hphi
  | m + 1, r + 1, pLo, p, hr, hp => by
      simp only [powMulListLo36, List.getD_cons_succ]
      exact (powMulListLo36_sound_w hw2 hphi m r (loMul36 pLo w2Lo) (Nat.lt_of_succ_lt_succ hr) (loMul36_mono hp hw2)).trans_eq
        (by rw [pow_succ']; ring)

private theorem powMulListHi36_sound_w {w2Hi phiHi : ℕ} {w2 phi : ℝ} (hw20 : 0 ≤ w2) (hphi0 : 0 ≤ phi)
    (hw2 : w2 ≤ (w2Hi : ℝ) / (P36 : ℝ)) (hphi : phi ≤ (phiHi : ℝ) / (P36 : ℝ)) :
    ∀ (m r pHi : ℕ) {p : ℝ}, r < m → 0 ≤ p → p ≤ (pHi : ℝ) / (P36 : ℝ) →
      p * w2 ^ r * phi ≤ (((powMulListHi36 w2Hi phiHi m pHi).getD r 0 : ℕ) : ℝ) / (P36 : ℝ)
  | 0, _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pHi, p, _, hp0, hp => by simp only [powMulListHi36, List.getD_cons_zero, pow_zero, mul_one]; exact hiMul36_mono hp0 hphi0 hp hphi
  | m + 1, r + 1, pHi, p, hr, hp0, hp => by
      simp only [powMulListHi36, List.getD_cons_succ]
      have h1 := powMulListHi36_sound_w hw20 hphi0 hw2 hphi m r (hiMul36 pHi w2Hi) (Nat.lt_of_succ_lt_succ hr)
        (mul_nonneg hp0 hw20) (hiMul36_mono hp0 hw20 hp hw2)
      exact (show p * w2 ^ (r + 1) * phi = (p * w2) * w2 ^ r * phi by rw [pow_succ']; ring) ▸ h1

theorem chi12_band_packed_simpson_bracket36_shift
    {S0 kStart m N fuel aN half_hN cNum cDen eA12L eA12H eA2L eA2H eL eH r : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hfuel : 2 * N + 1 ≤ 2 ^ fuel) (h4N : 8 * N < 2 ^ 13)
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hk256 : 2 * kStart < 256) (hr : r < m)
    (heL_ge : P36 ≤ eL) (hS0_le : S0 * P36 ≤ loMul36 PI12_LO36 eA2L)
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hh : (B - A) / (2 * (N : ℝ)) = ((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    (heA12L : (eA12L : ℝ) / (P36 : ℝ) ≤ Real.exp (A / 2)) (heA12H : Real.exp (A / 2) ≤ (eA12H : ℝ) / (P36 : ℝ))
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * A)) (heA2H : Real.exp (2 * A) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ)))
    (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ)) :
    let hN := 2 * half_hN
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    let k := kStart + r
    let sv := simpRangeVecSum N (chi12BandPacked36Shift S0 kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH) fuel 0 (2 * N + 1)
    let sLo := (sv.getD r 0 * hN) / (3 * P36)
    let sHi := (sv.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
    (sLo : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi12Phi u) A B N ∧
    Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi12Phi u) A B N ≤ (sHi : ℝ) / (P36 : ℝ) := by
  dsimp only
  set hN := 2 * half_hN
  set g := chi12BandPacked36Shift S0 kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hphi_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.exp (S0 : ℝ) * chi12Phi u := fun u hu => by
    have h12c := certified_noSiegelZero_d12; have h12p := char12EvenC_primitive_and_lift
    have hp := ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) h12c.1 h12c.2.1 h12c.2.2.1 h12c.2.2.2.1
      (Or.inl ⟨rfl, h12p.2.2.1⟩) (show chi12Z 1 = 1 from rfl) (fun _ ht => chi12_one_add_R_pos_all ht)).1 u (by linarith only [hu])).1.le
    exact mul_nonneg (Real.exp_pos _).le hp
  have hpts : ∀ i ≤ 2 * N,
      (((g i).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤
        ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * chi12Phi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ)))) ∧
      ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * chi12Phi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ)))) ≤
        ((((g i).drop m).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) := fun i hi => by
    set uN := aN + i * hN
    set u := A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))
    have hu_eq : u = (uN : ℝ) / (P36 : ℝ) := by dsimp only [u, uN]; rw [hA]; push_cast; ring
    have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
    have hphi := chi12PhiNode36Shift_sound hA0 (by linarith only [hi, h4N] : 4 * i < 2 ^ 13) heL_ge hS0_le heA12L heA12H heA2L heA2H heL heH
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
    have hlen := powMulListLo36_len_w (loSq36 ((cDen * uN) / cNum)) (chi12PhiNode36Shift S0 eA12L eA12H eA2L eA2H eL eH i).1 m
      (loPow36 8 ((cDen * uN) / cNum) (2 * kStart))
    dsimp only [g, chi12BandPacked36Shift]; rw [hpow_split]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hr), ← List.getD_eq_getElem?_getD]
      exact powMulListLo36_sound_w hw2Lo hphi.1 m r _ hr hp0Lo
    · rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _),
        hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact powMulListHi36_sound_w (sq_nonneg _) (hphi_nn u hu0) hw2Hi hphi.2 m r _ hr (pow_nonneg hw0 _) hp0Hi
  have hbr := compositeSimpsonAB_bracket36 (f := fun u => (u / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * chi12Phi u))
    hN1 hfuel hh g (fun i => (g i).drop m) hpts
  dsimp only at hbr
  have hdrop_eq : (simpRangeVecSum N (fun i => (g i).drop m) fuel 0 (2 * N + 1)).getD r 0 =
      (simpRangeVecSum N g fuel 0 (2 * N + 1)).getD (m + r) 0 := by
    rw [simpRangeVecSum_getD, simpRangeVecSum_getD]; congr 1; ext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hsimp_pull : compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * chi12Phi u)) A B N =
      Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * chi12Phi u) A B N := by
    unfold compositeSimpsonAB compositeSimpson; dsimp only
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdrop_eq, hsimp_pull] at hbr
  exact hbr

-- ============================================================================
-- SECTION 2: `wide512` `e^{S0}`-SHIFTED `M4` SIMPSON ERROR ENGINE (`k ≥ 2`)
-- ============================================================================

private theorem tangentPow36_sound_w {pwr lamLo36 : ℕ} {lam : ℝ}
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

def chi12ScaledM4Check36Wide (S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ) : Bool :=
  let twoA := 2 * loMul36 PI12_LO36 e2Lo
  let expoHi := hiMul36 PI12_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + S0 * P36
  let lamT := 2 * loMul36 PI_LO36 e2tLo
  let tailExpoHi := hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) + S0 * P36
  Nat.ble 2 k && Nat.blt 0 cNum && Nat.blt 0 cDen && Nat.blt (2 * k) 256 &&
    Nat.ble (P36 / 2) u0N && Nat.ble u0N (3 * P36) &&
    Nat.ble (P36 / 2) utN && Nat.ble utN (3 * P36) &&
    Nat.blt ((17 * P36) / 2) twoA && Nat.ble expoHi (512 * P36) &&
    Nat.blt 0 lamT && Nat.ble tailExpoHi (128 * P36)

def chi12ScaledM4Hi36Wide (S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ) : ℕ :=
  let twoA := 2 * loMul36 PI12_LO36 e2Lo
  let lam0 := twoA - P36 / 2
  let lam1 := twoA - (5 * P36) / 2
  let lam2 := twoA - (9 * P36) / 2
  let lam3 := twoA - (13 * P36) / 2
  let lam4 := twoA - (17 * P36) / 2
  let expoHi := hiMul36 PI12_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + S0 * P36
  let prefMain := hiSq36 (hiSq36 (expPos36_any 0 (ceilDiv expoHi 4)).2)
  let lamT := 2 * loMul36 PI_LO36 e2tLo
  let tailExpoHi := hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) + S0 * P36
  let prefTail := (expPos36_any 0 tailExpoHi).2
  let a1 := PI12_HI36; let a2 := hiSq36 a1; let a3 := hiMul36 a2 a1; let a4 := hiSq36 a2
  let f0 := fun p => hiMul36 prefMain (4 * tangentPow36 p lam0) + hiMul36 prefTail (1 * tangentPow36 p lamT)
  let f1 := fun p => hiMul36 prefMain (2 * tangentPow36 p lam0 + 8 * hiMul36 a1 (tangentPow36 p lam1)) + hiMul36 prefTail (4 * tangentPow36 p lamT)
  let f2 := fun p => hiMul36 prefMain (1 * tangentPow36 p lam0 + 24 * hiMul36 a1 (tangentPow36 p lam1) + 16 * hiMul36 a2 (tangentPow36 p lam2)) + hiMul36 prefTail (70 * tangentPow36 p lamT)
  let f3 := fun p => hiMul36 prefMain (1 * tangentPow36 p lam0 + 62 * hiMul36 a1 (tangentPow36 p lam1) + 120 * hiMul36 a2 (tangentPow36 p lam2) + 32 * hiMul36 a3 (tangentPow36 p lam3)) + hiMul36 prefTail (2000 * tangentPow36 p lamT)
  let f4 := fun p => hiMul36 prefMain (1 * tangentPow36 p lam0 + 156 * hiMul36 a1 (tangentPow36 p lam1) + 664 * hiMul36 a2 (tangentPow36 p lam2) + 448 * hiMul36 a3 (tangentPow36 p lam3) + 64 * hiMul36 a4 (tangentPow36 p lam4)) + hiMul36 prefTail (80000 * tangentPow36 p lamT)
  let m := 2 * k
  let raw := m * (m - 1) * (m - 2) * (m - 3) * f0 (m - 4) + 4 * m * (m - 1) * (m - 2) * f1 (m - 3) +
      6 * m * (m - 1) * f2 (m - 2) + 4 * m * f3 (m - 1) + f4 m
  ceilDiv (raw * cDen ^ m) (cNum ^ m)

theorem chi12_scaled_M4_simpson_err_sound_wide {S0 k N aN bN hN cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hchk : chi12ScaledM4Check36Wide S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi = true)
    (he2_eq : expPos36_any (2 * u0N) (2 * u0N) = (e2Lo, e2Hi))
    (he2t_eq : expPos36_any (2 * utN) (2 * utN) = (e2tLo, e2tHi))
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hB : B = (bN : ℝ) / (P36 : ℝ)) (hABn : aN ≤ bN)
    (hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ)) :
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    Real.exp (S0 : ℝ) * |(∫ u in A..B, (u / c) ^ (2 * k) * chi12Phi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi12Phi u) A B N| ≤
      (chi4ErrSimpHi36 (chi12ScaledM4Hi36Wide S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi) (bN - aN) hN : ℝ) / (P36 : ℝ) := by
  dsimp only
  unfold chi12ScaledM4Check36Wide at hchk; dsimp only at hchk
  obtain ⟨hchk, htailE_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hlamT_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hexpo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, htwoA_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hut_hi_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hut_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0_hi_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hk256_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hcDen_b⟩ := bool_and_split hchk
  obtain ⟨hk2_b, hcNum_b⟩ := bool_and_split hchk
  have hk2 : 2 ≤ k := Nat.le_of_ble_eq_true hk2_b
  have hcNum : 0 < cNum := Nat.le_of_ble_eq_true hcNum_b
  have hcDen : 0 < cDen := Nat.le_of_ble_eq_true hcDen_b
  have hk256 : 2 * k < 256 := Nat.le_of_ble_eq_true hk256_b
  have hu0_lo : P36 / 2 ≤ u0N := Nat.le_of_ble_eq_true hu0_lo_b
  have hu0_hi : u0N ≤ 3 * P36 := Nat.le_of_ble_eq_true hu0_hi_b
  have hut_lo : P36 / 2 ≤ utN := Nat.le_of_ble_eq_true hut_lo_b
  have hut_hi : utN ≤ 3 * P36 := Nat.le_of_ble_eq_true hut_hi_b
  have htwoA_gt : (17 * P36) / 2 < 2 * loMul36 PI12_LO36 e2Lo := Nat.le_of_ble_eq_true htwoA_b
  have hexpo_le : hiMul36 PI12_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + S0 * P36 ≤ 512 * P36 := Nat.le_of_ble_eq_true hexpo_b
  have hlamT_pos : 0 < 2 * loMul36 PI_LO36 e2tLo := Nat.le_of_ble_eq_true hlamT_b
  have htailE_le : hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) + S0 * P36 ≤ 128 * P36 := Nat.le_of_ble_eq_true htailE_b
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have h2u0_ge : P36 ≤ 2 * u0N := by linarith
  have h2ut_ge : P36 ≤ 2 * utN := by linarith
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAB : A ≤ B := by rw [hA, hB]; exact div_le_div_of_nonneg_right (by exact_mod_cast hABn) P36_posR.le
  set u0 : ℝ := (u0N : ℝ) / (P36 : ℝ); set ut : ℝ := (utN : ℝ) / (P36 : ℝ)
  have h2u0_eq : ((2 * u0N : ℕ) : ℝ) / (P36 : ℝ) = 2 * u0 := by dsimp only [u0]; push_cast; ring
  have he2 := expPos36_any_sound (x := 2 * u0) (by linarith : 2 * u0N ≤ 128 * P36) h2u0_eq.le h2u0_eq.ge
  rw [he2_eq] at he2
  have h2ut_eq : ((2 * utN : ℕ) : ℝ) / (P36 : ℝ) = 2 * ut := by dsimp only [ut]; push_cast; ring
  have he2t := expPos36_any_sound (x := 2 * ut) (by linarith : 2 * utN ≤ 128 * P36) h2ut_eq.le h2ut_eq.ge
  rw [he2t_eq] at he2t
  set twoA := 2 * loMul36 PI12_LO36 e2Lo
  have htwoA_le : (twoA : ℝ) / (P36 : ℝ) ≤ 2 * (Real.pi / 12) * ((e2Lo : ℝ) / (P36 : ℝ)) := by
    dsimp only [twoA]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (loMul36_mono pi_div_twelve_bracket36.1 le_rfl) (by norm_num)
  set expoHi := hiMul36 PI12_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + S0 * P36
  set qM := (expPos36_any 0 (ceilDiv expoHi 4)).2
  set prefMain := hiSq36 (hiSq36 qM)
  have hprefMain_ge : Real.exp (S0 : ℝ) * Real.exp (-((Real.pi / 12) * Real.exp (2 * u0) * (1 - 2 * u0))) ≤ (prefMain : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * u0 - 1 = ((2 * u0N - P36 : ℕ) : ℝ) / (P36 : ℝ) := by rw [Nat.cast_sub h2u0_ge, sub_div, div_self P36_posR.ne', h2u0_eq]
    have hm1 := hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2.2.2
    have hexp_le := hiMul36_mono (by positivity) (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_div_twelve_bracket36.2 hm1
    set E := (Real.pi / 12) * ((2 * u0 - 1) * Real.exp (2 * u0)) + (S0 : ℝ)
    have hE_nn : 0 ≤ E := by dsimp only [E]; exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le)) (Nat.cast_nonneg S0)
    have hE_le : E ≤ (expoHi : ℝ) / (P36 : ℝ) := by
      dsimp only [E, expoHi]; rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_cancel_right₀ _ P36_posR.ne']
      linarith only [hexp_le]
    have hq_cap : ceilDiv expoHi 4 ≤ 128 * P36 := by
      unfold ceilDiv
      calc (expoHi + 3) / 4 ≤ (512 * P36 + 3) / 4 := Nat.div_le_div_right (Nat.add_le_add_right hexpo_le 3)
        _ = (3 + 4 * (128 * P36)) / 4 := by rw [Nat.add_comm, show 512 * P36 = 4 * (128 * P36) by ring]
        _ = 3 / 4 + 128 * P36 := Nat.add_mul_div_left 3 (128 * P36) (by norm_num)
        _ = 128 * P36 := by simp only [Nat.reduceDiv, zero_add]
    have hE4_le : E / 4 ≤ ((ceilDiv expoHi 4 : ℕ) : ℝ) / (P36 : ℝ) := by
      have hcd := le_ceilDiv_real (a := expoHi) (b := 4) (by norm_num)
      calc E / 4 ≤ ((expoHi : ℝ) / (P36 : ℝ)) / 4 := div_le_div_of_nonneg_right hE_le (by norm_num)
        _ = ((expoHi : ℝ) / 4) / (P36 : ℝ) := by ring
        _ ≤ ((ceilDiv expoHi 4 : ℕ) : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le
    have hqM := (expPos36_any_sound (x := E / 4) hq_cap (by rw [Nat.cast_zero, zero_div]; linarith only [hE_nn]) hE4_le).2.2
    have hq2 : (Real.exp (E / 4)) ^ 2 ≤ ((hiSq36 qM : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hiSq36_eq, sq]; exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le hqM hqM
    have hq4 : (Real.exp (E / 4)) ^ 4 ≤ (prefMain : ℝ) / (P36 : ℝ) := by
      dsimp only [prefMain]; rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
      exact hiMul36_mono (by positivity) (by positivity) hq2 hq2
    have hE_eq : Real.exp (S0 : ℝ) * Real.exp (-((Real.pi / 12) * Real.exp (2 * u0) * (1 - 2 * u0))) = (Real.exp (E / 4)) ^ 4 := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; dsimp only [E]; push_cast; ring
    rw [hE_eq]; exact hq4
  set lamT := 2 * loMul36 PI_LO36 e2tLo
  have hlamT_le : (lamT : ℝ) / (P36 : ℝ) ≤ 2 * Real.pi * ((e2tLo : ℝ) / (P36 : ℝ)) - 0 := by
    dsimp only [lamT]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc, sub_zero]
    exact mul_le_mul_of_nonneg_left (loMul36_mono pi_bracket36.1 le_rfl) (by norm_num)
  set tailExpoHi := hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) + S0 * P36
  set prefTail := (expPos36_any 0 tailExpoHi).2
  have hprefTail_ge : Real.exp (S0 : ℝ) * Real.exp (-(Real.pi * Real.exp (2 * ut) * (1 - 2 * ut))) ≤ (prefTail : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * ut - 1 = ((2 * utN - P36 : ℕ) : ℝ) / (P36 : ℝ) := by rw [Nat.cast_sub h2ut_ge, sub_div, div_self P36_posR.ne', h2ut_eq]
    have hm1 := hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2t.2.2
    have hexp_le := hiMul36_mono Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_bracket36.2 hm1
    have hEt_le : Real.pi * ((2 * ut - 1) * Real.exp (2 * ut)) + (S0 : ℝ) ≤ (tailExpoHi : ℝ) / (P36 : ℝ) := by
      dsimp only [tailExpoHi]; rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_cancel_right₀ _ P36_posR.ne']
      linarith only [hexp_le]
    have h0le : ((0 : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.pi * ((2 * ut - 1) * Real.exp (2 * ut)) + (S0 : ℝ) := by
      rw [Nat.cast_zero, zero_div]
      exact add_nonneg (mul_nonneg Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le)) (Nat.cast_nonneg S0)
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by ring_nf; linarith)).trans (expPos36_any_sound htailE_le h0le hEt_le).2.2
  have hmain_term : ∀ (p cB : ℕ), p < 256 → cB ≤ 17 → ∀ u : ℝ, 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - (Real.pi / 12) * Real.exp (2 * u))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ)) := fun p cB hp hcB u hu => by
    have hcBP : (cB * P36) / 2 ≤ (17 * P36) / 2 := Nat.div_le_div_right (Nat.mul_le_mul_right P36 hcB)
    have hlam_pos : 0 < twoA - (cB * P36) / 2 := Nat.sub_pos_of_lt (lt_of_le_of_lt hcBP htwoA_gt)
    have hlam_le : ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ 2 * (Real.pi / 12) * ((e2Lo : ℝ) / (P36 : ℝ)) - (cB : ℝ) / 2 := by
      have hdiv2 : (((cB * P36) / 2 : ℕ) : ℝ) = (cB : ℝ) / 2 * (P36 : ℝ) := by
        have h2 : 2 * (cB * (P36 / 2)) = cB * P36 := by calc 2 * (cB * (P36 / 2)) = cB * (2 * (P36 / 2)) := by ring
          _ = cB * P36 := by rw [hP36_2]
        have hq : (cB * P36) / 2 = cB * (P36 / 2) := by rw [← h2, Nat.mul_div_cancel_left _ (by norm_num)]
        have hP2 : ((P36 / 2 : ℕ) : ℝ) = (P36 : ℝ) / 2 := by
          have : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith only [hP36_2])
          linarith only [this]
        rw [hq, Nat.cast_mul, hP2]; ring
      rw [Nat.cast_sub (hcBP.trans htwoA_gt.le), sub_div, hdiv2, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [htwoA_le]
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := (cB : ℝ) / 2) (α := Real.pi / 12)
      (u0 := u0) (e2Lo := (e2Lo : ℝ) / (P36 : ℝ)) (lam := ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ))
      (pref := Real.exp (-((Real.pi / 12) * Real.exp (2 * u0) * (1 - 2 * u0)))) (by positivity)
      (div_pos (Nat.cast_pos.mpr hlam_pos) P36_posR) he2.2.1 hlam_le le_rfl hu
    calc Real.exp (S0 : ℝ) * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - (Real.pi / 12) * Real.exp (2 * u)))
        ≤ Real.exp (S0 : ℝ) * (Real.exp (-((Real.pi / 12) * Real.exp (2 * u0) * (1 - 2 * u0))) *
            ((p : ℝ) / (((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) ^ p) :=
          mul_le_mul_of_nonneg_left htb (Real.exp_pos (S0 : ℝ)).le
      _ = (Real.exp (S0 : ℝ) * Real.exp (-((Real.pi / 12) * Real.exp (2 * u0) * (1 - 2 * u0)))) *
            ((p : ℝ) / (((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) ^ p := by ring
      _ ≤ ((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ)) :=
          mul_le_mul hprefMain_ge (tangentPow36_sound_w hp hlam_pos le_rfl) (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
  have htail_term : ∀ (p : ℕ), p < 256 → ∀ u : ℝ, 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(Real.pi * Real.exp (2 * u)))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := fun p hp u hu => by
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := 0) (α := Real.pi)
      (u0 := ut) (e2Lo := (e2tLo : ℝ) / (P36 : ℝ)) (lam := (lamT : ℝ) / (P36 : ℝ))
      (pref := Real.exp (-(Real.pi * Real.exp (2 * ut) * (1 - 2 * ut)))) Real.pi_pos
      (div_pos (Nat.cast_pos.mpr hlamT_pos) P36_posR) he2t.2.1 hlamT_le le_rfl hu
    simp only [zero_mul, zero_sub] at htb
    calc Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(Real.pi * Real.exp (2 * u))))
        ≤ Real.exp (S0 : ℝ) * (Real.exp (-(Real.pi * Real.exp (2 * ut) * (1 - 2 * ut))) *
            ((p : ℝ) / ((lamT : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) ^ p) :=
          mul_le_mul_of_nonneg_left htb (Real.exp_pos (S0 : ℝ)).le
      _ = (Real.exp (S0 : ℝ) * Real.exp (-(Real.pi * Real.exp (2 * ut) * (1 - 2 * ut)))) *
            ((p : ℝ) / ((lamT : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) ^ p := by ring
      _ ≤ ((prefTail : ℝ) / (P36 : ℝ)) * (((tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) :=
          mul_le_mul hprefTail_ge (tangentPow36_sound_w hp hlamT_pos le_rfl) (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
  set a1 := PI12_HI36; set a2 := hiSq36 a1; set a3 := hiMul36 a2 a1; set a4 := hiSq36 a2
  have ha1 : Real.pi / 12 ≤ (a1 : ℝ) / (P36 : ℝ) := pi_div_twelve_bracket36.2
  have ha2 : (Real.pi / 12) ^ 2 ≤ (a2 : ℝ) / (P36 : ℝ) := by dsimp only [a2]; rw [hiSq36_eq, sq]; exact hiMul36_mono (by positivity) (by positivity) ha1 ha1
  have ha3 : (Real.pi / 12) ^ 3 ≤ (a3 : ℝ) / (P36 : ℝ) := by dsimp only [a3]; rw [pow_succ]; exact hiMul36_mono (by positivity) (by positivity) ha2 ha1
  have ha4 : (Real.pi / 12) ^ 4 ≤ (a4 : ℝ) / (P36 : ℝ) := by dsimp only [a4]; rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) ha2 ha2
  set lam0 := twoA - P36 / 2; set lam1 := twoA - (5 * P36) / 2; set lam2 := twoA - (9 * P36) / 2
  set lam3 := twoA - (13 * P36) / 2; set lam4 := twoA - (17 * P36) / 2
  have hterm_a12 : ∀ {p cB aN d : ℕ} {u : ℝ}, p < 256 → cB ≤ 17 → 0 ≤ u → (Real.pi / 12) ^ d ≤ (aN : ℝ) / (P36 : ℝ) →
      (Real.pi / 12) ^ d * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - (Real.pi / 12) * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((hiMul36 aN (tangentPow36 p (twoA - (cB * P36) / 2)) : ℕ) : ℝ) / (P36 : ℝ)) := by
    intro p cB aN d u hp hcB hu had
    have h1 := mul_le_mul had (hmain_term p cB hp hcB u hu) (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
    have h2 : ((aN : ℝ) / (P36 : ℝ)) * (((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) =
        ((prefMain : ℝ) / (P36 : ℝ)) * (((aN : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_hiMul36 _ _) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  have hcomb : ∀ {a b : ℕ} {x y : ℝ}, x ≤ ((prefMain : ℝ) / (P36 : ℝ)) * ((a : ℝ) / (P36 : ℝ)) →
      y ≤ ((prefTail : ℝ) / (P36 : ℝ)) * ((b : ℝ) / (P36 : ℝ)) →
      x + y ≤ ((hiMul36 prefMain a + hiMul36 prefTail b : ℕ) : ℝ) / (P36 : ℝ) := fun {a b x y} hx hy => by
    rw [Nat.cast_add, add_div]; exact add_le_add (hx.trans (le_hiMul36 prefMain a)) (hy.trans (le_hiMul36 prefTail b))
  have hscale : ∀ (s : ℝ) {x A B : ℝ}, 0 ≤ s → x ≤ A * B → s * x ≤ A * (s * B) := fun s {_ A B} hs hx =>
    (mul_le_mul_of_nonneg_left hx hs).trans_eq (by ring)
  have hdb := chi12_deriv4_exp_envelope
  have hf0_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi12Phi u|) ≤ ((hiMul36 prefMain (4 * tangentPow36 p lam0) + hiMul36 prefTail (1 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.1 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 1 hp (by norm_num) u hu; simp only [one_mul] at ht0; norm_num at ht0
    have htt := htail_term p hp u hu
    have hmain : 4 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((4 * tangentPow36 p lam0 : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; rw [mul_div_assoc]; exact hscale 4 (by norm_num) ht0
    have htl : 1 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(Real.pi * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((1 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      simp only [one_mul]; exact htt
    exact h0.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf1_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi12WSeries chi12WP1 u|) ≤ ((hiMul36 prefMain (2 * tangentPow36 p lam0 + 8 * hiMul36 a1 (tangentPow36 p lam1)) + hiMul36 prefTail (4 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.1 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 1 hp (by norm_num) u hu; simp only [one_mul] at ht0; norm_num at ht0
    have ht1 := hterm_a12 (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using ha1); norm_num at ht1
    have htt := htail_term p hp u hu
    have hmain : 2 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)))) +
        8 * ((Real.pi / 12) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((2 * tangentPow36 p lam0 + 8 * hiMul36 a1 (tangentPow36 p lam1) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; rw [add_div, mul_add, mul_div_assoc, mul_div_assoc]
      exact add_le_add (hscale 2 (by norm_num) ht0) (hscale 8 (by norm_num) ht1)
    have htl : 4 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(Real.pi * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((4 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 4 (by norm_num) htt
    exact h1.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf2_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi12WSeries chi12WP2 u|) ≤ ((hiMul36 prefMain (1 * tangentPow36 p lam0 + 24 * hiMul36 a1 (tangentPow36 p lam1) + 16 * hiMul36 a2 (tangentPow36 p lam2)) + hiMul36 prefTail (70 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.1 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 1 hp (by norm_num) u hu; simp only [one_mul] at ht0; norm_num at ht0
    have ht1 := hterm_a12 (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using ha1); norm_num at ht1
    have ht2 := hterm_a12 (d := 2) hp (cB := 9) (by norm_num) hu ha2; norm_num at ht2
    have htt := htail_term p hp u hu
    have hmain : 1 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)))) +
        24 * ((Real.pi / 12) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) +
        16 * ((Real.pi / 12) ^ 2 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((1 * tangentPow36 p lam0 + 24 * hiMul36 a1 (tangentPow36 p lam1) + 16 * hiMul36 a2 (tangentPow36 p lam2) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (hscale 1 (by norm_num) ht0) (hscale 24 (by norm_num) ht1)) (hscale 16 (by norm_num) ht2)
    have htl : 70 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(Real.pi * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((70 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 70 (by norm_num) htt
    exact h2.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf3_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi12WSeries chi12WP3 u|) ≤ ((hiMul36 prefMain (1 * tangentPow36 p lam0 + 62 * hiMul36 a1 (tangentPow36 p lam1) + 120 * hiMul36 a2 (tangentPow36 p lam2) + 32 * hiMul36 a3 (tangentPow36 p lam3)) + hiMul36 prefTail (2000 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.1 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 1 hp (by norm_num) u hu; simp only [one_mul] at ht0; norm_num at ht0
    have ht1 := hterm_a12 (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using ha1); norm_num at ht1
    have ht2 := hterm_a12 (d := 2) hp (cB := 9) (by norm_num) hu ha2; norm_num at ht2
    have ht3 := hterm_a12 (d := 3) hp (cB := 13) (by norm_num) hu ha3; norm_num at ht3
    have htt := htail_term p hp u hu
    have hmain : 1 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)))) +
        62 * ((Real.pi / 12) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) +
        120 * ((Real.pi / 12) ^ 2 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) +
        32 * ((Real.pi / 12) ^ 3 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((1 * tangentPow36 p lam0 + 62 * hiMul36 a1 (tangentPow36 p lam1) + 120 * hiMul36 a2 (tangentPow36 p lam2) + 32 * hiMul36 a3 (tangentPow36 p lam3) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (hscale 1 (by norm_num) ht0) (hscale 62 (by norm_num) ht1)) (hscale 120 (by norm_num) ht2)) (hscale 32 (by norm_num) ht3)
    have htl : 2000 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(Real.pi * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((2000 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 2000 (by norm_num) htt
    exact h3.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf4_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      Real.exp (S0 : ℝ) * (u ^ p * |chi12WSeries chi12WP4 u|) ≤ ((hiMul36 prefMain (1 * tangentPow36 p lam0 + 156 * hiMul36 a1 (tangentPow36 p lam1) + 664 * hiMul36 a2 (tangentPow36 p lam2) + 448 * hiMul36 a3 (tangentPow36 p lam3) + 64 * hiMul36 a4 (tangentPow36 p lam4)) + hiMul36 prefTail (80000 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.2 u hu) (pow_nonneg hu p)) (Real.exp_pos (S0 : ℝ)).le
    have ht0 := hmain_term p 1 hp (by norm_num) u hu; simp only [one_mul] at ht0; norm_num at ht0
    have ht1 := hterm_a12 (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using ha1); norm_num at ht1
    have ht2 := hterm_a12 (d := 2) hp (cB := 9) (by norm_num) hu ha2; norm_num at ht2
    have ht3 := hterm_a12 (d := 3) hp (cB := 13) (by norm_num) hu ha3; norm_num at ht3
    have ht4 := hterm_a12 (d := 4) hp (cB := 17) (by norm_num) hu ha4; norm_num at ht4
    have htt := htail_term p hp u hu
    have hmain : 1 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)))) +
        156 * ((Real.pi / 12) * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) +
        664 * ((Real.pi / 12) ^ 2 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) +
        448 * ((Real.pi / 12) ^ 3 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) +
        64 * ((Real.pi / 12) ^ 4 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp ((17 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u))))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((1 * tangentPow36 p lam0 + 156 * hiMul36 a1 (tangentPow36 p lam1) + 664 * hiMul36 a2 (tangentPow36 p lam2) + 448 * hiMul36 a3 (tangentPow36 p lam3) + 64 * hiMul36 a4 (tangentPow36 p lam4) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (add_le_add (hscale 1 (by norm_num) ht0) (hscale 156 (by norm_num) ht1)) (hscale 664 (by norm_num) ht2)) (hscale 448 (by norm_num) ht3)) (hscale 64 (by norm_num) ht4)
    have htl : 80000 * (Real.exp (S0 : ℝ) * (u ^ p * Real.exp (-(Real.pi * Real.exp (2 * u))))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((80000 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 80000 (by norm_num) htt
    exact h4.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  set M4N := chi12ScaledM4Hi36Wide S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi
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
  have hsimp_err : |(∫ u in A..B, (u / c) ^ (2 * k) * chi12Phi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi12Phi u) A B N| ≤
      (((M4N : ℝ) / (P36 : ℝ)) / Real.exp (S0 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
    refine scaled_uPow_simpsonAB_error_ge2 (f0 := chi12Phi) (f1 := chi12WSeries chi12WP1)
      (f2 := chi12WSeries chi12WP2) (f3 := chi12WSeries chi12WP3) (f4 := chi12WSeries chi12WP4)
      hc_pos hA0 hAB hN1 hk2 (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u)
      fun u hu => ?_
    have hu0 : 0 ≤ u := hA0.trans hu.1
    set m := 2 * k
    have h0 := hf0_bd (m - 4) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
    have h1 := hf1_bd (m - 3) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
    have h2 := hf2_bd (m - 2) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
    have h3 := hf3_bd (m - 1) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
    have h4 := hf4_bd m u hk256 hu0
    set F0 := hiMul36 prefMain (4 * tangentPow36 (m - 4) lam0) + hiMul36 prefTail (1 * tangentPow36 (m - 4) lamT)
    set F1 := hiMul36 prefMain (2 * tangentPow36 (m - 3) lam0 + 8 * hiMul36 a1 (tangentPow36 (m - 3) lam1)) + hiMul36 prefTail (4 * tangentPow36 (m - 3) lamT)
    set F2 := hiMul36 prefMain (1 * tangentPow36 (m - 2) lam0 + 24 * hiMul36 a1 (tangentPow36 (m - 2) lam1) + 16 * hiMul36 a2 (tangentPow36 (m - 2) lam2)) + hiMul36 prefTail (70 * tangentPow36 (m - 2) lamT)
    set F3 := hiMul36 prefMain (1 * tangentPow36 (m - 1) lam0 + 62 * hiMul36 a1 (tangentPow36 (m - 1) lam1) + 120 * hiMul36 a2 (tangentPow36 (m - 1) lam2) + 32 * hiMul36 a3 (tangentPow36 (m - 1) lam3)) + hiMul36 prefTail (2000 * tangentPow36 (m - 1) lamT)
    set F4 := hiMul36 prefMain (1 * tangentPow36 m lam0 + 156 * hiMul36 a1 (tangentPow36 m lam1) + 664 * hiMul36 a2 (tangentPow36 m lam2) + 448 * hiMul36 a3 (tangentPow36 m lam3) + 64 * hiMul36 a4 (tangentPow36 m lam4)) + hiMul36 prefTail (80000 * tangentPow36 m lamT)
    set raw := m * (m - 1) * (m - 2) * (m - 3) * F0 + 4 * m * (m - 1) * (m - 2) * F1 + 6 * m * (m - 1) * F2 + 4 * m * F3 + F4
    have hsum : Real.exp (S0 : ℝ) * (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi12Phi u| +
        4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi12WSeries chi12WP1 u| +
        6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi12WSeries chi12WP2 u| +
        4 * (m : ℝ) * u ^ (m - 1) * |chi12WSeries chi12WP3 u| + u ^ m * |chi12WSeries chi12WP4 u|) ≤ (raw : ℝ) / (P36 : ℝ) := by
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
      have hLHS : Real.exp (S0 : ℝ) * (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi12Phi u| +
          4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi12WSeries chi12WP1 u| +
          6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi12WSeries chi12WP2 u| +
          4 * (m : ℝ) * u ^ (m - 1) * |chi12WSeries chi12WP3 u| + u ^ m * |chi12WSeries chi12WP4 u|) =
          ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * (Real.exp (S0 : ℝ) * (u ^ (m - 4) * |chi12Phi u|)) +
          (4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ)) * (Real.exp (S0 : ℝ) * (u ^ (m - 3) * |chi12WSeries chi12WP1 u|)) +
          (6 * ((m * (m - 1) : ℕ) : ℝ)) * (Real.exp (S0 : ℝ) * (u ^ (m - 2) * |chi12WSeries chi12WP2 u|)) +
          (4 * (m : ℝ)) * (Real.exp (S0 : ℝ) * (u ^ (m - 1) * |chi12WSeries chi12WP3 u|)) +
          Real.exp (S0 : ℝ) * (u ^ m * |chi12WSeries chi12WP4 u|) := by ring
      rw [hLHS]; exact add_le_add (add_le_add (add_le_add (add_le_add ht0 ht1) ht2) ht3) h4
    have hM4 := hraw_to_M4 raw (by dsimp only [M4N]; unfold chi12ScaledM4Hi36Wide; rfl)
    have hcomb2 : Real.exp (S0 : ℝ) * (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi12Phi u| +
        4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi12WSeries chi12WP1 u| +
        6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi12WSeries chi12WP2 u| +
        4 * (m : ℝ) * u ^ (m - 1) * |chi12WSeries chi12WP3 u| + u ^ m * |chi12WSeries chi12WP4 u|) ≤
        c ^ (2 * k) * ((M4N : ℝ) / (P36 : ℝ)) := hsum.trans hM4
    have heS_pos : 0 < Real.exp (S0 : ℝ) := Real.exp_pos _
    dsimp only
    exact le_of_mul_le_mul_left (by
      calc Real.exp (S0 : ℝ) * (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi12Phi u| +
              4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi12WSeries chi12WP1 u| +
              6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi12WSeries chi12WP2 u| +
              4 * (m : ℝ) * u ^ (m - 1) * |chi12WSeries chi12WP3 u| + u ^ m * |chi12WSeries chi12WP4 u|)
          ≤ c ^ (2 * k) * ((M4N : ℝ) / (P36 : ℝ)) := hcomb2
        _ = Real.exp (S0 : ℝ) * (c ^ (2 * k) * (((M4N : ℝ) / (P36 : ℝ)) / Real.exp (S0 : ℝ))) := by
              field_simp [heS_pos.ne']) heS_pos
  have hmul_err : Real.exp (S0 : ℝ) * |(∫ u in A..B, (u / c) ^ (2 * k) * chi12Phi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi12Phi u) A B N| ≤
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

#print axioms chi12PhiNode36Shift_sound
#print axioms chi12_band_packed_simpson_bracket36_shift
#print axioms chi12_scaled_M4_simpson_err_sound_wide

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36ShiftedNodeEngine
