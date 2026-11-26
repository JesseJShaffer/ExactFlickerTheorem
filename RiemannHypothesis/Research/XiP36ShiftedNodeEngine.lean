module

public import RiemannHypothesis.Research.XiP36QuarticBandCertEngine
public import RiemannHypothesis.Research.Chi4P36ShiftedNodeEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiP36ShiftedNodeEngine

open MeasureTheory Filter Set Topology Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36ShiftedNodeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36QuarticBandCertEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: SIGNED `e^{S0 - x}` BRACKET & SHIFTED `ξ(s)` NODE ENGINE
-- ============================================================================

private theorem nat_sub_div_le36_xs {a b : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : ((a : ℝ) - (b : ℝ)) / (P36 : ℝ) ≤ s) :
    ((a - b : ℕ) : ℝ) / (P36 : ℝ) ≤ s := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]; exact hs

private theorem le_nat_sub_div36_xs {a b : ℕ} {s : ℝ} (h : s ≤ ((a : ℝ) - (b : ℝ)) / (P36 : ℝ)) :
    s ≤ ((a - b : ℕ) : ℝ) / (P36 : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]
    exact h.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) P36_posR.le)

/-- Pure-`ℕ` `P36` enclosure for `exp(S0 - x)` supporting BOTH `x ≥ S0` and `x < S0` (`S0 ≤ 128`). -/
def expSigned36 (S0 xL xH : ℕ) : ℕ × ℕ :=
  let sN := P36 * S0
  if Nat.ble sN xL then expNeg36_bracket (xL - sN) (xH - sN)
  else if Nat.ble xH sN then expPos36_any (sN - xH) (sN - xL)
  else ((expNeg36_bracket 0 (xH - sN)).1, (expPos36_any 0 (sN - xL)).2)

theorem expSigned36_sound {S0 xL xH : ℕ} {x : ℝ} (hS0 : S0 ≤ 128)
    (hxL : (xL : ℝ) / (P36 : ℝ) ≤ x) (hxH : x ≤ (xH : ℝ) / (P36 : ℝ)) :
    let p := expSigned36 S0 xL xH
    (p.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * Real.exp (-x) ∧
    Real.exp (S0 : ℝ) * Real.exp (-x) ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  dsimp only; unfold expSigned36; dsimp only
  set sN := P36 * S0
  have hxLH : xL ≤ xH := by exact_mod_cast (div_le_div_iff_of_pos_right P36_posR).mp (hxL.trans hxH)
  have hsN_cap : sN ≤ 128 * P36 := by
    dsimp only [sN]; rw [mul_comm]; exact Nat.mul_le_mul_right P36 hS0
  have hsN_div : (sN : ℝ) / (P36 : ℝ) = (S0 : ℝ) := by
    dsimp only [sN]; rw [Nat.cast_mul, mul_div_cancel_left₀ _ P36_posR.ne']
  have hprod_neg : Real.exp (S0 : ℝ) * Real.exp (-x) = Real.exp (-(x - (S0 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
  have hprod_pos : Real.exp (S0 : ℝ) * Real.exp (-x) = Real.exp ((S0 : ℝ) - x) := by rw [← Real.exp_add, sub_eq_add_neg]
  by_cases h1 : Nat.ble sN xL = true
  · simp only [h1, ↓reduceIte]
    have hle1 : sN ≤ xL := Nat.le_of_ble_eq_true h1
    have hle2 : sN ≤ xH := hle1.trans hxLH
    rw [hprod_neg]
    exact expNeg36_bracket_sound (xLo := xL - sN) (xHi := xH - sN) (x := x - (S0 : ℝ))
      (by rw [Nat.cast_sub hle1, sub_div, hsN_div]; linarith only [hxL])
      (by rw [Nat.cast_sub hle2, sub_div, hsN_div]; linarith only [hxH])
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    have hlt1 : xL < sN := Nat.lt_of_not_ge fun h => h1 (Nat.ble_eq_true_of_le h)
    by_cases h2 : Nat.ble xH sN = true
    · simp only [h2, ↓reduceIte]
      have hle2 : xH ≤ sN := Nat.le_of_ble_eq_true h2
      have hle1 : xL ≤ sN := hxLH.trans hle2
      rw [hprod_pos]
      exact (expPos36_any_sound (xLo := sN - xH) (xHi := sN - xL) (x := (S0 : ℝ) - x)
        ((Nat.sub_le sN xL).trans hsN_cap)
        (by rw [Nat.cast_sub hle2, sub_div, hsN_div]; linarith only [hxH])
        (by rw [Nat.cast_sub hle1, sub_div, hsN_div]; linarith only [hxL])).2
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      have hlt2 : sN < xH := Nat.lt_of_not_ge fun h => h2 (Nat.ble_eq_true_of_le h)
      have hsub1_le : sN - xL ≤ 128 * P36 := (Nat.sub_le sN xL).trans hsN_cap
      have hpos_s := expPos36_any_sound (xLo := 0) (xHi := sN - xL) (x := max ((S0 : ℝ) - x) 0) hsub1_le
        (by rw [Nat.cast_zero, zero_div]; exact le_max_right _ _)
        (max_le (by rw [Nat.cast_sub hlt1.le, sub_div, hsN_div]; linarith only [hxL]) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
      have hneg_s := expNeg36_bracket_sound (xLo := 0) (xHi := xH - sN) (x := max (x - (S0 : ℝ)) 0)
        (by rw [Nat.cast_zero, zero_div]; exact le_max_right _ _)
        (max_le (by rw [Nat.cast_sub hlt2.le, sub_div, hsN_div]; linarith only [hxH]) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
      constructor
      · rw [hprod_neg]
        exact hneg_s.1.trans (Real.exp_le_exp.mpr (by linarith only [le_max_left (x - (S0 : ℝ)) 0]))
      · rw [hprod_pos]
        exact (Real.exp_le_exp.mpr (le_max_left ((S0 : ℝ) - x) 0)).trans hpos_s.2.2

/-- Flat base-128 split-power `e^{S0}`-shifted `P36` enclosure for `exp(S0) * polyaKernelPhi (A + i * h)`. -/
def xiPhiNode36Shift (S0 eA12L eA12H eA2L eA2H eL eH e128L e128H i : ℕ) : ℕ × ℕ :=
  let e12L := loMul36 eA12L (loPow36Split eL e128L i)
  let e12H := hiMul36 eA12H (hiPow36Split eH e128H i)
  let e2L := loMul36 eA2L (loPow36Split eL e128L (4 * i))
  let e2H := hiMul36 eA2H (hiPow36Split eH e128H (4 * i))
  let xL := loMul36 PI_LO36 e2L
  let xH := hiMul36 PI_HI36 e2H
  let ex1 := expSigned36 S0 xL xH
  let ex4 := expSigned36 S0 (4 * xL) (4 * xH)
  let ex9 := expSigned36 S0 (9 * xL) (9 * xH)
  let ex13H := hiMul36 ex1.2 (expNeg36_bracket (12 * xL) (12 * xH)).2
  let t1L := loMul36 (loMul36 xL (4 * xL - 6 * P36)) ex1.1
  let t1H := hiMul36 (hiMul36 xH (4 * xH - 6 * P36)) ex1.2
  let t2L := loMul36 (loMul36 (4 * xL) (4 * (4 * xL) - 6 * P36)) ex4.1
  let t2H := hiMul36 (hiMul36 (4 * xH) (4 * (4 * xH) - 6 * P36)) ex4.2
  let t3L := loMul36 (loMul36 (9 * xL) (4 * (9 * xL) - 6 * P36)) ex9.1
  let t3H := hiMul36 (hiMul36 (9 * xH) (4 * (9 * xH) - 6 * P36)) ex9.2
  (2 * loMul36 e12L (t1L + t2L + t3L), 2 * hiMul36 e12H (t1H + t2H + t3H + ex13H))

private theorem xi_quad_nn_xs {z : ℝ} (hz : 2 ≤ z) : 0 ≤ 4 * z ^ 2 - 6 * z := by
  rw [show 4 * z ^ 2 - 6 * z = z * (4 * z - 6) by ring]
  exact mul_nonneg (by linarith only [hz]) (by linarith only [hz])

theorem xiPhiNode36Shift_sound {S0 eA12L eA12H eA2L eA2H eL eH e128L e128H half_hN i : ℕ} {A : ℝ}
    (ha0 : 0 ≤ A) (hS0 : S0 ≤ 128) (hi : 4 * i < 2 ^ 14)
    (heA12L : (eA12L : ℝ) / (P36 : ℝ) ≤ Real.exp (A / 2))
    (heA12H : Real.exp (A / 2) ≤ (eA12H : ℝ) / (P36 : ℝ))
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * A))
    (heA2H : Real.exp (2 * A) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ)))
    (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ))
    (he128L : (e128L : ℝ) / (P36 : ℝ) ≤ (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128)
    (he128H : (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128 ≤ (e128H : ℝ) / (P36 : ℝ)) :
    let u := A + (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    let p := xiPhiNode36Shift S0 eA12L eA12H eA2L eA2H eL eH e128L e128H i
    (p.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * polyaKernelPhi u ∧
    Real.exp (S0 : ℝ) * polyaKernelPhi u ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  dsimp only
  set u := A + (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have he12_eq : Real.exp (u / 2) = Real.exp (A / 2) * (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ i := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have he2_eq : Real.exp (2 * u) = Real.exp (2 * A) * (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ (4 * i) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have hi_le : i < 2 ^ 14 := by linarith only [hi]
  set e12L := loMul36 eA12L (loPow36Split eL e128L i)
  set e12H := hiMul36 eA12H (hiPow36Split eH e128H i)
  set e2L := loMul36 eA2L (loPow36Split eL e128L (4 * i))
  set e2H := hiMul36 eA2H (hiPow36Split eH e128H (4 * i))
  have he12L : (e12L : ℝ) / (P36 : ℝ) ≤ Real.exp (u / 2) :=
    he12_eq ▸ loMul36_mono heA12L (loPow36Split_le hi_le heL he128L)
  have he12H : Real.exp (u / 2) ≤ (e12H : ℝ) / (P36 : ℝ) :=
    he12_eq ▸ hiMul36_mono (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _) heA12H (hiPow36Split_ge hi_le (Real.exp_pos _).le heH he128H)
  have he2L : (e2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * u) :=
    he2_eq ▸ loMul36_mono heA2L (loPow36Split_le hi heL he128L)
  have he2H : Real.exp (2 * u) ≤ (e2H : ℝ) / (P36 : ℝ) :=
    he2_eq ▸ hiMul36_mono (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _) heA2H (hiPow36Split_ge hi (Real.exp_pos _).le heH he128H)
  set x := Real.pi * Real.exp (2 * u)
  have hx_ge : (3 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_three, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  set xL := loMul36 PI_LO36 e2L; set xH := hiMul36 PI_HI36 e2H
  have hxL : (xL : ℝ) / (P36 : ℝ) ≤ x := loMul36_mono pi_bracket36.1 he2L
  have hxH : x ≤ (xH : ℝ) / (P36 : ℝ) := hiMul36_mono Real.pi_pos.le (Real.exp_pos _).le pi_bracket36.2 he2H
  set ex1 := expSigned36 S0 xL xH
  set ex4 := expSigned36 S0 (4 * xL) (4 * xH)
  set ex9 := expSigned36 S0 (9 * xL) (9 * xH)
  have hex1 := expSigned36_sound hS0 hxL hxH
  have hex4 := expSigned36_sound (xL := 4 * xL) (xH := 4 * xH) (x := 4 * x) hS0
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])
  have hex9 := expSigned36_sound (xL := 9 * xL) (xH := 9 * xH) (x := 9 * x) hS0
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])
  have hex12 := (expNeg36_bracket_sound (xLo := 12 * xL) (xHi := 12 * xH) (x := 12 * x)
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])).2
  set ex13H := hiMul36 ex1.2 (expNeg36_bracket (12 * xL) (12 * xH)).2
  have hex13H : Real.exp (S0 : ℝ) * Real.exp (-(13 * x)) ≤ (ex13H : ℝ) / (P36 : ℝ) := by
    have hsp : Real.exp (S0 : ℝ) * Real.exp (-(13 * x)) = (Real.exp (S0 : ℝ) * Real.exp (-x)) * Real.exp (-(12 * x)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hsp]; exact hiMul36_mono (by positivity) (Real.exp_pos _).le hex1.2 hex12
  have hpoly_br : ∀ {zL zH : ℕ} {z : ℝ}, (2 : ℝ) ≤ z → (zL : ℝ) / (P36 : ℝ) ≤ z → z ≤ (zH : ℝ) / (P36 : ℝ) →
      ((loMul36 zL (4 * zL - 6 * P36) : ℕ) : ℝ) / (P36 : ℝ) ≤ 4 * z ^ 2 - 6 * z ∧
      4 * z ^ 2 - 6 * z ≤ ((hiMul36 zH (4 * zH - 6 * P36) : ℕ) : ℝ) / (P36 : ℝ) := fun {zL zH z} hz2 hzL hzH => by
    have hfac : 4 * z ^ 2 - 6 * z = z * (4 * z - 6) := by ring
    have h4L : ((4 * zL - 6 * P36 : ℕ) : ℝ) / (P36 : ℝ) ≤ 4 * z - 6 :=
      nat_sub_div_le36_xs (by linarith only [hz2])
        (by push_cast; rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hzL])
    have h4H : 4 * z - 6 ≤ ((4 * zH - 6 * P36 : ℕ) : ℝ) / (P36 : ℝ) :=
      le_nat_sub_div36_xs
        (by push_cast; rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hzH])
    rw [hfac]; exact ⟨loMul36_mono hzL h4L, hiMul36_mono (by linarith only [hz2]) (by linarith only [hz2]) hzH h4H⟩
  have hp1 := hpoly_br (by linarith only [hx_ge]) hxL hxH
  have hp2 := hpoly_br (zL := 4 * xL) (zH := 4 * xH) (z := 4 * x) (by linarith only [hx_ge])
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])
  have hp3 := hpoly_br (zL := 9 * xL) (zH := 9 * xH) (z := 9 * x) (by linarith only [hx_ge])
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])
  set t1L := loMul36 (loMul36 xL (4 * xL - 6 * P36)) ex1.1
  set t1H := hiMul36 (hiMul36 xH (4 * xH - 6 * P36)) ex1.2
  set t2L := loMul36 (loMul36 (4 * xL) (4 * (4 * xL) - 6 * P36)) ex4.1
  set t2H := hiMul36 (hiMul36 (4 * xH) (4 * (4 * xH) - 6 * P36)) ex4.2
  set t3L := loMul36 (loMul36 (9 * xL) (4 * (9 * xL) - 6 * P36)) ex9.1
  set t3H := hiMul36 (hiMul36 (9 * xH) (4 * (9 * xH) - 6 * P36)) ex9.2
  have ht1L := loMul36_mono hp1.1 hex1.1
  have ht1H := hiMul36_mono (xi_quad_nn_xs (by linarith only [hx_ge])) (by positivity) hp1.2 hex1.2
  have ht2L := loMul36_mono hp2.1 hex4.1
  have ht2H := hiMul36_mono (xi_quad_nn_xs (by linarith only [hx_ge])) (by positivity) hp2.2 hex4.2
  have ht3L := loMul36_mono hp3.1 hex9.1
  have ht3H := hiMul36_mono (xi_quad_nn_xs (by linarith only [hx_ge])) (by positivity) hp3.2 hex9.2
  obtain ⟨r, hr0, hr_le, hphi_split⟩ := xi_inner_series_split36_rel hu0
  set innerS := (4 * x ^ 2 - 6 * x) * (Real.exp (S0 : ℝ) * Real.exp (-x)) +
    (4 * (4 * x) ^ 2 - 6 * (4 * x)) * (Real.exp (S0 : ℝ) * Real.exp (-(4 * x))) +
    (4 * (9 * x) ^ 2 - 6 * (9 * x)) * (Real.exp (S0 : ℝ) * Real.exp (-(9 * x))) + Real.exp (S0 : ℝ) * r
  have hphi_shift : Real.exp (S0 : ℝ) * polyaKernelPhi u = 2 * Real.exp (u / 2) * innerS := by
    rw [hphi_split]; dsimp only [innerS, x]; ring
  have hinner_nn : 0 ≤ innerS :=
    add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (xi_quad_nn_xs (by linarith only [hx_ge])) (by positivity))
      (mul_nonneg (xi_quad_nn_xs (by linarith only [hx_ge])) (by positivity)))
      (mul_nonneg (xi_quad_nn_xs (by linarith only [hx_ge])) (by positivity))) (mul_nonneg (Real.exp_pos _).le hr0)
  have hlo_in : ((t1L + t2L + t3L : ℕ) : ℝ) / (P36 : ℝ) ≤ innerS := by
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; dsimp only [innerS]
    linarith only [ht1L, ht2L, ht3L, mul_nonneg (Real.exp_pos (S0 : ℝ)).le hr0]
  have hhi_in : innerS ≤ ((t1H + t2H + t3H + ex13H : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div]; dsimp only [innerS]
    linarith only [ht1H, ht2H, ht3H, mul_le_mul_of_nonneg_left hr_le (Real.exp_pos (S0 : ℝ)).le, hex13H]
  have hpair : xiPhiNode36Shift S0 eA12L eA12H eA2L eA2H eL eH e128L e128H i =
      (2 * loMul36 e12L (t1L + t2L + t3L), 2 * hiMul36 e12H (t1H + t2H + t3H + ex13H)) := rfl
  have h1 := mul_le_mul_of_nonneg_left (loMul36_mono he12L hlo_in) (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left (hiMul36_mono (Real.exp_pos _).le hinner_nn he12H hhi_in) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hpair, hphi_shift]; dsimp only
  refine ⟨?_, ?_⟩
  · calc ((2 * loMul36 e12L (t1L + t2L + t3L) : ℕ) : ℝ) / (P36 : ℝ)
        = 2 * (((loMul36 e12L (t1L + t2L + t3L) : ℕ) : ℝ) / (P36 : ℝ)) := by push_cast; ring
      _ ≤ 2 * (Real.exp (u / 2) * innerS) := h1
      _ = 2 * Real.exp (u / 2) * innerS := by ring
  · calc 2 * Real.exp (u / 2) * innerS
        = 2 * (Real.exp (u / 2) * innerS) := by ring
      _ ≤ 2 * (((hiMul36 e12H (t1H + t2H + t3H + ex13H) : ℕ) : ℝ) / (P36 : ℝ)) := h2
      _ = ((2 * hiMul36 e12H (t1H + t2H + t3H + ex13H) : ℕ) : ℝ) / (P36 : ℝ) := by push_cast; ring

def xiBandPacked36Shift (S0 kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH e128L e128H i : ℕ) : List ℕ :=
  let uN := aN + i * hN
  let phi := xiPhiNode36Shift S0 eA12L eA12H eA2L eA2H eL eH e128L e128H i
  let wLo := (cDen * uN) / cNum; let wHi := ceilDiv (cDen * uN) cNum
  powMulListLo36 (loSq36 wLo) phi.1 m (loPow36 9 wLo (2 * kStart)) ++
    powMulListHi36 (hiSq36 wHi) phi.2 m (hiPow36 9 wHi (2 * kStart))

private theorem powMulListLo36_len_xs (w2Lo phiLo : ℕ) : ∀ (m pLo : ℕ), (powMulListLo36 w2Lo phiLo m pLo).length = m
  | 0, _ => rfl
  | m + 1, pLo => by simp [powMulListLo36, powMulListLo36_len_xs w2Lo phiLo m]

private theorem powMulListLo36_sound_xs {w2Lo phiLo : ℕ} {w2 phi : ℝ}
    (hw2 : (w2Lo : ℝ) / (P36 : ℝ) ≤ w2) (hphi : (phiLo : ℝ) / (P36 : ℝ) ≤ phi) :
    ∀ (m r pLo : ℕ) {p : ℝ}, r < m → (pLo : ℝ) / (P36 : ℝ) ≤ p →
      (((powMulListLo36 w2Lo phiLo m pLo).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤ p * w2 ^ r * phi
  | 0, _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pLo, p, _, hp => by simp only [powMulListLo36, List.getD_cons_zero, pow_zero, mul_one]; exact loMul36_mono hp hphi
  | m + 1, r + 1, pLo, p, hr, hp => by
      simp only [powMulListLo36, List.getD_cons_succ]
      exact (powMulListLo36_sound_xs hw2 hphi m r (loMul36 pLo w2Lo) (Nat.lt_of_succ_lt_succ hr) (loMul36_mono hp hw2)).trans_eq
        (by rw [pow_succ']; ring)

private theorem powMulListHi36_sound_xs {w2Hi phiHi : ℕ} {w2 phi : ℝ} (hw20 : 0 ≤ w2) (hphi0 : 0 ≤ phi)
    (hw2 : w2 ≤ (w2Hi : ℝ) / (P36 : ℝ)) (hphi : phi ≤ (phiHi : ℝ) / (P36 : ℝ)) :
    ∀ (m r pHi : ℕ) {p : ℝ}, r < m → 0 ≤ p → p ≤ (pHi : ℝ) / (P36 : ℝ) →
      p * w2 ^ r * phi ≤ (((powMulListHi36 w2Hi phiHi m pHi).getD r 0 : ℕ) : ℝ) / (P36 : ℝ)
  | 0, _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pHi, p, _, hp0, hp => by simp only [powMulListHi36, List.getD_cons_zero, pow_zero, mul_one]; exact hiMul36_mono hp0 hphi0 hp hphi
  | m + 1, r + 1, pHi, p, hr, hp0, hp => by
      simp only [powMulListHi36, List.getD_cons_succ]
      have h1 := powMulListHi36_sound_xs hw20 hphi0 hw2 hphi m r (hiMul36 pHi w2Hi) (Nat.lt_of_succ_lt_succ hr)
        (mul_nonneg hp0 hw20) (hiMul36_mono hp0 hw20 hp hw2)
      exact (show p * w2 ^ (r + 1) * phi = (p * w2) * w2 ^ r * phi by rw [pow_succ']; ring) ▸ h1

theorem xi_band_packed_simpson_bracket36_shift
    {S0 kStart m N fuel aN half_hN cNum cDen eA12L eA12H eA2L eA2H eL eH e128L e128H r : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hfuel : 2 * N + 1 ≤ 2 ^ fuel) (h8N : 8 * N < 2 ^ 14) (hS0 : S0 ≤ 128)
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hk512 : 2 * kStart < 512) (hr : r < m)
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hh : (B - A) / (2 * (N : ℝ)) = ((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    (heA12L : (eA12L : ℝ) / (P36 : ℝ) ≤ Real.exp (A / 2)) (heA12H : Real.exp (A / 2) ≤ (eA12H : ℝ) / (P36 : ℝ))
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * A)) (heA2H : Real.exp (2 * A) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ))) (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ))
    (he128L : (e128L : ℝ) / (P36 : ℝ) ≤ (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128)
    (he128H : (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128 ≤ (e128H : ℝ) / (P36 : ℝ)) :
    let hN := 2 * half_hN; let c : ℝ := (cNum : ℝ) / (cDen : ℝ); let k := kStart + r
    let sv := simpRangeVecSum N (xiBandPacked36Shift S0 kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH e128L e128H) fuel 0 (2 * N + 1)
    let sLo := (sv.getD r 0 * hN) / (3 * P36)
    let sHi := (sv.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
    (sLo : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N ∧
    Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N ≤ (sHi : ℝ) / (P36 : ℝ) := by
  dsimp only
  set hN := 2 * half_hN; set g := xiBandPacked36Shift S0 kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH e128L e128H
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ); have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hphi_nn : ∀ u : ℝ, 0 ≤ Real.exp (S0 : ℝ) * polyaKernelPhi u := fun u =>
    mul_nonneg (Real.exp_pos _).le (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le
  have hpts : ∀ i ≤ 2 * N,
      (((g i).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤
        ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * polyaKernelPhi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ)))) ∧
      ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * polyaKernelPhi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ)))) ≤
        ((((g i).drop m).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) := fun i hi => by
    set uN := aN + i * hN; set u := A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))
    have hu_eq : u = (uN : ℝ) / (P36 : ℝ) := by dsimp only [u, uN]; rw [hA]; push_cast; ring
    have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
    have hphi := xiPhiNode36Shift_sound hA0 hS0 (by linarith only [hi, h8N] : 4 * i < 2 ^ 14)
      heA12L heA12H heA2L heA2H heL heH he128L he128H
    have hw_eq : u / c = ((cDen * uN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
      rw [hu_eq]; dsimp only [c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
    have hwLo : (((cDen * uN) / cNum : ℕ) : ℝ) / (P36 : ℝ) ≤ u / c := by
      rw [hw_eq, div_le_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact floorDiv_le_real _ _ hcNum
    have hwHi : u / c ≤ ((ceilDiv (cDen * uN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hw_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact le_ceilDiv_real hcNum
    have hw0 : 0 ≤ u / c := div_nonneg hu0 hc_pos.le
    have hw2Lo : ((loSq36 ((cDen * uN) / cNum) : ℕ) : ℝ) / (P36 : ℝ) ≤ (u / c) ^ 2 := by rw [loSq36_eq, sq]; exact loMul36_mono hwLo hwLo
    have hw2Hi : (u / c) ^ 2 ≤ ((hiSq36 (ceilDiv (cDen * uN) cNum) : ℕ) : ℝ) / (P36 : ℝ) := by rw [hiSq36_eq, sq]; exact hiMul36_mono hw0 hw0 hwHi hwHi
    have hp0Lo := loPow36_le 9 ((cDen * uN) / cNum) (2 * kStart) (by norm_num; linarith) hwLo
    have hp0Hi := hiPow36_ge 9 (ceilDiv (cDen * uN) cNum) (2 * kStart) (by norm_num; linarith) hw0 hwHi
    have hpow_split : (u / c) ^ (2 * (kStart + r)) = (u / c) ^ (2 * kStart) * ((u / c) ^ 2) ^ r := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hlen := powMulListLo36_len_xs (loSq36 ((cDen * uN) / cNum)) (xiPhiNode36Shift S0 eA12L eA12H eA2L eA2H eL eH e128L e128H i).1 m
      (loPow36 9 ((cDen * uN) / cNum) (2 * kStart))
    dsimp only [g, xiBandPacked36Shift]; rw [hpow_split]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hr), ← List.getD_eq_getElem?_getD]
      exact powMulListLo36_sound_xs hw2Lo hphi.1 m r _ hr hp0Lo
    · rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _),
        hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact powMulListHi36_sound_xs (sq_nonneg _) (hphi_nn u) hw2Hi hphi.2 m r _ hr (pow_nonneg hw0 _) hp0Hi
  have hbr := compositeSimpsonAB_bracket36 (f := fun u => (u / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * polyaKernelPhi u))
    hN1 hfuel hh g (fun i => (g i).drop m) hpts
  dsimp only at hbr
  have hdrop_eq : (simpRangeVecSum N (fun i => (g i).drop m) fuel 0 (2 * N + 1)).getD r 0 =
      (simpRangeVecSum N g fuel 0 (2 * N + 1)).getD (m + r) 0 := by
    rw [simpRangeVecSum_getD, simpRangeVecSum_getD]; congr 1; ext i; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hsimp_pull : compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * (Real.exp (S0 : ℝ) * polyaKernelPhi u)) A B N =
      Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) A B N := by
    unfold compositeSimpsonAB
    rw [compositeSimpson_eq_weighted_sum _ hN1, compositeSimpson_eq_weighted_sum _ hN1]
    dsimp only
    calc ((B - A) / (2 * (N : ℝ)) / 3) * ∑ i ∈ Finset.range (2 * N + 1),
            (simpWeight N i : ℝ) * (((A + (i : ℝ) * ((B - A) / (2 * (N : ℝ)))) / c) ^ (2 * (kStart + r)) *
              (Real.exp (S0 : ℝ) * polyaKernelPhi (A + (i : ℝ) * ((B - A) / (2 * (N : ℝ))))))
        = ((B - A) / (2 * (N : ℝ)) / 3) * ∑ i ∈ Finset.range (2 * N + 1),
            Real.exp (S0 : ℝ) * ((simpWeight N i : ℝ) * (((A + (i : ℝ) * ((B - A) / (2 * (N : ℝ)))) / c) ^ (2 * (kStart + r)) *
              polyaKernelPhi (A + (i : ℝ) * ((B - A) / (2 * (N : ℝ)))))) :=
          congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
      _ = Real.exp (S0 : ℝ) * (((B - A) / (2 * (N : ℝ)) / 3) * ∑ i ∈ Finset.range (2 * N + 1),
            (simpWeight N i : ℝ) * (((A + (i : ℝ) * ((B - A) / (2 * (N : ℝ)))) / c) ^ (2 * (kStart + r)) *
              polyaKernelPhi (A + (i : ℝ) * ((B - A) / (2 * (N : ℝ)))))) := by
          rw [← Finset.mul_sum]; ring
  rw [hdrop_eq, hsimp_pull] at hbr; exact hbr

-- ============================================================================
-- SECTION 2: FUSED EXPONENTIAL–TANGENT `M4` SIMPSON ERROR ENGINE (`k ≥ 3`)
-- ============================================================================

private theorem expTaylorHi36_sound_xs {wHi : ℕ} {w : ℝ} (hw0 : 0 ≤ w) (hhi : w ≤ (wHi : ℝ) / (P36 : ℝ)) :
    ∀ d : ℕ,
      let r := expTaylorHi36 wHi d
      (∑ k ∈ Finset.range (d + 1), w ^ k / (Nat.factorial k : ℝ)) ≤ (r.1 : ℝ) / (P36 : ℝ) ∧
      w ^ d ≤ (r.2.1 : ℝ) / (P36 : ℝ) ∧ r.2.2 = Nat.factorial d
  | 0 => by simp [expTaylorHi36, div_self P36_posR.ne']
  | d + 1 => by
    obtain ⟨hs, hp, hf⟩ := expTaylorHi36_sound_xs hw0 hhi d
    dsimp only [expTaylorHi36]
    have hp' : w ^ (d + 1) ≤ ((hiMul36 (expTaylorHi36 wHi d).2.1 wHi : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [pow_succ]; exact hiMul36_mono (pow_nonneg hw0 d) hw0 hp hhi
    have hf' : (expTaylorHi36 wHi d).2.2 * (d + 1) = Nat.factorial (d + 1) := by
      rw [hf, Nat.factorial_succ, mul_comm]
    have hfac_pos : 0 < Nat.factorial (d + 1) := Nat.factorial_pos (d + 1)
    have hdiv : w ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) ≤
        (((hiMul36 (expTaylorHi36 wHi d).2.1 wHi + ((expTaylorHi36 wHi d).2.2 * (d + 1) - 1)) /
          ((expTaylorHi36 wHi d).2.2 * (d + 1)) : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hf']
      have hcd := le_ceilDiv_real (a := hiMul36 (expTaylorHi36 wHi d).2.1 wHi) (b := Nat.factorial (d + 1)) hfac_pos
      unfold ceilDiv at hcd
      have h1 := div_le_div_of_nonneg_right hp' (Nat.cast_pos.mpr hfac_pos).le
      rw [div_right_comm] at h1
      exact h1.trans (div_le_div_of_nonneg_right hcd P36_posR.le)
    refine ⟨?_, hp', hf'⟩
    rw [Finset.sum_range_succ, Nat.cast_add, add_div]; linarith only [hs, hdiv]

/-- Fast shallow `P36` upper bound for `exp(x)` on `0 ≤ x ≤ 2` (`xHi ≤ 2 * P36`):
    `w = x / 16 ≤ 1 / 8`, degree-8 Taylor + `10^{23}` remainder + 4 squarings. -/
def expPos36_hi2 (xHi : ℕ) : ℕ :=
  let wHi := (xHi + 15) / 16
  let s := (expTaylorHi36 wHi 8).1 + 10 ^ 23
  hiSq36 (hiSq36 (hiSq36 (hiSq36 s)))

theorem expPos36_hi2_sound {xHi : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx_cap : xHi ≤ 2 * P36)
    (hx_le : x ≤ (xHi : ℝ) / (P36 : ℝ)) :
    Real.exp x ≤ (expPos36_hi2 xHi : ℝ) / (P36 : ℝ) := by
  unfold expPos36_hi2; dsimp only
  set w : ℝ := x / 16
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hw_le8 : w ≤ 1 / 8 := by
    have h2 : x ≤ 2 := hx_le.trans (by
      have hR : (xHi : ℝ) ≤ 2 * (P36 : ℝ) := by exact_mod_cast hx_cap
      rw [div_le_iff₀ P36_posR]; linarith only [hR])
    dsimp only [w]; linarith only [h2]
  have hw_hi : w ≤ (((xHi + 15) / 16 : ℕ) : ℝ) / (P36 : ℝ) := by
    have hcd := le_ceilDiv_real (a := xHi) (b := 16) (by norm_num); unfold ceilDiv at hcd
    calc w = x / 16 := rfl
      _ ≤ ((xHi : ℝ) / (P36 : ℝ)) / 16 := div_le_div_of_nonneg_right hx_le (by norm_num)
      _ = ((xHi : ℝ) / 16) / (P36 : ℝ) := by ring
      _ ≤ (((xHi + 15) / 16 : ℕ) : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le
  have hT := (expTaylorHi36_sound_xs hw0 hw_hi 8).1
  have hbd := Real.exp_bound (x := w) (by rw [abs_of_nonneg hw0]; linarith only [hw_le8]) (n := 9) (by norm_num)
  have hrem : |w| ^ 9 * (↑(9 + 1) / ((Nat.factorial 9 : ℝ) * 9)) ≤ ((10 ^ 23 : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [abs_of_nonneg hw0]
    have hp9 : w ^ 9 ≤ (1 / 8 : ℝ) ^ 9 := pow_le_pow_left₀ hw0 hw_le8 9
    have hfac9 : (362880 : ℝ) = (Nat.factorial 9 : ℝ) := by norm_num [Nat.factorial]
    unfold P36; rw [← hfac9]; push_cast; norm_num at hp9 ⊢; linarith only [hp9]
  have hew : Real.exp w ≤ (((expTaylorHi36 ((xHi + 15) / 16) 8).1 + 10 ^ 23 : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [Nat.cast_add, add_div]; linarith only [hT, hrem, (abs_le.mp hbd).2]
  have hstep : ∀ {u : ℕ} {z : ℝ}, 0 ≤ z → z ≤ (u : ℝ) / (P36 : ℝ) → z ^ 2 ≤ ((hiSq36 u : ℕ) : ℝ) / (P36 : ℝ) :=
    fun {u z} hz0 hz => by rw [hiSq36_eq, sq]; exact hiMul36_mono hz0 hz0 hz hz
  have r1 := hstep (Real.exp_pos w).le hew
  have r2 := hstep (sq_nonneg _) r1
  have r3 := hstep (sq_nonneg _) r2
  have r4 := hstep (sq_nonneg _) r3
  have h16 : Real.exp x = (((Real.exp w ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [show (((Real.exp w ^ 2) ^ 2) ^ 2) ^ 2 = (Real.exp w) ^ 16 by ring, ← Real.exp_natCast_mul]
    congr 1; dsimp only [w]; push_cast; ring
  exact h16.symm ▸ r4

/-- Fused `P36` upper bound for `exp(E) * ((pwr / (lam * 2.718)) / c)^pwr` (`1 ≤ pwr < 512`, `E ≤ 2 * pwr`). -/
def fusedTangentPow36 (pwr cNum cDen expoHi lamLo : ℕ) : ℕ :=
  let qE := expPos36_hi2 (ceilDiv expoHi pwr)
  let base := ceilDiv (1000 * pwr * cDen * qE * P36) (2718 * cNum * lamLo)
  hiPow36 9 base pwr

theorem fusedTangentPow36_sound {pwr cNum cDen expoHi lamLo : ℕ} {E lam : ℝ}
    (hpwr1 : 1 ≤ pwr) (hpwr512 : pwr < 512) (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hlam_pos : 0 < lamLo)
    (hE_nn : 0 ≤ E) (hE_cap : expoHi ≤ P36 * (2 * pwr)) (hE_le : E ≤ (expoHi : ℝ) / (P36 : ℝ))
    (hlam : (lamLo : ℝ) / (P36 : ℝ) ≤ lam) :
    Real.exp E * (((pwr : ℝ) / (lam * (2718 / 1000 : ℝ))) / ((cNum : ℝ) / (cDen : ℝ))) ^ pwr ≤
      ((fusedTangentPow36 pwr cNum cDen expoHi lamLo : ℕ) : ℝ) / (P36 : ℝ) := by
  unfold fusedTangentPow36; dsimp only
  have hpwrR : (0 : ℝ) < (pwr : ℝ) := Nat.cast_pos.mpr hpwr1
  have hcNumR : (0 : ℝ) < (cNum : ℝ) := Nat.cast_pos.mpr hcNum
  have hcDenR : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hlamLoR : (0 : ℝ) < (lamLo : ℝ) := Nat.cast_pos.mpr hlam_pos
  have hlamR : 0 < lam := lt_of_lt_of_le (div_pos hlamLoR P36_posR) hlam
  have hq_cap : ceilDiv expoHi pwr ≤ 2 * P36 := by
    unfold ceilDiv
    have hlt : pwr - 1 < pwr := Nat.sub_lt hpwr1 (by norm_num)
    calc (expoHi + (pwr - 1)) / pwr
        ≤ (P36 * (2 * pwr) + (pwr - 1)) / pwr := Nat.div_le_div_right (Nat.add_le_add_right hE_cap _)
      _ = ((pwr - 1) + pwr * (2 * P36)) / pwr := by congr 1; ring
      _ = (pwr - 1) / pwr + 2 * P36 := Nat.add_mul_div_left (pwr - 1) (2 * P36) hpwr1
      _ = 2 * P36 := by rw [Nat.div_eq_of_lt hlt, zero_add]
  have hEp_le : E / (pwr : ℝ) ≤ ((ceilDiv expoHi pwr : ℕ) : ℝ) / (P36 : ℝ) := by
    have hcd := le_ceilDiv_real (a := expoHi) (b := pwr) hpwr1
    calc E / (pwr : ℝ) ≤ ((expoHi : ℝ) / (P36 : ℝ)) / (pwr : ℝ) := div_le_div_of_nonneg_right hE_le hpwrR.le
      _ = ((expoHi : ℝ) / (pwr : ℝ)) / (P36 : ℝ) := by ring
      _ ≤ ((ceilDiv expoHi pwr : ℕ) : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le
  set qE := expPos36_hi2 (ceilDiv expoHi pwr)
  have hqE : Real.exp (E / (pwr : ℝ)) ≤ (qE : ℝ) / (P36 : ℝ) :=
    expPos36_hi2_sound (div_nonneg hE_nn hpwrR.le) hq_cap hEp_le
  have hbase : Real.exp (E / (pwr : ℝ)) * (((pwr : ℝ) / (lam * (2718 / 1000 : ℝ))) / ((cNum : ℝ) / (cDen : ℝ))) ≤
      ((ceilDiv (1000 * pwr * cDen * qE * P36) (2718 * cNum * lamLo) : ℕ) : ℝ) / (P36 : ℝ) := by
    have hcd := le_ceilDiv_real (a := 1000 * pwr * cDen * qE * P36) (b := 2718 * cNum * lamLo)
      (Nat.mul_pos (Nat.mul_pos (by norm_num) hcNum) hlam_pos)
    have h1 : ((pwr : ℝ) / (lam * (2718 / 1000 : ℝ))) / ((cNum : ℝ) / (cDen : ℝ)) ≤
        ((pwr : ℝ) / (((lamLo : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ))) / ((cNum : ℝ) / (cDen : ℝ)) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left hpwrR.le (mul_pos (div_pos hlamLoR P36_posR) (by norm_num))
          (mul_le_mul_of_nonneg_right hlam (by norm_num))) (div_pos hcNumR hcDenR).le
    have h2 : Real.exp (E / (pwr : ℝ)) * (((pwr : ℝ) / (lam * (2718 / 1000 : ℝ))) / ((cNum : ℝ) / (cDen : ℝ))) ≤
        ((qE : ℝ) / (P36 : ℝ)) * (((pwr : ℝ) / (((lamLo : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ))) / ((cNum : ℝ) / (cDen : ℝ))) :=
      mul_le_mul hqE h1 (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
    have h3 : ((qE : ℝ) / (P36 : ℝ)) * (((pwr : ℝ) / (((lamLo : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ))) / ((cNum : ℝ) / (cDen : ℝ))) =
        ((1000 * pwr * cDen * qE * P36 : ℕ) : ℝ) / ((2718 * cNum * lamLo : ℕ) : ℝ) / (P36 : ℝ) := by
      push_cast; field_simp [hcNumR.ne', hcDenR.ne', hlamLoR.ne', P36_posR.ne']
    exact h2.trans (h3.trans_le (div_le_div_of_nonneg_right hcd P36_posR.le))
  have hE_eq : Real.exp E = (Real.exp (E / (pwr : ℝ))) ^ pwr := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp [hpwrR.ne']
  rw [hE_eq, ← mul_pow]
  exact hiPow36_ge 9 _ pwr ((show (2 : ℕ) ^ 9 = 512 from rfl) ▸ hpwr512) (by positivity) hbase

def xiScaledM4Check36Fused (S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ) : Bool :=
  let twoA := 2 * loMul36 PI_LO36 e2Lo
  let expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + P36 * S0
  let lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  let tailExpoHi := ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4 + P36 * S0
  Nat.ble 3 k && Nat.blt 0 cNum && Nat.blt 0 cDen && Nat.blt (2 * k) 512 &&
    Nat.ble (P36 / 2) u0N && Nat.ble u0N (3 * P36) &&
    Nat.ble (P36 / 2) utN && Nat.ble utN (3 * P36) &&
    Nat.blt ((P36 / 2) * 25) twoA && Nat.ble expoHi (P36 * (2 * (2 * k - 4))) &&
    Nat.blt 0 lamT && Nat.ble tailExpoHi (P36 * (2 * (2 * k - 4)))

def xiScaledM4Hi36Fused (S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ) : ℕ :=
  let twoA := 2 * loMul36 PI_LO36 e2Lo
  let lam1 := twoA - (P36 / 2) * 5; let lam2 := twoA - (P36 / 2) * 9; let lam3 := twoA - (P36 / 2) * 13
  let lam4 := twoA - (P36 / 2) * 17; let lam5 := twoA - (P36 / 2) * 21; let lam6 := twoA - (P36 / 2) * 25
  let expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + P36 * S0
  let lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  let tailExpoHi := ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4 + P36 * S0
  let pi1 := PI_HI36; let pi2 := hiSq36 pi1; let pi3 := hiMul36 pi2 pi1
  let pi4 := hiSq36 pi2; let pi5 := hiMul36 pi4 pi1; let pi6 := hiSq36 pi3
  let tpM := fun p l => fusedTangentPow36 p cNum cDen expoHi l
  let tpT := fun p => fusedTangentPow36 p cNum cDen tailExpoHi lamT
  let f0 := fun p => 12 * hiMul36 pi1 (tpM p lam1) + 8 * hiMul36 pi2 (tpM p lam2) + 53 * tpT p
  let f1 := fun p => 30 * hiMul36 pi1 (tpM p lam1) + 60 * hiMul36 pi2 (tpM p lam2) + 16 * hiMul36 pi3 (tpM p lam3) + 649 * tpT p
  let f2 := fun p => 75 * hiMul36 pi1 (tpM p lam1) + 330 * hiMul36 pi2 (tpM p lam2) + 224 * hiMul36 pi3 (tpM p lam3) + 32 * hiMul36 pi4 (tpM p lam4) + 11163 * tpT p
  let f3 := fun p => 188 * hiMul36 pi1 (tpM p lam1) + 1635 * hiMul36 pi2 (tpM p lam2) + 2116 * hiMul36 pi3 (tpM p lam3) + 720 * hiMul36 pi4 (tpM p lam4) + 64 * hiMul36 pi5 (tpM p lam5) + 247249 * tpT p
  let f4 := fun p => 469 * hiMul36 pi1 (tpM p lam1) + 7733 * hiMul36 pi2 (tpM p lam2) + 17024 * hiMul36 pi3 (tpM p lam3) + 10352 * hiMul36 pi4 (tpM p lam4) + 2112 * hiMul36 pi5 (tpM p lam5) + 128 * hiMul36 pi6 (tpM p lam6) + 6697879 * tpT p
  let m := 2 * k
  let t0 := ceilDiv (m * (m - 1) * (m - 2) * (m - 3) * f0 (m - 4) * cDen ^ 4) (cNum ^ 4)
  let t1 := ceilDiv (4 * m * (m - 1) * (m - 2) * f1 (m - 3) * cDen ^ 3) (cNum ^ 3)
  let t2 := ceilDiv (6 * m * (m - 1) * f2 (m - 2) * cDen ^ 2) (cNum ^ 2)
  let t3 := ceilDiv (4 * m * f3 (m - 1) * cDen) cNum
  t0 + t1 + t2 + t3 + f4 m

theorem xi_scaled_M4_simpson_err_sound_fused {S0 k N aN bN hN cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hchk : xiScaledM4Check36Fused S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi = true)
    (he2_eq : expPos36_any (2 * u0N) (2 * u0N) = (e2Lo, e2Hi))
    (he2t_eq : expPos36_any (2 * utN) (2 * utN) = (e2tLo, e2tHi))
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hB : B = (bN : ℝ) / (P36 : ℝ)) (hABn : aN ≤ bN)
    (hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ)) :
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    Real.exp (S0 : ℝ) * |(∫ u in A..B, (u / c) ^ (2 * k) * polyaKernelPhi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N| ≤
      (chi4ErrSimpHi36 (xiScaledM4Hi36Fused S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi) (bN - aN) hN : ℝ) / (P36 : ℝ) := by
  dsimp only
  unfold xiScaledM4Check36Fused at hchk; dsimp only at hchk
  obtain ⟨hchk, htailE_b⟩ := bool_and_split hchk; obtain ⟨hchk, hlamT_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hexpo_b⟩ := bool_and_split hchk; obtain ⟨hchk, htwoA_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hut_hi_b⟩ := bool_and_split hchk; obtain ⟨hchk, hut_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0_hi_b⟩ := bool_and_split hchk; obtain ⟨hchk, hu0_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hk512_b⟩ := bool_and_split hchk; obtain ⟨hchk, hcDen_b⟩ := bool_and_split hchk
  obtain ⟨hk3_b, hcNum_b⟩ := bool_and_split hchk
  have hk3 : 3 ≤ k := Nat.le_of_ble_eq_true hk3_b; have hcNum : 0 < cNum := Nat.le_of_ble_eq_true hcNum_b
  have hcDen : 0 < cDen := Nat.le_of_ble_eq_true hcDen_b; have hk512 : 2 * k < 512 := Nat.le_of_ble_eq_true hk512_b
  have hu0_lo : P36 / 2 ≤ u0N := Nat.le_of_ble_eq_true hu0_lo_b; have hu0_hi : u0N ≤ 3 * P36 := Nat.le_of_ble_eq_true hu0_hi_b
  have hut_lo : P36 / 2 ≤ utN := Nat.le_of_ble_eq_true hut_lo_b; have hut_hi : utN ≤ 3 * P36 := Nat.le_of_ble_eq_true hut_hi_b
  have htwoA_gt : (P36 / 2) * 25 < 2 * loMul36 PI_LO36 e2Lo := Nat.le_of_ble_eq_true htwoA_b
  have hexpo_le : hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + P36 * S0 ≤ P36 * (2 * (2 * k - 4)) := Nat.le_of_ble_eq_true hexpo_b
  have hlamT_pos : 0 < (7 * loMul36 PI_LO36 e2tLo) / 2 := Nat.le_of_ble_eq_true hlamT_b
  have htailE_le : ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4 + P36 * S0 ≤ P36 * (2 * (2 * k - 4)) := Nat.le_of_ble_eq_true htailE_b
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have h2u0_ge : P36 ≤ 2 * u0N := by linarith only [hu0_lo, hP36_2]
  have h2ut_ge : P36 ≤ 2 * utN := by linarith only [hut_lo, hP36_2]
  have h2k4_ge2 : 2 ≤ 2 * k - 4 := Nat.le_sub_of_add_le (by linarith only [hk3])
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ); have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAB : A ≤ B := by rw [hA, hB]; exact div_le_div_of_nonneg_right (by exact_mod_cast hABn) P36_posR.le
  set u0 : ℝ := (u0N : ℝ) / (P36 : ℝ); set ut : ℝ := (utN : ℝ) / (P36 : ℝ)
  have h2u0_eq : ((2 * u0N : ℕ) : ℝ) / (P36 : ℝ) = 2 * u0 := by dsimp only [u0]; push_cast; ring
  have he2 := expPos36_any_sound (x := 2 * u0) (by linarith only [hu0_hi] : 2 * u0N ≤ 128 * P36) h2u0_eq.le h2u0_eq.ge; rw [he2_eq] at he2
  have h2ut_eq : ((2 * utN : ℕ) : ℝ) / (P36 : ℝ) = 2 * ut := by dsimp only [ut]; push_cast; ring
  have he2t := expPos36_any_sound (x := 2 * ut) (by linarith only [hut_hi] : 2 * utN ≤ 128 * P36) h2ut_eq.le h2ut_eq.ge; rw [he2t_eq] at he2t
  set twoA := 2 * loMul36 PI_LO36 e2Lo
  have htwoA_le : (twoA : ℝ) / (P36 : ℝ) ≤ 2 * Real.pi * ((e2Lo : ℝ) / (P36 : ℝ)) := by
    dsimp only [twoA]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (loMul36_mono pi_bracket36.1 le_rfl) (by norm_num)
  set expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi) + P36 * S0
  set Em : ℝ := Real.pi * ((2 * u0 - 1) * Real.exp (2 * u0)) + (S0 : ℝ)
  have hEm_nn_le : 0 ≤ Em ∧ Em ≤ (expoHi : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * u0 - 1 = ((2 * u0N - P36 : ℕ) : ℝ) / (P36 : ℝ) := by rw [Nat.cast_sub h2u0_ge, sub_div, div_self P36_posR.ne', h2u0_eq]
    have hm1 := hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2.2.2
    have hexp_le := hiMul36_mono Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_bracket36.2 hm1
    exact ⟨add_nonneg (mul_nonneg Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le)) (Nat.cast_nonneg S0),
      by dsimp only [Em, expoHi]; rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_cancel_left₀ _ P36_posR.ne']; linarith only [hexp_le]⟩
  set lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  have hlamT_le : (lamT : ℝ) / (P36 : ℝ) ≤ 2 * (7 / 4 * Real.pi) * ((e2tLo : ℝ) / (P36 : ℝ)) - 0 := by
    have h1 := floorDiv_le_real (7 * loMul36 PI_LO36 e2tLo) 2 (by norm_num)
    have h2 : (lamT : ℝ) / (P36 : ℝ) ≤ (7 / 2 : ℝ) * (((loMul36 PI_LO36 e2tLo : ℕ) : ℝ) / (P36 : ℝ)) := by
      dsimp only [lamT]; rw [div_le_iff₀ P36_posR]; push_cast at h1
      calc ((7 * loMul36 PI_LO36 e2tLo / 2 : ℕ) : ℝ) ≤ 7 * (loMul36 PI_LO36 e2tLo : ℝ) / 2 := h1
        _ = (7 / 2 : ℝ) * ((loMul36 PI_LO36 e2tLo : ℝ) / (P36 : ℝ)) * (P36 : ℝ) := by field_simp [P36_posR.ne']
    have h3 := mul_le_mul_of_nonneg_left (loMul36_mono pi_bracket36.1 (le_rfl : (e2tLo : ℝ) / (P36 : ℝ) ≤ (e2tLo : ℝ) / (P36 : ℝ))) (by norm_num : (0 : ℝ) ≤ 7 / 2)
    linarith only [h2, h3]
  set tailExpoHi := ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4 + P36 * S0
  set Et : ℝ := 7 / 4 * Real.pi * ((2 * ut - 1) * Real.exp (2 * ut)) + (S0 : ℝ)
  have hEt_nn_le : 0 ≤ Et ∧ Et ≤ (tailExpoHi : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * ut - 1 = ((2 * utN - P36 : ℕ) : ℝ) / (P36 : ℝ) := by rw [Nat.cast_sub h2ut_ge, sub_div, div_self P36_posR.ne', h2ut_eq]
    have hm1 := hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2t.2.2
    have hm2 := hiMul36_mono Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_bracket36.2 hm1
    have hcd := le_ceilDiv_real (a := 7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) (b := 4) (by norm_num)
    have h1 : 7 / 4 * Real.pi * ((2 * ut - 1) * Real.exp (2 * ut)) ≤ ((ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4 : ℕ) : ℝ) / (P36 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 7 / 4)
      have hrew : 7 / 4 * ((hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) : ℝ) / (P36 : ℝ)) =
          ((7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) : ℕ) : ℝ) / 4 / (P36 : ℝ) := by push_cast; ring
      have hle0 : 7 / 4 * Real.pi * ((2 * ut - 1) * Real.exp (2 * ut)) ≤
          ((7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) : ℕ) : ℝ) / 4 / (P36 : ℝ) := by linarith only [hmul, hrew]
      exact hle0.trans (div_le_div_of_nonneg_right hcd P36_posR.le)
    exact ⟨add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le)) (Nat.cast_nonneg S0),
      by dsimp only [Et, tailExpoHi]; rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_cancel_left₀ _ P36_posR.ne']; linarith only [h1]⟩
  have hmain_term : ∀ (p cB : ℕ), 2 * k - 4 ≤ p → p < 512 → cB ≤ 25 → ∀ u : ℝ, 0 ≤ u →
      Real.exp (S0 : ℝ) * ((u / c) ^ p * Real.exp (((cB : ℝ) / 2) * u - Real.pi * Real.exp (2 * u))) ≤
        ((fusedTangentPow36 p cNum cDen expoHi (twoA - (P36 / 2) * cB) : ℕ) : ℝ) / (P36 : ℝ) := fun p cB hp_lo hp_hi hcB u hu => by
    have hp1 : 1 ≤ p := by linarith only [h2k4_ge2, hp_lo]
    have hcBP : (P36 / 2) * cB ≤ (P36 / 2) * 25 := Nat.mul_le_mul_left (P36 / 2) hcB
    have hlam_pos : 0 < twoA - (P36 / 2) * cB := Nat.sub_pos_of_lt (lt_of_le_of_lt hcBP htwoA_gt)
    have hlam_le : ((twoA - (P36 / 2) * cB : ℕ) : ℝ) / (P36 : ℝ) ≤ 2 * Real.pi * ((e2Lo : ℝ) / (P36 : ℝ)) - (cB : ℝ) / 2 := by
      have hP2 : ((P36 / 2 : ℕ) : ℝ) = (P36 : ℝ) / 2 := by
        have : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith only [hP36_2])
        linarith only [this]
      have hdiv2 : (((P36 / 2) * cB : ℕ) : ℝ) / (P36 : ℝ) = (cB : ℝ) / 2 := by
        rw [Nat.cast_mul, hP2]; field_simp [P36_posR.ne']
      rw [Nat.cast_sub (hcBP.trans htwoA_gt.le), sub_div, hdiv2]; linarith only [htwoA_le]
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := (cB : ℝ) / 2) (α := Real.pi)
      (u0 := u0) (e2Lo := (e2Lo : ℝ) / (P36 : ℝ)) (lam := ((twoA - (P36 / 2) * cB : ℕ) : ℝ) / (P36 : ℝ))
      (pref := Real.exp (-(Real.pi * Real.exp (2 * u0) * (1 - 2 * u0)))) Real.pi_pos
      (div_pos (Nat.cast_pos.mpr hlam_pos) P36_posR) he2.2.1 hlam_le le_rfl hu
    have hcap : expoHi ≤ P36 * (2 * p) := hexpo_le.trans (Nat.mul_le_mul_left P36 (Nat.mul_le_mul_left 2 hp_lo))
    have hft := fusedTangentPow36_sound (lam := ((twoA - (P36 / 2) * cB : ℕ) : ℝ) / (P36 : ℝ))
      hp1 hp_hi hcNum hcDen hlam_pos hEm_nn_le.1 hcap hEm_nn_le.2 le_rfl
    have heqE : Real.exp (S0 : ℝ) * Real.exp (-(Real.pi * Real.exp (2 * u0) * (1 - 2 * u0))) = Real.exp Em := by
      rw [← Real.exp_add]; congr 1; dsimp only [Em]; ring
    calc Real.exp (S0 : ℝ) * ((u / c) ^ p * Real.exp (((cB : ℝ) / 2) * u - Real.pi * Real.exp (2 * u)))
        = Real.exp (S0 : ℝ) * (1 / c ^ p) * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - Real.pi * Real.exp (2 * u))) := by rw [div_pow]; ring
      _ ≤ Real.exp (S0 : ℝ) * (1 / c ^ p) * (Real.exp (-(Real.pi * Real.exp (2 * u0) * (1 - 2 * u0))) *
            ((p : ℝ) / (((twoA - (P36 / 2) * cB : ℕ) : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) ^ p) :=
          mul_le_mul_of_nonneg_left htb (by positivity)
      _ = Real.exp Em * (((p : ℝ) / (((twoA - (P36 / 2) * cB : ℕ) : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) / c) ^ p := by
          rw [div_pow, ← heqE]; ring
      _ ≤ ((fusedTangentPow36 p cNum cDen expoHi (twoA - (P36 / 2) * cB) : ℕ) : ℝ) / (P36 : ℝ) := hft
  have htail_term : ∀ (p : ℕ), 2 * k - 4 ≤ p → p < 512 → ∀ u : ℝ, 0 ≤ u →
      Real.exp (S0 : ℝ) * ((u / c) ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((fusedTangentPow36 p cNum cDen tailExpoHi lamT : ℕ) : ℝ) / (P36 : ℝ) := fun p hp_lo hp_hi u hu => by
    have hp1 : 1 ≤ p := by linarith only [h2k4_ge2, hp_lo]
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := 0) (α := 7 / 4 * Real.pi)
      (u0 := ut) (e2Lo := (e2tLo : ℝ) / (P36 : ℝ)) (lam := (lamT : ℝ) / (P36 : ℝ))
      (pref := Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * ut) * (1 - 2 * ut)))) (by positivity)
      (div_pos (Nat.cast_pos.mpr hlamT_pos) P36_posR) he2t.2.1 hlamT_le le_rfl hu
    simp only [zero_mul, zero_sub] at htb
    have hcap : tailExpoHi ≤ P36 * (2 * p) := htailE_le.trans (Nat.mul_le_mul_left P36 (Nat.mul_le_mul_left 2 hp_lo))
    have hft := fusedTangentPow36_sound (lam := (lamT : ℝ) / (P36 : ℝ))
      hp1 hp_hi hcNum hcDen hlamT_pos hEt_nn_le.1 hcap hEt_nn_le.2 le_rfl
    have heqE : Real.exp (S0 : ℝ) * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * ut) * (1 - 2 * ut))) = Real.exp Et := by
      rw [← Real.exp_add]; congr 1; dsimp only [Et]; ring
    calc Real.exp (S0 : ℝ) * ((u / c) ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))))
        = Real.exp (S0 : ℝ) * (1 / c ^ p) * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) := by rw [div_pow]; ring
      _ ≤ Real.exp (S0 : ℝ) * (1 / c ^ p) * (Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * ut) * (1 - 2 * ut))) *
            ((p : ℝ) / ((lamT : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) ^ p) :=
          mul_le_mul_of_nonneg_left htb (by positivity)
      _ = Real.exp Et * (((p : ℝ) / ((lamT : ℝ) / (P36 : ℝ) * (2718 / 1000 : ℝ))) / c) ^ p := by
          rw [div_pow, ← heqE]; ring
      _ ≤ ((fusedTangentPow36 p cNum cDen tailExpoHi lamT : ℕ) : ℝ) / (P36 : ℝ) := hft
  set pi1 := PI_HI36; set pi2 := hiSq36 pi1; set pi3 := hiMul36 pi2 pi1
  set pi4 := hiSq36 pi2; set pi5 := hiMul36 pi4 pi1; set pi6 := hiSq36 pi3
  have hpi1 : Real.pi ≤ (pi1 : ℝ) / (P36 : ℝ) := pi_bracket36.2
  have hpi2 : Real.pi ^ 2 ≤ (pi2 : ℝ) / (P36 : ℝ) := by dsimp only [pi2]; rw [hiSq36_eq, sq]; exact hiMul36_mono Real.pi_pos.le Real.pi_pos.le hpi1 hpi1
  have hpi3 : Real.pi ^ 3 ≤ (pi3 : ℝ) / (P36 : ℝ) := by dsimp only [pi3]; rw [pow_succ]; exact hiMul36_mono (by positivity) Real.pi_pos.le hpi2 hpi1
  have hpi4 : Real.pi ^ 4 ≤ (pi4 : ℝ) / (P36 : ℝ) := by dsimp only [pi4]; rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hpi2 hpi2
  have hpi5 : Real.pi ^ 5 ≤ (pi5 : ℝ) / (P36 : ℝ) := by dsimp only [pi5]; rw [pow_succ]; exact hiMul36_mono (by positivity) Real.pi_pos.le hpi4 hpi1
  have hpi6 : Real.pi ^ 6 ≤ (pi6 : ℝ) / (P36 : ℝ) := by dsimp only [pi6]; rw [hiSq36_eq, show (6 : ℕ) = 3 + 3 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hpi3 hpi3
  set lam1 := twoA - (P36 / 2) * 5; set lam2 := twoA - (P36 / 2) * 9; set lam3 := twoA - (P36 / 2) * 13
  set lam4 := twoA - (P36 / 2) * 17; set lam5 := twoA - (P36 / 2) * 21; set lam6 := twoA - (P36 / 2) * 25
  have hterm_pi : ∀ {p cB piN d : ℕ} {u : ℝ}, 2 * k - 4 ≤ p → p < 512 → cB ≤ 25 → 0 ≤ u → Real.pi ^ d ≤ (piN : ℝ) / (P36 : ℝ) →
      Real.pi ^ d * (Real.exp (S0 : ℝ) * ((u / c) ^ p * Real.exp (((cB : ℝ) / 2) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((hiMul36 piN (fusedTangentPow36 p cNum cDen expoHi (twoA - (P36 / 2) * cB)) : ℕ) : ℝ) / (P36 : ℝ) := fun {p cB piN d u} hp1 hp2 hcB hu hpid =>
    hiMul36_mono (by positivity) (by positivity) hpid (hmain_term p cB hp1 hp2 hcB u hu)
  have hdb := xi_deriv4_exp_envelope
  let tpM := fun p l => fusedTangentPow36 p cNum cDen expoHi l
  let tpT := fun p => fusedTangentPow36 p cNum cDen tailExpoHi lamT
  let f0 := fun p => 12 * hiMul36 pi1 (tpM p lam1) + 8 * hiMul36 pi2 (tpM p lam2) + 53 * tpT p
  let f1 := fun p => 30 * hiMul36 pi1 (tpM p lam1) + 60 * hiMul36 pi2 (tpM p lam2) + 16 * hiMul36 pi3 (tpM p lam3) + 649 * tpT p
  let f2 := fun p => 75 * hiMul36 pi1 (tpM p lam1) + 330 * hiMul36 pi2 (tpM p lam2) + 224 * hiMul36 pi3 (tpM p lam3) + 32 * hiMul36 pi4 (tpM p lam4) + 11163 * tpT p
  let f3 := fun p => 188 * hiMul36 pi1 (tpM p lam1) + 1635 * hiMul36 pi2 (tpM p lam2) + 2116 * hiMul36 pi3 (tpM p lam3) + 720 * hiMul36 pi4 (tpM p lam4) + 64 * hiMul36 pi5 (tpM p lam5) + 247249 * tpT p
  let f4 := fun p => 469 * hiMul36 pi1 (tpM p lam1) + 7733 * hiMul36 pi2 (tpM p lam2) + 17024 * hiMul36 pi3 (tpM p lam3) + 10352 * hiMul36 pi4 (tpM p lam4) + 2112 * hiMul36 pi5 (tpM p lam5) + 128 * hiMul36 pi6 (tpM p lam6) + 6697879 * tpT p
  have hf0_bd : ∀ (p : ℕ) (u : ℝ), 2 * k - 4 ≤ p → p < 512 → 0 ≤ u →
      Real.exp (S0 : ℝ) * ((u / c) ^ p * |polyaKernelPhi u|) ≤ (f0 p : ℝ) / (P36 : ℝ) := fun p u hp1 hp2 hu => by
    have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.1 u hu) (pow_nonneg (div_nonneg hu hc_pos.le) p)) (Real.exp_pos (S0 : ℝ)).le
    have ht1 := hterm_pi (d := 1) hp1 hp2 (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp1 hp2 (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have htt := htail_term p hp1 hp2 u hu
    dsimp only [f0, tpM, tpT]; push_cast; repeat rw [add_div]; repeat rw [mul_div_assoc]
    linarith only [h0, ht1, ht2, htt]
  have hf1_bd : ∀ (p : ℕ) (u : ℝ), 2 * k - 4 ≤ p → p < 512 → 0 ≤ u →
      Real.exp (S0 : ℝ) * ((u / c) ^ p * |xiWSeries xiWP1 u|) ≤ (f1 p : ℝ) / (P36 : ℝ) := fun p u hp1 hp2 hu => by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.1 u hu) (pow_nonneg (div_nonneg hu hc_pos.le) p)) (Real.exp_pos (S0 : ℝ)).le
    have ht1 := hterm_pi (d := 1) hp1 hp2 (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp1 hp2 (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp1 hp2 (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have htt := htail_term p hp1 hp2 u hu
    dsimp only [f1, tpM, tpT]; push_cast; repeat rw [add_div]; repeat rw [mul_div_assoc]
    linarith only [h1, ht1, ht2, ht3, htt]
  have hf2_bd : ∀ (p : ℕ) (u : ℝ), 2 * k - 4 ≤ p → p < 512 → 0 ≤ u →
      Real.exp (S0 : ℝ) * ((u / c) ^ p * |xiWSeries xiWP2 u|) ≤ (f2 p : ℝ) / (P36 : ℝ) := fun p u hp1 hp2 hu => by
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.1 u hu) (pow_nonneg (div_nonneg hu hc_pos.le) p)) (Real.exp_pos (S0 : ℝ)).le
    have ht1 := hterm_pi (d := 1) hp1 hp2 (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp1 hp2 (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp1 hp2 (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp1 hp2 (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have htt := htail_term p hp1 hp2 u hu
    dsimp only [f2, tpM, tpT]; push_cast; repeat rw [add_div]; repeat rw [mul_div_assoc]
    linarith only [h2, ht1, ht2, ht3, ht4, htt]
  have hf3_bd : ∀ (p : ℕ) (u : ℝ), 2 * k - 4 ≤ p → p < 512 → 0 ≤ u →
      Real.exp (S0 : ℝ) * ((u / c) ^ p * |xiWSeries xiWP3 u|) ≤ (f3 p : ℝ) / (P36 : ℝ) := fun p u hp1 hp2 hu => by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.1 u hu) (pow_nonneg (div_nonneg hu hc_pos.le) p)) (Real.exp_pos (S0 : ℝ)).le
    have ht1 := hterm_pi (d := 1) hp1 hp2 (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp1 hp2 (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp1 hp2 (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp1 hp2 (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have ht5 := hterm_pi (d := 5) hp1 hp2 (cB := 21) (by norm_num) hu hpi5; norm_num at ht5
    have htt := htail_term p hp1 hp2 u hu
    dsimp only [f3, tpM, tpT]; push_cast; repeat rw [add_div]; repeat rw [mul_div_assoc]
    linarith only [h3, ht1, ht2, ht3, ht4, ht5, htt]
  have hf4_bd : ∀ (p : ℕ) (u : ℝ), 2 * k - 4 ≤ p → p < 512 → 0 ≤ u →
      Real.exp (S0 : ℝ) * ((u / c) ^ p * |xiWSeries xiWP4 u|) ≤ (f4 p : ℝ) / (P36 : ℝ) := fun p u hp1 hp2 hu => by
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.2 u hu) (pow_nonneg (div_nonneg hu hc_pos.le) p)) (Real.exp_pos (S0 : ℝ)).le
    have ht1 := hterm_pi (d := 1) hp1 hp2 (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp1 hp2 (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp1 hp2 (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp1 hp2 (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have ht5 := hterm_pi (d := 5) hp1 hp2 (cB := 21) (by norm_num) hu hpi5; norm_num at ht5
    have ht6 := hterm_pi (d := 6) hp1 hp2 (cB := 25) (by norm_num) hu hpi6; norm_num at ht6
    have htt := htail_term p hp1 hp2 u hu
    dsimp only [f4, tpM, tpT]; push_cast; repeat rw [add_div]; repeat rw [mul_div_assoc]
    linarith only [h4, ht1, ht2, ht3, ht4, ht5, ht6, htt]
  set M4N := xiScaledM4Hi36Fused S0 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi
  have hdiv_c : ∀ (coeff F d : ℕ), ((coeff : ℝ) * (1 / c ^ d)) * ((F : ℝ) / (P36 : ℝ)) ≤
      ((ceilDiv (coeff * F * cDen ^ d) (cNum ^ d) : ℕ) : ℝ) / (P36 : ℝ) := fun coeff F d => by
    have hcd := le_ceilDiv_real (a := coeff * F * cDen ^ d) (b := cNum ^ d) (pow_pos hcNum d)
    have heq : ((coeff : ℝ) * (1 / c ^ d)) * ((F : ℝ) / (P36 : ℝ)) =
        ((coeff * F * cDen ^ d : ℕ) : ℝ) / ((cNum ^ d : ℕ) : ℝ) / (P36 : ℝ) := by
      have hcNumR : (0 : ℝ) < (cNum : ℝ) := Nat.cast_pos.mpr hcNum
      have hcDenR : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
      dsimp only [c]; rw [div_pow]; push_cast
      field_simp [(pow_pos hcNumR d).ne', (pow_pos hcDenR d).ne', P36_posR.ne']
    rw [heq]; exact div_le_div_of_nonneg_right hcd P36_posR.le
  have hsimp_err : |(∫ u in A..B, (u / c) ^ (2 * k) * polyaKernelPhi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N| ≤
      (((M4N : ℝ) / (P36 : ℝ)) / Real.exp (S0 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
    refine scaled_uPow_simpsonAB_error_ge2 (f0 := polyaKernelPhi) (f1 := xiWSeries xiWP1)
      (f2 := xiWSeries xiWP2) (f3 := xiWSeries xiWP3) (f4 := xiWSeries xiWP4)
      hc_pos hA0 hAB hN1 (by linarith only [hk3]) (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u)
      fun u hu => ?_
    have hu0 : 0 ≤ u := hA0.trans hu.1
    set m := 2 * k
    have hm_ge6 : 6 ≤ m := by dsimp only [m]; linarith only [hk3]
    have hm_lt512 : m < 512 := hk512
    have hm4 : (m - 4) + 4 = m := Nat.sub_add_cancel (by linarith only [hm_ge6])
    have hm3 : (m - 3) + 3 = m := Nat.sub_add_cancel (by linarith only [hm_ge6])
    have hm2 : (m - 2) + 2 = m := Nat.sub_add_cancel (by linarith only [hm_ge6])
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by linarith only [hm_ge6])
    have h0 := hf0_bd (m - 4) u le_rfl (Nat.lt_of_le_of_lt (Nat.sub_le m 4) hm_lt512) hu0
    have h1 := hf1_bd (m - 3) u (Nat.sub_le_sub_left (by norm_num : 3 ≤ 4) m) (Nat.lt_of_le_of_lt (Nat.sub_le m 3) hm_lt512) hu0
    have h2 := hf2_bd (m - 2) u (Nat.sub_le_sub_left (by norm_num : 2 ≤ 4) m) (Nat.lt_of_le_of_lt (Nat.sub_le m 2) hm_lt512) hu0
    have h3 := hf3_bd (m - 1) u (Nat.sub_le_sub_left (by norm_num : 1 ≤ 4) m) (Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm_lt512) hu0
    have h4 := hf4_bd m u (Nat.sub_le m 4) hm_lt512 hu0
    have hterm : ∀ {coeff F d p : ℕ} {v : ℝ}, p + d = m →
        Real.exp (S0 : ℝ) * ((u / c) ^ p * v) ≤ (F : ℝ) / (P36 : ℝ) →
        Real.exp (S0 : ℝ) * (1 / c ^ m) * ((coeff : ℝ) * u ^ p * v) ≤
          ((ceilDiv (coeff * F * cDen ^ d) (cNum ^ d) : ℕ) : ℝ) / (P36 : ℝ) := fun {coeff F d p v} hpd hfv => by
      have hcp : c ^ m = c ^ p * c ^ d := by rw [← hpd, pow_add]
      have hre : Real.exp (S0 : ℝ) * (1 / c ^ m) * ((coeff : ℝ) * u ^ p * v) =
          ((coeff : ℝ) * (1 / c ^ d)) * (Real.exp (S0 : ℝ) * ((u / c) ^ p * v)) := by
        rw [hcp, div_pow u c p]; field_simp [(pow_pos hc_pos p).ne', (pow_pos hc_pos d).ne']
      rw [hre]
      exact (mul_le_mul_of_nonneg_left hfv (by positivity)).trans (hdiv_c coeff F d)
    have ht0 := hterm (coeff := m * (m - 1) * (m - 2) * (m - 3)) (d := 4) hm4 h0
    have ht1 := hterm (coeff := 4 * m * (m - 1) * (m - 2)) (d := 3) hm3 h1
    have ht2 := hterm (coeff := 6 * m * (m - 1)) (d := 2) hm2 h2
    have ht3 := hterm (coeff := 4 * m) (d := 1) hm1 h3
    simp only [pow_one] at ht3
    have ht4 : Real.exp (S0 : ℝ) * (1 / c ^ m) * (u ^ m * |xiWSeries xiWP4 u|) ≤ (f4 m : ℝ) / (P36 : ℝ) := by
      have hre : Real.exp (S0 : ℝ) * (1 / c ^ m) * (u ^ m * |xiWSeries xiWP4 u|) =
          Real.exp (S0 : ℝ) * ((u / c) ^ m * |xiWSeries xiWP4 u|) := by rw [div_pow]; ring
      rwa [hre]
    have hM4_eq : M4N = ceilDiv (m * (m - 1) * (m - 2) * (m - 3) * f0 (m - 4) * cDen ^ 4) (cNum ^ 4) +
        ceilDiv (4 * m * (m - 1) * (m - 2) * f1 (m - 3) * cDen ^ 3) (cNum ^ 3) +
        ceilDiv (6 * m * (m - 1) * f2 (m - 2) * cDen ^ 2) (cNum ^ 2) +
        ceilDiv (4 * m * f3 (m - 1) * cDen) cNum + f4 m := rfl
    have hsum : Real.exp (S0 : ℝ) * (1 / c ^ m) *
        (((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |polyaKernelPhi u| +
          4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |xiWSeries xiWP1 u| +
          6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |xiWSeries xiWP2 u| +
          4 * (m : ℝ) * u ^ (m - 1) * |xiWSeries xiWP3 u| + u ^ m * |xiWSeries xiWP4 u|) ≤ (M4N : ℝ) / (P36 : ℝ) := by
      rw [hM4_eq]; push_cast; repeat rw [add_div]
      push_cast at ht0 ht1 ht2 ht3
      have hexp : Real.exp (S0 : ℝ) * (1 / c ^ m) *
          ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ) * u ^ (m - 4) * |polyaKernelPhi u| +
            4 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) * u ^ (m - 3) * |xiWSeries xiWP1 u| +
            6 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * u ^ (m - 2) * |xiWSeries xiWP2 u| +
            4 * (m : ℝ) * u ^ (m - 1) * |xiWSeries xiWP3 u| + u ^ m * |xiWSeries xiWP4 u|) =
          Real.exp (S0 : ℝ) * (1 / c ^ m) * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ) * u ^ (m - 4) * |polyaKernelPhi u|) +
          Real.exp (S0 : ℝ) * (1 / c ^ m) * (4 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * u ^ (m - 3) * |xiWSeries xiWP1 u|) +
          Real.exp (S0 : ℝ) * (1 / c ^ m) * (6 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * u ^ (m - 2) * |xiWSeries xiWP2 u|) +
          Real.exp (S0 : ℝ) * (1 / c ^ m) * (4 * (m : ℝ) * u ^ (m - 1) * |xiWSeries xiWP3 u|) +
          Real.exp (S0 : ℝ) * (1 / c ^ m) * (u ^ m * |xiWSeries xiWP4 u|) := by ring
      rw [hexp]; linarith only [ht0, ht1, ht2, ht3, ht4]
    have hpos_fac : 0 < Real.exp (S0 : ℝ) * (1 / c ^ m) := by positivity
    dsimp only
    exact le_of_mul_le_mul_left (hsum.trans_eq (by field_simp [(Real.exp_pos (S0 : ℝ)).ne', (pow_pos hc_pos m).ne'])) hpos_fac
  have hmul_err : Real.exp (S0 : ℝ) * |(∫ u in A..B, (u / c) ^ (2 * k) * polyaKernelPhi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N| ≤
      ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
    have h1 := mul_le_mul_of_nonneg_left hsimp_err (Real.exp_pos (S0 : ℝ)).le
    have heq : Real.exp (S0 : ℝ) * ((((M4N : ℝ) / (P36 : ℝ)) / Real.exp (S0 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180) =
        ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by field_simp [(Real.exp_pos (S0 : ℝ)).ne']
    rwa [heq] at h1
  refine hmul_err.trans ?_
  unfold chi4ErrSimpHi36; dsimp only
  have hBA : B - A = ((bN - aN : ℕ) : ℝ) / (P36 : ℝ) := by rw [hA, hB, ← sub_div, Nat.cast_sub hABn]
  have hh2 : ((hN : ℝ) / (P36 : ℝ)) ^ 2 ≤ ((hiSq36 hN : ℕ) : ℝ) / (P36 : ℝ) := by rw [hiSq36_eq, sq]; exact le_hiMul36 hN hN
  have hh4 : ((hN : ℝ) / (P36 : ℝ)) ^ 4 ≤ ((hiSq36 (hiSq36 hN) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hh2 hh2
  have h1 : ((M4N : ℝ) / (P36 : ℝ)) * (B - A) ≤ ((hiMul36 M4N (bN - aN) : ℕ) : ℝ) / (P36 : ℝ) := by rw [hBA]; exact le_hiMul36 M4N (bN - aN)
  have h2 : ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 ≤
      ((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / (P36 : ℝ) := by rw [hh]; exact hiMul36_mono (by positivity) (by positivity) h1 hh4
  have hcd := le_ceilDiv_real (a := hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN))) (b := 180) (by norm_num)
  calc ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180
      ≤ (((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / (P36 : ℝ)) / 180 := div_le_div_of_nonneg_right h2 (by norm_num)
    _ = ((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / 180 / (P36 : ℝ) := by ring
    _ ≤ ((ceilDiv (hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN))) 180 : ℕ) : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le

end

#print axioms expSigned36_sound
#print axioms xiPhiNode36Shift_sound
#print axioms xi_band_packed_simpson_bracket36_shift
#print axioms fusedTangentPow36_sound
#print axioms xi_scaled_M4_simpson_err_sound_fused

end ExactFlickerTheorem.RiemannHypothesis.Research.XiP36ShiftedNodeEngine
