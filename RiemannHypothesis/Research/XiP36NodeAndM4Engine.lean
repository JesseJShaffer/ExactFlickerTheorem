module

public import RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
public import RiemannHypothesis.Research.Chi4P36NodeAndM4Engine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiP36NodeAndM4Engine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds

@[expose] public section

-- ============================================================================
-- SECTION 1: FAST PRECOMPUTED-POWER `xiPhiNode36` & PACKED SIMPSON ENGINE
-- ============================================================================

private theorem nat_sub_div_le36 {a b : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : ((a : ℝ) - (b : ℝ)) / (P36 : ℝ) ≤ s) :
    ((a - b : ℕ) : ℝ) / (P36 : ℝ) ≤ s := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]; exact hs

private theorem le_nat_sub_div36 {a b : ℕ} {s : ℝ} (h : s ≤ ((a : ℝ) - (b : ℝ)) / (P36 : ℝ)) :
    s ≤ ((a - b : ℕ) : ℝ) / (P36 : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]
    exact h.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) P36_posR.le)

/-- Fast precomputed-power `P36` enclosure for `polyaKernelPhi (i * h)` using ONE `expNeg36_bracket`! -/
def xiPhiNode36 (eL eH i : ℕ) : ℕ × ℕ :=
  let e12L := loPow36 13 eL i
  let e12H := hiPow36 13 eH i
  let e2L := loPow36 13 eL (4 * i)
  let e2H := hiPow36 13 eH (4 * i)
  let xL := loMul36 PI_LO36 e2L
  let xH := hiMul36 PI_HI36 e2H
  let ex1 := expNeg36_bracket xL xH
  let ex4L := loSq36 (loSq36 ex1.1)
  let ex4H := hiSq36 (hiSq36 ex1.2)
  let ex9L := loMul36 (loSq36 ex4L) ex1.1
  let ex9H := hiMul36 (hiSq36 ex4H) ex1.2
  let t1L := loMul36 (loMul36 xL (4 * xL - 6 * P36)) ex1.1
  let t1H := hiMul36 (hiMul36 xH (4 * xH - 6 * P36)) ex1.2
  let t2L := loMul36 (loMul36 (4 * xL) (4 * (4 * xL) - 6 * P36)) ex4L
  let t2H := hiMul36 (hiMul36 (4 * xH) (4 * (4 * xH) - 6 * P36)) ex4H
  let t3L := loMul36 (loMul36 (9 * xL) (4 * (9 * xL) - 6 * P36)) ex9L
  let t3H := hiMul36 (hiMul36 (9 * xH) (4 * (9 * xH) - 6 * P36)) ex9H
  (2 * loMul36 e12L (t1L + t2L + t3L), 2 * hiMul36 e12H (t1H + t2H + t3H + 10 ^ 19))

private theorem xi_quad_nonneg {z : ℝ} (hz : 2 ≤ z) : 0 ≤ 4 * z ^ 2 - 6 * z := by
  rw [show 4 * z ^ 2 - 6 * z = z * (4 * z - 6) by ring]
  exact mul_nonneg (by linarith only [hz]) (by linarith only [hz])

theorem xiPhiNode36_sound {eL eH half_hN i : ℕ} (hi : 4 * i < 2 ^ 13)
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ)))
    (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ)) :
    let u := (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    let p := xiPhiNode36 eL eH i
    (p.1 : ℝ) / (P36 : ℝ) ≤ polyaKernelPhi u ∧ polyaKernelPhi u ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  dsimp only
  set u := (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have he12_eq : Real.exp (u / 2) = (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ i := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp only [u]; push_cast; ring
  have he2_eq : Real.exp (2 * u) = (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ (4 * i) := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp only [u]; push_cast; ring
  have hi_le : i < 2 ^ 13 := by linarith only [hi]
  set e12L := loPow36 13 eL i
  set e12H := hiPow36 13 eH i
  set e2L := loPow36 13 eL (4 * i)
  set e2H := hiPow36 13 eH (4 * i)
  have he12L : (e12L : ℝ) / (P36 : ℝ) ≤ Real.exp (u / 2) := he12_eq ▸ loPow36_le 13 eL i hi_le heL
  have he12H : Real.exp (u / 2) ≤ (e12H : ℝ) / (P36 : ℝ) := he12_eq ▸ hiPow36_ge 13 eH i hi_le (Real.exp_pos _).le heH
  have he2L : (e2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * u) := he2_eq ▸ loPow36_le 13 eL (4 * i) hi heL
  have he2H : Real.exp (2 * u) ≤ (e2H : ℝ) / (P36 : ℝ) := he2_eq ▸ hiPow36_ge 13 eH (4 * i) hi (Real.exp_pos _).le heH
  set x := Real.pi * Real.exp (2 * u)
  have hx_ge : (3 : ℝ) ≤ x := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith only [hu0])
    dsimp only [x]; nlinarith only [Real.pi_gt_three, h1]
  set xL := loMul36 PI_LO36 e2L
  set xH := hiMul36 PI_HI36 e2H
  have hxL : (xL : ℝ) / (P36 : ℝ) ≤ x := loMul36_mono pi_bracket36.1 he2L
  have hxH : x ≤ (xH : ℝ) / (P36 : ℝ) := hiMul36_mono Real.pi_pos.le (Real.exp_pos _).le pi_bracket36.2 he2H
  set ex1 := expNeg36_bracket xL xH
  have hex1 : (ex1.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ (ex1.2 : ℝ) / (P36 : ℝ) :=
    expNeg36_bracket_sound hxL hxH
  set ex4L := loSq36 (loSq36 ex1.1)
  set ex4H := hiSq36 (hiSq36 ex1.2)
  have hex4L : (ex4L : ℝ) / (P36 : ℝ) ≤ Real.exp (-(4 * x)) := by
    have hsq1 : ((loSq36 ex1.1 : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (-(2 * x)) := by
      rw [loSq36_eq, show Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
      exact loMul36_mono hex1.1 hex1.1
    dsimp only [ex4L]
    rw [loSq36_eq, show Real.exp (-(4 * x)) = Real.exp (-(2 * x)) * Real.exp (-(2 * x)) by rw [← Real.exp_add]; congr 1; ring]
    exact loMul36_mono hsq1 hsq1
  have hex4H : Real.exp (-(4 * x)) ≤ (ex4H : ℝ) / (P36 : ℝ) := by
    have hsq1 : Real.exp (-(2 * x)) ≤ ((hiSq36 ex1.2 : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hiSq36_eq, show Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
      exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le hex1.2 hex1.2
    dsimp only [ex4H]
    rw [hiSq36_eq, show Real.exp (-(4 * x)) = Real.exp (-(2 * x)) * Real.exp (-(2 * x)) by rw [← Real.exp_add]; congr 1; ring]
    exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le hsq1 hsq1
  set ex9L := loMul36 (loSq36 ex4L) ex1.1
  set ex9H := hiMul36 (hiSq36 ex4H) ex1.2
  have hex9L : (ex9L : ℝ) / (P36 : ℝ) ≤ Real.exp (-(9 * x)) := by
    have h8 : ((loSq36 ex4L : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (-(8 * x)) := by
      rw [loSq36_eq, show Real.exp (-(8 * x)) = Real.exp (-(4 * x)) * Real.exp (-(4 * x)) by rw [← Real.exp_add]; congr 1; ring]
      exact loMul36_mono hex4L hex4L
    dsimp only [ex9L]
    rw [show Real.exp (-(9 * x)) = Real.exp (-(8 * x)) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
    exact loMul36_mono h8 hex1.1
  have hex9H : Real.exp (-(9 * x)) ≤ (ex9H : ℝ) / (P36 : ℝ) := by
    have h8 : Real.exp (-(8 * x)) ≤ ((hiSq36 ex4H : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hiSq36_eq, show Real.exp (-(8 * x)) = Real.exp (-(4 * x)) * Real.exp (-(4 * x)) by rw [← Real.exp_add]; congr 1; ring]
      exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le hex4H hex4H
    dsimp only [ex9H]
    rw [show Real.exp (-(9 * x)) = Real.exp (-(8 * x)) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
    exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le h8 hex1.2
  have hpoly_br : ∀ {zL zH : ℕ} {z : ℝ}, (2 : ℝ) ≤ z → (zL : ℝ) / (P36 : ℝ) ≤ z → z ≤ (zH : ℝ) / (P36 : ℝ) →
      ((loMul36 zL (4 * zL - 6 * P36) : ℕ) : ℝ) / (P36 : ℝ) ≤ 4 * z ^ 2 - 6 * z ∧
      4 * z ^ 2 - 6 * z ≤ ((hiMul36 zH (4 * zH - 6 * P36) : ℕ) : ℝ) / (P36 : ℝ) := fun {zL zH z} hz2 hzL hzH => by
    have hfac : 4 * z ^ 2 - 6 * z = z * (4 * z - 6) := by ring
    have h4L : ((4 * zL - 6 * P36 : ℕ) : ℝ) / (P36 : ℝ) ≤ 4 * z - 6 :=
      nat_sub_div_le36 (by linarith only [hz2])
        (by push_cast; rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hzL])
    have h4H : 4 * z - 6 ≤ ((4 * zH - 6 * P36 : ℕ) : ℝ) / (P36 : ℝ) :=
      le_nat_sub_div36 (by push_cast; rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hzH])
    rw [hfac]; exact ⟨loMul36_mono hzL h4L, hiMul36_mono (by linarith only [hz2]) (by linarith only [hz2]) hzH h4H⟩
  have hp1 := hpoly_br (by linarith only [hx_ge]) hxL hxH
  have hp2 := hpoly_br (zL := 4 * xL) (zH := 4 * xH) (z := 4 * x) (by linarith only [hx_ge])
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])
  have hp3 := hpoly_br (zL := 9 * xL) (zH := 9 * xH) (z := 9 * x) (by linarith only [hx_ge])
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])
  set t1L := loMul36 (loMul36 xL (4 * xL - 6 * P36)) ex1.1
  set t1H := hiMul36 (hiMul36 xH (4 * xH - 6 * P36)) ex1.2
  set t2L := loMul36 (loMul36 (4 * xL) (4 * (4 * xL) - 6 * P36)) ex4L
  set t2H := hiMul36 (hiMul36 (4 * xH) (4 * (4 * xH) - 6 * P36)) ex4H
  set t3L := loMul36 (loMul36 (9 * xL) (4 * (9 * xL) - 6 * P36)) ex9L
  set t3H := hiMul36 (hiMul36 (9 * xH) (4 * (9 * xH) - 6 * P36)) ex9H
  have ht1L : (t1L : ℝ) / (P36 : ℝ) ≤ (4 * x ^ 2 - 6 * x) * Real.exp (-x) := loMul36_mono hp1.1 hex1.1
  have ht1H : (4 * x ^ 2 - 6 * x) * Real.exp (-x) ≤ (t1H : ℝ) / (P36 : ℝ) :=
    hiMul36_mono (xi_quad_nonneg (by linarith only [hx_ge])) (Real.exp_pos _).le hp1.2 hex1.2
  have ht2L : (t2L : ℝ) / (P36 : ℝ) ≤ (4 * (4 * x) ^ 2 - 6 * (4 * x)) * Real.exp (-(4 * x)) := loMul36_mono hp2.1 hex4L
  have ht2H : (4 * (4 * x) ^ 2 - 6 * (4 * x)) * Real.exp (-(4 * x)) ≤ (t2H : ℝ) / (P36 : ℝ) :=
    hiMul36_mono (xi_quad_nonneg (by linarith only [hx_ge])) (Real.exp_pos _).le hp2.2 hex4H
  have ht3L : (t3L : ℝ) / (P36 : ℝ) ≤ (4 * (9 * x) ^ 2 - 6 * (9 * x)) * Real.exp (-(9 * x)) := loMul36_mono hp3.1 hex9L
  have ht3H : (4 * (9 * x) ^ 2 - 6 * (9 * x)) * Real.exp (-(9 * x)) ≤ (t3H : ℝ) / (P36 : ℝ) :=
    hiMul36_mono (xi_quad_nonneg (by linarith only [hx_ge])) (Real.exp_pos _).le hp3.2 hex9H
  obtain ⟨r, hr0, hr_le, hphi_split⟩ := xi_inner_series_split36 hu0
  set inner := (4 * x ^ 2 - 6 * x) * Real.exp (-x) + (4 * (4 * x) ^ 2 - 6 * (4 * x)) * Real.exp (-(4 * x)) +
    (4 * (9 * x) ^ 2 - 6 * (9 * x)) * Real.exp (-(9 * x)) + r
  have hinner_nn : 0 ≤ inner :=
    add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (xi_quad_nonneg (by linarith only [hx_ge])) (Real.exp_pos _).le)
      (mul_nonneg (xi_quad_nonneg (by linarith only [hx_ge])) (Real.exp_pos _).le))
      (mul_nonneg (xi_quad_nonneg (by linarith only [hx_ge])) (Real.exp_pos _).le)) hr0
  have hlo_in : ((t1L + t2L + t3L : ℕ) : ℝ) / (P36 : ℝ) ≤ inner := by
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; dsimp only [inner]; linarith only [ht1L, ht2L, ht3L, hr0]
  have hhi_in : inner ≤ ((t1H + t2H + t3H + 10 ^ 19 : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_div, add_div, add_div]
    dsimp only [inner]; linarith only [ht1H, ht2H, ht3H, hr_le]
  have hpair : xiPhiNode36 eL eH i = (2 * loMul36 e12L (t1L + t2L + t3L), 2 * hiMul36 e12H (t1H + t2H + t3H + 10 ^ 19)) := rfl
  have h1 := mul_le_mul_of_nonneg_left (loMul36_mono he12L hlo_in) (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left (hiMul36_mono (Real.exp_pos _).le hinner_nn he12H hhi_in) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hpair, hphi_split]; dsimp only
  refine ⟨?_, ?_⟩
  · calc ((2 * loMul36 e12L (t1L + t2L + t3L) : ℕ) : ℝ) / (P36 : ℝ)
        = 2 * (((loMul36 e12L (t1L + t2L + t3L) : ℕ) : ℝ) / (P36 : ℝ)) := by push_cast; ring
      _ ≤ 2 * (Real.exp (u / 2) * inner) := h1
      _ = 2 * Real.exp (u / 2) * inner := by ring
  · calc 2 * Real.exp (u / 2) * inner
        = 2 * (Real.exp (u / 2) * inner) := by ring
      _ ≤ 2 * (((hiMul36 e12H (t1H + t2H + t3H + 10 ^ 19) : ℕ) : ℝ) / (P36 : ℝ)) := h2
      _ = ((2 * hiMul36 e12H (t1H + t2H + t3H + 10 ^ 19) : ℕ) : ℝ) / (P36 : ℝ) := by push_cast; ring

/-- Single-pass packed node vector `[lo_0, ..., lo_{m-1}, hi_0, ..., hi_{m-1}]` for `u^{2k} polyaKernelPhi u`. -/
def xiBandPacked36 (eL eH m hN i : ℕ) : List ℕ :=
  let uN := i * hN
  let phi := xiPhiNode36 eL eH i
  let u2L := loSq36 uN
  let u2H := hiSq36 uN
  powMulListLo36 u2L phi.1 m P36 ++ powMulListHi36 u2H phi.2 m P36

private theorem powMulListLo36_len_x (w2Lo phiLo : ℕ) : ∀ (m pLo : ℕ), (powMulListLo36 w2Lo phiLo m pLo).length = m
  | 0, _ => rfl
  | m + 1, pLo => by simp [powMulListLo36, powMulListLo36_len_x w2Lo phiLo m]

private theorem powMulListLo36_sound_x {w2Lo phiLo : ℕ} {w2 phi : ℝ}
    (hw2 : (w2Lo : ℝ) / (P36 : ℝ) ≤ w2) (hphi : (phiLo : ℝ) / (P36 : ℝ) ≤ phi) :
    ∀ (m r pLo : ℕ) {p : ℝ}, r < m → (pLo : ℝ) / (P36 : ℝ) ≤ p →
      (((powMulListLo36 w2Lo phiLo m pLo).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤ p * w2 ^ r * phi
  | 0, _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pLo, p, _, hp => by simp only [powMulListLo36, List.getD_cons_zero, pow_zero, mul_one]; exact loMul36_mono hp hphi
  | m + 1, r + 1, pLo, p, hr, hp => by
      simp only [powMulListLo36, List.getD_cons_succ]
      exact (powMulListLo36_sound_x hw2 hphi m r (loMul36 pLo w2Lo) (Nat.lt_of_succ_lt_succ hr) (loMul36_mono hp hw2)).trans_eq
        (by rw [pow_succ']; ring)

private theorem powMulListHi36_sound_x {w2Hi phiHi : ℕ} {w2 phi : ℝ} (hw20 : 0 ≤ w2) (hphi0 : 0 ≤ phi)
    (hw2 : w2 ≤ (w2Hi : ℝ) / (P36 : ℝ)) (hphi : phi ≤ (phiHi : ℝ) / (P36 : ℝ)) :
    ∀ (m r pHi : ℕ) {p : ℝ}, r < m → 0 ≤ p → p ≤ (pHi : ℝ) / (P36 : ℝ) →
      p * w2 ^ r * phi ≤ (((powMulListHi36 w2Hi phiHi m pHi).getD r 0 : ℕ) : ℝ) / (P36 : ℝ)
  | 0, _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pHi, p, _, hp0, hp => by simp only [powMulListHi36, List.getD_cons_zero, pow_zero, mul_one]; exact hiMul36_mono hp0 hphi0 hp hphi
  | m + 1, r + 1, pHi, p, hr, hp0, hp => by
      simp only [powMulListHi36, List.getD_cons_succ]
      have h1 := powMulListHi36_sound_x hw20 hphi0 hw2 hphi m r (hiMul36 pHi w2Hi) (Nat.lt_of_succ_lt_succ hr)
        (mul_nonneg hp0 hw20) (hiMul36_mono hp0 hw20 hp hw2)
      exact (show p * w2 ^ (r + 1) * phi = (p * w2) * w2 ^ r * phi by rw [pow_succ']; ring) ▸ h1

/-- Single-pass packed Simpson enclosure for `u^{2r} polyaKernelPhi u` on `[0, B]`. -/
theorem xi_row0_packed_simpson_bracket36 {eL eH half_hN m N fuel r : ℕ} {B : ℝ}
    (hN1 : 1 ≤ N) (hfuel : 2 * N + 1 ≤ 2 ^ fuel) (h4N : 8 * N < 2 ^ 13) (hr : r < m)
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ)))
    (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ))
    (hh : (B - 0) / (2 * (N : ℝ)) = ((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ)) :
    let hN := 2 * half_hN
    let sv := simpRangeVecSum N (xiBandPacked36 eL eH m hN) fuel 0 (2 * N + 1)
    let sLo := (sv.getD r 0 * hN) / (3 * P36)
    let sHi := (sv.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
    (sLo : ℝ) / (P36 : ℝ) ≤ compositeSimpsonAB (fun u => u ^ (2 * r) * polyaKernelPhi u) 0 B N ∧
    compositeSimpsonAB (fun u => u ^ (2 * r) * polyaKernelPhi u) 0 B N ≤ (sHi : ℝ) / (P36 : ℝ) := by
  dsimp only
  set hN := 2 * half_hN
  set g := xiBandPacked36 eL eH m hN
  have hpts : ∀ i ≤ 2 * N,
      (((g i).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤
        (0 + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ^ (2 * r) * polyaKernelPhi (0 + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ∧
      (0 + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ^ (2 * r) * polyaKernelPhi (0 + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ≤
        ((((g i).drop m).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) := fun i hi => by
    simp only [zero_add]
    set u := (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))
    have hu_eq : ((i * hN : ℕ) : ℝ) / (P36 : ℝ) = u := by dsimp only [u]; push_cast; ring
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hphi := xiPhiNode36_sound (by linarith : 4 * i < 2 ^ 13) heL heH
    have hu2L : ((loSq36 (i * hN) : ℕ) : ℝ) / (P36 : ℝ) ≤ u ^ 2 := by rw [loSq36_eq, sq]; exact loMul36_mono hu_eq.le hu_eq.le
    have hu2H : u ^ 2 ≤ ((hiSq36 (i * hN) : ℕ) : ℝ) / (P36 : ℝ) := by rw [hiSq36_eq, sq]; exact hiMul36_mono hu0 hu0 hu_eq.ge hu_eq.ge
    have hpow : u ^ (2 * r) = 1 * (u ^ 2) ^ r := by rw [one_mul, ← pow_mul]
    have hlen : (powMulListLo36 (loSq36 (i * hN)) (xiPhiNode36 eL eH i).1 m P36).length = m := powMulListLo36_len_x _ _ m _
    have h1P : (P36 : ℝ) / (P36 : ℝ) = 1 := div_self P36_posR.ne'
    dsimp only [g, xiBandPacked36]; rw [hpow]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hr), ← List.getD_eq_getElem?_getD]
      exact powMulListLo36_sound_x hu2L hphi.1 m r P36 hr h1P.le
    · rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _),
        hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact powMulListHi36_sound_x (sq_nonneg _) (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le hu2H hphi.2 m r P36 hr zero_le_one h1P.ge
  have hbr := compositeSimpsonAB_bracket36 (f := fun u => u ^ (2 * r) * polyaKernelPhi u) hN1 hfuel hh g (fun i => (g i).drop m) hpts
  dsimp only at hbr
  have hdrop_eq : (simpRangeVecSum N (fun i => (g i).drop m) fuel 0 (2 * N + 1)).getD r 0 =
      (simpRangeVecSum N g fuel 0 (2 * N + 1)).getD (m + r) 0 := by
    rw [simpRangeVecSum_getD, simpRangeVecSum_getD]; congr 1; ext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rwa [hdrop_eq] at hbr

-- ============================================================================
-- SECTION 2: PURE-`ℕ` `xiM4Hi36` TANGENT-LINE `M4` ENGINE (`k ≥ 0`)
-- ============================================================================

private theorem tangentPow36_sound_local {pwr lamLo36 : ℕ} {lam : ℝ}
    (hpwr : pwr < 256) (hlam_pos : 0 < lamLo36) (hlam : (lamLo36 : ℝ) / (P36 : ℝ) ≤ lam) :
    ((pwr : ℝ) / (lam * (2718 / 1000 : ℝ))) ^ pwr ≤ ((tangentPow36 pwr lamLo36 : ℕ) : ℝ) / (P36 : ℝ) := by
  unfold tangentPow36
  by_cases hp0 : pwr = 0
  · subst hp0; simp [div_self P36_posR.ne']
  · have hpb : (pwr == 0) = false := beq_false_of_ne hp0
    simp only [hpb, Bool.false_eq_true, ↓reduceIte]
    have hlamR : (0 : ℝ) < (lamLo36 : ℝ) := Nat.cast_pos.mpr hlam_pos
    have hlam_p : 0 < lam := lt_of_lt_of_le (div_pos hlamR P36_posR) hlam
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
    exact hiPow36_ge 8 _ _ ((show (2 : ℕ) ^ 8 = 256 from rfl) ▸ hpwr) (by positivity) hbase

/-- Pure-`ℕ` `M4` admissibility check for `u^{2k} polyaKernelPhi u` (`u0 ≥ 1/2`, fixed `ut = 1/2`). -/
def xiM4Check36 (k u0N e2Lo e2Hi e2tLo : ℕ) : Bool :=
  let twoA := 2 * loMul36 PI_LO36 e2Lo
  let expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi)
  let lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  Nat.blt (2 * k) 256 && Nat.ble (P36 / 2) u0N && Nat.ble u0N (2 * P36) &&
    Nat.blt ((25 * P36) / 2) twoA && Nat.ble expoHi (128 * P36) && Nat.blt 0 lamT

/-- Pure-`ℕ` tangent-line `M4` envelope for `u^{2k} polyaKernelPhi u` (`k = 0, 1, ≥ 2`). -/
def xiM4Hi36 (k u0N e2Lo e2Hi e2tLo : ℕ) : ℕ :=
  let twoA := 2 * loMul36 PI_LO36 e2Lo
  let lam1 := twoA - (5 * P36) / 2
  let lam2 := twoA - (9 * P36) / 2
  let lam3 := twoA - (13 * P36) / 2
  let lam4 := twoA - (17 * P36) / 2
  let lam5 := twoA - (21 * P36) / 2
  let lam6 := twoA - (25 * P36) / 2
  let expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi)
  let prefMain := (expPos36_any 0 expoHi).2
  let lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  let pi1 := PI_HI36; let pi2 := hiSq36 pi1; let pi3 := hiMul36 pi2 pi1
  let pi4 := hiSq36 pi2; let pi5 := hiMul36 pi4 pi1; let pi6 := hiSq36 pi3
  let f0 := fun p => hiMul36 prefMain (12 * hiMul36 pi1 (tangentPow36 p lam1) + 8 * hiMul36 pi2 (tangentPow36 p lam2)) + 53 * tangentPow36 p lamT
  let f1 := fun p => hiMul36 prefMain (30 * hiMul36 pi1 (tangentPow36 p lam1) + 60 * hiMul36 pi2 (tangentPow36 p lam2) + 16 * hiMul36 pi3 (tangentPow36 p lam3)) + 649 * tangentPow36 p lamT
  let f2 := fun p => hiMul36 prefMain (75 * hiMul36 pi1 (tangentPow36 p lam1) + 330 * hiMul36 pi2 (tangentPow36 p lam2) + 224 * hiMul36 pi3 (tangentPow36 p lam3) + 32 * hiMul36 pi4 (tangentPow36 p lam4)) + 11163 * tangentPow36 p lamT
  let f3 := fun p => hiMul36 prefMain (188 * hiMul36 pi1 (tangentPow36 p lam1) + 1635 * hiMul36 pi2 (tangentPow36 p lam2) + 2116 * hiMul36 pi3 (tangentPow36 p lam3) + 720 * hiMul36 pi4 (tangentPow36 p lam4) + 64 * hiMul36 pi5 (tangentPow36 p lam5)) + 247249 * tangentPow36 p lamT
  let f4 := fun p => hiMul36 prefMain (469 * hiMul36 pi1 (tangentPow36 p lam1) + 7733 * hiMul36 pi2 (tangentPow36 p lam2) + 17024 * hiMul36 pi3 (tangentPow36 p lam3) + 10352 * hiMul36 pi4 (tangentPow36 p lam4) + 2112 * hiMul36 pi5 (tangentPow36 p lam5) + 128 * hiMul36 pi6 (tangentPow36 p lam6)) + 6697879 * tangentPow36 p lamT
  let m := 2 * k
  if k == 0 then f4 0
  else if k == 1 then 12 * f2 0 + 8 * f3 1 + f4 2
  else m * (m - 1) * (m - 2) * (m - 3) * f0 (m - 4) + 4 * m * (m - 1) * (m - 2) * f1 (m - 3) +
    6 * m * (m - 1) * f2 (m - 2) + 4 * m * f3 (m - 1) + f4 m

/-- Soundness of pure-`ℕ` `chi4ErrSimpHi36 (xiM4Hi36 ...) bN hN` on `[0, B]` for ALL `k ≥ 0`! -/
theorem xi_M4_simpson_err_sound {k N bN hN u0N e2Lo e2Hi e2tLo e2tHi : ℕ} {B : ℝ}
    (hN1 : 1 ≤ N) (hchk : xiM4Check36 k u0N e2Lo e2Hi e2tLo = true)
    (he2_eq : expPos36_any (2 * u0N) (2 * u0N) = (e2Lo, e2Hi))
    (he2t_eq : expPos36_any P36 P36 = (e2tLo, e2tHi))
    (hB : B = (bN : ℝ) / (P36 : ℝ))
    (hh : (B - 0) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ)) :
    |(∫ u in (0 : ℝ)..B, u ^ (2 * k) * polyaKernelPhi u) -
      compositeSimpsonAB (fun u => u ^ (2 * k) * polyaKernelPhi u) 0 B N| ≤
      (chi4ErrSimpHi36 (xiM4Hi36 k u0N e2Lo e2Hi e2tLo) bN hN : ℝ) / (P36 : ℝ) := by
  unfold xiM4Check36 at hchk; dsimp only at hchk
  obtain ⟨hchk, hlamT_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hexpoHi_b⟩ := bool_and_split hchk
  obtain ⟨hchk, htwoA_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0_hi_b⟩ := bool_and_split hchk
  obtain ⟨hk256_b, hu0_lo_b⟩ := bool_and_split hchk
  have hk256 : 2 * k < 256 := Nat.le_of_ble_eq_true hk256_b
  have hu0_lo : P36 / 2 ≤ u0N := Nat.le_of_ble_eq_true hu0_lo_b
  have hu0_hi : u0N ≤ 2 * P36 := Nat.le_of_ble_eq_true hu0_hi_b
  have htwoA_gt : (25 * P36) / 2 < 2 * loMul36 PI_LO36 e2Lo := Nat.le_of_ble_eq_true htwoA_b
  have hexpo_le : hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi) ≤ 128 * P36 := Nat.le_of_ble_eq_true hexpoHi_b
  have hlamT_pos : 0 < (7 * loMul36 PI_LO36 e2tLo) / 2 := Nat.le_of_ble_eq_true hlamT_b
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have h2u0_ge : P36 ≤ 2 * u0N := by linarith
  set u0 : ℝ := (u0N : ℝ) / (P36 : ℝ)
  have h2u0_eq : ((2 * u0N : ℕ) : ℝ) / (P36 : ℝ) = 2 * u0 := by dsimp only [u0]; push_cast; ring
  have he2 := expPos36_any_sound (x := 2 * u0) (by linarith : 2 * u0N ≤ 128 * P36) h2u0_eq.le h2u0_eq.ge
  rw [he2_eq] at he2
  have he2t := expPos36_any_sound (xLo := P36) (xHi := P36) (x := 2 * (1 / 2 : ℝ))
    (by unfold P36; norm_num)
    (by rw [div_self P36_posR.ne']; norm_num)
    (by rw [div_self P36_posR.ne']; norm_num)
  rw [he2t_eq] at he2t
  set twoA := 2 * loMul36 PI_LO36 e2Lo
  have htwoA_le : (twoA : ℝ) / (P36 : ℝ) ≤ 2 * Real.pi * ((e2Lo : ℝ) / (P36 : ℝ)) := by
    dsimp only [twoA]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (loMul36_mono pi_bracket36.1 le_rfl) (by norm_num)
  set expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi)
  set prefMain := (expPos36_any 0 expoHi).2
  have hprefMain_ge : Real.exp (-(Real.pi * Real.exp (2 * u0) * (1 - 2 * u0))) ≤ (prefMain : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * u0 - 1 = ((2 * u0N - P36 : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [Nat.cast_sub h2u0_ge, sub_div, div_self P36_posR.ne', h2u0_eq]
    have hmul1 : (2 * u0 - 1) * Real.exp (2 * u0) ≤ ((hiMul36 (2 * u0N - P36) e2Hi : ℕ) : ℝ) / (P36 : ℝ) :=
      hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2.2.2
    have hexp_le : Real.pi * ((2 * u0 - 1) * Real.exp (2 * u0)) ≤ (expoHi : ℝ) / (P36 : ℝ) :=
      hiMul36_mono Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_bracket36.2 hmul1
    have h0le : ((0 : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.pi * ((2 * u0 - 1) * Real.exp (2 * u0)) := by
      rw [Nat.cast_zero, zero_div]; exact mul_nonneg Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le)
    exact (Real.exp_le_exp.mpr (by ring_nf; linarith)).trans (expPos36_any_sound hexpo_le h0le hexp_le).2.2
  set lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  have hlamT_le : (lamT : ℝ) / (P36 : ℝ) ≤ 2 * (7 / 4 * Real.pi) * ((e2tLo : ℝ) / (P36 : ℝ)) - 0 := by
    have h1 := floorDiv_le_real (7 * loMul36 PI_LO36 e2tLo) 2 (by norm_num)
    have h2 : (lamT : ℝ) / (P36 : ℝ) ≤ (7 / 2 : ℝ) * ((loMul36 PI_LO36 e2tLo : ℕ) : ℝ) / (P36 : ℝ) := by
      dsimp only [lamT]; rw [div_le_iff₀ P36_posR]; push_cast at h1
      calc ((7 * loMul36 PI_LO36 e2tLo / 2 : ℕ) : ℝ) ≤ 7 * (loMul36 PI_LO36 e2tLo : ℝ) / 2 := h1
        _ = (7 / 2 : ℝ) * (loMul36 PI_LO36 e2tLo : ℝ) / (P36 : ℝ) * (P36 : ℝ) := by field_simp [P36_posR.ne']
    have h3 : ((loMul36 PI_LO36 e2tLo : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.pi * ((e2tLo : ℝ) / (P36 : ℝ)) :=
      loMul36_mono pi_bracket36.1 le_rfl
    have h4 : (7 / 2 : ℝ) * ((loMul36 PI_LO36 e2tLo : ℕ) : ℝ) / (P36 : ℝ) = (7 / 2 : ℝ) * (((loMul36 PI_LO36 e2tLo : ℕ) : ℝ) / (P36 : ℝ)) := by ring
    linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 7 / 2)]
  have hmain_term : ∀ (p cB : ℕ), p < 256 → cB ≤ 25 → ∀ u : ℝ, 0 ≤ u →
      u ^ p * Real.exp (((cB : ℝ) / 2) * u - Real.pi * Real.exp (2 * u)) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ)) := fun p cB hp hcB u hu => by
    have hcBP : (cB * P36) / 2 ≤ (25 * P36) / 2 := Nat.div_le_div_right (Nat.mul_le_mul_right P36 hcB)
    have hlam_pos : 0 < twoA - (cB * P36) / 2 := Nat.sub_pos_of_lt (lt_of_le_of_lt hcBP htwoA_gt)
    have hlam_le : ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ 2 * Real.pi * ((e2Lo : ℝ) / (P36 : ℝ)) - (cB : ℝ) / 2 := by
      have hdiv2 : (((cB * P36) / 2 : ℕ) : ℝ) = (cB : ℝ) / 2 * (P36 : ℝ) := by
        have h2 : 2 * (cB * (P36 / 2)) = cB * P36 := by
          calc 2 * (cB * (P36 / 2)) = cB * (2 * (P36 / 2)) := by ring
            _ = cB * P36 := by rw [hP36_2]
        have hq : (cB * P36) / 2 = cB * (P36 / 2) := by rw [← h2, Nat.mul_div_cancel_left _ (by norm_num)]
        have hP2 : ((P36 / 2 : ℕ) : ℝ) = (P36 : ℝ) / 2 := by
          have : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith only [hP36_2])
          linarith only [this]
        rw [hq, Nat.cast_mul, hP2]; ring
      rw [Nat.cast_sub (hcBP.trans htwoA_gt.le), sub_div, hdiv2, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [htwoA_le]
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := (cB : ℝ) / 2) (α := Real.pi)
      (u0 := u0) (e2Lo := (e2Lo : ℝ) / (P36 : ℝ)) (lam := ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ))
      (pref := (prefMain : ℝ) / (P36 : ℝ)) Real.pi_pos (div_pos (Nat.cast_pos.mpr hlam_pos) P36_posR)
      he2.2.1 hlam_le hprefMain_ge hu
    exact htb.trans (mul_le_mul_of_nonneg_left (tangentPow36_sound_local hp hlam_pos le_rfl) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  have htail_term : ∀ (p : ℕ), p < 256 → ∀ u : ℝ, 0 ≤ u →
      u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) ≤ (((tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := fun p hp u hu => by
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := 0) (α := 7 / 4 * Real.pi)
      (u0 := 1 / 2) (e2Lo := (e2tLo : ℝ) / (P36 : ℝ)) (lam := (lamT : ℝ) / (P36 : ℝ)) (pref := 1)
      (by positivity) (div_pos (Nat.cast_pos.mpr hlamT_pos) P36_posR) he2t.2.1 hlamT_le
      (by norm_num) hu
    simp only [zero_mul, zero_sub, one_mul] at htb
    exact htb.trans (tangentPow36_sound_local hp hlamT_pos le_rfl)
  set pi1 := PI_HI36; set pi2 := hiSq36 pi1; set pi3 := hiMul36 pi2 pi1
  set pi4 := hiSq36 pi2; set pi5 := hiMul36 pi4 pi1; set pi6 := hiSq36 pi3
  have hpi1 : Real.pi ≤ (pi1 : ℝ) / (P36 : ℝ) := pi_bracket36.2
  have hpi2 : Real.pi ^ 2 ≤ (pi2 : ℝ) / (P36 : ℝ) := by dsimp only [pi2]; rw [hiSq36_eq, sq]; exact hiMul36_mono Real.pi_pos.le Real.pi_pos.le hpi1 hpi1
  have hpi3 : Real.pi ^ 3 ≤ (pi3 : ℝ) / (P36 : ℝ) := by dsimp only [pi3]; rw [pow_succ]; exact hiMul36_mono (by positivity) Real.pi_pos.le hpi2 hpi1
  have hpi4 : Real.pi ^ 4 ≤ (pi4 : ℝ) / (P36 : ℝ) := by dsimp only [pi4]; rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hpi2 hpi2
  have hpi5 : Real.pi ^ 5 ≤ (pi5 : ℝ) / (P36 : ℝ) := by dsimp only [pi5]; rw [pow_succ]; exact hiMul36_mono (by positivity) Real.pi_pos.le hpi4 hpi1
  have hpi6 : Real.pi ^ 6 ≤ (pi6 : ℝ) / (P36 : ℝ) := by dsimp only [pi6]; rw [hiSq36_eq, show (6 : ℕ) = 3 + 3 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hpi3 hpi3
  set lam1 := twoA - (5 * P36) / 2; set lam2 := twoA - (9 * P36) / 2; set lam3 := twoA - (13 * P36) / 2
  set lam4 := twoA - (17 * P36) / 2; set lam5 := twoA - (21 * P36) / 2; set lam6 := twoA - (25 * P36) / 2
  have hterm_pi : ∀ {p cB piN d : ℕ} {u : ℝ}, p < 256 → cB ≤ 25 → 0 ≤ u → Real.pi ^ d ≤ (piN : ℝ) / (P36 : ℝ) →
      Real.pi ^ d * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - Real.pi * Real.exp (2 * u))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((hiMul36 piN (tangentPow36 p (twoA - (cB * P36) / 2)) : ℕ) : ℝ) / (P36 : ℝ)) := by
    intro p cB piN d u hp hcB hu hpid
    have h1 := mul_le_mul hpid (hmain_term p cB hp hcB u hu) (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
    have h2 : ((piN : ℝ) / (P36 : ℝ)) * (((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) =
        ((prefMain : ℝ) / (P36 : ℝ)) * (((piN : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_hiMul36 _ _) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  have hcomb : ∀ {a b : ℕ} {x y : ℝ}, x ≤ ((prefMain : ℝ) / (P36 : ℝ)) * ((a : ℝ) / (P36 : ℝ)) →
      y ≤ (b : ℝ) / (P36 : ℝ) → x + y ≤ ((hiMul36 prefMain a + b : ℕ) : ℝ) / (P36 : ℝ) := fun {a b x y} hx hy => by
    rw [Nat.cast_add, add_div]; exact add_le_add (hx.trans (le_hiMul36 prefMain a)) hy
  have hscale : ∀ (k : ℝ) {x A B : ℝ}, 0 ≤ k → x ≤ A * B → k * x ≤ A * (k * B) := fun k {_ A B} hk hx =>
    (mul_le_mul_of_nonneg_left hx hk).trans_eq (by ring)
  have hdb := xi_deriv4_exp_envelope
  have hf0_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |polyaKernelPhi u| ≤ ((hiMul36 prefMain (12 * hiMul36 pi1 (tangentPow36 p lam1) + 8 * hiMul36 pi2 (tangentPow36 p lam2)) + 53 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h0 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.1 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have htt := htail_term p hp u hu
    have hmain : 12 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        8 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((12 * hiMul36 pi1 (tangentPow36 p lam1) + 8 * hiMul36 pi2 (tangentPow36 p lam2) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; rw [add_div, mul_add, mul_div_assoc, mul_div_assoc]
      exact add_le_add (hscale 12 (by norm_num) ht1) (hscale 8 (by norm_num) ht2)
    have htl : 53 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((53 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact mul_le_mul_of_nonneg_left htt (by norm_num)
    exact h0.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf1_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |xiWSeries xiWP1 u| ≤ ((hiMul36 prefMain (30 * hiMul36 pi1 (tangentPow36 p lam1) + 60 * hiMul36 pi2 (tangentPow36 p lam2) + 16 * hiMul36 pi3 (tangentPow36 p lam3)) + 649 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h1 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.1 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have htt := htail_term p hp u hu
    have hmain : 30 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        60 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        16 * (Real.pi ^ 3 * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((30 * hiMul36 pi1 (tangentPow36 p lam1) + 60 * hiMul36 pi2 (tangentPow36 p lam2) + 16 * hiMul36 pi3 (tangentPow36 p lam3) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (hscale 30 (by norm_num) ht1) (hscale 60 (by norm_num) ht2)) (hscale 16 (by norm_num) ht3)
    have htl : 649 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((649 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact mul_le_mul_of_nonneg_left htt (by norm_num)
    exact h1.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf2_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |xiWSeries xiWP2 u| ≤ ((hiMul36 prefMain (75 * hiMul36 pi1 (tangentPow36 p lam1) + 330 * hiMul36 pi2 (tangentPow36 p lam2) + 224 * hiMul36 pi3 (tangentPow36 p lam3) + 32 * hiMul36 pi4 (tangentPow36 p lam4)) + 11163 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h2 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.1 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have htt := htail_term p hp u hu
    have hmain : 75 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        330 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        224 * (Real.pi ^ 3 * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        32 * (Real.pi ^ 4 * (u ^ p * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((75 * hiMul36 pi1 (tangentPow36 p lam1) + 330 * hiMul36 pi2 (tangentPow36 p lam2) + 224 * hiMul36 pi3 (tangentPow36 p lam3) + 32 * hiMul36 pi4 (tangentPow36 p lam4) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (hscale 75 (by norm_num) ht1) (hscale 330 (by norm_num) ht2)) (hscale 224 (by norm_num) ht3)) (hscale 32 (by norm_num) ht4)
    have htl : 11163 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((11163 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact mul_le_mul_of_nonneg_left htt (by norm_num)
    exact h2.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf3_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |xiWSeries xiWP3 u| ≤ ((hiMul36 prefMain (188 * hiMul36 pi1 (tangentPow36 p lam1) + 1635 * hiMul36 pi2 (tangentPow36 p lam2) + 2116 * hiMul36 pi3 (tangentPow36 p lam3) + 720 * hiMul36 pi4 (tangentPow36 p lam4) + 64 * hiMul36 pi5 (tangentPow36 p lam5)) + 247249 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h3 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.1 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have ht5 := hterm_pi (d := 5) hp (cB := 21) (by norm_num) hu hpi5; norm_num at ht5
    have htt := htail_term p hp u hu
    have hmain : 188 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        1635 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        2116 * (Real.pi ^ 3 * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        720 * (Real.pi ^ 4 * (u ^ p * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        64 * (Real.pi ^ 5 * (u ^ p * Real.exp ((21 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((188 * hiMul36 pi1 (tangentPow36 p lam1) + 1635 * hiMul36 pi2 (tangentPow36 p lam2) + 2116 * hiMul36 pi3 (tangentPow36 p lam3) + 720 * hiMul36 pi4 (tangentPow36 p lam4) + 64 * hiMul36 pi5 (tangentPow36 p lam5) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (add_le_add (hscale 188 (by norm_num) ht1) (hscale 1635 (by norm_num) ht2)) (hscale 2116 (by norm_num) ht3)) (hscale 720 (by norm_num) ht4)) (hscale 64 (by norm_num) ht5)
    have htl : 247249 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((247249 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact mul_le_mul_of_nonneg_left htt (by norm_num)
    exact h3.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf4_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |xiWSeries xiWP4 u| ≤ ((hiMul36 prefMain (469 * hiMul36 pi1 (tangentPow36 p lam1) + 7733 * hiMul36 pi2 (tangentPow36 p lam2) + 17024 * hiMul36 pi3 (tangentPow36 p lam3) + 10352 * hiMul36 pi4 (tangentPow36 p lam4) + 2112 * hiMul36 pi5 (tangentPow36 p lam5) + 128 * hiMul36 pi6 (tangentPow36 p lam6)) + 6697879 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h4 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.2 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have ht5 := hterm_pi (d := 5) hp (cB := 21) (by norm_num) hu hpi5; norm_num at ht5
    have ht6 := hterm_pi (d := 6) hp (cB := 25) (by norm_num) hu hpi6; norm_num at ht6
    have htt := htail_term p hp u hu
    have hmain : 469 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        7733 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        17024 * (Real.pi ^ 3 * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        10352 * (Real.pi ^ 4 * (u ^ p * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        2112 * (Real.pi ^ 5 * (u ^ p * Real.exp ((21 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        128 * (Real.pi ^ 6 * (u ^ p * Real.exp ((25 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((469 * hiMul36 pi1 (tangentPow36 p lam1) + 7733 * hiMul36 pi2 (tangentPow36 p lam2) + 17024 * hiMul36 pi3 (tangentPow36 p lam3) + 10352 * hiMul36 pi4 (tangentPow36 p lam4) + 2112 * hiMul36 pi5 (tangentPow36 p lam5) + 128 * hiMul36 pi6 (tangentPow36 p lam6) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hscale 469 (by norm_num) ht1) (hscale 7733 (by norm_num) ht2)) (hscale 17024 (by norm_num) ht3)) (hscale 10352 (by norm_num) ht4)) (hscale 2112 (by norm_num) ht5)) (hscale 128 (by norm_num) ht6)
    have htl : 6697879 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((6697879 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact mul_le_mul_of_nonneg_left htt (by norm_num)
    exact h4.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set M4N := xiM4Hi36 k u0N e2Lo e2Hi e2tLo
  have hsimp_err : |(∫ u in (0 : ℝ)..B, u ^ (2 * k) * polyaKernelPhi u) -
      compositeSimpsonAB (fun u => u ^ (2 * k) * polyaKernelPhi u) 0 B N| ≤
      ((M4N : ℝ) / (P36 : ℝ)) * (B - 0) * ((B - 0) / (2 * (N : ℝ))) ^ 4 / 180 := by
    rcases k with _ | _ | k'
    · have hfun : (fun u : ℝ => u ^ (2 * 0) * polyaKernelPhi u) = polyaKernelPhi := by ext u; simp
      rw [hfun]
      refine composite_simpsonAB_error_bound (M4 := (M4N : ℝ) / (P36 : ℝ)) hB0 hN1
        (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u) fun u hu => ?_
      have h4 := hf4_bd 0 u (by norm_num) hu.1; simp only [pow_zero, one_mul] at h4; exact h4
    · have hfun : (fun u : ℝ => u ^ (2 * 1) * polyaKernelPhi u) = fun u => (u / 1) ^ 2 * polyaKernelPhi u := by ext u; simp
      rw [hfun]
      refine scaled_uPow_simpsonAB_error_k1 (c := 1) zero_lt_one le_rfl hB0 hN1
        (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u) fun u hu => ?_
      have h2 := hf2_bd 0 u (by norm_num) hu.1; simp only [pow_zero, one_mul] at h2
      have h3 := hf3_bd 1 u (by norm_num) hu.1; simp only [pow_one] at h3
      have h4 := hf4_bd 2 u (by norm_num) hu.1
      have hM4_eq : M4N = 12 * (hiMul36 prefMain (75 * hiMul36 pi1 (tangentPow36 0 lam1) + 330 * hiMul36 pi2 (tangentPow36 0 lam2) + 224 * hiMul36 pi3 (tangentPow36 0 lam3) + 32 * hiMul36 pi4 (tangentPow36 0 lam4)) + 11163 * tangentPow36 0 lamT) +
          8 * (hiMul36 prefMain (188 * hiMul36 pi1 (tangentPow36 1 lam1) + 1635 * hiMul36 pi2 (tangentPow36 1 lam2) + 2116 * hiMul36 pi3 (tangentPow36 1 lam3) + 720 * hiMul36 pi4 (tangentPow36 1 lam4) + 64 * hiMul36 pi5 (tangentPow36 1 lam5)) + 247249 * tangentPow36 1 lamT) +
          (hiMul36 prefMain (469 * hiMul36 pi1 (tangentPow36 2 lam1) + 7733 * hiMul36 pi2 (tangentPow36 2 lam2) + 17024 * hiMul36 pi3 (tangentPow36 2 lam3) + 10352 * hiMul36 pi4 (tangentPow36 2 lam4) + 2112 * hiMul36 pi5 (tangentPow36 2 lam5) + 128 * hiMul36 pi6 (tangentPow36 2 lam6)) + 6697879 * tangentPow36 2 lamT) := rfl
      rw [one_pow, one_mul, hM4_eq, Nat.cast_add, Nat.cast_add, add_div, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_div_assoc, mul_div_assoc, mul_assoc 8]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) (mul_le_mul_of_nonneg_left h3 (by norm_num))) h4
    · set kk := k' + 2
      have hfun : (fun u : ℝ => u ^ (2 * kk) * polyaKernelPhi u) = fun u => (u / 1) ^ (2 * kk) * polyaKernelPhi u := by ext u; simp
      rw [hfun]
      refine scaled_uPow_simpsonAB_error_ge2 (c := 1) (k := kk) zero_lt_one le_rfl hB0 hN1 (by dsimp only [kk]; linarith)
        (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u) fun u hu => ?_
      dsimp only; set m := 2 * kk
      have h0 := hf0_bd (m - 4) u (lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu.1
      have h1 := hf1_bd (m - 3) u (lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu.1
      have h2 := hf2_bd (m - 2) u (lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu.1
      have h3 := hf3_bd (m - 1) u (lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu.1
      have h4 := hf4_bd m u hk256 hu.1
      have hsum5 : ∀ (c0 a0 c1 a1 c2 a2 c3 a3 a4 : ℕ),
          ((c0 * a0 + c1 * a1 + c2 * a2 + c3 * a3 + a4 : ℕ) : ℝ) / (P36 : ℝ) =
            (c0 : ℝ) * ((a0 : ℝ) / (P36 : ℝ)) + (c1 : ℝ) * ((a1 : ℝ) / (P36 : ℝ)) +
            (c2 : ℝ) * ((a2 : ℝ) / (P36 : ℝ)) + (c3 : ℝ) * ((a3 : ℝ) / (P36 : ℝ)) + (a4 : ℝ) / (P36 : ℝ) := by
        intro c0 a0 c1 a1 c2 a2 c3 a3 a4; push_cast; ring
      have hM4_eq : M4N =
          m * (m - 1) * (m - 2) * (m - 3) * (hiMul36 prefMain (12 * hiMul36 pi1 (tangentPow36 (m - 4) lam1) + 8 * hiMul36 pi2 (tangentPow36 (m - 4) lam2)) + 53 * tangentPow36 (m - 4) lamT) +
          4 * m * (m - 1) * (m - 2) * (hiMul36 prefMain (30 * hiMul36 pi1 (tangentPow36 (m - 3) lam1) + 60 * hiMul36 pi2 (tangentPow36 (m - 3) lam2) + 16 * hiMul36 pi3 (tangentPow36 (m - 3) lam3)) + 649 * tangentPow36 (m - 3) lamT) +
          6 * m * (m - 1) * (hiMul36 prefMain (75 * hiMul36 pi1 (tangentPow36 (m - 2) lam1) + 330 * hiMul36 pi2 (tangentPow36 (m - 2) lam2) + 224 * hiMul36 pi3 (tangentPow36 (m - 2) lam3) + 32 * hiMul36 pi4 (tangentPow36 (m - 2) lam4)) + 11163 * tangentPow36 (m - 2) lamT) +
          4 * m * (hiMul36 prefMain (188 * hiMul36 pi1 (tangentPow36 (m - 1) lam1) + 1635 * hiMul36 pi2 (tangentPow36 (m - 1) lam2) + 2116 * hiMul36 pi3 (tangentPow36 (m - 1) lam3) + 720 * hiMul36 pi4 (tangentPow36 (m - 1) lam4) + 64 * hiMul36 pi5 (tangentPow36 (m - 1) lam5)) + 247249 * tangentPow36 (m - 1) lamT) +
          (hiMul36 prefMain (469 * hiMul36 pi1 (tangentPow36 m lam1) + 7733 * hiMul36 pi2 (tangentPow36 m lam2) + 17024 * hiMul36 pi3 (tangentPow36 m lam3) + 10352 * hiMul36 pi4 (tangentPow36 m lam4) + 2112 * hiMul36 pi5 (tangentPow36 m lam5) + 128 * hiMul36 pi6 (tangentPow36 m lam6)) + 6697879 * tangentPow36 m lamT) := rfl
      rw [one_pow, one_mul, hM4_eq, hsum5]
      have hm0 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) (m * (m - 1) * (m - 2) * (m - 3)))
      have hm1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) by positivity)
      have hm2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 6 * ((m * (m - 1) : ℕ) : ℝ) by positivity)
      have hm3 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 4 * (m : ℝ) by positivity)
      have h41 : ((4 * m * (m - 1) * (m - 2) : ℕ) : ℝ) = 4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by push_cast; ring
      have h62 : ((6 * m * (m - 1) : ℕ) : ℝ) = 6 * ((m * (m - 1) : ℕ) : ℝ) := by push_cast; ring
      have h43 : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
      rw [h41, h62, h43]
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (by rw [mul_assoc]; exact hm0) (by rw [mul_assoc]; exact hm1))
        (by rw [mul_assoc]; exact hm2)) (by rw [mul_assoc]; exact hm3)) h4
  refine hsimp_err.trans ?_
  rw [hh, sub_zero, hB]
  have hh2 : ((hN : ℝ) / (P36 : ℝ)) ^ 2 ≤ ((hiSq36 hN : ℕ) : ℝ) / (P36 : ℝ) := by rw [hiSq36_eq, sq]; exact le_hiMul36 hN hN
  have hh4 : ((hN : ℝ) / (P36 : ℝ)) ^ 4 ≤ ((hiSq36 (hiSq36 hN) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hiSq36_eq]; exact hiMul36_mono (sq_nonneg _) (sq_nonneg _) hh2 hh2
  have hp2 := hiMul36_mono (by positivity) (by positivity) (le_hiMul36 M4N bN) hh4
  have h180 := le_ceilDiv_real (a := hiMul36 (hiMul36 M4N bN) (hiSq36 (hiSq36 hN))) (b := 180) (by norm_num)
  unfold chi4ErrSimpHi36; dsimp only
  calc ((M4N : ℝ) / (P36 : ℝ)) * ((bN : ℝ) / (P36 : ℝ)) * ((hN : ℝ) / (P36 : ℝ)) ^ 4 / 180
      ≤ (((hiMul36 (hiMul36 M4N bN) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / (P36 : ℝ)) / 180 := div_le_div_of_nonneg_right hp2 (by norm_num)
    _ = (((hiMul36 (hiMul36 M4N bN) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / 180) / (P36 : ℝ) := div_right_comm _ _ _
    _ ≤ ((ceilDiv (hiMul36 (hiMul36 M4N bN) (hiSq36 (hiSq36 hN))) 180 : ℕ) : ℝ) / (P36 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h180) P36_posR.le

end

#print axioms xiPhiNode36_sound
#print axioms xi_row0_packed_simpson_bracket36
#print axioms xi_M4_simpson_err_sound

end ExactFlickerTheorem.RiemannHypothesis.Research.XiP36NodeAndM4Engine
