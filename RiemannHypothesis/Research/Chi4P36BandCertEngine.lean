module

public import RiemannHypothesis.Research.Chi4P36NodeAndM4Engine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine

@[expose] public section

/-- Soundness of pure-`ℕ` left & right tail bounds `chi4ErrLeftHi36` and `chi4ErrRightHi36`. -/
theorem chi4_scaled_window_tails_nat36 {k aN bN cNum cDen : ℕ} {A B : ℝ}
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hABn : aN < bN) (hbN_le : bN ≤ 3 * P36) (hk255 : 2 * k + 1 < 256)
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hB : B = (bN : ℝ) / (P36 : ℝ))
    (hrate_ok : (3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) bN <
      2 * loMul36 PI4_LO36 (expPos36_any (2 * bN) (2 * bN)).1) :
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    let f : ℝ → ℝ := fun u => (u / c) ^ (2 * k) * chi4Phi u
    let xBLoN := loMul36 PI4_LO36 (expPos36_any (2 * bN) (2 * bN)).1
    let e15BHiN := (expPos36_any ((3 * bN) / 2) ((3 * bN + 1) / 2)).2
    let eNegxBHiN := (expNeg36_bracket xBLoN (xBLoN + 1)).2
    (∫ u in Set.Ioi (0 : ℝ), f u) = (∫ u in (0 : ℝ)..A, f u) + (∫ u in A..B, f u) + ∫ u in Set.Ioi B, f u ∧
    0 ≤ (∫ u in (0 : ℝ)..A, f u) ∧
    (∫ u in (0 : ℝ)..A, f u) ≤ (chi4ErrLeftHi36 k aN cNum cDen : ℝ) / (P36 : ℝ) ∧
    0 ≤ (∫ u in Set.Ioi B, f u) ∧
    (∫ u in Set.Ioi B, f u) ≤ (chi4ErrRightHi36 k bN cNum cDen xBLoN e15BHiN eNegxBHiN : ℝ) / (P36 : ℝ) := by
  dsimp only
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAB : A < B := by rw [hA, hB]; exact div_lt_div_of_pos_right (by exact_mod_cast hABn) P36_posR
  have hb_pos : 0 < bN := lt_of_le_of_lt (Nat.zero_le _) hABn
  have hB_pos : 0 < B := by rw [hB]; exact div_pos (Nat.cast_pos.mpr hb_pos) P36_posR
  have h2B_eq : ((2 * bN : ℕ) : ℝ) / (P36 : ℝ) = 2 * B := by rw [hB]; push_cast; ring
  have he2B := expPos36_any_sound (by linarith : 2 * bN ≤ 128 * P36) h2B_eq.le h2B_eq.ge
  set xBLoN := loMul36 PI4_LO36 (expPos36_any (2 * bN) (2 * bN)).1
  have hxB : (xBLoN : ℝ) / (P36 : ℝ) ≤ (Real.pi / 4) * Real.exp (2 * B) :=
    loMul36_mono pi_div_four_bracket36.1 he2B.2.1
  have h32_hi_le : (3 * bN + 1) / 2 ≤ 128 * P36 :=
    Nat.div_le_of_le_mul (by unfold P36 at hbN_le ⊢; linarith)
  have h32_lo : (((3 * bN) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ (3 / 2 : ℝ) * B := by
    have h1 := floorDiv_le_real (3 * bN) 2 (by norm_num)
    have hcan : (3 / 2 : ℝ) * B * (P36 : ℝ) = 3 * (bN : ℝ) / 2 := by rw [hB]; field_simp [P36_posR.ne']
    rw [div_le_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have h32_hi : (3 / 2 : ℝ) * B ≤ (((3 * bN + 1) / 2 : ℕ) : ℝ) / (P36 : ℝ) := by
    have h1 := le_ceilDiv_real (a := 3 * bN) (b := 2) (by norm_num); unfold ceilDiv at h1
    have hcan : (3 / 2 : ℝ) * B * (P36 : ℝ) = 3 * (bN : ℝ) / 2 := by rw [hB]; field_simp [P36_posR.ne']
    rw [le_div_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have he15B := expPos36_any_sound h32_hi_le h32_lo h32_hi
  set e15BHiN := (expPos36_any ((3 * bN) / 2) ((3 * bN + 1) / 2)).2
  set subN := (3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) bN
  set rateLoN := 2 * xBLoN - subN
  have hrate_pos : 0 < rateLoN := Nat.sub_pos_of_lt hrate_ok
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have hrate_le : (rateLoN : ℝ) / (P36 : ℝ) ≤ 2 * ((xBLoN : ℝ) / (P36 : ℝ)) - 3 / 2 - ((2 * k : ℕ) : ℝ) / B := by
    have h32_eq : (((3 * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) = 3 / 2 := by
      have hq : (3 * P36) / 2 = 3 * (P36 / 2) := by unfold P36; norm_num
      rw [hq]; push_cast
      have hP2 : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith [hP36_2])
      rw [div_eq_iff P36_posR.ne']; linarith
    have h2k_le : ((2 * k : ℕ) : ℝ) / B ≤ ((ceilDiv (2 * k * P36 * P36) bN : ℕ) : ℝ) / (P36 : ℝ) := by
      have hc := le_ceilDiv_real (a := 2 * k * P36 * P36) (b := bN) hb_pos
      have heq : ((2 * k : ℕ) : ℝ) / B = ((2 * k * P36 * P36 : ℕ) : ℝ) / (bN : ℝ) / (P36 : ℝ) := by
        rw [hB]; push_cast; field_simp [(Nat.cast_pos.mpr hb_pos).ne', P36_posR.ne']
      rw [heq]; exact div_le_div_of_nonneg_right hc P36_posR.le
    dsimp only [rateLoN]; rw [Nat.cast_sub hrate_ok.le, sub_div]; dsimp only [subN]
    rw [Nat.cast_add, add_div, h32_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; linarith only [h2k_le]
  have ht := chi4_scaled_window_tails (k := k) hc_pos hA0 hAB hxB he15B.2.2
    (div_pos (Nat.cast_pos.mpr hrate_pos) P36_posR) hrate_le
  dsimp only at ht
  refine ⟨ht.2.1, ht.2.2.1, ?_, ht.2.2.2.2.1, ?_⟩
  · refine ht.2.2.2.1.trans ?_
    unfold chi4ErrLeftHi36
    by_cases ha0 : aN = 0
    · subst ha0; simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
      rw [hA, Nat.cast_zero, zero_div, zero_div, zero_pow (Nat.succ_ne_zero _)]; norm_num
    · have hab : (aN == 0) = false := beq_false_of_ne ha0
      simp only [hab, Bool.false_eq_true, ↓reduceIte]
      have hac_eq : A / c = ((cDen * aN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
        rw [hA]; dsimp only [c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
      have hac_le : A / c ≤ ((ceilDiv (cDen * aN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
        rw [hac_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact le_ceilDiv_real hcNum
      have hpow := hiPow36_ge 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1) (by norm_num; linarith) (div_nonneg hA0 hc_pos.le) hac_le
      have hcd := le_ceilDiv_real (a := 21 * cNum * hiPow36 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1))
        (b := 10 * cDen * (2 * k + 1)) (Nat.mul_pos (Nat.mul_pos (by norm_num) hcDen) (Nat.succ_pos _))
      have heq : (21 / 10 : ℝ) * c * ((hiPow36 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1) : ℕ) : ℝ) / (P36 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) =
          ((21 * cNum * hiPow36 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1) : ℕ) : ℝ) / ((10 * cDen * (2 * k + 1) : ℕ) : ℝ) / (P36 : ℝ) := by
        dsimp only [c]; push_cast; field_simp [(Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
      calc (21 / 10 : ℝ) * c * (A / c) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
          ≤ (21 / 10 : ℝ) * c * (((hiPow36 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1) : ℕ) : ℝ) / (P36 : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
        _ = (21 / 10 : ℝ) * c * ((hiPow36 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1) : ℕ) : ℝ) / (P36 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by ring
        _ = ((21 * cNum * hiPow36 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1) : ℕ) : ℝ) / ((10 * cDen * (2 * k + 1) : ℕ) : ℝ) / (P36 : ℝ) := heq
        _ ≤ ((ceilDiv (21 * cNum * hiPow36 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1)) (10 * cDen * (2 * k + 1)) : ℕ) : ℝ) / (P36 : ℝ) :=
            div_le_div_of_nonneg_right hcd P36_posR.le
  · refine ht.2.2.2.2.2.trans ?_
    unfold chi4ErrRightHi36; dsimp only
    have hbc_eq : B / c = ((cDen * bN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
      rw [hB]; dsimp only [c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
    have hbc_le : B / c ≤ ((ceilDiv (cDen * bN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hbc_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact le_ceilDiv_real hcNum
    have hbc_pow := hiPow36_ge 8 (ceilDiv (cDen * bN) cNum) (2 * k) (by norm_num; linarith) (div_nonneg hB_pos.le hc_pos.le) hbc_le
    have hen := expNeg36_bracket_sound (x := (xBLoN : ℝ) / (P36 : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ xBLoN) P36_posR.le)
    have hprod1 := hiMul36_mono (pow_nonneg (div_nonneg hB_pos.le hc_pos.le) _)
      (div_nonneg (Nat.cast_nonneg e15BHiN) P36_posR.le) hbc_pow
      (le_rfl : (e15BHiN : ℝ) / (P36 : ℝ) ≤ (e15BHiN : ℝ) / (P36 : ℝ))
    have hprod2 := hiMul36_mono (by positivity) (Real.exp_pos _).le hprod1 hen.2
    set num := 8 * hiMul36 (hiMul36 (hiPow36 8 (ceilDiv (cDen * bN) cNum) (2 * k)) e15BHiN) (expNeg36_bracket xBLoN (xBLoN + 1)).2
    have hnum_le : 8 * (B / c) ^ (2 * k) * ((e15BHiN : ℝ) / (P36 : ℝ)) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ))) ≤ (num : ℝ) / (P36 : ℝ) := by
      dsimp only [num]; push_cast; rw [mul_div_assoc, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hprod2) (by norm_num)
    have hcd := le_ceilDiv_real (a := num * P36) (b := rateLoN) hrate_pos
    calc 8 * (B / c) ^ (2 * k) * ((e15BHiN : ℝ) / (P36 : ℝ)) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ))) / ((rateLoN : ℝ) / (P36 : ℝ))
        ≤ ((num : ℝ) / (P36 : ℝ)) / ((rateLoN : ℝ) / (P36 : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (div_pos (Nat.cast_pos.mpr hrate_pos) P36_posR).le
      _ = ((num * P36 : ℕ) : ℝ) / (rateLoN : ℝ) / (P36 : ℝ) := by push_cast; field_simp [(Nat.cast_pos.mpr hrate_pos).ne', P36_posR.ne']
      _ ≤ ((ceilDiv (num * P36) rateLoN : ℕ) : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le

-- ============================================================================
-- SECTION 4: PURE-`ℕ` ROW & BAND HYPERBOLICITY CERTIFIER
-- ============================================================================

/-- Zero-`Nat.sqrt` exact pure-`ℕ` test for `1/√(L/P36) - 1/√(U/P36) ≤ 1` (`O(1)` depth). -/
def checkJumpSq36 (L U : ℕ) : Bool :=
  Nat.ble U L || Nat.ble (P36 * (L + U)) (L * U) ||
    Nat.ble ((P36 * (L + U) - L * U) ^ 2) (4 * P36 * P36 * L * U)

private theorem checkJumpSq36_sound {L U : ℕ} (hL : 0 < L) (hU : 0 < U)
    (hchk : checkJumpSq36 L U = true) :
    1 / Real.sqrt ((L : ℝ) / (P36 : ℝ)) - 1 / Real.sqrt ((U : ℝ) / (P36 : ℝ)) ≤ 1 := by
  set x : ℝ := (L : ℝ) / (P36 : ℝ)
  set y : ℝ := (U : ℝ) / (P36 : ℝ)
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr hL) P36_posR
  have hy : 0 < y := div_pos (Nat.cast_pos.mpr hU) P36_posR
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hprod_pos : 0 < Real.sqrt x * Real.sqrt y := mul_pos hsx hsy
  suffices hgoal : Real.sqrt y - Real.sqrt x ≤ Real.sqrt x * Real.sqrt y by
    rw [div_sub_div _ _ hsx.ne' hsy.ne', one_mul, mul_one, div_le_one hprod_pos]
    exact hgoal
  have hdiff_of_xy : x + y - x * y ≤ 2 * (Real.sqrt x * Real.sqrt y) →
      Real.sqrt y - Real.sqrt x ≤ Real.sqrt x * Real.sqrt y := fun hxy => by
    have h1' : (Real.sqrt y - Real.sqrt x) ^ 2 = y + x - 2 * (Real.sqrt x * Real.sqrt y) := by
      calc (Real.sqrt y - Real.sqrt x) ^ 2
          = (Real.sqrt y) ^ 2 + (Real.sqrt x) ^ 2 - 2 * (Real.sqrt x * Real.sqrt y) := by ring
        _ = y + x - 2 * (Real.sqrt x * Real.sqrt y) := by
            rw [Real.sq_sqrt hy.le, Real.sq_sqrt hx.le]
    have h2' : (Real.sqrt x * Real.sqrt y) ^ 2 = x * y := by
      rw [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    have hsq : (Real.sqrt y - Real.sqrt x) ^ 2 ≤ (Real.sqrt x * Real.sqrt y) ^ 2 := by linarith
    by_contra hlt; push Not at hlt; nlinarith
  unfold checkJumpSq36 at hchk
  rcases Bool.or_eq_true_iff.mp hchk with h12 | h3
  · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
    · have hUL : y ≤ x := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_ble_eq_true h1) P36_posR.le
      have hsr : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hUL
      linarith
    · have hmul : (P36 : ℝ) * ((L : ℝ) + (U : ℝ)) ≤ (L : ℝ) * (U : ℝ) := by
        exact_mod_cast Nat.le_of_ble_eq_true h2
      have hxy : x + y ≤ x * y := by
        dsimp only [x, y]
        rw [← add_div, div_mul_div_comm, div_le_div_iff₀ P36_posR (mul_pos P36_posR P36_posR)]
        nlinarith [P36_posR]
      exact hdiff_of_xy (by linarith)
  · have h3R : (((P36 * (L + U) - L * U : ℕ) : ℝ)) ^ 2 ≤
        4 * (P36 : ℝ) * (P36 : ℝ) * (L : ℝ) * (U : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true h3
    apply hdiff_of_xy
    by_cases hsign : P36 * (L + U) ≤ L * U
    · have hmul : (P36 : ℝ) * ((L : ℝ) + (U : ℝ)) ≤ (L : ℝ) * (U : ℝ) := by exact_mod_cast hsign
      have hxy : x + y ≤ x * y := by
        dsimp only [x, y]
        rw [← add_div, div_mul_div_comm, div_le_div_iff₀ P36_posR (mul_pos P36_posR P36_posR)]
        nlinarith [P36_posR]
      linarith
    · have hlt : L * U ≤ P36 * (L + U) := Nat.le_of_not_ge hsign
      have hcast : ((P36 * (L + U) - L * U : ℕ) : ℝ) =
          (P36 : ℝ) * ((L : ℝ) + (U : ℝ)) - (L : ℝ) * (U : ℝ) := by
        rw [Nat.cast_sub hlt]; push_cast; ring
      rw [hcast] at h3R
      have hsq : (x + y - x * y) ^ 2 ≤ (2 * (Real.sqrt x * Real.sqrt y)) ^ 2 := by
        have hP4 : (0 : ℝ) < (P36 : ℝ) ^ 4 := pow_pos P36_posR 4
        have hlhs : (x + y - x * y) ^ 2 =
            ((P36 : ℝ) * ((L : ℝ) + (U : ℝ)) - (L : ℝ) * (U : ℝ)) ^ 2 / (P36 : ℝ) ^ 4 := by
          dsimp only [x, y]; field_simp [P36_posR.ne']
        have hrhs : (2 * (Real.sqrt x * Real.sqrt y)) ^ 2 =
            (4 * (P36 : ℝ) * (P36 : ℝ) * (L : ℝ) * (U : ℝ)) / (P36 : ℝ) ^ 4 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
          dsimp only [x, y]; field_simp [P36_posR.ne']; norm_num
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right h3R hP4.le
      by_contra hbad; push Not at hbad; nlinarith

def checkRowNat36 (n m0L m0H m1L m1H m2L m2H m3L m3H : ℕ) : Bool :=
  let r0Hi := ceilDiv (P36 * (2 * n + 1) * m0H * m2H) ((2 * n + 3) * m1L * m1L)
  let r0Lo := (P36 * (2 * n + 1) * m0L * m2L) / ((2 * n + 3) * m1H * m1H)
  let r1Hi := ceilDiv (P36 * (2 * n + 3) * m1H * m3H) ((2 * n + 5) * m2L * m2L)
  let r1Lo := (P36 * (2 * n + 3) * m1L * m3L) / ((2 * n + 5) * m2H * m2H)
  let L0 := P36 - r0Hi
  let U0 := P36 - r0Lo
  let L1 := P36 - r1Hi
  let U1 := P36 - r1Lo
  Nat.blt 0 m0L && Nat.blt 0 m1L && Nat.blt 0 m2L && Nat.blt 0 m3L &&
    Nat.blt r0Hi P36 && Nat.blt r1Hi P36 && Nat.ble r0Lo P36 && Nat.ble r1Lo P36 &&
    Nat.blt 0 U0 && Nat.blt 0 U1 &&
    checkJumpSq36 L1 U0 && checkJumpSq36 L0 U1

theorem checkRowNat36_sound {n m0L m0H m1L m1H m2L m2H m3L m3H : ℕ} {c : ℝ}
    (hc : 0 < c) (hchk : checkRowNat36 n m0L m0H m1L m1H m2L m2H m3L m3H = true)
    (hb0 : (m0L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi4Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi4Phi u) ≤ (m0H : ℝ) / (P36 : ℝ))
    (hb1 : (m1L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi4Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi4Phi u) ≤ (m1H : ℝ) / (P36 : ℝ))
    (hb2 : (m2L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi4Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi4Phi u) ≤ (m2H : ℝ) / (P36 : ℝ))
    (hb3 : (m3L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi4Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi4Phi u) ≤ (m3H : ℝ) / (P36 : ℝ)) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 3 n) := by
  unfold checkRowNat36 at hchk; dsimp only at hchk
  obtain ⟨hchk, hj2_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hj1_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hU1_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hU0_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hr1Lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hr0Lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hr1Hi_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hr0Hi_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hm3_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hm2_b⟩ := bool_and_split hchk
  obtain ⟨hm0_b, hm1_b⟩ := bool_and_split hchk
  have hm0 : 0 < m0L := Nat.le_of_ble_eq_true hm0_b
  have hm1 : 0 < m1L := Nat.le_of_ble_eq_true hm1_b
  have hm2 : 0 < m2L := Nat.le_of_ble_eq_true hm2_b
  have hm3 : 0 < m3L := Nat.le_of_ble_eq_true hm3_b
  have hm1H : 0 < m1H := by
    have : (m1L : ℝ) ≤ (m1H : ℝ) := (div_le_div_iff_of_pos_right P36_posR).mp (hb1.1.trans hb1.2)
    exact lt_of_lt_of_le hm1 (by exact_mod_cast this)
  have hm2H : 0 < m2H := by
    have : (m2L : ℝ) ≤ (m2H : ℝ) := (div_le_div_iff_of_pos_right P36_posR).mp (hb2.1.trans hb2.2)
    exact lt_of_lt_of_le hm2 (by exact_mod_cast this)
  set r0Hi := ceilDiv (P36 * (2 * n + 1) * m0H * m2H) ((2 * n + 3) * m1L * m1L)
  set r0Lo := (P36 * (2 * n + 1) * m0L * m2L) / ((2 * n + 3) * m1H * m1H)
  set r1Hi := ceilDiv (P36 * (2 * n + 3) * m1H * m3H) ((2 * n + 5) * m2L * m2L)
  set r1Lo := (P36 * (2 * n + 3) * m1L * m3L) / ((2 * n + 5) * m2H * m2H)
  set L0 := P36 - r0Hi; set U0 := P36 - r0Lo; set L1 := P36 - r1Hi; set U1 := P36 - r1Lo
  have hr0Hi : r0Hi < P36 := Nat.le_of_ble_eq_true hr0Hi_b
  have hr1Hi : r1Hi < P36 := Nat.le_of_ble_eq_true hr1Hi_b
  have hr0Lo : r0Lo ≤ P36 := Nat.le_of_ble_eq_true hr0Lo_b
  have hr1Lo : r1Lo ≤ P36 := Nat.le_of_ble_eq_true hr1Lo_b
  have hL0 : 0 < L0 := Nat.sub_pos_of_lt hr0Hi
  have hL1 : 0 < L1 := Nat.sub_pos_of_lt hr1Hi
  have hU0 : 0 < U0 := Nat.le_of_ble_eq_true hU0_b
  have hU1 : 0 < U1 := Nat.le_of_ble_eq_true hU1_b
  have hS_eq : ∀ k : ℕ, (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * k) * chi4Phi u) =
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) / c ^ (2 * k) := fun k => by
    have hfun : (fun u : ℝ => (u / c) ^ (2 * k) * chi4Phi u) =
        fun u => (1 / c ^ (2 * k)) * (u ^ (2 * k) * chi4Phi u) := by ext u; rw [div_pow]; ring
    rw [hfun, integral_const_mul, one_div_mul_eq_div]
  have hrat_hi : ∀ (a b uH vH dL : ℕ), 0 < b → 0 < dL →
      (((a : ℕ) : ℝ) / ((b : ℕ) : ℝ)) * (((uH : ℝ) / (P36 : ℝ)) * ((vH : ℝ) / (P36 : ℝ))) / ((dL : ℝ) / (P36 : ℝ)) ^ 2 ≤
        ((ceilDiv (P36 * a * uH * vH) (b * dL * dL) : ℕ) : ℝ) / (P36 : ℝ) := fun a b uH vH dL hb hd => by
    have hcd := le_ceilDiv_real (a := P36 * a * uH * vH) (b := b * dL * dL) (Nat.mul_pos (Nat.mul_pos hb hd) hd)
    have heq : (((a : ℕ) : ℝ) / ((b : ℕ) : ℝ)) * (((uH : ℝ) / (P36 : ℝ)) * ((vH : ℝ) / (P36 : ℝ))) / ((dL : ℝ) / (P36 : ℝ)) ^ 2 =
        ((P36 * a * uH * vH : ℕ) : ℝ) / ((b * dL * dL : ℕ) : ℝ) / (P36 : ℝ) := by
      push_cast; field_simp [(Nat.cast_pos.mpr hb).ne', (Nat.cast_pos.mpr hd).ne', P36_posR.ne']
    rw [heq]; exact div_le_div_of_nonneg_right hcd P36_posR.le
  have hrat_lo : ∀ (a b uL vL dH : ℕ), 0 < b → 0 < dH →
      (((P36 * a * uL * vL) / (b * dH * dH) : ℕ) : ℝ) / (P36 : ℝ) ≤
        (((a : ℕ) : ℝ) / ((b : ℕ) : ℝ)) * (((uL : ℝ) / (P36 : ℝ)) * ((vL : ℝ) / (P36 : ℝ))) / ((dH : ℝ) / (P36 : ℝ)) ^ 2 := fun a b uL vL dH hb hd => by
    have hfl := floorDiv_le_real (P36 * a * uL * vL) (b * dH * dH) (Nat.mul_pos (Nat.mul_pos hb hd) hd)
    have heq : (((a : ℕ) : ℝ) / ((b : ℕ) : ℝ)) * (((uL : ℝ) / (P36 : ℝ)) * ((vL : ℝ) / (P36 : ℝ))) / ((dH : ℝ) / (P36 : ℝ)) ^ 2 =
        ((P36 * a * uL * vL : ℕ) : ℝ) / ((b * dH * dH : ℕ) : ℝ) / (P36 : ℝ) := by
      push_cast; field_simp [(Nat.cast_pos.mpr hb).ne', (Nat.cast_pos.mpr hd).ne', P36_posR.ne']
    rw [heq]; exact div_le_div_of_nonneg_right hfl P36_posR.le
  refine rowN_deg3_hyperbolic_of_scaled_moment_brackets (M := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u)
    (S := fun k => ∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * k) * chi4Phi u)
    hc (fun _ => rfl) hS_eq
    (div_pos (Nat.cast_pos.mpr hm0) P36_posR) (div_pos (Nat.cast_pos.mpr hm1) P36_posR)
    (div_pos (Nat.cast_pos.mpr hm2) P36_posR) (div_pos (Nat.cast_pos.mpr hm3) P36_posR)
    hb0 hb1 hb2 hb3
    (div_pos (Nat.cast_pos.mpr hL0) P36_posR)
    (div_pos (Nat.cast_pos.mpr hL1) P36_posR)
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hL0) P36_posR))
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hU0) P36_posR))
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hL1) P36_posR))
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hU1) P36_posR))
    (by rw [Nat.cast_sub hr0Hi.le, sub_div, div_self P36_posR.ne']; linarith [hrat_hi (2 * n + 1) (2 * n + 3) m0H m2H m1L (Nat.succ_pos _) hm1])
    (by dsimp only [U0]; rw [Nat.cast_sub hr0Lo, sub_div, div_self P36_posR.ne']; linarith [hrat_lo (2 * n + 1) (2 * n + 3) m0L m2L m1H (Nat.succ_pos _) hm1H])
    (by rw [Nat.cast_sub hr1Hi.le, sub_div, div_self P36_posR.ne']; linarith [hrat_hi (2 * n + 3) (2 * n + 5) m1H m3H m2L (Nat.succ_pos _) hm2])
    (by dsimp only [U1]; rw [Nat.cast_sub hr1Lo, sub_div, div_self P36_posR.ne']; linarith [hrat_lo (2 * n + 3) (2 * n + 5) m1L m3L m2H (Nat.succ_pos _) hm2H])
    (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) P36_posR.le)).le
    (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) P36_posR.le)).ge
    (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) P36_posR.le)).le
    (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) P36_posR.le)).ge
    (checkJumpSq36_sound hL1 hU0 hj1_b)
    (checkJumpSq36_sound hL0 hU1 hj2_b)

/-- Pre-evaluates `expPos36_any (2 * (u * (P36 / 100)))` across a list of centi-grid nodes
    so `chi4M4Hi36` never nests `expPos36_any` inside `expPos36_any`. -/
def expPosList36 : List ℕ → List (ℕ × ℕ)
  | [] => []
  | u :: us =>
      let uN := u * (P36 / 100)
      expPos36_any (2 * uN) (2 * uN) :: expPosList36 us

theorem expPosList36_append :
    ∀ (xs ys : List ℕ), expPosList36 (xs ++ ys) = expPosList36 xs ++ expPosList36 ys
  | [], _ => rfl
  | _ :: xs, ys => by simp only [List.cons_append, expPosList36, expPosList36_append xs ys]

private theorem expPosList36_getD :
    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →
      (expPosList36 xs).getD r (0, 0) =
        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))
  | [], _, hr => absurd hr (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, r + 1, hr => expPosList36_getD xs r (Nat.lt_of_succ_lt_succ hr)

/-- Computes the `r`-th scaled moment enclosure `(mLo, mHi)` and validity flag for a band,
    using pre-evaluated `e2s`/`e2ts` to keep kernel reduction depth flat (`< 310`). -/
def bandMomentCert36 (kStart m aN bN hN cNum cDen xBLoN e15BHiN eNegxBHiN : ℕ)
    (u0s uts : List ℕ) (e2s e2ts : List (ℕ × ℕ)) (sumVec : List ℕ) (r : ℕ) : Bool × ℕ × ℕ :=
  let k := kStart + r
  let u0N := u0s.getD r 0 * (P36 / 100)
  let utN := uts.getD r 0 * (P36 / 100)
  let e2 := e2s.getD r (0, 0)
  let e2t := e2ts.getD r (0, 0)
  let sLo := (sumVec.getD r 0 * hN) / (3 * P36)
  let sHi := (sumVec.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
  let M4Hi := chi4M4Hi36 k cNum cDen u0N utN e2.1 e2.2 e2t.1 e2t.2
  let errS := chi4ErrSimpHi36 M4Hi (bN - aN) hN
  let errL := chi4ErrLeftHi36 k aN cNum cDen
  let errR := chi4ErrRightHi36 k bN cNum cDen xBLoN e15BHiN eNegxBHiN
  let ok := chi4M4Check36 k cNum cDen u0N utN e2.1 e2.2 e2t.1 e2t.2 &&
    Nat.blt (2 * k + 1) 256 &&
    Nat.blt ((3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) bN) (2 * xBLoN) &&
    Nat.blt errS sLo
  (ok, sLo - errS, sHi + errS + errL + errR)

def buildMomFrom (f : ℕ → Bool × ℕ × ℕ) : ℕ → ℕ → List (Bool × ℕ × ℕ)
  | _, 0 => []
  | i, n + 1 => f i :: buildMomFrom f (i + 1) n

theorem buildMomFrom_append (f : ℕ → Bool × ℕ × ℕ) :
    ∀ (i a b : ℕ), buildMomFrom f i (a + b) = buildMomFrom f i a ++ buildMomFrom f (i + a) b
  | _, 0, _ => by simp only [Nat.zero_add, Nat.add_zero, buildMomFrom, List.nil_append]
  | i, a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by ring, buildMomFrom, buildMomFrom, List.cons_append,
        buildMomFrom_append f (i + 1) a b, show i + 1 + a = i + (a + 1) by ring]

private theorem buildMomFrom_length (f : ℕ → Bool × ℕ × ℕ) :
    ∀ i n : ℕ, (buildMomFrom f i n).length = n
  | _, 0 => rfl
  | i, n + 1 => by simp only [buildMomFrom, List.length_cons, buildMomFrom_length f (i + 1) n]

private theorem buildMomFrom_getD (f : ℕ → Bool × ℕ × ℕ) (d : Bool × ℕ × ℕ) :
    ∀ (i n r : ℕ), r < n → (buildMomFrom f i n).getD r d = f (i + r)
  | _, 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | i, _ + 1, 0, _ => by simp only [buildMomFrom, List.getD_cons_zero, Nat.add_zero]
  | i, n + 1, r + 1, hr => by
      simp only [buildMomFrom, List.getD_cons_succ]
      rw [buildMomFrom_getD f d (i + 1) n r (Nat.lt_of_succ_lt_succ hr)]
      congr 1; ring

def checkMomFlags : List (Bool × ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => x.1 && checkMomFlags xs

private theorem checkMomFlags_sound :
    ∀ (xs : List (Bool × ℕ × ℕ)) (r : ℕ),
      checkMomFlags xs = true → r < xs.length → (xs.getD r (false, 0, 0)).1 = true
  | [], _, _, hr => absurd hr (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => (bool_and_split h).1
  | _ :: xs, r + 1, h, hr =>
      checkMomFlags_sound xs r (bool_and_split h).2 (Nat.lt_of_succ_lt_succ hr)

/-- Single-pass strict traversal checking ALL `m` moment flags and ALL `m - 3` cubic rows. -/
def checkMomList (k : ℕ) : List (Bool × ℕ × ℕ) → Bool
  | (ok0, b0) :: (ok1, b1) :: (ok2, b2) :: (ok3, b3) :: rest =>
      ok0 && checkRowNat36 k b0.1 b0.2 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2 &&
      checkMomList (k + 1) ((ok1, b1) :: (ok2, b2) :: (ok3, b3) :: rest)
  | xs => checkMomFlags xs

private theorem checkMomList_sound :
    ∀ (xs : List (Bool × ℕ × ℕ)) (k : ℕ),
      checkMomList k xs = true →
      (∀ r : ℕ, r < xs.length → (xs.getD r (false, 0, 0)).1 = true) ∧
      (∀ r : ℕ, r + 3 < xs.length →
        let b0 := (xs.getD r (false, 0, 0)).2
        let b1 := (xs.getD (r + 1) (false, 0, 0)).2
        let b2 := (xs.getD (r + 2) (false, 0, 0)).2
        let b3 := (xs.getD (r + 3) (false, 0, 0)).2
        checkRowNat36 (k + r) b0.1 b0.2 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2 = true)
  | [], _, h => ⟨fun r hr => checkMomFlags_sound [] r h hr, fun _ hr => by simp at hr⟩
  | [x0], _, h => ⟨fun r hr => checkMomFlags_sound [x0] r h hr, fun _ hr => by simp at hr⟩
  | [x0, x1], _, h => ⟨fun r hr => checkMomFlags_sound [x0, x1] r h hr, fun _ hr => by simp at hr⟩
  | [x0, x1, x2], _, h =>
      ⟨fun r hr => checkMomFlags_sound [x0, x1, x2] r h hr, fun _ hr => by simp at hr⟩
  | (ok0, b0) :: (ok1, b1) :: (ok2, b2) :: (ok3, b3) :: rest, k, h => by
      unfold checkMomList at h
      obtain ⟨hleft, hrec⟩ := bool_and_split h
      obtain ⟨hok0, hrow0⟩ := bool_and_split hleft
      have ih := checkMomList_sound ((ok1, b1) :: (ok2, b2) :: (ok3, b3) :: rest) (k + 1) hrec
      constructor
      · intro r hr
        cases r with
        | zero => simpa only [List.getD_cons_zero] using hok0
        | succ r' =>
            simpa only [List.getD_cons_succ] using ih.1 r' (Nat.lt_of_succ_lt_succ hr)
      · intro r hr
        cases r with
        | zero => simpa only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] using hrow0
        | succ r' =>
            have hstep := ih.2 r' (Nat.lt_of_succ_lt_succ hr)
            simpa only [List.getD_cons_succ, show k + 1 + r' = k + (r' + 1) by ring] using hstep

/-- Pure-`ℕ` band header and pre-evaluated moment-list certifier (`O(m)` integer checks, zero `exp` nesting). -/
def checkBandCert36 (kStart m N aN bN hN cNum cDen : ℕ) (u0s uts : List ℕ)
    (moms : List (Bool × ℕ × ℕ)) : Bool :=
  let hdr := Nat.blt 0 N && Nat.blt 0 cNum && Nat.blt 0 cDen && Nat.blt aN bN &&
    Nat.ble bN (3 * P36) && Nat.blt (2 * kStart) 256 && Nat.ble (aN + 2 * N * hN) (3 * P36) &&
    (bN - aN == 2 * N * hN) && (u0s.length == m) && (uts.length == m)
  hdr && checkMomList kStart moms

/-- **MASTER BAND CERTIFICATION THEOREM (`P36`):**
    Certifies EVERY row `n ∈ [kStart, kStart + m - 4]` in a band from flat-depth kernel `rfl`
    evaluations (`simpRangeVecSum`, `expPos36_any`, `expPosList36`, `buildMomFrom`, `checkBandCert36`). -/
theorem chi4_band_all_rows_deg3_hyperbolic
    {kStart m N fuel aN bN hN cNum cDen xBLoN e15BHiN eNegxBHiN : ℕ}
    {u0s uts sumVec : List ℕ} {e2s e2ts : List (ℕ × ℕ)} {moms : List (Bool × ℕ × ℕ)}
    (hfuel : 2 * N + 1 ≤ 2 ^ fuel)
    (hsum : simpRangeVecSum N (chi4BandPacked36 kStart m aN hN cNum cDen) fuel 0 (2 * N + 1) = sumVec)
    (hbVals : (loMul36 PI4_LO36 (expPos36_any (2 * bN) (2 * bN)).1,
      (expPos36_any ((3 * bN) / 2) ((3 * bN + 1) / 2)).2) = (xBLoN, e15BHiN))
    (heNeg : (expNeg36_bracket xBLoN (xBLoN + 1)).2 = eNegxBHiN)
    (he2s : expPosList36 u0s = e2s)
    (he2ts : expPosList36 uts = e2ts)
    (hmoms : buildMomFrom
      (bandMomentCert36 kStart m aN bN hN cNum cDen xBLoN e15BHiN eNegxBHiN u0s uts e2s e2ts sumVec)
      0 m = moms)
    (hcert : checkBandCert36 kStart m N aN bN hN cNum cDen u0s uts moms = true) :
    ∀ n : ℕ, kStart ≤ n → n + 3 < kStart + m →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 3 n) := by
  unfold checkBandCert36 at hcert; dsimp only at hcert
  obtain ⟨hhdr, hlistOk⟩ := bool_and_split hcert
  obtain ⟨hhdr, hut_len_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hu0_len_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hBAh_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hu_le_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hk256_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hb3_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hABn_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hcDen_b⟩ := bool_and_split hhdr
  obtain ⟨hN1_b, hcNum_b⟩ := bool_and_split hhdr
  have hN1 : 1 ≤ N := Nat.le_of_ble_eq_true hN1_b
  have hcNum : 0 < cNum := Nat.le_of_ble_eq_true hcNum_b
  have hcDen : 0 < cDen := Nat.le_of_ble_eq_true hcDen_b
  have hABn : aN < bN := Nat.le_of_ble_eq_true hABn_b
  have hb3 : bN ≤ 3 * P36 := Nat.le_of_ble_eq_true hb3_b
  have hk256 : 2 * kStart < 256 := Nat.le_of_ble_eq_true hk256_b
  have hu_le : aN + 2 * N * hN ≤ 3 * P36 := Nat.le_of_ble_eq_true hu_le_b
  have hBAh : bN - aN = 2 * N * hN := eq_of_beq hBAh_b
  have hu0_len : u0s.length = m := eq_of_beq hu0_len_b
  have hut_len : uts.length = m := eq_of_beq hut_len_b
  obtain ⟨hxB, he15⟩ := Prod.mk.inj hbVals
  set A : ℝ := (aN : ℝ) / (P36 : ℝ)
  set B : ℝ := (bN : ℝ) / (P36 : ℝ)
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ) := by
    dsimp only [A, B]; rw [← sub_div, ← Nat.cast_sub hABn.le, hBAh]; push_cast
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    field_simp [hNR.ne', P36_posR.ne']
  set mCert := bandMomentCert36 kStart m aN bN hN cNum cDen xBLoN e15BHiN eNegxBHiN u0s uts e2s e2ts sumVec
  have hml := checkMomList_sound moms kStart hlistOk
  rw [← hmoms] at hml
  have hlen : (buildMomFrom mCert 0 m).length = m := buildMomFrom_length mCert 0 m
  have hget : ∀ r : ℕ, r < m → (buildMomFrom mCert 0 m).getD r (false, 0, 0) = mCert r := fun r hr => by
    simpa only [Nat.zero_add] using buildMomFrom_getD mCert (false, 0, 0) 0 m r hr
  have hmom_bd : ∀ r : ℕ, r < m →
      (((mCert r).2.1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi4Phi u) ∧
      (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi4Phi u) ≤ (((mCert r).2.2 : ℕ) : ℝ) / (P36 : ℝ) := fun r hr => by
    have hok : (mCert r).1 = true := by
      have h1 := hml.1 r (by rw [hlen]; exact hr)
      rwa [hget r hr] at h1
    dsimp only [mCert, bandMomentCert36] at hok ⊢
    obtain ⟨hok, hsLo_gt_b⟩ := bool_and_split hok
    obtain ⟨hok, hrate_b⟩ := bool_and_split hok
    obtain ⟨hM4chk, hk255_b⟩ := bool_and_split hok
    have hsimp_br := chi4_band_packed_simpson_bracket36 hN1 hfuel hcNum hcDen hk256 hr rfl hh hu_le
    dsimp only at hsimp_br; rw [hsum] at hsimp_br
    have he2_r : expPos36_any (2 * (u0s.getD r 0 * (P36 / 100))) (2 * (u0s.getD r 0 * (P36 / 100))) =
        ((e2s.getD r (0, 0)).1, (e2s.getD r (0, 0)).2) := by
      rw [Prod.mk.eta, ← he2s, expPosList36_getD u0s r (by rw [hu0_len]; exact hr)]
    have he2t_r : expPos36_any (2 * (uts.getD r 0 * (P36 / 100))) (2 * (uts.getD r 0 * (P36 / 100))) =
        ((e2ts.getD r (0, 0)).1, (e2ts.getD r (0, 0)).2) := by
      rw [Prod.mk.eta, ← he2ts, expPosList36_getD uts r (by rw [hut_len]; exact hr)]
    have hM4_err := chi4_scaled_M4_simpson_err_sound hN1 hM4chk he2_r he2t_r rfl rfl hABn.le hh
    have htails := chi4_scaled_window_tails_nat36 hcNum hcDen hABn hb3 (Nat.le_of_ble_eq_true hk255_b) rfl rfl
      (by rw [hxB]; exact Nat.le_of_ble_eq_true hrate_b)
    dsimp only at htails
    rw [hxB, he15, heNeg] at htails
    have hs_abs := abs_le.mp hM4_err
    have herr_lt : chi4ErrSimpHi36 (chi4M4Hi36 (kStart + r) cNum cDen
        (u0s.getD r 0 * (P36 / 100)) (uts.getD r 0 * (P36 / 100))
        (e2s.getD r (0, 0)).1 (e2s.getD r (0, 0)).2 (e2ts.getD r (0, 0)).1 (e2ts.getD r (0, 0)).2)
        (bN - aN) hN <
        (sumVec.getD r 0 * hN) / (3 * P36) := Nat.le_of_ble_eq_true hsLo_gt_b
    rw [htails.1]
    constructor
    · rw [Nat.cast_sub herr_lt.le, sub_div]
      linarith [hsimp_br.1, hs_abs.1, htails.2.1, htails.2.2.2.1]
    · push_cast; repeat rw [add_div]
      linarith [hsimp_br.2, hs_abs.2, htails.2.2.1, htails.2.2.2.2]
  intro n hlo hhi
  set r := n - kStart
  have hnr : kStart + r = n := Nat.add_sub_cancel' hlo
  have hr3_m : r + 3 < m := by linarith
  have hr_row := hml.2 r (by rw [hlen]; exact hr3_m)
  dsimp only at hr_row
  rw [hget r (by linarith), hget (r + 1) (by linarith), hget (r + 2) (by linarith),
    hget (r + 3) (by linarith), hnr] at hr_row
  have hb0 := hmom_bd r (by linarith); rw [hnr] at hb0
  have hb1 := hmom_bd (r + 1) (by linarith); rw [show kStart + (r + 1) = n + 1 by linarith] at hb1
  have hb2 := hmom_bd (r + 2) (by linarith); rw [show kStart + (r + 2) = n + 2 by linarith] at hb2
  have hb3 := hmom_bd (r + 3) (by linarith); rw [show kStart + (r + 3) = n + 3 by linarith] at hb3
  exact checkRowNat36_sound hc_pos hr_row hb0 hb1 hb2 hb3

end

#print axioms chi4_scaled_window_tails_nat36
#print axioms checkRowNat36_sound
#print axioms chi4_band_all_rows_deg3_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
