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

def checkRowNat36 (n m0L m0H m1L m1H m2L m2H m3L m3H : ℕ) : Bool :=
  let r0Hi := ceilDiv (P36 * (2 * n + 1) * m0H * m2H) ((2 * n + 3) * m1L * m1L)
  let r0Lo := (P36 * (2 * n + 1) * m0L * m2L) / ((2 * n + 3) * m1H * m1H)
  let r1Hi := ceilDiv (P36 * (2 * n + 3) * m1H * m3H) ((2 * n + 5) * m2L * m2L)
  let r1Lo := (P36 * (2 * n + 3) * m1L * m3L) / ((2 * n + 5) * m2H * m2H)
  let L0 := P36 - r0Hi
  let U0 := P36 - r0Lo
  let L1 := P36 - r1Hi
  let U1 := P36 - r1Lo
  let sL0 := Nat.sqrt (L0 * P36)
  let sU0 := Nat.sqrt (U0 * P36) + 1
  let sL1 := Nat.sqrt (L1 * P36)
  let sU1 := Nat.sqrt (U1 * P36) + 1
  Nat.blt 0 m0L && Nat.blt 0 m1L && Nat.blt 0 m2L && Nat.blt 0 m3L &&
    Nat.blt r0Hi P36 && Nat.blt r1Hi P36 && Nat.ble r0Lo P36 && Nat.ble r1Lo P36 &&
    Nat.blt 0 sL0 && Nat.blt 0 sL1 &&
    Nat.ble (P36 * sU0) (P36 * sL1 + sL1 * sU0) &&
    Nat.ble (P36 * sU1) (P36 * sL0 + sL0 * sU1)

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
  obtain ⟨hchk, hsL1_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hsL0_b⟩ := bool_and_split hchk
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
  set sL0 := Nat.sqrt (L0 * P36); set sU0 := Nat.sqrt (U0 * P36) + 1
  set sL1 := Nat.sqrt (L1 * P36); set sU1 := Nat.sqrt (U1 * P36) + 1
  have hr0Hi : r0Hi < P36 := Nat.le_of_ble_eq_true hr0Hi_b
  have hr1Hi : r1Hi < P36 := Nat.le_of_ble_eq_true hr1Hi_b
  have hr0Lo : r0Lo ≤ P36 := Nat.le_of_ble_eq_true hr0Lo_b
  have hr1Lo : r1Lo ≤ P36 := Nat.le_of_ble_eq_true hr1Lo_b
  have hsL0 : 0 < sL0 := Nat.le_of_ble_eq_true hsL0_b
  have hsL1 : 0 < sL1 := Nat.le_of_ble_eq_true hsL1_b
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
  have hsq_lo : ∀ (L : ℕ), ((Nat.sqrt (L * P36) : ℝ) / (P36 : ℝ)) ^ 2 ≤ (L : ℝ) / (P36 : ℝ) := fun L => by
    have h1 : (Nat.sqrt (L * P36) : ℝ) ^ 2 ≤ (L : ℝ) * (P36 : ℝ) := by
      rw [sq]; exact_mod_cast Nat.sqrt_le (L * P36)
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos P36_posR) P36_posR]; nlinarith [P36_posR]
  have hsq_hi : ∀ (U : ℕ), (U : ℝ) / (P36 : ℝ) ≤ (((Nat.sqrt (U * P36) + 1 : ℕ) : ℝ) / (P36 : ℝ)) ^ 2 := fun U => by
    have h1 : (U : ℝ) * (P36 : ℝ) ≤ ((Nat.sqrt (U * P36) + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt (U * P36)).le
    rw [div_pow, div_le_div_iff₀ P36_posR (sq_pos_of_pos P36_posR)]; nlinarith [P36_posR]
  have hjump : ∀ (sL sU : ℕ), 0 < sL → 0 < sU → P36 * sU ≤ P36 * sL + sL * sU →
      1 / ((sL : ℝ) / (P36 : ℝ)) - 1 / ((sU : ℝ) / (P36 : ℝ)) ≤ 1 := fun sL sU hsL hsU hnat => by
    have hL : (0 : ℝ) < (sL : ℝ) := Nat.cast_pos.mpr hsL
    have hU : (0 : ℝ) < (sU : ℝ) := Nat.cast_pos.mpr hsU
    have hR : (P36 : ℝ) * (sU : ℝ) ≤ (P36 : ℝ) * (sL : ℝ) + (sL : ℝ) * (sU : ℝ) := by exact_mod_cast hnat
    rw [one_div_div, one_div_div, div_sub_div _ _ hL.ne' hU.ne', div_le_one (mul_pos hL hU)]; linarith
  refine rowN_deg3_hyperbolic_of_scaled_moment_brackets (M := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u)
    (S := fun k => ∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * k) * chi4Phi u)
    hc (fun _ => rfl) hS_eq
    (div_pos (Nat.cast_pos.mpr hm0) P36_posR) (div_pos (Nat.cast_pos.mpr hm1) P36_posR)
    (div_pos (Nat.cast_pos.mpr hm2) P36_posR) (div_pos (Nat.cast_pos.mpr hm3) P36_posR)
    hb0 hb1 hb2 hb3
    (div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr0Hi)) P36_posR)
    (div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr1Hi)) P36_posR)
    (div_pos (Nat.cast_pos.mpr hsL0) P36_posR) (div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) P36_posR)
    (div_pos (Nat.cast_pos.mpr hsL1) P36_posR) (div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) P36_posR)
    (by rw [Nat.cast_sub hr0Hi.le, sub_div, div_self P36_posR.ne']; linarith [hrat_hi (2 * n + 1) (2 * n + 3) m0H m2H m1L (Nat.succ_pos _) hm1])
    (by dsimp only [U0]; rw [Nat.cast_sub hr0Lo, sub_div, div_self P36_posR.ne']; linarith [hrat_lo (2 * n + 1) (2 * n + 3) m0L m2L m1H (Nat.succ_pos _) hm1H])
    (by rw [Nat.cast_sub hr1Hi.le, sub_div, div_self P36_posR.ne']; linarith [hrat_hi (2 * n + 3) (2 * n + 5) m1H m3H m2L (Nat.succ_pos _) hm2])
    (by dsimp only [U1]; rw [Nat.cast_sub hr1Lo, sub_div, div_self P36_posR.ne']; linarith [hrat_lo (2 * n + 3) (2 * n + 5) m1L m3L m2H (Nat.succ_pos _) hm2H])
    (hsq_lo L0) (hsq_hi U0) (hsq_lo L1) (hsq_hi U1)
    (hjump sL1 sU0 hsL1 (Nat.succ_pos _) (Nat.le_of_ble_eq_true hj1_b))
    (hjump sL0 sU1 hsL0 (Nat.succ_pos _) (Nat.le_of_ble_eq_true hj2_b))

/-- Computes the `r`-th scaled moment enclosure `(mLo, mHi)` and validity flag for a band. -/
def bandMomentCert36 (kStart m aN bN hN cNum cDen xBLoN e15BHiN eNegxBHiN : ℕ)
    (u0s uts sumVec : List ℕ) (r : ℕ) : Bool × ℕ × ℕ :=
  let k := kStart + r
  let u0N := u0s.getD r 0 * (P36 / 100)
  let utN := uts.getD r 0 * (P36 / 100)
  let sLo := (sumVec.getD r 0 * hN) / (3 * P36)
  let sHi := (sumVec.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
  let M4Hi := chi4M4Hi36 k cNum cDen u0N utN
  let errS := chi4ErrSimpHi36 M4Hi (bN - aN) hN
  let errL := chi4ErrLeftHi36 k aN cNum cDen
  let errR := chi4ErrRightHi36 k bN cNum cDen xBLoN e15BHiN eNegxBHiN
  let ok := chi4M4Check36 k cNum cDen u0N utN &&
    Nat.blt (2 * k + 1) 256 &&
    Nat.blt ((3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) bN) (2 * xBLoN) &&
    Nat.blt errS sLo
  (ok, sLo - errS, sHi + errS + errL + errR)

def checkBandMomentsRec (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | r + 1 => f r && checkBandMomentsRec f r

private theorem checkBandMomentsRec_sound {f : ℕ → Bool} :
    ∀ {m r : ℕ}, checkBandMomentsRec f m = true → r < m → f r = true
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, r, h, hr => by
    unfold checkBandMomentsRec at h
    obtain ⟨hm, hrec⟩ := bool_and_split h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact checkBandMomentsRec_sound hrec hlt
    · exact hm

/-- Complete pure-`ℕ` band certifier: checks ALL `m` moment brackets and ALL `m - 3` cubic rows! -/
def checkBandCert36 (kStart m N aN bN hN cNum cDen : ℕ) (u0s uts sumVec : List ℕ) : Bool :=
  let e2B := expPos36_any (2 * bN) (2 * bN)
  let xBLoN := loMul36 PI4_LO36 e2B.1
  let e15BHiN := (expPos36_any ((3 * bN) / 2) ((3 * bN + 1) / 2)).2
  let eNegxBHiN := (expNeg36_bracket xBLoN (xBLoN + 1)).2
  let mCert := bandMomentCert36 kStart m aN bN hN cNum cDen xBLoN e15BHiN eNegxBHiN u0s uts sumVec
  let hdr := Nat.blt 0 N && Nat.blt 0 cNum && Nat.blt 0 cDen && Nat.blt aN bN &&
    Nat.ble bN (3 * P36) && Nat.blt (2 * kStart) 256 && Nat.ble (aN + 2 * N * hN) (3 * P36) &&
    (bN - aN == 2 * N * hN)
  let momOk := checkBandMomentsRec (fun r => (mCert r).1) m
  let rowsOk := checkBandMomentsRec (fun r =>
    let b0 := (mCert r).2; let b1 := (mCert (r + 1)).2
    let b2 := (mCert (r + 2)).2; let b3 := (mCert (r + 3)).2
    checkRowNat36 (kStart + r) b0.1 b0.2 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2) (m - 3)
  hdr && momOk && rowsOk

/-- **MASTER BAND CERTIFICATION THEOREM (`P36`):**
    One single theorem certifies EVERY row `n ∈ [kStart, kStart + m - 4]` in a band from
    `simpRangeVecSum ... = sumVec` + `checkBandCert36 ... = true` (pure kernel `rfl`)! -/
theorem chi4_band_all_rows_deg3_hyperbolic
    {kStart m N fuel aN bN hN cNum cDen : ℕ} {u0s uts sumVec : List ℕ}
    (hfuel : 2 * N + 1 ≤ 2 ^ fuel)
    (hsum : simpRangeVecSum N (chi4BandPacked36 kStart m aN hN cNum cDen) fuel 0 (2 * N + 1) = sumVec)
    (hcert : checkBandCert36 kStart m N aN bN hN cNum cDen u0s uts sumVec = true) :
    ∀ n : ℕ, kStart ≤ n → n + 3 < kStart + m →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 3 n) := by
  unfold checkBandCert36 at hcert; dsimp only at hcert
  obtain ⟨hcert, hrowsOk⟩ := bool_and_split hcert
  obtain ⟨hhdr, hmomOk⟩ := bool_and_split hcert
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
  set A : ℝ := (aN : ℝ) / (P36 : ℝ)
  set B : ℝ := (bN : ℝ) / (P36 : ℝ)
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ) := by
    dsimp only [A, B]; rw [← sub_div, ← Nat.cast_sub hABn.le, hBAh]; push_cast
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    field_simp [hNR.ne', P36_posR.ne']
  set xBLoN := loMul36 PI4_LO36 (expPos36_any (2 * bN) (2 * bN)).1
  set e15BHiN := (expPos36_any ((3 * bN) / 2) ((3 * bN + 1) / 2)).2
  set eNegxBHiN := (expNeg36_bracket xBLoN (xBLoN + 1)).2
  set mCert := bandMomentCert36 kStart m aN bN hN cNum cDen xBLoN e15BHiN eNegxBHiN u0s uts sumVec
  have hmom_bd : ∀ r : ℕ, r < m →
      (((mCert r).2.1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi4Phi u) ∧
      (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi4Phi u) ≤ (((mCert r).2.2 : ℕ) : ℝ) / (P36 : ℝ) := fun r hr => by
    have hok := checkBandMomentsRec_sound hmomOk hr
    dsimp only [mCert, bandMomentCert36] at hok ⊢
    obtain ⟨hok, hsLo_gt_b⟩ := bool_and_split hok
    obtain ⟨hok, hrate_b⟩ := bool_and_split hok
    obtain ⟨hM4chk, hk255_b⟩ := bool_and_split hok
    have hsimp_br := chi4_band_packed_simpson_bracket36 hN1 hfuel hcNum hcDen hk256 hr rfl hh hu_le
    dsimp only at hsimp_br; rw [hsum] at hsimp_br
    have hM4_err := chi4_scaled_M4_simpson_err_sound hN1 hM4chk rfl rfl hABn.le hh
    have htails := chi4_scaled_window_tails_nat36 hcNum hcDen hABn hb3 (Nat.le_of_ble_eq_true hk255_b) rfl rfl
      (Nat.le_of_ble_eq_true hrate_b)
    dsimp only at htails
    have hs_abs := abs_le.mp hM4_err
    have herr_lt : chi4ErrSimpHi36 (chi4M4Hi36 (kStart + r) cNum cDen (u0s.getD r 0 * (P36 / 100)) (uts.getD r 0 * (P36 / 100))) (bN - aN) hN <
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
  have hr_m3 : r < m - 3 := Nat.lt_sub_of_add_lt (by linarith)
  have hr_row := checkBandMomentsRec_sound hrowsOk hr_m3
  rw [hnr] at hr_row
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
