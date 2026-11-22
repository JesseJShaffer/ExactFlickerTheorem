module

public import RiemannHypothesis.Research.DirichletCharTuranEngine
public import RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: PURE-`ℤ` ARITHMETIC, `expNegPt5` & PIECEWISE MONOTONICITY `gBoxIv5`
-- ============================================================================

/-- Elementary term `g_j(z) = E_j(z) * exp(-z)` (`j = 0..4`). -/
noncomputable def gPolya (j : ℕ) (z : ℝ) : ℝ := polyaEPoly j z * Real.exp (-z)

/-- Degree-5 auxiliary polynomial `E_5(z) = 32 z (z^4 - 10 z^3 + 25 z^2 - 15 z + 1)`. -/
def polyaEPoly5 (z : ℝ) : ℝ :=
  32 * z ^ 5 - 320 * z ^ 4 + 800 * z ^ 3 - 480 * z ^ 2 + 32 * z

/-- Successor polynomial `E_{j+1}(z)` for `j ≤ 4` (avoids dependent `match` in derivatives). -/
def polyaEPolyNext (j : ℕ) (z : ℝ) : ℝ :=
  match j with | 4 => polyaEPoly5 z | _ => polyaEPoly (j + 1) z

private theorem hasDerivAt_gPolya {j : ℕ} (hj : j ≤ 4) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (gPolya j) (-(polyaEPolyNext j z) / (2 * z) * Real.exp (-z)) z := by
  unfold gPolya polyaEPolyNext
  rcases j with _ | _ | _ | _ | _ | j'
  · simp only [polyaEPoly, one_mul]
    refine (hasDerivAt_neg z).exp.congr_deriv ?_; field_simp [hz]
  · simp only [polyaEPoly]
    refine (((hasDerivAt_id z).const_mul 2).mul (hasDerivAt_neg z).exp).congr_deriv ?_
    simp only [id_eq]; field_simp [hz]; ring
  · simp only [polyaEPoly]
    have hP : HasDerivAt (fun t : ℝ => 4 * t ^ 2 - 4 * t) (8 * z - 4) z :=
      (((hasDerivAt_pow 2 z).const_mul 4).congr_deriv (by ring)).sub
        (by simpa using (hasDerivAt_id z).const_mul 4)
    refine (hP.mul (hasDerivAt_neg z).exp).congr_deriv ?_; field_simp [hz]; ring
  · simp only [polyaEPoly]
    have hP : HasDerivAt (fun t : ℝ => 8 * t ^ 3 - 24 * t ^ 2 + 8 * t) (24 * z ^ 2 - 48 * z + 8) z :=
      ((((hasDerivAt_pow 3 z).const_mul 8).congr_deriv (by ring)).sub
        (((hasDerivAt_pow 2 z).const_mul 24).congr_deriv (by ring))).add
        (by simpa using (hasDerivAt_id z).const_mul 8)
    refine (hP.mul (hasDerivAt_neg z).exp).congr_deriv ?_; field_simp [hz]; ring
  · simp only [polyaEPoly, polyaEPoly5]
    have hP : HasDerivAt (fun t : ℝ => 16 * t ^ 4 - 96 * t ^ 3 + 112 * t ^ 2 - 16 * t)
        (64 * z ^ 3 - 288 * z ^ 2 + 224 * z - 16) z :=
      (((((hasDerivAt_pow 4 z).const_mul 16).congr_deriv (by ring)).sub
        (((hasDerivAt_pow 3 z).const_mul 96).congr_deriv (by ring))).add
        (((hasDerivAt_pow 2 z).const_mul 112).congr_deriv (by ring))).sub
        (by simpa using (hasDerivAt_id z).const_mul 16)
    refine (hP.mul (hasDerivAt_neg z).exp).congr_deriv ?_; field_simp [hz]; ring
  · exfalso; linarith

/-- Pure-constructor `ℤ` order comparison (`intLeB a b = true ↔ a ≤ b`). -/
def intLeB (a b : ℤ) : Bool := (((b - a).toNat : ℤ) == b - a)

theorem intLeB_spec {a b : ℤ} (h : intLeB a b = true) : a ≤ b := by
  unfold intLeB at h
  have heq : ((b - a).toNat : ℤ) = b - a := beq_iff_eq.mp h
  have hnn : (0 : ℤ) ≤ b - a := by rw [← heq]; exact Int.natCast_nonneg _
  linarith

/-- Pure-constructor `ℤ` minimum and maximum. -/
def intMin (a b : ℤ) : ℤ := if intLeB a b then a else b
def intMax (a b : ℤ) : ℤ := if intLeB a b then b else a

theorem intMin_le (a b : ℤ) : intMin a b ≤ a ∧ intMin a b ≤ b := by
  unfold intMin; split_ifs with h
  · exact ⟨le_rfl, intLeB_spec h⟩
  · have hlt : b < a := by
      by_contra hge; push Not at hge
      have ht : intLeB a b = true := by unfold intLeB; rw [Int.toNat_of_nonneg (by linarith)]; simp
      exact h ht
    exact ⟨hlt.le, le_rfl⟩

theorem le_intMax (a b : ℤ) : a ≤ intMax a b ∧ b ≤ intMax a b := by
  unfold intMax; split_ifs with h
  · exact ⟨intLeB_spec h, le_rfl⟩
  · have hlt : b < a := by
      by_contra hge; push Not at hge
      have ht : intLeB a b = true := by unfold intLeB; rw [Int.toNat_of_nonneg (by linarith)]; simp
      exact h ht
    exact ⟨le_rfl, hlt.le⟩

/-- Ceiling Euclidean division on `ℤ` for positive denominator `b > 0`. -/
def cdivZ (a b : ℤ) : ℤ := (a + b - 1) / b

theorem fdivZ_le_div {a b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hdm := Int.emod_add_mul_ediv a b
  have hnn : 0 ≤ a % b := Int.emod_nonneg a hb.ne'
  have h : (a / b) * b ≤ a := by linarith [mul_comm b (a / b)]
  exact_mod_cast h

theorem div_le_cdivZ {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdivZ a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  unfold cdivZ
  have hdm := Int.emod_add_mul_ediv (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have h : a ≤ ((a + b - 1) / b) * b := by linarith [mul_comm b ((a + b - 1) / b)]
  exact_mod_cast h

/-- Self-contained `P = 10^5` `exp(t)` lower/upper Taylor helpers for `0 ≤ t ≤ 1`. -/
def expHalfLo5 (tLo : ℕ) : ℕ :=
  let t2 := loMul tLo tLo; let t3 := loMul t2 tLo; let t4 := loMul t3 tLo
  let t5 := loMul t4 tLo; let t6 := loMul t5 tLo; let t7 := loMul t6 tLo
  100000 + tLo + t2 / 2 + t3 / 6 + t4 / 24 + t5 / 120 + t6 / 720 + t7 / 5040

def expHalfHi5 (tHi : ℕ) : ℕ :=
  let t2 := hiMul tHi tHi; let t3 := hiMul t2 tHi; let t4 := hiMul t3 tHi
  let t5 := hiMul t4 tHi; let t6 := hiMul t5 tHi; let t7 := hiMul t6 tHi; let t8 := hiMul t7 tHi
  100000 + tHi + (t2 + 1) / 2 + (t3 + 5) / 6 + (t4 + 23) / 24 +
    (t5 + 119) / 120 + (t6 + 719) / 720 + (t7 + 5039) / 5040 + (t8 + 35839) / 35840

/-- Self-contained `P = 10^5` `exp(-xN / 10^5)` bracket for `0 ≤ xN ≤ 200000`. -/
def expNegPt5 (xN : ℕ) : ℕ × ℕ :=
  let eLo := expHalfLo5 (xN / 2)
  let eHi := expHalfHi5 ((xN + 1) / 2)
  let exLo := loMul eLo eLo
  let exHi := hiMul eHi eHi
  ((100000 * 100000) / exHi, (100000 * 100000 + exLo - 1) / exLo)

private theorem loMul_le_real (a b : ℕ) :
    (loMul a b : ℝ) / 100000 ≤ ((a : ℝ) / 100000) * ((b : ℝ) / 100000) := by
  have h : (loMul a b : ℝ) * 100000 ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast Nat.div_mul_le_self (a * b) 100000
  linarith

private theorem le_hiMul_real (a b : ℕ) :
    ((a : ℝ) / 100000) * ((b : ℝ) / 100000) ≤ (hiMul a b : ℝ) / 100000 := by
  have hmod := Nat.div_add_mod (a * b + 99999) 100000
  have hlt : (a * b + 99999) % 100000 ≤ 99999 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num))
  have h : (a : ℝ) * (b : ℝ) ≤ (hiMul a b : ℝ) * 100000 := by exact_mod_cast (by unfold hiMul; linarith : a * b ≤ hiMul a b * 100000)
  linarith

theorem expNegPt5_sound {xN : ℕ} (hx : xN ≤ 200000) :
    let p := expNegPt5 xN
    (p.1 : ℝ) / 100000 ≤ Real.exp (-((xN : ℝ) / 100000)) ∧
    Real.exp (-((xN : ℝ) / 100000)) ≤ (p.2 : ℝ) / 100000 := by
  dsimp only [expNegPt5]
  set t : ℝ := (xN : ℝ) / 200000
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one (by norm_num)]; exact_mod_cast hx
  set tLo := xN / 2; set tHi := (xN + 1) / 2
  have htLo_le : (tLo : ℝ) / 100000 ≤ t := by
    dsimp only [t]; have hR : (tLo : ℝ) * 2 ≤ (xN : ℝ) := by exact_mod_cast Nat.div_mul_le_self xN 2
    linarith
  have ht_le_tHi : t ≤ (tHi : ℝ) / 100000 := by
    dsimp only [t]
    have hmod := Nat.div_add_mod (xN + 1) 2
    have hlt : (xN + 1) % 2 ≤ 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num))
    have hR : (xN : ℝ) ≤ (tHi : ℝ) * 2 := by exact_mod_cast (by dsimp only [tHi]; linarith : xN ≤ tHi * 2)
    linarith
  have hdivL : ∀ (a d : ℕ) (y : ℝ), 0 < d → (a : ℝ) / 100000 ≤ y → ((a / d : ℕ) : ℝ) / 100000 ≤ y / (d : ℝ) := by
    intro a d y hd ha
    have hR : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a d
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]; linarith
  have hdivH : ∀ (b d : ℕ) (y : ℝ), 0 < d → y ≤ (b : ℝ) / 100000 → y / (d : ℝ) ≤ (((b + (d - 1)) / d : ℕ) : ℝ) / 100000 := by
    intro b d y hd hb
    have hmod := Nat.div_add_mod (b + (d - 1)) d
    have hlt : (b + (d - 1)) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)
    have hnat : b ≤ ((b + (d - 1)) / d) * d := by have := Nat.sub_add_cancel hd; linarith
    have hR : (b : ℝ) ≤ (((b + (d - 1)) / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]; linarith
  have hpowL : ∀ (a k : ℕ), (a : ℝ) / 100000 ≤ t ^ k → (loMul a tLo : ℝ) / 100000 ≤ t ^ (k + 1) := fun a k ha => by
    rw [pow_succ]; exact (loMul_le_real a tLo).trans (mul_le_mul ha htLo_le (by positivity) (pow_nonneg ht0 k))
  have hpowH : ∀ (b k : ℕ), t ^ k ≤ (b : ℝ) / 100000 → t ^ (k + 1) ≤ (hiMul b tHi : ℝ) / 100000 := fun b k hb => by
    rw [pow_succ]; exact (mul_le_mul hb ht_le_tHi ht0 (by positivity)).trans (le_hiMul_real b tHi)
  have heLo_le : (expHalfLo5 tLo : ℝ) / 100000 ≤ Real.exp t := by
    have hsum_lo : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 + t ^ 7 / 5040 ≤ Real.exp t := by
      have hs := Real.sum_le_exp_of_nonneg ht0 8
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        pow_zero, pow_one, div_one, zero_add] at hs
      norm_num at hs; linarith
    unfold expHalfLo5; dsimp only
    set t2 := loMul tLo tLo; set t3 := loMul t2 tLo; set t4 := loMul t3 tLo
    set t5 := loMul t4 tLo; set t6 := loMul t5 tLo; set t7 := loMul t6 tLo
    have h1l : (tLo : ℝ) / 100000 ≤ t ^ 1 := by simpa using htLo_le
    have h2l : (t2 : ℝ) / 100000 ≤ t ^ 2 := hpowL _ 1 h1l
    have h3l : (t3 : ℝ) / 100000 ≤ t ^ 3 := hpowL _ 2 h2l
    have h4l : (t4 : ℝ) / 100000 ≤ t ^ 4 := hpowL _ 3 h3l
    have h5l : (t5 : ℝ) / 100000 ≤ t ^ 5 := hpowL _ 4 h4l
    have h6l : (t6 : ℝ) / 100000 ≤ t ^ 6 := hpowL _ 5 h5l
    have h7l : (t7 : ℝ) / 100000 ≤ t ^ 7 := hpowL _ 6 h6l
    have d2 := hdivL t2 2 _ (by norm_num) h2l; have d3 := hdivL t3 6 _ (by norm_num) h3l
    have d4 := hdivL t4 24 _ (by norm_num) h4l; have d5 := hdivL t5 120 _ (by norm_num) h5l
    have d6 := hdivL t6 720 _ (by norm_num) h6l; have d7 := hdivL t7 5040 _ (by norm_num) h7l
    push_cast at d2 d3 d4 d5 d6 d7 ⊢; linarith
  have heHi_ge : Real.exp t ≤ (expHalfHi5 tHi : ℝ) / 100000 := by
    have hsum_hi : Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
        t ^ 7 / 5040 + t ^ 8 / 35840 := by
      have hb := Real.exp_bound (x := t) (by rw [abs_of_nonneg ht0]; exact ht1) (n := 8) (by norm_num)
      rw [abs_of_nonneg ht0] at hb
      have hup := (abs_le.mp hb).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        pow_zero, pow_one, div_one, zero_add, Nat.succ_eq_add_one] at hup
      norm_num at hup; linarith
    unfold expHalfHi5; dsimp only
    set t2 := hiMul tHi tHi; set t3 := hiMul t2 tHi; set t4 := hiMul t3 tHi
    set t5 := hiMul t4 tHi; set t6 := hiMul t5 tHi; set t7 := hiMul t6 tHi; set t8 := hiMul t7 tHi
    have h1h : t ^ 1 ≤ (tHi : ℝ) / 100000 := by simpa using ht_le_tHi
    have h2h : t ^ 2 ≤ (t2 : ℝ) / 100000 := hpowH _ 1 h1h
    have h3h : t ^ 3 ≤ (t3 : ℝ) / 100000 := hpowH _ 2 h2h
    have h4h : t ^ 4 ≤ (t4 : ℝ) / 100000 := hpowH _ 3 h3h
    have h5h : t ^ 5 ≤ (t5 : ℝ) / 100000 := hpowH _ 4 h4h
    have h6h : t ^ 6 ≤ (t6 : ℝ) / 100000 := hpowH _ 5 h5h
    have h7h : t ^ 7 ≤ (t7 : ℝ) / 100000 := hpowH _ 6 h6h
    have h8h : t ^ 8 ≤ (t8 : ℝ) / 100000 := hpowH _ 7 h7h
    have d2 := hdivH t2 2 _ (by norm_num) h2h; have d3 := hdivH t3 6 _ (by norm_num) h3h
    have d4 := hdivH t4 24 _ (by norm_num) h4h; have d5 := hdivH t5 120 _ (by norm_num) h5h
    have d6 := hdivH t6 720 _ (by norm_num) h6h; have d7 := hdivH t7 5040 _ (by norm_num) h7h
    have d8 := hdivH t8 35840 _ (by norm_num) h8h
    push_cast at d2 d3 d4 d5 d6 d7 d8 ⊢; linarith
  set eLo := expHalfLo5 tLo; set eHi := expHalfHi5 tHi
  have hexp2 : Real.exp ((xN : ℝ) / 100000) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  have hexLo_pos : 0 < loMul eLo eLo := by
    have h1 : 100000 ≤ eLo := by
      dsimp only [eLo]; unfold expHalfLo5; dsimp only
      exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans
        (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
    unfold loMul; exact Nat.div_pos (Nat.le_trans (by norm_num) (Nat.mul_le_mul h1 h1)) (by norm_num)
  have hexHi_pos : 0 < hiMul eHi eHi := by
    have h1 : 100000 ≤ eHi := by
      dsimp only [eHi]; unfold expHalfHi5; dsimp only
      exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans
        (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans
        (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
    unfold hiMul
    exact Nat.div_pos (Nat.le_trans (by norm_num) (Nat.le_trans (Nat.mul_le_mul h1 h1) (Nat.le_add_right _ _))) (by norm_num)
  have hexLo_le : (loMul eLo eLo : ℝ) / 100000 ≤ Real.exp ((xN : ℝ) / 100000) := by
    rw [hexp2]; exact (loMul_le_real eLo eLo).trans (mul_le_mul heLo_le heLo_le (by positivity) (Real.exp_pos _).le)
  have hexHi_ge : Real.exp ((xN : ℝ) / 100000) ≤ (hiMul eHi eHi : ℝ) / 100000 := by
    rw [hexp2]; exact (mul_le_mul heHi_ge heHi_ge (Real.exp_pos _).le (by positivity)).trans (le_hiMul_real eHi eHi)
  rw [Real.exp_neg]
  constructor
  · have hhpos : (0 : ℝ) < (hiMul eHi eHi : ℝ) := Nat.cast_pos.mpr hexHi_pos
    have hR : (((100000 * 100000) / hiMul eHi eHi : ℕ) : ℝ) * (hiMul eHi eHi : ℝ) ≤ 100000 * 100000 := by
      exact_mod_cast Nat.div_mul_le_self (100000 * 100000) (hiMul eHi eHi)
    have hinv : (((100000 * 100000) / hiMul eHi eHi : ℕ) : ℝ) / 100000 ≤ ((hiMul eHi eHi : ℝ) / 100000)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (hiMul eHi eHi : ℝ) / 100000)]; nlinarith
    exact hinv.trans (inv_anti₀ (Real.exp_pos _) hexHi_ge)
  · have hlpos : (0 : ℝ) < (loMul eLo eLo : ℝ) := Nat.cast_pos.mpr hexLo_pos
    set d := loMul eLo eLo
    have hmod := Nat.div_add_mod (100000 * 100000 + d - 1) d
    have hlt : (100000 * 100000 + d - 1) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hexLo_pos)
    have hsub : 100000 * 100000 + d - 1 = 100000 * 100000 + (d - 1) := Nat.add_sub_assoc hexLo_pos (100000 * 100000)
    have hnat : 100000 * 100000 ≤ ((100000 * 100000 + d - 1) / d) * d := by
      rw [hsub] at hmod hlt ⊢; linarith [mul_comm d ((100000 * 100000 + (d - 1)) / d)]
    have hR : (100000 * 100000 : ℝ) ≤ (((100000 * 100000 + d - 1) / d : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast hnat
    have hinv : ((d : ℝ) / 100000)⁻¹ ≤ (((100000 * 100000 + d - 1) / d : ℕ) : ℝ) / 100000 := by
      rw [← one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) / 100000)]; nlinarith
    exact (inv_anti₀ (by positivity : (0 : ℝ) < (d : ℝ) / 100000) hexLo_le).trans hinv

/-- Exact scaled `ℤ` interval `[lo, hi]` for `E_j(zN / 10^5) * 10^5` (`j = 0..4`). -/
def evalE5 (j zN : ℕ) : ℤ × ℤ :=
  let z : ℤ := (zN : ℤ)
  let P : ℤ := 100000
  match j with
  | 0 => (P, P)
  | 1 => (2 * z, 2 * z)
  | 2 =>
    let num := 4 * z ^ 2 - 4 * P * z
    (num / P, cdivZ num P)
  | 3 =>
    let num := 8 * z ^ 3 - 24 * P * z ^ 2 + 8 * P ^ 2 * z
    (num / (P ^ 2), cdivZ num (P ^ 2))
  | _ =>
    let num := 16 * z ^ 4 - 96 * P * z ^ 3 + 112 * P ^ 2 * z ^ 2 - 16 * P ^ 3 * z
    (num / (P ^ 3), cdivZ num (P ^ 3))

private theorem evalE5_sound (j zN : ℕ) :
    let p := evalE5 j zN
    (p.1 : ℝ) / 100000 ≤ polyaEPoly j ((zN : ℝ) / 100000) ∧
    polyaEPoly j ((zN : ℝ) / 100000) ≤ (p.2 : ℝ) / 100000 := by
  set z : ℝ := (zN : ℝ) / 100000
  have hP : (0 : ℤ) < 100000 := by norm_num
  have hP2 : (0 : ℤ) < (100000 : ℤ) ^ 2 := by norm_num
  have hP3 : (0 : ℤ) < (100000 : ℤ) ^ 3 := by norm_num
  rcases j with _ | _ | _ | _ | j'
  · simp [evalE5, polyaEPoly]
  · simp only [evalE5, polyaEPoly]; dsimp only [z]; constructor <;> (push_cast; linarith)
  · dsimp only [evalE5, polyaEPoly]
    set num : ℤ := 4 * (zN : ℤ) ^ 2 - 4 * 100000 * (zN : ℤ)
    have hlo := div_le_div_of_nonneg_right (fdivZ_le_div (a := num) hP) (by norm_num : (0 : ℝ) ≤ 100000)
    have hhi := div_le_div_of_nonneg_right (div_le_cdivZ (a := num) hP) (by norm_num : (0 : ℝ) ≤ 100000)
    have heq : (num : ℝ) / ((100000 : ℤ) : ℝ) / 100000 = 4 * z ^ 2 - 4 * z := by dsimp only [num, z]; push_cast; ring
    rw [heq] at hlo hhi; exact ⟨hlo, hhi⟩
  · dsimp only [evalE5, polyaEPoly]
    set num : ℤ := 8 * (zN : ℤ) ^ 3 - 24 * 100000 * (zN : ℤ) ^ 2 + 8 * 100000 ^ 2 * (zN : ℤ)
    have hlo := div_le_div_of_nonneg_right (fdivZ_le_div (a := num) hP2) (by norm_num : (0 : ℝ) ≤ 100000)
    have hhi := div_le_div_of_nonneg_right (div_le_cdivZ (a := num) hP2) (by norm_num : (0 : ℝ) ≤ 100000)
    have heq : (num : ℝ) / (((100000 : ℤ) ^ 2 : ℤ) : ℝ) / 100000 = 8 * z ^ 3 - 24 * z ^ 2 + 8 * z := by
      dsimp only [num, z]; push_cast; ring
    rw [heq] at hlo hhi; exact ⟨hlo, hhi⟩
  · dsimp only [evalE5, polyaEPoly]
    set num : ℤ := 16 * (zN : ℤ) ^ 4 - 96 * 100000 * (zN : ℤ) ^ 3 +
      112 * 100000 ^ 2 * (zN : ℤ) ^ 2 - 16 * 100000 ^ 3 * (zN : ℤ)
    have hlo := div_le_div_of_nonneg_right (fdivZ_le_div (a := num) hP3) (by norm_num : (0 : ℝ) ≤ 100000)
    have hhi := div_le_div_of_nonneg_right (div_le_cdivZ (a := num) hP3) (by norm_num : (0 : ℝ) ≤ 100000)
    have heq : (num : ℝ) / (((100000 : ℤ) ^ 3 : ℤ) : ℝ) / 100000 = 16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z := by
      dsimp only [num, z]; push_cast; ring
    rw [heq] at hlo hhi; exact ⟨hlo, hhi⟩

/-- Conservative `ℤ` interval product of `[alo, ahi]/P * [blo, bhi]/P` scaled by `P = 10^5`. -/
def mulIv5 (alo ahi blo bhi : ℤ) : ℤ × ℤ :=
  let p1 := alo * blo; let p2 := alo * bhi; let p3 := ahi * blo; let p4 := ahi * bhi
  let mn := intMin (intMin p1 p2) (intMin p3 p4)
  let mx := intMax (intMax p1 p2) (intMax p3 p4)
  (mn / 100000, cdivZ mx 100000)

theorem mulIv5_sound {alo ahi blo bhi : ℤ} {x y : ℝ}
    (hx1 : (alo : ℝ) / 100000 ≤ x) (hx2 : x ≤ (ahi : ℝ) / 100000)
    (hy1 : (blo : ℝ) / 100000 ≤ y) (hy2 : y ≤ (bhi : ℝ) / 100000) :
    let p := mulIv5 alo ahi blo bhi
    (p.1 : ℝ) / 100000 ≤ x * y ∧ x * y ≤ (p.2 : ℝ) / 100000 := by
  dsimp only [mulIv5]
  set p1 := alo * blo; set p2 := alo * bhi; set p3 := ahi * blo; set p4 := ahi * bhi
  set mn := intMin (intMin p1 p2) (intMin p3 p4)
  set mx := intMax (intMax p1 p2) (intMax p3 p4)
  have hmn : (mn : ℝ) ≤ (p1 : ℝ) ∧ (mn : ℝ) ≤ (p2 : ℝ) ∧ (mn : ℝ) ≤ (p3 : ℝ) ∧ (mn : ℝ) ≤ (p4 : ℝ) := by
    have h1 := intMin_le (intMin p1 p2) (intMin p3 p4)
    have h2 := intMin_le p1 p2; have h3 := intMin_le p3 p4
    exact ⟨by exact_mod_cast h1.1.trans h2.1, by exact_mod_cast h1.1.trans h2.2,
      by exact_mod_cast h1.2.trans h3.1, by exact_mod_cast h1.2.trans h3.2⟩
  have hmx : (p1 : ℝ) ≤ (mx : ℝ) ∧ (p2 : ℝ) ≤ (mx : ℝ) ∧ (p3 : ℝ) ≤ (mx : ℝ) ∧ (p4 : ℝ) ≤ (mx : ℝ) := by
    have h1 := le_intMax (intMax p1 p2) (intMax p3 p4)
    have h2 := le_intMax p1 p2; have h3 := le_intMax p3 p4
    exact ⟨by exact_mod_cast h2.1.trans h1.1, by exact_mod_cast h2.2.trans h1.1,
      by exact_mod_cast h3.1.trans h1.2, by exact_mod_cast h3.2.trans h1.2⟩
  have hP : (0 : ℤ) < 100000 := by norm_num
  have hxy_lo : (mn : ℝ) / (100000 * 100000) ≤ x * y := by
    by_cases hv : 0 ≤ y
    · have h1 : ((alo : ℝ) / 100000) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hv
      by_cases ha : 0 ≤ (alo : ℝ)
      · have h2 := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ (alo : ℝ) / 100000 by positivity)
        push_cast [p1] at hmn; linarith
      · have h2 := mul_le_mul_of_nonpos_left hy2 (show (alo : ℝ) / 100000 ≤ 0 by linarith)
        push_cast [p2] at hmn; linarith
    · have h1 : ((ahi : ℝ) / 100000) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hv)
      by_cases ha : 0 ≤ (ahi : ℝ)
      · have h2 := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ (ahi : ℝ) / 100000 by positivity)
        push_cast [p3] at hmn; linarith
      · have h2 := mul_le_mul_of_nonpos_left hy2 (show (ahi : ℝ) / 100000 ≤ 0 by linarith)
        push_cast [p4] at hmn; linarith
  have hxy_hi : x * y ≤ (mx : ℝ) / (100000 * 100000) := by
    by_cases hv : 0 ≤ y
    · have h1 : x * y ≤ ((ahi : ℝ) / 100000) * y := mul_le_mul_of_nonneg_right hx2 hv
      by_cases ha : 0 ≤ (ahi : ℝ)
      · have h2 := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (ahi : ℝ) / 100000 by positivity)
        push_cast [p4] at hmx; linarith
      · have h2 := mul_le_mul_of_nonpos_left hy1 (show (ahi : ℝ) / 100000 ≤ 0 by linarith)
        push_cast [p3] at hmx; linarith
    · have h1 : x * y ≤ ((alo : ℝ) / 100000) * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hv)
      by_cases ha : 0 ≤ (alo : ℝ)
      · have h2 := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (alo : ℝ) / 100000 by positivity)
        push_cast [p2] at hmx; linarith
      · have h2 := mul_le_mul_of_nonpos_left hy1 (show (alo : ℝ) / 100000 ≤ 0 by linarith)
        push_cast [p1] at hmx; linarith
  have hf := fdivZ_le_div (a := mn) hP
  have hc := div_le_cdivZ (a := mx) hP
  constructor <;> (push_cast at hf hc ⊢; linarith)

/-- Pointwise `P = 10^5` enclosure of `gPolya j (a * xN / 10^5)`. -/
def gPtIv5 (j a xN enLo enHi : ℕ) : ℤ × ℤ :=
  let eaLo := loPowAux 8 enLo a
  let eaHi := hiPowAux 8 enHi a
  let ep := evalE5 j (a * xN)
  mulIv5 ep.1 ep.2 (eaLo : ℤ) (eaHi : ℤ)

private theorem gPtIv5_sound (j a xN enLo enHi : ℕ) (ha256 : a < 256)
    (henLo : (enLo : ℝ) / 100000 ≤ Real.exp (-((xN : ℝ) / 100000)))
    (henHi : Real.exp (-((xN : ℝ) / 100000)) ≤ (enHi : ℝ) / 100000) :
    let p := gPtIv5 j a xN enLo enHi
    (p.1 : ℝ) / 100000 ≤ gPolya j ((a : ℝ) * ((xN : ℝ) / 100000)) ∧
    gPolya j ((a : ℝ) * ((xN : ℝ) / 100000)) ≤ (p.2 : ℝ) / 100000 := by
  dsimp only [gPtIv5, gPolya]
  have ha8 : a < 2 ^ 8 := by norm_num; exact ha256
  have hexp_pow : Real.exp (-((a : ℝ) * ((xN : ℝ) / 100000))) = (Real.exp (-((xN : ℝ) / 100000))) ^ a := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have heaLo : (((loPowAux 8 enLo a : ℕ) : ℤ) : ℝ) / 100000 ≤ Real.exp (-((a : ℝ) * ((xN : ℝ) / 100000))) := by
    rw [Int.cast_natCast, hexp_pow]; exact loPowAux_le 8 enLo a ha8 henLo
  have heaHi : Real.exp (-((a : ℝ) * ((xN : ℝ) / 100000))) ≤ (((hiPowAux 8 enHi a : ℕ) : ℤ) : ℝ) / 100000 := by
    rw [Int.cast_natCast, hexp_pow]; exact hiPowAux_ge 8 enHi a ha8 (Real.exp_pos _).le henHi
  have hep := evalE5_sound j (a * xN)
  have hz_eq : (((a * xN : ℕ) : ℝ) / 100000) = (a : ℝ) * ((xN : ℝ) / 100000) := by push_cast; ring
  rw [hz_eq] at hep
  exact mulIv5_sound hep.1 hep.2 heaLo heaHi

/-- Universal piecewise-monotone `P = 10^5` box enclosure for `gPolya j (a * x)` on `[xloN/P, xhiN/P]`. -/
def gBoxIv5 (j a xloN xhiN enLoL enHiL enLoR enHiR : ℕ) : Option (ℤ × ℤ) :=
  let zloN := a * xloN; let zhiN := a * xhiN
  if !(intLeB (xloN : ℤ) (xhiN : ℤ) && intLeB 180000 (zloN : ℤ) && intLeB (a : ℤ) 255) then none
  else
    let lp := gPtIv5 j a xloN enLoL enHiL
    let rp := gPtIv5 j a xhiN enLoR enHiR
    match j with
    | 0 => some (rp.1, lp.2)
    | 1 => some (rp.1, lp.2)
    | 2 =>
      if intLeB (zhiN : ℤ) 261000 then some (lp.1, rp.2)
      else if intLeB 262000 (zloN : ℤ) then some (rp.1, lp.2)
      else if intLeB 260900 (zloN : ℤ) && intLeB (zhiN : ℤ) 262100 then some (lp.1 - 250, lp.2 + 250)
      else none
    | 3 =>
      if intLeB (zhiN : ℤ) 449000 then some (lp.1, rp.2)
      else if intLeB 450000 (zloN : ℤ) then some (rp.1, lp.2)
      else if intLeB 448900 (zloN : ℤ) && intLeB (zhiN : ℤ) 450100 then some (lp.1 - 600, lp.2 + 600)
      else none
    | 4 =>
      if intLeB (zhiN : ℤ) 265000 then some (rp.1, lp.2)
      else if intLeB 266000 (zloN : ℤ) && intLeB (zhiN : ℤ) 650000 then some (lp.1, rp.2)
      else if intLeB 652000 (zloN : ℤ) then some (rp.1, lp.2)
      else if intLeB 264900 (zloN : ℤ) && intLeB (zhiN : ℤ) 266100 then some (lp.1 - 3500, lp.2 + 3500)
      else if intLeB 649900 (zloN : ℤ) && intLeB (zhiN : ℤ) 652100 then some (lp.1 - 1000, lp.2 + 1000)
      else none
    | _ => none

private theorem gPolya_antitone_on {j : ℕ} (hj : j ≤ 4) {u v : ℝ} (hu : 0 < u)
    (hsign : ∀ z ∈ Set.Icc u v, 0 ≤ polyaEPolyNext j z) :
    AntitoneOn (gPolya j) (Set.Icc u v) :=
  antitoneOn_of_deriv_nonpos (convex_Icc u v)
    (continuousOn_of_forall_continuousAt fun z hz => (hasDerivAt_gPolya hj (by linarith [hz.1])).continuousAt)
    (fun z hz => (hasDerivAt_gPolya hj (by linarith [(interior_subset hz).1])).differentiableAt.differentiableWithinAt)
    fun z hz => by
      have hmem : z ∈ Set.Icc u v := interior_subset hz
      have hz_pos : 0 < z := by linarith [hmem.1]
      rw [(hasDerivAt_gPolya hj hz_pos.ne').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hsign z hmem)) (by positivity)) (Real.exp_pos _).le

private theorem gPolya_monotone_on {j : ℕ} (hj : j ≤ 4) {u v : ℝ} (hu : 0 < u)
    (hsign : ∀ z ∈ Set.Icc u v, polyaEPolyNext j z ≤ 0) :
    MonotoneOn (gPolya j) (Set.Icc u v) :=
  monotoneOn_of_deriv_nonneg (convex_Icc u v)
    (continuousOn_of_forall_continuousAt fun z hz => (hasDerivAt_gPolya hj (by linarith [hz.1])).continuousAt)
    (fun z hz => (hasDerivAt_gPolya hj (by linarith [(interior_subset hz).1])).differentiableAt.differentiableWithinAt)
    fun z hz => by
      have hmem : z ∈ Set.Icc u v := interior_subset hz
      have hz_pos : 0 < z := by linarith [hmem.1]
      rw [(hasDerivAt_gPolya hj hz_pos.ne').deriv]
      exact mul_nonneg (div_nonneg (neg_nonneg.mpr (hsign z hmem)) (by positivity)) (Real.exp_pos _).le

private theorem gPolya_mvt_on {j : ℕ} (hj : j ≤ 4) {u v M : ℝ} (hu : 0 < u)
    (hbd : ∀ z ∈ Set.Icc u v, |polyaEPolyNext j z / (2 * z) * Real.exp (-z)| ≤ M)
    {z : ℝ} (hz : z ∈ Set.Icc u v) : |gPolya j z - gPolya j u| ≤ M * (v - u) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gPolya j) (f' := fun t => -(polyaEPolyNext j t) / (2 * t) * Real.exp (-t))
    (s := Set.Icc u v) (C := M)
    (fun t ht => (hasDerivAt_gPolya hj (by linarith [ht.1])).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs, neg_div, neg_mul, abs_neg]; exact hbd t ht)
    (convex_Icc u v) (Set.left_mem_Icc.mpr (hz.1.trans hz.2)) hz
  simp only [Real.norm_eq_abs] at hmvt
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hbd z hz)
  have hdist : |z - u| ≤ v - u := by rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
  exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hM_nn)

private theorem exp_neg_two_le_inv7 : Real.exp (-2) ≤ 1 / 7 := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [exp_two_ge_738])

private theorem exp_neg_four_le_inv50 : Real.exp (-4) ≤ 1 / 50 := by
  rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
  rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_ge_738]

private theorem exp_neg_six_le_inv340 : Real.exp (-6) ≤ 1 / 340 := by
  rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
  rw [show (6 : ℝ) = 4 + 2 by norm_num, Real.exp_add]
  have h4 : (54 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_ge_738]
  nlinarith [exp_two_ge_738]

private theorem intLeB_nat_mul_le {a b k : ℕ} (h : intLeB ((a * b : ℕ) : ℤ) (k : ℤ) = true) :
    (a : ℝ) * ((b : ℝ) / 100000) ≤ (k : ℝ) / 100000 := by
  have hN : a * b ≤ k := by exact_mod_cast intLeB_spec h
  have hR : (a : ℝ) * (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN
  linarith

private theorem intLeB_le_nat_mul {a b k : ℕ} (h : intLeB (k : ℤ) ((a * b : ℕ) : ℤ) = true) :
    (k : ℝ) / 100000 ≤ (a : ℝ) * ((b : ℝ) / 100000) := by
  have hN : k ≤ a * b := by exact_mod_cast intLeB_spec h
  have hR : (k : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hN
  linarith

private theorem gBoxIv5_sound_j2 {a xloN xhiN : ℕ} {lp rp res : ℤ × ℤ} {x : ℝ}
    (hzlo_ge : (18 / 10 : ℝ) ≤ (a : ℝ) * ((xloN : ℝ) / 100000))
    (hz_mem : (a : ℝ) * x ∈ Set.Icc ((a : ℝ) * ((xloN : ℝ) / 100000)) ((a : ℝ) * ((xhiN : ℝ) / 100000)))
    (hlp : (lp.1 : ℝ) / 100000 ≤ gPolya 2 ((a : ℝ) * ((xloN : ℝ) / 100000)) ∧
      gPolya 2 ((a : ℝ) * ((xloN : ℝ) / 100000)) ≤ (lp.2 : ℝ) / 100000)
    (hrp : (rp.1 : ℝ) / 100000 ≤ gPolya 2 ((a : ℝ) * ((xhiN : ℝ) / 100000)) ∧
      gPolya 2 ((a : ℝ) * ((xhiN : ℝ) / 100000)) ≤ (rp.2 : ℝ) / 100000)
    (hEq : (if intLeB ((a * xhiN : ℕ) : ℤ) 261000 then some (lp.1, rp.2)
      else if intLeB 262000 ((a * xloN : ℕ) : ℤ) then some (rp.1, lp.2)
      else if intLeB 260900 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 262100 then some (lp.1 - 250, lp.2 + 250)
      else none) = some res) :
    (res.1 : ℝ) / 100000 ≤ gPolya 2 ((a : ℝ) * x) ∧ gPolya 2 ((a : ℝ) * x) ≤ (res.2 : ℝ) / 100000 := by
  set zlo := (a : ℝ) * ((xloN : ℝ) / 100000); set zhi := (a : ℝ) * ((xhiN : ℝ) / 100000)
  have hzlo_le : zlo ≤ zhi := hz_mem.1.trans hz_mem.2
  by_cases c1 : intLeB ((a * xhiN : ℕ) : ℤ) 261000 = true
  · simp only [c1, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
    have hzhi_le : zhi ≤ 261 / 100 := (intLeB_nat_mul_le (k := 261000) c1).trans (by norm_num)
    have hmono := gPolya_monotone_on (j := 2) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
      simp only [polyaEPolyNext, polyaEPoly]; have : t ^ 2 - 3 * t + 1 ≤ 0 := by nlinarith [ht.1, ht.2]
      nlinarith [ht.1]
    exact ⟨hlp.1.trans (hmono (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1),
      (hmono hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2).trans hrp.2⟩
  · simp only [Bool.eq_false_iff.mpr c1, Bool.false_eq_true, ↓reduceIte] at hEq
    by_cases c2 : intLeB 262000 ((a * xloN : ℕ) : ℤ) = true
    · simp only [c2, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
      have hzlo_262 : 262 / 100 ≤ zlo := (by norm_num : (262 / 100 : ℝ) ≤ (262000 : ℕ) / 100000).trans (intLeB_le_nat_mul (k := 262000) c2)
      have hanti := gPolya_antitone_on (j := 2) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
        simp only [polyaEPolyNext, polyaEPoly]; have : 0 ≤ t ^ 2 - 3 * t + 1 := by nlinarith [ht.1]
        nlinarith [ht.1]
      exact ⟨hrp.1.trans (hanti hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2),
        (hanti (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1).trans hlp.2⟩
    · simp only [Bool.eq_false_iff.mpr c2, Bool.false_eq_true, ↓reduceIte] at hEq
      by_cases c3 : (intLeB 260900 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 262100) = true
      · simp only [c3, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
        have hc3 := Bool.and_eq_true_iff.mp c3
        have hz1 : 2609 / 1000 ≤ zlo := (by norm_num : (2609 / 1000 : ℝ) ≤ (260900 : ℕ) / 100000).trans (intLeB_le_nat_mul (k := 260900) hc3.1)
        have hz2 : zhi ≤ 2621 / 1000 := (intLeB_nat_mul_le (k := 262100) hc3.2).trans (by norm_num)
        have hmvt := gPolya_mvt_on (j := 2) (by norm_num) (u := zlo) (v := zhi) (M := 1 / 5) (by linarith)
          (fun t ht => by
            simp only [polyaEPolyNext, polyaEPoly]
            have heq : (8 * t ^ 3 - 24 * t ^ 2 + 8 * t) / (2 * t) = 4 * (t ^ 2 - 3 * t + 1) := by field_simp [(by linarith [ht.1] : t ≠ 0)]; ring
            rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hq : |4 * (t ^ 2 - 3 * t + 1)| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
            have hex : Real.exp (-t) ≤ 1 / 7 := (Real.exp_le_exp.mpr (by linarith [ht.1])).trans exp_neg_two_le_inv7
            nlinarith [Real.exp_pos (-t)]) hz_mem
        have hdiff := abs_le.mp hmvt; push_cast; constructor <;> linarith [hlp.1, hlp.2]
      · simp only [Bool.eq_false_iff.mpr c3, Bool.false_eq_true, ↓reduceIte] at hEq; simp at hEq

private theorem gBoxIv5_sound_j3 {a xloN xhiN : ℕ} {lp rp res : ℤ × ℤ} {x : ℝ}
    (hzlo_ge : (18 / 10 : ℝ) ≤ (a : ℝ) * ((xloN : ℝ) / 100000))
    (hz_mem : (a : ℝ) * x ∈ Set.Icc ((a : ℝ) * ((xloN : ℝ) / 100000)) ((a : ℝ) * ((xhiN : ℝ) / 100000)))
    (hlp : (lp.1 : ℝ) / 100000 ≤ gPolya 3 ((a : ℝ) * ((xloN : ℝ) / 100000)) ∧
      gPolya 3 ((a : ℝ) * ((xloN : ℝ) / 100000)) ≤ (lp.2 : ℝ) / 100000)
    (hrp : (rp.1 : ℝ) / 100000 ≤ gPolya 3 ((a : ℝ) * ((xhiN : ℝ) / 100000)) ∧
      gPolya 3 ((a : ℝ) * ((xhiN : ℝ) / 100000)) ≤ (rp.2 : ℝ) / 100000)
    (hEq : (if intLeB ((a * xhiN : ℕ) : ℤ) 449000 then some (lp.1, rp.2)
      else if intLeB 450000 ((a * xloN : ℕ) : ℤ) then some (rp.1, lp.2)
      else if intLeB 448900 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 450100 then some (lp.1 - 600, lp.2 + 600)
      else none) = some res) :
    (res.1 : ℝ) / 100000 ≤ gPolya 3 ((a : ℝ) * x) ∧ gPolya 3 ((a : ℝ) * x) ≤ (res.2 : ℝ) / 100000 := by
  set zlo := (a : ℝ) * ((xloN : ℝ) / 100000); set zhi := (a : ℝ) * ((xhiN : ℝ) / 100000)
  have hzlo_le : zlo ≤ zhi := hz_mem.1.trans hz_mem.2
  by_cases c1 : intLeB ((a * xhiN : ℕ) : ℤ) 449000 = true
  · simp only [c1, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
    have hzhi_le : zhi ≤ 449 / 100 := (intLeB_nat_mul_le (k := 449000) c1).trans (by norm_num)
    have hmono := gPolya_monotone_on (j := 3) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
      simp only [polyaEPolyNext, polyaEPoly]
      have hfac : t ^ 3 - 6 * t ^ 2 + 7 * t - 1 = (t - 449 / 100) * (t ^ 2 - 151 / 100 * t + 2201 / 10000) - 11751 / 1000000 := by ring
      have hq : 0 ≤ t ^ 2 - 151 / 100 * t + 2201 / 10000 := by nlinarith [ht.1]
      have hcub : t ^ 3 - 6 * t ^ 2 + 7 * t - 1 ≤ 0 := by rw [hfac]; nlinarith [ht.2]
      nlinarith [ht.1]
    exact ⟨hlp.1.trans (hmono (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1),
      (hmono hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2).trans hrp.2⟩
  · simp only [Bool.eq_false_iff.mpr c1, Bool.false_eq_true, ↓reduceIte] at hEq
    by_cases c2 : intLeB 450000 ((a * xloN : ℕ) : ℤ) = true
    · simp only [c2, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
      have hzlo_450 : 450 / 100 ≤ zlo := (by norm_num : (450 / 100 : ℝ) ≤ (450000 : ℕ) / 100000).trans (intLeB_le_nat_mul (k := 450000) c2)
      have hanti := gPolya_antitone_on (j := 3) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
        simp only [polyaEPolyNext, polyaEPoly]
        have hfac : t ^ 3 - 6 * t ^ 2 + 7 * t - 1 = (t - 45 / 10) * (t ^ 2 - 15 / 10 * t + 25 / 100) + 125 / 1000 := by ring
        have hq : 0 ≤ t ^ 2 - 15 / 10 * t + 25 / 100 := by nlinarith [ht.1]
        have hcub : 0 ≤ t ^ 3 - 6 * t ^ 2 + 7 * t - 1 := by rw [hfac]; nlinarith [ht.1]
        nlinarith [ht.1]
      exact ⟨hrp.1.trans (hanti hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2),
        (hanti (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1).trans hlp.2⟩
    · simp only [Bool.eq_false_iff.mpr c2, Bool.false_eq_true, ↓reduceIte] at hEq
      by_cases c3 : (intLeB 448900 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 450100) = true
      · simp only [c3, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
        have hc3 := Bool.and_eq_true_iff.mp c3
        have hz1 : 4489 / 1000 ≤ zlo := (by norm_num : (4489 / 1000 : ℝ) ≤ (448900 : ℕ) / 100000).trans (intLeB_le_nat_mul (k := 448900) hc3.1)
        have hz2 : zhi ≤ 4501 / 1000 := (intLeB_nat_mul_le (k := 450100) hc3.2).trans (by norm_num)
        have hmvt := gPolya_mvt_on (j := 3) (by norm_num) (u := zlo) (v := zhi) (M := 1 / 5) (by linarith)
          (fun t ht => by
            simp only [polyaEPolyNext, polyaEPoly]
            have heq : (16 * t ^ 4 - 96 * t ^ 3 + 112 * t ^ 2 - 16 * t) / (2 * t) =
                8 * (t ^ 3 - 6 * t ^ 2 + 7 * t - 1) := by field_simp [(by linarith [ht.1] : t ≠ 0)]; ring
            rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hfac : t ^ 3 - 6 * t ^ 2 + 7 * t - 1 = (t - 45 / 10) * (t ^ 2 - 15 / 10 * t + 25 / 100) + 125 / 1000 := by ring
            have hq1 : 10 ≤ t ^ 2 - 15 / 10 * t + 25 / 100 ∧ t ^ 2 - 15 / 10 * t + 25 / 100 ≤ 15 := by constructor <;> nlinarith [ht.1, ht.2]
            have hcub : |8 * (t ^ 3 - 6 * t ^ 2 + 7 * t - 1)| ≤ 10 := by rw [hfac, abs_le]; constructor <;> nlinarith [ht.1, ht.2]
            have hex : Real.exp (-t) ≤ 1 / 50 := (Real.exp_le_exp.mpr (by linarith [ht.1])).trans exp_neg_four_le_inv50
            nlinarith [Real.exp_pos (-t)]) hz_mem
        have hdiff := abs_le.mp hmvt; push_cast; constructor <;> linarith [hlp.1, hlp.2]
      · simp only [Bool.eq_false_iff.mpr c3, Bool.false_eq_true, ↓reduceIte] at hEq; simp at hEq

private theorem gPolya4_mvt_win1 {zlo zhi x : ℝ} (hz1 : 2649 / 1000 ≤ zlo) (hz2 : zhi ≤ 2661 / 1000)
    (hz_mem : x ∈ Set.Icc zlo zhi) : |gPolya 4 x - gPolya 4 zlo| ≤ 2 * (zhi - zlo) :=
  gPolya_mvt_on (j := 4) (by norm_num) (u := zlo) (v := zhi) (M := 2) (by linarith)
    (fun t ht => by
      simp only [polyaEPolyNext, polyaEPoly5]
      have heq : (32 * t ^ 5 - 320 * t ^ 4 + 800 * t ^ 3 - 480 * t ^ 2 + 32 * t) / (2 * t) =
          16 * (t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1) := by field_simp [(by linarith [ht.1] : t ≠ 0)]; ring
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hfac : t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1 =
          (t - 265 / 100) * (t - 652 / 100) * (t ^ 2 - 83 / 100 * t + 1109 / 10000) + (357693 / 1000000 * t - 4580651 / 5000000) := by ring
      have hq : 4 ≤ t ^ 2 - 83 / 100 * t + 1109 / 10000 ∧ t ^ 2 - 83 / 100 * t + 1109 / 10000 ≤ 6 := by constructor <;> nlinarith [ht.1, ht.2]
      have hlin : -1 / 20 ≤ (t - 265 / 100) * (t - 652 / 100) ∧ (t - 265 / 100) * (t - 652 / 100) ≤ 1 / 20 := by constructor <;> nlinarith [ht.1, ht.2]
      have hp5 : |16 * (t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1)| ≤ 14 := by rw [hfac, abs_le]; constructor <;> nlinarith [ht.1, ht.2]
      have hex : Real.exp (-t) ≤ 1 / 7 := (Real.exp_le_exp.mpr (by linarith [ht.1])).trans exp_neg_two_le_inv7
      nlinarith [Real.exp_pos (-t)]) hz_mem

private theorem gPolya4_mvt_win2 {zlo zhi x : ℝ} (hz1 : 6499 / 1000 ≤ zlo) (hz2 : zhi ≤ 6521 / 1000)
    (hz_mem : x ∈ Set.Icc zlo zhi) : |gPolya 4 x - gPolya 4 zlo| ≤ (2 / 5) * (zhi - zlo) :=
  gPolya_mvt_on (j := 4) (by norm_num) (u := zlo) (v := zhi) (M := 2 / 5) (by linarith)
    (fun t ht => by
      simp only [polyaEPolyNext, polyaEPoly5]
      have heq : (32 * t ^ 5 - 320 * t ^ 4 + 800 * t ^ 3 - 480 * t ^ 2 + 32 * t) / (2 * t) =
          16 * (t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1) := by field_simp [(by linarith [ht.1] : t ≠ 0)]; ring
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hfac : t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1 =
          (t - 265 / 100) * (t - 652 / 100) * (t ^ 2 - 83 / 100 * t + 1109 / 10000) + (357693 / 1000000 * t - 4580651 / 5000000) := by ring
      have hq : 35 ≤ t ^ 2 - 83 / 100 * t + 1109 / 10000 ∧ t ^ 2 - 83 / 100 * t + 1109 / 10000 ≤ 40 := by constructor <;> nlinarith [ht.1, ht.2]
      have hlin : -1 / 10 ≤ (t - 265 / 100) * (t - 652 / 100) ∧ (t - 265 / 100) * (t - 652 / 100) ≤ 1 / 10 := by constructor <;> nlinarith [ht.1, ht.2]
      have hp5 : |16 * (t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1)| ≤ 136 := by rw [hfac, abs_le]; constructor <;> nlinarith [ht.1, ht.2]
      have hex : Real.exp (-t) ≤ 1 / 340 := (Real.exp_le_exp.mpr (by linarith [ht.1])).trans exp_neg_six_le_inv340
      nlinarith [Real.exp_pos (-t)]) hz_mem

private theorem gBoxIv5_sound_j4 {a xloN xhiN : ℕ} {lp rp res : ℤ × ℤ} {x : ℝ}
    (hzlo_ge : (18 / 10 : ℝ) ≤ (a : ℝ) * ((xloN : ℝ) / 100000))
    (hz_mem : (a : ℝ) * x ∈ Set.Icc ((a : ℝ) * ((xloN : ℝ) / 100000)) ((a : ℝ) * ((xhiN : ℝ) / 100000)))
    (hlp : (lp.1 : ℝ) / 100000 ≤ gPolya 4 ((a : ℝ) * ((xloN : ℝ) / 100000)) ∧
      gPolya 4 ((a : ℝ) * ((xloN : ℝ) / 100000)) ≤ (lp.2 : ℝ) / 100000)
    (hrp : (rp.1 : ℝ) / 100000 ≤ gPolya 4 ((a : ℝ) * ((xhiN : ℝ) / 100000)) ∧
      gPolya 4 ((a : ℝ) * ((xhiN : ℝ) / 100000)) ≤ (rp.2 : ℝ) / 100000)
    (hEq : (if intLeB ((a * xhiN : ℕ) : ℤ) 265000 then some (rp.1, lp.2)
      else if intLeB 266000 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 650000 then some (lp.1, rp.2)
      else if intLeB 652000 ((a * xloN : ℕ) : ℤ) then some (rp.1, lp.2)
      else if intLeB 264900 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 266100 then some (lp.1 - 3500, lp.2 + 3500)
      else if intLeB 649900 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 652100 then some (lp.1 - 1000, lp.2 + 1000)
      else none) = some res) :
    (res.1 : ℝ) / 100000 ≤ gPolya 4 ((a : ℝ) * x) ∧ gPolya 4 ((a : ℝ) * x) ≤ (res.2 : ℝ) / 100000 := by
  set zlo := (a : ℝ) * ((xloN : ℝ) / 100000); set zhi := (a : ℝ) * ((xhiN : ℝ) / 100000)
  have hzlo_le : zlo ≤ zhi := hz_mem.1.trans hz_mem.2
  by_cases c1 : intLeB ((a * xhiN : ℕ) : ℤ) 265000 = true
  · simp only [c1, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
    have hzhi_le : zhi ≤ 265 / 100 := (intLeB_nat_mul_le (k := 265000) c1).trans (by norm_num)
    have hanti := gPolya_antitone_on (j := 4) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
      unfold polyaEPolyNext polyaEPoly5
      have hfac : t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1 =
          (265 / 100 - t) * ((652 / 100 - t) * (t ^ 2 - 83 / 100 * t + 1109 / 10000) - 357693 / 1000000) + 3175625 / 100000000 := by ring
      have hq : 1 ≤ t ^ 2 - 83 / 100 * t + 1109 / 10000 := by nlinarith [ht.1]
      have hbr : 0 ≤ (652 / 100 - t) * (t ^ 2 - 83 / 100 * t + 1109 / 10000) - 357693 / 1000000 := by nlinarith [ht.2]
      have hp5 : 0 ≤ t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1 := by rw [hfac]; nlinarith [ht.2]
      rw [show 32 * t ^ 5 - 320 * t ^ 4 + 800 * t ^ 3 - 480 * t ^ 2 + 32 * t = 32 * t * (t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1) by ring]
      exact mul_nonneg (by linarith [ht.1]) hp5
    exact ⟨hrp.1.trans (hanti hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2),
      (hanti (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1).trans hlp.2⟩
  · simp only [Bool.eq_false_iff.mpr c1, Bool.false_eq_true, ↓reduceIte] at hEq
    by_cases c2 : (intLeB 266000 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 650000) = true
    · simp only [c2, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
      have hc2 := Bool.and_eq_true_iff.mp c2
      have hz1 : 266 / 100 ≤ zlo := (by norm_num : (266 / 100 : ℝ) ≤ (266000 : ℕ) / 100000).trans (intLeB_le_nat_mul (k := 266000) hc2.1)
      have hz2 : zhi ≤ 650 / 100 := (intLeB_nat_mul_le (k := 650000) hc2.2).trans (by norm_num)
      have hmono := gPolya_monotone_on (j := 4) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
        unfold polyaEPolyNext polyaEPoly5
        have hfac : t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1 =
            (t - 266 / 100) * (t - 650 / 100) * (t ^ 2 - 21 / 25 * t + 39 / 2500) + (-5211 / 15625 * t + 182569 / 250000) := by ring
        have hq : 0 ≤ t ^ 2 - 21 / 25 * t + 39 / 2500 := by nlinarith [ht.1]
        have hprod : (t - 266 / 100) * (t - 650 / 100) ≤ 0 := by nlinarith [ht.1, ht.2]
        have hp5 : t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1 ≤ 0 := by rw [hfac]; nlinarith [ht.1]
        rw [show 32 * t ^ 5 - 320 * t ^ 4 + 800 * t ^ 3 - 480 * t ^ 2 + 32 * t = 32 * t * (t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) hp5
      exact ⟨hlp.1.trans (hmono (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1),
        (hmono hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2).trans hrp.2⟩
    · simp only [Bool.eq_false_iff.mpr c2, Bool.false_eq_true, ↓reduceIte] at hEq
      by_cases c3 : intLeB 652000 ((a * xloN : ℕ) : ℤ) = true
      · simp only [c3, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
        have hz1 : 652 / 100 ≤ zlo := (by norm_num : (652 / 100 : ℝ) ≤ (652000 : ℕ) / 100000).trans (intLeB_le_nat_mul (k := 652000) c3)
        have hanti := gPolya_antitone_on (j := 4) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
          unfold polyaEPolyNext polyaEPoly5
          have hfac : t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1 =
              (t - 265 / 100) * (t - 652 / 100) * (t ^ 2 - 83 / 100 * t + 1109 / 10000) + (357693 / 1000000 * t - 4580651 / 5000000) := by ring
          have hq : 0 ≤ t ^ 2 - 83 / 100 * t + 1109 / 10000 := by nlinarith [ht.1]
          have hprod : 0 ≤ (t - 265 / 100) * (t - 652 / 100) := by nlinarith [ht.1]
          have hp5 : 0 ≤ t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1 := by rw [hfac]; nlinarith [ht.1]
          rw [show 32 * t ^ 5 - 320 * t ^ 4 + 800 * t ^ 3 - 480 * t ^ 2 + 32 * t = 32 * t * (t ^ 4 - 10 * t ^ 3 + 25 * t ^ 2 - 15 * t + 1) by ring]
          exact mul_nonneg (by linarith [ht.1]) hp5
        exact ⟨hrp.1.trans (hanti hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2),
          (hanti (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1).trans hlp.2⟩
      · simp only [Bool.eq_false_iff.mpr c3, Bool.false_eq_true, ↓reduceIte] at hEq
        by_cases c4 : (intLeB 264900 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 266100) = true
        · simp only [c4, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
          have hc4 := Bool.and_eq_true_iff.mp c4
          have hz1 : 2649 / 1000 ≤ zlo := (by norm_num : (2649 / 1000 : ℝ) ≤ (264900 : ℕ) / 100000).trans (intLeB_le_nat_mul (k := 264900) hc4.1)
          have hz2 : zhi ≤ 2661 / 1000 := (intLeB_nat_mul_le (k := 266100) hc4.2).trans (by norm_num)
          have hdiff := abs_le.mp (gPolya4_mvt_win1 hz1 hz2 hz_mem)
          push_cast; constructor <;> linarith [hlp.1, hlp.2]
        · simp only [Bool.eq_false_iff.mpr c4, Bool.false_eq_true, ↓reduceIte] at hEq
          by_cases c5 : (intLeB 649900 ((a * xloN : ℕ) : ℤ) && intLeB ((a * xhiN : ℕ) : ℤ) 652100) = true
          · simp only [c5, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
            have hc5 := Bool.and_eq_true_iff.mp c5
            have hz1 : 6499 / 1000 ≤ zlo := (by norm_num : (6499 / 1000 : ℝ) ≤ (649900 : ℕ) / 100000).trans (intLeB_le_nat_mul (k := 649900) hc5.1)
            have hz2 : zhi ≤ 6521 / 1000 := (intLeB_nat_mul_le (k := 652100) hc5.2).trans (by norm_num)
            have hdiff := abs_le.mp (gPolya4_mvt_win2 hz1 hz2 hz_mem)
            push_cast; constructor <;> linarith [hlp.1, hlp.2]
          · simp only [Bool.eq_false_iff.mpr c5, Bool.false_eq_true, ↓reduceIte] at hEq; simp at hEq

theorem gBoxIv5_sound {j a xloN xhiN enLoL enHiL enLoR enHiR : ℕ} {res : ℤ × ℤ}
    (hEq : gBoxIv5 j a xloN xhiN enLoL enHiL enLoR enHiR = some res)
    (hL1 : (enLoL : ℝ) / 100000 ≤ Real.exp (-((xloN : ℝ) / 100000)))
    (hL2 : Real.exp (-((xloN : ℝ) / 100000)) ≤ (enHiL : ℝ) / 100000)
    (hR1 : (enLoR : ℝ) / 100000 ≤ Real.exp (-((xhiN : ℝ) / 100000)))
    (hR2 : Real.exp (-((xhiN : ℝ) / 100000)) ≤ (enHiR : ℝ) / 100000)
    {x : ℝ} (hx1 : (xloN : ℝ) / 100000 ≤ x) (hx2 : x ≤ (xhiN : ℝ) / 100000) :
    (res.1 : ℝ) / 100000 ≤ gPolya j ((a : ℝ) * x) ∧ gPolya j ((a : ℝ) * x) ≤ (res.2 : ℝ) / 100000 := by
  unfold gBoxIv5 at hEq
  dsimp only at hEq
  by_cases hok : (intLeB (xloN : ℤ) (xhiN : ℤ) && intLeB 180000 ((a * xloN : ℕ) : ℤ) && intLeB (a : ℤ) 255) = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
    have h12 := Bool.and_eq_true_iff.mp hok
    have h1 := Bool.and_eq_true_iff.mp h12.1
    have hge_z : 180000 ≤ a * xloN := by exact_mod_cast intLeB_spec h1.2
    have ha256 : a < 256 := Nat.lt_succ_of_le (by exact_mod_cast intLeB_spec h12.2)
    set zlo : ℝ := (a : ℝ) * ((xloN : ℝ) / 100000)
    set zhi : ℝ := (a : ℝ) * ((xhiN : ℝ) / 100000)
    have hzlo_ge : (18 / 10 : ℝ) ≤ zlo := by
      have hR : (180000 : ℝ) ≤ (a : ℝ) * (xloN : ℝ) := by exact_mod_cast hge_z
      dsimp only [zlo]; linarith
    have hz_mem : (a : ℝ) * x ∈ Set.Icc zlo zhi :=
      ⟨mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg a), mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg a)⟩
    have hzlo_le : zlo ≤ zhi := hz_mem.1.trans hz_mem.2
    have hlp := gPtIv5_sound j a xloN enLoL enHiL ha256 hL1 hL2
    have hrp := gPtIv5_sound j a xhiN enLoR enHiR ha256 hR1 hR2
    rcases j with _ | _ | _ | _ | _ | j'
    · simp only [Option.some.injEq] at hEq; subst hEq
      have hanti := gPolya_antitone_on (j := 0) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
        simp only [polyaEPolyNext, polyaEPoly]; linarith [ht.1]
      exact ⟨hrp.1.trans (hanti hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2),
        (hanti (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1).trans hlp.2⟩
    · simp only [Option.some.injEq] at hEq; subst hEq
      have hanti := gPolya_antitone_on (j := 1) (by norm_num) (u := zlo) (v := zhi) (by linarith) fun t ht => by
        simp only [polyaEPolyNext, polyaEPoly]; nlinarith [ht.1]
      exact ⟨hrp.1.trans (hanti hz_mem (Set.right_mem_Icc.mpr hzlo_le) hz_mem.2),
        (hanti (Set.left_mem_Icc.mpr hzlo_le) hz_mem hz_mem.1).trans hlp.2⟩
    · exact gBoxIv5_sound_j2 hzlo_ge hz_mem hlp hrp hEq
    · exact gBoxIv5_sound_j3 hzlo_ge hz_mem hlp hrp hEq
    · exact gBoxIv5_sound_j4 hzlo_ge hz_mem hlp hrp hEq
    · simp at hEq
  · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, ↓reduceIte] at hEq; simp at hEq

end

#print axioms expNegPt5_sound
#print axioms gBoxIv5_sound

end ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono
