module

public import RiemannHypothesis.Research.SiegelCrossoverPositivityEngine
public import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.SiegelCrossoverPositivityEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: 10^5 FIXED-POINT INTEGER ARITHMETIC & EXPONENTIAL BRACKETS
-- ============================================================================

/-- Fixed-point `10^5` floor product. -/
def loMul (a b : ℕ) : ℕ := (a * b) / 100000

/-- Fixed-point `10^5` ceiling product. -/
def hiMul (a b : ℕ) : ℕ := (a * b + 99999) / 100000

/-- Binary-squaring fixed-point `10^5` lower power (`k < 2 ^ fuel`, single-occurrence `^ 2` + constructor `match`). -/
def loPowAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 100000
  | _ + 1, _, 0 => 100000
  | fuel + 1, a, k =>
    let sq := (loPowAux fuel a (k / 2) ^ 2) / 100000
    match k % 2 with
    | 1 => loMul sq a
    | _ => sq

/-- Binary-squaring fixed-point `10^5` upper power (`k < 2 ^ fuel`, single-occurrence `^ 2` + constructor `match`). -/
def hiPowAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 100000
  | _ + 1, _, 0 => 100000
  | fuel + 1, b, k =>
    let sq := (hiPowAux fuel b (k / 2) ^ 2 + 99999) / 100000
    match k % 2 with
    | 1 => hiMul sq b
    | _ => sq

/-- Structural-recursion `ℕ` prefix sum for kernel `rfl` evaluation. -/
def sumNatLoop (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumNatLoop f k + f k

/-- Structural-recursion `ℤ` prefix sum for kernel `rfl` evaluation. -/
def sumIntLoop (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => sumIntLoop f k + f k

/-- Pure-constructor `Bool` parity weight (avoids `Classical.propDecidable` in kernel `rfl`). -/
def parityWeight5 : Bool → ℕ → ℕ
  | true, _ => 1
  | false, n => n

/-- Pure-constructor `ℤ` sign selector (`+1 ↦ pos`, `-1 ↦ neg`, else `0`). -/
def intSignSelect5 : ℤ → ℤ → ℤ → ℤ
  | Int.ofNat 1, pos, _ => pos
  | Int.negSucc 0, _, neg => neg
  | _, _, _ => 0

/-- Pure-constructor `ℤ` negative-entry selector (`-1 ↦ val`, else `0`). -/
def intNegSelectNat5 : ℤ → ℕ → ℕ
  | Int.negSucc 0, val => val
  | _, _ => 0

/-- Pure-constructor `ℤ` positive-entry selector (`+1 ↦ val`, else `0`). -/
def intPosSelectNat5 : ℤ → ℕ → ℕ
  | Int.ofNat 1, val => val
  | _, _ => 0

/-- Equivalence between pure-constructor `parityWeight5` and classical `if`. -/
theorem parityWeight5_eq_ite (isEven : Bool) (n : ℕ) :
    parityWeight5 isEven n = if isEven then 1 else n := by
  cases isEven <;> rfl

/-- Equivalence between pure-constructor `intSignSelect5` and classical `if`. -/
theorem intSignSelect5_eq_ite (v pos neg : ℤ) :
    intSignSelect5 v pos neg = if v = 1 then pos else if v = -1 then neg else 0 := by
  rcases v with n | n
  · rcases n with _ | _ | n
    · change 0 = _; simp
    · change pos = _; simp
    · change 0 = if ((n + 2 : ℕ) : ℤ) = 1 then pos else if ((n + 2 : ℕ) : ℤ) = -1 then neg else 0
      have hge : (2 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 2 n
      have h1 : ((n + 2 : ℕ) : ℤ) ≠ 1 := by linarith
      have h2 : ((n + 2 : ℕ) : ℤ) ≠ -1 := by linarith
      simp only [h1, h2, ↓reduceIte]
  · rcases n with _ | n
    · change neg = _; simp
    · change 0 = if (-((n + 2 : ℕ) : ℤ)) = 1 then pos else if (-((n + 2 : ℕ) : ℤ)) = -1 then neg else 0
      have hge : (2 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 2 n
      have h1 : -((n + 2 : ℕ) : ℤ) ≠ 1 := by linarith
      have h2 : -((n + 2 : ℕ) : ℤ) ≠ -1 := by linarith
      simp only [h1, h2, ↓reduceIte]

/-- Equivalence between pure-constructor `intNegSelectNat5` and classical `if`. -/
theorem intNegSelectNat5_eq_ite (v : ℤ) (val : ℕ) :
    intNegSelectNat5 v val = if v = -1 then val else 0 := by
  rcases v with n | n
  · rcases n with _ | _ | n
    · change 0 = _; simp
    · change 0 = _; simp
    · change 0 = if ((n + 2 : ℕ) : ℤ) = -1 then val else 0
      have hge : (2 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 2 n
      have h2 : ((n + 2 : ℕ) : ℤ) ≠ -1 := by linarith
      simp only [h2, ↓reduceIte]
  · rcases n with _ | n
    · change val = _; simp
    · change 0 = if (-((n + 2 : ℕ) : ℤ)) = -1 then val else 0
      have hge : (2 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 2 n
      have h2 : -((n + 2 : ℕ) : ℤ) ≠ -1 := by linarith
      simp only [h2, ↓reduceIte]

/-- Equivalence between pure-constructor `intPosSelectNat5` and classical `if`. -/
theorem intPosSelectNat5_eq_ite (v : ℤ) (val : ℕ) :
    intPosSelectNat5 v val = if v = 1 then val else 0 := by
  rcases v with n | n
  · rcases n with _ | _ | n
    · change 0 = _; simp
    · change val = _; simp
    · change 0 = if ((n + 2 : ℕ) : ℤ) = 1 then val else 0
      have hge : (2 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 2 n
      have h1 : ((n + 2 : ℕ) : ℤ) ≠ 1 := by linarith
      simp only [h1, ↓reduceIte]
  · rcases n with _ | n
    · change 0 = _; simp
    · change 0 = if (-((n + 2 : ℕ) : ℤ)) = 1 then val else 0
      have hge : (2 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 2 n
      have h1 : -((n + 2 : ℕ) : ℤ) ≠ 1 := by linarith
      simp only [h1, ↓reduceIte]

private theorem sumNatLoop_eq (f : ℕ → ℕ) (M : ℕ) :
    (sumNatLoop f M : ℝ) = ∑ k ∈ Finset.range M, (f k : ℝ) := by
  induction M with
  | zero => simp [sumNatLoop]
  | succ k ih => simp [sumNatLoop, Finset.sum_range_succ, ih]

/-- Real cast equality for `sumIntLoop`. -/
theorem sumIntLoop_eq (f : ℕ → ℤ) (M : ℕ) :
    (sumIntLoop f M : ℝ) = ∑ k ∈ Finset.range M, (f k : ℝ) := by
  induction M with
  | zero => simp [sumIntLoop]
  | succ k ih => simp [sumIntLoop, Finset.sum_range_succ, ih]

private theorem loMul_le (a b : ℕ) :
    (loMul a b : ℝ) / 100000 ≤ ((a : ℝ) / 100000) * ((b : ℝ) / 100000) := by
  have hnat : loMul a b * 100000 ≤ a * b := Nat.div_mul_le_self (a * b) 100000
  have hR : (loMul a b : ℝ) * 100000 ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  linarith

private theorem le_hiMul (a b : ℕ) :
    ((a : ℝ) / 100000) * ((b : ℝ) / 100000) ≤ (hiMul a b : ℝ) / 100000 := by
  have hmod := Nat.div_add_mod (a * b + 99999) 100000
  have hlt : (a * b + 99999) % 100000 ≤ 99999 :=
    Nat.lt_succ_iff.mp (Nat.mod_lt (a * b + 99999) (by norm_num))
  have hnat : a * b ≤ hiMul a b * 100000 := by unfold hiMul; linarith
  have hR : (a : ℝ) * (b : ℝ) ≤ (hiMul a b : ℝ) * 100000 := by exact_mod_cast hnat
  linarith

/-- Soundness of binary-squaring fixed-point `10^5` lower power. -/
theorem loPowAux_le (fuel a k : ℕ) {e : ℝ} (hk : k < 2 ^ fuel)
    (hle : (a : ℝ) / 100000 ≤ e) :
    (loPowAux fuel a k : ℝ) / 100000 ≤ e ^ k := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0; norm_num [loPowAux]
  | succ fuel ih =>
    cases k with
    | zero => norm_num [loPowAux]
    | succ m =>
      have hk_half : (m + 1) / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        rw [h2] at hk; exact Nat.div_lt_of_lt_mul (by linarith)
      have hih := ih ((m + 1) / 2) hk_half
      have he0 : 0 ≤ e := le_trans (by positivity) hle
      have hsq : ((loPowAux fuel a ((m + 1) / 2) ^ 2) / 100000 : ℕ) / (100000 : ℝ) ≤
          e ^ (2 * ((m + 1) / 2)) := by
        rw [show (loPowAux fuel a ((m + 1) / 2) ^ 2) / 100000 =
            loMul (loPowAux fuel a ((m + 1) / 2)) (loPowAux fuel a ((m + 1) / 2)) by unfold loMul; rw [sq]]
        exact (loMul_le _ _).trans ((mul_le_mul hih hih (by positivity) (pow_nonneg he0 _)).trans (by rw [← pow_add, two_mul]))
      have hdm := Nat.div_add_mod (m + 1) 2
      simp only [loPowAux]
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [hodd]
        have heq : 2 * ((m + 1) / 2) + 1 = m + 1 := by linarith
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) * e := by rw [← pow_succ, heq]
        rw [hpow_eq]
        exact (loMul_le _ _).trans (mul_le_mul hsq hle (by positivity) (pow_nonneg he0 _))
      · have h0 : (m + 1) % 2 = 0 := by
          have hlt := Nat.mod_lt (m + 1) (by norm_num : 0 < 2)
          rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
          · exact Nat.lt_one_iff.mp hlt1
          · exact False.elim (hodd heq1)
        simp only [h0]
        have heq : 2 * ((m + 1) / 2) = m + 1 := by linarith
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) := by rw [heq]
        rw [hpow_eq]; exact hsq

/-- Soundness of binary-squaring fixed-point `10^5` upper power. -/
theorem hiPowAux_ge (fuel b k : ℕ) {e : ℝ} (hk : k < 2 ^ fuel)
    (he0 : 0 ≤ e) (hle : e ≤ (b : ℝ) / 100000) :
    e ^ k ≤ (hiPowAux fuel b k : ℝ) / 100000 := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0; norm_num [hiPowAux]
  | succ fuel ih =>
    cases k with
    | zero => norm_num [hiPowAux]
    | succ m =>
      have hk_half : (m + 1) / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        rw [h2] at hk; exact Nat.div_lt_of_lt_mul (by linarith)
      have hih := ih ((m + 1) / 2) hk_half
      have hsq : e ^ (2 * ((m + 1) / 2)) ≤
          (((hiPowAux fuel b ((m + 1) / 2) ^ 2 + 99999) / 100000 : ℕ) : ℝ) / 100000 := by
        rw [show (hiPowAux fuel b ((m + 1) / 2) ^ 2 + 99999) / 100000 =
            hiMul (hiPowAux fuel b ((m + 1) / 2)) (hiPowAux fuel b ((m + 1) / 2)) by unfold hiMul; rw [sq]]
        exact ((show e ^ (2 * ((m + 1) / 2)) = e ^ ((m + 1) / 2) * e ^ ((m + 1) / 2) by rw [two_mul, pow_add]).le.trans
          (mul_le_mul hih hih (pow_nonneg he0 _) (by positivity))).trans (le_hiMul _ _)
      have hdm := Nat.div_add_mod (m + 1) 2
      simp only [hiPowAux]
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [hodd]
        have heq : 2 * ((m + 1) / 2) + 1 = m + 1 := by linarith
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) * e := by rw [← pow_succ, heq]
        rw [hpow_eq]
        exact (mul_le_mul hsq hle he0 (by positivity)).trans (le_hiMul _ _)
      · have h0 : (m + 1) % 2 = 0 := by
          have hlt := Nat.mod_lt (m + 1) (by norm_num : 0 < 2)
          rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
          · exact Nat.lt_one_iff.mp hlt1
          · exact False.elim (hodd heq1)
        simp only [h0]
        have heq : 2 * ((m + 1) / 2) = m + 1 := by linarith
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) := by rw [heq]
        rw [hpow_eq]; exact hsq

/-- Two-sided `10^5` fixed-point bracket for `exp (-π * (r_num / r_den)^4 / D)` via degree-5 Taylor + `2^k` squaring. -/
theorem exp_neg_bracket_of_taylor (D k r_num r_den e0_lo e0_hi lo hi el_sq eh_sq : ℕ)
    (hD : 1 ≤ D) (hrd : 1 ≤ r_den) (hk3 : k ≤ 3)
    (helo_eq : loPowAux 4 e0_lo (2 ^ k) = el_sq) (hehi_eq : hiPowAux 4 e0_hi (2 ^ k) = eh_sq)
    (hel_pos : 0 < el_sq)
    (hw_le : (31416 / 10000 : ℝ) * (((r_num : ℝ) / (r_den : ℝ)) ^ 4) / ((D : ℝ) * (2 : ℝ) ^ k) ≤ 1)
    (h_tlo : let w := (31415 / 10000 : ℝ) * (((r_num : ℝ) / (r_den : ℝ)) ^ 4) / ((D : ℝ) * (2 : ℝ) ^ k)
      (e0_lo : ℝ) / 100000 ≤ 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120)
    (h_thi : let w := (31416 / 10000 : ℝ) * (((r_num : ℝ) / (r_den : ℝ)) ^ 4) / ((D : ℝ) * (2 : ℝ) ^ k)
      1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 + w ^ 6 * (7 / 4320) ≤ (e0_hi : ℝ) / 100000)
    (h_lo_inv : lo * eh_sq ≤ 10000000000) (h_hi_inv : 10000000000 ≤ hi * el_sq) :
    let t : ℝ := ((r_num : ℝ) / (r_den : ℝ)) ^ 4
    (lo : ℝ) / 100000 ≤ Real.exp (-Real.pi * t / (D : ℝ)) ∧
    Real.exp (-Real.pi * t / (D : ℝ)) ≤ (hi : ℝ) / 100000 := by
  dsimp only
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hrd_pos : (0 : ℝ) < (r_den : ℝ) := Nat.cast_pos.mpr (by linarith)
  set t : ℝ := ((r_num : ℝ) / (r_den : ℝ)) ^ 4
  have ht_nn : 0 ≤ t := by positivity
  set w_lo : ℝ := (31415 / 10000 : ℝ) * t / ((D : ℝ) * (2 : ℝ) ^ k)
  set w_hi : ℝ := (31416 / 10000 : ℝ) * t / ((D : ℝ) * (2 : ℝ) ^ k)
  have hwlo_nn : 0 ≤ w_lo := by positivity
  have hwhi_nn : 0 ≤ w_hi := by positivity
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hexp_wlo : (e0_lo : ℝ) / 100000 ≤ Real.exp w_lo := by
    have hs := Real.sum_le_exp_of_nonneg hwlo_nn 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs; linarith [h_tlo]
  have hexp_whi : Real.exp w_hi ≤ (e0_hi : ℝ) / 100000 := by
    have hb := Real.exp_bound' hwhi_nn hw_le (by norm_num : 0 < 6)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hb
    norm_num at hb; linarith [h_thi]
  have h2k_lt : 2 ^ k < 2 ^ 4 := Nat.pow_lt_pow_right (by norm_num) (by linarith)
  have hel_le : (el_sq : ℝ) / 100000 ≤ Real.exp (Real.pi * t / (D : ℝ)) := by
    rw [← helo_eq]
    refine (loPowAux_le 4 e0_lo (2 ^ k) h2k_lt hexp_wlo).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hmul : ((2 ^ k : ℕ) : ℝ) * w_lo = (31415 / 10000 : ℝ) * t / (D : ℝ) := by
      dsimp only [w_lo]; push_cast; field_simp [hD_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_lo.le ht_nn) hD_pos.le
  have heh_ge : Real.exp (Real.pi * t / (D : ℝ)) ≤ (eh_sq : ℝ) / 100000 := by
    rw [← hehi_eq]
    refine le_trans ?_ (hiPowAux_ge 4 e0_hi (2 ^ k) h2k_lt (Real.exp_pos _).le hexp_whi)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hmul : ((2 ^ k : ℕ) : ℝ) * w_hi = (31416 / 10000 : ℝ) * t / (D : ℝ) := by
      dsimp only [w_hi]; push_cast; field_simp [hD_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_hi.le ht_nn) hD_pos.le
  have hneg_eq : Real.exp (-Real.pi * t / (D : ℝ)) = 1 / Real.exp (Real.pi * t / (D : ℝ)) := by
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  rw [hneg_eq]
  have hpos_e : 0 < Real.exp (Real.pi * t / (D : ℝ)) := Real.exp_pos _
  have hel_posR : 0 < (el_sq : ℝ) / 100000 := by positivity
  have heh_posR : 0 < (eh_sq : ℝ) / 100000 := lt_of_lt_of_le hpos_e heh_ge
  have hloR : ((lo : ℝ) / 100000) * ((eh_sq : ℝ) / 100000) ≤ 1 := by
    have : (lo : ℝ) * (eh_sq : ℝ) ≤ 10000000000 := by exact_mod_cast h_lo_inv
    linarith
  have hhiR : 1 ≤ ((hi : ℝ) / 100000) * ((el_sq : ℝ) / 100000) := by
    have : (10000000000 : ℝ) ≤ (hi : ℝ) * (el_sq : ℝ) := by exact_mod_cast h_hi_inv
    linarith
  exact ⟨(le_div_iff₀ hpos_e).mpr (by nlinarith), (div_le_iff₀ hpos_e).mpr (by nlinarith)⟩

-- ============================================================================
-- SECTION 2: LIST-BASED FIXED-POINT CERTIFIERS FOR TIER A & TIER B
-- ============================================================================

private theorem exp_neg_mul_eq_pow (D m : ℕ) (t : ℝ) :
    Real.exp (-Real.pi * (m : ℝ) * t / (D : ℝ)) = (Real.exp (-Real.pi * t / (D : ℝ))) ^ m := by
  rw [← Real.exp_natCast_mul]; congr 1; ring

private theorem two_mul_add_one_le_sq {n : ℕ} (h3 : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by
  rw [sq]; nlinarith

/-- List-driven Tier-A dominance certificate (`0 < Θ_χ(t)` for all `t ≥ t₀`, plus `NoSiegelZeroPositivityContract` when `t₀ = 1`). -/
theorem tierA_of_fp_cert {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (isEven : Bool) (hpar : χ.Even ↔ isEven = true)
    (M hi finN e0N qN : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hM1 : 1 ≤ M) (hM_lt : (M + 2) ^ 2 < 1024)
    (hhi : Real.exp (-Real.pi * t₀ / (D : ℝ)) ≤ (hi : ℝ) / 100000)
    (vals : List ℤ) (hvals : ∀ k : ℕ, k < M → χZ (k + 2 : ℕ) = vals.getD k 0)
    (hfin : sumNatLoop (fun k => intNegSelectNat5 (vals.getD k 0)
      (parityWeight5 isEven (k + 2) * hiPowAux 10 hi ((k + 2) ^ 2 - 1))) M = finN)
    (he0 : hiPowAux 10 hi ((M + 2) ^ 2 - 1) = e0N)
    (hq : hiPowAux 10 hi (2 * (M + 2) + 1) = qN)
    (hq_lt : (qN : ℝ) < 100000)
    (hcheck : (finN : ℝ) / 100000 + ((e0N : ℝ) / 100000) * (if isEven then 1 / (1 - (qN : ℝ) / 100000)
      else ((M + 2 : ℕ) : ℝ) / (1 - (qN : ℝ) / 100000) + ((qN : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) ^ 2) < 1) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    (∀ t : ℝ, t₀ ≤ t → 0 < realParityTheta D χZ ε t) ∧
    (t₀ = 1 → NoSiegelZeroPositivityContract (completedCharAbsorber D χZ ε)) := by
  dsimp only
  refine tierA_monotone_dominance_positivity hD2 hlift M ht₀ ?_
  set e : ℝ := Real.exp (-Real.pi * t₀ / (D : ℝ))
  have he0_nn : 0 ≤ e := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have hfin_le : (∑ k ∈ Finset.range M,
      (if χZ (k + 2 : ℕ) = -1 then (match (if χ.Even then CharParity.even0 else CharParity.odd1) with
        | .even0 => (1 : ℝ) | .odd1 => ((k + 2 : ℕ) : ℝ)) else 0) *
      Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ))) ≤ (finN : ℝ) / 100000 := by
    rw [← hfin, sumNatLoop_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkM : k < M := Finset.mem_range.mp hk
    rw [hvals k hkM, intNegSelectNat5_eq_ite, parityWeight5_eq_ite]
    by_cases hv : vals.getD k 0 = -1
    · simp only [hv, ↓reduceIte]
      have h1 : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 (k + 2) (Nat.succ_pos _)
      have hcast : (((k + 2) ^ 2 - 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub h1]; push_cast; rfl
      have hexp_eq : Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) = e ^ ((k + 2) ^ 2 - 1) := by
        rw [← hcast, exp_neg_mul_eq_pow]
      have hlt10 : (k + 2) ^ 2 - 1 < 2 ^ 10 := by
        rw [h1024]
        exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt)
      have hpow := hiPowAux_ge 10 hi ((k + 2) ^ 2 - 1) hlt10 he0_nn hhi
      have hw_eq : (match (if χ.Even then CharParity.even0 else CharParity.odd1) with
          | .even0 => (1 : ℝ) | .odd1 => ((k + 2 : ℕ) : ℝ)) = ((if isEven then 1 else k + 2 : ℕ) : ℝ) := by
        cases isEven
        · have hne : ¬ χ.Even := fun h => by have := hpar.mp h; contradiction
          simp [hne]
        · have hev : χ.Even := hpar.mpr rfl
          simp [hev]
      rw [hexp_eq, hw_eq, Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    · simp only [hv, ↓reduceIte, zero_mul, Nat.cast_zero, zero_div, le_refl]
  have h1_leA : 1 ≤ (M + 2) ^ 2 := Nat.one_le_pow 2 (M + 2) (Nat.succ_pos _)
  have he0_le : Real.exp (-Real.pi * (((M + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) ≤ (e0N : ℝ) / 100000 := by
    have hcast : (((M + 2) ^ 2 - 1 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) ^ 2 - 1 := by rw [Nat.cast_sub h1_leA]; push_cast; rfl
    rw [← hcast, exp_neg_mul_eq_pow, ← he0]
    exact hiPowAux_ge 10 hi _ (by rw [h1024]; exact lt_of_le_of_lt (Nat.sub_le _ _) hM_lt) he0_nn hhi
  have hq_le : Real.exp (-Real.pi * ((2 * (M + 2) + 1 : ℕ) : ℝ) * t₀ / (D : ℝ)) ≤ (qN : ℝ) / 100000 := by
    rw [exp_neg_mul_eq_pow, ← hq]
    exact hiPowAux_ge 10 hi _ (by rw [h1024]; exact lt_of_le_of_lt (two_mul_add_one_le_sq (by linarith)) hM_lt) he0_nn hhi
  set qR : ℝ := Real.exp (-Real.pi * ((2 * (M + 2) + 1 : ℕ) : ℝ) * t₀ / (D : ℝ))
  have hqR_pos : 0 < qR := Real.exp_pos _
  have hden_pos : 0 < 1 - (qN : ℝ) / 100000 := by linarith
  have hden_le : 1 - (qN : ℝ) / 100000 ≤ 1 - qR := by linarith
  have h1qR_pos : 0 < 1 - qR := lt_of_lt_of_le hden_pos hden_le
  have hinv_le : 1 / (1 - qR) ≤ 1 / (1 - (qN : ℝ) / 100000) := div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
  have hqinv_le : qR / (1 - qR) ^ 2 ≤ ((qN : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) ^ 2 :=
    div_le_div₀ (by positivity) hq_le (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)
  have htail_le : (match (if χ.Even then CharParity.even0 else CharParity.odd1) with
      | .even0 => Real.exp (-Real.pi * (((M + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) / (1 - qR)
      | .odd1 => Real.exp (-Real.pi * (((M + 2 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) *
          (((M + 2 : ℕ) : ℝ) / (1 - qR) + qR / (1 - qR) ^ 2)) ≤
      ((e0N : ℝ) / 100000) * (if isEven then 1 / (1 - (qN : ℝ) / 100000)
        else ((M + 2 : ℕ) : ℝ) / (1 - (qN : ℝ) / 100000) + ((qN : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) ^ 2) := by
    cases isEven
    · have hne : ¬ χ.Even := fun h => by have := hpar.mp h; contradiction
      simp only [hne, ↓reduceIte, Bool.false_eq_true]
      have hbr_le : ((M + 2 : ℕ) : ℝ) / (1 - qR) + qR / (1 - qR) ^ 2 ≤
          ((M + 2 : ℕ) : ℝ) / (1 - (qN : ℝ) / 100000) + ((qN : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) ^ 2 :=
        add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le) hqinv_le
      exact mul_le_mul he0_le hbr_le (by positivity) (by positivity)
    · have hev : χ.Even := hpar.mpr rfl
      simp only [hev, ↓reduceIte]
      rw [div_eq_mul_one_div]
      exact mul_le_mul he0_le hinv_le (by positivity) (by positivity)
  exact lt_of_le_of_lt (add_le_add hfin_le htail_le) hcheck

/-- List-driven `m = 2` scaled negative-box sign certificate (`Θ_χ(t) < 0` on `[a, b]`). -/
theorem m2_box_of_fp_cert {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (hχ2 : χZ 2 = -1) (M : ℕ) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hia lob : ℕ) (hlob_pos : 0 < lob) (m2Z : ℤ) (e0m qm : ℕ)
    (hhia : Real.exp (-Real.pi * a / (D : ℝ)) ≤ (hia : ℝ) / 100000)
    (hlob : (lob : ℝ) / 100000 ≤ Real.exp (-Real.pi * b / (D : ℝ)))
    (vals : List ℤ) (hvals : ∀ n : ℕ, 1 ≤ n → n ≤ M → χZ (n : ℤ) = vals.getD (n - 1) 0)
    (hm2 : sumIntLoop (fun i =>
      let n := i + 3
      intSignSelect5 (vals.getD (n - 1) 0)
        ((n * hiPowAux 10 hia (n ^ 2 - 4) : ℕ) : ℤ)
        (-((n * loPowAux 10 lob (n ^ 2 - 4) : ℕ) : ℤ))) (M - 2) = m2Z)
    (he0 : hiPowAux 10 hia ((M + 1) ^ 2 - 4) = e0m)
    (hq : hiPowAux 10 hia (2 * (M + 1) + 1) = qm)
    (hq_lt : (qm : ℝ) < 100000)
    (hcheck : (100000 / (lob : ℝ)) ^ 3 - 2 + (m2Z : ℝ) / 100000 +
      ((e0m : ℝ) / 100000) * (((M + 1 : ℕ) : ℝ) / (1 - (qm : ℝ) / 100000) +
        ((qm : ℝ) / 100000) / (1 - (qm : ℝ) / 100000) ^ 2) < 0) :
    ∀ t ∈ Set.Icc a b, realParityTheta D χZ .odd1 t < 0 := by
  refine (oddTheta_nonpos_on_Icc_of_m2_cert hD2 hlift hχ2 M hM2 ha hab).2 ?_
  set ea : ℝ := Real.exp (-Real.pi * a / (D : ℝ))
  set eb : ℝ := Real.exp (-Real.pi * b / (D : ℝ))
  have hea0 : 0 ≤ ea := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have h3_le : Real.exp (3 * Real.pi * b / (D : ℝ)) ≤ (100000 / (lob : ℝ)) ^ 3 := by
    have hinv_eq : Real.exp (3 * Real.pi * b / (D : ℝ)) = (eb ^ 3)⁻¹ := by
      dsimp only [eb]; rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have hlob_p : 0 < (lob : ℝ) / 100000 := by positivity
    rw [hinv_eq, show (100000 / (lob : ℝ)) ^ 3 = (((lob : ℝ) / 100000) ^ 3)⁻¹ by field_simp [hlob_p.ne']]
    exact inv_anti₀ (pow_pos hlob_p 3) (pow_le_pow_left₀ hlob_p.le hlob 3)
  have hsum_le : (∑ n ∈ Finset.Icc 3 M,
      if χZ (n : ℤ) = 1 then (n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * a / (D : ℝ))
      else if χZ (n : ℤ) = -1 then -((n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 4) * b / (D : ℝ)))
      else 0) ≤ (m2Z : ℝ) / 100000 := by
    rw [← hm2, sumIntLoop_eq, Finset.sum_div]
    rw [show (∑ n ∈ Finset.Icc 3 M, _) = ∑ i ∈ Finset.range (M - 2),
        (if χZ ((i + 3 : ℕ) : ℤ) = 1 then ((i + 3 : ℕ) : ℝ) * Real.exp (-Real.pi * (((i + 3 : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ))
         else if χZ ((i + 3 : ℕ) : ℤ) = -1 then -(((i + 3 : ℕ) : ℝ) * Real.exp (-Real.pi * (((i + 3 : ℕ) : ℝ) ^ 2 - 4) * b / (D : ℝ)))
         else 0) by
      refine (Finset.sum_bij (fun i _ => i + 3)
        (fun i hi => Finset.mem_Icc.mpr ⟨by linarith, by have := Finset.mem_range.mp hi; have := Nat.sub_add_cancel hM2; linarith⟩)
        (fun _ _ _ _ h => by linarith)
        (fun n hn => ⟨n - 3, Finset.mem_range.mpr (by
          have h1 := (Finset.mem_Icc.mp hn).1; have h2 := (Finset.mem_Icc.mp hn).2
          have h3 := Nat.sub_add_cancel (by linarith : 3 ≤ n); have h4 := Nat.sub_add_cancel hM2; linarith),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1⟩) (fun _ _ => rfl)).symm]
    refine Finset.sum_le_sum fun i hi => ?_
    dsimp only
    have hiM : i + 3 ≤ M := by have := Finset.mem_range.mp hi; have := Nat.sub_add_cancel hM2; linarith
    rw [hvals (i + 3) (by linarith) hiM, intSignSelect5_eq_ite]
    set n := i + 3
    have h4n : 4 ≤ n ^ 2 := le_trans (by norm_num : 4 ≤ 3 ^ 2) (Nat.pow_le_pow_left (by dsimp only [n]; linarith) 2)
    have hlt10 : n ^ 2 - 4 < 2 ^ 10 := by
      rw [h1024]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt)
    have hcast : ((n ^ 2 - 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 4 := by rw [Nat.cast_sub h4n]; push_cast; rfl
    by_cases hv1 : vals.getD (n - 1) 0 = 1
    · rw [hv1]; simp only [↓reduceIte, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      rw [← hcast, exp_neg_mul_eq_pow,
        show (n : ℝ) * (hiPowAux 10 hia (n ^ 2 - 4) : ℝ) / 100000 = (n : ℝ) * ((hiPowAux 10 hia (n ^ 2 - 4) : ℝ) / 100000) by ring]
      exact mul_le_mul_of_nonneg_left (hiPowAux_ge 10 hia _ hlt10 hea0 hhia) (Nat.cast_nonneg _)
    · by_cases hvm1 : vals.getD (n - 1) 0 = -1
      · rw [hvm1]; simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, Int.cast_neg, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [← hcast, exp_neg_mul_eq_pow,
          show -((n : ℝ) * (loPowAux 10 lob (n ^ 2 - 4) : ℝ)) / 100000 = -((n : ℝ) * ((loPowAux 10 lob (n ^ 2 - 4) : ℝ) / 100000)) by ring]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (loPowAux_le 10 lob _ hlt10 hlob) (Nat.cast_nonneg _))
      · simp only [hv1, hvm1, ↓reduceIte, Int.cast_zero, zero_div, le_refl]
  have h4A : 4 ≤ (M + 1) ^ 2 := le_trans (by norm_num : 4 ≤ 3 ^ 2) (Nat.pow_le_pow_left (by linarith) 2)
  have he0_le : Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) ≤ (e0m : ℝ) / 100000 := by
    have hcast : (((M + 1) ^ 2 - 4 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) ^ 2 - 4 := by rw [Nat.cast_sub h4A]; push_cast; rfl
    rw [← hcast, exp_neg_mul_eq_pow, ← he0]
    exact hiPowAux_ge 10 hia _ (by rw [h1024]; exact lt_of_le_of_lt (Nat.sub_le _ _) hM_lt) hea0 hhia
  have hq_le : Real.exp (-Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * a / (D : ℝ)) ≤ (qm : ℝ) / 100000 := by
    rw [exp_neg_mul_eq_pow, ← hq]
    exact hiPowAux_ge 10 hia _ (by rw [h1024]; exact lt_of_le_of_lt (two_mul_add_one_le_sq (by linarith)) hM_lt) hea0 hhia
  set qR : ℝ := Real.exp (-Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * a / (D : ℝ))
  have hqR_pos : 0 < qR := Real.exp_pos _
  have hden_pos : 0 < 1 - (qm : ℝ) / 100000 := by linarith
  have hden_le : 1 - (qm : ℝ) / 100000 ≤ 1 - qR := by linarith
  have h1qR_pos : 0 < 1 - qR := lt_of_lt_of_le hden_pos hden_le
  have htail_le : Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 4) * a / (D : ℝ)) *
      (((M + 1 : ℕ) : ℝ) / (1 - qR) + qR / (1 - qR) ^ 2) ≤
      ((e0m : ℝ) / 100000) * (((M + 1 : ℕ) : ℝ) / (1 - (qm : ℝ) / 100000) +
        ((qm : ℝ) / 100000) / (1 - (qm : ℝ) / 100000) ^ 2) :=
    mul_le_mul he0_le (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le)
      (div_le_div₀ (by positivity) hq_le (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)))
      (by positivity) (by positivity)
  linarith

/-- List-driven tight crossover-gap lower bound `-M_gap ≤ Θ_χ(t)` on `[a, b]`. -/
theorem gap_of_fp_cert {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (M : ℕ) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hi1 lo0 gapNeg gapPos e0g qg : ℕ)
    (hhi1 : Real.exp (-Real.pi * a / (D : ℝ)) ≤ (hi1 : ℝ) / 100000)
    (hlo0 : (lo0 : ℝ) / 100000 ≤ Real.exp (-Real.pi * b / (D : ℝ)))
    (vals : List ℤ) (hvals : ∀ n : ℕ, 1 ≤ n → n ≤ M → χZ (n : ℤ) = vals.getD (n - 1) 0)
    (hneg : sumNatLoop (fun i => intNegSelectNat5 (vals.getD i 0) ((i + 1) * hiPowAux 10 hi1 ((i + 1) ^ 2))) M = gapNeg)
    (hpos : sumNatLoop (fun i => intPosSelectNat5 (vals.getD i 0) ((i + 1) * loPowAux 10 lo0 ((i + 1) ^ 2))) M = gapPos)
    (he0 : hiPowAux 10 hi1 ((M + 1) ^ 2) = e0g)
    (hq : hiPowAux 10 hi1 (2 * (M + 1) + 1) = qg) (hq_lt : (qg : ℝ) < 100000)
    (M_gap : ℝ)
    (hMg : 2 * ((gapNeg : ℝ) / 100000 + ((e0g : ℝ) / 100000) *
      (((M + 1 : ℕ) : ℝ) / (1 - (qg : ℝ) / 100000) + ((qg : ℝ) / 100000) / (1 - (qg : ℝ) / 100000) ^ 2) -
      (gapPos : ℝ) / 100000) ≤ M_gap) :
    ∀ t ∈ Set.Icc a b, -M_gap ≤ realParityTheta D χZ .odd1 t := by
  intro t ht
  have hbase := oddTheta_ge_neg_on_Icc_of_cutoff hD2 hlift M (by linarith) ha hab t ht
  have hea0 : 0 ≤ Real.exp (-Real.pi * a / (D : ℝ)) := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have hneg_le : (∑ n ∈ Finset.Icc 1 M,
      if χZ (n : ℤ) = -1 then (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * a / (D : ℝ)) else 0) ≤
      (gapNeg : ℝ) / 100000 := by
    rw [← hneg, sumNatLoop_eq, Finset.sum_div]
    rw [show (∑ n ∈ Finset.Icc 1 M, _) = ∑ i ∈ Finset.range M,
        (if χZ ((i + 1 : ℕ) : ℤ) = -1 then ((i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * a / (D : ℝ)) else 0) by
      refine (Finset.sum_bij (fun i _ => i + 1) (fun i hi => Finset.mem_Icc.mpr ⟨by linarith, by linarith [Finset.mem_range.mp hi]⟩)
        (fun _ _ _ _ h => by linarith) (fun n hn => ⟨n - 1, Finset.mem_range.mpr (by
          have := Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1; linarith [(Finset.mem_Icc.mp hn).2]),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1⟩) (fun _ _ => rfl)).symm]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiM := Finset.mem_range.mp hi
    rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel, intNegSelectNat5_eq_ite]
    by_cases hv : vals.getD i 0 = -1
    · rw [hv]; simp only [↓reduceIte, Nat.cast_mul]
      rw [show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow,
        show ((i + 1 : ℕ) : ℝ) * (hiPowAux 10 hi1 ((i + 1) ^ 2) : ℝ) / 100000 =
          ((i + 1 : ℕ) : ℝ) * ((hiPowAux 10 hi1 ((i + 1) ^ 2) : ℝ) / 100000) by ring]
      have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
      exact mul_le_mul_of_nonneg_left (hiPowAux_ge 10 hi1 _ hlt10 hea0 hhi1) (Nat.cast_nonneg _)
    · simp only [hv, ↓reduceIte, Nat.cast_zero, zero_div, le_refl]
  have hpos_ge : (gapPos : ℝ) / 100000 ≤ ∑ n ∈ Finset.Icc 1 M,
      if χZ (n : ℤ) = 1 then (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * b / (D : ℝ)) else 0 := by
    rw [← hpos, sumNatLoop_eq, Finset.sum_div]
    rw [show (∑ n ∈ Finset.Icc 1 M, _) = ∑ i ∈ Finset.range M,
        (if χZ ((i + 1 : ℕ) : ℤ) = 1 then ((i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * b / (D : ℝ)) else 0) by
      refine (Finset.sum_bij (fun i _ => i + 1) (fun i hi => Finset.mem_Icc.mpr ⟨by linarith, by linarith [Finset.mem_range.mp hi]⟩)
        (fun _ _ _ _ h => by linarith) (fun n hn => ⟨n - 1, Finset.mem_range.mpr (by
          have := Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1; linarith [(Finset.mem_Icc.mp hn).2]),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1⟩) (fun _ _ => rfl)).symm]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiM := Finset.mem_range.mp hi
    rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel, intPosSelectNat5_eq_ite]
    by_cases hv : vals.getD i 0 = 1
    · rw [hv]; simp only [↓reduceIte, Nat.cast_mul]
      rw [show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow,
        show ((i + 1 : ℕ) : ℝ) * (loPowAux 10 lo0 ((i + 1) ^ 2) : ℝ) / 100000 =
          ((i + 1 : ℕ) : ℝ) * ((loPowAux 10 lo0 ((i + 1) ^ 2) : ℝ) / 100000) by ring]
      have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
      exact mul_le_mul_of_nonneg_left (loPowAux_le 10 lo0 _ hlt10 hlo0) (Nat.cast_nonneg _)
    · simp only [hv, ↓reduceIte, Nat.cast_zero, zero_div, le_refl]
  have he0_le : Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * a / (D : ℝ)) ≤ (e0g : ℝ) / 100000 := by
    rw [show ((M + 1 : ℕ) : ℝ) ^ 2 = (((M + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow, ← he0]
    exact hiPowAux_ge 10 hi1 _ (by rw [h1024]; exact hM_lt) hea0 hhi1
  have hq_le : Real.exp (-Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * a / (D : ℝ)) ≤ (qg : ℝ) / 100000 := by
    rw [exp_neg_mul_eq_pow, ← hq]
    exact hiPowAux_ge 10 hi1 _ (by rw [h1024]; exact lt_of_le_of_lt (two_mul_add_one_le_sq (by linarith)) hM_lt) hea0 hhi1
  set qR : ℝ := Real.exp (-Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * a / (D : ℝ))
  have hqR_pos : 0 < qR := Real.exp_pos _
  have hden_pos : 0 < 1 - (qg : ℝ) / 100000 := by linarith
  have hden_le : 1 - (qg : ℝ) / 100000 ≤ 1 - qR := by linarith
  have h1qR_pos : 0 < 1 - qR := lt_of_lt_of_le hden_pos hden_le
  have htail_le : Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * a / (D : ℝ)) *
      (((M + 1 : ℕ) : ℝ) / (1 - qR) + qR / (1 - qR) ^ 2) ≤
      ((e0g : ℝ) / 100000) * (((M + 1 : ℕ) : ℝ) / (1 - (qg : ℝ) / 100000) +
        ((qg : ℝ) / 100000) / (1 - (qg : ℝ) / 100000) ^ 2) :=
    mul_le_mul he0_le (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le)
      (div_le_div₀ (by positivity) hq_le (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)))
      (by positivity) (by positivity)
  linarith

/-- List-driven two-sided fixed-point bracket for `oddThetaAntideriv D χZ t`. -/
theorem antideriv_of_fp_cert {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (M L : ℕ) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024) (hL_pos : 0 < L)
    (hL_dvd : ∀ i : ℕ, i < M → (i + 1) ∣ L)
    {t : ℝ} (ht : 0 < t) (loe hie : ℕ) (fLoZ fHiZ : ℤ) (e0F qF : ℕ)
    (hloe : (loe : ℝ) / 100000 ≤ Real.exp (-Real.pi * t / (D : ℝ)))
    (hhie : Real.exp (-Real.pi * t / (D : ℝ)) ≤ (hie : ℝ) / 100000)
    (vals : List ℤ) (hvals : ∀ n : ℕ, 1 ≤ n → n ≤ M → χZ (n : ℤ) = vals.getD (n - 1) 0)
    (hflo : sumIntLoop (fun i =>
      intSignSelect5 (vals.getD i 0)
        (((L / (i + 1)) * loPowAux 10 loe ((i + 1) ^ 2) : ℕ) : ℤ)
        (-(((L / (i + 1)) * hiPowAux 10 hie ((i + 1) ^ 2) : ℕ) : ℤ))) M = fLoZ)
    (hfhi : sumIntLoop (fun i =>
      intSignSelect5 (vals.getD i 0)
        (((L / (i + 1)) * hiPowAux 10 hie ((i + 1) ^ 2) : ℕ) : ℤ)
        (-(((L / (i + 1)) * loPowAux 10 loe ((i + 1) ^ 2) : ℕ) : ℤ))) M = fHiZ)
    (he0 : hiPowAux 10 hie ((M + 1) ^ 2) = e0F)
    (hq : hiPowAux 10 hie (2 * M + 3) = qF) (hq_lt : (qF : ℝ) < 100000) :
    let err : ℝ := (1 / ((M + 1 : ℕ) : ℝ)) * ((e0F : ℝ) / 100000) / (1 - (qF : ℝ) / 100000)
    (2 * (D : ℝ) / Real.pi) * ((fLoZ : ℝ) / ((L : ℝ) * 100000) - err) ≤ oddThetaAntideriv D χZ t ∧
    oddThetaAntideriv D χZ t ≤ (2 * (D : ℝ) / Real.pi) * ((fHiZ : ℝ) / ((L : ℝ) * 100000) + err) := by
  dsimp only
  have hbr := (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).2.2.2.2 M (by linarith) ht
  have hfac_pos : 0 < 2 * (D : ℝ) / Real.pi := by positivity
  have hL_posR : 0 < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have he0_nn : 0 ≤ Real.exp (-Real.pi * t / (D : ℝ)) := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have hfin_br : (fLoZ : ℝ) / ((L : ℝ) * 100000) ≤
      (∑ i ∈ Finset.range M, ((χZ (i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) ∧
      (∑ i ∈ Finset.range M, ((χZ (i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) ≤ (fHiZ : ℝ) / ((L : ℝ) * 100000) := by
    have hdiv_cast : ∀ i : ℕ, i < M → ((L / (i + 1) : ℕ) : ℝ) / (L : ℝ) = 1 / ((i + 1 : ℕ) : ℝ) := fun i hi => by
      rw [Nat.cast_div (hL_dvd i hi) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]
      field_simp [hL_posR.ne', (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]
    constructor
    · rw [← hflo, sumIntLoop_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiM := Finset.mem_range.mp hi
      rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel, intSignSelect5_eq_ite]
      have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
      by_cases hv1 : vals.getD i 0 = 1
      · rw [hv1]; simp only [↓reduceIte, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show ((L / (i + 1) : ℕ) : ℝ) * (loPowAux 10 loe ((i + 1) ^ 2) : ℝ) / ((L : ℝ) * 100000) =
            (((L / (i + 1) : ℕ) : ℝ) / (L : ℝ)) * ((loPowAux 10 loe ((i + 1) ^ 2) : ℝ) / 100000) by ring,
          hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow]
        exact mul_le_mul_of_nonneg_left (loPowAux_le 10 loe _ hlt10 hloe) (by positivity)
      · by_cases hvm1 : vals.getD i 0 = -1
        · rw [hvm1]; simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
          rw [show -(((L / (i + 1) : ℕ) : ℝ) * (hiPowAux 10 hie ((i + 1) ^ 2) : ℝ)) / ((L : ℝ) * 100000) =
              -((((L / (i + 1) : ℕ) : ℝ) / (L : ℝ)) * ((hiPowAux 10 hie ((i + 1) ^ 2) : ℝ) / 100000)) by ring,
            hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow,
            neg_div, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (hiPowAux_ge 10 hie _ hlt10 he0_nn hhie) (by positivity))
        · have hv0 : vals.getD i 0 = 0 := by
            rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
          rw [hv0]; norm_num
    · rw [← hfhi, sumIntLoop_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiM := Finset.mem_range.mp hi
      rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel, intSignSelect5_eq_ite]
      have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
        rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
      by_cases hv1 : vals.getD i 0 = 1
      · rw [hv1]; simp only [↓reduceIte, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show ((L / (i + 1) : ℕ) : ℝ) * (hiPowAux 10 hie ((i + 1) ^ 2) : ℝ) / ((L : ℝ) * 100000) =
            (((L / (i + 1) : ℕ) : ℝ) / (L : ℝ)) * ((hiPowAux 10 hie ((i + 1) ^ 2) : ℝ) / 100000) by ring,
          hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow]
        exact mul_le_mul_of_nonneg_left (hiPowAux_ge 10 hie _ hlt10 he0_nn hhie) (by positivity)
      · by_cases hvm1 : vals.getD i 0 = -1
        · rw [hvm1]; simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
          rw [show -(((L / (i + 1) : ℕ) : ℝ) * (loPowAux 10 loe ((i + 1) ^ 2) : ℝ)) / ((L : ℝ) * 100000) =
              -((((L / (i + 1) : ℕ) : ℝ) / (L : ℝ)) * ((loPowAux 10 loe ((i + 1) ^ 2) : ℝ) / 100000)) by ring,
            hdiv_cast i hiM, show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow,
            neg_div, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (loPowAux_le 10 loe _ hlt10 hloe) (by positivity))
        · have hv0 : vals.getD i 0 = 0 := by
            rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
            · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
          rw [hv0]; norm_num
  have he0_le : Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤ (e0F : ℝ) / 100000 := by
    rw [show ((M + 1 : ℕ) : ℝ) ^ 2 = (((M + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow, ← he0]
    exact hiPowAux_ge 10 hie _ (by rw [h1024]; exact hM_lt) he0_nn hhie
  have hq_le : Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ)) ≤ (qF : ℝ) / 100000 := by
    rw [exp_neg_mul_eq_pow, ← hq]
    have h23 : 2 * M + 3 = 2 * (M + 1) + 1 := by ring
    exact hiPowAux_ge 10 hie _ (by rw [h1024, h23]; exact lt_of_le_of_lt (two_mul_add_one_le_sq (by linarith)) hM_lt) he0_nn hhie
  set qR : ℝ := Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ))
  have hden_pos : 0 < 1 - (qF : ℝ) / 100000 := by linarith
  have hden_le : 1 - (qF : ℝ) / 100000 ≤ 1 - qR := by linarith
  have herr_le : (1 / ((M + 1 : ℕ) : ℝ)) * Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) / (1 - qR) ≤
      (1 / ((M + 1 : ℕ) : ℝ)) * ((e0F : ℝ) / 100000) / (1 - (qF : ℝ) / 100000) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he0_le (by positivity)) hden_pos hden_le
  have habs_b := abs_le.mp hbr
  have hmul_err : (2 * (D : ℝ) / Real.pi) * (1 / ((M + 1 : ℕ) : ℝ)) *
      Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) / (1 - qR) ≤
      (2 * (D : ℝ) / Real.pi) * ((1 / ((M + 1 : ℕ) : ℝ)) * ((e0F : ℝ) / 100000) / (1 - (qF : ℝ) / 100000)) := by
    rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left herr_le hfac_pos.le
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hfin_br.1 hfac_pos.le, mul_le_mul_of_nonneg_left hfin_br.2 hfac_pos.le]

/-- Helper for combining two factored antiderivative brackets into a difference lower bound. -/
theorem antideriv_diff_ge {c a b lo1 hi2 d : ℝ} (hc : 0 ≤ c)
    (h1 : c * lo1 ≤ a) (h2 : b ≤ c * hi2) (hd : d ≤ lo1 - hi2) :
    c * d ≤ a - b := by
  have := mul_le_mul_of_nonneg_left hd hc
  linarith

/-- Helper combining the `2D/π`-scaled Tier-B antiderivative surplus against the gap penalty via `π < 3.1416`. -/
theorem tierB_combine_pos {D : ℕ} (hD : 1 ≤ D) {s_lo M_gap r₁ r₀ L_neg L_pos : ℝ}
    (hs_nn : 0 ≤ s_lo)
    (hLsum : (2 * (D : ℝ) / Real.pi) * s_lo ≤ L_neg + L_pos)
    (hnum : 0 < (2 * (D : ℝ) / (31416 / 10000 : ℝ)) * s_lo - M_gap * ((4 / 3 : ℝ) * (r₀ ^ 3 - r₁ ^ 3))) :
    0 < L_neg - M_gap * ((4 / 3 : ℝ) * (r₀ ^ 3 - r₁ ^ 3)) + L_pos := by
  have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hfac : 2 * (D : ℝ) / (31416 / 10000 : ℝ) ≤ 2 * (D : ℝ) / Real.pi :=
    div_le_div_of_nonneg_left (by positivity) Real.pi_pos hpi_lt.le
  have := mul_le_mul_of_nonneg_right hfac hs_nn
  linarith

-- ============================================================================
-- SECTION 3: PURE-ALGEBRAIC LEGENDRE SYMBOL EVALUATORS & TIER-A BUNDLE
-- ============================================================================

/-- Pure-algebraic square-witness Legendre evaluator `χ_p(a) = 1`. -/
theorem qchar_sq {p : ℕ} [Fact p.Prime] {a x : ℕ}
    (ha : a % p ≠ 0) (hx : (x * x) % p = a % p) :
    quadraticChar (ZMod p) (a : ZMod p) = 1 := by
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp h))
  refine (quadraticChar_one_iff_isSquare ha0).mpr ⟨(x : ZMod p), ?_⟩
  rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hx.symm

/-- Pure-algebraic Euler-criterion non-residue Legendre evaluator `χ_p(a) = -1`. -/
theorem qchar_nonsq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℕ}
    (ha : a % p ≠ 0) (hpow : a ^ (p / 2) % p = p - 1) :
    quadraticChar (ZMod p) (a : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp h))
  rw [quadraticChar_eq_pow_of_char_ne_two hrc ha0, ZMod.card p]
  have hne1 : (a : ZMod p) ^ (p / 2) ≠ 1 := by
    intro h1
    have hmod : a ^ (p / 2) % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by simpa [Nat.cast_pow] using h1)
    rw [hpow, Nat.mod_eq_of_lt hp.one_lt] at hmod
    have h3 : 3 ≤ p := by
      rcases lt_or_eq_of_le hp.two_le with h | h
      · exact h
      · exact False.elim (hp2 h.symm)
    have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ p)
    linarith
  simp [hne1]

/-- Multiplicativity helper for `quadraticChar (ZMod p)` on `ℕ` casts. -/
theorem qchar_mul {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    quadraticChar (ZMod p) ((a * b : ℕ) : ZMod p) =
      quadraticChar (ZMod p) (a : ZMod p) * quadraticChar (ZMod p) (b : ZMod p) := by
  rw [Nat.cast_mul, map_mul]

/-- Unconditional Siegel-zero exclusion bundle for a single real primitive character `χ` mod `D`. -/
def CertifiedNoSiegelZero (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D) (χZ : ℤ → ℤ) : Prop :=
  χ.IsPrimitive ∧ χ⁻¹ = χ ∧ χ.rootNumber = 1 ∧ IsRealCharLift D χ χZ ∧
  NoSiegelZeroPositivityContract (completedCharAbsorber D χZ (if χ.Even then .even0 else .odd1)) ∧
  (∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
  (∀ β₀ : ℝ, 1 / 2 < β₀ → β₀ < 1 → Nonempty (SiegelZeroParityInterface D (fun n => χZ n)))

/-- One-shot Tier-A wrapper discharging `CertifiedNoSiegelZero D χ χZ` from a single `t₀ = 1` fixed-point certificate. -/
theorem cert_of_tierA {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hlift : IsRealCharLift D χ χZ)
    (isEven : Bool) (hpar : χ.Even ↔ isEven = true)
    (M k e0l e0h lo hi el_sq eh_sq finN e0N qN : ℕ)
    (hk3 : k ≤ 3) (hM1 : 1 ≤ M) (hM_lt : (M + 2) ^ 2 < 1024)
    (helo_eq : loPowAux 4 e0l (2 ^ k) = el_sq) (hehi_eq : hiPowAux 4 e0h (2 ^ k) = eh_sq) (hel_pos : 0 < el_sq)
    (hw_le : (31416 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k) ≤ 1)
    (h_tlo : let w := (31415 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k)
      (e0l : ℝ) / 100000 ≤ 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120)
    (h_thi : let w := (31416 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k)
      1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 + w ^ 6 * (7 / 4320) ≤ (e0h : ℝ) / 100000)
    (h_lo_inv : lo * eh_sq ≤ 10000000000) (h_hi_inv : 10000000000 ≤ hi * el_sq)
    (vals : List ℤ) (hvals : ∀ j : ℕ, j < M → χZ (j + 2 : ℕ) = vals.getD j 0)
    (hfin : sumNatLoop (fun j => intNegSelectNat5 (vals.getD j 0)
      (parityWeight5 isEven (j + 2) * hiPowAux 10 hi ((j + 2) ^ 2 - 1))) M = finN)
    (he0 : hiPowAux 10 hi ((M + 2) ^ 2 - 1) = e0N) (hq : hiPowAux 10 hi (2 * (M + 2) + 1) = qN)
    (hq_lt : (qN : ℝ) < 100000)
    (hcheck : (finN : ℝ) / 100000 + ((e0N : ℝ) / 100000) * (if isEven then 1 / (1 - (qN : ℝ) / 100000)
      else ((M + 2 : ℕ) : ℝ) / (1 - (qN : ℝ) / 100000) + ((qN : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) ^ 2) < 1) :
    CertifiedNoSiegelZero D χ χZ := by
  have hbr := exp_neg_bracket_of_taylor D k 1 1 e0l e0h lo hi el_sq eh_sq (by linarith) le_rfl hk3
    helo_eq hehi_eq hel_pos hw_le h_tlo h_thi h_lo_inv h_hi_inv
  have hhi1 : Real.exp (-Real.pi * 1 / (D : ℝ)) ≤ (hi : ℝ) / 100000 := by simpa using hbr.2
  have htA := tierA_of_fp_cert hD2 hlift isEven hpar M hi finN e0N qN zero_lt_one hM1 hM_lt hhi1 vals hvals hfin he0 hq hq_lt hcheck
  have hd := unconditional_noSiegelZero_of_realTheta_cert hD2 hprim hinv hlift (htA.1 1 le_rfl).ne' (htA.2 rfl)
  exact ⟨hprim, hinv, hd.1, hlift, hd.2.1, hd.2.2.1, hd.2.2.2⟩

end

#print axioms sumIntLoop_eq
#print axioms parityWeight5_eq_ite
#print axioms intSignSelect5_eq_ite
#print axioms intNegSelectNat5_eq_ite
#print axioms intPosSelectNat5_eq_ite
#print axioms loPowAux_le
#print axioms hiPowAux_ge
#print axioms exp_neg_bracket_of_taylor
#print axioms tierA_of_fp_cert
#print axioms m2_box_of_fp_cert
#print axioms gap_of_fp_cert
#print axioms antideriv_of_fp_cert
#print axioms antideriv_diff_ge
#print axioms tierB_combine_pos
#print axioms qchar_sq
#print axioms qchar_nonsq
#print axioms qchar_mul
#print axioms cert_of_tierA

end ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
