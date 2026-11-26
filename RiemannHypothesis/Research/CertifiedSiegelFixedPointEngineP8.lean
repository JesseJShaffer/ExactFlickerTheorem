module

public import RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngineP8

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.SiegelCrossoverPositivityEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants

@[expose] public section

-- ============================================================================
-- SECTION 1: FAST PURE-ALGEBRAIC LEGENDRE LIST VERIFIER & `P = 10^8` ARITHMETIC
-- ============================================================================

/-- Binary modular exponentiation `(a ^ k) % m` for kernel `rfl` Euler-criterion verification. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | _ + 1, _, 0, m => 1 % m
  | fuel + 1, a, k, m =>
    let sq := (powModAux fuel a (k / 2) m ^ 2) % m
    match k % 2 with
    | 1 => (sq * a) % m
    | _ => sq

private theorem nat_mod_two_eq_zero_of_ne_one {n : ℕ} (h : n % 2 ≠ 1) : n % 2 = 0 := by
  rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp (Nat.mod_lt n (by norm_num : 0 < 2))) with hlt | heq
  · exact Nat.lt_one_iff.mp hlt
  · exact False.elim (h heq)

private theorem powModAux_eq (fuel a k m : ℕ) (hk : k < 2 ^ fuel) :
    powModAux fuel a k m = a ^ k % m := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [powModAux]
  | succ fuel ih =>
    cases k with
    | zero => simp [powModAux]
    | succ n =>
      have hk_half : (n + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hk; exact Nat.div_lt_of_lt_mul (by linarith)
      have hih := ih ((n + 1) / 2) hk_half
      have hdm := Nat.div_add_mod (n + 1) 2
      simp only [powModAux]
      rw [hih]
      have hsq : ((a ^ ((n + 1) / 2) % m) ^ 2) % m = a ^ (2 * ((n + 1) / 2)) % m := by
        rw [sq, Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_add, two_mul]
      by_cases hodd : (n + 1) % 2 = 1
      · simp only [hodd, hsq]
        have heq : 2 * ((n + 1) / 2) + 1 = n + 1 := by linarith
        rw [Nat.mod_mul_mod, ← pow_succ, heq]
      · have h0 := nat_mod_two_eq_zero_of_ne_one hodd
        simp only [h0, hsq]
        rw [show 2 * ((n + 1) / 2) = n + 1 by linarith]

/-- Linear `O(M)` kernel `rfl` verifier for Legendre symbols `χ_p(n)` using square witnesses & Euler criterion. -/
def checkQuadList (p : ℕ) : ℕ → List ℤ → List ℕ → Bool
  | _, [], [] => true
  | n, v :: vs, x :: xs =>
    let ok :=
      match v with
      | Int.ofNat 1 => (n % p != 0) && ((x * x) % p == n % p)
      | Int.negSucc 0 => (n % p != 0) && (powModAux 10 n (p / 2) p == p - 1)
      | Int.ofNat 0 => n % p == 0
      | _ => false
    ok && checkQuadList p (n + 1) vs xs
  | _, _, _ => false

private theorem checkQuadList_spec {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp_lt : p / 2 < 2 ^ 10) :
    ∀ (vs : List ℤ) (xs : List ℕ) (start : ℕ),
      checkQuadList p start vs xs = true →
      ∀ k : ℕ, k < vs.length →
        quadraticChar (ZMod p) ((start + k : ℕ) : ZMod p) = vs.getD k 0
  | [], [], _, _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | [], _ :: _, _, h, _, _ => by unfold checkQuadList at h; contradiction
  | _ :: _, [], _, h, _, _ => by unfold checkQuadList at h; contradiction
  | v :: vs, x :: xs, start, h, k, hk => by
    unfold checkQuadList at h
    have h12 := Bool.and_eq_true_iff.mp h
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      have hok := h12.1
      rcases v with n | n
      · rcases n with _ | _ | n'
        · simp only [beq_iff_eq] at hok
          rw [(ZMod.natCast_eq_zero_iff start p).mpr (Nat.dvd_of_mod_eq_zero hok), quadraticChar_zero]; rfl
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
          exact qchar_sq hok.1 hok.2
        · simp only [Bool.false_eq_true] at hok
      · rcases n with _ | n'
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
          rw [powModAux_eq 10 start (p / 2) p hp_lt] at hok
          exact qchar_nonsq hp2 hok.1 hok.2
        · simp only [Bool.false_eq_true] at hok
    | succ k' =>
      have hk' : k' < vs.length := Nat.lt_of_succ_lt_succ hk
      simpa [List.getD_cons_succ, add_assoc, add_comm, add_left_comm] using
        checkQuadList_spec hp2 hp_lt vs xs (start + 1) h12.2 k' hk'

/-- One-line Legendre table certificate: `checkQuadList p 1 vals wits = true` certifies all `n ∈ [1, M]`. -/
theorem quadChar_eq_of_checkQuadList {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp_lt : p / 2 < 1024)
    (vals : List ℤ) (wits : List ℕ) (hchk : checkQuadList p 1 vals wits = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ vals.length →
      quadraticChar (ZMod p) (n : ZMod p) = vals.getD (n - 1) 0 := by
  intro n h1 hn
  have h1n : 1 + (n - 1) = n := Nat.add_sub_of_le h1
  have hlt : n - 1 < vals.length := by linarith
  have hp2_10 : p / 2 < 2 ^ 10 := by norm_num; exact hp_lt
  simpa [h1n] using checkQuadList_spec (p := p) hp2 hp2_10 vals wits 1 hchk (n - 1) hlt

/-- Fixed-point `10^8` floor product. -/
def loMul8 (a b : ℕ) : ℕ := (a * b) / 100000000

/-- Fixed-point `10^8` ceiling product. -/
def hiMul8 (a b : ℕ) : ℕ := (a * b + 99999999) / 100000000

/-- Binary-squaring fixed-point `10^8` lower power (`k < 2 ^ fuel`, single-occurrence `^ 2` + constructor `match`). -/
def loPow8 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 100000000
  | _ + 1, _, 0 => 100000000
  | fuel + 1, a, k =>
    let sq := (loPow8 fuel a (k / 2) ^ 2) / 100000000
    match k % 2 with
    | 1 => loMul8 sq a
    | _ => sq

/-- Binary-squaring fixed-point `10^8` upper power (`k < 2 ^ fuel`, single-occurrence `^ 2` + constructor `match`). -/
def hiPow8 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 100000000
  | _ + 1, _, 0 => 100000000
  | fuel + 1, b, k =>
    let sq := (hiPow8 fuel b (k / 2) ^ 2 + 99999999) / 100000000
    match k % 2 with
    | 1 => hiMul8 sq b
    | _ => sq

/-- Pure-constructor parity weight (`1` for even, `i + 1` for odd), immune to `Classical.propDecidable`. -/
def parityWeight8 : Bool → ℕ → ℕ
  | true, _ => 1
  | false, i => i + 1

/-- Pure-constructor sign selector on `ℤ` (`1 ↦ posVal`, `-1 ↦ negVal`, else `0`), immune to `Classical.propDecidable`. -/
def intSignSelect (v posVal negVal : ℤ) : ℤ :=
  match v with
  | Int.ofNat 1 => posVal
  | Int.negSucc 0 => negVal
  | _ => 0

/-- Evaluates `intSignSelect` at `1`. -/
theorem intSignSelect_one (p n : ℤ) : intSignSelect 1 p n = p := rfl
/-- Evaluates `intSignSelect` at `-1`. -/
theorem intSignSelect_neg_one (p n : ℤ) : intSignSelect (-1) p n = n := rfl
/-- Evaluates `intSignSelect` at `0`. -/
theorem intSignSelect_zero (p n : ℤ) : intSignSelect 0 p n = 0 := rfl

private theorem parityWeight8_eq (isEven : Bool) (i : ℕ) :
    parityWeight8 isEven i = if isEven then 1 else i + 1 := by
  cases isEven <;> rfl

private theorem loMul8_le (a b : ℕ) :
    (loMul8 a b : ℝ) / 100000000 ≤ ((a : ℝ) / 100000000) * ((b : ℝ) / 100000000) := by
  have hR : (loMul8 a b : ℝ) * 100000000 ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * b) 100000000
  linarith

private theorem le_hiMul8 (a b : ℕ) :
    ((a : ℝ) / 100000000) * ((b : ℝ) / 100000000) ≤ (hiMul8 a b : ℝ) / 100000000 := by
  have hmod := Nat.div_add_mod (a * b + 99999999) 100000000
  have hlt : (a * b + 99999999) % 100000000 ≤ 99999999 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
  have hR : (a : ℝ) * (b : ℝ) ≤ (hiMul8 a b : ℝ) * 100000000 := by
    exact_mod_cast (by unfold hiMul8; linarith : a * b ≤ hiMul8 a b * 100000000)
  linarith

/-- Soundness of binary-squaring fixed-point `10^8` lower power. -/
theorem loPow8_le (fuel a k : ℕ) {e : ℝ} (hk : k < 2 ^ fuel)
    (hle : (a : ℝ) / 100000000 ≤ e) : (loPow8 fuel a k : ℝ) / 100000000 ≤ e ^ k := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; norm_num [loPow8]
  | succ fuel ih =>
    cases k with
    | zero => norm_num [loPow8]
    | succ m =>
      have hk_half : (m + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hk; exact Nat.div_lt_of_lt_mul (by linarith)
      have hih := ih ((m + 1) / 2) hk_half
      have he0 : 0 ≤ e := le_trans (by positivity) hle
      have hsq : ((loPow8 fuel a ((m + 1) / 2) ^ 2) / 100000000 : ℕ) / (100000000 : ℝ) ≤
          e ^ (2 * ((m + 1) / 2)) := by
        rw [show (loPow8 fuel a ((m + 1) / 2) ^ 2) / 100000000 =
            loMul8 (loPow8 fuel a ((m + 1) / 2)) (loPow8 fuel a ((m + 1) / 2)) by unfold loMul8; rw [sq]]
        exact (loMul8_le _ _).trans ((mul_le_mul hih hih (by positivity) (pow_nonneg he0 _)).trans (by rw [← pow_add, two_mul]))
      have hdm := Nat.div_add_mod (m + 1) 2
      simp only [loPow8]
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [hodd]
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) * e := by rw [← pow_succ, show 2 * ((m + 1) / 2) + 1 = m + 1 by linarith]
        rw [hpow_eq]; exact (loMul8_le _ _).trans (mul_le_mul hsq hle (by positivity) (pow_nonneg he0 _))
      · have h0 := nat_mod_two_eq_zero_of_ne_one hodd
        simp only [h0]
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) := by rw [show 2 * ((m + 1) / 2) = m + 1 by linarith]
        rw [hpow_eq]; exact hsq

/-- Soundness of binary-squaring fixed-point `10^8` upper power. -/
theorem hiPow8_ge (fuel b k : ℕ) {e : ℝ} (hk : k < 2 ^ fuel)
    (he0 : 0 ≤ e) (hle : e ≤ (b : ℝ) / 100000000) : e ^ k ≤ (hiPow8 fuel b k : ℝ) / 100000000 := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; norm_num [hiPow8]
  | succ fuel ih =>
    cases k with
    | zero => norm_num [hiPow8]
    | succ m =>
      have hk_half : (m + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hk; exact Nat.div_lt_of_lt_mul (by linarith)
      have hih := ih ((m + 1) / 2) hk_half
      have hsq : e ^ (2 * ((m + 1) / 2)) ≤
          (((hiPow8 fuel b ((m + 1) / 2) ^ 2 + 99999999) / 100000000 : ℕ) : ℝ) / 100000000 := by
        rw [show (hiPow8 fuel b ((m + 1) / 2) ^ 2 + 99999999) / 100000000 =
            hiMul8 (hiPow8 fuel b ((m + 1) / 2)) (hiPow8 fuel b ((m + 1) / 2)) by unfold hiMul8; rw [sq]]
        exact ((show e ^ (2 * ((m + 1) / 2)) = e ^ ((m + 1) / 2) * e ^ ((m + 1) / 2) by rw [two_mul, pow_add]).le.trans
          (mul_le_mul hih hih (pow_nonneg he0 _) (by positivity))).trans (le_hiMul8 _ _)
      have hdm := Nat.div_add_mod (m + 1) 2
      simp only [hiPow8]
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [hodd]
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) * e := by rw [← pow_succ, show 2 * ((m + 1) / 2) + 1 = m + 1 by linarith]
        rw [hpow_eq]; exact (mul_le_mul hsq hle he0 (by positivity)).trans (le_hiMul8 _ _)
      · have h0 := nat_mod_two_eq_zero_of_ne_one hodd
        simp only [h0]
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) := by rw [show 2 * ((m + 1) / 2) = m + 1 by linarith]
        rw [hpow_eq]; exact hsq

/-- Upgraded `P = 10^8` two-sided exponential bracket returning BOTH `exp(-π t / D)` and `exp(π t / D)` bounds
    via `Real.pi_gt_d6` / `Real.pi_lt_d6` and degree-7 Taylor + `2^k` squaring (`k ≤ 6`). -/
theorem exp_neg_bracket_p8 (D k r_num r_den e0_lo e0_hi lo hi el_sq eh_sq : ℕ)
    (hD : 1 ≤ D) (hrd : 1 ≤ r_den) (hk6 : k ≤ 6)
    (helo_eq : loPow8 7 e0_lo (2 ^ k) = el_sq) (hehi_eq : hiPow8 7 e0_hi (2 ^ k) = eh_sq)
    (hel_pos : 0 < el_sq)
    (hw_le : (3141593 / 1000000 : ℝ) * (((r_num : ℝ) / (r_den : ℝ)) ^ 4) / ((D : ℝ) * (2 : ℝ) ^ k) ≤ 1)
    (h_tlo : let w := (3141592 / 1000000 : ℝ) * (((r_num : ℝ) / (r_den : ℝ)) ^ 4) / ((D : ℝ) * (2 : ℝ) ^ k)
      (e0_lo : ℝ) / 100000000 ≤ 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 + w ^ 6 / 720 + w ^ 7 / 5040)
    (h_thi : let w := (3141593 / 1000000 : ℝ) * (((r_num : ℝ) / (r_den : ℝ)) ^ 4) / ((D : ℝ) * (2 : ℝ) ^ k)
      1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 + w ^ 6 / 720 + w ^ 7 / 5040 + w ^ 8 / 30000 ≤
        (e0_hi : ℝ) / 100000000)
    (h_lo_inv : lo * eh_sq ≤ 10000000000000000) (h_hi_inv : 10000000000000000 ≤ hi * el_sq) :
    let t : ℝ := ((r_num : ℝ) / (r_den : ℝ)) ^ 4
    (lo : ℝ) / 100000000 ≤ Real.exp (-Real.pi * t / (D : ℝ)) ∧
    Real.exp (-Real.pi * t / (D : ℝ)) ≤ (hi : ℝ) / 100000000 ∧
    (el_sq : ℝ) / 100000000 ≤ Real.exp (Real.pi * t / (D : ℝ)) ∧
    Real.exp (Real.pi * t / (D : ℝ)) ≤ (eh_sq : ℝ) / 100000000 := by
  dsimp only
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hrd_pos : (0 : ℝ) < (r_den : ℝ) := Nat.cast_pos.mpr (by linarith)
  set t : ℝ := ((r_num : ℝ) / (r_den : ℝ)) ^ 4
  have ht_nn : 0 ≤ t := by positivity
  set w_lo : ℝ := (3141592 / 1000000 : ℝ) * t / ((D : ℝ) * (2 : ℝ) ^ k)
  set w_hi : ℝ := (3141593 / 1000000 : ℝ) * t / ((D : ℝ) * (2 : ℝ) ^ k)
  have hwlo_nn : 0 ≤ w_lo := by positivity
  have hwhi_nn : 0 ≤ w_hi := by positivity
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hexp_wlo : (e0_lo : ℝ) / 100000000 ≤ Real.exp w_lo := by
    have hs := Real.sum_le_exp_of_nonneg hwlo_nn 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs; linarith [h_tlo]
  have hexp_whi : Real.exp w_hi ≤ (e0_hi : ℝ) / 100000000 := by
    have hb := Real.exp_bound' hwhi_nn hw_le (by norm_num : 0 < 8)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hb
    norm_num at hb
    have hrem : w_hi ^ 8 * (1 / 35840 : ℝ) ≤ w_hi ^ 8 / 30000 := by
      have hw8 : 0 ≤ w_hi ^ 8 := by positivity
      linarith
    linarith [h_thi]
  have h2k_lt : 2 ^ k < 2 ^ 7 := Nat.pow_lt_pow_right (by norm_num) (by linarith)
  have hel_le : (el_sq : ℝ) / 100000000 ≤ Real.exp (Real.pi * t / (D : ℝ)) := by
    rw [← helo_eq]
    refine (loPow8_le 7 e0_lo (2 ^ k) h2k_lt hexp_wlo).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hmul : ((2 ^ k : ℕ) : ℝ) * w_lo = (3141592 / 1000000 : ℝ) * t / (D : ℝ) := by
      dsimp only [w_lo]; push_cast; field_simp [hD_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_lo.le ht_nn) hD_pos.le
  have heh_ge : Real.exp (Real.pi * t / (D : ℝ)) ≤ (eh_sq : ℝ) / 100000000 := by
    rw [← hehi_eq]
    refine le_trans ?_ (hiPow8_ge 7 e0_hi (2 ^ k) h2k_lt (Real.exp_pos _).le hexp_whi)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hmul : ((2 ^ k : ℕ) : ℝ) * w_hi = (3141593 / 1000000 : ℝ) * t / (D : ℝ) := by
      dsimp only [w_hi]; push_cast; field_simp [hD_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_hi.le ht_nn) hD_pos.le
  have hneg_eq : Real.exp (-Real.pi * t / (D : ℝ)) = 1 / Real.exp (Real.pi * t / (D : ℝ)) := by
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  have hpos_e : 0 < Real.exp (Real.pi * t / (D : ℝ)) := Real.exp_pos _
  have hel_posR : 0 < (el_sq : ℝ) / 100000000 := by positivity
  have heh_posR : 0 < (eh_sq : ℝ) / 100000000 := lt_of_lt_of_le hpos_e heh_ge
  have hloR : ((lo : ℝ) / 100000000) * ((eh_sq : ℝ) / 100000000) ≤ 1 := by
    have : (lo : ℝ) * (eh_sq : ℝ) ≤ 10000000000000000 := by exact_mod_cast h_lo_inv
    linarith
  have hhiR : 1 ≤ ((hi : ℝ) / 100000000) * ((el_sq : ℝ) / 100000000) := by
    have : (10000000000000000 : ℝ) ≤ (hi : ℝ) * (el_sq : ℝ) := by exact_mod_cast h_hi_inv
    linarith
  exact ⟨by rw [hneg_eq]; exact (le_div_iff₀ hpos_e).mpr (by nlinarith),
    by rw [hneg_eq]; exact (div_le_iff₀ hpos_e).mpr (by nlinarith), hel_le, heh_ge⟩

-- ============================================================================
-- SECTION 2: GENERAL `t₀` ABEL TAIL & DIRECT BOX LOWER BOUND (`P = 10^8`)
-- ============================================================================

/-- Real-cast equality for structural-recursion `sumIntLoop`. -/
theorem sumIntLoop_eq_real_p8 (f : ℕ → ℤ) (M : ℕ) :
    (sumIntLoop f M : ℝ) = ∑ k ∈ Finset.range M, (f k : ℝ) := by
  induction M with
  | zero => simp [sumIntLoop]
  | succ k ih => simp [sumIntLoop, Finset.sum_range_succ, ih]

/-- Power-form identity `exp(-π m t / D) = exp(-π t / D)^m`. -/
theorem exp_neg_mul_eq_pow_p8 (D m : ℕ) (t : ℝ) :
    Real.exp (-Real.pi * (m : ℝ) * t / (D : ℝ)) = (Real.exp (-Real.pi * t / (D : ℝ))) ^ m := by
  rw [← Real.exp_natCast_mul]; congr 1; ring

private theorem two_mul_add_one_le_sq {n : ℕ} (h3 : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by
  rw [sq]; nlinarith

private theorem checkPartialList_spec (f : ℕ → ℤ) (bound lastSum : ℤ) :
    ∀ (l : List ℤ) (i : ℕ) (prev : ℤ),
      checkPartialList f bound lastSum i prev l = true →
      (prev : ℝ) = ∑ j ∈ Finset.range i, (f j : ℝ) →
      (lastSum : ℝ) = ∑ j ∈ Finset.range (i + l.length), (f j : ℝ) ∧
      ∀ k : ℕ, k < l.length → (bound : ℝ) ≤ ∑ j ∈ Finset.range (i + k + 1), (f j : ℝ)
  | [], i, prev, h, hprev => by
    have heq : prev = lastSum := beq_iff_eq.mp h
    exact ⟨by simpa [heq] using hprev, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | s :: rest, i, prev, h, hprev => by
    unfold checkPartialList at h
    have h12 := Bool.and_eq_true_iff.mp h
    have h1 := Bool.and_eq_true_iff.mp h12.1
    have hs : prev + f i = s := beq_iff_eq.mp h1.1
    have hgeZ : bound ≤ s := by
      have hnn : (0 : ℤ) ≤ s - bound := by rw [← beq_iff_eq.mp h1.2]; exact Int.natCast_nonneg _
      linarith
    have hs_sum : (s : ℝ) = ∑ j ∈ Finset.range (i + 1), (f j : ℝ) := by
      rw [← hs, Int.cast_add, hprev, Finset.sum_range_succ]
    obtain ⟨hlast, hmin⟩ := checkPartialList_spec f bound lastSum rest (i + 1) s h12.2 hs_sum
    refine ⟨by simpa [add_assoc, add_comm, add_left_comm] using hlast, fun k hk => ?_⟩
    cases k with
    | zero => simpa [← hs_sum] using (show (bound : ℝ) ≤ (s : ℝ) by exact_mod_cast hgeZ)
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      simpa [add_assoc, add_comm, add_left_comm] using hmin k' hk'

private theorem abel_summation_by_parts (b x : ℕ → ℝ) (K : ℕ) :
    let B : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), b i
    (∑ i ∈ Finset.range (K + 1), b i * x i) =
      B K * x K + ∑ i ∈ Finset.range K, B i * (x i - x (i + 1)) := by
  dsimp only
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range (i + 1), b j) * (x i - x (i + 1)))]
    have hstep : b (K + 1) = (∑ j ∈ Finset.range (K + 2), b j) - (∑ j ∈ Finset.range (K + 1), b j) := by
      rw [Finset.sum_range_succ]; ring
    rw [hstep]; ring

private theorem telescope_tail_add_diff (x : ℕ → ℝ) (K : ℕ) :
    x K + ∑ i ∈ Finset.range K, (x i - x (i + 1)) = x 0 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ]; linarith

/-- One-line discharge of `NoSiegelZeroPositivityContract` from pointwise positivity on `t ≥ 1`. -/
theorem noSiegelZero_of_pos_all {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (hpos : ∀ t : ℝ, 1 ≤ t → 0 < realParityTheta D χZ (if χ.Even then .even0 else .odd1) t) :
    NoSiegelZeroPositivityContract (completedCharAbsorber D χZ (if χ.Even then .even0 else .odd1)) := by
  have hD1 : 1 ≤ D := by linarith
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  set ε : CharParity := if χ.Even then .even0 else .odd1
  intro A hA0 hA14
  have ⟨hintR, hre_eq⟩ := (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).2.1 hA0 hA14
  rw [hre_eq]
  set f : ℝ → ℝ := fun t => realParityTheta D χZ ε t * t ^ (match ε with | .even0 => -(3 / 4 : ℝ) | .odd1 => -(1 / 4 : ℝ)) *
    Real.cosh (Real.sqrt (1 / 4 - A) * ((1 / 2 : ℝ) * Real.log t))
  have hf_pos : ∀ t : ℝ, 1 ≤ t → 0 < f t := fun t ht =>
    mul_pos (mul_pos (hpos t ht) (Real.rpow_pos_of_pos (by linarith) _)) (Real.cosh_pos _)
  have hcont_f : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht => Set.mem_Ioi.mpr (by linarith [ht.1])
    exact (((realParityTheta_continuousOn_and_exp_bound hD1 habs ε).1.mono hsub).mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne')).mul
      (Real.continuous_cosh.comp_continuousOn (continuousOn_const.mul (continuousOn_const.mul
        (Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne'))))
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont_f
  have hc_pos : 0 < f t_min := hf_pos t_min ht_min_mem.1
  have hle_Ioc : f t_min ≤ ∫ t in Set.Ioc (1 : ℝ) 2, f t := by
    have hconst : (∫ _ in Set.Ioc (1 : ℝ) 2, f t_min) = f t_min := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hintR.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1)) measurableSet_Ioc fun t ht => ht_min ⟨ht.1.le, ht.2⟩
  have htail_nn : 0 ≤ ∫ t in Set.Ioi (2 : ℝ), f t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => (hf_pos t (by linarith [Set.mem_Ioi.mp ht])).le
  have hsplit : (∫ t in Set.Ioi (1 : ℝ), f t) = (∫ t in Set.Ioc (1 : ℝ) 2, f t) + (∫ t in Set.Ioi (2 : ℝ), f t) := by
    have hint_f : IntegrableOn f (Set.Ioi (1 : ℝ)) := hintR
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_f.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1))
        (hint_f.mono_set (Set.Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2)))]
  change 0 < ∫ t in Set.Ioi (1 : ℝ), f t
  linarith

/-- General `t₀ > 0` Tier-A+ Abel partial-sum positivity certifier at `P = 10^8` (linear `O(M)` `rfl` check). -/
theorem tierA_abel_p8 {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (isEven : Bool) (hpar : χ.Even ↔ isEven = true)
    (M : ℕ) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (lo hi e0N qN : ℕ) (minS lastS : ℤ)
    (hlo : (lo : ℝ) / 100000000 ≤ Real.exp (-Real.pi * t₀ / (D : ℝ)))
    (hhi : Real.exp (-Real.pi * t₀ / (D : ℝ)) ≤ (hi : ℝ) / 100000000)
    (vals : List ℤ) (hvals : ∀ n : ℕ, 1 ≤ n → n ≤ M → χZ (n : ℤ) = vals.getD (n - 1) 0)
    (bLo : List ℤ) (hbLo_len : bLo.length = M)
    (hchk : checkPartialList (fun i =>
      intSignSelect (vals.getD i 0)
        ((parityWeight8 isEven i * loPow8 10 lo ((i + 1) ^ 2 - 1) : ℕ) : ℤ)
        (-((parityWeight8 isEven i * hiPow8 10 hi ((i + 1) ^ 2 - 1) : ℕ) : ℤ))) minS lastS 0 0 bLo = true)
    (he0 : hiPow8 10 hi ((M + 1) ^ 2 - 1) = e0N)
    (hq : hiPow8 10 hi (2 * M + 3) = qN)
    (hq_lt : (qN : ℝ) < 100000000)
    (hmin_pos : ((e0N : ℝ) / 100000000) * (if isEven then 1 / (1 - (qN : ℝ) / 100000000)
      else ((M + 1 : ℕ) : ℝ) / (1 - (qN : ℝ) / 100000000) + ((qN : ℝ) / 100000000) / (1 - (qN : ℝ) / 100000000) ^ 2) <
        (minS : ℝ) / 100000000) :
    ∀ t : ℝ, t₀ ≤ t → 0 < realParityTheta D χZ (if χ.Even then .even0 else .odd1) t := by
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  set ε : CharParity := if χ.Even then .even0 else .odd1
  set w : ℕ → ℝ := fun n => match ε with | .even0 => 1 | .odd1 => (n : ℝ)
  set b : ℕ → ℝ := fun i => (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
    Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ))
  have hw_eq : ∀ n : ℕ, w n = ((if isEven then 1 else n : ℕ) : ℝ) := fun n => by
    cases isEven
    · have hne : ¬ χ.Even := fun h => by have := hpar.mp h; contradiction
      simp [w, ε, hne]
    · have hev : χ.Even := hpar.mpr rfl
      simp [w, ε, hev]
  have hw_le_self : ∀ n : ℕ, 1 ≤ n → w n ≤ (n : ℝ) := fun n hn => by
    rw [hw_eq]; cases isEven <;> simp; exact_mod_cast hn
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n => by rw [hw_eq]; exact Nat.cast_nonneg _
  set e : ℝ := Real.exp (-Real.pi * t₀ / (D : ℝ))
  have he0_nn : 0 ≤ e := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  set tailB : ℝ := ((e0N : ℝ) / 100000000) * (if isEven then 1 / (1 - (qN : ℝ) / 100000000)
    else ((M + 1 : ℕ) : ℝ) / (1 - (qN : ℝ) / 100000000) + ((qN : ℝ) / 100000000) / (1 - (qN : ℝ) / 100000000) ^ 2)
  set fInt : ℕ → ℤ := fun i =>
    intSignSelect (vals.getD i 0)
      ((parityWeight8 isEven i * loPow8 10 lo ((i + 1) ^ 2 - 1) : ℕ) : ℤ)
      (-((parityWeight8 isEven i * hiPow8 10 hi ((i + 1) ^ 2 - 1) : ℕ) : ℤ))
  obtain ⟨hlast_eq, hmin_all⟩ := checkPartialList_spec fInt minS lastS bLo 0 0 hchk (by simp)
  rw [zero_add, hbLo_len] at hlast_eq
  have hterm_le : ∀ i : ℕ, i < M → (fInt i : ℝ) / 100000000 ≤ b i := fun i hiM => by
    dsimp only [fInt, b]
    have h1 : 1 ≤ (i + 1) ^ 2 := Nat.one_le_pow 2 (i + 1) (Nat.succ_pos _)
    have hcast : (((i + 1) ^ 2 - 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub h1]; push_cast; rfl
    have hexp_eq : Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) = e ^ ((i + 1) ^ 2 - 1) := by
      rw [← hcast, exp_neg_mul_eq_pow_p8]
    have hlt10 : (i + 1) ^ 2 - 1 < 2 ^ 10 := by
      rw [h1024]; exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt)
    rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel, hexp_eq, hw_eq, parityWeight8_eq]
    by_cases hv1 : vals.getD i 0 = 1
    · rw [hv1, intSignSelect_one]; simp only [Int.cast_one, one_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      rw [show (((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * (loPow8 10 lo ((i + 1) ^ 2 - 1) : ℝ)) / 100000000 =
          ((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * ((loPow8 10 lo ((i + 1) ^ 2 - 1) : ℝ) / 100000000) by ring]
      exact mul_le_mul_of_nonneg_left (loPow8_le 10 lo _ hlt10 hlo) (Nat.cast_nonneg _)
    · by_cases hvm1 : vals.getD i 0 = -1
      · rw [hvm1, intSignSelect_neg_one]; simp only [Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show -(((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * (hiPow8 10 hi ((i + 1) ^ 2 - 1) : ℝ)) / 100000000 =
            -(((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * ((hiPow8 10 hi ((i + 1) ^ 2 - 1) : ℝ) / 100000000)) by ring,
          show (-1 : ℝ) * ((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * e ^ ((i + 1) ^ 2 - 1) =
            -(((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * e ^ ((i + 1) ^ 2 - 1)) by ring]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (hiPow8_ge 10 hi _ hlt10 he0_nn hhi) (Nat.cast_nonneg _))
      · have hv0 : vals.getD i 0 = 0 := by
          rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
          · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
          · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
          · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
        rw [hv0, intSignSelect_zero]; norm_num
  have h1_leA : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (Nat.succ_pos _)
  have he0_le : Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) ≤ (e0N : ℝ) / 100000000 := by
    have hcast : (((M + 1) ^ 2 - 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) ^ 2 - 1 := by rw [Nat.cast_sub h1_leA]; push_cast; rfl
    rw [← hcast, exp_neg_mul_eq_pow_p8, ← he0]
    exact hiPow8_ge 10 hi _ (by rw [h1024]; exact lt_of_le_of_lt (Nat.sub_le _ _) hM_lt) he0_nn hhi
  have hq_le : Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t₀ / (D : ℝ)) ≤ (qN : ℝ) / 100000000 := by
    rw [exp_neg_mul_eq_pow_p8, ← hq]
    have h23 : 2 * M + 3 = 2 * (M + 1) + 1 := by ring
    exact hiPow8_ge 10 hi _ (by rw [h1024, h23]; exact lt_of_le_of_lt (two_mul_add_one_le_sq (by linarith)) hM_lt) he0_nn hhi
  set qR : ℝ := Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t₀ / (D : ℝ))
  have hden_pos : 0 < 1 - (qN : ℝ) / 100000000 := by linarith
  have hden_le : 1 - (qN : ℝ) / 100000000 ≤ 1 - qR := by linarith
  have h1qR_pos : 0 < 1 - qR := lt_of_lt_of_le hden_pos hden_le
  have htail_bd : ∀ j : ℕ, |∑ i ∈ Finset.range j, b (M + i)| ≤ tailB := by
    intro j
    have hwt := weighted_gaussian_tail_bound hD1 (M + 1) 1 t₀ (by linarith) ht₀
    have h23 : 2 * (M + 1) + 1 = 2 * M + 3 := by ring
    have hsum_abs : |∑ i ∈ Finset.range j, b (M + i)| ≤
        ∑ i ∈ Finset.range j, w (M + 1 + i) * Real.exp (-Real.pi * (((M + 1 + i : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      dsimp only [b]; rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn _), abs_of_pos (Real.exp_pos _),
        show M + i + 1 = M + 1 + i by ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (habs _) (hw_nn _)).trans (by rw [one_mul])) (Real.exp_pos _).le
    have hsum_all : Summable (fun i : ℕ => w (M + 1 + i) * Real.exp (-Real.pi * (((M + 1 + i : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (hw_nn _) (Real.exp_pos _).le) (fun i => ?_)
        ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht₀) hD_pos) 1).comp_injective
          (add_left_injective M) |>.mul_left (Real.exp (Real.pi * t₀ / (D : ℝ))))
      dsimp only [Function.comp_apply]
      have hfac : Real.exp (-Real.pi * (((M + 1 + i : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) =
          Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((i + M + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; rw [show M + 1 + i = i + M + 1 by ring]; ring
      rw [hfac, pow_one]
      have hw : w (M + 1 + i) ≤ ((i + M + 1 : ℕ) : ℝ) := by
        rw [show M + 1 + i = i + M + 1 by ring]; exact hw_le_self _ (Nat.succ_pos _)
      calc w (M + 1 + i) * (Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((i + M + 1 : ℕ) : ℝ) ^ 2))
          ≤ ((i + M + 1 : ℕ) : ℝ) * (Real.exp (Real.pi * t₀ / (D : ℝ)) * Real.exp (-(Real.pi * t₀ / (D : ℝ)) * ((i + M + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = _ := by ring
    refine hsum_abs.trans ((hsum_all.sum_le_tsum (Finset.range j) (fun _ _ => mul_nonneg (hw_nn _) (Real.exp_pos _).le)).trans ?_)
    have hinv_le : 1 / (1 - qR) ≤ 1 / (1 - (qN : ℝ) / 100000000) := div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
    have hqinv_le : qR / (1 - qR) ^ 2 ≤ ((qN : ℝ) / 100000000) / (1 - (qN : ℝ) / 100000000) ^ 2 :=
      div_le_div₀ (by positivity) hq_le (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)
    cases isEven
    · have hne : ¬ χ.Even := fun h => by have := hpar.mp h; contradiction
      simp only [w, ε, hne, ↓reduceIte, tailB, Bool.false_eq_true]
      refine hwt.2.trans ?_; rw [h23]
      exact mul_le_mul he0_le (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le) hqinv_le)
        (by positivity) (by positivity)
    · have hev : χ.Even := hpar.mpr rfl
      simp only [w, ε, hev, ↓reduceIte, one_mul, tailB]
      refine hwt.1.trans ?_; rw [h23, div_eq_mul_one_div]
      exact mul_le_mul he0_le hinv_le (by positivity) (by positivity)
  set c : ℝ := (minS : ℝ) / 100000000 - tailB
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hlast_ge : (minS : ℝ) ≤ (lastS : ℝ) := by
    have hm1 : M - 1 < bLo.length := by rw [hbLo_len]; exact Nat.sub_lt (by linarith) zero_lt_one
    have h1 := hmin_all (M - 1) hm1
    rw [zero_add, Nat.sub_add_cancel (by linarith : 1 ≤ M), ← hlast_eq] at h1
    exact h1
  have hB_ge : ∀ k : ℕ, c ≤ ∑ i ∈ Finset.range (k + 1), b i := by
    intro k
    by_cases hk : k < M
    · have hmin_k := hmin_all k (by rw [hbLo_len]; exact hk)
      rw [zero_add] at hmin_k
      have hdiv : (minS : ℝ) / 100000000 ≤ ∑ i ∈ Finset.range (k + 1), (fInt i : ℝ) / 100000000 := by
        rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hmin_k (by norm_num)
      have hle_b : ∑ i ∈ Finset.range (k + 1), (fInt i : ℝ) / 100000000 ≤ ∑ i ∈ Finset.range (k + 1), b i :=
        Finset.sum_le_sum fun i hi => hterm_le i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
      have htail_nn : 0 ≤ tailB := by dsimp only [tailB]; cases isEven <;> positivity
      dsimp only [c]; linarith
    · have hkM : M ≤ k + 1 := by linarith
      have hsplit : ∑ i ∈ Finset.range (k + 1), b i =
          (∑ i ∈ Finset.range M, b i) + ∑ i ∈ Finset.range (k + 1 - M), b (M + i) := by
        rw [← Finset.sum_range_add, Nat.add_sub_of_le hkM]
      rw [hsplit]
      have hpref : (lastS : ℝ) / 100000000 ≤ ∑ i ∈ Finset.range M, b i := by
        rw [hlast_eq, Finset.sum_div]
        exact Finset.sum_le_sum fun i hi => hterm_le i (Finset.mem_range.mp hi)
      have hrem := (abs_le.mp (htail_bd (k + 1 - M))).1
      dsimp only [c]; linarith
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hτ_nn : 0 ≤ t - t₀ := by linarith
  have hmatch : realParityTheta D χZ ε t = 2 * ∑' i : ℕ, (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
      Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := by
    by_cases he : χ.Even <;> simp only [realParityTheta, w, ε, he, ↓reduceIte, mul_one]
  rw [hmatch]
  set x : ℕ → ℝ := fun i => Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * (t - t₀) / (D : ℝ))
  have hbx : ∀ i : ℕ, (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
      Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) =
      Real.exp (-Real.pi * t / (D : ℝ)) * (b i * x i) := fun i => by
    dsimp only [b, x]
    rw [show Real.exp (-Real.pi * t / (D : ℝ)) *
        ((χZ (i + 1 : ℕ) : ℝ) * w (i + 1) * Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) *
          Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * (t - t₀) / (D : ℝ))) =
        (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
        (Real.exp (-Real.pi * t / (D : ℝ)) *
          (Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * t₀ / (D : ℝ)) *
           Real.exp (-Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * (t - t₀) / (D : ℝ)))) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hsum : Summable (fun i : ℕ => b i * x i) := by
    have hsum_full : Summable (fun i : ℕ => Real.exp (-Real.pi * t / (D : ℝ)) * (b i * x i)) := by
      refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht_pos) hD_pos) 1) fun i => ?_
      rw [← hbx i, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hw_nn _), pow_one,
        show -Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * t / (D : ℝ)) * ((i + 1 : ℕ) : ℝ) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (habs _) (hw_le_self _ (Nat.succ_pos i)) (hw_nn _) zero_le_one).trans (by rw [one_mul]))
        (Real.exp_pos _).le
    have hinv := hsum_full.mul_left (Real.exp (Real.pi * t / (D : ℝ)))
    refine hinv.congr fun i => ?_
    rw [← mul_assoc, ← Real.exp_add, show Real.pi * t / (D : ℝ) + -Real.pi * t / (D : ℝ) = 0 by ring, Real.exp_zero, one_mul]
  have hx_anti : ∀ i : ℕ, x (i + 1) ≤ x i := fun i => by
    dsimp only [x]
    refine Real.exp_le_exp.mpr ?_
    have hsq_le : ((i + 1 : ℕ) : ℝ) ^ 2 - 1 ≤ ((i + 2 : ℕ) : ℝ) ^ 2 - 1 := by
      have h1 : ((i + 1 : ℕ) : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast (by linarith : i + 1 ≤ i + 2)
      nlinarith [Nat.cast_nonneg (α := ℝ) (i + 1)]
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le Real.pi_pos.le) hτ_nn) hD_pos.le
    linarith [show -Real.pi * (((i + 1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (t - t₀) / (D : ℝ) =
        -(Real.pi * (((i + 2 : ℕ) : ℝ) ^ 2 - 1) * (t - t₀) / (D : ℝ)) by push_cast; ring,
      show -Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * (t - t₀) / (D : ℝ) =
        -(Real.pi * (((i + 1 : ℕ) : ℝ) ^ 2 - 1) * (t - t₀) / (D : ℝ)) by ring]
  have hpart_ge : ∀ K : ℕ, c * x 0 ≤ ∑ i ∈ Finset.range (K + 1), b i * x i := fun K => by
    rw [abel_summation_by_parts b x K]
    have h1 : c * x K ≤ (∑ i ∈ Finset.range (K + 1), b i) * x K :=
      mul_le_mul_of_nonneg_right (hB_ge K) (Real.exp_pos _).le
    have h2 : ∑ i ∈ Finset.range K, c * (x i - x (i + 1)) ≤
        ∑ i ∈ Finset.range K, (∑ j ∈ Finset.range (i + 1), b j) * (x i - x (i + 1)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hB_ge i) (by linarith [hx_anti i])
    rw [← Finset.mul_sum] at h2
    have htel := telescope_tail_add_diff x K
    nlinarith
  have htend : Tendsto (fun K : ℕ => ∑ i ∈ Finset.range (K + 1), b i * x i) atTop (𝓝 (∑' i : ℕ, b i * x i)) :=
    (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hts_ge : c ≤ ∑' i : ℕ, b i * x i := by
    have hge := ge_of_tendsto htend (Eventually.of_forall hpart_ge)
    have hx0 : x 0 = 1 := by dsimp only [x]; simp
    simpa [hx0] using hge
  simp_rw [hbx, tsum_mul_left]
  exact mul_pos two_pos (mul_pos (Real.exp_pos _) (lt_of_lt_of_le hc_pos hts_ge))

/-- Unified `P = 10^8` direct box lower bound (`2 * (sLoZ / 10^8 - tail) ≤ realParityTheta D χZ ε t` on `[a, b]`),
    discharging BOTH positive boxes (`+29, -59, -83`) AND gap lower bounds (`+53, -163`). -/
theorem direct_box_lower_p8 {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (isEven : Bool) (hpar : χ.Even ↔ isEven = true)
    (M : ℕ) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024)
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (hia lob : ℕ) (sLoZ : ℤ) (e0g qg : ℕ)
    (hhia : Real.exp (-Real.pi * a / (D : ℝ)) ≤ (hia : ℝ) / 100000000)
    (hlob : (lob : ℝ) / 100000000 ≤ Real.exp (-Real.pi * b / (D : ℝ)))
    (vals : List ℤ) (hvals : ∀ n : ℕ, 1 ≤ n → n ≤ M → χZ (n : ℤ) = vals.getD (n - 1) 0)
    (hslo : sumIntLoop (fun i =>
      intSignSelect (vals.getD i 0)
        ((parityWeight8 isEven i * loPow8 10 lob ((i + 1) ^ 2) : ℕ) : ℤ)
        (-((parityWeight8 isEven i * hiPow8 10 hia ((i + 1) ^ 2) : ℕ) : ℤ))) M = sLoZ)
    (he0 : hiPow8 10 hia ((M + 1) ^ 2) = e0g)
    (hq : hiPow8 10 hia (2 * M + 3) = qg) (hq_lt : (qg : ℝ) < 100000000) :
    let tail : ℝ := ((e0g : ℝ) / 100000000) * (if isEven then 1 / (1 - (qg : ℝ) / 100000000)
      else ((M + 1 : ℕ) : ℝ) / (1 - (qg : ℝ) / 100000000) + ((qg : ℝ) / 100000000) / (1 - (qg : ℝ) / 100000000) ^ 2)
    ∀ t ∈ Set.Icc a b,
      2 * ((sLoZ : ℝ) / 100000000 - tail) ≤ realParityTheta D χZ (if χ.Even then .even0 else .odd1) t := by
  dsimp only
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  set ε : CharParity := if χ.Even then .even0 else .odd1
  set w : ℕ → ℝ := fun n => match ε with | .even0 => 1 | .odd1 => (n : ℝ)
  have hw_eq : ∀ n : ℕ, w n = ((if isEven then 1 else n : ℕ) : ℝ) := fun n => by
    cases isEven
    · have hne : ¬ χ.Even := fun h => by have := hpar.mp h; contradiction
      simp [w, ε, hne]
    · have hev : χ.Even := hpar.mpr rfl
      simp [w, ε, hev]
  have hw_le_self : ∀ n : ℕ, 1 ≤ n → w n ≤ (n : ℝ) := fun n hn => by
    rw [hw_eq]; cases isEven <;> simp; exact_mod_cast hn
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n => by rw [hw_eq]; exact Nat.cast_nonneg _
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have hea_nn : 0 ≤ Real.exp (-Real.pi * a / (D : ℝ)) := (Real.exp_pos _).le
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hmatch : realParityTheta D χZ ε t = 2 * ∑' i : ℕ, (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
      Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := by
    by_cases he : χ.Even <;> simp only [realParityTheta, w, ε, he, ↓reduceIte, mul_one]
  rw [hmatch]
  have hsum : Summable (fun i : ℕ => (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
      Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) := by
    refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht_pos) hD_pos) 1) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hw_nn _), pow_one,
      show -Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * t / (D : ℝ)) * ((i + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (habs _) (hw_le_self _ (Nat.succ_pos i)) (hw_nn _) zero_le_one).trans (by rw [one_mul]))
      (Real.exp_pos _).le
  rw [← hsum.sum_add_tsum_nat_add M]
  have hexp_mono : ∀ (m : ℕ) {x y : ℝ}, x ≤ y →
      Real.exp (-Real.pi * (m : ℝ) * y / (D : ℝ)) ≤ Real.exp (-Real.pi * (m : ℝ) * x / (D : ℝ)) := fun m {x y} hxy => by
    refine Real.exp_le_exp.mpr ?_
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg m))) hD_pos.le
    linarith [show -Real.pi * (m : ℝ) * y / (D : ℝ) = -(Real.pi * (m : ℝ) * y / (D : ℝ)) by ring,
      show -Real.pi * (m : ℝ) * x / (D : ℝ) = -(Real.pi * (m : ℝ) * x / (D : ℝ)) by ring]
  have hfin : (sLoZ : ℝ) / 100000000 ≤
      ∑ i ∈ Finset.range M, (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := by
    rw [← hslo, sumIntLoop_eq_real_p8, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiM := Finset.mem_range.mp hi
    rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel, hw_eq, parityWeight8_eq]
    have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
      rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
    have hsqC : ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    by_cases hv1 : vals.getD i 0 = 1
    · rw [hv1, intSignSelect_one]; simp only [Int.cast_one, one_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      rw [hsqC, show (((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * (loPow8 10 lob ((i + 1) ^ 2) : ℝ)) / 100000000 =
          ((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * ((loPow8 10 lob ((i + 1) ^ 2) : ℝ) / 100000000) by ring]
      have h1 : (loPow8 10 lob ((i + 1) ^ 2) : ℝ) / 100000000 ≤ Real.exp (-Real.pi * (((i + 1) ^ 2 : ℕ) : ℝ) * t / (D : ℝ)) :=
        (loPow8_le 10 lob _ hlt10 hlob).trans (by rw [← exp_neg_mul_eq_pow_p8]; exact hexp_mono _ ht.2)
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    · by_cases hvm1 : vals.getD i 0 = -1
      · rw [hvm1, intSignSelect_neg_one]; simp only [Int.cast_neg, Int.cast_one, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [hsqC, show -(((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * (hiPow8 10 hia ((i + 1) ^ 2) : ℝ)) / 100000000 =
            -(((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * ((hiPow8 10 hia ((i + 1) ^ 2) : ℝ) / 100000000)) by ring,
          show (-1 : ℝ) * ((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * (((i + 1) ^ 2 : ℕ) : ℝ) * t / (D : ℝ)) =
            -(((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * (((i + 1) ^ 2 : ℕ) : ℝ) * t / (D : ℝ))) by ring]
        have h1 : Real.exp (-Real.pi * (((i + 1) ^ 2 : ℕ) : ℝ) * t / (D : ℝ)) ≤ (hiPow8 10 hia ((i + 1) ^ 2) : ℝ) / 100000000 :=
          (hexp_mono ((i + 1) ^ 2) ht.1).trans (by rw [exp_neg_mul_eq_pow_p8]; exact hiPow8_ge 10 hia _ hlt10 hea_nn hhia)
        exact neg_le_neg (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
      · have hv0 : vals.getD i 0 = 0 := by
          rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
          · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact h
          · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hv1 h)
          · rw [hvals (i + 1) (by linarith) (by linarith), Nat.add_sub_cancel] at h; exact False.elim (hvm1 h)
        rw [hv0, intSignSelect_zero]; norm_num
  have hwt := weighted_gaussian_tail_bound hD1 (M + 1) 0 a (Nat.succ_pos M) ha
  simp only [sub_zero, show 2 * (M + 1) + 1 = 2 * M + 3 by ring] at hwt
  have hsum_maj : Summable (fun j : ℕ => w (M + 1 + j) * Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (hw_nn _) (Real.exp_pos _).le) (fun j => ?_)
      ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ha) hD_pos) 1).comp_injective (add_left_injective M))
    dsimp only [Function.comp_apply]
    rw [pow_one, show M + 1 + j = j + M + 1 by ring,
      show -Real.pi * ((j + M + 1 : ℕ) : ℝ) ^ 2 * a / (D : ℝ) = -(Real.pi * a / (D : ℝ)) * ((j + M + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hw_le_self _ (Nat.succ_pos _)) (Real.exp_pos _).le
  have hts_abs : -(∑' j : ℕ, w (M + 1 + j) * Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ))) ≤
      ∑' j : ℕ, (χZ (j + M + 1 : ℕ) : ℝ) * w (j + M + 1) * Real.exp (-Real.pi * ((j + M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := by
    rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun j => ?_) hsum_maj.neg (hsum.comp_injective (add_left_injective M))
    rw [show j + M + 1 = M + 1 + j by ring]
    have hch : -1 ≤ (χZ (M + 1 + j : ℕ) : ℝ) := (abs_le.mp (habs _)).1
    have hsqC : ((M + 1 + j : ℕ) : ℝ) ^ 2 = (((M + 1 + j) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    have hexp : Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤
        Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ)) := by
      rw [hsqC]; exact hexp_mono _ ht.1
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (hw_nn (M + 1 + j)))
      (Real.exp_pos (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ))).le
    have h2 := mul_le_mul_of_nonneg_left hexp (hw_nn (M + 1 + j))
    linarith
  have he0_le : Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * a / (D : ℝ)) ≤ (e0g : ℝ) / 100000000 := by
    rw [show ((M + 1 : ℕ) : ℝ) ^ 2 = (((M + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_eq_pow_p8, ← he0]
    exact hiPow8_ge 10 hia _ (by rw [h1024]; exact hM_lt) hea_nn hhia
  have hq_le : Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * a / (D : ℝ)) ≤ (qg : ℝ) / 100000000 := by
    rw [exp_neg_mul_eq_pow_p8, ← hq]
    have h23 : 2 * M + 3 = 2 * (M + 1) + 1 := by ring
    exact hiPow8_ge 10 hia _ (by rw [h1024, h23]; exact lt_of_le_of_lt (two_mul_add_one_le_sq (by linarith)) hM_lt) hea_nn hhia
  set qR : ℝ := Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * a / (D : ℝ))
  have hden_pos : 0 < 1 - (qg : ℝ) / 100000000 := by linarith
  have hden_le : 1 - (qg : ℝ) / 100000000 ≤ 1 - qR := by linarith
  have h1qR_pos : 0 < 1 - qR := lt_of_lt_of_le hden_pos hden_le
  have htail_le : (∑' j : ℕ, w (M + 1 + j) * Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * a / (D : ℝ))) ≤
      ((e0g : ℝ) / 100000000) * (if isEven then 1 / (1 - (qg : ℝ) / 100000000)
        else ((M + 1 : ℕ) : ℝ) / (1 - (qg : ℝ) / 100000000) + ((qg : ℝ) / 100000000) / (1 - (qg : ℝ) / 100000000) ^ 2) := by
    have hinv_le : 1 / (1 - qR) ≤ 1 / (1 - (qg : ℝ) / 100000000) := div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
    have hqinv_le : qR / (1 - qR) ^ 2 ≤ ((qg : ℝ) / 100000000) / (1 - (qg : ℝ) / 100000000) ^ 2 :=
      div_le_div₀ (by positivity) hq_le (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)
    cases isEven
    · have hne : ¬ χ.Even := fun h => by have := hpar.mp h; contradiction
      simp only [w, ε, hne, ↓reduceIte, Bool.false_eq_true]
      refine hwt.2.trans ?_
      exact mul_le_mul he0_le (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le) hqinv_le)
        (by positivity) (by positivity)
    · have hev : χ.Even := hpar.mpr rfl
      simp only [w, ε, hev, ↓reduceIte, one_mul]
      refine hwt.1.trans ?_; rw [div_eq_mul_one_div]
      exact mul_le_mul he0_le hinv_le (by positivity) (by positivity)
  linarith

end

#print axioms quadChar_eq_of_checkQuadList
#print axioms intSignSelect_one
#print axioms intSignSelect_neg_one
#print axioms intSignSelect_zero
#print axioms loPow8_le
#print axioms hiPow8_ge
#print axioms exp_neg_bracket_p8
#print axioms sumIntLoop_eq_real_p8
#print axioms exp_neg_mul_eq_pow_p8
#print axioms noSiegelZero_of_pos_all
#print axioms tierA_abel_p8
#print axioms direct_box_lower_p8

end ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngineP8
