import Goldbach.Research.LegendreFirstOwner.LegendreUOuterPIDRotorAndLosslessH8QAMBridge
import RiemannHypothesis.Research.LegendrePrimitiveCharacterHeightRateAndWall252Bridge

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.LegendreMod24PrimitiveCharacterBounds
noncomputable section

open Finset
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendrePrimitiveCharacterHeightRateAndWall252Bridge

variable {a b x : ℕ}

/-!
# `v3.81.0` Module 2A — Four New Primitive Mod-24 Character Factorial-Convolution Bounds (`χ₊₈, χ₋₈, χ₊₂₄, χ₋₂₄`)

Analytic (`Compiled ℝ/ℂ folder`, zero classical-choice opens, `0` forbidden tokens, `0` overrides)
elementary factorial-convolution discharge of the four new primitive Mod-24 Dirichlet characters
validated in `PostProbe4DisciplineLab_v381` (`D2`):
- `charSMass_chiP8_abs_le`: `7/15 ≤ L`, `|T| ≤ 3/4`, `|S₊₈| ≤ 41/4`
- `charSMass_chiM8_abs_le`: `104/105 ≤ L`, `|T| ≤ 7/16`, `|S₋₈| ≤ 9/2`
- `charSMass_chiP24_abs_le`: `83/100 ≤ L`, `|T| ≤ 5/8`, `|S₊₂₄| ≤ 21/2`
- `charSMass_chiM24_abs_le`: `1 ≤ L`, `|T| ≤ 7/8`, `|S₋₂₄| ≤ 9`
-/

-- Section 1: Generic Damped Summation, Character Mass Helper & Elementary Logs
-- ============================================================================

theorem sum_Icc_add_Ioc_m2 (f : ℕ → ℝ) (hab : a ≤ b) :
    (∑ j ∈ Icc 1 a, f j) + ∑ j ∈ Ioc a b, f j = ∑ j ∈ Icc 1 b, f j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [sum_Icc_succ_top (Nat.succ_pos j), sum_Ioc_succ_top hj, ← add_assoc, ih]

theorem damped_cut_upper_m2 (f w : ℕ → ℝ) {C : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ n, a ≤ n → n ≤ b → ∑ j ∈ Ioc a n, f j ≤ C)
    (hp : 0 ≤ w (b + 1)) (hw : ∀ j, a < j → w (j + 1) ≤ w j) :
    ∑ j ∈ Ioc a b, f j * w j ≤ C * w (a + 1) := by
  have hstep (n : ℕ) (hn : a ≤ n) (hnb : n ≤ b) :
      ∑ j ∈ Ioc a n, f j * w j ≤ C * w (a + 1) + ((∑ j ∈ Ioc a n, f j) - C) * w (n + 1) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hkb := (Nat.le_succ k).trans hnb
      rw [sum_Ioc_succ_top hk, sum_Ioc_succ_top hk]
      have hsum := hf (k + 1) (hk.trans (Nat.le_succ k)) hnb
      rw [sum_Ioc_succ_top hk] at hsum
      have hprod : 0 ≤ (C - (∑ j ∈ Ioc a k, f j + f (k + 1))) * (w (k + 1) - w (k + 1 + 1)) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (hw (k + 1) (Nat.lt_succ_of_le hk)))
      linarith [ih hkb]
  exact (hstep b hab le_rfl).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf b hab le_rfl)) hp))

private lemma damped_char_cut_bound_m2 (χ : ℕ → ℤ) (w : ℕ → ℝ) {M : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hwin : ∀ n, |∑ j ∈ Ioc a n, (χ j : ℝ)| ≤ M)
    (hp : 0 ≤ w (b + 1)) (hw : ∀ j, a < j → w (j + 1) ≤ w j) :
    |∑ j ∈ Ioc a b, (χ j : ℝ) * w j| ≤ M * w (a + 1) := by
  apply abs_le.mpr
  constructor
  · have hlo := damped_cut_upper_m2 (fun j => -(χ j : ℝ)) w (C := M) hab
      (fun n _ _ => by rw [sum_neg_distrib]; linarith [(abs_le.mp (hwin n)).1]) hp hw
    simp only [neg_mul, sum_neg_distrib] at hlo
    linarith
  · have hhi := damped_cut_upper_m2 (fun j => (χ j : ℝ)) w (C := M) hab
      (fun n _ _ => (abs_le.mp (hwin n)).2) hp hw
    linarith

theorem mangoldtReal_nonneg_m2 (d : ℕ) : 0 ≤ mangoldtReal d := by
  unfold mangoldtReal
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime h.ne_one).one_le)
  · exact le_rfl

/-- Generic factorial-convolution `|charSMass χ x| ≤ S_hi` bound for ANY completely multiplicative
character `χ` with `|χ| ≤ 1`, bounded `Ioc` sums `≤ M_win`, `L(m) ≥ L_lo > 0`, and `|T(m)| ≤ T_hi`. -/
private lemma charSMass_abs_le_of_bounds (χ : ℕ → ℤ) {M_win L_lo T_hi S_hi : ℝ}
    (hL_pos : 0 < L_lo)
    (hmul : ∀ u v, χ (u * v) = χ u * χ v)
    (habs1 : ∀ n, |χ n| ≤ 1)
    (hwin : ∀ u v, |∑ j ∈ Ioc u v, (χ j : ℝ)| ≤ M_win)
    (hL : ∀ m, 0 < m → L_lo ≤ charLSum χ m)
    (hT : ∀ m, 0 < m → |∑ j ∈ Icc 1 m, (χ j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))| ≤ T_hi)
    (hS : (2 * M_win + T_hi) / L_lo ≤ S_hi)
    (hx : 0 < x) : |charSMass χ x| ≤ S_hi := by
  have htail (u v : ℕ) (huv : u ≤ v) : |charLSum χ v - charLSum χ u| ≤ M_win / ((u : ℝ) + 1) := by
    have hh := damped_char_cut_bound_m2 χ (fun j => (j : ℝ)⁻¹) (M := M_win) huv
      (fun n => hwin u n) (by positivity)
      (fun j hj => inv_anti₀ (by exact_mod_cast Nat.zero_lt_of_lt hj) (by push_cast; linarith))
    unfold charLSum
    rw [← sum_Icc_add_Ioc_m2 (fun j => (χ j : ℝ) / (j : ℝ)) huv, add_sub_cancel_left]
    simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hh
  have hM_nn : 0 ≤ M_win := le_trans (abs_nonneg _) (hwin 0 0)
  have hprice (d : ℕ) (hd : d ∈ Icc 1 x) :
      |((χ d : ℝ) * mangoldtReal d / (d : ℝ)) * (charLSum χ x - charLSum χ (x / d))| ≤
        M_win * (mangoldtReal d / (x : ℝ)) := by
    have hdp : 0 < d := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdp
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have h1 : |(χ d : ℝ) * mangoldtReal d / (d : ℝ)| ≤ mangoldtReal d / (d : ℝ) := by
      rw [abs_div, abs_mul, abs_of_nonneg (mangoldtReal_nonneg_m2 d), abs_of_pos hdR]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (mangoldtReal_nonneg_m2 d) (by exact_mod_cast habs1 d)) hdR.le
    have h2 : |charLSum χ x - charLSum χ (x / d)| ≤ M_win * ((d : ℝ) / (x : ℝ)) := by
      refine (htail (x / d) x (Nat.div_le_self x d)).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hxR]
      have hlt : (x : ℝ) < (d : ℝ) * (((x / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ x hdp
      nlinarith
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (mangoldtReal_nonneg_m2 d) hdR.le)).trans_eq ?_
    field_simp [hdR.ne', hxR.ne']
  set S := charSMass χ x
  set T := ∑ d ∈ Icc 1 x, ((χ d : ℝ) * mangoldtReal d / (d : ℝ)) * charLSum χ (x / d)
  have hTb : |T| ≤ T_hi := by
    unfold T; rw [← char_factorial_fold χ hmul x]; exact hT x hx
  have hdiff : |S * charLSum χ x - T| ≤ 2 * M_win := by
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    unfold S T charSMass
    rw [sum_mul, ← sum_sub_distrib]
    simp only [← mul_sub]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ hd => hprice _ hd).trans ?_)
    rw [← mul_sum, ← sum_div, ← chebyshevPsi]
    have hpsi : chebyshevPsi x / (x : ℝ) ≤ 2 := (div_le_iff₀ hxR).mpr (chebyshev_psi_le_two_mul x)
    nlinarith
  have hLx : L_lo ≤ charLSum χ x := hL x hx
  have hLpos : 0 < charLSum χ x := lt_of_lt_of_le hL_pos hLx
  have hprod : |S| * charLSum χ x ≤ 2 * M_win + T_hi := by
    rw [← abs_of_pos hLpos, ← abs_mul]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hdiff).1, (abs_le.mp hTb).1],
      by linarith [(abs_le.mp hdiff).2, (abs_le.mp hTb).2]⟩
  have hdiv : |S| ≤ (2 * M_win + T_hi) / L_lo :=
    (le_div_iff₀ hL_pos).mpr (le_trans (mul_le_mul_of_nonneg_left hLx (abs_nonneg S)) hprod)
  exact hdiv.trans hS

private lemma log_ratio_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1 - q / p ≤ Real.log p - Real.log q ∧ Real.log p - Real.log q ≤ p / q - 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at h; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h; linarith

private lemma elem_log_bounds_m2 :
    (1386 / 1000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1637 / 1000 ∧
    (1791 / 1000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1959 / 1000 ∧
    (2377 / 1000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 2486 / 1000 ∧
    (2560 / 1000 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 2569 / 1000 ∧
    (2830 / 1000 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ 2836 / 1000 ∧
    (2941 / 1000 : ℝ) ≤ Real.log 19 ∧ Real.log 19 ≤ 2947 / 1000 ∧
    (3133 / 1000 : ℝ) ≤ Real.log 23 ∧ Real.log 23 ≤ 3179 / 1000 ∧
    Real.log 24 ≤ 3179 / 1000 := by
  have h2 := log_two_atanh_threeTerm_sandwich
  have h3 := log_three_sandwich
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; ring
  have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; ring
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
  have h18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; ring
  have h24 : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; ring
  have r5 := log_ratio_bounds (p := 5) (q := 4) (by norm_num) (by norm_num)
  have r7 := log_ratio_bounds (p := 7) (q := 6) (by norm_num) (by norm_num)
  have r11 := log_ratio_bounds (p := 11) (q := 9) (by norm_num) (by norm_num)
  have h11u : Real.log (11 : ℝ) ≤ Real.log 12 := Real.log_le_log (by norm_num) (by norm_num)
  have r13 := log_ratio_bounds (p := 13) (q := 12) (by norm_num) (by norm_num)
  have r17 := log_ratio_bounds (p := 17) (q := 16) (by norm_num) (by norm_num)
  have r19 := log_ratio_bounds (p := 19) (q := 18) (by norm_num) (by norm_num)
  have r23 := log_ratio_bounds (p := 23) (q := 24) (by norm_num) (by norm_num)
  have h23u : Real.log (23 : ℝ) ≤ Real.log 24 := Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

-- ============================================================================
-- Section 2: Exact Multiplicativity & Prefix Levels of `χ₊₈, χ₋₈, χ₊₂₄, χ₋₂₄`
-- ============================================================================

private lemma chiM3Int_eq_chi3Nat (n : ℕ) : chiM3Int n = chi3Nat n := rfl

private lemma chiP8Int_mul (u v : ℕ) : chiP8Int (u * v) = chiP8Int u * chiP8Int v := by
  unfold chiP8Int
  rw [Nat.mul_mod]
  have hu : u % 8 < 8 := Nat.mod_lt u (by norm_num)
  have hv : v % 8 < 8 := Nat.mod_lt v (by norm_num)
  generalize ha : u % 8 = a at hu ⊢
  generalize hb : v % 8 = b at hv ⊢
  interval_cases a <;> interval_cases b <;> norm_num

private lemma chiM8Int_mul (u v : ℕ) : chiM8Int (u * v) = chiM8Int u * chiM8Int v := by
  unfold chiM8Int
  rw [Nat.mul_mod]
  have hu : u % 8 < 8 := Nat.mod_lt u (by norm_num)
  have hv : v % 8 < 8 := Nat.mod_lt v (by norm_num)
  generalize ha : u % 8 = a at hu ⊢
  generalize hb : v % 8 = b at hv ⊢
  interval_cases a <;> interval_cases b <;> norm_num

private lemma chiP24Int_mul (u v : ℕ) : chiP24Int (u * v) = chiP24Int u * chiP24Int v := by
  unfold chiP24Int
  rw [chiM3Int_eq_chi3Nat, chi3Nat_mul, chiM8Int_mul, ← chiM3Int_eq_chi3Nat, ← chiM3Int_eq_chi3Nat]
  ring

private lemma chiM24Int_mul (u v : ℕ) : chiM24Int (u * v) = chiM24Int u * chiM24Int v := by
  unfold chiM24Int
  rw [chiM3Int_eq_chi3Nat, chi3Nat_mul, chiP8Int_mul, ← chiM3Int_eq_chi3Nat, ← chiM3Int_eq_chi3Nat]
  ring

theorem abs_chiP8Int_le_one (n : ℕ) : |chiP8Int n| ≤ 1 := by unfold chiP8Int; split_ifs <;> norm_num
theorem abs_chiM8Int_le_one (n : ℕ) : |chiM8Int n| ≤ 1 := by unfold chiM8Int; split_ifs <;> norm_num
private lemma abs_chiP24Int_le_one (n : ℕ) : |chiP24Int n| ≤ 1 := by
  unfold chiP24Int; rw [abs_mul, chiM3Int_eq_chi3Nat]
  have h1 := abs_chi3Nat_le_one n; have h2 := abs_chiM8Int_le_one n
  nlinarith [abs_nonneg (chi3Nat n), abs_nonneg (chiM8Int n)]
private lemma abs_chiM24Int_le_one (n : ℕ) : |chiM24Int n| ≤ 1 := by
  unfold chiM24Int; rw [abs_mul, chiM3Int_eq_chi3Nat]
  have h1 := abs_chi3Nat_le_one n; have h2 := abs_chiP8Int_le_one n
  nlinarith [abs_nonneg (chi3Nat n), abs_nonneg (chiP8Int n)]

theorem chiP8_mul_chiM8_eq_chiM4 (n : ℕ) : chiP8Int n * chiM8Int n = chiM4Int n := by
  unfold chiP8Int chiM8Int chiM4Int
  have h4 : n % 4 = (n % 8) % 4 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, Nat.mod_mul_right_mod]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by norm_num)
  rw [h4]
  generalize hr : n % 8 = r at hlt ⊢
  interval_cases r <;> norm_num

private def chiP8Level (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 2 then 1 else if n % 8 = 5 ∨ n % 8 = 6 then -1 else 0

private def chiM8Level (n : ℕ) : ℤ :=
  if n % 8 = 3 ∨ n % 8 = 4 then 2 else if n % 8 = 0 ∨ n % 8 = 7 then 0 else 1

private def chiP24Level (n : ℕ) : ℤ :=
  match n % 24 with
  | 1 | 2 | 3 | 4 | 7 | 8 | 9 | 10 => 1
  | 5 | 6 => 2
  | 13 | 14 | 15 | 16 | 19 | 20 | 21 | 22 => -1
  | 17 | 18 => -2
  | _ => 0

private def chiM24Level (n : ℕ) : ℤ :=
  match n % 24 with
  | 1 | 2 | 3 | 4 | 19 | 20 | 21 | 22 => 1
  | 5 | 6 | 17 | 18 => 2
  | 7 | 8 | 9 | 10 | 13 | 14 | 15 | 16 => 3
  | 11 | 12 => 4
  | _ => 0

private lemma sum_Icc_chiP8_eq_level (n : ℕ) : ∑ j ∈ Icc 1 n, chiP8Int j = chiP8Level n := by
  induction n with
  | zero => simp [chiP8Level]
  | succ k ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos k), ih]
    have hlt : k % 8 < 8 := Nat.mod_lt k (by norm_num)
    have hm : (k + 1) % 8 = (k % 8 + 1) % 8 := by rw [Nat.add_mod]
    unfold chiP8Int chiP8Level; rw [hm]
    generalize hr : k % 8 = r at hlt ⊢
    interval_cases r <;> norm_num

private lemma sum_Icc_chiM8_eq_level (n : ℕ) : ∑ j ∈ Icc 1 n, chiM8Int j = chiM8Level n := by
  induction n with
  | zero => simp [chiM8Level]
  | succ k ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos k), ih]
    have hlt : k % 8 < 8 := Nat.mod_lt k (by norm_num)
    have hm : (k + 1) % 8 = (k % 8 + 1) % 8 := by rw [Nat.add_mod]
    unfold chiM8Int chiM8Level; rw [hm]
    generalize hr : k % 8 = r at hlt ⊢
    interval_cases r <;> norm_num

private lemma sum_Icc_chiP24_eq_level (n : ℕ) : ∑ j ∈ Icc 1 n, chiP24Int j = chiP24Level n := by
  induction n with
  | zero => simp [chiP24Level]
  | succ k ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos k), ih]
    have hlt : k % 24 < 24 := Nat.mod_lt k (by norm_num)
    have hm : (k + 1) % 24 = (k % 24 + 1) % 24 := by rw [Nat.add_mod]
    have h3 : (k + 1) % 3 = ((k + 1) % 24) % 3 := by
      rw [show (24 : ℕ) = 3 * 8 by norm_num, Nat.mod_mul_right_mod]
    have h8 : (k + 1) % 8 = ((k + 1) % 24) % 8 := by
      rw [show (24 : ℕ) = 8 * 3 by norm_num, Nat.mod_mul_right_mod]
    unfold chiP24Int chiM3Int chiM8Int chiP24Level
    rw [h3, h8, hm]
    generalize hr : k % 24 = r at hlt ⊢
    interval_cases r <;> norm_num

private lemma sum_Icc_chiM24_eq_level (n : ℕ) : ∑ j ∈ Icc 1 n, chiM24Int j = chiM24Level n := by
  induction n with
  | zero => simp [chiM24Level]
  | succ k ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos k), ih]
    have hlt : k % 24 < 24 := Nat.mod_lt k (by norm_num)
    have hm : (k + 1) % 24 = (k % 24 + 1) % 24 := by rw [Nat.add_mod]
    have h3 : (k + 1) % 3 = ((k + 1) % 24) % 3 := by
      rw [show (24 : ℕ) = 3 * 8 by norm_num, Nat.mod_mul_right_mod]
    have h8 : (k + 1) % 8 = ((k + 1) % 24) % 8 := by
      rw [show (24 : ℕ) = 8 * 3 by norm_num, Nat.mod_mul_right_mod]
    unfold chiM24Int chiM3Int chiP8Int chiM24Level
    rw [h3, h8, hm]
    generalize hr : k % 24 = r at hlt ⊢
    interval_cases r <;> norm_num

private lemma chiP8Level_bounds (n : ℕ) : -1 ≤ chiP8Level n ∧ chiP8Level n ≤ 1 := by
  unfold chiP8Level; split_ifs <;> norm_num

private lemma chiM8Level_bounds (n : ℕ) : 0 ≤ chiM8Level n ∧ chiM8Level n ≤ 2 := by
  unfold chiM8Level; split_ifs <;> norm_num

private lemma chiP24Level_bounds (n : ℕ) : -2 ≤ chiP24Level n ∧ chiP24Level n ≤ 2 := by
  unfold chiP24Level
  have hlt : n % 24 < 24 := Nat.mod_lt n (by norm_num)
  generalize hr : n % 24 = r at hlt ⊢
  interval_cases r <;> norm_num

private lemma chiM24Level_bounds (n : ℕ) : 0 ≤ chiM24Level n ∧ chiM24Level n ≤ 4 := by
  unfold chiM24Level
  have hlt : n % 24 < 24 := Nat.mod_lt n (by norm_num)
  generalize hr : n % 24 = r at hlt ⊢
  interval_cases r <;> norm_num

private lemma abs_sum_Ioc_of_level (χ lv : ℕ → ℤ) {lo hi : ℤ}
    (hsum : ∀ n, ∑ j ∈ Icc 1 n, χ j = lv n)
    (hbds : ∀ n, lo ≤ lv n ∧ lv n ≤ hi) (u v : ℕ) :
    |∑ j ∈ Ioc u v, (χ j : ℝ)| ≤ ((hi - lo : ℤ) : ℝ) := by
  rcases le_or_gt u v with huv | hvu
  · have hadd := sum_Icc_add_Ioc_m2 (fun j => (χ j : ℝ)) huv
    have hu : ∑ j ∈ Icc 1 u, (χ j : ℝ) = (lv u : ℝ) := by exact_mod_cast hsum u
    have hv : ∑ j ∈ Icc 1 v, (χ j : ℝ) = (lv v : ℝ) := by exact_mod_cast hsum v
    have hbu := hbds u; have hbv := hbds v
    have hlu : (lo : ℝ) ≤ (lv u : ℝ) := by exact_mod_cast hbu.1
    have huu : (lv u : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hbu.2
    have hlv : (lo : ℝ) ≤ (lv v : ℝ) := by exact_mod_cast hbv.1
    have huv' : (lv v : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hbv.2
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Finset.Ioc_eq_empty (by linarith), sum_empty, abs_zero]
    have hb0 := hbds 0
    have : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hb0.1.trans hb0.2
    push_cast; linarith

-- ============================================================================
-- Section 3: Exact `L`, `T`, `S` Bounds for `χ₊₈, χ₋₈, χ₊₂₄, χ₋₂₄`
-- ============================================================================

theorem sum_mod24CharAt_eq (d : ℕ) :
    ∑ i : Fin 8, mod24CharAt i d =
      chi1Mod24Int d + chiM4Int d + chiM3Int d + chiP12Int d +
        chiP8Int d + chiM8Int d + chiP24Int d + chiM24Int d := by
  rw [Fin.sum_univ_eight]; rfl

private lemma charLSum_ge_of_level_min (χ lv : ℕ → ℤ) {k : ℕ} {L_lo : ℝ} {lo : ℤ}
    (hkpos : 0 < k)
    (hsum : ∀ n, ∑ j ∈ Icc 1 n, χ j = lv n)
    (hlo : ∀ n, lo ≤ lv n) (hlvk : lv k = lo)
    (hsmall : ∀ m, 0 < m → m ≤ k → L_lo ≤ charLSum χ m)
    (hb : 0 < b) : L_lo ≤ charLSum χ b := by
  rcases le_or_gt b k with hle | hgt
  · exact hsmall b hb hle
  · have hwin (n : ℕ) (hkn : k ≤ n) (_ : n ≤ b) : ∑ j ∈ Ioc k n, -(χ j : ℝ) ≤ 0 := by
      have hadd := sum_Icc_add_Ioc_m2 (fun j => (χ j : ℝ)) hkn
      have hsk : ∑ j ∈ Icc 1 k, (χ j : ℝ) = (lo : ℝ) := by rw [← hlvk]; exact_mod_cast hsum k
      have hsn : ∑ j ∈ Icc 1 n, (χ j : ℝ) = (lv n : ℝ) := by exact_mod_cast hsum n
      have hge : (lo : ℝ) ≤ (lv n : ℝ) := by exact_mod_cast hlo n
      rw [sum_neg_distrib]; linarith
    have hd := damped_cut_upper_m2 (fun j => -(χ j : ℝ)) (fun j => (j : ℝ)⁻¹) (C := 0) hgt.le
      hwin (by positivity)
      (fun j hj => inv_anti₀ (by exact_mod_cast Nat.zero_lt_of_lt hj) (by push_cast; linarith))
    simp only [neg_mul, sum_neg_distrib, zero_mul] at hd
    have hsplit := sum_Icc_add_Ioc_m2 (fun j => (χ j : ℝ) / (j : ℝ)) hgt.le
    have heq : ∑ j ∈ Ioc k b, (χ j : ℝ) * (j : ℝ)⁻¹ = ∑ j ∈ Ioc k b, (χ j : ℝ) / (j : ℝ) :=
      sum_congr rfl fun j _ => by rw [div_eq_mul_inv]
    have hbase := hsmall k hkpos le_rfl
    unfold charLSum at hbase ⊢; linarith

private def sumIccCharW (χ : ℕ → ℤ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 n, (χ j : ℝ) * w j

private lemma sum_Icc_step_zero (χ : ℕ → ℤ) (w : ℕ → ℝ) (k : ℕ) (h0 : χ (k + 1) = 0) :
    sumIccCharW χ w (k + 1) = sumIccCharW χ w k := by
  unfold sumIccCharW; rw [sum_Icc_succ_top (Nat.succ_pos k), h0]; simp

private lemma sum_Icc_step_any (χ : ℕ → ℤ) (w : ℕ → ℝ) (k : ℕ) :
    sumIccCharW χ w (k + 1) = sumIccCharW χ w k + (χ (k + 1) : ℝ) * w (k + 1) := by
  unfold sumIccCharW; rw [sum_Icc_succ_top (Nat.succ_pos k)]

private lemma sum_Icc_mod24_unit_steps (χ : ℕ → ℤ) (w : ℕ → ℝ)
    (h0 : ∀ j, j % 2 = 0 ∨ j % 3 = 0 → χ j = 0) :
    (sumIccCharW χ w 5 = sumIccCharW χ w 1 + (χ 5 : ℝ) * w 5) ∧
    (sumIccCharW χ w 7 = sumIccCharW χ w 5 + (χ 7 : ℝ) * w 7) ∧
    (sumIccCharW χ w 11 = sumIccCharW χ w 7 + (χ 11 : ℝ) * w 11) ∧
    (sumIccCharW χ w 13 = sumIccCharW χ w 11 + (χ 13 : ℝ) * w 13) ∧
    (sumIccCharW χ w 17 = sumIccCharW χ w 13 + (χ 17 : ℝ) * w 17) ∧
    (sumIccCharW χ w 19 = sumIccCharW χ w 17 + (χ 19 : ℝ) * w 19) ∧
    (sumIccCharW χ w 23 = sumIccCharW χ w 19 + (χ 23 : ℝ) * w 23) ∧
    (∀ m, 1 ≤ m → m ≤ 23 →
      sumIccCharW χ w m = sumIccCharW χ w 1 ∨ sumIccCharW χ w m = sumIccCharW χ w 5 ∨
      sumIccCharW χ w m = sumIccCharW χ w 7 ∨ sumIccCharW χ w m = sumIccCharW χ w 11 ∨
      sumIccCharW χ w m = sumIccCharW χ w 13 ∨ sumIccCharW χ w m = sumIccCharW χ w 17 ∨
      sumIccCharW χ w m = sumIccCharW χ w 19 ∨ sumIccCharW χ w m = sumIccCharW χ w 23) ∧
    (∀ m, 1 ≤ m → m ≤ 17 →
      sumIccCharW χ w m = sumIccCharW χ w 1 ∨ sumIccCharW χ w m = sumIccCharW χ w 5 ∨
      sumIccCharW χ w m = sumIccCharW χ w 7 ∨ sumIccCharW χ w m = sumIccCharW χ w 11 ∨
      sumIccCharW χ w m = sumIccCharW χ w 13 ∨ sumIccCharW χ w m = sumIccCharW χ w 17) := by
  have s2 : sumIccCharW χ w 2 = sumIccCharW χ w 1 := sum_Icc_step_zero χ w 1 (h0 2 (by norm_num))
  have s3 : sumIccCharW χ w 3 = sumIccCharW χ w 1 := (sum_Icc_step_zero χ w 2 (h0 3 (by norm_num))).trans s2
  have s4 : sumIccCharW χ w 4 = sumIccCharW χ w 1 := (sum_Icc_step_zero χ w 3 (h0 4 (by norm_num))).trans s3
  have s5 : sumIccCharW χ w 5 = sumIccCharW χ w 1 + (χ 5 : ℝ) * w 5 := (sum_Icc_step_any χ w 4).trans (by rw [s4])
  have s6 : sumIccCharW χ w 6 = sumIccCharW χ w 5 := sum_Icc_step_zero χ w 5 (h0 6 (by norm_num))
  have s7 : sumIccCharW χ w 7 = sumIccCharW χ w 5 + (χ 7 : ℝ) * w 7 := (sum_Icc_step_any χ w 6).trans (by rw [s6])
  have s8 : sumIccCharW χ w 8 = sumIccCharW χ w 7 := sum_Icc_step_zero χ w 7 (h0 8 (by norm_num))
  have s9 : sumIccCharW χ w 9 = sumIccCharW χ w 7 := (sum_Icc_step_zero χ w 8 (h0 9 (by norm_num))).trans s8
  have s10 : sumIccCharW χ w 10 = sumIccCharW χ w 7 := (sum_Icc_step_zero χ w 9 (h0 10 (by norm_num))).trans s9
  have s11 : sumIccCharW χ w 11 = sumIccCharW χ w 7 + (χ 11 : ℝ) * w 11 := (sum_Icc_step_any χ w 10).trans (by rw [s10])
  have s12 : sumIccCharW χ w 12 = sumIccCharW χ w 11 := sum_Icc_step_zero χ w 11 (h0 12 (by norm_num))
  have s13 : sumIccCharW χ w 13 = sumIccCharW χ w 11 + (χ 13 : ℝ) * w 13 := (sum_Icc_step_any χ w 12).trans (by rw [s12])
  have s14 : sumIccCharW χ w 14 = sumIccCharW χ w 13 := sum_Icc_step_zero χ w 13 (h0 14 (by norm_num))
  have s15 : sumIccCharW χ w 15 = sumIccCharW χ w 13 := (sum_Icc_step_zero χ w 14 (h0 15 (by norm_num))).trans s14
  have s16 : sumIccCharW χ w 16 = sumIccCharW χ w 13 := (sum_Icc_step_zero χ w 15 (h0 16 (by norm_num))).trans s15
  have s17 : sumIccCharW χ w 17 = sumIccCharW χ w 13 + (χ 17 : ℝ) * w 17 := (sum_Icc_step_any χ w 16).trans (by rw [s16])
  have s18 : sumIccCharW χ w 18 = sumIccCharW χ w 17 := sum_Icc_step_zero χ w 17 (h0 18 (by norm_num))
  have s19 : sumIccCharW χ w 19 = sumIccCharW χ w 17 + (χ 19 : ℝ) * w 19 := (sum_Icc_step_any χ w 18).trans (by rw [s18])
  have s20 : sumIccCharW χ w 20 = sumIccCharW χ w 19 := sum_Icc_step_zero χ w 19 (h0 20 (by norm_num))
  have s21 : sumIccCharW χ w 21 = sumIccCharW χ w 19 := (sum_Icc_step_zero χ w 20 (h0 21 (by norm_num))).trans s20
  have s22 : sumIccCharW χ w 22 = sumIccCharW χ w 19 := (sum_Icc_step_zero χ w 21 (h0 22 (by norm_num))).trans s21
  have s23 : sumIccCharW χ w 23 = sumIccCharW χ w 19 + (χ 23 : ℝ) * w 23 := (sum_Icc_step_any χ w 22).trans (by rw [s22])
  refine ⟨s5, s7, s11, s13, s17, s19, s23, ?_, ?_⟩
  · intro m hm1 hm23
    interval_cases m <;> simp only [s2, s3, s4, s6, s8, s9, s10, s12, s14, s15, s16, s18, s20, s21, s22, true_or, or_true]
  · intro m hm1 hm17
    interval_cases m <;> simp only [s2, s3, s4, s6, s8, s9, s10, s12, s14, s15, s16, true_or, or_true]

private lemma chiP24_zero_of_dvd23 (j : ℕ) (h : j % 2 = 0 ∨ j % 3 = 0) : chiP24Int j = 0 := by
  unfold chiP24Int chiM3Int chiM8Int
  rcases h with h2 | h3
  · have h8 : j % 8 = 0 ∨ j % 8 = 2 ∨ j % 8 = 4 ∨ j % 8 = 6 := by
      have hm : j % 2 = (j % 8) % 2 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, Nat.mod_mul_right_mod]
      have hlt : j % 8 < 8 := Nat.mod_lt j (by norm_num)
      rw [hm] at h2; generalize hr : j % 8 = r at hlt h2 ⊢; interval_cases r <;> simp_all
    rcases h8 with h' | h' | h' | h' <;> simp [h']
  · simp [h3]

private lemma chiM24_zero_of_dvd23 (j : ℕ) (h : j % 2 = 0 ∨ j % 3 = 0) : chiM24Int j = 0 := by
  unfold chiM24Int chiM3Int chiP8Int
  rcases h with h2 | h3
  · have h8 : j % 8 = 0 ∨ j % 8 = 2 ∨ j % 8 = 4 ∨ j % 8 = 6 := by
      have hm : j % 2 = (j % 8) % 2 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, Nat.mod_mul_right_mod]
      have hlt : j % 8 < 8 := Nat.mod_lt j (by norm_num)
      rw [hm] at h2; generalize hr : j % 8 = r at hlt h2 ⊢; interval_cases r <;> simp_all
    rcases h8 with h' | h' | h' | h' <;> simp [h']
  · simp [h3]

/-- **Character `χ₊₈` Bounds (`L ≥ 7/15`, `|T| ≤ 3/4`, `|S₊₈| ≤ 41/4`):** -/
theorem charSMass_chiP8_abs_le (hx : 0 < x) : |charSMass chiP8Int x| ≤ 41 / 4 := by
  refine charSMass_abs_le_of_bounds chiP8Int (M_win := 2) (L_lo := 7 / 15) (T_hi := 3 / 4)
    (by norm_num) chiP8Int_mul abs_chiP8Int_le_one
    (fun u v => by simpa using abs_sum_Ioc_of_level chiP8Int chiP8Level sum_Icc_chiP8_eq_level chiP8Level_bounds u v)
    (fun m hm => charLSum_ge_of_level_min chiP8Int chiP8Level (k := 5) (lo := -1) (by norm_num)
      sum_Icc_chiP8_eq_level (fun n => (chiP8Level_bounds n).1) (by norm_num [chiP8Level])
      (fun r hr1 hr5 => by interval_cases r <;> norm_num [charLSum, sum_Icc_succ_top, chiP8Int]) hm)
    ?_ (by norm_num) hx
  intro m hm
  have h2 := log_two_atanh_threeTerm_sandwich
  have h3 := log_three_sandwich
  obtain ⟨h5l, h5u, h7l, h7u, _⟩ := elem_log_bounds_m2
  have h7eq : ∑ j ∈ Icc 1 7, (chiP8Int j : ℝ) * (Real.log (j : ℝ) / (j : ℝ)) =
      -(Real.log 3 / 3) - Real.log 5 / 5 + Real.log 7 / 7 := by
    norm_num [sum_Icc_succ_top, chiP8Int]; ring
  rcases le_or_gt m 7 with hle | hgt
  · interval_cases m <;> norm_num [sum_Icc_succ_top, chiP8Int] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hsplit := sum_Icc_add_Ioc_m2 (fun j => (chiP8Int j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))) hgt.le
    have hwin7 (n : ℕ) : |∑ j ∈ Ioc 7 n, (chiP8Int j : ℝ)| ≤ 1 := by
      rcases le_or_gt n 7 with hn | hn
      · rw [Finset.Ioc_eq_empty (by linarith)]; simp
      · have hadd := sum_Icc_add_Ioc_m2 (fun j => (chiP8Int j : ℝ)) hn.le
        have hs7 : ∑ j ∈ Icc 1 7, (chiP8Int j : ℝ) = 0 := by norm_num [sum_Icc_succ_top, chiP8Int]
        have hsn : ∑ j ∈ Icc 1 n, (chiP8Int j : ℝ) = (chiP8Level n : ℝ) := by
          exact_mod_cast sum_Icc_chiP8_eq_level n
        have hbn := chiP8Level_bounds n
        have hlo : (-1 : ℝ) ≤ (chiP8Level n : ℝ) := by exact_mod_cast hbn.1
        have hhi : (chiP8Level n : ℝ) ≤ 1 := by exact_mod_cast hbn.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htail := damped_char_cut_bound_m2 chiP8Int (fun j => Real.log (j : ℝ) / (j : ℝ)) (M := 1) hgt.le
      hwin7 (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 (by linarith))
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
    norm_num at htail
    rw [hlog8] at htail
    have htb := abs_le.mp htail
    rw [← hsplit, h7eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Character `χ₋₈` Bounds (`L ≥ 104/105`, `|T| ≤ 7/16`, `|S₋₈| ≤ 9/2`):** -/
theorem charSMass_chiM8_abs_le (hx : 0 < x) : |charSMass chiM8Int x| ≤ 9 / 2 := by
  refine charSMass_abs_le_of_bounds chiM8Int (M_win := 2) (L_lo := 104 / 105) (T_hi := 7 / 16)
    (by norm_num) chiM8Int_mul abs_chiM8Int_le_one
    (fun u v => by simpa using abs_sum_Ioc_of_level chiM8Int chiM8Level sum_Icc_chiM8_eq_level chiM8Level_bounds u v)
    (fun m hm => charLSum_ge_of_level_min chiM8Int chiM8Level (k := 7) (lo := 0) (by norm_num)
      sum_Icc_chiM8_eq_level (fun n => (chiM8Level_bounds n).1) (by norm_num [chiM8Level])
      (fun r hr1 hr7 => by interval_cases r <;> norm_num [charLSum, sum_Icc_succ_top, chiM8Int]) hm)
    ?_ (by norm_num) hx
  intro m hm
  have h2 := log_two_atanh_threeTerm_sandwich
  have h3 := log_three_sandwich
  obtain ⟨h5l, h5u, h7l, h7u, _⟩ := elem_log_bounds_m2
  have h7eq : ∑ j ∈ Icc 1 7, (chiM8Int j : ℝ) * (Real.log (j : ℝ) / (j : ℝ)) =
      Real.log 3 / 3 - Real.log 5 / 5 - Real.log 7 / 7 := by
    norm_num [sum_Icc_succ_top, chiM8Int]; ring
  rcases le_or_gt m 7 with hle | hgt
  · interval_cases m <;> norm_num [sum_Icc_succ_top, chiM8Int] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hsplit := sum_Icc_add_Ioc_m2 (fun j => (chiM8Int j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))) hgt.le
    have hwin_bds (n : ℕ) (h7n : 7 ≤ n) :
        0 ≤ ∑ j ∈ Ioc 7 n, (chiM8Int j : ℝ) ∧ ∑ j ∈ Ioc 7 n, (chiM8Int j : ℝ) ≤ 2 := by
      have hadd := sum_Icc_add_Ioc_m2 (fun j => (chiM8Int j : ℝ)) h7n
      have hs7 : ∑ j ∈ Icc 1 7, (chiM8Int j : ℝ) = 0 := by norm_num [sum_Icc_succ_top, chiM8Int]
      have hsn : ∑ j ∈ Icc 1 n, (chiM8Int j : ℝ) = (chiM8Level n : ℝ) := by
        exact_mod_cast sum_Icc_chiM8_eq_level n
      have hbn := chiM8Level_bounds n
      have hlo : (0 : ℝ) ≤ (chiM8Level n : ℝ) := by exact_mod_cast hbn.1
      have hhi : (chiM8Level n : ℝ) ≤ 2 := by exact_mod_cast hbn.2
      exact ⟨by linarith, by linarith⟩
    have hlo_t := damped_cut_upper_m2 (fun j => -(chiM8Int j : ℝ)) (fun j => Real.log (j : ℝ) / (j : ℝ))
      (C := 0) hgt.le (fun n h7n _ => by rw [sum_neg_distrib]; linarith [(hwin_bds n h7n).1])
      (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 (by linarith))
    simp only [neg_mul, sum_neg_distrib, zero_mul] at hlo_t
    have hhi_t := damped_cut_upper_m2 (fun j => (chiM8Int j : ℝ)) (fun j => Real.log (j : ℝ) / (j : ℝ))
      (C := 2) hgt.le (fun n h7n _ => (hwin_bds n h7n).2)
      (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 (by linarith))
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
    norm_num at hhi_t
    rw [hlog8] at hhi_t
    rw [← hsplit, h7eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma charLSum_chiP24_ge (hb : 0 < b) : (83 / 100 : ℝ) ≤ charLSum chiP24Int b := by
  refine charLSum_ge_of_level_min chiP24Int chiP24Level (k := 17) (lo := -2) (by norm_num)
    sum_Icc_chiP24_eq_level (fun n => (chiP24Level_bounds n).1) (by norm_num [chiP24Level]) ?_ hb
  intro r hr1 hr17
  have hst := sum_Icc_mod24_unit_steps chiP24Int (fun j => (j : ℝ)⁻¹) chiP24_zero_of_dvd23
  have heq (n : ℕ) : charLSum chiP24Int n = sumIccCharW chiP24Int (fun j => (j : ℝ)⁻¹) n :=
    sum_congr rfl fun j _ => div_eq_mul_inv _ _
  obtain ⟨s5, s7, s11, s13, s17, _, _, _, hall17⟩ := hst
  have l1 : sumIccCharW chiP24Int (fun j => (j : ℝ)⁻¹) 1 = 1 := by
    unfold sumIccCharW; norm_num [chiP24Int, chiM3Int, chiM8Int]
  have l5 : sumIccCharW chiP24Int (fun j => (j : ℝ)⁻¹) 5 = 6 / 5 := by rw [s5, l1]; norm_num [chiP24Int, chiM3Int, chiM8Int]
  have l7 : sumIccCharW chiP24Int (fun j => (j : ℝ)⁻¹) 7 = 37 / 35 := by rw [s7, l5]; norm_num [chiP24Int, chiM3Int, chiM8Int]
  have l11 : sumIccCharW chiP24Int (fun j => (j : ℝ)⁻¹) 11 = 372 / 385 := by rw [s11, l7]; norm_num [chiP24Int, chiM3Int, chiM8Int]
  have l13 : sumIccCharW chiP24Int (fun j => (j : ℝ)⁻¹) 13 = 4451 / 5005 := by rw [s13, l11]; norm_num [chiP24Int, chiM3Int, chiM8Int]
  have l17 : sumIccCharW chiP24Int (fun j => (j : ℝ)⁻¹) 17 = 70662 / 85085 := by rw [s17, l13]; norm_num [chiP24Int, chiM3Int, chiM8Int]
  rw [heq r]
  rcases hall17 r hr1 hr17 with h | h | h | h | h | h <;> rw [h]
  · rw [l1]; norm_num
  · rw [l5]; norm_num
  · rw [l7]; norm_num
  · rw [l11]; norm_num
  · rw [l13]; norm_num
  · rw [l17]; norm_num

private lemma charTSum_chiP24_abs_le {m : ℕ} (hm : 0 < m) :
    |∑ j ∈ Icc 1 m, (chiP24Int j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))| ≤ 5 / 8 := by
  obtain ⟨h5l, h5u, h7l, h7u, h11l, h11u, h13l, h13u, h17l, h17u, h19l, h19u, h23l, h23u, h24u⟩ :=
    elem_log_bounds_m2
  let w : ℕ → ℝ := fun j => Real.log (j : ℝ) / (j : ℝ)
  obtain ⟨s5, s7, s11, s13, s17, s19, s23, hall23, _⟩ := sum_Icc_mod24_unit_steps chiP24Int w chiP24_zero_of_dvd23
  have t1 : sumIccCharW chiP24Int w 1 = 0 := by unfold sumIccCharW; simp [w]
  have t5 : sumIccCharW chiP24Int w 5 = Real.log 5 / 5 := by
    rw [s5, t1]; norm_num [chiP24Int, chiM3Int, chiM8Int, w]
  have t7 : sumIccCharW chiP24Int w 7 = sumIccCharW chiP24Int w 5 - Real.log 7 / 7 := by
    rw [s7]; norm_num [chiP24Int, chiM3Int, chiM8Int, w]; ring
  have t11 : sumIccCharW chiP24Int w 11 = sumIccCharW chiP24Int w 7 - Real.log 11 / 11 := by
    rw [s11]; norm_num [chiP24Int, chiM3Int, chiM8Int, w]; ring
  have t13 : sumIccCharW chiP24Int w 13 = sumIccCharW chiP24Int w 11 - Real.log 13 / 13 := by
    rw [s13]; norm_num [chiP24Int, chiM3Int, chiM8Int, w]; ring
  have t17 : sumIccCharW chiP24Int w 17 = sumIccCharW chiP24Int w 13 - Real.log 17 / 17 := by
    rw [s17]; norm_num [chiP24Int, chiM3Int, chiM8Int, w]; ring
  have t19 : sumIccCharW chiP24Int w 19 = sumIccCharW chiP24Int w 17 + Real.log 19 / 19 := by
    rw [s19]; norm_num [chiP24Int, chiM3Int, chiM8Int, w]
  have t23 : sumIccCharW chiP24Int w 23 = sumIccCharW chiP24Int w 19 + Real.log 23 / 23 := by
    rw [s23]; norm_num [chiP24Int, chiM3Int, chiM8Int, w]
  have b5 : (277 / 1000 : ℝ) ≤ sumIccCharW chiP24Int w 5 ∧ sumIccCharW chiP24Int w 5 ≤ 328 / 1000 :=
    ⟨by linarith only [t5, h5l], by linarith only [t5, h5u]⟩
  have b7 : (-3 / 1000 : ℝ) ≤ sumIccCharW chiP24Int w 7 ∧ sumIccCharW chiP24Int w 7 ≤ 73 / 1000 :=
    ⟨by linarith only [t7, b5.1, h7u], by linarith only [t7, b5.2, h7l]⟩
  have b11 : (-230 / 1000 : ℝ) ≤ sumIccCharW chiP24Int w 11 ∧ sumIccCharW chiP24Int w 11 ≤ -143 / 1000 :=
    ⟨by linarith only [t11, b7.1, h11u], by linarith only [t11, b7.2, h11l]⟩
  have b13 : (-428 / 1000 : ℝ) ≤ sumIccCharW chiP24Int w 13 ∧ sumIccCharW chiP24Int w 13 ≤ -339 / 1000 :=
    ⟨by linarith only [t13, b11.1, h13u], by linarith only [t13, b11.2, h13l]⟩
  have b17 : (-595 / 1000 : ℝ) ≤ sumIccCharW chiP24Int w 17 ∧ sumIccCharW chiP24Int w 17 ≤ -505 / 1000 :=
    ⟨by linarith only [t17, b13.1, h17u], by linarith only [t17, b13.2, h17l]⟩
  have b19 : (-441 / 1000 : ℝ) ≤ sumIccCharW chiP24Int w 19 ∧ sumIccCharW chiP24Int w 19 ≤ -349 / 1000 :=
    ⟨by linarith only [t19, b17.1, h19l], by linarith only [t19, b17.2, h19u]⟩
  have b23 : (-305 / 1000 : ℝ) ≤ sumIccCharW chiP24Int w 23 ∧ sumIccCharW chiP24Int w 23 ≤ -210 / 1000 :=
    ⟨by linarith only [t23, b19.1, h23l], by linarith only [t23, b19.2, h23u]⟩
  change |sumIccCharW chiP24Int w m| ≤ 5 / 8
  rcases le_or_gt m 23 with hle | hgt
  · rcases hall23 m hm hle with h | h | h | h | h | h | h | h <;> rw [h]
    · rw [t1]; norm_num
    · exact abs_le.mpr ⟨by linarith only [b5.1], by linarith only [b5.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b7.1], by linarith only [b7.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b11.1], by linarith only [b11.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b13.1], by linarith only [b13.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b17.1], by linarith only [b17.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b19.1], by linarith only [b19.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b23.1], by linarith only [b23.2]⟩
  · have hsplit := sum_Icc_add_Ioc_m2 (fun j => (chiP24Int j : ℝ) * w j) hgt.le
    have hwin23 (n : ℕ) : |∑ j ∈ Ioc 23 n, (chiP24Int j : ℝ)| ≤ 2 := by
      rcases le_or_gt n 23 with hn | hn
      · rw [Finset.Ioc_eq_empty (by linarith)]; simp
      · have hadd := sum_Icc_add_Ioc_m2 (fun j => (chiP24Int j : ℝ)) hn.le
        have hs23 : ∑ j ∈ Icc 1 23, (chiP24Int j : ℝ) = 0 := by
          have : ∑ j ∈ Icc 1 23, chiP24Int j = chiP24Level 23 := sum_Icc_chiP24_eq_level 23
          have h0 : chiP24Level 23 = 0 := by norm_num [chiP24Level]
          rw [h0] at this; exact_mod_cast this
        have hsn : ∑ j ∈ Icc 1 n, (chiP24Int j : ℝ) = (chiP24Level n : ℝ) := by
          exact_mod_cast sum_Icc_chiP24_eq_level n
        have hbn := chiP24Level_bounds n
        have hlo : (-2 : ℝ) ≤ (chiP24Level n : ℝ) := by exact_mod_cast hbn.1
        have hhi : (chiP24Level n : ℝ) ≤ 2 := by exact_mod_cast hbn.2
        exact abs_le.mpr ⟨by linarith only [hadd, hs23, hsn, hlo], by linarith only [hadd, hs23, hsn, hhi]⟩
    have htail := damped_char_cut_bound_m2 chiP24Int w (M := 2) hgt.le
      hwin23 (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 (by linarith))
    have hw24 : w 24 = Real.log 24 / 24 := by simp [w]
    rw [show (23 + 1 : ℕ) = 24 by norm_num, hw24] at htail
    have htb := abs_le.mp htail
    have hTm : sumIccCharW chiP24Int w m =
        sumIccCharW chiP24Int w 23 + ∑ j ∈ Ioc 23 m, (chiP24Int j : ℝ) * w j := hsplit.symm
    rw [hTm]
    exact abs_le.mpr ⟨by linarith only [b23.1, htb.1, h24u], by linarith only [b23.2, htb.2, h24u]⟩

/-- **Character `χ₊₂₄` Bounds (`L ≥ 83/100`, `|T| ≤ 5/8`, `|S₊₂₄| ≤ 21/2`):** -/
theorem charSMass_chiP24_abs_le (hx : 0 < x) : |charSMass chiP24Int x| ≤ 21 / 2 :=
  charSMass_abs_le_of_bounds chiP24Int (M_win := 4) (L_lo := 83 / 100) (T_hi := 5 / 8)
    (by norm_num) chiP24Int_mul abs_chiP24Int_le_one
    (fun u v => by simpa using abs_sum_Ioc_of_level chiP24Int chiP24Level sum_Icc_chiP24_eq_level chiP24Level_bounds u v)
    (fun _ hm => charLSum_chiP24_ge hm)
    (fun _ hm => charTSum_chiP24_abs_le hm)
    (by norm_num) hx

private lemma charLSum_chiM24_ge (hb : 0 < b) : (1 : ℝ) ≤ charLSum chiM24Int b := by
  refine charLSum_ge_of_level_min chiM24Int chiM24Level (k := 23) (lo := 0) (by norm_num)
    sum_Icc_chiM24_eq_level (fun n => (chiM24Level_bounds n).1) (by norm_num [chiM24Level]) ?_ hb
  intro r hr1 hr23
  have hst := sum_Icc_mod24_unit_steps chiM24Int (fun j => (j : ℝ)⁻¹) chiM24_zero_of_dvd23
  have heq (n : ℕ) : charLSum chiM24Int n = sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) n :=
    sum_congr rfl fun j _ => div_eq_mul_inv _ _
  obtain ⟨s5, s7, s11, s13, s17, s19, s23, hall23, _⟩ := hst
  have l1 : sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) 1 = 1 := by
    unfold sumIccCharW; norm_num [chiM24Int, chiM3Int, chiP8Int]
  have l5 : sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) 5 = 6 / 5 := by rw [s5, l1]; norm_num [chiM24Int, chiM3Int, chiP8Int]
  have l7 : sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) 7 = 47 / 35 := by rw [s7, l5]; norm_num [chiM24Int, chiM3Int, chiP8Int]
  have l11 : sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) 11 = 552 / 385 := by rw [s11, l7]; norm_num [chiM24Int, chiM3Int, chiP8Int]
  have l13 : sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) 13 = 6791 / 5005 := by rw [s13, l11]; norm_num [chiM24Int, chiM3Int, chiP8Int]
  have l17 : sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) 17 = 110442 / 85085 := by rw [s17, l13]; norm_num [chiM24Int, chiM3Int, chiP8Int]
  have l19 : sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) 19 = 2013313 / 1616615 := by rw [s19, l17]; norm_num [chiM24Int, chiM3Int, chiP8Int]
  have l23 : sumIccCharW chiM24Int (fun j => (j : ℝ)⁻¹) 23 = 44689584 / 37182145 := by rw [s23, l19]; norm_num [chiM24Int, chiM3Int, chiP8Int]
  rw [heq r]
  rcases hall23 r hr1 hr23 with h | h | h | h | h | h | h | h <;> rw [h]
  · rw [l1]
  · rw [l5]; norm_num
  · rw [l7]; norm_num
  · rw [l11]; norm_num
  · rw [l13]; norm_num
  · rw [l17]; norm_num
  · rw [l19]; norm_num
  · rw [l23]; norm_num

private lemma charTSum_chiM24_abs_le {m : ℕ} (hm : 0 < m) :
    |∑ j ∈ Icc 1 m, (chiM24Int j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))| ≤ 7 / 8 := by
  obtain ⟨h5l, h5u, h7l, h7u, h11l, h11u, h13l, h13u, h17l, h17u, h19l, h19u, h23l, h23u, h24u⟩ :=
    elem_log_bounds_m2
  let w : ℕ → ℝ := fun j => Real.log (j : ℝ) / (j : ℝ)
  obtain ⟨s5, s7, s11, s13, s17, s19, s23, hall23, _⟩ := sum_Icc_mod24_unit_steps chiM24Int w chiM24_zero_of_dvd23
  have t1 : sumIccCharW chiM24Int w 1 = 0 := by unfold sumIccCharW; simp [w]
  have t5 : sumIccCharW chiM24Int w 5 = Real.log 5 / 5 := by
    rw [s5, t1]; norm_num [chiM24Int, chiM3Int, chiP8Int, w]
  have t7 : sumIccCharW chiM24Int w 7 = sumIccCharW chiM24Int w 5 + Real.log 7 / 7 := by
    rw [s7]; norm_num [chiM24Int, chiM3Int, chiP8Int, w]
  have t11 : sumIccCharW chiM24Int w 11 = sumIccCharW chiM24Int w 7 + Real.log 11 / 11 := by
    rw [s11]; norm_num [chiM24Int, chiM3Int, chiP8Int, w]
  have t13 : sumIccCharW chiM24Int w 13 = sumIccCharW chiM24Int w 11 - Real.log 13 / 13 := by
    rw [s13]; norm_num [chiM24Int, chiM3Int, chiP8Int, w]; ring
  have t17 : sumIccCharW chiM24Int w 17 = sumIccCharW chiM24Int w 13 - Real.log 17 / 17 := by
    rw [s17]; norm_num [chiM24Int, chiM3Int, chiP8Int, w]; ring
  have t19 : sumIccCharW chiM24Int w 19 = sumIccCharW chiM24Int w 17 - Real.log 19 / 19 := by
    rw [s19]; norm_num [chiM24Int, chiM3Int, chiP8Int, w]; ring
  have t23 : sumIccCharW chiM24Int w 23 = sumIccCharW chiM24Int w 19 - Real.log 23 / 23 := by
    rw [s23]; norm_num [chiM24Int, chiM3Int, chiP8Int, w]; ring
  have b5 : (277 / 1000 : ℝ) ≤ sumIccCharW chiM24Int w 5 ∧ sumIccCharW chiM24Int w 5 ≤ 328 / 1000 :=
    ⟨by linarith only [t5, h5l], by linarith only [t5, h5u]⟩
  have b7 : (532 / 1000 : ℝ) ≤ sumIccCharW chiM24Int w 7 ∧ sumIccCharW chiM24Int w 7 ≤ 608 / 1000 :=
    ⟨by linarith only [t7, b5.1, h7l], by linarith only [t7, b5.2, h7u]⟩
  have b11 : (748 / 1000 : ℝ) ≤ sumIccCharW chiM24Int w 11 ∧ sumIccCharW chiM24Int w 11 ≤ 835 / 1000 :=
    ⟨by linarith only [t11, b7.1, h11l], by linarith only [t11, b7.2, h11u]⟩
  have b13 : (550 / 1000 : ℝ) ≤ sumIccCharW chiM24Int w 13 ∧ sumIccCharW chiM24Int w 13 ≤ 639 / 1000 :=
    ⟨by linarith only [t13, b11.1, h13u], by linarith only [t13, b11.2, h13l]⟩
  have b17 : (383 / 1000 : ℝ) ≤ sumIccCharW chiM24Int w 17 ∧ sumIccCharW chiM24Int w 17 ≤ 473 / 1000 :=
    ⟨by linarith only [t17, b13.1, h17u], by linarith only [t17, b13.2, h17l]⟩
  have b19 : (227 / 1000 : ℝ) ≤ sumIccCharW chiM24Int w 19 ∧ sumIccCharW chiM24Int w 19 ≤ 319 / 1000 :=
    ⟨by linarith only [t19, b17.1, h19u], by linarith only [t19, b17.2, h19l]⟩
  have b23 : (88 / 1000 : ℝ) ≤ sumIccCharW chiM24Int w 23 ∧ sumIccCharW chiM24Int w 23 ≤ 183 / 1000 :=
    ⟨by linarith only [t23, b19.1, h23u], by linarith only [t23, b19.2, h23l]⟩
  change |sumIccCharW chiM24Int w m| ≤ 7 / 8
  rcases le_or_gt m 23 with hle | hgt
  · rcases hall23 m hm hle with h | h | h | h | h | h | h | h <;> rw [h]
    · rw [t1]; norm_num
    · exact abs_le.mpr ⟨by linarith only [b5.1], by linarith only [b5.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b7.1], by linarith only [b7.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b11.1], by linarith only [b11.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b13.1], by linarith only [b13.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b17.1], by linarith only [b17.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b19.1], by linarith only [b19.2]⟩
    · exact abs_le.mpr ⟨by linarith only [b23.1], by linarith only [b23.2]⟩
  · have hsplit := sum_Icc_add_Ioc_m2 (fun j => (chiM24Int j : ℝ) * w j) hgt.le
    have hwin_bds (n : ℕ) (h23n : 23 ≤ n) :
        0 ≤ ∑ j ∈ Ioc 23 n, (chiM24Int j : ℝ) ∧ ∑ j ∈ Ioc 23 n, (chiM24Int j : ℝ) ≤ 4 := by
      have hadd := sum_Icc_add_Ioc_m2 (fun j => (chiM24Int j : ℝ)) h23n
      have hs23 : ∑ j ∈ Icc 1 23, (chiM24Int j : ℝ) = 0 := by
        have : ∑ j ∈ Icc 1 23, chiM24Int j = chiM24Level 23 := sum_Icc_chiM24_eq_level 23
        have h0 : chiM24Level 23 = 0 := by norm_num [chiM24Level]
        rw [h0] at this; exact_mod_cast this
      have hsn : ∑ j ∈ Icc 1 n, (chiM24Int j : ℝ) = (chiM24Level n : ℝ) := by
        exact_mod_cast sum_Icc_chiM24_eq_level n
      have hbn := chiM24Level_bounds n
      have hlo : (0 : ℝ) ≤ (chiM24Level n : ℝ) := by exact_mod_cast hbn.1
      have hhi : (chiM24Level n : ℝ) ≤ 4 := by exact_mod_cast hbn.2
      exact ⟨by linarith only [hadd, hs23, hsn, hlo], by linarith only [hadd, hs23, hsn, hhi]⟩
    have hlo_t := damped_cut_upper_m2 (fun j => -(chiM24Int j : ℝ)) w
      (C := 0) hgt.le (fun n h23n _ => by rw [sum_neg_distrib]; linarith only [(hwin_bds n h23n).1])
      (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 (by linarith))
    simp only [neg_mul, sum_neg_distrib, zero_mul] at hlo_t
    have hhi_t := damped_cut_upper_m2 (fun j => (chiM24Int j : ℝ)) w
      (C := 4) hgt.le (fun n h23n _ => (hwin_bds n h23n).2)
      (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 (by linarith))
    have hw24 : w 24 = Real.log 24 / 24 := by simp [w]
    rw [show (23 + 1 : ℕ) = 24 by norm_num, hw24] at hhi_t
    have hTm : sumIccCharW chiM24Int w m =
        sumIccCharW chiM24Int w 23 + ∑ j ∈ Ioc 23 m, (chiM24Int j : ℝ) * w j := hsplit.symm
    rw [hTm]
    exact abs_le.mpr ⟨by linarith only [b23.1, hlo_t], by linarith only [b23.2, hhi_t, h24u]⟩

/-- **Character `χ₋₂₄` Bounds (`L ≥ 1`, `|T| ≤ 7/8`, `|S₋₂₄| ≤ 9`):** -/
theorem charSMass_chiM24_abs_le (hx : 0 < x) : |charSMass chiM24Int x| ≤ 9 :=
  charSMass_abs_le_of_bounds chiM24Int (M_win := 4) (L_lo := 1) (T_hi := 7 / 8)
    (by norm_num) chiM24Int_mul abs_chiM24Int_le_one
    (fun u v => by simpa using abs_sum_Ioc_of_level chiM24Int chiM24Level sum_Icc_chiM24_eq_level chiM24Level_bounds u v)
    (fun _ hm => charLSum_chiM24_ge hm)
    (fun _ hm => charTSum_chiM24_abs_le hm)
    (by norm_num) hx


end
end ExactFlickerTheorem.RiemannHypothesis.Research.LegendreMod24PrimitiveCharacterBounds
