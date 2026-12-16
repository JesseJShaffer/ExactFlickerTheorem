import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Peg Board #126 — Goormaghtigh's Conjecture: Runge `(5, 3)` Closure, Exact Minimum `31`, Base-2 Even Obstruction & Modular/Prime-Digit Laws

Upstream open target: `FormalConjectures/Wikipedia/Goormaghtigh.lean`
(Goormaghtigh's Conjecture, **OPEN**: are `31` and `8191` the only numbers with nontrivial
repunit representations of `≥ 3` digits in two distinct bases?).

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) formalization matching the exact
upstream definitions `repunit` and `IsGoormaghtighNumber`:

1. **Exact Repunit Algebra & Strict Bi-Monotonicity (`repunit_mul_pred_add_one`,
   `repunit_strictMono_digits`, `repunit_strictMono_base`, `goormaghtigh_base_lt_iff_digits_gt`)**:
   proves `(base - 1) * repunit base digits + 1 = base ^ digits`, strict monotonicity in both
   arguments, and anti-monotonicity `b₁ < b₂ ↔ d₂ < d₁` for any shared repunit.
2. **Certified Witnesses & Exact Minimum `31` (`isGoormaghtighNumber_31`,
   `isGoormaghtighNumber_8191`, `no_goormaghtigh_lt_31`)**:
   certifies `31` (`(2, 5)` and `(5, 3)`), `8191` (`(2, 13)` and `(90, 3)`), and proves
   `∀ N < 31, ¬ IsGoormaghtighNumber N`, establishing `31` as the exact minimum Goormaghtigh number.
3. **Runge-Squeeze Complete Closure for `(5, 3)` (`goormaghtigh_5_3_unique`)**:
   proves across all bases `x ≥ 2, y ≥ 2` that `repunit x 5 = repunit y 3 ↔ x = 2 ∧ y = 5`,
   squeezing `4 * repunit x 5 - 3` strictly between `(2x² + x)²` and `(2x² + x + 1)²` for `x ≥ 3`.
4. **Complete Closure for Base-2 Even Digits vs 3 Digits (`no_goormaghtigh_base2_even_vs_3`)**:
   proves `repunit 2 (2 * k) ≠ repunit y 3` for every `k ≥ 2` and `y ≥ 2` via
   `(2 ^ (k + 1) - (2 * y + 1)) * (2 ^ (k + 1) + (2 * y + 1)) = 7`.
5. **Divisibility & Power-Base Obstructions (`goormaghtigh_dvd_base_mod_sq`,
   `no_goormaghtigh_sq_dvd_base`, `no_goormaghtigh_pow_base`)**:
   proves `b₁ ∣ b₂ → b₂ % (b₁ ^ 2) = b₁`, ruling out `b₁ ^ 2 ∣ b₂` and all power-related bases
   `b₂ = b₁ ^ k` (`k ≥ 2`).
6. **Prime-Repunit Digit-Primality & Parity Obstructions (`repunit_dvd_of_dvd`,
   `repunit_prime_digits_prime`, `goormaghtigh_prime_digits_prime`,
   `no_goormaghtigh_even_base_odd_base_even_digits`)**:
   proves `a ∣ d → repunit b a ∣ repunit b d`, forcing both digit counts of any prime Goormaghtigh
   number to be odd primes, and banning even-base / odd-base-even-digit collisions.

**Status:** Full Goormaghtigh conjecture (`IsGoormaghtighNumber N → N = 31 ∨ N = 8191`) remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard126

open Nat Finset

/-! ## Section 1: Exact Upstream Definitions, Core Identities & Bi-Monotonicity -/

/-- Exact upstream repunit definition without division: `∑ i ∈ Finset.range digits, base ^ i`. -/
def repunit (base digits : ℕ) : ℕ :=
  ∑ i ∈ Finset.range digits, base ^ i

/-- Exact upstream predicate: `N` has `≥ 3`-digit repunit representations in two distinct bases `≥ 2`. -/
def IsGoormaghtighNumber (N : ℕ) : Prop :=
  ∃ base₁ base₂ digits₁ digits₂ : ℕ,
    2 ≤ base₁ ∧ 2 ≤ base₂ ∧ base₁ ≠ base₂ ∧
      3 ≤ digits₁ ∧ 3 ≤ digits₂ ∧
        repunit base₁ digits₁ = N ∧ repunit base₂ digits₂ = N

theorem repunit_zero (base : ℕ) : repunit base 0 = 0 := by simp [repunit]

theorem repunit_one (base : ℕ) : repunit base 1 = 1 := by simp [repunit]

theorem repunit_two (base : ℕ) : repunit base 2 = 1 + base := by
  simp [repunit, Finset.sum_range_succ]

theorem repunit_three (base : ℕ) : repunit base 3 = 1 + base + base ^ 2 := by
  simp [repunit, Finset.sum_range_succ, add_assoc]

theorem repunit_four (base : ℕ) : repunit base 4 = 1 + base + base ^ 2 + base ^ 3 := by
  simp [repunit, Finset.sum_range_succ, add_assoc]

theorem repunit_five (base : ℕ) : repunit base 5 = 1 + base + base ^ 2 + base ^ 3 + base ^ 4 := by
  simp [repunit, Finset.sum_range_succ, add_assoc]

theorem repunit_succ (base digits : ℕ) :
    repunit base (digits + 1) = repunit base digits + base ^ digits := by
  simp [repunit, Finset.sum_range_succ]

theorem repunit_succ_shift (base digits : ℕ) :
    repunit base (digits + 1) = 1 + base * repunit base digits := by
  induction digits with
  | zero => simp [repunit]
  | succ d ih =>
    calc repunit base (d + 1 + 1) = repunit base (d + 1) + base ^ (d + 1) := repunit_succ base (d + 1)
      _ = (1 + base * repunit base d) + base * base ^ d := by rw [ih, _root_.pow_succ']
      _ = 1 + base * (repunit base d + base ^ d) := by ring
      _ = 1 + base * repunit base (d + 1) := by rw [← repunit_succ]

/-- Fundamental geometric-series identity: `(base - 1) * repunit base digits + 1 = base ^ digits`. -/
theorem repunit_mul_pred_add_one {base : ℕ} (hb : 1 ≤ base) (digits : ℕ) :
    (base - 1) * repunit base digits + 1 = base ^ digits := by
  induction digits with
  | zero => simp [repunit]
  | succ d ih =>
    rw [repunit_succ, mul_add]
    have hstep : (base - 1) * base ^ d + base ^ d = base ^ (d + 1) := by
      calc (base - 1) * base ^ d + base ^ d = ((base - 1) + 1) * base ^ d := by ring
        _ = base * base ^ d := by rw [Nat.sub_add_cancel hb]
        _ = base ^ (d + 1) := (_root_.pow_succ' base d).symm
    linarith

theorem repunit_base_two (digits : ℕ) : repunit 2 digits = 2 ^ digits - 1 := by
  have h := repunit_mul_pred_add_one (base := 2) (by norm_num) digits
  norm_num at h
  linarith [Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 2) (n := digits))]

theorem repunit_strictMono_digits {base : ℕ} (hb : 1 ≤ base) {d₁ d₂ : ℕ} (hd : d₁ < d₂) :
    repunit base d₁ < repunit base d₂ := by
  induction hd with
  | refl =>
    rw [repunit_succ]
    exact Nat.lt_add_of_pos_right (pow_pos (by linarith) _)
  | step _ ih =>
    rw [repunit_succ]
    exact lt_trans ih (Nat.lt_add_of_pos_right (pow_pos (by linarith) _))

theorem repunit_strictMono_base {b₁ b₂ digits : ℕ} (hb : b₁ < b₂) (hd : 2 ≤ digits) :
    repunit b₁ digits < repunit b₂ digits := by
  obtain ⟨k, rfl⟩ : ∃ k, digits = k + 2 := ⟨digits - 2, by linarith [Nat.sub_add_cancel hd]⟩
  clear hd
  induction k with
  | zero => rw [repunit_two, repunit_two]; linarith
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, repunit_succ b₁ (k + 2), repunit_succ b₂ (k + 2)]
    have hpow : b₁ ^ (k + 2) ≤ b₂ ^ (k + 2) := Nat.pow_le_pow_left (le_of_lt hb) _
    linarith

/-- Anti-monotonicity: when two repunits coincide (`2 ≤ b₁, b₂`, `2 ≤ d₁, d₂`),
the strictly smaller base has strictly more digits. -/
theorem goormaghtigh_base_lt_iff_digits_gt {b₁ b₂ d₁ d₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (heq : repunit b₁ d₁ = repunit b₂ d₂) :
    b₁ < b₂ ↔ d₂ < d₁ := by
  constructor
  · intro hblt
    by_contra hnot
    have hle : d₁ ≤ d₂ := by linarith
    have h1 : repunit b₁ d₁ < repunit b₂ d₁ := repunit_strictMono_base hblt hd₁
    have h2 : repunit b₂ d₁ ≤ repunit b₂ d₂ := by
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (repunit_strictMono_digits (by linarith) hlt)
      · exact le_refl _
    linarith
  · intro hdlt
    by_contra hnot
    have hle : b₂ ≤ b₁ := by linarith
    have h1 : repunit b₂ d₂ < repunit b₂ d₁ := repunit_strictMono_digits (by linarith) hdlt
    have h2 : repunit b₂ d₁ ≤ repunit b₁ d₁ := by
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (repunit_strictMono_base hlt hd₁)
      · exact le_refl _
    linarith

/-! ## Section 2: Certified Witnesses & Exact Minimum Theorem (`∀ N < 31, ¬ IsGoormaghtighNumber N`) -/

/-- `31` is a Goormaghtigh number: `31 = (11111)_2 = (111)_5`. -/
theorem isGoormaghtighNumber_31 : IsGoormaghtighNumber 31 := by
  refine ⟨2, 5, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [repunit_five]; norm_num
  · rw [repunit_three]; norm_num

/-- `8191` is a Goormaghtigh number: `8191 = (1111111111111)_2 = (111)_{90}`. -/
theorem isGoormaghtighNumber_8191 : IsGoormaghtighNumber 8191 := by
  refine ⟨2, 90, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [repunit_base_two]; norm_num
  · rw [repunit_three]; norm_num

/-- Allowing two-digit repunits makes `13 = (111)_3 = (11)_{12}` a collision. -/
theorem repunit_two_digits_13 : repunit 3 3 = 13 ∧ repunit 12 2 = 13 := by
  rw [repunit_three, repunit_two]; norm_num

/-- **Exact Minimum Theorem:** no integer strictly below `31` is a Goormaghtigh number,
certifying `31` as the exact minimum Goormaghtigh number. -/
theorem no_goormaghtigh_lt_31 {N : ℕ} (hN : N < 31) : ¬ IsGoormaghtighNumber N := by
  rintro ⟨b₁, b₂, d₁, d₂, hb₁, hb₂, hne, hd₁, hd₂, h1, h2⟩
  -- WLOG assume `b₁ < b₂` by symmetry.
  suffices hord : ∀ a₁ a₂ e₁ e₂ : ℕ, 2 ≤ a₁ → a₁ < a₂ → 3 ≤ e₁ → 3 ≤ e₂ →
      repunit a₁ e₁ = N → repunit a₂ e₂ = N → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hord b₁ b₂ d₁ d₂ hb₁ hlt hd₁ hd₂ h1 h2
    · exact hord b₂ b₁ d₂ d₁ hb₂ hgt hd₂ hd₁ h2 h1
  intro a₁ a₂ e₁ e₂ ha₁ hlt he₁ he₂ heq1 heq2
  have he_gt : e₂ < e₁ :=
    (goormaghtigh_base_lt_iff_digits_gt ha₁ (by linarith) (by linarith) (by linarith) (heq1.trans heq2.symm)).mp hlt
  have he1_ge4 : 4 ≤ e₁ := by linarith
  -- If `a₁ ≥ 3`, then `N = repunit a₁ e₁ ≥ repunit 3 4 = 40 > 30`.
  have ha1_eq2 : a₁ = 2 := by
    by_contra hne2
    have ha1_ge3 : 3 ≤ a₁ := lt_of_le_of_ne ha₁ (Ne.symm hne2)
    have hge40 : repunit 3 4 ≤ repunit a₁ e₁ := by
      have hA : repunit 3 4 ≤ repunit a₁ 4 := by
        rcases lt_or_eq_of_le ha1_ge3 with hlt3 | rfl
        · exact le_of_lt (repunit_strictMono_base hlt3 (by norm_num))
        · exact le_refl _
      have hB : repunit a₁ 4 ≤ repunit a₁ e₁ := by
        rcases lt_or_eq_of_le he1_ge4 with hlt4 | rfl
        · exact le_of_lt (repunit_strictMono_digits (by linarith) hlt4)
        · exact le_refl _
      exact le_trans hA hB
    rw [repunit_four] at hge40; norm_num at hge40; linarith
  -- With `a₁ = 2` and `4 ≤ e₁`, `2 ^ e₁ - 1 < 31` forces `e₁ = 4`, so `N = 15`.
  subst ha1_eq2
  have he1_eq4 : e₁ = 4 := by
    by_contra hne4
    have he1_ge5 : 5 ≤ e₁ := lt_of_le_of_ne he1_ge4 (Ne.symm hne4)
    have hge31 : repunit 2 5 ≤ repunit 2 e₁ := by
      rcases lt_or_eq_of_le he1_ge5 with hlt5 | rfl
      · exact le_of_lt (repunit_strictMono_digits (by norm_num) hlt5)
      · exact le_refl _
    rw [repunit_five] at hge31; norm_num at hge31; linarith
  subst he1_eq4
  have hN15 : N = 15 := by rw [← heq1, repunit_four]; norm_num
  have he2_eq3 : e₂ = 3 := by linarith
  subst he2_eq3
  rw [repunit_three, hN15] at heq2
  have ha2_ge3 : 3 ≤ a₂ := by linarith
  have ha2_lt4 : a₂ < 4 := by
    by_contra hge4
    have : 4 ≤ a₂ := by linarith
    nlinarith
  have ha2_eq3 : a₂ = 3 := by linarith
  subst ha2_eq3; norm_num at heq2

/-! ## Section 3: Runge-Squeeze Complete Closure for `(5, 3)` & Base-2 Even Digits vs 3 Digits -/

/-- **Complete Closure of `(digits₁, digits₂) = (5, 3)` (Runge Squeeze):**
across ALL infinitely many bases `x ≥ 2, y ≥ 2`, `repunit x 5 = repunit y 3 ↔ x = 2 ∧ y = 5`
(so `N = 31` is the unique `(5, 3)` Goormaghtigh collision). -/
theorem goormaghtigh_5_3_unique {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    repunit x 5 = repunit y 3 ↔ x = 2 ∧ y = 5 := by
  constructor
  · intro heq
    rw [repunit_five, repunit_three] at heq
    have hsq : (2 * y + 1) ^ 2 = 4 * x ^ 4 + 4 * x ^ 3 + 4 * x ^ 2 + 4 * x + 1 := by
      calc (2 * y + 1) ^ 2 = 4 * (1 + y + y ^ 2) - 3 := by
            have : 3 ≤ 4 * (1 + y + y ^ 2) := by nlinarith
            linarith [Nat.sub_add_cancel this]
        _ = 4 * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) - 3 := by rw [← heq]
        _ = 4 * x ^ 4 + 4 * x ^ 3 + 4 * x ^ 2 + 4 * x + 1 := by
            have : 3 ≤ 4 * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) := by nlinarith
            linarith [Nat.sub_add_cancel this]
    -- For `x ≥ 3`, `(2x^2 + x)^2 < (2y + 1)^2 < (2x^2 + x + 1)^2` — strictly between consecutive squares!
    have hx_eq2 : x = 2 := by
      by_contra hne2
      have hx3 : 3 ≤ x := lt_of_le_of_ne hx (Ne.symm hne2)
      have hlo : (2 * x ^ 2 + x) ^ 2 < (2 * y + 1) ^ 2 := by
        rw [hsq]; nlinarith
      have hhi : (2 * y + 1) ^ 2 < (2 * x ^ 2 + x + 1) ^ 2 := by
        rw [hsq]
        have h2x : 2 * x < x ^ 2 := by nlinarith
        nlinarith
      have hlt1 : 2 * x ^ 2 + x < 2 * y + 1 := by nlinarith
      have hlt2 : 2 * y + 1 < 2 * x ^ 2 + x + 1 := by nlinarith
      linarith
    subst hx_eq2
    norm_num at hsq
    have hy5 : y = 5 := by nlinarith
    exact ⟨rfl, hy5⟩
  · rintro ⟨rfl, rfl⟩
    rw [repunit_five, repunit_three]; norm_num

/-- **Complete Closure for Base-2 Even Digits vs 3 Digits:**
for every `k ≥ 2` and every base `y ≥ 2`, `repunit 2 (2 * k) ≠ repunit y 3`. -/
theorem no_goormaghtigh_base2_even_vs_3 {k y : ℕ} (hk : 2 ≤ k) :
    repunit 2 (2 * k) ≠ repunit y 3 := by
  intro heq
  rw [repunit_base_two, repunit_three] at heq
  have hpow : 4 * (2 ^ (2 * k) - 1) + 4 = (2 ^ (k + 1)) ^ 2 := by
    have h1 : 1 ≤ 2 ^ (2 * k) := one_le_pow₀ (by norm_num)
    have h2 : (2 ^ (k + 1)) ^ 2 = 4 * 2 ^ (2 * k) := by
      rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add]; norm_num; ring
    linarith [Nat.sub_add_cancel h1]
  have hdiff : (2 ^ (k + 1)) ^ 2 = (2 * y + 1) ^ 2 + 7 := by
    have h4 : 4 * (1 + y + y ^ 2) + 4 = (2 * y + 1) ^ 2 + 7 := by ring
    linarith [heq]
  set A := 2 ^ (k + 1)
  set B := 2 * y + 1
  have hAB : B < A := by nlinarith
  have hfac : (A - B) * (A + B) = 7 := by
    have hsub := Nat.sub_add_cancel (le_of_lt hAB)
    have hmul : (A - B) * (A + B) + B ^ 2 = A ^ 2 := by
      calc (A - B) * (A + B) + B ^ 2 = (A - B) * (((A - B) + B) + B) + B ^ 2 := by rw [hsub]
        _ = ((A - B) + B) ^ 2 := by ring
        _ = A ^ 2 := by rw [hsub]
    linarith
  have hA_ge8 : 8 ≤ A := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by linarith))
  have hpos : 1 ≤ A - B := by
    have := Nat.sub_add_cancel (le_of_lt hAB); linarith
  have hsum_le : A + B ≤ 7 := by nlinarith
  linarith

/-! ## Section 4: Divisibility & Power-Base Obstructions (`b₁ ∣ b₂ → b₂ % b₁² = b₁`) -/

private lemma repunit_mod_base_sq {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) :
    repunit b d % (b ^ 2) = 1 + b := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by linarith [Nat.sub_add_cancel hd]⟩
  clear hd
  have hrem : repunit b (k + 2) % (b ^ 2) = (1 + b) % (b ^ 2) := by
    induction k with
    | zero => rw [repunit_two]
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by ring, repunit_succ, Nat.add_mod, ih]
      have hdvd : b ^ 2 ∣ b ^ (k + 2) := pow_dvd_pow b (by linarith)
      rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
  rw [hrem, Nat.mod_eq_of_lt (by nlinarith)]

private lemma repunit_mod_dvd_sq {a b d : ℕ} (hd : 2 ≤ d) (hab : a ∣ b) :
    repunit b d % (a ^ 2) = (1 + b) % (a ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by linarith [Nat.sub_add_cancel hd]⟩
  clear hd
  induction k with
  | zero => rw [repunit_two]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, repunit_succ, Nat.add_mod, ih]
    have hdvd : a ^ 2 ∣ b ^ (k + 2) := dvd_trans (pow_dvd_pow_of_dvd hab 2) (pow_dvd_pow b (by linarith))
    rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]

/-- **Divisibility Base Lock:** if `repunit b₁ d₁ = repunit b₂ d₂` (`2 ≤ b₁, b₂`, `2 ≤ d₁, d₂`)
and `b₁ ∣ b₂`, then `b₂ % (b₁ ^ 2) = b₁`. -/
theorem goormaghtigh_dvd_base_mod_sq {b₁ b₂ d₁ d₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hdvd : b₁ ∣ b₂) (heq : repunit b₁ d₁ = repunit b₂ d₂) :
    b₂ % (b₁ ^ 2) = b₁ := by
  have h1 := repunit_mod_base_sq hb₁ hd₁
  have h2 := repunit_mod_dvd_sq hd₂ hdvd
  rw [heq] at h1
  have hmod : (1 + b₂) % (b₁ ^ 2) = 1 + b₁ := h2.symm.trans h1
  have hlt1 : 1 + b₁ < b₁ ^ 2 := by nlinarith
  have hlt2 : b₂ % (b₁ ^ 2) < b₁ ^ 2 := Nat.mod_lt b₂ (by nlinarith)
  have hstep : (1 + b₂ % (b₁ ^ 2)) % (b₁ ^ 2) = 1 + b₁ := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod
  by_cases hwrap : 1 + b₂ % (b₁ ^ 2) < b₁ ^ 2
  · rw [Nat.mod_eq_of_lt hwrap] at hstep; linarith
  · have hwrap_eq : 1 + b₂ % (b₁ ^ 2) = b₁ ^ 2 := by linarith
    rw [hwrap_eq, Nat.mod_self] at hstep; linarith

/-- No two bases with `b₁ ^ 2 ∣ b₂` can share a nontrivial repunit (`d₁, d₂ ≥ 2`). -/
theorem no_goormaghtigh_sq_dvd_base {b₁ b₂ d₁ d₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hdvd : b₁ ^ 2 ∣ b₂) :
    repunit b₁ d₁ ≠ repunit b₂ d₂ := fun heq => by
  have hmod := goormaghtigh_dvd_base_mod_sq hb₁ hd₁ hd₂ (dvd_trans (dvd_pow_self b₁ (by norm_num)) hdvd) heq
  rw [Nat.mod_eq_zero_of_dvd hdvd] at hmod; linarith

/-- **Power-Base Exclusion:** no power-related bases `(b₁, b₁ ^ k)` (`k ≥ 2`) can ever share
a nontrivial repunit. -/
theorem no_goormaghtigh_pow_base {b₁ k d₁ d₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hk : 2 ≤ k) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    repunit b₁ d₁ ≠ repunit (b₁ ^ k) d₂ :=
  no_goormaghtigh_sq_dvd_base hb₁ hd₁ hd₂ (pow_dvd_pow b₁ hk)

/-! ## Section 5: Repunit Factorability, Prime-Digit Theorem & Parity Obstructions -/

/-- Exact nested repunit factorization: `repunit b (a * k) = repunit b a * repunit (b ^ a) k`. -/
theorem repunit_mul_digits (b a k : ℕ) :
    repunit b (a * k) = repunit b a * repunit (b ^ a) k := by
  induction k with
  | zero => simp [repunit]
  | succ k ih =>
    have hsplit : repunit b (a * (k + 1)) = repunit b (a * k) + b ^ (a * k) * repunit b a := by
      rw [show a * (k + 1) = a * k + a by ring]
      unfold repunit
      rw [Finset.sum_range_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]
    rw [hsplit, ih, repunit_succ, mul_add, pow_mul]; ring

theorem repunit_dvd_of_dvd {b a d : ℕ} (hdvd : a ∣ d) : repunit b a ∣ repunit b d := by
  obtain ⟨k, rfl⟩ := hdvd
  exact ⟨repunit (b ^ a) k, repunit_mul_digits b a k⟩

/-- **Prime-Repunit Digit-Primality Theorem:** if `repunit b d` is prime (`2 ≤ b`, `2 ≤ d`),
then the digit count `d` must itself be prime. -/
theorem repunit_prime_digits_prime {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hp : (repunit b d).Prime) : d.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨hd, fun a ha2 had hdvd => ?_⟩
  have hgt1 : 1 < repunit b a := by
    have := repunit_strictMono_digits (base := b) (by linarith) (show 1 < a by linarith)
    rw [repunit_one] at this; exact this
  have hlt_d : repunit b a < repunit b d := repunit_strictMono_digits (by linarith) had
  rcases hp.eq_one_or_self_of_dvd _ (repunit_dvd_of_dvd hdvd) with h1 | hself
  · linarith
  · linarith

/-- Every prime Goormaghtigh number (such as `31` and `8191`) has two distinct odd prime digit counts. -/
theorem goormaghtigh_prime_digits_prime {N : ℕ} (hN : IsGoormaghtighNumber N) (hP : N.Prime) :
    ∃ b₁ b₂ d₁ d₂ : ℕ, 2 ≤ b₁ ∧ b₁ < b₂ ∧ 3 ≤ d₂ ∧ d₂ < d₁ ∧
      d₁.Prime ∧ d₂.Prime ∧ Odd d₁ ∧ Odd d₂ ∧ repunit b₁ d₁ = N ∧ repunit b₂ d₂ = N := by
  obtain ⟨b₁, b₂, d₁, d₂, hb₁, hb₂, hne, hd₁, hd₂, h1, h2⟩ := hN
  have hprime : ∀ a e, 2 ≤ a → 3 ≤ e → repunit a e = N → e.Prime ∧ Odd e := fun a e ha he h => by
    have hep : e.Prime := repunit_prime_digits_prime ha (by linarith) (h ▸ hP)
    refine ⟨hep, (Nat.even_or_odd e).resolve_left fun hev => ?_⟩
    have h2 : e = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hep).mp (even_iff_two_dvd.mp hev) |>.symm
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdlt := (goormaghtigh_base_lt_iff_digits_gt hb₁ hb₂ (by linarith) (by linarith) (h1.trans h2.symm)).mp hlt
    have ⟨hp1, ho1⟩ := hprime b₁ d₁ hb₁ hd₁ h1
    have ⟨hp2, ho2⟩ := hprime b₂ d₂ hb₂ hd₂ h2
    exact ⟨b₁, b₂, d₁, d₂, hb₁, hlt, hd₂, hdlt, hp1, hp2, ho1, ho2, h1, h2⟩
  · have hdlt := (goormaghtigh_base_lt_iff_digits_gt hb₂ hb₁ (by linarith) (by linarith) (h2.trans h1.symm)).mp hgt
    have ⟨hp1, ho1⟩ := hprime b₁ d₁ hb₁ hd₁ h1
    have ⟨hp2, ho2⟩ := hprime b₂ d₂ hb₂ hd₂ h2
    exact ⟨b₂, b₁, d₂, d₁, hb₂, hgt, hd₁, hdlt, hp2, hp1, ho2, ho1, h2, h1⟩

/-- Every even-base repunit with `≥ 1` digit is odd. -/
theorem repunit_even_base_odd {b d : ℕ} (hb : Even b) (hd : 1 ≤ d) : Odd (repunit b d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by linarith [Nat.sub_add_cancel hd]⟩
  rw [repunit_succ_shift]
  obtain ⟨m, rfl⟩ := hb
  exact ⟨m * repunit (m + m) k, by ring⟩

/-- Every odd-base repunit has the same parity as its digit count. -/
theorem repunit_odd_base_mod_two {b : ℕ} (hb : Odd b) :
    ∀ d : ℕ, repunit b d % 2 = d % 2
  | 0 => by simp [repunit]
  | d + 1 => by
    rw [repunit_succ, Nat.add_mod, repunit_odd_base_mod_two hb d, Nat.pow_mod, Nat.odd_iff.mp hb, one_pow]
    norm_num

/-- **Parity Obstruction:** an even base (`≥ 1` digit) and an odd base with an even digit count
can never produce the same repunit. -/
theorem no_goormaghtigh_even_base_odd_base_even_digits {b₁ b₂ d₁ d₂ : ℕ}
    (hb₁ : Even b₁) (hd₁ : 1 ≤ d₁) (hb₂ : Odd b₂) (hd₂ : Even d₂) :
    repunit b₁ d₁ ≠ repunit b₂ d₂ := fun heq => by
  have h1 : repunit b₁ d₁ % 2 = 1 := Nat.odd_iff.mp (repunit_even_base_odd hb₁ hd₁)
  have h2 : repunit b₂ d₂ % 2 = 0 := by
    rw [repunit_odd_base_mod_two hb₂ d₂]; exact Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp hd₂)
  linarith [congrArg (· % 2) heq]

end ExactFlickerTheorem.Research.PegBoard126
