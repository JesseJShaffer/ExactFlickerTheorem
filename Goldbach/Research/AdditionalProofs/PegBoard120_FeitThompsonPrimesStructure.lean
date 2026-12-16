import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Peg Board #120 — Feit–Thompson Conjecture on Primes: Strict Inequality, Infinite Families & Reciprocity Obstructions

Upstream open target: `FormalConjectures/Wikipedia/FeitThompsonPrimeConjecture.lean`
(Feit–Thompson Conjecture on Primes, **OPEN**: for all distinct primes `p < q`,
`¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)`).

Pure discrete (`ℕ` / `ℤ` / `ZMod` / `legendreSym`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
formalization proving:

1. **Exact Geometric-Sum Representation (`feitThompson_lhs_eq_sum`, `feitThompson_rhs_eq_sum`)**:
   `(q ^ p - 1) / (q - 1) = ∑ i ∈ range p, q ^ i` and
   `(p ^ q - 1) / (p - 1) = ∑ j ∈ range q, p ^ j` for all `p, q ≥ 2`, with exact oddness
   for every odd prime exponent.
2. **Pure-`ℕ` Strict Inequality & Full Reverse Impossibility (`feit_thompson_lt`, `feit_thompson_reverse_not_dvd`)**:
   using a pure-`ℕ` binomial bound `(q + 1) ^ p < 3 * q ^ p` (`1 ≤ p ≤ q`), proves `q ^ p < p ^ q`
   for all `3 ≤ p < q`, hence `(q ^ p - 1) / (q - 1) < (p ^ q - 1) / (p - 1)` and unconditionally
   `¬ (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)` for ALL primes `p < q`.
3. **Complete Infinite-Family Closures (`feit_thompson_p_eq_two`, `feit_thompson_of_q_modEq_one`)**:
   unconditionally closes the conjecture for `p = 2` (all odd primes `q`) and for every prime pair
   `p < q` with `q ≡ 1 (mod p)`.
4. **Master Prime-Factor Congruence (`feit_thompson_prime_factor_modEq_one`, `feit_thompson_lhs_modEq_one`)**:
   for any hypothetical counterexample `p < q`, EVERY prime divisor `r ∣ (q ^ p - 1) / (q - 1)`
   satisfies `2 * p * q ∣ r - 1` (hence `2 * p * q + 1 ≤ r`), forcing
   `(q ^ p - 1) / (q - 1) ≡ 1 (mod 2 * p * q)`.
5. **Quadratic Reciprocity Obstruction & `p = 3` 75%-Density Closure
   (`feit_thompson_legendre_eq_one`, `feit_thompson_p_eq_three_structure`, `feit_thompson_p_eq_three_of_mod12_ne_eleven`)**:
   for every prime factor `r ∣ (q ^ p - 1) / (q - 1)` in a counterexample, `legendreSym r p = 1`;
   at `p = 3`, this forces `q ^ 2 + q + 1` to be prime and `q % 12 = 11`, unconditionally closing
   the `p = 3` case for all primes `q ≡ 1, 5, 7 (mod 12)`.

**Status:** The global Feit–Thompson conjecture on primes (`feit_thompson_primes`) remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard120

open Finset

/-! ## Section 1: Exact Upstream Terms, Geometric Sums & Parity -/

/-- Exact upstream left-hand side `(q ^ p - 1) / (q - 1)`. -/
def feitThompsonLHS (p q : ℕ) : ℕ := (q ^ p - 1) / (q - 1)

/-- Exact upstream right-hand side `(p ^ q - 1) / (p - 1)`. -/
def feitThompsonRHS (p q : ℕ) : ℕ := (p ^ q - 1) / (p - 1)

/-- Pure-`ℕ` finite geometric series identity `(∑ i < n, a ^ i) * (a - 1) = a ^ n - 1`. -/
theorem geom_sum_mul_pred (a n : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ range n, a ^ i) * (a - 1) = a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_mul, ih]
    have hpow : 1 ≤ a ^ k := one_le_pow₀ ha
    have hmul : a ^ k * (a - 1) = a ^ (k + 1) - a ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]
    rw [hmul]
    have hle : a ^ k ≤ a ^ (k + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by linarith)
    have h1 := Nat.sub_add_cancel hpow
    have h2 := Nat.sub_add_cancel hle
    have h3 : 1 ≤ a ^ (k + 1) := le_trans hpow hle
    have h4 := Nat.sub_add_cancel h3
    linarith

/-- Exact geometric-sum form of `feitThompsonLHS`. -/
theorem feitThompson_lhs_eq_sum {p q : ℕ} (hq : 2 ≤ q) :
    feitThompsonLHS p q = ∑ i ∈ range p, q ^ i := by
  unfold feitThompsonLHS
  rw [← geom_sum_mul_pred q p (by linarith)]
  exact Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (by linarith : 1 < q))

/-- Exact geometric-sum form of `feitThompsonRHS`. -/
theorem feitThompson_rhs_eq_sum {p q : ℕ} (hp : 2 ≤ p) :
    feitThompsonRHS p q = ∑ j ∈ range q, p ^ j := by
  unfold feitThompsonRHS
  rw [← geom_sum_mul_pred p q (by linarith)]
  exact Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (by linarith : 1 < p))

theorem feitThompson_lhs_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    0 < feitThompsonLHS p q := by
  rw [feitThompson_lhs_eq_sum hq]
  have hmem : (0 : ℕ) ∈ range p := mem_range.mpr hp
  have hle : q ^ 0 ≤ ∑ i ∈ range p, q ^ i :=
    single_le_sum (fun _ _ => Nat.zero_le _) hmem
  simpa using Nat.lt_of_lt_of_le (by norm_num) hle

private lemma geom_sum_mod_eq_one (a n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, a ^ i) % a = 1 % a := by
  rcases n with _ | m
  · linarith
  · rw [sum_range_succ']
    have hmul : ∑ k ∈ range m, a ^ (k + 1) = a * ∑ k ∈ range m, a ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ']
    rw [hmul, pow_zero, add_comm, Nat.add_mul_mod_self_left]

/-- For every `p ≥ 1` and `q ≥ 2`, `feitThompsonLHS p q % q = 1`. -/
theorem feitThompson_lhs_mod_q {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    feitThompsonLHS p q % q = 1 := by
  rw [feitThompson_lhs_eq_sum hq, geom_sum_mod_eq_one q p hp, Nat.mod_eq_of_lt (by linarith)]

/-- For every `p ≥ 2` and `q ≥ 1`, `feitThompsonRHS p q % p = 1`. -/
theorem feitThompson_rhs_mod_p {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    feitThompsonRHS p q % p = 1 := by
  rw [feitThompson_rhs_eq_sum hp, geom_sum_mod_eq_one p q hq, Nat.mod_eq_of_lt (by linarith)]

private lemma geom_sum_odd_of_odd_len (a n : ℕ) (hn : n % 2 = 1) :
    (∑ i ∈ range n, a ^ i) % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · rcases n with _ | m
    · norm_num at hn
    · rw [sum_range_succ']
      have heven : 2 ∣ ∑ k ∈ range m, a ^ (k + 1) := by
        obtain ⟨a1, rfl⟩ := Nat.dvd_of_mod_eq_zero ha0
        refine Finset.dvd_sum fun k _ => ?_
        rw [pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right 2 a1) _
      obtain ⟨t, ht⟩ := heven
      rw [ht, pow_zero, Nat.mul_add_mod]; norm_num
  · have hmod : ∀ m : ℕ, (∑ i ∈ range m, a ^ i) % 2 = m % 2 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, ha1, one_pow, ← Nat.add_mod]
    rw [hmod n, hn]

/-- For every odd prime `p` and `q ≥ 2`, `feitThompsonLHS p q` is odd. -/
theorem feitThompson_lhs_odd {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : 2 ≤ q) :
    feitThompsonLHS p q % 2 = 1 := by
  rw [feitThompson_lhs_eq_sum hq]
  have hodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    · exact h1
  exact geom_sum_odd_of_odd_len q p hodd

/-- For every `p ≥ 2` and odd prime `q`, `feitThompsonRHS p q` is odd. -/
theorem feitThompson_rhs_odd {p q : ℕ} (hp : 2 ≤ p) (hq : q.Prime) (hq2 : q ≠ 2) :
    feitThompsonRHS p q % 2 = 1 := by
  rw [feitThompson_rhs_eq_sum hp]
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso
      exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    · exact h1
  exact geom_sum_odd_of_odd_len p q hodd

/-! ## Section 2: Pure-`ℕ` Strict Inequality (`LHS < RHS`) & Full Reverse Impossibility -/

private lemma two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ Nat.factorial k
  | 0, hk => absurd hk (by norm_num)
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by linarith)
    have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hfac : Nat.factorial (k + 2) = (k + 2) * Nat.factorial (k + 1) :=
      Nat.factorial_succ (k + 1)
    change 2 ^ (k + 1) ≤ Nat.factorial (k + 2)
    rw [hstep, hfac]
    have h2 : 2 ≤ k + 2 := by linarith
    exact Nat.mul_le_mul h2 ih

private lemma sum_two_pow_succ (p : ℕ) :
    ∑ k ∈ range p, 2 ^ (k + 1) + 2 = 2 ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; ring
    linarith

/-- Pure-`ℕ` binomial bound: `(q + 1) ^ p < 3 * q ^ p` for all `1 ≤ p ≤ q`. -/
private lemma add_one_pow_lt_three_mul_pow {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (q + 1) ^ p < 3 * q ^ p := by
  have h2p_pos : 0 < 2 ^ p := pow_pos (by norm_num) p
  have hterm : ∀ k ∈ range p,
      2 ^ p * (q ^ (p - (k + 1)) * (p.choose (k + 1))) ≤ 2 ^ (p - k) * q ^ p := by
    intro k hk
    have hk_lt : k < p := mem_range.mp hk
    have hfac_choose : (k + 1).factorial * p.choose (k + 1) ≤ q ^ (k + 1) := by
      calc (k + 1).factorial * p.choose (k + 1)
          = p.descFactorial (k + 1) := (Nat.descFactorial_eq_factorial_mul_choose p (k + 1)).symm
        _ ≤ p ^ (k + 1) := Nat.descFactorial_le_pow p (k + 1)
        _ ≤ q ^ (k + 1) := Nat.pow_le_pow_left hpq (k + 1)
    have h2k : 2 ^ k ≤ (k + 1).factorial := by
      simpa using two_pow_pred_le_factorial (k + 1) (by linarith)
    have hchoose_bd : 2 ^ k * p.choose (k + 1) ≤ q ^ (k + 1) :=
      le_trans (Nat.mul_le_mul_right _ h2k) hfac_choose
    have hsplit2 : 2 ^ p = 2 ^ (p - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_lt)]
    have hsplitq : q ^ p = q ^ (p - (k + 1)) * q ^ (k + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hk_lt)]
    calc 2 ^ p * (q ^ (p - (k + 1)) * p.choose (k + 1))
        = 2 ^ (p - k) * (q ^ (p - (k + 1)) * (2 ^ k * p.choose (k + 1))) := by rw [hsplit2]; ring
      _ ≤ 2 ^ (p - k) * (q ^ (p - (k + 1)) * q ^ (k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose_bd)
      _ = 2 ^ (p - k) * q ^ p := by rw [← hsplitq]
  have hbinom : (q + 1) ^ p = q ^ p + ∑ k ∈ range p, q ^ (p - (k + 1)) * p.choose (k + 1) := by
    rw [add_comm, add_pow, sum_range_succ']
    simp only [one_pow, one_mul, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_id, mul_one, add_comm]
  have hsum_bd :
      2 ^ p * (q + 1) ^ p ≤ (2 ^ p + ∑ k ∈ range p, 2 ^ (p - k)) * q ^ p := by
    rw [hbinom, mul_add, mul_sum, add_mul, sum_mul]
    exact Nat.add_le_add_left (Finset.sum_le_sum hterm) _
  have hrev : ∑ k ∈ range p, 2 ^ (p - k) = ∑ j ∈ range p, 2 ^ (j + 1) := by
    refine Finset.sum_bij (fun k _ => p - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk_lt := mem_range.mp hk
      exact mem_range.mpr (by
        have h1 : p - 1 - k ≤ p - 1 := Nat.sub_le _ _
        have h2 : p - 1 < p := Nat.sub_lt hp (by norm_num)
        exact lt_of_le_of_lt h1 h2)
    · intro a ha b hb hab
      have ha' : a ≤ p - 1 := Nat.le_sub_one_of_lt (mem_range.mp ha)
      have hb' : b ≤ p - 1 := Nat.le_sub_one_of_lt (mem_range.mp hb)
      have h1 := Nat.sub_add_cancel ha'
      have h2 := Nat.sub_add_cancel hb'
      linarith
    · intro j hj
      have hj_lt := mem_range.mp hj
      have hj' : j ≤ p - 1 := Nat.le_sub_one_of_lt hj_lt
      refine ⟨p - 1 - j, mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp (by norm_num))), ?_⟩
      have h1 := Nat.sub_add_cancel hj'
      have h2 : p - 1 - j ≤ p - 1 := Nat.sub_le _ _
      have h3 := Nat.sub_add_cancel h2
      linarith
    · intro k hk
      have hk_lt := mem_range.mp hk
      have hk' : k ≤ p - 1 := Nat.le_sub_one_of_lt hk_lt
      have h1 := Nat.sub_add_cancel hk'
      have h2 := Nat.sub_add_cancel (le_of_lt hk_lt)
      have h3 := Nat.sub_add_cancel hp
      congr 1; linarith
  have hcoeff : 2 ^ p + ∑ k ∈ range p, 2 ^ (p - k) < 3 * 2 ^ p := by
    rw [hrev]
    have hs := sum_two_pow_succ p
    have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
    linarith
  have hqp_pos : 0 < q ^ p := pow_pos (by linarith) p
  have hstrict : 2 ^ p * (q + 1) ^ p < 2 ^ p * (3 * q ^ p) := by
    calc 2 ^ p * (q + 1) ^ p
        ≤ (2 ^ p + ∑ k ∈ range p, 2 ^ (p - k)) * q ^ p := hsum_bd
      _ < (3 * 2 ^ p) * q ^ p := Nat.mul_lt_mul_of_pos_right hcoeff hqp_pos
      _ = 2 ^ p * (3 * q ^ p) := by ring
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- Pure-`ℕ` exponential inequality: `q ^ p < p ^ q` for all integers `3 ≤ p < q`. -/
theorem pow_lt_pow_of_three_le {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) : q ^ p < p ^ q := by
  induction q with
  | zero => linarith
  | succ m ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hpq) with hlt | rfl
    · calc (m + 1) ^ p
          < 3 * m ^ p := add_one_pow_lt_three_mul_pow (by linarith) (le_of_lt hlt)
        _ ≤ p * m ^ p := Nat.mul_le_mul_right _ hp
        _ < p * p ^ m := Nat.mul_lt_mul_of_pos_left (ih hlt) (by linarith)
        _ = p ^ (m + 1) := by rw [pow_succ']
    · calc (p + 1) ^ p
          < 3 * p ^ p := add_one_pow_lt_three_mul_pow (by linarith) (le_refl p)
        _ ≤ p * p ^ p := Nat.mul_le_mul_right _ hp
        _ = p ^ (p + 1) := by rw [pow_succ']

/-- **Strict Inequality Theorem (`LHS < RHS`):**
For ALL primes `p < q`, `(q ^ p - 1) / (q - 1) < (p ^ q - 1) / (p - 1)`. -/
theorem feit_thompson_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    feitThompsonLHS p q < feitThompsonRHS p q := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [feitThompson_lhs_eq_sum hq.two_le, feitThompson_rhs_eq_sum (le_refl 2)]
    have hlhs : ∑ i ∈ range 2, q ^ i = 1 + q := by
      rw [sum_range_succ, sum_range_succ, sum_range_zero]; simp
    have hrhs : ∑ j ∈ range q, 2 ^ j = 2 ^ q - 1 := by
      have h := geom_sum_mul_pred 2 q (by norm_num)
      simpa using h
    rw [hlhs, hrhs]
    have hq3 : 3 ≤ q := by
      have : 2 < q := hpq
      linarith
    have h2q : ∀ n : ℕ, 3 ≤ n → n + 2 < 2 ^ n := by
      intro n hn
      induction n with
      | zero => linarith
      | succ k ih =>
        rcases lt_or_eq_of_le hn with hlt | heq
        · have hk3 : 3 ≤ k := Nat.le_of_lt_succ hlt
          have h1 := ih hk3
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          linarith
        · have hk2 : k = 2 := by linarith
          subst hk2; norm_num
    have h1 := h2q q hq3
    have h2 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
    have h3 := Nat.sub_add_cancel h2
    linarith
  · have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      rcases lt_or_eq_of_le h2 with hlt | heq
      · exact hlt
      · exact absurd heq.symm hp2
    have hpow := pow_lt_pow_of_three_le hp3 hpq
    have hlhs_mul : feitThompsonLHS p q * (q - 1) = q ^ p - 1 := by
      rw [feitThompson_lhs_eq_sum hq.two_le, geom_sum_mul_pred q p (by linarith [hq.two_le])]
    have hrhs_mul : feitThompsonRHS p q * (p - 1) = p ^ q - 1 := by
      rw [feitThompson_rhs_eq_sum hp.two_le, geom_sum_mul_pred p q (by linarith [hp.two_le])]
    have hp1_le : p - 1 ≤ q - 1 := Nat.sub_le_sub_right (le_of_lt hpq) 1
    have hqp_ge1 : 1 ≤ q ^ p := one_le_pow₀ (by linarith [hq.two_le])
    have hpq_ge1 : 1 ≤ p ^ q := one_le_pow₀ (by linarith [hp.two_le])
    have hsub_lt : q ^ p - 1 < p ^ q - 1 := by
      have h1 := Nat.sub_add_cancel hqp_ge1
      have h2 := Nat.sub_add_cancel hpq_ge1
      linarith
    have hcross : feitThompsonLHS p q * (p - 1) < feitThompsonRHS p q * (p - 1) := by
      calc feitThompsonLHS p q * (p - 1)
          ≤ feitThompsonLHS p q * (q - 1) := Nat.mul_le_mul_left _ hp1_le
        _ = q ^ p - 1 := hlhs_mul
        _ < p ^ q - 1 := hsub_lt
        _ = feitThompsonRHS p q * (p - 1) := hrhs_mul.symm
    exact Nat.lt_of_mul_lt_mul_right hcross

/-- **Full Reverse Impossibility:**
For ALL primes `p < q`, `¬ (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)`. -/
theorem feit_thompson_reverse_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ¬ feitThompsonRHS p q ∣ feitThompsonLHS p q := by
  intro hdvd
  have hle := Nat.le_of_dvd (feitThompson_lhs_pos hp.pos hq.two_le) hdvd
  exact absurd (feit_thompson_lt hp hq hpq) (not_lt.mpr hle)

/-! ## Section 3: Complete Infinite-Family Closures (`p = 2` & ALL `q ≡ 1 (mod p)`) -/

/-- **Complete Closure for `p = 2`:**
For every odd prime `q > 2`, `¬ (q ^ 2 - 1) / (q - 1) ∣ (2 ^ q - 1) / (2 - 1)`. -/
theorem feit_thompson_p_eq_two {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    ¬ feitThompsonLHS 2 q ∣ feitThompsonRHS 2 q := by
  intro hdvd
  have hlhs : feitThompsonLHS 2 q = 1 + q := by
    rw [feitThompson_lhs_eq_sum hq.two_le, sum_range_succ, sum_range_succ, sum_range_zero]; simp
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso
      have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)
      linarith
    · exact h1
  have h2_lhs : 2 ∣ feitThompsonLHS 2 q := by
    rw [hlhs]
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hq_odd])
  have h2_rhs : 2 ∣ feitThompsonRHS 2 q := dvd_trans h2_lhs hdvd
  have hrhs_odd := feitThompson_rhs_odd (le_refl 2) hq (by linarith)
  have hmod0 : feitThompsonRHS 2 q % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_rhs
  linarith

/-- **Complete Closure for ALL `q ≡ 1 (mod p)`:**
For all primes `p < q` with `q % p = 1`, `¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)`. -/
theorem feit_thompson_of_q_modEq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq1 : q % p = 1) : ¬ feitThompsonLHS p q ∣ feitThompsonRHS p q := by
  intro hdvd
  have hp_lhs : p ∣ feitThompsonLHS p q := by
    rw [feitThompson_lhs_eq_sum hq.two_le]
    have hmod : ∀ m : ℕ, (∑ i ∈ range m, q ^ i) % p = m % p := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hq1, one_pow, ← Nat.add_mod]
    exact Nat.dvd_of_mod_eq_zero (by rw [hmod p, Nat.mod_self])
  have hp_rhs : p ∣ feitThompsonRHS p q := dvd_trans hp_lhs hdvd
  have hmod1 := feitThompson_rhs_mod_p hp.two_le hq.pos
  have hmod0 := Nat.mod_eq_zero_of_dvd hp_rhs
  linarith

/-! ## Section 4: Master Prime-Factor Congruence (`2 * p * q ∣ r - 1`) & Quadratic Reciprocity -/

private lemma mod_eq_one_of_prime_factors_mod_eq_one (M : ℕ) :
    ∀ n : ℕ, 0 < n → (∀ r : ℕ, r.Prime → r ∣ n → r % M = 1) → n % M = 1 % M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hfac
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · set r := n.minFac
      have hr : r.Prime := Nat.minFac_prime hn1
      have hrdvd : r ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm⟩ := hrdvd
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by linarith
        subst this; linarith
      have hm_lt : m < n := by
        have hr2 := hr.two_le
        nlinarith
      have hm_fac : ∀ s : ℕ, s.Prime → s ∣ m → s % M = 1 :=
        fun s hs hsm => hfac s hs (hm ▸ dvd_mul_of_dvd_right hsm r)
      have hrm : r % M = 1 := hfac r hr ⟨m, hm⟩
      have hmm := ih m hm_lt hm_pos hm_fac
      rw [hm, Nat.mul_mod, hrm, hmm, one_mul, Nat.mod_mod]

/-- **Master Prime-Factor Congruence Theorem:**
If `p < q` are primes with `feitThompsonLHS p q ∣ feitThompsonRHS p q`, then EVERY prime factor
`r` of `feitThompsonLHS p q` satisfies `2 * p * q ∣ r - 1` (hence `2 * p * q + 1 ≤ r`). -/
theorem feit_thompson_prime_factor_modEq_one {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hdiv : feitThompsonLHS p q ∣ feitThompsonRHS p q)
    (hr : r.Prime) (hrA : r ∣ feitThompsonLHS p q) :
    2 * p * q ∣ r - 1 ∧ 2 * p * q + 1 ≤ r := by
  have : Fact r.Prime := ⟨hr⟩
  have hp2 : p ≠ 2 := fun h2 => by
    subst h2; exact feit_thompson_p_eq_two hq hpq hdiv
  have hq2 : q ≠ 2 := by linarith [hp.two_le]
  have hrB : r ∣ feitThompsonRHS p q := dvd_trans hrA hdiv
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    have hodd := feitThompson_lhs_odd hp hp2 hq.two_le
    have h0 := Nat.mod_eq_zero_of_dvd hrA
    linarith
  have hrp : r ≠ p := by
    intro heq; subst heq
    have h1 := feitThompson_rhs_mod_p hp.two_le hq.pos
    have h0 := Nat.mod_eq_zero_of_dvd hrB
    linarith
  have hrq : r ≠ q := by
    intro heq; subst heq
    have h1 := feitThompson_lhs_mod_q hp.pos hq.two_le
    have h0 := Nat.mod_eq_zero_of_dvd hrA
    linarith
  -- `2 ∣ r - 1`
  have h2_dvd : 2 ∣ r - 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · exfalso
      exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    · have hsub := Nat.sub_add_cancel hr.pos
      have : (r - 1) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (r - 1) with ha | hb
        · exact ha
        · have hmod := congrArg (· % 2) hsub
          rw [Nat.add_mod, hb, h1] at hmod; norm_num at hmod
      exact Nat.dvd_of_mod_eq_zero this
  -- `p ∣ r - 1` via multiplicative order of `q` in `ZMod r`
  have hq_pow : (q : ZMod r) ^ p = 1 := by
    have hmul : feitThompsonLHS p q * (q - 1) = q ^ p - 1 := by
      rw [feitThompson_lhs_eq_sum hq.two_le, geom_sum_mul_pred q p (by linarith [hq.two_le])]
    have hrdvd_pow : r ∣ q ^ p - 1 := hmul ▸ dvd_mul_of_dvd_left hrA (q - 1)
    have h0 : ((q ^ p - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrdvd_pow
    have h1 : 1 ≤ q ^ p := one_le_pow₀ (by linarith [hq.two_le])
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hq_ne_one : (q : ZMod r) ≠ 1 := by
    intro hq1
    have hsum0 : ((feitThompsonLHS p q : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hrA
    rw [feitThompson_lhs_eq_sum hq.two_le, Nat.cast_sum] at hsum0
    have hp0 : (p : ZMod r) = 0 := by
      simpa only [Nat.cast_pow, hq1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using hsum0
    have hrdp : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp hp0
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrdp)
  have hq_ne_zero : (q : ZMod r) ≠ 0 := by
    intro h0
    exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp ((ZMod.natCast_eq_zero_iff q r).mp h0))
  have hord_q : orderOf (q : ZMod r) = p := by
    have hd := orderOf_dvd_of_pow_eq_one hq_pow
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hq_ne_one
    · exact hp_eq
  have hp_dvd : p ∣ r - 1 := by
    rw [← hord_q]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq_ne_zero)
  -- Since `p ∣ r - 1` and `r - 1 > 0`, we have `p < r`!
  have hp_lt_r : p < r := by
    have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
    have hle : p ≤ r - 1 := Nat.le_of_dvd hr1_pos hp_dvd
    have hsub := Nat.sub_add_cancel hr.pos
    linarith
  -- `q ∣ r - 1` via multiplicative order of `p` in `ZMod r`
  have hp_pow : (p : ZMod r) ^ q = 1 := by
    have hmul : feitThompsonRHS p q * (p - 1) = p ^ q - 1 := by
      rw [feitThompson_rhs_eq_sum hp.two_le, geom_sum_mul_pred p q (by linarith [hp.two_le])]
    have hrdvd_pow : r ∣ p ^ q - 1 := hmul ▸ dvd_mul_of_dvd_left hrB (p - 1)
    have h0 : ((p ^ q - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrdvd_pow
    have h1 : 1 ≤ p ^ q := one_le_pow₀ (by linarith [hp.two_le])
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hp_ne_one : (p : ZMod r) ≠ 1 := by
    intro hp1
    have h0 : ((p - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hp.pos, Nat.cast_one, hp1, sub_self]
    have hrdvd : r ∣ p - 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hle : r ≤ p - 1 := Nat.le_of_dvd hp1_pos hrdvd
    have hsub := Nat.sub_add_cancel hp.pos
    linarith
  have hp_ne_zero : (p : ZMod r) ≠ 0 := by
    intro h0
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff p r).mp h0))
  have hord_p : orderOf (p : ZMod r) = q := by
    have hd := orderOf_dvd_of_pow_eq_one hp_pow
    rcases hq.eq_one_or_self_of_dvd _ hd with h1 | hq_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hp_ne_one
    · exact hq_eq
  have hq_dvd : q ∣ r - 1 := by
    rw [← hord_p]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp_ne_zero)
  -- Pairwise coprimality of `2`, `p`, `q` yields `2 * p * q ∣ r - 1`
  have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hcoppq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
  have h2p : 2 * p ∣ r - 1 := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have h2pq : 2 * p * q ∣ r - 1 := (hcop2q.mul_left hcoppq).mul_dvd_of_dvd_of_dvd h2p hq_dvd
  have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
  have hle : 2 * p * q ≤ r - 1 := Nat.le_of_dvd hr1_pos h2pq
  have hsub := Nat.sub_add_cancel hr.pos
  exact ⟨h2pq, by linarith⟩

/-- **Global Congruence on `LHS`:**
In any counterexample `p < q`, `feitThompsonLHS p q % (2 * p * q) = 1`. -/
theorem feit_thompson_lhs_modEq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hdiv : feitThompsonLHS p q ∣ feitThompsonRHS p q) :
    feitThompsonLHS p q % (2 * p * q) = 1 := by
  have hM : 2 ≤ 2 * p * q := by nlinarith [hp.two_le, hq.two_le]
  have hfac : ∀ r : ℕ, r.Prime → r ∣ feitThompsonLHS p q → r % (2 * p * q) = 1 := by
    intro r hr hrA
    obtain ⟨hdvd, _⟩ := feit_thompson_prime_factor_modEq_one hp hq hpq hdiv hr hrA
    obtain ⟨t, ht⟩ := hdvd
    have hsub := Nat.sub_add_cancel hr.pos
    have hr_eq : r = 2 * p * q * t + 1 := by linarith
    rw [hr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by linarith)]
  have h := mod_eq_one_of_prime_factors_mod_eq_one (2 * p * q)
    (feitThompsonLHS p q) (feitThompson_lhs_pos hp.pos hq.two_le) hfac
  simpa only [Nat.mod_eq_of_lt (by linarith : 1 < 2 * p * q)] using h

/-- **Quadratic Reciprocity Obstruction (`legendreSym r p = 1`):**
For every prime factor `r` of `feitThompsonLHS p q` in a counterexample `p < q`,
`p` is a nonzero quadratic residue modulo `r`, i.e., `legendreSym r p = 1`. -/
theorem feit_thompson_legendre_eq_one {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hdiv : feitThompsonLHS p q ∣ feitThompsonRHS p q)
    (hr : r.Prime) (hrA : r ∣ feitThompsonLHS p q) :
    haveI : Fact r.Prime := ⟨hr⟩
    legendreSym r (p : ℤ) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hrB : r ∣ feitThompsonRHS p q := dvd_trans hrA hdiv
  have hrp : r ≠ p := by
    intro heq; subst heq
    have h1 := feitThompson_rhs_mod_p hp.two_le hq.pos
    have h0 := Nat.mod_eq_zero_of_dvd hrB
    linarith
  have hq2 : q ≠ 2 := by linarith [hp.two_le]
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso
      exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    · exact h1
  have hp_pow : (p : ZMod r) ^ q = 1 := by
    have hmul : feitThompsonRHS p q * (p - 1) = p ^ q - 1 := by
      rw [feitThompson_rhs_eq_sum hp.two_le, geom_sum_mul_pred p q (by linarith [hp.two_le])]
    have hrdvd_pow : r ∣ p ^ q - 1 := hmul ▸ dvd_mul_of_dvd_left hrB (p - 1)
    have h0 : ((p ^ q - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrdvd_pow
    have h1 : 1 ≤ p ^ q := one_le_pow₀ (by linarith [hp.two_le])
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hp_ne_zero : ((p : ℤ) : ZMod r) ≠ 0 := by
    rw [Int.cast_natCast]
    intro h0
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff p r).mp h0))
  have hsq : IsSquare ((p : ℤ) : ZMod r) := by
    rw [Int.cast_natCast]
    set k := q / 2
    have hq_eq : q = 2 * k + 1 := by
      have := Nat.div_add_mod q 2; dsimp only [k]; linarith
    refine ⟨(p : ZMod r) ^ (k + 1), ?_⟩
    calc (p : ZMod r)
        = (p : ZMod r) * 1 := (mul_one _).symm
      _ = (p : ZMod r) * (p : ZMod r) ^ q := by rw [hp_pow]
      _ = (p : ZMod r) ^ (q + 1) := by rw [pow_succ']
      _ = (p : ZMod r) ^ ((k + 1) + (k + 1)) := by rw [hq_eq]; congr 1; ring
      _ = (p : ZMod r) ^ (k + 1) * (p : ZMod r) ^ (k + 1) := by rw [pow_add]
  exact (legendreSym.eq_one_iff r hp_ne_zero).mpr hsq

/-! ## Section 5: `p = 3` Structural Theorem & 75%-Density Closure (`q % 12 = 11`) -/

/-- **Exact `p = 3` Structural Obstruction Theorem:**
If `p = 3 < q` (prime) were a Feit–Thompson counterexample, then `q ^ 2 + q + 1` MUST BE PRIME
and `q % 12 = 11`. -/
theorem feit_thompson_p_eq_three_structure {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hdiv : feitThompsonLHS 3 q ∣ feitThompsonRHS 3 q) :
    (q ^ 2 + q + 1).Prime ∧ q % 12 = 11 := by
  have hlhs : feitThompsonLHS 3 q = q ^ 2 + q + 1 := by
    rw [feitThompson_lhs_eq_sum hq.two_le, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero]
    ring
  set r := q ^ 2 + q + 1
  have hr_ge2 : 2 ≤ r := by dsimp only [r]; nlinarith [hq.two_le]
  -- Step 1: Every prime divisor `s ∣ r` satisfies `6 * q + 1 ≤ s`, forcing `r` prime!
  have hr_prime : r.Prime := by
    set s := r.minFac
    have hs : s.Prime := Nat.minFac_prime (by linarith)
    have hsr : s ∣ r := Nat.minFac_dvd r
    have hsA : s ∣ feitThompsonLHS 3 q := hlhs.symm ▸ hsr
    have hs_ge := (feit_thompson_prime_factor_modEq_one Nat.prime_three hq hq3 hdiv hs hsA).2
    by_contra hnot
    have hs2_le : s ^ 2 ≤ r := by
      have := Nat.minFac_sq_le_self (by linarith : 0 < r) hnot
      simpa only [sq] using this
    have : (2 * 3 * q + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs_ge 2
    dsimp only [r] at hs2_le
    nlinarith
  -- Step 2: `q % 3 = 2` (by `feit_thompson_of_q_modEq_one`) and `q % 2 = 1`
  have hq_mod3 : q % 3 = 2 := by
    have hlt : q % 3 < 3 := Nat.mod_lt q (by norm_num)
    interval_cases h3 : q % 3
    · exfalso
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h3
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q
      linarith
    · exact absurd hdiv (feit_thompson_of_q_modEq_one Nat.prime_three hq h3)
    · rfl
  -- Step 3: `(2q+1)^2 = 4(q^2+q+1) - 3 ≡ -3 (mod r)` and `legendreSym r 3 = 1` ⇒ `-1` is a square mod `r` ⇒ `r % 4 = 1`!
  have : Fact r.Prime := ⟨hr_prime⟩
  have hrA : r ∣ feitThompsonLHS 3 q := hlhs.symm ▸ dvd_refl r
  have hleg_r3 : legendreSym r (3 : ℤ) = 1 :=
    feit_thompson_legendre_eq_one Nat.prime_three hq hq3 hdiv hr_prime hrA
  have hr_mod3 : r % 3 = 1 := by
    dsimp only [r]
    rw [Nat.add_mod (q ^ 2 + q), Nat.add_mod (q ^ 2), Nat.pow_mod, hq_mod3]
  have hr_not_dvd_three : ¬ r ∣ 3 := by
    intro h3; have hle := Nat.le_of_dvd (by norm_num) h3
    dsimp only [r] at hle; nlinarith [hq.two_le]
  have h3_ne : ((3 : ℤ) : ZMod r) ≠ 0 := by
    intro h0
    have h0n : ((3 : ℕ) : ZMod r) = 0 := by simpa using h0
    exact hr_not_dvd_three ((ZMod.natCast_eq_zero_iff 3 r).mp h0n)
  obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff r h3_ne).mp hleg_r3
  have hu_sq : u ^ 2 = (3 : ZMod r) := by
    rw [sq]; exact hu.symm
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0] at hu_sq; simp at hu_sq; exact h3_ne hu_sq.symm
  have h2q1_sq : ((2 * q + 1 : ℕ) : ZMod r) ^ 2 = -(3 : ZMod r) := by
    have h4r : ((4 * r : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left r 4)
    have hid : (2 * q + 1) ^ 2 + 3 = 4 * r := by dsimp only [r]; ring
    have h0 : (((2 * q + 1) ^ 2 + 3 : ℕ) : ZMod r) = 0 := by rw [hid]; exact h4r
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hneg1_sq : (((2 * q + 1 : ℕ) : ZMod r) * u⁻¹) ^ 2 = -1 := by
    rw [mul_pow, h2q1_sq, inv_pow, hu_sq]
    have h3_ne' : (3 : ZMod r) ≠ 0 := by simpa using h3_ne
    rw [neg_mul, mul_inv_cancel₀ h3_ne']
  have hr_mod4 : r % 4 = 1 := by
    have hr_odd : r % 2 = 1 := by
      rw [← hlhs]; exact feitThompson_lhs_odd Nat.prime_three (by norm_num) hq.two_le
    have hlt4 : r % 4 < 4 := Nat.mod_lt r (by norm_num)
    have hr_ne3 : r % 4 ≠ 3 := by
      intro hr3
      set x : ZMod r := ((2 * q + 1 : ℕ) : ZMod r) * u⁻¹
      have hx_ne : x ≠ 0 := by
        intro hx0; rw [hx0, zero_pow (by norm_num)] at hneg1_sq
        exact one_ne_zero (neg_eq_zero.mp hneg1_sq.symm)
      have hferm : x ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne
      obtain ⟨k, hk⟩ : ∃ k, r = 4 * k + 3 := ⟨r / 4, by have := Nat.div_add_mod r 4; linarith⟩
      have hsub : r - 1 = 2 * (2 * k + 1) := Nat.sub_eq_of_eq_add (by linarith)
      rw [hsub, pow_mul, hneg1_sq, Odd.neg_one_pow ⟨k, rfl⟩] at hferm
      have h2zero : ((2 : ℕ) : ZMod r) = 0 := by
        have h11 : (1 : ZMod r) + 1 = 0 := by
          calc (1 : ZMod r) + 1 = -1 + 1 := by rw [hferm]
            _ = 0 := neg_add_cancel 1
        simpa [Nat.cast_ofNat, one_add_one_eq_two] using h11
      have hdvd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2zero
      have hle2 : r ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      linarith
    have h24 : r % 4 % 2 = r % 2 := Nat.mod_mod_of_dvd r (show 2 ∣ 4 by norm_num)
    interval_cases h4 : r % 4 <;> simp_all
  -- Step 4: `r = q^2 + q + 1 ≡ 1 (mod 4)` forces `q % 4 = 3`, hence `q % 12 = 11`!
  have hq_mod12 : q % 12 = 11 := by
    have hq_odd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exfalso
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)
        linarith
      · exact h1
    have hlt12 : q % 12 < 12 := Nat.mod_lt q (by norm_num)
    have hq2_12 : (q % 12) % 2 = 1 := by
      have := Nat.mod_mod_of_dvd q (by norm_num : 2 ∣ 12); linarith
    have hq3_12 : (q % 12) % 3 = 2 := by
      have := Nat.mod_mod_of_dvd q (by norm_num : 3 ∣ 12); linarith
    have hq4_12 : ((q % 12) ^ 2 + (q % 12) + 1) % 4 = 1 := by
      have h1 : (q % 12) % 4 = q % 4 := Nat.mod_mod_of_dvd q (by norm_num : 4 ∣ 12)
      have h2 : (q ^ 2 + q + 1) % 4 = 1 := hr_mod4
      rw [Nat.add_mod (q ^ 2 + q), Nat.add_mod (q ^ 2), Nat.pow_mod, ← h1] at h2
      rw [Nat.add_mod ((q % 12) ^ 2 + q % 12), Nat.add_mod ((q % 12) ^ 2), Nat.pow_mod]
      exact h2
    interval_cases h12 : q % 12 <;>
      first | (norm_num at hq2_12; done) | (norm_num at hq3_12; done) | (norm_num at hq4_12; done) | rfl
  exact ⟨hr_prime, hq_mod12⟩

/-- **75%-Density Closure for `p = 3`:**
For every prime `q > 3` with `q % 12 ≠ 11` (all primes `q ≡ 1, 5, 7 (mod 12)`),
`¬ (q ^ 3 - 1) / (q - 1) ∣ (3 ^ q - 1) / (3 - 1)`. -/
theorem feit_thompson_p_eq_three_of_mod12_ne_eleven {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hmod : q % 12 ≠ 11) : ¬ feitThompsonLHS 3 q ∣ feitThompsonRHS 3 q :=
  fun hdiv => hmod (feit_thompson_p_eq_three_structure hq hq3 hdiv).2

end ExactFlickerTheorem.Research.PegBoard120
