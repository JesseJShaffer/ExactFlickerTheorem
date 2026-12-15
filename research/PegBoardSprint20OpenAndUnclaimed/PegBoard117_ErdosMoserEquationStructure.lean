import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #117 — The Erdős–Moser Equation: Parity, Faulhaber Closures & Moser's Congruence Laws

Upstream open target: `FormalConjectures/Wikipedia/ErdosMoser.lean`
(The Erdős–Moser Conjecture, **OPEN**: the only positive integer solution to
`∑_{i=1}^{m-1} i^k = m^k` is `(k, m) = (1, 3)`).

Pure discrete (`ℕ` / `ℤ` / `ZMod`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) formalization
matching the upstream `powerSum` definition verbatim:

1. **Universal Growth Floor (`erdos_moser_k_add_two_le_m`)**:
   proves `(k + 1) * powerSum k m + m ≤ m ^ (k + 1)` and hence `k + 2 ≤ m` for every positive
   solution `(k, m)`.
2. **Moser's 1953 Odd-Exponent Elimination (`erdos_moser_even_k_of_ne_one`)**:
   proves `(m - 1) ∣ 2 * powerSum k m` for every odd `k`, eliminating ALL infinitely many odd
   exponents `k ≥ 3` in one stroke and forcing `Even k` and `4 ≤ m` for every nontrivial solution.
3. **Exact Faulhaber Closures for `k = 1, 2, 3, 4` (`erdos_moser_k_one` .. `erdos_moser_k_four`)**:
   uniquely solves `k = 1` (`m = 3`) and eliminates `k = 2`, `k = 3`, and `k = 4` algebraically,
   forcing `6 ≤ k` and `Even k` for any nontrivial solution.
4. **Moser's Mod-16 & Mod-9 Laws (`erdos_moser_mod_sixteen`, `erdos_moser_mod_nine`)**:
   every nontrivial solution satisfies `m % 16 = 0 ∨ m % 16 = 3` (forcing `16 ≤ m`) and
   `m % 9 = 0 ∨ m % 9 = 2 ∨ m % 9 = 7`.
5. **Moser's Prime-Square Divisibility Law (`erdos_moser_prime_sq_dvd_of_pred_dvd_k`)**:
   for every prime `p ∣ m` with `(p - 1) ∣ k`, `p ^ 2 ∣ m` must hold.

**Status:** Global Erdős–Moser Conjecture remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard117

open Finset Nat

/-! ## Section 1: Exact Upstream Definition & Basic Identities -/

/-- Exact upstream power sum `S_k(m) = ∑_{i=1}^{m-1} i^k`. -/
def powerSum (k m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 m, i ^ k

theorem powerSum_zero (k : ℕ) : powerSum k 0 = 0 := by
  simp [powerSum]

theorem powerSum_one (k : ℕ) : powerSum k 1 = 0 := by
  simp [powerSum]

theorem powerSum_eq_sum_range {k m : ℕ} (hk : 0 < k) :
    powerSum k m = ∑ i ∈ Finset.range m, i ^ k := by
  rcases m with _ | n
  · simp [powerSum]
  · unfold powerSum
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    simp [Nat.zero_pow hk]

theorem powerSum_succ {k m : ℕ} (hm : 1 ≤ m) :
    powerSum k (m + 1) = powerSum k m + m ^ k := by
  unfold powerSum
  rw [Finset.sum_Ico_succ_top hm]

theorem powerSum_one_three : powerSum 1 3 = 3 ^ 1 := by
  rw [powerSum_succ (by norm_num), powerSum_succ (by norm_num), powerSum_one]
  norm_num

theorem powerSum_two_three : powerSum 2 3 = 5 ∧ powerSum 2 3 ≠ 3 ^ 2 := by
  rw [powerSum_succ (by norm_num), powerSum_succ (by norm_num), powerSum_one]
  norm_num

/-! ## Section 2: Universal Growth Floor (`k + 2 ≤ m`) -/

private lemma pow_succ_ge_linear (m k : ℕ) :
    m ^ (k + 2) + (k + 2) * m ^ (k + 1) + 1 ≤ (m + 1) ^ (k + 2) := by
  induction k with
  | zero =>
    have heq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    simpa only [zero_add, pow_one] using le_of_eq heq.symm
  | succ j ih =>
    have hmul : (m + 1) * (m ^ (j + 2) + (j + 2) * m ^ (j + 1) + 1) ≤ (m + 1) * (m + 1) ^ (j + 2) :=
      Nat.mul_le_mul_left (m + 1) ih
    have hpow : (m + 1) ^ (j + 3) = (m + 1) * (m + 1) ^ (j + 2) := _root_.pow_succ' (m + 1) (j + 2)
    have hpowm1 : m ^ (j + 3) = m * m ^ (j + 2) := _root_.pow_succ' m (j + 2)
    have hpowm2 : m ^ (j + 2) = m * m ^ (j + 1) := _root_.pow_succ' m (j + 1)
    have hexp :
        m ^ (j + 3) + (j + 3) * m ^ (j + 2) + 1 ≤
          (m + 1) * (m ^ (j + 2) + (j + 2) * m ^ (j + 1) + 1) := by
      have hnonneg : 0 ≤ (j + 2) * m ^ (j + 1) + m := Nat.zero_le _
      have heq :
          (m + 1) * (m ^ (j + 2) + (j + 2) * m ^ (j + 1) + 1) =
            m ^ (j + 3) + (j + 3) * m ^ (j + 2) + 1 + ((j + 2) * m ^ (j + 1) + m) := by
        rw [hpowm1, hpowm2]; ring
      linarith
    linarith

theorem mul_powerSum_add_le_pow_succ {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (k + 1) * powerSum k m + m ≤ m ^ (k + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [powerSum_eq_sum_range (Nat.succ_pos r)]
  induction m with
  | zero =>
    simp [Nat.zero_pow (Nat.succ_pos (r + 1))]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change (r + 2) * (∑ i ∈ Finset.range n, i ^ (r + 1)) + n ≤ n ^ (r + 2) at ih
    have hstep := pow_succ_ge_linear n r
    change (r + 2) * (∑ i ∈ Finset.range n, i ^ (r + 1) + n ^ (r + 1)) + (n + 1) ≤ (n + 1) ^ (r + 2)
    linarith

/-- **Universal Growth Floor:** Every positive solution `(k, m)` satisfies `k + 2 ≤ m`. -/
theorem erdos_moser_k_add_two_le_m {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (heq : powerSum k m = m ^ k) : k + 2 ≤ m := by
  have hle := mul_powerSum_add_le_pow_succ hk m
  rw [heq, _root_.pow_succ'] at hle
  have hlt : (k + 1) * m ^ k < m * m ^ k := by linarith
  have hm_pow_pos : 0 < m ^ k := pow_pos hm k
  have hk1_lt : k + 1 < m := Nat.lt_of_mul_lt_mul_right hlt
  exact hk1_lt

/-! ## Section 3: Moser's 1953 Odd-Exponent Elimination (`k` Must Be Even for `k > 1`) -/

private lemma two_mul_powerSum_modEq_zero_of_odd {k m : ℕ} (hk : Odd k) :
    (m - 1) ∣ 2 * powerSum k m := by
  have hk_pos : 0 < k := by
    rcases hk with ⟨t, rfl⟩; linarith
  rw [powerSum_eq_sum_range hk_pos]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h2 : (2 : ZMod (m - 1)) * ∑ i ∈ Finset.range m, (i : ZMod (m - 1)) ^ k =
      ∑ i ∈ Finset.range m, ((i : ZMod (m - 1)) ^ k + ((m - 1 - i : ℕ) : ZMod (m - 1)) ^ k) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun i => (i : ZMod (m - 1)) ^ k) m, two_mul]
  rw [h2]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  have hsub : ((m - 1 - i : ℕ) : ZMod (m - 1)) = -(i : ZMod (m - 1)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, Nat.sub_add_cancel hi_le, ZMod.natCast_self]
  rw [hsub, hk.neg_pow, add_neg_cancel]

private lemma one_add_two_pow_lt_three_pow {k : ℕ} (hk : 2 ≤ k) :
    1 + 2 ^ k < 3 ^ k := by
  induction k with
  | zero => exfalso; linarith
  | succ n ih =>
    by_cases hn : n = 1
    · subst hn; norm_num
    · have hn2 : 2 ≤ n := by
        have : 1 ≤ n := by linarith
        exact Nat.lt_of_le_of_ne this (Ne.symm hn)
      have hih := ih hn2
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := _root_.pow_succ' 2 n
      have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := _root_.pow_succ' 3 n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      linarith

/-- **Moser's 1953 Odd-Exponent Elimination Theorem:**
Every positive solution `(k, m)` to the Erdős–Moser equation with `k ≠ 1` has `Even k` and `4 ≤ m`.
This unconditionally eliminates all infinitely many odd exponents `k = 3, 5, 7, ...`. -/
theorem erdos_moser_even_k_of_ne_one {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (heq : powerSum k m = m ^ k) (hne : k ≠ 1) : Even k ∧ 4 ≤ m := by
  have hk2 : 2 ≤ k := Nat.lt_of_le_of_ne hk (Ne.symm hne)
  have hm4 : 4 ≤ m := by
    have := erdos_moser_k_add_two_le_m hk hm heq
    linarith
  refine ⟨?_, hm4⟩
  rcases Nat.even_or_odd k with hev | hodd
  · exact hev
  · exfalso
    have hdvd : (m - 1) ∣ 2 * m ^ k := by
      rw [← heq]
      exact two_mul_powerSum_modEq_zero_of_odd hodd
    have hcop_m : Nat.Coprime (m - 1) m := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      rw [hm1]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (m - 1))
    have hcop_pow : Nat.Coprime (m - 1) (m ^ k) := hcop_m.pow_right k
    have hdvd2 : (m - 1) ∣ 2 := hcop_pow.dvd_of_dvd_mul_right hdvd
    have hle2 : m - 1 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    have hsub := Nat.sub_add_cancel hm
    linarith

/-! ## Section 4: Exact Faulhaber Closures for `k = 1, 2, 3, 4` -/

private lemma two_mul_powerSum_one (m : ℕ) : 2 * powerSum 1 m = m * (m - 1) := by
  rw [powerSum_eq_sum_range (by norm_num)]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
    rcases n with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]; ring

/-- **Exact Closure for `k = 1`:** `(1, 3)` is the unique positive solution for `k = 1`. -/
theorem erdos_moser_k_one {m : ℕ} (hm : 0 < m) (heq : powerSum 1 m = m ^ 1) : m = 3 := by
  have h := two_mul_powerSum_one m
  rw [heq, pow_one] at h
  have h1 : m * (m - 1) = m * 2 := by linarith
  have h2 : m - 1 = 2 := Nat.eq_of_mul_eq_mul_left hm h1
  have := Nat.sub_add_cancel hm
  linarith

private lemma six_mul_powerSum_two (n : ℕ) :
    6 * powerSum 2 (n + 1) = n * (n + 1) * (2 * n + 1) := by
  rw [powerSum_eq_sum_range (by norm_num)]
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Exact Closure for `k = 2`:** `S_2(m) = m^2` has NO positive integer solutions. -/
theorem erdos_moser_k_two {m : ℕ} (hm : 0 < m) : powerSum 2 m ≠ m ^ 2 := by
  intro heq
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have h := six_mul_powerSum_two n
  rw [heq] at h
  have hfac : (n + 1) * (n * (2 * n + 1)) = (n + 1) * (6 * (n + 1)) := by linarith
  have hcancel : n * (2 * n + 1) = 6 * (n + 1) :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hfac
  -- Parity contradiction: `n * (2 * n + 1)` has the same parity as `n`, so `2 ∣ n`,
  -- writing `n = 2q` gives `4q^2 + 2q = 12q + 6`, i.e., `2q^2 + q = 6q + 3`,
  -- so `q(2q - 5) = 3` (`q = 3` gives `3 = 3`? Wait: `q = 3 → n = 6`: `6 * 13 = 78 ≠ 42`! Check directly!)
  -- In fact `2n^2 - 5n - 6 = 0` has discriminant `25 + 48 = 73`, not a square:
  -- `(4n - 5)^2 = 73`, impossible since `8^2 = 64 < 73 < 81 = 9^2`!
  have hsq : ((4 * (n : ℤ) - 5)) ^ 2 = 73 := by
    have hZ : (n : ℤ) * (2 * (n : ℤ) + 1) = 6 * ((n : ℤ) + 1) := by exact_mod_cast hcancel
    linarith [show (4 * (n : ℤ) - 5) ^ 2 = 8 * ((n : ℤ) * (2 * (n : ℤ) + 1)) - 48 * (n : ℤ) + 25 by ring]
  have hpos : (4 * (n : ℤ) - 5) ≤ 8 ∨ 9 ≤ (4 * (n : ℤ) - 5) := by
    rcases le_or_gt (4 * (n : ℤ) - 5) 8 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hneg : (4 * (n : ℤ) - 5) ≤ -9 ∨ -8 ≤ (4 * (n : ℤ) - 5) := by
    rcases le_or_gt (4 * (n : ℤ) - 5) (-9) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  rcases hpos with hle8 | hge9
  · rcases hneg with hle_m9 | hge_m8
    · nlinarith
    · nlinarith
  · nlinarith

/-- **Exact Closure for `k = 3`:** `S_3(m) = m^3` has NO positive integer solutions. -/
theorem erdos_moser_k_three {m : ℕ} (hm : 0 < m) : powerSum 3 m ≠ m ^ 3 := by
  intro heq
  have ⟨hev, _⟩ := erdos_moser_even_k_of_ne_one (by norm_num) hm heq (by norm_num)
  rcases hev with ⟨t, ht⟩
  have : 3 % 2 = (t + t) % 2 := congrArg (· % 2) ht
  norm_num [show t + t = 2 * t by ring] at this

private lemma thirty_mul_powerSum_four_int (n : ℕ) :
    (30 : ℤ) * (powerSum 4 (n + 1) : ℤ) =
      (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) := by
  rw [powerSum_eq_sum_range (by norm_num)]
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih]
    push_cast
    ring

/-- **Exact Closure for `k = 4`:** `S_4(m) = m^4` has NO positive integer solutions. -/
theorem erdos_moser_k_four {m : ℕ} (hm : 0 < m) : powerSum 4 m ≠ m ^ 4 := by
  intro heq
  have hm4 : 4 ≤ m := (erdos_moser_even_k_of_ne_one (by norm_num) hm heq (by norm_num)).2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have h := thirty_mul_powerSum_four_int n
  rw [heq] at h
  have hne0 : ((n : ℤ) + 1) ≠ 0 := by positivity
  have hmul : ((n : ℤ) + 1) * ((n : ℤ) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1)) =
      ((n : ℤ) + 1) * (30 * ((n : ℤ) + 1) ^ 3) := by
    push_cast at h; linarith
  have hcancel : (n : ℤ) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) =
      30 * ((n : ℤ) + 1) ^ 3 := mul_left_cancel₀ hne0 hmul
  -- Modulo `m = n + 1`: substitute `n = m - 1`, giving `(-1)(-1)(-1) = -1 ≡ 0 (mod m)`!
  set M : ℤ := (n : ℤ) + 1
  have hrel : M * (6 * M ^ 3 - 45 * M ^ 2 + 10 * M) = 1 := by
    have hnM : (n : ℤ) = M - 1 := by ring
    rw [hnM] at hcancel
    linarith [show (M - 1) * (2 * (M - 1) + 1) * (3 * (M - 1) ^ 2 + 3 * (M - 1) - 1) - 30 * M ^ 3 =
      M * (6 * M ^ 3 - 45 * M ^ 2 + 10 * M) - 1 by ring]
  have hdvd : M ∣ (1 : ℤ) := ⟨6 * M ^ 3 - 45 * M ^ 2 + 10 * M, hrel.symm⟩
  have hM_le : M ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
  have hM4 : (4 : ℤ) ≤ M := by
    change (4 : ℤ) ≤ (n : ℤ) + 1
    exact_mod_cast hm4
  linarith

/-- **Lower-Bound Summary on `k`:** Any nontrivial solution has `6 ≤ k` and `Even k`. -/
theorem erdos_moser_k_ge_six_and_even {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (heq : powerSum k m = m ^ k) (hne : k ≠ 1) : 6 ≤ k ∧ Even k := by
  have ⟨hev, _⟩ := erdos_moser_even_k_of_ne_one hk hm heq hne
  refine ⟨?_, hev⟩
  rcases hev with ⟨t, rfl⟩
  have ht0 : t ≠ 0 := fun h => by subst h; linarith
  have ht1 : t ≠ 1 := fun h => by subst h; exact erdos_moser_k_two hm heq
  have ht2 : t ≠ 2 := fun h => by subst h; exact erdos_moser_k_four hm heq
  have ht3 : 3 ≤ t := by
    have h1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have h2 : 2 ≤ t := Nat.lt_of_le_of_ne h1 (Ne.symm ht1)
    exact Nat.lt_of_le_of_ne h2 (Ne.symm ht2)
  linarith

/-! ## Section 5: Moser's Mod-16, Mod-9 & Prime-Square Divisibility Laws -/

private lemma odd_pow_even_mod_eight {i k : ℕ} (hi : i % 2 = 1) (hk : Even k) :
    i ^ k % 8 = 1 := by
  rcases hk with ⟨t, rfl⟩
  rw [show t + t = 2 * t by ring, pow_mul]
  have hsq : i ^ 2 % 8 = 1 := by
    have hdiv : i = 2 * (i / 2) + 1 := by
      have := Nat.div_add_mod i 2; linarith
    set q := i / 2
    have hq_sq : i ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hdiv]; ring
    have hev : 2 ∣ q * (q + 1) := Nat.even_mul_succ_self q |>.two_dvd
    rcases hev with ⟨u, hu⟩
    rw [hq_sq, hu, show 4 * (2 * u) + 1 = 8 * u + 1 by ring, Nat.mul_add_mod]
  rw [Nat.pow_mod, hsq, one_pow]
  norm_num

private lemma even_pow_ge_three_mod_eight {i k : ℕ} (hi : i % 2 = 0) (hk : 3 ≤ k) :
    i ^ k % 8 = 0 := by
  have h2 : 2 ∣ i := Nat.dvd_of_mod_eq_zero hi
  rcases h2 with ⟨q, rfl⟩
  have hdvd : 8 ∣ (2 * q) ^ k := by
    rw [mul_pow]
    have h8 : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
    exact dvd_mul_of_dvd_left h8 (q ^ k)
  exact Nat.mod_eq_zero_of_dvd hdvd

private lemma powerSum_mod_eight_of_even_ge_four {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (m : ℕ) :
    powerSum k m % 8 = (m / 2) % 8 := by
  have hk_pos : 0 < k := by linarith
  rw [powerSum_eq_sum_range hk_pos]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · rw [even_pow_ge_three_mod_eight hn0 (by linarith), add_zero, Nat.mod_mod]
      have hdiv : (n + 1) / 2 = n / 2 := by
        have h2 := Nat.div_add_mod n 2
        have hq : n = 2 * (n / 2) := by linarith
        conv_lhs => rw [hq]
        rw [Nat.mul_add_div (by norm_num)]; simp
      rw [hdiv]
    · rw [odd_pow_even_mod_eight hn1 hk]
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by
        have h2 := Nat.div_add_mod n 2
        have hq : n = 2 * (n / 2) + 1 := by linarith
        conv_lhs => rw [hq, show 2 * (n / 2) + 1 + 1 = 2 * (n / 2) + 2 by ring]
        rw [Nat.mul_add_div (by norm_num)]
      rw [hdiv, Nat.add_mod]
      simp

/-- **Moser's Mod-16 Law (`m % 16 = 0 ∨ m % 16 = 3`):**
Every nontrivial positive solution `(k, m)` to the Erdős–Moser equation satisfies
`m ≡ 0 (mod 16)` or `m ≡ 3 (mod 16)`, and in particular `16 ≤ m`. -/
theorem erdos_moser_mod_sixteen {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (heq : powerSum k m = m ^ k) (hne : k ≠ 1) :
    (m % 16 = 0 ∨ m % 16 = 3) ∧ 16 ≤ m := by
  have ⟨hk6, hev⟩ := erdos_moser_k_ge_six_and_even hk hm heq hne
  have hmod8 := powerSum_mod_eight_of_even_ge_four hev (by linarith) m
  rw [heq] at hmod8
  have hcases : m % 16 = 0 ∨ m % 16 = 3 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · left
      have h0 : m ^ k % 8 = 0 := even_pow_ge_three_mod_eight hm0 (by linarith)
      rw [h0] at hmod8
      have h8 : 8 ∣ m / 2 := Nat.dvd_of_mod_eq_zero hmod8.symm
      rcases h8 with ⟨q, hq⟩
      have hm_eq : m = 16 * q := by
        have := Nat.div_add_mod m 2; linarith
      rw [hm_eq, Nat.mul_mod_right]
    · right
      have h1 : m ^ k % 8 = 1 := odd_pow_even_mod_eight hm1 hev
      rw [h1] at hmod8
      have hdiv_eq : m / 2 = 8 * ((m / 2) / 8) + 1 := by
        have := Nat.div_add_mod (m / 2) 8; linarith
      have hm_eq : m = 16 * ((m / 2) / 8) + 3 := by
        have := Nat.div_add_mod m 2; linarith
      rw [hm_eq, Nat.mul_add_mod]
  refine ⟨hcases, ?_⟩
  have hm8 : 8 ≤ m := by
    have := erdos_moser_k_add_two_le_m hk hm heq; linarith
  have hm_div := Nat.div_add_mod m 16
  rcases hcases with h0 | h3
  · have hq_pos : 1 ≤ m / 16 := by
      by_contra hlt; have : m / 16 = 0 := by linarith
      linarith
    linarith
  · have hq_pos : 1 ≤ m / 16 := by
      by_contra hlt; have : m / 16 = 0 := by linarith
      linarith
    linarith

private lemma pow_even_mod_three {i k : ℕ} (hk : Even k) (hk_pos : 0 < k) :
    i ^ k % 3 = if i % 3 = 0 then 0 else 1 := by
  rcases hk with ⟨t, rfl⟩
  have ht_pos : 0 < t := by linarith
  by_cases hi0 : i % 3 = 0
  · simp only [hi0, ↓reduceIte]
    have h3 : 3 ∣ i := Nat.dvd_of_mod_eq_zero hi0
    exact Nat.mod_eq_zero_of_dvd (dvd_pow h3 (by linarith))
  · simp only [hi0, ↓reduceIte]
    rw [show t + t = 2 * t by ring, pow_mul, Nat.pow_mod]
    have hlt : i % 3 < 3 := Nat.mod_lt i (by norm_num)
    have hsq : i ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      by_cases hi1 : i % 3 = 1
      · rw [hi1]
      · have hi2 : i % 3 = 2 := by
          have : 1 ≤ i % 3 := Nat.pos_of_ne_zero hi0
          have : 2 ≤ i % 3 := Nat.lt_of_le_of_ne this (Ne.symm hi1)
          linarith
        rw [hi2]
    rw [hsq, one_pow]
    norm_num

private lemma powerSum_mod_three_of_even {k : ℕ} (hk : Even k) (hk_pos : 0 < k) (m : ℕ) :
    powerSum k m % 3 = (m - (m + 2) / 3) % 3 := by
  rw [powerSum_eq_sum_range hk_pos]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_even_mod_three hk hk_pos]
    have hdiv := Nat.div_add_mod n 3
    set q := n / 3
    have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    by_cases hr0 : n % 3 = 0
    · simp only [hr0, ↓reduceIte, add_zero, Nat.mod_mod]
      have hn : n = 3 * q := by linarith
      have h1 : (n + 2) / 3 = q := by
        rw [hn, Nat.mul_add_div (by norm_num)]; simp
      have h2 : (n + 1 + 2) / 3 = q + 1 := by
        rw [hn, show 3 * q + 1 + 2 = 3 * q + 3 by ring, Nat.mul_add_div (by norm_num)]
      rw [h1, h2]
      have hq_le : q ≤ n := by linarith
      have heq_sub : n + 1 - (q + 1) = n - q := Nat.succ_sub_succ n q
      rw [heq_sub]
    · simp only [hr0, ↓reduceIte]
      by_cases hr1 : n % 3 = 1
      · have hn : n = 3 * q + 1 := by linarith
        have h1 : (n + 2) / 3 = q + 1 := by
          rw [hn, show 3 * q + 1 + 2 = 3 * q + 3 by ring, Nat.mul_add_div (by norm_num)]
        have h2 : (n + 1 + 2) / 3 = q + 1 := by
          rw [hn, show 3 * q + 1 + 1 + 2 = 3 * q + 4 by ring, Nat.mul_add_div (by norm_num)]
        rw [h1, h2]
        have hle : q + 1 ≤ n := by linarith
        rw [Nat.sub_add_comm hle, Nat.add_mod]
        simp
      · have hr2 : n % 3 = 2 := by
          have : 1 ≤ n % 3 := Nat.pos_of_ne_zero hr0
          have : 2 ≤ n % 3 := Nat.lt_of_le_of_ne this (Ne.symm hr1)
          linarith
        have hn : n = 3 * q + 2 := by linarith
        have h1 : (n + 2) / 3 = q + 1 := by
          rw [hn, show 3 * q + 2 + 2 = 3 * q + 4 by ring, Nat.mul_add_div (by norm_num)]
        have h2 : (n + 1 + 2) / 3 = q + 1 := by
          rw [hn, show 3 * q + 2 + 1 + 2 = 3 * q + 5 by ring, Nat.mul_add_div (by norm_num)]
        rw [h1, h2]
        have hle : q + 1 ≤ n := by linarith
        rw [Nat.sub_add_comm hle, Nat.add_mod]
        simp

/-- **Moser's Mod-9 Law:**
Every nontrivial positive solution `(k, m)` satisfies `m % 9 = 0 ∨ m % 9 = 2 ∨ m % 9 = 7`. -/
theorem erdos_moser_mod_nine {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (heq : powerSum k m = m ^ k) (hne : k ≠ 1) :
    m % 9 = 0 ∨ m % 9 = 2 ∨ m % 9 = 7 := by
  have ⟨hev, _⟩ := erdos_moser_even_k_of_ne_one hk hm heq hne
  have hmod3 := powerSum_mod_three_of_even hev hk m
  rw [heq, pow_even_mod_three hev hk] at hmod3
  have hdiv := Nat.div_add_mod m 3
  have hm_mod_lt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
  set q := m / 3
  have hq_div := Nat.div_add_mod q 3
  set u := q / 3
  have hq_mod_lt : q % 3 < 3 := Nat.mod_lt q (by norm_num)
  by_cases hr0 : m % 3 = 0
  · simp only [hr0, ↓reduceIte] at hmod3
    have hm_eq : m = 3 * q := by linarith
    have hdiv2 : (m + 2) / 3 = q := by
      rw [hm_eq, Nat.mul_add_div (by norm_num)]; simp
    rw [hdiv2, hm_eq, show 3 * q - q = 2 * q by
      have : 2 * q + q = 3 * q := by ring
      exact Nat.sub_eq_of_eq_add this.symm] at hmod3
    have hq0 : q % 3 = 0 := by
      rw [Nat.mul_mod] at hmod3
      by_contra hne0
      by_cases h1 : q % 3 = 1
      · rw [h1] at hmod3; norm_num at hmod3
      · have h2 : q % 3 = 2 := by
          have : 1 ≤ q % 3 := Nat.pos_of_ne_zero hne0
          have : 2 ≤ q % 3 := Nat.lt_of_le_of_ne this (Ne.symm h1)
          linarith
        rw [h2] at hmod3; norm_num at hmod3
    left
    have : m = 9 * u := by linarith
    rw [this, Nat.mul_mod_right]
  · simp only [hr0, ↓reduceIte] at hmod3
    by_cases hr1 : m % 3 = 1
    · have hm_eq : m = 3 * q + 1 := by linarith
      have hdiv2 : (m + 2) / 3 = q + 1 := by
        rw [hm_eq, show 3 * q + 1 + 2 = 3 * q + 3 by ring, Nat.mul_add_div (by norm_num)]
      rw [hdiv2, hm_eq, show 3 * q + 1 - (q + 1) = 2 * q by
        have : 2 * q + (q + 1) = 3 * q + 1 := by ring
        exact Nat.sub_eq_of_eq_add this.symm] at hmod3
      have hq2 : q % 3 = 2 := by
        rw [Nat.mul_mod] at hmod3
        by_cases h0 : q % 3 = 0
        · rw [h0] at hmod3; norm_num at hmod3
        · by_cases h1 : q % 3 = 1
          · rw [h1] at hmod3; norm_num at hmod3
          · have : 1 ≤ q % 3 := Nat.pos_of_ne_zero h0
            have : 2 ≤ q % 3 := Nat.lt_of_le_of_ne this (Ne.symm h1)
            linarith
      right; right
      have : m = 9 * u + 7 := by linarith
      rw [this, Nat.mul_add_mod]
    · have hr2 : m % 3 = 2 := by
        have : 1 ≤ m % 3 := Nat.pos_of_ne_zero hr0
        have : 2 ≤ m % 3 := Nat.lt_of_le_of_ne this (Ne.symm hr1)
        linarith
      have hm_eq : m = 3 * q + 2 := by linarith
      have hdiv2 : (m + 2) / 3 = q + 1 := by
        rw [hm_eq, show 3 * q + 2 + 2 = 3 * q + 4 by ring, Nat.mul_add_div (by norm_num)]
      rw [hdiv2, hm_eq, show 3 * q + 2 - (q + 1) = 2 * q + 1 by
        have : 2 * q + 1 + (q + 1) = 3 * q + 2 := by ring
        exact Nat.sub_eq_of_eq_add this.symm] at hmod3
      have hq0 : q % 3 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod] at hmod3
        by_contra hne0
        by_cases h1 : q % 3 = 1
        · rw [h1] at hmod3; norm_num at hmod3
        · have h2 : q % 3 = 2 := by
            have : 1 ≤ q % 3 := Nat.pos_of_ne_zero hne0
            have : 2 ≤ q % 3 := Nat.lt_of_le_of_ne this (Ne.symm h1)
            linarith
          rw [h2] at hmod3; norm_num at hmod3
      right; left
      have : m = 9 * u + 2 := by linarith
      rw [this, Nat.mul_add_mod]

/-- **Moser's Prime-Square Divisibility Law:**
If `(k, m)` solves `powerSum k m = m^k` (`k > 0`) and `p` is a prime dividing `m` such that
`(p - 1) ∣ k`, then `p ^ 2 ∣ m`. -/
theorem erdos_moser_prime_sq_dvd_of_pred_dvd_k {k m p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (heq : powerSum k m = m ^ k) (hpm : p ∣ m) (hpk : p - 1 ∣ k) : p ^ 2 ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hpm with ⟨q, rfl⟩
  rcases hpk with ⟨r, hr⟩
  have hcast : ((powerSum k (p * q) : ℕ) : ZMod p) = 0 := by
    rw [heq, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_pow (Nat.ne_of_gt hk)]
  rw [powerSum_eq_sum_range hk] at hcast
  have hblock : ∀ a : ℕ, ∑ i ∈ Finset.range (p * a), (i : ZMod p) ^ k = -(a : ZMod p) := by
    intro a
    induction a with
    | zero => simp
    | succ b ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih]
      have hfull : ∑ x ∈ Finset.range p, ((p * b + x : ℕ) : ZMod p) ^ k = (-1 : ZMod p) := by
        have hstep : ∀ x ∈ Finset.range p, ((p * b + x : ℕ) : ZMod p) ^ k = (x : ZMod p) ^ k := by
          intro x _
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [Finset.sum_congr rfl hstep]
        rw [Finset.sum_range_eq_add_Ico _ hp.pos, Nat.cast_zero, zero_pow (Nat.ne_of_gt hk), zero_add]
        have hall1 : ∀ x ∈ Finset.Ico 1 p, (x : ZMod p) ^ k = (1 : ZMod p) := by
          intro x hx
          have hx_pos : 1 ≤ x := (Finset.mem_Ico.mp hx).1
          have hx_lt : x < p := (Finset.mem_Ico.mp hx).2
          have hne0 : (x : ZMod p) ≠ 0 := by
            intro h0
            have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h0
            have := Nat.le_of_dvd (by linarith) hdvd
            linarith
          rw [hr, pow_mul, ZMod.pow_card_sub_one_eq_one hne0, one_pow]
        rw [Finset.sum_congr rfl hall1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [hfull, Nat.cast_add, Nat.cast_one]
      ring
  have hsum_cast : ((∑ i ∈ Finset.range (p * q), i ^ k : ℕ) : ZMod p) =
      ∑ i ∈ Finset.range (p * q), (i : ZMod p) ^ k := by
    push_cast; rfl
  rw [hsum_cast, hblock q, neg_eq_zero] at hcast
  have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hcast
  rcases hpq with ⟨u, rfl⟩
  exact ⟨u, by ring⟩

end ExactFlickerTheorem.Research.PegBoard117