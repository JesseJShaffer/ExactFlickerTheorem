import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Peg Board #125 — Perfect Numbers: Euclid–Euler, Euler's Odd Form, Touchard & Sylvester's 4-Prime Floor

Upstream open target: `FormalConjectures/Wikipedia/PerfectNumbers.lean`
(Odd Perfect Number Conjecture & Infinitely Many Perfect Numbers, **OPEN**).

Pure discrete (`ℕ` / `ArithmeticFunction.sigma`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
formalization of the classical structural theory of even and odd perfect numbers:

1. **Exact Predicate & Proper-Divisor Equivalence (`IsPerfect`, `isPerfect_iff_sum_properDivisors`)**:
   `IsPerfect n := 0 < n ∧ σ 1 n = 2 * n`, proved equivalent to `0 < n ∧ ∑ d ∈ n.properDivisors, d = n`.
2. **Euclid–Euler Characterization (`even_perfect_iff_mersenne_prime`,
   `infinitely_many_even_perfect_iff_mersenne_primes`)**:
   an even integer `n` is perfect iff `n = 2 ^ (p - 1) * (2 ^ p - 1)` with `2 ≤ p` and `(2 ^ p - 1).Prime`,
   certifying `6`, `28`, `496`, `8128` and proving the infinitude equivalence with Mersenne primes.
3. **Euler's Odd Perfect Number Theorem (`odd_perfect_euler_form`, `odd_perfect_mod_four`)**:
   every odd perfect number has form `n = p ^ α * m ^ 2` with `p.Prime`, `p % 4 = 1`, `α % 4 = 1`,
   `¬ p ∣ m`, `Odd m`, forcing `n % 4 = 1`.
4. **Touchard's 1953 Congruence Theorem (`odd_perfect_touchard_mod`)**:
   every odd perfect number satisfies `n % 12 = 1 ∨ n % 36 = 9`.
5. **Sylvester's 1888 Prime-Factor Floors (`odd_perfect_four_primeFactors`,
   `odd_perfect_five_primeFactors_of_not_three_dvd`)**:
   proves `¬ 3 ∣ n → 5 ≤ n.primeFactors.card` and, by eliminating `{3, 5, 7}`, `{3, 5, 11}`,
   `{3, 5, 13}`, proves `4 ≤ n.primeFactors.card` unconditionally for every odd perfect number.

**Status:** Existence of an odd perfect number and infinitude of perfect numbers remain **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard125

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ## Section 1: Exact Predicate, Proper-Divisor Equivalence & Multiplicative Helpers -/

/-- A positive integer `n` is perfect if `σ 1 n = 2 * n`. -/
def IsPerfect (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * n

theorem not_isPerfect_zero : ¬ IsPerfect 0 := fun h => Nat.lt_irrefl 0 h.1

theorem not_isPerfect_one : ¬ IsPerfect 1 := by
  rintro ⟨-, h⟩; norm_num at h

theorem isPerfect_two_le {n : ℕ} (h : IsPerfect n) : 2 ≤ n := by
  have h1 : 1 ≤ n := h.1
  rcases lt_or_eq_of_le h1 with hlt | heq
  · exact hlt
  · exact absurd (heq ▸ h) not_isPerfect_one

/-- Equivalence with the proper-divisor sum formulation (`∑ d ∈ n.properDivisors, d = n`). -/
theorem isPerfect_iff_sum_properDivisors (n : ℕ) :
    IsPerfect n ↔ 0 < n ∧ ∑ d ∈ n.properDivisors, d = n := by
  have hsplit : ∀ hpos : 0 < n, ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := fun hpos => by
    have hnot : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
    rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hpos), Finset.sum_insert hnot, add_comm]
  constructor
  · rintro ⟨hpos, hsig⟩
    have hsig' : ∑ d ∈ n.divisors, d = 2 * n := by simpa [ArithmeticFunction.sigma_apply] using hsig
    exact ⟨hpos, by linarith [hsplit hpos]⟩
  · rintro ⟨hpos, hprop⟩
    have hsig' : σ 1 n = ∑ d ∈ n.divisors, d := by simp [ArithmeticFunction.sigma_apply]
    exact ⟨hpos, by linarith [hsplit hpos]⟩

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : σ 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := e)
private lemma geom_sum_mul_pred_add_one {p : ℕ} (hp : 1 ≤ p) :
    ∀ e : ℕ, (p - 1) * (∑ i ∈ range (e + 1), p ^ i) + 1 = p ^ (e + 1)
  | 0 => by rw [Finset.sum_range_one, pow_zero, mul_one, pow_one]; exact Nat.sub_add_cancel hp
  | e + 1 => by
    rw [sum_range_succ, mul_add]
    have hsub : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 2) := by
      rw [← add_one_mul, Nat.sub_add_cancel hp, ← _root_.pow_succ']
    linarith [geom_sum_mul_pred_add_one hp e]
private lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) : (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  rw [sigma_one_prime_pow hp]; exact geom_sum_mul_pred_add_one (le_trans (by norm_num) hp.two_le) e

private lemma sigma_two_pow (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  have h := sigma_prime_pow_mul_pred_add_one Nat.prime_two a
  norm_num at h
  linarith [Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 2) (n := a + 1))]

private lemma mult_eq_prod_primeFactors (g : ℕ → ℕ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b) :
    ∀ n : ℕ, 0 < n → g n = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := fun n => by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp [hg1]
    · set p := n.minFac; have hp : p.Prime := Nat.minFac_prime hn1
      set e := n.factorization p; set m := n / p ^ e
      have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have he_pos : 0 < e := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp (Nat.minFac_dvd n)
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by linarith
        rw [hm0, mul_zero] at hsplit; linarith
      have hm_lt : m < n := by nlinarith [le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt he_pos) p)]
      have hpf_pe : (p ^ e).primeFactors = {p} :=
        Nat.primeFactors_pow p (Nat.ne_of_gt he_pos) ▸ hp.primeFactors
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hsplit, Nat.primeFactors_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
          hpf_pe, Finset.singleton_union]
      have hp_notMem : p ∉ m.primeFactors := fun hmem =>
        Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hn) (Nat.dvd_of_mem_primeFactors hmem)
      rw [← hsplit, hg_mul _ _ ((Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left e),
        ih m hm_lt hm_pos, hsplit, hpf_eq, Finset.prod_insert hp_notMem]
      congr 1; refine Finset.prod_congr rfl fun q hq => ?_
      have hqne : q ≠ p := fun heq => hp_notMem (heq ▸ hq)
      rw [← hsplit, Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
        Finsupp.single_eq_of_ne hqne]; simp

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (mult_eq_prod_primeFactors id rfl (fun _ _ _ => rfl) n hn).symm

private lemma sigma_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) :=
  mult_eq_prod_primeFactors (σ 1) (by simp)
    (fun _ _ h => ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h) n hn

/-! ## Section 2: Euclid–Euler Characterization of Even Perfect Numbers -/

/-- **Euclid's Sufficiency Theorem:** if `2 ^ p - 1` is a Mersenne prime (`p ≥ 2`), then
`2 ^ (p - 1) * (2 ^ p - 1)` is an even perfect number. -/
theorem even_perfect_of_mersenne_prime {p : ℕ} (hp : 2 ≤ p) (hmp : (2 ^ p - 1).Prime) :
    IsPerfect (2 ^ (p - 1) * (2 ^ p - 1)) ∧ Even (2 ^ (p - 1) * (2 ^ p - 1)) := by
  have hp1 : 1 ≤ p := by linarith
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  have h2p_ge4 : 4 ≤ 2 ^ p := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hp)
  have hm_odd : Odd (2 ^ p - 1) := by
    obtain ⟨k, hk⟩ : Even (2 ^ p) := by rw [← hsub, _root_.pow_succ']; exact even_two_mul _
    have hk1 : 1 ≤ k := by linarith
    refine ⟨k - 1, ?_⟩
    linarith [Nat.sub_add_cancel hk1, Nat.sub_add_cancel (by linarith : 1 ≤ 2 ^ p)]
  have hcop : Nat.Coprime (2 ^ (p - 1)) (2 ^ p - 1) :=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2))
  have hsig_m : σ 1 (2 ^ p - 1) = 2 ^ p := by
    have h1 := sigma_one_prime_pow hmp 1
    rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at h1
    rw [h1, add_comm]; exact Nat.sub_add_cancel (by linarith)
  have hsig : σ 1 (2 ^ (p - 1) * (2 ^ p - 1)) = 2 * (2 ^ (p - 1) * (2 ^ p - 1)) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_two_pow, hsub, hsig_m]
    have hpow : 2 * 2 ^ (p - 1) = 2 ^ p := by rw [← _root_.pow_succ', hsub]
    calc (2 ^ p - 1) * 2 ^ p = 2 ^ p * (2 ^ p - 1) := mul_comm _ _
      _ = 2 * 2 ^ (p - 1) * (2 ^ p - 1) := by rw [hpow]
      _ = 2 * (2 ^ (p - 1) * (2 ^ p - 1)) := by ring
  have heven : Even (2 ^ (p - 1) * (2 ^ p - 1)) :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by linarith [Nat.sub_add_cancel hp1])) _)
  exact ⟨⟨mul_pos (pow_pos (by norm_num) _) hmp.pos, hsig⟩, heven⟩

private lemma three_divisors_le_sigma {d m : ℕ} (hd1 : 1 < d) (hdm : d < m) (hdvd : d ∣ m) :
    1 + d + m ≤ σ 1 m := by
  have hm_pos : 0 < m := by linarith
  have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd m, Nat.ne_of_gt hm_pos⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, Nat.ne_of_gt hm_pos⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl x, Nat.ne_of_gt hm_pos⟩
  have hsum : ∑ x ∈ ({1, d, m} : Finset ℕ), x ≤ σ 1 m := by
    have hsig : σ 1 m = ∑ x ∈ m.divisors, x := by simp [ArithmeticFunction.sigma_apply]
    rw [hsig]; exact Finset.sum_le_sum_of_subset hsub
  have h1d : (1 : ℕ) ∉ ({d, m} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; push Not; exact ⟨by linarith, by linarith⟩
  have hdm_mem : d ∉ ({m} : Finset ℕ) := by simp only [mem_singleton]; exact Nat.ne_of_lt hdm
  rw [Finset.sum_insert h1d, Finset.sum_insert hdm_mem, Finset.sum_singleton] at hsum
  linarith

/-- **Euler's Necessity Theorem for Even Perfect Numbers:** every even perfect number has the form
`2 ^ (p - 1) * (2 ^ p - 1)` for some `p ≥ 2` with `(2 ^ p - 1).Prime`. -/
theorem even_perfect_mersenne_form {n : ℕ} (hperf : IsPerfect n) (heven : Even n) :
    ∃ p : ℕ, 2 ≤ p ∧ (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  have hpos : 0 < n := hperf.1
  set a := n.factorization 2; set m := n / 2 ^ a
  have hsplit : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have ha_pos : 1 ≤ a :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hpos)).mp (even_iff_two_dvd.mp heven)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by linarith
    rw [hm0, mul_zero] at hsplit; linarith
  set M := 2 ^ (a + 1) - 1
  have h2a_ge4 : 4 ≤ 2 ^ (a + 1) :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith))
  have hM_add : M + 1 = 2 ^ (a + 1) := Nat.sub_add_cancel (by linarith)
  have hM_ge3 : 3 ≤ M := by linarith
  have hsig : M * σ 1 m = 2 ^ (a + 1) * m := by
    have hmul : σ 1 n = σ 1 (2 ^ a) * σ 1 m := by
      conv_lhs => rw [← hsplit]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        ((Nat.coprime_ordCompl Nat.prime_two (Nat.ne_of_gt hpos)).pow_left a)
    rw [hperf.2, sigma_two_pow] at hmul
    have h2 : 2 * n = 2 ^ (a + 1) * m := by rw [← hsplit, _root_.pow_succ']; ring
    linarith
  have hcop_M : Nat.Coprime M (2 ^ (a + 1)) := by
    rw [← hM_add]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)
  obtain ⟨k, hk⟩ := hcop_M.dvd_of_dvd_mul_left ⟨σ 1 m, hsig.symm⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by linarith
    rw [hk0, mul_zero] at hk; linarith
  have hsig_m : σ 1 m = m + k := by
    have hcancel : σ 1 m = 2 ^ (a + 1) * k := Nat.eq_of_mul_eq_mul_left (show 0 < M by linarith) (by
      calc M * σ 1 m = 2 ^ (a + 1) * (M * k) := by rw [hsig, hk]
        _ = M * (2 ^ (a + 1) * k) := by ring)
    calc σ 1 m = (M + 1) * k := by rw [hcancel, hM_add]
      _ = M * k + k := by ring
      _ = m + k := by rw [hk]
  have hk_eq_one : k = 1 := by
    by_contra hne
    have hkm : k < m := by nlinarith
    linarith [three_divisors_le_sigma (lt_of_le_of_ne hk_pos (Ne.symm hne)) hkm ⟨M, by rw [hk, mul_comm]⟩]
  have hm_eq_M : m = 2 ^ (a + 1) - 1 := by rw [hk, hk_eq_one, mul_one]
  have hm_prime : m.Prime := Nat.prime_def_lt'.mpr ⟨by linarith, fun d hd2 hdm hd => by
    linarith [three_divisors_le_sigma (by linarith) hdm hd]⟩
  exact ⟨a + 1, by linarith, hm_eq_M ▸ hm_prime, by simp only [Nat.add_sub_cancel]; rw [← hm_eq_M, hsplit]⟩

/-- **Complete Euclid–Euler Theorem:** an even integer is perfect iff it has the form
`2 ^ (p - 1) * (2 ^ p - 1)` for a Mersenne prime `2 ^ p - 1` (`p ≥ 2`). -/
theorem even_perfect_iff_mersenne_prime (n : ℕ) :
    (IsPerfect n ∧ Even n) ↔
      ∃ p : ℕ, 2 ≤ p ∧ (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) :=
  ⟨fun ⟨hp, he⟩ => even_perfect_mersenne_form hp he,
   fun ⟨_, hp2, hmp, h⟩ => h ▸ even_perfect_of_mersenne_prime hp2 hmp⟩

/-- Certified classical even perfect numbers `6, 28, 496, 8128`. -/
theorem isPerfect_6 : IsPerfect 6 := by simpa using (even_perfect_of_mersenne_prime (p := 2) (by norm_num) (by norm_num)).1
theorem isPerfect_28 : IsPerfect 28 := by simpa using (even_perfect_of_mersenne_prime (p := 3) (by norm_num) (by norm_num)).1
theorem isPerfect_496 : IsPerfect 496 := by simpa using (even_perfect_of_mersenne_prime (p := 5) (by norm_num) (by norm_num)).1
theorem isPerfect_8128 : IsPerfect 8128 := by simpa using (even_perfect_of_mersenne_prime (p := 7) (by norm_num) (by norm_num)).1

/-- Exact infinitude equivalence: infinitely many even perfect numbers exist iff
infinitely many Mersenne primes exist. -/
theorem infinitely_many_even_perfect_iff_mersenne_primes :
    {n : ℕ | IsPerfect n ∧ Even n}.Infinite ↔ {p : ℕ | (2 ^ p - 1).Prime}.Infinite := by
  let f : ℕ → ℕ := fun p => 2 ^ (p - 1) * (2 ^ p - 1)
  have hge2 : ∀ p, (2 ^ p - 1).Prime → 2 ≤ p := fun p hp => by
    by_contra hlt
    have hp1 : p ≤ 1 := by linarith
    interval_cases p <;> norm_num at hp
  have hf_strict : ∀ p q, 2 ≤ p → p < q → f p < f q := fun p q hp2 hlt => Nat.mul_lt_mul''
    (Nat.pow_lt_pow_right (by norm_num) (by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ p), Nat.sub_add_cancel (by linarith : 1 ≤ q)]))
    (by linarith [Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt,
      Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 2) (n := p)),
      Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 2) (n := q))])
  have hf_inj : Set.InjOn f {p : ℕ | (2 ^ p - 1).Prime} := fun p hp q hq hpq => by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hpq (Nat.ne_of_lt (hf_strict p q (hge2 p hp) hlt))
    · exact absurd hpq.symm (Nat.ne_of_lt (hf_strict q p (hge2 q hq) hgt))
  have himg : f '' {p : ℕ | (2 ^ p - 1).Prime} = {n : ℕ | IsPerfect n ∧ Even n} := by
    ext n; simp only [Set.mem_image, Set.mem_ofPred_eq, even_perfect_iff_mersenne_prime]
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hge2 p hp, hp, h.symm⟩, fun ⟨p, _, hp, h⟩ => ⟨p, hp, h.symm⟩⟩
  rw [← himg]; exact ⟨fun h => h.of_image f, fun h => h.image hf_inj⟩

/-! ## Section 3: Euler's Odd Perfect Number Theorem & Touchard's Congruence -/

private lemma odd_sum_odd_pow_iff {p : ℕ} (hp : Odd p) :
    ∀ e : ℕ, Odd (∑ i ∈ range (e + 1), p ^ i) ↔ Even e
  | 0 => by simp
  | e + 1 => by
    rw [sum_range_succ]; have ih := odd_sum_odd_pow_iff hp e
    constructor
    · intro hodd
      have hev : Even (∑ i ∈ range (e + 1), p ^ i) := (Nat.even_or_odd _).resolve_right
        fun hod => (Nat.not_even_iff_odd.mpr hodd) (hod.add_odd hp.pow)
      exact (Nat.not_even_iff_odd.mp fun he => (Nat.not_even_iff_odd.mpr (ih.mpr he)) hev).add_one
    · intro hev
      have ho : Odd e := (Nat.even_or_odd e).resolve_left fun he => (Nat.not_even_iff_odd.mpr he.add_one) hev
      have hse : Even (∑ i ∈ range (e + 1), p ^ i) := (Nat.even_or_odd _).resolve_right
        fun h => (Nat.not_even_iff_odd.mpr ho) (ih.mp h)
      exact hse.add_odd hp.pow

private lemma geom_sum_mod4_of_mod4_one {p : ℕ} (hp : p % 4 = 1) :
    ∀ e : ℕ, (∑ i ∈ range (e + 1), p ^ i) % 4 = (e + 1) % 4
  | 0 => by simp
  | e + 1 => by
    rw [sum_range_succ, Nat.add_mod, geom_sum_mod4_of_mod4_one hp e, Nat.pow_mod, hp, one_pow]
    norm_num

private lemma geom_sum_odd_exp_mod4_of_mod4_three {p : ℕ} (hp : p % 4 = 3) :
    ∀ k : ℕ, (∑ i ∈ range (2 * k + 2), p ^ i) % 4 = 0
  | 0 => by
    rw [show ∑ i ∈ range 2, p ^ i = 1 + p by rw [sum_range_succ, sum_range_one]; simp,
      Nat.add_mod, hp]
  | k + 1 => by
    have hstep : ∑ i ∈ range (2 * (k + 1) + 2), p ^ i =
        (∑ i ∈ range (2 * k + 2), p ^ i) + p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have hpow_even : (p ^ (2 * k + 2)) % 4 = 1 := by
      have hsq : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp]
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, Nat.pow_mod, hsq, one_pow]; norm_num
    have hpow_odd : (p ^ (2 * k + 3)) % 4 = 3 := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, _root_.pow_succ, Nat.mul_mod, hpow_even, hp]
    rw [hstep, Nat.add_mod, Nat.add_mod (∑ i ∈ range (2 * k + 2), p ^ i),
      geom_sum_odd_exp_mod4_of_mod4_three hp k, hpow_even, hpow_odd]

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ} :
    p ∣ ∏ x ∈ s, f x → ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction with
  | empty => intro h; exact absurd h hp.not_dvd_one
  | insert a s ha ih =>
    intro h; rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2; exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private lemma odd_prod_of_all_odd {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ s, Odd (f x)) : Odd (∏ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma odd_perfect_euler_form_aux_not4 {n : ℕ} (hodd : Odd n) (hperf : IsPerfect n) :
    ¬ 4 ∣ σ 1 n := fun h4 => by
  rw [hperf.2] at h4; obtain ⟨k, rfl⟩ := hodd
  have h := Nat.mod_eq_zero_of_dvd h4
  rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring, Nat.mul_add_mod] at h; norm_num at h

/-- **Euler's Odd Perfect Number Theorem:** every odd perfect number has exact form
`n = p ^ α * m ^ 2` with `p.Prime`, `p % 4 = 1`, `α % 4 = 1`, `¬ p ∣ m`, and `Odd m`. -/
theorem odd_perfect_euler_form {n : ℕ} (hodd : Odd n) (hperf : IsPerfect n) :
    ∃ p m α : ℕ, p.Prime ∧ p % 4 = 1 ∧ α % 4 = 1 ∧ ¬ p ∣ m ∧ Odd m ∧ n = p ^ α * m ^ 2 := by
  have hpos : 0 < n := hperf.1
  have hsig_prod := sigma_eq_prod_primeFactors hpos
  have hsig_not4 := odd_perfect_euler_form_aux_not4 hodd hperf
  have hex : ∃ p ∈ n.primeFactors, Even (σ 1 (p ^ n.factorization p)) := by
    by_contra hall; push Not at hall
    exact (Nat.not_even_iff_odd.mpr (hsig_prod.symm ▸ odd_prod_of_all_odd hall))
      (hperf.2 ▸ even_two_mul n)
  obtain ⟨p, hp_mem, hp_even_sig⟩ := hex
  have hpm := Nat.mem_primeFactors.mp hp_mem
  have hp_prime : p.Prime := hpm.1
  have hdvd_odd : ∀ d, d ∣ n → Odd d := fun d hd => (Nat.even_or_odd d).resolve_left fun hev =>
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hd))
  have hp_odd : Odd p := hdvd_odd p hpm.2.1
  have hother_odd_sig : ∀ q ∈ n.primeFactors.erase p, Odd (σ 1 (q ^ n.factorization q)) := fun q hq =>
    (Nat.even_or_odd _).resolve_left fun hq_even => by
      have hprod_dvd : σ 1 (p ^ n.factorization p) * σ 1 (q ^ n.factorization q) ∣ σ 1 n := by
        rw [hsig_prod, ← Finset.mul_prod_erase _ _ hp_mem, ← Finset.mul_prod_erase _ _ hq]
        exact ⟨∏ r ∈ (n.primeFactors.erase p).erase q, σ 1 (r ^ n.factorization r), by ring⟩
      exact hsig_not4 (dvd_trans (mul_dvd_mul (even_iff_two_dvd.mp hp_even_sig) (even_iff_two_dvd.mp hq_even)) hprod_dvd)
  set α := n.factorization p
  have hp_sig_not4 : ¬ 4 ∣ σ 1 (p ^ α) := fun h4 =>
    hsig_not4 (dvd_trans h4 (by rw [hsig_prod, ← Finset.mul_prod_erase _ _ hp_mem]; exact dvd_mul_right _ _))
  have hp_sig_mod4 : σ 1 (p ^ α) % 4 = 2 := by
    have h2 : (σ 1 (p ^ α) % 4) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]
      exact Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp hp_even_sig)
    have hlt : σ 1 (p ^ α) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases h4 : σ 1 (p ^ α) % 4 <;>
      first | exact absurd (Nat.dvd_of_mod_eq_zero h4) hp_sig_not4 | (norm_num at h2; done) | rfl
  have hα_odd : Odd α := (Nat.even_or_odd α).resolve_left fun hev =>
    (Nat.not_even_iff_odd.mpr (by rw [sigma_one_prime_pow hp_prime]; exact (odd_sum_odd_pow_iff hp_odd α).mpr hev)) hp_even_sig
  have hp_mod4 : p % 4 = 1 := by
    have hp_mod2 : (p % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]; exact Nat.odd_iff.mp hp_odd
    have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
    interval_cases h4 : p % 4
    · norm_num at hp_mod2
    · rfl
    · norm_num at hp_mod2
    · obtain ⟨k, hk⟩ := hα_odd
      have h0 : σ 1 (p ^ α) % 4 = 0 := by
        rw [sigma_one_prime_pow hp_prime, hk, show 2 * k + 1 + 1 = 2 * k + 2 by ring]
        exact geom_sum_odd_exp_mod4_of_mod4_three h4 k
      linarith
  have hα_mod4 : α % 4 = 1 := by
    have hadd : (α + 1) % 4 = 2 := by
      rw [← geom_sum_mod4_of_mod4_one hp_mod4 α, ← sigma_one_prime_pow hp_prime, hp_sig_mod4]
    rw [Nat.add_mod] at hadd
    have hlt : α % 4 < 4 := Nat.mod_lt α (by norm_num)
    interval_cases h4 : α % 4 <;> first | (norm_num at hadd; done) | rfl
  let m := ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q / 2)
  have hm_sq : m ^ 2 = ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
    dsimp only [m]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqm := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
    have hq_odd_sig := hother_odd_sig q hq
    rw [sigma_one_prime_pow hqm.1] at hq_odd_sig
    obtain ⟨k, hk⟩ := (odd_sum_odd_pow_iff (hdvd_odd q hqm.2.1) (n.factorization q)).mp hq_odd_sig
    rw [← pow_mul, show n.factorization q / 2 * 2 = n.factorization q by
      rw [hk, show k + k = 2 * k by ring, Nat.mul_div_cancel_left _ (by norm_num)]; ring]
  have hn_eq : n = p ^ α * m ^ 2 := by
    rw [hm_sq, show p ^ α * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q =
      ∏ q ∈ n.primeFactors, q ^ n.factorization q from
      Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hp_mem]
    exact (prod_primeFactors_pow_eq_self hpos).symm
  have hm_odd : Odd m := hdvd_odd m (hn_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self m (by norm_num)) _)
  have hp_not_dvd_m : ¬ p ∣ m := fun hpm_dvd => by
    obtain ⟨q, hq, hpdvd⟩ := prime_dvd_finset_prod hp_prime
      (hm_sq ▸ dvd_trans hpm_dvd (dvd_pow_self m (by norm_num)))
    have hqm := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
    exact (Finset.mem_erase.mp hq).1
      ((Nat.prime_dvd_prime_iff_eq hp_prime hqm.1).mp (hp_prime.dvd_of_dvd_pow hpdvd)).symm
  exact ⟨p, m, α, hp_prime, hp_mod4, hα_mod4, hp_not_dvd_m, hm_odd, hn_eq⟩

/-- Every odd perfect number satisfies `n % 4 = 1`. -/
theorem odd_perfect_mod_four {n : ℕ} (hodd : Odd n) (hperf : IsPerfect n) : n % 4 = 1 := by
  obtain ⟨p, m, α, _, hp4, _, _, hm_odd, rfl⟩ := odd_perfect_euler_form hodd hperf
  have hm_sq : m ^ 2 % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hm_odd
    rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring, Nat.mul_add_mod]
  rw [Nat.mul_mod, Nat.pow_mod, hp4, one_pow, hm_sq]; norm_num

private lemma odd_pow_add_one_dvd_geom_sum (p k : ℕ) :
    (p + 1) ∣ ∑ i ∈ range (2 * k + 2), p ^ i := by
  induction k with
  | zero =>
    rw [show ∑ i ∈ range 2, p ^ i = p + 1 by rw [sum_range_succ, sum_range_one]; simp [add_comm]]
  | succ k ih =>
    have hstep : ∑ i ∈ range (2 * (k + 1) + 2), p ^ i =
        (∑ i ∈ range (2 * k + 2), p ^ i) + p ^ (2 * k + 2) * (p + 1) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        _root_.pow_succ]; ring
    rw [hstep]; exact dvd_add ih (dvd_mul_left _ _)

/-- **Touchard's 1953 Congruence Theorem** (Holdener's elementary proof):
every odd perfect number satisfies `n % 12 = 1 ∨ n % 36 = 9`. -/
theorem odd_perfect_touchard_mod {n : ℕ} (hodd : Odd n) (hperf : IsPerfect n) :
    n % 12 = 1 ∨ n % 36 = 9 := by
  obtain ⟨p, m, α, hp_prime, hp4, hα4, hp_ndvd_m, hm_odd, hn_eq⟩ :=
    odd_perfect_euler_form hodd hperf
  have hn4 : n % 4 = 1 := odd_perfect_mod_four hodd hperf
  by_cases h3m : 3 ∣ m
  · right
    obtain ⟨k, rfl⟩ := h3m
    obtain ⟨t, ht⟩ : 9 ∣ n := by rw [hn_eq]; exact ⟨p ^ α * k ^ 2, by ring⟩
    have ht4 : t % 4 = 1 := by
      have h := congrArg (· % 4) ht; rw [hn4, Nat.mul_mod] at h
      have hlt : t % 4 < 4 := Nat.mod_lt t (by norm_num)
      interval_cases hr : t % 4 <;> first | (norm_num at h; done) | rfl
    have hdiv := Nat.div_add_mod t 4; rw [ht4] at hdiv
    rw [ht, ← hdiv, show 9 * (4 * (t / 4) + 1) = 36 * (t / 4) + 9 by ring, Nat.mul_add_mod]
  · left
    have hp_ne3 : p ≠ 3 := fun h3 => by rw [h3] at hp4; norm_num at hp4
    have hp_ndvd3 : ¬ 3 ∣ p := fun h3 =>
      hp_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp_prime).mp h3).symm
    have hp_mod3 : p % 3 = 1 := by
      have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
      interval_cases h3 : p % 3
      · exact absurd (Nat.dvd_of_mod_eq_zero h3) hp_ndvd3
      · rfl
      · exfalso
        have h3_p1 : 3 ∣ p + 1 := ⟨p / 3 + 1, by linarith [Nat.div_add_mod p 3]⟩
        obtain ⟨k, hk⟩ : ∃ k, α = 2 * k + 1 := ⟨2 * (α / 4), by linarith [Nat.div_add_mod α 4]⟩
        have h3_sig_p : 3 ∣ σ 1 (p ^ α) := by
          rw [sigma_one_prime_pow hp_prime, hk, show 2 * k + 1 + 1 = 2 * k + 2 by ring]
          exact dvd_trans h3_p1 (odd_pow_add_one_dvd_geom_sum p k)
        have hcop : Nat.Coprime (p ^ α) (m ^ 2) :=
          ((hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left α).pow_right 2
        have h3_2n : 3 ∣ 2 * n := by
          rw [← hperf.2, hn_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
          exact dvd_mul_of_dvd_left h3_sig_p _
        have h3_n : 3 ∣ n :=
          ((by norm_num : Nat.Prime 3).dvd_mul.mp h3_2n).resolve_left (by norm_num)
        rw [hn_eq] at h3_n
        rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3_n with h3p | h3m2
        · exact hp_ndvd3 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3p)
        · exact h3m ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3m2)
    have hp_mod12 : p % 12 = 1 := by
      have h4' : (p % 12) % 4 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 12)]; exact hp4
      have h3' : (p % 12) % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 12)]; exact hp_mod3
      have hlt : p % 12 < 12 := Nat.mod_lt p (by norm_num)
      interval_cases h12 : p % 12 <;>
        first | (norm_num at h4'; done) | (norm_num at h3'; done) | rfl
    have hm_sq_mod12 : m ^ 2 % 12 = 1 := by
      have hm2 : (m % 12) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 12)]; exact Nat.odd_iff.mp hm_odd
      have hm3 : (m % 12) % 3 ≠ 0 := fun h0 =>
        h3m (Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd m (by norm_num : 3 ∣ 12)]; exact h0))
      rw [Nat.pow_mod]
      have hlt : m % 12 < 12 := Nat.mod_lt m (by norm_num)
      interval_cases h12 : m % 12 <;>
        first | (norm_num at hm2; done) | (norm_num at hm3; done) | norm_num
    rw [hn_eq, Nat.mul_mod, Nat.pow_mod, hp_mod12, one_pow, hm_sq_mod12]; norm_num

/-! ## Section 4: Sylvester's 1888 Prime-Factor Floors (`4 ≤ ω(n)` and `3 ∤ n → 5 ≤ ω(n)`) -/

private lemma geom_sum_mul_pred_lt {p e : ℕ} (hp : 2 ≤ p) :
    (p - 1) * (∑ i ∈ range (e + 1), p ^ i) < p * p ^ e := by
  have h := geom_sum_mul_pred_add_one (by linarith : 1 ≤ p) e
  have hpow : p * p ^ e = p ^ (e + 1) := (_root_.pow_succ' p e).symm
  linarith

/-- Pure-`ℕ` Euler-product upper bound:
`(∏ p ∈ n.primeFactors, (p - 1)) * σ 1 n < (∏ p ∈ n.primeFactors, p) * n` for every `n ≥ 2`. -/
theorem sigma_mul_prod_pred_lt {n : ℕ} (hn : 2 ≤ n) :
    (∏ p ∈ n.primeFactors, (p - 1)) * σ 1 n < (∏ p ∈ n.primeFactors, p) * n := by
  have hpos : 0 < n := by linarith
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hn_prod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (prod_primeFactors_pow_eq_self hpos).symm
  rw [sigma_eq_prod_primeFactors hpos]
  conv_rhs => arg 2; rw [hn_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  obtain ⟨q, hq⟩ := hne
  rw [← Finset.mul_prod_erase _ _ hq, ← Finset.mul_prod_erase _ _ hq]
  have hqm := Nat.mem_primeFactors.mp hq
  have hstrict : (q - 1) * σ 1 (q ^ n.factorization q) < q * q ^ n.factorization q := by
    rw [sigma_one_prime_pow hqm.1]; exact geom_sum_mul_pred_lt hqm.1.two_le
  have hrest : ∏ p ∈ n.primeFactors.erase q, (p - 1) * σ 1 (p ^ n.factorization p) ≤
      ∏ p ∈ n.primeFactors.erase q, p * p ^ n.factorization p :=
    Finset.prod_le_prod fun p hp => by
      have hpm := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2
      rw [sigma_one_prime_pow hpm.1]; exact le_of_lt (geom_sum_mul_pred_lt hpm.1.two_le)
  have hpos_rest : 0 < ∏ p ∈ n.primeFactors.erase q, p * p ^ n.factorization p :=
    Finset.prod_pos fun p hp => by
      have hpm := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2
      exact mul_pos hpm.1.pos (pow_pos hpm.1.pos _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest) (Nat.mul_lt_mul_of_pos_right hstrict hpos_rest)

private lemma cross_mul_ratio_le {a x : ℕ} (ha : 1 ≤ a) (hax : a ≤ x) : x * (a - 1) ≤ a * (x - 1) := by
  have h1 : x * (a - 1) + x = x * a := by rw [← mul_add_one, Nat.sub_add_cancel ha]
  have h2 : a * (x - 1) + a = a * x := by rw [← mul_add_one, Nat.sub_add_cancel (le_trans ha hax)]
  linarith [mul_comm x a]

private lemma prod_le_of_set_lower_bound {k : ℕ} {S : Finset ℕ} (hm : S.card ≤ k)
    (B : Fin k → ℕ) (hB : ∀ j, 2 ≤ B j)
    (hstep : ∀ i : Fin S.card, B ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ≤ S.orderEmbOfFin rfl i) :
    (∏ p ∈ S, p) * (∏ j : Fin k, (B j - 1)) ≤ (∏ j : Fin k, B j) * (∏ p ∈ S, (p - 1)) := by
  set m := S.card; let f : Fin m → ℕ := S.orderEmbOfFin rfl
  let b : Fin m → ℕ := fun i => B ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  have hprod_S : ∀ g : ℕ → ℕ, ∏ p ∈ S, g p = ∏ i : Fin m, g (f i) := fun g =>
    (Finset.prod_bij (fun (i : Fin m) _ => f i) (fun i _ => Finset.orderEmbOfFin_mem S rfl i)
      (fun _ _ _ _ hab => (S.orderEmbOfFin rfl).injective hab)
      (fun x hx => by
        have hr : x ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := hr
        exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  rw [hprod_S (fun p => p), hprod_S (fun p => p - 1)]
  have h1 : (∏ i : Fin m, f i) * (∏ i : Fin m, (b i - 1)) ≤ (∏ i : Fin m, b i) * (∏ i : Fin m, (f i - 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => cross_mul_ratio_le (by linarith [hB ⟨i.1, lt_of_lt_of_le i.2 hm⟩]) (hstep i)
  let U : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.1 < m)
  let V : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => m ≤ j.1)
  have hdisj : Disjoint U V := Finset.disjoint_left.mpr fun j hU hV => by linarith [(Finset.mem_filter.mp hU).2, (Finset.mem_filter.mp hV).2]
  have hunion : U ∪ V = Finset.univ := by ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, U, V]; exact lt_or_ge j.1 m
  have hU_prod : ∀ g : Fin k → ℕ, ∏ i : Fin m, g ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = ∏ j ∈ U, g j := fun g =>
    Finset.prod_bij (fun (i : Fin m) _ => (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin k))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ hab => Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab))
      (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  have h2 : (∏ i : Fin m, b i) * (∏ j : Fin k, (B j - 1)) ≤ (∏ j : Fin k, B j) * (∏ i : Fin m, (b i - 1)) := by
    dsimp only [b]; rw [hU_prod B, hU_prod (fun j => B j - 1), ← hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]
    calc (∏ j ∈ U, B j) * ((∏ j ∈ U, (B j - 1)) * (∏ j ∈ V, (B j - 1)))
        = ((∏ j ∈ U, B j) * (∏ j ∈ U, (B j - 1))) * (∏ j ∈ V, (B j - 1)) := by ring
      _ ≤ ((∏ j ∈ U, B j) * (∏ j ∈ U, (B j - 1))) * (∏ j ∈ V, B j) :=
          Nat.mul_le_mul_left _ (Finset.prod_le_prod fun j _ => Nat.sub_le _ 1)
      _ = ((∏ j ∈ U, B j) * (∏ j ∈ V, B j)) * (∏ j ∈ U, (B j - 1)) := by ring
  have hpos : 0 < ∏ i : Fin m, (b i - 1) :=
    Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (by linarith [hB ⟨i.1, lt_of_lt_of_le i.2 hm⟩])
  exact Nat.le_of_mul_le_mul_left (by
    calc (∏ i : Fin m, (b i - 1)) * ((∏ i : Fin m, f i) * (∏ j : Fin k, (B j - 1)))
        = ((∏ i : Fin m, f i) * (∏ i : Fin m, (b i - 1))) * (∏ j : Fin k, (B j - 1)) := by ring
      _ ≤ ((∏ i : Fin m, b i) * (∏ i : Fin m, (f i - 1))) * (∏ j : Fin k, (B j - 1)) := Nat.mul_le_mul_right _ h1
      _ = ((∏ i : Fin m, b i) * (∏ j : Fin k, (B j - 1))) * (∏ i : Fin m, (f i - 1)) := by ring
      _ ≤ ((∏ j : Fin k, B j) * (∏ i : Fin m, (b i - 1))) * (∏ i : Fin m, (f i - 1)) := Nat.mul_le_mul_right _ h2
      _ = (∏ i : Fin m, (b i - 1)) * ((∏ j : Fin k, B j) * (∏ i : Fin m, (f i - 1))) := by ring) hpos

private lemma odd_perfect_euler_ineq {n : ℕ} (hperf : IsPerfect n) :
    2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
  have hlt := sigma_mul_prod_pred_lt (isPerfect_two_le hperf); rw [hperf.2] at hlt
  exact Nat.lt_of_mul_lt_mul_right (by linarith [mul_comm (∏ p ∈ n.primeFactors, (p - 1)) (2 * n)])

private lemma odd_prime_ge_step {a p q : ℕ} (hq : q.Prime) (ha : a ≤ p) (hlt : p < q) :
    (a = 3 → 5 ≤ q) ∧ (a = 5 → 7 ≤ q) ∧ (a = 7 → 11 ≤ q) ∧ (a = 11 → 13 ≤ q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; by_contra h; have : q = 4 := by linarith
    rw [this] at hq; norm_num at hq
  · rintro rfl; by_contra h; have : q = 6 := by linarith
    rw [this] at hq; norm_num at hq
  · rintro rfl; by_contra h
    have hq_ge8 : 8 ≤ q := by linarith
    have hq_lt11 : q < 11 := by linarith
    interval_cases q <;> norm_num at hq
  · rintro rfl; by_contra h; have : q = 12 := by linarith
    rw [this] at hq; norm_num at hq

/-- Every odd perfect number not divisible by `3` has at least `5` distinct prime factors. -/
theorem odd_perfect_five_primeFactors_of_not_three_dvd {n : ℕ}
    (hodd : Odd n) (hperf : IsPerfect n) (h3 : ¬ 3 ∣ n) :
    5 ≤ n.primeFactors.card := by
  by_contra hlt
  have hm : n.primeFactors.card ≤ 4 := by linarith
  let B : Fin 4 → ℕ := fun j => match j.1 with | 0 => 5 | 1 => 7 | 2 => 11 | _ => 13
  let g := n.primeFactors.orderEmbOfFin rfl
  have hg_ge5 : ∀ i : Fin n.primeFactors.card, (g i).Prime ∧ 5 ≤ g i := fun i => by
    have hm' := Nat.mem_primeFactors.mp (Finset.orderEmbOfFin_mem n.primeFactors rfl i)
    refine ⟨hm'.1, ?_⟩
    by_contra h5
    have hlt5 : g i < 5 := by linarith
    have h2 : 2 ≤ g i := hm'.1.two_le
    interval_cases hval : g i
    · exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hm'.2.1)
    · exact h3 hm'.2.1
    · norm_num at hm'
  have h1_ge7 : ∀ (h : 1 < n.primeFactors.card), 7 ≤ g ⟨1, h⟩ := fun h =>
    (odd_prime_ge_step (hg_ge5 ⟨1, h⟩).1 (hg_ge5 ⟨0, by linarith⟩).2
      (g.strictMono (Fin.mk_lt_mk.mpr (by norm_num)))).2.1 rfl
  have h2_ge11 : ∀ (h : 2 < n.primeFactors.card), 11 ≤ g ⟨2, h⟩ := fun h =>
    (odd_prime_ge_step (hg_ge5 ⟨2, h⟩).1 (h1_ge7 (by linarith))
      (g.strictMono (Fin.mk_lt_mk.mpr (by norm_num)))).2.2.1 rfl
  have hstep : ∀ i : Fin n.primeFactors.card, B ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ≤ g i := by
    rintro ⟨iv, hiv⟩
    have hi_lt : iv < 4 := lt_of_lt_of_le hiv hm
    interval_cases iv
    · dsimp only [B]; exact (hg_ge5 ⟨0, hiv⟩).2
    · dsimp only [B]; exact h1_ge7 hiv
    · dsimp only [B]; exact h2_ge11 hiv
    · dsimp only [B]
      exact (odd_prime_ge_step (hg_ge5 ⟨3, hiv⟩).1 (h2_ge11 (by linarith))
        (g.strictMono (Fin.mk_lt_mk.mpr (by norm_num)))).2.2.2 rfl
  have hbd := prod_le_of_set_lower_bound hm B (fun j => by fin_cases j <;> norm_num [B]) hstep
  have hBp : ∏ j : Fin 4, B j = 5005 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
  have hBmp : ∏ j : Fin 4, (B j - 1) = 2880 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
  rw [hBp, hBmp] at hbd
  have h5760 : 5760 * (∏ p ∈ n.primeFactors, (p - 1)) < (∏ p ∈ n.primeFactors, p) * 2880 := by
    linarith [odd_perfect_euler_ineq hperf]
  exact absurd (lt_of_lt_of_le h5760 hbd) (not_lt.mpr (Nat.mul_le_mul_right _ (by norm_num)))

private lemma dvd_pow_sub_one_of_dvd {a d m : ℕ} (ha : 1 ≤ a) (hd : d ∣ m) :
    (a ^ d - 1) ∣ (a ^ m - 1) := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : a ^ (d * (k + 1)) - 1 = (a ^ (d * k) - 1) * a ^ d + (a ^ d - 1) := by
      have hpow : a ^ (d * (k + 1)) = a ^ (d * k) * a ^ d := by
        rw [show d * (k + 1) = d * k + d by ring, pow_add]
      have hmul : (a ^ (d * k) - 1) * a ^ d + a ^ d = a ^ (d * k) * a ^ d := by
        calc (a ^ (d * k) - 1) * a ^ d + a ^ d = ((a ^ (d * k) - 1) + 1) * a ^ d := by ring
          _ = a ^ (d * k) * a ^ d := by rw [Nat.sub_add_cancel (one_le_pow₀ ha)]
      linarith [Nat.sub_add_cancel (one_le_pow₀ ha (n := d)),
        Nat.sub_add_cancel (one_le_pow₀ ha (n := d * (k + 1)))]
    rw [hstep]; exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

private lemma not_dvd_sigma_prime_pow_self {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬ p ∣ σ 1 (p ^ e) := fun hdvd =>
  hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd _)).mp
    (sigma_prime_pow_mul_pred_add_one hp e ▸ dvd_pow_self p (Nat.succ_ne_zero e)))

private lemma odd_pow_mod_periodic {a m d k : ℕ} (hper : a ^ d % m = 1) :
    a ^ k % m = a ^ (k % d) % m := by
  conv_lhs => rw [← Nat.div_add_mod k d, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow]
  simp

private lemma three_pow_odd_mod5_ne_one (a : ℕ) : (3 ^ (2 * a + 1)) % 5 ≠ 1 := by
  rw [odd_pow_mod_periodic (d := 4) (by norm_num)]
  have hodd : ((2 * a + 1) % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4), Nat.mul_add_mod]
  have hlt : (2 * a + 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : (2 * a + 1) % 4 <;> first | (norm_num at hodd; done) | norm_num

private lemma three_pow_odd_mod7_ne_one (a : ℕ) : (3 ^ (2 * a + 1)) % 7 ≠ 1 := by
  rw [odd_pow_mod_periodic (d := 6) (by norm_num)]
  have hodd : ((2 * a + 1) % 6) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 6), Nat.mul_add_mod]
  have hlt : (2 * a + 1) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : (2 * a + 1) % 6 <;> first | (norm_num at hodd; done) | norm_num

private lemma five_pow_mod7_eq_one_imp_three_dvd {k : ℕ} (h : (5 ^ k) % 7 = 1) : 3 ∣ k := by
  rw [odd_pow_mod_periodic (d := 6) (by norm_num)] at h
  have hlt : k % 6 < 6 := Nat.mod_lt k (by norm_num)
  have h0 : k % 6 = 0 := by interval_cases hr : k % 6 <;> first | (norm_num at h; done) | rfl
  exact dvd_trans (by norm_num : 3 ∣ 6) (Nat.dvd_of_mod_eq_zero h0)

private lemma thirteen_pow_mod5_ne_one_of_not_four_dvd {k : ℕ} (hk : k % 4 ≠ 0) :
    (13 ^ k) % 5 ≠ 1 := by
  rw [odd_pow_mod_periodic (d := 4) (by norm_num)]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  interval_cases hr : k % 4
  · exact absurd rfl hk
  all_goals norm_num

private lemma geom_sum_eleven_mod5 : ∀ e : ℕ, (∑ i ∈ range (e + 1), 11 ^ i) % 5 = (e + 1) % 5
  | 0 => by simp
  | e + 1 => by
    rw [sum_range_succ, Nat.add_mod, geom_sum_eleven_mod5 e, Nat.pow_mod]; norm_num

private lemma odd_perfect_factorization_mod4_info {n q : ℕ}
    (hodd : Odd n) (hperf : IsPerfect n) :
    (q % 4 = 3 → Even (n.factorization q)) ∧ n.factorization q % 4 ≠ 3 := by
  obtain ⟨p, m, α, hp_prime, hp4, hα4, hp_ndvd_m, _, hn_eq⟩ := odd_perfect_euler_form hodd hperf
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by linarith
    rw [this, zero_pow (by norm_num), mul_zero] at hn_eq; linarith [hperf.1]
  have hfac : n.factorization q = α * (Finsupp.single p 1 : ℕ →₀ ℕ) q + 2 * m.factorization q := by
    rw [hn_eq, Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp_prime.pos α))
      (Nat.ne_of_gt (pow_pos hm_pos 2)), Finsupp.add_apply, Nat.factorization_pow,
      Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply, hp_prime.factorization]
    simp only [smul_eq_mul]
  constructor
  · intro hq4
    have hqp : q ≠ p := fun h => by rw [h, hp4] at hq4; norm_num at hq4
    rw [hfac, Finsupp.single_eq_of_ne hqp, mul_zero, zero_add]; exact ⟨m.factorization q, by ring⟩
  · rw [hfac]
    by_cases hqp : q = p
    · subst hqp
      simp only [Finsupp.single_eq_same, mul_one, Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m,
        mul_zero, add_zero]; rw [hα4]; norm_num
    · rw [Finsupp.single_eq_of_ne hqp, mul_zero, zero_add]
      have h2 : (2 * m.factorization q % 4) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4), Nat.mul_mod_right]
      intro h3; rw [h3] at h2; norm_num at h2

/-- **Sylvester's 1888 Theorem (`4 ≤ n.primeFactors.card`):**
every odd perfect number has at least `4` distinct odd prime factors. -/
theorem odd_perfect_four_primeFactors {n : ℕ} (hodd : Odd n) (hperf : IsPerfect n) :
    4 ≤ n.primeFactors.card := by
  by_contra hlt
  have hge3 : 3 ≤ n.primeFactors.card := by
    by_contra hlt3
    have hm : n.primeFactors.card ≤ 2 := by linarith
    let B : Fin 2 → ℕ := fun j => match j.1 with | 0 => 3 | _ => 5
    let g := n.primeFactors.orderEmbOfFin rfl
    have hg : ∀ i : Fin n.primeFactors.card, (g i).Prime ∧ 3 ≤ g i := fun i => by
      have hm' := Nat.mem_primeFactors.mp (Finset.orderEmbOfFin_mem n.primeFactors rfl i)
      refine ⟨hm'.1, ?_⟩
      by_contra h3; have h2 : g i = 2 := by linarith [hm'.1.two_le]
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hm'.2.1))
    have hbd := prod_le_of_set_lower_bound hm B (fun j => by fin_cases j <;> norm_num [B]) (by
      rintro ⟨iv, hiv⟩
      have hi : iv < 2 := lt_of_lt_of_le hiv hm
      interval_cases iv
      · dsimp only [B]; exact (hg ⟨0, hiv⟩).2
      · dsimp only [B]; exact (odd_prime_ge_step (hg ⟨1, hiv⟩).1 (hg ⟨0, by linarith⟩).2
          (g.strictMono (Fin.mk_lt_mk.mpr (by norm_num)))).1 rfl)
    rw [show ∏ j : Fin 2, B j = 15 by rw [Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B],
      show ∏ j : Fin 2, (B j - 1) = 8 by rw [Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]] at hbd
    have h16 : 16 * (∏ p ∈ n.primeFactors, (p - 1)) < (∏ p ∈ n.primeFactors, p) * 8 := by
      linarith [odd_perfect_euler_ineq hperf]
    exact absurd (lt_of_lt_of_le h16 hbd) (not_lt.mpr (Nat.mul_le_mul_right _ (by norm_num)))
  have hcard : n.primeFactors.card = 3 := by linarith
  have h3_dvd : 3 ∣ n := by
    by_contra h3; linarith [odd_perfect_five_primeFactors_of_not_three_dvd hodd hperf h3]
  have h3_mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h3_dvd, Nat.ne_of_gt hperf.1⟩
  let f := n.primeFactors.orderEmbOfFin hcard
  have hf_mem : ∀ i : Fin 3, f i ∈ n.primeFactors := fun i => Finset.orderEmbOfFin_mem _ hcard i
  have hf_prime : ∀ i : Fin 3, (f i).Prime := fun i => (Nat.mem_primeFactors.mp (hf_mem i)).1
  have hf_ge3 : ∀ i : Fin 3, 3 ≤ f i := fun i => by
    by_contra hlt3; have h2 : f i = 2 := by linarith [(hf_prime i).two_le]
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ (Nat.mem_primeFactors.mp (hf_mem i)).2.1))
  have hf01 : f 0 < f 1 := f.strictMono (Fin.mk_lt_mk.mpr (by norm_num))
  have hf12 : f 1 < f 2 := f.strictMono (Fin.mk_lt_mk.mpr (by norm_num))
  have hpf_eq : n.primeFactors = {f 0, f 1, f 2} := by
    ext x; simp only [mem_insert, mem_singleton]; constructor
    · intro hx
      obtain ⟨i, rfl⟩ : x ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hx
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;> exact hf_mem _
  have hf0 : f 0 = 3 := by
    have hmem3 : 3 ∈ ({f 0, f 1, f 2} : Finset ℕ) := hpf_eq ▸ h3_mem
    simp only [mem_insert, mem_singleton] at hmem3
    rcases hmem3 with h | h | h
    · exact h.symm
    · linarith [hf_ge3 0]
    · linarith [hf_ge3 0]
  have heul := odd_perfect_euler_ineq hperf
  have h0_notMem : f 0 ∉ ({f 1, f 2} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; push Not
    exact ⟨Nat.ne_of_lt hf01, Nat.ne_of_lt (lt_trans hf01 hf12)⟩
  have h1_notMem : f 1 ∉ ({f 2} : Finset ℕ) := by
    simp only [mem_singleton]; exact Nat.ne_of_lt hf12
  rw [hpf_eq, Finset.prod_insert h0_notMem, Finset.prod_insert h1_notMem, Finset.prod_singleton,
    Finset.prod_insert h0_notMem, Finset.prod_insert h1_notMem, Finset.prod_singleton, hf0] at heul
  have hf1 : f 1 = 5 := by
    by_contra hne5
    have hf1_ge7 : 7 ≤ f 1 := by
      have hp1 := hf_prime 1; have h5 := (odd_prime_ge_step hp1 (le_of_eq hf0.symm) hf01).1 rfl
      by_contra h7; have hlt7 : f 1 < 7 := by linarith
      interval_cases h1 : f 1 <;> first | exact hne5 rfl | norm_num at hp1
    have hf2_ge11 : 11 ≤ f 2 := (odd_prime_ge_step (hf_prime 2) hf1_ge7 hf12).2.2.1 rfl
    have hmul := Nat.mul_le_mul (cross_mul_ratio_le (by norm_num) hf1_ge7)
      (cross_mul_ratio_le (by norm_num) hf2_ge11)
    set X := (f 1 - 1) * (f 2 - 1); set Y := f 1 * f 2
    have hmul' : 60 * Y ≤ 77 * X := by dsimp only [X, Y]; linarith
    have heul' : 4 * X < 3 * Y := by dsimp only [X, Y]; linarith
    linarith
  rw [hf1] at heul
  have hf2_lt16 : f 2 < 16 := by linarith [Nat.sub_add_cancel (by linarith [hf_ge3 2] : 1 ≤ f 2)]
  have hf2_gt5 : 5 < f 2 := hf1 ▸ hf12
  set q := f 2
  have hsig_eq : 2 * n = σ 1 (3 ^ n.factorization 3) * (σ 1 (5 ^ n.factorization 5) * σ 1 (q ^ n.factorization q)) := by
    rw [← hperf.2, sigma_eq_prod_primeFactors hperf.1, hpf_eq,
      Finset.prod_insert h0_notMem, Finset.prod_insert h1_notMem, Finset.prod_singleton, hf0, hf1]
  obtain ⟨a, ha⟩ := (odd_perfect_factorization_mod4_info (q := 3) hodd hperf).1 (by norm_num)
  have ha' : n.factorization 3 = 2 * a := by linarith
  have hq_prime : q.Prime := hf_prime 2
  have hnot5_sig3 : ¬ 5 ∣ σ 1 (3 ^ n.factorization 3) := fun h5 => by
    have h1 := sigma_prime_pow_mul_pred_add_one (by norm_num : Nat.Prime 3) (n.factorization 3)
    exact three_pow_odd_mod5_ne_one a
      (by rw [← ha', ← h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h5 _)])
  have h5_dvd_2n : 5 ∣ 2 * n :=
    dvd_mul_of_dvd_right (hf1 ▸ (Nat.mem_primeFactors.mp (hf_mem 1)).2.1) 2
  have hnot5_sig5 : ¬ 5 ∣ σ 1 (5 ^ n.factorization 5) :=
    not_dvd_sigma_prime_pow_self (by norm_num) _
  have h5_sigq : 5 ∣ σ 1 (q ^ n.factorization q) := by
    rw [hsig_eq] at h5_dvd_2n
    rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h5_dvd_2n with h3 | h5q
    · exact absurd h3 hnot5_sig3
    · rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h5q with h5 | hq5
      · exact absurd h5 hnot5_sig5
      · exact hq5
  interval_cases hq_val : q
  · norm_num at hq_prime
  · have h7_dvd_2n : 7 ∣ 2 * n := dvd_mul_of_dvd_right (hq_val ▸ (Nat.mem_primeFactors.mp (hf_mem 2)).2.1) 2
    rw [hsig_eq] at h7_dvd_2n
    have hnot7_sig3 : ¬ 7 ∣ σ 1 (3 ^ n.factorization 3) := fun h7 => three_pow_odd_mod7_ne_one a (by
      rw [← ha', ← sigma_prime_pow_mul_pred_add_one (by norm_num : Nat.Prime 3) (n.factorization 3),
        Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h7 _)])
    have h7_sig5 : 7 ∣ σ 1 (5 ^ n.factorization 5) :=
      (((by norm_num : Nat.Prime 7).dvd_mul.mp h7_dvd_2n).resolve_left hnot7_sig3 |>
        (by norm_num : Nat.Prime 7).dvd_mul.mp).resolve_right (not_dvd_sigma_prime_pow_self (by norm_num) _)
    have h1 := sigma_prime_pow_mul_pred_add_one (by norm_num : Nat.Prime 5) (n.factorization 5)
    have h3_dvd_exp : 3 ∣ n.factorization 5 + 1 := five_pow_mod7_eq_one_imp_three_dvd
      (by rw [← h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h7_sig5 _)])
    have h1' : 4 * σ 1 (5 ^ n.factorization 5) + 1 = 5 ^ (n.factorization 5 + 1) := h1
    have hsub : 5 ^ (n.factorization 5 + 1) - 1 = 4 * σ 1 (5 ^ n.factorization 5) := by
      linarith [Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 5) (n := n.factorization 5 + 1))]
    have h31_dvd_sig5 : 31 ∣ σ 1 (5 ^ n.factorization 5) :=
      (mul_dvd_mul_iff_left (by norm_num)).mp
        (dvd_trans (by norm_num : 4 * 31 ∣ 5 ^ 3 - 1) (hsub ▸ dvd_pow_sub_one_of_dvd (by norm_num) h3_dvd_exp))
    have h31_dvd_n : 31 ∣ n :=
      ((by norm_num : Nat.Prime 31).dvd_mul.mp (by rw [hsig_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h31_dvd_sig5 _) _)).resolve_left (by norm_num)
    have h31_mem : 31 ∈ ({3, 5, 7} : Finset ℕ) := by
      have := Nat.mem_primeFactors.mpr ⟨by norm_num, h31_dvd_n, Nat.ne_of_gt hperf.1⟩
      rw [hpf_eq, hf0, hf1] at this; exact this
    norm_num at h31_mem
  · norm_num at hq_prime
  · norm_num at hq_prime
  · norm_num at hq_prime
  · have h5_dvd_exp : 5 ∣ n.factorization 11 + 1 := Nat.dvd_of_mod_eq_zero (by
      rw [← geom_sum_eleven_mod5, ← sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; exact Nat.mod_eq_zero_of_dvd h5_sigq)
    have h1 := sigma_prime_pow_mul_pred_add_one (by norm_num : Nat.Prime 11) (n.factorization 11)
    have h1' : 10 * σ 1 (11 ^ n.factorization 11) + 1 = 11 ^ (n.factorization 11 + 1) := h1
    have hsub : 11 ^ (n.factorization 11 + 1) - 1 = 10 * σ 1 (11 ^ n.factorization 11) := by
      linarith [Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 11) (n := n.factorization 11 + 1))]
    have h3221_dvd_sig11 : 3221 ∣ σ 1 (11 ^ n.factorization 11) :=
      (mul_dvd_mul_iff_left (by norm_num)).mp
        (dvd_trans (by norm_num : 10 * 3221 ∣ 11 ^ 5 - 1) (hsub ▸ dvd_pow_sub_one_of_dvd (by norm_num) h5_dvd_exp))
    obtain ⟨r, hr_prime, hr_dvd_3221⟩ := Nat.exists_prime_and_dvd (by norm_num : 3221 ≠ 1)
    have hr_dvd_n : r ∣ n := (hr_prime.dvd_mul.mp (dvd_trans hr_dvd_3221
      (by rw [hsig_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h3221_dvd_sig11 _) _))).resolve_left fun h2 => by
        rw [(Nat.prime_dvd_prime_iff_eq hr_prime Nat.prime_two).mp h2] at hr_dvd_3221; norm_num at hr_dvd_3221
    have hr_mem : r ∈ ({3, 5, 11} : Finset ℕ) := by
      have := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_n, Nat.ne_of_gt hperf.1⟩
      rw [hpf_eq, hf0, hf1] at this; exact this
    simp only [mem_insert, mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl <;> norm_num at hr_dvd_3221
  · norm_num at hq_prime
  · have h1 := sigma_prime_pow_mul_pred_add_one (by norm_num : Nat.Prime 13) (n.factorization 13)
    have h13_mod5 : (13 ^ (n.factorization 13 + 1)) % 5 = 1 := by
      rw [← h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h5_sigq _)]
    refine thirteen_pow_mod5_ne_one_of_not_four_dvd (fun h0 => ?_) h13_mod5
    rw [Nat.add_mod] at h0; have hlt : n.factorization 13 % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : n.factorization 13 % 4 <;>
      first | (norm_num at h0; done) | exact (odd_perfect_factorization_mod4_info (q := 13) hodd hperf).2 hr
  · norm_num at hq_prime
  · norm_num at hq_prime

/-- Corollary: every odd perfect number has at least `3` distinct prime factors. -/
theorem odd_perfect_three_primeFactors {n : ℕ} (hodd : Odd n) (hperf : IsPerfect n) :
    3 ≤ n.primeFactors.card :=
  le_trans (by norm_num) (odd_perfect_four_primeFactors hodd hperf)

end ExactFlickerTheorem.Research.PegBoard125
