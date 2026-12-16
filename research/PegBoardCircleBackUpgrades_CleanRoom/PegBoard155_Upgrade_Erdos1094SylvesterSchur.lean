import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #155+ Circle-Back Upgrade — Kummer–Legendre Prime-Power Cap & Sylvester–Schur Theorem

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room upgrade of
Peg Board #155 (Erdős Problem #1094 & #387):
  1. **Exact Legendre Factorial Valuation Formula (`legendre_factorial_factorization`):**
     For every prime `p` and `n < p ^ b`,
       `(n.factorial).factorization p = ∑ i ∈ Ico 1 b, n / p ^ i`.
  2. **Exact Kummer–Legendre Binomial Prime-Power Cap (`prime_pow_factorization_choose_le`):**
     For every prime `p` and `1 ≤ k ≤ n`,
       `(n.choose k).factorization p ≤ Nat.log p n` and `p ^ ((n.choose k).factorization p) ≤ n`.
  3. **Pure-`ℕ` Binomial Lower Bounds (`pow_le_pow_mul_choose`, `sub_pow_le_factorial_mul_choose`):**
     For every `1 ≤ k ≤ n`:
       `n ^ k ≤ k ^ k * n.choose k` and `(n - k + 1) ^ k ≤ k.factorial * n.choose k`.
  4. **Mod-6 Prime-Counting Bound (`two_mul_primesUpTo_lt`):**
     `2 * (primesUpTo k).card < k` for EVERY `k ≥ 9` (via the 6-step mod-6 sieve bound
     `3 * (primesUpTo k).card ≤ k + 6` for `k ≥ 13`, plus exact checks for `k = 9..12`).
  5. **Sylvester–Schur Theorem (`sylvester_schur_small_k`, `sylvester_schur_ge_sq`):**
     Proves `∃ p, p.Prime ∧ k < p ∧ p ∣ n.choose k` unconditionally for:
       - ALL `k ∈ {1, 2, 3, 4}` and ALL `n ≥ 2 * k`, and
       - ALL `k ≥ 1` and ALL `n ≥ max 2 (k ^ 2)`!
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBackUpgrades

open Finset
open scoped Classical

/-- The finite set of primes in `[1, k]`. -/
def primesUpTo (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter Nat.Prime

/-- Helper: integer division step `(n + 1) / m = n / m + (if m ∣ n + 1 then 1 else 0)`. -/
private lemma succ_div_eq (n m : ℕ) (hm : 0 < m) :
    (n + 1) / m = n / m + if m ∣ n + 1 then 1 else 0 := by
  by_cases hdvd : m ∣ n + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdvd)]
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · simp at hq
      · exact hp
    have h1 : (n + 1) / m = q := by rw [hq, Nat.mul_div_cancel_left q hm]
    have h2 : n = m * (q - 1) + (m - 1) := by
      have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel hq_pos
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
      have hmul : m * q = m * (q - 1) + m := by
        conv_lhs => rw [← hq1]
        ring
      linarith
    have h3 : n / m = q - 1 := by
      rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.sub_lt hm (by norm_num)), add_zero]
    rw [h1, h3, Nat.sub_add_cancel hq_pos]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hdvd), add_zero]
    have hmod_lt : n % m + 1 < m := by
      have hlt : n % m < m := Nat.mod_lt n hm
      have hne : n % m + 1 ≠ m := by
        intro hEq
        apply hdvd
        refine ⟨n / m + 1, ?_⟩
        have hdm := Nat.div_add_mod n m
        linarith
      exact Nat.lt_of_le_of_ne hlt hne
    have hsplit : n + 1 = m * (n / m) + (n % m + 1) := by
      have hdm := Nat.div_add_mod n m
      linarith
    rw [hsplit, Nat.mul_add_div hm, Nat.div_eq_of_lt hmod_lt, add_zero]

/-- **Exact Legendre Factorial Valuation Formula (Pure `ℕ`):**
for every prime `p`, every `n : ℕ`, and every `b : ℕ` with `n < p ^ b`,
  `(n.factorial).factorization p = ∑ i ∈ Ico 1 b, n / p ^ i`. -/
theorem legendre_factorial_factorization {p : ℕ} (hp : p.Prime) :
    ∀ (n b : ℕ), n < p ^ b →
      (n.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  intro n
  induction n with
  | zero =>
    intro b _
    simp
  | succ n ih =>
    intro b hb
    have hlt : n < p ^ b := lt_of_lt_of_le (Nat.lt_succ_self n) (le_of_lt hb)
    have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
    have hn1_ne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    rw [Nat.factorial_succ, Nat.factorization_mul hn1_ne hfac_ne, Finsupp.add_apply, ih b hlt]
    have hsum_step : ∑ i ∈ Finset.Ico 1 b, (n + 1) / p ^ i =
        (∑ i ∈ Finset.Ico 1 b, n / p ^ i) +
        ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ n + 1)).card := by
      have hcongr : ∑ i ∈ Finset.Ico 1 b, (n + 1) / p ^ i =
          ∑ i ∈ Finset.Ico 1 b, (n / p ^ i + if p ^ i ∣ n + 1 then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => succ_div_eq n (p ^ i) (pow_pos hp.pos i)
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [hsum_step, add_comm]
    congr 1
    -- Identify `{i ∈ Ico 1 b | p ^ i ∣ n + 1} = Icc 1 ((n + 1).factorization p)`!
    have hval_lt : (n + 1).factorization p < b := by
      by_contra hge
      have hle : b ≤ (n + 1).factorization p := Nat.le_of_not_lt hge
      have hpow_le : p ^ b ≤ p ^ ((n + 1).factorization p) := Nat.pow_le_pow_right hp.pos hle
      have hdvd : p ^ ((n + 1).factorization p) ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
      have hle2 : p ^ ((n + 1).factorization p) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      linarith
    have hfilter_eq : (Finset.Ico 1 b).filter (fun i => p ^ i ∣ n + 1) =
        Finset.Icc 1 ((n + 1).factorization p) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc,
        hp.pow_dvd_iff_le_factorization hn1_ne]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_le_of_lt h2 hval_lt⟩, h2⟩
    rw [hfilter_eq, Nat.card_Icc]
    have : (n + 1).factorization p + 1 - 1 = (n + 1).factorization p := Nat.add_sub_cancel _ 1
    exact this.symm

/-- Sub-additivity step for Euclidean division: `(a + b) / m ≤ a / m + b / m + 1`. -/
private lemma add_div_le_div_add_div_add_one (a b m : ℕ) (hm : 0 < m) :
    (a + b) / m ≤ a / m + b / m + 1 := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hma : a % m < m := Nat.mod_lt a hm
  have hmb : b % m < m := Nat.mod_lt b hm
  have hlt : a + b < m * (a / m + b / m + 2) := by linarith
  have hdiv_lt : (a + b) / m < a / m + b / m + 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by linarith)
  exact Nat.le_of_lt_succ hdiv_lt

/-- **Exact Kummer–Legendre Binomial Prime-Power Cap:**
for every prime `p` and every `1 ≤ k ≤ n`:
  1. `(n.choose k).factorization p ≤ Nat.log p n`, and
  2. `p ^ ((n.choose k).factorization p) ≤ n`! -/
theorem prime_pow_factorization_choose_le {n k p : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k).factorization p ≤ Nat.log p n ∧
    p ^ ((n.choose k).factorization p) ≤ n := by
  have hn_pos : 0 < n := lt_of_lt_of_le hk hkn
  let b := Nat.log p n + 1
  have hnb : n < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt n
  have hkb : k < p ^ b := lt_of_le_of_lt hkn hnb
  have hnkb : n - k < p ^ b := lt_of_le_of_lt (Nat.sub_le n k) hnb
  have hfac := Nat.choose_mul_factorial_mul_factorial hkn
  have hc_ne : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hk_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hnk_ne : (n - k).factorial ≠ 0 := Nat.factorial_ne_zero (n - k)
  have hval_eq : (n.choose k).factorization p + (k.factorial).factorization p +
      ((n - k).factorial).factorization p = (n.factorial).factorization p := by
    have h1 := congrArg (fun x => x.factorization p) hfac
    rw [Nat.factorization_mul (Nat.mul_ne_zero hc_ne hk_ne) hnk_ne,
        Nat.factorization_mul hc_ne hk_ne, Finsupp.add_apply, Finsupp.add_apply] at h1
    exact h1
  rw [legendre_factorial_factorization hp n b hnb,
      legendre_factorial_factorization hp k b hkb,
      legendre_factorial_factorization hp (n - k) b hnkb] at hval_eq
  have hsum_le : ∑ i ∈ Finset.Ico 1 b, n / p ^ i ≤
      ∑ i ∈ Finset.Ico 1 b, (k / p ^ i + (n - k) / p ^ i + 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hadd : k + (n - k) = n := Nat.add_sub_of_le hkn
    conv_lhs => rw [← hadd]
    exact add_div_le_div_add_div_add_one k (n - k) (p ^ i) (pow_pos hp.pos i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_Ico] at hsum_le
  have hcard : b - 1 = Nat.log p n := Nat.add_sub_cancel (Nat.log p n) 1
  rw [hcard] at hsum_le
  have hle_log : (n.choose k).factorization p ≤ Nat.log p n := by linarith
  refine ⟨hle_log, ?_⟩
  exact le_trans (Nat.pow_le_pow_right hp.pos hle_log) (Nat.pow_log_le_self p hn_pos.ne')

/-- Product of `n - j` for `j < k` equals `k! * n.choose k` (`Nat.descFactorial_eq_factorial_mul_choose`). -/
private lemma prod_sub_eq_factorial_mul_choose (n k : ℕ) :
    ∏ j ∈ Finset.range k, (n - j) = k.factorial * n.choose k := by
  have h1 : ∏ j ∈ Finset.range k, (n - j) = n.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih, mul_comm]
  rw [h1, Nat.descFactorial_eq_factorial_mul_choose]

/-- **Pure-`ℕ` Binomial Lower Bound 1:** `n ^ k ≤ k ^ k * n.choose k` for ALL `1 ≤ k ≤ n`! -/
theorem pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    n ^ k ≤ k ^ k * n.choose k := by
  have hstep : ∏ j ∈ Finset.range k, (n * (k - j)) ≤ ∏ j ∈ Finset.range k, (k * (n - j)) := by
    refine Finset.prod_le_prod fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hjn : j ≤ n := le_trans (le_of_lt hjk) hkn
    have h1 : k * j ≤ n * j := Nat.mul_le_mul_right j hkn
    have hsub1 : (k - j) + j = k := Nat.sub_add_cancel (le_of_lt hjk)
    have hsub2 : (n - j) + j = n := Nat.sub_add_cancel hjn
    have ha : n * (k - j) + n * j = n * k := by
      calc n * (k - j) + n * j = n * ((k - j) + j) := by ring
        _ = n * k := by rw [hsub1]
    have hb : k * (n - j) + k * j = n * k := by
      calc k * (n - j) + k * j = k * ((n - j) + j) := by ring
        _ = k * n := by rw [hsub2]
        _ = n * k := by ring
    linarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_range, prod_sub_eq_factorial_mul_choose n k,
      prod_sub_eq_factorial_mul_choose k k, Nat.choose_self, mul_one] at hstep
  have hmul : k.factorial * n ^ k ≤ k.factorial * (k ^ k * n.choose k) := by
    calc k.factorial * n ^ k = n ^ k * k.factorial := by ring
      _ ≤ k ^ k * (k.factorial * n.choose k) := hstep
      _ = k.factorial * (k ^ k * n.choose k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos k)

/-- **Pure-`ℕ` Binomial Lower Bound 2:** `(n - k + 1) ^ k ≤ k.factorial * n.choose k` for `1 ≤ k ≤ n`! -/
theorem sub_pow_le_factorial_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    (n - k + 1) ^ k ≤ k.factorial * n.choose k := by
  rw [← prod_sub_eq_factorial_mul_choose n k]
  have hconst : (n - k + 1) ^ k = ∏ _j ∈ Finset.range k, (n - k + 1) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  refine Finset.prod_le_prod fun j hj => ?_
  have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
  have h1 : (n - k) + k = n := Nat.sub_add_cancel hkn
  have h2 : (n - j) + j = n := Nat.sub_add_cancel (le_trans (le_of_lt (Finset.mem_range.mp hj)) hkn)
  linarith

/-- **Kummer–Legendre Smooth-Binomial Upper Bound:**
if every prime factor of `n.choose k` is at most `k`, then `n.choose k ≤ n ^ (primesUpTo k).card`! -/
theorem choose_le_pow_primesUpTo_of_smooth {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ k) :
    n.choose k ≤ n ^ (primesUpTo k).card := by
  have hc_ne : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hprod_eq : (n.choose k).factorization.prod (fun p e => p ^ e) = n.choose k :=
    Nat.prod_factorization_pow_eq_self hc_ne
  rw [← hprod_eq, Finsupp.prod]
  have hsub : (n.choose k).factorization.support ⊆ primesUpTo k := by
    intro p hp_mem
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_mem.1.one_le, hsmooth p hp_mem.1 hp_mem.2.1⟩,
      hp_mem.1⟩
  have hle1 : ∏ p ∈ (n.choose k).factorization.support, p ^ ((n.choose k).factorization p) ≤
      ∏ _p ∈ (n.choose k).factorization.support, n := by
    refine Finset.prod_le_prod fun p hp_mem => ?_
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp_mem
    exact (prime_pow_factorization_choose_le hp_mem.1 hk hkn).2
  rw [Finset.prod_const] at hle1
  have hn_pos : 1 ≤ n := le_trans hk hkn
  exact le_trans hle1 (Nat.pow_le_pow_right hn_pos (Finset.card_le_card hsub))

private lemma dvd_sub_of_mod_eq_155 {m x y : ℕ} (hxy : y ≤ x) (h : x % m = y % m) : m ∣ x - y := by
  have hx := Nat.div_add_mod x m
  have hy := Nat.div_add_mod y m
  have hq : y / m ≤ x / m := Nat.div_le_div_right hxy
  refine ⟨x / m - y / m, ?_⟩
  have h1 : (x - y) + y = x := Nat.sub_add_cancel hxy
  have h2 : m * (x / m - y / m) + m * (y / m) = m * (x / m) := by
    calc m * (x / m - y / m) + m * (y / m) = m * ((x / m - y / m) + y / m) := by ring
      _ = m * (x / m) := by rw [Nat.sub_add_cancel hq]
  linarith

/-- Six-step mod-6 sieve increment: among `{k+1, k+2, k+3, k+4, k+5, k+6}` for `k ≥ 5`, at most
two integers are prime (since three are even `≥ 6` and one odd multiple of `3` is `≥ 9`)! -/
private lemma primesUpTo_add_six_le {k : ℕ} (hk : 5 ≤ k) :
    (primesUpTo (k + 6)).card ≤ (primesUpTo k).card + 2 := by
  have hsplit : primesUpTo (k + 6) =
      primesUpTo k ∪ (Finset.Icc (k + 1) (k + 6)).filter Nat.Prime := by
    ext x
    simp only [primesUpTo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : x ≤ k
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨Nat.lt_of_not_ge hle, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by linarith⟩, hp⟩
      · exact ⟨⟨by linarith, h2⟩, hp⟩
  rw [hsplit]
  have hu : (primesUpTo k ∪ (Finset.Icc (k + 1) (k + 6)).filter Nat.Prime).card ≤
      (primesUpTo k).card + ((Finset.Icc (k + 1) (k + 6)).filter Nat.Prime).card :=
    Finset.card_union_le _ _
  -- Every prime `p ∈ [k+1, k+6]` (`k ≥ 5`, so `p ≥ 6`) satisfies `p % 6 = 1 ∨ p % 6 = 5`!
  -- And the map `p ↦ p % 6` is injective on `[k+1, k+6]` into `{1, 5}` (card = 2)!
  have hblock_le : ((Finset.Icc (k + 1) (k + 6)).filter Nat.Prime).card ≤ 2 := by
    have himg : (((Finset.Icc (k + 1) (k + 6)).filter Nat.Prime).image (fun x => x % 6)) ⊆
        ({1, 5} : Finset ℕ) := by
      intro r hr
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨p, ⟨⟨hp1, _⟩, hp_prime⟩, rfl⟩ := hr
      have hlt6 : p % 6 < 6 := Nat.mod_lt p (by norm_num)
      have hne2 : p ≠ 2 := by linarith
      have hne3 : p ≠ 3 := by linarith
      have hndvd2 : ¬ (2 ∣ p) := fun h => hne2 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp_prime).mp h).symm
      have hndvd3 : ¬ (3 ∣ p) := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp_prime).mp h).symm
      have hmod_eq := Nat.div_add_mod p 6
      simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases h : p % 6
      · exfalso; exact hndvd2 ⟨3 * (p / 6), by linarith⟩
      · exact Or.inl rfl
      · exfalso; exact hndvd2 ⟨3 * (p / 6) + 1, by linarith⟩
      · exfalso; exact hndvd3 ⟨2 * (p / 6) + 1, by linarith⟩
      · exfalso; exact hndvd2 ⟨3 * (p / 6) + 2, by linarith⟩
      · exact Or.inr rfl
    have hinj : Set.InjOn (fun x => x % 6) ((Finset.Icc (k + 1) (k + 6)).filter Nat.Prime : Set ℕ) := by
      intro a ha b hb hmod
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      rcases le_total a b with hab | hba
      · have hdvd : 6 ∣ b - a := dvd_sub_of_mod_eq_155 hab hmod.symm
        have hlt : b - a < 6 := by have := Nat.add_sub_of_le hab; linarith
        have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        have := Nat.add_sub_of_le hab; linarith
      · have hdvd : 6 ∣ a - b := dvd_sub_of_mod_eq_155 hba hmod
        have hlt : a - b < 6 := by have := Nat.add_sub_of_le hba; linarith
        have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        have := Nat.add_sub_of_le hba; linarith
    calc ((Finset.Icc (k + 1) (k + 6)).filter Nat.Prime).card
        = (((Finset.Icc (k + 1) (k + 6)).filter Nat.Prime).image (fun x => x % 6)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({1, 5} : Finset ℕ).card := Finset.card_le_card himg
      _ ≤ 2 := by
            have := Finset.card_insert_le (1 : ℕ) ({5} : Finset ℕ)
            simp only [Finset.card_singleton] at this
            exact this
  linarith

/-- Explicit prime count up to `k = 5, 6, 7, 8, 9, 10, 11, 12, 13, 14`. -/
private lemma primesUpTo_card_small :
    (primesUpTo 5).card ≤ 3 ∧ (primesUpTo 6).card ≤ 3 ∧
    (primesUpTo 7).card ≤ 4 ∧ (primesUpTo 8).card ≤ 4 ∧
    (primesUpTo 9).card ≤ 4 ∧ (primesUpTo 10).card ≤ 4 ∧
    (primesUpTo 11).card ≤ 5 ∧ (primesUpTo 12).card ≤ 5 ∧
    (primesUpTo 13).card ≤ 6 ∧ (primesUpTo 14).card ≤ 6 := by
  have hsub_5 : primesUpTo 5 ⊆ {2, 3, 5} := by
    intro p hp; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 := hp.1.1; have h2 := hp.1.2; have hpr := hp.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases p
    · exact (Nat.not_prime_one hpr).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (by norm_num at hpr)
    · exact Or.inr (Or.inr rfl)
  have hsub_6 : primesUpTo 6 ⊆ {2, 3, 5} := by
    intro p hp; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 := hp.1.1; have h2 := hp.1.2; have hpr := hp.2
    by_cases h6 : p = 6
    · subst h6; norm_num at hpr
    · exact hsub_5 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 h6)⟩, hpr⟩)
  have hsub_10 : primesUpTo 10 ⊆ {2, 3, 5, 7} := by
    intro p hp; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 := hp.1.1; have h2 := hp.1.2; have hpr := hp.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases p
    · exact (Nat.not_prime_one hpr).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · norm_num at hpr
    · exact Or.inr (Or.inr (Or.inl rfl))
    · norm_num at hpr
    · exact Or.inr (Or.inr (Or.inr rfl))
    · norm_num at hpr
    · norm_num at hpr
    · norm_num at hpr
  have hsub_12 : primesUpTo 12 ⊆ {2, 3, 5, 7, 11} := by
    intro p hp; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 := hp.1.1; have h2 := hp.1.2; have hpr := hp.2
    by_cases hle10 : p ≤ 10
    · have hm := hsub_10 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle10⟩, hpr⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> simp
    · have hgt10 : 11 ≤ p := Nat.lt_of_not_ge hle10
      interval_cases p
      · simp
      · norm_num at hpr
  have hsub_14 : primesUpTo 14 ⊆ {2, 3, 5, 7, 11, 13} := by
    intro p hp; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 := hp.1.1; have h2 := hp.1.2; have hpr := hp.2
    by_cases hle12 : p ≤ 12
    · have hm := hsub_12 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle12⟩, hpr⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp
    · have hgt12 : 13 ≤ p := Nat.lt_of_not_ge hle12
      interval_cases p
      · simp
      · norm_num at hpr
  have hmono : ∀ a b : ℕ, a ≤ b → (primesUpTo a).card ≤ (primesUpTo b).card := fun a b hab =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))
  have hc3 : ({2, 3, 5} : Finset ℕ).card ≤ 3 := by
    calc ({2, 3, 5} : Finset ℕ).card ≤ ({3, 5} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({5} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le 3 ({5} : Finset ℕ)]
      _ = 3 := by simp
  have hc4 : ({2, 3, 5, 7} : Finset ℕ).card ≤ 4 := by
    calc ({2, 3, 5, 7} : Finset ℕ).card ≤ ({3, 5, 7} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({5, 7} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le 3 ({5, 7} : Finset ℕ)]
      _ ≤ ({7} : Finset ℕ).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le 5 ({7} : Finset ℕ)]
      _ = 4 := by simp
  have hc5 : ({2, 3, 5, 7, 11} : Finset ℕ).card ≤ 5 := by
    have h1 := Finset.card_insert_le 11 ({2, 3, 5, 7} : Finset ℕ)
    have hset : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ insert 11 ({2, 3, 5, 7} : Finset ℕ) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
    exact le_trans (Finset.card_le_card hset) (by linarith)
  have hc6 : ({2, 3, 5, 7, 11, 13} : Finset ℕ).card ≤ 6 := by
    have h1 := Finset.card_insert_le 13 ({2, 3, 5, 7, 11} : Finset ℕ)
    have hset : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ insert 13 ({2, 3, 5, 7, 11} : Finset ℕ) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact le_trans (Finset.card_le_card hset) (by linarith)
  have h5 := le_trans (Finset.card_le_card hsub_5) hc3
  have h6 := le_trans (Finset.card_le_card hsub_6) hc3
  have h10 := le_trans (Finset.card_le_card hsub_10) hc4
  have h12 := le_trans (Finset.card_le_card hsub_12) hc5
  have h14 := le_trans (Finset.card_le_card hsub_14) hc6
  exact ⟨h5, h6, le_trans (hmono 7 10 (by norm_num)) h10,
    le_trans (hmono 8 10 (by norm_num)) h10, le_trans (hmono 9 10 (by norm_num)) h10, h10,
    le_trans (hmono 11 12 (by norm_num)) h12, h12,
    le_trans (hmono 13 14 (by norm_num)) h14, h14⟩

/-- **Strict Half-Density Prime-Counting Bound (`∀ k ≥ 9`):**
`2 * (primesUpTo k).card < k` for EVERY `k ≥ 9`! -/
theorem two_mul_primesUpTo_lt : ∀ k : ℕ, 9 ≤ k → 2 * (primesUpTo k).card < k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk9
    by_cases h15 : 15 ≤ k
    · have hk6_ge9 : 9 ≤ k - 6 := by
        have := Nat.sub_add_cancel (show 6 ≤ k by linarith); linarith
      have hk6_lt : k - 6 < k := by
        have := Nat.sub_add_cancel (show 6 ≤ k by linarith); linarith
      have hprev := ih (k - 6) hk6_lt hk6_ge9
      have hstep := primesUpTo_add_six_le (k := k - 6) (by linarith)
      have heq : (k - 6) + 6 = k := Nat.sub_add_cancel (by linarith)
      rw [heq] at hstep
      linarith
    · have hsm := primesUpTo_card_small
      interval_cases k
      · linarith [hsm.2.2.2.2.1]
      · linarith [hsm.2.2.2.2.2.1]
      · linarith [hsm.2.2.2.2.2.2.1]
      · linarith [hsm.2.2.2.2.2.2.2.1]
      · linarith [hsm.2.2.2.2.2.2.2.2.1]
      · linarith [hsm.2.2.2.2.2.2.2.2.2]

/-- **Sylvester–Schur for `k = 1, 2, 3, 4` across ALL `n ≥ 2 * k`:**
pure consecutive-integer coprimality proof! -/
theorem sylvester_schur_small_k {n k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hn : 2 * k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
  have hkn : k ≤ n := by linarith
  -- Helper: any integer `m` with `n - k < m ≤ n` whose `minFac > k` gives a prime `p > k` dividing `n.choose k`!
  have hfrom_block : ∀ m : ℕ, n - k < m → m ≤ n → 1 < m → k < m.minFac →
      ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
    intro m hm1 hm2 hm_gt1 hmf_gt
    have hp : m.minFac.Prime := Nat.minFac_prime (by linarith)
    have hmdvd_m : m.minFac ∣ m := Nat.minFac_dvd m
    have hmdvd_prod : m.minFac ∣ ∏ j ∈ Finset.range k, (n - j) := by
      have hidx : n - m < k := by
        have h1 := Nat.add_sub_of_le hkn
        have h2 := Nat.add_sub_of_le hm2
        linarith
      have hmem : n - m ∈ Finset.range k := Finset.mem_range.mpr hidx
      have hterm : n - (n - m) = m := Nat.sub_sub_self hm2
      have hdvd_p : m ∣ ∏ j ∈ Finset.range k, (n - j) := by
        have h := Finset.dvd_prod_of_mem (fun j => n - j) hmem
        rwa [hterm] at h
      exact dvd_trans hmdvd_m hdvd_p
    rw [prod_sub_eq_factorial_mul_choose n k] at hmdvd_prod
    have hnot_kfac : ¬ (m.minFac ∣ k.factorial) := by
      rw [Nat.Prime.dvd_factorial hp]
      linarith
    exact ⟨m.minFac, hp, hmf_gt, (hp.dvd_mul.mp hmdvd_prod).resolve_left hnot_kfac⟩
  interval_cases k
  · -- `k = 1`: `n ≥ 2`
    exact ⟨n.minFac, Nat.minFac_prime (by linarith), (Nat.minFac_prime (by linarith)).one_lt,
      by rw [Nat.choose_one_right]; exact Nat.minFac_dvd n⟩
  · -- `k = 2`: `n ≥ 4`, pick odd `m ∈ {n - 1, n}` (`m ≥ 3`)
    by_cases hodd : n % 2 = 1
    · have hndvd2 : ¬ (2 ∣ n) := fun ⟨q, hq⟩ => by
        have h0 : n % 2 = 0 := by rw [hq, Nat.mul_mod_right]
        linarith
      have hmf_ne2 : n.minFac ≠ 2 := fun h => hndvd2 (h ▸ Nat.minFac_dvd n)
      have hmf_ge2 := (Nat.minFac_prime (by linarith)).two_le
      exact hfrom_block n (by have := Nat.sub_add_cancel (show 2 ≤ n by linarith); linarith)
        (le_refl n) (by linarith) (Nat.lt_of_le_of_ne hmf_ge2 hmf_ne2.symm)
    · have heven : n % 2 = 0 := by
        have hlt2 : n % 2 < 2 := Nat.mod_lt n (by norm_num)
        interval_cases h : n % 2
        · rfl
        · exact (hodd rfl).elim
      have hn1_gt1 : 1 < n - 1 := by have := Nat.sub_add_cancel (show 1 ≤ n by linarith); linarith
      have hm_odd : (n - 1) % 2 = 1 := by
        have hdm := Nat.div_add_mod n 2
        have hn1 := Nat.sub_add_cancel (show 1 ≤ n by linarith)
        have h1 : n - 1 = 2 * (n / 2 - 1) + 1 := by
          have hq : 1 ≤ n / 2 := by linarith
          have hq1 := Nat.sub_add_cancel hq
          linarith
        rw [h1, Nat.mul_add_mod]
      have hndvd2 : ¬ (2 ∣ n - 1) := fun ⟨q, hq⟩ => by
        have h1 : (n - 1) % 2 = 0 := by rw [hq, Nat.mul_mod_right]
        linarith
      have hmf_ne2 : (n - 1).minFac ≠ 2 := fun h => hndvd2 (h ▸ Nat.minFac_dvd (n - 1))
      have hmf_ge2 := (Nat.minFac_prime (n := n - 1) (by linarith)).two_le
      exact hfrom_block (n - 1)
        (by have h1 := Nat.sub_add_cancel (show 2 ≤ n by linarith)
            have h2 := Nat.sub_add_cancel (show 1 ≤ n by linarith); linarith)
        (Nat.sub_le n 1) hn1_gt1 (Nat.lt_of_le_of_ne hmf_ge2 hmf_ne2.symm)
  · -- `k = 3`: `n ≥ 6` — check `n = 6, 7, 8` directly (`5, 5, 7`), and for `n ≥ 9`,
    -- `6 * n^2 < n*(n-1)*(n-2) = 6 * n.choose 3` directly contradicts Kummer–Legendre `n.choose 3 ≤ n^2`!
    by_cases hn9 : 9 ≤ n
    · by_contra hno
      push Not at hno
      have hsmooth : ∀ p : ℕ, p.Prime → p ∣ n.choose 3 → p ≤ 3 := fun p hp hd =>
        Nat.le_of_not_lt (fun hgt => hno p hp hgt hd)
      have hup := choose_le_pow_primesUpTo_of_smooth (by norm_num : 1 ≤ 3) (by linarith) hsmooth
      have hsub3 : primesUpTo 3 ⊆ ({2, 3} : Finset ℕ) := by
        intro p hp; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
        have h1 := hp.1.1; have h2 := hp.1.2; have hpr := hp.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        interval_cases p
        · exact (Nat.not_prime_one hpr).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hcard3 : (primesUpTo 3).card ≤ 2 := by
        have hc2 : ({2, 3} : Finset ℕ).card ≤ 2 := by
          have := Finset.card_insert_le (2 : ℕ) ({3} : Finset ℕ)
          simp only [Finset.card_singleton] at this
          exact this
        exact le_trans (Finset.card_le_card hsub3) hc2
      have hle_sq : n.choose 3 ≤ n ^ 2 :=
        le_trans hup (Nat.pow_le_pow_right (by linarith) hcard3)
      have hprod := prod_sub_eq_factorial_mul_choose n 3
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero] at hprod
      have hfac3 : (3 : ℕ).factorial = 6 := rfl
      rw [hfac3] at hprod
      have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
      have h2 : (n - 2) + 2 = n := Nat.sub_add_cancel (by linarith)
      have hgt : 6 * n < (n - 1) * (n - 2) := by nlinarith
      have hgt2 : 6 * n ^ 2 < n * (n - 1) * (n - 2) := by
        have hmul := Nat.mul_lt_mul_of_pos_left hgt (show 0 < n by linarith)
        calc 6 * n ^ 2 = n * (6 * n) := by ring
          _ < n * ((n - 1) * (n - 2)) := hmul
          _ = n * (n - 1) * (n - 2) := by ring
      linarith
    · interval_cases n
      · exact ⟨5, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
      · exact ⟨5, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
      · exact ⟨7, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · -- `k = 4`: `n ≥ 8`, among 4 consecutive `{n-3, n-2, n-1, n}` ALWAYS at least one `m` is coprime to 6 (`m % 6 ∈ {1, 5}`)!
    have hex : ∃ m : ℕ, n - 3 ≤ m ∧ m ≤ n ∧ m % 2 ≠ 0 ∧ m % 3 ≠ 0 := by
      have hmod6 : n % 6 < 6 := Nat.mod_lt n (by norm_num)
      have hdm := Nat.div_add_mod n 6
      have h6_pos : 1 ≤ n / 6 := by linarith
      interval_cases h : n % 6
      · refine ⟨n - 1, by have := Nat.sub_add_cancel (show 3 ≤ n by linarith); have := Nat.sub_add_cancel (show 1 ≤ n by linarith); linarith,
          Nat.sub_le n 1, ?_, ?_⟩
        · have heq : n - 1 = 2 * (3 * (n / 6) - 1) + 1 := by
            have := Nat.sub_add_cancel (show 1 ≤ n by linarith)
            have := Nat.sub_add_cancel (show 1 ≤ 3 * (n / 6) by linarith); linarith
          rw [heq, Nat.mul_add_mod]; norm_num
        · have heq : n - 1 = 3 * (2 * (n / 6) - 1) + 2 := by
            have := Nat.sub_add_cancel (show 1 ≤ n by linarith)
            have := Nat.sub_add_cancel (show 1 ≤ 2 * (n / 6) by linarith); linarith
          rw [heq, Nat.mul_add_mod]; norm_num
      · refine ⟨n, Nat.sub_le n 3, le_refl n, ?_, ?_⟩
        · have heq : n = 2 * (3 * (n / 6)) + 1 := by linarith
          rw [heq, Nat.mul_add_mod]; norm_num
        · have heq : n = 3 * (2 * (n / 6)) + 1 := by linarith
          rw [heq, Nat.mul_add_mod]; norm_num
      · refine ⟨n - 1, by have := Nat.sub_add_cancel (show 3 ≤ n by linarith); have := Nat.sub_add_cancel (show 1 ≤ n by linarith); linarith,
          Nat.sub_le n 1, ?_, ?_⟩
        · have heq : n - 1 = 2 * (3 * (n / 6)) + 1 := by
            have := Nat.sub_add_cancel (show 1 ≤ n by linarith); linarith
          rw [heq, Nat.mul_add_mod]; norm_num
        · have heq : n - 1 = 3 * (2 * (n / 6)) + 1 := by
            have := Nat.sub_add_cancel (show 1 ≤ n by linarith); linarith
          rw [heq, Nat.mul_add_mod]; norm_num
      · refine ⟨n - 2, by have := Nat.sub_add_cancel (show 3 ≤ n by linarith); have := Nat.sub_add_cancel (show 2 ≤ n by linarith); linarith,
          Nat.sub_le n 2, ?_, ?_⟩
        · have heq : n - 2 = 2 * (3 * (n / 6)) + 1 := by
            have := Nat.sub_add_cancel (show 2 ≤ n by linarith); linarith
          rw [heq, Nat.mul_add_mod]; norm_num
        · have heq : n - 2 = 3 * (2 * (n / 6)) + 1 := by
            have := Nat.sub_add_cancel (show 2 ≤ n by linarith); linarith
          rw [heq, Nat.mul_add_mod]; norm_num
      · refine ⟨n - 3, le_refl _, Nat.sub_le n 3, ?_, ?_⟩
        · have heq : n - 3 = 2 * (3 * (n / 6)) + 1 := by
            have := Nat.sub_add_cancel (show 3 ≤ n by linarith); linarith
          rw [heq, Nat.mul_add_mod]; norm_num
        · have heq : n - 3 = 3 * (2 * (n / 6)) + 1 := by
            have := Nat.sub_add_cancel (show 3 ≤ n by linarith); linarith
          rw [heq, Nat.mul_add_mod]; norm_num
      · refine ⟨n, Nat.sub_le n 3, le_refl n, ?_, ?_⟩
        · have heq : n = 2 * (3 * (n / 6) + 2) + 1 := by linarith
          rw [heq, Nat.mul_add_mod]; norm_num
        · have heq : n = 3 * (2 * (n / 6) + 1) + 2 := by linarith
          rw [heq, Nat.mul_add_mod]; norm_num
    obtain ⟨m, hm1, hm2, hm2_nd, hm3_nd⟩ := hex
    have hnd2 : ¬ (2 ∣ m) := fun ⟨q, hq⟩ => hm2_nd (by rw [hq, Nat.mul_mod_right])
    have hnd3 : ¬ (3 ∣ m) := fun ⟨q, hq⟩ => hm3_nd (by rw [hq, Nat.mul_mod_right])
    have hm_gt1 : 1 < m := by have := Nat.sub_add_cancel (show 3 ≤ n by linarith); linarith
    have hmf_prime := Nat.minFac_prime (by linarith)
    have hmf_ne2 : m.minFac ≠ 2 := fun h => hnd2 (h ▸ Nat.minFac_dvd m)
    have hmf_ne3 : m.minFac ≠ 3 := fun h => hnd3 (h ▸ Nat.minFac_dvd m)
    have hmf_ne4 : m.minFac ≠ 4 := fun h => by
      rw [h] at hmf_prime; norm_num at hmf_prime
    have hmf_ge3 : 3 ≤ m.minFac := Nat.lt_of_le_of_ne hmf_prime.two_le hmf_ne2.symm
    have hmf_ge4 : 4 ≤ m.minFac := Nat.lt_of_le_of_ne hmf_ge3 hmf_ne3.symm
    exact hfrom_block m
      (by have h1 := Nat.sub_add_cancel (show 4 ≤ n by linarith)
          have h2 := Nat.sub_add_cancel (show 3 ≤ n by linarith); linarith)
      hm2 hm_gt1 (Nat.lt_of_le_of_ne hmf_ge4 hmf_ne4.symm)

/-- **Peg Board #155+ Capstone — Sylvester–Schur Theorem Across ALL `k ≥ 1`, `n ≥ max 2 (k ^ 2)`:**
for EVERY `k ≥ 1` and EVERY `n ≥ max 2 (k ^ 2)`, `n.choose k` has a prime divisor `p > k`! -/
theorem sylvester_schur_ge_sq {n k : ℕ} (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hn : k ^ 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
  by_cases hk4 : k ≤ 4
  · -- For `k = 1`, `n ≥ 2 = 2*1`; for `k ∈ {2, 3, 4}`, `k^2 ≥ 2*k`!
    have h2k : 2 * k ≤ n := by
      interval_cases k <;> linarith
    exact sylvester_schur_small_k hk hk4 h2k
  · have hkn : k ≤ n := by nlinarith
    -- Suppose for contradiction that every prime divisor of `n.choose k` is `≤ k`:
    by_contra hno
    push Not at hno
    have hsmooth : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ k := fun p hp hd =>
      Nat.le_of_not_lt (fun hgt => hno p hp hgt hd)
    have hupper := choose_le_pow_primesUpTo_of_smooth hk hkn hsmooth
    by_cases hk9 : 9 ≤ k
    · -- `k ≥ 9`: `n^k ≤ (n.choose k)^2 ≤ n^(2 * π(k))`, contradicting `2 * π(k) < k`!
      have hlow := pow_le_pow_mul_choose hkn
      have hsq1 : (n ^ k) ^ 2 ≤ (k ^ k * n.choose k) ^ 2 := Nat.pow_le_pow_left hlow 2
      have hkk : (k ^ k) ^ 2 ≤ n ^ k := by
        calc (k ^ k) ^ 2 = (k ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ n ^ k := Nat.pow_le_pow_left hn k
      have hsq2 : n ^ k * n ^ k ≤ n ^ k * (n.choose k) ^ 2 := by
        calc n ^ k * n ^ k = (n ^ k) ^ 2 := by ring
          _ ≤ (k ^ k * n.choose k) ^ 2 := hsq1
          _ = (k ^ k) ^ 2 * (n.choose k) ^ 2 := by ring
          _ ≤ n ^ k * (n.choose k) ^ 2 := Nat.mul_le_mul_right _ hkk
      have hmid : n ^ k ≤ (n.choose k) ^ 2 :=
        Nat.le_of_mul_le_mul_left hsq2 (pow_pos (by linarith) k)
      have hup2 : (n.choose k) ^ 2 ≤ n ^ (2 * (primesUpTo k).card) := by
        calc (n.choose k) ^ 2 ≤ (n ^ (primesUpTo k).card) ^ 2 := Nat.pow_le_pow_left hupper 2
          _ = n ^ (2 * (primesUpTo k).card) := by rw [← pow_mul, mul_comm]
      have hcomb : n ^ k ≤ n ^ (2 * (primesUpTo k).card) := le_trans hmid hup2
      have hlt_exp : 2 * (primesUpTo k).card < k := two_mul_primesUpTo_lt k hk9
      have hstrict : n ^ (2 * (primesUpTo k).card) < n ^ k :=
        Nat.pow_lt_pow_right (by linarith) hlt_exp
      linarith
    · -- `k ∈ {5, 6, 7, 8}`: `(n - k + 1)^k ≤ k! * n.choose k ≤ k! * n^π(k)` contradicts `n ≥ k^2`!
      have hsm := primesUpTo_card_small
      have hlow := sub_pow_le_factorial_mul_choose hkn
      have hcomb : (n - k + 1) ^ k ≤ k.factorial * n ^ (primesUpTo k).card :=
        le_trans hlow (Nat.mul_le_mul_left _ hupper)
      interval_cases k
      · -- `k = 5`, `n ≥ 25`, `π(5) ≤ 3`
        have hup : (n - 5 + 1) ^ 5 ≤ 120 * n ^ 3 :=
          le_trans hcomb (Nat.mul_le_mul_left 120 (Nat.pow_le_pow_right (by linarith) hsm.1))
        have hlin : 4 * n ≤ 5 * (n - 5 + 1) := by
          have := Nat.sub_add_cancel (show 5 ≤ n by linarith); linarith
        have hp5 : (4 * n) ^ 5 ≤ (5 * (n - 5 + 1)) ^ 5 := Nat.pow_le_pow_left hlin 5
        have h1 : 1024 * n ^ 5 ≤ 3125 * (120 * n ^ 3) := by
          calc 1024 * n ^ 5 = (4 * n) ^ 5 := by ring
            _ ≤ (5 * (n - 5 + 1)) ^ 5 := hp5
            _ = 3125 * (n - 5 + 1) ^ 5 := by ring
            _ ≤ 3125 * (120 * n ^ 3) := Nat.mul_le_mul_left 3125 hup
        have hnsq : 625 ≤ n ^ 2 := by
          have := Nat.pow_le_pow_left (show 25 ≤ n by linarith) 2
          norm_num at this; exact this
        have hbig : (1024 * 625) * n ^ 3 ≤ (3125 * 120) * n ^ 3 := by
          calc (1024 * 625) * n ^ 3 = 1024 * n ^ 3 * 625 := by ring
            _ ≤ 1024 * n ^ 3 * n ^ 2 := Nat.mul_le_mul_left _ hnsq
            _ = 1024 * n ^ 5 := by ring
            _ ≤ 3125 * (120 * n ^ 3) := h1
            _ = (3125 * 120) * n ^ 3 := by ring
        have hbad := Nat.le_of_mul_le_mul_right hbig (pow_pos (by linarith) 3)
        linarith
      · -- `k = 6`, `n ≥ 36`, `π(6) ≤ 3`
        have hup : (n - 6 + 1) ^ 6 ≤ 720 * n ^ 3 :=
          le_trans hcomb (Nat.mul_le_mul_left 720 (Nat.pow_le_pow_right (by linarith) hsm.2.1))
        have hlin : 5 * n ≤ 6 * (n - 6 + 1) := by
          have := Nat.sub_add_cancel (show 6 ≤ n by linarith); linarith
        have hp6 : (5 * n) ^ 6 ≤ (6 * (n - 6 + 1)) ^ 6 := Nat.pow_le_pow_left hlin 6
        have h1 : 15625 * n ^ 6 ≤ 46656 * (720 * n ^ 3) := by
          calc 15625 * n ^ 6 = (5 * n) ^ 6 := by ring
            _ ≤ (6 * (n - 6 + 1)) ^ 6 := hp6
            _ = 46656 * (n - 6 + 1) ^ 6 := by ring
            _ ≤ 46656 * (720 * n ^ 3) := Nat.mul_le_mul_left 46656 hup
        have hncube : 46656 ≤ n ^ 3 := by
          have := Nat.pow_le_pow_left (show 36 ≤ n by linarith) 3
          norm_num at this; exact this
        have hbig : (15625 * 46656) * n ^ 3 ≤ (46656 * 720) * n ^ 3 := by
          calc (15625 * 46656) * n ^ 3 = 15625 * n ^ 3 * 46656 := by ring
            _ ≤ 15625 * n ^ 3 * n ^ 3 := Nat.mul_le_mul_left _ hncube
            _ = 15625 * n ^ 6 := by ring
            _ ≤ 46656 * (720 * n ^ 3) := h1
            _ = (46656 * 720) * n ^ 3 := by ring
        have hbad := Nat.le_of_mul_le_mul_right hbig (pow_pos (by linarith) 3)
        linarith
      · -- `k = 7`, `n ≥ 49`, `π(7) ≤ 4`
        have hup : (n - 7 + 1) ^ 7 ≤ 5040 * n ^ 4 :=
          le_trans hcomb (Nat.mul_le_mul_left 5040 (Nat.pow_le_pow_right (by linarith) hsm.2.2.1))
        have hlin : 6 * n ≤ 7 * (n - 7 + 1) := by
          have := Nat.sub_add_cancel (show 7 ≤ n by linarith); linarith
        have hp7 : (6 * n) ^ 7 ≤ (7 * (n - 7 + 1)) ^ 7 := Nat.pow_le_pow_left hlin 7
        have h1 : 279936 * n ^ 7 ≤ 823543 * (5040 * n ^ 4) := by
          calc 279936 * n ^ 7 = (6 * n) ^ 7 := by ring
            _ ≤ (7 * (n - 7 + 1)) ^ 7 := hp7
            _ = 823543 * (n - 7 + 1) ^ 7 := by ring
            _ ≤ 823543 * (5040 * n ^ 4) := Nat.mul_le_mul_left 823543 hup
        have hncube : 117649 ≤ n ^ 3 := by
          have := Nat.pow_le_pow_left (show 49 ≤ n by linarith) 3
          norm_num at this; exact this
        have hbig : (279936 * 117649) * n ^ 4 ≤ (823543 * 5040) * n ^ 4 := by
          calc (279936 * 117649) * n ^ 4 = 279936 * n ^ 4 * 117649 := by ring
            _ ≤ 279936 * n ^ 4 * n ^ 3 := Nat.mul_le_mul_left _ hncube
            _ = 279936 * n ^ 7 := by ring
            _ ≤ 823543 * (5040 * n ^ 4) := h1
            _ = (823543 * 5040) * n ^ 4 := by ring
        have hbad := Nat.le_of_mul_le_mul_right hbig (pow_pos (by linarith) 4)
        linarith
      · -- `k = 8`, `n ≥ 64`, `π(8) ≤ 4`
        have hup : (n - 8 + 1) ^ 8 ≤ 40320 * n ^ 4 :=
          le_trans hcomb (Nat.mul_le_mul_left 40320 (Nat.pow_le_pow_right (by linarith) hsm.2.2.2.1))
        have hlin : 7 * n ≤ 8 * (n - 8 + 1) := by
          have := Nat.sub_add_cancel (show 8 ≤ n by linarith); linarith
        have hp8 : (7 * n) ^ 8 ≤ (8 * (n - 8 + 1)) ^ 8 := Nat.pow_le_pow_left hlin 8
        have h1 : 5764801 * n ^ 8 ≤ 16777216 * (40320 * n ^ 4) := by
          calc 5764801 * n ^ 8 = (7 * n) ^ 8 := by ring
            _ ≤ (8 * (n - 8 + 1)) ^ 8 := hp8
            _ = 16777216 * (n - 8 + 1) ^ 8 := by ring
            _ ≤ 16777216 * (40320 * n ^ 4) := Nat.mul_le_mul_left 16777216 hup
        have hnq : 16777216 ≤ n ^ 4 := by
          have := Nat.pow_le_pow_left (show 64 ≤ n by linarith) 4
          norm_num at this; exact this
        have hbig : (5764801 * 16777216) * n ^ 4 ≤ (16777216 * 40320) * n ^ 4 := by
          calc (5764801 * 16777216) * n ^ 4 = 5764801 * n ^ 4 * 16777216 := by ring
            _ ≤ 5764801 * n ^ 4 * n ^ 4 := Nat.mul_le_mul_left _ hnq
            _ = 5764801 * n ^ 8 := by ring
            _ ≤ 16777216 * (40320 * n ^ 4) := h1
            _ = (16777216 * 40320) * n ^ 4 := by ring
        have hbad := Nat.le_of_mul_le_mul_right hbig (pow_pos (by linarith) 4)
        linarith

end ExactFlickerTheorem.Research.PegBoardCircleBackUpgrades
