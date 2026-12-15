import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Peg Board #127 — Amicable Numbers: Euler & Thābit Rules, Power-of-2 Exclusion & Opposite-Parity / Coprime Structure

Upstream open target: `FormalConjectures/Wikipedia/AmicableNumbers.lean`
(Relatively Prime Amicable Numbers, Opposite-Parity Amicable Numbers & Infinitely Many Amicable
Pairs, all **OPEN**).

Pure discrete (`ℕ` / `ArithmeticFunction.sigma`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
formalization of the structural theory of amicable pairs:

1. **Exact Predicate & Proper-Divisor Equivalence (`IsAmicable`, `IsAmicable.symm`,
   `isAmicable_iff_properDivisors`, `amicable_abundant_deficient`)**:
   proves equivalence between `σ 1 a = a + b ∧ σ 1 b = a + b` and the proper-divisor sum formulation,
   and shows the smaller member is strictly abundant while the larger is strictly deficient.
2. **Prime, Smaller Prime-Power & Power-of-2 Exclusions (`not_amicable_prime`,
   `not_amicable_smaller_prime_pow`, `not_amicable_two_pow`)**:
   proves neither member is prime, the smaller member is never a prime power (`2 ≤ a.primeFactors.card`),
   and neither member (not even the larger!) can be a power of `2` (via the odd-square mod-4 obstruction
   on `2 ^ k - 1`).
3. **Euler's 1747 Generalization & Thābit ibn Qurra's 9th-Century Rule (`euler_amicable`,
   `thabit_amicable`)**:
   proves unconditionally that for `1 ≤ m < n` and `f = 2 ^ (n - m) + 1`, whenever
   `p = f * 2 ^ m - 1`, `q = f * 2 ^ n - 1`, `r = f ^ 2 * 2 ^ (m + n) - 1` are all prime,
   `(2 ^ n * p * q, 2 ^ n * r)` is an amicable pair; specializes to Thābit's rule (`m = n - 1`, `f = 3`)
   and certifies `(220, 284)`, `(17296, 18416)`, and `(9363584, 9437056)`.
4. **Opposite-Parity Structural Theorem (`opposite_parity_amicable_structure`,
   `opposite_parity_amicable_odd_mod_eight`)**:
   proves that every opposite-parity amicable pair `(a, b)` with `Even a` and `Odd b` satisfies
   `b = k ^ 2` (`Odd k`, `b % 8 = 1`) and `a = 2 ^ e * m ^ 2` (`1 ≤ e`, `Odd m`, `3 ≤ m`).
5. **Coprime Amicable Structural Theorem (`coprime_amicable_parity_dichotomy`)**:
   every relatively prime amicable pair is either both odd (with `Even (a + b)`) or opposite-parity
   with the exact `(2 ^ e * m ^ 2, k ^ 2)` square decomposition above.

**Status:** Existence of coprime amicable pairs, opposite-parity amicable pairs, and infinitely many
amicable pairs remain **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard127

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ## Section 1: Exact Predicate, Proper-Divisor Equivalence & Basic Properties -/

/-- Two distinct positive integers `(a, b)` form an amicable pair iff `σ 1 a = a + b = σ 1 b`. -/
def IsAmicable (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

theorem IsAmicable.symm {a b : ℕ} (h : IsAmicable a b) : IsAmicable b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [h.2.2.2.2, add_comm], by rw [h.2.2.2.1, add_comm]⟩

theorem amicable_sigma_eq {a b : ℕ} (h : IsAmicable a b) : σ 1 a = σ 1 b :=
  h.2.2.2.1.trans h.2.2.2.2.symm

/-- Equivalence with the proper-divisor sum formulation (`s(a) = b ∧ s(b) = a`). -/
theorem isAmicable_iff_properDivisors (a b : ℕ) :
    IsAmicable a b ↔
      0 < a ∧ 0 < b ∧ a ≠ b ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  have hsplit : ∀ n, 0 < n → ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := fun n hn => by
    have hnot : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
    rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hn), Finset.sum_insert hnot, add_comm]
  constructor
  · rintro ⟨ha, hb, hne, hsa, hsb⟩
    have hsa' : ∑ d ∈ a.divisors, d = a + b := by simpa [ArithmeticFunction.sigma_apply] using hsa
    have hsb' : ∑ d ∈ b.divisors, d = a + b := by simpa [ArithmeticFunction.sigma_apply] using hsb
    exact ⟨ha, hb, hne, by linarith [hsplit a ha], by linarith [hsplit b hb]⟩
  · rintro ⟨ha, hb, hne, hpa, hpb⟩
    have hsa' : σ 1 a = ∑ d ∈ a.divisors, d := by simp [ArithmeticFunction.sigma_apply]
    have hsb' : σ 1 b = ∑ d ∈ b.divisors, d := by simp [ArithmeticFunction.sigma_apply]
    exact ⟨ha, hb, hne, by linarith [hsplit a ha], by linarith [hsplit b hb]⟩

/-- In any amicable pair `a < b`, `a` is strictly abundant and `b` is strictly deficient. -/
theorem amicable_abundant_deficient {a b : ℕ} (h : IsAmicable a b) (hlt : a < b) :
    2 * a < σ 1 a ∧ σ 1 b < 2 * b :=
  ⟨by linarith [h.2.2.2.1], by linarith [h.2.2.2.2]⟩

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := e)

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have h := sigma_one_prime_pow hp 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at h
  linarith

private lemma geom_sum_mul_pred_add_one {p : ℕ} (hp : 1 ≤ p) :
    ∀ e : ℕ, (p - 1) * (∑ i ∈ range (e + 1), p ^ i) + 1 = p ^ (e + 1)
  | 0 => by rw [Finset.sum_range_one, pow_zero, mul_one, pow_one]; exact Nat.sub_add_cancel hp
  | e + 1 => by
    rw [sum_range_succ, mul_add]
    have hsub : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 2) := by
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1) = ((p - 1) + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [Nat.sub_add_cancel hp]
        _ = p ^ (e + 2) := (_root_.pow_succ' p (e + 1)).symm
    linarith [geom_sum_mul_pred_add_one hp e]

private lemma sigma_two_pow (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  have h := geom_sum_mul_pred_add_one (p := 2) (by norm_num) a
  rw [← sigma_one_prime_pow Nat.prime_two] at h; norm_num at h
  linarith [Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 2) (n := a + 1))]

/-! ## Section 2: Odd Divisor-Sum Factorization & Prime / Power-of-2 Exclusions -/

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

private lemma prod_primeFactors_pow_eq_self :
    ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := fun n => by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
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
      rw [hpf_eq, Finset.prod_insert hp_notMem]
      have hcongr : ∏ q ∈ m.primeFactors, q ^ n.factorization q = ∏ q ∈ m.primeFactors, q ^ m.factorization q :=
        Finset.prod_congr rfl fun q hq => by
          have hqne : q ≠ p := fun heq => hp_notMem (heq ▸ hq)
          rw [← hsplit, Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
            Finsupp.single_eq_of_ne hqne]; simp
      rw [hcongr, ih m hm_lt hm_pos, hsplit]

private lemma odd_prime_factorization_even_of_odd_sigma {n : ℕ} (hn : 0 < n)
    (hodd : Odd (σ 1 n)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Even (n.factorization p) := by
  have hp_odd : Odd p := (Nat.even_or_odd p).resolve_left fun hev =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp hev)).symm
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n p
  have hmul : σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 (n / p ^ n.factorization p) := by
    conv_lhs => rw [← hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left _)
  rw [hmul] at hodd
  have hp_sig_odd : Odd (σ 1 (p ^ n.factorization p)) := (Nat.odd_mul.mp hodd).1
  rw [sigma_one_prime_pow hp] at hp_sig_odd
  exact (odd_sum_odd_pow_iff hp_odd (n.factorization p)).mp hp_sig_odd

/-- Any positive integer with odd divisor sum `σ 1 n` has exact form `2 ^ e * m ^ 2` (`Odd m`). -/
theorem eq_two_pow_mul_odd_sq_of_odd_sigma {n : ℕ} (hn : 0 < n) (hodd : Odd (σ 1 n)) :
    ∃ e m : ℕ, Odd m ∧ n = 2 ^ e * m ^ 2 := by
  set e := n.factorization 2; set b := n / 2 ^ e
  have hsplit : 2 ^ e * b = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by linarith
    rw [hb0, mul_zero] at hsplit; linarith
  have hb_odd : Odd b := (Nat.even_or_odd b).resolve_left fun hev =>
    Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hn) (even_iff_two_dvd.mp hev)
  have hb_even_fac : ∀ p ∈ b.primeFactors, Even (b.factorization p) := fun p hp => by
    have hpm := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := fun h2 => by
      subst h2; exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hn) hpm.2.1
    have hfac : n.factorization p = b.factorization p := by
      rw [← hsplit, Nat.factorization_mul (Nat.ne_of_gt (pow_pos (by norm_num) e)) (Nat.ne_of_gt hb_pos),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization Nat.prime_two,
        Finsupp.single_eq_of_ne hp2]; simp
    rw [← hfac]; exact odd_prime_factorization_even_of_odd_sigma hn hodd hpm.1 hp2
  let m := ∏ p ∈ b.primeFactors, p ^ (b.factorization p / 2)
  have hm_sq : m ^ 2 = b := by
    dsimp only [m]; rw [← Finset.prod_pow]
    have hcongr : ∏ p ∈ b.primeFactors, (p ^ (b.factorization p / 2)) ^ 2 =
        ∏ p ∈ b.primeFactors, p ^ b.factorization p := Finset.prod_congr rfl fun p hp => by
      obtain ⟨k, hk⟩ := hb_even_fac p hp
      rw [← pow_mul, show b.factorization p / 2 * 2 = b.factorization p by
        rw [hk, show k + k = 2 * k by ring, Nat.mul_div_cancel_left _ (by norm_num)]; ring]
    rw [hcongr]; exact prod_primeFactors_pow_eq_self b hb_pos
  have hm_odd : Odd m := (Nat.even_or_odd m).resolve_left fun hev =>
    (Nat.not_even_iff_odd.mpr hb_odd) (even_iff_two_dvd.mpr
      (hm_sq ▸ dvd_trans (even_iff_two_dvd.mp hev) (dvd_pow_self m (by norm_num))))
  exact ⟨e, m, hm_odd, by rw [hm_sq, hsplit]⟩

theorem not_amicable_one (b : ℕ) : ¬ IsAmicable 1 b := fun h => by
  have hs := h.2.2.2.1; norm_num at hs; linarith [h.2.1]

/-- Neither member of an amicable pair can be prime. -/
theorem not_amicable_prime {p b : ℕ} (hp : p.Prime) : ¬ IsAmicable p b := fun h => by
  have hs := h.2.2.2.1
  rw [sigma_one_prime hp] at hs
  have hb1 : b = 1 := by linarith
  exact not_amicable_one p (hb1 ▸ h.symm)

/-- The smaller member of an amicable pair can never be a prime power `p ^ k`. -/
theorem not_amicable_smaller_prime_pow {p k b : ℕ} (hp : p.Prime) (h : IsAmicable (p ^ k) b) :
    ¬ p ^ k < b := fun hlt => by
  have hgeo := geom_sum_mul_pred_add_one (le_trans (by norm_num) hp.two_le) k
  rw [← sigma_one_prime_pow hp] at hgeo
  have h1 : σ 1 (p ^ k) < 2 * p ^ k := by
    have hmul : (p - 1) * σ 1 (p ^ k) < p * p ^ k := by
      rw [← _root_.pow_succ']; linarith
    have h2 : p * p ^ k ≤ 2 * (p - 1) * p ^ k := by
      have hp_le : p ≤ 2 * (p - 1) := by linarith [hp.two_le, Nat.sub_add_cancel (by linarith [hp.two_le] : 1 ≤ p)]
      exact Nat.mul_le_mul_right _ hp_le
    have hlt' : (p - 1) * σ 1 (p ^ k) < (p - 1) * (2 * p ^ k) := by linarith
    exact Nat.lt_of_mul_lt_mul_left hlt'
  linarith [h.2.2.2.1]

/-- The smaller member of an amicable pair has at least `2` distinct prime factors. -/
theorem amicable_smaller_two_primeFactors {a b : ℕ} (h : IsAmicable a b) (hlt : a < b) :
    2 ≤ a.primeFactors.card := by
  by_contra hlt2
  have hle1 : a.primeFactors.card ≤ 1 := by linarith
  have ha2 : 2 ≤ a := by
    have ha1 : 1 ≤ a := h.1
    rcases lt_or_eq_of_le ha1 with h2 | heq
    · exact h2
    · exact absurd (heq ▸ h) (not_amicable_one b)
  have hne : a.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr ha2
  have hcard1 : a.primeFactors.card = 1 := le_antisymm hle1 (Finset.card_pos.mpr hne)
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hp_mem : p ∈ a.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have ha_pow : a = p ^ a.factorization p := by
    have := prod_primeFactors_pow_eq_self a h.1
    rw [hp_eq, Finset.prod_singleton] at this; exact this.symm
  exact not_amicable_smaller_prime_pow hp (ha_pow ▸ h) (ha_pow ▸ hlt)

/-- **Power-of-2 Exclusion:** neither member of an amicable pair (neither smaller nor larger)
can be a power of `2` (uses the odd-square mod-4 obstruction on `2 ^ k - 1`). -/
theorem not_amicable_two_pow (k b : ℕ) : ¬ IsAmicable (2 ^ k) b := fun h => by
  by_cases hk0 : k = 0
  · subst hk0; norm_num at h; exact not_amicable_one b h
  · by_cases hk1 : k = 1
    · subst hk1; norm_num at h; exact not_amicable_prime Nat.prime_two h
    · have hk2 : 2 ≤ k := by
        have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
        exact lt_of_le_of_ne hk_pos (Ne.symm hk1)
      have hsig_a : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := sigma_two_pow k
      have h2k_ge4 : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk2)
      have hb_eq : b = 2 ^ k - 1 := by
        have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := _root_.pow_succ' 2 k
        have hle1 : 1 ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
        have hle2 : 1 ≤ 2 ^ k := by linarith
        linarith [h.2.2.2.1, Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle2]
      have hsig_b_odd : Odd (σ 1 b) := by
        rw [h.2.2.2.2, ← h.2.2.2.1, hsig_a]
        refine ⟨2 ^ k - 1, ?_⟩
        have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := _root_.pow_succ' 2 k
        linarith [Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 2) (n := k + 1)),
          Nat.sub_add_cancel (by linarith : 1 ≤ 2 ^ k)]
      have hb_odd : Odd b := by
        rw [hb_eq]
        obtain ⟨t, ht⟩ : 4 ∣ 2 ^ k := pow_dvd_pow 2 hk2
        have ht1 : 1 ≤ t := by nlinarith
        refine ⟨2 * t - 1, ?_⟩
        linarith [Nat.sub_add_cancel (by linarith : 1 ≤ 2 ^ k), Nat.sub_add_cancel (by linarith : 1 ≤ 2 * t)]
      obtain ⟨e, m, hm_odd, hb_form⟩ := eq_two_pow_mul_odd_sq_of_odd_sigma h.2.1 hsig_b_odd
      have he0 : e = 0 := by
        by_contra hne0
        have h2b : 2 ∣ b := hb_form ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hne0) _
        exact (Nat.not_even_iff_odd.mpr hb_odd) (even_iff_two_dvd.mpr h2b)
      rw [he0, pow_zero, one_mul] at hb_form
      -- `b = m ^ 2` with `Odd m` gives `b % 4 = 1`, whereas `b = 2 ^ k - 1` (`k ≥ 2`) gives `b % 4 = 3`!
      have hmod1 : b % 4 = 1 := by
        rw [hb_form]; obtain ⟨t, rfl⟩ := hm_odd
        rw [show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring, Nat.mul_add_mod]
      have hmod3 : b % 4 = 3 := by
        obtain ⟨t, ht⟩ : 4 ∣ 2 ^ k := pow_dvd_pow 2 hk2
        have ht1 : 1 ≤ t := by nlinarith
        have hb4 : b = 4 * (t - 1) + 3 := by
          linarith [Nat.sub_add_cancel (by linarith : 1 ≤ 2 ^ k), Nat.sub_add_cancel ht1]
        rw [hb4, Nat.mul_add_mod]
      linarith

/-! ## Section 3: Euler's 1747 Amicable Pair Theorem & Thābit ibn Qurra's Rule -/

/-- **Euler's 1747 Amicable Pair Theorem:** for `1 ≤ m < n` and `f = 2 ^ (n - m) + 1`,
whenever `p = f * 2 ^ m - 1`, `q = f * 2 ^ n - 1`, and `r = f ^ 2 * 2 ^ (m + n) - 1` are all prime,
`(2 ^ n * p * q, 2 ^ n * r)` is an amicable pair. -/
theorem euler_amicable {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hp : ((2 ^ (n - m) + 1) * 2 ^ m - 1).Prime)
    (hq : ((2 ^ (n - m) + 1) * 2 ^ n - 1).Prime)
    (hr : ((2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1).Prime) :
    IsAmicable
      (2 ^ n * ((2 ^ (n - m) + 1) * 2 ^ m - 1) * ((2 ^ (n - m) + 1) * 2 ^ n - 1))
      (2 ^ n * ((2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1)) := by
  set f := 2 ^ (n - m) + 1
  set p := f * 2 ^ m - 1
  set q := f * 2 ^ n - 1
  set r := f ^ 2 * 2 ^ (m + n) - 1
  have hf_pos : 0 < f := by
    dsimp only [f]; linarith [one_le_pow₀ (by norm_num : 1 ≤ 2) (n := n - m)]
  have h1m : 1 ≤ f * 2 ^ m := Nat.mul_pos hf_pos (pow_pos (by norm_num) m)
  have h1n : 1 ≤ f * 2 ^ n := Nat.mul_pos hf_pos (pow_pos (by norm_num) n)
  have h1mn : 1 ≤ f ^ 2 * 2 ^ (m + n) := Nat.mul_pos (pow_pos hf_pos 2) (pow_pos (by norm_num) (m + n))
  have hp1 : p + 1 = f * 2 ^ m := Nat.sub_add_cancel h1m
  have hq1 : q + 1 = f * 2 ^ n := Nat.sub_add_cancel h1n
  have hr1 : r + 1 = f ^ 2 * 2 ^ (m + n) := Nat.sub_add_cancel h1mn
  have hprod1 : (p + 1) * (q + 1) = r + 1 := by
    rw [hp1, hq1, hr1, pow_add]; ring
  have hsum_pq : 2 ^ n * ((p + 1) + (q + 1)) = r + 1 := by
    have hpow_sub : 2 ^ (n - m) * 2 ^ m = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
    have hf_mul : f * 2 ^ m = 2 ^ n + 2 ^ m := by dsimp only [f]; rw [add_mul, one_mul, hpow_sub]
    calc 2 ^ n * ((p + 1) + (q + 1)) = 2 ^ n * (f * (2 ^ m + 2 ^ n)) := by rw [hp1, hq1]; ring
      _ = 2 ^ n * (f * (f * 2 ^ m)) := by rw [add_comm (2 ^ m), ← hf_mul]
      _ = f ^ 2 * (2 ^ m * 2 ^ n) := by ring
      _ = f ^ 2 * 2 ^ (m + n) := by rw [pow_add]
      _ = r + 1 := hr1.symm
  -- Distinctness: `r = p * q + p + q > p * q`, so `2^n * p * q < 2^n * r`.
  have hne : 2 ^ n * p * q ≠ 2 ^ n * r := by
    have hpq_lt_r : p * q < r := by nlinarith [hp.two_le, hq.two_le]
    have h2n_pos : 0 < 2 ^ n := pow_pos (by norm_num) n
    have : 2 ^ n * (p * q) < 2 ^ n * r := Nat.mul_lt_mul_of_pos_left hpq_lt_r h2n_pos
    linarith
  -- Pairwise coprimality: `p < q`, and `p, q, r` are odd.
  have hp_lt_q : p < q := by
    have hlt : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hmn
    have hf_pos : 0 < f := by dsimp only [f]; linarith [one_le_pow₀ (by norm_num : 1 ≤ 2) (n := n - m)]
    have : f * 2 ^ m < f * 2 ^ n := Nat.mul_lt_mul_of_pos_left hlt hf_pos
    linarith
  have hodd_of_even_succ : ∀ x : ℕ, 2 ∣ (x + 1) → Odd x := fun x ⟨t, ht⟩ => by
    have ht1 : 1 ≤ t := by linarith
    exact ⟨t - 1, by linarith [Nat.sub_add_cancel ht1]⟩
  have hp_odd : Odd p := hodd_of_even_succ p (hp1 ▸ dvd_mul_of_dvd_right (dvd_pow_self 2 (by linarith)) f)
  have hq_odd : Odd q := hodd_of_even_succ q (hq1 ▸ dvd_mul_of_dvd_right (dvd_pow_self 2 (by linarith)) f)
  have hr_odd : Odd r := hodd_of_even_succ r (hr1 ▸ dvd_mul_of_dvd_right (dvd_pow_self 2 (by linarith)) (f ^ 2))
  have hcop_2_odd : ∀ x, Odd x → Nat.Coprime (2 ^ n) x := fun x hx =>
    Nat.Coprime.pow_left n (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr h2))
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hp_lt_q)
  have hcop_2n_pq : Nat.Coprime (2 ^ n) (p * q) := (hcop_2_odd p hp_odd).mul_right (hcop_2_odd q hq_odd)
  have hsig_a : σ 1 (2 ^ n * p * q) = (2 ^ (n + 1) - 1) * (r + 1) := by
    rw [mul_assoc, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_2n_pq,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pq,
      sigma_two_pow, sigma_one_prime hp, sigma_one_prime hq, hprod1]
  have hsig_b : σ 1 (2 ^ n * r) = (2 ^ (n + 1) - 1) * (r + 1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop_2_odd r hr_odd),
      sigma_two_pow, sigma_one_prime hr]
  have hsum_eq : 2 ^ n * p * q + 2 ^ n * r = (2 ^ (n + 1) - 1) * (r + 1) := by
    have hstep1 : 2 ^ n * p * q + 2 ^ n * r + (r + 1) = 2 ^ (n + 1) * (r + 1) := by
      calc 2 ^ n * p * q + 2 ^ n * r + (r + 1)
          = 2 ^ n * p * q + 2 ^ n * r + 2 ^ n * ((p + 1) + (q + 1)) := by rw [hsum_pq]
        _ = 2 ^ n * ((p + 1) * (q + 1) + (r + 1)) := by ring
        _ = 2 ^ n * ((r + 1) + (r + 1)) := by rw [hprod1]
        _ = (2 * 2 ^ n) * (r + 1) := by ring
        _ = 2 ^ (n + 1) * (r + 1) := by rw [← _root_.pow_succ']
    have hstep2 : (2 ^ (n + 1) - 1) * (r + 1) + (r + 1) = 2 ^ (n + 1) * (r + 1) := by
      calc (2 ^ (n + 1) - 1) * (r + 1) + (r + 1) = ((2 ^ (n + 1) - 1) + 1) * (r + 1) := by ring
        _ = 2 ^ (n + 1) * (r + 1) := by rw [Nat.sub_add_cancel (one_le_pow₀ (by norm_num : 1 ≤ 2))]
    linarith
  exact ⟨mul_pos (mul_pos (pow_pos (by norm_num) n) hp.pos) hq.pos,
    mul_pos (pow_pos (by norm_num) n) hr.pos, hne, hsig_a.trans hsum_eq.symm, hsig_b.trans hsum_eq.symm⟩

/-- **Thābit ibn Qurra's 9th-Century Rule:** specialization of Euler's rule at `m = n - 1` (`f = 3`). -/
theorem thabit_amicable {n : ℕ} (hn : 2 ≤ n)
    (hp : (3 * 2 ^ (n - 1) - 1).Prime)
    (hq : (3 * 2 ^ n - 1).Prime)
    (hr : (9 * 2 ^ (2 * n - 1) - 1).Prime) :
    IsAmicable
      (2 ^ n * (3 * 2 ^ (n - 1) - 1) * (3 * 2 ^ n - 1))
      (2 ^ n * (9 * 2 ^ (2 * n - 1) - 1)) := by
  have hm : 1 ≤ n - 1 := by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ n)]
  have hmn : n - 1 < n := by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ n)]
  have hdiff : n - (n - 1) = 1 := by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ n), Nat.sub_add_cancel (le_of_lt hmn)]
  have hsum : n - 1 + n = 2 * n - 1 := by
    linarith [Nat.sub_add_cancel (by linarith : 1 ≤ n), Nat.sub_add_cancel (by linarith : 1 ≤ 2 * n)]
  have h := euler_amicable hm hmn
    (by rw [hdiff]; norm_num; exact hp)
    (by rw [hdiff]; norm_num; exact hq)
    (by rw [hdiff, hsum]; norm_num; exact hr)
  rw [hdiff, hsum] at h; norm_num at h; exact h

/-- Certified classical amicable pair `(220, 284)` (Thābit `n = 2`). -/
theorem amicable_220_284 : IsAmicable 220 284 := by
  have h := thabit_amicable (n := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- Certified Fermat / Ibn al-Banna amicable pair `(17296, 18416)` (Thābit `n = 4`). -/
theorem amicable_17296_18416 : IsAmicable 17296 18416 := by
  have h := thabit_amicable (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- Certified Descartes / Yazdi amicable pair `(9363584, 9437056)` (Thābit `n = 7`). -/
theorem amicable_9363584_9437056 : IsAmicable 9363584 9437056 := by
  have h := thabit_amicable (n := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-! ## Section 4: Opposite-Parity & Coprime Amicable Structural Theorems -/

/-- **Opposite-Parity Amicable Structural Theorem (Kanold / Lee):**
if `(a, b)` is an opposite-parity amicable pair with `Even a` and `Odd b`, then `b = k ^ 2`
(`Odd k`, `b % 8 = 1`) and `a = 2 ^ e * m ^ 2` (`1 ≤ e`, `Odd m`, `3 ≤ m`). -/
theorem opposite_parity_amicable_structure {a b : ℕ}
    (h : IsAmicable a b) (ha : Even a) (hb : Odd b) :
    (∃ k : ℕ, Odd k ∧ b = k ^ 2) ∧
    (∃ e m : ℕ, 1 ≤ e ∧ Odd m ∧ 3 ≤ m ∧ a = 2 ^ e * m ^ 2) := by
  have hsum_odd : Odd (a + b) := ha.add_odd hb
  have hsa_odd : Odd (σ 1 a) := h.2.2.2.1 ▸ hsum_odd
  have hsb_odd : Odd (σ 1 b) := h.2.2.2.2 ▸ hsum_odd
  obtain ⟨eb, k, hk_odd, hb_form⟩ := eq_two_pow_mul_odd_sq_of_odd_sigma h.2.1 hsb_odd
  have heb0 : eb = 0 := by
    by_contra hne0
    exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (hb_form ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hne0) _))
  rw [heb0, pow_zero, one_mul] at hb_form
  obtain ⟨e, m, hm_odd, ha_form⟩ := eq_two_pow_mul_odd_sq_of_odd_sigma h.1 hsa_odd
  have he1 : 1 ≤ e := by
    by_contra hlt; have he0 : e = 0 := by linarith
    rw [he0, pow_zero, one_mul] at ha_form
    exact (Nat.not_even_iff_odd.mpr (hm_odd.pow)) (ha_form ▸ ha)
  have hm3 : 3 ≤ m := by
    obtain ⟨t, ht⟩ := hm_odd
    by_contra hlt; have ht0 : t = 0 := by linarith
    have hm1 : m = 1 := by linarith
    rw [hm1, one_pow, mul_one] at ha_form
    exact not_amicable_two_pow e b (ha_form ▸ h)
  exact ⟨⟨k, hk_odd, hb_form⟩, ⟨e, m, he1, hm_odd, hm3, ha_form⟩⟩

/-- In any opposite-parity amicable pair `(a, b)` with `Even a` and `Odd b`, `b % 8 = 1`. -/
theorem opposite_parity_amicable_odd_mod_eight {a b : ℕ}
    (h : IsAmicable a b) (ha : Even a) (hb : Odd b) : b % 8 = 1 := by
  obtain ⟨⟨k, ⟨t, rfl⟩, rfl⟩, -⟩ := opposite_parity_amicable_structure h ha hb
  have hpar : Even (t * (t + 1)) := by
    rcases Nat.even_or_odd t with hev | hod
    · exact hev.mul_right _
    · exact (hod.add_one).mul_left _
  obtain ⟨u, hu⟩ := hpar
  have hsq : (2 * t + 1) ^ 2 = 8 * u + 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    linarith
  rw [hsq, Nat.mul_add_mod]

/-- Coprime amicable numbers cannot both be even. -/
theorem coprime_amicable_not_both_even {a b : ℕ} (hcop : a.Coprime b) : ¬ (Even a ∧ Even b) := by
  rintro ⟨ha, hb⟩
  have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
  rw [hcop.gcd_eq_one] at h2; norm_num at h2

/-- **Coprime Amicable Parity Dichotomy:** any coprime amicable pair `(a, b)` is either both odd
(with `Even (a + b)`) or opposite-parity with exact `(2 ^ e * m ^ 2, k ^ 2)` square structure. -/
theorem coprime_amicable_parity_dichotomy {a b : ℕ} (h : IsAmicable a b) (hcop : a.Coprime b) :
    (Odd a ∧ Odd b ∧ Even (a + b)) ∨
    ((∃ k : ℕ, Odd k ∧ b = k ^ 2) ∧ (∃ e m : ℕ, 1 ≤ e ∧ Odd m ∧ 3 ≤ m ∧ a = 2 ^ e * m ^ 2)) ∨
    ((∃ k : ℕ, Odd k ∧ a = k ^ 2) ∧ (∃ e m : ℕ, 1 ≤ e ∧ Odd m ∧ 3 ≤ m ∧ b = 2 ^ e * m ^ 2)) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · exact absurd ⟨ha, hb⟩ (coprime_amicable_not_both_even hcop)
  · exact Or.inr (Or.inl (opposite_parity_amicable_structure h ha hb))
  · exact Or.inr (Or.inr (opposite_parity_amicable_structure h.symm hb ha))
  · exact Or.inl ⟨ha, hb, ha.add_odd hb⟩

end ExactFlickerTheorem.Research.PegBoard127
