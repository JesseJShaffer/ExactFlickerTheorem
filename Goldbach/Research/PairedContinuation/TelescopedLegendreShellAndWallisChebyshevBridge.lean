module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TelescopedLegendreShellAndWallisChebyshevBridge

@[expose] public section

open scoped BigOperators

/-!
# `29-M2c` — Telescoped Legendre Shell, Wallis–Chebyshev Bridge, 2D `(ω, Ω)` First-Incidence, Erdős Gap & Dyadic Octave Bridge
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5` clean, zero `ℝ`/`ℂ` imports):
(1) All `11` Saito v12 W3 square-shell factorization, cofactor transpose, and Wallis–Chebyshev theorems;
(2) Pure-`ℕ` 2D `(ω, Ω)` First-Incidence Index Theorem (`2 ^ (Ω - ω) * primorialIdx ω ≤ d`), sharp
    attainment, exact `2, 4, 6, 8, 12, 16, 24, 30, 120, 210` ladder, and `6 * P_n` rank-3 escalation;
(3) Erdős `n ≥ 3` upper-third zero-valuation gap (`2n < 3p`, `p ≤ n`) & sharp `n = 2` counterexample;
(4) Dyadic `N = 2 ^ k` (`k ≥ 2`) constant-octave `Nat.log 2 m = 2 * k` and odd shell binomial
    `Odd (Nat.choose (2 ^ (2 * k) + 2 ^ (k + 1)) (2 ^ (k + 1)))` with `k = 1` boundary contrast.
-/

-- SECTION 1: TELESCOPED SQUARE SHELL, WEIGHTED PRODUCT & WALLIS REFINEMENT
def upper (n : ℕ) : ℕ := n * n + 2 * n
theorem two_large_factors {n d q : ℕ} (hd : n < d) (hq : n < q) : upper n < d * q :=
  calc upper n < upper n + 1 := Nat.lt_succ_self _
    _ = (n + 1) * (n + 1) := by unfold upper; ring
    _ ≤ d * q := Nat.mul_le_mul (Nat.succ_le_of_lt hd) (Nat.succ_le_of_lt hq)
theorem large_factor_cofactor_le {n d q : ℕ} (hq : n < q) (h : d * q ≤ upper n) : d ≤ n := by
  by_contra hlt; exact (Nat.not_lt_of_ge h) (two_large_factors (Nat.lt_of_not_ge hlt) hq)
theorem no_large_square {m n q : ℕ} (hm : 0 < m) (hu : m ≤ upper n) (hq : n < q) : ¬ q * q ∣ m :=
  fun h => (Nat.not_lt_of_ge ((Nat.le_of_dvd hm h).trans hu)) (two_large_factors hq hq)
theorem unique_late_prime {n m p q : ℕ} (hm : 0 < m) (hu : m ≤ upper n) (hp : p.Prime) (hq : q.Prime)
    (hnp : n < p) (hnq : n < q) (hpm : p ∣ m) (hqm : q ∣ m) : p = q := by
  obtain ⟨d, rfl⟩ := hpm
  rcases (Nat.Prime.dvd_mul hq).mp hqm with hit | hit
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hit).symm
  · have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hm; exact Nat.lt_irrefl 0 hm
    have bound : d * p ≤ upper n := by rw [Nat.mul_comm]; exact hu
    exact False.elim ((Nat.not_lt_of_ge ((Nat.le_of_dvd hdpos hit).trans (large_factor_cofactor_le hnp bound))) hnq)
theorem composite_cofactor_window {n d q : ℕ} (hq : n < q) (hd : 1 < d) (hu : d * q ≤ upper n) :
    2 ≤ d ∧ d ≤ n := ⟨hd, large_factor_cofactor_le hq hu⟩
def bank (n : ℕ) : List ℕ → ℕ | [] => 1 | p :: xs => (if p ≤ n then p else 1) * bank n xs
def tail (n : ℕ) : List ℕ → ℕ | [] => 1 | p :: xs => (if p ≤ n then 1 else p) * tail n xs
theorem split_list (n : ℕ) (xs : List ℕ) : xs.prod = bank n xs * tail n xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : p ≤ n
    · simp only [List.prod_cons, bank, tail, ite_eq_left h, ih]; ring
    · simp only [List.prod_cons, bank, tail, ite_eq_right h, ih]; ring
def target (n m : ℕ) : ℕ := if m.Prime then tail n m.primeFactorsList else 1
def unseen (n m : ℕ) : ℕ := if m.Prime then 1 else tail n m.primeFactorsList
theorem pointwise_factorization {n m : ℕ} (hm : 0 < m) :
    m = bank n m.primeFactorsList * unseen n m * target n m := by
  have h := split_list n m.primeFactorsList
  rw [Nat.prod_primeFactorsList (Nat.ne_of_gt hm)] at h
  by_cases hp : m.Prime
  · simp only [unseen, target, ite_eq_left hp, Nat.mul_one]; exact h
  · simp only [unseen, target, ite_eq_right hp, Nat.mul_one]; exact h
theorem weighted_shell (n : ℕ) (s : Finset ℕ) (w : ℕ → ℕ) (hs : ∀ m ∈ s, n * n < m) :
    (∏ m ∈ s, m ^ w m) = (∏ m ∈ s, (bank n m.primeFactorsList) ^ w m) *
      (∏ m ∈ s, (unseen n m) ^ w m) * (∏ m ∈ s, (target n m) ^ w m) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m hmem => ?_
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hs m hmem)
  calc m ^ w m = (bank n m.primeFactorsList * unseen n m * target n m) ^ w m :=
      congrArg (fun a : ℕ => a ^ w m) (pointwise_factorization hm)
    _ = (bank n m.primeFactorsList * unseen n m) ^ w m * (target n m) ^ w m := Nat.mul_pow _ _ _
    _ = (bank n m.primeFactorsList) ^ w m * (unseen n m) ^ w m * (target n m) ^ w m := by rw [Nat.mul_pow]
theorem cofactor_coordinate_transpose (ds qs : Finset ℕ) (price : ℕ → ℕ → ℕ) :
    (∑ d ∈ ds, ∑ q ∈ qs, price d q) = (∑ q ∈ qs, ∑ d ∈ ds, price d q) := Finset.sum_comm
theorem wallis (n : ℕ) : n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => rw [Nat.centralBinom_zero]; norm_num
  | succ n ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have polynomial : (2 * n + 1) ^ 2 * (3 * (n + 1) + 1) ≤ 4 * (n + 1) ^ 2 * (3 * n + 1) := by
      have hid : 4 * (n + 1) ^ 2 * (3 * n + 1) = (2 * n + 1) ^ 2 * (3 * (n + 1) + 1) + n := by ring
      rw [hid]; exact Nat.le_add_right _ _
    have scaled : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (3 * (n + 1) + 1)) ≤ (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (3 * (n + 1) + 1))
          = ((n + 1) * (n + 1).centralBinom) ^ 2 * (3 * (n + 1) + 1) := by ring
        _ = (4 * n.centralBinom ^ 2) * ((2 * n + 1) ^ 2 * (3 * (n + 1) + 1)) := by rw [hrec]; ring
        _ ≤ (4 * n.centralBinom ^ 2) * (4 * (n + 1) ^ 2 * (3 * n + 1)) := Nat.mul_le_mul_left _ polynomial
        _ = (16 * (n + 1) ^ 2) * (n.centralBinom ^ 2 * (3 * n + 1)) := by ring
        _ ≤ (16 * (n + 1) ^ 2) * 16 ^ n := Nat.mul_le_mul_left _ ih
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left scaled (Nat.pow_pos (Nat.succ_pos n))
theorem correction_polynomial (n : ℤ) :
    let H : ℤ → ℤ → ℤ → ℤ := fun a b j => 8 * (4 * j + 1) * (b * j + a) + b
    (2 * n + 1) ^ 2 * H 1 4 (n + 1) * (4 * n + 1) + 36 = 4 * (n + 1) ^ 2 * H 1 4 n * (4 * (n + 1) + 1) ∧
    (2 * n + 1) ^ 2 * H 1 2 (n + 1) * (2 * n + 1) = 4 * (n + 1) ^ 2 * H 1 2 n * (2 * (n + 1) + 1) + (12 * n + 2) := by
  dsimp only; constructor <;> ring

-- SECTION 2: PURE-ℕ 2D `(ω, Ω)` FIRST-INCIDENCE INDEX, LADDER & `6 * P_n` ESCALATION
def distinctPrimeCount (n : ℕ) : ℕ := n.primeFactors.card
def primeMultiplicityCount (n : ℕ) : ℕ := n.primeFactorsList.length
noncomputable def primorialIdx (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i
noncomputable def firstIncidenceIdx (d : ℕ) : ℕ :=
  2 ^ (primeMultiplicityCount d - distinctPrimeCount d) * primorialIdx (distinctPrimeCount d)
def isFirstIncidenceAt (d ω Ω : ℕ) : Prop :=
  distinctPrimeCount d = ω ∧ primeMultiplicityCount d = Ω ∧ firstIncidenceIdx d = d

private theorem factorization_ne_zero_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n.factorization p ≠ 0 := by rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
theorem primorialIdx_zero : primorialIdx 0 = 1 := by rw [primorialIdx, Finset.range_zero, Finset.prod_empty]
theorem primorialIdx_succ (k : ℕ) : primorialIdx (k + 1) = primorialIdx k * Nat.nth Nat.Prime k :=
  Finset.prod_range_succ (Nat.nth Nat.Prime) k
theorem primorialIdx_ne_zero (k : ℕ) : primorialIdx k ≠ 0 := by
  induction k with
  | zero => rw [primorialIdx_zero]; exact Nat.one_ne_zero
  | succ k ih => rw [primorialIdx_succ]; exact Nat.mul_ne_zero ih (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).ne_zero
theorem primeMultiplicityCount_eq_sum_factorization (n : ℕ) :
    primeMultiplicityCount n = ∑ p ∈ n.primeFactors, n.factorization p := by
  have h : n.factorization.sum (fun _ => id) = Multiset.card (n.primeFactorsList : Multiset ℕ) := by
    rw [Nat.factorization_eq_primeFactorsList_multiset, Multiset.toFinsupp_sum_eq]
  unfold Finsupp.sum at h; rw [Nat.support_factorization, Multiset.coe_card] at h
  simp only [id_eq] at h; exact h.symm
theorem sum_factorization_sub_one_add_distinct (n : ℕ) :
    (∑ p ∈ n.primeFactors, (n.factorization p - 1)) + distinctPrimeCount n = primeMultiplicityCount n := by
  unfold distinctPrimeCount
  rw [primeMultiplicityCount_eq_sum_factorization, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ hp => Nat.sub_add_cancel (Nat.pos_of_ne_zero (factorization_ne_zero_of_mem_primeFactors hp))
theorem distinctPrimeCount_le_primeMultiplicityCount (n : ℕ) : distinctPrimeCount n ≤ primeMultiplicityCount n := by
  rw [← sum_factorization_sub_one_add_distinct n]; exact Nat.le_add_left _ _
theorem sum_factorization_sub_one (n : ℕ) :
    (∑ p ∈ n.primeFactors, (n.factorization p - 1)) = primeMultiplicityCount n - distinctPrimeCount n := by
  rw [← sum_factorization_sub_one_add_distinct n, Nat.add_sub_cancel]
theorem primorialIdx_le_prod_primes :
    ∀ (k : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → S.card = k → primorialIdx k ≤ ∏ p ∈ S, p
  | 0, S, _, hcard => by rw [Finset.card_eq_zero.mp hcard, primorialIdx_zero, Finset.prod_empty]
  | k + 1, S, hS, hcard => by
    have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
    set q := S.max' hne; have hq_mem : q ∈ S := Finset.max'_mem S hne; set S' := S.erase q
    have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hq_mem, hcard, Nat.add_sub_cancel]
    have ih := primorialIdx_le_prod_primes k S' (fun p hp => hS p (Finset.erase_subset q S hp)) hS'_card
    have hq_ge : Nat.nth Nat.Prime k ≤ q := by
      by_contra hlt; have hq_lt : q < Nat.nth Nat.Prime k := Nat.lt_of_not_ge hlt
      have hsub : S ⊆ (Finset.range (Nat.nth Nat.Prime k)).filter Nat.Prime := by
        intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_max' S p hp) hq_lt), hS p hp⟩
      have hle := Finset.card_le_card hsub
      rw [← Nat.count_eq_card_filter_range Nat.Prime (Nat.nth Nat.Prime k),
          Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime, hcard] at hle
      exact Nat.not_succ_le_self k hle
    rw [primorialIdx_succ, ← Finset.mul_prod_erase S (fun x => x) hq_mem, mul_comm q]
    exact Nat.mul_le_mul ih hq_ge

/-- **Pure-`ℕ` 2D `(ω, Ω)` First-Incidence Index Theorem:** `2 ^ (Ω(d) - ω(d)) * P_{ω(d)}# ≤ d`. -/
theorem first_incidence_twoD_index_bound {d : ℕ} (hd : d ≠ 0) :
    2 ^ (primeMultiplicityCount d - distinctPrimeCount d) * primorialIdx (distinctPrimeCount d) ≤ d := by
  have hprod : (∏ p ∈ d.primeFactors, p ^ d.factorization p) = d := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (n := d) (· ^ ·), Nat.prod_factorization_pow_eq_self hd]
  have hsplit : (∏ p ∈ d.primeFactors, p ^ d.factorization p) =
      (∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1)) * (∏ p ∈ d.primeFactors, p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (factorization_ne_zero_of_mem_primeFactors hp)
    exact (congrArg (p ^ ·) (Nat.sub_add_cancel hpos).symm).trans (pow_succ p (d.factorization p - 1))
  have htwo : 2 ^ (primeMultiplicityCount d - distinctPrimeCount d) ≤ ∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1) := by
    rw [← sum_factorization_sub_one d, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun _ hp => Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
  have hprim : primorialIdx (distinctPrimeCount d) ≤ ∏ p ∈ d.primeFactors, p :=
    primorialIdx_le_prod_primes _ d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) rfl
  calc 2 ^ (primeMultiplicityCount d - distinctPrimeCount d) * primorialIdx (distinctPrimeCount d)
      ≤ (∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1)) * (∏ p ∈ d.primeFactors, p) := Nat.mul_le_mul htwo hprim
    _ = ∏ p ∈ d.primeFactors, p ^ d.factorization p := hsplit.symm
    _ = d := hprod

theorem primeFactors_primorialIdx (k : ℕ) :
    (primorialIdx k).primeFactors = (Finset.range k).image (Nat.nth Nat.Prime) := by
  induction k with
  | zero => rw [primorialIdx_zero, Nat.primeFactors_one, Finset.range_zero, Finset.image_empty]
  | succ k ih =>
    have hp : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    rw [primorialIdx_succ, Nat.primeFactors_mul (primorialIdx_ne_zero k) hp.ne_zero, ih,
      hp.primeFactors, Finset.range_add_one, Finset.image_insert, Finset.union_comm, Finset.singleton_union]
theorem distinctPrimeCount_primorialIdx (k : ℕ) : distinctPrimeCount (primorialIdx k) = k := by
  unfold distinctPrimeCount
  rw [primeFactors_primorialIdx, Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime), Finset.card_range]
theorem primeMultiplicityCount_primorialIdx (k : ℕ) : primeMultiplicityCount (primorialIdx k) = k := by
  induction k with
  | zero => unfold primeMultiplicityCount; rw [primorialIdx_zero, Nat.primeFactorsList_one, List.length_nil]
  | succ k ih =>
    have hp : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    unfold primeMultiplicityCount at ih ⊢
    rw [primorialIdx_succ, (Nat.perm_primeFactorsList_mul (primorialIdx_ne_zero k) hp.ne_zero).length_eq,
      List.length_append, Nat.primeFactorsList_prime hp, List.length_singleton, ih]
theorem first_incidence_twoD_index_attained {ω Ω : ℕ} (hω : 1 ≤ ω) (hΩ : ω ≤ Ω) :
    let d := 2 ^ (Ω - ω) * primorialIdx ω
    d ≠ 0 ∧ distinctPrimeCount d = ω ∧ primeMultiplicityCount d = Ω := by
  dsimp only; have h2pow : (2 : ℕ) ^ (Ω - ω) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by norm_num))
  have hdist : distinctPrimeCount (2 ^ (Ω - ω) * primorialIdx ω) = ω := by
    by_cases hsub : Ω - ω = 0
    · rw [hsub, pow_zero, one_mul, distinctPrimeCount_primorialIdx]
    · unfold distinctPrimeCount
      rw [Nat.primeFactors_mul h2pow (primorialIdx_ne_zero ω), Nat.primeFactors_prime_pow hsub Nat.prime_two]
      have h2mem : 2 ∈ (primorialIdx ω).primeFactors := by
        rw [primeFactors_primorialIdx]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hω, Nat.nth_prime_zero_eq_two⟩
      rw [Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr h2mem)]; exact distinctPrimeCount_primorialIdx ω
  have hmult : primeMultiplicityCount (2 ^ (Ω - ω) * primorialIdx ω) = Ω := by
    unfold primeMultiplicityCount
    rw [(Nat.perm_primeFactorsList_mul h2pow (primorialIdx_ne_zero ω)).length_eq,
      List.length_append, Nat.Prime.primeFactorsList_pow Nat.prime_two, List.length_replicate]
    change (Ω - ω) + primeMultiplicityCount (primorialIdx ω) = Ω
    rw [primeMultiplicityCount_primorialIdx, Nat.sub_add_cancel hΩ]
  exact ⟨Nat.mul_ne_zero h2pow (primorialIdx_ne_zero ω), hdist, hmult⟩
theorem primorialIdx_values :
    primorialIdx 0 = 1 ∧ primorialIdx 1 = 2 ∧ primorialIdx 2 = 6 ∧ primorialIdx 3 = 30 ∧ primorialIdx 4 = 210 := by
  have h0 : primorialIdx 0 = 1 := primorialIdx_zero
  have h1 : primorialIdx 1 = 2 := by rw [primorialIdx_succ, h0, Nat.nth_prime_zero_eq_two]
  have h2 : primorialIdx 2 = 6 := by rw [primorialIdx_succ, h1, Nat.nth_prime_one_eq_three]
  have h3 : primorialIdx 3 = 30 := by rw [primorialIdx_succ, h2, Nat.nth_prime_two_eq_five]
  have h4 : primorialIdx 4 = 210 := by rw [primorialIdx_succ, h3, Nat.nth_prime_three_eq_seven]
  exact ⟨h0, h1, h2, h3, h4⟩
private theorem ladder_entry {ω Ω d : ℕ} (hω : 1 ≤ ω) (hΩ : ω ≤ Ω) (heq : 2 ^ (Ω - ω) * primorialIdx ω = d) :
    isFirstIncidenceAt d ω Ω := by
  have h := first_incidence_twoD_index_attained hω hΩ; dsimp only at h; rw [heq] at h
  exact ⟨h.2.1, h.2.2, by unfold firstIncidenceIdx; rw [h.2.1, h.2.2]; exact heq⟩
/-- **Exact 10-Point First-Incidence Ladder (`2, 4, 6, 8, 12, 16, 24, 30, 120, 210`).** -/
theorem first_incidence_ladder_ten :
    isFirstIncidenceAt 2 1 1 ∧ isFirstIncidenceAt 4 1 2 ∧ isFirstIncidenceAt 6 2 2 ∧
    isFirstIncidenceAt 8 1 3 ∧ isFirstIncidenceAt 12 2 3 ∧ isFirstIncidenceAt 16 1 4 ∧
    isFirstIncidenceAt 24 2 4 ∧ isFirstIncidenceAt 30 3 3 ∧ isFirstIncidenceAt 120 3 5 ∧
    isFirstIncidenceAt 210 4 4 := by
  obtain ⟨_, h1, h2, h3, h4⟩ := primorialIdx_values
  exact ⟨ladder_entry (ω := 1) (Ω := 1) (by norm_num) (by norm_num) (by rw [h1]; norm_num),
    ladder_entry (ω := 1) (Ω := 2) (by norm_num) (by norm_num) (by rw [h1]; norm_num),
    ladder_entry (ω := 2) (Ω := 2) (by norm_num) (by norm_num) (by rw [h2]; norm_num),
    ladder_entry (ω := 1) (Ω := 3) (by norm_num) (by norm_num) (by rw [h1]; norm_num),
    ladder_entry (ω := 2) (Ω := 3) (by norm_num) (by norm_num) (by rw [h2]; norm_num),
    ladder_entry (ω := 1) (Ω := 4) (by norm_num) (by norm_num) (by rw [h1]; norm_num),
    ladder_entry (ω := 2) (Ω := 4) (by norm_num) (by norm_num) (by rw [h2]; norm_num),
    ladder_entry (ω := 3) (Ω := 3) (by norm_num) (by norm_num) (by rw [h3]; norm_num),
    ladder_entry (ω := 3) (Ω := 5) (by norm_num) (by norm_num) (by rw [h3]; norm_num),
    ladder_entry (ω := 4) (Ω := 4) (by norm_num) (by norm_num) (by rw [h4]; norm_num)⟩
theorem prod_primeFactors_le_self {d : ℕ} (hd : d ≠ 0) : (∏ p ∈ d.primeFactors, p) ≤ d :=
  calc (∏ p ∈ d.primeFactors, p)
      ≤ ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Finset.prod_le_prod fun p hp => Nat.le_self_pow (factorization_ne_zero_of_mem_primeFactors hp) p
    _ = d := by rw [← Nat.prod_factorization_eq_prod_primeFactors (n := d) (· ^ ·), Nat.prod_factorization_pow_eq_self hd]
/-- **`6 * p` Rank-3 Escalation Witness (`p ≥ 5` prime):** minimal positive multiple of `p` with `ω ≥ 3`. -/
theorem rank3_escalation_six_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    distinctPrimeCount (6 * p) = 3 ∧ primeMultiplicityCount (6 * p) = 3 ∧ 30 ≤ 6 * p ∧
    (∀ d : ℕ, d ≠ 0 → p ∣ d → 3 ≤ distinctPrimeCount d → 6 * p ≤ d) := by
  have hp2 : 2 ≠ p := by linarith
  have hp3 : 3 ≠ p := by linarith
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  have hpf : (6 * p).primeFactors = {2, 3, p} := by
    rw [h6, Nat.primeFactors_mul (by norm_num) hp.ne_zero, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, hp.primeFactors]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have h2not : (2 : ℕ) ∉ ({3, p} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by norm_num, hp2⟩
  have h3not : (3 : ℕ) ∉ ({p} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact hp3
  have hdist : distinctPrimeCount (6 * p) = 3 := by
    unfold distinctPrimeCount; rw [hpf, Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h3not, Finset.card_singleton]
  have hmult : primeMultiplicityCount (6 * p) = 3 := by
    unfold primeMultiplicityCount
    rw [h6, (Nat.perm_primeFactorsList_mul (by norm_num) hp.ne_zero).length_eq, List.length_append,
      (Nat.perm_primeFactorsList_mul (by norm_num) (by norm_num)).length_eq, List.length_append,
      Nat.primeFactorsList_prime Nat.prime_two, Nat.primeFactorsList_prime Nat.prime_three,
      Nat.primeFactorsList_prime hp, List.length_singleton, List.length_singleton, List.length_singleton]
  refine ⟨hdist, hmult, by linarith, fun d hd hpd h3 => ?_⟩
  have hpmem : p ∈ d.primeFactors := hp.mem_primeFactors hpd hd
  set S := d.primeFactors.erase p
  have hScard : 2 ≤ S.card := by rw [Finset.card_erase_of_mem hpmem]; exact Nat.le_sub_of_add_le h3
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hScard
  have h6le : 6 ≤ ∏ q ∈ T, q := by
    rw [← primorialIdx_values.2.2.1]
    exact primorialIdx_le_prod_primes 2 T (fun _ hq => Nat.prime_of_mem_primeFactors (Finset.erase_subset p _ (hTsub hq))) hTcard
  have hTleS : (∏ q ∈ T, q) ≤ ∏ q ∈ S, q :=
    Finset.prod_le_prod_of_subset_of_one_le hTsub fun _ hq _ => (Nat.prime_of_mem_primeFactors (Finset.erase_subset p _ hq)).pos
  calc 6 * p ≤ (∏ q ∈ S, q) * p := Nat.mul_le_mul_right p (h6le.trans hTleS)
    _ = p * ∏ q ∈ S, q := mul_comm _ _
    _ = ∏ q ∈ d.primeFactors, q := Finset.mul_prod_erase d.primeFactors (fun x => x) hpmem
    _ ≤ d := prod_primeFactors_le_self hd
theorem rank3_escalation_six_mul_nthPrime {n : ℕ} (hn : 2 ≤ n) :
    distinctPrimeCount (6 * Nat.nth Nat.Prime n) = 3 ∧ primeMultiplicityCount (6 * Nat.nth Nat.Prime n) = 3 ∧
    30 ≤ 6 * Nat.nth Nat.Prime n ∧
    (∀ d : ℕ, d ≠ 0 → Nat.nth Nat.Prime n ∣ d → 3 ≤ distinctPrimeCount d → 6 * Nat.nth Nat.Prime n ≤ d) :=
  rank3_escalation_six_mul_prime (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n)
    (by rw [← Nat.nth_prime_two_eq_five]; exact Nat.nth_monotone Nat.infinite_setOfPred_prime hn)

-- SECTION 3: ERDŐS `n ≥ 3` UPPER-THIRD ZERO-VALUATION GAP & `n = 2` WITNESS
theorem erdos_upper_third_n2_counterexample :
    Nat.centralBinom 2 = 6 ∧
    (Nat.Prime 2 ∧ 2 * 2 < 3 * 2 ∧ 2 ≤ 2 ∧ 2 ∣ Nat.centralBinom 2 ∧ (Nat.centralBinom 2).factorization 2 = 1) ∧
    (Nat.Prime 3 ∧ 2 * 2 / 3 < 3 ∧ 3 ∣ Nat.centralBinom 2 ∧ (Nat.centralBinom 2).factorization 3 = 1) := by
  have hcb : Nat.centralBinom 2 = 6 := rfl
  have hfac6 : (6 : ℕ).factorization = (2 : ℕ).factorization + (3 : ℕ).factorization :=
    Nat.factorization_mul (a := 2) (b := 3) (by norm_num) (by norm_num)
  have hv2 : (6 : ℕ).factorization 2 = 1 := by
    rw [hfac6, Finsupp.add_apply, Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have hv3 : (6 : ℕ).factorization 3 = 1 := by
    rw [hfac6, Finsupp.add_apply, Nat.factorization_eq_zero_of_lt (by norm_num), Nat.prime_three.factorization_self]
  refine ⟨hcb, ⟨Nat.prime_two, by norm_num, le_rfl, ?_, ?_⟩, ⟨Nat.prime_three, by norm_num, ?_, ?_⟩⟩
  · rw [hcb]; exact ⟨3, rfl⟩
  · rw [hcb]; exact hv2
  · rw [hcb]; exact ⟨2, rfl⟩
  · rw [hcb]; exact hv3
theorem erdos_upper_third_zero_valuation_gap {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hlo : 2 * n < 3 * p) (hhi : p ≤ n) :
    (Nat.centralBinom n).factorization p = 0 ∧ ¬ p ∣ Nat.centralBinom n ∧
    (Nat.factorial (2 * n)).factorization p = 2 * (Nat.factorial n).factorization p ∧
    (Nat.factorial (2 * n)).factorization p - 2 * (Nat.factorial n).factorization p = 0 := by
  have hfac0 : (Nat.centralBinom n).factorization p = 0 :=
    Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hhi hlo
  have hndvd : ¬ p ∣ Nat.centralBinom n := fun hdvd => by
    have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hdvd
    rw [hfac0] at hpos; exact Nat.lt_irrefl 0 hpos
  have hchoose_fac : Nat.centralBinom n * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by linarith)
    have hsub : 2 * n - n = n := by rw [two_mul, Nat.add_sub_cancel]
    rw [hsub] at h; exact h
  have hval : (Nat.factorial (2 * n)).factorization p = 2 * (Nat.factorial n).factorization p := by
    have hmul := congrArg (fun m : ℕ => m.factorization p) hchoose_fac
    rw [Nat.factorization_mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero n), Finsupp.add_apply,
      Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, hfac0, zero_add, ← two_mul] at hmul
    exact hmul.symm
  exact ⟨hfac0, hndvd, hval, by rw [hval, Nat.sub_self]⟩

-- SECTION 4: DYADIC `N = 2 ^ k` (`k ≥ 2`) CONSTANT-OCTAVE & ODD SHELL BINOMIAL
theorem dyadic_shell_endpoints (k : ℕ) :
    (2 ^ k) * (2 ^ k) = 2 ^ (2 * k) ∧ 2 * (2 ^ k) = 2 ^ (k + 1) ∧ upper (2 ^ k) = 2 ^ (2 * k) + 2 ^ (k + 1) := by
  have hsq : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, ← two_mul]
  have h2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
  exact ⟨hsq, h2, by unfold upper; rw [hsq, h2]⟩
theorem dyadic_shell_upper_lt_next_octave {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (2 * k) + 2 ^ (k + 1) < 2 ^ (2 * k + 1) :=
  have hlt : 2 ^ (k + 1) < 2 ^ (2 * k) := Nat.pow_lt_pow_right (by norm_num) (by linarith)
  calc 2 ^ (2 * k) + 2 ^ (k + 1) < 2 ^ (2 * k) + 2 ^ (2 * k) := Nat.add_lt_add_left hlt _
    _ = 2 ^ (2 * k + 1) := by rw [pow_succ, mul_two]
theorem dyadic_shell_constant_octave {k m : ℕ} (hk : 2 ≤ k)
    (hlo : 2 ^ (2 * k) < m) (hhi : m ≤ 2 ^ (2 * k) + 2 ^ (k + 1)) : Nat.log 2 m = 2 * k :=
  Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_of_lt hlo) (lt_of_le_of_lt hhi (dyadic_shell_upper_lt_next_octave hk))
theorem dyadic_shell_choose_odd {k : ℕ} (hk : 2 ≤ k) :
    Odd (Nat.choose (2 ^ (2 * k) + 2 ^ (k + 1)) (2 ^ (k + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htop : 2 ^ (2 * (m + 2)) + 2 ^ (m + 2 + 1) = 2 ^ (m + 3) * (2 ^ (m + 1) + 1) := by
    rw [show 2 * (m + 2) = (m + 3) + (m + 1) by ring, show m + 2 + 1 = m + 3 by ring, pow_add 2 (m + 3) (m + 1)]; ring
  have hmod : Nat.choose (2 ^ (2 * (m + 2)) + 2 ^ (m + 2 + 1)) (2 ^ (m + 2 + 1)) ≡
      Nat.choose (2 ^ (m + 1) + 1) 1 [MOD 2] := by
    have h0 : Nat.choose (2 ^ (m + 3) * (2 ^ (m + 1) + 1)) (2 ^ (m + 3) * 1) ≡
        Nat.choose (2 ^ (m + 1) + 1) 1 [MOD 2] := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    rw [← htop, mul_one] at h0; exact h0
  rw [Nat.choose_one_right, Nat.ModEq] at hmod; rw [Nat.odd_iff, hmod, pow_succ', Nat.mul_add_mod]
theorem dyadic_shell_choose_factorization_two {k : ℕ} (hk : 2 ≤ k) :
    (Nat.choose (2 ^ (2 * k) + 2 ^ (k + 1)) (2 ^ (k + 1))).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (dyadic_shell_choose_odd hk).not_two_dvd_nat
theorem dyadic_k1_boundary_contrast :
    2 ^ (2 * 1) + 2 ^ (1 + 1) = 8 ∧ Nat.log 2 8 = 3 ∧
    Nat.choose (2 ^ (2 * 1) + 2 ^ (1 + 1)) (2 ^ (1 + 1)) = 70 ∧
    ¬ Odd (Nat.choose (2 ^ (2 * 1) + 2 ^ (1 + 1)) (2 ^ (1 + 1))) := by
  have hch : Nat.choose (2 ^ (2 * 1) + 2 ^ (1 + 1)) (2 ^ (1 + 1)) = 70 := rfl
  refine ⟨by norm_num, Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num), hch, ?_⟩
  rw [hch, Nat.not_odd_iff]

-- SECTION 5: MASTER EXPORT BUNDLE
def TelescopedLegendreShellWallisBundle : Prop :=
  (∀ n d q : ℕ, n < d → n < q → upper n < d * q) ∧
  (∀ n d q : ℕ, n < q → d * q ≤ upper n → d ≤ n) ∧
  (∀ m n q : ℕ, 0 < m → m ≤ upper n → n < q → ¬ q * q ∣ m) ∧
  (∀ n m p q : ℕ, 0 < m → m ≤ upper n → p.Prime → q.Prime → n < p → n < q → p ∣ m → q ∣ m → p = q) ∧
  (∀ n d q : ℕ, n < q → 1 < d → d * q ≤ upper n → 2 ≤ d ∧ d ≤ n) ∧
  (∀ (n : ℕ) (xs : List ℕ), xs.prod = bank n xs * tail n xs) ∧
  (∀ n m : ℕ, 0 < m → m = bank n m.primeFactorsList * unseen n m * target n m) ∧
  (∀ (n : ℕ) (s : Finset ℕ) (w : ℕ → ℕ), (∀ m ∈ s, n * n < m) →
    (∏ m ∈ s, m ^ w m) = (∏ m ∈ s, (bank n m.primeFactorsList) ^ w m) *
      (∏ m ∈ s, (unseen n m) ^ w m) * (∏ m ∈ s, (target n m) ^ w m)) ∧
  (∀ (ds qs : Finset ℕ) (price : ℕ → ℕ → ℕ), (∑ d ∈ ds, ∑ q ∈ qs, price d q) = (∑ q ∈ qs, ∑ d ∈ ds, price d q)) ∧
  (∀ n : ℕ, n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n) ∧
  (∀ n : ℤ, let H : ℤ → ℤ → ℤ → ℤ := fun a b j => 8 * (4 * j + 1) * (b * j + a) + b
    (2 * n + 1) ^ 2 * H 1 4 (n + 1) * (4 * n + 1) + 36 = 4 * (n + 1) ^ 2 * H 1 4 n * (4 * (n + 1) + 1) ∧
    (2 * n + 1) ^ 2 * H 1 2 (n + 1) * (2 * n + 1) = 4 * (n + 1) ^ 2 * H 1 2 n * (2 * (n + 1) + 1) + (12 * n + 2)) ∧
  (∀ d : ℕ, d ≠ 0 → 2 ^ (primeMultiplicityCount d - distinctPrimeCount d) * primorialIdx (distinctPrimeCount d) ≤ d) ∧
  (∀ ω Ω : ℕ, 1 ≤ ω → ω ≤ Ω →
    let d := 2 ^ (Ω - ω) * primorialIdx ω; d ≠ 0 ∧ distinctPrimeCount d = ω ∧ primeMultiplicityCount d = Ω) ∧
  (∀ n : ℕ, 2 ≤ n → distinctPrimeCount (6 * Nat.nth Nat.Prime n) = 3 ∧
    primeMultiplicityCount (6 * Nat.nth Nat.Prime n) = 3 ∧ 30 ≤ 6 * Nat.nth Nat.Prime n ∧
    (∀ d : ℕ, d ≠ 0 → Nat.nth Nat.Prime n ∣ d → 3 ≤ distinctPrimeCount d → 6 * Nat.nth Nat.Prime n ≤ d)) ∧
  (∀ n p : ℕ, 3 ≤ n → p.Prime → 2 * n < 3 * p → p ≤ n →
    (Nat.centralBinom n).factorization p = 0 ∧ ¬ p ∣ Nat.centralBinom n ∧
    (Nat.factorial (2 * n)).factorization p = 2 * (Nat.factorial n).factorization p ∧
    (Nat.factorial (2 * n)).factorization p - 2 * (Nat.factorial n).factorization p = 0) ∧
  (∀ k m : ℕ, 2 ≤ k → 2 ^ (2 * k) < m → m ≤ 2 ^ (2 * k) + 2 ^ (k + 1) → Nat.log 2 m = 2 * k) ∧
  (∀ k : ℕ, 2 ≤ k → Odd (Nat.choose (2 ^ (2 * k) + 2 ^ (k + 1)) (2 ^ (k + 1)))) ∧
  (∀ k : ℕ, 2 ≤ k → (Nat.choose (2 ^ (2 * k) + 2 ^ (k + 1)) (2 ^ (k + 1))).factorization 2 = 0)

theorem telescoped_legendre_shell_wallis_bundle : TelescopedLegendreShellWallisBundle :=
  ⟨@two_large_factors, @large_factor_cofactor_le, @no_large_square, @unique_late_prime,
   @composite_cofactor_window, split_list, @pointwise_factorization, weighted_shell,
   cofactor_coordinate_transpose, wallis, correction_polynomial,
   @first_incidence_twoD_index_bound, @first_incidence_twoD_index_attained,
   @rank3_escalation_six_mul_nthPrime, @erdos_upper_third_zero_valuation_gap,
   @dyadic_shell_constant_octave, @dyadic_shell_choose_odd, @dyadic_shell_choose_factorization_two⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TelescopedLegendreShellAndWallisChebyshevBridge
