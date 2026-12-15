import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board #115 — Almost Perfect Numbers: Parity Factorization & Two-Odd-Prime Obstruction

Upstream open target: `FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean`
(Non-Power-of-2 Almost Perfect Numbers Conjecture, **OPEN**: does there exist `n` with
`1 + σ 1 n = 2 * n` that is not a power of `2`?).

Pure discrete (`ℕ` / `ArithmeticFunction.sigma` / `Nat.factorization`, zero `ℝ` / `ℂ` imports,
zero forbidden tokens) formalization matching the upstream `AlmostPerfect` definition verbatim:

1. **All Powers of 2 Are Almost Perfect (`almostPerfect_two_pow`)**:
   proves `AlmostPerfect (2 ^ k)` for every `k : ℕ`.
2. **Exact Odd-Prime Even-Exponent Law (`almostPerfect_odd_prime_factorization_even`)**:
   proves that every odd prime divisor `p` of an almost perfect number `n` appears with even
   exponent `Even (n.factorization p)`, and hence every almost perfect number has the exact form
   `n = 2 ^ a * m ^ 2` with `Odd m` (`almostPerfect_eq_two_pow_mul_odd_sq`), so
   `n = k ^ 2 ∨ n = 2 * k ^ 2` (`almostPerfect_eq_sq_or_two_mul_sq`).
3. **Complete Elimination of Single-Odd-Prime Numbers (`not_almostPerfect_two_pow_mul_odd_prime_pow`)**:
   proves via the exact identity `2 ^ (a + 1) * S = p * S` (`S = ∑_{i < e} p ^ i > 0`) that NO
   number of the form `2 ^ a * p ^ e` (`p` odd prime, `e ≥ 1`) is almost perfect — immediately
   eliminating all odd primes, all odd prime powers, and all `n = 2 ^ a * p ^ e`.
4. **Elimination of All Squarefree `n > 2` (`not_almostPerfect_squarefree_of_gt_two`)**.
5. **Two-Distinct-Odd-Prime-Squares Floor (`almostPerfect_not_two_pow_has_two_odd_prime_sq`)**:
   every non-power-of-2 almost perfect number has at least two distinct odd prime divisors `p ≠ q`
   satisfying `p ^ 2 * q ^ 2 ∣ n` (and hence `225 ≤ n`).

**Status:** Existence or nonexistence of a non-power-of-2 almost perfect number remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard115

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ## Section 1: Exact Upstream Definition & Powers of Two -/

/-- Exact upstream definition: `n` is almost perfect if `1 + σ 1 n = 2 * n`. -/
def AlmostPerfect (n : ℕ) : Prop :=
  1 + σ 1 n = 2 * n

theorem not_almostPerfect_zero : ¬ AlmostPerfect 0 := by
  unfold AlmostPerfect; simp

theorem almostPerfect_pos {n : ℕ} (h : AlmostPerfect n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd h not_almostPerfect_zero
  · exact hpos

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := e)

private lemma one_add_sum_two_pow (k : ℕ) :
    1 + ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

/-- Every power of `2` is almost perfect (`∀ k : ℕ, AlmostPerfect (2 ^ k)`). -/
theorem almostPerfect_two_pow (k : ℕ) : AlmostPerfect (2 ^ k) := by
  unfold AlmostPerfect
  rw [sigma_one_prime_pow Nat.prime_two k, one_add_sum_two_pow k, pow_succ']

/-! ## Section 2: Exact Odd-Prime Even-Exponent Law & Square Characterization -/

private lemma odd_sum_odd_pow_iff {p : ℕ} (hp : Odd p) :
    ∀ e : ℕ, Odd (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ Even e
  | 0 => by simp
  | e + 1 => by
    rw [Finset.sum_range_succ]
    have hpow_odd : Odd (p ^ (e + 1)) := hp.pow
    have ih := odd_sum_odd_pow_iff hp e
    constructor
    · intro hodd
      have hsum_even : Even (∑ i ∈ Finset.range (e + 1), p ^ i) := by
        rcases Nat.even_or_odd (∑ i ∈ Finset.range (e + 1), p ^ i) with hev | hod
        · exact hev
        · exfalso
          have hcomp : Even ((∑ i ∈ Finset.range (e + 1), p ^ i) + p ^ (e + 1)) :=
            hod.add_odd hpow_odd
          exact (Nat.not_even_iff_odd.mpr hodd) hcomp
      have hnot_odd : ¬ Odd (∑ i ∈ Finset.range (e + 1), p ^ i) :=
        Nat.not_odd_iff_even.mpr hsum_even
      have hnot_even : ¬ Even e := fun he => hnot_odd (ih.mpr he)
      rcases Nat.even_or_odd e with he | ⟨r, hr⟩
      · exact absurd he hnot_even
      · exact ⟨r + 1, by linarith⟩
    · intro hev
      rcases hev with ⟨r, hr⟩
      have he_odd : Odd e := by
        cases r with
        | zero => linarith
        | succ r' => exact ⟨r', by linarith⟩
      have hsum_even : Even (∑ i ∈ Finset.range (e + 1), p ^ i) := by
        rcases Nat.even_or_odd (∑ i ∈ Finset.range (e + 1), p ^ i) with he | ho
        · exact he
        · exact absurd (ih.mp ho) (Nat.not_even_iff_odd.mpr he_odd)
      exact hsum_even.add_odd hpow_odd

theorem odd_sigma_one_of_almostPerfect {n : ℕ} (h : AlmostPerfect n) : Odd (σ 1 n) := by
  have hn : 0 < n := almostPerfect_pos h
  refine ⟨n - 1, ?_⟩
  unfold AlmostPerfect at h
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  linarith

/-- **Even-Exponent Law for Odd Primes:** Every odd prime divisor of an almost perfect number
has even multiplicity in its prime factorization. -/
theorem almostPerfect_odd_prime_factorization_even {n p : ℕ} (h : AlmostPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) : Even (n.factorization p) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (almostPerfect_pos h)
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set e := n.factorization p
  have hdecomp : p ^ e * (n / p ^ e) = n :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hcop : (p ^ e).Coprime (n / p ^ e) :=
    (Nat.coprime_ordCompl hp hn0).pow_left e
  have hsig : σ 1 n = σ 1 (p ^ e) * σ 1 (n / p ^ e) := by
    conv_lhs => rw [← hdecomp]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hodd_all : Odd (σ 1 n) := odd_sigma_one_of_almostPerfect h
  rw [hsig] at hodd_all
  have hodd_pe : Odd (σ 1 (p ^ e)) := (Nat.odd_mul.mp hodd_all).1
  rw [sigma_one_prime_pow hp e] at hodd_pe
  exact (odd_sum_odd_pow_iff hp_odd e).mp hodd_pe

private lemma eq_two_pow_mul_odd_sq_of_even_odd_fac :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ≠ 2 → Even (n.factorization p)) →
      ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hev
    by_cases h1 : n = 1
    · exact ⟨0, 1, ⟨0, rfl⟩, by rw [h1]; norm_num⟩
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, hk⟩ := h2
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; linarith
        · exact hpos
      have hk_lt : k < n := by linarith
      have hev_k : ∀ p : ℕ, p.Prime → p ≠ 2 → Even (k.factorization p) := by
        intro p hp hp2
        have hfac : n.factorization p = (2 : ℕ).factorization p + k.factorization p := by
          rw [hk, Nat.factorization_mul (by norm_num) (Nat.ne_of_gt hk_pos), Finsupp.add_apply]
        have h2p : (2 : ℕ).factorization p = 0 := by
          rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp2]
        rw [h2p, zero_add] at hfac
        exact hfac ▸ hev p hp hp2
      obtain ⟨a, m, hm_odd, hkeq⟩ := ih k hk_lt hk_pos hev_k
      exact ⟨a + 1, m, hm_odd, by rw [hk, hkeq, _root_.pow_succ']; ring⟩
    · -- `n > 1` is odd: peel `p ^ 2` where `p = n.minFac`!
      have hn2 : 2 ≤ n := Nat.lt_of_le_of_ne hn (Ne.symm h1)
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by linarith)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp2 : p ≠ 2 := fun h => h2 (h ▸ hpn)
      have hfac_pos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hn) hpn
      rcases hev p hp hp2 with ⟨r, hr⟩
      have hr1 : 1 ≤ r := by linarith
      have hp2_dvd : p ^ 2 ∣ n := by
        have hle : 2 ≤ n.factorization p := by linarith
        exact dvd_trans (pow_dvd_pow p hle) (Nat.ordProj_dvd n p)
      obtain ⟨k, hk⟩ := hp2_dvd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; linarith
        · exact hpos
      have hk_lt : k < n := by
        have hp_sq_gt : 1 < p ^ 2 := by have := hp.two_le; nlinarith
        have : 1 * k < p ^ 2 * k := Nat.mul_lt_mul_of_pos_right hp_sq_gt hk_pos
        simpa [← hk] using this
      have hev_k : ∀ q : ℕ, q.Prime → q ≠ 2 → Even (k.factorization q) := by
        intro q hq hq2
        have hfac : n.factorization q = (p ^ 2).factorization q + k.factorization q := by
          rw [hk, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (Nat.ne_of_gt hk_pos),
              Finsupp.add_apply]
        have hev_p2 : Even ((p ^ 2).factorization q) := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          exact ⟨p.factorization q, by ring⟩
        have hev_n := hev q hq hq2
        rw [hfac] at hev_n
        rcases hev_n with ⟨u, hu⟩; rcases hev_p2 with ⟨v, hv⟩
        refine ⟨u - v, ?_⟩
        have hvu : v ≤ u := by linarith
        have hsub : u - v + v = u := Nat.sub_add_cancel hvu
        linarith
      obtain ⟨a, m, hm_odd, hkeq⟩ := ih k hk_lt hk_pos hev_k
      have ha0 : a = 0 := by
        cases a with
        | zero => rfl
        | succ a' =>
          exfalso; apply h2
          rw [hk, hkeq, _root_.pow_succ']
          exact ⟨p ^ 2 * (2 ^ a' * m ^ 2), by ring⟩
      rw [ha0, pow_zero, one_mul] at hkeq
      refine ⟨0, p * m, (hp.odd_of_ne_two hp2).mul hm_odd, ?_⟩
      rw [hk, hkeq]; ring

/-- **Exact Structural Decomposition of Almost Perfect Numbers:**
Every almost perfect number `n` has the form `n = 2 ^ a * m ^ 2` with `m` odd. -/
theorem almostPerfect_eq_two_pow_mul_odd_sq {n : ℕ} (h : AlmostPerfect n) :
    ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m ^ 2 :=
  eq_two_pow_mul_odd_sq_of_even_odd_fac n (almostPerfect_pos h)
    fun _ hp hp2 => almostPerfect_odd_prime_factorization_even h hp hp2

/-- Every almost perfect number is either a square `k ^ 2` or twice a square `2 * k ^ 2`. -/
theorem almostPerfect_eq_sq_or_two_mul_sq {n : ℕ} (h : AlmostPerfect n) :
    (∃ k : ℕ, n = k ^ 2) ∨ (∃ k : ℕ, n = 2 * k ^ 2) := by
  obtain ⟨a, m, _, hn⟩ := almostPerfect_eq_two_pow_mul_odd_sq h
  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; refine ⟨2 ^ r * m, ?_⟩
    rw [hn, hr]; ring
  · right; refine ⟨2 ^ r * m, ?_⟩
    rw [hn, hr]; ring

/-! ## Section 3: Exact Elimination of `2 ^ a * p ^ e`, Odd Prime Powers, & Squarefree `n > 2` -/

/-- **Single-Odd-Prime Impossibility (`2^(a+1) = p` Obstruction):**
No integer of the form `2 ^ a * p ^ e` (`p` odd prime, `e ≥ 1`) is almost perfect. -/
theorem not_almostPerfect_two_pow_mul_odd_prime_pow {a p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    ¬ AlmostPerfect (2 ^ a * p ^ e) := by
  intro hap
  unfold AlmostPerfect at hap
  have hcop : (2 ^ a).Coprime (p ^ e) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 (((Nat.dvd_prime hp).mp h).resolve_left (by norm_num)).symm).pow_left a).pow_right e
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime_pow Nat.prime_two a, sigma_one_prime_pow hp e] at hap
  set S : ℕ := ∑ i ∈ Finset.range e, p ^ i
  have hS_pos : 0 < S := by
    have h0 : 0 ∈ Finset.range e := Finset.mem_range.mpr he
    have hle : p ^ 0 ≤ S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    exact lt_of_lt_of_le Nat.zero_lt_one (by simpa using hle)
  have hsig_top : ∑ i ∈ Finset.range (e + 1), p ^ i = S + p ^ e := Finset.sum_range_succ _ e
  have hsig_bot : ∑ i ∈ Finset.range (e + 1), p ^ i = 1 + p * S := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => _root_.pow_succ' p i
  have h2sum : 1 + ∑ i ∈ Finset.range (a + 1), 2 ^ i = 2 ^ (a + 1) := one_add_sum_two_pow a
  -- Key identity: `(1 + σ(2^a)) * σ(p^e) = 2^(a+1) * (S + p^e)` AND `= σ(p^e) + (2^(a+1) * p^e - 1)`!
  have hmul : 2 ^ (a + 1) * (S + p ^ e) = p * S + 2 ^ (a + 1) * p ^ e := by
    have h1 : (1 + ∑ i ∈ Finset.range (a + 1), 2 ^ i) * (∑ i ∈ Finset.range (e + 1), p ^ i) =
        2 ^ (a + 1) * (S + p ^ e) := by rw [h2sum, hsig_top]
    have h2 : (1 + ∑ i ∈ Finset.range (a + 1), 2 ^ i) * (∑ i ∈ Finset.range (e + 1), p ^ i) =
        (1 + p * S) +
          (∑ i ∈ Finset.range (a + 1), 2 ^ i) * (∑ i ∈ Finset.range (e + 1), p ^ i) := by
      rw [← hsig_bot]; ring
    have h3 : 2 * (2 ^ a * p ^ e) = 2 ^ (a + 1) * p ^ e := by rw [_root_.pow_succ']; ring
    rw [h3] at hap
    linarith
  have hcancel : 2 ^ (a + 1) * S = p * S := by linarith
  have heq : 2 ^ (a + 1) = p := Nat.eq_of_mul_eq_mul_right hS_pos hcancel
  have h2p : 2 ∣ p := heq ▸ dvd_pow_self 2 (Nat.succ_ne_zero a)
  exact hp2 (((Nat.dvd_prime hp).mp h2p).resolve_left (by norm_num)).symm

theorem not_almostPerfect_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    ¬ AlmostPerfect (p ^ e) := by
  simpa using not_almostPerfect_two_pow_mul_odd_prime_pow (a := 0) hp hp2 he

theorem not_almostPerfect_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ AlmostPerfect p := by
  simpa using not_almostPerfect_odd_prime_pow hp hp2 (le_refl 1)

/-- No squarefree integer `n > 2` is almost perfect. -/
theorem not_almostPerfect_squarefree_of_gt_two {n : ℕ} (hsq : Squarefree n) (hgt : 2 < n) :
    ¬ AlmostPerfect n := by
  intro hap
  obtain ⟨a, m, hm_odd, hn⟩ := almostPerfect_eq_two_pow_mul_odd_sq hap
  have hm1 : m = 1 := by
    by_contra hm_ne
    have hm_pos : 0 < m := hm_odd.pos
    have hm2 : 2 ≤ m := Nat.lt_of_le_of_ne hm_pos (Ne.symm hm_ne)
    have hm_sq : m * m ∣ n := ⟨2 ^ a, by rw [hn]; ring⟩
    have hunit : IsUnit m := hsq m hm_sq
    rw [Nat.isUnit_iff] at hunit; linarith
  have ha_le : a ≤ 1 := by
    by_contra ha_gt
    have ha2 : 2 ≤ a := Nat.lt_of_not_ge ha_gt
    have h4 : 2 * 2 ∣ n := dvd_trans (by rw [← sq]; exact pow_dvd_pow 2 ha2) ⟨m ^ 2, hn⟩
    have hunit : IsUnit (2 : ℕ) := hsq 2 h4
    rw [Nat.isUnit_iff] at hunit; norm_num at hunit
  rw [hm1, one_pow, mul_one] at hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with rfl | rfl <;> rw [hn] at hgt <;> norm_num at hgt

/-! ## Section 4: Two-Distinct-Odd-Prime-Squares Floor for Non-Power-of-2 Almost Perfect Numbers -/

/-- **Two-Distinct-Odd-Prime-Squares Obstruction:**
Every almost perfect number `n` that is NOT a power of `2` has at least two distinct odd prime
divisors `p ≠ q` with `p ^ 2 * q ^ 2 ∣ n` (and consequently `225 ≤ n`). -/
theorem almostPerfect_not_two_pow_has_two_odd_prime_sq {n : ℕ}
    (hap : AlmostPerfect n) (hnot : ¬ ∃ k : ℕ, n = 2 ^ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 * q ^ 2 ∣ n ∧ 225 ≤ n := by
  obtain ⟨a, m, hm_odd, hn⟩ := almostPerfect_eq_two_pow_mul_odd_sq hap
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    apply hnot
    exact ⟨a, by rw [hn, hm1, one_pow, mul_one]⟩
  have hm2 : 2 ≤ m := Nat.lt_of_le_of_ne hm_odd.pos (Ne.symm hm_ne1)
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by linarith)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp2 : p ≠ 2 := fun h =>
    (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr (h ▸ hpm))
  -- Peel all factors of `p` from `m`: `m = p ^ e * r` with `p ∤ r`
  set e := m.factorization p
  set r := m / p ^ e
  have hm_decomp : p ^ e * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hm_odd.pos) hpm
  have hcop_pr : (p ^ e).Coprime r := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hm_odd.pos)).pow_left e
  have hr_ne1 : r ≠ 1 := by
    intro hr1
    rw [hr1, mul_one] at hm_decomp
    have hn_eq : n = 2 ^ a * p ^ (2 * e) := by
      rw [hn, ← hm_decomp]; ring
    rw [hn_eq] at hap
    exact not_almostPerfect_two_pow_mul_odd_prime_pow hp hp2 (by linarith) hap
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hpos
    · rw [hr0, mul_zero] at hm_decomp; linarith [hm_odd.pos]
    · exact hpos
  have hr2 : 2 ≤ r := Nat.lt_of_le_of_ne hr_pos (Ne.symm hr_ne1)
  set q := r.minFac
  have hq : q.Prime := Nat.minFac_prime (by linarith)
  have hqr : q ∣ r := Nat.minFac_dvd r
  have hqm : q ∣ m := hm_decomp ▸ dvd_mul_of_dvd_right hqr (p ^ e)
  have hq2 : q ≠ 2 := fun h =>
    (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr (h ▸ hqm))
  have hpq : p ≠ q := by
    intro heq
    have hp_dvd_r : p ∣ r := heq ▸ hqr
    have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (Nat.ne_of_gt he_pos)
    have hdiv1 : p ∣ Nat.gcd (p ^ e) r := Nat.dvd_gcd hp_dvd_pe hp_dvd_r
    rw [hcop_pr.gcd_eq_one] at hdiv1
    exact hp.not_dvd_one hdiv1
  have hcop_pq : (p ^ 2).Coprime (q ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr fun h =>
      hpq (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)).pow_left 2).pow_right 2
  have hp2_dvd : p ^ 2 ∣ n := by
    rw [hn]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpm 2) (2 ^ a)
  have hq2_dvd : q ^ 2 ∣ n := by
    rw [hn]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqm 2) (2 ^ a)
  have hpq_dvd : p ^ 2 * q ^ 2 ∣ n := hcop_pq.mul_dvd_of_dvd_of_dvd hp2_dvd hq2_dvd
  have h225 : 225 ≤ n := by
    have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp.two_le hp2.symm
    have hq3 : 3 ≤ q := Nat.lt_of_le_of_ne hq.two_le hq2.symm
    have hnot4 : ¬ Nat.Prime 4 := fun h4 => by
      have := h4.eq_one_or_self_of_dvd 2 (by norm_num)
      norm_num at this
    have hpq_prod : 15 ≤ p * q := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have hq5 : 5 ≤ q := Nat.lt_of_le_of_ne (by linarith : 4 ≤ q) (fun h => hnot4 (h ▸ hq))
        nlinarith
      · have hp5 : 5 ≤ p := Nat.lt_of_le_of_ne (by linarith : 4 ≤ p) (fun h => hnot4 (h ▸ hp))
        nlinarith
    have hsq_ge : 225 ≤ p ^ 2 * q ^ 2 := by
      have : 15 ^ 2 ≤ (p * q) ^ 2 := Nat.pow_le_pow_left hpq_prod 2
      have hring : (p * q) ^ 2 = p ^ 2 * q ^ 2 := by ring
      linarith
    exact le_trans hsq_ge (Nat.le_of_dvd (almostPerfect_pos hap) hpq_dvd)
  exact ⟨p, q, hp, hq, hp2, hq2, hpq, hpq_dvd, h225⟩

end ExactFlickerTheorem.Research.PegBoard115
