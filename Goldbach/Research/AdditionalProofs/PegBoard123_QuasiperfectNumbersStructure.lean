import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Peg Board #123 — Quasiperfect Numbers: Cattaneo's 1951 Full Structural Theorem & Prime-Factor Floors

Upstream open target: `FormalConjectures/Wikipedia/QuasiperfectNumbers.lean`
(Quasiperfect Numbers Conjecture, **OPEN**: does there exist `n : ℕ` with `σ 1 n = 2 * n + 1`?).

Pure discrete (`ℕ` / `ZMod` / `ArithmeticFunction.sigma`, zero `ℝ` / `ℂ` imports, zero forbidden
tokens) formalization matching the exact upstream definition `Quasiperfect n := σ 1 n = 2 * n + 1`,
proving Cattaneo's 1951 structural theorem and prime-factor obstructions unconditionally:

1. **Positivity, Coprimality & Odd Divisor-Sum (`quasiperfect_pos`, `quasiperfect_sigma_coprime_self`, `quasiperfect_odd_sigma`)**:
   every quasiperfect number satisfies `2 ≤ n`, `Nat.Coprime n (σ 1 n)`, and `Odd (σ 1 n)`.
2. **Cattaneo's 1951 Odd-Square Theorem (`quasiperfect_odd_square`, `quasiperfect_mod_eight`)**:
   writing `n = 2 ^ a * m ^ 2` (`Odd m`) from `Odd (σ 1 n)`, proves
   `(2 ^ (a + 1) - 1) * (σ 1 (m ^ 2) - m ^ 2) = m ^ 2 + 1`; for `a ≥ 1`, `2 ^ (a + 1) - 1 ≡ 3 (mod 4)`
   has a prime divisor `p ≡ 3 (mod 4)` dividing `m ^ 2 + 1`, contradicting quadratic non-residuosity
   of `-1` modulo `p` (`ZMod.exists_sq_eq_neg_one_iff`). Thus `a = 0`, `n = m ^ 2` with `Odd m`,
   forcing `n % 8 = 1` and `σ 1 n % 8 = 3`.
3. **Cattaneo's Mod-4 Prime & Exponent Law (`quasiperfect_has_prime_mod4_eq_one_and_exp_mod4_eq_two`)**:
   since `σ 1 n ≡ 3 (mod 4)` while `σ 1 (p ^ (2b)) ≡ 1 (mod 4)` whenever `p % 4 = 3` or `Even b`,
   every quasiperfect number has a prime divisor `p` with `p % 4 = 1` and `n.factorization p % 4 = 2`.
4. **Distinct-Prime-Factor Floors (`quasiperfect_card_primeFactors_ge_three`, `quasiperfect_card_primeFactors_ge_five_of_not_three_dvd`)**:
   via pure-`ℕ` multiplicativity `(∏ p ∈ n.primeFactors, (p - 1)) * σ 1 n < (∏ p ∈ n.primeFactors, p) * n`,
   proves `3 ≤ n.primeFactors.card` unconditionally (eliminating all prime powers and products of two
   prime powers, forcing `11025 ≤ n`) and `5 ≤ n.primeFactors.card` whenever `3 ∤ n`.

**Status:** Existence or nonexistence of a quasiperfect number (`exists_quasiperfect`) remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard123

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ## Section 1: Exact Upstream Predicate, Basic Properties & Odd Divisor-Sum Factorization -/

/-- Exact upstream predicate: `n` is quasiperfect if `σ 1 n = 2 * n + 1`. -/
def Quasiperfect (n : ℕ) : Prop :=
  σ 1 n = 2 * n + 1

theorem not_quasiperfect_zero : ¬ Quasiperfect 0 := by
  unfold Quasiperfect; simp

theorem not_quasiperfect_one : ¬ Quasiperfect 1 := by
  unfold Quasiperfect; simp

theorem quasiperfect_pos {n : ℕ} (h : Quasiperfect n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd h not_quasiperfect_zero
  · exact hpos

theorem quasiperfect_two_le {n : ℕ} (h : Quasiperfect n) : 2 ≤ n := by
  have hpos : 1 ≤ n := quasiperfect_pos h
  rcases lt_or_eq_of_le hpos with hlt | heq
  · exact hlt
  · exact absurd (heq ▸ h) not_quasiperfect_one

/-- Every quasiperfect number is coprime to its divisor sum (`Nat.Coprime n (σ 1 n)`). -/
theorem quasiperfect_sigma_coprime_self {n : ℕ} (h : Quasiperfect n) :
    Nat.Coprime n (σ 1 n) := by
  rw [h, mul_comm 2 n]
  unfold Nat.Coprime
  rw [Nat.gcd_mul_left_add_right, Nat.gcd_one_right]

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := e)

private lemma odd_sum_odd_pow_iff {p : ℕ} (hp : Odd p) :
    ∀ e : ℕ, Odd (∑ i ∈ range (e + 1), p ^ i) ↔ Even e
  | 0 => by simp
  | e + 1 => by
    rw [sum_range_succ]
    have hpow_odd : Odd (p ^ (e + 1)) := hp.pow
    have ih := odd_sum_odd_pow_iff hp e
    constructor
    · intro hodd
      have hsum_even : Even (∑ i ∈ range (e + 1), p ^ i) := by
        rcases Nat.even_or_odd (∑ i ∈ range (e + 1), p ^ i) with hev | hod
        · exact hev
        · exfalso
          have hcomp : Even ((∑ i ∈ range (e + 1), p ^ i) + p ^ (e + 1)) := hod.add_odd hpow_odd
          exact (Nat.not_even_iff_odd.mpr hodd) hcomp
      have hnot_even : ¬ Even e := fun he => (Nat.not_even_iff_odd.mpr (ih.mpr he)) hsum_even
      exact (Nat.not_even_iff_odd.mp hnot_even).add_one
    · intro hev
      have hodd_e : Odd e := by
        rcases Nat.even_or_odd e with he | ho
        · exfalso
          exact (Nat.not_even_iff_odd.mpr he.add_one) hev
        · exact ho
      have hsum_even : Even (∑ i ∈ range (e + 1), p ^ i) := by
        rcases Nat.even_or_odd (∑ i ∈ range (e + 1), p ^ i) with he | ho
        · exact he
        · exact absurd (ih.mp ho) (Nat.not_even_iff_odd.mpr hodd_e)
      exact hsum_even.add_odd hpow_odd

private lemma odd_prime_factorization_even_of_odd_sigma {n : ℕ} (hn : 0 < n)
    (hodd : Odd (σ 1 n)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Even (n.factorization p) := by
  have hp_odd : Odd p := by
    rcases Nat.even_or_odd p with hev | ho
    · exfalso
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp hev)).symm
    · exact ho
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left _
  have hmul : σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 (n / p ^ n.factorization p) := by
    conv_lhs => rw [← hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [hmul] at hodd
  have hpow_odd : Odd (σ 1 (p ^ n.factorization p)) := (Nat.odd_mul.mp hodd).1
  rw [sigma_one_prime_pow hp] at hpow_odd
  exact (odd_sum_odd_pow_iff hp_odd (n.factorization p)).mp hpow_odd

private lemma prod_primeFactors_pow_eq_self :
    ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set e := n.factorization p
      set m := n / p ^ e
      have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have he_pos : 0 < e := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp (Nat.minFac_dvd n)
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by linarith
        rw [this, mul_zero] at hsplit; linarith
      have hm_lt : m < n := by
        have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt he_pos) p)
        nlinarith
      have hpf_pe : (p ^ e).primeFactors = {p} := Nat.primeFactors_pow p (Nat.ne_of_gt he_pos) ▸ hp.primeFactors
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hsplit, Nat.primeFactors_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
          hpf_pe, Finset.singleton_union]
      have hp_notMem : p ∉ m.primeFactors := fun hmem =>
        Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hn) (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf_eq, Finset.prod_insert hp_notMem]
      have hcongr : ∏ q ∈ m.primeFactors, q ^ n.factorization q =
          ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqne : q ≠ p := fun heq => hp_notMem (heq ▸ hq)
        have hfac_eq : n.factorization q = m.factorization q := by
          rw [← hsplit, Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization]
          have h0 : (Finsupp.single p 1 : ℕ →₀ ℕ) q = 0 := Finsupp.single_eq_of_ne hqne
          simp [h0]
        rw [hfac_eq]
      rw [hcongr, ih m hm_lt hm_pos, hsplit]

private lemma eq_two_pow_mul_odd_sq_of_odd_sigma {n : ℕ} (hn : 0 < n) (hodd : Odd (σ 1 n)) :
    ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m ^ 2 := by
  set a := n.factorization 2
  set b := n / 2 ^ a
  have hsplit : 2 ^ a * b = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hb_pos : 0 < b := by
    by_contra h0; have : b = 0 := by linarith
    rw [this, mul_zero] at hsplit; linarith
  have hb_odd : Odd b := by
    rcases Nat.even_or_odd b with hev | ho
    · exfalso
      have h2b : 2 ∣ b := even_iff_two_dvd.mp hev
      have h2n : ¬ 2 ∣ b := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hn)
      exact h2n h2b
    · exact ho
  -- Every prime `p ∈ b.primeFactors` is odd and has `b.factorization p = n.factorization p` even!
  have hb_even_fac : ∀ p ∈ b.primeFactors, Even (b.factorization p) := by
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hn) hpm.2.1
    have hfac_eq : n.factorization p = b.factorization p := by
      rw [← hsplit, Nat.factorization_mul (Nat.ne_of_gt (pow_pos (by norm_num) a)) (Nat.ne_of_gt hb_pos),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization Nat.prime_two]
      have h0 : (Finsupp.single 2 1 : ℕ →₀ ℕ) p = 0 := Finsupp.single_eq_of_ne hp2
      simp [h0]
    rw [← hfac_eq]
    exact odd_prime_factorization_even_of_odd_sigma hn hodd hpm.1 hp2
  let m := ∏ p ∈ b.primeFactors, p ^ (b.factorization p / 2)
  have hm_sq : m ^ 2 = b := by
    dsimp only [m]
    rw [← Finset.prod_pow]
    have hcongr : ∏ p ∈ b.primeFactors, (p ^ (b.factorization p / 2)) ^ 2 =
        ∏ p ∈ b.primeFactors, p ^ (b.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul]
      obtain ⟨k, hk⟩ := hb_even_fac p hp
      have hdiv : b.factorization p / 2 * 2 = b.factorization p := by
        rw [hk, show k + k = 2 * k by ring, Nat.mul_div_cancel_left _ (by norm_num)]; ring
      rw [hdiv]
    rw [hcongr]
    exact prod_primeFactors_pow_eq_self b hb_pos
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hev | ho
    · exfalso
      have h2b : 2 ∣ b := by rw [← hm_sq]; exact dvd_trans (even_iff_two_dvd.mp hev) (dvd_pow_self m (by norm_num))
      exact (Nat.not_even_iff_odd.mpr hb_odd) (even_iff_two_dvd.mpr h2b)
    · exact ho
  exact ⟨a, m, hm_odd, by rw [hm_sq, hsplit]⟩

/-! ## Section 2: Cattaneo's 1951 Odd-Square Theorem (`n = m ^ 2`, `Odd m`) -/

private lemma exists_prime_mod4_eq_three :
    ∀ N : ℕ, N % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN3
    have hN_ge3 : 3 ≤ N := by
      have hdiv := Nat.div_add_mod N 4
      rw [hN3] at hdiv
      have : 0 ≤ N / 4 := Nat.zero_le _
      linarith
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have hpN : p ∣ N := Nat.minFac_dvd N
    have hp_odd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · exfalso
        have h2N : 2 ∣ N := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpN
        have : N % 2 = 0 := Nat.mod_eq_zero_of_dvd h2N
        have h2 := Nat.mod_mod_of_dvd N (by norm_num : 2 ∣ 4)
        rw [hN3] at h2; norm_num at h2; linarith
      · exact h1
    have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
      have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
      have h2 : (p % 4) % 2 = 1 := by
        have := Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4); linarith
      interval_cases h4 : p % 4 <;> first | (norm_num at h2; done) | simp
    rcases hp_mod4 with hp1 | hp3
    · obtain ⟨M, hM⟩ := hpN
      have hM_pos : 0 < M := by
        by_contra h0; have : M = 0 := by linarith
        subst this; linarith
      have hM_lt : M < N := by nlinarith [hp.two_le]
      have hM3 : M % 4 = 3 := by
        have hmul := congrArg (· % 4) hM
        rw [hN3, Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmul
        exact hmul.symm
      obtain ⟨q, hq, hqM, hq3⟩ := ih M hM_lt hM3
      exact ⟨q, hq, hM.symm ▸ dvd_mul_of_dvd_right hqM p, hq3⟩
    · exact ⟨p, hp, hpN, hp3⟩

private lemma not_prime_mod4_eq_three_dvd_sq_add_one {p m : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) : ¬ p ∣ m ^ 2 + 1 := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((m ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  have hsq : (m : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
  have hm_ne : (m : ZMod p) ≠ 0 := by
    intro hm0; rw [hm0, zero_pow (by norm_num)] at hsq
    exact one_ne_zero (neg_eq_zero.mp hsq.symm)
  have hferm : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm_ne
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by have := Nat.div_add_mod p 4; linarith⟩
  have hsub : p - 1 = 2 * (2 * k + 1) := Nat.sub_eq_of_eq_add (by linarith)
  rw [hsub, pow_mul, hsq, Odd.neg_one_pow ⟨k, rfl⟩] at hferm
  have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
    have h11 : (1 : ZMod p) + 1 = 0 := by
      calc (1 : ZMod p) + 1 = -1 + 1 := by rw [hferm]
        _ = 0 := neg_add_cancel 1
    simpa [Nat.cast_ofNat, one_add_one_eq_two] using h11
  have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
  have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  linarith

private lemma sum_two_pow_eq (a : ℕ) : ∑ i ∈ range (a + 1), 2 ^ i = 2 ^ (a + 1) - 1 := by
  have h : 1 + ∑ i ∈ range (a + 1), 2 ^ i = 2 ^ (a + 1) := by
    induction a with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ← add_assoc, ih]; ring
  have hge : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hsub := Nat.sub_add_cancel hge
  linarith

/-- **Cattaneo's 1951 Odd-Square Theorem:**
Every quasiperfect number `n` is an odd perfect square (`∃ m, Odd m ∧ n = m ^ 2`). -/
theorem quasiperfect_odd_square {n : ℕ} (h : Quasiperfect n) :
    ∃ m : ℕ, Odd m ∧ n = m ^ 2 := by
  have hpos := quasiperfect_pos h
  have hodd_sig : Odd (σ 1 n) := ⟨n, h⟩
  obtain ⟨a, m, hm_odd, hn_eq⟩ := eq_two_pow_mul_odd_sq_of_odd_sigma hpos hodd_sig
  by_cases ha0 : a = 0
  · subst ha0; simp only [pow_zero, one_mul] at hn_eq; exact ⟨m, hm_odd, hn_eq⟩
  · exfalso
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have hcop : Nat.Coprime (2 ^ a) (m ^ 2) := by
      have hm2 : ¬ 2 ∣ m := fun h2 => (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2)
      exact ((Nat.prime_two.coprime_iff_not_dvd).mpr hm2).pow a 2
    have hsig : σ 1 n = (2 ^ (a + 1) - 1) * σ 1 (m ^ 2) := by
      rw [hn_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime_pow Nat.prime_two a, sum_two_pow_eq a]
    have hm_pos : 0 < m ^ 2 := by
      have hm_ne : m ≠ 0 := by rintro rfl; simp at hm_odd
      positivity
    have hle_sig : m ^ 2 ≤ σ 1 (m ^ 2) := by
      rw [ArithmeticFunction.sigma_apply]
      simp only [pow_one]
      have hmem : m ^ 2 ∈ (m ^ 2).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, Nat.ne_of_gt hm_pos⟩
      exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem
    have hge1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hsub2 := Nat.sub_add_cancel hge1
    have hsub_sig := Nat.sub_add_cancel hle_sig
    -- Exact Cattaneo identity: `(2 ^ (a + 1) - 1) * (σ 1 (m ^ 2) - m ^ 2) = m ^ 2 + 1`
    have hcatt : (2 ^ (a + 1) - 1) * (σ 1 (m ^ 2) - m ^ 2) = m ^ 2 + 1 := by
      have heq : (2 ^ (a + 1) - 1) * σ 1 (m ^ 2) = 2 ^ (a + 1) * m ^ 2 + 1 := by
        have h1 : σ 1 n = 2 * n + 1 := h
        rw [hsig, hn_eq] at h1
        have hpow : 2 * (2 ^ a * m ^ 2) = 2 ^ (a + 1) * m ^ 2 := by rw [_root_.pow_succ']; ring
        linarith
      have hmul_sub : (2 ^ (a + 1) - 1) * (σ 1 (m ^ 2) - m ^ 2) + (2 ^ (a + 1) - 1) * m ^ 2 =
          (2 ^ (a + 1) - 1) * σ 1 (m ^ 2) := by
        rw [← mul_add, hsub_sig]
      have h2m : (2 ^ (a + 1) - 1) * m ^ 2 + m ^ 2 = 2 ^ (a + 1) * m ^ 2 := by
        calc (2 ^ (a + 1) - 1) * m ^ 2 + m ^ 2 = ((2 ^ (a + 1) - 1) + 1) * m ^ 2 := by ring
          _ = 2 ^ (a + 1) * m ^ 2 := by rw [hsub2]
      linarith
    have hmod3 : (2 ^ (a + 1) - 1) % 4 = 3 := by
      have ha2 : 2 ≤ a + 1 := by linarith
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ (a + 1) = 4 * k := by
        have hsplit : 2 ^ (a + 1) = 2 ^ 2 * 2 ^ (a + 1 - 2) := by
          rw [← pow_add, Nat.add_sub_cancel' ha2]
        exact ⟨2 ^ (a + 1 - 2), by linarith⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by linarith
        subst this; linarith
      have hk_sub : 2 ^ (a + 1) - 1 = 4 * (k - 1) + 3 := by
        have := Nat.sub_add_cancel hk1; linarith
      rw [hk_sub, Nat.mul_add_mod]
    obtain ⟨p, hp, hpdvd, hp3⟩ := exists_prime_mod4_eq_three _ hmod3
    have hp_sq : p ∣ m ^ 2 + 1 := hcatt ▸ dvd_mul_of_dvd_left hpdvd _
    exact not_prime_mod4_eq_three_dvd_sq_add_one hp hp3 hp_sq

/-- Every quasiperfect number satisfies `n % 8 = 1` and `σ 1 n % 8 = 3`. -/
theorem quasiperfect_mod_eight {n : ℕ} (h : Quasiperfect n) :
    n % 8 = 1 ∧ σ 1 n % 8 = 3 := by
  obtain ⟨m, hm_odd, rfl⟩ := quasiperfect_odd_square h
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
  have hsq8 : m ^ 2 % 8 = 1 := by
    have hlt : m % 8 < 8 := Nat.mod_lt m (by norm_num)
    have h2 : (m % 8) % 2 = 1 := by
      have := Nat.mod_mod_of_dvd m (by norm_num : 2 ∣ 8); linarith
    rw [Nat.pow_mod]
    interval_cases h8 : m % 8 <;> first | (norm_num at h2; done) | norm_num
  refine ⟨hsq8, ?_⟩
  rw [h, Nat.add_mod, Nat.mul_mod, hsq8]

/-! ## Section 3: Cattaneo's Mod-4 Prime & Exponent Law -/

private lemma sum_odd_even_pow_mod4_of_mod4_eq_three {p : ℕ} (hp3 : p % 4 = 3) :
    ∀ b : ℕ, (∑ i ∈ range (2 * b + 1), p ^ i) % 4 = 1 := by
  intro b
  induction b with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, sum_range_succ, sum_range_succ,
      Nat.add_mod, Nat.add_mod (∑ i ∈ range (2 * k + 1), p ^ i), ih]
    have h1 : p ^ (2 * k + 1) % 4 = 3 := by
      rw [Nat.pow_mod, hp3, pow_succ, pow_mul, show 3 ^ 2 = 9 by norm_num, Nat.mul_mod,
        Nat.pow_mod 9]
      norm_num
    have h2 : p ^ (2 * k + 2) % 4 = 1 := by
      rw [Nat.pow_mod, hp3, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul,
        show 3 ^ 2 = 9 by norm_num, Nat.pow_mod 9]
      norm_num
    rw [h1, h2]

private lemma sum_pow_mod4_of_mod4_eq_one {p : ℕ} (hp1 : p % 4 = 1) :
    ∀ m : ℕ, (∑ i ∈ range m, p ^ i) % 4 = m % 4 := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp1, one_pow, ← Nat.add_mod]

private lemma sigma_eq_prod_primeFactors :
    ∀ n : ℕ, 0 < n → σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set e := n.factorization p
      set m := n / p ^ e
      have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left _
      have he_pos : 0 < e := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp (Nat.minFac_dvd n)
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by linarith
        rw [this, mul_zero] at hsplit; linarith
      have hm_lt : m < n := by
        have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt he_pos) p)
        nlinarith
      have hpf_pe : (p ^ e).primeFactors = {p} := Nat.primeFactors_pow p (Nat.ne_of_gt he_pos) ▸ hp.primeFactors
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hsplit, Nat.primeFactors_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
          hpf_pe, Finset.singleton_union]
      have hp_notMem : p ∉ m.primeFactors := fun hmem =>
        Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hn) (Nat.dvd_of_mem_primeFactors hmem)
      have hsig_mul : σ 1 n = σ 1 (p ^ e) * σ 1 m := by
        conv_lhs => rw [← hsplit]
        exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
      rw [hsig_mul, ih m hm_lt hm_pos, hpf_eq, Finset.prod_insert hp_notMem]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqne : q ≠ p := fun heq => hp_notMem (heq ▸ hq)
      have hfac_eq : m.factorization q = n.factorization q := by
        rw [← hsplit, Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization]
        have h0 : (Finsupp.single p 1 : ℕ →₀ ℕ) q = 0 := Finsupp.single_eq_of_ne hqne
        simp [h0]
      rw [hfac_eq]

/-- **Cattaneo's Mod-4 Prime & Exponent Law:**
Every quasiperfect number `n` has a prime factor `p` with `p % 4 = 1` and `n.factorization p % 4 = 2`. -/
theorem quasiperfect_has_prime_mod4_eq_one_and_exp_mod4_eq_two {n : ℕ} (h : Quasiperfect n) :
    ∃ p ∈ n.primeFactors, p % 4 = 1 ∧ n.factorization p % 4 = 2 := by
  obtain ⟨m, hm_odd, hn_eq⟩ := quasiperfect_odd_square h
  have hpos := quasiperfect_pos h
  have hsig_mod4 : σ 1 n % 4 = 3 := by
    have h8 := (quasiperfect_mod_eight h).2
    have := Nat.mod_mod_of_dvd (σ 1 n) (by norm_num : 4 ∣ 8)
    rw [h8] at this; norm_num at this; exact this.symm
  by_contra hnot
  push Not at hnot
  have hall_one : ∀ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) % 4 = 1 := by
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hp_odd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · exfalso
        have h2n : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpm.2.1
        rw [hn_eq] at h2n
        have h2m : 2 ∣ m := Nat.prime_two.dvd_of_dvd_pow h2n
        exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
      · exact h1
    have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
      have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
      have h2 : (p % 4) % 2 = 1 := by
        have := Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4); linarith
      interval_cases h4 : p % 4 <;> first | (norm_num at h2; done) | simp
    have heven_e : Even (n.factorization p) := by
      rw [hn_eq, Nat.factorization_pow, Finsupp.smul_apply]
      exact ⟨m.factorization p, by ring⟩
    obtain ⟨b, hb⟩ := heven_e
    have he_eq : n.factorization p = 2 * b := by linarith
    rw [he_eq, sigma_one_prime_pow hpm.1]
    rcases hp_mod4 with hp1 | hp3
    · have hne2 : (2 * b) % 4 ≠ 2 := he_eq ▸ hnot p hp hp1
      rw [sum_pow_mod4_of_mod4_eq_one hp1]
      have hlt : b % 2 < 2 := Nat.mod_lt b (by norm_num)
      have hdiv := Nat.div_add_mod b 2
      interval_cases hb2 : b % 2
      · have h4 : 2 * b + 1 = 4 * (b / 2) + 1 := by linarith
        rw [h4, Nat.mul_add_mod]
      · exfalso
        have h4 : 2 * b = 4 * (b / 2) + 2 := by linarith
        rw [h4, Nat.mul_add_mod] at hne2; norm_num at hne2
    · exact sum_odd_even_pow_mod4_of_mod4_eq_three hp3 b
  have hprod_one : ∀ s : Finset ℕ, (∀ p ∈ s, σ 1 (p ^ n.factorization p) % 4 = 1) →
      (∏ p ∈ s, σ 1 (p ^ n.factorization p)) % 4 = 1 := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hall
      rw [Finset.prod_insert ha, Nat.mul_mod, hall a (Finset.mem_insert_self a s),
        ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))]
  have h1 := hprod_one n.primeFactors hall_one
  rw [← sigma_eq_prod_primeFactors n hpos] at h1
  linarith

/-! ## Section 4: Distinct-Prime-Factor Floors (`3 ≤ ω(n)` and `3 ∤ n → 5 ≤ ω(n)`) -/

private lemma geom_sum_mul_pred_lt {p e : ℕ} (hp : 2 ≤ p) :
    (p - 1) * (∑ i ∈ range (e + 1), p ^ i) < p * p ^ e := by
  have hgeom : (∑ i ∈ range (e + 1), p ^ i) * (p - 1) = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih]
      have h1 : 1 ≤ p ^ (k + 1) := one_le_pow₀ (by linarith)
      have h2 : p ^ (k + 1) ≤ p ^ (k + 2) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by linarith)
      have hmul : p ^ (k + 1) * (p - 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← _root_.pow_succ]
      rw [hmul]
      have ha := Nat.sub_add_cancel h1
      have hb := Nat.sub_add_cancel h2
      have hc := Nat.sub_add_cancel (le_trans h1 h2)
      linarith
  have h1 : 1 ≤ p ^ (e + 1) := one_le_pow₀ (by linarith)
  have hsub := Nat.sub_add_cancel h1
  have hpow : p * p ^ e = p ^ (e + 1) := (_root_.pow_succ' p e).symm
  rw [mul_comm, hgeom, hpow]
  linarith

/-- Pure-`ℕ` Euler-product upper bound on `σ 1 n / n`:
`(∏ p ∈ n.primeFactors, (p - 1)) * σ 1 n < (∏ p ∈ n.primeFactors, p) * n` for every `n ≥ 2`. -/
theorem sigma_mul_prod_pred_lt {n : ℕ} (hn : 2 ≤ n) :
    (∏ p ∈ n.primeFactors, (p - 1)) * σ 1 n < (∏ p ∈ n.primeFactors, p) * n := by
  have hpos : 0 < n := by linarith
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hn_prod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (prod_primeFactors_pow_eq_self n hpos).symm
  rw [sigma_eq_prod_primeFactors n hpos]
  conv_rhs => arg 2; rw [hn_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  obtain ⟨q, hq⟩ := hne
  rw [← Finset.mul_prod_erase _ _ hq, ← Finset.mul_prod_erase _ _ hq]
  have hqm := Nat.mem_primeFactors.mp hq
  have hstrict : (q - 1) * σ 1 (q ^ n.factorization q) < q * q ^ n.factorization q := by
    rw [sigma_one_prime_pow hqm.1]
    exact geom_sum_mul_pred_lt hqm.1.two_le
  have hrest :
      ∏ p ∈ n.primeFactors.erase q, (p - 1) * σ 1 (p ^ n.factorization p) ≤
      ∏ p ∈ n.primeFactors.erase q, p * p ^ n.factorization p := by
    refine Finset.prod_le_prod fun p hp => ?_
    have hpm := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2
    rw [sigma_one_prime_pow hpm.1]
    exact le_of_lt (geom_sum_mul_pred_lt hpm.1.two_le)
  have hpos_rest : 0 < ∏ p ∈ n.primeFactors.erase q, p * p ^ n.factorization p := by
    refine Finset.prod_pos fun p hp => ?_
    have hpm := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2
    exact mul_pos hpm.1.pos (pow_pos hpm.1.pos _)
  calc ((q - 1) * σ 1 (q ^ n.factorization q)) *
        (∏ p ∈ n.primeFactors.erase q, (p - 1) * σ 1 (p ^ n.factorization p))
      ≤ ((q - 1) * σ 1 (q ^ n.factorization q)) *
        (∏ p ∈ n.primeFactors.erase q, p * p ^ n.factorization p) := Nat.mul_le_mul_left _ hrest
    _ < (q * q ^ n.factorization q) *
        (∏ p ∈ n.primeFactors.erase q, p * p ^ n.factorization p) :=
        Nat.mul_lt_mul_of_pos_right hstrict hpos_rest

private lemma cross_mul_ratio_le {a x : ℕ} (ha : 1 ≤ a) (hax : a ≤ x) :
    x * (a - 1) ≤ a * (x - 1) := by
  have h1 := Nat.sub_add_cancel ha
  have h2 := Nat.sub_add_cancel (le_trans ha hax)
  have h1' : x * (a - 1) + x = x * a := by
    calc x * (a - 1) + x = x * (a - 1 + 1) := by ring
      _ = x * a := by rw [h1]
  have h2' : a * (x - 1) + a = a * x := by
    calc a * (x - 1) + a = a * (x - 1 + 1) := by ring
      _ = a * x := by rw [h2]
  linarith [mul_comm x a]

private lemma prod_le_of_set_lower_bound {k : ℕ} {S : Finset ℕ} (hm : S.card ≤ k)
    (B : Fin k → ℕ) (hB : ∀ j, 2 ≤ B j)
    (hstep : ∀ i : Fin S.card, B ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ≤ S.orderEmbOfFin rfl i) :
    (∏ p ∈ S, p) * (∏ j : Fin k, (B j - 1)) ≤
      (∏ j : Fin k, B j) * (∏ p ∈ S, (p - 1)) := by
  set m := S.card
  let f : Fin m → ℕ := fun i => S.orderEmbOfFin rfl i
  let b : Fin m → ℕ := fun i => B ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  have hprod_S : ∀ g : ℕ → ℕ, ∏ p ∈ S, g p = ∏ i : Fin m, g (f i) := by
    intro g; symm
    refine Finset.prod_bij (fun (i : Fin m) _ => f i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.orderEmbOfFin_mem S rfl i
    · intro a _ b _ hab; exact (S.orderEmbOfFin rfl).injective hab
    · intro x hx
      have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hmem; exact ⟨i, Finset.mem_univ _, rfl⟩
    · intro i _; rfl
  rw [hprod_S (fun p => p), hprod_S (fun p => p - 1)]
  have h1 : (∏ i : Fin m, f i) * (∏ i : Fin m, (b i - 1)) ≤
      (∏ i : Fin m, b i) * (∏ i : Fin m, (f i - 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => cross_mul_ratio_le (by linarith [hB ⟨i.1, lt_of_lt_of_le i.2 hm⟩]) (hstep i)
  let U : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.1 < m)
  let V : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => m ≤ j.1)
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]; intro j hU hV
    linarith [(Finset.mem_filter.mp hU).2, (Finset.mem_filter.mp hV).2]
  have hunion : U ∪ V = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, U, V]
    exact lt_or_ge j.1 m
  have hU_prod : ∀ g : Fin k → ℕ, ∏ i : Fin m, g ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = ∏ j ∈ U, g j := by
    intro g
    refine Finset.prod_bij (fun (i : Fin m) _ => (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab)
    · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  have h2 : (∏ i : Fin m, b i) * (∏ j : Fin k, (B j - 1)) ≤
      (∏ j : Fin k, B j) * (∏ i : Fin m, (b i - 1)) := by
    dsimp only [b]
    rw [hU_prod B, hU_prod (fun j => B j - 1), ← hunion,
      Finset.prod_union hdisj, Finset.prod_union hdisj]
    have hV_le : ∏ j ∈ V, (B j - 1) ≤ ∏ j ∈ V, B j :=
      Finset.prod_le_prod fun j _ => Nat.sub_le (B j) 1
    calc (∏ j ∈ U, B j) * ((∏ j ∈ U, (B j - 1)) * (∏ j ∈ V, (B j - 1)))
        = ((∏ j ∈ U, B j) * (∏ j ∈ U, (B j - 1))) * (∏ j ∈ V, (B j - 1)) := by ring
      _ ≤ ((∏ j ∈ U, B j) * (∏ j ∈ U, (B j - 1))) * (∏ j ∈ V, B j) := Nat.mul_le_mul_left _ hV_le
      _ = ((∏ j ∈ U, B j) * (∏ j ∈ V, B j)) * (∏ j ∈ U, (B j - 1)) := by ring
  have hpos : 0 < ∏ i : Fin m, (b i - 1) :=
    Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (by linarith [hB ⟨i.1, lt_of_lt_of_le i.2 hm⟩])
  have hcomb :
      (∏ i : Fin m, (b i - 1)) * ((∏ i : Fin m, f i) * (∏ j : Fin k, (B j - 1))) ≤
      (∏ i : Fin m, (b i - 1)) * ((∏ j : Fin k, B j) * (∏ i : Fin m, (f i - 1))) := by
    calc (∏ i : Fin m, (b i - 1)) * ((∏ i : Fin m, f i) * (∏ j : Fin k, (B j - 1)))
        = ((∏ i : Fin m, f i) * (∏ i : Fin m, (b i - 1))) * (∏ j : Fin k, (B j - 1)) := by ring
      _ ≤ ((∏ i : Fin m, b i) * (∏ i : Fin m, (f i - 1))) * (∏ j : Fin k, (B j - 1)) :=
          Nat.mul_le_mul_right _ h1
      _ = ((∏ i : Fin m, b i) * (∏ j : Fin k, (B j - 1))) * (∏ i : Fin m, (f i - 1)) := by ring
      _ ≤ ((∏ j : Fin k, B j) * (∏ i : Fin m, (b i - 1))) * (∏ i : Fin m, (f i - 1)) :=
          Nat.mul_le_mul_right _ h2
      _ = (∏ i : Fin m, (b i - 1)) * ((∏ j : Fin k, B j) * (∏ i : Fin m, (f i - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb hpos

/-- **Unconditional Distinct-Prime Floor (`3 ≤ n.primeFactors.card`):**
Every quasiperfect number has at least `3` distinct odd prime factors (eliminating all prime
powers and all products of two prime powers). -/
theorem quasiperfect_card_primeFactors_ge_three {n : ℕ} (h : Quasiperfect n) :
    3 ≤ n.primeFactors.card := by
  obtain ⟨m, hm_odd, hn_eq⟩ := quasiperfect_odd_square h
  have h2 := quasiperfect_two_le h
  have hratio : 2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
    have hlt := sigma_mul_prod_pred_lt h2
    rw [h] at hlt
    have h1 : (2 * (∏ p ∈ n.primeFactors, (p - 1))) * n < (∏ p ∈ n.primeFactors, p) * n := by
      have : (∏ p ∈ n.primeFactors, (p - 1)) * (2 * n) < (∏ p ∈ n.primeFactors, (p - 1)) * (2 * n + 1) := by
        have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
          refine Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt
        nlinarith
      linarith
    exact Nat.lt_of_mul_lt_mul_right h1
  by_contra hlt
  have hle2 : n.primeFactors.card ≤ 2 := by linarith
  set S := n.primeFactors
  let f : Fin S.card → ℕ := fun i => S.orderEmbOfFin rfl i
  have hf_prime : ∀ i : Fin S.card, (f i).Prime ∧ 3 ≤ f i := fun i => by
    have hpm := Nat.mem_primeFactors.mp (Finset.orderEmbOfFin_mem S rfl i)
    refine ⟨hpm.1, ?_⟩
    have hp2 : f i ≠ 2 := by
      intro h2eq
      have h2n : 2 ∣ n := h2eq ▸ hpm.2.1
      rw [hn_eq] at h2n
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h2n))
    rcases lt_or_eq_of_le hpm.1.two_le with hgt | heq
    · exact hgt
    · exact absurd heq.symm hp2
  let B : Fin 2 → ℕ := fun j => match j.1 with | 0 => 3 | _ => 5
  have hB2 : ∀ j : Fin 2, 2 ≤ B j := by intro ⟨j, hj⟩; interval_cases j <;> norm_num [B]
  have hstep : ∀ i : Fin S.card, B ⟨i.1, lt_of_lt_of_le i.2 hle2⟩ ≤ f i := by
    intro ⟨idx, hidx⟩
    have hidx2 : idx < 2 := lt_of_lt_of_le hidx hle2
    interval_cases idx
    · exact (hf_prime ⟨0, hidx⟩).2
    · have hlt0 : 3 < f ⟨1, hidx⟩ := lt_of_le_of_lt (hf_prime ⟨0, by linarith⟩).2
        ((S.orderEmbOfFin rfl).strictMono (show (⟨0, by linarith⟩ : Fin S.card) < ⟨1, hidx⟩ by norm_num))
      have hne4 : f ⟨1, hidx⟩ ≠ 4 := fun heq => (by norm_num : ¬ Nat.Prime 4) (heq ▸ (hf_prime ⟨1, hidx⟩).1)
      by_contra hc
      have hlt5 : f ⟨1, hidx⟩ < 5 := not_le.mp hc
      interval_cases (f ⟨1, hidx⟩); exact hne4 rfl
  have hbd := prod_le_of_set_lower_bound hle2 B hB2 hstep
  have hnum : ∏ j : Fin 2, B j = 15 := by rw [Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
  have hden : ∏ j : Fin 2, (B j - 1) = 8 := by rw [Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
  rw [hnum, hden] at hbd
  have h16 : 16 * (∏ p ∈ S, (p - 1)) < (∏ p ∈ S, p) * 8 := by
    have := Nat.mul_lt_mul_of_pos_left hratio (by norm_num : 0 < 8)
    linarith
  exact absurd (lt_of_lt_of_le h16 hbd) (not_lt.mpr (Nat.mul_le_mul_right _ (by norm_num)))

/-- **Conditional `3 ∤ n` Prime Floor (`5 ≤ n.primeFactors.card`):**
Every quasiperfect number not divisible by `3` has at least `5` distinct prime factors `≥ 5`. -/
theorem quasiperfect_card_primeFactors_ge_five_of_not_three_dvd {n : ℕ} (h : Quasiperfect n)
    (h3n : ¬ 3 ∣ n) : 5 ≤ n.primeFactors.card := by
  obtain ⟨m, hm_odd, hn_eq⟩ := quasiperfect_odd_square h
  have h2 := quasiperfect_two_le h
  have hratio : 2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
    have hlt := sigma_mul_prod_pred_lt h2
    rw [h] at hlt
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
      Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt
    have h1 : (2 * (∏ p ∈ n.primeFactors, (p - 1))) * n < (∏ p ∈ n.primeFactors, p) * n := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right h1
  by_contra hlt
  have hle4 : n.primeFactors.card ≤ 4 := by linarith
  set S := n.primeFactors
  let f : Fin S.card → ℕ := fun i => S.orderEmbOfFin rfl i
  have hf_strict : ∀ i j : Fin S.card, i < j → f i < f j := fun i j hij =>
    (S.orderEmbOfFin rfl).strictMono hij
  have hf5 : ∀ i : Fin S.card, (f i).Prime ∧ 5 ≤ f i := fun i => by
    have hpm := Nat.mem_primeFactors.mp (Finset.orderEmbOfFin_mem S rfl i)
    refine ⟨hpm.1, ?_⟩
    have hp2 : f i ≠ 2 := fun h2eq => by
      have h2n : 2 ∣ n := h2eq ▸ hpm.2.1
      rw [hn_eq] at h2n
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h2n))
    have hp3 : f i ≠ 3 := fun h3eq => h3n (h3eq ▸ hpm.2.1)
    have hp4 : f i ≠ 4 := fun h4eq => (by norm_num : ¬ Nat.Prime 4) (h4eq ▸ hpm.1)
    have hge2 : 2 ≤ f i := hpm.1.two_le
    by_contra hc
    have hlt5 : f i < 5 := not_le.mp hc
    interval_cases (f i)
    · exact hp2 rfl
    · exact hp3 rfl
    · exact hp4 rfl
  let B : Fin 4 → ℕ := fun j => match j.1 with | 0 => 5 | 1 => 7 | 2 => 11 | _ => 13
  have hB2 : ∀ j : Fin 4, 2 ≤ B j := by intro ⟨j, hj⟩; interval_cases j <;> norm_num [B]
  have hstep : ∀ i : Fin S.card, B ⟨i.1, lt_of_lt_of_le i.2 hle4⟩ ≤ f i := by
    have h0 : ∀ (h0 : 0 < S.card), 5 ≤ f ⟨0, h0⟩ := fun h0 => (hf5 ⟨0, h0⟩).2
    have h1 : ∀ (h1 : 1 < S.card), 7 ≤ f ⟨1, h1⟩ := fun h1 => by
      have hgt : 5 < f ⟨1, h1⟩ := lt_of_le_of_lt (h0 (by linarith)) (hf_strict ⟨0, by linarith⟩ ⟨1, h1⟩ (by norm_num))
      have hp := (hf5 ⟨1, h1⟩).1
      by_contra hc; have hlt' : f ⟨1, h1⟩ < 7 := not_le.mp hc
      interval_cases (f ⟨1, h1⟩); exact (by norm_num : ¬ Nat.Prime 6) hp
    have h2' : ∀ (h2' : 2 < S.card), 11 ≤ f ⟨2, h2'⟩ := fun h2' => by
      have hgt : 7 < f ⟨2, h2'⟩ := lt_of_le_of_lt (h1 (by linarith)) (hf_strict ⟨1, by linarith⟩ ⟨2, h2'⟩ (by norm_num))
      have hp := (hf5 ⟨2, h2'⟩).1
      by_contra hc; have hlt' : f ⟨2, h2'⟩ < 11 := not_le.mp hc
      interval_cases (f ⟨2, h2'⟩)
      · exact (by norm_num : ¬ Nat.Prime 8) hp
      · exact (by norm_num : ¬ Nat.Prime 9) hp
      · exact (by norm_num : ¬ Nat.Prime 10) hp
    have h3' : ∀ (h3' : 3 < S.card), 13 ≤ f ⟨3, h3'⟩ := fun h3' => by
      have hgt : 11 < f ⟨3, h3'⟩ := lt_of_le_of_lt (h2' (by linarith)) (hf_strict ⟨2, by linarith⟩ ⟨3, h3'⟩ (by norm_num))
      have hp := (hf5 ⟨3, h3'⟩).1
      by_contra hc; have hlt' : f ⟨3, h3'⟩ < 13 := not_le.mp hc
      interval_cases (f ⟨3, h3'⟩); exact (by norm_num : ¬ Nat.Prime 12) hp
    intro ⟨idx, hidx⟩
    have hidx4 : idx < 4 := lt_of_lt_of_le hidx hle4
    interval_cases idx
    · exact h0 hidx
    · exact h1 hidx
    · exact h2' hidx
    · exact h3' hidx
  have hbd := prod_le_of_set_lower_bound hle4 B hB2 hstep
  have hnum : ∏ j : Fin 4, B j = 5005 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
  have hden : ∏ j : Fin 4, (B j - 1) = 2880 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
  rw [hnum, hden] at hbd
  have h5760 : 5760 * (∏ p ∈ S, (p - 1)) < (∏ p ∈ S, p) * 2880 := by
    have := Nat.mul_lt_mul_of_pos_left hratio (by norm_num : 0 < 2880)
    linarith
  exact absurd (lt_of_lt_of_le h5760 hbd) (not_lt.mpr (Nat.mul_le_mul_right _ (by norm_num)))

end ExactFlickerTheorem.Research.PegBoard123
