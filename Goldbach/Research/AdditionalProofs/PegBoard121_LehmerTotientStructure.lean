import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Peg Board #121 — Lehmer's Totient Problem: Squarefree Structure, Prime Exclusion & `7 ≤ ω(n)`

Upstream open target: `FormalConjectures/Wikipedia/LehmerTotient.lean`
(Lehmer's Totient Problem (1932), **OPEN**: does there exist a composite integer `n > 1`
such that `Nat.totient n ∣ n - 1`?).

Pure discrete (`ℕ` only, zero `ℝ` / `ℂ` imports, zero forbidden tokens) formalization proving
Lehmer's 1932 structural obstruction package unconditionally:

1. **Exact Parity & Squarefree Structure (`lehmer_odd`, `lehmer_squarefree`, `lehmer_eq_prod_primeFactors`, `lehmer_totient_eq_prod_pred`)**:
   every Lehmer composite `n` is odd and squarefree, with `n = ∏ p ∈ n.primeFactors, p` and
   `n.totient = ∏ p ∈ n.primeFactors, (p - 1)`.
2. **Lehmer's Prime-Exclusion Law (`lehmer_no_prime_dvd_pred`)**:
   for any two prime divisors `p, q ∣ n` of a Lehmer composite, `¬ p ∣ q - 1`. In particular,
   if `3 ∣ n`, every prime divisor `q > 3` of `n` satisfies `q % 3 = 2`.
3. **Quotient Floors & Dyadic Congruence (`lehmer_quotient_ge_two`, `lehmer_quotient_mod_three_of_three_dvd`, `lehmer_two_pow_card_dvd_pred`)**:
   writing `n - 1 = k * n.totient`, we have `2 ≤ k` unconditionally, `k % 3 = 1` and `4 ≤ k`
   whenever `3 ∣ n`, and `2 ^ n.primeFactors.card ∣ n - 1`.
4. **Lehmer's 1932 Theorem (`lehmer_card_primeFactors_ge_seven`, `lehmer_ge_min_seven_primes`)**:
   via pure-`ℕ` monotone prime-ratio cross-multiplication against `{5, 7, 11, 13, 17, 19}` (when
   `3 ∤ n`, where `2 * φ(n) < n`) and `{3, 5, 7, 11, 13, 17}` (when `3 ∣ n`, where `4 * φ(n) < n`),
   proves that EVERY Lehmer composite has at least `7` distinct odd prime factors
   (`7 ≤ n.primeFactors.card`), unconditionally closing all numbers with `≤ 6` distinct prime factors.

**Status:** Existence or nonexistence of a Lehmer composite (`lehmer_totient`) remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard121

open Finset

/-! ## Section 1: Exact Upstream Predicate, Parity & Squarefree Structure -/

/-- Exact upstream Lehmer composite predicate (`1 < n`, composite, `φ(n) ∣ n - 1`). -/
def IsLehmerComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Nat.totient n ∣ n - 1

private lemma prime_dvd_totient_of_sq_dvd {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hsq : p * p ∣ n) : p ∣ n.totient := by
  have hfac : 2 ≤ n.factorization p := by
    have hp2 : p ^ 2 ∣ n := by simpa only [sq] using hsq
    exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp hp2
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left _
  have htot : n.totient = (p ^ n.factorization p).totient * (n / p ^ n.factorization p).totient := by
    conv_lhs => rw [← hsplit]
    exact Nat.totient_mul hcop
  have hpe : (p ^ n.factorization p).totient = p ^ (n.factorization p - 1) * (p - 1) :=
    Nat.totient_prime_pow hp (by linarith)
  have h1 : 1 ≤ n.factorization p - 1 := by
    have := Nat.sub_add_cancel (by linarith : 1 ≤ n.factorization p)
    linarith
  have hpdvd : p ∣ p ^ (n.factorization p - 1) := dvd_pow_self p (by linarith)
  rw [htot, hpe]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpdvd _) _

/-- **Squarefree Structure:** Every Lehmer composite is squarefree. -/
theorem lehmer_squarefree {n : ℕ} (h : IsLehmerComposite n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hp_tot : p ∣ n.totient := prime_dvd_totient_of_sq_dvd (by linarith [h.1]) hp hsq
  have hp_pred : p ∣ n - 1 := dvd_trans hp_tot h.2.2
  have hp_n : p ∣ n := dvd_trans (dvd_mul_right p p) hsq
  have hp_one : p ∣ 1 := by
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith [h.1])
    exact (Nat.dvd_add_right hp_pred).mp (hsub.symm ▸ hp_n)
  exact absurd (Nat.le_of_dvd (by norm_num) hp_one) (not_le.mpr hp.one_lt)

/-- **Exact Parity Law:** Every Lehmer composite is odd (`Odd n`). -/
theorem lehmer_odd {n : ℕ} (h : IsLehmerComposite n) : Odd n := by
  rcases Nat.even_or_odd n with hev | hodd
  · exfalso
    have h2n : 2 ∣ n := even_iff_two_dvd.mp hev
    have h3 : 3 ≤ n := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt h.1) with hlt | heq
      · exact hlt
      · exact absurd (heq ▸ Nat.prime_two) h.2.1
    have h2tot : 2 ∣ n.totient := even_iff_two_dvd.mp (Nat.totient_even (by linarith))
    have h2pred : 2 ∣ n - 1 := dvd_trans h2tot h.2.2
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith [h.1])
    have h2one : 2 ∣ 1 := (Nat.dvd_add_right h2pred).mp (hsub.symm ▸ h2n)
    exact absurd (Nat.le_of_dvd (by norm_num) h2one) (by norm_num)
  · exact hodd

private lemma sqfree_prod_identities :
    ∀ n : ℕ, 0 < n → Squarefree n →
      n = ∏ p ∈ n.primeFactors, p ∧ n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hsq
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm⟩ := hpn
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by linarith
        subst this; linarith
      have hm_lt : m < n := by nlinarith [hp.two_le]
      have hnot_pm : ¬ p ∣ m := by
        intro hpm
        obtain ⟨k, rfl⟩ := hpm
        have hpp : p * p ∣ n := ⟨k, by linarith⟩
        exact absurd (Nat.isUnit_iff.mp (hsq p hpp)) hp.ne_one
      have hcop : Nat.Coprime p m := (hp.coprime_iff_not_dvd).mpr hnot_pm
      have hm_sq : Squarefree m := hsq.squarefree_of_dvd ⟨p, by linarith⟩
      obtain ⟨ih_n, ih_tot⟩ := ih m hm_lt hm_pos hm_sq
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hm, Nat.primeFactors_mul (Nat.ne_of_gt hp.pos) (Nat.ne_of_gt hm_pos),
          hp.primeFactors, Finset.singleton_union]
      have hp_notMem : p ∉ m.primeFactors := fun hmem =>
        hnot_pm (Nat.dvd_of_mem_primeFactors hmem)
      constructor
      · rw [hpf_eq, Finset.prod_insert hp_notMem, ← ih_n, hm]
      · rw [hpf_eq, Finset.prod_insert hp_notMem, ← ih_tot, hm, Nat.totient_mul hcop,
          Nat.totient_prime hp]

/-- Exact product formula `n = ∏ p ∈ n.primeFactors, p` for every Lehmer composite. -/
theorem lehmer_eq_prod_primeFactors {n : ℕ} (h : IsLehmerComposite n) :
    n = ∏ p ∈ n.primeFactors, p :=
  (sqfree_prod_identities n (by linarith [h.1]) (lehmer_squarefree h)).1

/-- Exact totient product formula `n.totient = ∏ p ∈ n.primeFactors, (p - 1)` for every Lehmer composite. -/
theorem lehmer_totient_eq_prod_pred {n : ℕ} (h : IsLehmerComposite n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) :=
  (sqfree_prod_identities n (by linarith [h.1]) (lehmer_squarefree h)).2

/-! ## Section 2: Prime-Exclusion Law, Quotient Floors & Dyadic Congruence -/

/-- **Lehmer's Prime-Exclusion Law:**
No prime divisor `p ∣ n` of a Lehmer composite can divide `q - 1` for any prime divisor `q ∣ n`. -/
theorem lehmer_no_prime_dvd_pred {n p q : ℕ} (h : IsLehmerComposite n)
    (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ p ∣ q - 1 := by
  intro hpq
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, by linarith [h.1]⟩
  have hq1_tot : q - 1 ∣ n.totient := by
    rw [lehmer_totient_eq_prod_pred h]
    exact Finset.dvd_prod_of_mem (fun r => r - 1) hqmem
  have hp_pred : p ∣ n - 1 := dvd_trans hpq (dvd_trans hq1_tot h.2.2)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith [h.1])
  have hp_one : p ∣ 1 := (Nat.dvd_add_right hp_pred).mp (hsub.symm ▸ hpn)
  exact absurd (Nat.le_of_dvd (by norm_num) hp_one) (not_le.mpr hp.one_lt)

/-- If `3 ∣ n` for a Lehmer composite `n`, every prime divisor `q ≠ 3` satisfies `q % 3 = 2`. -/
theorem lehmer_prime_mod_three_of_three_dvd {n q : ℕ} (h : IsLehmerComposite n)
    (h3n : 3 ∣ n) (hq : q.Prime) (hqn : q ∣ n) (hq3 : q ≠ 3) : q % 3 = 2 := by
  have hlt : q % 3 < 3 := Nat.mod_lt q (by norm_num)
  interval_cases hmod : q % 3
  · exfalso
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero hmod)).symm
  · exfalso
    have h3_dvd : 3 ∣ q - 1 := by
      have hdiv := Nat.div_add_mod q 3
      have hsub := Nat.sub_add_cancel hq.pos
      exact ⟨q / 3, by linarith⟩
    exact lehmer_no_prime_dvd_pred h Nat.prime_three hq h3n hqn h3_dvd
  · rfl

/-- **Quotient Floor `2 ≤ k`:** Writing `n - 1 = k * n.totient`, every Lehmer composite has
`2 ≤ k` and therefore `2 * n.totient < n`. -/
theorem lehmer_quotient_ge_two {n : ℕ} (h : IsLehmerComposite n) :
    ∃ k : ℕ, 2 ≤ k ∧ n - 1 = k * n.totient ∧ 2 * n.totient < n := by
  obtain ⟨k, hk⟩ := h.2.2
  have hk_mul : n - 1 = k * n.totient := by rw [mul_comm]; exact hk
  have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by linarith [h.1])
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith [h.1])
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; simp at hk_mul; linarith [h.1]
  have hk1 : k ≠ 1 := by
    intro h1; subst h1; simp only [one_mul] at hk_mul
    have hprime : n.Prime := (Nat.totient_eq_iff_prime (by linarith [h.1])).mp hk_mul.symm
    exact h.2.1 hprime
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | m
    · exact absurd rfl hk0
    · exact absurd rfl hk1
    · linarith
  refine ⟨k, hk2, hk_mul, ?_⟩
  have hle : 2 * n.totient ≤ k * n.totient := Nat.mul_le_mul_right _ hk2
  linarith

/-- **Mod-3 Quotient Strengthening (`4 ≤ k` when `3 ∣ n`):**
If `3 ∣ n` for a Lehmer composite `n`, then `k = (n - 1) / φ(n)` satisfies `k % 3 = 1`,
forcing `4 ≤ k` and `4 * n.totient < n`. -/
theorem lehmer_quotient_ge_four_of_three_dvd {n : ℕ} (h : IsLehmerComposite n) (h3n : 3 ∣ n) :
    4 * n.totient < n := by
  obtain ⟨k, hk2, hkeq, _⟩ := lehmer_quotient_ge_two h
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, by linarith [h.1]⟩
  have htot_mod : n.totient % 3 = 2 := by
    rw [lehmer_totient_eq_prod_pred h, ← Finset.mul_prod_erase _ _ h3mem]
    have herase_mod : (∏ q ∈ n.primeFactors.erase 3, (q - 1)) % 3 = 1 := by
      have hprod_one : ∀ s : Finset ℕ, (∀ q ∈ s, (q - 1) % 3 = 1) → (∏ q ∈ s, (q - 1)) % 3 = 1 := by
        intro s
        induction s using Finset.induction with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hall
          rw [Finset.prod_insert ha, Nat.mul_mod, hall a (Finset.mem_insert_self a s),
            ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))]
      refine hprod_one _ fun q hq => ?_
      have hqne : q ≠ 3 := (Finset.mem_erase.mp hq).1
      have hqm := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
      have hq2 := lehmer_prime_mod_three_of_three_dvd h h3n hqm.1 hqm.2.1 hqne
      have hdiv := Nat.div_add_mod q 3
      have hsub := Nat.sub_add_cancel hqm.1.pos
      have heq : q - 1 = 3 * (q / 3) + 1 := by linarith
      rw [heq, Nat.mul_add_mod]
    rw [Nat.mul_mod, herase_mod]
  have hpred_mod : (n - 1) % 3 = 2 := by
    obtain ⟨t, ht⟩ := h3n
    have ht_pos : 1 ≤ t := by
      by_contra h0; have : t = 0 := by linarith
      subst this; linarith [h.1]
    have hsub : n - 1 = 3 * (t - 1) + 2 := by
      have h1 := Nat.sub_add_cancel ht_pos
      have h2 := Nat.sub_add_cancel (by linarith [h.1] : 1 ≤ n)
      linarith
    rw [hsub, Nat.mul_add_mod]
  have hk_mod3 : k % 3 = 1 := by
    have hmul := congrArg (· % 3) hkeq
    rw [hpred_mod, Nat.mul_mod, htot_mod] at hmul
    have hlt : k % 3 < 3 := Nat.mod_lt k (by norm_num)
    interval_cases h3 : k % 3 <;> first | (norm_num at hmul; done) | rfl
  have hk4 : 4 ≤ k := by
    have hdiv := Nat.div_add_mod k 3
    have hq1 : 1 ≤ k / 3 := by
      by_contra h0; have : k / 3 = 0 := by linarith
      linarith
    linarith
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith [h.1])
  have hle : 4 * n.totient ≤ k * n.totient := Nat.mul_le_mul_right _ hk4
  linarith

/-- **Dyadic Prime-Count Congruence:** `2 ^ n.primeFactors.card ∣ n - 1` for every Lehmer composite. -/
theorem lehmer_two_pow_card_dvd_pred {n : ℕ} (h : IsLehmerComposite n) :
    2 ^ n.primeFactors.card ∣ n - 1 := by
  have hodd := lehmer_odd h
  have h2tot : 2 ^ n.primeFactors.card ∣ n.totient := by
    rw [lehmer_totient_eq_prod_pred h, ← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpm := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      rcases hodd with ⟨t, ht⟩
      obtain ⟨s, hs⟩ := hpm.2.1
      have hmod := congrArg (· % 2) (ht.symm.trans hs)
      rw [Nat.mul_add_mod, Nat.mul_mod_right] at hmod; norm_num at hmod
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpm.1).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    · have hdiv := Nat.div_add_mod p 2
      have hsub := Nat.sub_add_cancel hpm.1.pos
      exact ⟨p / 2, by linarith⟩
  exact dvd_trans h2tot h.2.2

/-! ## Section 3: Pure-`ℕ` Monotone Ratio Bounds & Lehmer's 1932 Theorem (`7 ≤ ω(n)`) -/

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

private lemma prime_ge_next {p : ℕ} (hp : p.Prime) :
    (5 < p → 7 ≤ p) ∧
    (7 < p → 11 ≤ p) ∧
    (11 < p → 13 ≤ p) ∧
    (13 < p → 17 ≤ p) ∧
    (17 < p → 19 ≤ p) := by
  have hnot_comp : ∀ m : ℕ, ¬ m.Prime → p ≠ m := fun m hm heq => hm (heq ▸ hp)
  have h6 : ¬ Nat.Prime 6 := by norm_num
  have h8 : ¬ Nat.Prime 8 := by norm_num
  have h9 : ¬ Nat.Prime 9 := by norm_num
  have h10 : ¬ Nat.Prime 10 := by norm_num
  have h12 : ¬ Nat.Prime 12 := by norm_num
  have h14 : ¬ Nat.Prime 14 := by norm_num
  have h15 : ¬ Nat.Prime 15 := by norm_num
  have h16 : ¬ Nat.Prime 16 := by norm_num
  have h18 : ¬ Nat.Prime 18 := by norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra hlt; interval_cases p; exact hnot_comp _ h6 rfl
  · by_contra hlt; interval_cases p
    · exact hnot_comp _ h8 rfl
    · exact hnot_comp _ h9 rfl
    · exact hnot_comp _ h10 rfl
  · by_contra hlt; interval_cases p; exact hnot_comp _ h12 rfl
  · by_contra hlt; interval_cases p
    · exact hnot_comp _ h14 rfl
    · exact hnot_comp _ h15 rfl
    · exact hnot_comp _ h16 rfl
  · by_contra hlt; interval_cases p; exact hnot_comp _ h18 rfl

private lemma prod_ratio_le_of_fin_le {m : ℕ} {f b : Fin m → ℕ}
    (hb : ∀ i, 1 ≤ b i) (hle : ∀ i, b i ≤ f i) :
    (∏ i : Fin m, f i) * (∏ i : Fin m, (b i - 1)) ≤
      (∏ i : Fin m, b i) * (∏ i : Fin m, (f i - 1)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => cross_mul_ratio_le (hb i) (hle i)

private lemma prod_prefix_ratio_le {m : ℕ} (hm : m ≤ 6) (B : Fin 6 → ℕ) :
    (∏ i : Fin m, B ⟨i.1, lt_of_lt_of_le i.2 hm⟩) * (∏ j : Fin 6, (B j - 1)) ≤
      (∏ j : Fin 6, B j) * (∏ i : Fin m, (B ⟨i.1, lt_of_lt_of_le i.2 hm⟩ - 1)) := by
  let S : Finset (Fin 6) := Finset.univ.filter (fun j : Fin 6 => j.1 < m)
  let T : Finset (Fin 6) := Finset.univ.filter (fun j : Fin 6 => m ≤ j.1)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]; intro j hjS hjT
    have h1 := (Finset.mem_filter.mp hjS).2
    have h2 := (Finset.mem_filter.mp hjT).2
    linarith
  have hunion : S ∪ T = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S, T]
    exact lt_or_ge j.1 m
  have hS_prod : ∀ g : Fin 6 → ℕ,
      ∏ i : Fin m, g ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = ∏ j ∈ S, g j := by
    intro g
    refine Finset.prod_bij (fun (i : Fin m) _ => (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin 6))
      ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hab)
    · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  rw [hS_prod B, hS_prod (fun j => B j - 1), ← hunion,
    Finset.prod_union hdisj, Finset.prod_union hdisj]
  have hT_le : ∏ j ∈ T, (B j - 1) ≤ ∏ j ∈ T, B j :=
    Finset.prod_le_prod fun j _ => Nat.sub_le (B j) 1
  calc (∏ j ∈ S, B j) * ((∏ j ∈ S, (B j - 1)) * (∏ j ∈ T, (B j - 1)))
      = ((∏ j ∈ S, B j) * (∏ j ∈ S, (B j - 1))) * (∏ j ∈ T, (B j - 1)) := by ring
    _ ≤ ((∏ j ∈ S, B j) * (∏ j ∈ S, (B j - 1))) * (∏ j ∈ T, B j) :=
        Nat.mul_le_mul_left _ hT_le
    _ = ((∏ j ∈ S, B j) * (∏ j ∈ T, B j)) * (∏ j ∈ S, (B j - 1)) := by ring

private lemma prod_le_of_set_lower_bound {S : Finset ℕ} (hm : S.card ≤ 6)
    (B : Fin 6 → ℕ) (hB : ∀ j, 2 ≤ B j)
    (hstep : ∀ i : Fin S.card, B ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ≤ S.orderEmbOfFin rfl i) :
    (∏ p ∈ S, p) * (∏ j : Fin 6, (B j - 1)) ≤
      (∏ j : Fin 6, B j) * (∏ p ∈ S, (p - 1)) := by
  set m := S.card
  let f : Fin m → ℕ := fun i => S.orderEmbOfFin rfl i
  let b : Fin m → ℕ := fun i => B ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  have hprod_S : ∀ g : ℕ → ℕ, ∏ p ∈ S, g p = ∏ i : Fin m, g (f i) := by
    intro g
    symm
    refine Finset.prod_bij (fun (i : Fin m) _ => f i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.orderEmbOfFin_mem S rfl i
    · intro a _ b _ hab; exact (S.orderEmbOfFin rfl).injective hab
    · intro x hx
      have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · intro i _; rfl
  rw [hprod_S (fun p => p), hprod_S (fun p => p - 1)]
  have h1 := prod_ratio_le_of_fin_le (f := f) (b := b)
    (fun i => by linarith [hB ⟨i.1, lt_of_lt_of_le i.2 hm⟩]) hstep
  have h2 := prod_prefix_ratio_le hm B
  have hpos : 0 < ∏ i : Fin m, (b i - 1) :=
    Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (by linarith [hB ⟨i.1, lt_of_lt_of_le i.2 hm⟩])
  have hcomb :
      (∏ i : Fin m, (b i - 1)) * ((∏ i : Fin m, f i) * (∏ j : Fin 6, (B j - 1))) ≤
      (∏ i : Fin m, (b i - 1)) * ((∏ j : Fin 6, B j) * (∏ i : Fin m, (f i - 1))) := by
    calc (∏ i : Fin m, (b i - 1)) * ((∏ i : Fin m, f i) * (∏ j : Fin 6, (B j - 1)))
        = ((∏ i : Fin m, f i) * (∏ i : Fin m, (b i - 1))) * (∏ j : Fin 6, (B j - 1)) := by ring
      _ ≤ ((∏ i : Fin m, b i) * (∏ i : Fin m, (f i - 1))) * (∏ j : Fin 6, (B j - 1)) :=
          Nat.mul_le_mul_right _ h1
      _ = ((∏ i : Fin m, b i) * (∏ j : Fin 6, (B j - 1))) * (∏ i : Fin m, (f i - 1)) := by ring
      _ ≤ ((∏ j : Fin 6, B j) * (∏ i : Fin m, (b i - 1))) * (∏ i : Fin m, (f i - 1)) :=
          Nat.mul_le_mul_right _ h2
      _ = (∏ i : Fin m, (b i - 1)) * ((∏ j : Fin 6, B j) * (∏ i : Fin m, (f i - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb hpos

/-- **Lehmer's 1932 Theorem (`7 ≤ n.primeFactors.card`):**
Every Lehmer composite `n` has at least `7` distinct odd prime factors. -/
theorem lehmer_card_primeFactors_ge_seven {n : ℕ} (h : IsLehmerComposite n) :
    7 ≤ n.primeFactors.card := by
  by_contra hlt
  have hle6 : n.primeFactors.card ≤ 6 := by linarith
  set S := n.primeFactors
  have hodd := lehmer_odd h
  have hprime_S : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    refine ⟨hpm.1, ?_⟩
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      rcases hodd with ⟨t, ht⟩
      obtain ⟨s, hs⟩ := hpm.2.1
      have hmod := congrArg (· % 2) (ht.symm.trans hs)
      rw [Nat.mul_add_mod, Nat.mul_mod_right] at hmod; norm_num at hmod
    have := hpm.1.two_le
    rcases lt_or_eq_of_le this with hlt2 | heq2
    · exact hlt2
    · exact absurd heq2.symm hp2
  have hn_prod := lehmer_eq_prod_primeFactors h
  have htot_prod := lehmer_totient_eq_prod_pred h
  let f : Fin S.card → ℕ := fun i => S.orderEmbOfFin rfl i
  have hf_strict : ∀ i j : Fin S.card, i < j → f i < f j := fun i j hij =>
    (S.orderEmbOfFin rfl).strictMono hij
  have hf_prime : ∀ i : Fin S.card, (f i).Prime ∧ 3 ≤ f i := fun i =>
    hprime_S (f i) (Finset.orderEmbOfFin_mem S rfl i)
  by_cases h3n : 3 ∣ n
  · -- Case 1: `3 ∣ n`, so `4 * φ(n) < n`, while 6 odd primes give `≤ 255255 / 92160 < 4`!
    have h4 := lehmer_quotient_ge_four_of_three_dvd h h3n
    let B : Fin 6 → ℕ := fun j => match j.1 with
      | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 11 | 4 => 13 | _ => 17
    have hB2 : ∀ j : Fin 6, 2 ≤ B j := by
      intro ⟨j, hj⟩; interval_cases j <;> norm_num [B]
    have hstep : ∀ i : Fin S.card, B ⟨i.1, lt_of_lt_of_le i.2 hle6⟩ ≤ f i := by
      have h0 : ∀ (h0 : 0 < S.card), 3 ≤ f ⟨0, h0⟩ := fun h0 => (hf_prime ⟨0, h0⟩).2
      have h1 : ∀ (h1 : 1 < S.card), 5 ≤ f ⟨1, h1⟩ := fun h1 => by
        have hlt0 : 3 < f ⟨1, h1⟩ := lt_of_le_of_lt (h0 (by linarith)) (hf_strict ⟨0, by linarith⟩ ⟨1, h1⟩ (by norm_num))
        have hp1 := (hf_prime ⟨1, h1⟩).1
        have hne4 : f ⟨1, h1⟩ ≠ 4 := fun heq => (by norm_num : ¬ Nat.Prime 4) (heq ▸ hp1)
        by_contra hc; interval_cases (f ⟨1, h1⟩); exact hne4 rfl
      have h2 : ∀ (h2 : 2 < S.card), 7 ≤ f ⟨2, h2⟩ := fun h2 =>
        (prime_ge_next (hf_prime ⟨2, h2⟩).1).1
          (lt_of_le_of_lt (h1 (by linarith)) (hf_strict ⟨1, by linarith⟩ ⟨2, h2⟩ (by norm_num)))
      have h3 : ∀ (h3 : 3 < S.card), 11 ≤ f ⟨3, h3⟩ := fun h3 =>
        (prime_ge_next (hf_prime ⟨3, h3⟩).1).2.1
          (lt_of_le_of_lt (h2 (by linarith)) (hf_strict ⟨2, by linarith⟩ ⟨3, h3⟩ (by norm_num)))
      have h4' : ∀ (h4' : 4 < S.card), 13 ≤ f ⟨4, h4'⟩ := fun h4' =>
        (prime_ge_next (hf_prime ⟨4, h4'⟩).1).2.2.1
          (lt_of_le_of_lt (h3 (by linarith)) (hf_strict ⟨3, by linarith⟩ ⟨4, h4'⟩ (by norm_num)))
      have h5 : ∀ (h5 : 5 < S.card), 17 ≤ f ⟨5, h5⟩ := fun h5 =>
        (prime_ge_next (hf_prime ⟨5, h5⟩).1).2.2.2.1
          (lt_of_le_of_lt (h4' (by linarith)) (hf_strict ⟨4, by linarith⟩ ⟨5, h5⟩ (by norm_num)))
      intro ⟨idx, hidx⟩
      have hidx6 : idx < 6 := lt_of_lt_of_le hidx hle6
      interval_cases idx
      · exact h0 hidx
      · exact h1 hidx
      · exact h2 hidx
      · exact h3 hidx
      · exact h4' hidx
      · exact h5 hidx
    have hbd := prod_le_of_set_lower_bound hle6 B hB2 hstep
    rw [← hn_prod, ← htot_prod] at hbd
    have hnum : ∏ j : Fin 6, B j = 255255 := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
    have hden : ∏ j : Fin 6, (B j - 1) = 92160 := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
    rw [hnum, hden] at hbd
    linarith
  · -- Case 2: `3 ∤ n`, so every prime in `S` is `≥ 5` and `2 * φ(n) < n`, while 6 primes `≥ 5` give `≤ 1616615 / 829440 < 2`!
    obtain ⟨_, _, _, h2lt⟩ := lehmer_quotient_ge_two h
    have hf5 : ∀ i : Fin S.card, 5 ≤ f i := fun i => by
      have hmem := Nat.mem_primeFactors.mp (Finset.orderEmbOfFin_mem S rfl i)
      have hge3 := (hf_prime i).2
      have hne3 : f i ≠ 3 := fun heq => h3n (heq ▸ hmem.2.1)
      have hne4 : f i ≠ 4 := fun heq => (by norm_num : ¬ Nat.Prime 4) (heq ▸ hmem.1)
      by_contra hc; interval_cases (f i)
      · exact hne3 rfl
      · exact hne4 rfl
    let B : Fin 6 → ℕ := fun j => match j.1 with
      | 0 => 5 | 1 => 7 | 2 => 11 | 3 => 13 | 4 => 17 | _ => 19
    have hB2 : ∀ j : Fin 6, 2 ≤ B j := by
      intro ⟨j, hj⟩; interval_cases j <;> norm_num [B]
    have hstep : ∀ i : Fin S.card, B ⟨i.1, lt_of_lt_of_le i.2 hle6⟩ ≤ f i := by
      have h0 : ∀ (h0 : 0 < S.card), 5 ≤ f ⟨0, h0⟩ := fun h0 => hf5 ⟨0, h0⟩
      have h1 : ∀ (h1 : 1 < S.card), 7 ≤ f ⟨1, h1⟩ := fun h1 =>
        (prime_ge_next (hf_prime ⟨1, h1⟩).1).1
          (lt_of_le_of_lt (h0 (by linarith)) (hf_strict ⟨0, by linarith⟩ ⟨1, h1⟩ (by norm_num)))
      have h2 : ∀ (h2 : 2 < S.card), 11 ≤ f ⟨2, h2⟩ := fun h2 =>
        (prime_ge_next (hf_prime ⟨2, h2⟩).1).2.1
          (lt_of_le_of_lt (h1 (by linarith)) (hf_strict ⟨1, by linarith⟩ ⟨2, h2⟩ (by norm_num)))
      have h3 : ∀ (h3 : 3 < S.card), 13 ≤ f ⟨3, h3⟩ := fun h3 =>
        (prime_ge_next (hf_prime ⟨3, h3⟩).1).2.2.1
          (lt_of_le_of_lt (h2 (by linarith)) (hf_strict ⟨2, by linarith⟩ ⟨3, h3⟩ (by norm_num)))
      have h4 : ∀ (h4 : 4 < S.card), 17 ≤ f ⟨4, h4⟩ := fun h4 =>
        (prime_ge_next (hf_prime ⟨4, h4⟩).1).2.2.2.1
          (lt_of_le_of_lt (h3 (by linarith)) (hf_strict ⟨3, by linarith⟩ ⟨4, h4⟩ (by norm_num)))
      have h5 : ∀ (h5 : 5 < S.card), 19 ≤ f ⟨5, h5⟩ := fun h5 =>
        (prime_ge_next (hf_prime ⟨5, h5⟩).1).2.2.2.2
          (lt_of_le_of_lt (h4 (by linarith)) (hf_strict ⟨4, by linarith⟩ ⟨5, h5⟩ (by norm_num)))
      intro ⟨idx, hidx⟩
      have hidx6 : idx < 6 := lt_of_lt_of_le hidx hle6
      interval_cases idx
      · exact h0 hidx
      · exact h1 hidx
      · exact h2 hidx
      · exact h3 hidx
      · exact h4 hidx
      · exact h5 hidx
    have hbd := prod_le_of_set_lower_bound hle6 B hB2 hstep
    rw [← hn_prod, ← htot_prod] at hbd
    have hnum : ∏ j : Fin 6, B j = 1616615 := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
    have hden : ∏ j : Fin 6, (B j - 1) = 829440 := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_one]; norm_num [B]
    rw [hnum, hden] at hbd
    linarith

/-- **Unconditional Closure for `ω(n) ≤ 6`:**
No integer `n > 1` with at most `6` distinct prime factors is a Lehmer composite. -/
theorem not_lehmer_of_card_primeFactors_le_six {n : ℕ} (h6 : n.primeFactors.card ≤ 6) :
    ¬ IsLehmerComposite n := fun h =>
  absurd (lehmer_card_primeFactors_ge_seven h) (not_le.mpr (Nat.lt_succ_of_le h6))

end ExactFlickerTheorem.Research.PegBoard121
