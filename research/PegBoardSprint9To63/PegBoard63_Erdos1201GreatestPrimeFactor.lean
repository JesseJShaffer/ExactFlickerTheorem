import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false

/-!
# Peg Board Point #63 — Erdős Problem 1201 (Greatest Prime Factor of `n(n+1)⋯(n+k)`, `ε = 1/2`)

Unconditional Lean 4.36 proof of `Erdos1201.erdos_1201.variants.epsilon_half` from
`FormalConjectures/ErdosProblems/1201.lean`.

Proof summary (elementary Mertens + Turán–Kubilius second moment, zero PNT):
For `η = ⊤ : EReal`, `1 - ⊤ = ⊥` is trivial. For finite `η = (r : EReal)` with `r > 0`, any
`n ∈ [1, x)` failing `Erdos1201Set (1 / 2) k` has all prime factors of `P(n) = ∏_{i=0}^k (n + i)`
at most `z = Nat.sqrt x`. Splitting `log P(n)` into small primes `p ≤ k` (bounded via
`P(n) = (k + 1)! * choose (n + k) (k + 1)` and Kummer's bound), medium primes `k < p ≤ z` (`Xsum`),
and prime powers `p ^ (j + 2)` (`Spow`), Chebyshev's `π(k)` bound chooses `k`, telescoping
`1 / (m * (m - 1))` bounds `Spow` via Markov, and CRT mod `p * q` bounds the Turán–Kubilius
variance of `Xsum - Mmean`, showing bad density is `≤ r` eventually and hence `liminf ≥ 1 - r`.
-/

open Nat Filter Finset

namespace Erdos1201

/--
The set of $n$ for which $P(n(n+1)\cdots(n+k)) > n^{1-\epsilon}$, where $P(m)$ is the greatest prime
divisor of $m$.
-/
noncomputable def Erdos1201Set (ε : ℝ) (k : ℕ) : Set ℕ :=
  { n : ℕ |
    ((sSup {p : ℕ | p.Prime ∧ p ∣ ∏ i ∈ range (k + 1), (n + i)} : ℕ) : ℝ) > (n : ℝ) ^ (1 - ε) }

section Helpers

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_lt_one]

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

private lemma factorization_prod_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Nat.factorization_mul (hf a (Finset.mem_insert_self a s))
      (Finset.prod_ne_zero_iff.mpr hs0), Finsupp.add_apply, Finset.sum_insert ha, ih hs0]

private lemma congr_count_real_bounds (d x i : ℕ) (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) - 1 ≤ (((Finset.range x).filter (fun n => d ∣ n + i)).card : ℝ) ∧
      (((Finset.range x).filter (fun n => d ∣ n + i)).card : ℝ) ≤ (x : ℝ) / (d : ℝ) + 1 := by
  have hceil_iff : ∀ (a q : ℕ), a ≤ d * q ↔ (a + d - 1) / d ≤ q := by
    intro a q; have hsub := Nat.sub_add_cancel (show 1 ≤ a + d by linarith)
    refine ⟨fun hle => Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr (by linarith)), fun hle => ?_⟩
    have := Nat.div_add_mod (a + d - 1) d; have := Nat.mod_lt (a + d - 1) hd
    have := Nat.mul_le_mul_left d hle; linarith
  set A : ℕ := (i + d - 1) / d with hA_def
  set B : ℕ := (i + x + d - 1) / d with hB_def
  have hcard : ((Finset.range x).filter (fun n => d ∣ n + i)).card = B - A := by
    rw [← Nat.card_Ico A B]
    refine Finset.card_bij (fun n _ => (n + i) / d) ?_ (fun n₁ h₁ n₂ h₂ heq => by
      linarith [Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2,
        Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, congrArg (d * ·) heq]) ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn
      have hmul : d * ((n + i) / d) = n + i := Nat.mul_div_cancel' hn.2
      rw [Finset.mem_Ico]; refine ⟨(hceil_iff i _).mp (by linarith), ?_⟩
      by_contra hge; push Not at hge; linarith [(hceil_iff (i + x) _).mpr hge]
    · intro q hq; rw [Finset.mem_Ico] at hq
      have hlo : i ≤ d * q := (hceil_iff i q).mpr hq.1
      have hhi : d * q < i + x := by
        by_contra h; push Not at h; linarith [hq.2, show B ≤ q by rw [hB_def]; exact (hceil_iff (i + x) q).mp h]
      have hsub := Nat.sub_add_cancel hlo
      exact ⟨d * q - i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith),
        by rw [hsub]; exact dvd_mul_right d q⟩, by rw [hsub, Nat.mul_div_cancel_left q hd]⟩
  have hAB : A ≤ B := Nat.div_le_div_right (Nat.sub_le_sub_right (by linarith) 1)
  have hA1 : d * A ≤ i + d - 1 := Nat.mul_div_le _ d
  have hA2 : i + d - 1 < d * A + d := by rw [hA_def]; linarith [Nat.div_add_mod (i + d - 1) d, Nat.mod_lt (i + d - 1) hd]
  have hB1 : d * B ≤ i + x + d - 1 := Nat.mul_div_le _ d
  have hB2 : i + x + d - 1 < d * B + d := by rw [hB_def]; linarith [Nat.div_add_mod (i + x + d - 1) d, Nat.mod_lt (i + x + d - 1) hd]
  have hs1 := Nat.sub_add_cancel (show 1 ≤ i + d by linarith); have hs2 := Nat.sub_add_cancel (show 1 ≤ i + x + d by linarith)
  have h1 : (x : ℝ) + (d : ℝ) * (A : ℝ) ≤ (d : ℝ) * (B : ℝ) + (d : ℝ) := by exact_mod_cast (by linarith : x + d * A ≤ d * B + d)
  have h2 : (d : ℝ) * (B : ℝ) ≤ (x : ℝ) + (d : ℝ) * (A : ℝ) + (d : ℝ) := by exact_mod_cast (by linarith : d * B ≤ x + d * A + d)
  rw [hcard, Nat.cast_sub hAB]
  exact ⟨by rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hd)]; linarith,
    by rw [← sub_le_iff_le_add, le_div_iff₀ (by exact_mod_cast hd)]; linarith⟩

private lemma crt_congr_count_le (p q x i j : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (((Finset.range x).filter (fun n => p ∣ n + i ∧ q ∣ n + j)).card : ℝ) ≤
      (x : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  let crt := Nat.chineseRemainder hcop ((p - i % p) % p) ((q - j % q) % q)
  let r0 : ℕ := crt.1 % (p * q)
  have hr0_lt : r0 < p * q := Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos)
  let r : ℕ := p * q - r0
  have hmod_aux : ∀ (m c t : ℕ), 0 < m → t ≡ (m - c % m) % m [MOD m] → m ∣ t + c := by
    intro m c t hm hcongr
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, show t % m = ((m - c % m) % m) % m from hcongr]
    rcases Nat.eq_zero_or_pos (c % m) with h0 | hpos
    · simp [h0]
    · have hs : m - c % m < m := Nat.sub_lt hm hpos
      rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt c hm)), Nat.mod_self]
  have hmod_p : p ∣ r0 + i := hmod_aux p i r0 hp.pos (((Nat.mod_modEq crt.1 (p * q)).of_dvd (dvd_mul_right p q)).trans crt.2.1)
  have hmod_q : q ∣ r0 + j := hmod_aux q j r0 hq.pos (((Nat.mod_modEq crt.1 (p * q)).of_dvd (dvd_mul_left q p)).trans crt.2.2)
  have hsub : (Finset.range x).filter (fun n => p ∣ n + i ∧ q ∣ n + j) ⊆ (Finset.range x).filter (fun n => p * q ∣ n + r) := by
    intro n hn; simp only [Finset.mem_filter] at hn ⊢
    have hrr : r + r0 = p * q := Nat.sub_add_cancel (le_of_lt hr0_lt)
    refine ⟨hn.1, hcop.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · exact (Nat.dvd_add_left hmod_p).mp (by rw [show (n + r) + (r0 + i) = (n + i) + p * q by linarith]; exact dvd_add hn.2.1 (dvd_mul_right p q))
    · exact (Nat.dvd_add_left hmod_q).mp (by rw [show (n + r) + (r0 + j) = (n + j) + p * q by linarith]; exact dvd_add hn.2.2 (dvd_mul_left q p))
  have hle : (((Finset.range x).filter (fun n => p ∣ n + i ∧ q ∣ n + j)).card : ℝ) ≤
      (((Finset.range x).filter (fun n => p * q ∣ n + r)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hbound := (congr_count_real_bounds (p * q) x r (Nat.mul_pos hp.pos hq.pos)).2
  push_cast at hbound; linarith

private lemma log_nat_eq_sum_factorization {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, ((m.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hcast : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    exact Finset.prod_congr rfl (fun _ _ => by simp)
  rw [hcast, Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  exact Finset.sum_congr rfl (fun p _ => Real.log_pow (p : ℝ) _)

private lemma mertens_upper_bound {z : ℕ} (hz : 1 ≤ z) :
    ∑ p ∈ primesLE z, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (z : ℝ) + 2 := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hlog_fact : Real.log ((z ! : ℕ) : ℝ) ≤ (z : ℝ) * Real.log (z : ℝ) :=
    le_trans (Real.log_le_log (by exact_mod_cast Nat.factorial_pos z) (by exact_mod_cast Nat.factorial_le_pow z))
      (le_of_eq (Real.log_pow (z : ℝ) z))
  have hsum_le_fact : ∑ p ∈ primesLE z, ((z / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log ((z ! : ℕ) : ℝ) := by
    rw [log_nat_eq_sum_factorization (Nat.factorial_ne_zero z)]
    have hsub : primesLE z ⊆ (z !).primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesBelow.mp hp).2,
        (Nat.mem_primesBelow.mp hp).2.dvd_factorial.mpr (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1),
        Nat.factorial_ne_zero z⟩
    refine le_trans (Finset.sum_le_sum (fun p hp => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))))
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hval : z / p ≤ (z !).factorization p := by
      rw [Nat.factorization_factorial hprime (Nat.lt_succ_self (Nat.log p z))]
      have h1mem : 1 ∈ Finset.Ico 1 (Nat.log p z + 1) := Finset.mem_Ico.mpr
        ⟨le_rfl, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hprime.one_lt
          (by simpa using Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1))⟩
      simpa using Finset.single_le_sum (f := fun i => z / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hval) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hlow : (z : ℝ) * (∑ p ∈ primesLE z, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ primesLE z, Real.log (p : ℝ)) ≤ ∑ p ∈ primesLE z, ((z / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro p hp
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hdiv_ge : (z : ℝ) / (p : ℝ) - 1 ≤ ((z / p : ℕ) : ℝ) := by
      have hreal : (z : ℝ) ≤ (p : ℝ) * ((z / p : ℕ) : ℝ) + (p : ℝ) := by
        exact_mod_cast (by linarith [Nat.div_add_mod z p, Nat.mod_lt z hprime.pos] : z ≤ p * (z / p) + p)
      rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hprime.pos)]; linarith
    rw [show (z : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
      ((z : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right hdiv_ge (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have htheta : ∑ p ∈ primesLE z, Real.log (p : ℝ) ≤ 2 * (z : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    nlinarith [Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg z), log_four_lt_two]
  exact le_of_mul_le_mul_left (by linarith : (z : ℝ) * _ ≤ (z : ℝ) * (Real.log (z : ℝ) + 2)) hz_pos

private lemma sum_log_over_pred_mul_le {T z : ℕ} (hT : 1 ≤ T) (hz : 1 ≤ z) :
    ∑ p ∈ primesLE z, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      (T : ℝ) * Real.log (T : ℝ) + Real.log (z : ℝ) / (T : ℝ) := by
  have htele : ∑ m ∈ Finset.Ioc T z, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / (T : ℝ) := by
    have haux : ∀ d : ℕ, ∑ m ∈ Finset.Ioc T (T + d), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
        1 / (T : ℝ) - 1 / ((T + d : ℕ) : ℝ) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        have hu : Finset.Ioc T (T + (d + 1)) = insert (T + d + 1) (Finset.Ioc T (T + d)) := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]
          refine ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).imp id (fun hlt => ⟨h1, Nat.lt_succ_iff.mp hlt⟩),
            fun h => h.elim (fun heq => heq ▸ ⟨by linarith, le_rfl⟩) (fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩)⟩
        rw [hu, Finset.sum_insert (by simp), ih]
        push_cast; field_simp [show (T : ℝ) ≠ 0 by positivity, show (T : ℝ) + (d : ℝ) ≠ 0 by positivity, show (T : ℝ) + (d : ℝ) + 1 ≠ 0 by positivity]; ring
    rcases le_or_gt z T with hle | hgt
    · rw [Finset.Ioc_eq_empty (by linarith), Finset.sum_empty]; positivity
    · rw [← Nat.add_sub_of_le (le_of_lt hgt), haux (z - T)]
      linarith [show (0 : ℝ) ≤ 1 / ((T + (z - T) : ℕ) : ℝ) by positivity]
  let S1 := (primesLE z).filter (fun p => p ≤ T); let S2 := (primesLE z).filter (fun p => T < p)
  have hsplit : primesLE z = S1 ∪ S2 := by
    ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp => (le_or_gt p T).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩), fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun _ h1 h2 => by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2])
  rw [hsplit, Finset.sum_union hdisj]
  have hS1 : ∑ p ∈ S1, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (T : ℝ) * Real.log (T : ℝ) := by
    have hcard : S1.card ≤ T := le_trans (Finset.card_le_card (fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2.one_le, (Finset.mem_filter.mp hp).2⟩)) (by simp)
    calc _ ≤ ∑ _p ∈ S1, Real.log (T : ℝ) := Finset.sum_le_sum (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2.two_le
          exact le_trans (div_le_self (Real.log_nonneg (by linarith)) (by nlinarith))
            (Real.log_le_log (by linarith) (by exact_mod_cast (Finset.mem_filter.mp hp).2)))
      _ = (S1.card : ℝ) * Real.log (T : ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast hT))
  have hS2 : ∑ p ∈ S2, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ Real.log (z : ℝ) / (T : ℝ) := by
    have hsub : S2 ⊆ Finset.Ioc T z := fun p hp =>
      Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2, Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1⟩
    calc _ ≤ ∑ p ∈ S2, Real.log (z : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := Finset.sum_le_sum (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2.two_le
          have hpz : p ≤ z := Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by exact_mod_cast hpz)) (by nlinarith))
      _ = Real.log (z : ℝ) * ∑ p ∈ S2, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.log (z : ℝ) * ∑ m ∈ Finset.Ioc T z, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => by
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by linarith [(Finset.mem_Ioc.mp hm).1])
            exact div_nonneg zero_le_one (by nlinarith))) (Real.log_nonneg (by exact_mod_cast hz))
      _ ≤ Real.log (z : ℝ) * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_left htele (Real.log_nonneg (by exact_mod_cast hz))
      _ = _ := by ring
  linarith

private lemma prod_range_eq_ascFactorial (n k : ℕ) :
    ∏ i ∈ Finset.range k, (n + i) = n.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, Nat.ascFactorial_succ, ih, mul_comm]

private lemma small_primes_log_bound (k x n : ℕ) (hn1 : 1 ≤ n) (hnx : n < x) :
    ∑ p ∈ primesLE k,
        (((∏ i ∈ Finset.range (k + 1), (n + i)).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      Real.log (((k + 1) ! : ℕ) : ℝ) + ((primesLE k).card : ℝ) * Real.log ((x + k : ℕ) : ℝ) := by
  have hprod_eq : ∏ i ∈ Finset.range (k + 1), (n + i) = (k + 1) ! * (n + k).choose (k + 1) := by
    rw [prod_range_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose']; rfl
  have hchoose_ne : (n + k).choose (k + 1) ≠ 0 := Nat.choose_ne_zero_iff.mpr (by linarith)
  have hterm : ∀ p ∈ primesLE k,
      (((∏ i ∈ Finset.range (k + 1), (n + i)).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ((((k + 1) !).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) + Real.log ((x + k : ℕ) : ℝ) := by
    intro p hp
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    rw [hprod_eq, Nat.factorization_mul (Nat.factorial_ne_zero _) hchoose_ne, Finsupp.add_apply, Nat.cast_add]
    have hkummer : p ^ ((n + k).choose (k + 1)).factorization p ≤ x + k :=
      le_trans (Nat.pow_factorization_choose_le (by linarith)) (by linarith)
    have hkr : (p : ℝ) ^ ((n + k).choose (k + 1)).factorization p ≤ ((x + k : ℕ) : ℝ) := by
      simpa using (show ((p ^ ((n + k).choose (k + 1)).factorization p : ℕ) : ℝ) ≤ ((x + k : ℕ) : ℝ) by exact_mod_cast hkummer)
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hprime.pos) _) hkr
    rw [Real.log_pow] at hlog; linarith
  have hfact_sum : ∑ p ∈ primesLE k, ((((k + 1) !).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      Real.log (((k + 1) ! : ℕ) : ℝ) := by
    rw [log_nat_eq_sum_factorization (Nat.factorial_ne_zero (k + 1))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primesBelow.mp hp).2,
        (Nat.mem_primesBelow.mp hp).2.dvd_factorial.mpr (le_of_lt (Nat.mem_primesBelow.mp hp).1),
        Nat.factorial_ne_zero (k + 1)⟩) (fun p hp _ => mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
  calc _ ≤ ∑ p ∈ primesLE k, _ := Finset.sum_le_sum hterm
    _ = (∑ p ∈ primesLE k, ((((k + 1) !).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) +
          ((primesLE k).card : ℝ) * Real.log ((x + k : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by linarith

private def midPrimes (k x : ℕ) : Finset ℕ := (primesLE (Nat.sqrt x)) \ (primesLE k)

private noncomputable def hitInd (k p n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), if p ∣ n + i then (1 : ℝ) else 0

private noncomputable def Xsum (k x n : ℕ) : ℝ :=
  ∑ p ∈ midPrimes k x, hitInd k p n * Real.log (p : ℝ)

private noncomputable def Mmean (k x : ℕ) : ℝ :=
  ∑ p ∈ midPrimes k x, (((k + 1 : ℕ) : ℝ) / (p : ℝ)) * Real.log (p : ℝ)

private noncomputable def Spow (k x n : ℕ) : ℝ :=
  ∑ p ∈ midPrimes k x, ∑ i ∈ Finset.range (k + 1),
    ∑ j ∈ Finset.range (Nat.log 2 (x + k)), if p ^ (j + 2) ∣ n + i then Real.log (p : ℝ) else 0

private lemma mem_midPrimes_iff {k x p : ℕ} :
    p ∈ midPrimes k x ↔ p.Prime ∧ k < p ∧ p ≤ Nat.sqrt x := by
  unfold midPrimes Nat.primesLE
  simp only [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.lt_succ_iff]
  exact ⟨fun ⟨⟨hle, hp⟩, hnot⟩ => ⟨hp, by by_contra h; push Not at h; exact hnot ⟨h, hp⟩, hle⟩,
    fun ⟨hp, hgt, hle⟩ => ⟨⟨hle, hp⟩, fun ⟨h, _⟩ => by linarith⟩⟩

private lemma theta_midPrimes_le (k x : ℕ) :
    ∑ p ∈ midPrimes k x, Real.log (p : ℝ) ≤ 2 * ((Nat.sqrt x : ℕ) : ℝ) := by
  have h1 : ∑ p ∈ midPrimes k x, Real.log (p : ℝ) ≤ ∑ p ∈ primesLE (Nat.sqrt x), Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_le))
  rw [← Chebyshev.theta_eq_sum_primesLE_log] at h1
  nlinarith [Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (Nat.sqrt x)), log_four_lt_two]

private lemma mertens_midPrimes_le {k x : ℕ} (hx : 1 ≤ x) :
    ∑ p ∈ midPrimes k x, Real.log (p : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) + 2 := by
  have hz1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by linarith)
  have h1 : ∑ p ∈ midPrimes k x, Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ p ∈ primesLE (Nat.sqrt x), Real.log (p : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_le)) (Nat.cast_nonneg p))
  have hlogz : Real.log ((Nat.sqrt x : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
    have h := Real.log_le_log (pow_pos (by exact_mod_cast hz1) 2)
      (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le x) : ((Nat.sqrt x : ℕ) : ℝ) ^ 2 ≤ (x : ℝ))
    rw [Real.log_pow] at h; push_cast at h; linarith
  linarith [mertens_upper_bound hz1]

private lemma dvd_unique_in_range {k p n i i₀ : ℕ} (hkp : k < p)
    (hi : i ∈ Finset.range (k + 1)) (hi₀ : i₀ ∈ Finset.range (k + 1))
    (hdvd₀ : p ∣ n + i₀) (hdvd : p ∣ n + i) : i = i₀ := by
  by_contra hne
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.add_sub_add_left n i₀ i) ▸ Nat.dvd_sub hdvd₀ hdvd), Nat.sub_le i₀ i]
  · linarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) ((Nat.add_sub_add_left n i i₀) ▸ Nat.dvd_sub hdvd hdvd₀), Nat.sub_le i i₀]

private lemma hitInd_unique_mul {k p n : ℕ} (hp : p.Prime) (hkp : k < p) :
    hitInd k p n = if p ∣ ∏ i ∈ Finset.range (k + 1), (n + i) then 1 else 0 := by
  unfold hitInd
  by_cases hdvd : p ∣ ∏ i ∈ Finset.range (k + 1), (n + i)
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨i₀, hi₀, hdvd₀⟩ := prime_dvd_finset_prod hp _ _ hdvd
    exact (Finset.sum_eq_single i₀ (fun i hi hne => by
      simp [show ¬ p ∣ n + i from fun hdi => hne (dvd_unique_in_range hkp hi hi₀ hdvd₀ hdi)])
      (fun hni => absurd hi₀ hni)).trans (by simp [hdvd₀])
  · simp only [hdvd, ↓reduceIte]
    exact Finset.sum_eq_zero (fun i hi => by
      simp [show ¬ p ∣ n + i from fun hdi => hdvd (dvd_trans hdi (Finset.dvd_prod_of_mem _ hi))])

private lemma sq_add_two_le_eight_mul_two_pow (t : ℕ) : (t + 2) ^ 2 ≤ 8 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · norm_num
    · calc (t + 1 + 2) ^ 2 ≤ 2 * (t + 2) ^ 2 := by nlinarith
        _ ≤ 2 * (8 * 2 ^ t) := Nat.mul_le_mul_left 2 ih
        _ = 8 * 2 ^ (t + 1) := by rw [pow_succ]; ring

private lemma geom_tail_sum_le {p : ℝ} (hp : 2 ≤ p) (d : ℕ) :
    ∑ j ∈ Finset.range d, (1 : ℝ) / p ^ (j + 2) ≤ 1 / (p * (p - 1)) := by
  have hident : (p - 1) * ∑ j ∈ Finset.range d, (1 : ℝ) / p ^ (j + 2) = 1 / p - 1 / p ^ (d + 1) := by
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ, pow_succ]; field_simp [show p ≠ 0 by linarith]; ring
  have hpm1 : 0 < p - 1 := by linarith
  rw [show 1 / (p * (p - 1)) = (1 / p) / (p - 1) by field_simp [show p ≠ 0 by linarith, ne_of_gt hpm1], le_div_iff₀ hpm1]
  linarith [show 0 ≤ 1 / p ^ (d + 1) by positivity]

private lemma pow_avg_bound (k x T : ℕ) (hkx : max k 16 ≤ x) (hT : 1 ≤ T) :
    ∑ n ∈ Finset.range x, Spow k x n ≤
      ((k + 1 : ℕ) : ℝ) * (x : ℝ) * ((T : ℝ) * Real.log (T : ℝ) + Real.log (x : ℝ) / (T : ℝ) + 6) := by
  set z : ℕ := Nat.sqrt x; set L : ℕ := Nat.log 2 (x + k)
  have hx16 : 16 ≤ x := le_trans (le_max_right k 16) hkx
  have hkx' : k ≤ x := le_trans (le_max_left k 16) hkx
  have hz1 : 1 ≤ z := Nat.le_sqrt.mpr (by linarith)
  have hswap : ∑ n ∈ Finset.range x, Spow k x n =
      ∑ p ∈ midPrimes k x, ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range L,
        (((Finset.range x).filter (fun n => p ^ (j + 2) ∣ n + i)).card : ℝ) * Real.log (p : ℝ) := by
    unfold Spow; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hbound1 : ∑ p ∈ midPrimes k x, ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range L,
      (((Finset.range x).filter (fun n => p ^ (j + 2) ∣ n + i)).card : ℝ) * Real.log (p : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (x : ℝ) * (∑ p ∈ midPrimes k x, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
      ((k + 1 : ℕ) : ℝ) * (L : ℝ) * (∑ p ∈ midPrimes k x, Real.log (p : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro p hp
    have hprime : p.Prime := (mem_midPrimes_iff.mp hp).1
    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range L, _
        ≤ ∑ _i ∈ Finset.range (k + 1),
            ((x : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) + (L : ℝ) * Real.log (p : ℝ)) := by
          apply Finset.sum_le_sum; intro i _
          calc ∑ j ∈ Finset.range L, _ ≤ ∑ j ∈ Finset.range L, ((x : ℝ) / (p : ℝ) ^ (j + 2) + 1) * Real.log (p : ℝ) :=
                Finset.sum_le_sum (fun j _ => by
                  have hb := (congr_count_real_bounds (p ^ (j + 2)) x i (pow_pos hprime.pos _)).2
                  push_cast at hb; exact mul_le_mul_of_nonneg_right hb hlog0)
            _ = (x : ℝ) * Real.log (p : ℝ) * (∑ j ∈ Finset.range L, (1 : ℝ) / (p : ℝ) ^ (j + 2)) + (L : ℝ) * Real.log (p : ℝ) := by
                rw [Finset.sum_congr rfl (fun j _ => by ring : ∀ j ∈ Finset.range L,
                  ((x : ℝ) / (p : ℝ) ^ (j + 2) + 1) * Real.log (p : ℝ) =
                  (x : ℝ) * Real.log (p : ℝ) * ((1 : ℝ) / (p : ℝ) ^ (j + 2)) + Real.log (p : ℝ)),
                  Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ _ := by
                have h1 := mul_le_mul_of_nonneg_left (geom_tail_sum_le (by exact_mod_cast hprime.two_le : (2 : ℝ) ≤ (p : ℝ)) L) (mul_nonneg (Nat.cast_nonneg x) hlog0)
                linarith [show (x : ℝ) * Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) = (x : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) by ring]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsum_tail : ∑ p ∈ midPrimes k x, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      (T : ℝ) * Real.log (T : ℝ) + Real.log (x : ℝ) / (T : ℝ) := by
    have h1 : ∑ p ∈ midPrimes k x, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ ∑ p ∈ primesLE z, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun p hp _ => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
        exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith))
    linarith [sum_log_over_pred_mul_le hT hz1, div_le_div_of_nonneg_right (Real.log_le_log (show (0 : ℝ) < (z : ℝ) by exact_mod_cast hz1) (show (z : ℝ) ≤ (x : ℝ) by exact_mod_cast Nat.sqrt_le_self x)) (Nat.cast_nonneg T)]
  have hLz : (L : ℝ) * (z : ℝ) ≤ 3 * (x : ℝ) := by
    have hL_le : L ≤ Nat.log 2 x + 2 := by
      linarith [Nat.log_mono_right (b := 2) (show x + k ≤ x * 2 by linarith), Nat.log_mul_base (by norm_num : 1 < 2) (by linarith : x ≠ 0)]
    have hL2 : L ^ 2 ≤ 8 * x := le_trans (Nat.pow_le_pow_left hL_le 2)
      (le_trans (sq_add_two_le_eight_mul_two_pow _) (Nat.mul_le_mul_left 8 (Nat.pow_log_le_self 2 (by linarith))))
    have hz2 : z ^ 2 ≤ x := by simpa [sq] using Nat.sqrt_le x
    have hnat : L * z ≤ 3 * x := by
      by_contra hgt; push Not at hgt
      have hsq : (L * z) ^ 2 ≤ 8 * x ^ 2 := by
        calc (L * z) ^ 2 = L ^ 2 * z ^ 2 := by ring
          _ ≤ (8 * x) * x := Nat.mul_le_mul hL2 hz2
          _ = 8 * x ^ 2 := by ring
      nlinarith
    exact_mod_cast hnat
  linarith [mul_le_mul_of_nonneg_left hsum_tail (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (x : ℝ)),
    mul_le_mul_of_nonneg_left (theta_midPrimes_le k x) (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (L : ℝ)),
    mul_le_mul_of_nonneg_left hLz (by positivity : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ))]

private lemma cov_pair_bound (k x p q : ℕ) (hp : p ∈ midPrimes k x) (hq : q ∈ midPrimes k x) :
    let K : ℝ := ((k + 1 : ℕ) : ℝ)
    ∑ n ∈ Finset.range x, (hitInd k p n - K / (p : ℝ)) * (hitInd k q n - K / (q : ℝ)) ≤
      (if p = q then (x : ℝ) * (K / (p : ℝ)) + 3 * K else 0) + 3 * K ^ 2 := by
  intro K
  have hpp : p.Prime := (mem_midPrimes_iff.mp hp).1; have hkp : k < p := (mem_midPrimes_iff.mp hp).2.1
  have hqp : q.Prime := (mem_midPrimes_iff.mp hq).1; have hkq : k < q := (mem_midPrimes_iff.mp hq).2.1
  have hsum_hit : ∀ r : ℕ, r.Prime →
      (x : ℝ) * (K / (r : ℝ)) - K ≤ ∑ n ∈ Finset.range x, hitInd k r n ∧
      ∑ n ∈ Finset.range x, hitInd k r n ≤ (x : ℝ) * (K / (r : ℝ)) + K := by
    intro r hr
    have hswap : ∑ n ∈ Finset.range x, hitInd k r n =
        ∑ i ∈ Finset.range (k + 1), (((Finset.range x).filter (fun n => r ∣ n + i)).card : ℝ) := by
      unfold hitInd; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one])
    rw [hswap]
    exact ⟨le_trans (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [K]; ring))
        (Finset.sum_le_sum (fun i _ => (congr_count_real_bounds r x i hr.pos).1)),
      le_trans (Finset.sum_le_sum (fun i _ => (congr_count_real_bounds r x i hr.pos).2))
        (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [K]; ring))⟩
  have hexpand : ∑ n ∈ Finset.range x, (hitInd k p n - K / (p : ℝ)) * (hitInd k q n - K / (q : ℝ)) =
      (∑ n ∈ Finset.range x, hitInd k p n * hitInd k q n) -
        (K / (q : ℝ)) * (∑ n ∈ Finset.range x, hitInd k p n) -
        (K / (p : ℝ)) * (∑ n ∈ Finset.range x, hitInd k q n) + (x : ℝ) * (K / (p : ℝ)) * (K / (q : ℝ)) := by
    rw [Finset.sum_congr rfl (fun n _ => by ring : ∀ n ∈ Finset.range x,
      (hitInd k p n - K / (p : ℝ)) * (hitInd k q n - K / (q : ℝ)) =
      hitInd k p n * hitInd k q n - (K / (q : ℝ)) * hitInd k p n -
      (K / (p : ℝ)) * hitInd k q n + (K / (p : ℝ)) * (K / (q : ℝ))),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hexpand]
  obtain ⟨hp_lo, hp_hi⟩ := hsum_hit p hpp; obtain ⟨hq_lo, hq_hi⟩ := hsum_hit q hqp
  have hkp1 : K / (p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hpp.pos)).mpr (by dsimp only [K]; exact_mod_cast hkp)
  have hkq1 : K / (q : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hqp.pos)).mpr (by dsimp only [K]; exact_mod_cast hkq)
  have hK1 : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast Nat.succ_pos k
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]
    have hsq : ∑ n ∈ Finset.range x, hitInd k p n * hitInd k p n = ∑ n ∈ Finset.range x, hitInd k p n :=
      Finset.sum_congr rfl (fun n _ => by rw [hitInd_unique_mul hpp hkp]; split_ifs <;> ring)
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_left hp_lo (by positivity : 0 ≤ K / (p : ℝ)),
      mul_le_mul_of_nonneg_right hkp1 (by positivity : 0 ≤ K),
      show (0 : ℝ) ≤ (x : ℝ) * (K / (p : ℝ)) * (K / (p : ℝ)) by positivity,
      show (0 : ℝ) ≤ 3 * K ^ 2 by positivity]
  · simp only [hpq, ↓reduceIte, zero_add]
    have hexp : ∀ n ∈ Finset.range x, hitInd k p n * hitInd k q n =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), if p ∣ n + i ∧ q ∣ n + j then (1 : ℝ) else 0 := fun n _ => by
      unfold hitInd; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; by_cases h1 : p ∣ n + i <;> by_cases h2 : q ∣ n + j <;> simp [h1, h2]
    have hprod_sum : ∑ n ∈ Finset.range x, hitInd k p n * hitInd k q n ≤
        (x : ℝ) * (K / (p : ℝ)) * (K / (q : ℝ)) + K ^ 2 := by
      have hswap : ∑ n ∈ Finset.range x, hitInd k p n * hitInd k q n =
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (((Finset.range x).filter (fun n => p ∣ n + i ∧ q ∣ n + j)).card : ℝ) := by
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one])
      rw [hswap]
      calc _ ≤ ∑ _i ∈ Finset.range (k + 1), ∑ _j ∈ Finset.range (k + 1), ((x : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => crt_congr_count_le p q x i j hpp hqp hpq))
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, K]; ring
    have h1 := mul_le_mul_of_nonneg_left hp_lo (by positivity : 0 ≤ K / (q : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hq_lo (by positivity : 0 ≤ K / (p : ℝ))
    nlinarith [mul_le_mul_of_nonneg_right hkp1 (by positivity : 0 ≤ K), mul_le_mul_of_nonneg_right hkq1 (by positivity : 0 ≤ K)]

private lemma turan_kubilius_second_moment (k x : ℕ) (hx : max (k ^ 2) 16 ≤ x) :
    ∑ n ∈ Finset.range x, (Xsum k x n - Mmean k x) ^ 2 ≤
      (x : ℝ) * ((1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ 2 +
        7 * ((k + 1 : ℕ) : ℝ) * Real.log (x : ℝ) + 12 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  set z : ℕ := Nat.sqrt x; set K : ℝ := ((k + 1 : ℕ) : ℝ)
  have hx16 : 16 ≤ x := le_trans (le_max_right _ 16) hx
  have hz1 : 1 ≤ z := Nat.le_sqrt.mpr (by linarith)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by linarith : 1 < x))
  have hlogz_le : Real.log (z : ℝ) ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
    have h := Real.log_le_log (pow_pos (by exact_mod_cast hz1) 2)
      (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le x) : (z : ℝ) ^ 2 ≤ (x : ℝ))
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hvar_eq : ∑ n ∈ Finset.range x, (Xsum k x n - Mmean k x) ^ 2 =
      ∑ p ∈ midPrimes k x, ∑ q ∈ midPrimes k x, (Real.log (p : ℝ) * Real.log (q : ℝ)) *
        ∑ n ∈ Finset.range x, (hitInd k p n - K / (p : ℝ)) * (hitInd k q n - K / (q : ℝ)) := by
    have hdiff : ∀ n ∈ Finset.range x, (Xsum k x n - Mmean k x) ^ 2 =
        ∑ p ∈ midPrimes k x, ∑ q ∈ midPrimes k x, (Real.log (p : ℝ) * Real.log (q : ℝ)) *
          ((hitInd k p n - K / (p : ℝ)) * (hitInd k q n - K / (q : ℝ))) := fun n _ => by
      have hsub : Xsum k x n - Mmean k x = ∑ p ∈ midPrimes k x, (hitInd k p n - K / (p : ℝ)) * Real.log (p : ℝ) := by
        unfold Xsum Mmean; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsub, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
    rw [Finset.sum_congr rfl hdiff, Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
  rw [hvar_eq]
  have hsum_le : ∑ p ∈ midPrimes k x, ∑ q ∈ midPrimes k x, (Real.log (p : ℝ) * Real.log (q : ℝ)) *
        ∑ n ∈ Finset.range x, (hitInd k p n - K / (p : ℝ)) * (hitInd k q n - K / (q : ℝ)) ≤
      (∑ p ∈ midPrimes k x, (Real.log (p : ℝ)) ^ 2 * ((x : ℝ) * (K / (p : ℝ)) + 3 * K)) +
      3 * K ^ 2 * (∑ p ∈ midPrimes k x, Real.log (p : ℝ)) ^ 2 := by
    calc _ ≤ ∑ p ∈ midPrimes k x, ∑ q ∈ midPrimes k x, (Real.log (p : ℝ) * Real.log (q : ℝ)) *
          ((if p = q then (x : ℝ) * (K / (p : ℝ)) + 3 * K else 0) + 3 * K ^ 2) :=
        Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun q hq =>
          mul_le_mul_of_nonneg_left (cov_pair_bound k x p q hp hq)
            (mul_nonneg (Real.log_nonneg (by exact_mod_cast (mem_midPrimes_iff.mp hp).1.one_le))
              (Real.log_nonneg (by exact_mod_cast (mem_midPrimes_iff.mp hq).1.one_le)))))
      _ = _ := by
        have hdist : ∀ p ∈ midPrimes k x, ∑ q ∈ midPrimes k x, (Real.log (p : ℝ) * Real.log (q : ℝ)) *
              ((if p = q then (x : ℝ) * (K / (p : ℝ)) + 3 * K else 0) + 3 * K ^ 2) =
            (Real.log (p : ℝ)) ^ 2 * ((x : ℝ) * (K / (p : ℝ)) + 3 * K) +
              (3 * K ^ 2 * Real.log (p : ℝ)) * ∑ q ∈ midPrimes k x, Real.log (q : ℝ) := fun p hp => by
          rw [Finset.sum_congr rfl (fun q _ => by by_cases heq : p = q <;> simp [heq] <;> ring :
            ∀ q ∈ midPrimes k x, (Real.log (p : ℝ) * Real.log (q : ℝ)) *
              ((if p = q then (x : ℝ) * (K / (p : ℝ)) + 3 * K else 0) + 3 * K ^ 2) =
            (if p = q then (Real.log (p : ℝ)) ^ 2 * ((x : ℝ) * (K / (p : ℝ)) + 3 * K) else 0) +
              (3 * K ^ 2 * Real.log (p : ℝ)) * Real.log (q : ℝ)),
            Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; exact (Finset.sum_eq_single p (fun _ _ hqp => by simp [Ne.symm hqp]) (fun h => absurd hp h)).trans (by simp)
        rw [Finset.sum_congr rfl hdist, Finset.sum_add_distrib]; congr 1
        rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
  have hlogp_le : ∀ p ∈ midPrimes k x, Real.log (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) := fun p hp =>
    le_trans (Real.log_le_log (by exact_mod_cast (mem_midPrimes_iff.mp hp).1.pos) (by exact_mod_cast (mem_midPrimes_iff.mp hp).2.2)) hlogz_le
  have hpart1 : ∑ p ∈ midPrimes k x, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
      (1 / 4 : ℝ) * (Real.log (x : ℝ)) ^ 2 + Real.log (x : ℝ) := by
    calc _ ≤ ∑ p ∈ midPrimes k x, ((1 / 2 : ℝ) * Real.log (x : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum (fun p hp => by
            rw [show (Real.log (p : ℝ)) ^ 2 / (p : ℝ) = Real.log (p : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_right (hlogp_le p hp)
              (div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_midPrimes_iff.mp hp).1.one_le)) (Nat.cast_nonneg p)))
      _ = ((1 / 2 : ℝ) * Real.log (x : ℝ)) * (∑ p ∈ midPrimes k x, Real.log (p : ℝ) / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 / 2 : ℝ) * Real.log (x : ℝ)) * ((1 / 2 : ℝ) * Real.log (x : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (mertens_midPrimes_le (by linarith)) (by positivity)
      _ = _ := by ring
  have hpart2 : ∑ p ∈ midPrimes k x, (Real.log (p : ℝ)) ^ 2 ≤ (x : ℝ) * Real.log (x : ℝ) := by
    have hz_le_x : (z : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.sqrt_le_self x
    calc _ ≤ ∑ p ∈ midPrimes k x, ((1 / 2 : ℝ) * Real.log (x : ℝ)) * Real.log (p : ℝ) :=
          Finset.sum_le_sum (fun p hp => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hlogp_le p hp)
              (Real.log_nonneg (by exact_mod_cast (mem_midPrimes_iff.mp hp).1.one_le)))
      _ = ((1 / 2 : ℝ) * Real.log (x : ℝ)) * (∑ p ∈ midPrimes k x, Real.log (p : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 / 2 : ℝ) * Real.log (x : ℝ)) * (2 * (z : ℝ)) := mul_le_mul_of_nonneg_left (theta_midPrimes_le k x) (by positivity)
      _ ≤ _ := by nlinarith
  have hdiag_split : ∑ p ∈ midPrimes k x, (Real.log (p : ℝ)) ^ 2 * ((x : ℝ) * (K / (p : ℝ)) + 3 * K) =
      ((x : ℝ) * K) * (∑ p ∈ midPrimes k x, (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) +
      (3 * K) * (∑ p ∈ midPrimes k x, (Real.log (p : ℝ)) ^ 2) := by
    rw [Finset.sum_congr rfl (fun p _ => by ring : ∀ p ∈ midPrimes k x,
      (Real.log (p : ℝ)) ^ 2 * ((x : ℝ) * (K / (p : ℝ)) + 3 * K) =
      ((x : ℝ) * K) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) + (3 * K) * (Real.log (p : ℝ)) ^ 2),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have htheta0 : 0 ≤ ∑ p ∈ midPrimes k x, Real.log (p : ℝ) :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (mem_midPrimes_iff.mp hp).1.one_le))
  have hz2 : (z : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le x)
  have h3 : (∑ p ∈ midPrimes k x, Real.log (p : ℝ)) ^ 2 ≤ 4 * (x : ℝ) := by nlinarith [theta_midPrimes_le k x]
  linarith [mul_le_mul_of_nonneg_left hpart1 (by positivity : (0 : ℝ) ≤ (x : ℝ) * K),
    mul_le_mul_of_nonneg_left hpart2 (by positivity : (0 : ℝ) ≤ 3 * K),
    mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 3 * K ^ 2),
    show (0 : ℝ) ≤ (x : ℝ) * K * Real.log (x : ℝ) by positivity]

private lemma bad_factor_decomp {k x n : ℕ} (hn1 : 1 ≤ n) (hnx : n < x)
    (hbad : n ∉ Erdos1201Set (1 / 2 : ℝ) k) :
    Real.log ((∏ i ∈ Finset.range (k + 1), (n + i) : ℕ) : ℝ) ≤
      Real.log (((k + 1) ! : ℕ) : ℝ) + ((primesLE k).card : ℝ) * Real.log ((x + k : ℕ) : ℝ) +
        Xsum k x n + Spow k x n := by
  set P : ℕ := ∏ i ∈ Finset.range (k + 1), (n + i) with hP_def
  have hP_pos : 0 < P := Finset.prod_pos (fun _ _ => by linarith)
  have hall_le_z : ∀ p ∈ P.primeFactors, p ≤ Nat.sqrt x := by
    intro p hp; have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_contra hgt; push Not at hgt; apply hbad
    change ((sSup {q : ℕ | q.Prime ∧ q ∣ P} : ℕ) : ℝ) > (n : ℝ) ^ (1 - (1 / 2 : ℝ))
    have hp_le_sup : p ≤ sSup {q : ℕ | q.Prime ∧ q ∣ P} :=
      le_csSup ⟨P, fun _ hq => Nat.le_of_dvd hP_pos hq.2⟩ ⟨hprime, Nat.dvd_of_mem_primeFactors hp⟩
    have hsq : x < p ^ 2 := lt_of_lt_of_le (by simpa [sq] using Nat.lt_succ_sqrt x) (Nat.pow_le_pow_left hgt 2)
    rw [show (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    have hsqrt_lt : Real.sqrt (n : ℝ) < (p : ℝ) :=
      (Real.sqrt_lt' (by exact_mod_cast hprime.pos)).mpr (by exact_mod_cast lt_trans hnx hsq)
    linarith [show (p : ℝ) ≤ ((sSup {q : ℕ | q.Prime ∧ q ∣ P} : ℕ) : ℝ) by exact_mod_cast hp_le_sup]
  have hsub_union : P.primeFactors ⊆ primesLE k ∪ midPrimes k x := fun p hp => by
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hpk : p ≤ k
    · exact Finset.mem_union_left _ (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hpk, hprime⟩)
    · push Not at hpk; exact Finset.mem_union_right _ (mem_midPrimes_iff.mpr ⟨hprime, hpk, hall_le_z p hp⟩)
  have hdisj : Disjoint (primesLE k) (midPrimes k x) := Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)
  have hlogP : Real.log (P : ℝ) ≤
      (∑ p ∈ primesLE k, ((P.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ midPrimes k x, ((P.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    rw [log_nat_eq_sum_factorization (ne_of_gt hP_pos), ← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun p hp _ => ?_)
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp h1).2.one_le))
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (mem_midPrimes_iff.mp h2).1.one_le))
  have hmid : ∑ p ∈ midPrimes k x, ((P.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Xsum k x n + Spow k x n := by
    unfold Xsum Spow; rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro p hp
    have hprime : p.Prime := (mem_midPrimes_iff.mp hp).1; have hkp : k < p := (mem_midPrimes_iff.mp hp).2.1
    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    rw [hitInd_unique_mul hprime hkp, ← hP_def]
    by_cases hdvd : p ∣ P
    · simp only [hdvd, ↓reduceIte, one_mul]
      obtain ⟨i₀, hi₀, hdvd₀⟩ := prime_dvd_finset_prod hprime _ _ (hP_def ▸ hdvd)
      have honly : P.factorization p = (n + i₀).factorization p := by
        rw [hP_def, factorization_prod_apply _ _ (fun _ _ => by linarith) p]
        exact Finset.sum_eq_single i₀ (fun i hi hne => Nat.factorization_eq_zero_of_not_dvd
          (fun hdi => hne (dvd_unique_in_range hkp hi hi₀ hdvd₀ hdi))) (fun hni => absurd hi₀ hni)
      set v : ℕ := (n + i₀).factorization p
      have hv1 : 1 ≤ v := (hprime.dvd_iff_one_le_factorization (by linarith)).mp hdvd₀
      have hvL : v - 1 ≤ Nat.log 2 (x + k) := by
        have h2v : 2 ^ v ≤ x + k := by
          linarith [Nat.pow_le_pow_left hprime.two_le v, Nat.le_of_dvd (by linarith : 0 < n + i₀) (Nat.ordProj_dvd (n + i₀) p),
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)]
        have hlt : v < Nat.log 2 (x + k) + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp
          (lt_of_le_of_lt h2v (Nat.lt_pow_succ_log_self (by norm_num) (x + k)))
        linarith [Nat.sub_add_cancel hv1]
      have hpow_single : ((v - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ∑ j ∈ Finset.range (Nat.log 2 (x + k)), if p ^ (j + 2) ∣ n + i₀ then Real.log (p : ℝ) else 0 := by
        calc _ = ∑ _j ∈ Finset.range (v - 1), Real.log (p : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = ∑ j ∈ Finset.range (v - 1), if p ^ (j + 2) ∣ n + i₀ then Real.log (p : ℝ) else 0 :=
              Finset.sum_congr rfl (fun j hj => by
                have hd : p ^ (j + 2) ∣ n + i₀ := dvd_trans (Nat.pow_dvd_pow p (by linarith [Finset.mem_range.mp hj, Nat.sub_add_cancel hv1])) (Nat.ordProj_dvd (n + i₀) p)
                simp [hd])
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hvL) (fun _ _ _ => by split_ifs <;> linarith)
      have hpow_all : ∑ j ∈ Finset.range (Nat.log 2 (x + k)), (if p ^ (j + 2) ∣ n + i₀ then Real.log (p : ℝ) else 0) ≤
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (Nat.log 2 (x + k)), if p ^ (j + 2) ∣ n + i then Real.log (p : ℝ) else 0 :=
        Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (Nat.log 2 (x + k)), if p ^ (j + 2) ∣ n + i then Real.log (p : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> linarith)) hi₀
      have hv_cast : (v : ℝ) = 1 + ((v - 1 : ℕ) : ℝ) := by
        have h : (v : ℝ) = ((v - 1 + 1 : ℕ) : ℝ) := by rw [Nat.sub_add_cancel hv1]
        push_cast at h; linarith
      rw [honly, hv_cast]; linarith
    · simp only [hdvd, ↓reduceIte, zero_mul, zero_add, Nat.factorization_eq_zero_of_not_dvd hdvd, Nat.cast_zero]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> linarith))
  linarith [small_primes_log_bound k x n hn1 hnx]

private lemma exists_good_k {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 25 / (4 * ((k + 1 : ℕ) : ℝ)) < η / 4 ∧ ((primesLE k).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 10 := by
  have hev := Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at hev; rcases hev with ⟨A, hA⟩
  obtain ⟨K0, hK0⟩ := exists_nat_gt (max (max A (25 / η)) (Real.exp (10 * (Real.log 4 + 1)) + 2))
  refine ⟨K0, ?_, ?_⟩
  · have hmul : 25 < (K0 : ℝ) * η := (div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_trans (le_max_right A _) (le_max_left _ _)) hK0)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; push_cast; nlinarith
  · rw [Nat.primesLE_card_eq_primeCounting]
    have hlogK_gt : 10 * (Real.log 4 + 1) < Real.log (K0 : ℝ) := by
      rw [← Real.log_exp (10 * (Real.log 4 + 1))]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith [lt_of_le_of_lt (le_max_right _ _) hK0])
    have hlogK_pos : 0 < Real.log (K0 : ℝ) := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hpi := hA (K0 : ℝ) (le_of_lt (lt_of_le_of_lt (le_trans (le_max_left A _) (le_max_left _ _)) hK0))
    rw [Nat.floor_natCast] at hpi
    have hfrac : (Real.log 4 + 1) * (K0 : ℝ) / Real.log (K0 : ℝ) ≤ (K0 : ℝ) / 10 := by
      rw [div_le_div_iff₀ hlogK_pos (by norm_num : (0 : ℝ) < 10)]; nlinarith [Nat.cast_nonneg (α := ℝ) K0]
    have hle1 : (K0 : ℝ) / 10 ≤ ((K0 + 1 : ℕ) : ℝ) / 10 := by push_cast; linarith
    linarith

private lemma chebyshev_var_bound {η K L : ℝ} (hK : 1 ≤ K) (hL : 2 < L)
    (hk_var : 25 / (4 * K) < η / 4) (h4200 : 4200 < η * L) :
    (1 / 4 : ℝ) * K * L ^ 2 + 7 * K * L + 12 * K ^ 2 ≤ (η / 3) * ((1 / 5 : ℝ) * K * L) ^ 2 := by
  have h25 : 25 < η * K := by linarith [(div_lt_div_iff₀ (by positivity : 0 < 4 * K) (by norm_num : (0 : ℝ) < 4)).mp hk_var]
  have ht1 : (1 / 4 : ℝ) * K * L ^ 2 ≤ (η / 4) * ((1 / 5 : ℝ) * K * L) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (le_of_lt h25) (by positivity : 0 ≤ (1 / 100 : ℝ) * K * L ^ 2)]
  have ht2c : 14 * K ^ 2 * L ≤ (η / 12) * ((1 / 5 : ℝ) * K * L) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (le_of_lt h4200) (by positivity : 0 ≤ (1 / 300 : ℝ) * K ^ 2 * L)]
  nlinarith [show 0 ≤ K * L by positivity]

open scoped Classical in
private lemma eventually_density_ge (η : ℝ) (hη : 0 < η) (k : ℕ)
    (hk_var : 25 / (4 * ((k + 1 : ℕ) : ℝ)) < η / 4)
    (hk_pi : ((primesLE k).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 10) :
    ∀ᶠ x : ℕ in atTop, 1 - η ≤ (Nat.count (· ∈ Erdos1201Set (1 / 2 : ℝ) k) x : ℝ) / (x : ℝ) := by
  set δ : ℝ := min (η / 4) (1 / 4); have hδ_pos : 0 < δ := by positivity
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK_def
  have hK1 : (1 : ℝ) ≤ K := by rw [hK_def]; exact_mod_cast Nat.succ_pos k
  set Tcut : ℕ := max 1 ⌈60 / η⌉₊; have hTcut1 : 1 ≤ Tcut := le_max_left _ _
  have hTcut_ge : 60 / η ≤ (Tcut : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈60 / η⌉₊)
  set Ck : ℝ := Real.log (((k + 1) ! : ℕ) : ℝ) + K * (Real.log (1 / δ) + 3)
  set B_exp : ℝ := max 2 (max (60 * ((Tcut : ℝ) * Real.log (Tcut : ℝ) + 6) / η) (max (4200 / η) (10 * Ck / K)))
  obtain ⟨X0, hX0⟩ := exists_nat_gt (max (12 / η) (Real.exp B_exp))
  rw [Filter.eventually_atTop]; refine ⟨max X0 (max (k ^ 2) 16), ?_⟩
  intro x hx_ge
  have hx_k2_16 : max (k ^ 2) 16 ≤ x := le_trans (le_max_right _ _) hx_ge
  have hx_16 : 16 ≤ x := le_trans (le_max_right _ 16) hx_k2_16
  have hx_k : k ≤ x := le_trans (Nat.le_self_pow (by norm_num) k) (le_trans (le_max_left _ 16) hx_k2_16)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by linarith : 0 < x)
  have hx_big : max (12 / η) (Real.exp B_exp) < (x : ℝ) := lt_of_lt_of_le hX0 (by exact_mod_cast le_trans (le_max_left _ _) hx_ge)
  have hx_eta : 12 < η * (x : ℝ) := by linarith [(div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_max_left _ _) hx_big)]
  have hlogx_gt : B_exp < Real.log (x : ℝ) := by
    rw [← Real.log_exp B_exp]; exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) hx_big)
  have hlogx_gt2 : 2 < Real.log (x : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogx_gt
  have hCpow : 60 * ((Tcut : ℝ) * Real.log (Tcut : ℝ) + 6) < η * Real.log (x : ℝ) := by
    linarith [(div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlogx_gt)]
  have h4200 : 4200 < η * Real.log (x : ℝ) := by
    linarith [(div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlogx_gt)]
  have hCk_le : Ck ≤ (1 / 10 : ℝ) * K * Real.log (x : ℝ) := by
    linarith [(div_lt_iff₀ (by linarith : 0 < K)).mp (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlogx_gt)]
  set N0 : ℕ := max 1 ⌈δ * (x : ℝ)⌉₊
  let bad : Finset ℕ := (Finset.range x).filter (fun n => n ∉ Erdos1201Set (1 / 2 : ℝ) k)
  let badPow : Finset ℕ := (Finset.range x).filter (fun n => (1 / 10 : ℝ) * K * Real.log (x : ℝ) ≤ Spow k x n)
  let badX : Finset ℕ := (Finset.range x).filter (fun n => (1 / 5 : ℝ) * K * Real.log (x : ℝ) ≤ Xsum k x n - Mmean k x)
  have hM_up : Mmean k x ≤ K * ((1 / 2 : ℝ) * Real.log (x : ℝ) + 2) := by
    unfold Mmean
    rw [show ∑ p ∈ midPrimes k x, (K / (p : ℝ)) * Real.log (p : ℝ) = K * ∑ p ∈ midPrimes k x, Real.log (p : ℝ) / (p : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
    exact mul_le_mul_of_nonneg_left (mertens_midPrimes_le (by linarith)) (by linarith)
  have hbad_sub : bad ⊆ Finset.range N0 ∪ badPow ∪ badX := by
    intro n hn; have hnx : n < x := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hnot : n ∉ Erdos1201Set (1 / 2 : ℝ) k := (Finset.mem_filter.mp hn).2
    by_cases hn_lt : n < N0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hn_lt))
    · push Not at hn_lt
      by_cases hpow : (1 / 10 : ℝ) * K * Real.log (x : ℝ) ≤ Spow k x n
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnx, hpow⟩))
      · push Not at hpow
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnx, ?_⟩)
        have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn_lt
        have hn_ge_dx : δ * (x : ℝ) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 1 _) hn_lt)
        have hP_ge : (δ * (x : ℝ)) ^ (k + 1) ≤ ((∏ i ∈ Finset.range (k + 1), (n + i) : ℕ) : ℝ) := by
          have h1 : n ^ (k + 1) ≤ ∏ i ∈ Finset.range (k + 1), (n + i) := by
            calc n ^ (k + 1) = ∏ _i ∈ Finset.range (k + 1), n := by simp
              _ ≤ ∏ i ∈ Finset.range (k + 1), (n + i) := Finset.prod_le_prod (fun _ _ => Nat.le_add_right n _)
          exact le_trans (pow_le_pow_left₀ (by positivity) hn_ge_dx (k + 1)) (by exact_mod_cast h1)
        have hlogP_ge : K * (Real.log (x : ℝ) - Real.log (1 / δ)) ≤ Real.log ((∏ i ∈ Finset.range (k + 1), (n + i) : ℕ) : ℝ) := by
          have h := Real.log_le_log (pow_pos (mul_pos hδ_pos hx_pos) (k + 1)) hP_ge
          rw [Real.log_pow, Real.log_mul (ne_of_gt hδ_pos) (ne_of_gt hx_pos),
            show Real.log δ = -Real.log (1 / δ) by rw [one_div, Real.log_inv, neg_neg]] at h; rw [hK_def]; linarith
        have hlog_xk : Real.log ((x + k : ℕ) : ℝ) ≤ Real.log (x : ℝ) + 1 := by
          have h := Real.log_le_log (by positivity : (0 : ℝ) < ((x + k : ℕ) : ℝ))
            (by exact_mod_cast (by linarith : x + k ≤ 2 * x) : ((x + k : ℕ) : ℝ) ≤ 2 * (x : ℝ))
          rw [Real.log_mul (by norm_num) (ne_of_gt hx_pos)] at h; linarith [log_two_lt_one]
        have hpi_term : ((primesLE k).card : ℝ) * Real.log ((x + k : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * K * Real.log (x : ℝ) + K := by
          linarith [mul_le_mul_of_nonneg_right hk_pi (Real.log_nonneg (show (1 : ℝ) ≤ ((x + k : ℕ) : ℝ) by exact_mod_cast (by linarith : 1 ≤ x + k))),
            mul_le_mul_of_nonneg_left hlog_xk (by positivity : 0 ≤ K / 10)]
        linarith [bad_factor_decomp hn1 hnx hnot]
  have hN0_bound : (N0 : ℝ) ≤ (η / 3) * (x : ℝ) := by
    have hceil_le : (⌈δ * (x : ℝ)⌉₊ : ℝ) ≤ δ * (x : ℝ) + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hdx : δ * (x : ℝ) ≤ (η / 4) * (x : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hx_pos)
    exact le_trans (by simp [N0] : (N0 : ℝ) ≤ max (1 : ℝ) (⌈δ * (x : ℝ)⌉₊ : ℝ)) (max_le (by linarith) (by linarith))
  have hPow_bound : (badPow.card : ℝ) ≤ (η / 3) * (x : ℝ) := by
    set R : ℝ := (1 / 10 : ℝ) * K * Real.log (x : ℝ)
    have hmarkov : (badPow.card : ℝ) * R ≤ ∑ n ∈ Finset.range x, Spow k x n := by
      calc _ = ∑ _n ∈ badPow, R := by simp
        _ ≤ ∑ n ∈ badPow, Spow k x n := Finset.sum_le_sum (fun n hn => (Finset.mem_filter.mp hn).2)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
            Finset.sum_nonneg (fun p hp => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
              split_ifs; exact Real.log_nonneg (by exact_mod_cast (mem_midPrimes_iff.mp hp).1.one_le); exact le_rfl))))
    have havg : ∑ n ∈ Finset.range x, Spow k x n ≤
        K * (x : ℝ) * ((Tcut : ℝ) * Real.log (Tcut : ℝ) + Real.log (x : ℝ) / (Tcut : ℝ) + 6) :=
      pow_avg_bound k x Tcut (max_le hx_k hx_16) hTcut1
    have hinv_T : Real.log (x : ℝ) / (Tcut : ℝ) ≤ (η / 60) * Real.log (x : ℝ) := by
      have h1 : 1 / (Tcut : ℝ) ≤ η / 60 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hTcut1) (by norm_num : (0 : ℝ) < 60)]; linarith [(div_le_iff₀ hη).mp hTcut_ge]
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log (x : ℝ))
      rwa [one_div_mul_eq_div] at h2
    have hmul : (badPow.card : ℝ) * R ≤ ((η / 3) * (x : ℝ)) * R := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : (Tcut : ℝ) * Real.log (Tcut : ℝ) + Real.log (x : ℝ) / (Tcut : ℝ) + 6 ≤ (η / 30) * Real.log (x : ℝ)) (by positivity : 0 ≤ K * (x : ℝ))
      have hR : ((η / 3) * (x : ℝ)) * R = K * (x : ℝ) * ((η / 30) * Real.log (x : ℝ)) := by simp only [R]; ring
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hX_bound : (badX.card : ℝ) ≤ (η / 3) * (x : ℝ) := by
    set T : ℝ := (1 / 5 : ℝ) * K * Real.log (x : ℝ) with hT_def
    have hmarkov : (badX.card : ℝ) * T ^ 2 ≤ ∑ n ∈ Finset.range x, (Xsum k x n - Mmean k x) ^ 2 := by
      calc _ = ∑ _n ∈ badX, T ^ 2 := by simp
        _ ≤ ∑ n ∈ badX, (Xsum k x n - Mmean k x) ^ 2 := Finset.sum_le_sum (fun n hn => by
            nlinarith [(Finset.mem_filter.mp hn).2, show 0 ≤ T by positivity])
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hvar := turan_kubilius_second_moment k x hx_k2_16
    have hv2 := chebyshev_var_bound hK1 hlogx_gt2 hk_var h4200; rw [← hT_def] at hv2
    exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left hv2 (le_of_lt hx_pos)] :
      (badX.card : ℝ) * T ^ 2 ≤ ((η / 3) * (x : ℝ)) * T ^ 2) (by positivity)
  have hbad_card : (bad.card : ℝ) ≤ η * (x : ℝ) := by
    have h1 : bad.card ≤ N0 + badPow.card + badX.card :=
      le_trans (Finset.card_le_card hbad_sub) (le_trans (Finset.card_union_le _ _) (by
        linarith [Finset.card_union_le (Finset.range N0) badPow, Finset.card_range N0]))
    linarith [show (bad.card : ℝ) ≤ (N0 : ℝ) + (badPow.card : ℝ) + (badX.card : ℝ) by exact_mod_cast h1]
  have hcount_add : Nat.count (· ∈ Erdos1201Set (1 / 2 : ℝ) k) x + bad.card = x := by
    rw [Nat.count_eq_card_filter_range]
    have hdisj : Disjoint ((Finset.range x).filter (fun n => n ∈ Erdos1201Set (1 / 2 : ℝ) k)) bad :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
    have hu : (Finset.range x).filter (fun n => n ∈ Erdos1201Set (1 / 2 : ℝ) k) ∪ bad = Finset.range x := by
      ext n; simp only [bad, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_range]
  have hcount_r : (Nat.count (· ∈ Erdos1201Set (1 / 2 : ℝ) k) x : ℝ) + (bad.card : ℝ) = (x : ℝ) := by exact_mod_cast hcount_add
  rw [le_div_iff₀ hx_pos]; linarith

end Helpers

open scoped Classical in
/--
Erdős wrote he could prove this for $\epsilon=1/2$.
-/
theorem erdos_1201.variants.epsilon_half :
    ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((count (· ∈ Erdos1201Set (1 / 2 : ℝ) k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) := by
  intro η hη
  induction η with
  | bot => exact absurd hη (not_lt_of_ge bot_le)
  | top => refine ⟨0, ?_⟩; rw [ge_iff_le, EReal.sub_top]; exact bot_le
  | coe r =>
    have hr : 0 < r := EReal.coe_pos.mp hη
    obtain ⟨k, hk_var, hk_pi⟩ := exists_good_k hr
    refine ⟨k, ?_⟩
    rw [ge_iff_le, show (1 - (r : EReal)) = (((1 - r : ℝ) : EReal)) by rw [EReal.coe_sub, EReal.coe_one]]
    exact Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop (fun _ => le_top))
      ((eventually_density_ge r hr k hk_var hk_pi).mono (fun _ hx => EReal.coe_le_coe_iff.mpr hx))

end Erdos1201
