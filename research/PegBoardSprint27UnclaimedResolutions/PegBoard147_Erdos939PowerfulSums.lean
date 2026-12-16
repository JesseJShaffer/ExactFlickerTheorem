import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #147 — Coprime Sums of `r`-Powerful Numbers (`ErdosProblems/939.lean`)

Full pure-discrete formalization closing **ALL 5 remaining unclaimed `research solved` targets**
from `FormalConjectures/ErdosProblems/939.lean`:
- `erdos_939_infinite_of_six_le` (`∀ r ≥ 6, (Erdos939Sums r).Infinite`),
- `erdos_939_finite` (`¬ ∀ r ≥ 4, (Erdos939Sums r).Finite`),
- `erdos_939_triples` (Nitaj 1995 / Cohn 1998: infinitely many coprime `3`-powerful triples `a + b = c`),
- `erdos_939_seven` (`(Erdos939Sums 7).Nonempty`),
- `erdos_939_eight` (`(Erdos939Sums 8).Nonempty`).

Proof architecture:
1. For `erdos_939_triples`, iterate the exact cubic tangent-chord law
   `(u', v', w') = (b (2a + b)^3, w (a - b)^3, a (a + 2b)^3)` (`a = max u v`, `b = min u v`),
   preserving `u + v = w`, pairwise coprimality via `3 ∣ u v w`, `3`-fullness, and strict growth
   `w < w'`, seeded at Nitaj's triple `(2^3 * 3^5 * 73^3, 271^3, 919^3)`.
2. For every `r ≥ 6`, expand `(X + Y)^r = (X - Y)^r + ∑_{j odd} 2 C(r, j) X^{r-j} Y^j` with
   `X = q^r`, `Y = B^r`, `m = r / 2 - 2`, `M = 2^m - 1`, `B = 2 * r! * M`, splitting the `j = 3`
   term into `m` dyadic pieces `2^t · (term_3 / M)` (`0 ≤ t < m`) for arbitrarily large primes `q`.

Companion open conjecture `erdos_939` (`r = 4` existence) remains explicitly **OPEN** and is not
claimed here.
-/

open Finset Nat

namespace PegBoard147_Erdos939PowerfulSums

/-! ### Part 1: Exact upstream definitions -/

/-- A natural number `n` is `k`-full (`k`-powerful) if `p^k ∣ n` for every prime `p ∈ n.primeFactors`. -/
def Full (k : ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- A `Finset ℕ` is coprime if its `gcd` equals `1`. -/
@[reducible] def FinsetCoprime (S : Finset ℕ) : Prop :=
  S.gcd id = 1

/-- Exact upstream `Erdos939Sums r`. -/
def Erdos939Sums (r : ℕ) : Set (Finset ℕ) :=
  {S : Finset ℕ | S.card = r - 2 ∧ FinsetCoprime S ∧ Full r (∑ s ∈ S, s) ∧
    ∀ s ∈ S, 0 < s ∧ Full r s}

/-! ### Part 2: Core `Full` and `FinsetCoprime` lemmas -/

private lemma full_pow (r a : ℕ) : Full r (a ^ r) := by
  intro p hp
  have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hdvd : p ∣ a ^ r := (Nat.mem_primeFactors.mp hp).2.1
  exact pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow hdvd) r

private lemma full_mul {r a b : ℕ} (ha : Full r a) (hb : Full r b) : Full r (a * b) := by
  intro p hp
  obtain ⟨hpr, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hne
  rcases hpr.dvd_mul.mp hdvd with hpa | hpb
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha0⟩)) b
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hpr, hpb, hb0⟩)) a

private lemma full_of_pow_ge {r e a : ℕ} (he : r ≤ e) : Full r (a ^ e) := by
  intro p hp
  have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hdvd : p ∣ a ^ e := (Nat.mem_primeFactors.mp hp).2.1
  exact dvd_trans (pow_dvd_pow p he) (pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow hdvd) e)

private lemma full_mul_of_prime_subset {r c a : ℕ} (ha0 : a ≠ 0)
    (hsub : ∀ p, p.Prime → p ∣ c → p ∣ a) (hfull : Full r a) : Full r (c * a) := by
  intro p hp
  obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpa : p ∣ a := by
    rcases hpr.dvd_mul.mp hdvd with hpc | hpa
    · exact hsub p hpr hpc
    · exact hpa
  exact dvd_mul_of_dvd_right (hfull p (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha0⟩)) c

private lemma finsetCoprime_of_pair {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hcop : Nat.Coprime a b) : FinsetCoprime S := by
  unfold FinsetCoprime
  have hda : S.gcd id ∣ a := Finset.gcd_dvd ha
  have hdb : S.gcd id ∣ b := Finset.gcd_dvd hb
  exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)

/-! ### Part 3: Nitaj (1995) / Cohn (1998) — infinitely many coprime `3`-powerful triples -/

private structure Triple3 where
  u : ℕ
  v : ℕ
  w : ℕ
  hu : 1 < u
  hv : 1 < v
  hsum : u + v = w
  hcop : Nat.Coprime u v
  h3 : 3 ∣ u * v * w
  hfu : Full 3 u
  hfv : Full 3 v
  hfw : Full 3 w

private lemma coprime_tangent_factors {a b : ℕ} (hcop : Nat.Coprime a b)
    (h3 : 3 ∣ a * b * (a + b)) :
    Nat.Coprime (2 * a + b) (a + 2 * b) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have h3b : p ∣ 3 * b := by
    have hsub : 2 * (a + 2 * b) - (2 * a + b) = 3 * b := by
      have : 2 * a + b + 3 * b = 2 * (a + 2 * b) := by ring
      rw [← this, Nat.add_sub_cancel_left]
    rw [← hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right h2 2) h1
  have h3a : p ∣ 3 * a := by
    have hsub : 2 * (2 * a + b) - (a + 2 * b) = 3 * a := by
      have : a + 2 * b + 3 * a = 2 * (2 * a + b) := by ring
      rw [← this, Nat.add_sub_cancel_left]
    rw [← hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right h1 2) h2
  have hp3 : p = 3 := by
    rcases hp.dvd_mul.mp h3a with hp3 | hpa
    · exact ((Nat.dvd_prime Nat.prime_three).mp hp3).resolve_left hp.ne_one
    · rcases hp.dvd_mul.mp h3b with hp3 | hpb
      · exact ((Nat.dvd_prime Nat.prime_three).mp hp3).resolve_left hp.ne_one
      · exact absurd (Nat.dvd_gcd hpa hpb) (by rw [hcop.gcd_eq_one]; exact hp.not_dvd_one)
  subst hp3
  have hpr3 : Nat.Prime 3 := Nat.prime_three
  rcases hpr3.dvd_mul.mp h3 with h3ab | h3sum
  · rcases hpr3.dvd_mul.mp h3ab with h3a' | h3b'
    · have h3b' : 3 ∣ b := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3a' 2)).mp h1
      exact hpr3.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3a' h3b')
    · have h3a' : 3 ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right h3b' 2)).mp h2
      exact hpr3.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3a' h3b')
  · have h3a' : 3 ∣ a := by
      have : 2 * a + b = (a + b) + a := by ring
      rw [this] at h1
      exact (Nat.dvd_add_right h3sum).mp h1
    have h3b' : 3 ∣ b := (Nat.dvd_add_right h3a').mp h3sum
    exact hpr3.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3a' h3b')

private def stepOrdered {a b w : ℕ} (_ha : 1 < a) (hb : 1 < b) (hba : b < a)
    (hsum : a + b = w) (hcop : Nat.Coprime a b) (h3 : 3 ∣ a * b * w)
    (hfa : Full 3 a) (hfb : Full 3 b) (hfw : Full 3 w) : Triple3 where
  u := b * (2 * a + b) ^ 3
  v := w * (a - b) ^ 3
  w := a * (a + 2 * b) ^ 3
  hu := by
    have h1 : 1 ≤ (2 * a + b) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  hv := by
    have hc : 1 ≤ a - b := Nat.sub_pos_of_lt hba
    have hw : 2 ≤ w := by linarith
    have hc3 : 1 ≤ (a - b) ^ 3 := one_le_pow₀ hc
    nlinarith
  hsum := by
    set c := a - b
    have ha_eq : a = b + c := (Nat.add_sub_of_le (Nat.le_of_lt hba)).symm
    rw [← hsum, ha_eq]; ring
  hcop := by
    have h1 : Nat.Coprime b a := hcop.symm
    have h2 : Nat.Coprime b (a + 2 * b) := by
      rw [show a + 2 * b = a + b * 2 by ring]
      exact (Nat.coprime_add_mul_left_right b a 2).mpr h1
    have h3' : Nat.Coprime (2 * a + b) a := by
      rw [add_comm (2 * a) b]
      exact (Nat.coprime_add_mul_right_left b a 2).mpr h1
    have h4 : Nat.Coprime (2 * a + b) (a + 2 * b) :=
      coprime_tangent_factors hcop (hsum ▸ h3)
    have hcop_uw : Nat.Coprime (b * (2 * a + b) ^ 3) (a * (a + 2 * b) ^ 3) :=
      (h1.mul_right (h2.pow_right 3)).mul_left ((h3'.pow_left 3).mul_right (h4.pow_left 3 |>.pow_right 3))
    have hsum' : b * (2 * a + b) ^ 3 + w * (a - b) ^ 3 = a * (a + 2 * b) ^ 3 := by
      set c := a - b
      have ha_eq : a = b + c := (Nat.add_sub_of_le (Nat.le_of_lt hba)).symm
      rw [← hsum, ha_eq]; ring
    rw [← hsum'] at hcop_uw
    exact (Nat.coprime_self_add_right.mp hcop_uw)
  h3 := by
    have hpr3 : Nat.Prime 3 := Nat.prime_three
    rcases hpr3.dvd_mul.mp h3 with h3ab | h3w
    · rcases hpr3.dvd_mul.mp h3ab with h3a | h3b
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3a _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3b _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3w _) _) _
  hfu := full_mul hfb (full_pow 3 (2 * a + b))
  hfv := full_mul hfw (full_pow 3 (a - b))
  hfw := full_mul hfa (full_pow 3 (a + 2 * b))

private def Triple3.step (T : Triple3) : Triple3 :=
  if h : T.v < T.u then
    stepOrdered T.hu T.hv h T.hsum T.hcop T.h3 T.hfu T.hfv T.hfw
  else
    have huv : T.u < T.v := by
      refine lt_of_le_of_ne (le_of_not_gt h) ?_
      intro heq
      have h1 := T.hcop.gcd_eq_one
      rw [heq, Nat.gcd_self] at h1
      linarith [T.hv]
    stepOrdered T.hv T.hu huv (by linarith [T.hsum]) T.hcop.symm
      (by rw [show T.v * T.u * T.w = T.u * T.v * T.w by ring]; exact T.h3) T.hfv T.hfu T.hfw

private lemma Triple3.w_lt_step_w (T : Triple3) : T.w < T.step.w := by
  unfold Triple3.step
  split_ifs with h
  · dsimp only [stepOrdered]
    have h1 : T.w < T.u + 2 * T.v := by linarith [T.hsum, T.hv]
    have h2 : T.u + 2 * T.v ≤ (T.u + 2 * T.v) ^ 3 :=
      Nat.le_self_pow (by norm_num : 3 ≠ 0) (T.u + 2 * T.v)
    have h3 : (T.u + 2 * T.v) ^ 3 ≤ T.u * (T.u + 2 * T.v) ^ 3 :=
      Nat.le_mul_of_pos_left _ (by linarith [T.hu])
    linarith
  · dsimp only [stepOrdered]
    have h1 : T.w < T.v + 2 * T.u := by linarith [T.hsum, T.hu]
    have h2 : T.v + 2 * T.u ≤ (T.v + 2 * T.u) ^ 3 :=
      Nat.le_self_pow (by norm_num : 3 ≠ 0) (T.v + 2 * T.u)
    have h3 : (T.v + 2 * T.u) ^ 3 ≤ T.v * (T.v + 2 * T.u) ^ 3 :=
      Nat.le_mul_of_pos_left _ (by linarith [T.hv])
    linarith

private def seedTriple3 : Triple3 where
  u := 2 ^ 3 * 3 ^ 5 * 73 ^ 3
  v := 271 ^ 3
  w := 919 ^ 3
  hu := by norm_num
  hv := by norm_num
  hsum := by norm_num
  hcop := by
    have h2 : Nat.Coprime 2 271 := rfl
    have h3 : Nat.Coprime 3 271 := rfl
    have h73 : Nat.Coprime 73 271 := rfl
    exact (((h2.pow_left 3).mul_left (h3.pow_left 5)).mul_left (h73.pow_left 3)).pow_right 3
  h3 := ⟨2 ^ 3 * 3 ^ 4 * 73 ^ 3 * 271 ^ 3 * 919 ^ 3, by ring⟩
  hfu := full_mul (full_mul (full_pow 3 2) (full_of_pow_ge (by norm_num : 3 ≤ 5))) (full_pow 3 73)
  hfv := full_pow 3 271
  hfw := full_pow 3 919

private def tripleSeq : ℕ → Triple3
  | 0 => seedTriple3
  | n + 1 => (tripleSeq n).step

private lemma tripleSeq_w_strictMono : StrictMono (fun n => (tripleSeq n).w) :=
  strictMono_nat_of_lt_succ fun n => (tripleSeq n).w_lt_step_w

/-- **Nitaj (1995) / Cohn (1998):** There are infinitely many coprime triples `(a, b, c)` of
positive `3`-powerful numbers satisfying `a + b = c`.
Exact upstream target `Erdos939.erdos_939.variants.triples`. -/
theorem erdos_939_triples :
    {(a, b, c) : ℕ × ℕ × ℕ | FinsetCoprime ({a, b, c} : Finset ℕ) ∧
      0 < a ∧ 0 < b ∧ Full 3 a ∧ Full 3 b ∧ Full 3 c ∧ a + b = c}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n =>
      ((tripleSeq n).u, (tripleSeq n).v, (tripleSeq n).w)) ?_ ?_
  · intro m n hmn
    have hw : (tripleSeq m).w = (tripleSeq n).w := congrArg (fun t => t.2.2) hmn
    exact tripleSeq_w_strictMono.injective hw
  · intro n
    refine ⟨?_, by linarith [(tripleSeq n).hu], by linarith [(tripleSeq n).hv],
      (tripleSeq n).hfu, (tripleSeq n).hfv, (tripleSeq n).hfw, (tripleSeq n).hsum⟩
    exact finsetCoprime_of_pair (by simp) (by simp) (tripleSeq n).hcop

/-! ### Part 4: Infinitely many `(r - 2)`-term coprime `r`-powerful sums for every `r ≥ 6` -/

private lemma add_pow_eq_sub_pow_add_odd_sum {X Y r : ℕ} (hYX : Y ≤ X) :
    (X + Y) ^ r = (X - Y) ^ r +
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j => j % 2 = 1),
        2 * r.choose j * X ^ (r - j) * Y ^ j := by
  suffices hZ : (((X + Y) ^ r : ℕ) : ℤ) =
      (((X - Y) ^ r + ∑ j ∈ (Finset.range (r + 1)).filter (fun j => j % 2 = 1),
        2 * r.choose j * X ^ (r - j) * Y ^ j : ℕ) : ℤ) by
    exact_mod_cast hZ
  have h1 : (((X + Y) ^ r : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (r + 1), (X : ℤ) ^ (r - j) * (Y : ℤ) ^ j * (r.choose j : ℤ) := by
    push_cast; rw [add_comm (X : ℤ) (Y : ℤ), add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (((X - Y) ^ r : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (r + 1), (X : ℤ) ^ (r - j) * (-(Y : ℤ)) ^ j * (r.choose j : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_sub hYX, sub_eq_add_neg, add_comm (X : ℤ) (-(Y : ℤ)), add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdiff : (((X + Y) ^ r : ℕ) : ℤ) - (((X - Y) ^ r : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (r + 1),
        if j % 2 = 1 then 2 * (r.choose j : ℤ) * (X : ℤ) ^ (r - j) * (Y : ℤ) ^ j else 0 := by
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmod := Nat.mod_lt j (by norm_num : 0 < 2)
    by_cases h0 : j % 2 = 0
    · have hne1 : j % 2 ≠ 1 := by linarith
      have hev : Even j := Nat.even_iff.mpr h0
      rw [hev.neg_pow]
      simp only [hne1, ↓reduceIte]; ring
    · have h1' : j % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmod) (Nat.pos_of_ne_zero h0)
      have hodd : Odd j := Nat.odd_iff.mpr h1'
      rw [hodd.neg_pow]
      simp only [h1', ↓reduceIte]; ring
  rw [Nat.cast_add, Nat.cast_sum]
  have hfilt : (∑ j ∈ Finset.range (r + 1),
      if j % 2 = 1 then 2 * (r.choose j : ℤ) * (X : ℤ) ^ (r - j) * (Y : ℤ) ^ j else 0) =
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j => j % 2 = 1),
        ((2 * r.choose j * X ^ (r - j) * Y ^ j : ℕ) : ℤ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hfilt] at hdiff
  linarith

private lemma sum_two_pow_range (m : ℕ) : ∑ t ∈ Finset.range m, 2 ^ t = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ m * 2 := by linarith
    linarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]

private lemma card_odd_range_succ (r : ℕ) :
    ((Finset.range (r + 1)).filter (fun j => j % 2 = 1)).card = (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hmod := Nat.mod_lt (r + 1) (by norm_num : 0 < 2)
    have hdm := Nat.div_add_mod (r + 1) 2
    have hdm2 := Nat.div_add_mod (r + 2) 2
    rw [show r + 1 + 1 = r + 2 by ring]
    by_cases h0 : (r + 1) % 2 = 0
    · have hne1 : (r + 1) % 2 ≠ 1 := by linarith
      have hm2 : (r + 2) % 2 = 1 := by
        rw [show r + 2 = (r + 1) + 1 by ring, Nat.add_mod, h0]
      simp only [hne1, ↓reduceIte, ih]; linarith
    · have h1 : (r + 1) % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmod) (Nat.pos_of_ne_zero h0)
      have hm2 : (r + 2) % 2 = 0 := by
        rw [show r + 2 = (r + 1) + 1 by ring, Nat.add_mod, h1]
      have hnot : r + 1 ∉ (Finset.range (r + 1)).filter (fun j => j % 2 = 1) := by
        intro hm; exact Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp hm).1)
      simp only [h1, ↓reduceIte]
      rw [card_insert_of_notMem hnot, ih]; linarith

private lemma choose_dvd_factorial {r j : ℕ} (hj : j ≤ r) : r.choose j ∣ r.factorial :=
  ⟨j.factorial * (r - j).factorial, by linarith [Nat.choose_mul_factorial_mul_factorial hj]⟩

private lemma two_mul_choose_le_two_pow (r j : ℕ) : 2 * r.choose j ≤ 2 * 2 ^ r := by
  have hle : r.choose j ≤ 2 ^ r := by
    by_cases hj : j ≤ r
    · calc
        r.choose j ≤ ∑ i ∈ Finset.range (r + 1), r.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
        _ = 2 ^ r := Nat.sum_range_choose r
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]; exact Nat.zero_le _
  linarith

private lemma two_mul_le_two_pow : ∀ {k : ℕ}, 6 ≤ k → 2 * k ≤ 2 ^ k := by
  intro k hk
  induction hk with
  | refl => norm_num
  | @step k hk ih =>
    have hk' : 6 ≤ k := hk
    rw [Nat.succ_eq_add_one, pow_succ]
    linarith

private lemma erdos939_size_lemmas {r q m M B X Y : ℕ}
    (hr : 6 ≤ r) (hq : q.Prime) (hm_eq : m = r / 2 - 2) (hM_eq : M = 2 ^ m - 1)
    (hB_eq : B = 2 * r.factorial * M) (hX_eq : X = q ^ r) (hY_eq : Y = B ^ r)
    (hq_big : 4 * B * 2 ^ r < q) :
    let f : ℕ → ℕ := fun j => 2 * r.choose j * X ^ (r - j) * Y ^ j
    let base3 := 2 * r.choose 3 * X ^ (r - 3) * (Y ^ 3 / M)
    (2 * 2 ^ r * Y < X) ∧
    (∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ r → j₁ % 2 = 1 → j₂ % 2 = 1 → f j₂ < f j₁) ∧
    (f 1 < (X - Y) ^ r) ∧
    (∀ t ∈ Finset.range m, 2 ^ t * base3 < f 1) ∧
    (∀ j ∈ Finset.range (r + 1), j % 2 = 1 → 5 ≤ j → f j < base3) := by
  intro f base3
  have hm : 1 ≤ m := by
    rw [hm_eq]
    have hdiv : 3 ≤ r / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    linarith [Nat.sub_add_cancel (show 2 ≤ r / 2 by linarith)]
  have hM_pos : 1 ≤ M := by
    rw [hM_eq]
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    linarith [Nat.sub_add_cancel (show 1 ≤ 2 ^ m by linarith)]
  have hB_pos : 1 ≤ B := by
    rw [hB_eq]; have hf : 1 ≤ r.factorial := Nat.factorial_pos r; nlinarith
  have hM_dvd_B : M ∣ B := ⟨2 * r.factorial, by rw [hB_eq]; ring⟩
  have hX_pos : 0 < X := hX_eq ▸ pow_pos hq.pos r
  have hY_pos : 0 < Y := hY_eq ▸ pow_pos hB_pos r
  have hratio : 2 * 2 ^ r * Y < X := by
    have h4B : 4 * B ≤ q := by
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num); nlinarith
    have hpow : (4 * B) ^ r ≤ X := hX_eq ▸ Nat.pow_le_pow_left h4B r
    have h4r : 2 * 2 ^ r < 4 ^ r := by
      have h4eq : 4 ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
      have h2r_ge : 4 ≤ 2 ^ r := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by linarith)
      nlinarith
    have hmul_pow : (4 * B) ^ r = 4 ^ r * Y := hY_eq ▸ mul_pow 4 B r
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h4r hY_pos) (hmul_pow ▸ hpow)
  have hY_le_X : Y ≤ X := by
    have h2r : 1 ≤ 2 * 2 ^ r := by have := Nat.one_le_pow r 2 (by norm_num); linarith
    exact le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left Y h2r) hratio)
  have hf_strict : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ r → j₁ % 2 = 1 → j₂ % 2 = 1 → f j₂ < f j₁ := by
    intro j₁ j₂ hlt hj₂ _ _
    have hch1 : 1 ≤ r.choose j₁ := Nat.choose_pos (by linarith)
    have hch2 : 2 * r.choose j₂ ≤ 2 * 2 ^ r := two_mul_choose_le_two_pow r j₂
    have hXsplit : X ^ (r - j₁) = X ^ (r - j₂) * X ^ (j₂ - j₁) := by
      rw [← pow_add]; congr 1
      linarith [Nat.sub_add_cancel (show j₁ ≤ r by linarith), Nat.sub_add_cancel hj₂, Nat.sub_add_cancel (le_of_lt hlt)]
    have hYsplit : Y ^ j₂ = Y ^ j₁ * Y ^ (j₂ - j₁) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hXY : 2 * 2 ^ r * Y ^ (j₂ - j₁) < X ^ (j₂ - j₁) := by
      have hd : 1 ≤ j₂ - j₁ := by linarith [Nat.sub_add_cancel (le_of_lt hlt)]
      have hstep : (2 * 2 ^ r * Y) ^ (j₂ - j₁) < X ^ (j₂ - j₁) :=
        Nat.pow_lt_pow_left hratio (Nat.ne_of_gt hd)
      have hpow_ge : 2 * 2 ^ r ≤ (2 * 2 ^ r) ^ (j₂ - j₁) :=
        Nat.le_self_pow (Nat.ne_of_gt hd) (2 * 2 ^ r)
      rw [mul_pow] at hstep
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hpow_ge) hstep
    change 2 * r.choose j₂ * X ^ (r - j₂) * Y ^ j₂ < 2 * r.choose j₁ * X ^ (r - j₁) * Y ^ j₁
    rw [hXsplit, hYsplit]
    have hpos_base : 0 < X ^ (r - j₂) * Y ^ j₁ := mul_pos (pow_pos hX_pos _) (pow_pos hY_pos _)
    have h1_lt : 2 * r.choose j₂ * Y ^ (j₂ - j₁) < 2 * r.choose j₁ * X ^ (j₂ - j₁) := by
      have hle1 : 2 * r.choose j₂ * Y ^ (j₂ - j₁) ≤ 2 * 2 ^ r * Y ^ (j₂ - j₁) :=
        Nat.mul_le_mul_right _ hch2
      have hge1 : X ^ (j₂ - j₁) ≤ 2 * r.choose j₁ * X ^ (j₂ - j₁) :=
        Nat.le_mul_of_pos_left _ (by linarith)
      exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hXY hge1)
    have hmul := Nat.mul_lt_mul_of_pos_right h1_lt hpos_base
    have hL : 2 * r.choose j₂ * X ^ (r - j₂) * (Y ^ j₁ * Y ^ (j₂ - j₁)) =
        2 * r.choose j₂ * Y ^ (j₂ - j₁) * (X ^ (r - j₂) * Y ^ j₁) := by ring
    have hR : 2 * r.choose j₁ * (X ^ (r - j₂) * X ^ (j₂ - j₁)) * Y ^ j₁ =
        2 * r.choose j₁ * X ^ (j₂ - j₁) * (X ^ (r - j₂) * Y ^ j₁) := by ring
    rw [hL, hR]; exact hmul
  have hY3 : Y ^ 3 = B ^ (3 * r) := by rw [hY_eq, ← pow_mul, mul_comm]
  have hM_dvd_Y3 : M ∣ Y ^ 3 := by
    rw [hY3]; exact dvd_trans hM_dvd_B (dvd_pow_self B (by linarith : 3 * r ≠ 0))
  have hM_mul_base3 : M * base3 = f 3 := by
    dsimp only [base3, f]
    rw [show M * (2 * r.choose 3 * X ^ (r - 3) * (Y ^ 3 / M)) =
        2 * r.choose 3 * X ^ (r - 3) * (M * (Y ^ 3 / M)) by ring,
      Nat.mul_div_cancel' hM_dvd_Y3]
  have hf1_lt_XY : f 1 < (X - Y) ^ r := by
    dsimp only [f]; rw [Nat.choose_one_right, pow_one]
    have hhalf : X ≤ 2 * (X - Y) := by
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      have h2Y : 2 * Y < X := lt_of_le_of_lt (Nat.mul_le_mul_right Y (Nat.mul_le_mul_left 2 h2r)) hratio
      linarith [Nat.sub_add_cancel hY_le_X]
    have hpow2 : X ^ r ≤ 2 ^ r * (X - Y) ^ r := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hhalf r
    have hX_split : X ^ r = X ^ (r - 1) * X := by
      conv_lhs => rw [show r = (r - 1) + 1 by linarith [Nat.sub_add_cancel (show 1 ≤ r by linarith)]]
      rw [pow_succ]
    have hXY2 : 2 ^ r * (2 * r * Y) < X := by
      have h2r_sq : 2 ^ r * (2 * r) < (4 * 2 ^ r) ^ r := by
        have h1 : 2 ^ r * (2 * r) ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_left _ (two_mul_le_two_pow hr)
        have h2 : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; norm_num
        have h3 : 4 ^ r < (4 * 2 ^ r) ^ r :=
          Nat.pow_lt_pow_left (by
            have : 2 ≤ 2 ^ r := by calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by linarith)
            linarith) (by linarith)
        exact lt_of_le_of_lt (h2 ▸ h1) h3
      have hpowq : (4 * 2 ^ r) ^ r * Y < X := by
        rw [hX_eq, hY_eq, ← mul_pow]
        exact Nat.pow_lt_pow_left (by linarith) (by linarith)
      have hstep := Nat.mul_lt_mul_of_pos_right h2r_sq hY_pos
      rw [mul_assoc] at hstep
      exact lt_trans hstep hpowq
    have hlt : 2 ^ r * (2 * r * X ^ (r - 1) * Y) < X ^ r := by
      rw [hX_split]
      have : 2 ^ r * (2 * r * X ^ (r - 1) * Y) = X ^ (r - 1) * (2 ^ r * (2 * r * Y)) := by ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hXY2 (pow_pos hX_pos _)
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hpow2)
  have hsplit_lt_f1 : ∀ t ∈ Finset.range m, 2 ^ t * base3 < f 1 := by
    intro t ht
    have h2t_le_M : 2 ^ t ≤ M := by
      have h1 : 2 ^ t ≤ ∑ i ∈ Finset.range m, 2 ^ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
      rw [sum_two_pow_range, ← hM_eq] at h1; exact h1
    calc 2 ^ t * base3 ≤ M * base3 := Nat.mul_le_mul_right base3 h2t_le_M
      _ = f 3 := hM_mul_base3
      _ < f 1 := hf_strict (by norm_num) (by linarith) (by norm_num) (by norm_num)
  have hf_ge5_lt_base3 : ∀ j ∈ Finset.range (r + 1), j % 2 = 1 → 5 ≤ j → f j < base3 := by
    intro j hj hodd hj5
    have hj_le : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have hf_le_f5 : f j ≤ f 5 := by
      by_cases heq : j = 5
      · rw [heq]
      · exact le_of_lt (hf_strict (Nat.lt_of_le_of_ne hj5 (Ne.symm heq)) hj_le (by norm_num) hodd)
    have hMf5_lt_f3 : M * f 5 < f 3 := by
      have hch5 : 2 * r.choose 5 ≤ 2 * 2 ^ r := two_mul_choose_le_two_pow r 5
      have hch3 : 1 ≤ r.choose 3 := Nat.choose_pos (by linarith)
      have hXsplit : X ^ (r - 3) = X ^ (r - 5) * X ^ 2 := by
        rw [← pow_add]; congr 1
        linarith [Nat.sub_add_cancel (show 3 ≤ r by linarith), Nat.sub_add_cancel (show 5 ≤ r by linarith)]
      have hYsplit : Y ^ 5 = Y ^ 3 * Y ^ 2 := by rw [← pow_add]
      have hMXY : M * (2 * 2 ^ r) * Y ^ 2 < X ^ 2 := by
        have h2 : M * Y < X := by
          rw [hX_eq, hY_eq]
          have h1 : M * B ^ r ≤ (4 * B) ^ r := by
            have hM4 : M ≤ 4 ^ r := by
              have hmr : m ≤ r := by
                rw [hm_eq]; have := Nat.div_le_self r 2; linarith [Nat.sub_le (r / 2) 2]
              calc M = 2 ^ m - 1 := hM_eq
                _ ≤ 2 ^ m := Nat.sub_le _ 1
                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hmr
                _ ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
            rw [mul_pow]; exact Nat.mul_le_mul_right _ hM4
          have h2' : (4 * B) ^ r < q ^ r :=
            Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.one_le_pow r 2 (by norm_num))) hq_big) (by linarith)
          exact lt_of_le_of_lt h1 h2'
        have h3 : (2 * 2 ^ r * Y) * (M * Y) < X * X := Nat.mul_lt_mul'' hratio h2
        have hL : (2 * 2 ^ r * Y) * (M * Y) = M * (2 * 2 ^ r) * Y ^ 2 := by ring
        have hR : X * X = X ^ 2 := by ring
        rw [← hL, ← hR]; exact h3
      dsimp only [f]; rw [hXsplit, hYsplit]
      have hbase_pos : 0 < X ^ (r - 5) * Y ^ 3 := mul_pos (pow_pos hX_pos _) (pow_pos hY_pos _)
      have h1 : M * (2 * r.choose 5) * Y ^ 2 < 2 * r.choose 3 * X ^ 2 := by
        have hle1 : M * (2 * r.choose 5) * Y ^ 2 ≤ M * (2 * 2 ^ r) * Y ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hch5)
        have hge1 : X ^ 2 ≤ 2 * r.choose 3 * X ^ 2 := Nat.le_mul_of_pos_left _ (by linarith)
        exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hMXY hge1)
      have hmul := Nat.mul_lt_mul_of_pos_right h1 hbase_pos
      have hL : M * (2 * r.choose 5 * X ^ (r - 5) * (Y ^ 3 * Y ^ 2)) =
          M * (2 * r.choose 5) * Y ^ 2 * (X ^ (r - 5) * Y ^ 3) := by ring
      have hR : 2 * r.choose 3 * (X ^ (r - 5) * X ^ 2) * Y ^ 3 =
          2 * r.choose 3 * X ^ 2 * (X ^ (r - 5) * Y ^ 3) := by ring
      rw [hL, hR]; exact hmul
    exact Nat.lt_of_mul_lt_mul_left (hM_mul_base3.symm ▸ lt_of_le_of_lt (Nat.mul_le_mul_left M hf_le_f5) hMf5_lt_f3)
  exact ⟨hratio, @hf_strict, hf1_lt_XY, hsplit_lt_f1, hf_ge5_lt_base3⟩

private lemma erdos939_construct_aux {r q m M B X Y : ℕ}
    (hr : 6 ≤ r) (hq : q.Prime) (hm_eq : m = r / 2 - 2) (hM_eq : M = 2 ^ m - 1)
    (hB_eq : B = 2 * r.factorial * M) (hX_eq : X = q ^ r) (hY_eq : Y = B ^ r)
    (hq_big : 4 * B * 2 ^ r < q) :
    ∃ S ∈ Erdos939Sums r, q < ∑ s ∈ S, s := by
  obtain ⟨hratio, hf_strict, hf1_lt_XY, hsplit_lt_f1, hf_ge5_lt_base3⟩ :=
    erdos939_size_lemmas hr hq hm_eq hM_eq hB_eq hX_eq hY_eq hq_big
  have hm : 1 ≤ m := by
    rw [hm_eq]
    have hdiv : 3 ≤ r / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    linarith [Nat.sub_add_cancel (show 2 ≤ r / 2 by linarith)]
  have hM_pos : 1 ≤ M := by
    rw [hM_eq]
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    linarith [Nat.sub_add_cancel (show 1 ≤ 2 ^ m by linarith)]
  have hB_pos : 1 ≤ B := by
    rw [hB_eq]; have hf : 1 ≤ r.factorial := Nat.factorial_pos r; nlinarith
  have hM_dvd_B : M ∣ B := ⟨2 * r.factorial, by rw [hB_eq]; ring⟩
  have hq_gt_B : B < q := by
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num); nlinarith
  have hq_cop_B : Nat.Coprime q B :=
    hq.coprime_iff_not_dvd.mpr fun hdvd => not_le_of_gt hq_gt_B (Nat.le_of_dvd hB_pos hdvd)
  have hX_pos : 0 < X := hX_eq ▸ pow_pos hq.pos r
  have hY_pos : 0 < Y := hY_eq ▸ pow_pos hB_pos r
  have hY_le_X : Y ≤ X := by
    have h2r : 1 ≤ 2 * 2 ^ r := by have := Nat.one_le_pow r 2 (by norm_num); linarith
    exact le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left Y h2r) hratio)
  let f : ℕ → ℕ := fun j => 2 * r.choose j * X ^ (r - j) * Y ^ j
  have hY3 : Y ^ 3 = B ^ (3 * r) := by rw [hY_eq, ← pow_mul, mul_comm]
  have hM_dvd_Y3 : M ∣ Y ^ 3 := by
    rw [hY3]; exact dvd_trans hM_dvd_B (dvd_pow_self B (by linarith : 3 * r ≠ 0))
  let base3 := 2 * r.choose 3 * X ^ (r - 3) * (Y ^ 3 / M)
  have hbase3_pos : 0 < base3 := by
    have hch3 : 0 < r.choose 3 := Nat.choose_pos (by linarith)
    have hdiv_pos : 0 < Y ^ 3 / M :=
      Nat.div_pos (Nat.le_of_dvd (pow_pos hY_pos 3) hM_dvd_Y3) hM_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) hch3) (pow_pos hX_pos _)) hdiv_pos
  have hM_mul_base3 : M * base3 = f 3 := by
    dsimp only [base3, f]
    rw [show M * (2 * r.choose 3 * X ^ (r - 3) * (Y ^ 3 / M)) =
        2 * r.choose 3 * X ^ (r - 3) * (M * (Y ^ 3 / M)) by ring,
      Nat.mul_div_cancel' hM_dvd_Y3]
  -- Assemble the `Finset ℕ` `S`
  let J_other := (Finset.range (r + 1)).filter (fun j => j % 2 = 1 ∧ j ≠ 3)
  let S_odd := J_other.image f
  let S_split := (Finset.range m).image (fun t => 2 ^ t * base3)
  let S := insert ((X - Y) ^ r) (S_odd ∪ S_split)
  have hJ_inj : Set.InjOn f (J_other : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨hj₁r, hj₁o, _⟩ := mem_filter.mp (mem_coe.mp hj₁)
    obtain ⟨hj₂r, hj₂o, _⟩ := mem_filter.mp (mem_coe.mp hj₂)
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_gt (hf_strict hlt (Nat.le_of_lt_succ (mem_range.mp hj₂r)) hj₁o hj₂o))
    · rfl
    · exact absurd heq (Nat.ne_of_lt (hf_strict hgt (Nat.le_of_lt_succ (mem_range.mp hj₁r)) hj₂o hj₁o))
  have hS_split_inj : Set.InjOn (fun t => 2 ^ t * base3) ((Finset.range m) : Set ℕ) := by
    intro t₁ _ t₂ _ heq
    have h2 : 2 ^ t₁ = 2 ^ t₂ := Nat.eq_of_mul_eq_mul_right hbase3_pos heq
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2
  have hdisj : Disjoint S_odd S_split := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx₁
    obtain ⟨t, ht, heq⟩ := mem_image.mp hx₂
    obtain ⟨hjr, hjo, hj3⟩ := mem_filter.mp hj
    by_cases hj1 : j = 1
    · subst hj1
      exact absurd heq (Nat.ne_of_lt (hsplit_lt_f1 t ht))
    · have hj5 : 5 ≤ j := by
        have hpos : 1 ≤ j := by
          by_contra h0; push Not at h0; have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
          subst this; norm_num at hjo
        have hne2 : j ≠ 2 := fun h => by rw [h] at hjo; norm_num at hjo
        have hne4 : j ≠ 4 := fun h => by rw [h] at hjo; norm_num at hjo
        by_contra hlt5; push Not at hlt5
        have hle4 : j ≤ 4 := Nat.le_of_lt_succ hlt5
        have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
          by_cases h1 : j ≤ 1
          · exact Or.inl (le_antisymm h1 hpos)
          · by_cases h2 : j ≤ 2
            · exact Or.inr (Or.inl (le_antisymm h2 (by linarith)))
            · by_cases h3 : j ≤ 3
              · exact Or.inr (Or.inr (Or.inl (le_antisymm h3 (by linarith))))
              · exact Or.inr (Or.inr (Or.inr (le_antisymm hle4 (by linarith))))
        rcases this with rfl | rfl | rfl | rfl <;> contradiction
      have hlt : f j < 2 ^ t * base3 :=
        lt_of_lt_of_le (hf_ge5_lt_base3 j hjr hjo hj5)
          (Nat.le_mul_of_pos_left base3 (Nat.pow_pos (by norm_num)))
      exact absurd heq.symm (Nat.ne_of_lt hlt)
  have hnot_mem : (X - Y) ^ r ∉ S_odd ∪ S_split := by
    intro hmem
    rcases mem_union.mp hmem with h1 | h2
    · obtain ⟨j, hj, heq⟩ := mem_image.mp h1
      obtain ⟨hjr, hjo, _⟩ := mem_filter.mp hj
      have hle : f j ≤ f 1 := by
        by_cases hj1 : j = 1
        · rw [hj1]
        · have hjpos : 1 ≤ j := by
            by_contra h0; push Not at h0; have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
            subst this; norm_num at hjo
          exact le_of_lt (hf_strict (Nat.lt_of_le_of_ne hjpos (Ne.symm hj1))
            (Nat.le_of_lt_succ (mem_range.mp hjr)) (by norm_num) hjo)
      exact absurd heq (Nat.ne_of_lt (lt_of_le_of_lt hle hf1_lt_XY))
    · obtain ⟨t, ht, heq⟩ := mem_image.mp h2
      exact absurd heq (Nat.ne_of_lt (lt_trans (hsplit_lt_f1 t ht) hf1_lt_XY))
  have hJ_card : J_other.card = (r + 1) / 2 - 1 := by
    have h3mem : 3 ∈ (Finset.range (r + 1)).filter (fun j => j % 2 = 1) :=
      mem_filter.mpr ⟨mem_range.mpr (by linarith), by norm_num⟩
    have heq : J_other = ((Finset.range (r + 1)).filter (fun j => j % 2 = 1)).erase 3 := by
      ext j; simp only [J_other, mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem h3mem, card_odd_range_succ]
  have hS_card : S.card = r - 2 := by
    rw [card_insert_of_notMem hnot_mem, card_union_of_disjoint hdisj,
      card_image_of_injOn hJ_inj, card_image_of_injOn hS_split_inj, hJ_card, card_range]
    have hdm := Nat.div_add_mod r 2
    have hdm1 := Nat.div_add_mod (r + 1) 2
    have hmod := Nat.mod_lt r (by norm_num : 0 < 2)
    have hsum_div : (r + 1) / 2 + r / 2 = r := by
      by_cases h0 : r % 2 = 0
      · have h1 : (r + 1) % 2 = 1 := by rw [Nat.add_mod, h0]
        linarith
      · have h1 : r % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmod) (Nat.pos_of_ne_zero h0)
        have h0' : (r + 1) % 2 = 0 := by rw [Nat.add_mod, h1]
        linarith
    have hge1 : 1 ≤ (r + 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    have hge2 : 2 ≤ r / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    have h1 := Nat.sub_add_cancel hge1
    have h2 := Nat.sub_add_cancel hge2
    have h3 := Nat.sub_add_cancel (show 2 ≤ r by linarith)
    rw [hm_eq]; clear * - hsum_div h1 h2 h3; linarith
  have hS_sum : ∑ s ∈ S, s = (X + Y) ^ r := by
    rw [sum_insert hnot_mem, sum_union hdisj, sum_image (fun a ha b hb h => hJ_inj ha hb h),
      sum_image (fun a ha b hb h => hS_split_inj ha hb h)]
    have hsplit_sum : ∑ t ∈ Finset.range m, 2 ^ t * base3 = f 3 := by
      rw [← Finset.sum_mul, sum_two_pow_range, ← hM_eq, hM_mul_base3]
    rw [hsplit_sum]
    have h3mem : 3 ∈ (Finset.range (r + 1)).filter (fun j => j % 2 = 1) :=
      mem_filter.mpr ⟨mem_range.mpr (by linarith), by norm_num⟩
    have hJ_erase : J_other = ((Finset.range (r + 1)).filter (fun j => j % 2 = 1)).erase 3 := by
      ext j; simp only [J_other, mem_filter, mem_erase]; tauto
    rw [hJ_erase, Finset.sum_erase_add _ f h3mem]
    exact (add_pow_eq_sub_pow_add_odd_sum hY_le_X).symm
  have hS_cop : FinsetCoprime S := by
    have hmem0 : (X - Y) ^ r ∈ S := mem_insert_self _ _
    have hmem1 : f 1 ∈ S := mem_insert_of_mem (mem_union_left S_split
      (mem_image.mpr ⟨1, mem_filter.mpr ⟨mem_range.mpr (by linarith), by norm_num, by norm_num⟩, rfl⟩))
    refine finsetCoprime_of_pair hmem0 hmem1 ?_
    refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
    have hpxy : p ∣ X - Y := hp.dvd_of_dvd_pow hd1
    have hpf1 : p ∣ 2 * r * X ^ (r - 1) * Y := by
      dsimp only [f] at hd2; rwa [Nat.choose_one_right, pow_one] at hd2
    have hp_X_or_B : p ∣ q ∨ p ∣ B := by
      rcases hp.dvd_mul.mp hpf1 with h12 | hpY
      · rcases hp.dvd_mul.mp h12 with h2r | hpX
        · right
          have hdvd_B : 2 * r ∣ B := by
            have hr_dvd : r ∣ r.factorial := Nat.dvd_factorial (by linarith) (le_refl r)
            rw [hB_eq]; exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 hr_dvd) M
          exact dvd_trans h2r hdvd_B
        · left; exact hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow (hX_eq ▸ hpX))
      · right; exact hp.dvd_of_dvd_pow (hY_eq ▸ hpY)
    rcases hp_X_or_B with hpq | hpB
    · have hpX : p ∣ X := hX_eq ▸ dvd_trans hpq (dvd_pow_self q (by linarith))
      have hpY : p ∣ Y := by
        have : Y = X - (X - Y) := (Nat.sub_sub_self hY_le_X).symm
        rw [this]; exact Nat.dvd_sub hpX hpxy
      exact hp.not_dvd_one (hq_cop_B.gcd_eq_one ▸ Nat.dvd_gcd hpq (hp.dvd_of_dvd_pow (hY_eq ▸ hpY)))
    · have hpY : p ∣ Y := hY_eq ▸ dvd_trans hpB (dvd_pow_self B (by linarith))
      have hpX : p ∣ X := by
        have : X = (X - Y) + Y := (Nat.sub_add_cancel hY_le_X).symm
        rw [this]; exact dvd_add hpxy hpY
      exact hp.not_dvd_one (hq_cop_B.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow (hX_eq ▸ hpX)) hpB)
  have hS_full : ∀ s ∈ S, 0 < s ∧ Full r s := by
    intro s hs
    rcases mem_insert.mp hs with rfl | hmem
    · refine ⟨pow_pos (Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left Y
        (by have := Nat.one_le_pow r 2 (by norm_num); linarith)) hratio)) r, full_pow r (X - Y)⟩
    · rcases mem_union.mp hmem with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h1
        obtain ⟨hjr, hjo, _⟩ := mem_filter.mp hj
        have hj_le : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hjr)
        have hj_pos : 1 ≤ j := by
          by_contra h0; push Not at h0; have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
          subst this; norm_num at hjo
        refine ⟨mul_pos (mul_pos (mul_pos (by norm_num) (Nat.choose_pos hj_le)) (pow_pos hX_pos _)) (pow_pos hY_pos _), ?_⟩
        dsimp only [f]
        rw [show 2 * r.choose j * X ^ (r - j) * Y ^ j = (2 * r.choose j) * (X ^ (r - j) * Y ^ j) by ring]
        refine full_mul_of_prime_subset (mul_ne_zero (ne_of_gt (pow_pos hX_pos _)) (ne_of_gt (pow_pos hY_pos _)))
          ?_ (full_mul (by rw [hX_eq, ← pow_mul, mul_comm, pow_mul]; exact full_pow r (q ^ (r - j)))
            (by rw [hY_eq, ← pow_mul, mul_comm, pow_mul]; exact full_pow r (B ^ j)))
        intro p hp hpc
        have hpB : p ∣ B := by
          rw [hB_eq]
          rcases hp.dvd_mul.mp hpc with hp2 | hpch
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hpch (choose_dvd_factorial hj_le)) 2) M
        exact dvd_mul_of_dvd_right (dvd_trans hpB (dvd_pow_self B (Nat.ne_of_gt (mul_pos hj_pos (by linarith : 0 < r))) |>
          fun h => by rwa [hY_eq, ← pow_mul, mul_comm])) _
      · obtain ⟨t, _, rfl⟩ := mem_image.mp h2
        refine ⟨mul_pos (Nat.pow_pos (by norm_num)) hbase3_pos, ?_⟩
        have hdiv_eq : Y ^ 3 / M = (B / M) * B ^ (3 * r - 1) := by
          have h1 : B ^ (3 * r) = B * B ^ (3 * r - 1) := by
            conv_lhs => rw [show 3 * r = (3 * r - 1) + 1 by linarith [Nat.sub_add_cancel (show 1 ≤ 3 * r by linarith)]]
            rw [_root_.pow_succ']
          have h2 : M * ((B / M) * B ^ (3 * r - 1)) = Y ^ 3 := by
            rw [hY3, h1, ← mul_assoc, Nat.mul_div_cancel' hM_dvd_B]
          exact Nat.eq_of_mul_eq_mul_left hM_pos (by rw [Nat.mul_div_cancel' hM_dvd_Y3, h2])
        have hrew : 2 ^ t * base3 =
            (2 ^ t * (2 * r.choose 3) * (B / M)) * (X ^ (r - 3) * B ^ (3 * r - 1)) := by
          dsimp only [base3]; rw [hdiv_eq]; ring
        rw [hrew]
        have hB3_pos : 0 < B ^ (3 * r - 1) := pow_pos hB_pos _
        refine full_mul_of_prime_subset (mul_ne_zero (ne_of_gt (pow_pos hX_pos _)) (ne_of_gt hB3_pos))
          ?_ (full_mul (by rw [hX_eq, ← pow_mul, mul_comm, pow_mul]; exact full_pow r (q ^ (r - 3)))
            (full_of_pow_ge (by linarith [Nat.sub_add_cancel (show 1 ≤ 3 * r by linarith)] : r ≤ 3 * r - 1)))
        intro p hp hpc
        have hpB : p ∣ B := by
          rcases hp.dvd_mul.mp hpc with h12 | hdiv
          · rw [hB_eq]
            rcases hp.dvd_mul.mp h12 with hp2t | h2ch
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hp2t) _) _
            · rcases hp.dvd_mul.mp h2ch with hp2 | hpch
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hpch (choose_dvd_factorial (by linarith : 3 ≤ r))) 2) M
          · exact dvd_trans hdiv (Nat.div_dvd_of_dvd hM_dvd_B)
        exact dvd_mul_of_dvd_right (dvd_trans hpB (dvd_pow_self B (by linarith [Nat.sub_add_cancel (show 1 ≤ 3 * r by linarith)] : 3 * r - 1 ≠ 0))) _
  refine ⟨S, ⟨hS_card, hS_cop, hS_sum ▸ full_pow r (X + Y), hS_full⟩, ?_⟩
  rw [hS_sum]
  have hqX : q ≤ X := hX_eq ▸ Nat.le_self_pow (by linarith) q
  calc
    q ≤ q ^ r := Nat.le_self_pow (by linarith) q
    _ < (X + Y) ^ r := Nat.pow_lt_pow_left (by linarith [hX_eq]) (by linarith)

private lemma erdos939_construct {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime)
    (hq_big : 4 * (2 * r.factorial * (2 ^ (r / 2 - 2) - 1)) * 2 ^ r < q) :
    ∃ S ∈ Erdos939Sums r, q < ∑ s ∈ S, s :=
  erdos939_construct_aux hr hq rfl rfl rfl rfl rfl hq_big

/-- For every `r ≥ 6`, there are infinitely many coprime `(r - 2)`-element sets of positive
`r`-powerful numbers whose sum is `r`-powerful.
Exact upstream target `Erdos939.erdos_939.variants.infinite_of_six_le`. -/
theorem erdos_939_infinite_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  intro r hr
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F : Finset (Finset ℕ) := hfin.toFinset
  set N := F.sup (fun S => ∑ s ∈ S, s)
  set B := 2 * r.factorial * (2 ^ (r / 2 - 2) - 1)
  obtain ⟨q, hq_ge, hq_pr⟩ := Nat.exists_infinite_primes (max N (4 * B * 2 ^ r) + 1)
  have hq_big : 4 * B * 2 ^ r < q := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hq_ge
  have hq_gt_N : N < q := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hq_ge
  obtain ⟨S, hS_mem, hS_gt⟩ := erdos939_construct hr hq_pr hq_big
  have hS_le : ∑ s ∈ S, s ≤ N := Finset.le_sup (f := fun S => ∑ s ∈ S, s) (hfin.mem_toFinset.mpr hS_mem)
  linarith

/-- Negation of finiteness for all `r ≥ 4`.
Exact upstream target `Erdos939.erdos_939.variants.finite`. -/
theorem erdos_939_finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := fun hall =>
  erdos_939_infinite_of_six_le 6 (le_refl 6) (hall 6 (by norm_num))

/-- Existence at `r = 7`. Exact upstream target `Erdos939.erdos_939.variants.seven`. -/
theorem erdos_939_seven : (Erdos939Sums 7).Nonempty :=
  (erdos_939_infinite_of_six_le 7 (by norm_num)).nonempty

/-- Existence at `r = 8`. Exact upstream target `Erdos939.erdos_939.variants.eight`. -/
theorem erdos_939_eight : (Erdos939Sums 8).Nonempty :=
  (erdos_939_infinite_of_six_le 8 (by norm_num)).nonempty

end PegBoard147_Erdos939PowerfulSums
