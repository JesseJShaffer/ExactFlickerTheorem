import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Peg Board Point #28 — Erdős Problem 291 (Harmonic Numerator-Denominator GCD)

Unconditional pure-discrete Lean 4.36 proof of `Erdos291.erdos_291.parts.ii`
from `FormalConjectures/ErdosProblems/291.lean`:

  `theorem erdos_291.parts.ii : { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite`

Proof (Steinerberger base-3 divisibility):
For every `k ≥ 1`, let `n = 2 * 3 ^ k`.
1. Both `3 ^ k` and `2 * 3 ^ k` lie in `Icc 1 n`, so `2 * 3 ^ k ∣ L n`, giving `L n = 2 * 3 ^ k * w`
   and `3 ∣ L n`, with `L n ≠ 0`.
2. Split `a n = ∑ m ∈ Icc 1 n, L n / m` into `{3 ^ k, 2 * 3 ^ k}` and the remaining elements `R`:
   - On `{3 ^ k, 2 * 3 ^ k}`: `L n / (3 ^ k) + L n / (2 * 3 ^ k) = 2 * w + w = 3 * w`, divisible by `3`.
   - On every `m ∈ R`: `1 ≤ m ≤ 2 * 3 ^ k` with `m ≠ 3 ^ k` and `m ≠ 2 * 3 ^ k`, so `¬ (3 ^ k ∣ m)`.
     Since `3 ^ k ∣ L n = m * (L n / m)` and `3` is prime, coprimality forces `3 ∣ L n / m`.
3. Thus `3 ∣ a n` and `3 ∣ L n`, so `3 ∣ Nat.gcd (a n) (L n)` with `Nat.gcd (a n) (L n) ≠ 0`,
   yielding `1 < Nat.gcd (a n) (L n)` for all `n = 2 * 3 ^ (j + 1)`.
-/

open Nat Finset Set

namespace Erdos291

/--
$L_n$ is the least common multiple of $\{1,\ldots,n\}$.
-/
def L (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm (fun x ↦ x)

/--
$a_n$ is defined by $\sum_{1\leq k\leq n}\frac{1}{k}=\frac{a_n}{L_n}$.
-/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, L n / k

section HarmonicGcdHelpers

private lemma L_ne_zero (n : ℕ) : L n ≠ 0 := by
  unfold L
  rw [Finset.lcm_ne_zero_iff]
  intro m hm
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hm).1

private lemma prime_dvd_of_pow_dvd_mul_of_not_dvd {p k m q : ℕ} (hp : p.Prime)
    (hdvd : p ^ k ∣ m * q) (hnot : ¬ p ^ k ∣ m) : p ∣ q := by
  by_contra hq
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hq
  have hcopPow : Nat.Coprime (p ^ k) q := hcop.pow_left k
  exact hnot (hcopPow.dvd_of_dvd_mul_right hdvd)

private lemma three_dvd_L_two_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    3 ∣ L (2 * 3 ^ k) := by
  have hpowPos : 0 < 3 ^ k := Nat.pow_pos (Nat.succ_pos 2)
  have hmem : 3 ^ k ∈ Finset.Icc 1 (2 * 3 ^ k) := by
    refine Finset.mem_Icc.mpr ⟨hpowPos, ?_⟩
    simp [two_mul]
  have hpowDvd : 3 ^ k ∣ L (2 * 3 ^ k) := Finset.dvd_lcm hmem
  have h3DvdPow : 3 ∣ 3 ^ k := by
    simpa [pow_one] using Nat.pow_dvd_pow 3 hk
  exact dvd_trans h3DvdPow hpowDvd

private lemma three_dvd_a_two_mul_three_pow (k : ℕ) :
    3 ∣ a (2 * 3 ^ k) := by
  set P := 3 ^ k
  set n := 2 * P
  have hPpos : 0 < P := Nat.pow_pos (Nat.succ_pos 2)
  have h2Ppos : 0 < n := Nat.mul_pos (Nat.succ_pos 1) hPpos
  have hP_lt_n : P < n := by
    change P < 2 * P
    rw [two_mul]
    exact Nat.lt_add_of_pos_left hPpos
  have hP_ne_n : P ≠ n := Nat.ne_of_lt hP_lt_n
  have hP_mem : P ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hPpos, Nat.le_of_lt hP_lt_n⟩
  have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨h2Ppos, le_rfl⟩
  have hP_dvd_L : P ∣ L n := Finset.dvd_lcm hP_mem
  have hn_dvd_L : n ∣ L n := Finset.dvd_lcm hn_mem
  obtain ⟨w, hw⟩ := hn_dvd_L
  let R : Finset ℕ := ((Finset.Icc 1 n).erase n).erase P
  have hP_mem_erase : P ∈ (Finset.Icc 1 n).erase n :=
    Finset.mem_erase.mpr ⟨hP_ne_n, hP_mem⟩
  have hsplit : a n = L n / P + (L n / n + ∑ m ∈ R, L n / m) := by
    unfold a
    rw [← Finset.add_sum_erase (Finset.Icc 1 n) (fun m ↦ L n / m) hn_mem]
    rw [← Finset.add_sum_erase ((Finset.Icc 1 n).erase n) (fun m ↦ L n / m) hP_mem_erase]
    rw [add_left_comm]
  rw [hsplit, ← add_assoc]
  have hpair : 3 ∣ L n / P + L n / n := by
    have hdivP : L n / P = 2 * w := by
      rw [hw]
      have hrew : 2 * P * w = P * (2 * w) := by
        rw [Nat.mul_comm 2 P, Nat.mul_assoc]
      rw [hrew, Nat.mul_div_right _ hPpos]
    have hdivn : L n / n = w := by
      rw [hw, Nat.mul_div_right _ h2Ppos]
    rw [hdivP, hdivn]
    refine ⟨w, ?_⟩
    rw [Nat.succ_mul 2 w]
  have hrest : 3 ∣ ∑ m ∈ R, L n / m := by
    have hsum_dvd : ∀ s : Finset ℕ, (∀ m ∈ s, 3 ∣ L n / m) → 3 ∣ ∑ m ∈ s, L n / m := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro _
        simp only [Finset.sum_empty]
        exact Nat.dvd_zero 3
      · intro x s' hx ih hmem
        rw [Finset.sum_insert hx]
        exact Nat.dvd_add (hmem x (Finset.mem_insert_self x s'))
          (ih fun y hy ↦ hmem y (Finset.mem_insert_of_mem hy))
    refine hsum_dvd R fun m hm ↦ ?_
    have hm_ne_P : m ≠ P := (Finset.mem_erase.mp hm).1
    have hm1 : m ∈ (Finset.Icc 1 n).erase n := (Finset.mem_erase.mp hm).2
    have hm_ne_n : m ≠ n := (Finset.mem_erase.mp hm1).1
    have hm_icc : m ∈ Finset.Icc 1 n := (Finset.mem_erase.mp hm1).2
    have hm_ge : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
    have hm_le : m ≤ n := (Finset.mem_Icc.mp hm_icc).2
    have hm_dvd_L : m ∣ L n := Finset.dvd_lcm hm_icc
    have hm_mul : m * (L n / m) = L n := Nat.mul_div_cancel' hm_dvd_L
    have hnot : ¬ P ∣ m := by
      rintro ⟨q, rfl⟩
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero =>
          simp only [Nat.mul_zero] at hm_ge
          exact absurd hm_ge (Nat.not_succ_le_zero 0)
        | succ q' => exact Nat.succ_le_succ (Nat.zero_le q')
      have hq_le : q ≤ 2 := by
        have hle' : P * q ≤ P * 2 := by
          simpa [n, Nat.mul_comm] using hm_le
        exact Nat.le_of_mul_le_mul_left hle' hPpos
      cases q with
      | zero => exact absurd hq_pos (Nat.not_succ_le_zero 0)
      | succ q1 =>
        cases q1 with
        | zero => exact hm_ne_P (Nat.mul_one P)
        | succ q2 =>
          cases q2 with
          | zero => exact hm_ne_n (Nat.mul_comm P 2)
          | succ q3 =>
            have : 3 ≤ q3 + 3 := Nat.le_add_left 3 q3
            exact absurd (le_trans this hq_le) (Nat.not_succ_le_self 2)
    have hpow_mul : 3 ^ k ∣ m * (L n / m) := by
      rw [hm_mul]
      exact hP_dvd_L
    exact prime_dvd_of_pow_dvd_mul_of_not_dvd Nat.prime_three hpow_mul hnot
  exact Nat.dvd_add hpair hrest

private lemma one_lt_gcd_two_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    1 < Nat.gcd (a (2 * 3 ^ k)) (L (2 * 3 ^ k)) := by
  have h3 : 3 ∣ Nat.gcd (a (2 * 3 ^ k)) (L (2 * 3 ^ k)) :=
    Nat.dvd_gcd (three_dvd_a_two_mul_three_pow k) (three_dvd_L_two_mul_three_pow hk)
  have hpos : 0 < Nat.gcd (a (2 * 3 ^ k)) (L (2 * 3 ^ k)) :=
    Nat.pos_of_ne_zero (fun h ↦ L_ne_zero (2 * 3 ^ k) (Nat.gcd_eq_zero_iff.mp h).2)
  have hle : 3 ≤ Nat.gcd (a (2 * 3 ^ k)) (L (2 * 3 ^ k)) := Nat.le_of_dvd hpos h3
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hle

end HarmonicGcdHelpers

/--
Is it true that $(a_n,L_n)>1$ occurs for infinitely many $n$?

Steinerberger has observed that the answer to the second question is trivially yes: for example, any
$n$ which begins with a $2$ in base $3$ has $3\mid (a_n,L_n)$.
-/
theorem erdos_291.parts.ii :
    { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ ↦ 2 * 3 ^ (j + 1)) ?_ ?_
  · intro i j hij
    have hpow : 3 ^ (i + 1) = 3 ^ (j + 1) :=
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) hij
    have hsucc : i + 1 = j + 1 :=
      Nat.pow_right_injective (Nat.le_succ 2) hpow
    exact Nat.succ.inj hsucc
  · intro j
    exact one_lt_gcd_two_mul_three_pow (Nat.succ_le_succ (Nat.zero_le j))

end Erdos291
