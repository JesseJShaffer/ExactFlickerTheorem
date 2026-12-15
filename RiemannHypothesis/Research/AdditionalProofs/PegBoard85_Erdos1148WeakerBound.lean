import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

/-!
# Peg Board Point #88 — Erdős Problem 1148 (Weaker Bound `n + 2 √n`)

Unconditional Lean 4.36 proof of `Erdos1148.erdos_1148.variants.weaker` from
`FormalConjectures/ErdosProblems/1148.lean`:

  `theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n`

Proof: let `m = Nat.sqrt n` and `r = n - m ^ 2 ≤ 2 * m`.
- If `r = 0`: take `(m, 0, 0)`.
- If `r = 2 * k + 1`: then `k + 1 ≤ m`; take `(m, k + 1, k)`.
- If `r = 2 * k` with `k ≥ 1`: let `d = m - k`; take `(m + 1, d, d + 1)`.
  Then `n + (d + 1) ^ 2 = (m + 1) ^ 2 + d ^ 2`, `d ≤ d + 1 ≤ m`, and
  `(m + 1) ^ 2 ≤ n + 2 * m - 1 < n + 2 * Real.sqrt n`.
-/

namespace Erdos1148

/--
The weaker property: $n = x^2 + y^2 - z^2$ such that $\max(x^2, y^2, z^2) \leq n + 2\sqrt{n}$.
-/
def erdos_1148_weaker_prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    (x ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (y ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (z ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n

private lemma sq_le_self_add_two_sqrt {a n : ℕ} (ha : a ^ 2 ≤ n) :
    ((a : ℝ) ^ 2) ≤ (n : ℝ) + 2 * Real.sqrt (n : ℝ) := by
  have haR : (a : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast ha
  have hsq : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  linarith

private lemma nat_sqrt_le_real_sqrt (n : ℕ) :
    (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have h1 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h := Nat.sqrt_le n
    rw [← sq] at h
    exact_mod_cast h
  have h2 : Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2

/--
Every natural number $n$ can be written as $n = x^2 + y^2 - z^2$ with
$\max(x^2, y^2, z^2) \leq n + 2\sqrt{n}$.
-/
theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n := by
  intro n
  set m := Nat.sqrt n with hm_def
  have hm_sq : m ^ 2 ≤ n := by
    rw [sq]
    exact Nat.sqrt_le n
  have hn_lt : n < (m + 1) ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt n
  set r := n - m ^ 2 with hr_def
  have hmr : m ^ 2 + r = n := Nat.add_sub_of_le hm_sq
  have hr_le : r ≤ 2 * m := by
    have h1 : m ^ 2 + r < m ^ 2 + (2 * m + 1) := by
      have hexp : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      linarith
    have h2 : r < 2 * m + 1 := Nat.lt_of_add_lt_add_left h1
    exact Nat.lt_succ_iff.mp h2
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · cases k with
    | zero =>
      have hr0 : r = 0 := by simpa using hk
      have hn_eq : n = m ^ 2 := by linarith
      refine ⟨m, 0, 0, ?_, sq_le_self_add_two_sqrt hm_sq, ?_, ?_⟩
      · simpa using hn_eq
      · have h0 : (0 : ℕ) ^ 2 ≤ n := Nat.zero_le n
        exact sq_le_self_add_two_sqrt h0
      · have h0 : (0 : ℕ) ^ 2 ≤ n := Nat.zero_le n
        exact sq_le_self_add_two_sqrt h0
    | succ k' =>
      set k := k' + 1
      have hr_eq : r = 2 * k := by linarith
      have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le k')
      have hk_le_m : k ≤ m := by linarith
      set d := m - k
      have hdk : d + k = m := Nat.sub_add_cancel hk_le_m
      have hrep : n = (m + 1) ^ 2 + d ^ 2 - (d + 1) ^ 2 := by
        refine Nat.eq_sub_of_add_eq ?_
        calc
          n + (d + 1) ^ 2 = (m ^ 2 + 2 * k) + (d ^ 2 + 2 * d + 1) := by
            rw [← hmr, hr_eq]; ring
          _ = m ^ 2 + 2 * (d + k) + 1 + d ^ 2 := by ring
          _ = m ^ 2 + 2 * m + 1 + d ^ 2 := by rw [hdk]
          _ = (m + 1) ^ 2 + d ^ 2 := by ring
      have hd_le_m : d ≤ m := Nat.sub_le m k
      have hd1_le_m : d + 1 ≤ m := by linarith
      have hd_sq : d ^ 2 ≤ n := (Nat.pow_le_pow_left hd_le_m 2).trans hm_sq
      have hd1_sq : (d + 1) ^ 2 ≤ n := (Nat.pow_le_pow_left hd1_le_m 2).trans hm_sq
      have hm1_bound : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) + 2 * Real.sqrt (n : ℝ) := by
        have hm_real : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
          simpa [hm_def] using nat_sqrt_le_real_sqrt n
        have hn_ge : (m : ℝ) ^ 2 + 2 ≤ (n : ℝ) := by
          have hnat : m ^ 2 + 2 ≤ n := by linarith
          exact_mod_cast hnat
        push_cast
        linarith
      exact ⟨m + 1, d, d + 1, hrep, hm1_bound,
        sq_le_self_add_two_sqrt hd_sq, sq_le_self_add_two_sqrt hd1_sq⟩
  · have hk1_le_m : k + 1 ≤ m := by linarith
    have hk_le_m : k ≤ m := by linarith
    have hrep : n = m ^ 2 + (k + 1) ^ 2 - k ^ 2 := by
      refine Nat.eq_sub_of_add_eq ?_
      calc
        n + k ^ 2 = (m ^ 2 + (2 * k + 1)) + k ^ 2 := by rw [← hmr, hk]
        _ = m ^ 2 + (k + 1) ^ 2 := by ring
    have hk1_sq : (k + 1) ^ 2 ≤ n := (Nat.pow_le_pow_left hk1_le_m 2).trans hm_sq
    have hk_sq : k ^ 2 ≤ n := (Nat.pow_le_pow_left hk_le_m 2).trans hm_sq
    exact ⟨m, k + 1, k, hrep, sq_le_self_add_two_sqrt hm_sq,
      sq_le_self_add_two_sqrt hk1_sq, sq_le_self_add_two_sqrt hk_sq⟩

end Erdos1148
