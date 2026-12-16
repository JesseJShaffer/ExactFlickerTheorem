import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #148 — Catalan–Larcombe–French Hankel Determinants (`OEIS/53175.lean`)

Full pure-discrete formalization of Zhi-Wei Sun's (2013) conjecture, proved by Zhu & Sun (2018),
closing the sole unclaimed `research solved` target in `FormalConjectures/OEIS/53175.lean`:
- `conjecture`: for every `n : ℕ`, the `(n + 1) × (n + 1)` Hankel determinant `detP` of the
  Catalan–Larcombe–French sequence `a(n)` satisfies `2^(n(n+3)) ∣ detP`,
  `0 < detP / 2^(n(n+3))`, and `(detP / 2^(n(n+3))) % 2 = 1`.
-/

open Finset Matrix

namespace PegBoard148_OeisA053175CatalanLarcombeFrench

/-! ### Part 1: Exact upstream definitions -/

/-- Catalan–Larcombe–French sequence (`OEIS A053175`). -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 8
  | n + 2 =>
    let n' := n + 2
    (8 * (3 * n' ^ 2 - 3 * n' + 1) * a (n + 1) - 128 * (n' - 1) ^ 2 * a n) / (n' ^ 2)

/-- The `(n + 1) × (n + 1)` Hankel matrix with `(i, j)`-entry `a (i + j)`. -/
def hankelMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j : Fin (n + 1) => (a (i.val + j.val) : ℤ)

/-! ### Part 2: Closed form for `a n` via creative telescoping -/

private def clfTerm (n k : ℕ) : ℤ :=
  (n.choose (2 * k) : ℤ) * 8 ^ (n - 2 * k) * 4 ^ k * (Nat.choose (2 * k) k : ℤ) ^ 2

private def clfCert (n k : ℕ) : ℤ :=
  if k = 0 then 0
  else -4 * (k : ℤ) ^ 2 * ((n - 1).choose (2 * k - 1) : ℤ) *
    8 ^ (n - 2 * k) * 4 ^ k * (Nat.choose (2 * k) k : ℤ) ^ 2

private def clfSum (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), clfTerm n k

private lemma clfTerm_nonneg (n k : ℕ) : 0 ≤ clfTerm n k :=
  mul_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by norm_num) _))
    (pow_nonneg (by norm_num) _)) (sq_nonneg _)

private lemma choose_two_mul_succ_nat (k : ℕ) :
    (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
    Nat.choose_succ_succ (2 * k + 1) k
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    rw [← Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by linarith)]
    congr 1; linarith [Nat.sub_add_cancel (show k + 1 ≤ 2 * k + 1 by linarith)]
  have h2 : (k + 1) * (2 * k + 1).choose (k + 1) = (2 * k + 1) * (2 * k).choose k := by
    have h3 := Nat.choose_succ_right_eq (2 * k) k
    rw [show 2 * k - k = k by linarith [Nat.sub_add_cancel (show k ≤ 2 * k by linarith)]] at h3
    rw [Nat.choose_succ_succ (2 * k) k]; linarith
  rw [hsym] at h2; rw [h1, hsym]; linarith

private lemma choose_mul_sub_eq {m r : ℕ} (hr : r ≤ m) :
    (m - r) * m.choose r = m * (m - 1).choose r := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]; by_cases hrm : r ≤ m
    · cases r with
      | zero => simp
      | succ r =>
        have h2 := Nat.choose_succ_right_eq m r; rw [Nat.succ_sub_succ, Nat.choose_succ_succ]
        have h2' : (r + 1) * m.choose (r + 1) = (m - r) * m.choose r := by linarith
        refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) ?_
        calc (r + 1) * ((m - r) * (m.choose r + m.choose (r + 1)))
            = ((r + 1) + (m - r)) * ((m - r) * m.choose r) := by linarith [congrArg (fun x => (m - r) * x) h2']
          _ = (m + 1) * ((r + 1) * m.choose (r + 1)) := by
                rw [show (r + 1) + (m - r) = m + 1 by linarith [Nat.sub_add_cancel (le_trans (Nat.le_succ r) hrm)], h2']
          _ = (r + 1) * ((m + 1) * m.choose (r + 1)) := by ring
    · have hreq : r = m + 1 := le_antisymm hr (lt_of_not_ge hrm); subst hreq; simp

private lemma choose_mul_eq_succ {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    r * m.choose r = m * (m - 1).choose (r - 1) := by
  cases m with | zero => linarith | succ m =>
  cases r with | zero => linarith | succ r =>
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; by_cases hrm : r ≤ m
  · have h1 := Nat.choose_succ_right_eq m r; rw [Nat.choose_succ_succ]
    calc (r + 1) * (m.choose r + m.choose (r + 1)) = ((r + 1) + (m - r)) * m.choose r := by linarith
      _ = (m + 1) * m.choose r := by rw [show (r + 1) + (m - r) = m + 1 by linarith [Nat.sub_add_cancel hrm]]
  · rw [Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ (lt_of_not_ge hrm)), Nat.choose_eq_zero_of_lt (lt_of_not_ge hrm)]; simp

private lemma clf_telescope_main {n k : ℕ} (hle2 : 2 * k + 2 ≤ n) :
    (n : ℤ) ^ 2 * clfTerm n k - 8 * (3 * (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1) * clfTerm (n - 1) k +
      128 * ((n : ℤ) - 1) ^ 2 * clfTerm (n - 2) k = clfCert n (k + 1) - clfCert n k := by
  have hn : 2 ≤ n := by linarith
  have hle : 2 * k ≤ n := by linarith
  set d : ℕ := n - 2 * k - 2
  have hn_eq : n = 2 * k + 2 + d := by
    linarith [Nat.sub_add_cancel hle, Nat.sub_add_cancel (show 2 ≤ n - 2 * k by linarith [Nat.sub_add_cancel hle])]
  have hsub0 : n - 2 * k = d + 2 := by linarith [Nat.sub_add_cancel hle]
  have hsub1 : n - 1 - 2 * k = d + 1 := by
    have := Nat.sub_add_cancel (show 1 ≤ n by linarith)
    linarith [Nat.sub_add_cancel (show 2 * k ≤ n - 1 by linarith)]
  have hsub2 : n - 2 - 2 * k = d := by
    have := Nat.sub_add_cancel hn; linarith [Nat.sub_add_cancel (show 2 * k ≤ n - 2 by linarith)]
  have hsub_next : n - 2 * (k + 1) = d := by linarith [Nat.sub_add_cancel (show 2 * (k + 1) ≤ n by linarith)]
  set C : ℤ := ((n - 2).choose (2 * k) : ℤ); set B : ℤ := ((2 * k).choose k : ℤ)
  have hC1 : ((d + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k) : ℤ) = ((n - 1 : ℕ) : ℤ) * C := by
    have hnat := choose_mul_sub_eq (m := n - 1) (r := 2 * k) (by linarith [Nat.sub_add_cancel (show 1 ≤ n by linarith)])
    have hnn : n - 1 - 1 = n - 2 := by
      linarith [Nat.sub_add_cancel (show 1 ≤ n by linarith), Nat.sub_add_cancel hn,
        Nat.sub_add_cancel (show 1 ≤ n - 1 by linarith [Nat.sub_add_cancel (show 1 ≤ n by linarith)])]
    rw [hsub1, hnn] at hnat; dsimp only [C]; exact_mod_cast hnat
  have hC0 : ((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * (n.choose (2 * k) : ℤ) = (n : ℤ) * ((n - 1 : ℕ) : ℤ) * C := by
    have hnat := choose_mul_sub_eq (m := n) (r := 2 * k) hle; rw [hsub0] at hnat
    have hZ : ((d + 2 : ℕ) : ℤ) * (n.choose (2 * k) : ℤ) = (n : ℤ) * ((n - 1).choose (2 * k) : ℤ) := by exact_mod_cast hnat
    calc _ = ((d + 1 : ℕ) : ℤ) * (((d + 2 : ℕ) : ℤ) * (n.choose (2 * k) : ℤ)) := by ring
      _ = (n : ℤ) * (((d + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k) : ℤ)) := by rw [hZ]; ring
      _ = _ := by rw [hC1]; ring
  have hGnext : ((k + 1 : ℕ) : ℤ) ^ 2 * ((n - 1).choose (2 * (k + 1) - 1) : ℤ) *
      ((2 * (k + 1)).choose (k + 1) : ℤ) ^ 2 = 4 * (2 * (k : ℤ) + 1) * ((n - 1 : ℕ) : ℤ) * C * B ^ 2 := by
    have hstep1 : ((2 * k + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k + 1) : ℤ) =
        ((d + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k) : ℤ) := by
      have := Nat.choose_succ_right_eq (n - 1) (2 * k); rw [hsub1] at this
      exact_mod_cast (show (2 * k + 1) * (n - 1).choose (2 * k + 1) = (d + 1) * (n - 1).choose (2 * k) by linarith)
    have hstep2 : ((k + 1 : ℕ) : ℤ) * ((2 * k + 2).choose (k + 1) : ℤ) = 2 * (2 * (k : ℤ) + 1) * B := by
      dsimp only [B]; exact_mod_cast choose_two_mul_succ_nat k
    have h2k1 : 2 * (k + 1) - 1 = 2 * k + 1 := by rw [mul_add]; simp
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2k1, h2k2]
    apply mul_left_cancel₀ (ne_of_gt (show (0 : ℤ) < 2 * (k : ℤ) + 1 by linarith [Int.natCast_nonneg k]))
    calc (2 * (k : ℤ) + 1) * (((k + 1 : ℕ) : ℤ) ^ 2 * ((n - 1).choose (2 * k + 1) : ℤ) * ((2 * k + 2).choose (k + 1) : ℤ) ^ 2)
        = (((2 * k + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k + 1) : ℤ)) * (((k + 1 : ℕ) : ℤ) * ((2 * k + 2).choose (k + 1) : ℤ)) ^ 2 := by push_cast; ring
      _ = (((n - 1 : ℕ) : ℤ) * C) * (2 * (2 * (k : ℤ) + 1) * B) ^ 2 := by rw [hstep1, hstep2, hC1]
      _ = _ := by ring
  have hGcur : ((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * clfCert n k =
      -4 * (k : ℤ) ^ 2 * (2 * (k : ℤ)) * ((n - 1 : ℕ) : ℤ) * C * 8 ^ (d + 2) * 4 ^ k * B ^ 2 := by
    unfold clfCert; by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte, hsub0]
      have hrel : (2 * (k : ℤ)) * (n.choose (2 * k) : ℤ) = (n : ℤ) * ((n - 1).choose (2 * k - 1) : ℤ) := by
        exact_mod_cast choose_mul_eq_succ (by linarith) (by linarith [Nat.pos_of_ne_zero hk0])
      have hCprev : ((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k - 1) : ℤ) =
          2 * (k : ℤ) * ((n - 1 : ℕ) : ℤ) * C := by
        apply mul_left_cancel₀ (ne_of_gt (Int.natCast_pos.mpr (by linarith : 0 < n)))
        calc (n : ℤ) * (((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k - 1) : ℤ))
            = ((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * ((n : ℤ) * ((n - 1).choose (2 * k - 1) : ℤ)) := by ring
          _ = 2 * (k : ℤ) * (((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * (n.choose (2 * k) : ℤ)) := by rw [← hrel]; ring
          _ = (n : ℤ) * (2 * (k : ℤ) * ((n - 1 : ℕ) : ℤ) * C) := by rw [hC0]; ring
      calc _ = -4 * (k : ℤ) ^ 2 * (((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k - 1) : ℤ)) * 8 ^ (d + 2) * 4 ^ k * B ^ 2 := by ring
        _ = _ := by rw [hCprev]; ring
  have hGnext_val : clfCert n (k + 1) = -4 * (4 * (2 * (k : ℤ) + 1) * ((n - 1 : ℕ) : ℤ) * C * B ^ 2) * 8 ^ d * 4 ^ (k + 1) := by
    unfold clfCert; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hsub_next]
    calc _ = -4 * (((k + 1 : ℕ) : ℤ) ^ 2 * ((n - 1).choose (2 * (k + 1) - 1) : ℤ) * ((2 * (k + 1)).choose (k + 1) : ℤ) ^ 2) * 8 ^ d * 4 ^ (k + 1) := by ring
      _ = _ := by rw [hGnext]
  apply mul_left_cancel₀ (ne_of_gt (mul_pos (Int.natCast_pos.mpr (Nat.succ_pos (d + 1))) (Int.natCast_pos.mpr (Nat.succ_pos d))))
  have hF0 : ((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * clfTerm n k = (n : ℤ) * ((n - 1 : ℕ) : ℤ) * C * 8 ^ (d + 2) * 4 ^ k * B ^ 2 := by
    unfold clfTerm; rw [hsub0, ← hC0]; ring
  have hF1 : ((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * clfTerm (n - 1) k = ((d + 2 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * C * 8 ^ (d + 1) * 4 ^ k * B ^ 2 := by
    unfold clfTerm; rw [hsub1]
    calc _ = ((d + 2 : ℕ) : ℤ) * (((d + 1 : ℕ) : ℤ) * ((n - 1).choose (2 * k) : ℤ)) * 8 ^ (d + 1) * 4 ^ k * B ^ 2 := by ring
      _ = _ := by rw [hC1]; ring
  have hF2 : clfTerm (n - 2) k = C * 8 ^ d * 4 ^ k * B ^ 2 := by unfold clfTerm; rw [hsub2]
  have hn_cast : (n : ℤ) = 2 * (k : ℤ) + 2 + (d : ℤ) := by exact_mod_cast hn_eq
  have hn1_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub (by linarith)]; norm_num
  rw [mul_sub, mul_add, mul_sub]
  have hL0 : ((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * ((n : ℤ) ^ 2 * clfTerm n k) = (n : ℤ) ^ 2 * (((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * clfTerm n k) := by ring
  have hL1 : ((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * (8 * (3 * (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1) * clfTerm (n - 1) k) =
      8 * (3 * (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1) * (((d + 2 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * clfTerm (n - 1) k) := by ring
  rw [hL0, hL1, hF0, hF1, hF2, hGcur, hGnext_val, hn1_cast, hn_cast]; push_cast; ring

private lemma clf_telescope {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (n : ℤ) ^ 2 * clfTerm n k - 8 * (3 * (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1) * clfTerm (n - 1) k +
      128 * ((n : ℤ) - 1) ^ 2 * clfTerm (n - 2) k = clfCert n (k + 1) - clfCert n k := by
  by_cases hle2 : 2 * k + 2 ≤ n
  · exact clf_telescope_main hle2
  · have hlt2 : n < 2 * k + 2 := lt_of_not_ge hle2
    have hn1_sub := Nat.sub_add_cancel (show 1 ≤ n by linarith); have hn2_sub := Nat.sub_add_cancel hn
    have h4 : (n - 1).choose (2 * (k + 1) - 1) = 0 := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by rw [mul_add]; simp]; exact Nat.choose_eq_zero_of_lt (by linarith)
    by_cases hgt : n < 2 * k
    · have hk_ne : k ≠ 0 := fun h => by subst h; linarith
      have h6 : (n - 1).choose (2 * k - 1) = 0 := Nat.choose_eq_zero_of_lt (by
        linarith [Nat.sub_add_cancel (show 1 ≤ 2 * k by linarith [Nat.pos_of_ne_zero hk_ne])])
      unfold clfTerm clfCert
      simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by linarith : n - 1 < 2 * k),
        Nat.choose_eq_zero_of_lt (by linarith : n - 2 < 2 * k), h4, hk_ne, h6]
    · have hle : 2 * k ≤ n := le_of_not_gt hgt
      have hk_ne : k ≠ 0 := fun h => by subst h; linarith
      have h3 : (n - 2).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by linarith)
      by_cases heq0 : 2 * k = n
      · have h1 : n.choose (2 * k) = 1 := by rw [heq0, Nat.choose_self]
        have h2 : (n - 1).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by linarith)
        have h5 : (n - 1).choose (2 * k - 1) = 1 := by rw [heq0, Nat.choose_self]
        have h0sub : n - 2 * k = 0 := by rw [heq0, Nat.sub_self]
        have hn2k : (n : ℤ) = 2 * (k : ℤ) := by exact_mod_cast heq0.symm
        unfold clfTerm clfCert
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hk_ne, h1, h2, h3, h4, h5, h0sub, pow_zero]
        push_cast; rw [hn2k]; ring
      · have heq1 : 2 * k + 1 = n := le_antisymm (Nat.succ_le_of_lt (lt_of_le_of_ne hle heq0)) (Nat.le_of_lt_succ hlt2)
        have hn_sub1 : n - 1 = 2 * k := by linarith
        have hn_sub2k : n - 2 * k = 1 := by linarith [Nat.sub_add_cancel hle]
        have h1 : n.choose (2 * k) = n := by
          rw [← heq1, ← Nat.choose_symm (by linarith : 2 * k ≤ 2 * k + 1), show 2 * k + 1 - 2 * k = 1 by simp, Nat.choose_one_right]
        have h2 : (n - 1).choose (2 * k) = 1 := by rw [hn_sub1, Nat.choose_self]
        have h5 : (n - 1).choose (2 * k - 1) = 2 * k := by
          have hk1 : 1 ≤ 2 * k := by linarith [Nat.pos_of_ne_zero hk_ne]
          rw [hn_sub1, ← Nat.choose_symm (Nat.sub_le _ 1),
            show 2 * k - (2 * k - 1) = 1 by linarith [Nat.sub_add_cancel hk1, Nat.sub_add_cancel (Nat.sub_le (2 * k) 1)],
            Nat.choose_one_right]
        have h1sub : n - 1 - 2 * k = 0 := by rw [hn_sub1, Nat.sub_self]
        have hn2k1 : (n : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast heq1.symm
        unfold clfTerm clfCert
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hk_ne, h1, h2, h3, h4, h5, hn_sub2k, h1sub, pow_zero, pow_one]
        push_cast; rw [hn2k1]; ring

private lemma clfSum_recurrence (n : ℕ) :
    ((n + 2 : ℕ) : ℤ) ^ 2 * clfSum (n + 2) =
      8 * (3 * ((n + 2 : ℕ) : ℤ) ^ 2 - 3 * ((n + 2 : ℕ) : ℤ) + 1) * clfSum (n + 1) -
        128 * ((n + 1 : ℕ) : ℤ) ^ 2 * clfSum n := by
  have hsum_ext : ∀ m : ℕ, m ≤ n + 2 → clfSum m = ∑ k ∈ Finset.range (n + 3), clfTerm m k := fun m hm => by
    unfold clfSum
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hnm => ?_
    unfold clfTerm; rw [Nat.choose_eq_zero_of_lt (by have := le_of_not_gt (mt mem_range.mpr hnm); linarith)]; simp
  rw [hsum_ext (n + 2) (le_refl _), hsum_ext (n + 1) (by linarith), hsum_ext n (by linarith)]
  have htel : ∑ k ∈ Finset.range (n + 3),
      (((n + 2 : ℕ) : ℤ) ^ 2 * clfTerm (n + 2) k - 8 * (3 * ((n + 2 : ℕ) : ℤ) ^ 2 - 3 * ((n + 2 : ℕ) : ℤ) + 1) * clfTerm (n + 1) k +
        128 * (((n + 2 : ℕ) : ℤ) - 1) ^ 2 * clfTerm n k) =
      ∑ k ∈ Finset.range (n + 3), (clfCert (n + 2) (k + 1) - clfCert (n + 2) k) :=
    Finset.sum_congr rfl fun k _ => by simpa using clf_telescope (n := n + 2) (by linarith) k
  rw [Finset.sum_range_sub (clfCert (n + 2)) (n + 3)] at htel
  have htop : clfCert (n + 2) (n + 3) = 0 := by
    unfold clfCert
    have hch : (n + 1).choose (2 * (n + 3) - 1) = 0 := by
      rw [show 2 * (n + 3) - 1 = 2 * n + 5 by rw [mul_add]; simp]; exact Nat.choose_eq_zero_of_lt (by linarith)
    simp [hch]
  rw [htop, show clfCert (n + 2) 0 = 0 by simp [clfCert], sub_zero] at htel
  have hexp : ∑ k ∈ Finset.range (n + 3),
      (((n + 2 : ℕ) : ℤ) ^ 2 * clfTerm (n + 2) k - 8 * (3 * ((n + 2 : ℕ) : ℤ) ^ 2 - 3 * ((n + 2 : ℕ) : ℤ) + 1) * clfTerm (n + 1) k +
        128 * (((n + 2 : ℕ) : ℤ) - 1) ^ 2 * clfTerm n k) =
      ((n + 2 : ℕ) : ℤ) ^ 2 * (∑ k ∈ Finset.range (n + 3), clfTerm (n + 2) k) -
        8 * (3 * ((n + 2 : ℕ) : ℤ) ^ 2 - 3 * ((n + 2 : ℕ) : ℤ) + 1) * (∑ k ∈ Finset.range (n + 3), clfTerm (n + 1) k) +
        128 * ((n + 1 : ℕ) : ℤ) ^ 2 * (∑ k ∈ Finset.range (n + 3), clfTerm n k) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; push_cast; ring
  linarith

private lemma a_eq_clfSum : ∀ n : ℕ, (a n : ℤ) = clfSum n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [a, clfSum, clfTerm]
    | 1 => simp [a, clfSum, clfTerm, Finset.sum_range_succ]
    | n + 2 =>
      have hrec := clfSum_recurrence n; rw [← ih (n + 1) (by linarith), ← ih n (by linarith)] at hrec
      set S := (clfSum (n + 2)).toNat
      have hS_cast : (S : ℤ) = clfSum (n + 2) := Int.toNat_of_nonneg (Finset.sum_nonneg fun k _ => clfTerm_nonneg (n + 2) k)
      have hnat_eq : (n + 2) ^ 2 * S + 128 * (n + 1) ^ 2 * a n = 8 * (3 * (n + 2) ^ 2 - 3 * (n + 2) + 1) * a (n + 1) := by
        have hle3 : 3 * (n + 2) ≤ 3 * (n + 2) ^ 2 := by nlinarith
        have hZ : (((n + 2) ^ 2 * S + 128 * (n + 1) ^ 2 * a n : ℕ) : ℤ) =
            ((8 * (3 * (n + 2) ^ 2 - 3 * (n + 2) + 1) * a (n + 1) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hle3] at hrec ⊢; rw [hS_cast]; linarith
        exact_mod_cast hZ
      have ha_def : a (n + 2) = (8 * (3 * (n + 2) ^ 2 - 3 * (n + 2) + 1) * a (n + 1) - 128 * (n + 1) ^ 2 * a n) / ((n + 2) ^ 2) := by simp [a]
      rw [ha_def, ← hnat_eq, Nat.add_sub_cancel, Nat.mul_div_right S (pow_pos (Nat.succ_pos _) 2)]; exact hS_cast

/-! ### Part 3: Pascal congruence and even/odd block decomposition -/

private def bZ (m : ℕ) : ℤ := if m % 2 = 0 then 4 ^ (m / 2) * (m.choose (m / 2) : ℤ) ^ 2 else 0

private lemma a_eq_pascal_bZ (n : ℕ) :
    (a n : ℤ) = ∑ r ∈ Finset.range (n + 1), (n.choose r : ℤ) * 8 ^ (n - r) * bZ r := by
  rw [a_eq_clfSum n]; unfold clfSum
  have hfilt : (∑ r ∈ Finset.range (n + 1), (n.choose r : ℤ) * 8 ^ (n - r) * bZ r) =
      ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r % 2 = 0),
        (n.choose r : ℤ) * 8 ^ (n - r) * 4 ^ (r / 2) * (r.choose (r / 2) : ℤ) ^ 2 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by unfold bZ; split_ifs <;> ring
  rw [hfilt]
  have hsub : (Finset.range (n + 1)).filter (fun r => r % 2 = 0) =
      ((Finset.range (n + 1)).filter (fun k => 2 * k ≤ n)).image (fun k => 2 * k) := by
    ext r; simp only [mem_filter, mem_range, mem_image]
    exact ⟨fun ⟨hr, h0⟩ => ⟨r / 2, ⟨by linarith [Nat.div_le_self r 2], by linarith [Nat.div_add_mod r 2]⟩, by linarith [Nat.div_add_mod r 2]⟩,
      fun ⟨k, ⟨_, h2k⟩, hr⟩ => hr ▸ ⟨by linarith, Nat.mul_mod_right 2 k⟩⟩
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => by linarith)]
  have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 2 * k ≤ n), clfTerm n k = ∑ k ∈ Finset.range (n + 1), clfTerm n k :=
    Finset.sum_subset (filter_subset _ _) fun k hk hnot => by
      unfold clfTerm; rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge fun hle => hnot (mem_filter.mpr ⟨hk, hle⟩))]; simp
  rw [← h1]; exact Finset.sum_congr rfl fun k _ => by unfold clfTerm; rw [Nat.mul_div_right k (by norm_num : 0 < 2)]

private def pascalMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => (i.val.choose j.val : ℤ) * 8 ^ (i.val - j.val)

private def hbMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => bZ (i.val + j.val)

private lemma pascalMat_det (n : ℕ) : (pascalMat n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (pascalMat n) (fun i j hij => by
    have hlt : i.val < j.val := hij
    simp only [pascalMat, of_apply, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul])]
  exact Finset.prod_eq_one fun i _ => by simp [pascalMat, Nat.choose_self]

private lemma hankel_eq_pascal_mul (n : ℕ) :
    hankelMatrix n = pascalMat n * hbMat n * (pascalMat n)ᵀ := by
  ext i j; rw [Matrix.mul_apply]
  have hexp : ∀ l : Fin (n + 1), (pascalMat n * hbMat n) i l * (pascalMat n)ᵀ l j =
      ∑ r : Fin (n + 1), (i.val.choose r.val : ℤ) * 8 ^ (i.val - r.val) * bZ (r.val + l.val) *
        ((j.val.choose l.val : ℤ) * 8 ^ (j.val - l.val)) := fun _ => by rw [Matrix.mul_apply, Finset.sum_mul]; rfl
  simp only [hexp]; rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (n + 1),
      (∑ l : Fin (n + 1), (i.val.choose r.val : ℤ) * 8 ^ (i.val - r.val) * bZ (r.val + l.val) *
        ((j.val.choose l.val : ℤ) * 8 ^ (j.val - l.val))) =
      ∑ l ∈ Finset.range (j.val + 1), (i.val.choose r.val : ℤ) * 8 ^ (i.val - r.val) * bZ (r.val + l) *
        ((j.val.choose l : ℤ) * 8 ^ (j.val - l)) := fun r => by
    rw [Fin.sum_univ_eq_sum_range (fun l => (i.val.choose r.val : ℤ) * 8 ^ (i.val - r.val) *
      bZ (r.val + l) * ((j.val.choose l : ℤ) * 8 ^ (j.val - l)))]; symm
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) fun l _ hnot => by
      rw [Nat.choose_eq_zero_of_lt (Nat.le_of_not_lt (mt mem_range.mpr hnot))]; simp
  simp only [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ l ∈ Finset.range (j.val + 1),
    (i.val.choose r : ℤ) * 8 ^ (i.val - r) * bZ (r + l) * ((j.val.choose l : ℤ) * 8 ^ (j.val - l)))]
  have houter : (∑ r ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (j.val + 1),
      (i.val.choose r : ℤ) * 8 ^ (i.val - r) * bZ (r + l) * ((j.val.choose l : ℤ) * 8 ^ (j.val - l))) =
      ∑ r ∈ Finset.range (i.val + 1), ∑ l ∈ Finset.range (j.val + 1),
        (i.val.choose r : ℤ) * 8 ^ (i.val - r) * bZ (r + l) * ((j.val.choose l : ℤ) * 8 ^ (j.val - l)) := by
    symm; exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun r _ hnot =>
      Finset.sum_eq_zero fun _ _ => by rw [Nat.choose_eq_zero_of_lt (Nat.le_of_not_lt (mt mem_range.mpr hnot))]; simp
  rw [houter]; simp only [hankelMatrix, of_apply, a_eq_pascal_bZ]
  have hdiag : (∑ m ∈ Finset.range (i.val + j.val + 1),
      (∑ r ∈ Finset.range (m + 1), (i.val.choose r : ℤ) * (j.val.choose (m - r) : ℤ)) * 8 ^ (i.val + j.val - m) * bZ m) =
      ∑ r ∈ Finset.range (i.val + 1), ∑ l ∈ Finset.range (j.val + 1),
        (i.val.choose r : ℤ) * 8 ^ (i.val - r) * bZ (r + l) * ((j.val.choose l : ℤ) * 8 ^ (j.val - l)) := by
    have h1 : ∀ m ∈ Finset.range (i.val + j.val + 1),
        (∑ r ∈ Finset.range (m + 1), (i.val.choose r : ℤ) * (j.val.choose (m - r) : ℤ)) * 8 ^ (i.val + j.val - m) * bZ m =
        ∑ r ∈ Finset.range (i.val + 1), ∑ l ∈ Finset.range (j.val + 1),
          if r + l = m then (i.val.choose r : ℤ) * 8 ^ (i.val - r) * bZ (r + l) * ((j.val.choose l : ℤ) * 8 ^ (j.val - l)) else 0 := by
      intro m _; rw [Finset.sum_mul, Finset.sum_mul]
      have hterm : ∀ r ∈ Finset.range (i.val + 1),
          (∑ l ∈ Finset.range (j.val + 1),
            if r + l = m then (i.val.choose r : ℤ) * 8 ^ (i.val - r) * bZ (r + l) * ((j.val.choose l : ℤ) * 8 ^ (j.val - l)) else 0) =
          if r ≤ m then (i.val.choose r : ℤ) * (j.val.choose (m - r) : ℤ) * 8 ^ (i.val + j.val - m) * bZ m else 0 := by
        intro r hr; have hri := Nat.le_of_lt_succ (mem_range.mp hr)
        by_cases hrm : r ≤ m
        · simp only [hrm, ↓reduceIte]; by_cases hmrj : m - r ≤ j.val
          · rw [Finset.sum_eq_single (m - r)]
            · have hpow : (8 : ℤ) ^ (i.val - r) * (8 : ℤ) ^ (j.val - (m - r)) = (8 : ℤ) ^ (i.val + j.val - m) := by
                rw [← pow_add]; congr 1
                have hmle : m ≤ i.val + j.val := by linarith [Nat.sub_add_cancel hrm]
                linarith [Nat.sub_add_cancel hri, Nat.sub_add_cancel hmrj, Nat.sub_add_cancel hrm, Nat.sub_add_cancel hmle]
              simp only [Nat.add_sub_of_le hrm, ↓reduceIte]
              calc _ = (i.val.choose r : ℤ) * (j.val.choose (m - r) : ℤ) * (8 ^ (i.val - r) * 8 ^ (j.val - (m - r))) * bZ m := by ring
                _ = _ := by rw [hpow]
            · intro l _ hne; exact ite_eq_right_iff.mpr fun heq => absurd (by linarith [Nat.sub_add_cancel hrm]) hne
            · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hmrj)) hnot
          · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hmrj)]; simp only [Nat.cast_zero, mul_zero, zero_mul]
            exact Finset.sum_eq_zero fun l hl => ite_eq_right_iff.mpr fun heq => by
              have := Nat.le_of_lt_succ (mem_range.mp hl); linarith [Nat.sub_add_cancel hrm]
        · simp only [hrm, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun _ => by linarith
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hf : (Finset.range (i.val + 1)).filter (· ≤ m) = (Finset.range (m + 1)).filter (· ≤ i.val) := by
        ext r; simp only [mem_filter, mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.lt_succ_of_le h2, Nat.le_of_lt_succ h1⟩, fun ⟨h1, h2⟩ => ⟨Nat.lt_succ_of_le h2, Nat.le_of_lt_succ h1⟩⟩
      rw [hf]; symm; exact Finset.sum_subset (filter_subset _ _) fun r hr hnot => by
        rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge fun hle => hnot (mem_filter.mpr ⟨hr, hle⟩))]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_eq_single (r + l)]
    · simp
    · intro m _ hne; exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
    · intro hnot; exact absurd (mem_range.mpr (by linarith [mem_range.mp hr, mem_range.mp hl])) hnot
  rw [← hdiag]; refine Finset.sum_congr rfl fun m _ => ?_
  have hnat := Nat.add_choose_eq i.val j.val m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => i.val.choose a * j.val.choose b)] at hnat
  have hz : ((i.val + j.val).choose m : ℤ) = ∑ r ∈ Finset.range (m + 1), (i.val.choose r : ℤ) * (j.val.choose (m - r) : ℤ) := by exact_mod_cast hnat
  rw [hz]

private def evenOddEquiv (n : ℕ) : Fin (n / 2 + 1) ⊕ Fin ((n + 1) / 2) ≃ Fin (n + 1) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by have := Nat.le_of_lt_succ i.isLt; linarith [Nat.mul_div_le n 2]⟩
    | Sum.inr j => ⟨2 * j.val + 1, by have : j.val + 1 ≤ (n + 1) / 2 := j.isLt; linarith [Nat.mul_div_le (n + 1) 2]⟩
  invFun k :=
    if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by linarith [Nat.div_le_div_right (c := 2) (Nat.le_of_lt_succ k.isLt)]⟩
    else Sum.inr ⟨k.val / 2, by
      have h1 : k.val % 2 = 1 := le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt k.val (by norm_num))) (Nat.pos_of_ne_zero h)
      linarith [Nat.div_add_mod k.val 2, Nat.div_add_mod (n + 1) 2, Nat.mod_lt (n + 1) (by norm_num : 0 < 2), k.isLt]⟩
  left_inv x := by
    cases x with
    | inl i => simp [Nat.mul_mod_right, Nat.mul_div_right i.val (by norm_num : 0 < 2)]
    | inr j => simp [show (2 * j.val + 1) / 2 = j.val by rw [Nat.mul_add_div (by norm_num : 0 < 2)]; simp]
  right_inv k := by
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceDIte]; apply Fin.ext; linarith [Nat.div_add_mod k.val 2]
    · simp only [h, ↓reduceDIte]
      have h1 : k.val % 2 = 1 := le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt k.val (by norm_num))) (Nat.pos_of_ne_zero h)
      apply Fin.ext; linarith [Nat.div_add_mod k.val 2]

private def redE (p : ℕ) : Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 0 then 2 * ((2 * j.val - 1).choose (j.val - 1) : ℤ) ^ 2
    else if j.val = 0 then 2 * ((2 * i.val - 1).choose (i.val - 1) : ℤ) ^ 2
    else ((2 * (i.val + j.val) - 1).choose (i.val + j.val - 1) : ℤ) ^ 2

private def redO (q : ℕ) : Matrix (Fin q) (Fin q) ℤ :=
  Matrix.of fun i j => ((2 * (i.val + j.val) + 1).choose (i.val + j.val) : ℤ) ^ 2

private lemma choose_two_mul_eq_two_mul {m : ℕ} (hm : 1 ≤ m) :
    (2 * m).choose m = 2 * (2 * m - 1).choose (m - 1) :=
  Nat.eq_of_mul_eq_mul_left hm (by linarith [choose_mul_eq_succ (m := 2 * m) (r := m) (by linarith) hm])

private lemma sum_two_mul_fin (k : ℕ) : ∑ i : Fin k, (2 * i.val) = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
    cases k with | zero => simp | succ k => simp; ring

private lemma hankel_det_factored (n : ℕ) :
    (hankelMatrix n).det = (2 : ℤ) ^ (n * (n + 3)) * ((redE (n / 2 + 1)).det * (redO ((n + 1) / 2)).det) := by
  have h1 : (hankelMatrix n).det = (hbMat n).det := by
    rw [hankel_eq_pascal_mul n, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, pascalMat_det n, one_mul, mul_one]
  rw [h1, (Matrix.det_reindex_self (evenOddEquiv n).symm (hbMat n)).symm, Matrix.reindex_apply, Equiv.symm_symm]
  set p := n / 2 + 1; set q := (n + 1) / 2
  let BE : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun i j => 4 ^ (i.val + j.val) * ((2 * (i.val + j.val)).choose (i.val + j.val) : ℤ) ^ 2
  let BO : Matrix (Fin q) (Fin q) ℤ := Matrix.of fun i j => 4 ^ (i.val + j.val + 1) * ((2 * (i.val + j.val + 1)).choose (i.val + j.val + 1) : ℤ) ^ 2
  have hblocks : (hbMat n).submatrix (evenOddEquiv n) (evenOddEquiv n) = Matrix.fromBlocks BE 0 0 BO := by
    ext x y; cases x with
    | inl i => cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, hbMat, of_apply, evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, BE, bZ]
        rw [show 2 * i.val + 2 * j.val = 2 * (i.val + j.val) by ring, Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num)]; simp
      | inr j =>
        simp only [Matrix.submatrix_apply, hbMat, of_apply, evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, bZ]
        have hodd : (2 * i.val + (2 * j.val + 1)) % 2 ≠ 0 := by rw [show 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 by ring, Nat.mul_add_mod]; norm_num
        simp only [hodd, ↓reduceIte]
    | inr i => cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, hbMat, of_apply, evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, bZ]
        have hodd : (2 * i.val + 1 + 2 * j.val) % 2 ≠ 0 := by rw [show 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 by ring, Nat.mul_add_mod]; norm_num
        simp only [hodd, ↓reduceIte]
      | inr j =>
        simp only [Matrix.submatrix_apply, hbMat, of_apply, evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, BO, bZ]
        rw [show 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val + 1) by ring, Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num)]; simp
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁]
  let DE : Matrix (Fin p) (Fin p) ℤ := Matrix.diagonal fun i => (2 : ℤ) ^ (2 * i.val + if i.val = 0 then 0 else 1)
  let DO : Matrix (Fin q) (Fin q) ℤ := Matrix.diagonal fun i => (2 : ℤ) ^ (2 * i.val + 2)
  have hBE : BE = DE * redE p * DE := by
    ext i j; simp only [BE, DE, redE, Matrix.mul_diagonal, Matrix.diagonal_mul, of_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · have hch : ((2 * j.val).choose j.val : ℤ) = 2 * ((2 * j.val - 1).choose (j.val - 1) : ℤ) := by exact_mod_cast choose_two_mul_eq_two_mul (Nat.pos_of_ne_zero hj)
      simp only [hi, hj, and_false, ↓reduceIte, zero_add, mul_zero, pow_zero, one_mul, hch]
      rw [show (4 : ℤ) ^ j.val = (2 : ℤ) ^ (2 * j.val) by rw [pow_mul]; norm_num, pow_succ]; ring
    · have hch : ((2 * i.val).choose i.val : ℤ) = 2 * ((2 * i.val - 1).choose (i.val - 1) : ℤ) := by exact_mod_cast choose_two_mul_eq_two_mul (Nat.pos_of_ne_zero hi)
      simp only [hi, hj, false_and, ↓reduceIte, add_zero, mul_zero, pow_zero, mul_one, hch]
      rw [show (4 : ℤ) ^ i.val = (2 : ℤ) ^ (2 * i.val) by rw [pow_mul]; norm_num, pow_succ]; ring
    · have hch : ((2 * (i.val + j.val)).choose (i.val + j.val) : ℤ) = 2 * ((2 * (i.val + j.val) - 1).choose (i.val + j.val - 1) : ℤ) := by
        exact_mod_cast choose_two_mul_eq_two_mul (by linarith [Nat.pos_of_ne_zero hi])
      simp only [hi, hj, and_false, ↓reduceIte, hch]
      rw [show (4 : ℤ) ^ (i.val + j.val) = (2 : ℤ) ^ (2 * i.val) * (2 : ℤ) ^ (2 * j.val) by
          rw [← pow_add, show 2 * i.val + 2 * j.val = 2 * (i.val + j.val) by ring, pow_mul]; norm_num, pow_succ, pow_succ]; ring
  have hBO : BO = DO * redO q * DO := by
    ext i j; simp only [BO, DO, redO, Matrix.mul_diagonal, Matrix.diagonal_mul, of_apply]
    have hch : ((2 * (i.val + j.val + 1)).choose (i.val + j.val + 1) : ℤ) = 2 * ((2 * (i.val + j.val) + 1).choose (i.val + j.val) : ℤ) := by
      have := choose_two_mul_eq_two_mul (m := i.val + j.val + 1) (Nat.succ_pos _)
      rw [show 2 * (i.val + j.val + 1) - 1 = 2 * (i.val + j.val) + 1 by rw [mul_add]; simp, Nat.add_sub_cancel] at this
      exact_mod_cast this
    rw [hch, show (4 : ℤ) ^ (i.val + j.val + 1) = (2 : ℤ) ^ (2 * i.val) * (2 : ℤ) ^ (2 * j.val) * 4 by
        rw [← pow_add, pow_succ, show 2 * i.val + 2 * j.val = 2 * (i.val + j.val) by ring, pow_mul]; norm_num, pow_add, pow_add]; ring
  rw [hBE, hBO, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hsumE : 2 * ∑ i : Fin p, (2 * i.val + if i.val = 0 then 0 else 1) = 2 * (n / 2) * (n / 2 + 2) := by
    dsimp only [p]; rw [Finset.sum_add_distrib, sum_two_mul_fin, Fin.sum_univ_succ]; simp [Fin.val_succ]; ring
  have hsumO : 2 * ∑ i : Fin q, (2 * i.val + 2) = 2 * q * (q + 1) := by
    rw [Finset.sum_add_distrib, sum_two_mul_fin, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    cases q with | zero => simp | succ q => simp; ring
  have hexp_tot : 2 * (n / 2) * (n / 2 + 2) + 2 * q * (q + 1) = n * (n + 3) := by
    dsimp only [q]; have hdm := Nat.div_add_mod n 2; have hdm1 := Nat.div_add_mod (n + 1) 2
    by_cases h0 : n % 2 = 0
    · have : (n + 1) % 2 = 1 := by rw [Nat.add_mod, h0]
      nlinarith
    · have h1 : n % 2 = 1 := le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num))) (Nat.pos_of_ne_zero h0)
      have : (n + 1) % 2 = 0 := by rw [Nat.add_mod, h1]
      nlinarith
  have hpow : (2 : ℤ) ^ (∑ i : Fin p, (2 * i.val + if i.val = 0 then 0 else 1)) * (2 : ℤ) ^ (∑ i : Fin p, (2 * i.val + if i.val = 0 then 0 else 1)) *
      ((2 : ℤ) ^ (∑ i : Fin q, (2 * i.val + 2)) * (2 : ℤ) ^ (∑ i : Fin q, (2 * i.val + 2))) = (2 : ℤ) ^ (n * (n + 3)) := by
    rw [← pow_add, ← pow_add, ← two_mul, ← two_mul, hsumE, hsumO, ← pow_add, hexp_tot]
  calc _ = ((2 : ℤ) ^ (∑ i : Fin p, (2 * i.val + if i.val = 0 then 0 else 1)) * (2 : ℤ) ^ (∑ i : Fin p, (2 * i.val + if i.val = 0 then 0 else 1)) *
        ((2 : ℤ) ^ (∑ i : Fin q, (2 * i.val + 2)) * (2 : ℤ) ^ (∑ i : Fin q, (2 * i.val + 2)))) * ((redE p).det * (redO q).det) := by ring
    _ = _ := by rw [hpow]

/-! ### Part 4: Chu–Vandermonde identities and oddness over `ZMod 2` -/

private lemma central_even_vandermonde (i j : ℕ) :
    (2 * (i + j)).choose (i + j) = (2 * i).choose i * (2 * j).choose j +
      2 * ∑ r ∈ Finset.Icc 1 (min i j), (2 * i).choose (i - r) * (2 * j).choose (j - r) := by
  have hv := Nat.add_choose_eq (2 * i) (2 * j) (i + j)
  rw [show 2 * i + 2 * j = 2 * (i + j) by ring,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (2 * i).choose a * (2 * j).choose b)] at hv
  rw [hv]; let f : ℕ → ℕ := fun a => (2 * i).choose a * (2 * j).choose (i + j - a)
  have hsplit : ∑ a ∈ Finset.range (i + j + 1), f a =
      f i + (∑ a ∈ (Finset.range (i + j + 1)).filter (· < i), f a) + ∑ a ∈ (Finset.range (i + j + 1)).filter (i < ·), f a := by
    have h1 := (Finset.add_sum_erase (s := Finset.range (i + j + 1)) f (a := i) (mem_range.mpr (by linarith))).symm
    have h2 : (Finset.range (i + j + 1)).erase i = (Finset.range (i + j + 1)).filter (· < i) ∪ (Finset.range (i + j + 1)).filter (i < ·) := by
      ext a; simp only [mem_erase, mem_range, mem_union, mem_filter]
      exact ⟨fun ⟨hne, hlt⟩ => (lt_or_gt_of_ne hne).imp (⟨hlt, ·⟩) (⟨hlt, ·⟩),
        fun h => h.elim (fun ⟨hlt, _⟩ => ⟨by linarith, hlt⟩) (fun ⟨hlt, _⟩ => ⟨by linarith, hlt⟩)⟩
    have hd : Disjoint ((Finset.range (i + j + 1)).filter (· < i)) ((Finset.range (i + j + 1)).filter (i < ·)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
    rw [h1, h2, Finset.sum_union hd]; ring
  have hlo : ∑ a ∈ (Finset.range (i + j + 1)).filter (· < i), f a =
      ∑ r ∈ Finset.Icc 1 (min i j), (2 * i).choose (i - r) * (2 * j).choose (j - r) := by
    rw [← Finset.sum_bij (s := Finset.Icc 1 i) (f := fun r => f (i - r)) (fun r _ => i - r)
      (fun r hr => mem_filter.mpr ⟨mem_range.mpr (by linarith [Nat.sub_le i r]), by linarith [(mem_Icc.mp hr).1, Nat.sub_add_cancel (mem_Icc.mp hr).2]⟩)
      (fun _ hr₁ _ hr₂ h => by linarith [Nat.sub_add_cancel (mem_Icc.mp hr₁).2, Nat.sub_add_cancel (mem_Icc.mp hr₂).2])
      (fun a ha => ⟨i - a, mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_filter.mp ha).2, Nat.sub_le i a⟩, Nat.sub_sub_self (le_of_lt (mem_filter.mp ha).2)⟩)
      (fun _ _ => rfl)]; symm
    refine (Finset.sum_congr rfl fun r hr => ?_).trans (Finset.sum_subset
      (fun r hr => mem_Icc.mpr ⟨(mem_Icc.mp hr).1, le_trans (mem_Icc.mp hr).2 (min_le_left i j)⟩) fun r hr hnot => ?_)
    · have hri := le_trans (mem_Icc.mp hr).2 (min_le_left i j); have hrj := le_trans (mem_Icc.mp hr).2 (min_le_right i j)
      have harg : i + j - (i - r) = j + r := by linarith [Nat.sub_add_cancel hri, Nat.sub_add_cancel (le_trans (Nat.sub_le i r) (Nat.le_add_right i j))]
      dsimp only [f]; rw [harg, ← Nat.choose_symm (show j + r ≤ 2 * j by linarith)]
      congr 2; linarith [Nat.sub_add_cancel (show j + r ≤ 2 * j by linarith), Nat.sub_add_cancel hrj]
    · have hrj : j < r := by by_contra hle; push Not at hle; exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, le_min (mem_Icc.mp hr).2 hle⟩)
      have hgt : 2 * j < i + j - (i - r) := by linarith [Nat.sub_add_cancel (mem_Icc.mp hr).2, Nat.sub_add_cancel (le_trans (Nat.sub_le i r) (Nat.le_add_right i j))]
      dsimp only [f]; rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
  have hhi : ∑ a ∈ (Finset.range (i + j + 1)).filter (i < ·), f a =
      ∑ r ∈ Finset.Icc 1 (min i j), (2 * i).choose (i - r) * (2 * j).choose (j - r) := by
    rw [← Finset.sum_bij (s := Finset.Icc 1 j) (f := fun r => f (i + r)) (fun r _ => i + r)
      (fun r hr => mem_filter.mpr ⟨mem_range.mpr (by linarith [(mem_Icc.mp hr).2]), by linarith [(mem_Icc.mp hr).1]⟩)
      (fun _ _ _ _ h => by linarith)
      (fun a ha => ⟨a - i, mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_filter.mp ha).2,
        by linarith [mem_range.mp (mem_filter.mp ha).1, Nat.sub_add_cancel (le_of_lt (mem_filter.mp ha).2)]⟩, Nat.add_sub_of_le (le_of_lt (mem_filter.mp ha).2)⟩)
      (fun _ _ => rfl)]; symm
    refine (Finset.sum_congr rfl fun r hr => ?_).trans (Finset.sum_subset
      (fun r hr => mem_Icc.mpr ⟨(mem_Icc.mp hr).1, le_trans (mem_Icc.mp hr).2 (min_le_right i j)⟩) fun r hr hnot => ?_)
    · have hri := le_trans (mem_Icc.mp hr).2 (min_le_left i j); have hrj := le_trans (mem_Icc.mp hr).2 (min_le_right i j)
      have harg : i + j - (i + r) = j - r := by linarith [Nat.sub_add_cancel (show i + r ≤ i + j by linarith), Nat.sub_add_cancel hrj]
      dsimp only [f]; rw [harg, ← Nat.choose_symm (show i + r ≤ 2 * i by linarith)]
      congr 2; linarith [Nat.sub_add_cancel (show i + r ≤ 2 * i by linarith), Nat.sub_add_cancel hri]
    · have hri : i < r := by by_contra hle; push Not at hle; exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, le_min hle (mem_Icc.mp hr).2⟩)
      dsimp only [f]; rw [Nat.choose_eq_zero_of_lt (by linarith : 2 * i < i + r), zero_mul]
  rw [hsplit, hlo, hhi]; dsimp only [f]; rw [Nat.add_sub_cancel_left]; ring

private lemma central_odd_vandermonde (i j : ℕ) :
    (2 * (i + j) + 1).choose (i + j) =
      ∑ r ∈ Finset.range (min i j + 1), (2 * i + 1).choose (i - r) * (2 * j + 1).choose (j - r) := by
  have h2 : 2 * (2 * (i + j) + 1).choose (i + j) = (2 * (i + j + 1)).choose (i + j + 1) := by
    have := choose_two_mul_eq_two_mul (m := i + j + 1) (Nat.succ_pos _)
    rw [show 2 * (i + j + 1) - 1 = 2 * (i + j) + 1 by rw [mul_add]; simp, Nat.add_sub_cancel] at this; exact this.symm
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2); rw [h2]
  have hv := Nat.add_choose_eq (2 * i + 1) (2 * j + 1) (i + j + 1)
  rw [show (2 * i + 1) + (2 * j + 1) = 2 * (i + j + 1) by ring,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (2 * i + 1).choose a * (2 * j + 1).choose b)] at hv
  rw [hv]; let f : ℕ → ℕ := fun a => (2 * i + 1).choose a * (2 * j + 1).choose (i + j + 1 - a)
  have hsplit : ∑ a ∈ Finset.range (i + j + 2), f a =
      (∑ a ∈ (Finset.range (i + j + 2)).filter (· ≤ i), f a) + ∑ a ∈ (Finset.range (i + j + 2)).filter (i < ·), f a := by
    have hd : Disjoint ((Finset.range (i + j + 2)).filter (· ≤ i)) ((Finset.range (i + j + 2)).filter (i < ·)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
    have hu : (Finset.range (i + j + 2)).filter (· ≤ i) ∪ (Finset.range (i + j + 2)).filter (i < ·) = Finset.range (i + j + 2) := by
      ext a; simp only [mem_union, mem_filter, mem_range]
      exact ⟨fun h => h.elim And.left And.left, fun h => (le_or_gt a i).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
    rw [← Finset.sum_union hd, hu]
  have hlo : ∑ a ∈ (Finset.range (i + j + 2)).filter (· ≤ i), f a =
      ∑ r ∈ Finset.range (min i j + 1), (2 * i + 1).choose (i - r) * (2 * j + 1).choose (j - r) := by
    rw [← Finset.sum_bij (s := Finset.range (i + 1)) (f := fun r => f (i - r)) (fun r _ => i - r)
      (fun r _ => mem_filter.mpr ⟨mem_range.mpr (by linarith [Nat.sub_le i r]), Nat.sub_le i r⟩)
      (fun _ hr₁ _ hr₂ h => by linarith [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hr₁)), Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hr₂))])
      (fun a ha => ⟨i - a, mem_range.mpr (by linarith [Nat.sub_le i a]), Nat.sub_sub_self (mem_filter.mp ha).2⟩)
      (fun _ _ => rfl)]; symm
    refine (Finset.sum_congr rfl fun r hr => ?_).trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left i j))) fun r hr hnot => ?_)
    · have hrm := Nat.le_of_lt_succ (mem_range.mp hr); have hri := le_trans hrm (min_le_left i j); have hrj := le_trans hrm (min_le_right i j)
      have harg : i + j + 1 - (i - r) = j + 1 + r := by linarith [Nat.sub_add_cancel hri, Nat.sub_add_cancel (show i - r ≤ i + j + 1 by linarith [Nat.sub_le i r])]
      dsimp only [f]; rw [harg, ← Nat.choose_symm (show j + 1 + r ≤ 2 * j + 1 by linarith)]
      congr 2; linarith [Nat.sub_add_cancel (show j + 1 + r ≤ 2 * j + 1 by linarith), Nat.sub_add_cancel hrj]
    · have hri := Nat.le_of_lt_succ (mem_range.mp hr)
      have hrj : j < r := by by_contra hle; push Not at hle; exact hnot (mem_range.mpr (Nat.lt_succ_of_le (le_min hri hle)))
      have hgt : 2 * j + 1 < i + j + 1 - (i - r) := by linarith [Nat.sub_add_cancel hri, Nat.sub_add_cancel (show i - r ≤ i + j + 1 by linarith [Nat.sub_le i r])]
      dsimp only [f]; rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
  have hhi : ∑ a ∈ (Finset.range (i + j + 2)).filter (i < ·), f a =
      ∑ r ∈ Finset.range (min i j + 1), (2 * i + 1).choose (i - r) * (2 * j + 1).choose (j - r) := by
    have hbij : ∑ r ∈ Finset.range (j + 1), f (i + 1 + r) = ∑ a ∈ (Finset.range (i + j + 2)).filter (i < ·), f a :=
      Finset.sum_bij (fun r _ => i + 1 + r)
        (fun r hr => mem_filter.mpr ⟨mem_range.mpr (by linarith [mem_range.mp hr]), by linarith⟩)
        (fun _ _ _ _ h => by linarith)
        (fun a ha => ⟨a - (i + 1), mem_range.mpr (by linarith [mem_range.mp (mem_filter.mp ha).1, Nat.sub_add_cancel (mem_filter.mp ha).2]), Nat.add_sub_of_le (mem_filter.mp ha).2⟩)
        (fun _ _ => rfl)
    rw [← hbij]; symm
    refine (Finset.sum_congr rfl fun r hr => ?_).trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right i j))) fun r hr hnot => ?_)
    · have hrm := Nat.le_of_lt_succ (mem_range.mp hr); have hri := le_trans hrm (min_le_left i j); have hrj := le_trans hrm (min_le_right i j)
      have harg : i + j + 1 - (i + 1 + r) = j - r := by linarith [Nat.sub_add_cancel (show i + 1 + r ≤ i + j + 1 by linarith), Nat.sub_add_cancel hrj]
      dsimp only [f]; rw [harg, ← Nat.choose_symm (show i + 1 + r ≤ 2 * i + 1 by linarith)]
      congr 2; linarith [Nat.sub_add_cancel (show i + 1 + r ≤ 2 * i + 1 by linarith), Nat.sub_add_cancel hri]
    · have hrj := Nat.le_of_lt_succ (mem_range.mp hr)
      have hri : i < r := by by_contra hle; push Not at hle; exact hnot (mem_range.mpr (Nat.lt_succ_of_le (le_min hle hrj)))
      dsimp only [f]; rw [Nat.choose_eq_zero_of_lt (by linarith : 2 * i + 1 < i + 1 + r), zero_mul]
  rw [hsplit, hlo, hhi]; ring

private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by fin_cases x <;> rfl

private lemma sum_fin_lower_eq_range {R : Type*} [CommSemiring R] {k : ℕ} (f g : ℕ → R) (i j : Fin k) :
    (∑ r : Fin k, (if r.val ≤ i.val then f r.val else 0) * (if r.val ≤ j.val then g r.val else 0)) =
      ∑ r ∈ Finset.range (min i.val j.val + 1), f r * g r := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (if r ≤ i.val then f r else 0) * (if r ≤ j.val then g r else 0))]; symm
  have hsub : Finset.range (min i.val j.val + 1) ⊆ Finset.range k :=
    Finset.range_mono (Nat.succ_le_of_lt (lt_of_le_of_lt (min_le_left _ _) i.isLt))
  refine (Finset.sum_congr rfl fun r hr => ?_).trans (Finset.sum_subset hsub fun r _ hnot => ?_)
  · have hrm := Nat.le_of_lt_succ (mem_range.mp hr); simp [le_trans hrm (min_le_left _ _), le_trans hrm (min_le_right _ _)]
  · have hgt : min i.val j.val < r := Nat.le_of_not_lt (mt mem_range.mpr hnot)
    rcases lt_or_ge i.val r with h1 | h1
    · simp [not_le_of_gt h1]
    · have h2 : j.val < r := by rcases min_cases i.val j.val with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
      simp [not_le_of_gt h2]

private lemma sum_fin_lower_pos_eq_Icc {R : Type*} [CommSemiring R] {k : ℕ} (f g : ℕ → R) (i j : Fin k) :
    (∑ r : Fin k, (if r.val = 0 then 0 else if r.val ≤ i.val then f r.val else 0) *
      (if r.val = 0 then 0 else if r.val ≤ j.val then g r.val else 0)) =
      ∑ r ∈ Finset.Icc 1 (min i.val j.val), f r * g r := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (if r = 0 then 0 else if r ≤ i.val then f r else 0) *
    (if r = 0 then 0 else if r ≤ j.val then g r else 0))]; symm
  have hsub : Finset.Icc 1 (min i.val j.val) ⊆ Finset.range k := fun r hr =>
    mem_range.mpr (lt_of_le_of_lt (le_trans (mem_Icc.mp hr).2 (min_le_left _ _)) i.isLt)
  refine (Finset.sum_congr rfl fun r hr => ?_).trans (Finset.sum_subset hsub fun r _ hnot => ?_)
  · obtain ⟨hr1, hrm⟩ := mem_Icc.mp hr; simp [show r ≠ 0 by linarith, le_trans hrm (min_le_left _ _), le_trans hrm (min_le_right _ _)]
  · by_cases hr0 : r = 0
    · simp [hr0]
    · have hgt : min i.val j.val < r := by by_contra hle; push Not at hle; exact hnot (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hle⟩)
      rcases lt_or_ge i.val r with h1 | h1
      · simp [hr0, not_le_of_gt h1]
      · have h2 : j.val < r := by rcases min_cases i.val j.val with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
        simp [hr0, not_le_of_gt h2]

private lemma redO_det_mod2 (q : ℕ) : ((redO q).det : ZMod 2) = 1 := by
  let M : Matrix (Fin q) (Fin q) (ZMod 2) :=
    Matrix.of fun i r => if r.val ≤ i.val then ((2 * i.val + 1).choose (i.val - r.val) : ZMod 2) else 0
  have hM_det : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M (fun i r hir => by have hlt : i < r := hir; simp [M, not_le_of_gt hlt])]
    exact Finset.prod_eq_one fun i _ => by simp [M]
  have hmap : ((redO q).map (Int.castRingHom (ZMod 2))) = M * Mᵀ := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, redO, of_apply, Matrix.mul_apply, Matrix.transpose_apply, M]
    push_cast; rw [zmod2_sq, central_odd_vandermonde i.val j.val, Nat.cast_sum]
    rw [sum_fin_lower_eq_range (fun r => ((2 * i.val + 1).choose (i.val - r) : ZMod 2))
      (fun r => ((2 * j.val + 1).choose (j.val - r) : ZMod 2)) i j]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; rfl
  have hd : ((redO q).det : ZMod 2) = ((redO q).map (Int.castRingHom (ZMod 2))).det := RingHom.map_det (Int.castRingHom (ZMod 2)) (redO q)
  rw [hd, hmap, Matrix.det_mul, Matrix.det_transpose, hM_det, one_mul]

private lemma redE_det_mod2 (p : ℕ) : ((redE p).det : ZMod 2) = 1 := by
  let L : Matrix (Fin p) (Fin p) (ZMod 2) :=
    Matrix.of fun i r => if i.val = 0 ∧ r.val = 0 then 1 else if r.val = 0 then 0
      else if r.val ≤ i.val then ((2 * i.val).choose (i.val - r.val) : ZMod 2) else 0
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun i r hir => by
      have hlt : i < r := hir; have hr0 : r.val ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt)
      simp [L, not_le_of_gt hlt, hr0])]
    exact Finset.prod_eq_one fun i _ => by by_cases hi : i.val = 0 <;> simp [L, hi]
  have hmap : ((redE p).map (Int.castRingHom (ZMod 2))) = L * Lᵀ := by
    ext i j; simp only [Matrix.map_apply, Int.coe_castRingHom, redE, of_apply, Matrix.mul_apply, Matrix.transpose_apply, L]
    have h2z : (2 : ZMod 2) = 0 := rfl
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp only [hi, hj, and_self, ↓reduceIte, Int.cast_one]
      rw [Finset.sum_eq_single ⟨0, i.pos⟩ (fun r _ hne => by simp [show r.val ≠ 0 from fun h => hne (Fin.ext h)])
        (fun h => absurd (mem_univ _) h)]; simp
    · simp only [hi, hj, and_false, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, h2z, zero_mul]
      exact (Finset.sum_eq_zero fun r _ => if hr0 : r.val = 0 then by simp [hr0] else by simp [hr0, show ¬ r.val ≤ 0 by linarith [Nat.pos_of_ne_zero hr0]]).symm
    · simp only [hi, hj, false_and, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, h2z, zero_mul]
      exact (Finset.sum_eq_zero fun r _ => if hr0 : r.val = 0 then by simp [hr0] else by simp [hr0, show ¬ r.val ≤ 0 by linarith [Nat.pos_of_ne_zero hr0]]).symm
    · simp only [hi, hj, false_and, ↓reduceIte]; push_cast; rw [zmod2_sq]
      have hv := central_even_vandermonde i.val j.val
      rw [choose_two_mul_eq_two_mul (by linarith [Nat.pos_of_ne_zero hi] : 1 ≤ i.val + j.val),
        choose_two_mul_eq_two_mul (Nat.pos_of_ne_zero hi), choose_two_mul_eq_two_mul (Nat.pos_of_ne_zero hj)] at hv
      have hdiv : (2 * (i.val + j.val) - 1).choose (i.val + j.val - 1) =
          2 * ((2 * i.val - 1).choose (i.val - 1) * (2 * j.val - 1).choose (j.val - 1)) +
            ∑ r ∈ Finset.Icc 1 (min i.val j.val), (2 * i.val).choose (i.val - r) * (2 * j.val).choose (j.val - r) :=
        Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by linarith)
      rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2z, zero_mul, zero_add, Nat.cast_sum]
      rw [sum_fin_lower_pos_eq_Icc (fun r => ((2 * i.val).choose (i.val - r) : ZMod 2))
        (fun r => ((2 * j.val).choose (j.val - r) : ZMod 2)) i j]
      exact Finset.sum_congr rfl fun _ _ => by push_cast; rfl
  have hd : ((redE p).det : ZMod 2) = ((redE p).map (Int.castRingHom (ZMod 2))).det := RingHom.map_det (Int.castRingHom (ZMod 2)) (redE p)
  rw [hd, hmap, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul]

/-! ### Part 5: Positive definiteness over `ℚ` and `det > 0` via Schur complement -/

private lemma posDef_det_pos : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ),
    A.IsSymm → (∀ v : Fin k → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * A i j * v j) → 0 < A.det
  | 0, _, _, _ => by simp [Matrix.det_fin_zero]
  | k + 1, A, hsym, hpos => by
    have ha00 : 0 < A 0 0 := by
      let e0 : Fin (k + 1) → ℚ := fun i => if i = 0 then 1 else 0
      have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
      have hev : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), e0 i * A i j * e0 j) = A 0 0 := by
        rw [Finset.sum_eq_single 0 (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [e0, hi]) (fun h => absurd (mem_univ _) h),
          Finset.sum_eq_single 0 (fun j _ hj => by simp [e0, hj]) (fun h => absurd (mem_univ _) h)]; simp [e0]
      exact hev ▸ hpos e0 he0
    have ha0 : A 0 0 ≠ 0 := ne_of_gt ha00
    let S : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
    let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := Matrix.of fun i j => if i = j then 1 else if j = 0 then -(A i 0 / A 0 0) else 0
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular E (fun i j hij => by
        have hlt : i < j := hij; simp [E, ne_of_lt hlt, ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)])]
      exact Finset.prod_eq_one fun i _ => by simp [E]
    have hEA : (E * A).det = A 0 0 * S.det := by
      have h0 : ∀ j : Fin (k + 1), (E * A) 0 j = A 0 j := fun j => by
        rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun l _ hl => by simp [E, hl.symm, hl]) (fun h => absurd (mem_univ _) h)]; simp [E]
      have htail : ∀ (i : Fin k) (j : Fin (k + 1)), ∑ l : Fin k, E i.succ l.succ * A l.succ j = A i.succ j := fun i j => by
        rw [Finset.sum_eq_single i (fun l _ hli => by simp [E, show i.succ ≠ l.succ from fun h => hli (Fin.succ_injective _ h).symm, Fin.succ_ne_zero])
          (fun h => absurd (mem_univ _) h)]; simp [E]
      have hs0 : ∀ i : Fin k, (E * A) i.succ 0 = 0 := fun i => by
        rw [Matrix.mul_apply, Fin.sum_univ_succ, htail]
        simp only [E, of_apply, Fin.succ_ne_zero, ↓reduceIte, neg_mul, div_mul_cancel₀ _ ha0, neg_add_cancel]
      have hss : ∀ i j : Fin k, (E * A) i.succ j.succ = S i j := fun i j => by
        rw [Matrix.mul_apply, Fin.sum_univ_succ, htail]; simp only [E, S, of_apply, Fin.succ_ne_zero, ↓reduceIte]; ring
      let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (by ring))
      have he0 : e (Sum.inl 0) = 0 := by apply Fin.ext; simp [e, finSumFinEquiv]
      have hes : ∀ i : Fin k, e (Sum.inr i) = i.succ := fun i => by apply Fin.ext; simp [e, finSumFinEquiv]
      have hblk : (E * A).submatrix e e = Matrix.fromBlocks (Matrix.of fun _ _ => A 0 0) (Matrix.of fun _ j => A 0 j.succ) 0 S := by
        ext x y; cases x with
        | inl x0 => cases Subsingleton.elim x0 0; cases y with
          | inl y0 => cases Subsingleton.elim y0 0; simp [he0, h0]
          | inr j => simp [he0, hes, h0]
        | inr i => cases y with
          | inl y0 => cases Subsingleton.elim y0 0; simp [he0, hes, hs0]
          | inr j => simp [hes, hss]
      rw [(Matrix.det_reindex_self e.symm (E * A)).symm, Matrix.reindex_apply, Equiv.symm_symm,
        hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]; rfl
    have hsym_at : ∀ x y : Fin (k + 1), A y x = A x y := fun x y => by simpa using congrFun (congrFun hsym x) y
    have hS_sym : S.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, S, of_apply]
      rw [hsym_at i.succ j.succ, hsym_at 0 j.succ, hsym_at i.succ 0]; ring
    have hS_pos : ∀ w : Fin k → ℚ, w ≠ 0 → 0 < ∑ i, ∑ j, w i * S i j * w j := by
      intro w hw; set t : ℚ := ∑ j : Fin k, A 0 j.succ * w j; let v : Fin (k + 1) → ℚ := Fin.cons (-t / A 0 0) w
      have hv : v ≠ 0 := fun hv0 => hw (funext fun i => by simpa [v] using congrFun hv0 i.succ)
      have hq_eq : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), v i * A i j * v j) = ∑ i : Fin k, ∑ j : Fin k, w i * S i j * w j := by
        rw [Fin.sum_univ_succ]; simp only [Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ]
        have hc1 : ∑ j : Fin k, (-t / A 0 0) * A 0 j.succ * w j = (-t / A 0 0) * t := by
          rw [show t = ∑ j : Fin k, A 0 j.succ * w j from rfl, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hc2 : ∑ i : Fin k, w i * A i.succ 0 * (-t / A 0 0) = (-t / A 0 0) * t := by
          rw [show t = ∑ i : Fin k, A 0 i.succ * w i from rfl, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hsym_at 0 i.succ]; ring
        have hSexp : (∑ i : Fin k, ∑ j : Fin k, w i * S i j * w j) = (∑ i : Fin k, ∑ j : Fin k, w i * A i.succ j.succ * w j) - t * t / A 0 0 := by
          have h1 : ∀ i : Fin k, (∑ j : Fin k, w i * S i j * w j) = (∑ j : Fin k, w i * A i.succ j.succ * w j) - (w i * A 0 i.succ) * t / A 0 0 := fun i => by
            simp only [S, of_apply, hsym_at 0 i.succ]
            have : ∀ j : Fin k, w i * (A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0) * w j =
                w i * A i.succ j.succ * w j - (w i * A 0 i.succ / A 0 0) * (A 0 j.succ * w j) := fun _ => by ring
            rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
          rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib]; congr 1
          have : ∑ i : Fin k, w i * A 0 i.succ * t / A 0 0 = (∑ i : Fin k, A 0 i.succ * w i) * (t / A 0 0) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this]; ring
        have hcancel : (-t / A 0 0) * A 0 0 * (-t / A 0 0) = t * t / A 0 0 := by rw [div_mul_cancel₀ (-t) ha0]; ring
        rw [Finset.sum_add_distrib, hc1, hc2, hSexp, hcancel]; ring
      exact hq_eq ▸ hpos v hv
    have hdet : A.det = A 0 0 * S.det := by rw [← hEA, Matrix.det_mul, hE_det, one_mul]
    rw [hdet]; exact mul_pos ha00 (posDef_det_pos S hS_sym hS_pos)

private lemma hadamard_gram_det_pos {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ)
    (wt : Fin k → ℚ) (L : Fin k → Fin k → ℚ) (hwt : ∀ r, 0 < wt r)
    (hL_diag : ∀ i, L i i = 1) (hL_lt : ∀ i r : Fin k, i < r → L i r = 0)
    (hA : ∀ i j, A i j = (∑ r : Fin k, wt r * L i r * L j r) ^ 2) : 0 < A.det := by
  refine posDef_det_pos A (by ext i j; simp only [Matrix.transpose_apply, hA]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring) ?_
  intro v hv
  let g : Fin k → Fin k → ℚ := fun r s => wt r * wt s * (∑ i : Fin k, v i * L i r * L i s) ^ 2
  have hquad : (∑ i : Fin k, ∑ j : Fin k, v i * A i j * v j) = ∑ r : Fin k, ∑ s : Fin k, g r s := by
    have h1 : ∀ i j : Fin k, v i * A i j * v j =
        ∑ r : Fin k, ∑ s : Fin k, wt r * wt s * ((v i * L i r * L i s) * (v j * L j r * L j s)) := fun i j => by
      rw [hA i j, sq, Finset.sum_mul, Finset.mul_sum]; simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [h1]
    calc _ = ∑ i, ∑ r, ∑ j, ∑ s, wt r * wt s * ((v i * L i r * L i s) * (v j * L j r * L j s)) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ j, ∑ s, wt r * wt s * ((v i * L i r * L i s) * (v j * L j r * L j s)) := Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ s, ∑ j, wt r * wt s * ((v i * L i r * L i s) * (v j * L j r * L j s)) := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ i, ∑ j, wt r * wt s * ((v i * L i r * L i s) * (v j * L j r * L j s)) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r, ∑ s, g r s := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          dsimp only [g]; rw [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]
  rw [hquad]
  have hne : (univ.filter fun i : Fin k => v i ≠ 0).Nonempty := by
    by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
    exact hv (funext fun i => by by_contra hvi; exact notMem_empty i (hem ▸ mem_filter.mpr ⟨mem_univ i, hvi⟩))
  let m : Fin k := (univ.filter fun i : Fin k => v i ≠ 0).max' hne
  have hsing : (∑ i : Fin k, v i * L i m * L i m) = v m := by
    rw [Finset.sum_eq_single m]
    · rw [hL_diag m]; ring
    · intro i _ him
      by_cases hvi : v i = 0
      · simp [hvi]
      · rw [hL_lt i m (lt_of_le_of_ne (le_max' _ i (mem_filter.mpr ⟨mem_univ i, hvi⟩)) him)]; ring
    · intro h; exact absurd (mem_univ m) h
  have hgnn : ∀ r s : Fin k, 0 ≤ g r s := fun r s => mul_nonneg (mul_nonneg (le_of_lt (hwt r)) (le_of_lt (hwt s))) (sq_nonneg _)
  have hterm_pos : 0 < g m m := by
    dsimp only [g]; rw [hsing, sq]; exact mul_pos (mul_pos (hwt m) (hwt m)) (mul_self_pos.mpr (mem_filter.mp (max'_mem _ hne)).2)
  exact lt_of_lt_of_le hterm_pos (le_trans (Finset.single_le_sum (fun s _ => hgnn m s) (mem_univ m))
    (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun s _ => hgnn r s) (mem_univ m)))

private lemma redO_det_pos (q : ℕ) : 0 < (redO q).det := by
  let A : Matrix (Fin q) (Fin q) ℚ := (redO q).map (Int.castRingHom ℚ)
  have hQ : 0 < A.det := hadamard_gram_det_pos A (fun _ => 1)
    (fun i r => if r.val ≤ i.val then ((2 * i.val + 1).choose (i.val - r.val) : ℚ) else 0)
    (fun _ => by norm_num) (fun i => by simp) (fun i r h => by simp [not_le_of_gt h])
    (fun i j => by
      simp only [A, Matrix.map_apply, Int.coe_castRingHom, redO, of_apply, one_mul]; push_cast
      congr 1; rw [central_odd_vandermonde i.val j.val, Nat.cast_sum]
      rw [sum_fin_lower_eq_range (fun r => ((2 * i.val + 1).choose (i.val - r) : ℚ)) (fun r => ((2 * j.val + 1).choose (j.val - r) : ℚ)) i j]
      exact Finset.sum_congr rfl fun _ _ => by push_cast; rfl)
  have hd : ((redO q).det : ℚ) = A.det := RingHom.map_det (Int.castRingHom ℚ) (redO q)
  exact_mod_cast (hd.symm ▸ hQ : (0 : ℚ) < ((redO q).det : ℚ))

private lemma redE_det_pos (p : ℕ) : 0 < (redE p).det := by
  let Eraw : Matrix (Fin p) (Fin p) ℚ := Matrix.of fun i j => ((2 * (i.val + j.val)).choose (i.val + j.val) : ℚ) ^ 2
  let D : Matrix (Fin p) (Fin p) ℚ := Matrix.diagonal fun i => if i.val = 0 then (1 : ℚ) else 2
  have hrel : Eraw = D * (redE p).map (Int.castRingHom ℚ) * D := by
    ext i j; simp only [Eraw, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Int.coe_castRingHom, redE, of_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · have hch : ((2 * j.val).choose j.val : ℚ) = 2 * ((2 * j.val - 1).choose (j.val - 1) : ℚ) := by exact_mod_cast choose_two_mul_eq_two_mul (Nat.pos_of_ne_zero hj)
      simp only [hi, hj, and_false, ↓reduceIte, zero_add, hch]; push_cast; ring
    · have hch : ((2 * i.val).choose i.val : ℚ) = 2 * ((2 * i.val - 1).choose (i.val - 1) : ℚ) := by exact_mod_cast choose_two_mul_eq_two_mul (Nat.pos_of_ne_zero hi)
      simp only [hi, hj, false_and, ↓reduceIte, add_zero, hch]; push_cast; ring
    · have hch : ((2 * (i.val + j.val)).choose (i.val + j.val) : ℚ) = 2 * ((2 * (i.val + j.val) - 1).choose (i.val + j.val - 1) : ℚ) := by
        exact_mod_cast choose_two_mul_eq_two_mul (by linarith [Nat.pos_of_ne_zero hi])
      simp only [hi, hj, and_false, ↓reduceIte, hch]; push_cast; ring
  have hEraw_pos : 0 < Eraw.det := hadamard_gram_det_pos Eraw
    (fun r => if r.val = 0 then 1 else 2) (fun i r => if r.val ≤ i.val then ((2 * i.val).choose (i.val - r.val) : ℚ) else 0)
    (fun r => by split_ifs <;> norm_num) (fun i => by simp) (fun i r h => by simp [not_le_of_gt h])
    (fun i j => by
      simp only [Eraw, of_apply]; congr 1
      rw [central_even_vandermonde i.val j.val, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      cases p with
      | zero => exact Fin.elim0 i
      | succ p' =>
        have hsplit : (∑ r : Fin (p' + 1), (if r.val = 0 then (1 : ℚ) else 2) *
              (if r.val ≤ i.val then ((2 * i.val).choose (i.val - r.val) : ℚ) else 0) *
              (if r.val ≤ j.val then ((2 * j.val).choose (j.val - r.val) : ℚ) else 0)) =
            ((2 * i.val).choose i.val : ℚ) * ((2 * j.val).choose j.val : ℚ) +
              2 * ∑ r : Fin (p' + 1), (if r.val = 0 then 0 else if r.val ≤ i.val then ((2 * i.val).choose (i.val - r.val) : ℚ) else 0) *
                (if r.val = 0 then 0 else if r.val ≤ j.val then ((2 * j.val).choose (j.val - r.val) : ℚ) else 0) := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, Nat.zero_le, Nat.sub_zero, one_mul, mul_zero, zero_add]
          rw [Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun r _ => by simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; ring
        rw [hsplit, sum_fin_lower_pos_eq_Icc (fun r => ((2 * i.val).choose (i.val - r) : ℚ))
          (fun r => ((2 * j.val).choose (j.val - r) : ℚ)) i j]
        congr 2; exact Finset.sum_congr rfl fun _ _ => by push_cast; rfl)
  have hD_pos : 0 < D.det := by rw [Matrix.det_diagonal]; exact Finset.prod_pos fun _ _ => by split_ifs <;> norm_num
  have hd_eq : Eraw.det = D.det * ((redE p).det : ℚ) * D.det := by
    have hd : ((redE p).det : ℚ) = ((redE p).map (Int.castRingHom ℚ)).det := RingHom.map_det (Int.castRingHom ℚ) (redE p)
    rw [hrel, Matrix.det_mul, Matrix.det_mul, ← hd]
  have hQ : (0 : ℚ) < ((redE p).det : ℚ) := by
    by_contra hle; push Not at hle; linarith [hd_eq, mul_pos hD_pos hD_pos,
      show D.det * ((redE p).det : ℚ) * D.det ≤ 0 by nlinarith [mul_pos hD_pos hD_pos]]
  exact_mod_cast hQ

/-! ### Part 6: Main theorem (`OEIS/53175.lean` `conjecture`) -/

/-- **Zhi-Wei Sun (2013) / Zhu–Sun (2018):** For every `n : ℕ`, the `(n + 1) × (n + 1)` Hankel
determinant of the Catalan–Larcombe–French sequence `a(n)` is `2^(n(n+3))` times a positive odd
integer. Exact upstream target `OeisA53175.conjecture`. -/
theorem conjecture (n : ℕ) :
    let detP := (hankelMatrix n).det
    let pow2 := (2 : ℤ) ^ (n * (n + 3))
    pow2 ∣ detP ∧ 0 < detP / pow2 ∧ (detP / pow2) % 2 = 1 := by
  dsimp only
  set Q : ℤ := (redE (n / 2 + 1)).det * (redO ((n + 1) / 2)).det
  have hfact : (hankelMatrix n).det = (2 : ℤ) ^ (n * (n + 3)) * Q := hankel_det_factored n
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (n * (n + 3)) := pow_pos (by norm_num) _
  have hdiv : (hankelMatrix n).det / (2 : ℤ) ^ (n * (n + 3)) = Q := by
    rw [hfact, Int.mul_ediv_cancel_left Q (ne_of_gt hpow_pos)]
  have hQ_pos : 0 < Q := mul_pos (redE_det_pos _) (redO_det_pos _)
  have hQ_mod2 : (Q : ZMod 2) = 1 := by
    dsimp only [Q]; rw [Int.cast_mul, redE_det_mod2, redO_det_mod2, one_mul]
  have hQ_emod : Q % 2 = 1 := by
    have hlt := Int.emod_lt_of_pos Q (by norm_num : (0 : ℤ) < 2)
    have hnn := Int.emod_nonneg Q (by norm_num : (2 : ℤ) ≠ 0)
    by_cases h0 : Q % 2 = 0
    · exfalso; obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
      rw [hk, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul] at hQ_mod2
      exact zero_ne_one hQ_mod2
    · exact le_antisymm (Int.le_sub_one_of_lt hlt) (Int.add_one_le_of_lt (lt_of_le_of_ne hnn (Ne.symm h0)))
  exact ⟨⟨Q, hfact⟩, hdiv ▸ hQ_pos, hdiv ▸ hQ_emod⟩

end PegBoard148_OeisA053175CatalanLarcombeFrench
