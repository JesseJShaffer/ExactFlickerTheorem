module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExSplitDesertAndCalibratedWeil

@[expose] public section

open scoped BigOperators

abbrev Frame (n : ℕ) := Fin n → Fin n → ℚ

def quadForm {n : ℕ} (A : Frame n) (x : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, x i * A i j * x j

def scale {n : ℕ} (t : ℚ) (G : Frame n) : Frame n := fun i j => t * G i j

theorem calibrated_shift_identity {n : ℕ} (D R G : Frame n) (x : Fin n → ℚ) (t : ℚ) :
    quadForm (D + R) x = quadForm ((D + scale t G) + (R - scale t G)) x ∧
    scale 2 (D + scale t G) - (D + R) = (D - R) + scale (2*t) G := by
  constructor
  · have restore : D + R = (D + scale t G) + (R - scale t G) := by
      funext i j
      change D i j + R i j = (D i j + t * G i j) + (R i j - t * G i j)
      ring
    exact congrArg (fun A => quadForm A x) restore
  · funext i j
    change 2 * (D i j + t * G i j) - (D i j + R i j) =
      D i j - R i j + (2*t) * G i j
    ring

theorem upper_cone_iff {n : ℕ} (D R G : Frame n) (x : Fin n → ℚ) (t : ℚ) :
    (0 < quadForm (scale 2 (D + scale t G) - (D + R)) x) ↔
      (0 < quadForm ((D - R) + scale (2*t) G) x) := by
  rw [(calibrated_shift_identity D R G x t).2]

theorem split_desert_vanishing_prefix_sum (a w : ℕ → ℚ) (P X : ℕ)
    (hp : 2 ≤ P) (hx : 1 ≤ X) (zero : ∀ n, 2 ≤ n → n < P → a n = 0) :
    (∑ n ∈ Finset.Icc 1 X, a n * w n) =
      a 1 * w 1 + ∑ n ∈ Finset.Icc P X, a n * w n := by
  classical
  let s := insert 1 (Finset.Icc P X)
  have hs : s ⊆ Finset.Icc 1 X := by
    intro n hn
    rcases Finset.mem_insert.mp hn with h | h
    · subst n
      exact Finset.mem_Icc.mpr ⟨le_rfl, hx⟩
    · obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp h
      exact Finset.mem_Icc.mpr ⟨(Nat.le_succ 1).trans (hp.trans lo), hi⟩
  have vanish (n : ℕ) (hn : n ∈ Finset.Icc 1 X) (hn' : n ∉ s) : a n * w n = 0 := by
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
    have ne : n ≠ 1 := by
      intro eq
      subst n
      exact hn' (Finset.mem_insert_self 1 _)
    have small : n < P := lt_of_not_ge (fun h =>
      hn' (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨h, hi⟩)))
    rw [zero n (Nat.succ_le_of_lt (lt_of_le_of_ne lo (Ne.symm ne))) small, zero_mul]
  have hn : 1 ∉ Finset.Icc P X := fun h =>
    (Nat.not_succ_le_self 1) (hp.trans (Finset.mem_Icc.mp h).1)
  calc
    _ = ∑ n ∈ s, a n * w n := (Finset.sum_subset hs vanish).symm
    _ = _ := Finset.sum_insert hn

end

end ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExSplitDesertAndCalibratedWeil
