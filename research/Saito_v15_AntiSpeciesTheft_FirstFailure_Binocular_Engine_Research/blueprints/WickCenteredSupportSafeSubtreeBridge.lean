import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace Saito.Run31.WickSupport

/-- A term carries its divisor support and its value at the chosen address. -/
abbrev Term := ℕ × ℚ

def pulse (p m : ℕ) : ℚ := if p ∣ m then 1 else 0

def base (p : ℕ) : ℚ := 1 / (p : ℚ)

def push (p : ℕ) (a : ℚ) (z : Term) : Term := (p * z.1, a * z.2)

def total : List Term → ℚ
  | [] => 0
  | z :: zs => z.2 + total zs

def expand (m : ℕ) : List ℕ → List Term
  | [] => [(1, 1)]
  | p :: ps =>
      (expand m ps).map (push p (pulse p m - base p)) ++
      (expand m ps).map (push 1 (base p))

private theorem total_append (xs ys : List Term) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, add_assoc]

private theorem total_push (xs : List Term) (p : ℕ) (a : ℚ) :
    total (xs.map (push p a)) = a * total xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, push, ih, mul_add]

/-- The prime factors may be chosen independently in each raw supported term. -/
theorem pointwise_wick (m : ℕ) (ps : List ℕ) :
    total (expand m ps) = (ps.map (fun p => pulse p m)).prod := by
  induction ps with
  | nil => simp [expand, total]
  | cons p ps ih =>
      simp only [expand, total_append, total_push, ih, List.map_cons, List.prod_cons]
      ring

theorem term_divides (m : ℕ) (ps : List ℕ) (z : Term)
    (hz : z ∈ expand m ps) : z.1 ∣ ps.prod := by
  induction ps generalizing z with
  | nil =>
      simp only [expand, List.mem_singleton] at hz
      subst z
      exact dvd_refl _
  | cons p ps ih =>
      simp only [expand, List.mem_append, List.mem_map] at hz
      rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · obtain ⟨t, ht⟩ := ih u hu
        exact ⟨t, by simp [push, ht, Nat.mul_assoc]⟩
      · obtain ⟨t, ht⟩ := ih u hu
        exact ⟨p*t, by simp [push, ht, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]⟩

theorem retained_support {D Q t : ℕ} (hD : 0 < D) (hd : t ∣ D)
    (hQ : D ≤ Q) : t ≤ Q := (Nat.le_of_dvd hD hd).trans hQ

theorem wick_no_leak (m Q : ℕ) (ps : List ℕ) (hpos : 0 < ps.prod)
    (hQ : ps.prod ≤ Q) (z : Term) (hz : z ∈ expand m ps) : z.1 ≤ Q :=
  retained_support hpos (term_divides m ps z hz) hQ

/-- Linear combinations retain the original pointwise score. -/
theorem subtree_wick (m : ℕ) (terms : List (ℚ × List ℕ)) :
    (terms.map (fun t => t.1 * total (expand m t.2))).sum =
    (terms.map (fun t => t.1 * (t.2.map (fun p => pulse p m)).prod)).sum := by
  simp only [pointwise_wick]

theorem transfer_minorant (m : ℕ) (terms : List (ℚ × List ℕ)) (target : ℚ)
    (lower : (terms.map (fun t => t.1 * (t.2.map (fun p => pulse p m)).prod)).sum ≤ target) :
    (terms.map (fun t => t.1 * total (expand m t.2))).sum ≤ target := by
  rw [subtree_wick]
  exact lower

end Saito.Run31.WickSupport
