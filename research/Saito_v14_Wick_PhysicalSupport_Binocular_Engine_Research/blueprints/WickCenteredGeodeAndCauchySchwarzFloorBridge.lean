/- Evidence class: SOURCE_BLUEPRINT. Run 30 promotion source. -/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Order
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Saito.Run30.Wick

/-- A pair is the pulse and its reciprocal-prime price at one address. -/
def centered (x a : ℚ) : ℚ := x-a

def pulse (p m : ℕ) : ℚ := if p ∣ m then 1 else 0

theorem pulse_split (p m : ℕ) :
    pulse p m = centered (pulse p m) (1/(p:ℚ)) + 1/(p:ℚ) := by
  unfold centered
  ring

/-- Each recursion step selects the centered or the constant factor. -/
def expanded : List (ℚ × ℚ) → List ℚ
  | [] => [1]
  | (x,a)::xs => (expanded xs).map (fun t => centered x a*t) ++
                  (expanded xs).map (fun t => a*t)

private theorem scale_sum (a : ℚ) (xs : List ℚ) :
    (xs.map (fun t => a*t)).sum = a*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem wick_sum (xs : List (ℚ × ℚ)) :
    (expanded xs).sum = (xs.map Prod.fst).prod := by
  induction xs with
  | nil => simp [expanded]
  | cons p xs ih =>
    obtain ⟨x,a⟩ := p
    simp only [expanded, List.sum_append, scale_sum, ih, List.map_cons,
      List.prod_cons, centered]
    ring

/-- Linearity extends the product identity to weighted Geode terms. -/
theorem weighted_wick (terms : List (ℚ × List (ℚ × ℚ))) :
    (terms.map (fun t => t.1 * (expanded t.2).sum)).sum =
    (terms.map (fun t => t.1 * (t.2.map Prod.fst).prod)).sum := by
  simp only [wick_sum]

private theorem squares_nonnegative (xs : List ℚ) (a b : ℚ) :
    0 ≤ (xs.map (fun x => (a*x-b)^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (sq_nonneg _) ih

private theorem expand_squares (xs : List ℚ) (a b : ℚ) :
    (xs.map (fun x => (a*x-b)^2)).sum =
      a^2*(xs.map (fun x => x^2)).sum - 2*a*b*xs.sum + (xs.length:ℚ)*b^2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, Nat.cast_add,
      Nat.cast_one, ih]
    ring

theorem finite_floor (xs : List ℚ) :
    xs.sum^2 ≤ (xs.length:ℚ)*(xs.map (fun x => x^2)).sum := by
  cases xs with
  | nil => simp
  | cons x xs =>
    let n : ℚ := ((x::xs).length:ℚ)
    let s := (x::xs).sum
    let v := ((x::xs).map (fun t => t^2)).sum
    have hn : 0 < n := by simp [n, List.length_cons] <;> positivity
    have h := squares_nonnegative (x::xs) n s
    rw [expand_squares] at h
    change 0 ≤ n^2*v-2*n*s*s+n*s^2 at h
    have h' : 0 ≤ n*(n*v-s^2) := by nlinarith only [h]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' hn)

private theorem replicated_sum (n : ℕ) (a : ℚ) :
    (List.replicate n a).sum=(n:ℚ)*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.sum_cons,ih,Nat.cast_succ]
    ring

theorem constant_box (n : ℕ) (a : ℚ) :
    ((List.replicate n a).sum)^2 =
      (n:ℚ)*(List.replicate n (a^2)).sum := by
  rw [replicated_sum,replicated_sum]
  ring

def triangle (n j : ℕ) := min (j+1) (n-j)

theorem triangle_reverse (n j : ℕ) (h : j<n) :
    triangle n (n-1-j) = triangle n j := by
  have h₁ : n-1-j+1=n-j := by lia
  have h₂ : n-(n-1-j)=j+1 := by lia
  unfold triangle
  rw [h₁,h₂,min_comm]

end Saito.Run30.Wick
