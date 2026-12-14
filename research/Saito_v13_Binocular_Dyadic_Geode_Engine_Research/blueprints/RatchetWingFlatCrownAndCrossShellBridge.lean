import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run29.RatchetWing

open scoped BigOperators

def ramp (r t : ℤ) : ℤ := 3*r*t^2 - 2*t^3

theorem ramp_complement (r t : ℤ) :
    ramp r t + ramp r (r-t) = r^3 := by
  unfold ramp
  ring

/-- Disjoint left, core and right addresses add with their original weights. -/
theorem split_mass {ι : Type*} [DecidableEq ι]
    (left core right : Finset ι) (w : ι → ℤ)
    (h₁ : Disjoint left core) (h₂ : Disjoint (left ∪ core) right) :
    ∑ i ∈ (left ∪ core) ∪ right, w i =
      (∑ i ∈ left, w i) + (∑ i ∈ core, w i) + ∑ i ∈ right, w i := by
  rw [Finset.sum_union h₂, Finset.sum_union h₁]

/-- All inputs are in the same scaled integer units; the two wing charges
    incorporate either full finite upper scores or supported upper scores. -/
theorem debit_both_wings (left core right low upL upR : ℤ)
    (hl : low ≤ left + core + right) (ha : left ≤ upL) (hb : right ≤ upR) :
    low - upL - upR ≤ core := by linarith

theorem flat_core_mass_conversion (peak cardinality low wing : ℤ)
    (h : low - wing ≤ peak*cardinality) (hp : 0 ≤ peak) (hpos : wing < low) :
    0 < cardinality := by
  by_contra hn
  have hnon : cardinality ≤ 0 := le_of_not_gt hn
  have hz := mul_nonpos_of_nonneg_of_nonpos hp hnon
  linarith

/-- Endpoints for the disjoint pair of open square shells. -/
theorem open_span (n : ℤ) : (n+2)^2 - n^2 = 4*n+4 := by ring

theorem two_cell_cardinality (n : ℕ) : 2*n + 2*(n+1) = 4*n+2 := by ring

theorem seam_right (n : ℤ) : n^2 + 2*n + 1 = (n+1)^2 := by ring

/-- Transfer a native upper charge from a smaller head. -/
theorem transfer_upper_charge (target small upper : ℤ) (h : target ≤ small)
    (h₂ : small ≤ upper) : target ≤ upper := le_trans h h₂

/-- A nonempty abstract law makes every pointwise lower score nonpositive
    in its weighted integral. Finite weights are already at one common scale. -/
theorem nonempty_law_price {ι : Type*} (atoms : Finset ι)
    (w score : ι → ℤ) (hw : ∀ i ∈ atoms, 0 ≤ w i)
    (hs : ∀ i ∈ atoms, score i ≤ 0) :
    ∑ i ∈ atoms, w i * score i ≤ 0 := by
  classical
  revert hw hs
  induction atoms using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hw hs
    rw [Finset.sum_insert ha]
    have ha₁ : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have ha₂ : score a ≤ 0 := hs a (Finset.mem_insert_self a s)
    have ht := ih
      (fun i hi => hw i (Finset.mem_insert_of_mem hi))
      (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha₁ ha₂) ht

end Saito.Run29.RatchetWing
