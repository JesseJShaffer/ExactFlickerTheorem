import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Saito.Run31.CubicStrip

/-- SOURCE_BLUEPRINT. A directed rational witness gives the charged sign. -/
theorem crossed_from_bounds {w p upperW lowerP : ℚ}
    (hw : w ≤ upperW) (hp : lowerP ≤ p) (gap : upperW < lowerP) : w < p :=
  lt_of_le_of_lt hw (lt_of_lt_of_le gap hp)

/-- A signed vector obstructs positivity under any positive metric. -/
theorem witness_negative {w p m : ℚ} (hm : 0 < m) (hp : w < p) :
    (w - p) / m < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr hp) hm

/-- Retain the sign and the conditional zero budget as distinct premises. -/
theorem residual_incompatible {α : Type*} [DecidableEq α]
    (zeros : Finset α) (beta : α) (H : α → ℚ) {w p : ℚ}
    (supply : ∀ z ∈ zeros, z ≠ beta → 0 ≤ H z)
    (budget : w = p + ∑ z ∈ zeros.erase beta, H z) (crossed : w < p) : False := by
  have rest : 0 ≤ ∑ z ∈ zeros.erase beta, H z :=
    Finset.sum_nonneg fun z hz =>
      supply z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
  linarith

/-- A signed strip sample contradicts a pointwise nonnegative strip control. -/
theorem strip_sample_obstruction {α : Type*} (H : α → ℚ) (z : α)
    (negative : H z < 0) (supply : ∀ x, 0 ≤ H x) : False :=
  (not_lt_of_ge (supply z)) negative

end Saito.Run31.CubicStrip
