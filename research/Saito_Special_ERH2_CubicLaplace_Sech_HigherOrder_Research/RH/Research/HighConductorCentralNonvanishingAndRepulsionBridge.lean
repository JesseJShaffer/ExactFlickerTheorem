import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

namespace Saito.Run34.Exclusion

theorem single_central (weight budget : ℚ) (zeroAtCenter : Prop)
    (counted : zeroAtCenter → weight ≤ budget) (gap : budget < weight) : ¬zeroAtCenter :=
  fun h => (not_le_of_gt gap) (counted h)

theorem open_pair (weight budget : ℚ) (pairPresent : Prop)
    (counted : pairPresent → 2*weight ≤ budget) (gap : budget < 2*weight) : ¬pairPresent :=
  fun h => (not_le_of_gt gap) (counted h)

theorem critical_height (f : ℚ → ℚ) (budget t₀ t : ℚ) (zero : ℚ → Prop)
    (counted : zero t → 2*f t ≤ budget) (hu : 0 < t) (hv : t ≤ t₀)
    (mon : ∀ s, 0 < s → s ≤ t₀ → f t₀ ≤ f s) (gap : budget < 2*f t₀) : ¬zero t := by
  intro hz
  have h := counted hz
  have u := mon t hu hv
  linarith

theorem quartet (w budget : ℚ) (present : Prop)
    (counted : present → 4*w ≤ budget) (gap : budget < 4*w) : ¬present :=
  fun h => (not_le_of_gt gap) (counted h)

theorem biquadratic_corner (v w floor budget : ℚ) (pair : Prop) (hv : floor ≤ v)
    (hw : floor ≤ w) (counted : pair → 2*v+2*w ≤ budget)
    (margin : budget < 4*floor) : ¬pair := by
  intro hp
  have h := counted hp
  linarith

theorem six_corners (v w f b : Fin 6 → ℚ) (p : Fin 6 → Prop)
    (hv : ∀ i, f i ≤ v i) (hw : ∀ i, f i ≤ w i)
    (counted : ∀ i, p i → 2*v i + 2*w i ≤ b i) (margin : ∀ i, b i < 4*f i) :
    ∀ i, ¬p i :=
  fun i => biquadratic_corner (v i) (w i) (f i) (b i) (p i) (hv i) (hw i) (counted i) (margin i)

end Saito.Run34.Exclusion
