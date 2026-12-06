import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

namespace Saito.Run35.ChiralSplitPackingAndExactQuantileThresholdBridge

theorem chiral_disjoint_rail_packing_superadditive {a b u v total old : ℕ}
    (partition : u+v=total) (ha : a ≤ u) (hb : b ≤ v) (gain : old < a+b) :
    a+b ≤ total ∧ old < total := by
  have h : a+b ≤ total := by simpa only [← partition] using Nat.add_le_add ha hb
  exact ⟨h,lt_of_lt_of_le gain h⟩

theorem quantile_cube_margin_excludes_strict_tail_exceptions {p q r k u : ℕ}
    (hu : u < k^3) (hp : k < p) (hq : p ≤ q) (hr : q ≤ r) :
    u < p*q*r := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul hp.le (le_trans hp.le hq))
    (le_trans hp.le (le_trans hq hr))
  exact lt_of_lt_of_le hu (by simpa only [pow_succ,pow_zero,one_mul] using h)

theorem first_exception_witness_minimality (f : ℕ → ℕ) {k : ℕ}
    (early : ∀ n < k, f n = 0) (hit : 0 < f k) :
    ∀ j, (∀ n < j, f n=0) → 0 < f j → j=k := by
  intro j past positive
  apply le_antisymm
  · by_contra! h
    have hz := past k h
    linarith
  · by_contra! h
    have hz := early j h
    linarith

end Saito.Run35.ChiralSplitPackingAndExactQuantileThresholdBridge
