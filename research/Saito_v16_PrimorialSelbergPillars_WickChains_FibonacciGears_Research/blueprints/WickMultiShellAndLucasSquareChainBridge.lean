import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Saito.Run33.OpenSquares

/-- Sum the interior cardinalities of consecutive open squares. -/
def interiors (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => interiors n m + 2 * (n+m)

theorem open_cardinality (n m : ℕ) :
    interiors n m = 2*m*n + m*(m-1) := by
  induction m with
  | zero => simp [interiors]
  | succ m ih =>
    rw [interiors, ih]
    cases m <;> simp only [Nat.succ_sub_one, Nat.zero_sub, Nat.mul_zero]
    <;> ring

def gear : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => gear n + gear (n+1)

def lucas : ℕ → ℕ
  | 0 => 2
  | n + 1 => gear n + gear (n+2)

theorem next_square (n : ℕ) :
    gear (n+2)^2 - gear (n+1)^2 = gear n * gear (n+3) := by
  have h : gear (n+2)^2 = gear n * gear (n+3) + gear (n+1)^2 := by
    rw [show gear (n+3) = gear (n+1) + gear (n+2) from rfl,
        show gear (n+2) = gear n + gear (n+1) from rfl]
    ring
  rw [h, Nat.add_sub_cancel]

theorem fourth_square (n : ℕ) :
    gear (n+4)^2 - gear n^2 = 3 * gear (n+2) * lucas (n+2) := by
  have h : gear (n+4)^2 = 3 * gear (n+2) * lucas (n+2) + gear n^2 := by
    rw [show lucas (n+2) = gear (n+1) + gear (n+3) from rfl,
        show gear (n+4) = gear (n+2) + gear (n+3) from rfl,
        show gear (n+3) = gear (n+1) + gear (n+2) from rfl,
        show gear (n+2) = gear n + gear (n+1) from rfl]
    ring
  rw [h, Nat.add_sub_cancel]

theorem supported_interaction {T d Q : ℕ} (hd : 0 < d)
    (hm : T ∣ d) (hQ : d ≤ Q) : T ≤ Q :=
  le_trans (Nat.le_of_dvd hd hm) hQ

/-- A positive wing pays an upper on its indicator. A negative wing
    credits the same lower polynomial used by the extended price. -/
theorem signed_debit (core positive negative g u price : ℚ)
    (hp : 0 ≤ positive) (hu : g ≤ u)
    (h : price ≤ core + (positive-negative)*g) :
    price + negative*g - positive*u ≤ core := by
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hu)]

end Saito.Run33.OpenSquares
