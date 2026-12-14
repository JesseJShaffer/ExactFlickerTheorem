module

public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TimedLemniscateBurauAndSourceRecombinationBridge
@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
  (inv3D normSq3D inv3D_involutive)

theorem timed_lemniscate_surface (S d c t : ℚ)
    (hD : d ^ 2 + c ^ 2 + t ^ 2 ≠ 0) :
    let v := inv3D S (d, c, t)
    d * c * normSq3D v ^ 2 = S ^ 2 * v.1 * v.2.1 := by
  unfold inv3D normSq3D
  dsimp only
  field_simp [hD]
  ring

theorem timed_lemniscate_roundtrip (S : ℚ) (v : ℚ × ℚ × ℚ)
    (hS : S ≠ 0) (hv : v ≠ (0, 0, 0)) :
    inv3D S (inv3D S v) = v := inv3D_involutive S hS v hv

theorem timed_burau_gap_carry (A t r t' r' : ℤ) :
    (A * t' + r') - (A * t + r) = A * (t' - t) + (r' - r) := by ring

theorem crescent_lemniscate_cross (d c : ℚ) :
    (d + c) ^ 2 - (c - d) ^ 2 = 4 * d * c ∧
    (d + c) ^ 2 + (c - d) ^ 2 = 2 * (d ^ 2 + c ^ 2) := by
  constructor <;> ring

theorem bilateral_bit_conservation (a b : ℤ) :
    (1 - a) * (1 - b) + a + b = 1 + a * b := by ring

-- Conditional receiver: block witness must come from the exact owner producer.
theorem dyadic_block_live_window_receiver (x A l h p : ℕ)
    (hstart : x ≤ l) (hend : h + 1 ≤ x + A)
    (hpl : l ≤ p) (hph : p ≤ h) : x ≤ p ∧ p < x + A := by
  exact ⟨hstart.trans hpl, lt_of_lt_of_le (Nat.lt_succ_of_le hph) hend⟩

-- Exact mathematical identity: squared-gap energy gain equals the native
-- staged gain after cancellation of the preserved total gap length.
theorem coalescence_squared_gap_balance (l r : ℕ) :
    (l + r) ^ 2 = l ^ 2 + r ^ 2 + 2 * l * r := by ring

theorem three_source_signed_union_polynomial (a b c : ℤ) :
    1 - (1 - a) * (1 - b) * (1 - c) =
      a + b + c - (a * b + a * c + b * c) + a * b * c := by ring

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TimedLemniscateBurauAndSourceRecombinationBridge
