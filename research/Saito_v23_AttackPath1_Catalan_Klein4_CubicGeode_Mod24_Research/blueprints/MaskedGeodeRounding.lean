module

public import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaskedGeodeRounding

@[expose] public section

theorem masked_debit (K B : ℕ) (h : B < 21) : (21 * K + B) / 21 = K := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos 20),
    Nat.div_eq_of_lt h, Nat.zero_add]

/-- Add the ceiling offset before subtracting the nonnegative deficit. -/
theorem geode_ceiling (P B : ℕ) (h : B < 28) : (28 * P + 27 - B) / 28 = P := by
  have hB : B ≤ 27 := Nat.le_of_lt_succ h
  have hr : 27 - B < 28 := Nat.lt_succ_of_le (Nat.sub_le 27 B)
  rw [Nat.add_sub_assoc hB, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos 27),
    Nat.div_eq_of_lt hr, Nat.zero_add]

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaskedGeodeRounding
