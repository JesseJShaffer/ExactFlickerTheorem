module

public import PhaseFourKorialEliminatorAndSavingsBank

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- The nonempty two-axis tail forces a concrete cofactor quotient beyond
the square-root scale of the wheel. -/
theorem moving_horizon_cofactor_past_sqrt {W U : ℕ}
    (hW : 3 ≤ W) (h : W*W ≤ U/(W+1)) :
    Nat.sqrt W < U/((W+1)*(W+1)) := by
  have hmul : W*W*(W+1) ≤ U :=
    (Nat.le_div_iff_mul_le (by positivity)).mp h
  have hsub : W-1+1=W := Nat.sub_add_cancel (by linarith : 1 ≤ W)
  have hcof : W-1 ≤ U/((W+1)*(W+1)) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    nlinarith
  have hsub3 : W-3+3=W := Nat.sub_add_cancel hW
  have hsqrt : Nat.sqrt W < W-1 := by
    apply Nat.sqrt_lt.mpr
    nlinarith [Nat.zero_le ((W-3)*W)]
  exact lt_of_lt_of_le hsqrt hcof

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
