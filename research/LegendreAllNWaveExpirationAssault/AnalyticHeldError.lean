import AnalyticShiftCharge
import AnalyticSampleError
import CrossingPriceBudget
import OwnerPrice
import CrossingPriceBand
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def roundToll (N U B m : ℕ) : ℝ :=
  (ownerPrice U:ℝ)*(((Nat.log 2 U:ℝ)+2)*U)*phaseErrorCap N U B m

theorem crossing_mass (N U D : ℕ) :
    ∑ p ∈ Ioc N U, |(crossingPrice D p:ℝ)| ≤ (ownerPrice U:ℝ)*(((Nat.log 2 U:ℝ)+2)*U) := by
  have hs := crossing_count (le_refl U) N D
  have h0 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs) (Int.natCast_nonneg (ownerPrice U))
  have h1 := sum_le_sum (fun p (hp : p ∈ Ioc N U) => crossing_price_cap (mem_Ioc.mp hp).2 D)
  rw [←mul_sum,←Nat.cast_sum] at h1
  exact_mod_cast h1.trans h0

noncomputable def heldError (N U D m x : ℕ) : ℝ :=
  ∑ p ∈ Ioc N U, (crossingPrice D p:ℝ) *
    ∑ s ∈ range (N/3), sampleError m p (x+s)

theorem held_error_bound {B m : ℕ} (hm : 0 < m) (hb : 0 < B) (N U D x : ℕ) :
    |heldError N U D m x| ≤ roundToll N U B m := by
  unfold roundToll heldError
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (crossing_mass N U D)
    (show 0 ≤ phaseErrorCap N U B m by unfold phaseErrorCap; positivity))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  rw [abs_mul]
  have he := Nat.div_le_self N 3
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (shift_error_charge x hm ((Nat.zero_le _).trans_lt hl) hb (he.trans hl.le) he hu))
      (abs_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
