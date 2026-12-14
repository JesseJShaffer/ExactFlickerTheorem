module

public import StationaryShiftFrontier

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Eliminate the stationary variable of the square-root phase.
The shifted frequency stays in the denominator. -/
theorem reciprocal_stationary_phase {j b r u C : ℚ}
    (hu : u = r + b) (hne : u ≠ 0) (hC : C = j * u ^ 2) :
    2 * j * u - b * j - r * j = C / u := by
  apply (eq_div_iff hne).2
  rw [hC, hu]
  ring

/-- The principal exponent after normalizing the reciprocal sum by
its long axis. The strict reserve is explicit. -/
theorem reciprocal_carry_primary_reserve {k R reserve δ α : ℚ}
    (hk : 0 < k) (hR : 0 < R) (hreserve : 0 < reserve)
    (hα : α ≤ (k - 1) / (2 * k) - reserve - (R - k) / (2 * k) * δ) :
    δ + (1 - k * (1 + δ - 2 * α)) / R ≤ -(2 * k * reserve) / R ∧
    -(2 * k * reserve) / R < 0 := by
  have hmul := mul_le_mul_of_nonneg_left hα (show 0 ≤ 2 * k by positivity)
  have hfirst : 2 * k * ((k - 1) / (2 * k)) = k - 1 := by
    field_simp
  have hsecond : 2 * k * ((R - k) / (2 * k)) = R - k := by
    field_simp
  have hlast : 2 * k * ((R - k) / (2 * k) * δ) = (R - k) * δ := by
    rw [← mul_assoc, hsecond]
  have hline : 2 * k * α ≤ (k - 1) - 2 * k * reserve - (R - k) * δ := by
    simpa only [mul_sub, hfirst, hlast] using hmul
  have hmain : δ * R + (1 - k * (1 + δ - 2 * α)) ≤ -(2 * k * reserve) := by
    linarith only [hline]
  constructor
  · calc
      δ + (1 - k * (1 + δ - 2 * α)) / R =
          (δ * R + (1 - k * (1 + δ - 2 * α))) / R := by field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right hR).2 hmain
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hR

/-- All secondary exponents can be checked at the intersection with
the preceding affine level. -/
theorem reciprocal_carry_secondary_reserve {δ δ₀ α a slope c R ε : ℚ}
    (hslope : 0 ≤ slope) (hc : 0 ≤ c)
    (hd : δ ≤ δ₀) (ha : a - slope * δ ≤ α)
    (hcorner : δ₀ - 1 / R + c * (1 + δ₀ - 2 * (a - slope * δ₀)) ≤ -ε) :
    δ - 1 / R + c * (1 + δ - 2 * α) ≤ -ε := by
  have hshift := mul_le_mul_of_nonneg_left hd hslope
  have hα : a - slope * δ₀ ≤ α := by linarith only [ha, hshift]
  have hφ : 1 + δ - 2 * α ≤ 1 + δ₀ - 2 * (a - slope * δ₀) := by
    linarith only [hd, hα]
  have hscaled := mul_le_mul_of_nonneg_left hφ hc
  linarith only [hcorner, hd, hscaled]

/-- The endpoint loss stays below a negative power when the
principal reciprocal exponent is negative. -/
theorem reciprocal_carry_endpoint_reserve {k R δ φ : ℚ}
    (hk : 0 < k) (hR : k ≤ R) (hd : 0 ≤ δ)
    (hφ : 1 + R * δ ≤ k * φ) :
    δ - φ ≤ -(1 / k) := by
  have hscaled := mul_le_mul_of_nonneg_right hR hd
  have hbound : (δ - φ) * k ≤ -1 := by linarith only [hφ, hscaled]
  simpa only [neg_div] using (le_div_iff₀ hk).2 hbound

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
