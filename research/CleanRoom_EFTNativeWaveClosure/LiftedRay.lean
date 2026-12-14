module

public import DualFrontier

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd
  bPulse_eq_zero_iff_not_dvd)

/-- The extra factor q is retained even on a repeated prime strike. -/
def liftedRay (q r x : ℕ) : ℚ :=
  if q ∣ x then (q:ℚ)*placedRay r (x/q) else 0

theorem lifted_pulse {q d x : ℕ} (hq : 0 < q) (hd : 0 < d) (hx : 0 < x) :
    (if q ∣ x then bPulse d (x/q) 0 else 0) = bPulse (q*d) x 0 := by
  have he : 1 ≤ x+0 := hx
  by_cases h : q ∣ x
  · rw [ite_eq_left h]
    have hu : 1 ≤ x/q+0 := Nat.div_pos (Nat.le_of_dvd hx h) hq
    have hh : q*d ∣ x+0 ↔ d ∣ x/q+0 := by
      rw [add_zero,add_zero]
      conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hq, Nat.mul_div_cancel' h]
    by_cases hv : d ∣ x/q+0
    · rw [(bPulse_eq_one_iff_dvd hd hu).mpr hv,
        (bPulse_eq_one_iff_dvd (Nat.mul_pos hq hd) he).mpr (hh.mpr hv)]
    rw [(bPulse_eq_zero_iff_not_dvd hd hu).mpr hv,
      (bPulse_eq_zero_iff_not_dvd (Nat.mul_pos hq hd) he).mpr (mt hh.mp hv)]
  rw [ite_eq_right h,(bPulse_eq_zero_iff_not_dvd (Nat.mul_pos hq hd) he).mpr
    (fun hv => h ((dvd_mul_right q d).trans hv))]

theorem lifted_ray_expansion {q r x : ℕ} (hq : 0 < q) (hr : 0 < r) (hx : 0 < x) :
    liftedRay q r x = shadowDivisorWeight r.primeFactors
      (fun d => (↑(q*d):ℚ)*↑(bPulse (q*d) x 0)) := by
  unfold liftedRay placedRay shadowDivisorWeight
  split
  · rename_i h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have he := lifted_pulse hq (ray_product_label hr ht).2.1 hx
    rw [ite_eq_left h] at he
    unfold rayProduct at he
    simp only [he,Nat.cast_mul]
    ring
  rename_i h
  symm
  apply Finset.sum_eq_zero
  intro t ht
  have he := lifted_pulse hq (ray_product_label hr ht).2.1 hx
  rw [ite_eq_right h] at he
  unfold rayProduct at he
  simp only [← he,Nat.cast_zero,mul_zero]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
