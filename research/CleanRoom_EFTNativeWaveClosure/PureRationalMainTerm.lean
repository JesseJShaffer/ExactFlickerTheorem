module

public import LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Finite Euler-fraction product bound. Each source is kept as its own
exact rational pulse weight. -/
theorem rational_euler_product_ge_one_sub_sum (xs : List ℚ)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    1 - xs.sum ≤ (xs.map (fun x => 1 - x)).prod := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
      have hx : 0 ≤ x ∧ x ≤ 1 := h x (by simp)
      have ht : ∀ y ∈ tail, 0 ≤ y ∧ y ≤ 1 := by
        intro y hy
        exact h y (by simp [hy])
      have hs : 0 ≤ tail.sum := by
        apply List.sum_nonneg
        intro y hy
        exact (ht y hy).1
      have hi := ih ht
      have hm : 0 ≤ 1 - x := by nlinarith
      have hd : 0 ≤ (1 - x) *
          ((tail.map (fun y => 1 - y)).prod - (1 - tail.sum)) :=
        mul_nonneg hm (by nlinarith)
      simp only [List.sum_cons, List.map_cons, List.prod_cons]
      nlinarith

/-- A single rational reciprocal-mass test suffices for a strict positive
main bracket. This is independent of any prime-density estimate. -/
theorem rational_main_positive_of_total_reciprocal_lt_one
    (middle late : List ℚ)
    (hm : ∀ x ∈ middle, 0 ≤ x ∧ x ≤ 1)
    (ht : middle.sum + late.sum < 1) :
    late.sum < (middle.map (fun x => 1 - x)).prod := by
  have hp := rational_euler_product_ge_one_sub_sum middle hm
  nlinarith

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
