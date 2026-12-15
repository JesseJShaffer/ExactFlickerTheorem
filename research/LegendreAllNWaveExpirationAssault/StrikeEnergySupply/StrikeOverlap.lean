import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

def strikeExcess (b x : ℕ) := ((pulseBank b).filter (· ∣ x)).card - 1

/-- The exact return for any number of distinct simultaneous prime sources. -/
theorem strike_count_balance (b x : ℕ) :
    (if isZRough b x then 1 else 0) + ((pulseBank b).filter (· ∣ x)).card =
      1 + strikeExcess b x := by
  unfold strikeExcess
  by_cases h : isZRough b x
  · have he : ((pulseBank b).filter (· ∣ x)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p hp => h _ (mem_filter.mp hp).1 (mem_filter.mp hp).2
    simp [h,he]
  have he : 1 ≤ ((pulseBank b).filter (· ∣ x)).card := by
    apply card_pos.mpr
    by_contra! hf
    exact h fun p hp hd => (notMem_empty p) (hf ▸ mem_filter.mpr ⟨hp,hd⟩ :
      p ∈ (∅ : Finset ℕ))
  rw [ite_eq_right h,zero_add,Nat.add_sub_of_le he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
