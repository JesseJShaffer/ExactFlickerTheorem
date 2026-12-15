import LabelSpan
import LabelTicks
import WindowMoment
import EvenLabelEnergy
import ComplementMatching
import OneSidedScreen
import LagBudget
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b H t : ℕ} {i : Contact}

theorem contact_prime (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ N.sqrt)
    (hi : i ∈ contacts N b) : (i.1+1).Prime := by
  obtain ⟨ht,hx⟩ := mem_sigma.mp hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  exact placed_below_cube (mem_filter.mp hx).1 (mem_filter.mp hx).2 hb hs
    (show 1 ≤ N.sqrt by linarith) le_rfl
    ((placed_digit_iff (mem_filter.mp hx).1).mpr ⟨Nat.lt_succ_of_le hl,hu,hd⟩)

theorem tick_area (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) (H : ℕ) :
    ((occupiedTicks H (contacts N b)).card:ℚ) ≤ keyMass N*((N:ℚ)+H*gridRoot N) := by
  have he : occupiedTicks H (contacts N b) =
      (middleKeys N).biUnion fun t => occupiedTicks H (labelSlice N b t) := by
    rw [tick_partition]
    ext k
    constructor
    · intro h
      obtain ⟨t,ht,hk⟩ := mem_biUnion.mp h
      obtain ⟨i,hi,_⟩ := mem_biUnion.mp hk
      obtain ⟨hic,rfl⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨i.1,mem_filter.mpr ⟨ht,contact_prime hb h2 hs hic⟩,hk⟩
    intro h
    obtain ⟨t,ht,hk⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨t,(mem_filter.mp ht).1,hk⟩
  rw [he,keyMass,sum_mul]
  apply le_trans (Nat.cast_le.mpr (card_biUnion_le ..))
  rw [Nat.cast_sum]
  refine sum_le_sum fun t ht => ?_
  have h0 : 0 < t := lt_of_lt_of_le (by linarith : 0 < N.sqrt)
    (mem_Ico.mp (mem_filter.mp ht).1).1
  rw [one_div,le_inv_mul_iff₀ (by positivity : 0 < (t:ℚ))]
  exact_mod_cast tick_span_bound (N:=N) (H:=H) (t:=t) h2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
