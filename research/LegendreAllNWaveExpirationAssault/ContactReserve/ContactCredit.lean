import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank

/-- Count only distinct upper sources beyond the first at each address. -/
def contactCredit (N b y : ℕ) :=
  ∑ x ∈ shellSet N with isZRough b x, ((upperBand y x).card - 1)

theorem contact_credit_exact (N b y : ℕ) :
    (rootWindow N b y).card +
      ∑ p ∈ gapPrimes y N, channelHitCount ((shellSet N).filter (isZRough b)) p =
    ((shellSet N).filter (isZRough b)).card + contactCredit N b y := by
  let T := (shellSet N).filter (isZRough b)
  have he : ∑ p ∈ gapPrimes y N, channelHitCount T p =
      ∑ x ∈ T, (upperBand y x).card := by
    have hf (x : ℕ) (hx : x ∈ T) :
        upperBand y x = (gapPrimes y N).filter (· ∣ x) := by
      ext p
      simp only [upperBand,gapPrimes,mem_filter,mem_Ioc,proper_read_on_shell (mem_filter.mp hx).1]
      tauto
    rw [sum_congr (rfl : T = T) (fun x hx => congrArg Finset.card (hf x hx))]
    unfold channelHitCount
    simp only [card_filter]
    rw [sum_comm]
  have hs : rootWindow N b y = T.filter fun x => (upperBand y x).card = 0 := by
    unfold T
    rw [rootWindow,filter_filter]
  rw [hs,he,card_filter]
  have hu : T.card = ∑ _x ∈ T, (1:ℕ) := by simp
  rw [hu,contactCredit,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i h
    rw [h]
  · rename_i h
    exact (zero_add _).trans (Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr h)).symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
