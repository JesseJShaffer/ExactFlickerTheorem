import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreBilateralRead.ReciprocalTensorClip
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

/-- Both coordinates use the identical bank. No source test above b. -/
def bilateralGrid (N b c : ℕ) :=
  ∑ d ∈ Ioc (gridRoot N) c with isZRough b d,
    ((Ioc (N*N / d) ((N*N+2*N) / d)).filter (isZRough b)).card

theorem bilateral_shear (N b : ℕ) (hd : 0 < d) :
    (((shellSet N).filter (isZRough b)).filter (d ∣ ·)).card =
      if isZRough b d then ((Ioc (N*N / d) ((N*N+2*N) / d)).filter (isZRough b)).card
      else 0 := by
  have he := shear_sum (N*N) (N*N+2*N) hd (fun u => if isZRough b u then 1 else 0)
  rw [filter_comm,card_filter]
  simp only [bilateral_read] at he
  split
  · rename_i h
    simp only [h,true_and] at he
    rw [card_filter]
    unfold shellSet
    exact_mod_cast he
  rename_i h
  simp only [h,false_and,ite_false,sum_const_zero] at he
  unfold shellSet
  exact_mod_cast he

theorem bilateral_transpose (N b c : ℕ) :
    ∑ x ∈ (shellSet N).filter (isZRough b),
      (placedDigits N x (gridRoot N) c).card = bilateralGrid N b c := by
  have he (x : ℕ) (hx : x ∈ (shellSet N).filter (isZRough b)) :
      placedDigits N x (gridRoot N) c = (Ioc (gridRoot N) c).filter (· ∣ x) := by
    ext d
    rw [placed_digit_iff (mem_filter.mp hx).1,mem_filter,mem_Ioc,and_assoc]
  rw [sum_congr rfl (fun x hx => congrArg Finset.card (he x hx))]
  simp_rw [card_filter]
  rw [sum_comm,bilateralGrid,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [←card_filter]
  exact bilateral_shear N b (Nat.zero_lt_of_lt (mem_Ioc.mp hd).1)

theorem bilateral_total_balance (hb : N < (b+1)^3)
    (hbc : b ≤ c) (hz : gridRoot N ≤ c) (hc : c ≤ N) :
    bankTotal N b c + singletonTotal N b c =
      bilateralGrid N b c + ((shellSet N).filter (isZRough c)).card := by
  rw [←bilateral_transpose,←total_clear_read N hbc,bankTotal,singletonTotal,
    ←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  exact bilateral_row_balance (mem_filter.mp hx).1 (mem_filter.mp hx).2 hb hz hc

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
