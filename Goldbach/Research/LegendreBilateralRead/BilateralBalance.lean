import Goldbach.Research.LegendreBilateralRead.BilateralOuter
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

def bankAllowance (N c x : ℕ) :=
  (bankProductsAt N c x).card + (if shellBank N x = 1 then 1 else 0) +
    residualInClip N c x

def singletonCost (N c x : ℕ) :=
  if 1 < shellBank N x ∧ shellBank N x ≤ gridRoot N then
    (clippedOuter N c x).card else 0

theorem no_clip_clear (hx : x ∈ shellSet N) (hz : gridRoot N ≤ c)
    (hd : shellBank N x ≠ 1) : ¬ isZRough c x := by
  refine fun h => hd ((unit_bank_rough hx).mpr (above_bank_iff.mpr ?_))
  exact fun p hp he => hz.trans_lt (above_bank_iff.mp h _ hp he)

/-- The lower allowance pays every clipped cell except the strikes over
    a lone lower label. The latter are charged with their original sign. -/
theorem bilateral_row_balance (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hz : gridRoot N ≤ c) (hc : c ≤ N) :
    bankAllowance N c x + singletonCost N c x =
      (placedDigits N x (gridRoot N) c).card + (if isZRough c x then 1 else 0) := by
  rw [upper_digit_partition hx hr hb hc,bankAllowance,singletonCost]
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have h1 : 1 ≤ shellBank N x := Nat.pos_of_dvd_of_pos (bank_dvd _ h0) h0
  by_cases hd : shellBank N x = 1
  · have hn : 1 ≤ N := Nat.pos_of_ne_zero fun h => by
      have hs := mem_Ioc.mp hx
      simp [h] at hs
      exact hs.1.not_ge hs.2.le
    have hr0 : residualInClip N c x = 0 := by
      simp [residualInClip,hd,hn.not_gt]
    rw [hr0,add_assoc _ (clippedOuter N c x).card,unit_cut_balance hx hc hd]
    simp [hd]
  have ht : 1 < shellBank N x := lt_of_le_of_ne h1 (Ne.symm hd)
  rw [ite_eq_right (no_clip_clear hx hz hd),ite_eq_right hd,add_zero,add_zero]
  by_cases h : shellBank N x ≤ gridRoot N
  · have hr0 : residualInClip N c x = 0 := by
      simp [residualInClip,(h.trans (grid_root_le N)).not_gt]
    rw [hr0,ite_eq_left (And.intro ht h),add_zero]
  rw [ite_eq_right (fun hv => h hv.2),add_zero,large_bank_clip hx (lt_of_not_ge h)]

def bankTotal (N b c : ℕ) :=
  ∑ x ∈ (shellSet N).filter (isZRough b), bankAllowance N c x

def singletonTotal (N b c : ℕ) :=
  ∑ x ∈ (shellSet N).filter (isZRough b), singletonCost N c x

theorem total_clear_read (N : ℕ) (hbc : b ≤ c) :
    ∑ x ∈ (shellSet N).filter (isZRough b), (if isZRough c x then 1 else 0) =
      ((shellSet N).filter (isZRough c)).card := by
  rw [←card_filter,filter_filter]
  congr 1
  ext x
  simp only [mem_filter,and_congr_right_iff]
  exact fun _ => and_iff_right_of_imp fun h =>
    above_bank_iff.mpr fun p hp hd => hbc.trans_lt (above_bank_iff.mp h _ hp hd)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
