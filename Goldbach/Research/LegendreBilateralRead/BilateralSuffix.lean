import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

open LegendreClosure.KorialFTDMFilterBank

def gridRemainder (N c : ℕ) :=
  ∑ p ∈ (Ioc c N).filter Nat.Prime,
    channelHitCount ((shellSet N).filter (isZRough (gridRoot N))) p

theorem cutoff_cover_row (hx : x ∈ shellSet N) (hz : gridRoot N ≤ c) :
    (if isZRough c x then 1 else 0) ≤
      (if x.Prime then 1 else 0) + ∑ p ∈ (Ioc c N).filter Nat.Prime,
        if isZRough (gridRoot N) x ∧ p ∣ x then 1 else 0 := by
  split
  · rename_i hr
    by_cases h : x.Prime
    · rw [ite_eq_left h]
      exact Nat.le_add_right ..
    have ht := above_bank_iff.mp hr
    have hl : (lowerBand c x).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hc⟩ := mem_filter.mp hp
      obtain ⟨pp,_,hd⟩ := (proper_read_on_shell hx).mp hp
      exact hc.not_gt (ht p pp hd)
    have ho : 0 < (upperBand c x).card := Nat.pos_of_ne_zero fun hn =>
      h ((band_empty_iff hx).mp ⟨hl,hn⟩)
    obtain ⟨p,hp⟩ := card_pos.mp ho
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨pp,hn,hd⟩ := (proper_read_on_shell hx).mp hp
    rw [←card_filter]
    exact (card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hc,hn⟩,pp⟩,
      above_bank_iff.mpr (fun q pq hq => hz.trans_lt (ht q pq hq)),hd⟩⟩).trans_le
        (Nat.le_add_left ..)
  exact Nat.zero_le _

theorem grid_cut_bound (N : ℕ) (hz : gridRoot N ≤ c) :
    ((shellSet N).filter (isZRough c)).card ≤
      ((shellSet N).filter Nat.Prime).card + gridRemainder N c := by
  rw [gridRemainder]
  simp only [channelHitCount,filter_filter,card_filter]
  rw [sum_comm (s:=(Ioc c N).filter Nat.Prime),←sum_add_distrib]
  exact sum_le_sum fun _ hx => cutoff_cover_row hx hz

/-- Neither the starting bank nor the full grid uses a primality test
    between the shell cube root and the square frontier. -/
theorem grid_prime_floor (hb : N < (b+1)^3) (hbc : b ≤ c)
    (hz : gridRoot N ≤ c) (hc : c ≤ N) :
    bankTotal N b c + singletonTotal N b c ≤
      bilateralGrid N b c + ((shellSet N).filter Nat.Prime).card + gridRemainder N c := by
  rw [bilateral_total_balance hb hbc hz hc,add_assoc]
  exact Nat.add_le_add_left (grid_cut_bound N hz) _

theorem full_grid_prime_floor (hb : N < (b+1)^3) (hbn : b ≤ N) :
    bankTotal N b N + singletonTotal N b N ≤
      bilateralGrid N b N + ((shellSet N).filter Nat.Prime).card := by
  simpa [gridRemainder] using grid_prime_floor hb hbn (grid_root_le N) le_rfl

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
