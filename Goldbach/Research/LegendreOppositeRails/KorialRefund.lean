import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreKorialRows.KorialStep
import Goldbach.Research.LegendreOppositeRails.KorialChart
import Goldbach.Research.LegendreOppositeRails.KorialBalance
import Goldbach.Research.LegendreOppositeRails.KorialTerminal
import Goldbach.Research.LegendreOppositeRails.OppositePair
import Goldbach.Research.LegendreOppositeRails.OppositePrice
import Goldbach.Research.LegendreOppositeRails.OppositeReturn
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N b x : ℕ}

/-- Two rejected arms are a single address. The unique shared mark
is the product of the two distinct primes selected at this step. -/
theorem late_bundle_refund (hb : 3 ≤ b) (hs : b ≤ N.sqrt) :
    (bundleClear N b).card + oppositeMass N =
      (conicScreen N N.sqrt).card + bundleMoment N N.sqrt 2 := by
  have he : bundleClear N b = (conicScreen N N.sqrt).filter (fun x => oppositeMarks x = ∅) := by
    ext x
    rw [mem_filter]
    refine ⟨bundle_screen hb hs,?_⟩
    rintro ⟨hx,h⟩
    obtain ⟨hr,hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hr).1,above_bank_iff.mpr
      (fun p hp hd => hs.trans_lt (above_bank_iff.mp hc p hp hd))⟩,(bundle_above_head hs hx).trans h⟩
  have ha : bundleRows N N.sqrt = conicScreen N N.sqrt := by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨bundle_unit (hb.trans hs) h,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩⟩
  rw [he,card_filter,oppositeMass,bundleMoment,ha,←sum_add_distrib]
  have ho : (conicScreen N N.sqrt).card = ∑ _ ∈ conicScreen N N.sqrt, (1:ℕ) := by simp
  rw [ho]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [ray_binomial,bundleStrikes]
  change _ = 1 + (bundleStrikes N N.sqrt i).card.choose 2
  rw [bundle_above_head le_rfl hi]
  simp only [←card_eq_zero]
  have hc := opposite_pair_limit hi
  generalize (oppositeMarks i).card = k at *
  interval_cases k <;> norm_num [Nat.choose]

/-- A lower cut using just the single and double moments. -/
theorem two_moment_floor (hn : N < (b+1)^3) :
    5*(bundleRows N b).card + 2*bundleMoment N b 2 ≤
      5*(bundleClear N b).card + 5*bundleMoment N b 1 := by
  have h (x : ℕ) (hx : x ∈ bundleRows N b) :
      5 + 2*(rayHits (bundleBank N b x) 2 x).card ≤
      5*(if bundleStrikes N b x = ∅ then 1 else 0) + 5*(rayHits (bundleBank N b x) 1 x).card := by
    rw [ray_binomial,ray_binomial]
    simp only [←card_eq_zero]
    have hc := bundle_depth hn hx
    generalize (bundleStrikes N b x).card = k at *
    interval_cases k <;> norm_num [Nat.choose]
  have ha := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ 5,
    ←mul_sum,←mul_sum,←mul_sum,←card_filter] at ha
  exact ha

theorem fourth_moment_refund (hn : N < (b+1)^3) :
    5*bundleMoment N b 5 ≤ bundleMoment N b 4 := by
  rw [bundleMoment,bundleMoment,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [ray_binomial,ray_binomial]
  have hc := bundle_depth hn hx
  generalize (bundleStrikes N b x).card = k at *
  interval_cases k <;> norm_num [Nat.choose]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
