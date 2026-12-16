import Goldbach.Research.LegendreShortGrid.ShortGridLadder
import Goldbach.Research.LegendreShortGrid.ShortGridCompare
import Goldbach.Research.LegendreShortGrid.ShortSquareColumns
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.LegendreBilateralRead.BilateralSuffix
import Goldbach.Research.LegendreBilateralRead.BilateralOuter
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N b x : ℕ}

/-- This is the excess over the terminal column, with residual already removed. -/
def earlyContacts (N b x : ℕ) := singletonCost N N x + (shortEdges N b x).card

theorem residual_read (hb : N < (b+1)^3) (hz : b ≤ gridRoot N) (h1 : 1 ≤ b)
    (hx : x ∈ headRows N b) :
    gridCharge N x + (if x.Prime then 1 else 0) =
      (if shellBank N x = 1 then 1 else 0) + earlyContacts N b x := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  have hs := grid_charge_exact hm
  rw [←fixed_grid_column hx,square_removed_card hb hz (h1.trans hz),outer_digit_set hm] at hs
  have ht : isZRough N x ↔ x.Prime := by
    refine ⟨fun h => ?_,fun hp => prime_clears_cut hm hp le_rfl⟩
    have hl := cutoff_cover_row hm (grid_root_le N)
    by_contra hn
    simp [h,hn] at hl
  have ha := bilateral_row_balance hm hr hb (grid_root_le N) le_rfl
  simp only [bankAllowance,upper_digit_partition hm hr hb le_rfl,ht] at ha
  unfold earlyContacts
  linarith only [hs,ha]

/-- A short pair and a singleton can never occupy the same address. -/
theorem short_forces_heavy (hb : N < (b+1)^3) (h1 : 1 ≤ gridRoot N)
    (hx : x ∈ headRows N b) (he : 0 < (shortEdges N b x).card) :
    gridRoot N < shellBank N x ∧ singletonCost N N x = 0 := by
  obtain ⟨e,hm⟩ := card_pos.mp he
  have hd := mem_image_of_mem (fun a : ℕ × ℕ => a.1*a.2) hm
  rw [←square_removed_pairs hb h1,mem_filter] at hd
  obtain ⟨ht,hdv⟩ := mem_filter.mp hd.1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp ht).1
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hi).1
  have hpos : 0 < shellBank N x := Nat.pos_of_dvd_of_pos (bank_dvd _ h0) h0
  have hg := hl.trans_le (Nat.le_of_dvd hpos
    (short_composite_absorbed hi hr hb hdv hu hd.2))
  exact ⟨hg,by simp [singletonCost,hg.not_ge]⟩

theorem early_vanishes_at_unit (hb : N < (b+1)^3) (h1 : 1 ≤ gridRoot N)
    (hx : x ∈ headRows N b) (hu : shellBank N x = 1) : earlyContacts N b x = 0 := by
  have he : (shortEdges N b x).card = 0 := Nat.eq_zero_of_not_pos fun h =>
    (short_forces_heavy hb h1 hx h).1.not_ge (hu.le.trans h1)
  simp [earlyContacts,singletonCost,hu,he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
