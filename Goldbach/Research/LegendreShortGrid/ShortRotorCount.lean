import Goldbach.Research.LegendreShortGrid.ShortRotorInjection
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreShortGrid.ShortOwnerCrossing
import Goldbach.Research.LegendreShortGrid.DepthPairBudget
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b x : ℕ}

def labelHits (A : Finset ℕ) (u v : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes u v, ((strikeOn A p).card:ℚ)

def rotorTax (N b : ℕ) : ℕ :=
  ∑ x ∈ headRows N b, (shortEdges N b x \ keptShort N b x).card

theorem short_row_balance (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    1 + (keptShort N b x).card ≤
      (if x.Prime then 1 else 0) + (digitSet N b x).card := by
  have hh : (keptShort N b x).card ≤ ((digitSet N b x).erase x.minFac).card :=
    card_le_card_of_injOn (shortImage x) (by
      rintro ⟨p,q⟩ hc
      exact short_maps_to hb hx hc) (short_image_injective hb hx)
  rcases (digitSet N b x).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · have he := (rung_support hx).symm.trans h
    have hpr := (band_empty_iff (z:=0) (mem_filter.mp hx).1).mp
      (by simp [lowerBand,upperBand,he])
    simpa only [h,hpr,ite_true,erase_empty,card_empty,add_le_add_iff_left] using
      (add_le_add_right hh 1)
  have h1 := card_pos.mpr (show (digitSet N b x).Nonempty from ⟨p,hp⟩)
  rw [card_erase_of_mem (owner_digit hx hp)] at hh
  exact (Nat.add_le_add_left hh 1).trans
    (le_trans (by rw [add_comm,Nat.sub_add_cancel h1]) (Nat.le_add_left ..))

theorem crossed_row (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    1 + (keptShort N b x).card + 2*(if ownerCross N x then 1 else 0) ≤
      (if x.Prime then 1 else 0) + (digitSet N b x).card := by
  by_cases h : ownerCross N x
  · have h0 : keptShort N b x = ∅ := by simp [keptShort,crossed_no_short hx h]
    rw [ite_eq_left h,h0,card_empty]
    exact (crossed_capacity hx h).trans (Nat.le_add_left ..)
  simpa only [ite_eq_right h,mul_zero,add_zero] using short_row_balance hb hx

theorem short_total_balance (hb : N < (b+1)^3) :
    let A := headRows N b
    (A.card:ℚ) + (∑ x ∈ A, ((shortEdges N b x).card:ℚ)) + 2 * (crossedRows N b).card ≤
      ((A.filter Nat.Prime).card:ℚ) + labelHits A b N + rotorTax N b := by
  let A := headRows N b
  have h (x : ℕ) (hx : x ∈ A) :
      1 + (shortEdges N b x).card + 2*(if ownerCross N x then 1 else 0) ≤
        (if x.Prime then 1 else 0) + (digitSet N b x).card +
        (shortEdges N b x \ keptShort N b x).card := by
    have h1 := crossed_row hb hx
    have h2 := card_sdiff_add_card_eq_card
      (show keptShort N b x ⊆ shortEdges N b x from filter_subset ..)
    linarith only [h1,h2]
  have hs := sum_le_sum h
  rw [sum_add_distrib,←mul_sum] at hs
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole] at hs
  have hcounts : (∑ x ∈ A, (digitSet N b x).card) =
      ∑ p ∈ gapPrimes b N, (strikeOn A p).card := by
    apply Nat.cast_injective (R:=ℚ)
    simp only [Nat.cast_sum,digitSet,strikeOn,←sum_boole]
    rw [sum_comm]
  rw [hcounts] at hs
  dsimp only [labelHits,rotorTax,crossedRows]
  exact_mod_cast hs

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
