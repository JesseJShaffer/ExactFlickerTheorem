import LagClipped
import LagPeerCount
import LagExact
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open LegendreClosure.KorialFTDMFilterBank

variable {A T S : Finset ℕ} {N M r z : ℕ}

theorem lag_nested (ha : A ⊆ T) (S : Finset ℕ) (M : ℕ) :
    firstHits A S M ≤ firstHits T S M :=
  sum_le_sum fun _ _ => min_le_min_left _ (card_le_card (filter_subset_filter _ ha))

theorem lag_active_count (A S : Finset ℕ) :
    firstHits A S 1 = (S.filter fun p => 0 < channelHitCount A p).card := by
  rw [firstHits,card_filter]
  apply sum_congr rfl
  intro p _
  split
  · rename_i h
    exact min_eq_left h
  · rename_i h
    rw [Nat.eq_zero_of_not_pos h,min_eq_right (Nat.zero_le _)]

theorem lag_quiet_head (ha : A ⊆ pulse1Survivors 2 N z) (M : ℕ) :
    firstHits A (gapPrimes 0 N) M = firstHits A (gapPrimes z N) M := by
  have hs : gapPrimes z N ⊆ gapPrimes 0 N := filter_subset_filter _
    (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
  symm
  refine sum_subset hs ?_
  intro p hp hh
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have he : A.filter (p ∣ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact hh (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨above_bank_iff.mp (mem_filter.mp (ha hx)).2 p hp hd,(mem_Ioc.mp hi).2⟩,hp⟩)
  rw [channelHitCount,he,card_empty,min_eq_right (Nat.zero_le _)]

theorem lag_window_nest (hr : r ≤ z) (N : ℕ) :
    pulse1Survivors 2 N z ⊆ pulse1Survivors 2 N r := by
  intro x hx
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,above_bank_iff.mpr fun p hp hd =>
    hr.trans_lt (above_bank_iff.mp hx p hp hd)⟩

theorem lag_window_floor (hr : r ≤ z) (hu : N*N+2*N < (z+1)^3) (hm : 1 ≤ M) :
    let A := pulse1Survivors 2 N z
    (lagLight A M).card ≤ (A.filter Nat.Prime).card +
      firstHits (pulse1Survivors 2 N r) (gapPrimes z N) M := by
  intro A
  have ha : A ⊆ pulse1Survivors 2 N z := Subset.refl _
  rw [lag_peers_exact ha hu hm,lag_quiet_head ha]
  exact Nat.add_le_add_left (lag_nested (lag_window_nest hr N) _ M) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
