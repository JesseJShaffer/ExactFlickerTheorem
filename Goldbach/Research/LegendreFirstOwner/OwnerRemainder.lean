import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreFirstOwner.OwnerTelescope
import Goldbach.Research.LegendreKorialRows.KorialContacts
import Goldbach.Research.LegendreKorialRows.HeightLedger
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}
open CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

theorem live_late_cover (hn : 1 < N) (hl : b ≤ P) :
    bundleRows N P ⊆ (shellSet N).filter Nat.Prime ∪
      ((gapPrimes b N).filter (¬ · ≤ P)).biUnion
        (fun p => (bundleRows N b).filter (p ∣ ·)) := by
  intro x hx
  obtain ⟨hs,hc⟩ := mem_filter.mp hx
  by_cases he : Nat.Prime x
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,he⟩)
  obtain ⟨ha,hu⟩ := mem_Ioc.mp hs
  have ht : 1 < x := by nlinarith
  have hp := Nat.minFac_prime ht.ne'
  have hh : P < x.minFac := above_bank_iff.mp hc _ hp (Nat.minFac_dvd x)
  have hm : x.minFac ≤ N := by
    by_contra! hy
    have h := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt ht) he
    nlinarith only [Nat.pow_le_pow_left hy 2,h,hu]
  refine mem_union_right _ (mem_biUnion.mpr ⟨x.minFac,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl.trans_lt hh,hm⟩,hp⟩,hh.not_ge⟩,?_⟩)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,above_bank_iff.mpr fun p h hd =>
    hl.trans_lt (above_bank_iff.mp hc p h hd)⟩,Nat.minFac_dvd x⟩

theorem live_late_count (hn : 1<N) (hl : b ≤ P) :
    (liveCount N P:ℚ) ≤ ((shellSet N).filter Nat.Prime).card + heightTail N b P := by
  have hc := (card_le_card (live_late_cover hn hl)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [heightTail,←Nat.cast_sum,liveCount]
  exact_mod_cast hc

theorem live_survival (hn : 1<N) (hm : 0 < liveCount N b)
    (hl : b ≤ P) (hp : P ≤ N)
    (he : liveEnergy N b P + 49*heightRate (gapPrimes b P) < 98) :
    (liveCount N b:ℚ) < 2000*((((shellSet N).filter Nat.Prime).card:ℚ)+heightTail N b P) := by
  have h0 : liveCount N b < 2000*liveCount N P :=
    lt_of_not_ge fun h => he.not_ge (live_emergency hm hl hp h)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (live_late_count hn hl) (by norm_num))
  exact_mod_cast h0

theorem live_full_test (hn : 1<N) (hm : 0 < liveCount N b) (hl : b ≤ N)
    (he : liveEnergy N b N + 49*heightRate (gapPrimes b N) < 98) :
    liveCount N b < 2000*((shellSet N).filter Nat.Prime).card := by
  have h := live_survival hn hm hl le_rfl he
  have hz : heightTail N b N = 0 :=
    sum_eq_zero fun p hp => False.elim ((mem_filter.mp hp).2
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
  rw [hz,add_zero] at h
  exact_mod_cast h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
