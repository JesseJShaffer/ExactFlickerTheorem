import LagByPeriod
import LagInterior
import HeightInterior
import KorialContacts
import KorialChart
import ChartContacts
import ChartCharacters
import PairReceiver
import SparseRank
import ArcMultiplicity
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b t p x y k P L : ℕ}
open PowerBitmapAndBackfillClock

theorem lag_outer_label (hs : b ≤ N.sqrt) (p : ℕ) (hp : 0<p) :
    (∑ t ∈ chartLabels, chartContact N t N.sqrt p) ≤ 4*(heightLoad N b p:ℚ) := by
  have he (x : ℕ) (hx : x ∈ conicScreen N N.sqrt) :
      ((fullCells N x).card:ℚ)*↑(PrimePulseGenerator.PrimePulseGeneratorSource.bPulse p 0 x) =
      if p ∣ x then ((fullCells N x).card:ℚ) else 0 := by
    rw [chart_contact_pulse hx hp]
    split <;> simp
  have hs' : conicScreen N N.sqrt ⊆ bundleRows N b := by
    intro x hx
    obtain ⟨hr,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,above_bank_iff.mpr
      fun q hq hd => hs.trans_lt (above_bank_iff.mp hh q hq hd)⟩
  unfold chartContact
  rw [chart_disjoint_sum,sum_congr rfl he,←sum_filter,heightLoad,mul_comm]
  refine (sum_le_sum (fun x h => show ((fullCells N x).card:ℚ) ≤ 4 from
    by exact_mod_cast screened_cell_bound (mem_filter.mp h).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hs'))) (by positivity)

theorem lag_outer_price (hs : b ≤ N.sqrt) (P : ℕ) :
    (conicBill N N.sqrt:ℚ) ≤ lagInsideBill N P + 4*heightTail N b P := by
  rw [←chart_contact_total]
  simp only [←sum_filter_add_sum_filter_not (gapPrimes N.sqrt N) (· ≤ P),sum_add_distrib]
  rw [lagInsideBill,lagSources,add_le_add_iff_left,sum_comm,heightTail,mul_sum]
  have h : (gapPrimes N.sqrt N).filter (fun p => ¬p ≤ P) ⊆
      (gapPrimes b N).filter (fun p => ¬p ≤ P) := by
    apply filter_subset_filter
    apply filter_subset_filter
    exact Ioc_subset_Ioc_left hs
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity)
  exact sum_le_sum fun p hp => lag_outer_label hs p (mem_filter.mp (mem_filter.mp hp).1).2.pos

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
