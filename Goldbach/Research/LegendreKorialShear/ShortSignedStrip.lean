import Goldbach.Research.LegendreKorialShear.MixedShearCells
import Goldbach.Research.LegendreKorialShear.TensorCorners
import Goldbach.Research.LegendreKorialShear.TensorProjection
import Goldbach.Research.LegendreKorialShear.TensorContacts
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b M p q : ℕ}

/-- Count each ordered low-high contact on a removed lower label exactly once.
    The upper label may be on either side of its strip boundary. -/
def stripRefund (N b M : ℕ) :=
  ∑ p ∈ gapPrimes b (min (2*M*b) (gridRoot N)), (shearRow N b p).card

theorem refund_label (hp : p ∈ gapPrimes b (min (2*M*b) (gridRoot N))) :
    p ∈ gapPrimes b (gridRoot N) := by
  obtain ⟨hi,h⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans (min_le_right ..)⟩,h⟩

theorem strip_refund_tensor (h2 : 2 ≤ b) (hb : N < (b+1)^3) (M : ℕ) :
    let A := headRows N b
    (stripRefund N b M:ℚ) =
      ∑ p ∈ gapPrimes b (min (2*M*b) (gridRoot N)), ∑ q ∈ gapPrimes (gridRoot N) N,
        ((clippedTensor A p q:ℚ) + p*(strikeOn A p).card +
          q*(strikeOn A q).card - A.card) / ((p:ℚ)*q) := by
  intro A
  rw [stripRefund,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hp := refund_label hi
  have h (j : ℕ) (hj : j ∈ gapPrimes (gridRoot N) N) :
      ((clippedTensor A i j:ℚ) + i*(strikeOn A i).card +
        j*(strikeOn A j).card - A.card) / ((i:ℚ)*j) =
        if j ∈ shearRow N b i then 1 else 0 := by
    rw [←joint_single_cell h2 hb hp hj]
    have hl := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hr := (mem_Ioc.mp (mem_filter.mp hj).1).1
    have h0 := (mem_filter.mp hp).2.pos
    have h1 := (mem_filter.mp hj).2.pos
    rw [clipped_tensor_count A (hl.trans_lt hr).ne,div_eq_iff (by positivity)]
    unfold jointCount
    dsimp only [A]
    push_cast
    ring
  rw [sum_congr rfl h,sum_boole]
  congr 1
  exact congrArg card (filter_mem_eq_inter.trans
    (inter_eq_right.mpr (filter_subset _ _))).symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
