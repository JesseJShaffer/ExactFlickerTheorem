import Goldbach.Research.LegendreKorialShear.PairBandRead
import Goldbach.Research.LegendreKorialShear.LiftedSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b : ℕ}

def doubleLower (N b : ℕ) : ℤ :=
  ∑ x ∈ headRows N b, (2*((lowerBand (gridRoot N) x).card:ℤ)+(outerBand N x).card)

def centeredJoint (N b : ℕ) : ℤ :=
  ∑ x ∈ headRows N b, (10*((lowerBand (gridRoot N) x).card:ℤ)-7) *
    (5*((outerBand N x).card:ℤ)-2)

theorem centered_integer_count (hb : N < (b+1)^3) :
    let A := headRows N b
    50*((A.filter Nat.Prime).card:ℤ) = 36*(A.card:ℤ) - 15*doubleLower N b +
      centeredJoint N b + 50*(∑ x ∈ A, (missedLowerRepeats (gridRoot N) x:ℤ)) := by
  dsimp only
  rw [←band_read_terminal hb,mul_add,add_left_inj]
  have h : 36*((headRows N b).card:ℤ) = ∑ _x ∈ headRows N b, (36:ℤ) := by
    simp [mul_comm]
  rw [h,bandRead,doubleLower,centeredJoint,mul_sum,mul_sum,
    ←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold upperSign; ring

/-- Simultaneous bounds on the two bands leave a fiftieth of the carrier
    plus the entire earlier-owner credit. -/
theorem centered_integer_floor (hb : N < (b+1)^3)
    (hg : doubleLower N b ≤ 2*((headRows N b).card:ℤ))
    (hk : -5*((headRows N b).card:ℤ) ≤ centeredJoint N b) :
    let A := headRows N b
    A.card + 50*(∑ x ∈ A, missedLowerRepeats (gridRoot N) x) ≤
      50*(A.filter Nat.Prime).card := by
  have h := centered_integer_count hb
  dsimp only at h ⊢
  zify
  linarith only [h,hg,hk]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
