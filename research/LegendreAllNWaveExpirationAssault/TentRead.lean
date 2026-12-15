import AddressTent
import ReversePrices
import DyadicLoss
import PriceShift
import ExteriorGrid
import OwnerPrice
import OrderedPayments
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem level_count (N Y m H : ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ s ∈ range m, (crest30 (max 5 (min N ((Y-(s+H))/p))) - 1)) =
    ∑ i ∈ range N, levelMark i * (min m (markEnd Y p i-H) : ℕ) := by
  simp only [crest_profile N Y _ hp]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←tent_count,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Nat.lt_sub_iff_add_lt,mul_ite,mul_one,mul_zero]

theorem trace_count (N m H : ℕ) :
    (∑ s ∈ range m, backwardValue N (s+H)) =
      ∑ p ∈ oldExterior N, ∑ i ∈ range N,
        (ownerPrice p : ℤ)*levelMark i * (min m (markEnd (shellTop N) p i-H) : ℕ) := by
  unfold backwardValue priceTrace
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [←mul_sum,level_count N (shellTop N) m H (exterior_source hp).2.2.pos,mul_sum]
  exact sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)

def pairedRamp (m H r : ℕ) : ℤ :=
  (shiftTent m r : ℤ) - shiftTent m (r-H)

def rowRead (N m p i : ℕ) :=
  (ownerPrice p : ℤ)*levelMark i*pairedRamp m (clipWidth N) (markEnd (shellTop N) p i)

theorem double_trace (N m H : ℕ) :
    2*(∑ s ∈ range m, backwardValue N (s+H)) -
      (∑ s ∈ range (2*m), backwardValue N (s+H)) =
    ∑ p ∈ oldExterior N, ∑ i ∈ range N,
      (ownerPrice p : ℤ)*levelMark i * (shiftTent m (markEnd (shellTop N) p i-H) : ℤ) := by
  rw [trace_count,trace_count,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←shift_tent_value]
  ring

theorem tilt_rows (N m : ℕ) :
    tilt N m = ∑ i ∈ range N, ∑ p ∈ oldExterior N, rowRead N m p i := by
  have h := double_trace N m 0
  simp only [Nat.add_zero,Nat.sub_zero] at h
  have hh := double_trace N m (clipWidth N)
  rw [tilt,clipMass,clipMass]
  simp only [clipScore,sum_sub_distrib]
  rw [sum_comm]
  simp only [rowRead,pairedRamp,mul_sub,sum_sub_distrib,←h,←hh]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
