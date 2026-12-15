import EarlierProjection
import EarlierLabelCells
import ColumnSupport
import ColumnTranspose
import PrefixColumns
import OctaveObstruction
import PrefixUnitCrest
import FlickerWaveform.PrefixCoset_Definition
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset FlickerWaveform.PrefixCoset_Definition LegendreClosure.KorialFTDMFilterBank

def earlierBill (N : ℕ) (a : ℕ → ℤ) :=
  ∑ p ∈ columnLabels N, earlierRead N a p

theorem earlier_base (N : ℕ) : earlierBill N earlierMark = cutExcess N N := by
  rw [transpose_cut le_rfl]
  exact sum_congr rfl fun _ hp => (earlier_projection hp).symm

theorem earlier_transfer (N : ℕ) (a b : ℕ → ℤ) (t : ℤ) :
    earlierBill N (fun j => a j - t*b j) = earlierBill N a - t*earlierBill N b := by
  simp only [earlierBill,earlierRead,mul_sub,sum_sub_distrib]
  simp only [mul_left_comm _ t,←mul_sum]

/-- The new part has zero mean along each complete q-copy stack.
Here its coefficient includes the actual clipped holding time. -/
theorem earlier_promote {W q : ℕ} (hw : 1 ≤ W) (hq : q.Prime) (hf : ¬q ∣ W) (N : ℕ) :
    earlierBill N (unitJump (q*W)) =
    ((q:ℤ)-1)*earlierBill N (unitJump W) -
      (W:ℤ)*earlierBill N (fun j => (bFilterW W j:ℤ)*wOrthZ q j) := by
  unfold earlierBill earlierRead
  simp only [unitJump_promotion hw hq hf,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  exact sum_congr rfl fun i _ => by ring

def earlierCorrection (W j : ℕ) :=
  unitJump W j - ((W:ℤ)-W.totient)*earlierMark j

theorem invariant_gap (N W : ℕ) (C : ℤ) :
    (W-W.totient:ℤ)*C + earlierBill N (earlierCorrection W) - earlierBill N (unitJump W) =
    (W-W.totient:ℤ)*(C-cutExcess N N) := by
  unfold earlierCorrection
  rw [earlier_transfer,earlier_base]
  ring

theorem transferred_pressure {N W : ℕ} (hn : 2^50 ≤ N) (hd : ¬ ShellPrime N)
    (hw : 1 < W) :
    7*((W:ℤ)-W.totient)*N^2 + 4*earlierBill N (earlierCorrection W) ≤
    4*earlierBill N (unitJump W) := by
  have he := invariant_gap N W 0
  have hp : 0 ≤ (W:ℤ)-W.totient :=
    sub_nonneg.mpr (Int.ofNat_le.mpr (Nat.totient_lt W hw).le)
  linarith only [he,mul_le_mul_of_nonneg_left (full_cut_cost hn hd) hp]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
