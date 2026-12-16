import StripCounts
import StripLadder
import StripScale
import LagPower
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

/-- Actual hits in the two strips. Clip each strip at the end of its own band. -/
def stripContact (N b M : ℕ) :=
  stripBill N b b (min (2*M*b) (gridRoot N)) +
  stripBill N b (gridRoot N) (min (2*M*gridRoot N) N)

theorem strip_contact_cost (hl : 2^53 ≤ Nat.log 2 N) :
    (Nat.log 2 N / 8+2)^2 * stripContact N (icbrtNat N) (lagQuota N 320000000)
      ≤ 42*(lagDepth N 320000000+1)*N := by
  let j := lagDepth N 320000000
  let k := Nat.log 2 N / 8
  let M := lagQuota N 320000000
  let b := icbrtNat N
  let z := gridRoot N
  obtain ⟨_,hk,hb,hk2,hbz,hlo,hhi⟩ := strip_scales hl
  have hn : 2*M*z ≤ N :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2^k)^2)).trans hhi
  have hu : 2^(j+1)*z*(2^k)^2 ≤ N := by rw [pow_succ']; exact hhi
  have hv : 2^(j+1)*b*(2^k)^2 ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbz)).trans hu
  have hs := strip_ladder hk hb hk2 hv
  have ht := strip_ladder hk hb (hk2.trans hbz) hu
  rw [pow_succ' 2 j] at hs ht
  change (k+2)^2 * (stripBill N b b (min (2*M*b) z) +
    stripBill N b z (min (2*M*z) N)) ≤ 42*(j+1)*N
  rw [min_eq_left hlo,min_eq_left hn,mul_add]
  exact (Nat.add_le_add hs ht).trans_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
