import StripContact
import AnalyticPairStarts
import LagScale
import LagPower
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

theorem strip_coefficient (hl : 2^53 ≤ Nat.log 2 N) :
    1000*42*(lagDepth N 320000000+1)*5000000*lagScale N ≤ (Nat.log 2 N/8+2)^2 := by
  let j := lagDepth N 320000000
  let k := Nat.log 2 N / 8
  let B := lagScale N
  have hj : 64000000000000*j ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hk : Nat.log 2 N < 8*(k+1) := Nat.lt_mul_div_succ _ (by norm_num)
  have h1 : 64000000000000*(j+1) ≤ 2*B := by
    change 64000000000000*(j+1) ≤ 2*(Nat.log 2 N + 2)
    linarith only [hj,hl]
  have h2 : B ≤ 8*(k+2) := by unfold B lagScale; linarith only [hk]
  change 1000*42*(j+1)*5000000*B ≤ (k+2)^2
  linarith only [Nat.mul_le_mul_right B h1, Nat.pow_le_pow_left h2 2,
    Nat.zero_le ((k+2)^2)]

theorem strip_contact_share (hl : 2^53 ≤ Nat.log 2 N) :
    1000*stripContact N (icbrtNat N) (lagQuota N 320000000) ≤
      (headRows N (icbrtNat N)).card := by
  have ha := Nat.mul_le_mul_left (42*(lagDepth N 320000000+1)) (cube_pair_floor hl)
  have hb := Nat.mul_le_mul_right (headRows N (icbrtNat N)).card (strip_coefficient hl)
  apply le_of_mul_le_mul_left _ (show 0 < (Nat.log 2 N / 8 + 2)^2 by positivity)
  linarith only [strip_contact_cost hl,ha,hb]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
