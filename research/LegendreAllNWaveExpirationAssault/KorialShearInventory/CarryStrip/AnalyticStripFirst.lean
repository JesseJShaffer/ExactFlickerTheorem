import AnalyticStripRoom
import StripScale
import StripContact
import LagQuotaRoom
import LagPower
import LagScale
import AnalyticFirstHits
import AnalyticPairStarts
import QuotaBalance
import PairHeadRoom
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

theorem strip_input_room (hl : 2^53 ≤ Nat.log 2 N) :
    800000000 * (80000 * (Nat.log 2 (lagQuota N 320000000 * lagScale N ^ 2) + 7) + 5)
      ≤ 3*lagScale N := by
  let j := lagDepth N 320000000
  let B := lagScale N
  have hB : 2^53 ≤ B := hl.trans (Nat.le_add_right ..)
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hj : 64000000000000*j ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hk : 53 ≤ Nat.log 2 B := (Nat.le_log_iff_pow_le (by norm_num) hb.ne').mpr hB
  have hE : B^2 < 2^(2*(Nat.log 2 B+1)) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) B) (by norm_num)
  have hh : 2^j*B^2 < 2^(j+2*(Nat.log 2 B+1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hE (by positivity)
  have hg := Nat.log_lt_of_lt_pow (by positivity : 2^j*B^2 ≠ 0) hh
  have he := (quota_log_room hk).trans (Nat.pow_log_le_self 2 hb.ne')
  change 800000000 * (80000 * (Nat.log 2 (2^j * B ^ 2) + 7) + 5) ≤ 3*B
  linarith only [hg,he,hj,show Nat.log 2 N ≤ B from Nat.le_add_right ..]

theorem strip_starts (hl : 2^53 ≤ Nat.log 2 N) :
    160 * quotaStarts N (icbrtNat N) (lagQuota N 320000000) ≤
      3 * (headRows N (icbrtNat N)).card := by
  let M := lagQuota N 320000000
  have hm : 1 ≤ M := (show 1 ≤ 2 by norm_num).trans (strip_scales hl).1
  have hu : M ≤ lagQuota N 160000000 :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.div_le_div_left (by norm_num :
      200000*160000000 ≤ 200000*320000000) (by norm_num))
  have hx := (quota_input_room hl hm hu).1
  have h := first_hits_bound (N:=N) (M:=M) (le_trans (by norm_num) hl) hm hx
    ((Nat.sqrt_le_self _).trans (pair_head_room hl).1) (A:=headRows N (icbrtNat N)) (Subset.refl _)
    (Subset.refl (gapPrimes 0 N))
  have hb : 0 < lagScale N := by unfold lagScale; positivity
  have hs : 800000000 * lagScale N * quotaStarts N (icbrtNat N) M ≤ 3*N := by
    apply le_trans (Nat.mul_le_mul_left _ (quota_first_hits ..))
    apply le_of_mul_le_mul_left _ hb
    linarith only [Nat.mul_le_mul_left 800000000 h,Nat.mul_le_mul_left N (strip_input_room hl)]
  apply le_of_mul_le_mul_left _ (show 0 < 5000000 * lagScale N by positivity)
  change 5000000 * lagScale N * (160 * quotaStarts N (icbrtNat N) M) ≤ _
  linarith only [hs,cube_pair_floor hl]

theorem strip_share (hl : 2^53 ≤ Nat.log 2 N) :
    let M := lagQuota N 320000000
    let b := icbrtNat N
    50 * (stripContact N b M + quotaStarts N b M) ≤ (headRows N b).card := by
  dsimp only
  linarith only [strip_starts hl,strip_contact_share hl,Nat.zero_le (headRows N (icbrtNat N)).card]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
