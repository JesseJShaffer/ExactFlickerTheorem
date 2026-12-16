import QuotaBalance
import LagQuotaRoom
import AnalyticFirstHits
import AnalyticPairStarts
import AnalyticPairBound
import AnalyticPressureThreshold
import LagPower
import LagScale
import PairHeadRoom
import PairBandRead
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N M : ℕ}

theorem quota_share (hl : 2^53 ≤ Nat.log 2 N) (hm : 1 ≤ M)
    (hu : M ≤ lagQuota N 160000000) :
    40 * quotaStarts N (icbrtNat N) M ≤ (headRows N (icbrtNat N)).card := by
  obtain ⟨hx,he⟩ := quota_input_room hl hm hu
  have h := first_hits_bound (N:=N) (M:=M) (le_trans (by norm_num) hl) hm hx
    ((Nat.sqrt_le_self _).trans (pair_head_room hl).1) (A:=headRows N (icbrtNat N)) (Subset.refl _)
    (Subset.refl (gapPrimes 0 N))
  have hb : 0 < lagScale N := by unfold lagScale; positivity
  have hs : 200000000 * lagScale N * quotaStarts N (icbrtNat N) M ≤ N := by
    apply le_trans (Nat.mul_le_mul_left _ (quota_first_hits ..))
    apply le_of_mul_le_mul_left _ hb
    linarith only [Nat.mul_le_mul_left 200000000 h,Nat.mul_le_mul_left N he]
  apply le_of_mul_le_mul_left _ (show 0 < 5000000 * lagScale N by positivity)
  linarith only [hs,cube_pair_floor hl]

theorem missed_quota_pressure (hl : 2^53 ≤ Nat.log 2 N) (hm : ¬ ShellPrime N)
    (hM : 1 ≤ M) (hu : M ≤ lagQuota N 160000000) :
    let b := icbrtNat N
    let A := (headRows N b).card
    (39*A + 40*lowerCredit N b)^2 ≤ 480*quotaCost N b M := by
  let b := icbrtNat N
  let z := gridRoot N
  let A := (headRows N b).card
  have hb : N < (b+1)^3 := (icbrtNat_spec N).2
  have hz : (headRows N b).filter Nat.Prime = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨ha,hw⟩ := mem_Ioc.mp (mem_filter.mp hx).1
    exact hm ⟨x,hp,ha,by linarith only [hw]⟩
  have he := band_read_terminal hb
  rw [hz,card_empty,←Nat.cast_sum] at he
  have hc : (bandRead N b z:ℚ) + lowerCredit N b = 0 := by exact_mod_cast he
  have hd : (A:ℚ) ≤ bandRead N b z + quotaStarts N b M + quotaRest N b M := by
    exact_mod_cast quota_balance N b M
  have hf : 40*(quotaStarts N b M:ℚ) ≤ A := by exact_mod_cast quota_share hl hM hu
  have hx : 39*(A:ℚ) + 40*lowerCredit N b ≤ 40*quotaRest N b M := by
    linarith only [hc,hd,hf]
  have hy := pow_le_pow_left₀ (by positivity) hx 2
  have hr := (quota_rate_le N b M).trans (large_pair_inputs hl).2.2.2
  have hs := (quota_cs N b M).trans (mul_le_mul_of_nonneg_right hr (by positivity))
  have h : (39*(A:ℚ) + 40*lowerCredit N b)^2 ≤ 480*quotaCost N b M := by
    linarith only [hy,hs]
  exact_mod_cast h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
