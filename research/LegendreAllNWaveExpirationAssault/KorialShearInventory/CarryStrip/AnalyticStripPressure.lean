import StripScale
import StripBalance
import StripContact
import StripCore
import AnalyticStripFirst
import AnalyticPressureThreshold
import AnalyticPairBound
import LagPower
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N M : ℕ}


theorem missed_strip_pressure (hl : 2^53 ≤ Nat.log 2 N) (hm : ¬ ShellPrime N) :
    let b := icbrtNat N
    let A := (headRows N b).card
    let M := lagQuota N 320000000
    (49*A + 50*lowerCredit N b)^2 ≤ 750*stripCost N b M := by
  let b := icbrtNat N
  let M := lagQuota N 320000000
  let A := (headRows N b).card
  have hM : 1 ≤ M := (show 1 ≤ 2 by norm_num).trans (strip_scales hl).1
  have hz : (headRows N b).filter Nat.Prime = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨ha,hw⟩ := mem_Ioc.mp (mem_filter.mp hx).1
    exact hm ⟨x,hp,ha,by linarith only [hw]⟩
  have h := strip_shell_floor (icbrtNat_spec N).2 hM
  dsimp only at h
  rw [hz,card_empty,Nat.cast_zero,sub_zero] at h
  have hr := (strip_rate_le hM N b).trans (large_pair_inputs hl).2.2.2
  have hs := h.trans (mul_le_mul_of_nonneg_right hr (by positivity))
  have hd : 50*((stripContact N b M:ℚ) + stripStarts N b M) ≤ A := by
    exact_mod_cast (Nat.mul_le_mul_left 50 (Nat.add_le_add_left
      (strip_first_le hM N b) (stripContact N b M))).trans (strip_share hl)
  have hx : 49*(A:ℚ) + 50*lowerCredit N b ≤
      50*max 0 ((A:ℚ) + lowerCredit N b - stripContact N b M - stripStarts N b M) := by
    exact le_trans (by linarith only [hd]) (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by norm_num : (0:ℚ) ≤ 50))
  have hy := pow_le_pow_left₀ (by positivity) hx 2
  change (max 0 ((A:ℚ) + lowerCredit N b - stripContact N b M - stripStarts N b M))^2 ≤
    3/10 * stripCost N b M at hs
  have he : (49*(A:ℚ) + 50*lowerCredit N b)^2 ≤ 750*stripCost N b M := by
    linarith only [hy,hs]
  exact_mod_cast he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
