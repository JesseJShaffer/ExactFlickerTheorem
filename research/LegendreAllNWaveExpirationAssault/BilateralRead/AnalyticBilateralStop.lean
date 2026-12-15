import BilateralDigits
import BilateralSuffix
import BilateralGrid
import BilateralBalance
import LagPower
import LagScale
import AnalyticLagScale
import AnalyticLagSuffix
import TurnResidual
import ReciprocalBankScale
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

open FirstWave

def gridStop (N k : ℕ) := N / (lagQuota N k * lagScale N ^ 2)

variable {k : ℕ}

theorem grid_suffix_small (hk : 1 ≤ k) (hl : 200000*k*(128+k) ≤ Nat.log 2 N) :
    gridRoot N ≤ gridStop N k ∧
    k * lagScale N * gridRemainder N (gridStop N k) < N := by
  obtain ⟨hn,_,hf,hp⟩ := lag_power_room hk hl
  let D := lagQuota N k * lagScale N ^ 2
  have hd : 1 ≤ D := Nat.mul_pos (show 1 ≤ lagQuota N k from Nat.one_le_two_pow)
    (pow_pos (show 0 < lagScale N from Nat.succ_pos _) _)
  obtain ⟨_,hlf,_,_,ht⟩ := short_scale_room hn
  have hr := (Nat.sqrt_le_sqrt ((Nat.le_self_pow (by norm_num : (9:ℕ) ≠ 0) _).trans hlf)).trans
    (outer_cut_ge N)
  refine ⟨le_trans ?_ (lag_price hn hd hf).1,?_⟩
  · exact le_of_not_gt fun h => ht.not_ge
      ((Nat.pow_le_pow_left h 3).trans (icbrtNat_spec _).1)
  have he : lagScale N ^ 2 * gridRemainder N (gridStop N k) ≤
      N * (80000*(Nat.log 2 D + 7) + 4) := lag_suffix_hits hn hd hf hr
  have h0 : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.log_zero_right] at hn
    norm_num at hn
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (lagScale N))
  change k*(80000*(Nat.log 2 D+7)+5) < lagScale N at hp
  linarith only [Nat.mul_le_mul_left k he,Nat.mul_lt_mul_of_pos_left hp h0,
    Nat.zero_le (N*k)]

/-- At any requested precision k the cut is a power below the
    square frontier. The only analytic cost is the short suffix. -/
theorem bilateral_power_floor (hk : 1 ≤ k)
    (hl : 200000*k*(128+k) ≤ Nat.log 2 N) (hb : N < (b+1)^3) (hlo : b ≤ gridRoot N) :
    let c := gridStop N k
    k*lagScale N * (bankTotal N b c + singletonTotal N b c) <
      k*lagScale N * (bilateralGrid N b c + ((shellSet N).filter Nat.Prime).card) + N := by
  obtain ⟨hz,he⟩ := grid_suffix_small hk hl
  have hf := grid_prime_floor hb (hlo.trans hz) hz (Nat.div_le_self ..)
  have h := Nat.mul_le_mul_left (k*lagScale N) hf
  rw [mul_add _ _ (gridRemainder ..)] at h
  exact h.trans_lt (Nat.add_lt_add_left he _)

theorem bilateral_power_survival (hk : 1 ≤ k)
    (hl : 200000*k*(128+k) ≤ Nat.log 2 N) (hb : N < (b+1)^3) (hlo : b ≤ gridRoot N)
    (h : let c := gridStop N k
         k*lagScale N * bilateralGrid N b c + N ≤ k*lagScale N * bankTotal N b c) :
    ShellPrime N := by
  have hp : 0 < ((shellSet N).filter Nat.Prime).card := by
    refine Nat.pos_of_ne_zero fun hn => ?_
    have hf := bilateral_power_floor hk hl hb hlo
    dsimp only at hf h
    rw [hn,add_zero] at hf
    exact hf.not_ge (h.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  obtain ⟨p,hm⟩ := card_pos.mp hp
  obtain ⟨hu,ht⟩ := mem_filter.mp hm
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hu
  exact ⟨p,ht,ha,by nlinarith only [hb]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
