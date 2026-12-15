import AnalyticPairBound
import HighPairSeparation
import PairBandRead
import LiftedSupply
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

def lowerCredit (N b : ℕ) :=
  ∑ x ∈ headRows N b, missedLowerRepeats (gridRoot N) x

theorem pressure_supply (hl : 2^53 ≤ Nat.log 2 N)
    (hu : uniqueExposure N (icbrtNat N) N.sqrt ≤ 3*(headRows N (icbrtNat N)).card^2) :
    2*((headRows N (icbrtNat N)).card:ℤ) < 15*liftedSupply N (icbrtNat N) := by
  have h := joint_pair_bound hl (show N.sqrt ≤ gridRoot N from outer_cut_ge N)
    (by norm_num : (0:ℚ) ≤ 7/30) (large_pair_inputs hl).2.2.1
  have ha := pair_cost_small (large_head_pos hl) (by norm_num) (x:=2/15)
    (by norm_num) h (by exact_mod_cast hu) (by norm_num)
  rw [band_read_supply] at ha
  exact_mod_cast (show 2*((headRows N (icbrtNat N)).card:ℚ) <
    15*liftedSupply N (icbrtNat N) by linarith only [ha])

theorem pressure_prime_floor (hl : 2^53 ≤ Nat.log 2 N)
    (hu : uniqueExposure N (icbrtNat N) (gridRoot N) ≤ 3*(headRows N (icbrtNat N)).card^2) :
    let b := icbrtNat N
    let A := headRows N b
    A.card + 45*lowerCredit N b < 45*(A.filter Nat.Prime).card := by
  have h := joint_pair_bound hl (le_refl (gridRoot N))
    (by norm_num : (0:ℚ) ≤ 3/10) (large_pair_inputs hl).2.2.2
  have ha := pair_cost_small (large_head_pos hl) (by norm_num) (x:=1/45)
    (by norm_num) h (by exact_mod_cast hu) (by norm_num)
  have he := congrArg (fun i : ℤ => (i:ℚ)) (band_read_terminal (icbrtNat_spec N).2)
  push_cast at he
  dsimp only [lowerCredit]
  apply Nat.cast_lt (α:=ℚ) |>.mp
  push_cast
  linarith only [ha,he]

/-- Every missed shell has to exceed the off-diagonal threshold, including
the credit from repeated lower sources with no high digit. -/
theorem missed_unique_pressure (hl : 2^53 ≤ Nat.log 2 N) (hm : ¬ ShellPrime N) :
    let b := icbrtNat N
    let A := (headRows N b).card
    (39*A + 40*lowerCredit N b)^2 ≤
      480*uniqueExposure N b (gridRoot N) + 12*A^2 := by
  let b := icbrtNat N
  have hz : (headRows N b).filter Nat.Prime = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨ha,hw⟩ := mem_Ioc.mp (mem_filter.mp hx).1
    exact hm ⟨x,hp,ha,by linarith only [hw]⟩
  have he := band_read_terminal (icbrtNat_spec N).2
  rw [hz,card_empty,←Nat.cast_sum] at he
  have hc : (bandRead N b (gridRoot N):ℚ) = -(lowerCredit N b:ℚ) := by
    exact_mod_cast eq_neg_of_add_eq_zero_left he
  have h := joint_pair_bound hl (le_refl (gridRoot N))
    (by norm_num : (0:ℚ) ≤ 3/10) (large_pair_inputs hl).2.2.2
  dsimp only at h ⊢
  rw [hc,max_eq_right (by change 0 ≤ 39*((headRows N b).card:ℚ)/40 - -(lowerCredit N b:ℚ)
                          rw [sub_neg_eq_add]
                          positivity)] at h
  apply Nat.cast_le (α:=ℚ) |>.mp
  push_cast
  unfold b at h
  linarith only [h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
