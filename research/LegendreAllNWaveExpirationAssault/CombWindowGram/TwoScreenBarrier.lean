import AdaptiveOwnerWindows
import PhaseSupply
import OuterRungRate
import OneSidedScreen
import CrossingGram
import LagBudget
import ComplementBudget
import SignedLagPressure
import LiftedSupply
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

/-- A missed shell forces both signed window costs at every owner-dependent width. -/
theorem missed_two_screen_cost (hn : 64 ≤ N) (hm : ¬ShellPrime N) :
    let b := icbrtNat N
    let L := (1-gapRate b N.sqrt)*(1-gapRate (gridRoot N) N)*(headRows N b).card + mixedReturn N b
    ∀ width : ℕ → ℕ, (∀ p, 0 < width p) →
      (L + ∑ x ∈ headRows N b, (shortRefund N x:ℚ))^2 ≤
        crossingWeight N N.sqrt * ownerWindowPrice N N.sqrt width ∧
      (max 0 L)^2 ≤ keyMass N * ownerWindowPrice N b width := by
  have h4 : 4 ≤ N := by linarith
  obtain ⟨h2,hs⟩ := short_lift_range (show 8 ≤ N by linarith)
  have he : ((shellSet N).filter Nat.Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact hm ⟨x,hp,hl,by nlinarith⟩
  have ha := early_positive_square h4 (icbrtNat_spec N).2 hs
  rw [he,card_empty,Nat.cast_zero,sub_zero] at ha
  have h := (missed_lag_obstruction (show 1 ≤ N by linarith) hm).2.1
  have h3 := (icbrtNat_spec N).2.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hs) 3)
  rw [← lag_pressure_exact h3 (h2.trans hs) le_rfl] at h
  have e := congrArg (fun i : ℤ => (i:ℚ)) (lifted_supply_exact h4 (icbrtNat_spec N).2 hs)
  push_cast at e
  dsimp only
  rw [←lifted_phase_split,e]
  intro width hw
  obtain ⟨hw0,hw1⟩ := weight_le_keys h4
  exact ⟨h.trans (mul_le_mul_of_nonneg_left (adaptive_owner_bound (h2.trans hs) hw).1 hw0),
    ha.trans (mul_le_mul_of_nonneg_left (adaptive_owner_bound h2 hw).1 (hw0.trans hw1))⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
