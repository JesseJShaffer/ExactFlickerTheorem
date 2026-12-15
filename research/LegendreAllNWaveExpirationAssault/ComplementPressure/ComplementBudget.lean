import ComplementMatching
import LagBudget
import LiftedSupply
import LiftedColumns
import SignedLagPressure
import CrossingGram
import RemainingCrossings
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhRelayAnchors
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import EvenLabelEnergy

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b R : ℕ} {M : Finset Contact} {f : Contact → Contact}

theorem matching_prime_floor (hn : 64 ≤ N) (hb : N < (b+1)^3)
    (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) (hr : R ≤ 2*N.sqrt)
    (hm : localOpposites N b R M f) :
    (max 0 ((liftedSupply N b:ℚ) - ((shellSet N).filter Nat.Prime).card))^2 ≤
      keyMass N * ((matchedPressure N b M + reversalPrice N b:ℤ):ℚ) := by
  have h4 : 4 ≤ N := by linarith
  have h := lag_prime_floor h4 hb h2 hs
  rw [←lag_pressure_exact hb h2 hs] at h
  have hm' := add_le_add_left (matching_bound hn h2 hr hm) (reversalPrice N b)
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm')
    ((weight_le_keys h4).1.trans (weight_le_keys h4).2))

/-- At the later screen no correction for deleted rows is needed. -/
theorem exact_matching_floor (hn : 64 ≤ N) (hr : R ≤ 2*N.sqrt)
    (hm : localOpposites N N.sqrt R M f) :
    (unspent N N.sqrt:ℚ)^2 ≤ crossingWeight N N.sqrt * (matchedPressure N N.sqrt M:ℚ) := by
  have h4 : 4 ≤ N := by linarith
  have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr h4
  have h3 : N < (N.sqrt+1)^3 := by
    rw [pow_succ,sq]
    exact (Nat.lt_succ_sqrt N).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h := crossing_signed_square h4 le_rfl (outer_cut_ge N)
  rw [fixed_lag_pressure h4,←lag_pressure_exact h3 h2 le_rfl] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast matching_bound hn h2 hr hm) (weight_le_keys h4).1)

/-- A missed shell has to fail both tests, simultaneously, even at the
earlier cube-root screen. The nonnegative part is taken before squaring. -/
theorem missed_lag_obstruction (hn : 1 ≤ N) (hm : ¬ShellPrime N) :
    let b := icbrtNat N
    30 ≤ N ∧
    (((headRows N N.sqrt).card:ℚ) - bilateralGrid N N.sqrt N)^2 ≤
      crossingWeight N N.sqrt * (lagPressure N N.sqrt:ℚ) ∧
    (max 0 (liftedSupply N b:ℚ))^2 ≤
      keyMass N * ((lagPressure N b + reversalPrice N b:ℤ):ℚ) := by
  have h30 : 30 ≤ N := le_of_not_gt fun h => hm (first_thirty_shells hn h)
  have h4 : 4 ≤ N := by linarith
  obtain ⟨h2,hs⟩ := short_lift_range (show 8 ≤ N by linarith)
  have he : ((shellSet N).filter Nat.Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact hm ⟨x,hp,hl,by nlinarith⟩
  have h := lag_prime_floor h4 (icbrtNat_spec N).2 h2 hs
  rw [he,card_empty,Nat.cast_zero,sub_zero] at h
  have e := unspent_grid_step (N:=N) le_rfl (outer_cut_ge N)
  rw [he,card_empty,Int.natCast_zero,zero_add] at e
  have e' : ((headRows N N.sqrt).card:ℚ) - bilateralGrid N N.sqrt N =
      (unspent N N.sqrt:ℚ) := by exact_mod_cast e
  refine ⟨h30,?_,h⟩
  rw [e',←fixed_lag_pressure h4]
  exact crossing_signed_square h4 le_rfl (outer_cut_ge N)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
