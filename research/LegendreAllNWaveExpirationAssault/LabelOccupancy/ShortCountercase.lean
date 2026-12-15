import WindowBudget
import BalancedWidth
import TickTent
import EvenLabelEnergy
import LiveTickDiagonal
import CrossingGram
import LagBudget
import LiftedSupply
import RemainingCrossings
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N H : ℕ}

/-- Full and lifted screens impose simultaneous restrictions for every short width. -/
theorem missed_window_cost (hn : 64 ≤ N) (hm : ¬ShellPrime N) (hh : H ≤ N.sqrt+1) :
    let b := icbrtNat N
    ((H:ℚ)*(((headRows N N.sqrt).card:ℚ) - bilateralGrid N N.sqrt N))^2 ≤
      crossingWeight N N.sqrt * windowPrice N N.sqrt H ∧
    ((H:ℚ)*max 0 (liftedSupply N b:ℚ))^2 ≤ keyMass N * windowPrice N b H := by
  obtain ⟨h2,hs⟩ := short_lift_range (show 8 ≤ N by linarith)
  have he : ((shellSet N).filter Nat.Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact hm ⟨x,hp,hl,by nlinarith⟩
  have h := early_window_budget hn (icbrtNat_spec N).2 h2 hs hh
  rw [he,card_empty,Nat.cast_zero,sub_zero] at h
  have e := unspent_grid_step (N:=N) le_rfl (outer_cut_ge N)
  rw [he,card_empty,Int.natCast_zero,zero_add] at e
  have e' : ((headRows N N.sqrt).card:ℚ) - bilateralGrid N N.sqrt N =
      (unspent N N.sqrt:ℚ) := by exact_mod_cast e
  exact ⟨by rw [e']; exact fixed_window_budget hn hh,h⟩

theorem short_pair_obstruction (hn : 2^192 ≤ N) (hm : ¬ShellPrime N)
    (hw : 2*H ≤ icbrtNat N) :
    2*((H:ℤ)*(((headRows N N.sqrt).card:ℤ) - bilateralGrid N N.sqrt N))^2 ≤
      (N:ℤ) * (H*(N:ℤ)+2*tickForward N H (contacts N N.sqrt)) := by
  have h0 : 64 ≤ N := by linarith
  have hs := (short_lift_range (show 8 ≤ N by linarith)).2
  have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr (by linarith)
  have hc := (missed_window_cost h0 hm (H:=H) (by linarith)).1
  have hg := hc.trans (mul_le_mul_of_nonneg_right
    (weight_le_keys (show 4 ≤ N by linarith)).2 (window_price_pos ..))
  have hj := mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℚ) ≤ 2)
  rw [←mul_assoc] at hj
  have hq := hj.trans (balanced_width_price hn hw N.sqrt)
  rw [tent_split h0 h2] at hq
  have hl := mul_le_mul_of_nonneg_left (live_tick_width (show 16 ≤ N by linarith))
    (Int.natCast_nonneg H)
  exact le_trans (by exact_mod_cast hq) (mul_le_mul_of_nonneg_left
    (add_le_add_left hl _) (Int.natCast_nonneg N))

/-- Once the diagonal fits, only pairs within 2H of one another can pay the deficit. -/
theorem needed_local_pairs (hn : 2^192 ≤ N) (hm : ¬ShellPrime N)
    (hw : 2*H ≤ icbrtNat N)
    (hb : (N:ℤ)^2 ≤ (H:ℤ)*(((headRows N N.sqrt).card:ℤ) - bilateralGrid N N.sqrt N)^2) :
    ((H:ℤ)*(((headRows N N.sqrt).card:ℤ) - bilateralGrid N N.sqrt N))^2 ≤
      2*(N:ℤ)*tickForward N H (contacts N N.sqrt) := by
  linarith only [short_pair_obstruction hn hm hw,mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg H)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
