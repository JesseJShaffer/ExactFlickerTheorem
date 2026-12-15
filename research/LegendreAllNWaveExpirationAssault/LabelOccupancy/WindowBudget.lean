import WindowMoment
import LabelTicks
import EvenLabelEnergy
import OneSidedScreen
import LiftedSupply
import LagBudget
import SignedLagPressure
import CrossingGram
import RemainingCrossings
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N H b : ℕ}

def windowPrice (N b H : ℕ) : ℚ :=
  ((N:ℚ)+H*gridRoot N)*tickEnergy N H (contacts N b)

theorem window_price_pos (N b H : ℕ) : 0 ≤ windowPrice N b H := by
  have h : 0 ≤ tickEnergy N H (contacts N b) := sum_nonneg fun _ _ => sq_nonneg _
  unfold windowPrice
  positivity

theorem fixed_window_budget (hn : 64 ≤ N) (hh : H ≤ N.sqrt+1) :
    ((H:ℚ)*unspent N N.sqrt)^2 ≤ crossingWeight N N.sqrt * windowPrice N N.sqrt H := by
  have h4 : 4 ≤ N := by linarith
  have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr h4
  have h3 : N < (N.sqrt+1)^3 := by
    rw [pow_succ,sq]
    exact (Nat.lt_succ_sqrt N).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hs := crossing_signed_square h4 le_rfl (outer_cut_ge N)
  rw [fixed_lag_pressure h4,←lag_pressure_exact h3 h2 le_rfl] at hs
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg (H:ℚ))).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight_le_keys h4).1
  unfold windowPrice
  exact_mod_cast short_window_bound hn h2 hh

/-- A single earlier screen suffices. Squaring after the signed total
removes the entire per-column reversal price. -/
theorem early_window_budget (hn : 64 ≤ N) (hb : N < (b+1)^3)
    (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) (hh : H ≤ N.sqrt+1) :
    ((H:ℚ)*max 0 ((liftedSupply N b:ℚ)-((shellSet N).filter Nat.Prime).card))^2 ≤
      keyMass N * windowPrice N b H := by
  have h4 : 4 ≤ N := by linarith
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (early_positive_square h4 hb hs) (sq_nonneg (H:ℚ))).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((weight_le_keys h4).1.trans (weight_le_keys h4).2)
  unfold windowPrice
  exact_mod_cast short_window_bound hn h2 hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
