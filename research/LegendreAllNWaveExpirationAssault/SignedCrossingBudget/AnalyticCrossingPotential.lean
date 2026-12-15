import RemainingCrossings
import AnalyticGridTurn
import AnalyticHeadGain
import AnalyticSignedHead
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
noncomputable section

variable {N t a b : ℕ}

theorem bank_gain_order : Monotone headGain := by
  apply monotone_nat_of_le_succ
  intro b
  rw [gain_tick]
  apply le_mul_of_one_le_left (gain_pos _).le
  split
  · rename_i hp
    rw [one_le_div (by exact_mod_cast (show 0 < b by linarith [hp.one_lt]))]
    exact_mod_cast b.le_succ
  exact le_rfl

/-- The unspent signed owner term, with the normalization of the original grid. -/
def crossingMass (N t : ℕ) := headGain (gridRoot N) * headGain t * (unspent N t:ℝ)

/-- Nonnegative reserve for the part below half of the final gain. -/
def lowerHalf (N t : ℕ) :=
  (max 0 (headGain (gridRoot N)-2*headGain t))^2 / 4 * bilateralGrid N t N

def columnPotential (N t : ℕ) :=
  headGain t * (headGain (gridRoot N)-headGain t) * bilateralGrid N t N + lowerHalf N t

theorem lower_half_order (h : a ≤ b) : lowerHalf N b ≤ lowerHalf N a := by
  have hm : max 0 (headGain (gridRoot N)-2*headGain b) ≤
      max 0 (headGain (gridRoot N)-2*headGain a) :=
    max_le_max le_rfl (by linarith [bank_gain_order h])
  apply mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_left ..) hm 2) (by norm_num))
    (by exact_mod_cast fixed_grid_antitone h) (by positivity) (by positivity)

theorem potential_order (hab : a ≤ b) (hb : b ≤ gridRoot N) :
    columnPotential N b ≤ columnPotential N a := by
  let L := headGain (gridRoot N)
  let w := fun t => headGain t*(L-headGain t)+(max 0 (L-2*headGain t))^2/4
  have hw (t : ℕ) : w t = (L^2 - (max 0 (2*headGain t-L))^2)/4 := by
    unfold w
    rcases le_total (2*headGain t) L with hi|hi
    · rw [max_eq_right (by linarith : 0 ≤ L-2*headGain t),
        max_eq_left (by linarith : 2*headGain t-L ≤ 0)]
      ring
    rw [max_eq_left (by linarith : L-2*headGain t ≤ 0),
      max_eq_right (by linarith : 0 ≤ 2*headGain t-L)]
    ring
  have h : w b ≤ w a := by
    rw [hw,hw]
    have hm : max 0 (2*headGain a-L) ≤ max 0 (2*headGain b-L) :=
      max_le_max le_rfl (by linarith [bank_gain_order hab])
    linarith only [pow_le_pow_left₀ (le_max_left ..) hm 2]
  have hp : 0 ≤ w a := by
    have ha : 0 ≤ L-headGain a := sub_nonneg.mpr (bank_gain_order (hab.trans hb))
    exact add_nonneg (mul_nonneg (gain_pos a).le ha) (by positivity)
  unfold columnPotential lowerHalf
  rw [←add_mul,←add_mul]
  exact mul_le_mul h (by exact_mod_cast fixed_grid_antitone hab) (by positivity) hp

theorem potential_terminal (N : ℕ) : columnPotential N (gridRoot N) = 0 := by
  have hh : headGain (gridRoot N)-2*headGain (gridRoot N) ≤ 0 :=
    by linarith [gain_pos (gridRoot N)]
  simp [columnPotential,lowerHalf,max_eq_left hh]

theorem crossing_margin (ht : N.sqrt ≤ t) (hz : t ≤ gridRoot N) :
    gridMargin N N t + lowerHalf N t =
      headGain (gridRoot N) * headGain t * ((shellSet N).filter Nat.Prime).card +
        crossingMass N t + columnPotential N t := by
  have h := congrArg (Int.cast (R:=ℝ)) (unspent_grid_step ht hz)
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast] at h
  rw [gridMargin, crossingMass, columnPotential,
    show ((headRows N t).card:ℝ) = _ from eq_add_of_sub_eq h]
  ring

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
