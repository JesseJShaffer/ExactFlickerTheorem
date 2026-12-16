import AnalyticChartFloor
import AnalyticPressure
import ChartContacts
import ChartHead
import PairReceiver
import ChartCharacters
import SignedPressure
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open CubicRSCTrapezoidGrammar
variable {N : ℕ}

/-- The reference supply loses only one logarithm relative to the primitive lattice. -/
theorem retained_cell_floor (hs : 3 ≤ N.sqrt) :
    (conicFirst N 3:ℝ) / (96*Real.log N.sqrt) ≤ referenceCells N := by
  have he : (conicFirst N 3:ℝ) =
      ∑ t ∈ chartLabels, (chartSupply N t 3:ℝ) := by
    exact_mod_cast (chart_supply_total N 3).symm
  rw [he,referenceCells,Rat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro t ht
  rw [chartBase,Rat.cast_mul]
  apply mul_le_mul_of_nonneg_left
  · simpa only [one_div] using chart_retention_floor ht hs
  exact Rat.cast_nonneg.mpr (sum_nonneg (fun _ _ => Nat.cast_nonneg _))

/-- Signed early and late deviation on the left. The prime count is still physical. -/
theorem pressure_prime_floor (hn : 2^2048 ≤ N) :
    (conicFirst N 3:ℝ) / (384*Real.log N.sqrt) ≤
      ((shellSet N).filter Nat.Prime).card + (signedPressure N:ℝ) := by
  have hs : 3 ≤ N.sqrt := by
    have h (j : ℕ) (hj : 4 ≤ j) (h : 2^j ≤ N) : 3*3 ≤ N :=
      (show 3*3 ≤ (2:ℕ)^4 by norm_num).trans ((Nat.pow_le_pow_right Nat.two_pos hj).trans h)
    exact Nat.le_sqrt.mpr (h 2048 (by norm_num) hn)
  have hN : 2 ≤ N := (show 2≤3 by norm_num).trans (hs.trans (Nat.sqrt_le_self N))
  have hq : (referenceCells N:ℝ)/4 ≤
      (conicFirst N N.sqrt:ℝ) - conicBill N N.sqrt + (signedPressure N:ℝ) := by
    exact_mod_cast pressure_large_window hn
  have hm : (conicFirst N N.sqrt:ℝ) ≤
      (((shellSet N).filter Nat.Prime).card:ℝ) + conicBill N N.sqrt := by
    exact_mod_cast conic_mixed_floor hN N.sqrt
  rw [show (384:ℝ)*Real.log N.sqrt=96*Real.log N.sqrt*4 by ring,←div_div]
  linarith only [hq,hm,retained_cell_floor hs]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
