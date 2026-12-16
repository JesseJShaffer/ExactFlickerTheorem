import ArcLinear
import AnalyticJointFloor
import SignedPressure
import PairReceiver
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open CubicRSCTrapezoidGrammar
variable {N : ℕ}

/-- The physical prime count plus the signed pressure has a uniform lower bound.
The pressure has neither been omitted nor assumed to have a sign. -/
theorem lag_pressure_prime_floor (hn : 2^2048 ≤ N) :
    (N:ℝ)/(6291456*Real.log N) ≤ ((shellSet N).filter Nat.Prime).card +
      (signedPressure N:ℝ) := by
  have ha (j : ℕ) (hj : 94 ≤ j) (h : 2^j ≤ N) : 2^94 ≤ N :=
    (Nat.pow_le_pow_right Nat.two_pos hj).trans h
  have hl := ha 2048 (by norm_num) hn
  have hs : 2 ≤ N.sqrt := Nat.le_sqrt.mpr ((by norm_num : 2*2 ≤ (2:ℕ)^94).trans hl)
  have hN : 2 ≤ N := hs.trans (Nat.sqrt_le_self N)
  have h1 := Real.log_pos (show (1:ℝ) < N.sqrt by exact_mod_cast hs)
  have h2 := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hr := Real.log_le_log (by positivity : (0:ℝ)<(N.sqrt:ℝ)^2)
    (show (N.sqrt:ℝ)^2 ≤ N by exact_mod_cast Nat.sqrt_le' N)
  rw [Real.log_pow,Nat.cast_ofNat] at hr
  have h3 : (N:ℝ) ≤ 32768*conicFirst N 3 := by exact_mod_cast initial_cell_linear hl
  refine le_trans ?_ (pressure_prime_floor hn)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h3 h1.le,
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (conicFirst N 3))]

theorem empty_shell_pressure (hn : 2^2048 ≤ N)
    (he : (shellSet N).filter Nat.Prime = ∅) :
    (N:ℝ)/(6291456 * Real.log N) ≤ (signedPressure N:ℝ) := by
  simpa only [he, card_empty, Nat.cast_zero, zero_add] using lag_pressure_prime_floor hn

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
