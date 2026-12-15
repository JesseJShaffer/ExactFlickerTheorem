import FourThreshold
import TreeInteractions
import AnalyticWaveSupply
import DyadicLoss
import Goldbach.Research.JhObstruction.JhMarkRelay
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem generated_mark_value (x : ℕ) :
    Chebyshev.theta x = Real.log (primorialUpTo x) := by
  have h : x.primesLE = derivedGeneratorFinset x := by
    ext p
    rw [Nat.mem_primesLE,mem_derivedGeneratorFinset_iff_prime]
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast,primorial_eq_prod_primesLE,h,primorialUpTo]

/-- The threshold is needed for the long prefix only. No prime
asymptotic for a square interval is used here. -/
theorem generated_mark_octaves :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ x : ℕ, M ≤ x → 2^(36*x/25) ≤ primorialUpTo x := by
  obtain ⟨M,hM,h⟩ := relative_mark_tail 1000 (by norm_num)
  refine ⟨M,hM,fun x hx => ?_⟩
  have hv := h x hx
  norm_num only [Nat.cast_ofNat] at hv
  have hj : 999*(x:ℝ) < 1000*Chebyshev.theta x := by
    linarith only [hv,neg_le_abs (Chebyshev.theta x-x)]
  have he : (↑(36*x/25):ℝ)*25 ≤ 36*x := by exact_mod_cast Nat.div_mul_le_self (36*x) 25
  have hb := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (36*x/25))
  have hh : Real.log ((2:ℝ)^(36*x/25)) < Real.log (primorialUpTo x) := by
    rw [Real.log_pow,← generated_mark_value]
    linarith only [hj,hb,he,Nat.cast_nonneg (α:=ℝ) x]
  have hp : (0:ℝ) < primorialUpTo x := by exact_mod_cast primorialUpTo_pos x
  have ht := (Real.log_lt_log_iff (by positivity) hp).mp hh
  exact_mod_cast ht.le

theorem terminal_loss_necessary :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ¬ShellPrime N →
      (5*(N:ℤ)-19)*shiftLength N (shiftLevels N) < shiftLoss N (shiftLevels N) := by
  obtain ⟨M,_,h⟩ := generated_mark_octaves
  refine ⟨max M (2^25),fun N hn => missed_discount_drop (max_le_iff.mp hn).2 (fun x hx => h x ?_)⟩
  exact (max_le_iff.mp hn).1.trans ((Nat.le_mul_of_pos_right N
    (show 0 < N by linarith [(max_le_iff.mp hn).2])).trans hx)

theorem eventually_four_distinct :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ¬ShellPrime N →
      let d := shiftLevels N
      300*((N:ℤ)*shiftLength N d)^4 < (d:ℤ)^3*treeFour N d := by
  obtain ⟨M,_,h⟩ := generated_mark_octaves
  refine ⟨max M (2^128),fun N hn => four_discount (max_le_iff.mp hn).2 (fun x hx => h x ?_)⟩
  exact (max_le_iff.mp hn).1.trans ((Nat.le_mul_of_pos_right N
    (show 0 < N by linarith [(max_le_iff.mp hn).2])).trans hx)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
