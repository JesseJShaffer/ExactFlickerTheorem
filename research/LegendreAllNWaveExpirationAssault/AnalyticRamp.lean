import PrefixRamps
import PrefixColumns
import AnalyticDiscount
import AnalyticWaveSupply
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem eventual_bank_ceiling :
    ∃ M : ℕ, ∀ x : ℕ, M ≤ x → primorialUpTo x ≤ 2^(29*x/20) := by
  obtain ⟨M,_,h⟩ := relative_mark_tail 1000 (by norm_num)
  refine ⟨max M 1000,fun x hx => ?_⟩
  obtain ⟨hm,hl⟩ := max_le_iff.mp hx
  have hv := h x hm
  norm_num only [Nat.cast_ofNat] at hv
  have hj : 1000*Chebyshev.theta x < 1001*(x:ℝ) := by
    linarith only [hv,le_abs_self (Chebyshev.theta x-x)]
  have ht : (29:ℝ)*x < (↑(29*x/20):ℝ)*20 + 20 := by
    have h' := (Nat.div_lt_iff_lt_mul (by norm_num : 0<20)).mp (Nat.lt_succ_self (29*x/20))
    exact_mod_cast (show 29*x < 29*x/20*20+20 by linarith only [h'])
  have hb := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (29*x/20))
  have hh : Real.log (primorialUpTo x) < Real.log ((2:ℝ)^(29*x/20)) := by
    rw [Real.log_pow,← generated_mark_value]
    linarith only [ht,hb,hj,show (1000:ℝ) ≤ x by exact_mod_cast hl]
  have hp : (0:ℝ) < primorialUpTo x := by exact_mod_cast primorialUpTo_pos x
  exact_mod_cast ((Real.log_lt_log_iff hp (by positivity)).mp hh).le

theorem eventual_prefix_pressure :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ¬ShellPrime N → ∀ K : ℕ, 5*N ≤ 7*K → K ≤ N →
      (210*(K:ℤ)-146*N)*↑(N/3) < 7*cutExcess N K := by
  obtain ⟨M,h⟩ := eventual_bank_ceiling
  refine ⟨max M (2^50),fun N hn hd _ hh hk => ?_⟩
  obtain ⟨hm,hl⟩ := max_le_iff.mp hn
  exact upper_bank_ramp hl hd (fun _ hx => h _ (hm.trans hx)) hk hh


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
