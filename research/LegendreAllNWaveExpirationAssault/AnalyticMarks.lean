import ShortPath
import DyadicLoss
import Goldbach.Research.JhObstruction.JhMarkRelay
import MarkProduct
import SourceExchange
import AnalyticDiscount
import AnalyticWaveSupply
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem high_mark_gain {N R m x y : ℕ} (hr : 1 ≤ R) (hn : N ≤ x)
    (he : x+m=y) (hu : y ≤ R*m)
    (ha : ∀ t : ℕ, N ≤ t → (2000:ℝ)*R*|Chebyshev.theta t - t| < t) :
    2^(36*m/25) ≤ newSources x y := by
  have hx := ha x hn
  have hxy : x ≤ y := by linarith
  have hy := ha y (hn.trans hxy)
  have hy' : (y:ℝ) ≤ R*m := by exact_mod_cast hu
  have ht : (x:ℝ) + m = y := by exact_mod_cast he
  have hg : 999*(m:ℝ) < 1000*(Chebyshev.theta y-Chebyshev.theta x) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) R)
    have hc : 0 ≤ (2000:ℝ)*R := by positivity
    linarith only [hx,hy,hy',mul_le_mul_of_nonneg_left (le_abs_self (Chebyshev.theta x-x)) hc,
      mul_le_mul_of_nonneg_left (neg_le_abs (Chebyshev.theta y-y)) hc,
      congrArg (fun t : ℝ => (R:ℝ)*t) ht,Nat.cast_nonneg (α:=ℝ) m,ht]
  have hpos : (0:ℝ) < primorialUpTo x := by exact_mod_cast primorialUpTo_pos x
  have hpos' : (0:ℝ) < newSources x y := by exact_mod_cast newSources_pos x y
  rw [generated_mark_value,generated_mark_value,←primorial_step hxy,Nat.cast_mul,
      Real.log_mul hpos.ne' hpos'.ne'] at hg
  have hd : (↑(36*m/25):ℝ)*25 ≤ 36*m := by exact_mod_cast Nat.div_mul_le_self (36*m) 25
  have hb := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (36*m/25))
  have hj : Real.log ((2:ℝ)^(36*m/25)) < Real.log (newSources x y) := by
    rw [Real.log_pow]
    linarith only [hg,hd,hb,Nat.cast_nonneg (α:=ℝ) m]
  exact_mod_cast ((Real.log_lt_log_iff (by positivity) hpos').mp hj).le

theorem generated_scale_gain (R : ℕ) (hr : 1 ≤ R) :
    ∃ M : ℕ, ∀ x y m : ℕ, M ≤ x → x+m=y → y ≤ R*m → 2^(36*m/25) ≤ newSources x y := by
  obtain ⟨M,_,h⟩ := relative_mark_tail (2000*R) (by linarith)
  push_cast at h
  exact ⟨M, fun _ _ _ hx he hu => high_mark_gain hr hx he hu h⟩

/-- The number b of discarded widest scales is chosen first. The
remaining estimate concerns only shifts of width at most 2Y / 2^b. -/
theorem localized_drop (b : ℕ) (hb : 4 ≤ b) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ¬FirstWave.ShellPrime N →
      let k := shiftLevels N-b
      (99*(N:ℤ)-190)*shiftLength N k < 10*(shiftLoss N k:ℤ) := by
  obtain ⟨M,h⟩ := generated_scale_gain (2^b) (Nat.one_le_pow _ _ (by norm_num))
  refine ⟨max M (max (2^25) (2^(2^b))),fun N hn => ?_⟩
  obtain ⟨hv,hg⟩ := max_le_iff.mp hn
  obtain ⟨ha,hr⟩ := max_le_iff.mp hg
  exact retained_landing ha hb hr (fun x y m hx => h x y m (hv.trans hx))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
