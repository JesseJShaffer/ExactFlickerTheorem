import RimValuationCount
import AnalyticFactorialShift
import QuotientFactorialTower
import SignedCrest
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Mathlib.NumberTheory.Chebyshev
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem clock_log_total (N : ℕ) :
    ∑ p ∈ derivedGeneratorFinset N, (Nat.log p N:ℝ)*Real.log p ≤ 7*(N:ℝ) := by
  have h : N.primesLE = derivedGeneratorFinset N := by
    ext p
    rw [Nat.mem_primesLE,mem_derivedGeneratorFinset_iff_prime]
  have hv := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) N)
  rw [Chebyshev.psi_eq_sum_mul_log_prime,h] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (Nat.cast_nonneg _))

theorem prefix_log_total {N k : ℕ} (_hn : 0 < N) (hk : Nat.log 2 N ≤ k) :
    ∑ p ∈ derivedGeneratorFinset N, (liftedHeight N 1 k p:ℝ)*Real.log p ≤
      (N:ℝ)*Real.log N := by
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos N))
    (Nat.cast_le.mpr (Nat.factorial_le_pow N) : (N.factorial:ℝ) ≤ ((N^N:ℕ):ℝ))
  have hc := factorial_tower_read (d:=1) (x:=N) le_rfl hk
  rw [Nat.div_one] at hc
  rw [hc,depthProduct,Nat.cast_prod,Real.log_prod,Nat.cast_pow,Real.log_pow] at h
  · simp only [Nat.cast_pow,Real.log_pow] at h
    exact h
  exact fun p hp => by
    have := (mem_derivedGeneratorFinset_iff_prime.mp hp).2.pos
    positivity

theorem clock_charge_bound {N H L k : ℕ} (hn : 1 ≤ N) (hk : Nat.log 2 N ≤ k)
    (hh : H+L ≤ 2*N) :
    ∑ p ∈ derivedGeneratorFinset N, priceTower (N*N) H L 1 k p ≤
      (L:ℝ)*H*Real.log N+63*L*N := by
  have hs (p : ℕ) (hp : p ∈ derivedGeneratorFinset N) :
      (N:ℝ)*priceTower (N*N) H L 1 k p ≤ L*H*((liftedHeight N 1 k p:ℝ)*Real.log p) +
      9*L*N*((Nat.log p N:ℝ)*Real.log p) := by
    obtain ⟨hu,hg⟩ := mem_derivedGeneratorFinset_iff_prime.mp hp
    have h := Nat.cast_le (α:=ℝ) |>.mpr (rim_valuation_count hg hu hh k)
    push_cast at h
    unfold priceTower
    linarith only [mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p)]
  have hc := sum_le_sum hs
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hc
  have ht := mul_le_mul_of_nonneg_left (clock_log_total N) (show (0:ℝ) ≤ 9*L*N by positivity)
  have hu := mul_le_mul_of_nonneg_left (prefix_log_total hn hk)
    (show (0:ℝ) ≤ L*H by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by exact_mod_cast hn)
  linarith only [hc,ht,hu]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
