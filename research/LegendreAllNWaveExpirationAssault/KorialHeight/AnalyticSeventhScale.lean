import AnalyticHeightSupply
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
variable {N d : ℕ}

theorem seventh_supply (hd : 10^12 ≤ Real.log d) (hn : d^19 ≤ N) (A : ℕ) :
    (N:ℝ) ≤ 1000*Real.log ((d^7:ℕ):ℝ)*
      (((Ioc A (A+2*N)).filter (isZRough (d^7))).card:ℝ) := by
  have h0 : 0 < d := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,Real.log_zero] at hd
    norm_num at hd
  have he (j : ℕ) : Real.log ((d^j:ℕ):ℝ) = j*Real.log d := by rw [Nat.cast_pow,Real.log_pow]
  apply height_supply (c:=d^6)
  · rw [he]
    push_cast
    linarith
  · exact Nat.pow_le_pow_right h0 (by norm_num)
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right h0 (by norm_num)
  · rwa [←pow_mul,←pow_add]
  rw [he,he]
  push_cast
  linarith

theorem log_ratio_nineteen {y : ℝ} (hy : 0<y) (hu : y ≤ 27149/10000) :
    Real.log y ≤ 9988/10000 := by
  apply (Real.log_le_iff_le_exp hy).mpr
  refine hu.trans (le_trans ?_ (Real.sum_le_exp_of_nonneg
    (by norm_num : (0:ℝ)≤9988/10000) 8))
  norm_num [sum_range_succ,Nat.factorial]

theorem seventh_bank_limit (hd : 10^12 ≤ Real.log d)
    (hn : d^19 ≤ N) (hu : N < (2*d)^19) :
    recipPrimeSum (d^7) N ≤ 999/1000 := by
  have hv : 2 ≤ d := by
    by_contra! he
    interval_cases d <;> norm_num at hd
  have he : 2 ≤ d^7 := by
    exact (by norm_num : 2≤(2:ℕ)^7).trans (Nat.pow_le_pow_left hv _)
  have hdn : d^7 ≤ N := (Nat.pow_le_pow_right (show 0<d by linarith)
    (by norm_num : 7 ≤ 19)).trans hn
  have h0 : 0<(d:ℝ) := Nat.cast_pos.mpr (by linarith)
  have h1 : (1:ℝ)<N := by exact_mod_cast he.trans hdn
  have hs := Real.log_pos h1
  have hx : Real.log N ≤ Real.log ((2*(d:ℝ))^19) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hu.le)
  rw [Real.log_pow,Real.log_mul (by norm_num) h0.ne'] at hx
  push_cast at hx
  refine (reciprocal_prime_sum_elementary_bounds he hdn).2.trans ?_
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  have hp : 0 < 7*Real.log d := by linarith
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h2 : Real.log N/(7*Real.log d) ≤ 27149/10000 := by
    rw [div_le_iff₀ hp]; linarith
  have h3 : 3/(7*Real.log d) ≤ 2/10000 := by
    rw [div_le_iff₀ hp]; linarith
  linarith only [log_ratio_nineteen (div_pos hs hp) h2,h3]

theorem seventh_supply_integer (hd : 10^12 ≤ Real.log d) (hn : d^19 ≤ N) (A : ℕ) :
    N ≤ 1000*(Nat.log 2 (d^7)+1)*((Ioc A (A+2*N)).filter (isZRough (d^7))).card := by
  have h0 : 0 < d := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,Real.log_zero] at hd
    norm_num at hd
  have h := Real.log_le_log (Nat.cast_pos.mpr (pow_pos h0 7))
    (show ((d^7:ℕ):ℝ) ≤ 2^(Nat.log 2 (d^7)+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two (d^7)).le)
  rw [Real.log_pow] at h
  have hh := h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
  exact_mod_cast (seventh_supply hd hn A).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1000)) (Nat.cast_nonneg _))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
