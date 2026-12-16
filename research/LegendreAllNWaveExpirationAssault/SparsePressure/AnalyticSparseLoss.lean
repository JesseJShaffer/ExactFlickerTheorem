import SparseRungs
import SparseContacts
import SparsePrice
import AnalyticLagFloor
import SignedPressure
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open CubicRSCTrapezoidGrammar
variable {N : ℕ}

theorem sparse_log_close (hn : 1<N) (hj : 7 ≤ Nat.log 2 (Nat.log 2 N)) :
    Real.log N ≤ 256 * (2:ℝ)^sparseIndex N := by
  have h0 : (0:ℝ)<N := Nat.cast_pos.mpr (by linarith)
  have hv := Real.log_le_log h0
    (show (N:ℝ) ≤ 2^(256*2^sparseIndex N) by exact_mod_cast (sparse_bracket hn hj).2.le)
  rw [Real.log_pow] at hv
  push_cast at hv
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact hv.trans (mul_le_of_le_one_right (by positivity) (by linarith))

theorem sparse_log_cost (hn : 1<N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    (sparseContacts N:ℝ) ≤ (N:ℝ)/(100663296*Real.log N) := by
  have h1 : 46 ≤ sparseIndex N := Nat.le_sub_of_add_le hj
  have h2 := sparse_log_close hn (by linarith)
  have hl := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have he := (Rat.cast_le (K:=ℝ)).mpr (sparse_rung_price hn (by linarith))
  push_cast at he
  refine he.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  let j := sparseIndex N
  have h3 : (40*(j:ℝ)+25)*256*100663296 ≤ (2:ℝ)^j := by
    exact_mod_cast sparse_rung_cap h1
  calc
    _ ≤ (40*(j:ℝ)+25)*N*(100663296*(256*2^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
    _ = N*((40*(j:ℝ)+25)*256*100663296)*2^j := by ring
    _ ≤ N*(2:ℝ)^j*2^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ = N*((2:ℝ)^j)^2 := by ring

theorem sparse_analytic_onset (hn : 1<N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    2^2048 ≤ N := by
  have h0 : N ≠ 0 := by linarith
  have h1 : 1 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two h0).mpr (by rw [pow_one]; exact hn)
  have he := (Nat.le_log_iff_pow_le Nat.one_lt_two (show Nat.log 2 N ≠ 0 by linarith)).mp hj
  have hu : 2048 ≤ (2:ℕ)^53 := by norm_num
  have hl : 2048 ≤ Nat.log 2 N := hu.trans he
  have lift (i : ℕ) (hi : i ≤ Nat.log 2 N) : 2^i ≤ N :=
    (Nat.pow_le_pow_right Nat.two_pos hi).trans (Nat.pow_log_le_self 2 h0)
  exact lift 2048 hl

/-- All subunit columns have been charged, including their full positive
contribution. No empirical upper estimate of the signed terms is used. -/
theorem dense_pressure_floor (hn : 1<N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    15*(N:ℝ)/(100663296*Real.log N) ≤
      ((shellSet N).filter Nat.Prime).card + (densePressure N:ℝ) := by
  have h := lag_pressure_prime_floor (sparse_analytic_onset hn hj)
  have h1 := sparse_log_cost hn hj
  have h2 := (Rat.cast_le (K:=ℝ)).mpr (sparse_one_sided N)
  rw [Rat.cast_add] at h2
  have he : (N:ℝ)/(6291456*Real.log N) = 16*N/(100663296*Real.log N) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he] at h
  simp only [div_eq_mul_inv] at h h1 ⊢
  linarith only [h,h1,h2]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
