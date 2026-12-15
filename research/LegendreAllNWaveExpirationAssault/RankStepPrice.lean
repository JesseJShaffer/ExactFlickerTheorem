import LowerFactorRank
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

def rankStep (x : ℕ) := (19*bigOmega x-25)/90

theorem step_value (r t : ℕ) : 2^r*(t+1) ≤ 2^t+2^r*r := by
  by_cases h : r ≤ t
  · induction t, h using Nat.le_induction with
    | base => rw [mul_add,mul_one,add_comm]
    | succ k hk ih =>
      rw [pow_succ]
      linarith only [ih,Nat.pow_le_pow_right (by norm_num : 0<2) hk]
  exact le_add_left (Nat.mul_le_mul_left _ (lt_of_not_ge h))

theorem short_rank_step {N x : ℕ} (hl : N*N < x) (hu : x ≤ N*N+2*N) :
    rankStep x*(shortDivisors N x).card ≤ ∑ d ∈ shortDivisors N x, bigOmega d := by
  by_cases h : 25 ≤ 19*bigOmega x
  · have hh : 90*rankStep x + 25 ≤ 19*bigOmega x := by
      unfold rankStep
      exact (Nat.add_le_add_right (Nat.mul_div_le (19*bigOmega x-25) 90) _).trans
        (Nat.sub_add_cancel h).le
    have ht : 90*(rankStep x:ℤ)+25 ≤ 19*bigOmega x := by exact_mod_cast hh
    have ha : (rankStep x:ℤ)*(shortDivisors N x).card ≤
        ∑ d ∈ shortDivisors N x, (bigOmega d:ℤ) := by
      linarith only [short_rank_supply hl hu,
        mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg (shortDivisors N x).card)]
    exact_mod_cast ha
  have he : rankStep x = 0 := by simp [rankStep,Nat.sub_eq_zero_of_le (lt_of_not_ge h).le]
  rw [he,zero_mul]
  exact Nat.zero_le _

theorem short_step_charge {N x : ℕ} (hl : N*N < x) (hu : x ≤ N*N+2*N) :
    2^rankStep x*(shortDivisors N x).card ≤
      ∑ d ∈ shortDivisors N x, 2^bigOmega d := by
  have h := short_rank_step hl hu
  have ht := sum_le_sum (s:=shortDivisors N x) (fun d _ => step_value (rankStep x) (bigOmega d))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one] at ht
  linarith only [ht,Nat.mul_le_mul_left (2^rankStep x) h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
