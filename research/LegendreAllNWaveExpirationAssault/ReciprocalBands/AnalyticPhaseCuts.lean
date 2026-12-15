import AnalyticPhaseRays
import AnalyticBankBudget
import CrossingRulerThreshold
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {N i : ℕ}

theorem phase_cut_fit (hl : 4000000000 ≤ Nat.log 2 N) (hi : i ≤ 2840) :
    phaseFactor N ^ i ≤ N := by
  obtain ⟨hf,_,e,he,hs⟩ := phase_factor_room (le_trans (by norm_num) hl)
  exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hf) (hi.trans he)).trans hs

theorem phase_ratio_price (hl : 4000000000 ≤ Nat.log 2 N) (hi : i+1 ≤ 2840)
    {c : ℝ} (hc : 0 ≤ c) (h : (i:ℝ) + 1 + 3/2000 ≤ c*(2840-(i+1:ℝ))) :
    recipPrimeSum (N/phaseFactor N^i) N ≤ c := by
  let F := phaseFactor N
  let k := N/F^i
  obtain ⟨hf,hf'⟩ := phase_bank_size hl
  have hp : 0 < F := Nat.zero_lt_of_lt hf
  have hs : F ≤ k := (Nat.le_div_iff_mul_le (by positivity)).mpr
    ((Nat.mul_comm _ _).le.trans (phase_cut_fit hl hi))
  have hk : 2 ≤ k := le_trans (by norm_num) (hf.trans hs)
  have hkn : k ≤ N := Nat.div_le_self ..
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hn : 0 < N := hk0.trans_le hkn
  have ht : N ≤ k*F^(i+1) := by
    have hv : N < (k+1)*F^i := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ (by positivity)
    rw [pow_succ',←mul_assoc]
    refine hv.le.trans (Nat.mul_le_mul_right _ ?_)
    exact le_trans (by linarith : k+1 ≤ k*2)
      (Nat.mul_le_mul_left _ (by linarith only [hf] : 2 ≤ F))
  have hm := Real.log_le_log (by positivity : 0 < (N:ℝ))
    (by exact_mod_cast ht : (N:ℝ) ≤ k*(F:ℝ)^(i+1))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one] at hm
  have hf0 := (short_log_room (le_trans (by norm_num) hl)).1
  have hk' : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have hn' : 0 < Real.log N := Real.log_pos (by exact_mod_cast (hk.trans hkn))
  refine (reciprocal_prime_sum_elementary_bounds hk hkn).2.trans ?_
  refine (add_le_add_left (Real.log_le_sub_one_of_pos (div_pos hn' hk')) _).trans ?_
  rw [sub_add_eq_add_sub,←add_div,sub_le_iff_le_add,div_le_iff₀ hk']
  have hu : (2840-(i+1:ℝ))*Real.log F ≤ Real.log k := by linarith only [hf0,hm]
  linarith only [mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg F),
    mul_le_mul_of_nonneg_left hu hc,hm,hf']

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
