import AnalyticSignedHead
import AnalyticHeadGain
import AnalyticBandReserve
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {r k N : ℕ}

theorem threshold_index (hr : 32 ≤ r) (hl : 30 ≤ Real.log r)
    (hn : 0 < N) (hw : 32000*(Real.log r)^2 ≤ Real.log N) :
    let k := N / r^100
    2 ≤ k ∧ k ≤ N ∧ Real.log N ≤ Real.log k + 101*Real.log r := by
  have hp : 1 < r := by linarith
  have h0 : 0 < r := by linarith
  have hi : r^100 * r^100 ≤ N := by
    rw [← sq,← pow_mul]
    exact_mod_cast (show (r:ℝ)^(100*2) ≤ (N:ℝ) from by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
      norm_num
      nlinarith only [hw,hl])
  let k := N / r^100
  have h1 : 2 ≤ k :=
    (show 1 < r^100 from one_lt_pow₀ hp (by norm_num)).trans_le
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hi)
  have h2 : N ≤ 2*k*r^100 :=
    (Nat.lt_mul_div_succ N (by positivity : 0 < r^100)).le.trans (by
      change r^100*(k+1) ≤ _
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by linarith))
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by linarith)
  have he := Real.log_le_log (show 0 < (N:ℝ) by positivity)
    (show (N:ℝ) ≤ 2*(k:ℝ)*(r:ℝ)^100 by exact_mod_cast h2)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hk.ne',
      Real.log_pow] at he
  norm_num at he
  exact ⟨h1,Nat.div_le_self N _,by
    change Real.log N ≤ Real.log k + _
    linarith only [he,hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem end_scalar {R K V G : ℝ} (hr : 30 ≤ R) (hv : 32000*R^2 ≤ V)
    (hc : V ≤ K+101*R) (hg : 0 < G) (hu : G ≤ 5*R) :
    G*(Real.log (V/K)+4/K) ≤ 1/50 := by
  have ht : 30000*R^2 ≤ K := by nlinarith only [hr,hv,hc]
  have hk : 0 < K := by nlinarith only [hr,ht]
  have hv0 : 0 < V := by nlinarith only [hr,hv]
  have hb : Real.log (V/K)+4/K ≤ 102*R/K := by
    refine (add_le_add_left (Real.log_le_sub_one_of_pos (div_pos hv0 hk)) _).trans ?_
    field_simp
    linarith only [hr,hc]
  calc
    _ ≤ G*(102*R/K) := mul_le_mul_of_nonneg_left hb hg.le
    _ ≤ (5*R)*(102*R/K) := by
      have h : 0 < R := by linarith
      gcongr
    _ ≤ _ := by field_simp; nlinarith only [ht,sq_nonneg R]

theorem short_end_cost (hr : 32 ≤ r) (hl : 30 ≤ Real.log r)
    (hn : 0 < N) (hw : 32000*(Real.log r)^2 ≤ Real.log N) :
    headGain r * (∑ p ∈ priceBand (N/r^100) N, (2*(N:ℝ)*(1/(p:ℝ))+1)) ≤
      2*(N:ℝ)*(1/50) := by
  obtain ⟨hk,hk',hc⟩ := threshold_index hr hl hn hw
  have h0 := Real.log_pos (show (1:ℝ) < ((N/r^100:ℕ):ℝ) by exact_mod_cast hk)
  have ha := (le_div_iff₀ h0).mpr (priceBand_card hk N)
  have hb := (reciprocal_prime_sum_elementary_bounds hk hk').2
  have he := end_scalar hl hw hc (gain_pos r) (gain_log_limit hr)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
  change headGain r * (2*(N:ℝ)*recipPrimeSum (N/r^100) N + _) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (gain_pos r).le)
    (le_trans (le_of_eq (mul_left_comm (headGain r) (2*(N:ℝ)) _))
      (mul_le_mul_of_nonneg_left he (by positivity)))
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [ha,mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(N:ℝ) by positivity)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
