import AnalyticBankBudget
import RankRulerSchedule
import AnalyticBandReserve
import ReciprocalComplementCapacity
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {N r s : ℕ}

/-- All face products, including the empty face, are charged at most once. -/
theorem short_faces_price (R : ℕ) (hr : 2 ≤ r) (hn : r ≤ N) (hs : N < r^s)
    (hl : 2000 ≤ Real.log r) :
    ∑ T ∈ shortFaces (priceBand r N) R N, (1:ℝ)/(∏ p ∈ T, p:ℕ) ≤
      s*(101/100) := by
  let S := priceBand r N
  let f (p : ℕ) := 1 + 1/(p:ℝ)
  have hp (p : ℕ) : 0 < f p := by unfold f; positivity
  have hc : ∑ T ∈ shortFaces S R N, (1:ℝ)/(∏ p ∈ T, p:ℕ) ≤ ∏ p ∈ S, f p := by
    unfold f
    rw [prod_one_add]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => by positivity)).trans ?_
    apply le_of_eq
    simp only [one_div,Nat.cast_prod,prod_inv_distrib]
  refine hc.trans ?_
  have hr' : 0 < Real.log r := by linarith
  have hn' : 0 < Real.log N :=
    Real.log_pos (by exact_mod_cast (hr.trans hn : 1 < N))
  have hs' : 0 < s := Nat.pos_of_ne_zero fun h => by
    rw [h,pow_zero] at hs
    linarith
  have ht := Real.log_le_log (by exact_mod_cast (show 0 < N by linarith))
    (show (N:ℝ) ≤ (r:ℝ)^s by exact_mod_cast hs.le)
  rw [Real.log_pow] at ht
  have hw := Real.log_le_log (div_pos hn' hr') ((div_le_iff₀ hr').mpr ht)
  have hv := (reciprocal_prime_sum_elementary_bounds hr hn).2
  have ha : Real.log (∏ p ∈ S, f p) ≤ recipPrimeSum r N := by
    rw [Real.log_prod (fun p _ => (hp p).ne')]
    refine sum_le_sum fun p _ => ?_
    simpa only [f,add_sub_cancel_left] using Real.log_le_sub_one_of_pos (hp p)
  have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 101/100)
  norm_num at he
  apply (Real.log_le_log_iff (prod_pos fun p _ => hp p) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by norm_num)]
  have hd : 3/Real.log r ≤ 1/500 := by rw [div_le_iff₀ hr']; linarith
  have hu : 0 ≤ 1/Real.log r := by positivity
  linarith only [ha,hv,hd,hw,he,hu]

theorem rank_faces_price (hl : 4000000000 ≤ Nat.log 2 N) :
    let r := rankRuler N
    ∑ T ∈ shortFaces (priceBand r N) (r^100) N, (1:ℝ)/(∏ p ∈ T, p:ℕ) ≤ 1147360 := by
  have hl' : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have h := short_faces_price (rankRuler N^100) (rank_ruler_under hl').1
    (rank_ruler_under hl').2 (rank_ruler_horizon hl') (rank_bank_cost hl).2.1
  exact h.trans (by norm_num)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
