import AnalyticFirstStrikeBound
import AnalyticFirstStrike
import AnalyticSignedHead
import AnalyticBandReserve
import AnalyticLongColumn
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {N r p y z k : ℕ}

theorem width_ceiling (hr : 32 ≤ r) (hw : 30 ≤ Real.log r) (hn : 0 < N)
    (hl : 100*Real.log r ≤ Real.log N) :
    headGain r * (cleanClip r (N*N) (N*N+2*N):ℝ) ≤ 2*(N:ℝ)*(1001/1000) := by
  have hx := Real.log_le_log (show 0 < (N:ℝ) by positivity)
    (show (N:ℝ) ≤ 2*N by linarith)
  have hi := first_strike_uniform hr hw (Nat.le_add_right (N*N) (2*N))
    (w := 2*N) (by push_cast; ring_nf; norm_num) (by positivity) (hl.trans hx)
  linarith only [(abs_le.mp hi).2]

theorem long_lower (hp : p.Prime) (hrp : r < p) (hr : 32 ≤ r)
    (hw : 30 ≤ Real.log r) (hn : 0 < N) (hl : r^100*p ≤ N) :
    2*N*(1/(p:ℝ))*(999/1000) ≤ headGain r * (screenedChannel N r p:ℝ) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : (r:ℝ)^100 ≤ 2*N/(p:ℝ) := by
    rw [le_div_iff₀ hp0]
    exact_mod_cast (hl.trans (by linarith : N ≤ 2*N))
  have ha := Real.log_le_log (by have : 0 < r := (by linarith); positivity) he
  rw [Real.log_pow] at ha
  norm_num at ha
  have hi := inherited_width hp.pos (L := N*N) (U := N*N+2*N) (w := 2*(N:ℝ))
    (by push_cast; ring_nf; norm_num)
  have hh := first_strike_uniform hr hw (Nat.div_le_div_right (Nat.le_add_right (N*N) (2*N)))
    hi (by positivity) ha
  rw [channel_transpose hp hrp]
  have hx := (abs_le.mp hh).1
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]


/-- Lower read on the same long columns used in the upper read.
    The exact omitted reciprocal tail is retained. -/
theorem screened_channel_floor (hr : 32 ≤ r) (hw : 30 ≤ Real.log r) (hy : r ≤ y)
    (hn : 0 < N) (hk : r^100*k ≤ N) :
    2*N*recipPrimeSum y N*(999/1000) ≤
      headGain r*(∑ p ∈ priceBand y N, (screenedChannel N r p:ℝ)) +
      2*N*recipPrimeSum k N*(999/1000) := by
  let v (p : ℕ) := 2*(N:ℝ)*(1/p)*(999/1000)
  have hp : ∀ p ∈ priceBand y N, v p ≤ headGain r * (screenedChannel N r p:ℝ) +
      (if k < p then v p else 0) := by
    intro p h
    by_cases h1 : k < p
    · rw [ite_eq_left h1]
      exact le_add_of_nonneg_left (mul_nonneg (gain_pos r).le (by positivity))
    rw [ite_eq_right h1,add_zero]
    exact long_lower (mem_filter.mp h).2 (hy.trans_lt (mem_Ioc.mp (mem_filter.mp h).1).1)
      hr hw hn ((Nat.mul_le_mul_left _ (le_of_not_gt h1)).trans hk)
  have hs : (priceBand y N).filter (k < ·) ⊆ priceBand k N := by
    intro p h
    obtain ⟨hu,hk'⟩ := mem_filter.mp h
    obtain ⟨hi,hp'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk',(mem_Ioc.mp hi).2⟩,hp'⟩
  have ha := sum_le_sum hp
  rw [sum_add_distrib,←sum_filter,←mul_sum] at ha
  have hh := ha.trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg hs
    (f := v) (fun _ _ _ => by unfold v; positivity)) _)
  unfold v at hh
  rw [← sum_mul,←mul_sum,←sum_mul,←mul_sum] at hh
  exact hh

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
