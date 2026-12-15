import AnalyticLongColumn
import AnalyticEndCost
import AnalyticSignedHead
import AnalyticBandReserve
import AnalyticBandPressure
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {r y z N : ℕ}

theorem screened_cost (hr : 32 ≤ r) (hl : 30 ≤ Real.log r)
    (hn : 0 < N) (hw : 32000*(Real.log r)^2 ≤ Real.log N) (hy : r ≤ y) :
    headGain r * (∑ p ∈ priceBand y N, (screenedChannel N r p:ℝ)) ≤
      2*N*recipPrimeSum y N*(1001/1000) + 2*(N:ℝ)*(1/50) := by
  let k := N/r^100
  let extra (p : ℕ) : ℝ := 2*N*(1/(p:ℝ))+1
  have hv : ∀ p ∈ priceBand y N, headGain r * (screenedChannel N r p:ℝ) ≤
      2*(N:ℝ)*(1/p)*(1001/1000) + headGain r * (if k < p then extra p else 0) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    by_cases hc : k < p
    · rw [ite_eq_left hc]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (short_channel hp N r) (gain_pos r).le)
    rw [ite_eq_right hc,mul_zero,add_zero]
    have ht := (Nat.le_div_iff_mul_le (show 0 < r^100 by
      have : 0 < r := by linarith
      positivity)).mp (le_of_not_gt hc)
    rw [mul_comm] at ht
    exact long_channel hp (hy.trans_lt (mem_Ioc.mp hi).1) hr hl hn ht
  have hs : ((priceBand y N).filter (k < ·)) ⊆ priceBand k N := by
    intro p hp
    obtain ⟨hf,hg⟩ := mem_filter.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hg,(mem_Ioc.mp hi).2⟩,hp⟩
  rw [mul_sum]
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib,←sum_mul,←mul_sum,←mul_sum,←sum_filter]
  have hc := sum_le_sum_of_subset_of_nonneg hs (f := extra)
    (fun _ _ _ => by unfold extra; positivity)
  exact add_le_add_right ((mul_le_mul_of_nonneg_left hc (gain_pos r).le).trans
    (short_end_cost hr hl hn hw)) _

theorem square_reciprocal_price (hy : 2 ≤ y) (hh : 2000 ≤ Real.log y)
    (hn : y ≤ N) (hN : N ≤ (y+1)^2) :
    recipPrimeSum y N ≤ 7/10 := by
  have ht := band_ratio_room (by norm_num : 0 < 1) (by norm_num : 0 < 2)
    hy hn (show N^1 ≤ (y+1)^2 by rwa [pow_one])
  norm_num at ht
  have hu : 5/Real.log y ≤ 1/400 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log y)]
    linarith
  have hd := (reciprocal_prime_sum_elementary_bounds hy hn).2
  have hi : 0 ≤ 1/Real.log y := by have : 0 < Real.log y := (by linarith); positivity
  simp only [div_eq_mul_inv] at ht hu hi hd
  linarith only [ht,hu,hi,hd,log_two_atanh_threeTerm_sandwich.2]

/-- A growing early head, all reciprocal columns, and all cross credits on the
    same physical shell. The only hypotheses are scale comparisons. -/
theorem early_signed_reserve (hr : 32 ≤ r) (hl : 30 ≤ Real.log r)
    (hw : 32000*(Real.log r)^2 ≤ Real.log N) (hy : r ≤ y) (hz : y ≤ z)
    (hh : 2000 ≤ Real.log y) (hn : y ≤ N) (hN : N ≤ (y+1)^2) :
    2*(N:ℝ)*(11/40) + headGain r * screenSum N r (mixCredit y z) ≤
      headGain r * screenSum N r (bandValue y z) := by
  have h1 : 0 < N := by linarith
  have h2 : 100*Real.log r ≤ Real.log N := by nlinarith only [hw,hl]
  have hc := screened_cost hr hl h1 hw hy
  have ht := mul_le_mul_of_nonneg_left (square_reciprocal_price
    (show 2 ≤ y by linarith) hh hn hN) (show 0 ≤ 2*(N:ℝ) by positivity)
  have h3 := congrArg (headGain r * ·) (screened_supply N r hz)
  linarith only [hc,ht,h3,screened_width hr hl h1 h2,Nat.cast_nonneg (α := ℝ) N]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
