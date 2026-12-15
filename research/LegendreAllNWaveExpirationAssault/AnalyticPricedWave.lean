import AnalyticClippedAxis
import AnalyticRulerPhase
import ChargeByPriceRise
import OwnerPrice
import CrossingPriceBand
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def priceRead (N U D : ℕ) (f : ℕ → ℂ) :=
  ∑ p ∈ Ioc N U, (crossingPrice D p:ℂ)*f p

theorem price_axis_sum (N U D L M : ℕ) (f : ℕ → ℂ) :
    priceRead N U D (fun p => if p ∈ Ioc L M then f p else 0) =
      ∑ z ∈ range U, (priceRise z:ℂ) *
        axisRead N U D (fun p => if p ∈ Ioc (max z L) M then f p else 0) := by
  simp only [priceRead,axisRead,mul_sum]
  rw [sum_comm (s:=range U)]
  refine sum_congr rfl fun p hp => ?_
  have h0 := mem_Ioc.mp hp
  have hh (z : ℕ) : (p ∈ Ioc (max z L) M) ↔ z < p ∧ p ∈ Ioc L M := by
    simp only [mem_Ioc,max_lt_iff,and_assoc]
  simp_rw [hh,ite_and]
  simp only [mul_ite,mul_zero]
  have he : (range U).filter (fun z => z<p) = range p := by
    ext z
    simp only [mem_range,mem_filter]
    exact and_iff_right_of_imp fun h => h.trans_le h0.2
  rw [←sum_filter,he]
  by_cases hs : p ∈ Ioc L M
  · simp only [ite_eq_left hs,←sum_mul,←Int.cast_sum,price_rise_total,crossingPrice,Int.cast_mul,mul_assoc]
  simp only [ite_eq_right hs,sum_const_zero]

theorem priced_axis_phase {N U D R V L M : ℕ} {Z : ℝ} (h : axisRoom N U D R V)
    (hl : N ≤ L) (hm : M ≤ U)
    (hz : (N:ℝ)^2 ≤ 30*Z) (hz' : Z ≤ (R:ℝ)^4*N^2) :
    (R:ℝ)*‖priceRead N U D (fun p => if p ∈ Ioc L M then wavePhase (-Z/p) else 0)‖ ≤
      ownerPrice U*(8*V*((Nat.log 2 N:ℝ)+2)*N) := by
  rw [price_axis_sum N U D L M (fun p => wavePhase (-Z/p))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg R)).trans
  rw [mul_sum]
  let C : ℝ := 8*V*((Nat.log 2 N:ℝ)+2)*N
  trans ∑ z ∈ range U, (priceRise z:ℝ)*C
  · refine sum_le_sum fun z _ => ?_
    have hp : 0 ≤ (priceRise z:ℝ) := by exact_mod_cast price_rise_pos z
    rw [norm_mul,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (clipped_axis_phase h (hl.trans (le_max_right ..)) hm hz hz') hp
  rw [←sum_mul,←Int.cast_sum,price_rise_total,Int.cast_natCast]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
