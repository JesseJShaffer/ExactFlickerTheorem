import AnalyticPhaseRays
import AnalyticPhaseLength
import AnalyticPhaseCollar
import AnalyticPhaseColumns
import AnalyticPhaseCuts
import AnalyticLongColumn
import AnalyticSignedHead
import AnalyticBandReserve
import CrossingRulerThreshold
import ReciprocalBankScale
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {N y p : ℕ}

theorem phase_column_price (hl : 4000000000 ≤ Nat.log 2 N) (hp : p.Prime)
    (hrp : phaseFactor N^3 < p) :
    let F := phaseFactor N
    let r := F^3
    let v := 2*(N:ℝ)*(1/p)
    let cost := headGain r * (screenedChannel N r p:ℝ)
    cost ≤ v*(101/100) + (if N/F^192 < p then v*(112/100) else 0) +
      (if N/F^6 < p then v*(426/100) else 0) + (if shortStart N < p then cost else 0) := by
  intro F r v cost
  obtain ⟨hf,hlog⟩ := phase_bank_size hl
  have hf' : 0 < F := Nat.zero_lt_of_lt hf
  have hm := Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) F
  have hr := hf.trans hm
  have hv : 0 ≤ v := by unfold v; positivity
  have hlu := hlog.trans (Real.log_le_log (by positivity : 0 < (F:ℝ))
    (by exact_mod_cast hm : (F:ℝ) ≤ r))
  by_cases h : shortStart N < p
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  rw [ite_eq_right h,add_zero]
  by_cases ht : N/F^192 < p
  · rw [ite_eq_left ht]
    by_cases hu : N/F^6 < p
    · rw [ite_eq_left hu]
      have he : F^2*p ≤ N := (Nat.mul_le_mul_right p
        (Nat.pow_le_pow_right hf' (by norm_num : 2 ≤ 3))).trans
          ((Nat.mul_le_mul_left _ (le_of_not_gt h)).trans (Nat.mul_div_le ..))
      refine (phase_column_limit hp hf hlog (by norm_num : 1 ≤ 3) he).trans_eq ?_
      unfold v
      push_cast
      ring
    rw [ite_eq_right hu,add_zero]
    have he : r^2*p ≤ N := by
      unfold r
      rw [←pow_mul]
      exact (Nat.mul_le_mul_left _ (le_of_not_gt hu)).trans (Nat.mul_div_le ..)
    have hc := phase_column_limit hp hr hlu (le_refl 1) he
    rw [pow_one,Nat.cast_one,mul_one] at hc
    exact hc.trans_eq (by unfold v; ring)
  rw [ite_eq_right ht,add_zero]
  have h1 : 0 < N := (by positivity : 0 < F^192).trans_le (phase_cut_fit hl (by norm_num))
  have he : r^64*p ≤ N := by
    unfold r
    rw [←pow_mul]
    exact (Nat.mul_le_mul_left _ (le_of_not_gt ht)).trans (Nat.mul_div_le ..)
  exact (phase_long_channel hp hrp hr (by linarith only [hlu]) h1 he).trans
    (le_add_of_nonneg_right (by split <;> positivity))

theorem phase_filtered_price {k : ℕ} {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    (∑ p ∈ priceBand y N, if k < p then f p else 0) ≤ ∑ p ∈ priceBand k N, f p := by
  rw [←sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hf p)
  intro p hp
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk,(mem_Ioc.mp hi).2⟩,hp⟩

theorem phase_all_columns (hl : 4000000000 ≤ Nat.log 2 N) (hy : phaseFactor N^3 ≤ y) :
    let r := phaseFactor N^3
    headGain r * (∑ p ∈ priceBand y N, (screenedChannel N r p:ℝ)) ≤
      2*N*recipPrimeSum y N*(101/100) + 2*(N:ℝ)*(153/1000) := by
  let F := phaseFactor N
  let r := F^3
  have ha := phase_filtered_price (y := y) (N := N) (k := N/F^192)
    (f := fun p => 2*(N:ℝ)*(1/p)*(112/100)) (fun _ => by positivity)
  have hb := phase_filtered_price (y := y) (N := N) (k := N/F^6)
    (f := fun p => 2*(N:ℝ)*(1/p)*(426/100)) (fun _ => by positivity)
  have hc := phase_filtered_price (y := y) (N := N) (k := shortStart N)
    (f := fun p => headGain r * (screenedChannel N r p:ℝ))
    (fun _ => mul_nonneg (gain_pos r).le (by positivity))
  dsimp only
  rw [mul_sum]
  refine (sum_le_sum (fun p hp => phase_column_price hl (mem_filter.mp hp).2
    (hy.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1))).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add (add_le_add (add_le_add le_rfl ha) hb) hc).trans ?_
  rw [←sum_mul,←mul_sum,←sum_mul,←mul_sum,←sum_mul,←mul_sum,←mul_sum]
  have hu := mul_le_mul_of_nonneg_left (phase_ratio_price (i := 192) (c := 73/1000)
    hl (by norm_num) (by norm_num) (by norm_num)) (Nat.cast_nonneg (α := ℝ) N)
  have hw := mul_le_mul_of_nonneg_left (phase_ratio_price (i := 6) (c := 1/400)
    hl (by norm_num) (by norm_num) (by norm_num)) (Nat.cast_nonneg (α := ℝ) N)
  have ht := phase_short_channels hl
  dsimp only [r,F,recipPrimeSum,priceBand] at hu hw ht ⊢
  linarith only [hu,hw,ht,Nat.cast_nonneg (α := ℝ) N]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
