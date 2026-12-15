import AnalyticFactorialDescent
import AnalyticShortClip
import AnalyticFirstStrike

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar

noncomputable section

variable {b p L U : ℕ} {w : ℝ}

def descentBill (b : ℕ) (w : ℝ) : ℝ :=
  32*20^9*w*(descentScale b)^8 / (Real.log w)^9

theorem leaf_minimum (b : ℕ) (hw : 1 < w) : 5 ≤ descentBill b w := by
  have h := Real.log_pos hw
  have hh := Real.pow_div_factorial_le_exp (Real.log w) h.le 9
  rw [Real.exp_log (by linarith)] at hh
  norm_num at hh
  unfold descentBill
  rw [le_div_iff₀ (by positivity)]
  have hi := mul_le_mul_of_nonneg_left (one_le_pow₀ (descent_range b).1 (n := 8))
    (show 0 ≤ w by linarith)
  linarith only [hh,hi,hw]

theorem leaf_case (hb : 1 ≤ b) (h : L ≤ U) (hw : (b:ℝ)^2 ≤ w)
    (hi : |(U:ℝ)-L-w| ≤ 1) (h0 : 1 < w)
    (hs : Real.log w ≤ 20*descentScale b) :
    |cutError b L U w| ≤ descentBill b w := by
  have hl := Real.log_pos h0
  have ht := (descent_range b).1
  have hp : 0 < descentScale b := by linarith
  unfold descentBill
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ |cutError b L U w| * (20*descentScale b)^9 := by gcongr
    _ = (|cutError b L U w| * descentScale b) * (20^9*(descentScale b)^8) := by ring
    _ ≤ (24*w) * (20^9*(descentScale b)^8) := by
      exact mul_le_mul_of_nonneg_right (short_clip_error hb h hw hi) (by positivity)
    _ ≤ _ := by
      have hw' : 0 < w := by linarith
      linarith only [show 0 ≤ w*(descentScale b)^8 by positivity]

theorem child_span (h : 20*descentScale b < Real.log w) (hw : 1 < w)
    (hp : p ∈ pulseBank b) :
    1 < w/p ∧ ((↑(p-1:ℕ)):ℝ)^2 ≤ w/p ∧
      Real.log w ≤ (20/19)*Real.log (w/p) := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have hx : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hx
  have h0 := zero_lt_one.trans hw
  have hd := (Real.log_le_log hp0 (show (p:ℝ) ≤ b by exact_mod_cast
    (mem_Icc.mp hi).2)).trans (descent_range b).2.1
  have hz : 0 < Real.log p := Real.log_pos hx
  have hh : Real.log (w/p) = Real.log w - Real.log p := Real.log_div h0.ne' hp0.ne'
  have hf : (p:ℝ)^2 < w/p := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    norm_num
    linarith
  refine ⟨lt_of_le_of_lt (one_le_pow₀ hx.le) hf,?_,by linarith⟩
  exact (pow_le_pow_left₀ (by positivity)
    (show ((p-1:ℕ):ℝ) ≤ p by exact_mod_cast Nat.sub_le p 1) 2).trans hf.le

theorem child_bill_bound (h : 20*descentScale b < Real.log w) (hw : 1 < w)
    (hp : p ∈ pulseBank b) :
    descentBill (p-1) (w/p) ≤ ((8/5)*(32*20^9)*w/(Real.log w)^9) *
      ((descentScale (p-1))^8 / (p:ℝ)) := by
  obtain ⟨h1,_,hs⟩ := child_span h hw hp
  have hz := Real.log_pos h1
  have hl := Real.log_pos hw
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
  have h0 := zero_lt_one.trans hw
  have hq : (Real.log w)^9 ≤ 8/5 * (Real.log (w/p))^9 := by
    refine (pow_le_pow_left₀ hl.le hs 9).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold descentBill
  have hr := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ (descentScale (p-1))^8 by positivity)
  field_simp
  linarith only [hr]

theorem descent_children (h : 20*descentScale b < Real.log w) (hw : 1 < w) :
    1 + ∑ p ∈ pulseBank b, descentBill (p-1) (w/p) ≤ descentBill b w := by
  have h0 := zero_lt_one.trans hw
  have hl := Real.log_pos hw
  have ht := sum_le_sum fun p hp => child_bill_bound h hw hp
  rw [←mul_sum] at ht
  have he := ht.trans (mul_le_mul_of_nonneg_left (factorial_descent b) (by positivity))
  have hf := leaf_minimum b hw
  unfold descentBill at he hf ⊢
  simp only [div_eq_mul_inv] at he hf ⊢
  linarith only [he,hf]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
