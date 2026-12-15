import AnalyticDescentWidth
import AnalyticFactorialDescent
import AnalyticFirstStrike
import AnalyticSignedHead
import AnalyticHeadGain

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar

noncomputable section

variable {b L U : ℕ} {w : ℝ}

/-- The width is measured on the parent grid. The statement is uniform in
    both endpoints, including every shift between the two endpoint marks. -/
theorem first_strike_bound (hb : 1 ≤ b) (h : L ≤ U) (hw : (b:ℝ)^2 ≤ w)
    (hi : |(U:ℝ)-L-w| ≤ 1) (h0 : 1 < w) :
    |cutError b L U w| ≤ descentBill b w := by
  induction b using Nat.strong_induction_on generalizing L U w with
  | ind b ih =>
    by_cases hs : Real.log w ≤ 20*descentScale b
    · exact leaf_case hb h hw hi h0 hs
    have hs' := lt_of_not_ge hs
    have he : ∀ p ∈ pulseBank b, |cutError (p-1) (L/p) (U/p) (w/p)| ≤
        descentBill (p-1) (w/p) := by
      intro p hp
      obtain ⟨hm,hn,_⟩ := child_span hs' h0 hp
      have ht := mem_Icc.mp (mem_filter.mp hp).1
      have h2 : 0 < p := (mem_filter.mp hp).2.pos
      exact ih (p-1) ((Nat.sub_lt h2 Nat.one_pos).trans_le ht.2)
        (Nat.le_sub_of_add_le ht.1) (Nat.div_le_div_right h) hn
        (inherited_width h2 hi) hm
    rw [eq_sub_iff_add_eq.mpr (first_strike_discrepancy b L U w)]
    refine (abs_sub _ _).trans ?_
    rw [Nat.cast_sub h]
    exact (add_le_add hi ((abs_sum_le_sum_abs ..).trans (sum_le_sum he))).trans
      (descent_children hs' h0)

theorem distortion_fraction {G T X w : ℝ} (_hg : 0 < G) (hx : 30 ≤ X)
    (ht : T ≤ X+3) (ht0 : 0 ≤ T) (hG : G ≤ 5*X)
    (hw : 0 < w) (hl : 100*X ≤ Real.log w) :
    G*(32*20^9*w*T^8/(Real.log w)^9) ≤ w/1000 := by
  have hx' : 0 < X := by linarith
  have hw' : 0 < Real.log w := by linarith
  have hu : T ≤ 11/10*X := by linarith
  calc
    _ ≤ 5*X*(32*20^9*w*(11/10*X)^8/(100*X)^9) := by gcongr
    _ ≤ _ := by field_simp; norm_num

theorem first_strike_uniform (hb : 32 ≤ b) (hlog : 30 ≤ Real.log b)
    (h : L ≤ U) (hi : |(U:ℝ)-L-w| ≤ 1) (h0 : 0 < w)
    (hl : 100*Real.log b ≤ Real.log w) :
    |headGain b * (cleanClip b L U:ℝ) - w| ≤ w/1000 := by
  have he : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by linarith)
  have hh : (b:ℝ)^2 ≤ w := by
    rw [← Real.log_le_log_iff (by positivity) h0,Real.log_pow]
    norm_num
    linarith
  have hx : 1 < w := by
    have ht : 1 < (b:ℝ) := by exact_mod_cast (by linarith : 1 < b)
    exact lt_of_lt_of_le (by nlinarith : 1 < (b:ℝ)^2) hh
  have hG := gain_pos b
  have ht := (descent_range b).1
  have hlim := first_strike_bound (show 1 ≤ b by linarith) h hh hi hx
  have hu := (mul_le_mul_of_nonneg_left hlim hG.le).trans
    (distortion_fraction hG hlog (descent_range b).2.2 (by linarith only [ht])
      (gain_log_limit hb) h0 hl)
  rw [←abs_of_pos hG,←abs_mul,cutError,mul_sub,mul_div_cancel₀ _ hG.ne'] at hu
  exact hu

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
