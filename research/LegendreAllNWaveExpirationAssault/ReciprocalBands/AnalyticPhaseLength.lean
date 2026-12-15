import AnalyticLongColumn
import AnalyticFirstStrikeBound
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

theorem phase_distortion {G T X w : ℝ} (_hg : 0 < G) (hx : 30 ≤ X)
    (ht : T ≤ X+3) (ht0 : 0 ≤ T) (hG : G ≤ 5*X)
    (hw : 0 < w) (hl : 64*X ≤ Real.log w) :
    G*(32*20^9*w*T^8/(Real.log w)^9) ≤ w/100 := by
  have hx' : 0 < X := by linarith
  have hw' : 0 < Real.log w := by linarith
  have hu : T ≤ 11/10*X := by linarith
  calc
    _ ≤ 5*X*(32*20^9*w*(11/10*X)^8/(64*X)^9) := by gcongr
    _ ≤ _ := by field_simp; norm_num

theorem phase_uniform (hb : 32 ≤ b) (hlog : 30 ≤ Real.log b)
    (h : L ≤ U) (hi : |(U:ℝ)-L-w| ≤ 1) (h0 : 0 < w)
    (hl : 64*Real.log b ≤ Real.log w) :
    |headGain b * (cleanClip b L U:ℝ) - w| ≤ w/100 := by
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
    (phase_distortion hG hlog (descent_range b).2.2 (by linarith only [ht])
      (gain_log_limit hb) h0 hl)
  rw [←abs_of_pos hG,←abs_mul,cutError,mul_sub,mul_div_cancel₀ _ hG.ne'] at hu
  exact hu

variable {N r p : ℕ}

theorem phase_long_channel (hp : p.Prime) (hrp : r < p) (hr : 32 ≤ r)
    (hw : 30 ≤ Real.log r) (hn : 0 < N) (hl : r^64*p ≤ N) :
    headGain r * (screenedChannel N r p:ℝ) ≤ 2*N*(1/(p:ℝ))*(101/100) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : (r:ℝ)^64 ≤ 2*N/(p:ℝ) := by
    rw [le_div_iff₀ hp0]
    exact_mod_cast (hl.trans (by linarith : N ≤ 2*N))
  have ha := Real.log_le_log (by have : 0 < r := (by linarith); positivity) he
  rw [Real.log_pow] at ha
  norm_num at ha
  have hi := inherited_width hp.pos (L := N*N) (U := N*N+2*N) (w := 2*(N:ℝ))
    (by push_cast; ring_nf; norm_num)
  have hh := phase_uniform hr hw (Nat.div_le_div_right (Nat.le_add_right (N*N) (2*N)))
    hi (by positivity) ha
  rw [channel_transpose hp hrp]
  have hx := (abs_le.mp hh).2
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]


end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
