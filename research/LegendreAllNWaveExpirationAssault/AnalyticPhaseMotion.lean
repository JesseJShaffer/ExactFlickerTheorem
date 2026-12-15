import AnalyticPhaseReturn
import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem return_cost {e g : ℝ} (he : 0 < e) (hg : e ≤ g) (s : ℝ) :
    e*‖phaseGain e s‖ ≤ e/g + if |s-round s| < g then 1 else 0 := by
  have hp := he.trans_le hg
  split
  · apply (mul_le_mul_of_nonneg_left (phase_gain_bound he s) he.le).trans
    rw [←mul_div_assoc,mul_one,div_self he.ne']
    exact le_add_of_nonneg_left (by positivity)
  next h =>
    rw [add_zero]
    simpa only [←mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left (phase_gain_off he hg (le_of_not_gt h)) he.le

theorem return_telescope_step {e g s t : ℝ} {x : ℂ} (he : 0 < e) (hg : e ≤ g)
    (h : t ≤ s) (hx : ‖x‖=1) :
    ‖x - (x*phaseGain e s - x*wavePhase s*phaseGain e t)‖ ≤
      8/e^2*(s-t) + (e/g + if |s-round s| < g then 1 else 0) := by
  have hp : phaseDen e s ≠ 0 :=
    norm_ne_zero_iff.mp (he.trans_le (phase_den_lower he s)).ne'
  have hh : phaseDen e s * phaseGain e s = 1 := mul_inv_cancel₀ hp
  have heq : x - (x*phaseGain e s - x*wavePhase s*phaseGain e t) =
      x*wavePhase s*(phaseGain e t-phaseGain e s) + (e:ℂ)*x*phaseGain e s := by
    have hw := congrArg (x * ·) hh
    unfold phaseDen at hw
    linear_combination -hw
  rw [heq]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,hx,phase_one,mul_one,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos he]
  exact add_le_add (phase_gain_step he h) (return_cost he hg _)

noncomputable def nearSlopes (t : ℕ → ℝ) (L : ℕ) (g : ℝ) :=
  (range L).filter fun i => |t i-round (t i)| < g

theorem return_telescope {e g : ℝ} (he : 0 < e) (hg : e ≤ g)
    (L : ℕ) (t : ℕ → ℝ) (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖=1)
    (hr : ∀ i, f (i+1)=f i*wavePhase (t i)) (ht : ∀ i, t (i+1) ≤ t i) :
    ‖∑ i ∈ range L, f i‖ ≤
      2/e + 8/e^2*(t 0-t L) + L*(e/g) + (nearSlopes t L g).card := by
  let G := fun i => f i*phaseGain e (t i)
  have hG (i : ℕ) : ‖G i‖ ≤ 1/e := by
    dsimp only [G]
    rw [norm_mul,hf,one_mul]
    exact phase_gain_bound he _
  have hc (i : ℕ) (_ : i ∈ range L) :
      ‖f i - (G i-G (i+1))‖ ≤ 8/e^2*(t i-t (i+1)) +
        (e/g + if |t i-round (t i)| < g then 1 else (0:ℝ)) := by
    dsimp only [G]
    rw [hr]
    exact return_telescope_step he hg (ht i) (hf i)
  have hh := (norm_sum_le _ _).trans (sum_le_sum hc)
  rw [sum_sub_distrib,sum_range_sub',sum_add_distrib,←mul_sum,sum_range_sub',sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,sum_boole] at hh
  have hv := (norm_sub_norm_le _ _).trans hh
  unfold nearSlopes
  rw [show (2:ℝ)/e=1/e+1/e by ring]
  linarith only [hv,(norm_sub_le _ _).trans (add_le_add (hG 0) (hG L))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
