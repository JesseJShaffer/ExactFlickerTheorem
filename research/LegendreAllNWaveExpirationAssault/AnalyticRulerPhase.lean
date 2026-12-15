import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Real

noncomputable def wavePhase (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2*π*t:ℝ):ℂ))

theorem phase_one (t : ℝ) : ‖wavePhase t‖ = 1 := by
  rw [wavePhase,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem phase_add (s t : ℝ) : wavePhase (s+t) = wavePhase s * wavePhase t := by
  rw [wavePhase,wavePhase,wavePhase,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_integer (n : ℤ) : wavePhase n = 1 := by
  unfold wavePhase
  rw [←Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

theorem phase_zero : wavePhase 0 = 1 := by simp [wavePhase]

theorem phase_shift (t : ℝ) (n : ℤ) : wavePhase (t-n) = wavePhase t := by
  conv_rhs => rw [←sub_add_cancel t (n:ℝ),phase_add,phase_integer,mul_one]

theorem phase_difference (s t : ℝ) :
    ‖wavePhase s - wavePhase t‖ = ‖wavePhase (s-t)-1‖ := by
  rw [←one_mul ‖wavePhase (s-t)-1‖,←phase_one t,←norm_mul,mul_sub,mul_one,
    ←phase_add,add_sub_cancel]

theorem phase_slope (s t : ℝ) :
    ‖wavePhase s - wavePhase t‖ ≤ 8*|s-t| := by
  rw [phase_difference,wavePhase]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)

theorem phase_floor (t : ℝ) : 4*|t-round t| ≤ ‖wavePhase t-1‖ := by
  rw [←phase_shift t (round t),wavePhase,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : |2*π*(t-round t)/2| ≤ π/2 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_round t)
      (show 0 ≤ π from pi_pos.le)]
  have he := mul_abs_le_abs_sin hh
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  rw [show (2*π*(t-round t)/2:ℝ)=π*(t-round t) by ring]
  field_simp at he
  linarith only [he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
