import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def phaseDen (e t : ℝ) := (1+(e:ℂ))-wavePhase t

noncomputable def phaseGain (e t : ℝ) := (phaseDen e t)⁻¹

theorem phase_den_lower {e : ℝ} (he : 0 < e) (t : ℝ) :
    e ≤ ‖phaseDen e t‖ := by
  have h := norm_sub_norm_le (1+(e:ℂ)) (wavePhase t)
  rw [phase_one,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+e)] at h
  push_cast at h
  unfold phaseDen
  linarith only [h]

theorem phase_gain_bound {e : ℝ} (he : 0 < e) (t : ℝ) :
    ‖phaseGain e t‖ ≤ 1/e := by
  rw [phaseGain,norm_inv,←one_div]
  exact one_div_le_one_div_of_le he (phase_den_lower he t)

theorem phase_gain_off {e g t : ℝ} (he : 0 < e) (hg : e ≤ g)
    (ht : g ≤ |t-round t|) : ‖phaseGain e t‖ ≤ 1/g := by
  have h := norm_sub_le (e:ℂ) (phaseDen e t)
  rw [show (e:ℂ)-phaseDen e t = wavePhase t-1 by unfold phaseDen;ring,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at h
  have h' : g ≤ ‖phaseDen e t‖ := by linarith only [he,hg,ht,h,phase_floor t]
  rw [phaseGain,norm_inv,←one_div]
  exact one_div_le_one_div_of_le (he.trans_le hg) h'

theorem phase_gain_step {e s t : ℝ} (he : 0 < e) (h : t ≤ s) :
    ‖phaseGain e t-phaseGain e s‖ ≤ 8/e^2*(s-t) := by
  have ht := (he.trans_le (phase_den_lower he t)).ne'
  have hs := (he.trans_le (phase_den_lower he s)).ne'
  rw [phaseGain,phaseGain,inv_sub_inv (norm_ne_zero_iff.mp ht) (norm_ne_zero_iff.mp hs),
    norm_div,norm_mul,show phaseDen e s-phaseDen e t = wavePhase t-wavePhase s by
      unfold phaseDen;ring,norm_sub_rev]
  have hd := phase_slope s t
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
  rw [div_mul_eq_mul_div]
  refine div_le_div₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) hd (by positivity) ?_
  rw [pow_two]
  exact mul_le_mul (phase_den_lower he _) (phase_den_lower he _) he.le (norm_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
