import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def raySlope (C x : ℝ) := C/(x*(x+1))

theorem ray_descends {C x y : ℝ} (hc : 0 < C) (hx : 0 < x) (h : x ≤ y) :
    raySlope C y ≤ raySlope C x :=
  div_le_div_of_nonneg_left hc.le (by positivity)
    (mul_le_mul h (by linarith) (by positivity) (by linarith))

theorem ray_drop {C x y : ℝ} (hc : 0 < C) (hx : 0 < x) (h : x ≤ y) :
    C*(y-x)/(x*y*(y+1)) ≤ raySlope C x - raySlope C y := by
  have hy := hx.trans_le h
  unfold raySlope
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h) hy.le,mul_nonneg (sub_nonneg.mpr h) hc.le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hy.le) hc.le]

theorem ray_separation {C X x y : ℝ} (hc : 0 < C) (hx : 0 < x)
    (h : x ≤ y) (hu : y+1 ≤ X) :
    y-x ≤ X^3/C*(raySlope C x - raySlope C y) := by
  have hy := hx.trans_le h
  have hX : 0 < X := by linarith
  have hden : x*y*(y+1) ≤ X^3 := by
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hy.le (by linarith))
      hu (by positivity) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (ray_drop hc hx h) (by
    positivity : 0 ≤ X^3/C))
  rw [div_mul_div_comm,mul_left_comm,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hden
    (mul_nonneg hc.le (sub_nonneg.mpr h))]

theorem reciprocal_return {C x : ℝ} (hx : 0 < x) :
    wavePhase (-C/(x+1)) = wavePhase (-C/x)*wavePhase (raySlope C x) := by
  rw [←phase_add]
  congr 1
  unfold raySlope
  field_simp
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
