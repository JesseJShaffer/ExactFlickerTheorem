import AnalyticReturnScale
import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open scoped ComplexConjugate

theorem wave_conj (u : ℝ) : conj (wavePhase u) = wavePhase (-u) := by
  unfold wavePhase
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

noncomputable def axisPhase (Z a b : ℝ) := wavePhase (-Z/(a*b))

theorem reciprocal_axis_product {a t b : ℝ} (ha : 0 < a) (ht : 0 < t) (hb : 0 < b)
    (Z : ℝ) : axisPhase Z a b * conj (axisPhase Z t b) =
      wavePhase (-(Z*(t-a)/(a*t))/b) := by
  rw [axisPhase,axisPhase,wave_conj,←phase_add]
  congr 1
  field_simp
  ring

theorem two_axis_saving {A Y H Z a t B : ℝ} {L : ℕ}
    (hA : 0 < A) (h : 1 ≤ H) (hy : 10^12*H^19 ≤ Y)
    (hl : Y ≤ 2*B) (hu : B+L ≤ H*Y)
    (hz : (A*Y)^2 ≤ 30*Z) (hz' : Z ≤ H*(A*Y)^2)
    (ha : A ≤ a) (ht : t ≤ 2*A) (hlo : 1 ≤ t-a) (hhi : t-a ≤ H) :
    ‖∑ i ∈ range L, axisPhase Z a (B+i)*conj (axisPhase Z t (B+i))‖ ≤ Y/H := by
  have hp : 0 < H := by linarith
  have hy' : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hz0 : 0 ≤ Z := by linarith only [hz,sq_nonneg (A*Y)]
  have hb : 0 < B := by linarith
  have ha' := hA.trans_le ha
  have ht' := lt_of_lt_of_le ha' (show a ≤ t by linarith)
  let C := Z*(t-a)/(a*t)
  have h1 : Y^2 ≤ 120*C := by
    unfold C
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh := mul_le_mul (show a ≤ 2*A by linarith) ht ht'.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg Y),hz,
      mul_le_mul_of_nonneg_left hlo hz0]
  have h2 : C ≤ H^2*Y^2 := by
    rw [show C=Z*(t-a)/(a*t) from rfl,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul ha (show A ≤ t by linarith) hA.le ha'.le
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H^2*Y^2),
      mul_le_mul_of_nonneg_left hhi hz0,mul_le_mul_of_nonneg_left hz' hp.le]
  have he (i : ℕ) := reciprocal_axis_product ha' ht' (by positivity : 0 < B+i) Z
  simp_rw [he]
  exact reciprocal_saving hb h hy hl hu h1 h2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
