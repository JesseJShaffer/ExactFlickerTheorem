import AnalyticReciprocalBound
import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem return_scale_arithmetic {Y H L : ℝ} (h : 1 ≤ H) (hy : 10^12*H^19 ≤ Y)
    (hl : L ≤ H*Y) :
    let e := 1/(100000*H^8)
    let g := 1/(10000*H^6)
    let R := 4*H^2
    let K := 120*H^3*Y
    2/e + 8/e^2*R + L*(e/g) + (R+2)*(2*K*g+1) ≤ Y/H := by
  intro e g R K
  have hp : 0 < H := by linarith
  have hy' : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have h1 : 2/e + 8/e^2*R ≤ Y/(2*H) := by
    have h8 : H^9 ≤ H^19 := pow_le_pow_right₀ h (by norm_num)
    dsimp only [e,R]
    field_simp
    linarith only [h8,hy,show 0 ≤ H^19 by positivity]
  have h2 : L*(e/g) ≤ Y/(10*H) := by
    dsimp only [e,g]
    field_simp
    linarith only [hl]
  have h3 : (R+2)*(2*K*g+1) ≤ 2*Y/(5*H) := by
    have hR : R+2 ≤ 6*H^2 := by unfold R;nlinarith
    apply (mul_le_mul_of_nonneg_right hR (by unfold K g; positivity : 0 ≤ 2*K*g+1)).trans
    have h3 : H^3 ≤ H^19 := pow_le_pow_right₀ h (by norm_num)
    dsimp only [K,g]
    field_simp
    linarith only [h3,hy,show 0 ≤ H^19 by positivity]
  exact (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq (by ring))

theorem reciprocal_saving {C B H Y : ℝ} {L : ℕ}
    (hb : 0 < B) (h : 1 ≤ H) (hy : 10^12*H^19 ≤ Y)
    (hl : Y ≤ 2*B) (hu : B+L ≤ H*Y)
    (hc : Y^2 ≤ 120*C) (hd : C ≤ H^2*Y^2) :
    ‖∑ i ∈ range L, wavePhase (-C/(B+i))‖ ≤ Y/H := by
  have hp : 0 < H := by linarith
  have hy' : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hc' : 0 < C := by nlinarith [sq_pos_of_pos hy']
  let e := 1/(100000*H^8)
  let g := 1/(10000*H^6)
  have he : 0 < e := by unfold e; positivity
  have hg : e ≤ g := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [pow_le_pow_right₀ h (by norm_num : 6 ≤ 8),show 0 ≤ H^8 by positivity]
  have hr : C/B^2 ≤ 4*H^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy'.le hl 2) (sq_nonneg H)]
  have hk : (B+L)^3/C ≤ 120*H^3*Y := by
    rw [div_le_iff₀ hc']
    linarith only [pow_le_pow_left₀ (by positivity) hu 3,
      mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ H^3*Y)]
  exact (reciprocal_wave_bound he hg hc' hb L hr hk).trans
    (return_scale_arithmetic h hy (by linarith only [hu,hb]))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
