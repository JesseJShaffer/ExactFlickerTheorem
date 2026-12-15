import BandSchedule
import AnalyticLayerDensity
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def columnSlack (b i : ℕ) (T : ℝ) :=
  T/((b:ℝ)*layerWeight i)

theorem column_slack_eq {b : ℕ} (hb : 1 ≤ b) (i : ℕ) (T : ℝ) :
    (b:ℝ)*layerWeight i * columnSlack b i T = T := by
  have hf : 0 < (b:ℝ)*layerWeight i := by
    exact_mod_cast Nat.mul_pos hb (layer_weight_pos i)
  exact mul_div_cancel₀ T hf.ne'

theorem positive_column_scale {b i : ℕ} {T x : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ T)
    (hx : 2^(layerDegree i)*x ≤ 2^(layerDegree i)*(81*columnSlack b (i+1) T) +
      6561*(columnSlack b (i+1) T+2*(unitShare (2^b)*T))) :
    x ≤ columnSlack (b+b) i T := by
  let e := columnSlack b (i+1) T
  let w : ℝ := layerWeight i
  have he : 0 ≤ e := by unfold e columnSlack;positivity
  have hw : 1 ≤ w := by unfold w;exact_mod_cast layer_weight_pos i
  have h0 : (0:ℝ) < b := by exact_mod_cast hb
  have h1 : (0:ℝ) < w := zero_lt_one.trans_le hw
  have hu : (b:ℝ)*(1024*w)*e = T := by
    have h := column_slack_eq hb (i+1) T
    rw [shift_layer_weight,Nat.cast_mul] at h
    norm_num at h
    exact h
  have hh : columnSlack (b+b) i T = 512*e := by
    apply mul_left_cancel₀ (show ((b+b:ℕ):ℝ)*w ≠ 0 by positivity)
    rw [show ((b+b:ℕ):ℝ)*w*columnSlack (b+b) i T = T from
      column_slack_eq (hb.trans (Nat.le_add_right b b)) i T,Nat.cast_add]
    linarith only [hu]
  have hc : unitShare (2^b)*T ≤ 2048*w*e := by
    apply le_of_mul_le_mul_left _ h0
    have h := mul_le_mul_of_nonneg_right (unit_share_bounds b).2 ht
    linarith only [h,hu,mul_nonneg (unit_share_bounds b).1 ht]
  have hr : (2:ℝ)^layerDegree i = 2^60*w*w := by unfold w;exact_mod_cast degree_square_ratio i
  have hl : e ≤ w*e := le_mul_of_one_le_left he hw
  have hl' : w*e ≤ w*(w*e) := le_mul_of_one_le_left (he.trans hl) hw
  rw [hh]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^layerDegree i by positivity)
  rw [hr] at hx ⊢
  change _ ≤ 2^60*w*w*(81*e)+6561*(e+2*(unitShare (2^b)*T)) at hx
  linarith only [hx,hc,he,hl,hl']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
