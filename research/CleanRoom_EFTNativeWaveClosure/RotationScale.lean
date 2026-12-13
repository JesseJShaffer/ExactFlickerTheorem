module

public import RotationPacking

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_slope_spacing {v w N D z : ℚ} (hv : 0 < v) (hle : v ≤ w)
    (hw : w ≤ N) (hd : 0 < D) (hz : N^2/D^4 ≤ z) :
    (w-v)*(1/(N*D^4)) ≤ -z/(w*w)- -z/(v*v) := by
  have hw' := hv.trans_le hle
  have hn := hw'.trans_le hw
  have hz' : 0 ≤ z := le_trans (by positivity) hz
  have hx : 1/(N*D^4) ≤ z/(v*w*w) := by
    refine le_trans ?_ (div_le_div₀ hz' hz
      (by positivity : 0<v*w*w) (show v*w*w ≤ N*N*N by have := hle.trans hw; gcongr))
    exact le_of_eq (by field_simp)
  have hy : z/(v*w*w) ≤ z*(v+w)/(v*v*w*w) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 ≤ z*w*(v*w*w) by positivity]
  exact (mul_le_mul_of_nonneg_left (hx.trans hy) (sub_nonneg.mpr hle)).trans_eq
    (by field_simp; ring)

theorem turn_scale {N D z v : ℚ} (hd : 1 ≤ D) (hn : D^64 ≤ N)
    (hv : N/D^3 ≤ v) (hz : 0 ≤ z) (hu : z ≤ 2*N^2) :
    D^5*|-z/(v*v)| + 1 ≤ 3*D^11 ∧
    1/D^5+2*(z*D^25*D^25/(v*v*v)+1/D^25) ≤ 7/D^5 := by
  have hd0 : 0 < D := by linarith
  have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hb : z/(v*v) ≤ 2*D^6 := by
    refine (div_le_div₀ (by positivity : 0 ≤ 2*N^2) hu (by positivity) (mul_self_le_mul_self (by positivity) hv)).trans_eq ?_
    field_simp
  have hc : z*D^25*D^25/(v*v*v) ≤ 2/D^5 := by
    refine le_trans (b:=2*N^2*D^25*D^25/(N/D^3*(N/D^3)*(N/D^3))) (by gcongr) ?_
    field_simp
    linarith only [hn]
  have he : 1/D^25 ≤ 1/D^5 := by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd (by norm_num))
  constructor
  · rw [neg_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ z/(v*v))]
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ D^5),
      one_le_pow₀ (n:=11) hd]
  · rw [show 7/D^5=1/D^5+2*(2/D^5+1/D^5) by ring]
    gcongr

theorem turn_cost {D N : ℚ} (hd : 1 ≤ D) (hn : D^64 ≤ N) :
    D^25+N*(7/D^5)+D^5*(2*(3*D^11)+1)*(1+2/D^25/(1/(N*D^4))) ≤ 29*N/D^5 := by
  have h0 : 0 < D := by linarith
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hn
  have h1 : D^25 ≤ N/D^5 := by
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact (pow_le_pow_right₀ hd (by norm_num : 25+5 ≤ 64)).trans hn
  have h2 : D^5*(2*(3*D^11)+1) ≤ 7*D^16 := by
    linarith only [pow_le_pow_right₀ hd (by norm_num : 5 ≤ 16)]
  have h3 : 1+2/D^25/(1/(N*D^4)) ≤ 3*N/D^21 := by
    field_simp
    linarith only [(pow_le_pow_right₀ hd (by norm_num : 21 ≤ 64)).trans hn]
  refine (add_le_add (add_le_add h1 le_rfl) (mul_le_mul h2 h3
    (by positivity) (by positivity))).trans_eq ?_
  field_simp
  ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
