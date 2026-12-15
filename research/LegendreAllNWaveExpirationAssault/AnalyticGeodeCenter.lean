import AnalyticFaceMoment
import LayerGeodeRead
import LayeredBank
import AnalyticLayerMass
import AnalyticLayerDensity
import AnalyticCenteredRead
import AnalyticOmittedLayers
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem geode_center {N y z d r : ℕ} {E : ℝ}
    (hm : (∑ p ∈ bankBetween y z, (p:ℝ)⁻¹) ≤ 4) (he : 0 ≤ E)
    (h : ∀ k ≤ r, ∀ S ∈ powersetCard k (bankBetween y z),
      |layerOffset N y (d*bandProduct S)| ≤ E) :
    |d*centeredRead N (layerGeode y z d r) -
      unitShare y*centeredPulse N 1 * ∑ k ∈ range (r+1), bandShare (bankBetween y z) k| ≤
        81*E := by
  rw [layerGeode,map_sum,mul_sum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (show E*(∑ k ∈ range (r+1), bandMass (bankBetween y z) k) ≤ 81*E by
    rw [mul_comm];exact mul_le_mul_of_nonneg_right (total_band_mass hm r) he)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,bandShare,
    mul_left_comm (d:ℝ),mul_left_comm (unitShare y*centeredPulse N 1),←mul_sub,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact face_layer_bound (h k (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem geode_center_loss {N y z d r : ℕ} {E C : ℝ} (hy : y ≤ z)
    (hm : (∑ p ∈ bankBetween y z, (p:ℝ)⁻¹) ≤ 4) (he : 0 ≤ E)
    (hc : |unitShare y*centeredPulse N 1| ≤ C)
    (h : ∀ k ≤ r, ∀ S ∈ powersetCard k (bankBetween y z),
      |layerOffset N y (d*bandProduct S)| ≤ E) :
    (2:ℝ)^r * |d*centeredRead N (layerGeode y z d r) - unitShare z*centeredPulse N 1| ≤
      (2:ℝ)^r*(81*E) + C*6561 := by
  have ht := mul_le_mul_of_nonneg_left (geode_center hm he h) (by positivity : (0:ℝ) ≤ 2^r)
  let f := bandShare (bankBetween y z)
  let u := ∑ k ∈ range (r+1), f k
  let v := ∑ k ∈ range ((bankBetween y z).card+1), f k
  let a := unitShare y*centeredPulse N 1
  have hu : (2:ℝ)^r* |v-u| ≤ 6561 := omitted_layer_mass hm r
  have hb := mul_le_mul hc hu (by positivity) ((abs_nonneg _).trans hc)
  rw [show |unitShare y * centeredPulse N 1| * (2^r * |v-u|) =
    (2:ℝ)^r * |a*v-a*u| by rw [←mul_sub,abs_mul a,mul_left_comm]] at hb
  have ha : unitShare z*centeredPulse N 1 = a*v := by
    rw [unit_share_split hy,mul_right_comm]
  rw [ha]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (a*u) _) (by positivity)).trans ?_
  rw [mul_add,abs_sub_comm (a*u)]
  exact add_le_add ht hb

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
