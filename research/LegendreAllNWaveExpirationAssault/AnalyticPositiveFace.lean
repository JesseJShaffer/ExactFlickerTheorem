import LayerGeodeRead
import LayeredBank
import AnalyticLayerMass
import AnalyticFaceMoment
import AnalyticLayerDensity
import AnalyticOmittedLayers
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


variable {A : (ℕ → ℤ) →+ ℝ} {y z d k : ℕ} {E C : ℝ}

/-- Common physical functional on each filtered column. -/
theorem positive_face_cost
    (h : ∀ S ∈ powersetCard k (bankBetween y z),
      |(d*bandProduct S:ℕ)*A (waveGate y (d*bandProduct S))-C| ≤ E) :
    |d*A (layerFace y z d k)-C*bandMass (bankBetween y z) k| ≤
      E*bandMass (bankBetween y z) k := by
  rw [layerFace,map_sum,mul_sum,bandMass,mul_sum,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun S hs => ?_
  rw [band_sub_scale (mem_powersetCard.mp hs).1,abs_mul,abs_of_nonneg
    (show 0 ≤ (bandProduct S:ℝ)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_right (h S hs) (by positivity)

theorem positive_geode_cost {r : ℕ} (he : 0 ≤ E)
    (hm : (∑ p ∈ bankBetween y z, (p:ℝ)⁻¹) ≤ 4)
    (h : ∀ k ≤ r, ∀ S ∈ powersetCard k (bankBetween y z),
      |(d*bandProduct S:ℕ)*A (waveGate y (d*bandProduct S))-C| ≤ E) :
    |d*A (layerGeode y z d r)-C*(∑ k ∈ range (r+1), bandShare (bankBetween y z) k)| ≤
      81*E := by
  rw [layerGeode,map_sum,mul_sum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (show E*(∑ k ∈ range (r+1), bandMass (bankBetween y z) k) ≤ 81*E by
    rw [mul_comm];exact mul_le_mul_of_nonneg_right (total_band_mass hm r) he)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,bandShare,
    mul_left_comm (d:ℝ),mul_left_comm C,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact positive_face_cost (h k (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem positive_band_price {r : ℕ}
    (hm : (∑ p ∈ bankBetween y z, (p:ℝ)⁻¹) ≤ 4)
    (hc : 0 ≤ C) :
    (2:ℝ)^r * |C*(∑ k ∈ range (r+1), bandShare (bankBetween y z) k)
      - C*(∑ k ∈ range ((bankBetween y z).card+1), bandShare (bankBetween y z) k)| ≤
      C*6561 := by
  rw [abs_sub_comm,←mul_sub,abs_mul,abs_of_nonneg hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (omitted_layer_mass hm r) hc

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
