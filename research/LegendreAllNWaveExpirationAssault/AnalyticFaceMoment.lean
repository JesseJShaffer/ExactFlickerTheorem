import LayerGeodeRead
import LayeredBank
import AnalyticLayerMass
import AnalyticLayerDensity
import AnalyticCenteredRead
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def layerOffset (N y d : ℕ) :=
  d*centeredRead N (waveGate y d)-unitShare y*centeredPulse N 1

theorem band_sub_scale {S : Finset ℕ} {y z : ℕ} (hs : S ⊆ bankBetween y z)
    (u c : ℝ) (d : ℕ) :
    (d:ℝ)*u - c*(bandProduct S:ℝ)⁻¹ =
    ((d*bandProduct S:ℕ)*u-c)*(bandProduct S:ℝ)⁻¹ := by
  have hx : (0:ℝ) < bandProduct S := by exact_mod_cast (band_product_bounds hs).1
  rw [Nat.cast_mul]
  field_simp

theorem face_layer_bound {N y z d r : ℕ} {E : ℝ}
    (h : ∀ S ∈ powersetCard r (bankBetween y z), |layerOffset N y (d*bandProduct S)| ≤ E) :
    |d*centeredRead N (layerFace y z d r) -
      (unitShare y*centeredPulse N 1)*bandMass (bankBetween y z) r| ≤
        E*bandMass (bankBetween y z) r := by
  rw [layerFace,map_sum,mul_sum,bandMass,mul_sum,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun S hs => ?_
  have h1 := (mem_powersetCard.mp hs).1
  rw [band_sub_scale h1,abs_mul,abs_of_nonneg
    (show 0 ≤ (bandProduct S:ℝ)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_right (h S hs) (by positivity)

theorem face_grid_bound {N y z d r : ℕ} {G : ℝ}
    (h : ∀ S ∈ powersetCard r (bankBetween y z),
      (d*bandProduct S:ℕ)*gridFunctional N (waveGate y (d*bandProduct S)) ≤ G) :
    d*gridFunctional N (layerFace y z d r) ≤ G*bandMass (bankBetween y z) r := by
  rw [layerFace,map_sum,mul_sum,bandMass,mul_sum]
  refine sum_le_sum fun S hs => ?_
  have hh := mul_le_mul_of_nonneg_right (h S hs) (show 0 ≤ (bandProduct S:ℝ)⁻¹ by positivity)
  have hp : (0:ℝ)<bandProduct S := by exact_mod_cast
    (band_product_bounds (mem_powersetCard.mp hs).1).1
  apply le_trans _ hh
  rw [Nat.cast_mul]
  apply le_of_eq
  field_simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
