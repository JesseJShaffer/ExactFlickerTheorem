import AnalyticFaceMoment
import AnalyticGateOrder
import AnalyticGeodeCenter
import LayerGeodeRead
import LayeredBank
import AnalyticLayerMass
import AnalyticLayerDensity
import AnalyticCenteredRead
import AnalyticOmittedLayers
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem layer_terminal {N y z d r : ℕ} {E C G : ℝ} (hy : y ≤ z) (hd : 1 ≤ d)
    (hco : d.Coprime (primorialUpTo z))
    (hc : |unitShare y*centeredPulse N 1| ≤ C)
    (h : ∀ S ∈ powersetCard r (bankBetween y z),
      |layerOffset N y (d*bandProduct S)| ≤ E)
    (hg : ∀ S ∈ powersetCard r (bankBetween y z),
      (d*bandProduct S:ℕ)*gridFunctional N (waveGate y (d*bandProduct S)) ≤ G) :
    |d*centeredRead N (waveGate z d) - d*centeredRead N (layerGeode y z d r)| ≤
      (E+C+2*G)*bandMass (bankBetween y z) r := by
  have ht : ∀ j, 1 ≤ j → |(waveGate z d - layerGeode y z d r) j| ≤ layerFace y z d r j :=
    fun _ hj => layer_geode_loss hj hd hy hco _
  have hu := mul_le_mul_of_nonneg_left (centered_domination ht N) (Nat.cast_nonneg (α:=ℝ) d)
  rw [map_sub,←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),mul_sub] at hu
  have hv := mul_le_mul_of_nonneg_right (abs_le.mp hc).2 (band_mass_pos (bankBetween y z) r)
  linarith only [hu,hv,(abs_le.mp (face_layer_bound h)).2,face_grid_bound hg]

theorem geode_promotion_step {N y z d r : ℕ} {E C G : ℝ} (hy : y ≤ z) (hd : 1 ≤ d)
    (hco : d.Coprime (primorialUpTo z)) (hm : (∑ p ∈ bankBetween y z, (p:ℝ)⁻¹) ≤ 4)
    (he : 0 ≤ E) (hgp : 0 ≤ G)
    (hc : |unitShare y*centeredPulse N 1| ≤ C)
    (h : ∀ k ≤ r, ∀ S ∈ powersetCard k (bankBetween y z),
      |layerOffset N y (d*bandProduct S)| ≤ E)
    (hg : ∀ S ∈ powersetCard r (bankBetween y z),
      (d*bandProduct S:ℕ)*gridFunctional N (waveGate y (d*bandProduct S)) ≤ G) :
    (2:ℝ)^r * |layerOffset N z d| ≤ 2^r*(81*E) + 6561*(E+2*C+2*G) := by
  have hp : 0 ≤ C := (abs_nonneg _).trans hc
  have h1 := mul_le_mul_of_nonneg_left (layer_terminal hy hd hco hc (h _ le_rfl) hg)
    (show (0:ℝ) ≤ 2^r by positivity)
  have h2 := geode_center_loss hy hm he hc h
  have h3 := mul_le_mul_of_nonneg_left (frontier_mass hm r) (show 0 ≤ E+C+2*G by positivity)
  unfold layerOffset
  refine (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (d*centeredRead N (layerGeode y z d r)) _) (by positivity)).trans ?_
  linarith only [h1,h2,h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
