import AnalyticPositiveFace
import AnalyticOmittedLayers
import AnalyticLayerDensity
import AnalyticLayerMass
import LayerGeodeRead
import LayeredBank
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource


theorem step_pricing {R X Y Z C T E : ℝ} (hr : 0 ≤ R)
    (h₁ : R*|X-Y| ≤ (E+C)*6561) (h₂ : R*|Y-Z| ≤ R*(81*E)) (h₃ : R*|Z-T| ≤ C*6561) :
    R*|X-T| ≤ R*(81*E)+6561*(E+2*C) := by
  have h := mul_le_mul_of_nonneg_left ((abs_sub_le X Y T).trans
    (add_le_add le_rfl (abs_sub_le Y Z T))) hr
  linarith only [h,h₁,h₂,h₃]

theorem positive_geode_step {A : (ℕ → ℤ) →+ ℝ} {y z d r : ℕ} {E T : ℝ}
    (ha : ∀ f g : ℕ → ℤ, (∀ j, 1 ≤ j → |f j| ≤ g j) → |A f| ≤ A g)
    (hd : 1 ≤ d) (hy : y ≤ z) (hp : d.Coprime (primorialUpTo z))
    (hm : (∑ p ∈ bankBetween y z, (p:ℝ)⁻¹) ≤ 4) (he : 0 ≤ E)
    (hc : 0 ≤ unitShare y*T)
    (h : ∀ k ≤ r, ∀ S ∈ powersetCard k (bankBetween y z),
      |(d*bandProduct S:ℕ)*A (waveGate y (d*bandProduct S))-unitShare y*T| ≤ E) :
    (2:ℝ)^r*|d*A (waveGate z d)-unitShare z*T| ≤
      2^r*(81*E)+6561*(E+2*(unitShare y*T)) := by
  let C := unitShare y*T
  let f := bandShare (bankBetween y z)
  let J := ∑ k ∈ range (r+1),f k
  have hu : |d*A (waveGate z d)-d*A (layerGeode y z d r)| ≤
      d*A (layerFace y z d r) := by
    rw [←mul_sub,←map_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (ha _ _ (fun _ hj => layer_geode_loss hj hd hy hp r)) (Nat.cast_nonneg _)
  have hv := (abs_le.mp (positive_face_cost (h r le_rfl))).2
  have hf : d*A (layerFace y z d r) ≤ (E+C)*bandMass (bankBetween y z) r :=
    by rw [add_mul];exact sub_le_iff_le_add.mp hv
  have hx : (2:ℝ)^r * |d*A (waveGate z d)-d*A (layerGeode y z d r)| ≤
      (E+C)*6561 := by
    apply le_trans (mul_le_mul_of_nonneg_left (hu.trans hf) (by positivity : (0:ℝ) ≤ 2^r))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (frontier_mass hm r) (add_nonneg he hc)
  have ht : (2:ℝ)^r * |C*J-unitShare z*T| ≤ C*6561 := by
    rw [unit_share_split hy,mul_right_comm (unitShare y) _ T]
    exact positive_band_price (r:=r) (C:=C) (y:=y) (z:=z) hm hc
  have hh := mul_le_mul_of_nonneg_left (positive_geode_cost he hm h)
    (by positivity : (0:ℝ) ≤ 2^r)
  exact step_pricing (by positivity) hx hh ht

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
