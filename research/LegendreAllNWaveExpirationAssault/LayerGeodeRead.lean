import LayeredBank
import LayerStrikeCounts
import RulerPulsePromotion
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge

def layerFace (y z d k : ℕ) : ℕ → ℤ :=
  ∑ S ∈ powersetCard k (bankBetween y z), waveGate y (d*bandProduct S)

def layerGeode (y z d r : ℕ) : ℕ → ℤ :=
  ∑ k ∈ range (r+1), ((-1 : ℤ)^k) • layerFace y z d k

theorem gate_nonneg (y : ℕ) {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    0 ≤ waveGate y d j := by
  rw [waveGate,prefix_pulse_eq hj hd]
  split_ifs <;> norm_num

theorem layer_geode_exact {j y z d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) (hy : y ≤ z)
    (hc : d.Coprime (primorialUpTo z)) (r : ℕ) :
    layerGeode y z d r j = bonfPoly r (layerHits y z j).card * waveGate y d j := by
  rw [layerGeode,Finset.sum_apply,bonfPoly,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply,layerFace,Finset.sum_apply,layer_incidence hj hd hy hc,
    zsmul_eq_mul,Int.cast_id,mul_assoc]

/-- The last retained incidence bounds the full omission on each physical
address. Each rank is the distinct support in this band alone. -/
theorem layer_geode_loss {j y z d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) (hy : y ≤ z)
    (hc : d.Coprime (primorialUpTo z)) (r : ℕ) :
    |waveGate z d j-layerGeode y z d r j| ≤ layerFace y z d r j := by
  rw [layer_geode_exact hj hd hy hc,layer_advance hj hd hy,layerFace,Finset.sum_apply,
    layer_incidence hj hd hy hc]
  have h0 := gate_nonneg y hd hj
  rcases Nat.eq_zero_or_pos (layerHits y z j).card with h|h
  · rw [h,ite_eq_left rfl,bonfPoly_zero_right,one_mul,sub_self,abs_zero]
    positivity
  rw [ite_eq_right h.ne',zero_sub,abs_neg,bonfPoly_eq_signed_choose_pred _ _ h,abs_mul,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg h0,
    abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr
    (Nat.choose_le_choose r (Nat.sub_le _ _))) h0

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
