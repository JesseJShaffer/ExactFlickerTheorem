import AnalyticBankBaseline
import AnalyticCenteredPromotion
import AnalyticCenteredRead
import AnalyticLayerDensity
import AnalyticFaceMoment
import AnalyticLayerSchedule
import AnalyticOutsideCost
import AnalyticPivotRates
import CrossingRulerThreshold
import LayeredBank
import BandSchedule
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem double_ruler : primorialUpTo 2 = 2 := by
  have hh : derivedGeneratorFinset 2 = {2} := by
    ext p
    rw [mem_derivedGeneratorFinset_iff_prime,mem_singleton]
    exact ⟨fun h => Nat.le_antisymm h.1 h.2.two_le,fun h => by subst p;exact ⟨le_rfl,Nat.prime_two⟩⟩
  rw [primorialUpTo,hh,prod_singleton]

theorem strong_center_room {N : ℕ} (hl : 181760 ≤ Nat.log 2 N) (hn : 2 ≤ N) :
    4*centeredCost N ≤ phaseFactor N*(N:ℝ)^2 := by
  have hp : 117600000*((Nat.log 2 N:ℝ)+2)^2 ≤ phaseFactor N := by
    exact_mod_cast (phase_factor_room hl).2.1
  have h := log_price_octave (show 1 ≤ N by linarith only [hn])
  have hu := mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ (Nat.log 2 N+2)*(N:ℝ)^2 by positivity)
  unfold centeredCost transferCost sourceRate
  linarith only [hu,mul_le_mul_of_nonneg_right hp (sq_nonneg (N:ℝ)),sq_nonneg (N:ℝ),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)) (sq_nonneg (N:ℝ)),
    mul_nonneg (sq_nonneg (Nat.log 2 N:ℝ)) (sq_nonneg (N:ℝ))]

theorem bottom_layer {N i d : ℕ} (hl : 181760 ≤ Nat.log 2 N) (hn : 2 ≤ N)
    (hd : 1 ≤ d) (hc : d.Coprime (primorialUpTo 2))
    (h : d*2^layerRoom i ≤ phaseFactor N) :
    |layerOffset N 2 d| ≤ layerSlack N i := by
  obtain ⟨hf,_,e,he,hs⟩ := phase_factor_room hl
  obtain ⟨ht,_,hu⟩ := room_axis (i:=i) (b:=1) (F:=phaseFactor N) (by norm_num) hd
    (by simpa using h)
  have hw : Squarefree (primorialUpTo 2) := by rw [double_ruler];exact Nat.prime_two.squarefree
  have hr := centered_promotion hf he hs hw hd hc.symm (by rw [double_ruler,mul_comm];simpa using hu)
  have hb : maskedResidual N (primorialUpTo 2) d = (primorialUpTo 2:ℝ)*layerOffset N 2 d := by
    rw [maskedResidual,layerOffset,waveGate,mul_sub,←mul_assoc,←mul_assoc,unit_share_eq]
  rw [hb,double_ruler,abs_mul] at hr
  norm_num at hr
  have hp : (0:ℝ) < phaseFactor N := by exact_mod_cast (by linarith only [hf] : 0 < phaseFactor N)
  rw [layerSlack,le_div_iff₀ (show (0:ℝ)<layerWeight i by exact_mod_cast layer_weight_pos i)]
  apply le_of_mul_le_mul_left _ hp
  have hh : (layerWeight i:ℝ) ≤ phaseFactor N := by exact_mod_cast ht
  have hu' := mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ phaseFactor N*|layerOffset N 2 d| by positivity)
  linarith only [hr,hu',strong_center_room hl hn,mul_nonneg (sq_nonneg (phaseFactor N:ℝ))
    (abs_nonneg (layerOffset N 2 d))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
