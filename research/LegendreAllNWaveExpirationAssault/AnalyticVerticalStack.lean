import AnalyticLayerStart
import AnalyticLayerCharge
import AnalyticLayerStep
import AnalyticLayerSchedule
import AnalyticClockBand
import AnalyticFaceMoment
import BandSchedule
import LayeredBank
import CrossingRulerThreshold
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

/-- The head is iteratively squared. The falling products which carry a face
of the current head are preserved as the next vertical divisor coordinate. -/
theorem vertical_layer_bound {N i a d : ℕ}
    (hl : 181760 ≤ Nat.log 2 N) (hn : 2 ≤ N)
    (ht : Nat.log 2 N + 1 ≤ 2048*layerWeight i*2^a)
    (hd : 1 ≤ d) (hc : d.Coprime (primorialUpTo (2^(2^a))))
    (hr : d*(2^(2^a))^layerRoom i ≤ phaseFactor N) :
    |layerOffset N (2^(2^a)) d| ≤ layerSlack N i := by
  induction a generalizing i d with
  | zero =>
    rw [pow_zero,pow_one] at hc hr ⊢
    exact bottom_layer hl hn hd hc hr
  | succ a ih =>
    let b := 2^a
    have hb : 1 ≤ b := Nat.one_le_pow _ _ (by norm_num)
    have he : 2^(a+1) = b+b := by rw [pow_succ,mul_two]
    rw [he] at ht hc hr ⊢
    have hu := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_add_right b b)
    have ht' : Nat.log 2 N+1 ≤ 2048*layerWeight (i+1)*2^a := by
      rw [shift_layer_weight]
      change Nat.log 2 N+1 ≤ 2048*(1024*layerWeight i)*b
      linarith only [ht,Nat.zero_le (layerWeight i*b)]
    have hx : 2^b ≤ N := by
      obtain ⟨hf,_,e,h1,h2⟩ := phase_factor_room hl
      have hz := (room_axis (by linarith only [hb] : 1 ≤ b+b) hd hr).2.1
      exact hu.trans (hz.trans ((Nat.le_self_pow (by linarith only [h1] : e ≠ 0) _).trans h2))
    apply layer_absorb
    apply geode_promotion_step hu hd hc (clock_square_band hb) (slack_nonneg N (i+1))
      (charge_nonneg N i) (band_common_cost hb hn ht)
    · intro k hk S hs
      have hsub := (mem_powersetCard.mp hs).1
      exact ih ht' (Nat.mul_pos hd (band_product_bounds hsub).1)
        (band_product_coprime hsub hu hc).2 (room_subproduct hk hr hs)
    intro S hs
    have hsub := (mem_powersetCard.mp hs).1
    exact band_grid_cost hb hx ht (Nat.mul_pos hd (band_product_bounds hsub).1)
      (band_product_coprime hsub hu hc).2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
