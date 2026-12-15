import AnalyticVerticalStack
import AnalyticLayerDensity
import AnalyticLayerSchedule
import AnalyticUnitReserve
import AnalyticFaceMoment
import AnalyticCenteredRead
import RankRulerSchedule
import LayeredBank
import BandSchedule
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem full_stack_enclosure {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    1024 * |centeredRead N (waveGate (rankRuler N) 1) -
      unitShare (rankRuler N)*centeredPulse N 1| ≤ (N:ℝ)^2 := by
  obtain ⟨ht,hu⟩ := rank_ruler_under hl
  have hb : Nat.log 2 N + 1 ≤ 2048*layerWeight 0*bankExponent N := by
    norm_num [layerWeight]
    linarith only [(bank_scale hl).2,Nat.zero_le (bankExponent N)]
  have h := vertical_layer_bound (i:=0) (a:=Nat.log 2 (Nat.log 2 N/568000))
    (le_trans (by norm_num) hl) (ht.trans hu) hb (le_refl 1) (Nat.coprime_one_left _)
    (bank_power_room hl)
  change |layerOffset N (rankRuler N) 1| ≤ layerSlack N 0 at h
  rw [layerOffset,Nat.cast_one,one_mul,layerSlack,layerWeight] at h
  norm_num at h
  linarith only [h]

theorem deep_mask_reserve {N : ℕ} (hl : 9306112000 ≤ Nat.log 2 N) :
    -(N:ℝ)^2 ≤ 256*centeredRead N (waveGate (rankRuler N) 1) := by
  have hh : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hb : 16384 ≤ bankExponent N := by
    apply le_trans (b:=2^14) (by norm_num)
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.le_log_of_pow_le (by norm_num : 1<2)
        ((Nat.le_div_iff_mul_le (by norm_num : 0<568000)).mpr hl))
  have h : 16384 ≤ (bankExponent N:ℝ) := by exact_mod_cast hb
  obtain ⟨h0,h1⟩ := unit_share_bounds (bankExponent N)
  have ht : 8192*unitShare (rankRuler N) ≤ 1 := by
    unfold rankRuler
    linarith only [h1,h0,mul_le_mul_of_nonneg_right h h0]
  have hu := mul_le_mul_of_nonneg_right ht (sq_nonneg (N:ℝ))
  have hw := mul_le_mul_of_nonneg_left
    (centered_reserve ((rank_ruler_under hh).1.trans (rank_ruler_under hh).2)) h0
  change unitShare (rankRuler N)*_ ≤ unitShare (rankRuler N)*_ at hw
  have hr := full_stack_enclosure hh
  rw [←abs_of_pos (by norm_num : (0:ℝ)<1024),←abs_mul,abs_le] at hr
  linarith only [hu,hw,hr.1]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
