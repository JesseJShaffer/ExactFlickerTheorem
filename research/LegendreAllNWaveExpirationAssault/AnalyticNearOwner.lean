import AnalyticNearShift
import AnalyticNearRead
import AnalyticNearPrice
import AnalyticNearScale
import AnalyticWeightedGate
import AnalyticLayerDensity
import AnalyticReferenceHead
import RankRulerSchedule
import CrossingRulerThreshold
import LayeredBank
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem scaled_gate_error {N : ℕ} {u : ℝ}
    (h : (bankExponent N:ℝ)*1024*|u| ≤ nearScale N) :
    64*|u| ≤ 3*heldVolume N := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<bankExponent N by unfold bankExponent;positivity)
  unfold nearScale at h
  linarith only [h]

theorem near_owner_evaluation {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hp : 1 ≤ D) (hd : D ≤ rankRuler N^40) :
    let z := rankRuler N
    64*|nearRead N D (waveGate z 1) - unitShare z*(heldVolume N*nearPrice N D)| ≤
      3*heldVolume N := by
  intro z
  have h := le_trans (by norm_num : 568000 ≤ 9306112000) hl
  obtain ⟨ha,_,hb⟩ := near_axis_cap hl hd
  obtain ⟨hf,_,e,he,hs⟩ := phase_factor_room (le_trans (by norm_num) h)
  have hn : 30 ≤ N := by linarith only [h,Nat.log_le_self 2 N]
  obtain ⟨h1,h2⟩ := near_price_control (le_trans (by norm_num) hn) hp
  have ht : (heldVolume N:ℝ)*nearPrice N D ≤ nearScale N := by
    rw [nearScale,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [h2,near_log_cap hp hd]
  apply scaled_gate_error
  apply weighted_gate h (mul_nonneg (Nat.cast_nonneg _) h1) ht (near_dominates N D)
  intro d hd0 hd'
  rw [near_read_shift N D hd0]
  have hh := near_slot_error hf ha hp he hs hd0 hd'
    (Nat.sub_add_cancel ((Nat.div_le_self N 3).trans (Nat.le_mul_of_pos_left N
      (by norm_num : 0 < 2)))).le
  have hc : 608*(D:ℝ)^2*((Nat.log 2 N:ℝ)+2)^2 ≤ phaseFactor N := by exact_mod_cast hb
  refine le_trans ?_ (near_scale_le hn)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<phaseFactor N by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hf))
  rw [←mul_assoc,←sq]
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (le_trans (by gcongr;norm_num) hc) (sq_nonneg _)
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
