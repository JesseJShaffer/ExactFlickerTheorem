import AnalyticNearOwner
import AnalyticNearPrice
import AnalyticNearRead
import AnalyticNearScale
import AnalyticTailGrid
import AnalyticTailMeasure
import AnalyticLayerDensity
import AnalyticReferenceHead
import AnalyticWeightedGate
import RankRulerSchedule
import CrossingRulerThreshold
import RimCut
import LayeredBank
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem near_grid_evaluation {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hp : 2 ≤ D) (hd : D ≤ rankRuler N^40) :
    let z := rankRuler N
    let J := rimCut N D
    64*|tailGrid N J (waveGate z 1) - unitShare z * tailMeasure N J| ≤
      3*heldVolume N := by
  intro z J
  have h := le_trans (by norm_num : 568000 ≤ 9306112000) hl
  obtain ⟨ha,hb,_⟩ := near_axis_cap hl hd
  have hn : 30 ≤ N := by linarith only [h,Nat.log_le_self 2 N]
  obtain ⟨_,hj,_,_,hh⟩ := rim_cut_bracket hp (ha.trans hb)
  have ht : tailMeasure N J ≤ nearScale N := by
    have hg := (abs_le.mp (tail_mean hn hp (ha.trans hb))).2
    have hx := mul_le_mul_of_nonneg_left (near_log_cap (le_trans (by norm_num) hp) hd)
      (Nat.cast_nonneg (α:=ℝ) (heldVolume N))
    unfold nearScale J
    linarith only [hx,hg]
  apply scaled_gate_error
  apply weighted_gate h (tail_measure_nonneg hj) ht (tail_dominates N J)
  intro d h1 h2
  obtain ⟨_,hh',e,he,hs⟩ := phase_factor_room (le_trans (by norm_num) h)
  have hf : 30 ≤ phaseFactor N := le_trans (by
    linarith only [Nat.one_le_pow 2 (Nat.log 2 N+2) (by linarith only [hl])]) hh'
  exact (tail_pulse_error hf he hs h1 h2 hj (hh.trans (Nat.mul_le_mul_right _ ha))).trans
    (near_scale_le hn)

theorem deep_share_cap {N : ℕ} (hl : 9306112000 ≤ Nat.log 2 N) :
    8192*unitShare (rankRuler N) ≤ 1 := by
  have hb : 16384 ≤ bankExponent N := by
    apply le_trans (b:=2^14) (by norm_num)
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.le_log_of_pow_le (by norm_num : 1<2)
        ((Nat.le_div_iff_mul_le (by norm_num : 0<568000)).mpr hl))
  have h : 16384 ≤ (bankExponent N:ℝ) := by exact_mod_cast hb
  obtain ⟨h0,h1⟩ := unit_share_bounds (bankExponent N)
  unfold rankRuler
  linarith only [h1,h0,mul_le_mul_of_nonneg_right h h0]

/-- Full tilted source band including the spill at the integer cutoff.
The comparison uses one physical unit grid shared across all ruler levels. -/
theorem near_excess {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hp : 2 ≤ D) (hd : D ≤ rankRuler N^40) :
    let g := waveGate (rankRuler N) 1
    200*(nearRead N D g - tailGrid N (rimCut N D) g) ≤ 19*heldVolume N := by
  dsimp only
  have h1 := le_trans (by norm_num : 1 ≤ 2) hp
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  obtain ⟨ha,hb,_⟩ := near_axis_cap hl hd
  have hn' := ha.trans hb
  have hprice := mul_le_mul_of_nonneg_left
    (near_price_control (le_trans (by norm_num) hn) h1).2
    (Nat.cast_nonneg (α:=ℝ) (heldVolume N))
  have hm := (abs_le.mp (tail_mean hn hp hn')).1
  have h0 : 0 ≤ unitShare (rankRuler N) := (unit_share_bounds _).1
  have hu := mul_le_mul_of_nonneg_right (deep_share_cap hl)
    (Nat.cast_nonneg (α:=ℝ) (heldVolume N))
  have hx := near_owner_evaluation hl h1 hd
  have hy := near_grid_evaluation hl hp hd
  dsimp only at hx hy
  rw [←abs_of_pos (by norm_num : (0:ℝ)<64),←abs_mul,abs_le] at hx hy
  linarith only [hx.2,hy.1,mul_le_mul_of_nonneg_left hm h0,
    mul_le_mul_of_nonneg_left hprice h0,hu,Nat.cast_nonneg (α:=ℝ) (heldVolume N)]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
