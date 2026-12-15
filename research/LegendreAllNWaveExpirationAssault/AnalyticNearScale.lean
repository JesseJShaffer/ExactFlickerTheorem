import AnalyticLateCost
import AnalyticPurePressure
import AnalyticReferenceHead
import RankRulerSchedule
import BandSchedule
import CrossingRulerThreshold
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem near_axis_cap {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : D ≤ (rankRuler N)^40) :
    D ≤ phaseFactor N ∧ phaseFactor N ≤ N ∧
    608*D^2*(Nat.log 2 N+2)^2 ≤ phaseFactor N := by
  have hh : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hp : 0 < rankRuler N := (by linarith only [(rank_ruler_under hh).1])
  have hu : rankRuler N^200 ≤ phaseFactor N := by
    simpa only [one_mul,layerRoom,mul_zero,add_zero] using bank_power_room hh
  have hs (t : ℕ) (h : t ≤ 200) :=
    (Nat.pow_le_pow_right hp h).trans hu
  obtain ⟨_,_,e,he,hn⟩ := phase_factor_room (le_trans (by norm_num) hh)
  refine ⟨hd.trans (hs 40 (by norm_num)),(Nat.le_self_pow (by linarith : e ≠ 0) _).trans hn,?_⟩
  have h1 := Nat.pow_le_pow_left (rank_ruler_dilution hl) 2
  have h2 : 608*(Nat.log 2 N+2)^2 ≤ rankRuler N^2 := by
    rw [mul_pow] at h1
    exact (Nat.mul_le_mul_right _ (by norm_num : 608 ≤ (98304:ℕ)^2)).trans h1
  rw [mul_right_comm]
  exact (Nat.mul_le_mul h2 (Nat.pow_le_pow_left hd 2)).trans
    (by rw [←pow_mul,←pow_add];exact hs _ (by norm_num))

theorem near_log_cap {N D : ℕ} (hD : 1 ≤ D) (hd : D ≤ (rankRuler N)^40) :
    Real.log D + 6 ≤ 48*(bankExponent N:ℝ) := by
  have h := Real.log_le_log (by exact_mod_cast hD : (0:ℝ)<D)
    (by exact_mod_cast hd : (D:ℝ) ≤ ((rankRuler N:ℝ))^40)
  rw [rankRuler,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow,Nat.cast_ofNat] at h
  have hb : (1:ℝ) ≤ bankExponent N := by
    exact_mod_cast (by unfold bankExponent; exact Nat.one_le_pow _ _ (by norm_num) : 1 ≤ bankExponent N)
  linarith only [h,hb,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) (bankExponent N))]

noncomputable def nearScale (N : ℕ) := 48*(bankExponent N:ℝ)*heldVolume N

theorem near_scale_le {N : ℕ} (hn : 30 ≤ N) : (N:ℝ)^2 ≤ nearScale N := by
  have h : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  apply h.trans
  have hb : (1:ℝ) ≤ bankExponent N := by
    exact_mod_cast (by unfold bankExponent; exact Nat.one_le_pow _ _ (by norm_num) : 1 ≤ bankExponent N)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
