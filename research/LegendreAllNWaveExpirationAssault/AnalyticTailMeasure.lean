import AnalyticReferenceHead
import AnalyticReciprocalRise
import AnalyticPurePressure
import ReferenceSubrulers
import RimCut
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def tailMeasure (N J : ℕ) :=
  (referenceLine N N 1:ℝ) - referenceLine N J 1

theorem cut_log_margin {N D : ℕ} (hd : 2 ≤ D) (hn : D ≤ N) :
    let J := rimCut N D
    |reciprocalSum N - reciprocalSum J - Real.log D| ≤ 2 := by
  intro J
  obtain ⟨hj,hj',h₁,h₂,_⟩ := rim_cut_bracket hd hn
  have h1 : (0:ℝ)<J := by exact_mod_cast hj
  have h2 : (0:ℝ)<N := by exact_mod_cast hj.trans hj'
  have h3 : (0:ℝ)<D := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hd)
  have ha := Real.log_le_log (mul_pos h3 h1) (by exact_mod_cast h₁ : (D:ℝ)*J ≤ 2*N)
  have hb := Real.log_le_log h2 (by exact_mod_cast h₂ : (N:ℝ) ≤ 2*(D*J))
  rw [Real.log_mul h3.ne' h1.ne',Real.log_mul (by norm_num) h2.ne'] at ha
  rw [Real.log_mul (by norm_num) (mul_pos h3 h1).ne',Real.log_mul h3.ne' h1.ne'] at hb
  have hh := abs_le.mp (reciprocal_log_between (a:=J) hj hj')
  have hu : 1/(J:ℝ) ≤ 1 := by rw [div_le_iff₀ h1,one_mul];exact_mod_cast hj
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hh,hu,hl]

theorem tail_mean {N D : ℕ} (hn : 30 ≤ N) (hd : 2 ≤ D) (hu : D ≤ N) :
    |tailMeasure N (rimCut N D) - heldVolume N*Real.log D| ≤ 6*heldVolume N := by
  let J := rimCut N D
  have hj : J ≤ N := (rim_cut_bracket hd hu).2.1
  have h₁ := reference_rungs (le_refl 1) N N
  have h₂ := reference_rungs (le_refl 1) N J
  simp only [Nat.cast_one,one_mul] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left (cut_log_margin hd hu)
    (Nat.cast_nonneg (α:=ℝ) (heldVolume N))
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (heldVolume N)),←abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (heldVolume N))] at h₃
  have hv : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  have hj' : (J:ℝ)^2 ≤ (N:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hj 2
  rw [tailMeasure]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  dsimp only [J] at h₂ hj'
  constructor <;> linarith only [h₁,h₂,h₃,hv,hj']
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
