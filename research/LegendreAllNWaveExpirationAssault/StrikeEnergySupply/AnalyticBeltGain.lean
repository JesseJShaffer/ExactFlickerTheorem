import AnalyticClipSupports
import AnalyticRailBand
import AnalyticRailWidth
import AnalyticStrikeFold
import AnalyticBeltReturn
import AnalyticHeadGain
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {b : ℕ}

theorem bank_onset (hx : 10^12 ≤ Real.log b) : 32 ≤ b := by
  by_contra! ht
  by_cases h : b = 0
  · rw [h,Nat.cast_zero,Real.log_zero] at hx
    linarith
  have hb : (b:ℝ) < 32 := by exact_mod_cast ht
  linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : (0:ℝ) < b)]

theorem height_range {X : ℝ} (hx : 0 ≤ X) (S : Finset ℕ) :
    0 ≤ railTop (strikeHeight X) S ∧ railTop (strikeHeight X) S ≤ X := by
  unfold railTop strikeHeight
  exact ⟨le_max_right ..,max_le (by linarith [rail_log_nonneg S]) hx⟩

theorem rail_return_lower (hx : 10^12 ≤ Real.log b) (S : Finset ℕ) :
    let X := Real.log b
    let L := strikeHeight X
    (if S ∈ railBelt b X then X^2/30000 else 0) ≤
      railTop L S*(L-railSlope (pulseBank b)) +
        (∑ p ∈ pulseBank b, railEdge L p S) + X^2/5000000 := by
  let X := Real.log b
  have h0 : 0 ≤ X := Real.log_natCast_nonneg _
  obtain ⟨ht,hu⟩ := height_range h0 S
  have h1 : 1 ≤ b := by linarith [bank_onset hx]
  have hr : -(X/5000000) ≤ strikeHeight X - railSlope (pulseBank b) := by
    unfold strikeHeight X
    linarith [railSlope_le h1]
  have hb : 0 ≤ railTop (strikeHeight X) S * (strikeHeight X-railSlope (pulseBank b)) +
      X^2/5000000 := by
    linarith only [mul_le_mul_of_nonneg_left hr ht,mul_le_mul_of_nonneg_left hu h0]
  have he : 0 ≤ ∑ p ∈ pulseBank b, railEdge (strikeHeight X) p S :=
    sum_nonneg fun _ _ => rail_edge_pos ..
  change (if S ∈ railBelt b X then X^2/30000 else 0) ≤ _
  by_cases hs : S ∈ railBelt b X
  · rw [ite_eq_left hs]
    by_cases hm : 99*X/100 ≤ railSlope (pulseBank b)
    · have hc := rail_crossing_sum (show 1000 ≤ Real.log b by linarith) hs hm
      dsimp only [X] at *
      linarith only [hc,hb]
    have hc : X/200 ≤ strikeHeight X - railSlope (pulseBank b) := by
      unfold strikeHeight
      linarith
    have ht' := mul_le_mul (rail_belt_height hs).1 hc (by positivity) ht
    dsimp only [X] at *
    linarith only [ht',he,sq_nonneg (Real.log b)]
  rw [ite_eq_right hs]
  dsimp only [X] at *
  linarith only [he,hb]

theorem pulse_flow_lower (hx : 10^12 ≤ Real.log b) :
    (Real.log b)^3/250000 ≤ railFlow (pulseBank b) (strikeHeight (Real.log b)) := by
  let X := Real.log b
  have hb := bank_onset hx
  have hi : railBelt b X ⊆ (pulseBank b).powerset :=
    fun _ hs => (rail_belt_range hs).1
  have h := sum_le_sum (s:=(pulseBank b).powerset)
    (fun S _ => mul_le_mul_of_nonneg_left (rail_return_lower hx S) (rail_mass_nonneg S))
  simp only [mul_ite,mul_zero,←sum_filter, mul_add, sum_add_distrib] at h
  have hf : ((pulseBank b).powerset.filter fun S => S ∈ railBelt b X) = railBelt b X :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr hi)
  rw [hf,←sum_mul,←sum_mul (a:=(Real.log b)^2/5000000)] at h
  rw [rail_flow_exact (pulse_rails b),railArea]
  simp only [mul_add,sum_add_distrib]
  have hlo := rail_belt_lower (show 0 < b by linarith) (show 800 ≤ Real.log b by linarith)
  dsimp only [X] at *
  rw [mass_all] at h
  linarith only [h,mul_le_mul_of_nonneg_right hlo (sq_nonneg (Real.log b)),
    mul_le_mul_of_nonneg_right (gain_log_limit hb) (sq_nonneg (Real.log b))]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
