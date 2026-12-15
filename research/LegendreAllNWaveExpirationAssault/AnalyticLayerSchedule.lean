import BandSchedule
import Mathlib.Basic.Real.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def layerSlack (N i : ℕ) := (N:ℝ)^2 / layerWeight i

noncomputable def layerCharge (N i : ℕ) := 262144*(layerWeight i:ℝ)*(N:ℝ)^2

theorem charge_nonneg (N i : ℕ) : 0 ≤ layerCharge N i := by
  unfold layerCharge
  positivity

theorem slack_nonneg (N i : ℕ) : 0 ≤ layerSlack N i := by
  unfold layerSlack
  positivity

theorem layer_slack_step (N i : ℕ) :
    1024*layerSlack N (i+1) = layerSlack N i := by
  have hu : (0:ℝ) < layerWeight i := by exact_mod_cast layer_weight_pos i
  rw [layerSlack,layerSlack,shift_layer_weight,Nat.cast_mul]
  norm_num
  field_simp

theorem layer_absorb {N i : ℕ} {x : ℝ}
    (hh : (2:ℝ)^layerDegree i * x ≤ 2^layerDegree i*(81*layerSlack N (i+1))+
      6561*(layerSlack N (i+1)+2*layerCharge N i+2*layerCharge N i)) :
    x ≤ layerSlack N i := by
  have h : (1:ℝ) ≤ layerWeight i := by exact_mod_cast layer_weight_pos i
  have h1 : (0:ℝ) < layerWeight i := zero_lt_one.trans_le h
  have h2 : (2:ℝ)^layerDegree i = 2^60*layerWeight i*layerWeight i :=
    by exact_mod_cast degree_square_ratio i
  have h3 : (2:ℝ)^layerDegree i*layerSlack N i = 2^60*layerWeight i*(N:ℝ)^2 := by
    rw [h2,layerSlack];field_simp
  have h4 : layerSlack N i ≤ layerWeight i*(N:ℝ)^2 := by
    rw [layerSlack,div_le_iff₀ h1]
    calc
      _ ≤ layerWeight i*(N:ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) h
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^layerDegree i)
  unfold layerCharge at hh
  linarith only [h3,h4,hh,layer_slack_step N i,slack_nonneg N i,
    congrArg (fun t => (2:ℝ)^layerDegree i*t) (layer_slack_step N i)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
