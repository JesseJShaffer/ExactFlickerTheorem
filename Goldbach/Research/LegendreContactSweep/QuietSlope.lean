import Goldbach.Research.LegendreContactSweep.ReciprocalCurvature
import Goldbach.Research.LegendreContactSweep.ReciprocalStep
import Goldbach.Research.LegendreContactSweep.ShearPigeon
import Goldbach.Research.LegendreContactSweep.SlideEnvelope
import Goldbach.Research.LegendreContactSweep.TiltedError

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {X d e s S A B k j i H K : ℕ}

def quietSlope (X d s B A : ℕ) : Prop :=
  ∀ k ∈ Icc 1 B, ∀ j ∈ Icc 1 (k*A), 1/(B:ℚ)^2 ≤ |(j:ℚ)-raySlope X d s k|

instance instQuietSlope (X d s B A : ℕ) : Decidable (quietSlope X d s B A) := by
  unfold quietSlope
  infer_instance

theorem small_slope_step (hd : 0 < d) (hs : 0 < s) (hB : 0 < B)
    (hl : d*s^2 ≤ X) (hx : X ≤ d*A*s^2) :
    ∃ k ∈ Icc 1 B, ∃ j ∈ Icc 1 (k*A),
      |(j:ℚ)-raySlope X d s k| < 1/(B:ℚ) := by
  obtain ⟨k,hk,j,h⟩ := near_shear (show 0 < d*s^2 by positivity) hB X
  rw [← ray_slope_pulse] at h
  have hs1 : (1:ℚ) ≤ raySlope X d s k := by
    rw [ray_slope_pulse,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (hl.trans (Nat.le_mul_of_pos_left _ (mem_Icc.mp hk).1))
  have h1 : 1/(B:ℚ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hB)
  obtain ⟨l,r⟩ := abs_lt.mp (h.trans_le h1)
  have hu := ray_slope_le hd hs hx k
  have hg : 0 < j := by exact_mod_cast (show (0:ℚ) < j by linarith only [hs1,l])
  have ht : j < k*A+1 :=
    by exact_mod_cast (show (j:ℚ) < k*(A:ℚ)+1 by linarith only [hu,r])
  exact ⟨k,hk,j,mem_Icc.mpr ⟨hg,Nat.le_of_lt_succ ht⟩,h⟩

theorem clear_slope_turn (hd : 0 < d) (hs : 0 < s) (hB : 0 < B)
    (hl : d*s^2 ≤ X) (hx : X ≤ d*A*s^2) (hroom : 4*A*e*B^7 ≤ s)
    (hq : quietSlope X d s B A) :
    ∃ k ∈ Icc 1 B, ∃ j : ℕ, gapWindow (slideGap X d e s k j) (e*B^4-e*k)
      (1/(2*(B:ℚ)^2)) (2/(B:ℚ)) := by
  obtain ⟨k,hk,j,hj,h⟩ := small_slope_step hd hs hB hl hx
  refine ⟨k,hk,j,?_⟩
  have he : ∀ i < e*B^4-e*k, (j:ℚ)-raySlope X d s k ≤ slideGap X d e s k j i ∧
      slideGap X d e s k j i ≤ (j:ℚ)-raySlope X d s k + 1/(2*(B:ℚ)^2) := by
    intro i hi
    have hi' : i+e*k ≤ e*B^4 := (Nat.add_lt_of_lt_sub hi).le
    have hf := shifted_clamp hd hs hB (mem_Icc.mp hk).2 hx hroom hi'
    rw [slideGap]
    exact ⟨sub_le_sub_left (ray_clamp hd hs X k e i).2 _,by linarith only [hf]⟩
  have hh := hq k hk j hj
  have ha : 1/(B:ℚ)^2 = 2 * (1/(2*(B:ℚ)^2)) := by field_simp
  have hb : 1/(B:ℚ)^2 ≤ 1/(B:ℚ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) B)
  have hc : 2/(B:ℚ) = 2*(1/(B:ℚ)) := by ring
  rw [abs_lt] at h
  have hpos : (0:ℚ) < 1/(2*(B:ℚ)^2) := by positivity
  rcases le_total 0 ((j:ℚ)-raySlope X d s k) with hp|hp
  · rw [abs_of_nonneg hp] at hh
    left
    intro i hi
    constructor <;> linarith only [he i hi,ha,hb,hc,h,hh,hpos]
  · rw [abs_of_nonpos hp] at hh
    right
    intro i hi
    constructor <;> linarith only [he i hi,ha,hb,hc,h,hh,hpos]

theorem quiet_cost (hB : 2 ≤ B) (hk : k ≤ B) (e : ℕ) :
    sweepCost (e*B^4-e*k) (e*k) (1/(2*(B:ℚ)^2)) (2/(B:ℚ)) ≤ 3*e*(B:ℚ)^3 := by
  have h2 : (2:ℚ) ≤ B := by exact_mod_cast hB
  have he : 0 ≤ (e:ℚ) := Nat.cast_nonneg _
  have hb := lt_of_lt_of_le (by norm_num : (0:ℚ)<2) h2
  have hl : ((e*B^4-e*k:ℕ):ℚ) ≤ e*(B:ℚ)^4 := by exact_mod_cast (Nat.sub_le (e*B^4) (e*k))
  have hr : ((e*k:ℕ):ℚ) ≤ e*(B:ℚ) := by exact_mod_cast Nat.mul_le_mul_left e hk
  rw [sweepCost,one_div,inv_inv]
  have ht : (e:ℚ)*B^4*(2/B) = 2*e*(B:ℚ)^3 := by field_simp
  have hm : (2:ℚ) ≤ (B:ℚ)^2 := by nlinarith
  linarith only [ht,hr,mul_le_mul_of_nonneg_right hr (sq_nonneg (B:ℚ)),
    mul_le_mul_of_nonneg_left hm (show (0:ℚ) ≤ e*(B:ℚ) by positivity),
    mul_le_mul_of_nonneg_right hl (show (0:ℚ) ≤ 2/(B:ℚ) by positivity)]

theorem quiet_sweep (hd : 0 < d) (he : 0 < e) (hs : 0 < s) (hB : 2 ≤ B)
    (hl : d*s^2 ≤ X) (hx : X ≤ d*A*s^2) (hroom : 4*A*e*B^7 ≤ s)
    (hq : quietSlope X d s B A) :
    |centeredSweep X d e s (e*B^4)| ≤ 3*e*(B:ℚ)^3 := by
  have hpos : 0 < B := by linarith
  obtain ⟨k,hk,j,hg⟩ := clear_slope_turn hd hs hpos hl hx hroom hq
  have ht := tilted_error hd he hs (by positivity : (0:ℚ) < 1/(2*(B:ℚ)^2)) hg
  have hl' := Nat.mul_le_mul_left e ((mem_Icc.mp hk).2.trans (Nat.le_self_pow (by norm_num : 4 ≠ 0) B))
  rw [Nat.sub_add_cancel hl'] at ht
  exact ht.trans (quiet_cost hB (mem_Icc.mp hk).2 _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
