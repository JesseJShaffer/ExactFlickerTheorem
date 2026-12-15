import AnalyticRailWidth
import AnalyticRailBand
import AnalyticClipSupports
import AnalyticStrikeFold
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {b p : ℕ} {S : Finset ℕ} {X : ℝ}

def strikeHeight (X : ℝ) := 9999999*X/10000000

theorem rail_belt_range (hs : S ∈ railBelt b X) :
    S ∈ (pulseBank b).powerset ∧ X/25 < railLog S ∧ railLog S ≤ 7*X/10 := by
  obtain ⟨hi,he⟩ := mem_sdiff.mp hs
  obtain ⟨hh,hj⟩ := mem_filter.mp hi
  exact ⟨hh,lt_of_not_ge fun h => he (mem_filter.mpr ⟨hh,h⟩),hj⟩

theorem rail_belt_height (hs : S ∈ railBelt b X) :
    X/4 ≤ railTop (strikeHeight X) S ∧ railTop (strikeHeight X) S ≤ 24*X/25 := by
  obtain ⟨_,hl,hu⟩ := rail_belt_range hs
  unfold railTop strikeHeight
  rw [max_eq_left (by linarith)]
  constructor <;> linarith

theorem rail_belt_crossing (hs : S ∈ railBelt b (Real.log b)) (hx : 0 ≤ Real.log b)
    (hp : p ∈ pulseBank b) (hl : 49*Real.log b/50 < Real.log p) :
    Real.log b / 200 * (Real.log p / p) ≤ railEdge (strikeHeight (Real.log b)) p S := by
  have hi : p ∉ S := fun h => by linarith [rail_inside h,(rail_belt_range hs).2.2]
  have hu := Real.log_le_log (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos)
    (Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp (mem_filter.mp hp).1).2)
  obtain ⟨h1,h2⟩ := rail_belt_height hs
  rw [railEdge,ite_eq_right hi,railDrop,min_eq_right (by linarith),←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he := mul_le_mul h1 (show Real.log b/50 ≤
    Real.log p-railTop (strikeHeight (Real.log b)) S by linarith)
    (by positivity) (by linarith)
  linarith only [he,mul_le_mul_of_nonneg_left hu hx]

theorem rail_crossing_sum (hx : 1000 ≤ Real.log b)
    (hs : S ∈ railBelt b (Real.log b))
    (hm : 99*Real.log b/100 ≤ railSlope (pulseBank b)) :
    (Real.log b)^2/30000 ≤ ∑ p ∈ pulseBank b, railEdge (strikeHeight (Real.log b)) p S := by
  let X := Real.log b
  let d := ⌊Real.exp (49*X/50)⌋₊
  have h0 : 0 ≤ X := Real.log_natCast_nonneg _
  have hd : 32 ≤ d ∧ Real.log d ≤ 49*X/50 := rail_head_size (by unfold X; linarith)
  have hi : pulseBank d ⊆ pulseBank b := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    have hlog := (rail_floor hp').mp hp
    have hb : 0 < b := Nat.lt_of_not_ge fun h => by
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero,Real.log_zero] at hx
      linarith
    have hl : Real.log p ≤ Real.log b := hlog.trans (show 49*X/50 ≤ X by linarith)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,Nat.cast_le (α:=ℝ) |>.mp
      ((Real.log_le_log_iff (Nat.cast_pos.mpr hp'.pos) (Nat.cast_pos.mpr hb)).mp hl)⟩, hp'⟩
  have hmass : X/150 ≤ ∑ p ∈ pulseBank b \ pulseBank d, Real.log p / p := by
    rw [sum_sdiff_eq_sub hi]
    change X/150 ≤ railSlope (pulseBank b)-railSlope (pulseBank d)
    have h := railSlope_le (show 1 ≤ d by linarith [hd.1])
    unfold X at *
    linarith [hd.2]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t:=pulseBank d))
    (fun _ _ _ => rail_edge_pos ..))
  have h := mul_le_mul_of_nonneg_left hmass (show 0 ≤ X/200 by positivity)
  rw [mul_sum] at h
  rw [show (Real.log b)^2/30000 = X/200*(X/150) by unfold X; ring]
  exact h.trans (sum_le_sum fun p hp =>
    rail_belt_crossing hs h0 (mem_sdiff.mp hp).1 (lt_of_not_ge fun he =>
      (mem_sdiff.mp hp).2 ((rail_floor (mem_filter.mp (mem_sdiff.mp hp).1).2).mpr he)))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
