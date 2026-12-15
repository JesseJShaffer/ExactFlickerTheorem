import LabelSpan
import LabelTicks
import EvenLabelEnergy
import ComplementMatching
import LiftedColumns
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b H t : ℕ}

/-- The exact diameter of each column is clipped before choosing its width. -/
theorem local_tick_span (h2 : 2 ≤ b) :
    (occupiedTicks H (labelSlice N b t)).card ≤ (N-1)/(t+1)+H := by
  let S := labelSlice N b t
  rcases S.eq_empty_or_nonempty with he|he
  · change (occupiedTicks H S).card ≤ _
    simp [he,occupiedTicks]
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ halfLabel he
  let L := halfLabel i
  let M := (N-1)/(t+1)+H
  apply le_trans _ (show (Ico L (L+M)).card ≤ M by simp)
  apply card_le_card
  intro j hj
  obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have ha := hmin x hx
  have hd := label_span_product h2 hx hi
  have hf : halfLabel x - halfLabel i ≤ (N-1)/(t+1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _),mul_comm,Nat.mul_sub]
    have hb := Nat.mul_le_mul_left (t+1) ha
    linarith only [hd,Nat.sub_add_cancel hb,Nat.sub_le N 1,
      Nat.sub_add_cancel (show 1 ≤ N by linarith)]
  exact mem_Ico.mpr ⟨ha.trans hl,by unfold L M; linarith [Nat.sub_add_cancel ha]⟩

def ownerWindowPrice (N b : ℕ) (width : ℕ → ℕ) : ℚ :=
  ∑ t ∈ Ico N.sqrt (gridRoot N),
    let H := width (t+1)
    (t:ℚ)*((occupiedTicks H (labelSlice N b t)).card:ℚ) *
      tickEnergy N H (labelSlice N b t) / (H:ℚ)^2

def ownerSpanPrice (N b : ℕ) (width : ℕ → ℕ) : ℚ :=
  ∑ t ∈ Ico N.sqrt (gridRoot N),
    let H := width (t+1)
    ((N:ℚ)+H*t)*tickEnergy N H (labelSlice N b t) / (H:ℚ)^2

theorem adaptive_owner_bound (h2 : 2 ≤ b) {width : ℕ → ℕ} (hw : ∀ p, 0 < width p) :
    (earlyMoment N b:ℚ) ≤ ownerWindowPrice N b width ∧
      ownerWindowPrice N b width ≤ ownerSpanPrice N b width := by
  constructor
  · rw [earlyMoment,Int.cast_sum]
    apply sum_le_sum
    intro t ht
    let H := width (t+1)
    have hh := tick_square N H (labelSlice N b t)
    rw [label_slice_sum ht] at hh
    dsimp only
    rw [le_div_iff₀ (by have := hw (t+1); positivity)]
    have hu := Int.cast_le (R:=ℚ) |>.mpr (mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg t))
    push_cast at hu ⊢
    unfold H at hu
    linarith only [hu]
  apply sum_le_sum
  intro t _
  let H := width (t+1)
  have hq := local_tick_span (t:=t) (N:=N) (H:=H) h2
  have hc : t * (occupiedTicks H (labelSlice N b t)).card ≤ N+H*t := by
    nlinarith only [Nat.mul_le_mul_left t hq, Nat.mul_div_le (N-1) (t+1),
      Nat.zero_le ((N-1)/(t+1)),Nat.sub_le N 1]
  have he : 0 ≤ tickEnergy N H (labelSlice N b t) := sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (by exact_mod_cast he)) (sq_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
