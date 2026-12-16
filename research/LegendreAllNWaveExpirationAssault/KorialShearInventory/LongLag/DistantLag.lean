import UpperLagInventory
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {T : Finset ℕ} {N q M b : ℕ}

def farCount (T : Finset ℕ) (q M : ℕ) :=
  ∑ x ∈ T, (T.filter fun y => x+2*q*M ≤ y).card

/-- A separated column of length n has at least (n-M)(n-M+1)/2 pairs at lag M or later. -/
theorem distant_square (hM : 1 ≤ M)
    (ht : ∀ x ∈ T, ∀ y ∈ T, x < y → ∃ k : ℕ, y = x+2*q*k) :
    (T.card-M)*((T.card-M)+1) ≤ 2*farCount T q M := by
  induction T using Finset.induction_on_min with
  | empty => simp [farCount]
  | insert a U ha ih =>
    have hno : a ∉ U := fun h => (ha a h).false
    have hU := ih fun x hx y hy => ht x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have hnear : ((insert a U).filter fun y => ¬ a+2*q*M ≤ y).card ≤ M := by
      have hsub : ((insert a U).filter fun y => ¬ a+2*q*M ≤ y) ⊆
          (range M).image (fun k => a+2*q*k) := by
        intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        rcases mem_insert.mp hy with rfl|hy
        · exact mem_image.mpr ⟨0,mem_range.mpr hM,by simp⟩
        obtain ⟨k,rfl⟩ := ht a (mem_insert_self ..) y (mem_insert_of_mem hy) (ha y hy)
        exact mem_image.mpr ⟨k,mem_range.mpr (lt_of_not_ge fun h =>
          he (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)),rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans (card_range M).le)
    have hr := card_filter_add_card_filter_not (s:=insert a U) (fun y => a+2*q*M ≤ y)
    have hu : farCount U q M ≤ ∑ x ∈ U, ((insert a U).filter fun y => x+2*q*M ≤ y).card :=
      sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (subset_insert ..))
    rw [farCount,sum_insert hno,card_insert_of_notMem hno]
    rw [card_insert_of_notMem hno] at hr
    rcases le_or_gt M U.card with h|h
    · rw [Nat.add_comm U.card 1,Nat.add_sub_assoc h]
      linarith only [hU,hu,hr,hnear,Nat.sub_add_cancel h]
    · rw [Nat.sub_eq_zero_of_le h]
      simp

theorem distant_upper_count (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (hq : q ∈ gapPrimes (gridRoot N) N) (hM : 1 ≤ M) :
    farCount (strikeOn (headRows N b) q) q M =
      ∑ k ∈ Icc M b, (upperLagStarts N b q k).card := by
  have hpos : 0 < 2*q := Nat.mul_pos (by norm_num) (mem_filter.mp hq).2.pos
  simp only [farCount,upperLagStarts,card_filter]
  rw [sum_comm (s:=Icc M b)]
  apply sum_congr rfl
  intro x hx
  rw [←card_filter,←card_filter]
  symm
  apply card_bij (fun k _ => x+2*q*k)
  · intro k hk
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    have hd := dvd_add (mem_filter.mp hx).2 (dvd_mul_of_dvd_left (dvd_mul_left q 2) k)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,hd⟩,
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_Icc.mp hk).1) _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel he)
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have hlt := lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos hpos hM)) he
  obtain ⟨k,hk,rfl,_⟩ := upper_lag_bounds hb h2 hs hq hx hy hlt
  have hmk := le_of_mul_le_mul_left (Nat.le_of_add_le_add_left he) hpos
  exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hmk,(mem_Icc.mp hk).2⟩,(mem_filter.mp hy).1⟩,rfl⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
