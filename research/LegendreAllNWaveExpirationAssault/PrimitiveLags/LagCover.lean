import DilatedSheet
import RepeatedLag

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N p L : ℕ} {v w : ℕ × ℕ}

def arcBucket (N p L : ℕ) (v : ℕ × ℕ) := lagPlace N v / (p*L)

def lagEnds (N p L : ℕ) := (dilatedSheet N p).filter fun v =>
  ∀ w ∈ dilatedSheet N p, arcBucket N p L v = arcBucket N p L w → w.1 ≤ v.1

theorem lag_end_count (hp : 4 ≤ p) (N L : ℕ) :
    (lagEnds N p L).card ≤ N/(p*L)+1 := by
  apply le_trans _ (card_range (N/(p*L)+1)).le
  refine card_le_card_of_injOn (arcBucket N p L) ?_ ?_
  · exact fun _ h => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (lag_place_le (mem_filter.mp h).1)))
  intro v hv w hw he
  obtain ⟨h1,h2⟩ := mem_filter.mp hv
  obtain ⟨h3,h4⟩ := mem_filter.mp hw
  exact dilated_injective hp h1 h3 (le_antisymm (h4 v h1 he.symm) (h2 w h3 he))

theorem lag_in_bucket (hp : 4 ≤ p) (hL : 0 < L)
    (hv : v ∈ dilatedSheet N p) (hw : w ∈ dilatedSheet N p)
    (he : arcBucket N p L v = arcBucket N p L w) (ha : v.1 < w.1) :
    ∃ i < L, ∃ j < L, v ∈ lagOrigins N p i j := by
  have hb := dilated_turn hv hw hp ha.le
  have hvp := (dilated_read hv).2.2.2.2
  have hwp := (dilated_read hw).2.2.2.2
  obtain ⟨i,hi⟩ := Nat.dvd_sub hwp.1 hvp.1
  obtain ⟨j,hj⟩ := Nat.dvd_sub hvp.2 hwp.2
  have h1 : v.1+p*i=w.1 := by rw [←hi,Nat.add_sub_of_le ha.le]
  have h2 : w.2+p*j=v.2 := by rw [←hj,Nat.add_sub_of_le hb]
  have hi0 : 0 < i := Nat.pos_of_mul_pos_left (hi ▸ Nat.sub_pos_of_lt ha : 0 < p*i)
  have h0 : 0 < p := by linarith
  have hh := Nat.lt_mul_div_succ (lagPlace N w) (Nat.mul_pos h0 hL)
  unfold arcBucket at he
  rw [←he,mul_add,mul_one,←lag_place_shift hv hw h1 h2] at hh
  have ht : p*(i+j) < p*L := by
    linarith only [hh,Nat.mul_div_le (lagPlace N v) (p*L)]
  have h := Nat.lt_of_mul_lt_mul_left ht
  exact ⟨i,by linarith,j,by linarith,mem_filter.mpr ⟨hv,hi0,w,hw,h1,h2⟩⟩

theorem lag_sheet_price (hp : 4 ≤ p) (hL : 0 < L) (N : ℕ) :
    (dilatedSheet N p).card ≤ N/(p*L)+1 + L*L*(2*N/(p*p)+1) := by
  let A := range L ×ˢ range L
  let T := fun v : ℕ × ℕ => lagOrigins N p v.1 v.2
  have hs : dilatedSheet N p ⊆ lagEnds N p L ∪ A.biUnion T := by
    intro v hv
    rw [mem_union]
    by_cases he : v ∈ lagEnds N p L
    · exact Or.inl he
    simp only [lagEnds,mem_filter,hv,true_and] at he
    push Not at he
    obtain ⟨w,hw,hb,ha⟩ := he
    obtain ⟨i,hi,j,hj,h⟩ := lag_in_bucket hp hL hv hw hb ha
    exact Or.inr (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,h⟩)
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add
    (lag_end_count hp N L) (card_biUnion_le.trans ?_)))
  have h := sum_le_sum (s:=A) (f:=fun v => (T v).card)
    (g:=fun _ => 2*N/(p*p)+1) fun v _ => lag_repeat_card hp N v.1 v.2
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,A,card_product,card_range] using h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
