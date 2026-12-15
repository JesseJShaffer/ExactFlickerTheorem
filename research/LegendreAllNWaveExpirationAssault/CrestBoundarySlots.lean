import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def boundarySlots (B L p x : ℕ) :=
  (range L).filter fun s => B*((x+s)%p) < p ∨ B*p < B*((x+s)%p)+p

theorem same_shift_slot {L p x s t : ℕ} (hl : L ≤ p) (hs : s ∈ range L)
    (ht : t ∈ range L) (he : (x+s)%p=(x+t)%p) : s=t := by
  have hh : s%p=t%p := Nat.ModEq.add_left_cancel' x he
  rwa [Nat.mod_eq_of_lt ((mem_range.mp hs).trans_le hl),
    Nat.mod_eq_of_lt ((mem_range.mp ht).trans_le hl)] at hh

theorem boundary_slot_count {B L p : ℕ} (x : ℕ)
    (hb : 0 < B) (hl : L ≤ p) (hp : 0 < p) :
    (boundarySlots B L p x).card ≤ 2*(p/B+1) := by
  let A := (range L).filter fun s => B*((x+s)%p) < p
  let C := (range L).filter fun s => B*p < B*((x+s)%p)+p
  have he : boundarySlots B L p x = A ∪ C := by
    ext s
    simp only [boundarySlots,A,C,mem_filter,mem_union,and_or_left]
  rw [he,two_mul]
  apply (card_union_le A C).trans
  have hs (i : ℕ) (hi : B*i < p) : i ∈ range (p/B+1) := by
    rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hb,mul_comm]
    exact hi.le
  have hA : A.card ≤ (range (p/B+1)).card := by
    refine card_le_card_of_injOn (fun s => (x+s)%p) (fun _ h => hs _ (mem_filter.mp h).2) ?_
    exact fun _ h _ g => same_shift_slot hl (mem_filter.mp h).1 (mem_filter.mp g).1
  have hC : C.card ≤ (range (p/B+1)).card := by
    refine card_le_card_of_injOn (fun s => p-(x+s)%p) (fun s h => hs (p-(x+s)%p) ?_) ?_
    · have h0 := (mem_filter.mp h).2
      rw [Nat.mul_sub]
      exact (Nat.sub_lt_iff_lt_add (Nat.mul_le_mul_left B (Nat.mod_lt _ hp).le)).mpr
        (by rw [add_comm]; exact h0)
    intro s h t g hh
    apply same_shift_slot hl (mem_filter.mp h).1 (mem_filter.mp g).1
    have hh' := congrArg (fun u => p-u) hh
    simpa only [Nat.sub_sub_self (Nat.mod_lt _ hp).le] using hh'
  rw [card_range] at hA hC
  exact Nat.add_le_add hA hC

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
