import LagClipped

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Extremes are counted in physical order inside each fixed fibre. -/
def contactEnds (X : Finset ℕ) (M : ℕ) :=
  X.filter fun x => (X.filter (· < x)).card < M ∨ (X.filter (x < ·)).card < M

theorem final_hits_exact (X : Finset ℕ) (M : ℕ) :
    (X.filter fun x => (X.filter (x < ·)).card < M).card = min M X.card := by
  induction X using Finset.induction_on_min with
  | empty => simp
  | @insert a X ha ih =>
    have h : a ∉ X := fun hh => (lt_irrefl a) (ha a hh)
    have he : X.filter (a < ·) = X := filter_eq_self.mpr (fun x hx => ha x hx)
    have hf : X.filter (fun x => ((insert a X).filter (x < ·)).card < M) =
        X.filter fun x => (X.filter (x < ·)).card < M := by
      refine filter_congr fun x hx => ?_
      rw [filter_insert,ite_eq_right (not_lt.mpr (ha x hx).le)]
    rw [filter_insert,hf,filter_insert,ite_eq_right (lt_irrefl _),he,card_insert_of_notMem h]
    split
    · rename_i ht
      rw [card_insert_of_notMem (fun hc => h (mem_filter.mp hc).1),ih,
        min_eq_right ht.le,min_eq_right ht]
    · rename_i ht
      rw [ih,min_eq_left (le_of_not_gt ht),min_eq_left ((le_of_not_gt ht).trans (Nat.le_succ _))]

theorem contact_ends_exact (X : Finset ℕ) (M : ℕ) :
    (contactEnds X M).card = min (2*M) X.card := by
  have hr (x : ℕ) (hx : x ∈ X) :
      (X.filter (· < x)).card + (X.filter (x < ·)).card + 1 = X.card := by
    have he : (X.filter (· < x)) ∪ (X.filter (x < ·)) = X.erase x := by
      ext i
      simp only [mem_union,mem_erase,mem_filter,←and_or_left,←ne_iff_lt_or_gt]
      exact and_comm
    have hd : Disjoint (X.filter (· < x)) (X.filter (x < ·)) :=
      disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le
    rw [←card_union_of_disjoint hd,he,card_erase_add_one hx]
  rcases le_total X.card (2*M) with h|h
  · rw [min_eq_right h,contactEnds,filter_eq_self.mpr]
    intro x hx
    by_contra! hh
    linarith only [hr x hx,h,hh.1,hh.2]
  have hd : Disjoint (X.filter fun x => (X.filter (· < x)).card < M)
      (X.filter fun x => (X.filter (x < ·)).card < M) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    linarith only [hr x ha,h,hb,(mem_filter.mp hy).2]
  rw [contactEnds,filter_or,card_union_of_disjoint hd,first_hits_exact,final_hits_exact,
    min_eq_left (by linarith : M ≤ X.card),min_eq_left h,two_mul]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
