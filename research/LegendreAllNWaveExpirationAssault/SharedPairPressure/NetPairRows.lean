import PairExposure
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def positiveHits (A : Finset ℕ) (f : ℕ → ℤ) (p : ℕ) := (strikeOn A p).filter (0 < f ·)

/-- Take the first net many positive addresses in physical order. -/
def netRows (A : Finset ℕ) (f : ℕ → ℤ) (p : ℕ) :=
  (((positiveHits A f p).sort (· ≤ ·)).take (netSlots A f p)).toFinset

def ownedPairs (A S : Finset ℕ) (f : ℕ → ℤ) (p : ℕ) :=
  (netRows A f p).offDiag.filter (fun xy =>
    ∀ q ∈ S, q ∣ xy.1 → q ∣ xy.2 → q ≤ p)

def ownedExposure (A S : Finset ℕ) (f : ℕ → ℤ) :=
  ∑ p ∈ S, p * (ownedPairs A S f p).card

variable {A S : Finset ℕ} {f : ℕ → ℤ} {x p q : ℕ}

theorem net_row_mem (h : x ∈ netRows A f p) : x ∈ A ∧ p ∣ x ∧ 0 < f x := by
  have hx := List.mem_of_mem_take (List.mem_toFinset.mp h)
  have hi := mem_filter.mp (mem_sort _ |>.mp hx)
  exact ⟨(mem_filter.mp hi.1).1,(mem_filter.mp hi.1).2,hi.2⟩

theorem net_row_count (A : Finset ℕ) (p : ℕ) (hf : ∀ x, f x ≤ 1) :
    (netRows A f p).card = netSlots A f p := by
  have he : netSlots A f p ≤ (positiveHits A f p).card := by
    apply Int.toNat_le.mpr
    have h : ∑ x ∈ strikeOn A p, f x ≤
        ∑ x ∈ strikeOn A p, if 0 < f x then (1:ℤ) else 0 := by
      apply sum_le_sum
      intro x _
      split
      · exact hf x
      exact le_of_not_gt (by assumption)
    rw [sum_boole] at h
    exact h
  rw [netRows,List.toFinset_card_of_nodup (List.Nodup.sublist (List.take_sublist ..)
    (sort_nodup ..)),List.length_take,length_sort,min_eq_left he]

theorem pair_rows_disjoint (A : Finset ℕ) (f : ℕ → ℤ) (hp : p ∈ S) (hq : q ∈ S)
    (hne : p ≠ q) : Disjoint (ownedPairs A S f p) (ownedPairs A S f q) := by
  refine disjoint_left.mpr fun xy hx hy => ?_
  obtain ⟨hp',h1⟩ := mem_filter.mp hx
  obtain ⟨hq',h2⟩ := mem_filter.mp hy
  obtain ⟨a,b,_⟩ := mem_offDiag.mp hp'
  obtain ⟨c,d,_⟩ := mem_offDiag.mp hq'
  exact hne (le_antisymm (h2 p hp (net_row_mem a).2.1 (net_row_mem b).2.1)
    (h1 q hq (net_row_mem c).2.1 (net_row_mem d).2.1))

theorem owned_le_full (A S : Finset ℕ) (hf : ∀ x, f x ≤ 1) :
    ownedExposure A S f ≤ pairExposure A S f := by
  apply sum_le_sum
  intro p _
  apply Nat.mul_le_mul_left
  have h := card_le_card (show ownedPairs A S f p ⊆ (netRows A f p).offDiag from filter_subset ..)
  rwa [offDiag_card,net_row_count A p hf,←Nat.mul_sub_one] at h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
