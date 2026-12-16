import WindowColumns
import WindowGeometry
import TierShell
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N c x : ℕ} {S : Finset ℕ} {α : Type} [DecidableEq α]

theorem add_mark_bits (A : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ A, f x % 2 = g x % 2) :
    (∑ x ∈ A, f x) % 2 = (∑ x ∈ A, g x) % 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_insert hx,sum_insert hx,Nat.add_mod,Nat.add_mod (g x),
      h x (mem_insert_self ..),ih fun y hy => h y (mem_insert_of_mem hy)]

/-- The parity test uses only short columns up to c on a clear set. -/
theorem clear_column_read (hc : 1 ≤ c) (ht : c ≤ N)
    (hs : S ⊆ tierCarrier N 2) (ha : ∀ x ∈ S, x ∉ outerAddresses N c) :
    columnMass N c S % 2 = (S.filter Nat.Prime).card % 2 := by
  have hi : S ⊆ shellSet N := fun _ h => (mem_filter.mp (mem_sdiff.mp (hs h)).1).1
  rw [column_mass_rows hi]
  have hm := add_mark_bits S (fun x => (windowDigits N c x).card)
    (fun x => if Nat.Prime x then 1 else 0) (by
      intro x hx
      rw [window_digit_parity hc ht (hs hx) (ha x hx)]
      split <;> rfl)
  simpa only [sum_boole,Nat.cast_id] using hm

def cellRows (N : ℕ) (label : ℕ → α) (a : α) :=
  (tierCarrier N 2).filter fun x => label x = a

def clearLabels (N c : ℕ) (label : ℕ → α) :=
  (tierCarrier N 2).image label \ (outerAddresses N c).image label

/-- Each lit cell contributes once. A possible return erases the entire cell. -/
def clearReading (N c : ℕ) (label : ℕ → α) :=
  ∑ a ∈ clearLabels N c label, columnMass N c (cellRows N label a) % 2

theorem clear_reading_floor (hc : 1 ≤ c) (ht : c ≤ N) (label : ℕ → α) :
    clearReading N c label ≤ ((shellSet N).filter Nat.Prime).card := by
  let f : ℕ → ℕ := fun x => if x.Prime then 1 else 0
  have hs : tierCarrier N 2 ⊆ shellSet N :=
    fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).1
  calc
    _ ≤ ∑ a ∈ clearLabels N c label, ∑ x ∈ cellRows N label a, f x := by
      apply sum_le_sum
      intro a ha
      have hv : ∀ x ∈ cellRows N label a, x ∉ outerAddresses N c := by
        intro x hx h
        exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨x,h,(mem_filter.mp hx).2⟩)
      rw [clear_column_read (S:=cellRows N label a) hc ht (filter_subset ..) hv]
      simp only [f,sum_boole,Nat.cast_id]
      exact Nat.mod_le _ _
    _ ≤ ∑ a ∈ (tierCarrier N 2).image label, ∑ x ∈ cellRows N label a, f x :=
      sum_le_sum_of_subset sdiff_subset
    _ = ∑ x ∈ tierCarrier N 2, f x :=
      sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) f
    _ ≤ ∑ x ∈ shellSet N, f x := sum_le_sum_of_subset hs
    _ = _ := by simp [f]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
