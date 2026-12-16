import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
import WindowRead

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

/-- Integer sum over the subset shifts of a finite sequence of displacements.
Only the final parity matters. Multiplicities of boundary coincidences are retained. -/
def shiftRead : List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | [], f, x => f x
  | a::l, f, x => shiftRead l f x + shiftRead l f (x+a)

variable {l : List ℕ} {f g : ℕ → ℕ} {x m : ℕ}

theorem shift_add (l : List ℕ) (f g : ℕ → ℕ) (x : ℕ) :
    shiftRead l (fun t => f t + g t) x = shiftRead l f x + shiftRead l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [shiftRead,shiftRead,shiftRead,ih,ih,add_add_add_comm]

theorem shift_sum {α : Type} (l : List ℕ) (A : Finset α) (f : α → ℕ → ℕ) (x : ℕ) :
    shiftRead l (fun t => ∑ i ∈ A, f i t) x = ∑ i ∈ A, shiftRead l (f i) x := by
  induction l generalizing x with
  | nil => simp only [shiftRead]
  | cons a l ih => simp only [shiftRead,ih,sum_add_distrib]

theorem shift_local (h : ∀ y, x ≤ y → y ≤ x+l.sum → f y % 2 = g y % 2) :
    shiftRead l f x % 2 = shiftRead l g x % 2 := by
  induction l generalizing x with
  | nil => exact h x le_rfl (by simp)
  | cons a l ih =>
    rw [List.sum_cons] at h
    rw [shiftRead,shiftRead,Nat.add_mod,Nat.add_mod (shiftRead l g x),
      ih (x:=x) (fun y hl hu => h y hl (by linarith)),
      ih (x:=x+a) (fun y hl hu => h y (by linarith) (by linarith))]

theorem shift_periodic (h : ∀ i, f (i+m) = f i) (l : List ℕ) (x : ℕ) :
    shiftRead l f (x+m) = shiftRead l f x := by
  induction l generalizing x with
  | nil => exact h x
  | cons a l ih => rw [shiftRead,shiftRead,ih,add_right_comm x m a,ih]

theorem shift_even (h : ∀ i, f (i+m) = f i)
    (hm : ∃ a ∈ l, m ∣ a) (x : ℕ) : shiftRead l f x % 2 = 0 := by
  induction l generalizing x with
  | nil => simp at hm
  | cons a l ih =>
    obtain ⟨b,hb,hd⟩ := hm
    rw [shiftRead]
    rcases List.mem_cons.mp hb with rfl|ht
    · obtain ⟨k,rfl⟩ := hd
      rw [mul_comm m k,periodic_add_mul _ m (shift_periodic h l),←two_mul,
        Nat.mul_mod_right]
    rw [Nat.add_mod,ih ⟨b,ht,hd⟩,ih ⟨b,ht,hd⟩]

theorem shift_columns {α : Type} [DecidableEq α] (l : List ℕ) (A : Finset α) (f g : α → ℕ → ℕ)
    (x : ℕ) (h : ∀ i ∈ A, shiftRead l (f i) x % 2 = shiftRead l (g i) x % 2) :
    shiftRead l (fun t => ∑ i ∈ A, f i t) x % 2 =
    shiftRead l (fun t => ∑ i ∈ A, g i t) x % 2 := by
  rw [shift_sum,shift_sum]
  exact add_mark_bits _ _ _ h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
