import PeriodLadder
import PeriodResponse
import PeriodColumns
import FoldRays
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {N x : ℕ} {A B : Finset ℕ} {f g : ℕ → ℕ}

/-- The leftmost coefficient is one, even if many later coefficients cancel. -/
theorem shift_pivot {l : List ℕ} (hp : ∀ a ∈ l, 0 < a)
    (h : ∀ y, x < y → f y % 2 = g y % 2)
    (he : shiftRead l f x % 2 = shiftRead l g x % 2) : f x % 2 = g x % 2 := by
  induction l with
  | nil => exact he
  | cons a l ih =>
    have ha := hp a (List.mem_cons_self ..)
    have hs := shift_local (l:=l) (x:=x+a)
      (fun y hl _ => h y ((Nat.lt_add_of_pos_right ha).trans_le hl))
    rw [shiftRead,shiftRead] at he
    exact ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
      (Nat.ModEq.add_right_cancel hs he)

theorem project_injective (ha : A ⊆ shiftStarts N) (hb : B ⊆ shiftStarts N)
    (he : projectSlots N A = projectSlots N B) : A = B := by
  by_contra h
  have hs : (symmDiff A B).Nonempty := by
    by_contra hn
    apply h
    ext y
    constructor
    · exact fun hy => Classical.byContradiction fun hg => hn ⟨y,mem_symmDiff.mpr (Or.inl ⟨hy,hg⟩)⟩
    exact fun hy => Classical.byContradiction fun hg => hn ⟨y,mem_symmDiff.mpr (Or.inr ⟨hy,hg⟩)⟩
  let x := (symmDiff A B).max' hs
  have hm := mem_symmDiff.mp (max'_mem _ hs)
  have hx : x ∈ shiftStarts N := hm.elim (fun u => ha u.1) (fun u => hb u.1)
  have hxy (y : ℕ) (hl : x < y) : y ∈ A ↔ y ∈ B := by
    have hn : y ∉ symmDiff A B := fun hy => hl.not_ge (le_max' _ _ hy)
    rw [mem_symmDiff] at hn
    tauto
  let a : ℕ → ℕ := fun y => if y ∈ A then 1 else 0
  let b : ℕ → ℕ := fun y => if y ∈ B then 1 else 0
  have he' : x ∈ projectSlots N A ↔ x ∈ projectSlots N B := by rw [he]
  change x ∈ readWord N a ↔ x ∈ readWord N b at he'
  simp only [readWord,mem_filter,hx,true_and] at he'
  have hv : shiftRead (periodLags N) a x % 2 = shiftRead (periodLags N) b x % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (shiftRead (periodLags N) a x) with h1|h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (shiftRead (periodLags N) b x) with h2|h2 <;>
        simp_all only [Nat.zero_ne_one,iff_false,not_true_eq_false,iff_true]
  have heq := shift_pivot (fun _ hh => Nat.zero_lt_of_lt (lag_band.mp hh).1)
    (fun y hy => by simp only [a,b,hxy y hy]) hv
  change x ∈ A ∧ x ∉ B ∨ x ∈ B ∧ x ∉ A at hm
  rcases hm with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [a,b,h1,h2] at heq

/-- All binary output words are attainable with the suffix held at zero. -/
theorem project_full_rank (N : ℕ) :
    ((shiftStarts N).powerset.image (projectSlots N)) = (shiftStarts N).powerset := by
  apply eq_of_subset_of_card_le
  · intro X hX
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hX
    exact mem_powerset.mpr (filter_subset ..)
  exact (card_image_of_injOn (fun _ ha _ hb he =>
    project_injective (mem_powerset.mp ha) (mem_powerset.mp hb) he)).ge

/-- The number of possible exception responses is strictly smaller than
the number of outputs. The location of the actual upper word remains open. -/
theorem projection_deficit (hn : 30 ≤ N) :
    ((smallKernelRows N).powerset.image (projectSlots N)).card <
      ((shiftStarts N).powerset.image (projectSlots N)).card := by
  rw [project_full_rank]
  refine card_image_le.trans_lt ?_
  rw [card_powerset,card_powerset]
  apply Nat.pow_lt_pow_right (by norm_num)
  have hs : (smallRays N).card ≤ gridRoot N :=
    (card_le_card (filter_subset ..)).trans (by simp)
  exact kernel_ray_injection.trans_lt (hs.trans_lt (shift_surplus hn))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
