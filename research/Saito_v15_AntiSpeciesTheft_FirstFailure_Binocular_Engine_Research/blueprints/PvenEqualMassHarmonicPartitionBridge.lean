import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Saito.Run31.Pven

inductive Species where
  | p2 | pPven | pp | evenComp | pvenComp
  deriving DecidableEq

def primePower (d : ℕ) : Prop := ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ d = p^e

noncomputable def classify (d : ℕ) : Species := by
  classical
  exact if d = 2 then .p2 else if d.Prime then .pPven else
    if primePower d then .pp else if 2 ∣ d then .evenComp else .pvenComp

theorem partition_unique {N d : ℕ} (_hlo : 2 ≤ d) (_hhi : d ≤ N) :
    ∃! s : Species, classify d = s := by
  exact ⟨classify d, rfl, fun _ h => h.symm⟩

theorem species_disjoint {d : ℕ} {a b : Species} (h : a ≠ b) :
    ¬ (classify d = a ∧ classify d = b) := by
  rintro ⟨ha,hb⟩
  exact h (ha.symm.trans hb)

def portion {ι : Type*} [DecidableEq ι] (assign : ℕ → ι) (a : ι)
    (charge : ℕ → ℚ) (d : ℕ) : ℚ := if assign d = a then charge d else 0

theorem split_bands {ι : Type*} [DecidableEq ι] (labels : Finset ι) (ds : Finset ℕ)
    (assign : ℕ → ι) (charge : ℕ → ℚ) (cover : ∀ d ∈ ds, assign d ∈ labels) :
    (∑ a ∈ labels, ∑ d ∈ ds, portion assign a charge d) = ∑ d ∈ ds, charge d := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp [portion, cover d hd]

def five : Finset Species := {.p2,.pPven,.pp,.evenComp,.pvenComp}

theorem five_cover (d : ℕ) : classify d ∈ five := by
  cases h : classify d <;> simp [five]

theorem five_charges (ds : Finset ℕ) (g : ℕ → ℚ) :
    (∑ s ∈ five, ∑ d ∈ ds, portion classify s g d) = ∑ d ∈ ds, g d :=
  split_bands five ds classify g (fun d _ => five_cover d)

end Saito.Run31.Pven
