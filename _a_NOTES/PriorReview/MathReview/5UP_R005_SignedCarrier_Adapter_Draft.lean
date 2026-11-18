/-!
R005 additive, STAGED and NOT HOST COMPILED.
This is a stand-alone generic finite-set lemma; it deliberately does not
replace the native Goldbach or incidence declarations. Compile in the user's
pinned Mathlib/FiberSpace environment before claiming accepted status.
-/
import Mathlib

namespace FiveUP.R005Draft

variable {α : Type*} [DecidableEq α]

/-- The native redundancy uses truncated natural subtraction. -/
def incidence (s : Finset α) (h : α → ℕ) : ℕ :=
  ∑ x ∈ s, h x

def redundancy (s : Finset α) (h : α → ℕ) : ℕ :=
  ∑ x ∈ s, (h x - 1)

/-- Omitted physical rows with positive obstruction multiplicity
    have exactly zero signed incidence/redundancy contribution. -/
theorem positive_rows_cancel (s : Finset α) (h : α → ℕ)
    (hpos : ∀ x ∈ s, 0 < h x) :
    s.card + redundancy s h = incidence s h := by
  classical
  unfold redundancy incidence
  calc
    s.card + (∑ x ∈ s, (h x - 1)) =
        ∑ x ∈ s, (1 + (h x - 1)) := by
          simp [Finset.sum_add_distrib]
    _ = ∑ x ∈ s, h x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hh := hpos x hx
          omega

/-- A positive-row cancellation is a general Nat equation.  The
    specialized full physical frame / parity-clipped MUR version needs
    the actual native multiplicity and its zero-iff-prime theorem. -/
theorem positive_rows_cancel_eq (s : Finset α) (h : α → ℕ)
    (hpos : ∀ x ∈ s, 0 < h x) :
    s.card + redundancy s h = incidence s h :=
  positive_rows_cancel s h hpos

#print axioms FiveUP.R005Draft.positive_rows_cancel
#print axioms FiveUP.R005Draft.positive_rows_cancel_eq

end FiveUP.R005Draft
