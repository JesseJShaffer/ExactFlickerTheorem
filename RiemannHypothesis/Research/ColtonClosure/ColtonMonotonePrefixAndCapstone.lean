module

public import RiemannHypothesis.Research.ColtonClosure.ColtonZeroGapTailOneMillion
public import RiemannHypothesis.Research.ColtonClosure.ColtonFinitePrefix

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

/-- OEIS 111291. Both branches are closed certificates. -/
theorem colton_conjecture_unconditional :
    ∀ n : ℕ, Nat.primeCounting n ≤ 2 * countRefactorableNat n := by
  intro n
  rcases lt_or_ge n 1000000 with h|h
  · exact colton_prefix_1053070 n (by linarith)
  · exact colton_unconditional_tail_from_one_million n h

theorem colton_divisor_form (n : ℕ) :
    Nat.primeCounting n ≤ 2 * ((Icc 1 n).filter fun k => 1 ≤ k ∧ k.divisors.card ∣ k).card := by
  rw [← count_refactorable_read]; exact colton_conjecture_unconditional n

/-- At any admissible anchor the same statement can be read directly on the
coprime slots above u, together with the prefix at u. -/
theorem colton_anchor_form (u n : ℕ) (he : 1027 ≤ u) (hl : u ≤ n) (hu : n ≤ u*u) :
    ((Icc (u+1) n).filter fun p =>
       Nat.Coprime p (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat u)).card +
      u.primeCounting ≤ 2 * countRefactorableNat n := by
  rw [prefix_signature_count u n he hl hu]
  exact colton_conjecture_unconditional n

end
end
end ExactFlickerTheorem.Research.PegBoard
