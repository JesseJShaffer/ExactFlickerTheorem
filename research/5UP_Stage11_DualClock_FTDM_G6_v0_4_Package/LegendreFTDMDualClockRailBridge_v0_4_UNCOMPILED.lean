module

public import LegendreClosure.LegendreSingleSquareShellCapstone

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.FTDMDualClockRailBridge

open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
open scoped BigOperators

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-!
  Stage 11 additive proof interface, v0.4.

  This file intentionally ONLY proves the rail projection of the existing
  Stage 11 #128 exact owner partition and the per-target upper-budget
  consequence. It does not introduce a hypothesis claiming that a positive
  rail exists for every shell, and is NOT an unconditional Legendre proof.

  The generalized analytic cofactor CRT upper bound U_W(q,J,a), its ghost
  LPF partition, and universal positivity must be proved in their own homes.

  THIS CANDIDATE HAS NOT BEEN COMPILED against the user's Lake environment.
-/

/-- Physical Mod-12 rail restriction of the actual cube-root rough carrier. -/
noncomputable def railRough
    (W_s z₃ A B a : ℕ) : Finset ℕ :=
  (bp1RoughSurvivors W_s z₃ A B).filter (fun n => n % 12 = a)

/-- Source-exact attachment to Stage 11 BP1. -/
theorem railRough_subset {W_s z₃ A B a : ℕ} :
    railRough W_s z₃ A B a ⊆ bp1RoughSurvivors W_s z₃ A B := by
  intro n hn
  exact (Finset.mem_filter.mp hn).1

/-- Exact FTDM zero-hit cardinality on a physical rail, by source #128. -/
theorem rail_exact_prime_and_owner_card
    {W_s z₃ S A B a : ℕ}
    (hshell : SingleSquareShell S A B)
    (hCube : B < (z₃ + 1) ^ 3) :
    (railRough W_s z₃ A B a).card =
      (primesOnSubset (railRough W_s z₃ A B a)).card +
        ∑ q ∈ bp2Primes z₃ S,
          (bp2OwnerFiberOnSubset (railRough W_s z₃ A B a) q).card := by
  have hT := railRough_subset (W_s := W_s) (z₃ := z₃)
      (A := A) (B := B) (a := a)
  calc
    (railRough W_s z₃ A B a).card =
        (primesOnSubset (railRough W_s z₃ A B a)).card +
          (bp2ClosedOnSubset (railRough W_s z₃ A B a) z₃ S).card :=
            subset_single_square_shell_exact_partition hshell hCube hT
    _ = (primesOnSubset (railRough W_s z₃ A B a)).card +
        ∑ q ∈ bp2Primes z₃ S,
          (bp2OwnerFiberOnSubset (railRough W_s z₃ A B a) q).card := by
      rw [subset_bp2_card_eq_sum_owner_fibers hshell hCube hT]

/-- A genuinely per-cell, per-rail, SOURCE-DERIVED capacity upper bound
    certifies a prime if its sum is strictly below the rail's rough count.
    The budget U is not assumed to be uniformly winning: that is the open G6
    producer, not a Lean implementation detail. -/
theorem rail_prime_of_owner_upper_budget_lt
    {W_s z₃ S A B a : ℕ} (U : ℕ → ℕ)
    (hshell : SingleSquareShell S A B)
    (hCube : B < (z₃ + 1) ^ 3)
    (hOwnerCap : ∀ q ∈ bp2Primes z₃ S,
      (bp2OwnerFiberOnSubset (railRough W_s z₃ A B a) q).card ≤ U q)
    (hStrict : (∑ q ∈ bp2Primes z₃ S, U q) <
      (railRough W_s z₃ A B a).card) :
    ∃ n ∈ bp1RoughSurvivors W_s z₃ A B,
      n % 12 = a ∧ Nat.Prime n := by
  have hT := railRough_subset (W_s := W_s) (z₃ := z₃)
      (A := A) (B := B) (a := a)
  have hCap :
      (∑ q ∈ bp2Primes z₃ S,
          (bp2OwnerFiberOnSubset (railRough W_s z₃ A B a) q).card) ≤
        ∑ q ∈ bp2Primes z₃ S, U q := by
    apply Finset.sum_le_sum
    intro q hq
    exact hOwnerCap q hq
  obtain ⟨n, hnT, hnPrime⟩ :=
    prime_in_subset_of_owner_budget_lt hshell hCube hT
      (lt_of_le_of_lt hCap hStrict)
  have hmem := (Finset.mem_filter.mp hnT)
  exact ⟨n, hmem.1, hmem.2, hnPrime⟩

end ExactFlickerTheorem.LegendreClosure.FTDMDualClockRailBridge
