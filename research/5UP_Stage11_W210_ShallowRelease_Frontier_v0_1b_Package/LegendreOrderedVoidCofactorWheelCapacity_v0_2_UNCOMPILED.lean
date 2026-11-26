module

public import LegendreClosure.LegendreSingleSquareShellCapstone

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.LegendreOrderedVoidCofactorWheelCapacity

open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
open scoped BigOperators

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-
  Stage-11 research v0.2: relaxed wheel admissibility.
  Since every BP2 cofactor is prime r > S, every prime divisor of its
  external wheel may be <= S (the v0.1 assumption <= z was unnecessary).
  This file is a candidate; compile against the live Lean 4.36 project.
-/

/-- A cofactor-only upper screen, with no primality predicate on `r`.
    Every actual upper owner `q` has reciprocal prime cofactor `r > S`.
    The external wheel is restricted to prime factors at most `S`. -/
noncomputable def cofactorWheelCandidates (W S A B q : ℕ) : Finset ℕ :=
  (Finset.Icc (S + 1) B).filter
    (fun r => A ≤ q * r ∧ q * r ≤ B ∧ Nat.Coprime r W)

/-- The full `BP₂` q-owner fiber injects into its cofactor-wheel candidates.
    This is a noncircular capacity bound: candidates need not be prime. -/
theorem ownerFiber_card_le_cofactorWheelCandidates
    {W_s z S A B W : ℕ} {T : Finset ℕ} {q : ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z + 1) ^ 3)
    (hzS : z ≤ S)
    (hT : T ⊆ bp1RoughSurvivors W_s z A B)
    (hq : q ∈ bp2Primes z S)
    (hWheel : ∀ p, Nat.Prime p → p ∣ W → p ≤ S) :
    (bp2OwnerFiberOnSubset T q).card ≤
      (cofactorWheelCandidates W S A B q).card := by
  classical
  have hsource :=
    (subset_bp2_zero_self_overlap_and_exact_owner_witness
      hshell hCube hT (A_lh := 1) le_rfl).1
  have hinj : Set.InjOn (fun n : ℕ => n / q)
      (↑(bp2OwnerFiberOnSubset T q) : Set ℕ) := by
    intro n hn m hm heq
    have hqn : q ∣ n := (Finset.mem_filter.mp hn).2
    have hqm : q ∣ m := (Finset.mem_filter.mp hm).2
    calc
      n = q * (n / q) := (Nat.mul_div_cancel' hqn).symm
      _ = q * (m / q) := by rw [heq]
      _ = m := Nat.mul_div_cancel' hqm
  have hsub : (bp2OwnerFiberOnSubset T q).image (fun n : ℕ => n / q) ⊆
      cofactorWheelCandidates W S A B q := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hnT, hqn⟩ := Finset.mem_filter.mp hn
    have hnrough : n ∈ bp1RoughSurvivors W_s z A B := hT hnT
    have hnAB : A ≤ n ∧ n ≤ B :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hnrough).1)
    have hnclosed : n ∈ bp2ClosedOnSubset T z S :=
      Finset.mem_filter.mpr ⟨hnT, q, hq, hqn⟩
    obtain ⟨_, howner, hS, hrprime, _, _⟩ := hsource n hnclosed
    have hqeq : n.minFac = q := (howner q hq hqn).symm
    have hSr : S < n / q := by simpa [hqeq] using hS
    have hrpr : Nat.Prime (n / q) := by simpa [hqeq] using hrprime
    have hrW : Nat.Coprime (n / q) W := by
      apply hrpr.coprime_iff_not_dvd.mpr
      intro hdiv
      have hle := hWheel (n / q) hrpr hdiv
      linarith
    have hprod : q * (n / q) = n := Nat.mul_div_cancel' hqn
    unfold cofactorWheelCandidates
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, ?_⟩, ?_, ?_, hrW⟩
    · exact le_trans (Nat.div_le_self n q) hnAB.2
    · simpa [hprod] using hnAB.1
    · simpa [hprod] using hnAB.2
  calc
    (bp2OwnerFiberOnSubset T q).card =
        ((bp2OwnerFiberOnSubset T q).image (fun n : ℕ => n / q)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (cofactorWheelCandidates W S A B q).card := Finset.card_le_card hsub

/-- All `BP₂` owner fibers are bounded by a cofactor-only finite sum. -/
theorem ownerTotal_le_cofactorWheelBudget
    {W_s z S A B W : ℕ} {T : Finset ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z + 1) ^ 3)
    (hzS : z ≤ S)
    (hT : T ⊆ bp1RoughSurvivors W_s z A B)
    (hWheel : ∀ p, Nat.Prime p → p ∣ W → p ≤ S) :
    (∑ q ∈ bp2Primes z S, (bp2OwnerFiberOnSubset T q).card) ≤
      ∑ q ∈ bp2Primes z S, (cofactorWheelCandidates W S A B q).card := by
  apply Finset.sum_le_sum
  intro q hq
  exact ownerFiber_card_le_cofactorWheelCandidates
    hshell hCube hzS hT hq hWheel

/-- Strict noncircular cofactor capacity on any BP₁ subset yields a prime. -/
theorem prime_in_subset_of_cofactorWheelBudget_lt
    {W_s z S A B W : ℕ} {T : Finset ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z + 1) ^ 3)
    (hzS : z ≤ S)
    (hT : T ⊆ bp1RoughSurvivors W_s z A B)
    (hWheel : ∀ p, Nat.Prime p → p ∣ W → p ≤ S)
    (hMargin :
      (∑ q ∈ bp2Primes z S,
        (cofactorWheelCandidates W S A B q).card) < T.card) :
    ∃ n ∈ T, Nat.Prime n := by
  apply prime_in_subset_of_owner_budget_lt hshell hCube hT
  exact lt_of_le_of_lt
    (ownerTotal_le_cofactorWheelBudget hshell hCube hzS hT hWheel) hMargin

/-- A stage releases exactly its unused cofactor capacity in the integer margin.
    `r` is the previous open-Void count, `d` the newly closed owner slots,
    `u` that owner's prospective cap, and `t` the later-owner cap. -/
theorem signedVoidMargin_release_exact
    {r d u t : ℕ} (hdr : d ≤ r) :
    ((r - d : ℕ) : ℤ) - (t : ℤ) =
      ((r : ℤ) - ((t + u : ℕ) : ℤ)) + ((u : ℤ) - (d : ℤ)) := by
  rw [Nat.cast_sub hdr, Nat.cast_add]
  ring

/-- If the owner's cap covers all new closures, the prospective prime lower
    margin cannot decrease when this owner stage is resolved. -/
theorem signedVoidMargin_monotone
    {r d u t : ℕ} (hdr : d ≤ r) (hdu : d ≤ u) :
    (r : ℤ) - ((t + u : ℕ) : ℤ) ≤ ((r - d : ℕ) : ℤ) - (t : ℤ) := by
  rw [signedVoidMargin_release_exact hdr]
  have hduZ : (d : ℤ) ≤ (u : ℤ) := by exact_mod_cast hdu
  linarith

end ExactFlickerTheorem.LegendreClosure.LegendreOrderedVoidCofactorWheelCapacity
