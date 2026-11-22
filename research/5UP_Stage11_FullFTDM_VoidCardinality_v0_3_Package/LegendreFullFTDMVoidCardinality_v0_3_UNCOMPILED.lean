module

public import LegendreClosure.LegendreSingleSquareShellCapstone

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.LegendreFullFTDMVoidCardinality

open scoped BigOperators
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
open ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-!
  Stage 11 research bridge v0.3 — UNCOMPILED.
  Exact prime cardinality as the zero-hit band of the full Stage-11 FTDM
  source bank on any cube-root-rough physical cell, without direct filtering
  of the cofactor candidates by primality.

  Sources:
  #125 KorialFTDMFilterBank.wOrthZ, channelHitCount
  #128 subset_single_square_shell_exact_partition,
       subset_bp2_card_eq_sum_owner_fibers.

  This file states/proves identities using existing #128 theorems.
  It does NOT claim universal G6 positivity or Lean compiler acceptance.
-/

/-- The full FTDM higher-owner strike sum on an arbitrary physical cell. -/
noncomputable def fullFTDMHitSum (T : Finset ℕ) (z S : ℕ) : ℕ :=
  ∑ q ∈ bp2Primes z S, channelHitCount T q

/-- The centered FTDM channel reconstructs its raw divisibility pulse. -/
theorem wOrthZ_plus_one_eq_scaled_hit (q n : ℕ) :
    wOrthZ q n + 1 =
      (q : ℤ) * (if q ∣ n then (1 : ℤ) else 0) := by
  by_cases h : q ∣ n
  · simp [wOrthZ, h]
  · simp [wOrthZ, h]

/-- #128 unique-owner sum is exactly #125's multi-channel hit sum.
    No self-overlap correction is required on the cube-root-rough carrier. -/
theorem fullFTDMHitSum_eq_bp2Closed
    {W_s z S A B : ℕ} {T : Finset ℕ}
    (hshell : SingleSquareShell S A B)
    (hCube : B < (z + 1) ^ 3)
    (hT : T ⊆ bp1RoughSurvivors W_s z A B) :
    fullFTDMHitSum T z S = (bp2ClosedOnSubset T z S).card := by
  unfold fullFTDMHitSum
  rw [subset_bp2_card_eq_sum_owner_fibers hshell hCube hT]
  rfl

/-- Exact prime cardinality, not only a positive existence certificate.
    Applies to any subset T of the rough square-shell carrier (physical cell,
    mod12 rail, primorial phase, arbitrary finite selected window, etc.). -/
theorem fullFTDM_prime_cardinality_exact
    {W_s z S A B : ℕ} {T : Finset ℕ}
    (hshell : SingleSquareShell S A B)
    (hCube : B < (z + 1) ^ 3)
    (hT : T ⊆ bp1RoughSurvivors W_s z A B) :
    T.card = (primesOnSubset T).card + fullFTDMHitSum T z S := by
  rw [fullFTDMHitSum_eq_bp2Closed hshell hCube hT]
  exact subset_single_square_shell_exact_partition hshell hCube hT

/-- Physical cells are source-faithful subsets of the Stage 11 rough carrier. -/
noncomputable def ftdmPhysicalCell
    (W_s z A B lo hi : ℕ) : Finset ℕ :=
  (bp1RoughSurvivors W_s z A B).filter
    (fun n => lo ≤ n ∧ n ≤ hi)

/-- Exact FTDM physical-cell prime count. -/
theorem physicalCell_fullFTDM_prime_cardinality
    {W_s z S A B lo hi : ℕ}
    (hshell : SingleSquareShell S A B)
    (hCube : B < (z + 1) ^ 3) :
    (ftdmPhysicalCell W_s z A B lo hi).card =
      (primesOnSubset (ftdmPhysicalCell W_s z A B lo hi)).card +
      fullFTDMHitSum (ftdmPhysicalCell W_s z A B lo hi) z S := by
  exact fullFTDM_prime_cardinality_exact hshell hCube
    (Finset.filter_subset _ _)

/-- Four prime subfamilies remain separately countable on the same carrier. -/
noncomputable def ftdmMod12Rail (T : Finset ℕ) (r : ℕ) : Finset ℕ :=
  T.filter (fun n => n % 12 = r)

/-- Exact FTDM prime cardinality on any of the mod12 rails (including 1,5,7,11). -/
theorem mod12Rail_fullFTDM_prime_cardinality
    {W_s z S A B : ℕ} {T : Finset ℕ} (r : ℕ)
    (hshell : SingleSquareShell S A B)
    (hCube : B < (z + 1) ^ 3)
    (hT : T ⊆ bp1RoughSurvivors W_s z A B) :
    (ftdmMod12Rail T r).card =
      (primesOnSubset (ftdmMod12Rail T r)).card +
      fullFTDMHitSum (ftdmMod12Rail T r) z S := by
  apply fullFTDM_prime_cardinality_exact hshell hCube
  exact (Finset.filter_subset _ _).trans hT

#check fullFTDM_prime_cardinality_exact
#check physicalCell_fullFTDM_prime_cardinality
#check mod12Rail_fullFTDM_prime_cardinality

end ExactFlickerTheorem.LegendreClosure.LegendreFullFTDMVoidCardinality
