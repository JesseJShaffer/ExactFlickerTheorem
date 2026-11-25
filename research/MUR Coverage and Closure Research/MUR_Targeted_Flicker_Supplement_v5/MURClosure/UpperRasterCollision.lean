import MURClosure.SixFamilyCollision
import MURClosure.UpperRasterMUR

/-!
# Complete collision-refined upper MUR cap

The native upper prime bank is kept in its physical segment [M+1,2*M-3].
Every reflected composite is charged to its unique least-prime owner through
sqrt(M-1), with arbitrary cofactor ranks retained.  Target-dividing owners
are absent by the proved native upper-bank ledger.

The source-three row is retained exactly.  Sources at least five use the
minimum of the full owned cofactor count and the exact clipped collision
clock.  A strict global margin is a hypothesis only of the final receiver.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- The low-source row stays exact; high sources retain both proved caps. -/
def murUpperCollisionRowCap (A M : ℕ) (hM : 6 ≤ M) (p : ℕ) : ℕ :=
  if p < 5 then
    (alignedOwnedPvenCofactors (2 * M)
      (murUpperPrimeBank A M (by linarith)) 3 (M - 1) p).card
  else
    min (ownedPvenCofactors 3 (M - 1) p).card
      (cofactorCollisionClockCount (2 * M) 3 (M - 1) p)

/-- All nonresonant owners through the full square cutoff contribute to the cap. -/
def murUpperCollisionCap (A M : ℕ) (hM : 6 ≤ M) : ℕ :=
  ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
    murUpperCollisionRowCap A M hM p

/-- Every donor in the concrete native upper bank belongs to the high prime regime. -/
theorem murUpperPrimeBank_prime_ge_seven (A M : ℕ) (hM : 6 ≤ M) :
    ∀ g ∈ murUpperPrimeBank A M (by linarith), g.Prime ∧ 7 ≤ g := by
  intro g hg
  obtain ⟨hMg, _, hgPrime⟩ := (mem_murUpperPrimeBank (by linarith : 3 ≤ M)).mp hg
  exact ⟨hgPrime, by linarith⟩

/-- The source-three row is present at its exact aligned count, without a unit-six substitution. -/
theorem murUpperCollisionRowCap_three (A M : ℕ) (hM : 6 ≤ M) :
    murUpperCollisionRowCap A M hM 3 =
      (alignedOwnedPvenCofactors (2 * M)
        (murUpperPrimeBank A M (by linarith)) 3 (M - 1) 3).card := by
  norm_num [murUpperCollisionRowCap]

/-- Source two is excluded by the target-dividing-owner rule, not by a missing row. -/
theorem two_not_mem_murUpperCollisionOwners (M : ℕ) :
    2 ∉ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M) := by
  intro h
  exact (Finset.mem_filter.mp h).2 (dvd_mul_right 2 M)

/-- Every actual owner row is bounded by its collision-refined cap. -/
theorem card_murUpperAlignedOwned_le_collisionRowCap
    (A M : ℕ) (hM : 6 ≤ M) (p : ℕ) (hp : p.Prime) :
    (alignedOwnedPvenCofactors (2 * M)
      (murUpperPrimeBank A M (by linarith)) 3 (M - 1) p).card ≤
      murUpperCollisionRowCap A M hM p := by
  unfold murUpperCollisionRowCap
  split_ifs with hsmall
  · exact le_rfl
  · exact card_alignedOwnedPvenCofactors_le_owned_min_collisionClock
      (2 * M) (murUpperPrimeBank A M (by linarith)) 3 (M - 1) p hp
      (le_of_not_gt hsmall)
      (fun g hg => (murUpperPrimeBank_prime_ge_seven A M hM g hg).1)
      (fun g hg => (murUpperPrimeBank_prime_ge_seven A M hM g hg).2)

/-- Each refined row remains bounded by its original full owned ambient count. -/
theorem murUpperCollisionRowCap_le_owned (A M : ℕ) (hM : 6 ≤ M) (p : ℕ) :
    murUpperCollisionRowCap A M hM p ≤ (ownedPvenCofactors 3 (M - 1) p).card := by
  unfold murUpperCollisionRowCap
  split_ifs
  · exact Finset.card_le_card (Finset.filter_subset _ _)
  · exact min_le_left _ _

/-- The complete aligned full-rank loss sum is bounded by the refined cap. -/
theorem murUpperAlignedLossSum_le_collisionCap (A M : ℕ) (hM : 6 ≤ M) :
    (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
      (alignedOwnedPvenCofactors (2 * M)
        (murUpperPrimeBank A M (by linarith)) 3 (M - 1) p).card) ≤
      murUpperCollisionCap A M hM := by
  apply Finset.sum_le_sum
  intro p hp
  exact card_murUpperAlignedOwned_le_collisionRowCap A M hM p
    (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1

/-- Refinement never weakens the ambient bound on the same nonresonant owner set. -/
theorem murUpperCollisionCap_le_nonresonant_ambient (A M : ℕ) (hM : 6 ≤ M) :
    murUpperCollisionCap A M hM ≤
      ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
        (ownedPvenCofactors 3 (M - 1) p).card := by
  exact Finset.sum_le_sum fun p _ => murUpperCollisionRowCap_le_owned A M hM p

/-- The refined cap is also bounded by the full ambient sum before source pruning. -/
theorem murUpperCollisionCap_le_full_ambient (A M : ℕ) (hM : 6 ≤ M) :
    murUpperCollisionCap A M hM ≤
      ∑ p ∈ fullPvenOwnerPrimes (M - 1), (ownedPvenCofactors 3 (M - 1) p).card := by
  apply (murUpperCollisionCap_le_nonresonant_ambient A M hM).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => Nat.zero_le _)

/-- A quantitative lower bound on the strict native winner cardinality. -/
theorem murUpperStrictWinners_card_ge_supply_sub_collisionCap
    (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M) :
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
      murUpperCollisionCap A M hM ≤
        ((frameWinners A (2 * M)).filter (fun a => a < M)).card := by
  have hbalance := murUpperPrimeBank_fullPven_balance A M hA (by linarith : 3 ≤ M)
  dsimp only at hbalance
  have hcap := murUpperAlignedLossSum_le_collisionCap A M hM
  apply Nat.sub_le_of_le_add
  linarith

/-- Conditional receiver: proving the strict cap margin produces a native off-midpoint winner. -/
theorem murUpper_native_winner_of_collision_margin
    (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M)
    (hmargin : murUpperCollisionCap A M hM <
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  have hpositive :
      0 < ((frameWinners A (2 * M)).filter (fun a => a < M)).card :=
    (Nat.sub_pos_iff_lt.mpr hmargin).trans_le
      (murUpperStrictWinners_card_ge_supply_sub_collisionCap A M hA hM)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpositive
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

end FiveUP.MUR.ReciprocalCofactor

