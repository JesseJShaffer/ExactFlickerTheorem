import Goldbach.Research.MirroredMUR.OrderedVoidTransfer

/-! Lower bounds on unused owner capacity from the divisors of the cofactor.
The bounds can be added on any prescribed batch before resolving those owners. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone

def markedCofactors (D : Finset ℕ) (wheel extra S A B q : ℕ) : Finset ℕ :=
  (clippedCofactors D wheel S A B q).filter (fun r => ¬r.Coprime extra)

theorem refined_wheel_partition (D : Finset ℕ) (wheel extra S A B q : ℕ) :
    (clippedCofactors D (wheel*extra) S A B q).card+(markedCofactors D wheel extra S A B q).card=
      (clippedCofactors D wheel S A B q).card := by
  have eq : clippedCofactors D (wheel*extra) S A B q=
      (clippedCofactors D wheel S A B q).filter (fun r => r.Coprime extra) := by
    ext r
    simp only [clippedCofactors,Finset.mem_filter,Nat.coprime_mul_iff_right]
    tauto
  rw [eq]
  exact Finset.card_filter_add_card_filter_not _

/-- Every marked cofactor is prospective slack in the loss bound. This
requires only a divisor test on the quotient, even on a reflected donor clip. -/
theorem owner_and_marked_le_cap {ws z S A B q wheel extra : ℕ} {T D : Finset ℕ}
    (shell : SingleSquareShell S A B) (cube : B<(z+1)^3) (rough : T⊆bp1RoughSurvivors ws z A B)
    (clip : T⊆D) (source : q∈bp2Primes z S) (oldFits : cofactorWheelFits wheel S B q)
    (extraFits : cofactorWheelFits extra S B q) :
    (bp2OwnerFiberOnSubset T q).card+(markedCofactors D wheel extra S A B q).card≤
      (clippedCofactors D wheel S A B q).card := by
  have fits : cofactorWheelFits (wheel*extra) S B q := by
    intro r prime above top div
    rcases prime.dvd_mul.mp div with hit|hit
    · exact oldFits _ prime above top hit
    · exact extraFits _ prime above top hit
  exact (Nat.add_le_add_right (owner_le_clipped_cofactors shell cube rough clip source fits) _).trans_eq
    (refined_wheel_partition D wheel extra S A B q)

/-- An arbitrary collection of guaranteed releases can be credited before
the actual first-owner strikes in the batch are known. -/
theorem void_batch_credit (T owners resolved batch : Finset ℕ) (cap mark : ℕ → ℕ)
    (pending : batch⊆owners\resolved)
    (safe : ∀ q∈batch, (bp2OwnerFiberOnSubset T q).card+mark q≤cap q) :
    prospectiveVoidMargin T owners resolved cap+((∑ q∈batch, mark q : ℕ) : ℤ)≤
      prospectiveVoidMargin T owners (resolved∪batch) cap := by
  classical
  induction batch using Finset.induction_on with
  | empty => simp
  | @insert q rest fresh ih =>
    have tail : rest⊆insert q rest := Finset.subset_insert ..
    have prior := ih (tail.trans pending) (fun p hp => safe p (tail hp))
    obtain ⟨member,unresolved⟩ := Finset.mem_sdiff.mp (pending (Finset.mem_insert_self q rest))
    have next : q∈owners\(resolved∪rest) := by simp [member,unresolved,fresh]
    have release := void_margin_release T owners (resolved∪rest) cap next
    have merge : resolved∪insert q rest=insert q (resolved∪rest) := by ext; simp
    have small : (bp2OwnerFiberOnSubset (remainingVoids T (resolved∪rest)) q).card≤(bp2OwnerFiberOnSubset T q).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset ..))
    have paid := safe q (Finset.mem_insert_self q rest)
    rw [merge,release,Finset.sum_insert fresh,Nat.cast_add]
    have hpaid : (mark q : ℤ) ≤
        (cap q : ℤ) - ((bp2OwnerFiberOnSubset (remainingVoids T (resolved∪rest)) q).card : ℤ) := by
      have hz : ((bp2OwnerFiberOnSubset (remainingVoids T (resolved∪rest)) q).card : ℤ) + (mark q : ℤ) ≤
          (cap q : ℤ) := by
        exact_mod_cast (Nat.add_le_add_right small (mark q)).trans paid
      exact le_sub_iff_add_le'.mpr hz
    calc prospectiveVoidMargin T owners resolved cap + ((mark q : ℤ) + ((∑ q ∈ rest, mark q : ℕ) : ℤ))
        = (prospectiveVoidMargin T owners resolved cap + ((∑ q ∈ rest, mark q : ℕ) : ℤ)) + (mark q : ℤ) := by
          rw [add_left_comm, add_comm]
      _ ≤ prospectiveVoidMargin T owners (resolved ∪ rest) cap +
            ((cap q : ℤ) - ((bp2OwnerFiberOnSubset (remainingVoids T (resolved ∪ rest)) q).card : ℤ)) :=
          add_le_add prior hpaid
      _ = prospectiveVoidMargin T owners (resolved ∪ rest) cap + (cap q : ℤ) -
            ((bp2OwnerFiberOnSubset (remainingVoids T (resolved ∪ rest)) q).card : ℤ) := by
          rw [add_sub_assoc]

theorem prime_floor_of_marked_cofactors {ws z S A B : ℕ} {T D : Finset ℕ} (resolved batch : Finset ℕ)
    (wheel extra : ℕ → ℕ) (shell : SingleSquareShell S A B) (cube : B<(z+1)^3)
    (rough : T⊆bp1RoughSurvivors ws z A B) (clip : T⊆D) (pending : batch⊆bp2Primes z S\resolved)
    (oldFits : ∀ q∈bp2Primes z S\resolved, cofactorWheelFits (wheel q) S B q)
    (extraFits : ∀ q∈batch, cofactorWheelFits (extra q) S B q) :
    prospectiveVoidMargin T (bp2Primes z S) resolved (fun q => (clippedCofactors D (wheel q) S A B q).card)
      + ((∑ q∈batch, (markedCofactors D (wheel q) (extra q) S A B q).card : ℕ) : ℤ)≤
      ((primesOnSubset T).card : ℤ) := by
  apply (void_batch_credit T _ resolved batch _ _ pending (fun q hq =>
    owner_and_marked_le_cap shell cube rough clip (Finset.mem_sdiff.mp (pending hq)).1
      (oldFits q (pending hq)) (extraFits q hq))).trans
  apply clipped_void_population _ wheel shell cube rough clip
  intro q hq
  obtain ⟨active,late⟩ := Finset.mem_sdiff.mp hq
  exact oldFits q (Finset.mem_sdiff.mpr ⟨active,fun was => late (Finset.mem_union_left _ was)⟩)

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
