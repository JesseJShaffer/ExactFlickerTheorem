import MURClosure.AnchoredCosetBisection
import MURClosure.UpperRasterCollision

/-!
# Joint physical owner-phase counts and reflected-composite credit

The two filters are intersected on the same cofactor addresses.  Complete
periods and the clipped tail are retained at their joint modulus.  A proper
prime-source strike on the reflected address supplies a certified credit;
several sources contribute through a union, so each physical address is
credited once.  The refined upper-bank cap retains the earlier cap by a
minimum.  No uniform positive margin is asserted.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- Low owners remain intact; high owners retain the actual joint phase filter. -/
def jointOwnedCofactors (E L U p : ℕ) : Finset ℕ :=
  if p < 5 then ownedPvenCofactors L U p else
    ownedPvenCofactors L U p ∩ cofactorCollisionSlots E L U p

/-- Joint placements whose actual reflected address is nonprime. -/
def jointRejectedCofactors (E L U p : ℕ) : Finset ℕ :=
  (jointOwnedCofactors E L U p).filter (fun k => ¬ (E - p * k).Prime)

/-- A credit has both a divisibility strike and its proper square onset. -/
def jointProperCredit (E L U p q : ℕ) : Finset ℕ :=
  (jointOwnedCofactors E L U p).filter (fun k =>
    q * q ≤ E - p * k ∧ q ∣ E - p * k)

/-- Source overlap is merged before any cardinal credit is subtracted. -/
def jointCreditUnion (E L U p : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  Q.biUnion (jointProperCredit E L U p)

/-- Canonical reflected LPF ownership supplies disjoint credit rows. -/
def jointComplementOwnerRow (E L U p q : ℕ) : Finset ℕ :=
  (jointRejectedCofactors E L U p).filter (fun k => (E - p * k).minFac = q)

theorem jointOwnedCofactors_subset_owned (E L U p : ℕ) :
    jointOwnedCofactors E L U p ⊆ ownedPvenCofactors L U p := by
  unfold jointOwnedCofactors
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.inter_subset_left

theorem jointOwnedCofactors_eq_inter (E L U p : ℕ) (hp : 5 ≤ p) :
    jointOwnedCofactors E L U p =
      ownedPvenCofactors L U p ∩ cofactorCollisionSlots E L U p := by
  simp only [jointOwnedCofactors, not_lt_of_ge hp, ↓reduceIte]

/-- The exact intersection is at most each of the two separate cardinal bounds. -/
theorem card_jointOwnedCofactors_le_min (E L U p : ℕ) (hp : 5 ≤ p) :
    (jointOwnedCofactors E L U p).card ≤
      min (ownedPvenCofactors L U p).card (cofactorCollisionClockCount E L U p) := by
  rw [jointOwnedCofactors_eq_inter E L U p hp, ← card_cofactorCollisionSlots]
  exact le_min (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)

/-- Full joint coset mass plus the exact original-phase tail at the lcm modulus. -/
theorem jointOwnedCofactors_exact_periods (E L U p : ℕ) (hp : 5 ≤ p) :
    let Q := primorialUpTo (p - 1)
    let W := Nat.lcm Q 12
    let R := jointResiduePattern Q (ownedResiduePattern p) 12
      (cofactorCollisionResidues E p)
    let n := U / p + 1 - lowerCofactor L p
    (jointOwnedCofactors E L U p).card =
      (n / W) * R.card + (residueWindow W R (lowerCofactor L p) (n % W)).card := by
  dsimp only
  rw [jointOwnedCofactors_eq_inter E L U p hp,
    ownedPvenCofactors_eq_residueWindow, cofactorCollisionSlots_eq_residueWindow]
  exact card_residueWindow_intersection_exact_periods
    (primorialUpTo_pos (p - 1)) (by norm_num : 0 < (12 : ℕ)) _ _ _ _

/-- Every prime-donor-aligned owner remains in the true joint filter. -/
theorem alignedOwnedCofactors_subset_joint (E : ℕ) (D : Finset ℕ) (L U p : ℕ)
    (hp : p.Prime) (hD : ∀ g ∈ D, g.Prime) (hD7 : ∀ g ∈ D, 7 ≤ g) :
    alignedOwnedPvenCofactors E D L U p ⊆ jointOwnedCofactors E L U p := by
  intro k hk
  have howned := (Finset.mem_filter.mp hk).1
  unfold jointOwnedCofactors
  split_ifs with hsmall
  · exact howned
  · exact Finset.mem_inter.mpr ⟨howned,
      alignedOwnedPvenCofactors_subset_collisionSlots E D L U p hp
        (le_of_not_gt hsmall) hD hD7 hk⟩

/-- The upper-bank product window gives all reflection guards without a new premise. -/
theorem murUpper_owned_reflection_bounds {M p k : ℕ} (hM : 3 ≤ M) (hp : p.Prime)
    (hk : k ∈ ownedPvenCofactors 3 (M - 1) p) :
    p * k ≤ 2 * M ∧ M < 2 * M - p * k ∧ 2 * M - p * k ≤ 2 * M - 3 := by
  obtain ⟨_, hlo, hhi, _⟩ := (mem_ownedPvenCofactors hp.pos).mp hk
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  have hpkE : p * k ≤ 2 * M := by linarith
  have hsum := Nat.sub_add_cancel hpkE
  have hE3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
  exact ⟨hpkE, by linarith, by linarith⟩

/-- On the physical upper bank, primality is exactly the remaining joint filter. -/
theorem murUpper_aligned_eq_joint_prime_filter (A M p : ℕ)
    (hM : 6 ≤ M) (hp : p.Prime) :
    alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith)) 3 (M - 1) p =
      (jointOwnedCofactors (2 * M) 3 (M - 1) p).filter
        (fun k => (2 * M - p * k).Prime) := by
  ext k
  constructor
  · intro hk
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact alignedOwnedCofactors_subset_joint _ _ _ _ _ hp
        (fun g hg => (murUpperPrimeBank_prime_ge_seven A M hM g hg).1)
        (fun g hg => (murUpperPrimeBank_prime_ge_seven A M hM g hg).2) hk
    · exact (murUpperPrimeBank_prime_ge_seven A M hM _
        (Finset.mem_filter.mp hk).2.2).1
  · intro hk
    obtain ⟨hkJ, hprime⟩ := Finset.mem_filter.mp hk
    have howned := jointOwnedCofactors_subset_owned _ _ _ _ hkJ
    obtain ⟨hpk, hlo, hhi⟩ := murUpper_owned_reflection_bounds (by linarith : 3 ≤ M) hp howned
    exact Finset.mem_filter.mpr ⟨howned, hpk,
      (mem_murUpperPrimeBank (by linarith : 3 ≤ M)).mpr ⟨hlo, hhi, hprime⟩⟩

/-- Exact row conservation: actual losses plus reflected-composite credit. -/
theorem murUpper_joint_row_balance (A M p : ℕ) (hM : 6 ≤ M) (hp : p.Prime) :
    (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
      3 (M - 1) p).card + (jointRejectedCofactors (2 * M) 3 (M - 1) p).card =
        (jointOwnedCofactors (2 * M) 3 (M - 1) p).card := by
  rw [murUpper_aligned_eq_joint_prime_filter A M p hM hp]
  exact Finset.card_filter_add_card_filter_not (fun k => (2 * M - p * k).Prime)

/-- Proper square onset excludes the prime-self false positive. -/
theorem jointProperCredit_subset_rejected (E L U p q : ℕ) (hq : q.Prime) :
    jointProperCredit E L U p q ⊆ jointRejectedCofactors E L U p := by
  intro k hk
  obtain ⟨hkJ, hsq, hd⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hkJ, ?_⟩
  intro hprime
  have heq : q = E - p * k := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hd
  rw [← heq] at hsq
  nlinarith [hq.two_le]

theorem jointCreditUnion_subset_rejected (E L U p : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) :
    jointCreditUnion E L U p Q ⊆ jointRejectedCofactors E L U p := by
  intro k hk
  obtain ⟨q, hq, hkq⟩ := Finset.mem_biUnion.mp hk
  exact jointProperCredit_subset_rejected E L U p q (hQ q hq) hkq

/-- A larger certified source bank can only increase the physical credit union. -/
theorem jointCreditUnion_mono (E L U p : ℕ) {Q T : Finset ℕ} (hQT : Q ⊆ T) :
    jointCreditUnion E L U p Q ⊆ jointCreditUnion E L U p T := by
  intro k hk
  obtain ⟨q, hq, hkq⟩ := Finset.mem_biUnion.mp hk
  exact Finset.mem_biUnion.mpr ⟨q, hQT hq, hkq⟩

/-- The certified credit is subtracted from the true joint cardinality. -/
theorem murUpper_aligned_card_le_joint_sub_credit (A M p : ℕ) (hM : 6 ≤ M)
    (hp : p.Prime) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
      3 (M - 1) p).card ≤
        (jointOwnedCofactors (2 * M) 3 (M - 1) p).card -
          (jointCreditUnion (2 * M) 3 (M - 1) p Q).card := by
  have hcredit := Finset.card_le_card
    (jointCreditUnion_subset_rejected (2 * M) 3 (M - 1) p Q hQ)
  have hbalance := murUpper_joint_row_balance A M p hM hp
  apply Nat.le_sub_of_add_le
  linarith

theorem jointComplementOwnerRows_disjoint (E L U p : ℕ) {q r : ℕ} (hne : q ≠ r) :
    Disjoint (jointComplementOwnerRow E L U p q) (jointComplementOwnerRow E L U p r) := by
  apply Finset.disjoint_left.mpr
  intro k hq hr
  exact hne ((Finset.mem_filter.mp hq).2.symm.trans (Finset.mem_filter.mp hr).2)

/-- Full reflected LPF coverage is an exact disjoint credit sum. -/
theorem jointRejected_card_eq_owner_sum (E L U p V : ℕ)
    (hphys : ∀ k ∈ jointOwnedCofactors E L U p, 2 ≤ E - p * k ∧ E - p * k ≤ V) :
    (jointRejectedCofactors E L U p).card =
      ∑ q ∈ fullPvenOwnerPrimes V, (jointComplementOwnerRow E L U p q).card := by
  have hmap : Set.MapsTo (fun k => (E - p * k).minFac)
      (jointRejectedCofactors E L U p) (fullPvenOwnerPrimes V) := by
    intro k hk
    obtain ⟨hkJ, hnp⟩ := Finset.mem_filter.mp hk
    obtain ⟨h2, hV⟩ := hphys k hkJ
    have hn1 : E - p * k ≠ 1 := by intro h; rw [h] at h2; norm_num at h2
    have hsq : (E - p * k).minFac * (E - p * k).minFac ≤ E - p * k := by
      simpa only [pow_two] using
        Nat.minFac_sq_le_self (lt_of_lt_of_le (by norm_num : 0 < (2 : ℕ)) h2) hnp
    exact mem_fullPvenOwnerPrimes.mpr ⟨Nat.minFac_prime hn1, hsq.trans hV⟩
  exact Finset.card_eq_sum_card_fiberwise hmap

/-- A nonresonant owner cannot also own the reflected endpoint. -/
theorem jointComplementOwnerRow_diagonal_empty (E L U p : ℕ)
    (hp : p.Prime) (hU : U ≤ E) (hpE : ¬ p ∣ E) :
    jointComplementOwnerRow E L U p p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hkX, hmin⟩ := Finset.mem_filter.mp hk
  have hkJ := (Finset.mem_filter.mp hkX).1
  have howned := jointOwnedCofactors_subset_owned E L U p hkJ
  have hpkE : p * k ≤ E := ((mem_ownedPvenCofactors hp.pos).mp howned).2.2.1.trans hU
  have hd := Nat.minFac_dvd (E - p * k)
  rw [hmin] at hd
  have hsum : p ∣ E - p * k + p * k := dvd_add hd (dvd_mul_right p k)
  rw [Nat.sub_add_cancel hpkE] at hsum
  exact hpE hsum

/-- Complete exact upper-bank accounting with the joint ambient mass and its credit. -/
theorem murUpper_joint_credit_balance (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M) :
    ((frameWinners A (2 * M)).filter (fun a => a < M)).card +
      (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
        (jointOwnedCofactors (2 * M) 3 (M - 1) p).card) =
      (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
        ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
          (jointRejectedCofactors (2 * M) 3 (M - 1) p).card := by
  have hrows :
      (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
        (jointOwnedCofactors (2 * M) 3 (M - 1) p).card) =
      (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
        (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
          3 (M - 1) p).card) +
      ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
        (jointRejectedCofactors (2 * M) 3 (M - 1) p).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    exact (murUpper_joint_row_balance A M p hM
      (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1).symm
  rw [hrows, ← Nat.add_assoc, murUpperPrimeBank_fullPven_balance A M hA (by linarith)]

/-- Preserve every earlier row bound while adding exact joint-count credits. -/
def murUpperJointCreditCap (A M : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) : ℕ :=
  ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
    min (murUpperCollisionRowCap A M hM p)
      ((jointOwnedCofactors (2 * M) 3 (M - 1) p).card -
        (jointCreditUnion (2 * M) 3 (M - 1) p Q).card)

theorem murUpperJointCreditCap_le_previous (A M : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) :
    murUpperJointCreditCap A M hM Q ≤ murUpperCollisionCap A M hM := by
  exact Finset.sum_le_sum fun p _ => min_le_left _ _

theorem murUpperJointCreditCap_antitone_sources (A M : ℕ) (hM : 6 ≤ M)
    {Q T : Finset ℕ} (hQT : Q ⊆ T) :
    murUpperJointCreditCap A M hM T ≤ murUpperJointCreditCap A M hM Q := by
  apply Finset.sum_le_sum
  intro p _
  apply min_le_min_left
  exact Nat.sub_le_sub_left (Finset.card_le_card
    (jointCreditUnion_mono (2 * M) 3 (M - 1) p hQT)) _

theorem murUpperAlignedLossSum_le_jointCreditCap (A M : ℕ) (hM : 6 ≤ M)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
        3 (M - 1) p).card) ≤ murUpperJointCreditCap A M hM Q := by
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1
  exact le_min (card_murUpperAlignedOwned_le_collisionRowCap A M hM p hprime)
    (murUpper_aligned_card_le_joint_sub_credit A M p hM hprime Q hQ)

/-- Quantitative native survivor bound from the actually certified credit union. -/
theorem murUpperStrictWinners_ge_supply_sub_jointCreditCap (A M : ℕ)
    (hA : 0 < A) (hM : 6 ≤ M) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
      murUpperJointCreditCap A M hM Q ≤
        ((frameWinners A (2 * M)).filter (fun a => a < M)).card := by
  have hbalance := murUpperPrimeBank_fullPven_balance A M hA (by linarith : 3 ≤ M)
  dsimp only at hbalance
  have hcap := murUpperAlignedLossSum_le_jointCreditCap A M hM Q hQ
  apply Nat.sub_le_of_le_add
  linarith

end FiveUP.MUR.ReciprocalCofactor
