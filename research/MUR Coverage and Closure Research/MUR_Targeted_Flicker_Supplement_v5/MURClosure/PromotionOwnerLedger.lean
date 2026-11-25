import MURClosure.LastSourceCapacity
import MURClosure.JointPlacementCredit

/-!
# Quantitative earlier-owner ledger for native promotion

The earlier-clear prime bank is counted on its physical upper raster. Its
removed addresses are exactly the disjoint least-prime-owner rows below the
new source, with target-dividing rows absent. Joint-placement credits give
an upper bound on those earlier losses. The last source is then charged to
its clipped reciprocal prime-cofactor interval. The remaining strict count
inequality is explicit; no all-target positivity is asserted.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open Classical
open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation (earlierOwnersClear)
open ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave (firstPulseOwner_eq)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- Only composites owned strictly before the new source fail earlier clearance.
Every prime seed remains in the candidate bank. -/
theorem not_earlierOwnersClear_iff_composite_minFac {A q n : ℕ} (hn : 2 ≤ n) :
    ¬ earlierOwnersClear A q n ↔ ¬ n.Prime ∧ n.minFac < q := by
  rw [earlierOwnersClear, firstPulseOwner_eq hn]
  constructor
  · intro h
    refine ⟨?_, lt_of_not_ge (fun hq => h (Or.inr hq))⟩
    intro hp
    exact h (Or.inl hp.minFac_eq)
  · rintro ⟨hc, hlt⟩ (he | hq)
    · exact hc (Nat.prime_def_minFac.mpr ⟨hn, he⟩)
    · exact hlt.not_ge hq

/-- Exact finite ownership accounting for the earlier-clear bank, without a
square-stop or cubic restriction on the ranks of the removed composites. -/
theorem earlier_clear_card_add_owner_rows (A E q U : ℕ) (D : Finset ℕ)
    (hD : ∀ g ∈ D, 2 ≤ E - g ∧ E - g ≤ U) :
    (D.filter (fun g => earlierOwnersClear A q (E - g))).card +
      ∑ p ∈ (fullPvenOwnerPrimes U).filter (fun p => p < q),
        (fullPvenDonorRow E D p).card = D.card := by
  classical
  let F := D.filter (fun g => ¬ earlierOwnersClear A q (E - g))
  have hmap : Set.MapsTo (fun g => (E - g).minFac) F
      ((fullPvenOwnerPrimes U).filter (fun p => p < q)) := by
    intro g hg
    obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
    obtain ⟨hn, hU⟩ := hD g hgD
    obtain ⟨hc, hlt⟩ := (not_earlierOwnersClear_iff_composite_minFac hn).mp hfail
    have hsq : (E - g).minFac * (E - g).minFac ≤ E - g := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < E - g) hc
    exact Finset.mem_filter.mpr ⟨mem_fullPvenOwnerPrimes.mpr
      ⟨Nat.minFac_prime (by linarith), hsq.trans hU⟩, hlt⟩
  have hfiber : F.card = ∑ p ∈ (fullPvenOwnerPrimes U).filter (fun p => p < q),
      (fullPvenDonorRow E D p).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    ext g
    simp only [F, fullPvenDonorRow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hgD, hfail⟩, heq⟩
      exact ⟨hgD, (not_earlierOwnersClear_iff_composite_minFac (hD g hgD).1).mp hfail |>.1, heq⟩
    · rintro ⟨hgD, hc, heq⟩
      refine ⟨⟨hgD, ?_⟩, heq⟩
      apply (not_earlierOwnersClear_iff_composite_minFac (hD g hgD).1).mpr
      exact ⟨hc, heq ▸ (Finset.mem_filter.mp hp).2⟩
  rw [← hfiber]
  exact Finset.card_filter_add_card_filter_not
    (fun g => earlierOwnersClear A q (E - g))

/-- The exact source set removed from the native upper candidate bank. -/
def promotionEarlierOwners (M q : ℕ) : Finset ℕ :=
  (fullPvenOwnerPrimes (M - 1)).filter (fun p => p < q ∧ ¬ p ∣ 2 * M)

/-- Physical earlier-owner cofactor conservation on the prime upper rail.
The owner cutoff is strict and target-dividing rows are eliminated exactly. -/
theorem native_promotion_candidates_balance (s : PnPlusOneEvolutionStep)
    (A M : ℕ) (hM : 6 ≤ M) :
    (nativePromotionUpperCandidates s A M hM).card +
      ∑ p ∈ promotionEarlierOwners M s.p_next,
        (alignedOwnedPvenCofactors (2 * M)
          (murUpperPrimeBank A M (by linarith)) 3 (M - 1) p).card =
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M := by
  classical
  let D := murUpperPrimeBank A M (by linarith : 3 ≤ M)
  have hphys : ∀ g ∈ D, 2 ≤ 2 * M - g ∧ 3 ≤ 2 * M - g ∧ 2 * M - g ≤ M - 1 := by
    intro g hg
    obtain ⟨hMg, hghi, _⟩ := (mem_murUpperPrimeBank (by linarith : 3 ≤ M)).mp hg
    have hE3 := Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)
    have hgE : g ≤ 2 * M := by linarith
    have hsum := Nat.sub_add_cancel hgE
    have hM1 := Nat.sub_add_cancel (show 1 ≤ M by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hseed : ∀ p ∈ fullPvenOwnerPrimes (M - 1), p ∉ D := by
    intro p hp hpD
    have hsq := (mem_fullPvenOwnerPrimes.mp hp).2
    have hptwo := (mem_fullPvenOwnerPrimes.mp hp).1.two_le
    have hMp := (mem_murUpperPrimeBank (by linarith : 3 ≤ M)).mp hpD |>.1
    have hM1 := Nat.sub_le M 1
    nlinarith
  have hsum :
      (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => p < s.p_next),
        (fullPvenDonorRow (2 * M) D p).card) =
      ∑ p ∈ promotionEarlierOwners M s.p_next,
        (alignedOwnedPvenCofactors (2 * M) D 3 (M - 1) p).card := by
    calc
      _ = ∑ p ∈ promotionEarlierOwners M s.p_next,
          (fullPvenDonorRow (2 * M) D p).card := by
        symm
        apply Finset.sum_subset
        · intro p hp
          obtain ⟨hpO, hlt, _⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpO, hlt⟩
        · intro p hp hnot
          obtain ⟨hpO, hlt⟩ := Finset.mem_filter.mp hp
          have hpE : p ∣ 2 * M := by
            by_contra h
            exact hnot (Finset.mem_filter.mpr ⟨hpO, hlt, h⟩)
          rw [fullPvenDonorRow_eq_empty_of_seed_absent (2 * M) D p
            (mem_fullPvenOwnerPrimes.mp hpO).1 hpE
            (fun g hg => ⟨((mem_murUpperPrimeBank (by linarith : 3 ≤ M)).mp hg).2.2,
              (hphys g hg).1⟩) (hseed p hpO)]
          exact Finset.card_empty
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [fullPvenDonorRow_eq_ownedLosses (2 * M) D 3 (M - 1) p hphys]
        exact card_ownedPvenDonorLosses (2 * M) D 3 (M - 1) p
          (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1
  have hb := earlier_clear_card_add_owner_rows A (2 * M) s.p_next (M - 1) D
    (fun g hg => ⟨(hphys g hg).1, (hphys g hg).2.2⟩)
  rw [hsum, card_murUpperPrimeBank] at hb
  exact hb

/-- Existing collision and joint-credit caps, restricted to earlier owners.
The final source is kept outside this sum to avoid double charging. -/
def promotionEarlierCreditCap (A M q : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) : ℕ :=
  ∑ p ∈ promotionEarlierOwners M q,
    min (murUpperCollisionRowCap A M hM p)
      ((jointOwnedCofactors (2 * M) 3 (M - 1) p).card -
        (jointCreditUnion (2 * M) 3 (M - 1) p Q).card)

/-- Actual earlier losses are bounded by the existing overlap-safe credits. -/
theorem native_promotion_earlier_loss_le_credit_cap (A M q : ℕ) (hM : 6 ≤ M)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    (∑ p ∈ promotionEarlierOwners M q,
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
        3 (M - 1) p).card) ≤ promotionEarlierCreditCap A M q hM Q := by
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1
  exact le_min (card_murUpperAlignedOwned_le_collisionRowCap A M hM p hprime)
    (murUpper_aligned_card_le_joint_sub_credit A M p hM hprime Q hQ)

/-- A quantitative lower bound on the actual promotion candidate bank. -/
theorem native_promotion_candidate_floor (s : PnPlusOneEvolutionStep)
    (A M : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
      promotionEarlierCreditCap A M s.p_next hM Q ≤
        (nativePromotionUpperCandidates s A M hM).card := by
  have hb := native_promotion_candidates_balance s A M hM
  have hc := native_promotion_earlier_loss_le_credit_cap A M s.p_next hM Q hQ
  apply Nat.sub_le_of_le_add
  linarith

/-- Restricting earlier owners preserves the previous full loss cap. -/
theorem promotionEarlierCreditCap_le_full (A M q : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) :
    promotionEarlierCreditCap A M q hM Q ≤ murUpperJointCreditCap A M hM Q := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.2⟩
  · intro p _ _
    exact Nat.zero_le _

/-- Enlarging the credit-source bank cannot worsen the earlier-loss cap. -/
theorem promotionEarlierCreditCap_antitone_sources (A M q : ℕ) (hM : 6 ≤ M)
    {Q T : Finset ℕ} (hQT : Q ⊆ T) :
    promotionEarlierCreditCap A M q hM T ≤ promotionEarlierCreditCap A M q hM Q := by
  apply Finset.sum_le_sum
  intro p _
  apply min_le_min_left
  exact Nat.sub_le_sub_left (Finset.card_le_card
    (jointCreditUnion_mono (2 * M) 3 (M - 1) p hQT)) _

/-- Promotion from a proved supply-versus-capacity inequality on the same
physical raster. No phase-occupancy hypothesis is needed. -/
theorem native_promotion_winner_of_earlier_credit_and_last_capacity
    (s : PnPlusOneEvolutionStep) (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M)
    (hq : 5 ≤ s.p_next) (hstop : M - 1 < s.p_after ^ 2)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime)
    (hmargin : promotionEarlierCreditCap A M s.p_next hM Q +
      (Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1)) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  apply native_promoted_upper_winner_of_last_source_capacity s hA hM hq hstop
  have hb := native_promotion_candidates_balance s A M hM
  have hc := native_promotion_earlier_loss_le_credit_cap A M s.p_next hM Q hQ
  linarith

/-- The resonant final source costs zero; all earlier owner pruning and
overlap-safe credits remain on the original physical bank. -/
theorem native_promotion_winner_of_guarded_credit_capacity
    (s : PnPlusOneEvolutionStep) (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M)
    (hq : 5 ≤ s.p_next) (hstop : M - 1 < s.p_after ^ 2)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime)
    (hmargin : promotionEarlierCreditCap A M s.p_next hM Q +
      (if s.p_next ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1)) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  apply native_promoted_upper_winner_of_guarded_last_source_capacity s hA hM hq hstop
  have hb := native_promotion_candidates_balance s A M hM
  have hc := native_promotion_earlier_loss_le_credit_cap A M s.p_next hM Q hQ
  linarith

end FiveUP.MUR.ReciprocalCofactor
