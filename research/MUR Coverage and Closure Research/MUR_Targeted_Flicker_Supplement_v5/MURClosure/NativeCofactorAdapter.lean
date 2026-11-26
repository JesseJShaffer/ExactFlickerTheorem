import MURClosure.GeneralCofactorRows
import MURClosure.NewtonShadowBudget
import Goldbach.Research.PairedContinuation.CofactorWindow
import Goldbach.Research.PairedContinuation.WaveOwnerCount

/-!
# Reciprocal cardinal bounds on the native cofactor catalog

This adapter uses the existing `upperProducts` and `frame_product_budget`
without changing their physical carrier or hypotheses.  The reciprocal count
is an exact rewriting of the placed product catalog.  The final escape theorem
is explicitly conditional on a strict cardinal margin; it is not an all-target
Goldbach assertion.  Other composite species remain in the full square-tail
receiver in `PlacedProductBudget`.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
  (upperProducts earlierOwnersClear frame_product_budget)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open ExactFlickerTheorem.Goldbach.OtherLocalLawsAndLimits
  (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WaveOwnerCount
  (futureSources ownerRows mem_head future_union)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
  (smallRootSurvivorSetRQ)

/-- The original owner horizon, with its executable prime predicate decoded. -/
def nativeCofactorOwners (z H : ℕ) : Finset ℕ :=
  (Finset.Icc z H.sqrt).filter Nat.Prime

theorem native_cofactor_row_eq {p : ℕ} (hp : p.Prime) (L H : ℕ) :
    (((Finset.Icc p (H / p)).filter
      fun q => isPrimeSqrtExec q ∧ L ≤ p * q).image (p * ·)) =
      (primeCofactors L H p).image (p * ·) := by
  apply congrArg (Finset.image (p * ·))
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc,
    isPrimeSqrtExec_eq_true_iff_prime, mem_primeCofactors hp.pos]
  change ((p ≤ q ∧ q ≤ H / p) ∧ q.Prime ∧ L ≤ p * q) ↔
    q.Prime ∧ p ≤ q ∧ L ≤ p * q ∧ p * q ≤ H
  rw [le_floorDiv_iff hp.pos]
  tauto

/-- No cube restriction is needed to identify the semiprime catalog itself. -/
theorem upperProducts_eq_reciprocal_catalog (z L H : ℕ) :
    upperProducts z L H =
      semiprimeProducts (nativeCofactorOwners z H) L H := by
  ext n
  constructor
  · intro hn
    obtain ⟨p, hp, hn⟩ := Finset.mem_biUnion.mp hn
    have hp' : p ∈ nativeCofactorOwners z H := by
      simpa only [nativeCofactorOwners, Finset.mem_filter,
        isPrimeSqrtExec_eq_true_iff_prime,
        ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier,
        Set.mem_ofPred_eq] using hp
    refine Finset.mem_biUnion.mpr ⟨p, hp', ?_⟩
    rwa [native_cofactor_row_eq (Finset.mem_filter.mp hp').2 L H] at hn
  · intro hn
    obtain ⟨p, hp, hn⟩ := Finset.mem_biUnion.mp hn
    have hp' : p ∈ (Finset.Icc z H.sqrt).filter (fun p => isPrimeSqrtExec p) := by
      simpa only [nativeCofactorOwners, Finset.mem_filter,
        isPrimeSqrtExec_eq_true_iff_prime,
        ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier,
        Set.mem_ofPred_eq] using hp
    refine Finset.mem_biUnion.mpr ⟨p, hp', ?_⟩
    rw [native_cofactor_row_eq (Finset.mem_filter.mp hp).2 L H]
    exact hn

/-- Both clip endpoints are retained; reversed or empty clips need no
extra nonemptiness premise.  The original owner horizon is unchanged. -/
theorem clipped_upperProducts_eq_reciprocal_catalog (z L H l u : ℕ) :
    ((upperProducts z L H).filter fun n => l ≤ n ∧ n ≤ u) =
      semiprimeProducts (nativeCofactorOwners z H) (max L l) (min H u) := by
  rw [upperProducts_eq_reciprocal_catalog]
  exact semiprimeProducts_clip _ _ _ _ _
    (fun _ hp => (Finset.mem_filter.mp hp).2)

/-- The full two-sided reciprocal prime count for the native clipped catalog.
Natural subtraction makes empty cofactor intervals contribute zero. -/
def nativeReciprocalCap (z L H l u : ℕ) : ℕ :=
  ∑ p ∈ nativeCofactorOwners z H,
    (Nat.primeCounting (min H u / p) -
      Nat.primeCounting (lowerCofactor (max L l) p - 1))

theorem card_clipped_upperProducts_eq_reciprocal_cap (z L H l u : ℕ) :
    ((upperProducts z L H).filter fun n => l ≤ n ∧ n ≤ u).card =
      nativeReciprocalCap z L H l u := by
  rw [clipped_upperProducts_eq_reciprocal_catalog]
  exact card_semiprimeProducts_eq_primeCounting _ _ _
    (fun _ hp => (Finset.mem_filter.mp hp).2)

/-- Native FTDM donor budget with the placed product count exposed as a sum
of reciprocal prime-count differences.  Its original semiprime reduction
premises remain explicit. -/
theorem native_frame_reciprocal_budget {A E z L H l u : ℕ}
    (C : Finset ℕ) (hA : 0 < A) (hz : 0 < z) (floor : H / z < z ^ 2)
    (bank : ∀ a ∈ C,
      a.Prime ∧ a ≤ E / 2 ∧ L ≤ E - a ∧ E - a ≤ H ∧
      l ≤ E - a ∧ E - a ≤ u ∧ earlierOwnersClear A z (E - a)) :
    C.card ≤ (C.filter fun a => a ∈ frameWinners A E).card +
      nativeReciprocalCap z L H l u := by
  have h := frame_product_budget C hA hz floor bank
  rwa [card_clipped_upperProducts_eq_reciprocal_cap] at h

/-- A receiver for a separately established strict margin.  The margin is
visible in the theorem type and is not discharged by the reciprocal identity. -/
theorem native_frame_escape_of_reciprocal_margin {A E z L H l u : ℕ}
    (C : Finset ℕ) (hA : 0 < A) (hz : 0 < z) (floor : H / z < z ^ 2)
    (bank : ∀ a ∈ C,
      a.Prime ∧ a ≤ E / 2 ∧ L ≤ E - a ∧ E - a ≤ H ∧
      l ≤ E - a ∧ E - a ≤ u ∧ earlierOwnersClear A z (E - a))
    (margin : nativeReciprocalCap z L H l u < C.card) :
    (C.filter fun a => a ∈ frameWinners A E).Nonempty := by
  apply Finset.card_pos.mp
  have h := native_frame_reciprocal_budget C hA hz floor bank
  omega

/-- On a prime-donor bank, the native FTDM winner filter is exactly the
reflected-primality filter.  This includes the diagonal and prime seeds. -/
theorem native_prime_donor_winners_eq {A E : ℕ} (D : Finset ℕ)
    (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2) :
    D.filter (fun a => a ∈ frameWinners A E) =
      D.filter (fun a => (E - a).Prime) := by
  apply Finset.filter_congr
  intro a ha
  obtain ⟨hp, hm⟩ := hD a ha
  rw [mem_frameWinners hA]
  exact ⟨fun h => h.2.2, fun hu => ⟨⟨hp.two_le, hm⟩, hp, hu⟩⟩

/-- Full native FTDM balance retains every composite outside the selected
semiprime catalog.  No cubic assumption is imposed. -/
theorem native_full_donor_balance {A E : ℕ} (D owners : Finset ℕ) (L U : ℕ)
    (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (howners : ∀ p ∈ owners, p.Prime) :
    (D.filter (fun a => a ∈ frameWinners A E)).card +
      (semiprimeDonorLosses E D owners L U).card +
      (remainingCompositeLosses E D owners L U).card = D.card := by
  rw [native_prime_donor_winners_eq D hA hD]
  exact full_donor_balance E D owners L U howners

/-- Native FTDM winners plus placed semiprimes, residual squarefree K losses,
and residual powered N losses form the same exact four-part donor ledger.
The proper square-cutoff tail is retained without a cubic restriction. -/
theorem native_full_donor_balance_KN {A E : ℕ} (D owners : Finset ℕ) (L U : ℕ)
    (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (howners : ∀ p ∈ owners, p.Prime) :
    (D.filter (fun a => a ∈ frameWinners A E)).card +
      (semiprimeDonorLosses E D owners L U).card +
      (remainingKLosses E D owners L U).card +
      (remainingNLosses E D owners L U).card = D.card := by
  rw [native_prime_donor_winners_eq D hA hD]
  exact full_donor_balance_KN E D owners L U howners

/-- Every native proper source row obeys the reciprocal slot cap.  An
already-established stronger bound on that same selected row is retained. -/
theorem native_square_owner_row_card_le_min {Q L H p k : ℕ} (S : Finset ℕ)
    (hs : S ⊆ smallRootSurvivorSetRQ Q L H) (hp : 0 < p)
    (hk : (ownerRows S p).card ≤ k) :
    (ownerRows S p).card ≤ min k (H / p + 1 - lowerCofactor L p) := by
  exact selected_proper_row_card_le_min S L H p k hp
    (fun _ hn => (mem_head.mp (hs hn)).1) hk

/-- The full square-stop row sum, retaining the minimum of an existing
row cap and the reciprocal slot cap.  Source rows may overlap. -/
def nativeSquareReciprocalCap (Q L H : ℕ) (existing : ℕ → ℕ) : ℕ :=
  ∑ p ∈ futureSources Q H,
    min (existing p) (H / p + 1 - lowerCofactor L p)

/-- Native full composite coverage through sqrt(H), followed by the union
bound.  This is an upper bound, not a false disjoint-owner equality. -/
theorem native_square_composite_card_le {Q L H : ℕ} (S : Finset ℕ)
    (hs : S ⊆ smallRootSurvivorSetRQ Q L H) (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H, (ownerRows S p).card ≤ existing p) :
    (S.filter (fun n => ¬ n.Prime)).card ≤ nativeSquareReciprocalCap Q L H existing := by
  rw [← future_union hs]
  calc
    ((futureSources Q H).biUnion (ownerRows S)).card ≤
        ∑ p ∈ futureSources Q H, (ownerRows S p).card := Finset.card_biUnion_le
    _ ≤ nativeSquareReciprocalCap Q L H existing := by
      apply Finset.sum_le_sum
      intro p hp
      exact native_square_owner_row_card_le_min S hs
        (Finset.mem_filter.mp hp).2.pos (hcaps p hp)

/-- A prior physical-union cap, including overlap or bisection credit,
remains available alongside the reciprocal row-sum bound. -/
theorem native_square_composite_card_le_min {Q L H k : ℕ} (S : Finset ℕ)
    (hs : S ⊆ smallRootSurvivorSetRQ Q L H) (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H, (ownerRows S p).card ≤ existing p)
    (hk : (S.filter (fun n => ¬ n.Prime)).card ≤ k) :
    (S.filter (fun n => ¬ n.Prime)).card ≤
      min k (nativeSquareReciprocalCap Q L H existing) := by
  exact le_min hk (native_square_composite_card_le S hs existing hcaps)

/-- Full native FTDM donor budget with every square-stop source present.
The only carrier restriction is the existing proper head-clearing predicate;
there is no semiprime-only or cubic replacement of the unresolved tail. -/
theorem native_frame_full_square_budget {A E Q L H : ℕ} (D : Finset ℕ)
    (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H,
      (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p) :
    D.card ≤ (D.filter (fun a => a ∈ frameWinners A E)).card +
      nativeSquareReciprocalCap Q L H existing := by
  let S := D.image (fun a => E - a)
  have hbad : (D.filter (fun a => ¬ (E - a).Prime)).card ≤
      (S.filter (fun n => ¬ n.Prime)).card := by
    apply Finset.card_le_card_of_injOn (fun a => E - a)
    · intro a ha
      obtain ⟨haD, hc⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ haD, hc⟩
    · intro a ha b hb heq
      have haM := (hD a (Finset.mem_filter.mp ha).1).2
      have hbM := (hD b (Finset.mem_filter.mp hb).1).2
      change E - a = E - b at heq
      omega
  have hcap := native_square_composite_card_le S hs existing hcaps
  have hsplit := Finset.card_filter_add_card_filter_not (s := D)
    (fun a => (E - a).Prime)
  rw [native_prime_donor_winners_eq D hA hD]
  omega

/-- Explicit strict-margin receiver for the full native square-stop budget. -/
theorem native_frame_escape_of_full_square_margin {A E Q L H : ℕ}
    (D : Finset ℕ) (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H,
      (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p)
    (margin : nativeSquareReciprocalCap Q L H existing < D.card) :
    (D.filter (fun a => a ∈ frameWinners A E)).Nonempty := by
  apply Finset.card_pos.mp
  have h := native_frame_full_square_budget D hA hD hs existing hcaps
  omega

end FiveUP.MUR.ReciprocalCofactor
