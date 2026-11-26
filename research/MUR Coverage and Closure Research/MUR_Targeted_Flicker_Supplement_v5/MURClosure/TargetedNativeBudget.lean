import MURClosure.TargetedFlicker
import MURClosure.NativeCofactorAdapter

/-!
# Target-sensitive full square-cutoff FTDM budgets

The carrier remains the actual image of the prime donor bank under reflection.
Every proper future source through the square cutoff is retained unless target
arithmetic proves its physical row empty. The quotient slot bound includes
cofactors of every rank. Existing row and physical-union bounds remain available.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WaveOwnerCount
  (futureSources ownerRows future_union)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
  (smallRootSurvivorSetRQ)

/-- Future sources whose proper upper rows can remain after target arithmetic. -/
def targetedNativeSources (E Q H : ℕ) : Finset ℕ :=
  (futureSources Q H).filter (fun p => ¬ p ∣ E)

/-- Reciprocal slot caps only for the retained physical source rows. -/
def targetedNativeSquareCap (E Q L H : ℕ) (existing : ℕ → ℕ) : ℕ :=
  ∑ p ∈ targetedNativeSources E Q H,
    min (existing p) (H / p + 1 - lowerCofactor L p)

/-- The part removed from the original numerical upper bound. -/
def removedNativeSquareCap (E Q L H : ℕ) (existing : ℕ → ℕ) : ℕ :=
  ∑ p ∈ (futureSources Q H).filter (fun p => p ∣ E),
    min (existing p) (H / p + 1 - lowerCofactor L p)

/-- The native endpoint row is exactly the reflection of its physical donor row. -/
theorem native_ownerRows_eq_reflected_strikes (E : ℕ) (D : Finset ℕ) (p : ℕ) :
    ownerRows (D.image (fun a => E - a)) p =
      (upperProperStrikeDonors E D p).image (fun a => E - a) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnS, hsq, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp hnS
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haD, hsq, hd⟩, rfl⟩
  · intro hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨haD, hsq, hd⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ haD, hsq, hd⟩

/-- A target-dividing source has no endpoint row when its only possible seed is absent. -/
theorem native_ownerRows_eq_empty_of_seed_absent (E : ℕ) (D : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hD : ∀ a ∈ D, a.Prime) (hseed : p ∉ D) :
    ownerRows (D.image (fun a => E - a)) p = ∅ := by
  rw [native_ownerRows_eq_reflected_strikes,
    upperProperStrikeDonors_eq_empty_of_seed_absent E D p hp hE hD hseed]
  simp only [Finset.image_empty]

/-- Coprimality excludes a target-dividing source directly on the same endpoint image. -/
theorem native_ownerRows_eq_empty_of_coprime (E : ℕ) (D : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hcop : ∀ a ∈ D, a.Coprime E) :
    ownerRows (D.image (fun a => E - a)) p = ∅ := by
  rw [native_ownerRows_eq_reflected_strikes,
    upperProperStrikeDonors_eq_empty_of_coprime E D p hp hE hcop]
  simp only [Finset.image_empty]

/-- Deleting only rows proved empty preserves the complete square-cutoff union. -/
theorem native_pruned_future_union {E Q L H : ℕ} (S : Finset ℕ)
    (hs : S ⊆ smallRootSurvivorSetRQ Q L H)
    (hdead : ∀ p ∈ futureSources Q H, p ∣ E → ownerRows S p = ∅) :
    (targetedNativeSources E Q H).biUnion (ownerRows S) =
      S.filter (fun n => ¬ n.Prime) := by
  rw [← future_union hs]
  ext n
  constructor
  · intro hn
    obtain ⟨p, hp, hn⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_filter.mp hp).1, hn⟩
  · intro hn
    obtain ⟨p, hp, hn⟩ := Finset.mem_biUnion.mp hn
    have hnot : ¬ p ∣ E := by
      intro hE
      rw [hdead p hp hE] at hn
      exact Finset.notMem_empty n hn
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hnot⟩, hn⟩

/-- Prime-donor seed exclusion gives exact coverage by the retained native sources. -/
theorem native_reflected_pruned_union_of_seed_absent {E Q L H : ℕ} (D : Finset ℕ)
    (hD : ∀ a ∈ D, a.Prime)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (hseed : ∀ p ∈ futureSources Q H, p ∣ E → p ∉ D) :
    (targetedNativeSources E Q H).biUnion
        (ownerRows (D.image (fun a => E - a))) =
      (D.image (fun a => E - a)).filter (fun n => ¬ n.Prime) := by
  apply native_pruned_future_union _ hs
  intro p hp hE
  exact native_ownerRows_eq_empty_of_seed_absent E D p
    (Finset.mem_filter.mp hp).2 hE hD (hseed p hp hE)

theorem native_reflected_pruned_union_of_coprime {E Q L H : ℕ} (D : Finset ℕ)
    (hcop : ∀ a ∈ D, a.Coprime E)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H) :
    (targetedNativeSources E Q H).biUnion
        (ownerRows (D.image (fun a => E - a))) =
      (D.image (fun a => E - a)).filter (fun n => ¬ n.Prime) := by
  apply native_pruned_future_union _ hs
  intro p hp hE
  exact native_ownerRows_eq_empty_of_coprime E D p (Finset.mem_filter.mp hp).2 hE hcop

/-- The numerical improvement is exactly the sum of the removed source caps. -/
theorem native_square_cap_eq_targeted_add_removed (E Q L H : ℕ) (existing : ℕ → ℕ) :
    nativeSquareReciprocalCap Q L H existing =
      targetedNativeSquareCap E Q L H existing + removedNativeSquareCap E Q L H existing := by
  unfold nativeSquareReciprocalCap targetedNativeSquareCap removedNativeSquareCap
    targetedNativeSources
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∣ E <;> simp [hp]

theorem targetedNativeSquareCap_le_original (E Q L H : ℕ) (existing : ℕ → ℕ) :
    targetedNativeSquareCap E Q L H existing ≤ nativeSquareReciprocalCap Q L H existing := by
  rw [native_square_cap_eq_targeted_add_removed E Q L H existing]
  exact Nat.le_add_right _ _

/-- Whenever a removed numerical allowance is positive, the pruned cap is strictly smaller. -/
theorem targetedNativeSquareCap_lt_original_of_removed_pos (E Q L H : ℕ)
    (existing : ℕ → ℕ) (hpos : 0 < removedNativeSquareCap E Q L H existing) :
    targetedNativeSquareCap E Q L H existing < nativeSquareReciprocalCap Q L H existing := by
  rw [native_square_cap_eq_targeted_add_removed E Q L H existing]
  exact Nat.lt_add_of_pos_right hpos

theorem targetedNativeSquareCap_min_le_original_min (E Q L H k : ℕ)
    (existing : ℕ → ℕ) :
    min k (targetedNativeSquareCap E Q L H existing) ≤
      min k (nativeSquareReciprocalCap Q L H existing) := by
  exact min_le_min_left k (targetedNativeSquareCap_le_original E Q L H existing)

/-- The complete composite loss set is bounded by actual retained rows, including all ranks. -/
theorem native_targeted_composite_card_le {E Q L H : ℕ} (S : Finset ℕ)
    (hs : S ⊆ smallRootSurvivorSetRQ Q L H) (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H, (ownerRows S p).card ≤ existing p)
    (hdead : ∀ p ∈ futureSources Q H, p ∣ E → ownerRows S p = ∅) :
    (S.filter (fun n => ¬ n.Prime)).card ≤ targetedNativeSquareCap E Q L H existing := by
  rw [← native_pruned_future_union S hs hdead]
  calc
    ((targetedNativeSources E Q H).biUnion (ownerRows S)).card ≤
        ∑ p ∈ targetedNativeSources E Q H, (ownerRows S p).card := Finset.card_biUnion_le
    _ ≤ targetedNativeSquareCap E Q L H existing := by
      apply Finset.sum_le_sum
      intro p hp
      have hpF := (Finset.mem_filter.mp hp).1
      exact native_square_owner_row_card_le_min S hs
        (Finset.mem_filter.mp hpF).2.pos (hcaps p hpF)

/-- Any sharper bound on the same physical union is preserved. -/
theorem native_targeted_composite_card_le_min {E Q L H k : ℕ} (S : Finset ℕ)
    (hs : S ⊆ smallRootSurvivorSetRQ Q L H) (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H, (ownerRows S p).card ≤ existing p)
    (hdead : ∀ p ∈ futureSources Q H, p ∣ E → ownerRows S p = ∅)
    (hk : (S.filter (fun n => ¬ n.Prime)).card ≤ k) :
    (S.filter (fun n => ¬ n.Prime)).card ≤
      min k (targetedNativeSquareCap E Q L H existing) := by
  exact le_min hk (native_targeted_composite_card_le S hs existing hcaps hdead)

private theorem reflected_filter_card (E : ℕ) (D : Finset ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hD : ∀ a ∈ D, a ≤ E) :
    ((D.image (fun a => E - a)).filter P).card =
      (D.filter (fun a => P (E - a))).card := by
  have hset : (D.image (fun a => E - a)).filter P =
      (D.filter (fun a => P (E - a))).image (fun a => E - a) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnS, hP⟩ := Finset.mem_filter.mp hn
      obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp hnS
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haD, hP⟩, rfl⟩
    · intro hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨haD, hP⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ haD, hP⟩
  rw [hset]
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  have haE := hD a (Finset.mem_filter.mp ha).1
  have hbE := hD b (Finset.mem_filter.mp hb).1
  calc
    a = E - (E - a) := (Nat.sub_sub_self haE).symm
    _ = E - (E - b) := congrArg (fun n => E - n) heq
    _ = b := Nat.sub_sub_self hbE

/-- Native winners and the full reflected composite set partition the original donor bank. -/
theorem native_prime_donor_reflected_composite_balance {A E : ℕ} (D : Finset ℕ)
    (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2) :
    (D.filter (fun a => a ∈ frameWinners A E)).card +
      ((D.image (fun a => E - a)).filter (fun n => ¬ n.Prime)).card = D.card := by
  rw [native_prime_donor_winners_eq D hA hD,
    reflected_filter_card E D (fun n => ¬ n.Prime)
      (fun a ha => (hD a ha).2.trans (Nat.div_le_self E 2))]
  exact Finset.card_filter_add_card_filter_not (s := D) (fun a => (E - a).Prime)

/-- An actual stronger loss bound on the same native bank, preserving a physical union cap. -/
theorem native_targeted_frame_budget_min_of_seed_absent {A E Q L H k : ℕ}
    (D : Finset ℕ) (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H,
      (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p)
    (hseed : ∀ p ∈ futureSources Q H, p ∣ E → p ∉ D)
    (hk : ((D.image (fun a => E - a)).filter (fun n => ¬ n.Prime)).card ≤ k) :
    D.card ≤ (D.filter (fun a => a ∈ frameWinners A E)).card +
      min k (targetedNativeSquareCap E Q L H existing) := by
  have hdead : ∀ p ∈ futureSources Q H, p ∣ E →
      ownerRows (D.image (fun a => E - a)) p = ∅ := by
    intro p hp hE
    exact native_ownerRows_eq_empty_of_seed_absent E D p (Finset.mem_filter.mp hp).2
      hE (fun a ha => (hD a ha).1) (hseed p hp hE)
  rw [← native_prime_donor_reflected_composite_balance D hA hD]
  exact Nat.add_le_add_left (native_targeted_composite_card_le_min _ hs existing hcaps hdead hk) _

/-- Coprime prime donors discharge target-dividing source deletion directly. -/
theorem native_targeted_frame_budget_min_of_coprime {A E Q L H k : ℕ}
    (D : Finset ℕ) (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H,
      (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p)
    (hcop : ∀ a ∈ D, a.Coprime E)
    (hk : ((D.image (fun a => E - a)).filter (fun n => ¬ n.Prime)).card ≤ k) :
    D.card ≤ (D.filter (fun a => a ∈ frameWinners A E)).card +
      min k (targetedNativeSquareCap E Q L H existing) := by
  have hdead : ∀ p ∈ futureSources Q H, p ∣ E →
      ownerRows (D.image (fun a => E - a)) p = ∅ := by
    intro p hp hE
    exact native_ownerRows_eq_empty_of_coprime E D p (Finset.mem_filter.mp hp).2 hE hcop
  rw [← native_prime_donor_reflected_composite_balance D hA hD]
  exact Nat.add_le_add_left (native_targeted_composite_card_le_min _ hs existing hcaps hdead hk) _

/-- The full square-cutoff native budget with every provably dead source removed. -/
theorem native_targeted_frame_full_square_budget {A E Q L H : ℕ}
    (D : Finset ℕ) (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H,
      (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p)
    (hseed : ∀ p ∈ futureSources Q H, p ∣ E → p ∉ D) :
    D.card ≤ (D.filter (fun a => a ∈ frameWinners A E)).card +
      targetedNativeSquareCap E Q L H existing := by
  have hbudget := native_targeted_frame_budget_min_of_seed_absent D hA hD hs existing hcaps hseed
    (native_square_composite_card_le _ hs existing hcaps)
  exact hbudget.trans (Nat.add_le_add_left (min_le_right _ _) _)

/-- A target-dividing source is charged at most for its own retained prime seed. -/
theorem native_ownerRows_card_le_seed_indicator (E : ℕ) (D : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hD : ∀ a ∈ D, a.Prime) :
    (ownerRows (D.image (fun a => E - a)) p).card ≤ if p ∈ D then 1 else 0 := by
  by_cases hseed : p ∈ D
  · rw [ite_eq_left hseed, native_ownerRows_eq_reflected_strikes]
    exact Finset.card_image_le.trans (card_upperProperStrikeDonors_le_one E D p hp hE hD)
  · rw [ite_eq_right hseed, native_ownerRows_eq_empty_of_seed_absent E D p hp hE hD hseed]
    exact Nat.zero_le _

/-- Keep the full donor bank: present resonant seeds cost at most one, absent seeds zero. -/
def nativeSeedAwareRowCap (E : ℕ) (D : Finset ℕ) (L H : ℕ)
    (existing : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p ∣ E then
    min (min (existing p) (H / p + 1 - lowerCofactor L p)) (if p ∈ D then 1 else 0)
  else min (existing p) (H / p + 1 - lowerCofactor L p)

def nativeSeedAwareSquareCap (E : ℕ) (D : Finset ℕ) (Q L H : ℕ)
    (existing : ℕ → ℕ) : ℕ :=
  ∑ p ∈ futureSources Q H, nativeSeedAwareRowCap E D L H existing p

/-- Three valid bounds on the same physical row are combined without deleting donors. -/
theorem native_seed_aware_row_card_le {E Q L H p : ℕ} (D : Finset ℕ)
    (hD : ∀ a ∈ D, a.Prime)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (hp : p.Prime) (existing : ℕ → ℕ)
    (hc : (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p) :
    (ownerRows (D.image (fun a => E - a)) p).card ≤
      nativeSeedAwareRowCap E D L H existing p := by
  have hbase := native_square_owner_row_card_le_min _ hs hp.pos hc
  unfold nativeSeedAwareRowCap
  by_cases hE : p ∣ E
  · rw [ite_eq_left hE]
    exact le_min hbase (native_ownerRows_card_le_seed_indicator E D p hp hE hD)
  · rw [ite_eq_right hE]
    exact hbase

theorem nativeSeedAwareSquareCap_le_original (E : ℕ) (D : Finset ℕ) (Q L H : ℕ)
    (existing : ℕ → ℕ) :
    nativeSeedAwareSquareCap E D Q L H existing ≤ nativeSquareReciprocalCap Q L H existing := by
  unfold nativeSeedAwareSquareCap nativeSquareReciprocalCap
  apply Finset.sum_le_sum
  intro p _
  unfold nativeSeedAwareRowCap
  by_cases hE : p ∣ E
  · rw [ite_eq_left hE]
    exact min_le_left _ _
  · rw [ite_eq_right hE]

theorem nativeSeedAwareSquareCap_min_le_original_min (E : ℕ) (D : Finset ℕ)
    (Q L H k : ℕ) (existing : ℕ → ℕ) :
    min k (nativeSeedAwareSquareCap E D Q L H existing) ≤
      min k (nativeSquareReciprocalCap Q L H existing) := by
  exact min_le_min_left k (nativeSeedAwareSquareCap_le_original E D Q L H existing)

/-- The seed-aware bound recovers source deletion exactly when all resonant seeds are absent. -/
theorem nativeSeedAwareSquareCap_eq_targeted_of_seed_absent (E : ℕ) (D : Finset ℕ)
    (Q L H : ℕ) (existing : ℕ → ℕ)
    (hseed : ∀ p ∈ futureSources Q H, p ∣ E → p ∉ D) :
    nativeSeedAwareSquareCap E D Q L H existing = targetedNativeSquareCap E Q L H existing := by
  unfold nativeSeedAwareSquareCap targetedNativeSquareCap targetedNativeSources
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hE : p ∣ E
  · simp only [nativeSeedAwareRowCap, hE, ite_true, hseed p hp hE, ite_false, Nat.min_zero,
      not_true_eq_false]
  · simp only [nativeSeedAwareRowCap, hE, ite_false, not_false_eq_true, ite_true]

/-- Every reflected composite is covered at the native square cutoff with seed-aware row costs. -/
theorem native_seed_aware_composite_card_le {E Q L H : ℕ} (D : Finset ℕ)
    (hD : ∀ a ∈ D, a.Prime)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H,
      (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p) :
    ((D.image (fun a => E - a)).filter (fun n => ¬ n.Prime)).card ≤
      nativeSeedAwareSquareCap E D Q L H existing := by
  rw [← future_union hs]
  calc
    ((futureSources Q H).biUnion (ownerRows (D.image (fun a => E - a)))).card ≤
        ∑ p ∈ futureSources Q H, (ownerRows (D.image (fun a => E - a)) p).card :=
      Finset.card_biUnion_le
    _ ≤ nativeSeedAwareSquareCap E D Q L H existing := by
      apply Finset.sum_le_sum
      intro p hp
      exact native_seed_aware_row_card_le D hD hs (Finset.mem_filter.mp hp).2 existing (hcaps p hp)

/-- The full prime donor bank retains its seed rows and any sharper physical-union estimate. -/
theorem native_seed_aware_frame_budget_min {A E Q L H k : ℕ}
    (D : Finset ℕ) (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H,
      (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p)
    (hk : ((D.image (fun a => E - a)).filter (fun n => ¬ n.Prime)).card ≤ k) :
    D.card ≤ (D.filter (fun a => a ∈ frameWinners A E)).card +
      min k (nativeSeedAwareSquareCap E D Q L H existing) := by
  rw [← native_prime_donor_reflected_composite_balance D hA hD]
  exact Nat.add_le_add_left
    (le_min hk (native_seed_aware_composite_card_le D (fun a ha => (hD a ha).1) hs existing hcaps)) _

/-- No coprime-donor restriction is required for the seed-aware full square-cutoff budget. -/
theorem native_seed_aware_frame_full_square_budget {A E Q L H : ℕ}
    (D : Finset ℕ) (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hs : D.image (fun a => E - a) ⊆ smallRootSurvivorSetRQ Q L H)
    (existing : ℕ → ℕ)
    (hcaps : ∀ p ∈ futureSources Q H,
      (ownerRows (D.image (fun a => E - a)) p).card ≤ existing p) :
    D.card ≤ (D.filter (fun a => a ∈ frameWinners A E)).card +
      nativeSeedAwareSquareCap E D Q L H existing := by
  rw [← native_prime_donor_reflected_composite_balance D hA hD]
  exact Nat.add_le_add_left
    (native_seed_aware_composite_card_le D (fun a ha => (hD a ha).1) hs existing hcaps) _

end FiveUP.MUR.ReciprocalCofactor
