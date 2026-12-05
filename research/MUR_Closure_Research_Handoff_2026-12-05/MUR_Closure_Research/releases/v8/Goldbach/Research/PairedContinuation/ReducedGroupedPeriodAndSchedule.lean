module

public import Goldbach.Research.PairedContinuation.GroupedPhaseGainBounds
public import Goldbach.Research.PairedContinuation.GroupedSquareHorizonReceiver

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff
    exists_unique_nextPrimeAboveCutoff IsNextPrimeAboveCutoff)

noncomputable section

/-- A sufficient phase period does not need a separate outer-owner factor. -/
def reducedGroupedPeriod (r : ℕ) (L B : Finset ℕ) : ℕ :=
  Nat.lcm 12 (Nat.lcm r (Nat.lcm (groupedPrimeWheel L) (groupedPrimeWheel B)))

theorem reducedGroupedPeriod_divisors (r : ℕ) (L B : Finset ℕ) :
    12 ∣ reducedGroupedPeriod r L B ∧ r ∣ reducedGroupedPeriod r L B ∧
      (∀ t ∈ L, t ∣ reducedGroupedPeriod r L B) ∧
      (∀ t ∈ B, t ∣ reducedGroupedPeriod r L B) := by
  unfold reducedGroupedPeriod
  have hr := Nat.dvd_lcm_right 12
    (Nat.lcm r (Nat.lcm (groupedPrimeWheel L) (groupedPrimeWheel B)))
  have hw := (Nat.dvd_lcm_right r
    (Nat.lcm (groupedPrimeWheel L) (groupedPrimeWheel B))).trans hr
  refine ⟨Nat.dvd_lcm_left _ _, (Nat.dvd_lcm_left r _).trans hr, ?_, ?_⟩
  · intro t ht
    have hd : t ∣ groupedPrimeWheel L := Finset.dvd_prod_of_mem (fun u : ℕ => u) ht
    exact (hd.trans (Nat.dvd_lcm_left _ _)).trans hw
  · intro t ht
    have hd : t ∣ groupedPrimeWheel B := Finset.dvd_prod_of_mem (fun u : ℕ => u) ht
    exact (hd.trans (Nat.dvd_lcm_right _ _)).trans hw

theorem groupedPrimeWheel_pos (T : Finset ℕ) (hT : ∀ t ∈ T, 0 < t) :
    0 < groupedPrimeWheel T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [groupedPrimeWheel]
  | @insert t T ht ih =>
    rw [groupedPrimeWheel, Finset.prod_insert ht]
    exact Nat.mul_pos (hT t (Finset.mem_insert_self t T))
      (ih (fun u hu => hT u (Finset.mem_insert_of_mem hu)))

theorem reducedGroupedPeriod_pos (r : ℕ) (L B : Finset ℕ) (hr : 0 < r)
    (hL : ∀ t ∈ L, 0 < t) (hB : ∀ t ∈ B, 0 < t) :
    0 < reducedGroupedPeriod r L B := by
  apply Nat.lcm_pos (by norm_num : 0 < 12)
  apply Nat.lcm_pos hr
  exact Nat.lcm_pos (groupedPrimeWheel_pos L hL) (groupedPrimeWheel_pos B hB)

theorem reducedGroupedPeriod_dvd_complete (p r : ℕ) (L B : Finset ℕ) :
    reducedGroupedPeriod r L B ∣ groupedCompletePeriod p r L B := by
  apply Nat.lcm_dvd
  · exact (groupedCompletePeriod_divisors p r L B).1
  · exact Nat.dvd_lcm_right _ _

theorem reducedGroupedPeriod_periodic (E p r : ℕ) (S L B : Finset ℕ) :
    Function.Periodic (groupedPhaseMask E p r S L B) (reducedGroupedPeriod r L B) := by
  obtain ⟨h12, hr, hL, hB⟩ := reducedGroupedPeriod_divisors r L B
  exact groupedPhaseMask_periodic E p r _ S L B h12 hr hL hB

/-- Sources already excluded by the lower wheel or by the outer owner are inactive. -/
def activeReflectedBlock (E p : ℕ) (L B : Finset ℕ) : Finset ℕ := by
  classical
  exact B.filter (fun t => t ≠ p ∧ ¬ (t ∈ L ∧ t ∣ E))

theorem activeReflectedBlock_subset (E p : ℕ) (L B : Finset ℕ) :
    activeReflectedBlock E p L B ⊆ B := Finset.filter_subset _ _

theorem groupedPhaseMask_active_block (E p r : ℕ) (S L B : Finset ℕ)
    (hpE : ¬ p ∣ E) :
    groupedPhaseMask E p r S L B =
      groupedPhaseMask E p r S L (activeReflectedBlock E p L B) := by
  classical
  funext k
  apply propext
  constructor
  · rintro ⟨hS, hL, hr, hB⟩
    exact ⟨hS, hL, hr, fun t ht => hB t (activeReflectedBlock_subset E p L B ht)⟩
  · rintro ⟨hS, hL, hr, hB⟩
    refine ⟨hS, hL, hr, ?_⟩
    intro t ht heq
    by_cases htp : t = p
    · subst t
      apply hpE
      apply Nat.dvd_of_mod_eq_zero
      rw [← heq]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right p k)
    · by_cases hres : t ∈ L ∧ t ∣ E
      · exact hL t hres.1 (heq.trans (Nat.mod_eq_zero_of_dvd hres.2))
      · exact hB t (Finset.mem_filter.mpr ⟨ht, htp, hres⟩) heq

/-- Erasing sources with empty veto rows preserves the grouped survivor set. -/
theorem groupedSurvivors_inert_erasure (C T B D : Finset ℕ) (hit : ℕ → ℕ → Prop)
    (hDB : D ⊆ B) (hinert : ∀ t ∈ B \ D, ∀ k ∈ C, ¬ hit t k) :
    groupedSurvivors C T B hit = groupedSurvivors C T D hit := by
  classical
  ext k
  simp only [groupedSurvivors, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun t ht => h t ⟨ht.1, hDB ht.2⟩⟩
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    intro t ht
    by_cases htD : t ∈ D
    · exact h t ⟨ht.1, htD⟩
    · exact hinert t (Finset.mem_sdiff.mpr ⟨ht.2, htD⟩) k hk

/-- The added residual terms are zero, so the whole admission floor is unchanged. -/
theorem groupedAdmissionFloor_inert_erasure (C T B D : Finset ℕ) (hit : ℕ → ℕ → Prop)
    (hDB : D ⊆ B) (hinert : ∀ t ∈ B \ D, ∀ k ∈ C, ¬ hit t k) :
    groupedAdmissionFloor C T B hit = groupedAdmissionFloor C T D hit := by
  classical
  unfold groupedAdmissionFloor
  rw [groupedSurvivors_inert_erasure C T B D hit hDB hinert]
  congr 1
  apply Finset.sum_subset
  · intro t ht
    obtain ⟨htT, htB⟩ := Finset.mem_sdiff.mp ht
    exact Finset.mem_sdiff.mpr ⟨htT, fun htD => htB (hDB htD)⟩
  · intro t ht hn
    obtain ⟨htT, htD⟩ := Finset.mem_sdiff.mp ht
    have htB : t ∈ B := by
      by_contra h
      exact hn (Finset.mem_sdiff.mpr ⟨htT, h⟩)
    have hz : groupedVetoRow (groupedSurvivors C T D hit) hit t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hkG, hhit⟩ := Finset.mem_filter.mp hk
      exact hinert t (Finset.mem_sdiff.mpr ⟨htB, htD⟩) k
        (Finset.mem_filter.mp hkG).1 hhit
    rw [hz, Finset.card_empty]

theorem physical_owned_inert_veto (E L U p r : ℕ) (S B : Finset ℕ)
    (hp : p.Prime) (hUE : U ≤ E) (hpE : ¬ p ∣ E) :
    ∀ t ∈ B \ activeReflectedBlock E p (earlierPrimeSources p) B,
      ∀ k ∈ physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r,
        ¬ t ∣ E - p * k := by
  classical
  intro t ht k hk hhit
  obtain ⟨htB, htA⟩ := Finset.mem_sdiff.mp ht
  have hkJ := (Finset.mem_filter.mp hk).1
  obtain ⟨hI, _, hmin⟩ := Finset.mem_filter.mp hkJ
  have hupper := (Finset.mem_Icc.mp hI).2
  have hpk : p * k ≤ E := by
    have h := (Nat.le_div_iff_mul_le hp.pos).mp hupper
    exact (by simpa only [Nat.mul_comm] using h : p * k ≤ U).trans hUE
  by_cases htp : t = p
  · subst t
    exact hpE ((Nat.dvd_sub_iff_left hpk (dvd_mul_right p k)).mp hhit)
  · have hres : t ∈ earlierPrimeSources p ∧ t ∣ E := by
      by_contra h
      exact htA (Finset.mem_filter.mpr ⟨htB, htp, h⟩)
    have hd : t ∣ p * k := (Nat.dvd_sub_iff_right hpk hres.2).mp hhit
    obtain ⟨htlt, htprime⟩ := Finset.mem_filter.mp hres.1
    have hle := Nat.minFac_le_of_dvd htprime.two_le hd
    rw [hmin] at hle
    exact (Finset.mem_range.mp htlt).not_ge hle

theorem physical_grouped_floor_active_block (E L U p r : ℕ) (S B : Finset ℕ)
    (hp : p.Prime) (hUE : U ≤ E) (hpE : ¬ p ∣ E) :
    groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) =
    groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) (activeReflectedBlock E p (earlierPrimeSources p) B)
        (fun t k => t ∣ E - p * k) :=
  groupedAdmissionFloor_inert_erasure _ _ _ _ _
    (activeReflectedBlock_subset E p (earlierPrimeSources p) B)
    (physical_owned_inert_veto E L U p r S B hp hUE hpE)

/-- This reduced finite bound is unconditional; its strict positivity remains a separate question. -/
theorem physical_grouped_floor_ge_reduced_active_bound (E L U p r : ℕ)
    (S B : Finset ℕ) (hp : p.Prime) (hr : r.Prime) (hpE : ¬ p ∣ E)
    (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r) :
    let A := activeReflectedBlock E p (earlierPrimeSources p) B
    let P := reducedGroupedPeriod r (earlierPrimeSources p) A
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    phaseMixedPeriodBound (groupedPhaseMask E p r S (earlierPrimeSources p) A)
      (fun t k => (p * k) % t = E % t) (earlierPrimeSources r \ A) a P n (Nat.lcm P) ≤
      groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
        (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) := by
  dsimp only
  rw [physical_grouped_floor_active_block E L U p r S B hp hUE hpE]
  let A := activeReflectedBlock E p (earlierPrimeSources p) B
  have hA : A ⊆ earlierPrimeSources r := (activeReflectedBlock_subset E p _ B).trans hB
  obtain ⟨h12, hrP, hL, hAP⟩ := reducedGroupedPeriod_divisors r (earlierPrimeSources p) A
  apply physical_grouped_floor_ge_mixed_period_bound E L U p r _ S A hp hE hUE hA
  · apply reducedGroupedPeriod_pos r _ A hr.pos
    · intro t ht
      exact (Finset.mem_filter.mp ht).2.pos
    · intro t ht
      exact (Finset.mem_filter.mp (hA ht)).2.pos
  · exact h12
  · exact hrP
  · exact hL
  · exact hAP

/-- The next source is selected from the native consecutive-prime theorem. -/
def nextReflectedPrime (q : ℕ) : ℕ :=
  Classical.choose (exists_unique_nextPrimeAboveCutoff q)

theorem nextReflectedPrime_spec (q : ℕ) : IsNextPrimeAboveCutoff q (nextReflectedPrime q) :=
  (Classical.choose_spec (exists_unique_nextPrimeAboveCutoff q)).1

def growingReflectedPrime (q : ℕ) : ℕ → ℕ
  | 0 => q
  | n + 1 => nextReflectedPrime (growingReflectedPrime q n)

theorem growingReflectedPrime_prime (q : ℕ) (hq : q.Prime) (n : ℕ) :
    (growingReflectedPrime q n).Prime := by
  cases n with
  | zero => exact hq
  | succ n => exact (nextReflectedPrime_spec (growingReflectedPrime q n)).1

theorem growingReflectedPrime_lt_next (q n : ℕ) :
    growingReflectedPrime q n < growingReflectedPrime q (n + 1) :=
  (nextReflectedPrime_spec (growingReflectedPrime q n)).2.1

theorem growingReflectedPrime_lower (q n : ℕ) : q + n ≤ growingReflectedPrime q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (Nat.succ_le_succ ih).trans (growingReflectedPrime_lt_next q n)

/-- No fixed source cutoff can contain this schedule. -/
theorem growingReflectedPrime_exceeds (q R : ℕ) (hq : 0 < q) :
    R < growingReflectedPrime q R := by
  have h := growingReflectedPrime_lower q R
  linarith

def growingReflectedNativeStep (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (n : ℕ) :
    PnPlusOneEvolutionStep := by
  let u := growingReflectedPrime q n
  have hu : u.Prime := growingReflectedPrime_prime q hq n
  have hu3 : 3 ≤ u := hq3.trans ((Nat.le_add_right q n).trans (growingReflectedPrime_lower q n))
  have hpred : u - 1 + 1 = u := Nat.sub_add_cancel (by linarith)
  have hnext := nextReflectedPrime_spec u
  exact
    { W_n := primorialUpTo (u - 1)
      p_next := u
      p_after := nextReflectedPrime u
      hW_pos := Nat.le_of_dvd (primorialUpTo_pos (u - 1))
        ((prime_dvd_primorialUpTo_iff Nat.prime_two).mpr (by linarith))
      hp_next := hu
      hp_after := hnext.1
      h_not_dvd := by
        intro hd
        have hle := (prime_dvd_primorialUpTo_iff hu).mp hd
        linarith
      h_primes_lt := by
        intro p hp hd
        have hle := (prime_dvd_primorialUpTo_iff hp).mp hd
        linarith
      h_lt := hnext.2.1
      h_adj := hnext.2.2 }

theorem growingReflectedNativeStep_before (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (n : ℕ) :
    (growingReflectedNativeStep q hq hq3 n).p_next = growingReflectedPrime q n := rfl

theorem growingReflectedNativeStep_after (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (n : ℕ) :
    (growingReflectedNativeStep q hq hq3 n).p_after = growingReflectedPrime q (n + 1) := rfl

def growingReflectedBank (q n : ℕ) : Finset ℕ :=
  derivedGeneratorFinset (growingReflectedPrime q n)

theorem growingReflectedBank_step (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (n : ℕ) :
    growingReflectedBank q (n + 1) =
      insert (growingReflectedPrime q (n + 1)) (growingReflectedBank q n) :=
  concrete_native_sources_step (growingReflectedNativeStep q hq hq3 n)

theorem growingReflectedBank_sources (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (n : ℕ) :
    earlierPrimeSources (growingReflectedPrime q (n + 1)) = growingReflectedBank q n :=
  concrete_native_earlier_sources (growingReflectedNativeStep q hq hq3 n)

theorem growingReflectedBank_mono (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (n : ℕ) :
    growingReflectedBank q n ⊆ growingReflectedBank q (n + 1) := by
  rw [growingReflectedBank_step q hq hq3 n]
  exact Finset.subset_insert _ _

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
