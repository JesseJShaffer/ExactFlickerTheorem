module

public import Goldbach.Research.PairedContinuation.NativeHardenedAdmissionSchedule
public import Goldbach.Research.PairedContinuation.NativeGroupedClockCover
public import Goldbach.Research.PairedContinuation.NativeOwnerSpeciesClips

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open PrimePulseGenerator.FTDMPrimeSourceGenerator (FTDMPrimeSource tdmEndpointPulse)

noncomputable section

/-- Lower labels lie below the owner; reflected labels carry a disjoint offset. -/
def nativeMixedClockSources (p : ℕ) (O T : Finset ℕ) : Finset ℕ :=
  O ∪ T.image (fun t => p + t)

def nativeMixedClockMod (p j : ℕ) : ℕ := if j < p then j else j - p

def nativeMixedClockOffset (E p j : ℕ) : ℤ := if j < p then 0 else -(E : ℤ)

theorem nativeMixedClock_lower (E p t k : ℕ) (ht : t < p) :
    ((nativeMixedClockMod p t : ℕ) : ℤ) ∣ (p : ℤ) * k + nativeMixedClockOffset E p t ↔
      t ∣ p * k := by
  simp only [nativeMixedClockMod, nativeMixedClockOffset, ite_eq_left ht]
  exact (nativeLowerStrike_iff_int p t k).symm

theorem nativeMixedClock_upper (E p t k : ℕ) :
    ((nativeMixedClockMod p (p + t) : ℕ) : ℤ) ∣
        (p : ℤ) * k + nativeMixedClockOffset E p (p + t) ↔
      (p * k) % t = E % t := by
  have hn : ¬ p + t < p := not_lt.mpr (Nat.le_add_right p t)
  simp only [nativeMixedClockMod, nativeMixedClockOffset, ite_eq_right hn,
    Nat.add_sub_cancel_left]
  exact (nativeReflectedCongruence_iff_int E p t k).symm

theorem nativeMixedClock_mod_pos (p : ℕ) (O T : Finset ℕ)
    (hOp : ∀ t ∈ O, t < p) (hO : ∀ t ∈ O, 0 < t) (hT : ∀ t ∈ T, 0 < t) :
    ∀ j ∈ nativeMixedClockSources p O T, 0 < nativeMixedClockMod p j := by
  classical
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · simpa only [nativeMixedClockMod, ite_eq_left (hOp j hj)] using hO j hj
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    have hn : ¬ p + t < p := not_lt.mpr (Nat.le_add_right p t)
    simpa only [nativeMixedClockMod, ite_eq_right hn, Nat.add_sub_cancel_left] using hT t ht

/-- Both signed arms remain present, including shared-source incompatibility. -/
theorem nativeMixedClock_clear_iff (E p k : ℕ) (O T : Finset ℕ)
    (hOp : ∀ t ∈ O, t < p) :
    (∀ j ∈ nativeMixedClockSources p O T,
      ¬ ((nativeMixedClockMod p j : ℕ) : ℤ) ∣ (p : ℤ) * k + nativeMixedClockOffset E p j) ↔
      (∀ t ∈ O, ¬ t ∣ p * k) ∧ (∀ t ∈ T, (p * k) % t ≠ E % t) := by
  classical
  constructor
  · intro h
    constructor
    · intro t ht hd
      exact h t (Finset.mem_union_left _ ht) ((nativeMixedClock_lower E p t k (hOp t ht)).mpr hd)
    · intro t ht hm
      exact h (p + t) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
        ((nativeMixedClock_upper E p t k).mpr hm)
  · rintro ⟨hO, hT⟩ j hj hd
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hO j hj ((nativeMixedClock_lower E p j k (hOp j hj)).mp hd)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
      exact hT t ht ((nativeMixedClock_upper E p t k).mp hd)

/-- Clearing both finite arms recovers the complete native ownership mask. -/
theorem nativeMixedGroupedMask_iff (E p r : ℕ) (S L₀ B : Finset ℕ)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) (k : ℕ) :
    (groupedPhaseMask E p r S L₀ B k ∧
      ∀ j ∈ nativeMixedClockSources p (earlierPrimeSources p \ L₀) (earlierPrimeSources r \ B),
        ¬ ((nativeMixedClockMod p j : ℕ) : ℤ) ∣
          (p : ℤ) * k + nativeMixedClockOffset E p j) ↔
      groupedPhaseMask E p r S (earlierPrimeSources p) (earlierPrimeSources r) k := by
  classical
  have hOp : ∀ t ∈ earlierPrimeSources p \ L₀, t < p :=
    fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1
  rw [nativeMixedClock_clear_iff E p k _ _ hOp]
  constructor
  · rintro ⟨hg, hO, hT⟩
    refine ⟨hg.1, ?_, hg.2.2.1, ?_⟩
    · intro t ht hz
      by_cases ht₀ : t ∈ L₀
      · exact hg.2.1 t ht₀ hz
      · exact hO t (Finset.mem_sdiff.mpr ⟨ht, ht₀⟩) (Nat.dvd_of_mod_eq_zero hz)
    · intro t ht hz
      by_cases htb : t ∈ B
      · exact hg.2.2.2 t htb hz
      · exact hT t (Finset.mem_sdiff.mpr ⟨ht, htb⟩) hz
  · intro hf
    refine ⟨⟨hf.1, fun t ht => hf.2.1 t (hL₀ ht), hf.2.2.1,
      fun t ht => hf.2.2.2 t (hB ht)⟩, ?_, ?_⟩
    · intro t ht hd
      exact hf.2.1 t (Finset.mem_sdiff.mp ht).1 (Nat.mod_eq_zero_of_dvd hd)
    · intro t ht
      exact hf.2.2.2 t (Finset.mem_sdiff.mp ht).1

/-- Exact native count after all omitted lower and reflected source constraints are cleared. -/
def nativeExactPhaseNovelty (E p r : ℕ) (S L₀ B : Finset ℕ) (a n : ℕ) : ℕ :=
  let g := groupedPhaseMask E p r S L₀ B
  let P := reducedGroupedPeriod r L₀ B
  nativePhaseBaseMass g a P n -
    nativeGroupedClockMass g
      (nativeMixedClockSources p (earlierPrimeSources p \ L₀) (earlierPrimeSources r \ B))
      (nativeMixedClockMod p) (nativeMixedClockOffset E p) a P n p

theorem nativeExactPhaseNovelty_eq_count (E p r : ℕ) (S L₀ B : Finset ℕ)
    (a n : ℕ) (hr : r.Prime)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) :
    nativeExactPhaseNovelty E p r S L₀ B a n =
      phaseWindowCount
        (groupedPhaseMask E p r S (earlierPrimeSources p) (earlierPrimeSources r)) a n := by
  let g := groupedPhaseMask E p r S L₀ B
  let P := reducedGroupedPeriod r L₀ B
  let T := nativeMixedClockSources p (earlierPrimeSources p \ L₀) (earlierPrimeSources r \ B)
  have hP : 0 < P := reducedGroupedPeriod_pos r L₀ B hr.pos
    (fun t ht => (Finset.mem_filter.mp (hL₀ ht)).2.pos)
    (fun t ht => (Finset.mem_filter.mp (hB ht)).2.pos)
  have hm : ∀ j ∈ T, 0 < nativeMixedClockMod p j :=
    nativeMixedClock_mod_pos p _ _
      (fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1)
      (fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.pos)
      (fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.pos)
  have h := phaseWindowCount_clear_eq_nativeGroupedClock g T
    (nativeMixedClockMod p) (nativeMixedClockOffset E p) a P n p hP hm
    (reducedGroupedPeriod_periodic E p r S L₀ B)
  calc
    nativeExactPhaseNovelty E p r S L₀ B a n =
        phaseWindowCount (fun k => g k ∧ ∀ j ∈ T,
          ¬ ((nativeMixedClockMod p j : ℕ) : ℤ) ∣
            (p : ℤ) * k + nativeMixedClockOffset E p j) a n := h.symm
    _ = _ := by
      congr 1
      funext k
      exact propext (nativeMixedGroupedMask_iff E p r S L₀ B hL₀ hB k)

/-- The exact clock count is the physical reflected-LPF novelty, with both clips retained. -/
theorem physical_clean_card_eq_native_exact (E L U p r : ℕ) (S L₀ B : Finset ℕ)
    (hp : p.Prime) (hr : r.Prime) (hE : r * r ≤ E) (hUE : U ≤ E)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    (groupedCleanCredit
      (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) (fun t k => t ∣ E - p * k)).card =
        nativeExactPhaseNovelty E p r S L₀ B a n := by
  dsimp only
  unfold groupedCleanCredit
  rw [grouped_physical_window_eq E L U p r S (earlierPrimeSources r)
    hp hE hUE (Finset.Subset.refl _), grouped_Icc_eq_length_window,
    grouped_window_card_eq_offsets]
  exact (nativeExactPhaseNovelty_eq_count E p r S L₀ B _ _ hr hL₀ hB).symm

theorem physicalProperCredit_empty_of_square_gt (J : Finset ℕ) (E p r : ℕ)
    (hE : E < r * r) : physicalProperCredit J E p r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hs := (Finset.mem_filter.mp hk).2.1
  exact hE.not_ge (hs.trans (Nat.sub_le E (p * k)))

/-- Retained wheels choose a counting decomposition of the same exact physical novelty. -/
def concreteExactClockRowGain (M p r : ℕ) (L₀ B : Finset ℕ) : ℕ :=
  if 5 ≤ p ∧ r * r ≤ 2 * M then
    let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
    let a := groupedCofactorLower 3 p
    let n := groupedCofactorUpper (2 * M) (M - 1) p r + 1 - a
    nativeExactPhaseNovelty (2 * M) p r (concreteCollisionResidues (2 * M) p) L₀ A a n
  else 0

theorem concreteExactClockRowGain_zero_of_low_owner (M p r : ℕ) (L₀ B : Finset ℕ)
    (hp : p < 5) : concreteExactClockRowGain M p r L₀ B = 0 := by
  simp [concreteExactClockRowGain, not_le.mpr hp]

theorem concrete_exact_clock_row_gain_eq_clean (M p r : ℕ) (L₀ B : Finset ℕ)
    (hp : p.Prime) (hr : r.Prime) (hp5 : 5 ≤ p)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) :
    concreteExactClockRowGain M p r L₀ B =
      (groupedCleanCredit (concreteProperCredit M p r) (earlierPrimeSources r)
        (fun t k => t ∣ 2 * M - p * k)).card := by
  unfold concreteExactClockRowGain
  by_cases hE : r * r ≤ 2 * M
  · rw [ite_eq_left ⟨hp5, hE⟩]
    let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
    have hA : A ⊆ earlierPrimeSources r := (activeReflectedBlock_subset _ _ _ _).trans hB
    have hUE : M - 1 ≤ 2 * M := (Nat.sub_le M 1).trans (by linarith)
    have h := physical_clean_card_eq_native_exact (2 * M) 3 (M - 1) p r
      (concreteCollisionResidues (2 * M) p) L₀ A hp hr hE hUE hL₀ hA
    simpa only [concreteProperCredit, concreteJointCofactors,
      ite_eq_right (not_lt.mpr hp5)] using h.symm
  · rw [ite_eq_right (fun h => hE h.2)]
    have hz := physicalProperCredit_empty_of_square_gt (concreteJointCofactors M p)
      (2 * M) p r (lt_of_not_ge hE)
    change 0 = (groupedCleanCredit
      (physicalProperCredit (concreteJointCofactors M p) (2 * M) p r)
      (earlierPrimeSources r) (fun t k => t ∣ 2 * M - p * k)).card
    rw [hz]
    simp [groupedCleanCredit, groupedSurvivors]

theorem concrete_exact_clock_row_gain_eq_lpf (M p r : ℕ) (L₀ B : Finset ℕ)
    (hp : p.Prime) (hr : r.Prime) (hp5 : 5 ≤ p)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) :
    concreteExactClockRowGain M p r L₀ B =
      ((concreteProperCredit M p r).filter (fun k => (2 * M - p * k).minFac = r)).card := by
  rw [concrete_exact_clock_row_gain_eq_clean M p r L₀ B hp hr hp5 hL₀ hB]
  exact congrArg Finset.card (physical_clean_reflected_lpf (concreteJointCofactors M p)
    (2 * M) p r hr)

theorem concreteExactClockRowGain_policy_independent (M p r : ℕ)
    (L₀ L₁ B D : Finset ℕ) (hp : p.Prime) (hr : r.Prime)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hL₁ : L₁ ⊆ earlierPrimeSources p)
    (hB : B ⊆ earlierPrimeSources r) (hD : D ⊆ earlierPrimeSources r) :
    concreteExactClockRowGain M p r L₀ B = concreteExactClockRowGain M p r L₁ D := by
  by_cases hp5 : 5 ≤ p
  · rw [concrete_exact_clock_row_gain_eq_clean M p r L₀ B hp hr hp5 hL₀ hB,
      concrete_exact_clock_row_gain_eq_clean M p r L₁ D hp hr hp5 hL₁ hD]
  · rw [concreteExactClockRowGain_zero_of_low_owner M p r L₀ B (lt_of_not_ge hp5),
      concreteExactClockRowGain_zero_of_low_owner M p r L₁ D (lt_of_not_ge hp5)]

theorem concreteNativeClockRowGain_le_exact (M p r : ℕ) (L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (t s : ℕ) (hp : p.Prime) (hr : r.Prime) (hpE : ¬ p ∣ 2 * M)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r)
    (hD : ∀ j ∈ I, D j ⊆ earlierPrimeSources p)
    (hcover : ∀ j ∈ earlierPrimeSources p \ L₀, ∃ i ∈ I, j ∈ D i) :
    concreteNativeClockRowGain M p r L₀ B I D t s ≤ concreteExactClockRowGain M p r L₀ B := by
  by_cases hp5 : 5 ≤ p
  · rw [concrete_exact_clock_row_gain_eq_clean M p r L₀ B hp hr hp5 hL₀ hB]
    exact (concrete_native_clock_row_gain_le_floor M p r L₀ B I D t s
      hp hr hpE hL₀ hB hD hcover).trans (groupedAdmissionFloor_le_clean _ _ _ _)
  · rw [concreteNativeClockRowGain_zero_of_low_owner M p r L₀ B I D t s
      (lt_of_not_ge hp5)]
    exact Nat.zero_le _

/-- The complete grouping receives the exact novelty; low-owner headroom remains intact. -/
theorem concrete_native_exact_clock_row_step (step : PnPlusOneEvolutionStep)
    (M p : ℕ) (L₀ B : Finset ℕ) (hp : p.Prime)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ derivedGeneratorFinset step.p_next) :
    concreteGroupedRowCap M p (derivedGeneratorFinset step.p_after) +
      concreteExactClockRowGain M p step.p_after L₀ B ≤
        concreteGroupedRowCap M p (derivedGeneratorFinset step.p_next) := by
  have h := concrete_native_grouped_cap_step step M p (earlierPrimeSources step.p_after)
  by_cases hp5 : 5 ≤ p
  · rw [Nat.sub_eq_zero_of_le
      (concrete_high_residual_le_inherited hp5 (derivedGeneratorFinset step.p_next)),
      Nat.sub_zero, groupedAdmissionFloor_full] at h
    have hBearly : B ⊆ earlierPrimeSources step.p_after := by
      rwa [concrete_native_earlier_sources step]
    rw [concrete_exact_clock_row_gain_eq_clean M p step.p_after L₀ B
      hp step.hp_after hp5 hL₀ hBearly]
    exact h
  · rw [concreteExactClockRowGain_zero_of_low_owner M p step.p_after L₀ B (lt_of_not_ge hp5),
      Nat.add_zero]
    exact (Nat.le_add_right _ _).trans h

def concreteExactClockOwnerGain (M q r : ℕ) (B : Finset ℕ)
    (L₀ : ℕ → Finset ℕ) : ℕ :=
  ∑ p ∈ concreteEarlierOwners M q, concreteExactClockRowGain M p r (L₀ p) B

def concreteGrowingExactClockGain (M q seed n : ℕ) (B : ℕ → Finset ℕ)
    (L₀ : ℕ → ℕ → Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    concreteExactClockOwnerGain M q (growingReflectedPrime seed (i + 1)) (B i) (L₀ i)

theorem concrete_native_exact_clock_owner_step (step : PnPlusOneEvolutionStep)
    (M q : ℕ) (B : Finset ℕ) (L₀ : ℕ → Finset ℕ)
    (hB : B ⊆ derivedGeneratorFinset step.p_next)
    (hL₀ : ∀ p ∈ concreteEarlierOwners M q, L₀ p ⊆ earlierPrimeSources p) :
    concreteEarlierGroupedCap M q (derivedGeneratorFinset step.p_after) +
      concreteExactClockOwnerGain M q step.p_after B L₀ ≤
        concreteEarlierGroupedCap M q (derivedGeneratorFinset step.p_next) := by
  unfold concreteEarlierGroupedCap concreteExactClockOwnerGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  exact concrete_native_exact_clock_row_step step M p (L₀ p) B
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2 (hL₀ p hp) hB

/-- Both overlap losses are removed before the exact finite path is telescoped. -/
theorem concrete_growing_exact_clock_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (L₀ : ℕ → ℕ → Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q, L₀ i p ⊆ earlierPrimeSources p) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingExactClockGain M q seed n B L₀ ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) := by
  induction n with
  | zero => simp [concreteGrowingExactClockGain]
  | succ n ih =>
    have hprev := ih (fun i hi => hB i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => hL₀ i (hi.trans (Nat.lt_succ_self n)))
    have hstep := concrete_native_exact_clock_owner_step
      (growingReflectedNativeStep seed hseed hseed3 n) M q (B n) (L₀ n)
      (hB n (Nat.lt_succ_self n)) (hL₀ n (Nat.lt_succ_self n))
    rw [concreteGrowingExactClockGain, Finset.sum_range_succ]
    change concreteEarlierGroupedCap M q (growingReflectedBank seed (n + 1)) +
      (concreteGrowingExactClockGain M q seed n B L₀ +
        concreteExactClockOwnerGain M q (growingReflectedPrime seed (n + 1))
          (B n) (L₀ n)) ≤ _
    change concreteEarlierGroupedCap M q (growingReflectedBank seed (n + 1)) +
      concreteExactClockOwnerGain M q (growingReflectedPrime seed (n + 1))
        (B n) (L₀ n) ≤ concreteEarlierGroupedCap M q (growingReflectedBank seed n) at hstep
    linarith

/-- A lower cutoff is a computation policy; every omitted source is restored internally. -/
theorem concrete_growing_retained_exact_clock_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (z : ℕ → ℕ → ℕ) (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingExactClockGain M q seed n B
        (fun i p => retainedLowerWheel p (z i p)) ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) :=
  concrete_growing_exact_clock_telescope M q seed n hseed hseed3 B _ hB
    (fun i _ p _ => retainedLowerWheel_subset p (z i p))

theorem concreteNativeClockOwnerGain_le_exact (M q r : ℕ) (B : Finset ℕ)
    (L₀ I : ℕ → Finset ℕ) (D : ℕ → ℕ → Finset ℕ) (t v : ℕ → ℕ)
    (hr : r.Prime) (hB : B ⊆ earlierPrimeSources r)
    (hL₀ : ∀ p ∈ concreteEarlierOwners M q, L₀ p ⊆ earlierPrimeSources p)
    (hD : ∀ p ∈ concreteEarlierOwners M q, ∀ j ∈ I p, D p j ⊆ earlierPrimeSources p)
    (hcover : ∀ p ∈ concreteEarlierOwners M q,
      ∀ j ∈ earlierPrimeSources p \ L₀ p, ∃ i ∈ I p, j ∈ D p i) :
    concreteNativeClockOwnerGain M q r B L₀ I D t v ≤
      concreteExactClockOwnerGain M q r B L₀ := by
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpbank, _, hpE⟩ := Finset.mem_filter.mp hp
  exact concreteNativeClockRowGain_le_exact M p r (L₀ p) B (I p) (D p) (t p) (v p)
    (Nat.mem_primesLE.mp hpbank).2 hr hpE (hL₀ p hp) hB (hD p hp) (hcover p hp)

theorem concreteGrowingNativeClockGain_le_exact (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (L₀ I : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → Finset ℕ)
    (t v : ℕ → ℕ → ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q, L₀ i p ⊆ earlierPrimeSources p)
    (hD : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q,
      ∀ j ∈ I i p, D i p j ⊆ earlierPrimeSources p)
    (hcover : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q,
      ∀ j ∈ earlierPrimeSources p \ L₀ i p, ∃ a ∈ I i p, j ∈ D i p a) :
    concreteGrowingNativeClockGain M q seed n B L₀ I D t v ≤
      concreteGrowingExactClockGain M q seed n B L₀ := by
  apply Finset.sum_le_sum
  intro i hi
  have hin := Finset.mem_range.mp hi
  let step := growingReflectedNativeStep seed hseed hseed3 i
  have hBearly : B i ⊆ earlierPrimeSources (growingReflectedPrime seed (i + 1)) := by
    change B i ⊆ earlierPrimeSources step.p_after
    rw [concrete_native_earlier_sources step]
    exact hB i hin
  exact concreteNativeClockOwnerGain_le_exact M q _ (B i) (L₀ i) (I i) (D i) (t i) (v i)
    step.hp_after hBearly (hL₀ i hin) (hD i hin) (hcover i hin)

/-- Exact novelty closes the receiver once the strict finite margin is proved. -/
theorem concrete_exact_clock_screened_prime_pair
    (M seed n : ℕ) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (L₀ : ℕ → ℕ → Finset ℕ) (T : Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      L₀ i p ⊆ earlierPrimeSources p)
    (hT : ∀ a ∈ T, a.Prime ∧ a ≤ M)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingExactClockGain M (canonicalSquareHorizonPrime M) seed n B L₀) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_phase_screened_square_horizon_prime_pair M hM
    (growingReflectedBank seed n) T (growingReflectedBank_prime seed n) hT
  have ht := concrete_growing_exact_clock_telescope M (canonicalSquareHorizonPrime M)
    seed n hseed hseed3 B L₀ hB hL₀
  linarith

/-- Both native endpoint pulses are obtained on the physical FTDM grid. -/
theorem concrete_exact_clock_screened_ftdm_pair
    (A M seed n : ℕ) (hA : 1 ≤ A) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (L₀ : ℕ → ℕ → Finset ℕ) (T : Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      L₀ i p ⊆ earlierPrimeSources p)
    (hT : ∀ a ∈ T, a.Prime ∧ a ≤ M)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingExactClockGain M (canonicalSquareHorizonPrime M) seed n B L₀) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧ tdmEndpointPulse (2 * M).sqrt R.p = 1 := by
  obtain ⟨a, g, hap, hgp, hsum, ha3, haM, hMg⟩ :=
    concrete_exact_clock_screened_prime_pair M seed n hM hseed hseed3 B L₀ T hB hL₀ hT hmargin
  exact physical_prime_pair_native_ftdm A hA hap hgp hsum ha3 haM hMg

/-- The owner-specific species budget feeds the same square-horizon receiver. -/
theorem concrete_native_owner_species_screened_prime_pair
    (M u : ℕ) (hM : 26 ≤ M) (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M)
    (hmargin : nativeOwnerSpeciesBudget M u <
      ((concretePromotionDonors M (canonicalSquareHorizonPrime M)).filter
        (fun g => (2 * M - g).Prime)).card) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g :=
  concrete_phase_screened_square_horizon_prime_pair M hM
    (derivedGeneratorFinset u) (derivedGeneratorFinset u)
    (fun _r hr => (mem_derivedGeneratorFinset_iff_prime.mp hr).2) (bounded_native_screen M u huM)
    ((canonical_native_owner_species_margin_iff M u hM hqu huM).mpr hmargin)

theorem concrete_native_owner_species_screened_ftdm_pair
    (A M u : ℕ) (hA : 1 ≤ A) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M)
    (hmargin : nativeOwnerSpeciesBudget M u <
      ((concretePromotionDonors M (canonicalSquareHorizonPrime M)).filter
        (fun g => (2 * M - g).Prime)).card) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧ tdmEndpointPulse (2 * M).sqrt R.p = 1 := by
  obtain ⟨a, g, hap, hgp, hsum, ha3, haM, hMg⟩ :=
    concrete_native_owner_species_screened_prime_pair M u hM hqu huM hmargin
  exact physical_prime_pair_native_ftdm A hA hap hgp hsum ha3 haM hMg

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
