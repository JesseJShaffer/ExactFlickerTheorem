module

public import Goldbach.Research.PairedContinuation.ShortPeriodVetoRefinement

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (derivedGeneratorFinset)

noncomputable section

/-- Missing lower-wheel sources are removed by finite groups of strikes. -/
def lowerOmissionHit (p : ℕ) (D : Finset ℕ) (k : ℕ) : Prop :=
  ∃ t ∈ D, (p * k) % t = 0

theorem groupedPhaseMask_mono_lower (E p r : ℕ) (S L L₀ B : Finset ℕ)
    (hL : L₀ ⊆ L) (k : ℕ) :
    groupedPhaseMask E p r S L B k → groupedPhaseMask E p r S L₀ B k := by
  rintro ⟨hS, hl, hr, hb⟩
  exact ⟨hS, fun t ht => hl t (hL ht), hr, hb⟩

theorem groupedPhaseMask_of_omission_clear (E p r : ℕ) (S L L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ)
    (hcover : ∀ t ∈ L \ L₀, ∃ j ∈ I, t ∈ D j) (k : ℕ)
    (hk : groupedPhaseMask E p r S L₀ B k)
    (hclear : ∀ j ∈ I, ¬ lowerOmissionHit p (D j) k) :
    groupedPhaseMask E p r S L B k := by
  classical
  refine ⟨hk.1, ?_, hk.2.2⟩
  intro t ht
  by_cases ht₀ : t ∈ L₀
  · exact hk.2.1 t ht₀
  · obtain ⟨j, hj, htj⟩ := hcover t (Finset.mem_sdiff.mpr ⟨ht, ht₀⟩)
    exact fun hz => hclear j hj ⟨t, htj, hz⟩

/-- A grouped union correction never subtracts less than the missing obstruction. -/
theorem phaseWindowCount_grouped_correction (f g : ℕ → Prop)
    (hit : ℕ → ℕ → Prop) (I : Finset ℕ) (a n : ℕ)
    (hclear : ∀ k, g k → (∀ j ∈ I, ¬ hit j k) → f k) :
    phaseWindowCount g a n - ∑ j ∈ I, phaseWindowCount (fun k => g k ∧ hit j k) a n ≤
      phaseWindowCount f a n := by
  classical
  let C := (Finset.range n).filter (fun i => g (a + i))
  let hits := fun j i => hit j (a + i)
  have h := groupedAdmissionFloor_le_clean C I ∅ hits
  rw [groupedAdmissionFloor_empty] at h
  have hsum : (∑ j ∈ I, (groupedVetoRow C hits j).card) =
      ∑ j ∈ I, phaseWindowCount (fun k => g k ∧ hit j k) a n := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [groupedVetoRow, C, hits, Finset.filter_filter, phaseWindowCount]
  rw [hsum] at h
  apply h.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiC, hclean⟩ := Finset.mem_filter.mp hi
  obtain ⟨hin, hg⟩ := Finset.mem_filter.mp hiC
  exact Finset.mem_filter.mpr ⟨hin, hclear (a + i) hg
    (fun j hj => hclean j (Finset.mem_inter.mpr ⟨hj, hj⟩))⟩

def phaseGroupedCorrectionLower (g : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (I : Finset ℕ) (a P n : ℕ) (period : ℕ → ℕ) : ℕ :=
  phaseCycleLower g a P n -
    ∑ j ∈ I, phaseCycleUpper (fun k => g k ∧ hit j k) a (period j) n

theorem phaseGroupedCorrectionLower_le_count (f g : ℕ → Prop)
    (hit : ℕ → ℕ → Prop) (I : Finset ℕ) (a P n : ℕ) (period : ℕ → ℕ)
    (hP : 0 < P) (hg : Function.Periodic g P)
    (hperiod : ∀ j ∈ I, 0 < period j)
    (hhit : ∀ j ∈ I, Function.Periodic (fun k => g k ∧ hit j k) (period j))
    (hclear : ∀ k, g k → (∀ j ∈ I, ¬ hit j k) → f k) :
    phaseGroupedCorrectionLower g hit I a P n period ≤ phaseWindowCount f a n := by
  have hl := (phaseWindowCount_cycle_bounds g a P n hP hg).1
  have hu : (∑ j ∈ I, phaseWindowCount (fun k => g k ∧ hit j k) a n) ≤
      ∑ j ∈ I, phaseCycleUpper (fun k => g k ∧ hit j k) a (period j) n :=
    Finset.sum_le_sum fun j hj =>
      (phaseWindowCount_cycle_bounds _ a (period j) n (hperiod j hj) (hhit j hj)).2
  exact ((Nat.sub_le_sub_right hl _).trans (Nat.sub_le_sub_left hu _)).trans
    (phaseWindowCount_grouped_correction f g hit I a n hclear)

private theorem lower_mul_mod_shift {P t : ℕ} (p k : ℕ) (ht : t ∣ P) :
    (p * (k + P)) % t = (p * k) % t := by
  simp only [Nat.mul_add, Nat.add_mod, Nat.mul_mod p P t, Nat.mod_eq_zero_of_dvd ht,
    Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

theorem groupedLowerOmission_periodic (E p r P : ℕ) (S L B D : Finset ℕ)
    (h12 : 12 ∣ P) (hr : r ∣ P) (hL : ∀ t ∈ L, t ∣ P)
    (hB : ∀ t ∈ B, t ∣ P) (hD : ∀ t ∈ D, t ∣ P) :
    Function.Periodic
      (fun k => groupedPhaseMask E p r S L B k ∧ lowerOmissionHit p D k) P := by
  intro k
  change (groupedPhaseMask E p r S L B (k + P) ∧ lowerOmissionHit p D (k + P)) = _
  rw [groupedPhaseMask_periodic E p r P S L B h12 hr hL hB k]
  congr 1
  apply propext
  constructor
  · rintro ⟨t, ht, hz⟩
    exact ⟨t, ht, by simpa only [lower_mul_mod_shift p k (hD t ht)] using hz⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨t, ht, by simpa only [lower_mul_mod_shift p k (hD t ht)] using hz⟩

/-- Full-wheel lower mass is retained beside the partial-wheel correction. -/
def phasePartialWheelLower (f g : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (I : Finset ℕ) (a P P₀ n : ℕ) (period : ℕ → ℕ) : ℕ :=
  max (phaseCycleLower f a P n) (phaseGroupedCorrectionLower g hit I a P₀ n period)

theorem phasePartialWheelLower_le_count (f g : ℕ → Prop)
    (hit : ℕ → ℕ → Prop) (I : Finset ℕ) (a P P₀ n : ℕ) (period : ℕ → ℕ)
    (hP : 0 < P) (hf : Function.Periodic f P)
    (hP₀ : 0 < P₀) (hg : Function.Periodic g P₀)
    (hperiod : ∀ j ∈ I, 0 < period j)
    (hhit : ∀ j ∈ I, Function.Periodic (fun k => g k ∧ hit j k) (period j))
    (hclear : ∀ k, g k → (∀ j ∈ I, ¬ hit j k) → f k) :
    phasePartialWheelLower f g hit I a P P₀ n period ≤ phaseWindowCount f a n :=
  max_le (phaseWindowCount_cycle_bounds f a P n hP hf).1
    (phaseGroupedCorrectionLower_le_count f g hit I a P₀ n period hP₀ hg hperiod hhit hclear)

/-- Three veto envelopes keep the best available count at each source. -/
def phasePartialWheelBound (f g relaxed : ℕ → Prop)
    (omission hit : ℕ → ℕ → Prop) (I T : Finset ℕ) (a P P₀ n : ℕ)
    (omitPeriod period smallPeriod shortPeriod : ℕ → ℕ) : ℕ :=
  phasePartialWheelLower f g omission I a P P₀ n omitPeriod - ∑ t ∈ T,
    min (min (phaseCycleUpper (fun k => f k ∧ hit t k) a (period t) n)
      (phaseCycleUpper (fun k => relaxed k ∧ hit t k) a (shortPeriod t) n))
      (phaseCycleUpper (fun k => g k ∧ hit t k) a (smallPeriod t) n)

theorem phaseRefinedPeriodBound_le_partial (f g relaxed : ℕ → Prop)
    (omission hit : ℕ → ℕ → Prop) (I T : Finset ℕ) (a P P₀ n : ℕ)
    (omitPeriod period smallPeriod shortPeriod : ℕ → ℕ) :
    phaseRefinedPeriodBound f relaxed hit T a P n period shortPeriod ≤
      phasePartialWheelBound f g relaxed omission hit I T a P P₀ n
        omitPeriod period smallPeriod shortPeriod := by
  have hl : phaseCycleLower f a P n ≤ phasePartialWheelLower f g omission I a P P₀ n omitPeriod :=
    le_max_left _ _
  have hu : (∑ t ∈ T,
      min (min (phaseCycleUpper (fun k => f k ∧ hit t k) a (period t) n)
        (phaseCycleUpper (fun k => relaxed k ∧ hit t k) a (shortPeriod t) n))
        (phaseCycleUpper (fun k => g k ∧ hit t k) a (smallPeriod t) n)) ≤
      ∑ t ∈ T, min (phaseCycleUpper (fun k => f k ∧ hit t k) a (period t) n)
        (phaseCycleUpper (fun k => relaxed k ∧ hit t k) a (shortPeriod t) n) :=
    Finset.sum_le_sum fun _ _ => min_le_left _ _
  exact (Nat.sub_le_sub_right hl _).trans (Nat.sub_le_sub_left hu _)

theorem phasePartialWheelBound_le_floor (f g relaxed : ℕ → Prop)
    (omission hit : ℕ → ℕ → Prop) (I T : Finset ℕ) (a P P₀ n : ℕ)
    (omitPeriod period smallPeriod shortPeriod : ℕ → ℕ)
    (hP : 0 < P) (hf : Function.Periodic f P)
    (hP₀ : 0 < P₀) (hg : Function.Periodic g P₀)
    (hop : ∀ j ∈ I, 0 < omitPeriod j)
    (homit : ∀ j ∈ I, Function.Periodic (fun k => g k ∧ omission j k) (omitPeriod j))
    (hclear : ∀ k, g k → (∀ j ∈ I, ¬ omission j k) → f k)
    (hfg : ∀ k, f k → g k) (hfr : ∀ k, f k → relaxed k)
    (hp : ∀ t ∈ T, 0 < period t)
    (hv : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) (period t))
    (hsp : ∀ t ∈ T, 0 < smallPeriod t)
    (hsv : ∀ t ∈ T, Function.Periodic (fun k => g k ∧ hit t k) (smallPeriod t))
    (hrp : ∀ t ∈ T, 0 < shortPeriod t)
    (hrv : ∀ t ∈ T, Function.Periodic (fun k => relaxed k ∧ hit t k) (shortPeriod t)) :
    phasePartialWheelBound f g relaxed omission hit I T a P P₀ n
      omitPeriod period smallPeriod shortPeriod ≤ phaseVetoFloor f hit T a n := by
  have hl := phasePartialWheelLower_le_count f g omission I a P P₀ n omitPeriod
    hP hf hP₀ hg hop homit hclear
  have hu : (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a n) ≤
      ∑ t ∈ T,
        min (min (phaseCycleUpper (fun k => f k ∧ hit t k) a (period t) n)
          (phaseCycleUpper (fun k => relaxed k ∧ hit t k) a (shortPeriod t) n))
          (phaseCycleUpper (fun k => g k ∧ hit t k) a (smallPeriod t) n) := by
    apply Finset.sum_le_sum
    intro t ht
    apply le_min
    · apply le_min (phaseWindowCount_cycle_bounds _ a (period t) n (hp t ht) (hv t ht)).2
      exact (phaseWindowCount_mono_pred _ _ a n (fun k hk => ⟨hfr k hk.1, hk.2⟩)).trans
        (phaseWindowCount_cycle_bounds _ a (shortPeriod t) n (hrp t ht) (hrv t ht)).2
    · exact (phaseWindowCount_mono_pred _ _ a n (fun k hk => ⟨hfg k hk.1, hk.2⟩)).trans
        (phaseWindowCount_cycle_bounds _ a (smallPeriod t) n (hsp t ht) (hsv t ht)).2
  exact (Nat.sub_le_sub_right hl _).trans (Nat.sub_le_sub_left hu _)

/-- A partial lower wheel supplies the small base period and all omission-group periods. -/
def groupedPartialWheelBound (E p r : ℕ) (S L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (a n : ℕ) : ℕ :=
  let L := earlierPrimeSources p
  let P := reducedGroupedPeriod r L B
  let P₀ := reducedGroupedPeriod r L₀ B
  phasePartialWheelBound (groupedPhaseMask E p r S L B)
    (groupedPhaseMask E p r S L₀ B) (relaxedGroupedPhaseMask E p r S)
    (fun j => lowerOmissionHit p (D j)) (fun t k => (p * k) % t = E % t)
    I (earlierPrimeSources r \ B) a P P₀ n
    (fun j => Nat.lcm P₀ (groupedPrimeWheel (D j)))
    (Nat.lcm P) (Nat.lcm P₀) (shortReflectedVetoPeriod r)

theorem groupedPartialWheelBound_nonregression (E p r : ℕ) (S L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (a n : ℕ) :
    let L := earlierPrimeSources p
    let P := reducedGroupedPeriod r L B
    phaseRefinedPeriodBound (groupedPhaseMask E p r S L B)
      (relaxedGroupedPhaseMask E p r S) (fun t k => (p * k) % t = E % t)
      (earlierPrimeSources r \ B) a P n (Nat.lcm P) (shortReflectedVetoPeriod r) ≤
        groupedPartialWheelBound E p r S L₀ B I D a n :=
  phaseRefinedPeriodBound_le_partial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem groupedPartialWheelBound_le_floor (E p r : ℕ) (S L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (a n : ℕ) (hr : r.Prime)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r)
    (hD : ∀ j ∈ I, D j ⊆ earlierPrimeSources p)
    (hcover : ∀ t ∈ earlierPrimeSources p \ L₀, ∃ j ∈ I, t ∈ D j) :
    groupedPartialWheelBound E p r S L₀ B I D a n ≤
      phaseVetoFloor (groupedPhaseMask E p r S (earlierPrimeSources p) B)
        (fun t k => (p * k) % t = E % t) (earlierPrimeSources r \ B) a n := by
  let P := reducedGroupedPeriod r (earlierPrimeSources p) B
  let P₀ := reducedGroupedPeriod r L₀ B
  have hLpos : ∀ t ∈ earlierPrimeSources p, 0 < t :=
    fun t ht => (Finset.mem_filter.mp ht).2.pos
  have hBpos : ∀ t ∈ B, 0 < t :=
    fun t ht => (Finset.mem_filter.mp (hB ht)).2.pos
  have hP : 0 < P := reducedGroupedPeriod_pos r _ B hr.pos hLpos hBpos
  have hP₀ : 0 < P₀ := reducedGroupedPeriod_pos r L₀ B hr.pos
    (fun t ht => hLpos t (hL₀ ht)) hBpos
  obtain ⟨h12, hrP, hLP, hBP⟩ := reducedGroupedPeriod_divisors r (earlierPrimeSources p) B
  obtain ⟨h12₀, hrP₀, hL₀P, hBP₀⟩ := reducedGroupedPeriod_divisors r L₀ B
  have hTpos : ∀ t ∈ earlierPrimeSources r \ B, 0 < t :=
    fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.pos
  apply phasePartialWheelBound_le_floor
  · exact hP
  · exact reducedGroupedPeriod_periodic E p r S (earlierPrimeSources p) B
  · exact hP₀
  · exact reducedGroupedPeriod_periodic E p r S L₀ B
  · intro j hj
    exact Nat.lcm_pos hP₀ (groupedPrimeWheel_pos (D j) (fun t ht => hLpos t (hD j hj ht)))
  · intro j _
    have hbase := Nat.dvd_lcm_left P₀ (groupedPrimeWheel (D j))
    apply groupedLowerOmission_periodic E p r _ S L₀ B (D j)
      (h12₀.trans hbase) (hrP₀.trans hbase)
      (fun t ht => (hL₀P t ht).trans hbase) (fun t ht => (hBP₀ t ht).trans hbase)
    intro t ht
    have hd : t ∣ groupedPrimeWheel (D j) := Finset.dvd_prod_of_mem (fun u : ℕ => u) ht
    exact hd.trans (Nat.dvd_lcm_right _ _)
  · exact groupedPhaseMask_of_omission_clear E p r S (earlierPrimeSources p) L₀ B I D hcover
  · exact groupedPhaseMask_mono_lower E p r S (earlierPrimeSources p) L₀ B hL₀
  · exact groupedPhaseMask_implies_relaxed E p r S (earlierPrimeSources p) B
  · intro t ht
    exact Nat.lcm_pos hP (hTpos t ht)
  · intro t _
    have hbase := Nat.dvd_lcm_left P t
    exact groupedPhaseMask_veto_periodic E p r _ t S (earlierPrimeSources p) B
      (h12.trans hbase) (hrP.trans hbase) (fun u hu => (hLP u hu).trans hbase)
      (fun u hu => (hBP u hu).trans hbase) (Nat.dvd_lcm_right _ _)
  · intro t ht
    exact Nat.lcm_pos hP₀ (hTpos t ht)
  · intro t _
    have hbase := Nat.dvd_lcm_left P₀ t
    exact groupedPhaseMask_veto_periodic E p r _ t S L₀ B
      (h12₀.trans hbase) (hrP₀.trans hbase) (fun u hu => (hL₀P u hu).trans hbase)
      (fun u hu => (hBP₀ u hu).trans hbase) (Nat.dvd_lcm_right _ _)
  · intro t ht
    exact shortReflectedVetoPeriod_pos r t hr.pos (hTpos t ht)
  · intro t _
    exact relaxedGroupedPhaseVeto_periodic E p r t S

/-- Reciprocal clipping and the original physical phase are unchanged. -/
theorem physical_grouped_floor_ge_partial_wheel (E L U p r : ℕ) (S L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (hp : p.Prime) (hr : r.Prime)
    (hE : r * r ≤ E) (hUE : U ≤ E)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r)
    (hD : ∀ j ∈ I, D j ⊆ earlierPrimeSources p)
    (hcover : ∀ t ∈ earlierPrimeSources p \ L₀, ∃ j ∈ I, t ∈ D j) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    groupedPartialWheelBound E p r S L₀ B I D a n ≤
      groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
        (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) := by
  dsimp only
  rw [physical_grouped_floor_eq_phase_floor E L U p r S B hp hE hUE hB]
  exact groupedPartialWheelBound_le_floor E p r S L₀ B I D _ _ hr hL₀ hB hD hcover

/-- A finite omitted source tail has a canonical singleton cover. -/
theorem missing_lower_sources_singleton_cover (L L₀ : Finset ℕ) :
    ∀ t ∈ L \ L₀, ∃ j ∈ L \ L₀, t ∈ ({j} : Finset ℕ) := by
  intro t ht
  exact ⟨t, ht, Finset.mem_singleton_self t⟩

def concreteShortWindowRowGain (M p r : ℕ) (L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) : ℕ :=
  if 5 ≤ p ∧ r * r ≤ 2 * M then
    let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
    let a := groupedCofactorLower 3 p
    let n := groupedCofactorUpper (2 * M) (M - 1) p r + 1 - a
    groupedPartialWheelBound (2 * M) p r (concreteCollisionResidues (2 * M) p)
      L₀ A I D a n
  else 0

theorem concreteRefinedRowGain_le_shortWindow (M p r : ℕ) (L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) :
    concreteRefinedRowGain M p r B ≤ concreteShortWindowRowGain M p r L₀ B I D := by
  unfold concreteRefinedRowGain concreteShortWindowRowGain
  split_ifs
  · exact groupedPartialWheelBound_nonregression _ _ _ _ _ _ _ _ _ _
  · exact le_rfl

theorem concrete_short_window_row_gain_le_floor (M p r : ℕ) (L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (hp : p.Prime) (hr : r.Prime) (hpE : ¬ p ∣ 2 * M)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r)
    (hD : ∀ j ∈ I, D j ⊆ earlierPrimeSources p)
    (hcover : ∀ t ∈ earlierPrimeSources p \ L₀, ∃ j ∈ I, t ∈ D j) :
    concreteShortWindowRowGain M p r L₀ B I D ≤
      groupedAdmissionFloor (concreteProperCredit M p r)
        (earlierPrimeSources r) B (fun t k => t ∣ 2 * M - p * k) := by
  unfold concreteShortWindowRowGain
  split_ifs with h
  · let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
    have hA : A ⊆ earlierPrimeSources r := (activeReflectedBlock_subset _ _ _ _).trans hB
    have hUE : M - 1 ≤ 2 * M := (Nat.sub_le M 1).trans (by linarith)
    have hb := physical_grouped_floor_ge_partial_wheel
      (2 * M) 3 (M - 1) p r (concreteCollisionResidues (2 * M) p) L₀ A I D
      hp hr h.2 hUE hL₀ hA hD hcover
    rw [← physical_grouped_floor_active_block (2 * M) 3 (M - 1) p r
      (concreteCollisionResidues (2 * M) p) B hp hUE hpE] at hb
    simpa only [concreteProperCredit, concreteJointCofactors,
      ite_eq_right (not_lt.mpr h.1)] using hb
  · exact Nat.zero_le _

theorem concrete_native_short_window_row_step (s : PnPlusOneEvolutionStep)
    (M p : ℕ) (L₀ B I : Finset ℕ) (D : ℕ → Finset ℕ)
    (hp : p.Prime) (hpE : ¬ p ∣ 2 * M)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ derivedGeneratorFinset s.p_next)
    (hD : ∀ j ∈ I, D j ⊆ earlierPrimeSources p)
    (hcover : ∀ t ∈ earlierPrimeSources p \ L₀, ∃ j ∈ I, t ∈ D j) :
    concreteGroupedRowCap M p (derivedGeneratorFinset s.p_after) +
      concreteShortWindowRowGain M p s.p_after L₀ B I D ≤
        concreteGroupedRowCap M p (derivedGeneratorFinset s.p_next) := by
  have hs := concrete_native_grouped_cap_step s M p B
  by_cases hp5 : 5 ≤ p
  · rw [Nat.sub_eq_zero_of_le
      (concrete_high_residual_le_inherited hp5 (derivedGeneratorFinset s.p_next)),
      Nat.sub_zero] at hs
    have hBearly : B ⊆ earlierPrimeSources s.p_after := by
      rwa [concrete_native_earlier_sources s]
    exact (Nat.add_le_add_left
      (concrete_short_window_row_gain_le_floor M p s.p_after L₀ B I D
        hp s.hp_after hpE hL₀ hBearly hD hcover) _).trans hs
  · have hz : concreteShortWindowRowGain M p s.p_after L₀ B I D = 0 := by
      simp [concreteShortWindowRowGain, hp5]
    rw [hz, Nat.add_zero]
    exact (Nat.le_add_right _ _).trans hs

def concreteShortWindowOwnerGain (M q r : ℕ) (B : Finset ℕ)
    (L₀ I : ℕ → Finset ℕ) (D : ℕ → ℕ → Finset ℕ) : ℕ :=
  ∑ p ∈ concreteEarlierOwners M q, concreteShortWindowRowGain M p r (L₀ p) B (I p) (D p)

def concreteGrowingShortWindowGain (M q seed n : ℕ) (B : ℕ → Finset ℕ)
    (L₀ I : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    concreteShortWindowOwnerGain M q (growingReflectedPrime seed (i + 1)) (B i) (L₀ i) (I i) (D i)

theorem concreteRefinedOwnerGain_le_shortWindow (M q r : ℕ) (B : Finset ℕ)
    (L₀ I : ℕ → Finset ℕ) (D : ℕ → ℕ → Finset ℕ) :
    concreteRefinedOwnerGain M q r B ≤ concreteShortWindowOwnerGain M q r B L₀ I D :=
  Finset.sum_le_sum fun p _ => concreteRefinedRowGain_le_shortWindow M p r (L₀ p) B (I p) (D p)

theorem concreteGrowingRefinedGain_le_shortWindow (M q seed n : ℕ) (B : ℕ → Finset ℕ)
    (L₀ I : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → Finset ℕ) :
    concreteGrowingRefinedGain M q seed n B ≤ concreteGrowingShortWindowGain M q seed n B L₀ I D :=
  Finset.sum_le_sum fun i _ => concreteRefinedOwnerGain_le_shortWindow M q _ (B i) (L₀ i) (I i) (D i)

theorem concrete_native_short_window_owner_step (s : PnPlusOneEvolutionStep)
    (M q : ℕ) (B : Finset ℕ) (L₀ I : ℕ → Finset ℕ) (D : ℕ → ℕ → Finset ℕ)
    (hB : B ⊆ derivedGeneratorFinset s.p_next)
    (hL₀ : ∀ p ∈ concreteEarlierOwners M q, L₀ p ⊆ earlierPrimeSources p)
    (hD : ∀ p ∈ concreteEarlierOwners M q, ∀ j ∈ I p, D p j ⊆ earlierPrimeSources p)
    (hcover : ∀ p ∈ concreteEarlierOwners M q,
      ∀ t ∈ earlierPrimeSources p \ L₀ p, ∃ j ∈ I p, t ∈ D p j) :
    concreteEarlierGroupedCap M q (derivedGeneratorFinset s.p_after) +
      concreteShortWindowOwnerGain M q s.p_after B L₀ I D ≤
        concreteEarlierGroupedCap M q (derivedGeneratorFinset s.p_next) := by
  unfold concreteEarlierGroupedCap concreteShortWindowOwnerGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpbank, _, hpE⟩ := Finset.mem_filter.mp hp
  exact concrete_native_short_window_row_step s M p (L₀ p) B (I p) (D p)
    (Nat.mem_primesLE.mp hpbank).2 hpE (hL₀ p hp) hB (hD p hp) (hcover p hp)

theorem concrete_growing_short_window_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (L₀ I : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q, L₀ i p ⊆ earlierPrimeSources p)
    (hD : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q,
      ∀ j ∈ I i p, D i p j ⊆ earlierPrimeSources p)
    (hcover : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q,
      ∀ t ∈ earlierPrimeSources p \ L₀ i p, ∃ j ∈ I i p, t ∈ D i p j) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingShortWindowGain M q seed n B L₀ I D ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) := by
  induction n with
  | zero => simp [concreteGrowingShortWindowGain]
  | succ n ih =>
    have hprev := ih (fun i hi => hB i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => hL₀ i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => hD i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => hcover i (hi.trans (Nat.lt_succ_self n)))
    have hstep := concrete_native_short_window_owner_step
      (growingReflectedNativeStep seed hseed hseed3 n) M q (B n) (L₀ n) (I n) (D n)
      (hB n (Nat.lt_succ_self n)) (hL₀ n (Nat.lt_succ_self n))
      (hD n (Nat.lt_succ_self n)) (hcover n (Nat.lt_succ_self n))
    rw [concreteGrowingShortWindowGain, Finset.sum_range_succ]
    change concreteEarlierGroupedCap M q (growingReflectedBank seed (n + 1)) +
      (concreteGrowingShortWindowGain M q seed n B L₀ I D +
        concreteShortWindowOwnerGain M q (growingReflectedPrime seed (n + 1))
          (B n) (L₀ n) (I n) (D n)) ≤ _
    change concreteEarlierGroupedCap M q (growingReflectedBank seed (n + 1)) +
      concreteShortWindowOwnerGain M q (growingReflectedPrime seed (n + 1))
        (B n) (L₀ n) (I n) (D n) ≤ concreteEarlierGroupedCap M q (growingReflectedBank seed n) at hstep
    linarith

def retainedLowerWheel (p z : ℕ) : Finset ℕ :=
  (earlierPrimeSources p).filter (fun t => t ≤ z)

def omittedLowerWheel (p z : ℕ) : Finset ℕ :=
  earlierPrimeSources p \ retainedLowerWheel p z

theorem retainedLowerWheel_subset (p z : ℕ) :
    retainedLowerWheel p z ⊆ earlierPrimeSources p := Finset.filter_subset _ _

theorem omittedLowerWheel_singleton_subset (p z : ℕ) (j : ℕ)
    (hj : j ∈ omittedLowerWheel p z) : ({j} : Finset ℕ) ⊆ earlierPrimeSources p := by
  intro t ht
  rw [Finset.mem_singleton] at ht
  subst t
  exact (Finset.mem_sdiff.mp hj).1

/-- The retained-wheel cutoff is freely chosen; all omission coverage is proved internally. -/
theorem concrete_growing_singleton_short_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingShortWindowGain M q seed n B
        (fun i p => retainedLowerWheel p (z i p))
        (fun i p => omittedLowerWheel p (z i p)) (fun _ _ j => {j}) ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) := by
  apply concrete_growing_short_window_telescope M q seed n hseed hseed3 B _ _ _ hB
  · intro i _ p _
    exact retainedLowerWheel_subset p (z i p)
  · intro i _ p _ j hj
    exact omittedLowerWheel_singleton_subset p (z i p) j hj
  · intro i _ p _
    exact missing_lower_sources_singleton_cover (earlierPrimeSources p) (retainedLowerWheel p (z i p))

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
