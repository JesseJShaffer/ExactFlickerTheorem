module

public import Goldbach.Research.PairedContinuation.NativeReducedAdmissionSchedule

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (derivedGeneratorFinset)

noncomputable section

theorem phaseWindowCount_mono_pred (f g : ℕ → Prop) (a n : ℕ)
    (hfg : ∀ k, f k → g k) : phaseWindowCount f a n ≤ phaseWindowCount g a n := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hin, hf⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hin, hfg (a + i) hf⟩

/-- Keep both physical phase gates while relaxing the two finite exclusion wheels. -/
def relaxedGroupedPhaseMask (E p r : ℕ) (S : Finset ℕ) : ℕ → Prop :=
  groupedPhaseMask E p r S ∅ ∅

theorem groupedPhaseMask_implies_relaxed (E p r : ℕ) (S L B : Finset ℕ) (k : ℕ) :
    groupedPhaseMask E p r S L B k → relaxedGroupedPhaseMask E p r S k := by
  intro h
  simpa only [relaxedGroupedPhaseMask, groupedPhaseMask, Finset.notMem_empty,
    false_implies, implies_true, true_and, and_true] using And.intro h.1 h.2.2.1

def shortReflectedVetoPeriod (r t : ℕ) : ℕ := Nat.lcm (Nat.lcm 12 r) t

theorem shortReflectedVetoPeriod_pos (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    0 < shortReflectedVetoPeriod r t :=
  Nat.lcm_pos (Nat.lcm_pos (by norm_num) hr) ht

theorem relaxedGroupedPhaseVeto_periodic (E p r t : ℕ) (S : Finset ℕ) :
    Function.Periodic
      (fun k => relaxedGroupedPhaseMask E p r S k ∧ (p * k) % t = E % t)
      (shortReflectedVetoPeriod r t) := by
  have hbase := Nat.dvd_lcm_left (Nat.lcm 12 r) t
  exact groupedPhaseMask_veto_periodic E p r _ t S ∅ ∅
    ((Nat.dvd_lcm_left 12 r).trans hbase) ((Nat.dvd_lcm_right 12 r).trans hbase)
    (fun u hu => False.elim (Finset.notMem_empty u hu))
    (fun u hu => False.elim (Finset.notMem_empty u hu)) (Nat.dvd_lcm_right _ _)

/-- Each veto receives the better of its exact-wheel and relaxed short-period upper bounds. -/
def phaseRefinedPeriodBound (f relaxed : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P n : ℕ) (period shortPeriod : ℕ → ℕ) : ℕ :=
  phaseCycleLower f a P n - ∑ t ∈ T,
    min (phaseCycleUpper (fun k => f k ∧ hit t k) a (period t) n)
      (phaseCycleUpper (fun k => relaxed k ∧ hit t k) a (shortPeriod t) n)

theorem phaseMixedPeriodBound_le_refined (f relaxed : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P n : ℕ) (period shortPeriod : ℕ → ℕ) :
    phaseMixedPeriodBound f hit T a P n period ≤
      phaseRefinedPeriodBound f relaxed hit T a P n period shortPeriod := by
  apply Nat.sub_le_sub_left
  exact Finset.sum_le_sum (fun _ _ => min_le_left _ _)

theorem phaseVetoFloor_refined_period_bound (f relaxed : ℕ → Prop)
    (hit : ℕ → ℕ → Prop) (T : Finset ℕ) (a P n : ℕ)
    (period shortPeriod : ℕ → ℕ) (hP : 0 < P) (hf : Function.Periodic f P)
    (hfg : ∀ k, f k → relaxed k)
    (hperiod : ∀ t ∈ T, 0 < period t)
    (hhit : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) (period t))
    (hshort : ∀ t ∈ T, 0 < shortPeriod t)
    (hrelaxed : ∀ t ∈ T,
      Function.Periodic (fun k => relaxed k ∧ hit t k) (shortPeriod t)) :
    phaseRefinedPeriodBound f relaxed hit T a P n period shortPeriod ≤
      phaseVetoFloor f hit T a n := by
  have hg := (phaseWindowCount_cycle_bounds f a P n hP hf).1
  have hv : (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a n) ≤
      ∑ t ∈ T,
        min (phaseCycleUpper (fun k => f k ∧ hit t k) a (period t) n)
          (phaseCycleUpper (fun k => relaxed k ∧ hit t k) a (shortPeriod t) n) := by
    apply Finset.sum_le_sum
    intro t ht
    apply le_min (phaseWindowCount_cycle_bounds _ a (period t) n (hperiod t ht) (hhit t ht)).2
    exact (phaseWindowCount_mono_pred _ _ a n
      (fun k hk => ⟨hfg k hk.1, hk.2⟩)).trans
        (phaseWindowCount_cycle_bounds _ a (shortPeriod t) n (hshort t ht) (hrelaxed t ht)).2
  exact (Nat.sub_le_sub_right hg _).trans (Nat.sub_le_sub_left hv _)

theorem physical_grouped_floor_ge_refined_period_bound (E L U p r P : ℕ)
    (S B : Finset ℕ) (hp : p.Prime) (hrpos : 0 < r)
    (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r)
    (hP : 0 < P) (h12 : 12 ∣ P) (hr : r ∣ P)
    (hL : ∀ t ∈ earlierPrimeSources p, t ∣ P) (hBP : ∀ t ∈ B, t ∣ P) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    phaseRefinedPeriodBound (groupedPhaseMask E p r S (earlierPrimeSources p) B)
      (relaxedGroupedPhaseMask E p r S) (fun t k => (p * k) % t = E % t)
      (earlierPrimeSources r \ B) a P n (Nat.lcm P) (shortReflectedVetoPeriod r) ≤
      groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
        (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) := by
  dsimp only
  rw [physical_grouped_floor_eq_phase_floor E L U p r S B hp hE hUE hB]
  apply phaseVetoFloor_refined_period_bound
  · exact hP
  · exact groupedPhaseMask_periodic E p r P S (earlierPrimeSources p) B h12 hr hL hBP
  · exact groupedPhaseMask_implies_relaxed E p r S (earlierPrimeSources p) B
  · intro t ht
    exact Nat.lcm_pos hP (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.pos
  · intro t _
    have hbase := Nat.dvd_lcm_left P t
    exact groupedPhaseMask_veto_periodic E p r (Nat.lcm P t) t S (earlierPrimeSources p) B
      (h12.trans hbase) (hr.trans hbase) (fun u hu => (hL u hu).trans hbase)
      (fun u hu => (hBP u hu).trans hbase) (Nat.dvd_lcm_right P t)
  · intro t ht
    exact shortReflectedVetoPeriod_pos r t hrpos
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.pos
  · intro t _
    exact relaxedGroupedPhaseVeto_periodic E p r t S

theorem physical_grouped_floor_ge_refined_active_bound (E L U p r : ℕ)
    (S B : Finset ℕ) (hp : p.Prime) (hr : r.Prime) (hpE : ¬ p ∣ E)
    (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r) :
    let A := activeReflectedBlock E p (earlierPrimeSources p) B
    let P := reducedGroupedPeriod r (earlierPrimeSources p) A
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    phaseRefinedPeriodBound (groupedPhaseMask E p r S (earlierPrimeSources p) A)
      (relaxedGroupedPhaseMask E p r S) (fun t k => (p * k) % t = E % t)
      (earlierPrimeSources r \ A) a P n (Nat.lcm P) (shortReflectedVetoPeriod r) ≤
      groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
        (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) := by
  dsimp only
  rw [physical_grouped_floor_active_block E L U p r S B hp hUE hpE]
  let A := activeReflectedBlock E p (earlierPrimeSources p) B
  have hA : A ⊆ earlierPrimeSources r := (activeReflectedBlock_subset E p _ B).trans hB
  obtain ⟨h12, hrP, hL, hAP⟩ := reducedGroupedPeriod_divisors r (earlierPrimeSources p) A
  apply physical_grouped_floor_ge_refined_period_bound E L U p r _ S A hp hr.pos hE hUE hA
  · apply reducedGroupedPeriod_pos r _ A hr.pos
    · intro t ht
      exact (Finset.mem_filter.mp ht).2.pos
    · intro t ht
      exact (Finset.mem_filter.mp (hA ht)).2.pos
  · exact h12
  · exact hrP
  · exact hL
  · exact hAP

def concreteRefinedRowGain (M p r : ℕ) (B : Finset ℕ) : ℕ :=
  if 5 ≤ p ∧ r * r ≤ 2 * M then
    let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
    let P := reducedGroupedPeriod r (earlierPrimeSources p) A
    let a := groupedCofactorLower 3 p
    let n := groupedCofactorUpper (2 * M) (M - 1) p r + 1 - a
    phaseRefinedPeriodBound
      (groupedPhaseMask (2 * M) p r (concreteCollisionResidues (2 * M) p)
        (earlierPrimeSources p) A)
      (relaxedGroupedPhaseMask (2 * M) p r (concreteCollisionResidues (2 * M) p))
      (fun t k => (p * k) % t = (2 * M) % t)
      (earlierPrimeSources r \ A) a P n (Nat.lcm P) (shortReflectedVetoPeriod r)
  else 0

def concreteRefinedOwnerGain (M q r : ℕ) (B : Finset ℕ) : ℕ :=
  ∑ p ∈ concreteEarlierOwners M q, concreteRefinedRowGain M p r B

def concreteGrowingRefinedGain (M q seed n : ℕ) (B : ℕ → Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    concreteRefinedOwnerGain M q (growingReflectedPrime seed (i + 1)) (B i)

theorem concreteReducedRowGain_le_refined (M p r : ℕ) (B : Finset ℕ) :
    concreteReducedRowGain M p r B ≤ concreteRefinedRowGain M p r B := by
  unfold concreteReducedRowGain concreteRefinedRowGain
  split_ifs
  · exact phaseMixedPeriodBound_le_refined _ _ _ _ _ _ _ _ _
  · exact le_rfl

theorem concreteReducedOwnerGain_le_refined (M q r : ℕ) (B : Finset ℕ) :
    concreteReducedOwnerGain M q r B ≤ concreteRefinedOwnerGain M q r B :=
  Finset.sum_le_sum (fun p _ => concreteReducedRowGain_le_refined M p r B)

theorem concreteGrowingReducedGain_le_refined (M q seed n : ℕ) (B : ℕ → Finset ℕ) :
    concreteGrowingReducedGain M q seed n B ≤ concreteGrowingRefinedGain M q seed n B :=
  Finset.sum_le_sum (fun i _ => concreteReducedOwnerGain_le_refined M q _ (B i))

theorem concrete_refined_row_gain_le_floor (M p r : ℕ) (B : Finset ℕ)
    (hp : p.Prime) (hr : r.Prime) (hpE : ¬ p ∣ 2 * M)
    (hB : B ⊆ earlierPrimeSources r) :
    concreteRefinedRowGain M p r B ≤
      groupedAdmissionFloor (concreteProperCredit M p r)
        (earlierPrimeSources r) B (fun t k => t ∣ 2 * M - p * k) := by
  unfold concreteRefinedRowGain
  split_ifs with h
  · have hUE : M - 1 ≤ 2 * M := (Nat.sub_le M 1).trans (by linarith)
    have hb := physical_grouped_floor_ge_refined_active_bound
      (2 * M) 3 (M - 1) p r (concreteCollisionResidues (2 * M) p) B
      hp hr hpE h.2 hUE hB
    simpa only [concreteProperCredit, concreteJointCofactors,
      ite_eq_right (not_lt.mpr h.1)] using hb
  · exact Nat.zero_le _

theorem concrete_native_refined_row_step (s : PnPlusOneEvolutionStep)
    (M p : ℕ) (B : Finset ℕ) (hp : p.Prime) (hpE : ¬ p ∣ 2 * M)
    (hB : B ⊆ derivedGeneratorFinset s.p_next) :
    concreteGroupedRowCap M p (derivedGeneratorFinset s.p_after) +
      concreteRefinedRowGain M p s.p_after B ≤
        concreteGroupedRowCap M p (derivedGeneratorFinset s.p_next) := by
  have hs := concrete_native_grouped_cap_step s M p B
  by_cases hp5 : 5 ≤ p
  · rw [Nat.sub_eq_zero_of_le
      (concrete_high_residual_le_inherited hp5 (derivedGeneratorFinset s.p_next)),
      Nat.sub_zero] at hs
    have hBearly : B ⊆ earlierPrimeSources s.p_after := by
      rwa [concrete_native_earlier_sources s]
    exact (Nat.add_le_add_left
      (concrete_refined_row_gain_le_floor M p s.p_after B hp s.hp_after hpE hBearly) _).trans hs
  · have hz : concreteRefinedRowGain M p s.p_after B = 0 := by
      simp [concreteRefinedRowGain, hp5]
    rw [hz, Nat.add_zero]
    exact (Nat.le_add_right _ _).trans hs

theorem concrete_native_refined_owner_step (s : PnPlusOneEvolutionStep)
    (M q : ℕ) (B : Finset ℕ) (hB : B ⊆ derivedGeneratorFinset s.p_next) :
    concreteEarlierGroupedCap M q (derivedGeneratorFinset s.p_after) +
      concreteRefinedOwnerGain M q s.p_after B ≤
        concreteEarlierGroupedCap M q (derivedGeneratorFinset s.p_next) := by
  unfold concreteEarlierGroupedCap concreteRefinedOwnerGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpbank, _, hpE⟩ := Finset.mem_filter.mp hp
  exact concrete_native_refined_row_step s M p B (Nat.mem_primesLE.mp hpbank).2 hpE hB

theorem concrete_growing_refined_budget_step (M q seed i : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : Finset ℕ)
    (hB : B ⊆ growingReflectedBank seed i) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed (i + 1)) +
      concreteRefinedOwnerGain M q (growingReflectedPrime seed (i + 1)) B ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed i) :=
  concrete_native_refined_owner_step (growingReflectedNativeStep seed hseed hseed3 i)
    M q B hB

theorem concrete_growing_refined_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingRefinedGain M q seed n B ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) := by
  induction n with
  | zero => simp [concreteGrowingRefinedGain]
  | succ n ih =>
    have hprev := ih (fun i hi => hB i (hi.trans (Nat.lt_succ_self n)))
    have hstep := concrete_growing_refined_budget_step M q seed n hseed hseed3
      (B n) (hB n (Nat.lt_succ_self n))
    rw [concreteGrowingRefinedGain, Finset.sum_range_succ]
    change concreteEarlierGroupedCap M q (growingReflectedBank seed (n + 1)) +
      (concreteGrowingRefinedGain M q seed n B +
        concreteRefinedOwnerGain M q (growingReflectedPrime seed (n + 1)) (B n)) ≤ _
    linarith

theorem concrete_growing_refined_gain_le_budget_drop (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i) :
    concreteGrowingRefinedGain M q seed n B ≤
      concreteEarlierGroupedCap M q (growingReflectedBank seed 0) -
        concreteEarlierGroupedCap M q (growingReflectedBank seed n) := by
  apply Nat.le_sub_of_add_le
  rw [Nat.add_comm]
  exact concrete_growing_refined_telescope M q seed n hseed hseed3 B hB

theorem concrete_full_growing_refined_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingRefinedGain M q seed n (growingReflectedBank seed) ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) :=
  concrete_growing_refined_telescope M q seed n hseed hseed3 (growingReflectedBank seed)
    (fun _ _ => Finset.Subset.refl _)

theorem concrete_growing_refined_square_horizon_prime_pair
    (M seed n : ℕ) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingRefinedGain M (canonicalSquareHorizonPrime M) seed n B) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_grouped_square_horizon_prime_pair M hM (growingReflectedBank seed n)
    (growingReflectedBank_prime seed n)
  have ht := concrete_growing_refined_telescope M (canonicalSquareHorizonPrime M) seed n
    hseed hseed3 B hB
  linarith

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
