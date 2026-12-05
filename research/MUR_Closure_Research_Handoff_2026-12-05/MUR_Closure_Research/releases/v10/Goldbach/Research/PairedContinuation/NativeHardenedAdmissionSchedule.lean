module

public import Goldbach.Research.PairedContinuation.NativeClockGroupedAdmission
public import Goldbach.Research.PairedContinuation.NativeSpeciesSelectedObstruction
public import Goldbach.Research.PairedContinuation.JointScreenedClosureReceiver

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open PrimePulseGenerator.FTDMPrimeSourceGenerator (FTDMPrimeSource tdmEndpointPulse)

noncomputable section

/-- Each owner chooses its own pair while retaining its complete lower omission policy. -/
def concreteNativeClockOwnerGain (M q r : ℕ) (B : Finset ℕ)
    (L₀ I : ℕ → Finset ℕ) (D : ℕ → ℕ → Finset ℕ) (t v : ℕ → ℕ) : ℕ :=
  ∑ p ∈ concreteEarlierOwners M q,
    concreteNativeClockRowGain M p r (L₀ p) B (I p) (D p) (t p) (v p)

/-- The reflected index and the lower owner may both change the selected pair. -/
def concreteGrowingNativeClockGain (M q seed n : ℕ) (B : ℕ → Finset ℕ)
    (L₀ I : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → Finset ℕ)
    (t v : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    concreteNativeClockOwnerGain M q (growingReflectedPrime seed (i + 1))
      (B i) (L₀ i) (I i) (D i) (t i) (v i)

theorem concreteShortWindowOwnerGain_le_nativeClock (M q r : ℕ) (B : Finset ℕ)
    (L₀ I : ℕ → Finset ℕ) (D : ℕ → ℕ → Finset ℕ) (t v : ℕ → ℕ) :
    concreteShortWindowOwnerGain M q r B L₀ I D ≤
      concreteNativeClockOwnerGain M q r B L₀ I D t v :=
  Finset.sum_le_sum (fun p _ =>
    concreteShortWindowRowGain_le_nativeClock M p r (L₀ p) B (I p) (D p) (t p) (v p))

theorem concreteGrowingShortWindowGain_le_nativeClock (M q seed n : ℕ)
    (B : ℕ → Finset ℕ) (L₀ I : ℕ → ℕ → Finset ℕ)
    (D : ℕ → ℕ → ℕ → Finset ℕ) (t v : ℕ → ℕ → ℕ) :
    concreteGrowingShortWindowGain M q seed n B L₀ I D ≤
      concreteGrowingNativeClockGain M q seed n B L₀ I D t v :=
  Finset.sum_le_sum (fun i _ =>
    concreteShortWindowOwnerGain_le_nativeClock M q _ (B i) (L₀ i) (I i) (D i) (t i) (v i))

/-- The grouped-cap headroom is zero on high owners; low owners have zero new gain. -/
theorem concrete_native_clock_row_step (step : PnPlusOneEvolutionStep)
    (M p : ℕ) (L₀ B I : Finset ℕ) (D : ℕ → Finset ℕ) (t v : ℕ)
    (hp : p.Prime) (hpE : ¬ p ∣ 2 * M)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ derivedGeneratorFinset step.p_next)
    (hD : ∀ j ∈ I, D j ⊆ earlierPrimeSources p)
    (hcover : ∀ j ∈ earlierPrimeSources p \ L₀, ∃ i ∈ I, j ∈ D i) :
    concreteGroupedRowCap M p (derivedGeneratorFinset step.p_after) +
      concreteNativeClockRowGain M p step.p_after L₀ B I D t v ≤
        concreteGroupedRowCap M p (derivedGeneratorFinset step.p_next) := by
  have hs := concrete_native_grouped_cap_step step M p B
  by_cases hp5 : 5 ≤ p
  · rw [Nat.sub_eq_zero_of_le
      (concrete_high_residual_le_inherited hp5 (derivedGeneratorFinset step.p_next)),
      Nat.sub_zero] at hs
    have hBearly : B ⊆ earlierPrimeSources step.p_after := by
      rwa [concrete_native_earlier_sources step]
    exact (Nat.add_le_add_left
      (concrete_native_clock_row_gain_le_floor M p step.p_after L₀ B I D t v
        hp step.hp_after hpE hL₀ hBearly hD hcover) _).trans hs
  · rw [concreteNativeClockRowGain_zero_of_low_owner M p step.p_after L₀ B I D t v
      (lt_of_not_ge hp5), Nat.add_zero]
    exact (Nat.le_add_right _ _).trans hs

theorem concrete_native_clock_owner_step (step : PnPlusOneEvolutionStep)
    (M q : ℕ) (B : Finset ℕ) (L₀ I : ℕ → Finset ℕ)
    (D : ℕ → ℕ → Finset ℕ) (t v : ℕ → ℕ)
    (hB : B ⊆ derivedGeneratorFinset step.p_next)
    (hL₀ : ∀ p ∈ concreteEarlierOwners M q, L₀ p ⊆ earlierPrimeSources p)
    (hD : ∀ p ∈ concreteEarlierOwners M q, ∀ j ∈ I p, D p j ⊆ earlierPrimeSources p)
    (hcover : ∀ p ∈ concreteEarlierOwners M q,
      ∀ j ∈ earlierPrimeSources p \ L₀ p, ∃ i ∈ I p, j ∈ D p i) :
    concreteEarlierGroupedCap M q (derivedGeneratorFinset step.p_after) +
      concreteNativeClockOwnerGain M q step.p_after B L₀ I D t v ≤
        concreteEarlierGroupedCap M q (derivedGeneratorFinset step.p_next) := by
  unfold concreteEarlierGroupedCap concreteNativeClockOwnerGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpbank, _, hpE⟩ := Finset.mem_filter.mp hp
  exact concrete_native_clock_row_step step M p (L₀ p) B (I p) (D p) (t p) (v p)
    (Nat.mem_primesLE.mp hpbank).2 hpE (hL₀ p hp) hB (hD p hp) (hcover p hp)

/-- A finite native source path spends only actual grouped-cap decreases. -/
theorem concrete_growing_native_clock_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (L₀ I : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → Finset ℕ)
    (t v : ℕ → ℕ → ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q, L₀ i p ⊆ earlierPrimeSources p)
    (hD : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q,
      ∀ j ∈ I i p, D i p j ⊆ earlierPrimeSources p)
    (hcover : ∀ i < n, ∀ p ∈ concreteEarlierOwners M q,
      ∀ j ∈ earlierPrimeSources p \ L₀ i p, ∃ a ∈ I i p, j ∈ D i p a) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingNativeClockGain M q seed n B L₀ I D t v ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) := by
  induction n with
  | zero => simp [concreteGrowingNativeClockGain]
  | succ n ih =>
    have hprev := ih (fun i hi => hB i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => hL₀ i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => hD i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => hcover i (hi.trans (Nat.lt_succ_self n)))
    have hstep := concrete_native_clock_owner_step
      (growingReflectedNativeStep seed hseed hseed3 n) M q (B n) (L₀ n) (I n) (D n) (t n) (v n)
      (hB n (Nat.lt_succ_self n)) (hL₀ n (Nat.lt_succ_self n))
      (hD n (Nat.lt_succ_self n)) (hcover n (Nat.lt_succ_self n))
    rw [concreteGrowingNativeClockGain, Finset.sum_range_succ]
    change concreteEarlierGroupedCap M q (growingReflectedBank seed (n + 1)) +
      (concreteGrowingNativeClockGain M q seed n B L₀ I D t v +
        concreteNativeClockOwnerGain M q (growingReflectedPrime seed (n + 1))
          (B n) (L₀ n) (I n) (D n) (t n) (v n)) ≤ _
    change concreteEarlierGroupedCap M q (growingReflectedBank seed (n + 1)) +
      concreteNativeClockOwnerGain M q (growingReflectedPrime seed (n + 1))
        (B n) (L₀ n) (I n) (D n) (t n) (v n) ≤
      concreteEarlierGroupedCap M q (growingReflectedBank seed n) at hstep
    linarith

/-- The retained cutoff is arbitrary; the canonical omission cover is proved internally. -/
theorem concrete_growing_singleton_native_clock_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (z t v : ℕ → ℕ → ℕ) (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingNativeClockGain M q seed n B
        (fun i p => retainedLowerWheel p (z i p))
        (fun i p => omittedLowerWheel p (z i p)) (fun _ _ j => {j}) t v ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) := by
  apply concrete_growing_native_clock_telescope M q seed n hseed hseed3 B _ _ _ t v hB
  · intro i _ p _
    exact retainedLowerWheel_subset p (z i p)
  · intro i _ p _ j hj
    exact omittedLowerWheel_singleton_subset p (z i p) j hj
  · intro i _ p _
    exact missing_lower_sources_singleton_cover (earlierPrimeSources p) (retainedLowerWheel p (z i p))

theorem native_clock_screened_margin_of_short_window
    (M seed n : ℕ) (B : ℕ → Finset ℕ) (L₀ I : ℕ → ℕ → Finset ℕ)
    (D : ℕ → ℕ → ℕ → Finset ℕ) (t v : ℕ → ℕ → ℕ) (T : Finset ℕ)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingShortWindowGain M (canonicalSquareHorizonPrime M) seed n B L₀ I D) :
    concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
      phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
        (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
          concreteGrowingNativeClockGain M (canonicalSquareHorizonPrime M) seed n B L₀ I D t v :=
  hmargin.trans_le (Nat.add_le_add_left
    (concreteGrowingShortWindowGain_le_nativeClock M (canonicalSquareHorizonPrime M)
      seed n B L₀ I D t v) _)

/-- The strict numerical margin remains an explicit obligation. -/
theorem concrete_native_clock_screened_prime_pair
    (M seed n : ℕ) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (L₀ I : ℕ → ℕ → Finset ℕ)
    (D : ℕ → ℕ → ℕ → Finset ℕ) (t v : ℕ → ℕ → ℕ) (T : Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      L₀ i p ⊆ earlierPrimeSources p)
    (hD : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      ∀ j ∈ I i p, D i p j ⊆ earlierPrimeSources p)
    (hcover : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      ∀ j ∈ earlierPrimeSources p \ L₀ i p, ∃ a ∈ I i p, j ∈ D i p a)
    (hT : ∀ a ∈ T, a.Prime ∧ a ≤ M)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingNativeClockGain M (canonicalSquareHorizonPrime M) seed n B L₀ I D t v) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_phase_screened_square_horizon_prime_pair M hM
    (growingReflectedBank seed n) T (growingReflectedBank_prime seed n) hT
  have ht := concrete_growing_native_clock_telescope M (canonicalSquareHorizonPrime M)
    seed n hseed hseed3 B L₀ I D t v hB hL₀ hD hcover
  linarith

theorem concrete_singleton_native_clock_screened_prime_pair
    (M seed n : ℕ) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (z t v : ℕ → ℕ → ℕ) (T : Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hT : ∀ a ∈ T, a.Prime ∧ a ≤ M)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingNativeClockGain M (canonicalSquareHorizonPrime M) seed n B
              (fun i p => retainedLowerWheel p (z i p))
              (fun i p => omittedLowerWheel p (z i p)) (fun _ _ j => {j}) t v) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_phase_screened_square_horizon_prime_pair M hM
    (growingReflectedBank seed n) T (growingReflectedBank_prime seed n) hT
  have ht := concrete_growing_singleton_native_clock_telescope M (canonicalSquareHorizonPrime M)
    seed n hseed hseed3 B z t v hB
  linarith

/-- Exact native species rows express precisely the same joint remainder condition. -/
theorem canonical_native_species_margin_iff (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M) :
    let q := canonicalSquareHorizonPrime M
    concreteEarlierGroupedCap M q (derivedGeneratorFinset u) +
      phaseRestrictedFinalCapacity M q (derivedGeneratorFinset u) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M ↔
          (∑ ell ∈ concreteUpperTailOwners M u,
            ∑ s ∈ (concreteSelectedTailCofactors M (q + 1) ell).image
              (fun k => selectedSpeciesPair M (ell * k)),
              (nativeSelectedCofactorFiber M (q + 1) ell s).card) <
            ((concretePromotionDonors M q).filter (fun g => (2 * M - g).Prime)).card := by
  have h := canonical_joint_margin_iff M u hM hqu huM
  dsimp only at h ⊢
  rw [canonical_joint_card_eq_native_selected_fibers M u hM hqu] at h
  exact h

theorem concrete_native_species_screened_prime_pair
    (M u : ℕ) (hM : 26 ≤ M) (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M)
    (hmargin :
      (∑ ell ∈ concreteUpperTailOwners M u,
        ∑ s ∈ (concreteSelectedTailCofactors M (canonicalSquareHorizonPrime M + 1) ell).image
          (fun k => selectedSpeciesPair M (ell * k)),
          (nativeSelectedCofactorFiber M (canonicalSquareHorizonPrime M + 1) ell s).card) <
        ((concretePromotionDonors M (canonicalSquareHorizonPrime M)).filter
          (fun g => (2 * M - g).Prime)).card) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  exact concrete_phase_screened_square_horizon_prime_pair M hM
    (derivedGeneratorFinset u) (derivedGeneratorFinset u)
    (fun r hr => (mem_derivedGeneratorFinset_iff_prime.mp hr).2) (bounded_native_screen M u huM)
    ((canonical_native_species_margin_iff M u hM hqu huM).mpr hmargin)

/-- The admission schedule reaches the project's native physical grid and both exact pulses. -/
theorem concrete_native_clock_screened_ftdm_pair
    (A M seed n : ℕ) (hA : 1 ≤ A) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (L₀ I : ℕ → ℕ → Finset ℕ)
    (D : ℕ → ℕ → ℕ → Finset ℕ) (t v : ℕ → ℕ → ℕ) (T : Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      L₀ i p ⊆ earlierPrimeSources p)
    (hD : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      ∀ j ∈ I i p, D i p j ⊆ earlierPrimeSources p)
    (hcover : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      ∀ j ∈ earlierPrimeSources p \ L₀ i p, ∃ a ∈ I i p, j ∈ D i p a)
    (hT : ∀ a ∈ T, a.Prime ∧ a ≤ M)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingNativeClockGain M (canonicalSquareHorizonPrime M) seed n B L₀ I D t v) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧ tdmEndpointPulse (2 * M).sqrt R.p = 1 := by
  obtain ⟨a, g, hap, hgp, hsum, ha3, haM, hMg⟩ :=
    concrete_native_clock_screened_prime_pair M seed n hM hseed hseed3
      B L₀ I D t v T hB hL₀ hD hcover hT hmargin
  exact physical_prime_pair_native_ftdm A hA hap hgp hsum ha3 haM hMg

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
