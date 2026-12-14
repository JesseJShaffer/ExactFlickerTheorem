module

public import Goldbach.Research.PairedContinuation.ReducedGroupedPeriodAndSchedule

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)

noncomputable section

/-- The finite certificate uses the native joint rail and its exact reciprocal clip. -/
def concreteReducedRowGain (M p r : ℕ) (B : Finset ℕ) : ℕ :=
  if 5 ≤ p ∧ r * r ≤ 2 * M then
    let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
    let P := reducedGroupedPeriod r (earlierPrimeSources p) A
    let a := groupedCofactorLower 3 p
    let n := groupedCofactorUpper (2 * M) (M - 1) p r + 1 - a
    phaseMixedPeriodBound
      (groupedPhaseMask (2 * M) p r (concreteCollisionResidues (2 * M) p)
        (earlierPrimeSources p) A)
      (fun t k => (p * k) % t = (2 * M) % t)
      (earlierPrimeSources r \ A) a P n (Nat.lcm P)
  else 0

def concreteReducedOwnerGain (M q r : ℕ) (B : Finset ℕ) : ℕ :=
  ∑ p ∈ concreteEarlierOwners M q, concreteReducedRowGain M p r B

/-- The owner cutoff and the initial reflected source are independent parameters. -/
def concreteGrowingReducedGain (M q seed n : ℕ) (B : ℕ → Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    concreteReducedOwnerGain M q (growingReflectedPrime seed (i + 1)) (B i)

theorem concreteReducedRowGain_zero_of_low_owner (M p r : ℕ) (B : Finset ℕ)
    (hp : p < 5) : concreteReducedRowGain M p r B = 0 := by
  simp [concreteReducedRowGain, not_le.mpr hp]

theorem concreteReducedRowGain_zero_above_square (M p r : ℕ) (B : Finset ℕ)
    (hr : 2 * M < r * r) : concreteReducedRowGain M p r B = 0 := by
  simp [concreteReducedRowGain, not_le.mpr hr]

theorem concreteReducedOwnerGain_zero_above_square (M q r : ℕ) (B : Finset ℕ)
    (hr : 2 * M < r * r) : concreteReducedOwnerGain M q r B = 0 := by
  unfold concreteReducedOwnerGain
  exact Finset.sum_eq_zero (fun p _ => concreteReducedRowGain_zero_above_square M p r B hr)

theorem concreteGrowingReducedGain_succ_eq_of_above_square (M q seed n : ℕ)
    (B : ℕ → Finset ℕ)
    (hr : 2 * M < growingReflectedPrime seed (n + 1) * growingReflectedPrime seed (n + 1)) :
    concreteGrowingReducedGain M q seed (n + 1) B = concreteGrowingReducedGain M q seed n B := by
  rw [concreteGrowingReducedGain, Finset.sum_range_succ,
    concreteReducedOwnerGain_zero_above_square M q _ (B n) hr, Nat.add_zero]
  rfl

/-- All structural guards are explicit; no positive gain is assumed. -/
theorem concrete_reduced_row_gain_le_floor (M p r : ℕ) (B : Finset ℕ)
    (hp : p.Prime) (hr : r.Prime) (hpE : ¬ p ∣ 2 * M)
    (hB : B ⊆ earlierPrimeSources r) :
    concreteReducedRowGain M p r B ≤
      groupedAdmissionFloor (concreteProperCredit M p r)
        (earlierPrimeSources r) B (fun t k => t ∣ 2 * M - p * k) := by
  unfold concreteReducedRowGain
  split_ifs with h
  · have hUE : M - 1 ≤ 2 * M := (Nat.sub_le M 1).trans (by linarith)
    have hb := physical_grouped_floor_ge_reduced_active_bound
      (2 * M) 3 (M - 1) p r (concreteCollisionResidues (2 * M) p) B
      hp hr hpE h.2 hUE hB
    simpa only [concreteProperCredit, concreteJointCofactors,
      ite_eq_right (not_lt.mpr h.1)] using hb
  · exact Nat.zero_le _

/-- High-owner headroom is zero, so the finite certificate is an actual row-cap drop. -/
theorem concrete_native_reduced_row_step (s : PnPlusOneEvolutionStep)
    (M p : ℕ) (B : Finset ℕ) (hp : p.Prime) (hpE : ¬ p ∣ 2 * M)
    (hB : B ⊆ derivedGeneratorFinset s.p_next) :
    concreteGroupedRowCap M p (derivedGeneratorFinset s.p_after) +
      concreteReducedRowGain M p s.p_after B ≤
        concreteGroupedRowCap M p (derivedGeneratorFinset s.p_next) := by
  have hs := concrete_native_grouped_cap_step s M p B
  by_cases hp5 : 5 ≤ p
  · rw [Nat.sub_eq_zero_of_le
      (concrete_high_residual_le_inherited hp5 (derivedGeneratorFinset s.p_next)),
      Nat.sub_zero] at hs
    have hBearly : B ⊆ earlierPrimeSources s.p_after := by
      rwa [concrete_native_earlier_sources s]
    exact (Nat.add_le_add_left
      (concrete_reduced_row_gain_le_floor M p s.p_after B hp s.hp_after hpE hBearly) _).trans hs
  · rw [concreteReducedRowGain_zero_of_low_owner M p s.p_after B (lt_of_not_ge hp5),
      Nat.add_zero]
    exact (Nat.le_add_right _ _).trans hs

/-- Summation retains the exact native disjoint owner ledger. -/
theorem concrete_native_reduced_owner_step (s : PnPlusOneEvolutionStep)
    (M q : ℕ) (B : Finset ℕ) (hB : B ⊆ derivedGeneratorFinset s.p_next) :
    concreteEarlierGroupedCap M q (derivedGeneratorFinset s.p_after) +
      concreteReducedOwnerGain M q s.p_after B ≤
        concreteEarlierGroupedCap M q (derivedGeneratorFinset s.p_next) := by
  unfold concreteEarlierGroupedCap concreteReducedOwnerGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpbank, _, hpE⟩ := Finset.mem_filter.mp hp
  exact concrete_native_reduced_row_step s M p B (Nat.mem_primesLE.mp hpbank).2 hpE hB

theorem concrete_growing_reduced_budget_step (M q seed i : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : Finset ℕ)
    (hB : B ⊆ growingReflectedBank seed i) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed (i + 1)) +
      concreteReducedOwnerGain M q (growingReflectedPrime seed (i + 1)) B ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed i) :=
  concrete_native_reduced_owner_step (growingReflectedNativeStep seed hseed hseed3 i)
    M q B hB

/-- Every finite connected prefix has a certified total budget decrease. -/
theorem concrete_growing_reduced_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingReducedGain M q seed n B ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) := by
  induction n with
  | zero => simp [concreteGrowingReducedGain]
  | succ n ih =>
    have hprev := ih (fun i hi => hB i (hi.trans (Nat.lt_succ_self n)))
    have hstep := concrete_growing_reduced_budget_step M q seed n hseed hseed3
      (B n) (hB n (Nat.lt_succ_self n))
    rw [concreteGrowingReducedGain, Finset.sum_range_succ]
    change concreteEarlierGroupedCap M q (growingReflectedBank seed (n + 1)) +
      (concreteGrowingReducedGain M q seed n B +
        concreteReducedOwnerGain M q (growingReflectedPrime seed (n + 1)) (B n)) ≤ _
    linarith

theorem concrete_growing_reduced_gain_le_budget_drop (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) (B : ℕ → Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i) :
    concreteGrowingReducedGain M q seed n B ≤
      concreteEarlierGroupedCap M q (growingReflectedBank seed 0) -
        concreteEarlierGroupedCap M q (growingReflectedBank seed n) := by
  apply Nat.le_sub_of_add_le
  rw [Nat.add_comm]
  exact concrete_growing_reduced_telescope M q seed n hseed hseed3 B hB

/-- Taking the entire current bank gives a specified growing block without extra premises. -/
theorem concrete_full_growing_reduced_telescope (M q seed n : ℕ)
    (hseed : seed.Prime) (hseed3 : 3 ≤ seed) :
    concreteEarlierGroupedCap M q (growingReflectedBank seed n) +
      concreteGrowingReducedGain M q seed n (growingReflectedBank seed) ≤
        concreteEarlierGroupedCap M q (growingReflectedBank seed 0) :=
  concrete_growing_reduced_telescope M q seed n hseed hseed3 (growingReflectedBank seed)
    (fun _ _ => Finset.Subset.refl _)

theorem growingReflectedBank_prime (seed n : ℕ) :
    ∀ r ∈ growingReflectedBank seed n, r.Prime := by
  intro r hr
  exact (mem_derivedGeneratorFinset_iff_prime.mp hr).2

/-- The only additional closure premise is a strict physical supply comparison. -/
theorem concrete_growing_reduced_square_horizon_prime_pair
    (M seed n : ℕ) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingReducedGain M (canonicalSquareHorizonPrime M) seed n B) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_grouped_square_horizon_prime_pair M hM (growingReflectedBank seed n)
    (growingReflectedBank_prime seed n)
  have ht := concrete_growing_reduced_telescope M (canonicalSquareHorizonPrime M) seed n
    hseed hseed3 B hB
  linarith

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
