module

public import Goldbach.Research.PrimorialContinuation
public import LimitsAndBounds.PrimeProgressionPnPlusOneRules
public import Goldbach.Research.PairedContinuation.PureDiscreteFrameRatchetAndRatEnergy

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff
    exists_unique_nextPrimeAboveCutoff IsNextPrimeAboveCutoff)
open Goldbach.Research.PrimorialContinuation (finalPrimeCofactors finalOwner_composite_iff)
open LimitsAndBounds.PrimeProgressionPnPlusOneRules (exists_boundedNextPrimeClamp)
open LimitsAndBounds.GPFownershipRules (minFac_and_gpfOf_semiprime)

/-- The greatest prime whose square fits the physical lower horizon. -/
def canonicalSquareHorizonPrime (M : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (M - 1).sqrt

theorem canonicalSquareHorizonPrime_spec (M : ℕ) (hM : 26 ≤ M) :
    (canonicalSquareHorizonPrime M).Prime ∧ 5 ≤ canonicalSquareHorizonPrime M ∧
      canonicalSquareHorizonPrime M ≤ (M - 1).sqrt ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ M - 1 → p ≤ canonicalSquareHorizonPrime M := by
  have hMpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  have h5sqrt : 5 ≤ (M - 1).sqrt := Nat.le_sqrt.mpr (by norm_num; linarith)
  have h5prime : Nat.Prime 5 := by norm_num
  refine ⟨Nat.findGreatest_spec h5sqrt h5prime,
    Nat.le_findGreatest h5sqrt h5prime, Nat.findGreatest_le _, ?_⟩
  intro p hp hsq
  exact Nat.le_findGreatest (Nat.le_sqrt'.mpr hsq) hp

/-- The complete preceding primorial and actual next prime produce the native stage. -/
theorem exists_canonicalSquareHorizonStage (M : ℕ) (hM : 26 ≤ M) :
    ∃ s : PnPlusOneEvolutionStep,
      s.p_next = canonicalSquareHorizonPrime M ∧
      s.W_n = primorialUpTo (s.p_next - 1) ∧
      5 ≤ s.p_next ∧ s.p_next ≤ (M - 1).sqrt ∧ (M - 1).sqrt < s.p_after ∧
      s.p_next ^ 2 ≤ M - 1 ∧ M - 1 < s.p_after ^ 2 := by
  obtain ⟨hqprime, hq5, hqroot, hmax⟩ := canonicalSquareHorizonPrime_spec M hM
  let q := canonicalSquareHorizonPrime M
  change q.Prime at hqprime
  change 5 ≤ q at hq5
  change q ≤ (M - 1).sqrt at hqroot
  obtain ⟨r, hr, _⟩ := exists_unique_nextPrimeAboveCutoff q
  have hrootr : (M - 1).sqrt < r := by
    by_contra h
    have hrq : r ≤ q := hmax r hr.1 (Nat.le_sqrt'.mp (le_of_not_gt h))
    exact hr.2.1.not_ge hrq
  have hqpred : q - 1 + 1 = q := Nat.sub_add_cancel (by linarith)
  have hWpositive : 0 < primorialUpTo (q - 1) := primorialUpTo_pos (q - 1)
  have hWtwo : 2 ≤ primorialUpTo (q - 1) := Nat.le_of_dvd hWpositive
    ((prime_dvd_primorialUpTo_iff Nat.prime_two).mpr (by linarith))
  have hnot : ¬ q ∣ primorialUpTo (q - 1) := by
    intro hd
    have hle := (prime_dvd_primorialUpTo_iff hqprime).mp hd
    linarith
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ primorialUpTo (q - 1) → p < q := by
    intro p hp hd
    have hle := (prime_dvd_primorialUpTo_iff hp).mp hd
    linarith
  let s : PnPlusOneEvolutionStep :=
    { W_n := primorialUpTo (q - 1)
      p_next := q
      p_after := r
      hW_pos := hWtwo
      hp_next := hqprime
      hp_after := hr.1
      h_not_dvd := hnot
      h_primes_lt := hsmall
      h_lt := hr.2.1
      h_adj := hr.2.2 }
  exact ⟨s, rfl, rfl, hq5, hqroot, hrootr,
    Nat.le_sqrt'.mp hqroot, Nat.sqrt_lt'.mp hrootr⟩

/-- The native next-prime clamp supplies the cube bound with no extra gap premise. -/
theorem nativeLastSourceSquare_lt_cube (s : PnPlusOneEvolutionStep)
    (hq : 5 ≤ s.p_next) : s.p_after ^ 2 < s.p_next ^ 3 := by
  obtain ⟨C, hC⟩ := exists_boundedNextPrimeClamp s.hp_next (by linarith)
  have hlt : s.p_next < C.anchor.p_next := by simpa only [hC] using C.anchor.h_lt
  have hafter : s.p_after ≤ C.anchor.p_next := by
    by_contra h
    exact s.h_adj _ hlt (lt_of_not_ge h) C.anchor.h_next_prime
  have htwo : s.p_after < 2 * s.p_next :=
    hafter.trans_lt (by simpa only [hC] using C.h_bertrand)
  have hsq : s.p_after ^ 2 < 4 * s.p_next ^ 2 := by nlinarith
  have hcube : 4 * s.p_next ^ 2 ≤ s.p_next ^ 3 := by
    have hmul := Nat.mul_le_mul_right (s.p_next ^ 2)
      (show 4 ≤ s.p_next by linarith)
    simpa only [pow_succ, mul_comm] using hmul
  exact hsq.trans_le hcube

/-- Proper earlier-owner clearance permits prime seeds of every size.
Only the composite branch reduces to two prime factors at the final square horizon. -/
theorem nativeLastSourceComposite_factor (s : PnPlusOneEvolutionStep)
    {n H : ℕ} (hq : 5 ≤ s.p_next) (hstop : H < s.p_after ^ 2)
    (hn : 2 ≤ n) (hhi : n ≤ H)
    (hclear : ∀ p < s.p_next, p.Prime → p ∣ n → p = n)
    (hcomp : ¬ n.Prime) :
    n.minFac = s.p_next ∧
      ∃ k ∈ finalPrimeCofactors s.p_next H, n = s.p_next * k := by
  have hrough : s.p_next ≤ n.minFac := by
    by_contra h
    have hp := Nat.minFac_prime (show n ≠ 1 by linarith)
    have hself := hclear n.minFac (lt_of_not_ge h) hp (Nat.minFac_dvd n)
    exact hcomp (Nat.prime_def_minFac.mpr ⟨hn, hself⟩)
  have hnext : IsNextPrimeAboveCutoff s.p_next s.p_after :=
    ⟨s.hp_after, s.h_lt, s.h_adj⟩
  obtain ⟨k, hk, hprod⟩ :=
    (finalOwner_composite_iff s.hp_next hnext hstop
      (hstop.trans (nativeLastSourceSquare_lt_cube s hq)) hn hrough hhi).mp hcomp
  have hkprime := (Finset.mem_filter.mp hk).2
  have hqk := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  refine ⟨?_, k, hk, hprod⟩
  rw [hprod]
  exact (minFac_and_gpfOf_semiprime s.hp_next hkprime hqk).1

/-- The native reciprocal cofactor catalog has its exact prime-count difference. -/
theorem card_finalPrimeCofactors_exact (q H : ℕ) (hq : 0 < q) :
    (finalPrimeCofactors q H).card =
      Nat.primeCounting (H / q) - Nat.primeCounting (q - 1) := by
  have hpred : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have heq : finalPrimeCofactors q H = purePrimeWindow (q - 1) (H / q) := by
    ext k
    rw [finalPrimeCofactors, Finset.mem_filter, Finset.mem_Icc, mem_purePrimeWindow]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨by linarith, hhi, hp⟩
    · rintro ⟨hlo, hhi, hp⟩
      exact ⟨⟨by linarith, hhi⟩, hp⟩
  rw [heq, card_purePrimeWindow]

/-- The physical failures are upper prime donors with a composite lower complement. -/
def squareHorizonFailureSet (M : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun g => ¬ (2 * M - g).Prime)

/-- The inclusive reciprocal window retains the square once. -/
def lastSourcePrimeCapacity (M q : ℕ) : ℕ :=
  Nat.primeCounting ((M - 1) / q) - Nat.primeCounting (q - 1)

/-- A source dividing the even target cannot own a failed upper prime donor. -/
def guardedLastSourcePrimeCapacity (M q : ℕ) : ℕ :=
  if q ∣ 2 * M then 0 else lastSourcePrimeCapacity M q

private theorem upperDonor_physical {M g : ℕ} (hM : 3 ≤ M)
    (hg : g ∈ purePrimeWindow M (2 * M - 3)) :
    g.Prime ∧ g ≤ 2 * M ∧ 3 ≤ 2 * M - g ∧ 2 * M - g ≤ M - 1 := by
  obtain ⟨hMg, hghi, hgprime⟩ := mem_purePrimeWindow.mp hg
  have hpred : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
  have hgE : g ≤ 2 * M := by linarith
  have hsum : 2 * M - g + g = 2 * M := Nat.sub_add_cancel hgE
  have hMpred : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  exact ⟨hgprime, hgE, by linarith, by linarith⟩

/-- This equivalence charges only actual failures in the physical upper bank. -/
theorem physicalDonor_failure_cofactor_iff (s : PnPlusOneEvolutionStep)
    {M g : ℕ} (hM : 3 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hg : g ∈ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ p < s.p_next, p.Prime → p ∣ (2 * M - g) → p = 2 * M - g) :
    ¬ (2 * M - g).Prime ↔
      ∃ k ∈ finalPrimeCofactors s.p_next (M - 1), 2 * M - g = s.p_next * k := by
  obtain ⟨_, _, hn3, hhi⟩ := upperDonor_physical hM hg
  constructor
  · intro hcomp
    exact (nativeLastSourceComposite_factor s hq hstop (by linarith)
      hhi hclear hcomp).2
  · rintro ⟨k, hk, hprod⟩
    rw [hprod]
    exact Nat.not_prime_mul s.hp_next.ne_one (Finset.mem_filter.mp hk).2.ne_one

/-- Equal cofactor coordinates force equal failed physical donors. -/
theorem physicalDonor_failure_injective (s : PnPlusOneEvolutionStep)
    {M : ℕ} (D : Finset ℕ) (hM : 3 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g) :
    Set.InjOn (fun g => (2 * M - g) / s.p_next)
      (↑(squareHorizonFailureSet M D) : Set ℕ) := by
  intro g₁ hg₁ g₂ hg₂ heq
  obtain ⟨hg₁D, hfail₁⟩ := Finset.mem_filter.mp hg₁
  obtain ⟨hg₂D, hfail₂⟩ := Finset.mem_filter.mp hg₂
  obtain ⟨k₁, _, hprod₁⟩ :=
    (physicalDonor_failure_cofactor_iff s hM hq hstop (hD hg₁D)
      (hclear g₁ hg₁D)).mp hfail₁
  obtain ⟨k₂, _, hprod₂⟩ :=
    (physicalDonor_failure_cofactor_iff s hM hq hstop (hD hg₂D)
      (hclear g₂ hg₂D)).mp hfail₂
  change (2 * M - g₁) / s.p_next = (2 * M - g₂) / s.p_next at heq
  rw [hprod₁, hprod₂, Nat.mul_div_cancel_left _ s.hp_next.pos,
    Nat.mul_div_cancel_left _ s.hp_next.pos] at heq
  have hsum₁ := Nat.sub_add_cancel (upperDonor_physical hM (hD hg₁D)).2.1
  have hsum₂ := Nat.sub_add_cancel (upperDonor_physical hM (hD hg₂D)).2.1
  rw [hprod₁] at hsum₁
  rw [hprod₂, ← heq] at hsum₂
  linarith

/-- Injection into native prime cofactors proves the exact reciprocal capacity bound. -/
theorem physicalDonor_failure_card_le (s : PnPlusOneEvolutionStep)
    {M : ℕ} (D : Finset ℕ) (hM : 3 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g) :
    (squareHorizonFailureSet M D).card ≤ lastSourcePrimeCapacity M s.p_next := by
  change _ ≤ Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1)
  rw [← card_finalPrimeCofactors_exact _ _ s.hp_next.pos]
  apply Finset.card_le_card_of_injOn (fun g => (2 * M - g) / s.p_next)
  · intro g hg
    obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
    obtain ⟨k, hk, hprod⟩ :=
      (physicalDonor_failure_cofactor_iff s hM hq hstop (hD hgD)
        (hclear g hgD)).mp hfail
    change (2 * M - g) / s.p_next ∈ finalPrimeCofactors s.p_next (M - 1)
    simpa only [hprod, Nat.mul_div_cancel_left _ s.hp_next.pos] using hk
  · exact physicalDonor_failure_injective s D hM hq hstop hD hclear

/-- If the last source divides the target, its failure set is empty. -/
theorem physicalDonor_failures_eq_empty_of_target_divisor (s : PnPlusOneEvolutionStep)
    {M : ℕ} (D : Finset ℕ) (hM : 3 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g)
    (hres : s.p_next ∣ 2 * M) : squareHorizonFailureSet M D = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro g hg
  obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
  obtain ⟨k, hk, hprod⟩ :=
    (physicalDonor_failure_cofactor_iff s hM hq hstop (hD hgD)
      (hclear g hgD)).mp hfail
  obtain ⟨hgprime, hgE, _, hhi⟩ := upperDonor_physical hM (hD hgD)
  have hqk := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hsq : s.p_next ^ 2 ≤ M - 1 := calc
    _ = s.p_next * s.p_next := sq _
    _ ≤ s.p_next * k := Nat.mul_le_mul_left _ hqk
    _ = 2 * M - g := hprod.symm
    _ ≤ M - 1 := hhi
  have hdiv : s.p_next ∣ 2 * M - g := ⟨k, hprod⟩
  have hsum : 2 * M - g + g = 2 * M := Nat.sub_add_cancel hgE
  have hsumdiv : s.p_next ∣ 2 * M - g + g := by rwa [hsum]
  have hgdiv : s.p_next ∣ g := (Nat.dvd_add_right hdiv).mp hsumdiv
  have heq : s.p_next = g := (Nat.prime_dvd_prime_iff_eq s.hp_next hgprime).mp hgdiv
  have hMg := (mem_purePrimeWindow.mp (hD hgD)).1
  have hMpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  nlinarith

theorem physicalDonor_failure_card_le_guarded (s : PnPlusOneEvolutionStep)
    {M : ℕ} (D : Finset ℕ) (hM : 3 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g) :
    (squareHorizonFailureSet M D).card ≤ guardedLastSourcePrimeCapacity M s.p_next := by
  by_cases hres : s.p_next ∣ 2 * M
  · rw [guardedLastSourcePrimeCapacity, ite_eq_left hres,
      physicalDonor_failures_eq_empty_of_target_divisor s D hM hq hstop hD hclear hres]
    exact Nat.zero_le 0
  · simpa only [guardedLastSourcePrimeCapacity, ite_eq_right hres] using
      physicalDonor_failure_card_le s D hM hq hstop hD hclear

/-- A strict cardinal comparison produces a prime complement in the actual donor set. -/
theorem physicalDonor_exists_prime_complement_of_capacity (s : PnPlusOneEvolutionStep)
    {M : ℕ} (D : Finset ℕ) (hM : 3 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g)
    (hmargin : guardedLastSourcePrimeCapacity M s.p_next < D.card) :
    ∃ g ∈ D, (2 * M - g).Prime := by
  have hfail := physicalDonor_failure_card_le_guarded s D hM hq hstop hD hclear
  have hbalance := Finset.card_filter_add_card_filter_not
    (s := D) (fun g => (2 * M - g).Prime)
  have hsuccess : 0 < (D.filter (fun g => (2 * M - g).Prime)).card := by
    change (D.filter (fun g => ¬ (2 * M - g).Prime)).card ≤ _ at hfail
    linarith
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hsuccess
  exact ⟨g, (Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2⟩

/-- For every midpoint at least 26 the stage is selected internally. -/
theorem canonicalSquareHorizon_failure_card_le_guarded
    (M : ℕ) (D : Finset ℕ) (hM : 26 ≤ M)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < canonicalSquareHorizonPrime M,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g) :
    (squareHorizonFailureSet M D).card ≤
      guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) := by
  obtain ⟨s, hq, _, hq5, _, _, _, hstop⟩ := exists_canonicalSquareHorizonStage M hM
  have hclear' : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g := by
    simpa only [hq] using hclear
  simpa only [hq] using
    physicalDonor_failure_card_le_guarded s D (by linarith) hq5 hstop hD hclear'

/-- The remaining premise is the explicit strict supply-versus-capacity inequality. -/
theorem canonicalSquareHorizon_exists_prime_complement_of_capacity
    (M : ℕ) (D : Finset ℕ) (hM : 26 ≤ M)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < canonicalSquareHorizonPrime M,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g)
    (hmargin : guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) < D.card) :
    ∃ g ∈ D, (2 * M - g).Prime := by
  obtain ⟨s, hq, _, hq5, _, _, _, hstop⟩ := exists_canonicalSquareHorizonStage M hM
  apply physicalDonor_exists_prime_complement_of_capacity s D (by linarith) hq5 hstop hD
  · simpa only [hq] using hclear
  · simpa only [hq] using hmargin

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
