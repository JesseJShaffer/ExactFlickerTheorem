import Goldbach.Research.PairedContinuation.PrimorialWaveBank
import Goldbach.Research.PairedContinuation.PeanoCofactorBand
import Mathlib.Tactic.Eval

/-! All 22 copies between 19# and 23#. Each lower slab is one 17# period.
The two tables interpolate arithmetic values. The kernel separately verifies
every table entry and every claimed coverage equality. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveStage19

open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentPrime)
open Goldbach.Research.SquareTailCoverage (joinRays)
open Goldbach.Research.PairedContinuation.PrimorialWaveBank
  (bankKeys covered evenBits checkCopies checkCopies_sound)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open Goldbach.Research.PairedFTDMWave (pulsePrimePairs_iff_goldbach)
open Goldbach.Research.TernaryContinuance (ThirdAt)
open Goldbach.TernaryCrossover (IsThreeUnifiedPrimeSum)

private def wavelength := 9699690
private def slab := 510510
private def depth := 4003

private def upperKeys : List (List ℕ) := eval%
  ((List.range 22).map fun b => bankKeys ((b+1)*wavelength) depth)
private def lowerSignals : List ℕ := eval%
  ((List.range 19).map fun t => segmentPrime (t*slab) (slab+depth))

private def childCertificate (t : ℕ) :=
  let lower := lowerSignals[t]!
  let mask := evenBits slab
  (List.range 22).all fun b =>
    (joinRays upperKeys[b]! (fun k => lower >>> (depth-k)) &&& mask) == mask

section
set_option maxRecDepth 100000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 250000000

private theorem upper_checked (b : Fin 22) :
    upperKeys[b.val]! = bankKeys ((b.val+1)*wavelength) depth := by
  fin_cases b <;> decide +kernel

private theorem lower_checked (t : Fin 19) :
    lowerSignals[t.val]! = segmentPrime (t.val*slab) (slab+depth) := by
  fin_cases t <;> decide +kernel

private theorem children_checked (t : Fin 19) : childCertificate t.val = true := by
  fin_cases t <;> decide +kernel
end

private theorem child_coverage (t : Fin 19) :
    checkCopies wavelength depth (t.val*slab) slab 22 = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have h := List.all_eq_true.mp (children_checked t) b hb
  change ((joinRays upperKeys[b]! (fun k => lowerSignals[t.val]! >>> (depth-k)) &&&
    evenBits slab) == evenBits slab) = true at h
  rw [lower_checked t, upper_checked ⟨b,List.mem_range.mp hb⟩] at h
  exact h

/-- Every even target in the native stage has a retained prime at distance
at most 4003 before its own boundary. The lower complement has phase i+d. -/
theorem stage_boundary_winner {E : ℕ} (hl : 9699690 ≤ E) (hu : E < 223092870)
    (he : E%2 = 0) :
    let B := (E/9699690)*9699690
    ∃ d, 0 < d ∧ d ≤ 4003 ∧ (B-d).Prime ∧
      min (B-d) (E%9699690+d) ∈ frameWinners 9699690 E := by
  let b := E/9699690-1
  let t : Fin 19 := ⟨E%9699690/510510,by omega⟩
  let i := E%9699690%510510
  have hb : b < 22 := by dsimp [b]; omega
  have hD : depth ≤ (b+1)*wavelength := by dsimp [depth,wavelength]; omega
  have hi : i < slab := by dsimp [i,slab]; omega
  have hei : 2 ∣ i := by dsimp [i]; omega
  obtain ⟨d,hd,hmax,hg,hit⟩ := checkCopies_sound (by decide : 0 < wavelength) hD hb hi hei
    (child_coverage t)
  have hB : (b+1)*wavelength = E/9699690*9699690 := by dsimp [b,wavelength]; omega
  have hphase : t.val*slab+i = E%9699690 := by dsimp [t,i,slab]; omega
  rw [hB, hphase, show E/9699690*9699690+E%9699690=E by omega] at hit
  exact ⟨d,hd,hmax,hB ▸ hg,hit⟩

theorem goldbach_through_223092868 {E : ℕ} (hl : 4 ≤ E) (hu : E ≤ 223092868)
    (he : E%2 = 0) : Nonempty (GoldbachPrimePair E) := by
  by_cases old : E < 9699690
  · exact goldbach_through_14294278 hl (by omega) he
  · obtain ⟨_,_,_,_,hit⟩ := stage_boundary_winner (by omega) (by omega) he
    exact (frameWinners_nonempty_iff_goldbach (by decide : 0 < 9699690) E).mp ⟨_,hit⟩

theorem binary_from_activation_above_111546434
    (h : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove 111546434) :
    ∀ E : ℕ, 4 ≤ E → E%2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_wave_activation_and_ftdm_selector
    (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M hlo hhi
  exact goldbach_through_223092868 (by omega) (by omega) (by omega)

theorem three_small_primes_through_223092875 {A B N : ℕ} (hn : 7 ≤ N) (hi : N ≤ 223092875)
    (ho : N%2 = 1) : ∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B N c := by
  by_cases small : N < 11
  · exact three_small_primes_through_14294285 hn (by omega) ho
  · exact ⟨7, by simp, by decide, by omega, (pulsePrimePairs_iff_goldbach ..).mpr
      (goldbach_through_223092868 (by omega) (by omega) (by omega))⟩

/-- Continue the existing nine-prime ternary cover with its last translate. -/
theorem ternary_through_319092879 {N : ℕ} (hn : 7 ≤ N) (hi : N ≤ 319092879)
    (ho : N%2 = 1) : IsThreeUnifiedPrimeSum N := by
  by_cases old : N ≤ 110294289
  · exact ternary_through_110294289 hn old ho
  · obtain ⟨w⟩ := goldbach_through_223092868 (E := N-96000011) (by omega) (by omega) (by omega)
    exact ⟨96000011,w.p₁,w.p₂,by change Nat.Prime 96000011; norm_num,w.hp₁,w.hp₂,
      by have := w.h_sum; omega⟩

theorem ternary_from_remaining_threeven {N : ℕ}
    (cover : TernaryContinuance.ThreevenMURCoverageFrom 319092876)
    (hn : 7 ≤ N) (ho : N%2 = 1) : IsThreeUnifiedPrimeSum N := by
  by_cases hi : N ≤ 319092879
  · exact ternary_through_319092879 hn hi ho
  obtain ⟨hs, hp, hlo, hm⟩ := TernaryContinuance.threeven_selector (by omega : 9 ≤ N) ho
  have big : 319092876 ≤ N-TernaryContinuance.threevenTernaryPrime N := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  exact TernaryContinuance.ternary_of_third (A := 1) (B := 1)
    (c := TernaryContinuance.threevenTernaryPrime N)
    ⟨hp,by omega,TernaryContinuance.threeven_pair_of_MUR_shifts cover (by omega) big hm⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveStage19
