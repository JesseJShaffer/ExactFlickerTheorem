import Goldbach.Research.TernaryContinuance.ThirdPrimeRails

/-! A primorial-aligned Peano comparison. The same prime lower address
wins six units apart. First bound that address on the two Threeven rails,
then cover all six rails in the same band with a larger lower-prime bank. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

open SquareTailCoverage (sources mem_sources joinRays joinRays_bit pulseTrain pulseTrain_bit)
open ProofPathChecks.SegmentedRailCoverage (segmentPrime segmentPrime_bit)
open ProofPathChecks.GreatestFactorTransferBand (goldbach_below_13273260)
open PairedFTDMWave (pulsePrimePairs pulsePrimePairs_iff_goldbach)
open ForwardBitmapStepping (mem_frameWinners shiftedOverlapHits oddSlot)
open FlickerFTDMTransmission (frameWinners frameWinners_eq_pulsePrimePairs)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open TernaryCrossover (IsThreeUnifiedPrimeSum)

private def retainedMask (lo width cutoff : ℕ) : ℕ :=
  let pad := cutoff + 6
  let upper := segmentPrime (lo - pad) (width + pad)
  joinRays (sources cutoff) fun a =>
    (upper >>> (pad-a-6)) &&& (upper >>> (pad-a))

private theorem retainedMask_sound {lo width cutoff i : ℕ} (hlo : cutoff + 6 ≤ lo)
    (h : (retainedMask lo width cutoff).testBit i = true) :
    ∃ a ≤ cutoff, a.Prime ∧ (lo+i-6-a).Prime ∧ (lo+i-a).Prime := by
  obtain ⟨a, ha, hit⟩ := (joinRays_bit ..).mp h
  obtain ⟨hle, hp⟩ := mem_sources.mp ha
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    segmentPrime_bit, segmentPrime_bit] at hit
  exact ⟨a, hle, hp, (by convert hit.1.2 using 1; lia), (by convert hit.2.2 using 1; lia)⟩

private def bandStart := 26 * 510510
private def bandWidth := 510510
private def laneBits (d : ℕ) := (2 ^ bandWidth - 1) &&& pulseTrain d (bandWidth.log2 + 1)

set_option maxRecDepth 24000 in
set_option exponentiation.threshold 1100000 in
set_option maxHeartbeats 8000000 in
private theorem covered_threeven : retainedMask bandStart bandWidth 3011 &&& laneBits 6 = laneBits 6 := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option exponentiation.threshold 1100000 in
set_option maxHeartbeats 16000000 in
private theorem covered_even : retainedMask bandStart bandWidth 8597 &&& laneBits 2 = laneBits 2 := by
  decide +kernel

private theorem retained_from_lane {A E d cutoff : ℕ} (hA : 0 < A) (hd : 0 < d)
    (hlo : 13273260 ≤ E) (hhi : E < 13783770) (div : d ∣ E-bandStart)
    (hcap : 2*cutoff+6 ≤ 13273260)
    (covered : retainedMask bandStart bandWidth cutoff &&& laneBits d = laneBits d) :
    ∃ a ≤ cutoff, a ∈ frameWinners A (E-6) ∩ frameWinners A E := by
  let i := E - bandStart
  have hi : i < bandWidth := by dsimp [i, bandWidth, bandStart]; lia
  have lane : (laneBits d).testBit i = true := by
    rw [laneBits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, pulseTrain_bit hd]
    have hw := Nat.lt_log2_self (n := bandWidth)
    have grow (x : ℕ) : x ≤ d*x := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right x (show 1 ≤ d from hd)
    exact ⟨decide_eq_true hi, div, (hi.trans hw).trans_le (grow _)⟩
  have bit := congrArg (fun m : ℕ => m.testBit i) covered
  change (_ &&& laneBits d).testBit i = _ at bit
  rw [Nat.testBit_and, lane, Bool.and_true] at bit
  obtain ⟨a, ha, pa, old, now⟩ := retainedMask_sound (by dsimp [bandStart]; lia) bit
  have hE : bandStart+i = E := by dsimp [bandStart, i]; lia
  rw [hE] at old now
  exact ⟨a, ha, Finset.mem_inter.mpr ⟨(mem_frameWinners hA).mpr ⟨⟨pa.two_le, by lia⟩, pa, old⟩,
    (mem_frameWinners hA).mpr ⟨⟨pa.two_le, by lia⟩, pa, now⟩⟩⟩

/-- Every one of the 85,085 Threevens in this primorial band shares an
actual lower FTDM winner with E−6, using a lower prime at most 3,011. -/
theorem threeven_band_retained {A E : ℕ} (hA : 0 < A)
    (hlo : 13273260 ≤ E) (hhi : E < 13783770) (h6 : E%6 = 0) :
    ∃ a ≤ 3011, a ∈ frameWinners A (E-6) ∩ frameWinners A E :=
  retained_from_lane hA (by decide) hlo hhi (by dsimp [bandStart]; omega) (by decide) covered_threeven

/-- Every even target in the same primorial band has a retained prime
lower address. The bank through 8,597 covers the other four rails as well. -/
theorem six_rail_band_retained {A E : ℕ} (hA : 0 < A)
    (hlo : 13273260 ≤ E) (hhi : E < 13783770) (he : E%2 = 0) :
    ∃ a ≤ 8597, a ∈ frameWinners A (E-6) ∩ frameWinners A E :=
  retained_from_lane hA (by decide) hlo hhi (by dsimp [bandStart]; omega) (by decide) covered_even

theorem goldbach_through_13783768 {E : ℕ} (hE : 4 ≤ E) (hi : E ≤ 13783768) (he : E%2 = 0) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  by_cases old : E < 13273260
  · exact goldbach_below_13273260 hE old he
  · obtain ⟨a, _, ha⟩ := six_rail_band_retained (by decide : 0 < 1) (by lia) (by lia) he
    exact (FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach (by decide : 0 < 1) E).mp
      ⟨a, (Finset.mem_inter.mp ha).2⟩

theorem binary_from_activation_above_6891884
    (h : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove 6891884) :
    ∀ E : ℕ, 4 ≤ E → E%2 = 0 →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  apply ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_wave_activation_and_ftdm_selector
    (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M hlo hhi
  exact goldbach_through_13783768 (by lia) (by lia) (by omega)

theorem threeven_through_13783764 {A B E : ℕ} (hE : 6 ≤ E) (high : E < 13783770) (h6 : E%6 = 0) :
    (pulsePrimePairs A B E).Nonempty := by
  by_cases small : E < 13273260
  · exact (pulsePrimePairs_iff_goldbach ..).mpr (goldbach_below_13273260 (by lia) small (by omega))
  · obtain ⟨a, _, ha⟩ := threeven_band_retained (by decide : 0 < 1) (by lia) high h6
    have hit := (Finset.mem_inter.mp ha).2
    rw [frameWinners_eq_pulsePrimePairs (by decide : 0 < 1)] at hit
    exact (pulsePrimePairs_iff_goldbach ..).mpr ((pulsePrimePairs_iff_goldbach ..).mp ⟨a, hit⟩)

/-- The prescribed small-prime router succeeds throughout this range.
The longer nine-prime theorem permits a different third-prime set. -/
theorem three_small_primes_through_13783771 {A B N : ℕ} (hlo : 7 ≤ N) (hi : N ≤ 13783771)
    (ho : N%2 = 1) : ∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B N c := by
  by_cases h : N=7
  · subst N
    exact ⟨3, by simp, Nat.prime_three, le_rfl,
      (pulsePrimePairs_iff_goldbach ..).mpr ValidGoldbachEvenRules.goldbach_four⟩
  obtain ⟨hs, hp, he, hm⟩ := threeven_selector (by omega : 9 ≤ N) ho
  have sz : 3 ≤ threevenTernaryPrime N := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    lia
  exact ⟨_, hs, hp, by lia, threeven_through_13783764 (by lia) (by omega) hm⟩

/-- Every even in this larger interval has a binary representation with
an explicit even offset at most four. The target and both primes are retained. -/
theorem even_offset_through_13783768 {E : ℕ} (hE : 4 ≤ E) (hi : E ≤ 13783768) (he : E%2 = 0) :
    ∃ a b X : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ X%2 = 0 ∧ X ≤ 4 ∧ a+b+X = E := by
  have choices := three_small_primes_through_13783771 (A := 1) (B := 1) (N := 2*(E/2)+3)
    (by omega) (by omega) (by omega)
  obtain ⟨t, ht, hit⟩ := (three_choices_iff_short_offset 1 1 (E/2)).mp choices
  obtain ⟨a, b, pa, pb, hab, sum⟩ := (offset_iff_pair ..).mp hit
  exact ⟨a, b, 2*t, pa, pb, hab, by omega, by lia, by omega⟩

/-- Extend the final interval of the existing nine-prime cover with the
new binary prefix. -/
theorem ternary_through_109783779 {N : ℕ} (hn : 7 ≤ N) (hi : N ≤ 109783779) (ho : N%2 = 1) :
    IsThreeUnifiedPrimeSum N := by
  by_cases old : N ≤ 109273269
  · exact ternary_through_109273269 hn old ho
  · obtain ⟨w⟩ := goldbach_through_13783768 (E := N-96000011) (by lia) (by lia) (by omega)
    exact ⟨96000011, w.p₁, w.p₂, by change Nat.Prime 96000011; norm_num, w.hp₁, w.hp₂, by lia [w.h_sum]⟩

/-- Only one shift class modulo three is active at each prime anchor. -/
def ThreevenMURCoverageFrom (cutoff : ℕ) : Prop :=
  ∀ P Q s : ℕ, P.Prime → 3 ≤ P → IsNextPrimeAboveCutoff P Q →
    let E := P+3+2*s
    cutoff ≤ E → E ≤ Q+1 → s%3 = P%3 → ¬ (oddSlot s).Prime →
    ¬ (E-5).Prime → ¬ (E-7).Prime → (shiftedOverlapHits P s).Nonempty

theorem threeven_pair_of_MUR_shifts {A B E cutoff : ℕ} (cover : ThreevenMURCoverageFrom cutoff)
    (h14 : 14 ≤ E) (large : cutoff ≤ E) (he : E%6 = 0) : (pulsePrimePairs A B E).Nonempty := by
  have pair_of_small (c : ℕ) (hc : c.Prime) (hl : 2*c ≤ E) (hg : (E-c).Prime) :
      (pulsePrimePairs A B E).Nonempty :=
    (pulsePrimePairs_iff_goldbach ..).mpr ⟨⟨c, E-c, hc, hg, by lia, by lia⟩⟩
  by_cases h5 : (E-5).Prime
  · exact pair_of_small 5 Nat.prime_five (by lia) h5
  by_cases h7 : (E-7).Prime
  · exact pair_of_small 7 (by decide) (by lia) h7
  obtain ⟨P, ⟨hp, h₃, Q, s, hq, rfl, stop⟩, _⟩ :=
    ForwardBitmapStepping.unique_step (by lia : 6 ≤ E) (by omega : E%2=0)
  apply (pulsePrimePairs_iff_goldbach ..).mpr
  apply ForwardBitmapStepping.goldbach_of_shifted_hit (hp.eq_two_or_odd.resolve_left (by lia)) h₃
  by_cases primeOffset : (oddSlot s).Prime
  · exact ⟨0, ForwardBitmapStepping.prime_offset_hits hp h₃ hq stop primeOffset⟩
  · exact cover P Q s hp h₃ hq large stop (by omega) primeOffset h5 h7

/-- To prescribe the small third prime for every odd N, the first
uncovered binary Threeven is 13,783,770. -/
theorem three_small_primes_of_MUR_shifts {A B N : ℕ} (cover : ThreevenMURCoverageFrom 13783770)
    (hn : 7 ≤ N) (ho : N%2 = 1) : ∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B N c := by
  apply ternary_from_threeven_tail _ hn ho
  intro E hE he
  by_cases hi : E < 13783770
  · exact threeven_through_13783764 (by lia) hi he
  · exact threeven_pair_of_MUR_shifts cover (by lia) (by lia) he

/-- For unrestricted ternary existence the nine-prime prefix supplies the
longer handoff. At N=109,783,781 the router selects 5 and E=109,783,776. -/
theorem ternary_of_threeven_MUR_shifts {N : ℕ} (cover : ThreevenMURCoverageFrom 109783776)
    (hn : 7 ≤ N) (ho : N%2 = 1) : IsThreeUnifiedPrimeSum N := by
  by_cases hi : N ≤ 109783779
  · exact ternary_through_109783779 hn hi ho
  obtain ⟨hs, pc, hlo, hm⟩ := threeven_selector (by lia : 9 ≤ N) ho
  have big : 109783776 ≤ N-threevenTernaryPrime N := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  exact ternary_of_third (A := 1) (B := 1) (c := threevenTernaryPrime N)
    ⟨pc, by lia, threeven_pair_of_MUR_shifts cover (by lia) big hm⟩

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
