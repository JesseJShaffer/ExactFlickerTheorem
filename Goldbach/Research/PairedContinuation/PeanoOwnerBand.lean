import Goldbach.Research.PairedContinuation.PeanoOwnerWindow
import Goldbach.Research.TernaryContinuance.ThreevenMURBand

/-! A full primorial band using earlier upper pulses and the Peano owner
spacing theorem. The ten remaining upper source masks are never consulted
in the band calculation. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.SquareTailCoverage (sources mem_sources joinRays joinRays_bit
  pulseTrain pulseTrain_bit)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentRay segmentRay_bit)
open Goldbach.Research.PairedFTDMWave (firstPulseOwner_eq)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open Goldbach.Research.TernaryContinuance (goldbach_through_13783768)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- Square-onset pulse mask on a translated segment, stopped before z.
Both low exceptional bits are handled explicitly. -/
def parentSegment (lo width z : ℕ) : ℕ :=
  let window := 2^width-1
  let hits := (3 >>> lo) ||| joinRays (sources (z-1)) (segmentRay lo width)
  window &&& (window ^^^ hits)

theorem parentSegment_bit (A lo width z i : ℕ) :
    (parentSegment lo width z).testBit i = true ↔
      i < width ∧ 2 ≤ lo+i ∧ earlierOwnersClear A z (lo+i) := by
  have low := Nat.testBit_two_pow_sub_one 2 (lo+i)
  change (3 : ℕ).testBit (lo+i) = decide (lo+i < 2) at low
  rw [parentSegment, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight, low, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < width
  · by_cases hn : 2 ≤ lo+i
    · have blocked : (joinRays (sources (z-1)) (segmentRay lo width)).testBit i = true ↔
          ¬ earlierOwnersClear A z (lo+i) := by
        rw [joinRays_bit, earlierOwnersClear, firstPulseOwner_eq hn]
        constructor
        · rintro ⟨p, hp, shot⟩ (he | hrough)
          · obtain ⟨hs, hd⟩ := (segmentRay_bit (mem_sources.mp hp).2.pos hi).mp shot
            have hprime := Nat.prime_def_minFac.mpr ⟨hn, he⟩
            have hpn := (Nat.prime_dvd_prime_iff_eq (mem_sources.mp hp).2 hprime).mp hd
            have hlt : p < p*p := by nlinarith [(mem_sources.mp hp).2.two_le]
            omega
          · obtain ⟨hpz, hpr⟩ := mem_sources.mp hp
            have hd := ((segmentRay_bit hpr.pos hi).mp shot).2
            have := Nat.minFac_le_of_dvd hpr.two_le hd
            have := hpr.two_le
            omega
        · intro h
          obtain ⟨hne, hlt⟩ := not_or.mp h
          let n := lo+i
          have hp : n.minFac.Prime := Nat.minFac_prime (show n ≠ 1 by dsimp [n]; omega)
          have hc : ¬ n.Prime := fun hpr => hne hpr.minFac_eq
          have hsq := Nat.minFac_sq_le_self (by dsimp [n]; omega : 0 < n) hc
          exact ⟨n.minFac, mem_sources.mpr ⟨by dsimp [n]; omega, hp⟩,
            (segmentRay_bit hp.pos hi).mpr ⟨by simpa only [sq] using hsq, Nat.minFac_dvd n⟩⟩
      simp [hi, hn, show ¬lo+i < 2 by omega, Bool.eq_false_iff, blocked]
    · simp [hi, hn, show lo+i < 2 by omega]
  · simp [hi]

private def requireGroups (window : ℕ) (mask : ℕ → ℕ) : List ℕ → ℕ
  | [] => window
  | g::gs => mask g &&& requireGroups window mask gs

private theorem requireGroups_sound {window i : ℕ} {mask : ℕ → ℕ} {gs : List ℕ}
    (hit : (requireGroups window mask gs).testBit i = true) :
    ∀ g ∈ gs, (mask g).testBit i = true := by
  induction gs with
  | nil => simp
  | cons a as ih =>
    rw [requireGroups, Nat.testBit_and, Bool.and_eq_true] at hit
    exact fun g hg => (List.mem_cons.mp hg).elim (fun he => he ▸ hit.1) (ih hit.2 g)

private def bandLo := 27*510510
private def width := 510510
private def cap := 7401
private def firstTail := 3701
private def groupMask (upper block g : ℕ) : ℕ :=
  joinRays ((sources cap).filter fun a => a%2 = 1 ∧ (a/block)%11 = g)
    (fun a => upper >>> (cap-a))

private def groupCoverage : ℕ :=
  let upper := parentSegment (bandLo-cap) (width+cap) firstTail
  joinRays [673,313,149] fun block =>
    requireGroups (2^width-1) (groupMask upper block) (List.range 11)

private def evenPositions := (2^width-1) &&& pulseTrain 2 (width.log2+1)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
set_option exponentiation.threshold 1100000 in
private theorem checked_parent_groups : groupCoverage &&& evenPositions = evenPositions := by
  decide +kernel

/-- For every prescribed even in the band, one partition has eleven
occupied groups. Only primes below 3701 were tested on the upper side. -/
theorem eleven_parent_groups {A E : ℕ} (hlo : 13783770 ≤ E) (hhi : E < 14294280)
    (he : E%2 = 0) :
    ∃ block ∈ [673,313,149], ∀ g : Fin 11, ∃ a : ℕ, a ≤ 7401 ∧ a%2 = 1 ∧
      a.Prime ∧ (a/block)%11 = g.val ∧ earlierOwnersClear A 3701 (E-a) := by
  let i := E-bandLo
  have hi : i < width := by dsimp [i, bandLo, width]; omega
  have hdiv : 2 ∣ i := Nat.dvd_of_mod_eq_zero (by dsimp [i, bandLo]; omega)
  have hpos : evenPositions.testBit i = true := by
    have hp := Nat.lt_log2_self (n := width)
    simp only [evenPositions, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq, pulseTrain_bit (by decide : 0 < 2)]
    exact ⟨hi, hdiv, by omega⟩
  have hh := congrArg (fun n : ℕ => n.testBit i) checked_parent_groups
  change (groupCoverage &&& evenPositions).testBit i = _ at hh
  rw [Nat.testBit_and, hpos, Bool.and_true] at hh
  obtain ⟨block, hb, hit⟩ := (joinRays_bit ..).mp hh
  refine ⟨block, hb, fun g => ?_⟩
  have mask := requireGroups_sound hit g.val (List.mem_range.mpr g.isLt)
  obtain ⟨a, ha, hupper⟩ := (joinRays_bit ..).mp mask
  simp only [List.mem_filter, decide_eq_true_eq, mem_sources] at ha
  rw [Nat.testBit_shiftRight, parentSegment_bit A] at hupper
  have addr : bandLo-cap+(cap-a+i) = E-a := by
    have hab : a ≤ 7401 := ha.1.1
    change 13783770-7401+(7401-a+(E-13783770)) = E-a
    omega
  refine ⟨a, ha.1.1, ha.2.1, ha.1.2, ha.2.2, ?_⟩
  rw [← addr]
  exact hupper.2.2

private theorem ten_remaining : (windowSources 3701 14294279).card = 10 := by
  have root : Nat.sqrt 14294279 = 3780 := by decide +kernel
  have eqn : windowSources 3701 14294279 =
      (Finset.Icc 3701 3780).filter (fun p => OtherLocalLawsAndLimits.isPrimeSqrtExec p) := by
    ext p
    simp only [windowSources, root, Finset.mem_filter, OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime]
    rfl
  rw [eqn]
  decide +kernel

/-- At most ten distinct upper rows of this bank can have a remaining
owner. The eleven distinct parents therefore supply a full FTDM winner. -/
theorem peano_owner_band {A E : ℕ} (hA : 0 < A) (hlo : 13783770 ≤ E)
    (hhi : E < 14294280) (he : E%2 = 0) : (frameWinners A E).Nonempty := by
  classical
  obtain ⟨block, _, hgroups⟩ := eleven_parent_groups (A := A) hlo hhi he
  choose a ha using hgroups
  let shift := fun g : Fin 11 => (7401-a g)/2
  have location (g : Fin 11) : 7401 = a g+2*shift g := by
    dsimp only [shift]
    obtain ⟨hb, hodd, _⟩ := ha g
    omega
  have inj : Function.Injective shift := by
    intro g k eqn
    have same : a g = a k := by lia [location g, location k]
    exact Fin.ext ((ha g).2.2.2.1.symm.trans (same ▸ (ha k).2.2.2.1))
  let J := Finset.univ.image shift
  have count : J.card = 11 := by simp [J, Finset.card_image_of_injective _ inj]
  let u := E-7401
  have bank (j : ℕ) (hj : j ∈ J) : let n := u+2*j
      j < 3701 ∧ 2 ≤ E-n ∧ E-n ≤ E/2 ∧ n ≤ E ∧ n ≤ 14294279 ∧
      (E-n).Prime ∧ earlierOwnersClear A 3701 n := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hab, _, hap, _, hclear⟩ := ha g
    have addr : u+2*shift g = E-a g := by dsimp [u]; lia [location g]
    dsimp only
    rw [addr, Nat.sub_sub_self (show a g ≤ E by omega)]
    exact ⟨by lia [location g, hap.two_le], hap.two_le, by omega, Nat.sub_le ..,
      by omega, hap, hclear⟩
  have budget := prescribed_target_owner_budget (A := A) (E := E) (u := u) J
    hA (by decide : 3 ≤ 3701) le_rfl bank
  rw [count, ten_remaining] at budget
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (J.filter fun j => E-(u+2*j) ∈ frameWinners A E).card)
  exact ⟨_, (Finset.mem_filter.mp hj).2⟩

theorem goldbach_through_14294278 {E : ℕ} (h4 : 4 ≤ E) (hi : E ≤ 14294278) (he : E%2 = 0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases old : E ≤ 13783768
  · exact goldbach_through_13783768 h4 old he
  · exact (frameWinners_nonempty_iff_goldbach (A := 30) (by decide) E).mp
      (peano_owner_band (by decide) (by omega) (by omega) he)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
