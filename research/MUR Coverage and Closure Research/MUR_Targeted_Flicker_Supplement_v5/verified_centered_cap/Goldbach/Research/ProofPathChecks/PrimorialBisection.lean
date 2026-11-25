import Goldbach.Research.TwinGoldbachTransfer

/-! The growing left child of the rail-8 progression on the physical lower address.
The calculation keeps the square-onset head on both endpoints and the late pulses
on the reflected upper address. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialBisection

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open Goldbach.Research.CatalanCorrelatedOwners (squareStrike cutoffPulseRows)
open Goldbach.Research.PairedFTDMWave (clockPulse_eq)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.TwinGoldbachTransfer
  (cleared sourceHits clippedFloor clippedFloor_eq_upper_tail tail_survivors_eq)

def familyTarget (t : ℕ) : ℕ := 7292 + 37777740*t

def childEnd (t : ℕ) : ℕ := 510510 * (37*t/2)

def halfHead (t : ℕ) : ℕ := (familyTarget t - 5).sqrt / 2

def lowerChild (t : ℕ) : Finset ℕ :=
  (Finset.Ico 5 (childEnd t)).filter fun a => a % 6 = 1

/-- The greatest multiple of 17# below the quarter-target lies below the first possible late square. -/
theorem aligned_cut_bounds (t : ℕ) :
    childEnd t = 510510 * (familyTarget t / 4 / 510510) ∧
    4 * childEnd t < familyTarget t - 5 ∧ childEnd t < (halfHead t + 1)^2 := by
  have hcut : 4 * childEnd t < familyTarget t - 5 := by
    unfold childEnd familyTarget
    omega
  have hroot : (familyTarget t - 5).sqrt < 2*(halfHead t + 1) := by unfold halfHead; omega
  have hsquare := Nat.sqrt_lt'.mp hroot
  rw [mul_pow] at hsquare
  refine ⟨?_, hcut, by omega⟩
  unfold childEnd familyTarget
  congr 1
  omega

private theorem mem_child_bounds {t a : ℕ} (ha : a ∈ lowerChild t) : 5 ≤ a ∧ a < childEnd t :=
  Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1

private theorem tail_above {H z q : ℕ}
    (hq : q ∈ derivedGeneratorFinset H \ derivedGeneratorFinset z) : z+1 ≤ q := by
  obtain ⟨hH, hz⟩ := Finset.mem_sdiff.mp hq
  have hp := (mem_derivedGeneratorFinset_iff_prime.mp hH).2
  by_contra h
  exact hz (mem_derivedGeneratorFinset_iff_prime.mpr ⟨by omega, hp⟩)

/-- The existing clipped floor on this child charges only upper pulses at the physical complement. -/
theorem aligned_upper_tail_floor (A t : ℕ) :
    let E := familyTarget t
    let b := halfHead t
    let R := lowerChild t
    let V := cleared A b R id (fun a => E-a)
    clippedFloor A (E-5) b R id (fun a => E-a) =
      V.card - ∑ q ∈ derivedGeneratorFinset (E-5).sqrt \ derivedGeneratorFinset b,
        (V.filter fun a => squareStrike A q (E-a)).card := by
  apply clippedFloor_eq_upper_tail (b := halfHead t + 1)
  · exact fun _ hq => tail_above hq
  · intro a ha
    exact (mem_child_bounds (Finset.mem_sdiff.mp ha).1).2.trans (aligned_cut_bounds t).2.2

/-- On every family member, removing the union of upper tail pulses gives exactly the FTDM winning addresses on the child. -/
theorem aligned_upper_tail_winners {A : ℕ} (hA : 0 < A) (t : ℕ) :
    let E := familyTarget t
    let b := halfHead t
    let R := lowerChild t
    let V := cleared A b R id (fun a => E-a)
    let D := derivedGeneratorFinset (E-5).sqrt \ derivedGeneratorFinset b
    frameWinners A E ∩ R = V \ D.biUnion (fun q => V.filter fun a => squareStrike A q (E-a)) := by
  intro E b R V D
  have hcut : 4 * childEnd t < E - 5 := (aligned_cut_bounds t).2.1
  have hphys (a : ℕ) (ha : a ∈ R) : (2 ≤ id a ∧ id a ≤ E-5) ∧ (2 ≤ E-a ∧ E-a ≤ E-5) := by
    obtain ⟨_, _⟩ := mem_child_bounds ha
    dsimp only [id]
    omega
  calc
    frameWinners A E ∩ R = R.filter fun a => (id a).Prime ∧ (E-a).Prime := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_filter, mem_frameWinners hA, id_eq]
      constructor
      · exact fun ⟨⟨_, hp, hu⟩, ha⟩ => ⟨ha, hp, hu⟩
      · rintro ⟨ha, hp, hu⟩
        obtain ⟨_, _⟩ := mem_child_bounds ha
        exact ⟨⟨by omega, hp, hu⟩, ha⟩
    _ = V \ D.biUnion (sourceHits A V id (fun a => E-a)) := (tail_survivors_eq R _ _ hphys).symm
    _ = _ := by
      apply congrArg (V \ ·)
      apply Finset.biUnion_congr rfl
      intro q hq
      apply Finset.filter_congr
      intro a ha
      have ha' := (mem_child_bounds (Finset.mem_sdiff.mp ha).1).2.trans (aligned_cut_bounds t).2.2
      have hq' := Nat.pow_le_pow_left (tail_above hq) 2
      have hmiss : ¬ squareStrike A q (id a) := fun h => by
        have := h.1
        change q^2 ≤ a at this
        change (halfHead t + 1)^2 ≤ q^2 at hq'
        omega
      exact or_iff_right hmiss

/-- The lower head alone proves primality at each of its surviving addresses in the aligned child. -/
theorem lower_prime_of_aligned_head {A t a : ℕ} (ha : a ∈ lowerChild t)
    (hclear : a ∉ cutoffPulseRows A (halfHead t) (lowerChild t) id) : a.Prime := by
  obtain ⟨ha5, haCut⟩ := mem_child_bounds ha
  by_contra hcomp
  have hp := Nat.minFac_prime (by omega : a ≠ 1)
  have hs : a.minFac^2 ≤ a := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hb : a.minFac ≤ halfHead t := by
    by_contra h
    have hpow := Nat.pow_le_pow_left (by omega : halfHead t + 1 ≤ a.minFac) 2
    have := haCut.trans (aligned_cut_bounds t).2.2
    omega
  apply hclear
  apply Finset.mem_biUnion.mpr
  refine ⟨a.minFac, mem_derivedGeneratorFinset_iff_prime.mpr ⟨hb, hp⟩,
    Finset.mem_filter.mpr ⟨ha, hs, ?_⟩⟩
  simp [clockPulse_eq hp.pos, Nat.minFac_dvd]

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialBisection
