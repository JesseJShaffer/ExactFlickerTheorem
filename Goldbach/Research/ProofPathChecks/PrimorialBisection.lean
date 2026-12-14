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
    have hmul : 4 * (510510 * (37 * t / 2)) ≤ 37777740 * t := by
      calc 4 * (510510 * (37 * t / 2))
          = 1021020 * (2 * (37 * t / 2)) := by ring
        _ ≤ 1021020 * (37 * t) := Nat.mul_le_mul_left 1021020 (Nat.mul_div_le (37 * t) 2)
        _ = 37777740 * t := by ring
    have hsub : 7292 + 37777740 * t - 5 = 7287 + 37777740 * t := by
      rw [Nat.add_comm 7292, Nat.add_sub_assoc (by norm_num : 5 ≤ 7292), Nat.add_comm]
    rw [hsub]
    exact Nat.lt_of_le_of_lt hmul (Nat.lt_add_of_pos_left (by norm_num : 0 < 7287))
  have hroot : (familyTarget t - 5).sqrt < 2*(halfHead t + 1) := by
    unfold halfHead
    linarith [Nat.div_add_mod (familyTarget t - 5).sqrt 2,
      Nat.mod_lt (familyTarget t - 5).sqrt (by norm_num : 0 < 2)]
  have hsquare := Nat.sqrt_lt'.mp hroot
  rw [mul_pow] at hsquare
  refine ⟨?_, hcut, by linarith⟩
  unfold childEnd familyTarget
  congr 1
  have h4 : (7292 + 37777740 * t) / 4 = 1823 + 9444435 * t := by
    rw [show 7292 + 37777740 * t = 4 * (1823 + 9444435 * t) by ring,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  rw [h4]
  have hdm := (Nat.div_add_mod (37 * t) 2).symm
  have hrem : (37 * t) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt (37 * t) (by norm_num : 0 < 2))
  have hsplit : 1823 + 9444435 * t =
      510510 * (37 * t / 2) + (1823 + 255255 * (37 * t % 2)) := by
    calc 1823 + 9444435 * t
        = 1823 + 255255 * (37 * t) := by ring
      _ = 1823 + 255255 * (2 * (37 * t / 2) + 37 * t % 2) := by rw [← hdm]
      _ = 510510 * (37 * t / 2) + (1823 + 255255 * (37 * t % 2)) := by ring
  have hrem_lt : 1823 + 255255 * (37 * t % 2) < 510510 := by linarith
  rw [hsplit, Nat.mul_add_div (by norm_num : 0 < 510510), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

private theorem mem_child_bounds {t a : ℕ} (ha : a ∈ lowerChild t) : 5 ≤ a ∧ a < childEnd t :=
  Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1

private theorem tail_above {H z q : ℕ}
    (hq : q ∈ derivedGeneratorFinset H \ derivedGeneratorFinset z) : z+1 ≤ q := by
  obtain ⟨hH, hz⟩ := Finset.mem_sdiff.mp hq
  have hp := (mem_derivedGeneratorFinset_iff_prime.mp hH).2
  by_contra h
  exact hz (mem_derivedGeneratorFinset_iff_prime.mpr ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge h), hp⟩)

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
    obtain ⟨ha5, haC⟩ := mem_child_bounds ha
    dsimp only [id]
    have haE5 : a < E - 5 :=
      haC.trans ((Nat.le_mul_of_pos_left (childEnd t) (by norm_num : 0 < 4)).trans_lt hcut)
    have ha5E : a + 5 < E := Nat.lt_sub_iff_add_lt.mp haE5
    exact ⟨⟨(by norm_num : 2 ≤ 5).trans ha5, haE5.le⟩,
      ⟨Nat.le_sub_of_add_le ((Nat.add_le_add_right (by norm_num : 2 ≤ 5) a).trans
        (by rw [Nat.add_comm]; exact ha5E.le)), Nat.sub_le_sub_left ha5 E⟩⟩
  calc
    frameWinners A E ∩ R = R.filter fun a => (id a).Prime ∧ (E-a).Prime := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_filter, mem_frameWinners hA, id_eq]
      constructor
      · exact fun ⟨⟨_, hp, hu⟩, ha⟩ => ⟨ha, hp, hu⟩
      · rintro ⟨ha, hp, hu⟩
        obtain ⟨ha5, haC⟩ := mem_child_bounds ha
        have h2a : a * 2 ≤ E := by
          have h1 : 2 * a < E - 5 :=
            ((Nat.mul_le_mul_left 2 haC.le).trans
              (Nat.mul_le_mul_right (childEnd t) (by norm_num : 2 ≤ 4))).trans_lt hcut
          rw [Nat.mul_comm]
          exact h1.le.trans (Nat.sub_le E 5)
        exact ⟨⟨⟨(by norm_num : 2 ≤ 5).trans ha5,
          (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h2a⟩, hp, hu⟩, ha⟩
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
        exact Nat.not_lt_of_ge (hq'.trans this) ha'
      exact or_iff_right hmiss

/-- The lower head alone proves primality at each of its surviving addresses in the aligned child. -/
theorem lower_prime_of_aligned_head {A t a : ℕ} (ha : a ∈ lowerChild t)
    (hclear : a ∉ cutoffPulseRows A (halfHead t) (lowerChild t) id) : a.Prime := by
  obtain ⟨ha5, haCut⟩ := mem_child_bounds ha
  by_contra hcomp
  have hp := Nat.minFac_prime (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num : 1 < 5) ha5))
  have hs : a.minFac^2 ≤ a := by
    simpa [sq] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (by norm_num : 0 < 5) ha5) hcomp
  have hb : a.minFac ≤ halfHead t := by
    by_contra h
    have hpow := Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_of_not_ge h)) 2
    have hlt := haCut.trans (aligned_cut_bounds t).2.2
    exact Nat.not_lt_of_ge (hpow.trans hs) hlt
  apply hclear
  apply Finset.mem_biUnion.mpr
  refine ⟨a.minFac, mem_derivedGeneratorFinset_iff_prime.mpr ⟨hb, hp⟩,
    Finset.mem_filter.mpr ⟨ha, hs, ?_⟩⟩
  simp [clockPulse_eq hp.pos, Nat.minFac_dvd]

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialBisection
