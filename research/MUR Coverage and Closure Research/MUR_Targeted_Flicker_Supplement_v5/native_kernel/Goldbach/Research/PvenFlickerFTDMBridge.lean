module

public import Goldbach.Research.OffsetTimingReciprocalWave
public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
public import FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge
public import FlickerWaveform.Evolution.PseudoFibonacciGearTransitions
public import ExactSpecies.PvenDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PvenFlickerFTDMBridge

@[expose] public section

open OffsetTimingReciprocalWave
open Topologies.Domains.PvenDomains
open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open FTDM_Orthogonal_WaveModulator
open ExactRSCBridge BurauGapRepresentation TimeDivisionGapMultiplexor
open FTDMPulseLocalSet (buildFTDMLocalWindowSet)
open ExactSpecies.PvenDefinitions (disjointOwnedCompositePven)
open FlickerWaveform.Evolution.PseudoFibonacciGearTransitions (promoteExponent5Tuple
  promoteExponent5Tuple_matches_indexedRSC5Of)

/-- The three raw pulses fire at precisely the positive multiples of the channel. -/
theorem pvenRay_iff_pulses {A t r q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : A*t+r = m) :
    (m ∈ pvenRaySet q ↔ depthPulse q 1 (m : ℤ) = 1) ∧
    (m ∈ pvenRaySet q ↔ FlickerWaveform.PrimeFlicker_Definitions.wavesetDepthPulse A q 1 t r = 1) ∧
    (m ∈ pvenRaySet q ↔ PrimeWavePulseFrequencyBridge.scaledFreqPulse q m = (q : ℤ)) := by
  have hpos : (q : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  rw [FlickerWaveform.PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator hq, hg]
  change (1 ≤ m ∧ q ∣ m ↔ _) ∧ (1 ≤ m ∧ q ∣ m ↔ _) ∧ (1 ≤ m ∧ q ∣ m ↔ _)
  by_cases hd : q ∣ m <;>
    simp [hm, hd, depthPulse, PrimeWavePulseFrequencyBridge.scaledFreqPulse,
      OrthogonalFrequencyTDMmultiplexor.wOrth, Nat.mod_eq_zero_of_dvd,
      ← Nat.dvd_iff_mod_eq_zero, Int.natCast_dvd_natCast, Ne.symm hpos]

/-- The full q-depth band at a positive multiple, including the transition at its valuation. -/
theorem pven_depthBand_staircase {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) (j : ℕ) :
    let e := eDepthExec (q*k) q
    e = eDepthExec k q + 1 ∧
      depthBand q j ((q*k : ℕ) : ℤ) = if j < e then (q : ℤ)-1 else if j = e then -1 else 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hq.pos hk hq,
      LimitsAndBounds.GPFownershipRules.eDepthExec_prime_eq hq hq, ite_eq_left rfl, Nat.add_comm]
  · let e := eDepthExec (q*k) q
    obtain ⟨hd, hn⟩ := eDepthExec_spec (Nat.mul_pos hq.pos hk) hq.two_le
    have pulse (i : ℕ) : depthPulse q i ((q*k : ℕ) : ℤ) = if i ≤ e then 1 else 0 := by
      have he : q^i ∣ q*k ↔ i ≤ e := by
        refine ⟨fun hi => le_of_not_gt (fun h => hn ((pow_dvd_pow q h).trans hi)), ?_⟩
        exact fun hi => (pow_dvd_pow q hi).trans hd
      simp only [depthPulse, ← Int.natCast_pow, Int.natCast_dvd_natCast, he]
    change depthBand q j _ = if j < e then _ else if j = e then _ else _
    rw [depthBand, pulse, pulse]
    rcases lt_trichotomy j e with h | rfl | h
    · simp [h, h.le, Nat.succ_le_of_lt h]
    · simp
    · simp [h.not_ge, h.ne', h.not_gt, show ¬ j+1 ≤ e by linarith]

/-- Gating the q-ray by its least prime factor selects the previous primorial's
coprime multipliers, including the prime seed at multiplier one. -/
theorem chiLPF_pven_iff_prior_primorial_coset {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) :
    chiLPF (q*k) q = 1 ↔ Nat.Coprime k (primorialUpTo (q-1)) := by
  have hqk : 2 ≤ q*k := by simpa using (Nat.mul_le_mul hq.two_le hk)
  have hgate : chiLPF (q*k) q = 1 ↔ (q*k).minFac = q := by
    by_cases he : (q*k).minFac = q <;> simp [chiLPF, hqk, he]
  rw [hgate]
  by_cases hk1 : k = 1
  · subst k
    simp [hq.minFac_eq]
  have hk2 : 2 ≤ k := by
    rcases hk.eq_or_lt with h | h
    · exact False.elim (hk1 h.symm)
    · exact h
  have hpred := Nat.sub_add_cancel hq.pos
  have hnext : IsNextPrimeAboveCutoff (q-1) q :=
    ⟨hq, Nat.sub_lt hq.pos Nat.one_pos, fun _ h₁ h₂ => by linarith⟩
  rw [← PrimorialContinuation.rough_iff_primorial_coprime hnext hk2]
  have hmin := Nat.minFac_prime (by linarith : q*k ≠ 1)
  constructor
  · intro he
    rw [← he]
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime hk1).two_le ((Nat.minFac_dvd k).mul_left q)
  · intro hkq
    apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q k))
    rcases hmin.dvd_mul.mp (Nat.minFac_dvd (q*k)) with hd | hd
    · exact ((Nat.prime_dvd_prime_iff_eq hmin hq).mp hd).ge
    · exact hkq.trans (Nat.minFac_le_of_dvd hmin.two_le hd)

/-- All cofactor depths, together with the q-depth, reconstruct the species at q*k.
This holds on overlaps as well as on the owned channel. -/
theorem decoded_pven_progression {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) :
    let next := promoteExponent5Tuple (bandDecodedDepth q k k) (bandDecodedIndexedRSC5 k)
    next = bandDecodedIndexedRSC5 (q*k) ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple next =
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (q*k) := by
  have hpow := (eDepthExec_spec hk hq.two_le).1
  have hbound : eDepthExec k q ≤ k :=
    (Nat.le_of_lt (eDepthExec k q).lt_two_pow_self).trans
      ((Nat.pow_le_pow_left hq.two_le _).trans (Nat.le_of_dvd hk hpow))
  have hkq : 1 ≤ q*k := Nat.mul_pos hq.pos hk
  dsimp only
  rw [bandDecodedDepth_eq_eDepthExec hk hq.two_le hbound, (ftdm_band_decoded_rsc_eq_canonical hk).1,
    promoteExponent5Tuple_matches_indexedRSC5Of hk hq, Nat.mul_comm k q,
    (ftdm_band_decoded_rsc_eq_canonical hkq).1]
  exact ⟨rfl, rfl⟩

/-- On the carrier, membership in an owned composite Pven records its least prime factor. -/
theorem mem_owned_iff {E d u : ℕ} (hu : 2 ≤ u) (hE : u ≤ E) :
    u ∈ disjointOwnedCompositePven E d ↔ ¬ Nat.Prime u ∧ u.minFac = d := by
  have hy := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hu).1
  simp only [disjointOwnedCompositePven, Finset.mem_filter, Finset.mem_Icc, hu, hE, and_self,
    true_and, hy]
  constructor
  · rintro ⟨hlt, he⟩
    exact ⟨fun hp => (ne_of_lt hlt) (he.symm.trans hp.minFac_eq), he⟩
  · rintro ⟨hc, rfl⟩
    have hp := Nat.minFac_prime (by linarith : u ≠ 1)
    exact ⟨lt_of_le_of_ne (Nat.minFac_le (by linarith))
      (fun he => hc (he ▸ hp)), rfl⟩

/-- The FTDM window's LPF fiber stores exactly the project's owned composite Pven. -/
theorem window_lpfFiber_eq_owned (A E d : ℕ) :
    (buildFTDMLocalWindowSet A 2 E le_rfl).lpfFiber d = disjointOwnedCompositePven E d := by
  ext u
  change u ∈ ((Finset.Icc 2 E).filter (fun n => !(detectionZeroSupport n == ∅))).filter
    (fun n => unitYV4 n = d) ↔ _
  by_cases hu : u ∈ Finset.Icc 2 E
  · obtain ⟨h₂, hE⟩ := Finset.mem_Icc.mp hu
    rw [mem_owned_iff h₂ hE]
    simp only [Finset.mem_filter, hu, true_and, Bool.not_eq_true', beq_eq_false_iff_ne,
      ← Finset.nonempty_iff_ne_empty, c01_detectionZeroSupport_nonempty_iff_composite h₂,
      (c03_unitYV4_eq_minFac_and_unitZV4_eq_div h₂).1]
  · simp [disjointOwnedCompositePven, hu]

/-- On a cube-screened carrier the square-timed MUR strikes are the composite FTDM channel. -/
theorem offsetTimedFiber_eq_ftdm {E z d : ℕ} (A : ℕ) (U : Finset ℕ) (hd : Nat.Prime d)
    (hcube : E < (z+1)^3) (hU : ∀ u ∈ U, 2 ≤ u ∧ u ≤ E ∧ z < u.minFac) :
    offsetTimedFiber U d = U ∩ (buildFTDMLocalWindowSet A 2 E le_rfl).lpfFiber d := by
  rw [window_lpfFiber_eq_owned]
  ext u
  simp only [offsetTimedFiber, Finset.mem_filter, Finset.mem_inter]
  apply and_congr_right
  intro hu
  obtain ⟨h₂, hE, hz⟩ := hU u hu
  rw [mem_owned_iff h₂ hE]
  constructor
  · rintro ⟨hdv, hs⟩
    obtain ⟨hc, he⟩ := unique_offsetTimed_owner_of_subcubic h₂ hz hE hcube hd hdv hs
    exact ⟨hc, he.symm⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨Nat.minFac_dvd _, Nat.minFac_sq_le_self (by linarith) hc⟩

/-- An owned composite in the MUR window has a prime cofactor. The equal
cofactor produces SQ-A, and a strictly larger cofactor produces Pure P-2. -/
theorem timed_pven_cofactor_species {E z d u : ℕ} {U : Finset ℕ}
    (hd : Nat.Prime d) (hu : u ∈ offsetTimedFiber U d) (h₂ : 2 ≤ u) (hE : u ≤ E)
    (hz : z < u.minFac) (hcube : E < (z+1)^3) :
    ∃ k : ℕ, Nat.Prime k ∧ u = d*k ∧
      ((d = k ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf u = .SQ_A) ∨
       (d < k ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf u = .P_B ∧
        ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 u)) := by
  obtain ⟨_, hdv, hs⟩ := Finset.mem_filter.mp hu
  obtain ⟨hc, he⟩ := unique_offsetTimed_owner_of_subcubic h₂ hz hE hcube hd hdv hs
  obtain ⟨p, k, _, hk, _, hpk, hprod, hmin⟩ := subcubic_semiprime_factorization h₂ hz hE hcube hc
  obtain rfl : d = p := he.trans hmin
  refine ⟨k, hk, hprod, ?_⟩
  rcases hpk.eq_or_lt with rfl | hlt
  · refine Or.inl ⟨rfl, ?_⟩
    rw [hprod, ← sq]
    unfold ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of
    rw [LimitsAndBounds.PseudoGPFownershipRules.primeSupport_pow_prime hd (by norm_num : 1 ≤ 2)]
    simp only [Finset.sum_singleton, LimitsAndBounds.PseudoGPFownershipRules.eDepthExec_pow_prime hd hd]
    rfl
  · have hpure := (LimitsAndBounds.GPFownershipRules.isPurePk_two_iff h₂).mpr ⟨d,k,hd,hk,hlt,hprod⟩
    exact Or.inr ⟨hlt, by
      simp [ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf,
        ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple, hpure.2.1, hpure.2.2.1, hpure.2.2.2],
      hpure⟩

/-- A raw pulse rejected by square timing is either its own prime seed or a
multiple owned by an earlier prime. The seed alternative is needed on general carriers. -/
theorem mem_eliminatedGpfFiber_iff {E z d u : ℕ} {U : Finset ℕ} (hu : u ∈ U)
    (h₂ : 2 ≤ u) (hE : u ≤ E) (hz : z < u.minFac) (hcube : E < (z+1)^3) (hd : Nat.Prime d) :
    u ∈ eliminatedGpfFiber U d ↔ u = d ∨ (d ∣ u ∧ u.minFac < d) := by
  simp only [eliminatedGpfFiber, Finset.mem_filter, hu, true_and]
  constructor
  · rintro ⟨hdv, hs⟩
    by_cases hp : Nat.Prime u
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hd hp).mp hdv).symm
    · refine Or.inr ⟨hdv, lt_of_le_of_ne (Nat.minFac_le_of_dvd hd.two_le hdv) ?_⟩
      rintro rfl
      exact (Nat.not_le_of_gt hs) (Nat.minFac_sq_le_self (by linarith) hp)
  · rintro (rfl | ⟨hdv, hlt⟩)
    · exact ⟨dvd_rfl, by nlinarith [hd.two_le]⟩
    · refine ⟨hdv, lt_of_not_ge (fun hs => ?_)⟩
      exact (ne_of_lt hlt) (unique_offsetTimed_owner_of_subcubic h₂ hz hE hcube hd hdv hs).2.symm

end
end ExactFlickerTheorem.Goldbach.Research.PvenFlickerFTDMBridge
