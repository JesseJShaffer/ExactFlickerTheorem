module

public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
public import ExactSpecies.PseudoRSC_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PseudoRSCBridge

@[expose] public section

/-- Projects `(Band1_PA, Band2_SQA, Band3_CA)` channel energies at coordinate `n` directly from `#049`'s `reconstructedPulseNumerator` (`R10` DAG-safe FTDM band decoder). -/
def ftdmBandDepthAt (p n : ℕ) : ℕ :=
  ((Finset.Icc 1 (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec n p)).filter
    (fun e => BurauGapRepresentation.reconstructedPulseNumerator p e (n : ℤ) = (p : ℤ) ^ e)).card

def ftdmTriadicRankTriple (n : ℕ) : ℕ × ℕ × ℕ :=
  let S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  (∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.linExp (ftdmBandDepthAt p n),
   ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (ftdmBandDepthAt p n),
   ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (ftdmBandDepthAt p n))

private theorem ftdmBandDepthAt_eq_eDepthExec {n p : ℕ} (hn : 1 ≤ n)
    (hp_mem : p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n) :
    ftdmBandDepthAt p n = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
  unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset at hp_mem
  obtain ⟨hp, hp_dvd⟩ :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp hp_mem
  have hp_le_n : p ≤ n := Nat.le_of_dvd hn hp_dvd
  have hv_le_emax : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤
      Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec n p :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.pex_sixField_reconstruct_compositeBase_and_ownerExpFiber
      hn hp.two_le hp.two_le hp_le_n).2.2.2.2.2.2.2.2.1
  set v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  set M := Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec n p
  obtain ⟨hdvd_v, hnot_v1⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hp.two_le
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hfilt : (Finset.Icc 1 M).filter
      (fun e => BurauGapRepresentation.reconstructedPulseNumerator p e (n : ℤ) = (p : ℤ) ^ e) =
      Finset.Icc 1 v := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc,
      BurauGapRepresentation.reconstructedPulseNumerator_eq]
    have hp_pow_ne : (p : ℤ) ^ e ≠ 0 := pow_ne_zero e hpz
    have heq_iff : (p : ℤ) ^ e * BurauGapRepresentation.depthPulse p e (n : ℤ) = (p : ℤ) ^ e ↔
        e ≤ v := by
      unfold BurauGapRepresentation.depthPulse
      simp only [← Int.natCast_pow, Int.natCast_dvd_natCast]
      constructor
      · intro heq
        by_cases hd : p ^ e ∣ n
        · by_contra hgt
          exact hnot_v1 ((pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))).trans hd)
        · simp [hd] at heq; exact absurd heq.symm hp_pow_ne
      · intro hle
        simp [(pow_dvd_pow p hle).trans hdvd_v]
    rw [heq_iff]
    exact ⟨fun ⟨⟨he1, _⟩, hev⟩ => ⟨he1, hev⟩,
      fun ⟨he1, hev⟩ => ⟨⟨he1, hev.trans hv_le_emax⟩, hev⟩⟩
  unfold ftdmBandDepthAt
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]

theorem ftdmTriadicRankTriple_recovers_modelA_and_modelB {n : ℕ} (hn : 1 ≤ n) :
    let (k, B, ell) := ftdmTriadicRankTriple n
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    (k, B, ell) = (I.k, I.B, I.ell) ∧
    k + B + 2 * ell = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I ∧
    k + ell + Topologies.Domains.NaturalNumbers.natMin 1 (B + ell) =
      ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I := by
  have hsum : ∀ f : ℕ → ℕ,
      (∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, f (ftdmBandDepthAt p n)) =
        ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) :=
    fun f => Finset.sum_congr rfl fun p hp => congrArg f (ftdmBandDepthAt_eq_eDepthExec hn hp)
  have hk : (ftdmTriadicRankTriple n).1 = (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).k := by
    unfold ftdmTriadicRankTriple ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of
    exact hsum _
  have hB : (ftdmTriadicRankTriple n).2.1 = (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).B := by
    unfold ftdmTriadicRankTriple ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of
    exact hsum _
  have hell : (ftdmTriadicRankTriple n).2.2 = (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell := by
    unfold ftdmTriadicRankTriple ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of
    exact hsum _
  dsimp only
  rw [hk, hB, hell]
  exact ⟨rfl, rfl, rfl⟩

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PseudoRSCBridge
