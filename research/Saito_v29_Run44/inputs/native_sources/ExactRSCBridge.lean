module

public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
public import ExactSpecies.RSC_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactRSCBridge

@[expose] public section

/-- Decodes exact per-prime exponent depth `v_p(n)` from `reconstructedPulseNumerator` up to ceiling `D` (`p^D > n`). -/
def bandDecodedDepth (p D n : ℕ) : ℕ :=
  ((Finset.Icc 1 D).filter (fun e =>
    BurauGapRepresentation.reconstructedPulseNumerator p e (n : ℤ) = (p : ℤ) ^ e)).card

/-- Decodes the complete `IndexedRSC5Tuple` directly from orthogonal FTDM depth bands (`Step229.bandDecodedIndexedRSC`). -/
def bandDecodedIndexedRSC5 (n : ℕ) : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple :=
  let S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  let k := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.linExp (bandDecodedDepth p n n)
  let j := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd (bandDecodedDepth p n n)
  let ell := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (bandDecodedDepth p n n)
  let s := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd (bandDecodedDepth p n n)
  let B := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (bandDecodedDepth p n n)
  { k := k, j := j, j0 := j - s, ell := ell, c0 := ell - s, s := s, B := B }

theorem bandDecodedDepth_eq_eDepthExec {p D n : ℕ}
    (hn : 1 ≤ n) (hp : 2 ≤ p) (hD : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ D) :
    bandDecodedDepth p D n = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
  set v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  obtain ⟨hdvd_v, hnot_v1⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hp
  have hpz : (p : ℤ) ≠ 0 := by linarith
  have hfilt : (Finset.Icc 1 D).filter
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
        have hd : p ^ e ∣ n := (pow_dvd_pow p hle).trans hdvd_v
        simp [hd]
    rw [heq_iff]
    exact ⟨fun ⟨⟨he1, _⟩, hev⟩ => ⟨he1, hev⟩, fun ⟨he1, hev⟩ => ⟨⟨he1, hev.trans hD⟩, hev⟩⟩
  unfold bandDecodedDepth
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]

theorem ftdm_band_decoded_rsc_eq_canonical {n : ℕ} (hn : 1 ≤ n) :
    bandDecodedIndexedRSC5 n = ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n ∧
    (∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      bandDecodedDepth p n n = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := by
  have hall : ∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      bandDecodedDepth p n n = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
    intro p hp_mem
    unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset at hp_mem
    have hp_pr : Nat.Prime p :=
      ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp hp_mem).1
    have hdvd_v := (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hp_pr.two_le).1
    have hv_le_n : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ n := by
      set v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
      have h1 : v ≤ 2 ^ v := le_of_lt v.lt_two_pow_self
      have h2 : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp_pr.two_le v
      exact (h1.trans h2).trans (Nat.le_of_dvd hn hdvd_v)
    exact bandDecodedDepth_eq_eDepthExec hn hp_pr.two_le hv_le_n
  refine ⟨?_, hall⟩
  unfold bandDecodedIndexedRSC5 ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of
  dsimp only
  have hsum : ∀ f : ℕ → ℕ,
      (∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, f (bandDecodedDepth p n n)) =
        ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) :=
    fun f => Finset.sum_congr rfl fun p hp => congrArg f (hall p hp)
  simp only [hsum]

/-- `Step229.bandDecodedSpeciesBurauGaps_eq_native`: Any species filter decoded from FTDM frequency bands
    produces the identical sorted physical `exactGapSignatureList` as native `indexedRSC5Of`! -/
theorem bandDecodedSpeciesBurauGaps_eq_canonical {rows : Finset ℕ}
    (hPos : ∀ n ∈ rows, 1 ≤ n)
    (keep : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple → Bool) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactGapSignatureList
      ((rows.filter (fun n => keep (bandDecodedIndexedRSC5 n))).sort (· ≤ ·)) =
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactGapSignatureList
      ((rows.filter (fun n => keep (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n))).sort (· ≤ ·)) := by
  have hfilt : rows.filter (fun n => keep (bandDecodedIndexedRSC5 n)) =
      rows.filter (fun n => keep (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n)) := by
    refine Finset.filter_congr fun n hn => ?_
    rw [(ftdm_band_decoded_rsc_eq_canonical (hPos n hn)).1]
  rw [hfilt]

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactRSCBridge
