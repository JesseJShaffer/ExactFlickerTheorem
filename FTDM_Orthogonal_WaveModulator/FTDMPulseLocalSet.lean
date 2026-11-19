module

public import FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster
public import FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet

@[expose] public section

/-- **Complete Modulator-Coded Coordinate Sample (`FTDMCodedSample`, `PREF-1` + `PREF-2` + `PREF-4`):**
    Carries `(waveQuot, waveSlot)` at anchor `A`, LPF/GPF `(divisor, cofactor)` quotients, FTDM band-decoded
    `IndexedRSC5Tuple`, oscilloscope `(R, S, C)`, `ExactSpecies14`, `PseudoSpecies9`, `(rankA, rankB)`, and `mod12Rail`
    directly into Stages 6, 7, 8 (`#113`), and 9 (`#115`) with zero downstream fragment reassembly! -/
structure FTDMCodedSample (A : ℕ) where
  n : ℕ
  waveQuot : ℕ
  waveSlot : ℕ
  lpfDivisor : ℕ
  lpfCofactor : ℕ
  gpfDivisor : ℕ
  gpfCofactor : ℕ
  rsc5 : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
  oscRSC : ℕ × ℕ × ℕ
  species14 : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
  pseudo9 : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9
  rankA : ℕ
  rankB : ℕ
  mod12Rail : Option ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail
  deriving DecidableEq, Repr

def decodeFTDMSample (A n : ℕ) : FTDMCodedSample A :=
  let rsc := ExactRSCBridge.bandDecodedIndexedRSC5 n
  let gpf := FlickerWaveform.ExactFlicker.gpfMaxPrime n
  { n := n
    waveQuot := n / A
    waveSlot := n % A
    lpfDivisor := Topologies.Domains.PvenDomains.unitYV4 n
    lpfCofactor := Topologies.Domains.PvenDomains.unitZV4 n
    gpfDivisor := gpf
    gpfCofactor := n / gpf
    rsc5 := rsc
    oscRSC := Experimental.PrimeEX_oscilloscope.oscilloscopeTraceAt
      (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n) n
    species14 := ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple rsc
    pseudo9 := ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of rsc
    rankA := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA rsc
    rankB := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB rsc
    mod12Rail := ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf n }

/-- **Stage 5 Terminal Gateway (`FTDMLocalWindowSet`, Untrimmed Carrier + Quotient & RSC Fibers):**
    Packages `[lo, hi]` (`2 ≤ lo ≤ hi`) with its untrimmed `carrier`, √`hi` `activeChannels`, `primeSet`,
    `compositeSet`, `lpfFiber`, `speciesFiber`, `FTDMWindowDeconstruction`, and per-point `sampleAt`! -/
structure FTDMLocalWindowSet (A lo hi : ℕ) where
  carrier : Finset ℕ
  activeChannels : Finset ℕ
  primeSet : Finset ℕ
  compositeSet : Finset ℕ
  lpfFiber : ℕ → Finset ℕ
  speciesFiber : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 → Finset ℕ
  deconstruction : FTDMWaveform.FTDMWindowDeconstruction (Finset.Icc lo hi)
  sampleAt : ℕ → FTDMCodedSample A
  h_disj : Disjoint primeSet compositeSet
  h_union : primeSet ∪ compositeSet = Finset.Icc lo hi

def buildFTDMLocalWindowSet (A lo hi : ℕ) (_hlo : 2 ≤ lo) : FTDMLocalWindowSet A lo hi :=
  let C := Finset.Icc lo hi
  let P_set := C.filter (fun n => Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅)
  let Comp_set := C.filter (fun n => !(Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅))
  { carrier := C
    activeChannels := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter
      (fun q => Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅)
    primeSet := P_set
    compositeSet := Comp_set
    lpfFiber := fun q => Comp_set.filter (fun n => Topologies.Domains.PvenDomains.unitYV4 n = q)
    speciesFiber := fun sp => C.filter
      (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)
    deconstruction := FTDMWaveform.buildFTDMWindowDeconstruction C
    sampleAt := decodeFTDMSample A
    h_disj := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by simp [h1] at h2)
    h_union := by
      ext n; simp only [C, P_set, Comp_set, Finset.mem_union, Finset.mem_filter]
      by_cases hd : Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅ <;> simp [hd] }

theorem decodeFTDMSample_reconstruct_and_rsc_sound {A n : ℕ} (_hA : 1 ≤ A) (hn : 2 ≤ n) :
    let S := decodeFTDMSample A n
    A * S.waveQuot + S.waveSlot = n ∧
    S.lpfDivisor * S.lpfCofactor = n ∧
    S.gpfDivisor * S.gpfCofactor = n ∧
    S.rsc5 = ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n ∧
    (S.species14 = .P_A ↔ n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) := by
  have hn1 : 1 ≤ n := by linarith
  have hrsc := (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn1).1
  have hgpf_dvd : FlickerWaveform.ExactFlicker.gpfMaxPrime n ∣ n := by
    unfold FlickerWaveform.ExactFlicker.gpfMaxPrime
      ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset
    have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hne : (Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n).Nonempty :=
      ⟨n.minFac, (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
        ⟨hm_pr, Nat.minFac_dvd n⟩⟩
    simp only [hne, ↓reduceDIte]
    exact ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp
      (Finset.max'_mem _ hne)).2
  dsimp only [decodeFTDMSample]
  refine ⟨Nat.div_add_mod n A,
    (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn).2.2,
    Nat.mul_div_cancel' hgpf_dvd, hrsc, ?_⟩
  rw [hrsc]
  exact FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn

open Classical in
theorem mkFTDMLocalWindowSet (A : ℕ) {lo hi : ℕ} (hlo : 2 ≤ lo) :
    let L := buildFTDMLocalWindowSet A lo hi hlo
    L.carrier = Finset.Icc lo hi ∧
    L.activeChannels = (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter Nat.Prime ∧
    L.primeSet = (Finset.Icc lo hi).filter
      (fun n => n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ∧
    L.compositeSet.card =
      ∑ q ∈ L.activeChannels, (L.lpfFiber q).card ∧
    (∀ sp, L.speciesFiber sp = (Finset.Icc lo hi).filter
      (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)) ∧
    L.sampleAt = decodeFTDMSample A := by
  set L := buildFTDMLocalWindowSet A lo hi hlo
  have hact : L.activeChannels =
      (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter Nat.Prime := by
    ext q
    simp only [L, buildFTDMLocalWindowSet, Finset.mem_filter, beq_iff_eq]
    exact and_congr_right fun hq =>
      (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal (Finset.mem_Icc.mp hq).1).1.symm
  have hpr : L.primeSet =
      (Finset.Icc lo hi).filter
        (fun n => n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) := by
    ext n
    simp only [L, buildFTDMLocalWindowSet, Finset.mem_filter, beq_iff_eq]
    exact and_congr_right fun hn =>
      (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal
        (hlo.trans (Finset.mem_Icc.mp hn).1)).1.symm
  have hcomp_card : L.compositeSet.card = ∑ q ∈ L.activeChannels, (L.lpfFiber q).card := by
    dsimp only [L, buildFTDMLocalWindowSet]
    apply Finset.card_eq_sum_card_fiberwise
    intro n hn
    obtain ⟨hn_icc, hne_emp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
    have hn2 : 2 ≤ n := hlo.trans hn_lo
    have hnot_emp : Topologies.Domains.PvenDomains.detectionZeroSupport n ≠ ∅ := by
      simpa using hne_emp
    have hnp : ¬ Nat.Prime n := fun hp =>
      hnot_emp ((Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hn2).1.mp hp)
    have hy_eq : Topologies.Domains.PvenDomains.unitYV4 n = n.minFac :=
      (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).1
    have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    obtain ⟨_, hm_le_n⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hn2 hnp
    have hm_le_hi : n.minFac ≤ Topologies.Domains.NaturalNumbers.isqrtExec hi := by
      apply hm_le_n.trans
      rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
        Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
      exact Nat.sqrt_le_sqrt hn_hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hy_eq, beq_iff_eq]
    exact ⟨⟨hm_pr.two_le, hm_le_hi⟩,
      (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hm_pr.two_le).1.mp hm_pr⟩
  exact ⟨rfl, hact, hpr, hcomp_card, fun _ => rfl, rfl⟩

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
