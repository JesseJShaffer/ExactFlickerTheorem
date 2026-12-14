module

public import FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster
public import FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet

@[expose] public section

/-- **Complete Modulator-Coded Coordinate Sample (`FTDMCodedSample`, `PREF-1` + `PREF-2` + `PREF-4`, `v1.5.5`):**
    Carries `(waveQuot, waveSlot)` at anchor `A`, LPF/GPF `(divisor, cofactor)` quotients, `gpfShellPrecursor` (`m_shell`),
    genealogical TDM offsets, FTDM band-decoded `IndexedRSC5Tuple`, `(bigOmega, smallOmega, repeatDelta)`,
    band-decoded `PrimeEXOscilloscopeSample` `(R, S^2, C^3)`, `ExactSpecies14`, `PseudoSpecies9`, `(rankA, rankB)`,
    `mod12Rail`, `primeSubfamily`, `(6a-1)`-chiral `chiralBigOmega`, and `chi4` directly into Stages 6–9! -/
structure FTDMCodedSample (A : ℕ) where
  n : ℕ
  waveQuot : ℕ
  waveSlot : ℕ
  lpfDivisor : ℕ
  lpfCofactor : ℕ
  gpfDivisor : ℕ
  gpfCofactor : ℕ
  gpfShellPrecursor : ℕ
  offsetFromLPF : ℕ
  offsetFromGPF : ℕ
  rsc5 : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
  bigOmega : ℕ
  smallOmega : ℕ
  repeatDelta : ℕ
  oscRSC : ℕ × ℕ × ℕ
  oscSample : Experimental.PrimeEX_oscilloscope.PrimeEXOscilloscopeSample
  species14 : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
  pseudo9 : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9
  rankA : ℕ
  rankB : ℕ
  mod12Rail : Option ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail
  primeSubfamily : Option ExactSpecies.FourRailPrimeSpecies.PrimeSubfamily
  chiralBigOmega : ℕ
  chi4 : ℤ
  deriving DecidableEq, Repr

/-- 3-level Factorial/Primorial `(waveJ, cosetC, slotA)` projection of `FTDMCodedSample A` at wheel modulus `W`. -/
def FTDMCodedSample.threeLevelAt {A : ℕ} (s : FTDMCodedSample A) (W : ℕ) :
    FlickerWaveform.WaveSegmentDefinition.ThreeLevelWaveCosetCoord A W :=
  { waveJ := s.waveQuot, cosetC := s.waveSlot / W, slotA := s.waveSlot % W }

/-- Pure-`ℚ` Catalan weight projection `w_G(s.n) = χ_4(s.n) / s.n^2`. -/
def FTDMCodedSample.catalanWeightQ {A : ℕ} (s : FTDMCodedSample A) : ℚ :=
  ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ s.n

def decodeFTDMSample (A n : ℕ) : FTDMCodedSample A :=
  let rsc := ExactRSCBridge.bandDecodedIndexedRSC5 n
  let gpf := FlickerWaveform.ExactFlicker.gpfMaxPrime n
  let S_supp := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  let bigOm := rsc.k + 2 * rsc.B + 3 * rsc.ell
  let smallOm := rsc.k + rsc.j0 + rsc.ell
  { n := n
    waveQuot := n / A
    waveSlot := n % A
    lpfDivisor := Topologies.Domains.PvenDomains.unitYV4 n
    lpfCofactor := Topologies.Domains.PvenDomains.unitZV4 n
    gpfDivisor := gpf
    gpfCofactor := n / gpf
    gpfShellPrecursor := FlickerWaveform.ExactFlicker.gpfShellPrecursor n
    offsetFromLPF := FlickerWaveform.ExactFlicker.offsetFromLPF n
    offsetFromGPF := FlickerWaveform.ExactFlicker.offsetFromGPF n
    rsc5 := rsc
    bigOmega := bigOm
    smallOmega := smallOm
    repeatDelta := bigOm - smallOm
    oscRSC := Experimental.PrimeEX_oscilloscope.bandOscilloscopeTraceAt S_supp n
    oscSample := Experimental.PrimeEX_oscilloscope.readBandOscilloscopeSample S_supp n
    species14 := ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple rsc
    pseudo9 := ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of rsc
    rankA := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA rsc
    rankB := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB rsc
    mod12Rail := ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf n
    primeSubfamily := ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf n
    chiralBigOmega := ExactSpecies.FourRailPrimeSpecies.minusOneChiralBigOmega n
    chi4 := Topologies.ModularSignatures.chi4Nat n }

/-- **Stage 5 Terminal Gateway (`FTDMLocalWindowSet`, Untrimmed Carrier + Quotient, Raster & RSC Fibers):** -/
structure FTDMLocalWindowSet (A lo hi : ℕ) where
  carrier : Finset ℕ
  activeChannels : Finset ℕ
  primeSet : Finset ℕ
  compositeSet : Finset ℕ
  lpfFiber : ℕ → Finset ℕ
  gpfFiber : ℕ → Finset ℕ
  speciesFiber : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 → Finset ℕ
  pseudo9Fiber : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9 → Finset ℕ
  primeRailFiber : ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail → Finset ℕ
  deconstruction : FTDMWaveform.FTDMWindowDeconstruction (Finset.Icc lo hi)
  sampleAt : ℕ → FTDMCodedSample A
  h_carrier : carrier = Finset.Icc lo hi
  h_pos : ∀ n ∈ carrier, 2 ≤ n
  h_disj : Disjoint primeSet compositeSet
  h_union : primeSet ∪ compositeSet = Finset.Icc lo hi
  h_prime : primeSet = carrier.filter (fun n => Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅)
  h_comp : compositeSet = carrier.filter (fun n => !(Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅))
  h_act : ∀ n ∈ compositeSet, Topologies.Domains.PvenDomains.unitYV4 n ∈ activeChannels
  h_lpf : ∀ q, lpfFiber q = compositeSet.filter (fun n => Topologies.Domains.PvenDomains.unitYV4 n = q)
  h_gpf : ∀ g, gpfFiber g = compositeSet.filter (fun n => FlickerWaveform.ExactFlicker.gpfMaxPrime n = g)
  h_species : ∀ sp, speciesFiber sp = carrier.filter
    (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)
  h_pseudo9 : ∀ ps, pseudo9Fiber ps = carrier.filter
    (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = ps)
  h_primeRail : ∀ rail, primeRailFiber rail = primeSet.filter
    (fun n => ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf n = some rail)
  h_sample : sampleAt = decodeFTDMSample A

theorem composite_unitYV4_mem_window_channels {lo hi n : ℕ} (hlo : 2 ≤ lo)
    (hn : n ∈ (Finset.Icc lo hi).filter
      (fun m => !(Topologies.Domains.PvenDomains.detectionZeroSupport m == ∅))) :
    Topologies.Domains.PvenDomains.unitYV4 n ∈
      (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter
        (fun q => Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅) := by
  obtain ⟨hn_icc, hne_emp⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
  have hn2 : 2 ≤ n := hlo.trans hn_lo
  have hnot_emp : Topologies.Domains.PvenDomains.detectionZeroSupport n ≠ ∅ := by simpa using hne_emp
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
  rw [Finset.mem_filter, Finset.mem_Icc, hy_eq, beq_iff_eq]
  exact ⟨⟨hm_pr.two_le, hm_le_hi⟩,
    (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hm_pr.two_le).1.mp hm_pr⟩

def buildFTDMLocalWindowSet (A lo hi : ℕ) (hlo : 2 ≤ lo) : FTDMLocalWindowSet A lo hi :=
  let C := Finset.Icc lo hi
  let P_set := C.filter (fun n => Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅)
  let Comp_set := C.filter (fun n => !(Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅))
  { carrier := C
    activeChannels := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter
      (fun q => Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅)
    primeSet := P_set
    compositeSet := Comp_set
    lpfFiber := fun q => Comp_set.filter (fun n => Topologies.Domains.PvenDomains.unitYV4 n = q)
    gpfFiber := fun g => Comp_set.filter (fun n => FlickerWaveform.ExactFlicker.gpfMaxPrime n = g)
    speciesFiber := fun sp => C.filter
      (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)
    pseudo9Fiber := fun ps => C.filter
      (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = ps)
    primeRailFiber := fun rail => P_set.filter
      (fun n => ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf n = some rail)
    deconstruction := FTDMWaveform.buildFTDMWindowDeconstruction C
    sampleAt := decodeFTDMSample A
    h_carrier := rfl
    h_pos := fun _ hn => hlo.trans (Finset.mem_Icc.mp hn).1
    h_disj := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by simp [h1] at h2)
    h_union := by
      ext n; simp only [C, P_set, Comp_set, Finset.mem_union, Finset.mem_filter]
      by_cases hd : Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅ <;> simp [hd]
    h_prime := rfl
    h_comp := rfl
    h_act := fun _ hn => composite_unitYV4_mem_window_channels hlo hn
    h_lpf := fun _ => rfl
    h_gpf := fun _ => rfl
    h_species := fun _ => rfl
    h_pseudo9 := fun _ => rfl
    h_primeRail := fun _ => rfl
    h_sample := rfl }

/-- **Composable Structure-Preserving Sub-Carrier (`ScopedFTDMCarrier`, `v1.5.5`):**
    Retains all FTDM fibers, active LPF channels, and `decodeFTDMSample` invariants across Stage 6–8 scoping filters! -/
structure ScopedFTDMCarrier (A : ℕ) where
  carrier : Finset ℕ
  h_pos : ∀ n ∈ carrier, 2 ≤ n
  activeChannels : Finset ℕ
  primeSet : Finset ℕ
  compositeSet : Finset ℕ
  lpfFiber : ℕ → Finset ℕ
  gpfFiber : ℕ → Finset ℕ
  speciesFiber : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 → Finset ℕ
  pseudo9Fiber : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9 → Finset ℕ
  primeRailFiber : ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail → Finset ℕ
  sampleAt : ℕ → FTDMCodedSample A
  h_disj : Disjoint primeSet compositeSet
  h_union : primeSet ∪ compositeSet = carrier
  h_prime : primeSet = carrier.filter (fun n => Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅)
  h_comp : compositeSet = carrier.filter (fun n => !(Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅))
  h_act : ∀ n ∈ compositeSet, Topologies.Domains.PvenDomains.unitYV4 n ∈ activeChannels
  h_lpf : ∀ q, lpfFiber q = compositeSet.filter (fun n => Topologies.Domains.PvenDomains.unitYV4 n = q)
  h_gpf : ∀ g, gpfFiber g = compositeSet.filter (fun n => FlickerWaveform.ExactFlicker.gpfMaxPrime n = g)
  h_species : ∀ sp, speciesFiber sp = carrier.filter
    (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)
  h_pseudo9 : ∀ ps, pseudo9Fiber ps = carrier.filter
    (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = ps)
  h_primeRail : ∀ rail, primeRailFiber rail = primeSet.filter
    (fun n => ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf n = some rail)
  h_sample : sampleAt = decodeFTDMSample A

/-- Promotes a `FTDMLocalWindowSet A lo hi` window into a composable `ScopedFTDMCarrier A`. -/
def FTDMLocalWindowSet.toScopedCarrier {A lo hi : ℕ}
    (L : FTDMLocalWindowSet A lo hi) (hlo : 2 ≤ lo) : ScopedFTDMCarrier A :=
  { carrier := L.carrier
    h_pos := fun _ hn => hlo.trans (Finset.mem_Icc.mp (L.h_carrier ▸ hn)).1
    activeChannels := L.activeChannels
    primeSet := L.primeSet
    compositeSet := L.compositeSet
    lpfFiber := L.lpfFiber
    gpfFiber := L.gpfFiber
    speciesFiber := L.speciesFiber
    pseudo9Fiber := L.pseudo9Fiber
    primeRailFiber := L.primeRailFiber
    sampleAt := L.sampleAt
    h_disj := L.h_disj
    h_union := L.h_union.trans L.h_carrier.symm
    h_prime := L.h_prime
    h_comp := L.h_comp
    h_act := L.h_act
    h_lpf := L.h_lpf
    h_gpf := L.h_gpf
    h_species := L.h_species
    h_pseudo9 := L.h_pseudo9
    h_primeRail := L.h_primeRail
    h_sample := L.h_sample }

/-- Filters a `ScopedFTDMCarrier A` by any computable sample predicate while preserving all fibers & invariants. -/
def ScopedFTDMCarrier.filterBy {A : ℕ} (S : ScopedFTDMCarrier A)
    (pred : FTDMCodedSample A → Bool) : ScopedFTDMCarrier A :=
  let C' := S.carrier.filter (fun n => pred (S.sampleAt n))
  let P' := C'.filter (fun n => Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅)
  let Comp' := C'.filter (fun n => !(Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅))
  { carrier := C'
    h_pos := fun n hn => S.h_pos n (Finset.mem_of_mem_filter n hn)
    activeChannels := S.activeChannels
    primeSet := P'
    compositeSet := Comp'
    lpfFiber := fun q => Comp'.filter (fun n => Topologies.Domains.PvenDomains.unitYV4 n = q)
    gpfFiber := fun g => Comp'.filter (fun n => FlickerWaveform.ExactFlicker.gpfMaxPrime n = g)
    speciesFiber := fun sp => C'.filter
      (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)
    pseudo9Fiber := fun ps => C'.filter
      (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = ps)
    primeRailFiber := fun rail => P'.filter
      (fun n => ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf n = some rail)
    sampleAt := S.sampleAt
    h_disj := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by simp [h1] at h2)
    h_union := by
      ext n; simp only [C', P', Comp', Finset.mem_union, Finset.mem_filter]
      by_cases hd : Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅ <;> simp [hd]
    h_prime := rfl
    h_comp := rfl
    h_act := fun n hn => by
      obtain ⟨hnC', hne⟩ := Finset.mem_filter.mp hn
      have hnC : n ∈ S.carrier := Finset.mem_of_mem_filter n hnC'
      exact S.h_act n (S.h_comp ▸ Finset.mem_filter.mpr ⟨hnC, hne⟩)
    h_lpf := fun _ => rfl
    h_gpf := fun _ => rfl
    h_species := fun _ => rfl
    h_pseudo9 := fun _ => rfl
    h_primeRail := fun _ => rfl
    h_sample := S.h_sample }

/-- Ascending sorted physical coordinates of `S : ScopedFTDMCarrier A`. -/
def ScopedFTDMCarrier.sortedMembers {A : ℕ} (S : ScopedFTDMCarrier A) : List ℕ :=
  S.carrier.sort (· ≤ ·)

/-- Non-conflating `PhysicalGapLabel` sequence across `S.sortedMembers` (`LAW-3`). -/
def ScopedFTDMCarrier.gapLabels {A : ℕ} (S : ScopedFTDMCarrier A) :
    List BurauPseudoGapRepresentation.PhysicalGapLabel :=
  S.sortedMembers.map BurauPseudoGapRepresentation.physicalGapLabelOf

/-- Quadratic Burau step energy `∑ Δ_i^2` across `S.sortedMembers`. -/
def ScopedFTDMCarrier.burauStepEnergy {A : ℕ} (S : ScopedFTDMCarrier A) : ℤ :=
  BurauGapRepresentation.listQuadraticEnergy
    (S.sortedMembers |> ExactSpecies.ExactSpecies_canonicalDefinitions.adjacentStepList |>.map (fun d => (d : ℤ)))

theorem decodeFTDMSample_reconstruct_and_rsc_sound {A n : ℕ} (_hA : 1 ≤ A) (hn : 2 ≤ n) :
    let S := decodeFTDMSample A n
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    A * S.waveQuot + S.waveSlot = n ∧
    (∀ W : ℕ, S.threeLevelAt W = FlickerWaveform.WaveSegmentDefinition.toThreeLevelWaveCoset A W n) ∧
    S.lpfDivisor * S.lpfCofactor = n ∧
    S.gpfDivisor * S.gpfCofactor = n ∧
    (Nat.Coprime S.gpfShellPrecursor S.gpfDivisor ∧
      S.gpfShellPrecursor *
        (S.gpfDivisor ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n S.gpfDivisor) = n) ∧
    (S.offsetFromLPF = n - n.minFac ∧ S.offsetFromGPF = n - S.gpfDivisor) ∧
    S.rsc5 = I ∧
    (S.bigOmega = Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n ∧
      S.smallOmega = Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
      S.repeatDelta = Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta n) ∧
    (S.oscSample.freqR * S.oscSample.amplitudeSq * S.oscSample.phaseCb = n ∧
      Squarefree S.oscSample.freqR) ∧
    ((S.species14 = .P_A ↔ n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ∧
      S.species14 = ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ∧
      S.pseudo9 = ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n) ∧
    (S.rankA = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I ∧
      S.rankB = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I) ∧
    (S.chiralBigOmega = ExactSpecies.FourRailPrimeSpecies.minusOneChiralBigOmega n ∧
      S.catalanWeightQ = (S.chi4 : ℚ) / ((S.n : ℚ) ^ 2)) := by
  have hn1 : 1 ≤ n := by linarith
  have hrsc := (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn1).1
  have hgpf_pr_dvd : Nat.Prime (FlickerWaveform.ExactFlicker.gpfMaxPrime n) ∧
      FlickerWaveform.ExactFlicker.gpfMaxPrime n ∣ n := by
    unfold FlickerWaveform.ExactFlicker.gpfMaxPrime
      ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset
    have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hne : (Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n).Nonempty :=
      ⟨n.minFac, (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
        ⟨hm_pr, Nat.minFac_dvd n⟩⟩
    simp only [hne, ↓reduceDIte]
    exact (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp
      (Finset.max'_mem _ hne)
  obtain ⟨hgpf_pr, hgpf_dvd⟩ := hgpf_pr_dvd
  set gpf := FlickerWaveform.ExactFlicker.gpfMaxPrime n
  obtain ⟨hge_dvd, hge_not⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hgpf_pr.two_le
  have hsh_mul : FlickerWaveform.ExactFlicker.gpfShellPrecursor n *
      (gpf ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n gpf) = n := by
    unfold FlickerWaveform.ExactFlicker.gpfShellPrecursor
    rw [mul_comm]; exact Nat.mul_div_cancel' hge_dvd
  have hsh_cop : Nat.Coprime (FlickerWaveform.ExactFlicker.gpfShellPrecursor n) gpf := by
    apply (hgpf_pr.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    apply hge_not
    rw [pow_succ]
    exact (mul_dvd_mul_left _ hd).trans ⟨1, by rw [mul_one, mul_comm, hsh_mul]⟩
  have hoff_gpf : FlickerWaveform.ExactFlicker.offsetFromGPF n = n - gpf :=
    (FlickerWaveform.ExactFlicker.three_genealogical_tdm_distances_identities
      (s := 1) (p := 2) (e := 1) le_rfl hn).1
  have hom := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1
  have hosc := Experimental.PrimeEX_oscilloscope.readBandOscilloscopeSample_eq_native_and_reconstruct hn1
  dsimp only [decodeFTDMSample, FTDMCodedSample.threeLevelAt, FTDMCodedSample.catalanWeightQ,
    FlickerWaveform.WaveSegmentDefinition.toThreeLevelWaveCoset,
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ] at hom hosc ⊢
  refine ⟨Nat.div_add_mod n A, fun _ => rfl,
    (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn).2.2,
    Nat.mul_div_cancel' hgpf_dvd, ⟨hsh_cop, hsh_mul⟩, ⟨rfl, hoff_gpf⟩, hrsc, ?_,
    ⟨hosc.2.1, hosc.2.2.1⟩, ?_, ?_, ⟨rfl, rfl⟩⟩
  · rw [hrsc, hom.2.2.2.2.2.2, hom.2.2.2.2.1]
    exact ⟨rfl, rfl, rfl⟩
  · rw [hrsc]
    exact ⟨FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn, rfl, rfl⟩
  · rw [hrsc]; exact ⟨rfl, rfl⟩

private theorem mod12PrimeRailOf_eq_some_iff_residue (n : ℕ)
    (rail : ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail) :
    ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf n = some rail ↔
      n % 12 = ExactSpecies.FourRailPrimeSpecies.mod12RailResidue rail := by
  unfold ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf
    ExactSpecies.FourRailPrimeSpecies.mod12RailResidue
  cases rail with
  | R1 =>
    by_cases h1 : n % 12 = 1
    · simp [h1]
    · have hb1 : (n % 12 == 1) = false := beq_false_of_ne h1
      rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte, h1, iff_false]; split_ifs <;> simp
  | R5 =>
    by_cases h5 : n % 12 = 5
    · simp [h5]
    · by_cases h1 : n % 12 = 1
      · simp [h1]
      · have hb1 : (n % 12 == 1) = false := beq_false_of_ne h1
        have hb5 : (n % 12 == 5) = false := beq_false_of_ne h5
        rw [hb1, hb5]; simp only [Bool.false_eq_true, ↓reduceIte, h5, iff_false]; split_ifs <;> simp
  | R7 =>
    by_cases h7 : n % 12 = 7
    · simp [h7]
    · by_cases h1 : n % 12 = 1; · simp [h1]
      by_cases h5 : n % 12 = 5; · simp [h5]
      have hb1 : (n % 12 == 1) = false := beq_false_of_ne h1
      have hb5 : (n % 12 == 5) = false := beq_false_of_ne h5
      have hb7 : (n % 12 == 7) = false := beq_false_of_ne h7
      rw [hb1, hb5, hb7]; simp only [Bool.false_eq_true, ↓reduceIte, h7, iff_false]; split_ifs <;> simp
  | R11 =>
    by_cases h11 : n % 12 = 11
    · simp [h11]
    · by_cases h1 : n % 12 = 1; · simp [h1]
      by_cases h5 : n % 12 = 5; · simp [h5]
      by_cases h7 : n % 12 = 7; · simp [h7]
      have hb1 : (n % 12 == 1) = false := beq_false_of_ne h1
      have hb5 : (n % 12 == 5) = false := beq_false_of_ne h5
      have hb7 : (n % 12 == 7) = false := beq_false_of_ne h7
      have hb11 : (n % 12 == 11) = false := beq_false_of_ne h11
      rw [hb1, hb5, hb7, hb11]; simp [h11]

local instance instDecidablePredMemUnifiedPrimeCarrier :
    DecidablePred (· ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) :=
  fun n => inferInstanceAs (Decidable (Nat.Prime n))

theorem mkFTDMLocalWindowSet (A : ℕ) {lo hi : ℕ} (hlo : 2 ≤ lo) :
    let L := buildFTDMLocalWindowSet A lo hi hlo
    L.carrier = Finset.Icc lo hi ∧
    L.activeChannels = (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter Nat.Prime ∧
    L.primeSet = (Finset.Icc lo hi).filter
      (fun n => n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ∧
    L.compositeSet.card =
      ∑ q ∈ L.activeChannels, (L.lpfFiber q).card ∧
    (∀ q : ℕ, ((L.lpfFiber q).card : ℤ) =
      ∑ n ∈ L.compositeSet, TimeDivisionGapMultiplexor.chiLPF n q) ∧
    L.compositeSet.card =
      ∑ g ∈ L.compositeSet.image FlickerWaveform.ExactFlicker.gpfMaxPrime, (L.gpfFiber g).card ∧
    (∀ sp, L.speciesFiber sp = (Finset.Icc lo hi).filter
      (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)) ∧
    (∀ ps, L.pseudo9Fiber ps = (Finset.Icc lo hi).filter
      (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = ps)) ∧
    (∀ n ∈ L.pseudo9Fiber .PS_SQ, Nat.Coprime n 6 → n % 12 = 1 ∧ n % 24 = 1) ∧
    (∀ t_0 J rail, 1 ≤ t_0 → 1 ≤ J → lo = 12 * t_0 → hi = 12 * (t_0 + J) - 1 →
      L.primeRailFiber rail = Experimental.PrimeLike_Raster.primeMod12RasterSlice rail t_0 J) ∧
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
    exact Finset.mem_coe.mpr (composite_unitYV4_mem_window_channels hlo hn)
  have hchi : ∀ q : ℕ, ((L.lpfFiber q).card : ℤ) =
      ∑ n ∈ L.compositeSet, TimeDivisionGapMultiplexor.chiLPF n q := by
    intro q
    dsimp only [L, buildFTDMLocalWindowSet]
    have hcongr : ∀ n ∈ (Finset.Icc lo hi).filter
        (fun m => !(Topologies.Domains.PvenDomains.detectionZeroSupport m == ∅)),
        TimeDivisionGapMultiplexor.chiLPF n q =
          if Topologies.Domains.PvenDomains.unitYV4 n = q then 1 else 0 := by
      intro n hn
      have hn2 : 2 ≤ n := hlo.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hy := (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).1
      unfold TimeDivisionGapMultiplexor.chiLPF
      rw [hy]
      by_cases hmq : n.minFac = q <;> simp [hn2, hmq]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hgpf_card : L.compositeSet.card =
      ∑ g ∈ L.compositeSet.image FlickerWaveform.ExactFlicker.gpfMaxPrime, (L.gpfFiber g).card := by
    dsimp only [L, buildFTDMLocalWindowSet]
    apply Finset.card_eq_sum_card_fiberwise
    intro n hn
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn)
  have hpsq_rail : ∀ n ∈ L.pseudo9Fiber .PS_SQ, Nat.Coprime n 6 → n % 12 = 1 ∧ n % 24 = 1 := by
    intro n hn hcop
    exact Experimental.PseudoPrimeLike_Raster.rough_chain2_pseudoSquare_confined_to_rail_one
      hcop (Finset.mem_filter.mp hn).2
  have hrail_eq : ∀ t_0 J rail, 1 ≤ t_0 → 1 ≤ J → lo = 12 * t_0 → hi = 12 * (t_0 + J) - 1 →
      L.primeRailFiber rail = Experimental.PrimeLike_Raster.primeMod12RasterSlice rail t_0 J := by
    intro t_0 J rail ht0 hJ hlo_eq hhi_eq
    ext n
    have hbool : ∀ m : ℕ,
        ((Nat.ble 2 m && Topologies.Domains.PvenDomains.detectionZeroSupport m == ∅) = true) ↔
          2 ≤ m ∧ Topologies.Domains.PvenDomains.detectionZeroSupport m = ∅ := by
      intro m; simp [Nat.ble_eq]
    simp only [L, buildFTDMLocalWindowSet, Experimental.PrimeLike_Raster.primeMod12RasterSlice,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico,
      beq_iff_eq, hbool, mod12PrimeRailOf_eq_some_iff_residue]
    set r := ExactSpecies.FourRailPrimeSpecies.mod12RailResidue rail
    have hr_bounds : 1 ≤ r ∧ r < 12 := by
      cases rail <;> simp [r, ExactSpecies.FourRailPrimeSpecies.mod12RailResidue]
    have htop_pos : 1 ≤ 12 * (t_0 + J) := by linarith
    constructor
    · rintro ⟨⟨⟨hn_lo, hn_hi⟩, hd0⟩, hmod⟩
      have hn2 : 2 ≤ n := hlo.trans hn_lo
      have hn_lt : n < 12 * (t_0 + J) := by
        rw [hhi_eq] at hn_hi
        linarith [Nat.sub_add_cancel htop_pos]
      refine ⟨⟨n / 12, ⟨?_, ?_⟩, ?_⟩, hn2, hd0⟩
      · exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 12)).mpr (by linarith)
      · exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 12)).mpr (by linarith)
      · rw [← hmod]; exact Nat.div_add_mod n 12
    · rintro ⟨⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩, _, hd0⟩
      have hlo_le : lo ≤ 12 * t + r := by rw [hlo_eq]; linarith
      have hhi_le : 12 * t + r ≤ hi := by
        have ht1 : t + 1 ≤ t_0 + J := Nat.succ_le_of_lt ht_hi
        have hlt : 12 * t + r < 12 * (t_0 + J) := by linarith [Nat.mul_le_mul_left 12 ht1]
        rw [hhi_eq]
        exact Nat.le_sub_one_of_lt hlt
      have hmod : (12 * t + r) % 12 = r := by
        rw [mul_comm 12 t, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_bounds.2]
      exact ⟨⟨⟨hlo_le, hhi_le⟩, hd0⟩, hmod⟩
  exact ⟨rfl, hact, hpr, hcomp_card, hchi, hgpf_card,
    fun _ => rfl, fun _ => rfl, hpsq_rail, hrail_eq, rfl⟩

theorem scopedFTDMCarrier_filterBy_and_gap_conservation {A : ℕ}
    (S : ScopedFTDMCarrier A) (pred : FTDMCodedSample A → Bool) :
    let S' := S.filterBy pred
    let S13 : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
      [.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
    S'.carrier = S.carrier.filter (fun n => pred (S.sampleAt n)) ∧
    S'.primeSet.card + S'.compositeSet.card = S'.carrier.card ∧
    S'.compositeSet.card = ∑ q ∈ S'.activeChannels, (S'.lpfFiber q).card ∧
    S'.compositeSet.card =
      ∑ g ∈ S'.compositeSet.image FlickerWaveform.ExactFlicker.gpfMaxPrime, (S'.gpfFiber g).card ∧
    S'.carrier.card = ∑ sp ∈ S13.toFinset, (S'.speciesFiber sp).card ∧
    S'.gapLabels.length = S'.carrier.card ∧
    S'.burauStepEnergy =
      (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG S'.sortedMembers).derivative.derivative.eval 1 +
      (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG S'.sortedMembers).derivative.eval 1 := by
  set S' := S.filterBy pred
  set S13 : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
    [.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
  have hpart : S'.primeSet.card + S'.compositeSet.card = S'.carrier.card := by
    rw [← Finset.card_union_of_disjoint S'.h_disj, S'.h_union]
  have hlpf : S'.compositeSet.card = ∑ q ∈ S'.activeChannels, (S'.lpfFiber q).card := by
    simp_rw [S'.h_lpf]
    apply Finset.card_eq_sum_card_fiberwise
    intro n hn
    exact Finset.mem_coe.mpr (S'.h_act n hn)
  have hgpf : S'.compositeSet.card =
      ∑ g ∈ S'.compositeSet.image FlickerWaveform.ExactFlicker.gpfMaxPrime, (S'.gpfFiber g).card := by
    simp_rw [S'.h_gpf]
    apply Finset.card_eq_sum_card_fiberwise
    intro n hn
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn)
  have hsp13 : S'.carrier.card = ∑ sp ∈ S13.toFinset, (S'.speciesFiber sp).card := by
    simp_rw [S'.h_species]
    apply Finset.card_eq_sum_card_fiberwise
    intro n hn
    exact Finset.mem_coe.mpr (FlickerWaveform.ExactSpeciesBridge.mem_thirteen_species_of_ne_unit _
      (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two (S'.h_pos n hn)))
  have hlen : S'.gapLabels.length = S'.carrier.card := by
    unfold ScopedFTDMCarrier.gapLabels ScopedFTDMCarrier.sortedMembers
    rw [List.length_map, Finset.length_sort]
  have henergy : S'.burauStepEnergy =
      (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG S'.sortedMembers).derivative.derivative.eval 1 +
      (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG S'.sortedMembers).derivative.eval 1 :=
    (BurauGapRepresentation.burau_energy_crossing_coalescence_and_derivative_bridge
      [] 0 [] S'.sortedMembers).2.2
  exact ⟨rfl, hpart, hlpf, hgpf, hsp13, hlen, henergy⟩

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
