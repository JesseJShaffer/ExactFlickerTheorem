module

public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.PrefixCoset_Definition
public import FlickerWaveform.WaveSegmentDefinition
public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Goldbach.Research.PairedContinuation.Rewire1BankScaleAndFlickerRulerBridge
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
public import Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
public import Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
public import Goldbach.Research.PairedContinuation.Rewire2PlacedShadowAndC3HyperbolaBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
open ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition
open ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire1BankScaleAndFlickerRulerBridge
open ExactFlickerTheorem.Topologies.ModularTopologies
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire2PlacedShadowAndC3HyperbolaBridge

/-- Full physical Flicker readout at any slot of a generated-stage wave.
The ordered source rows retain every prime, exact exponent and local
species; the global species, RSC and factor-count fields are projections. -/
structure NativeFullFlickerRead where
  tWave : ℕ
  rSlot : ℕ
  physical : ℕ
  species : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
  indexedRSC : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
  lpfRows : List ExactSpecies.PrimeEX.DehydratingPrimeEx.CanonicalSourceRow
  gpfRows : List ExactSpecies.PrimeEX.DehydratingPrimeEx.CanonicalSourceRow
  littleOmega : ℕ
  bigOmega : ℕ
  deriving DecidableEq

def nativeFullFlickerRead (n t r : ℕ) : NativeFullFlickerRead :=
  let x := (generatedStage n).primorial * t + r
  { tWave := t
    rSlot := r
    physical := x
    species := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf x
    indexedRSC := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of x
    lpfRows := ExactSpecies.PrimeEX.DehydratingPrimeEx.lpfExactSignature x
    gpfRows := ExactSpecies.PrimeEX.DehydratingPrimeEx.gpfExactSignature x
    littleOmega := Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega x
    bigOmega := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega x }

/-- All physical slots, including nonunit addresses, precede any prime-lane projection. -/
def nativeFullWaveRead (n t : ℕ) : List NativeFullFlickerRead :=
  (List.range (generatedStage n).primorial).map (nativeFullFlickerRead n t)

theorem native_full_wave_read_length (n t : ℕ) :
    (nativeFullWaveRead n t).length = (generatedStage n).primorial := by
  simp [nativeFullWaveRead]

theorem native_full_flicker_source_and_species (n t r : ℕ) :
    let F := nativeFullFlickerRead n t r
    F.species = ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple F.indexedRSC ∧
    F.gpfRows = F.lpfRows.reverse ∧
    F.physical = (generatedStage n).primorial * F.tWave + F.rSlot := by
  simp [nativeFullFlickerRead, ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf,
    ExactSpecies.PrimeEX.DehydratingPrimeEx.gpfExactSignature]

/-- The inverse pulse is the exact complement of a source strike. -/
theorem native_inverse_pulse_complements_strike (x p : ℕ) :
    invFlickerZ x p + b_pulse_z x p = 1 := by
  unfold invFlickerZ
  ring

/-- Every proper composite shadow source is a row of the full signature.
The square condition removes the prime's self pulse. -/
def nativeProperShadowSources (x : ℕ) : Finset ℕ :=
  (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x).filter
    (fun p => p * p ≤ x)

/-- Shadow owners are selected directly from the complete ordered
source-depth rows of a physical Flicker address. -/
theorem native_shadow_source_iff_full_row (n t r p : ℕ) :
    let x := (generatedStage n).primorial * t + r
    p ∈ nativeProperShadowSources x ↔
      ∃ row ∈ (nativeFullFlickerRead n t r).lpfRows,
        row.prime = p ∧ p * p ≤ x := by
  dsimp only
  unfold nativeProperShadowSources nativeFullFlickerRead
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hsq⟩
    refine ⟨sourceRow ((generatedStage n).primorial * t + r) p, ?_, rfl, hsq⟩
    unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.lpfExactSignature
    apply List.mem_map.mpr
    exact ⟨p, by simpa using hp, rfl⟩
  · rintro ⟨row, hrow, hpr, hsq⟩
    unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.lpfExactSignature at hrow
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hrow
    have hqp : q = p := by
      have hp := congrArg ExactSpecies.PrimeEX.DehydratingPrimeEx.CanonicalSourceRow.prime heq
      simpa [sourceRow] using hp.trans hpr
    exact ⟨hqp ▸ (by simpa using hq), hsq⟩

/-- Every proper shadow source in the complete Flicker signature has an
existing `#013` placed witness with its physical wave, source quotient,
and zero remainder preserved. -/
theorem native_full_row_has_placed_shadow (n t r p : ℕ)
    (hr : r < (generatedStage n).primorial)
    (hx : 1 ≤ (generatedStage n).primorial * t + r)
    (hp : p ∈ nativeProperShadowSources ((generatedStage n).primorial * t + r)) :
    ∃ P : PlacedShadowWitness (generatedStage n).primorial p,
      P.x = (generatedStage n).primorial * t + r ∧
      P.ws.t_wave = t ∧ P.ws.r_slot = r ∧
      P.ws.u_cof = P.x / p ∧ P.ws.rem = 0 := by
  let W := (generatedStage n).primorial
  let x := W * t + r
  have hW2 : 2 ≤ W := by
    change 2 ≤ (generatedStage n).primorial
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hW : 1 ≤ W := (by norm_num : 1 ≤ 2).trans hW2
  have hsource := (Finset.mem_filter.mp hp).1
  have hpd := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx).mp hsource
  have hp1 : 1 ≤ p := (by norm_num : 1 ≤ 2).trans hpd.1.two_le
  let P := mkPlacedShadowWitness W p x hW hp1 hx 0 0
  have hPx : P.x = x := mkPlacedShadowWitness_x W p x hW hp1 hx 0 0
  have hqr := placedShadow_qr_eq_div_mod P
  have hdivW : x / W = t := by
    dsimp only [x]
    rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hr, add_zero]
  have hmodW : x % W = r := by
    dsimp only [x]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  refine ⟨P, hPx, ?_, ?_, hqr.2.2.1, ?_⟩
  · rw [hqr.1, hPx]
    exact hdivW
  · rw [hqr.2.1, hPx]
    exact hmodW
  · rw [hqr.2.2.2, hPx]
    exact Nat.mod_eq_zero_of_dvd hpd.2

theorem native_proper_shadow_sources_eq_marked (x : ℕ) :
    nativeProperShadowSources x = markedSources (Nat.sqrt x) x := by
  ext p
  simp only [nativeProperShadowSources, markedSources,
    ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hsq⟩
    exact ⟨hp, Nat.le_sqrt.mpr hsq⟩
  · rintro ⟨hp, hsqrt⟩
    exact ⟨hp, Nat.le_sqrt.mp hsqrt⟩

/-- The canonical one-arm Shadow Band multiplicity counts exactly the
proper source rows present in the complete physical Flicker profile. -/
theorem native_shadow_multiplicity_eq_full_profile (x : ℕ) (hx : 1 ≤ x) :
    shadowMMinus x x = (nativeProperShadowSources x).card := by
  unfold shadowMMinus
  rw [Finset.sum_congr rfl (fun p hp =>
    shadowDeltaMinus_eq_ite (Finset.mem_filter.mp hp).2.one_le), ← Finset.card_filter]
  congr 1
  ext p
  simp only [nativeProperShadowSources, ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset,
    Finset.mem_filter, Finset.mem_Icc]
  rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx]
  constructor
  · rintro ⟨⟨⟨hp2, hroot⟩, hp⟩, hsq, hdiv⟩
    exact ⟨⟨hp, hdiv⟩, hsq⟩
  · rintro ⟨⟨hp, hdiv⟩, hsq⟩
    exact ⟨⟨⟨hp.two_le, Nat.le_sqrt.mpr hsq⟩, hp⟩, hsq, hdiv⟩

/-- Pointwise inverse Flicker is the zero-shadow selector. The raw
Shadow Band multiplicity remains available in the full profile; this
equation only takes its saturated obstruction projection. -/
theorem native_inverse_flicker_eq_zero_shadow (x : ℕ) (hx : 2 ≤ x) :
    inverseAt (Nat.sqrt x) x = if shadowMMinus x x = 0 then 1 else 0 := by
  have hx1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans hx
  have hno : x ∉ nativeProperShadowSources x := by
    intro h
    have hsq : x * x ≤ x := (Finset.mem_filter.mp h).2
    nlinarith
  have herase : (markedSources (Nat.sqrt x) x).erase x = nativeProperShadowSources x := by
    rw [← native_proper_shadow_sources_eq_marked]
    exact Finset.erase_eq_self.mpr hno
  rw [inverse_projection hx1, herase, native_shadow_multiplicity_eq_full_profile x hx1]
  by_cases h : nativeProperShadowSources x = ∅
  · simp [h]
  · have hc : (nativeProperShadowSources x).card ≠ 0 := by
      intro hz
      exact h (Finset.card_eq_zero.mp hz)
    simp [h, hc]

/-- Physical `P_A` lanes are a projection of the full placed Flicker readout. -/
def nativePAWaveLanes (n t : ℕ) : Finset ℕ :=
  ((generatedStage n).rawUnitCoset).filter
    (fun r => (nativeFullFlickerRead n t r).species = .P_A)

/-- Addresses that turn from a non-`P_A` species into `P_A` on the next wave. -/
def nativePABirthLanes (n t : ℕ) : Finset ℕ :=
  nativePAWaveLanes n (t + 1) \ nativePAWaveLanes n t

/-- Addresses that turn from `P_A` into a non-`P_A` species on the next wave. -/
def nativePADeathLanes (n t : ℕ) : Finset ℕ :=
  nativePAWaveLanes n t \ nativePAWaveLanes n (t + 1)

/-- The canonical `F47`–`F48` Exact Flicker turnover on every generated
stage keeps all thirteen nonunit species and every ordered transition. -/
theorem native_all_species_wave_turnover (n t : ℕ) (ht : 1 ≤ t) :
    let W := (generatedStage n).primorial
    let S13 : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
      [.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A,
       .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
    (∑ sp₁ ∈ S13.toFinset, ∑ sp₂ ∈ S13.toFinset,
      waveSpeciesTurnoverEntry W W t sp₁ sp₂) = conditionalAnchorCapacity W W ∧
    (∑ sp ∈ S13.toFinset, waveSpeciesTurnoverEntry W W t sp sp) +
      waveTotalSpeciesSwitching W W t = conditionalAnchorCapacity W W := by
  have hW2 : 2 ≤ (generatedStage n).primorial := by
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  dsimp only
  exact waveSpeciesTurnover_marginals_and_sum hW2
    ((by norm_num : 1 ≤ 2).trans hW2) (dvd_refl _) ht

/-- Exact physical turnover on one generated primorial wave, with the
incoming and outgoing species changes kept at their original lane addresses. -/
theorem native_pa_wave_flux (n t : ℕ) :
    (nativePAWaveLanes n (t + 1)).card + (nativePADeathLanes n t).card =
      (nativePAWaveLanes n t).card + (nativePABirthLanes n t).card := by
  let P := nativePAWaveLanes n t
  let Q := nativePAWaveLanes n (t + 1)
  have hP : P = (P ∩ Q) ∪ (P \ Q) := by
    ext x
    by_cases hxP : x ∈ P <;> by_cases hxQ : x ∈ Q <;>
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, hxP, hxQ]
    all_goals simp
  have hQ : Q = (P ∩ Q) ∪ (Q \ P) := by
    ext x
    by_cases hxP : x ∈ P <;> by_cases hxQ : x ∈ Q <;>
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, hxP, hxQ]
    all_goals simp
  have hdP : Disjoint (P ∩ Q) (P \ Q) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
  have hdQ : Disjoint (P ∩ Q) (Q \ P) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).1
  have hpCard : P.card = (P ∩ Q).card + (P \ Q).card := by
    calc
      P.card = ((P ∩ Q) ∪ (P \ Q)).card := congrArg Finset.card hP
      _ = (P ∩ Q).card + (P \ Q).card := Finset.card_union_of_disjoint hdP
  have hqCard : Q.card = (P ∩ Q).card + (Q \ P).card := by
    calc
      Q.card = ((P ∩ Q) ∪ (Q \ P)).card := congrArg Finset.card hQ
      _ = (P ∩ Q).card + (Q \ P).card := Finset.card_union_of_disjoint hdQ
  change Q.card + (P \ Q).card = P.card + (Q \ P).card
  rw [hpCard, hqCard]
  ac_rfl

/-- The stage lane's `P_A` tag is the physical prime predicate on waves
after the frozen prefix. -/
theorem native_pa_lanes_eq_prime_filter (n t : ℕ) (ht : 1 ≤ t) :
    nativePAWaveLanes n t =
      ((generatedStage n).rawUnitCoset).filter
        (fun r => Nat.Prime ((generatedStage n).primorial * t + r)) := by
  apply Finset.filter_congr
  intro r _
  have hA : 2 ≤ (generatedStage n).primorial := by
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hx : 2 ≤ (generatedStage n).primorial * t + r := by
    nlinarith
  simpa only [nativeFullFlickerRead] using
    FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hx

/-- A positive `P_A` quota is a physical prime in this exact wave segment. -/
theorem native_pa_lane_yields_physical_prime (n t : ℕ) (ht : 1 ≤ t)
    (hne : (nativePAWaveLanes n t).Nonempty) :
    ∃ p ∈ waveSurvivorSegment (generatedStage n).primorial t, Nat.Prime p := by
  obtain ⟨r, hr⟩ := hne
  rw [native_pa_lanes_eq_prime_filter n t ht] at hr
  obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hr
  have hraw := (generatedStage_invariant n).2.2.2.1
  have hW := (generatedStage_invariant n).2.2.1
  refine ⟨(generatedStage n).primorial * t + r, ?_, hp⟩
  unfold waveSurvivorSegment
  exact Finset.mem_image.mpr ⟨r, by simpa [hraw, hW, prefixSurvivors] using hr, rfl⟩

/-- The exact `P_A` species readout is a sufficient live-wave certificate. -/
theorem native_pa_quota_makes_wave_live (n t : ℕ) (ht : 1 ≤ t)
    (hne : (nativePAWaveLanes n t).Nonempty) :
    ¬ waveIsDead (generatedStage n).primorial 0 t := by
  obtain ⟨p, hpseg, hpprime⟩ := native_pa_lane_yields_physical_prime n t ht hne
  have hA : 2 ≤ (generatedStage n).primorial := by
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hpgrid := (mem_waveSurvivorSegment_iff hA ht).mp hpseg |>.1
  intro hdead
  apply hdead p
  · rw [waveInterval_zero_eq_waveGridFinset]
    exact hpgrid
  · exact hpprime

/-- Beyond the first copy, the generated-stage Exact Species `P_A` quota
is equivalent to a live physical wave, with no extra prime oracle. -/
theorem native_stage_wave_dead_iff_pa_zero (n t : ℕ) (ht : 2 ≤ t) :
    waveIsDead (generatedStage n).primorial 0 t ↔
      (nativePAWaveLanes n t).card = 0 := by
  have hA : 2 ≤ (generatedStage n).primorial := by
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  constructor
  · intro hdead
    by_contra hne
    have hpos : 0 < (nativePAWaveLanes n t).card := Nat.pos_of_ne_zero hne
    exact (native_pa_quota_makes_wave_live n t (Nat.le_trans (by norm_num : 1 ≤ 2) ht)
      (Finset.card_pos.mp hpos)) hdead
  · intro hzero x hx hp
    have hxgrid : x ∈ ExactFlickerTheorem.Topologies.CoordinateGridTopology.waveGridFinset
        (generatedStage n).primorial t := by
      rw [← waveInterval_zero_eq_waveGridFinset]
      exact hx
    have hxlo : t * (generatedStage n).primorial ≤ x :=
      (Finset.mem_Ico.mp hx).1
    have hxgt : (generatedStage n).primorial < x := by nlinarith
    have hnd : ¬ (x ∣ (generatedStage n).primorial) := by
      intro hd
      exact Nat.not_lt_of_ge
        (Nat.le_of_dvd (lt_of_lt_of_le (by norm_num : 0 < 2) hA) hd) hxgt
    have hcop : Nat.Coprime x (generatedStage n).primorial :=
      hp.coprime_iff_not_dvd.mpr hnd
    have hxseg := (mem_waveSurvivorSegment_iff hA
      (Nat.le_trans (by norm_num : 1 ≤ 2) ht)).mpr ⟨hxgrid, hcop⟩
    obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp hxseg
    have hraw : r ∈ (generatedStage n).rawUnitCoset := by
      rw [(generatedStage_invariant n).2.2.2.1]
      rw [(generatedStage_invariant n).2.2.1] at hr
      exact hr
    have hrPA : r ∈ nativePAWaveLanes n t := by
      rw [native_pa_lanes_eq_prime_filter n t (Nat.le_trans (by norm_num : 1 ≤ 2) ht)]
      exact Finset.mem_filter.mpr ⟨hraw, hrx ▸ hp⟩
    exact (Finset.card_ne_zero_of_mem hrPA) hzero

/-- The newly generated prime removes one copy per old unit lane, with the
physical copy exponent retained in the polynomial. -/
theorem native_stage_struck_copy_wave_polynomial (n : ℕ) :
    P_poly (genPrimorial (n + 1)) =
      ∑ a ∈ prefixSurvivors (genPrimorial n),
        ∑ j ∈ (Finset.range (genPrimeAt (n + 1))).erase
            (uniqueStruckCopyMod (genPrimorial n) (genPrimeAt (n + 1)) a),
          (Polynomial.X : Polynomial ℤ) ^ (a + j * genPrimorial n) := by
  have hqnd : ¬ (genPrimeAt (n + 1) ∣ genPrimorial n) := by
    simpa only [(generatedStage_invariant n).2.2.1] using
      genPrimeAt_not_dvd_stage_primorial n
  have hcopy := (struckCopyQuotientPerm_bijOn_and_copy_erasure
    (genPrimorial_two_le n) (genPrimeAt_prime (n + 1)) hqnd).2.1
  simpa only [genPrimorial_succ] using hcopy

/-- Exact first-expiration pressure: a wave can die after a live wave only
if every old prime lane changes away from `P_A` and no new `P_A` lane enters. -/
theorem native_first_expiring_wave_flux {n t : ℕ}
    (hdead : (nativePAWaveLanes n (t + 1)).card = 0) :
    (nativePADeathLanes n t).card = (nativePAWaveLanes n t).card ∧
      (nativePABirthLanes n t).card = 0 := by
  have hQ : nativePAWaveLanes n (t + 1) = ∅ := Finset.card_eq_zero.mp hdead
  constructor
  · simp [nativePADeathLanes, hQ]
  · simp [nativePABirthLanes, hQ]

/-- An actual dead physical wave forces the precise species-turnover
expiration condition, rather than merely a divisibility-bit count. -/
theorem native_dead_wave_forces_full_pa_extinction (n t : ℕ) (ht : 1 ≤ t)
    (hdead : waveIsDead (generatedStage n).primorial 0 (t + 1)) :
    (nativePADeathLanes n t).card = (nativePAWaveLanes n t).card ∧
      (nativePABirthLanes n t).card = 0 := by
  have hzero : (nativePAWaveLanes n (t + 1)).card = 0 := by
    by_contra hne
    have hpos : 0 < (nativePAWaveLanes n (t + 1)).card :=
      Nat.pos_of_ne_zero hne
    exact (native_pa_quota_makes_wave_live n (t + 1) (Nat.le_succ_of_le ht)
      (Finset.card_pos.mp hpos)) hdead
  exact native_first_expiring_wave_flux hzero

/-- A strict bound on outgoing `P_A` lanes after crediting the incoming
`P_A` lanes is exactly the dynamic live-wave condition. The missing
all-stage work is to derive this strict bound from the source clocks. -/
theorem native_strict_flicker_flux_preserves_wave (n t : ℕ) (ht : 1 ≤ t)
    (hstrict : (nativePADeathLanes n t).card <
      (nativePAWaveLanes n t).card + (nativePABirthLanes n t).card) :
    ¬ waveIsDead (generatedStage n).primorial 0 (t + 1) := by
  have hflux := native_pa_wave_flux n t
  have hpos : 0 < (nativePAWaveLanes n (t + 1)).card := by
    nlinarith
  exact native_pa_quota_makes_wave_live n (t + 1) (Nat.le_succ_of_le ht)
    (Finset.card_pos.mp hpos)

/-- A source at or beyond the newly generated prime cannot keep the same
old unit lane struck across two copies less than one full `q` clock apart. -/
theorem native_stage_source_releases_lane (n t r i j p : ℕ)
    (hij : i < j) (hjq : j < genPrimeAt (n + 1))
    (hp : Nat.Prime p) (hqp : genPrimeAt (n + 1) ≤ p)
    (hstrike : p ∣ (generatedStage n).primorial * (t + i) + r) :
    ¬ (p ∣ (generatedStage n).primorial * (t + j) + r) := by
  let W := (generatedStage n).primorial
  have hW : W = genPrimorial n := (generatedStage_invariant n).2.2.1
  have hnd : ¬ (p ∣ W) := by
    intro hd
    have hcur : p ≤ genPrimeAt n :=
      ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp).mp (hW ▸ hd)
    exact Nat.not_lt_of_ge hcur (lt_of_lt_of_le (genPrimeAt_step_lt n) hqp)
  have hcop : Nat.Coprime W p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hC : prefixSurvivors W ⊆ Finset.range W := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  have hkpos : 1 ≤ j - i := Nat.sub_pos_of_lt hij
  have hklt : j - i < p := lt_of_le_of_lt (Nat.sub_le j i) (lt_of_lt_of_le hjq hqp)
  have hhit : p ∣ (t + i) * W + r := by
    change p ∣ W * (t + i) + r at hstrike
    simpa only [mul_comm W (t + i)] using hstrike
  have hno := (circular_bit_rotation_and_non_repeating_flicker
    (prefixSurvivors W) hC hcop hp.two_le hkpos hklt hhit).2.1
  have hidx : t + i + (j - i) = t + j := by
    calc
      t + i + (j - i) = t + (i + (j - i)) := by ring
      _ = t + j := by rw [Nat.add_sub_of_le (Nat.le_of_lt hij)]
  change ¬ (p ∣ W * (t + j) + r)
  simpa only [hidx, mul_comm W (t + j)] using hno

/-- Every prime source below the next generated prime belongs to the
current primorial bank. This is the all-stage form of the frozen prefix. -/
theorem native_prime_below_next_dvd_stage (n p : ℕ)
    (hp : Nat.Prime p) (hlt : p < genPrimeAt (n + 1)) :
    p ∣ (generatedStage n).primorial := by
  have hspec := genPrimeAt_and_genPrimorial_spec n
  have hle : p ≤ genPrimeAt n := by
    by_contra hnot
    have hcur : genPrimeAt n < p := Nat.lt_of_not_ge hnot
    exact (hspec.2.2.2.2.2 p hcur hlt) hp
  rw [(generatedStage_invariant n).2.2.1]
  exact (hspec.2.2.2.1 p hp).mpr hle

/-- Any integer at least two on a generated-stage unit lane has no prime
factor before the next `#171` prime. For composites this is its LPF cutoff. -/
theorem native_stage_unit_composite_owner_ge_next (n t r : ℕ)
    (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hx2 : 2 ≤ (generatedStage n).primorial * t + r) :
    genPrimeAt (n + 1) ≤
      ((generatedStage n).primorial * t + r).minFac := by
  let x := (generatedStage n).primorial * t + r
  let p := x.minFac
  have hxne : x ≠ 1 := by
    intro heq
    have hx2' : 2 ≤ x := hx2
    rw [heq] at hx2'
    norm_num at hx2'
  have hp : Nat.Prime p := Nat.minFac_prime hxne
  by_contra hnot
  have hlt : p < genPrimeAt (n + 1) := Nat.lt_of_not_ge hnot
  have hdvdW : p ∣ (generatedStage n).primorial :=
    native_prime_below_next_dvd_stage n p hp hlt
  have hdvdprod : p ∣ (generatedStage n).primorial * t :=
    dvd_mul_of_dvd_left hdvdW t
  have hdvdr : p ∣ r :=
    (Nat.dvd_add_right hdvdprod).mp (Nat.minFac_dvd x)
  have hraw := (generatedStage_invariant n).2.2.2.1
  have hW := (generatedStage_invariant n).2.2.1
  rw [hraw] at hr
  have hcop : Nat.Coprime r (generatedStage n).primorial := by
    rw [hW]
    exact (Finset.mem_filter.mp hr).2
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdr hdvdW)

/-- Full-source version of the release law: two copies of one old unit
lane before the next-prime reset share no prime factor at any depth.
The shadow indicator may nevertheless equal one at both addresses. -/
theorem native_full_source_sets_disjoint_before_reset (n t r i j : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hij : i < j) (hjq : j < genPrimeAt (n + 1)) :
    Disjoint
      (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset
        ((generatedStage n).primorial * (t + i) + r))
      (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset
        ((generatedStage n).primorial * (t + j) + r)) := by
  let W := (generatedStage n).primorial
  let xi := W * (t + i) + r
  let xj := W * (t + j) + r
  have hW2 : 2 ≤ W := by
    change 2 ≤ (generatedStage n).primorial
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hxi2 : 2 ≤ xi := by
    have hti : 1 ≤ t + i := by nlinarith
    exact hW2.trans ((Nat.le_mul_of_pos_right W hti).trans (Nat.le_add_right _ _))
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  have hp' := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff
    ((by norm_num : 1 ≤ 2).trans hxi2)).mp hpi
  have hp : Nat.Prime p := hp'.1
  have hdpi : p ∣ xi := hp'.2
  have hqle : genPrimeAt (n + 1) ≤ p := by
    have hmin := native_stage_unit_composite_owner_ge_next n (t + i) r hr hxi2
    exact hmin.trans (Nat.minFac_le_of_dvd hp.two_le hdpi)
  have hno : ¬ p ∣ xj := native_stage_source_releases_lane n t r i j p
    hij hjq hp hqle hdpi
  exact hno ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff
    ((by norm_num : 1 ≤ 2).trans (by
      have htj : 1 ≤ t + j := by nlinarith
      exact hW2.trans ((Nat.le_mul_of_pos_right W htj).trans (Nat.le_add_right _ _))))).mp hpj).2

/-- Persistent binary darkness can coexist with complete owner turnover.
The two raw shadow multiplicities remain positive; every proper source
on the first physical copy is absent from the second. -/
theorem native_shadow_persistence_with_disjoint_owners (n t r i j : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hij : i < j) (hjq : j < genPrimeAt (n + 1))
    (hi : 0 < shadowMMinus
      ((generatedStage n).primorial * (t + i) + r)
      ((generatedStage n).primorial * (t + i) + r))
    (hj : 0 < shadowMMinus
      ((generatedStage n).primorial * (t + j) + r)
      ((generatedStage n).primorial * (t + j) + r)) :
    shadowS (shadowMMinus
      ((generatedStage n).primorial * (t + i) + r)
      ((generatedStage n).primorial * (t + i) + r)) = 1 ∧
    shadowS (shadowMMinus
      ((generatedStage n).primorial * (t + j) + r)
      ((generatedStage n).primorial * (t + j) + r)) = 1 ∧
    Disjoint
      (nativeProperShadowSources ((generatedStage n).primorial * (t + i) + r))
      (nativeProperShadowSources ((generatedStage n).primorial * (t + j) + r)) := by
  have hsat : ∀ m : ℕ, 0 < m → shadowS m = 1 := by
    intro m hm
    cases m with
    | zero => exact False.elim ((Nat.lt_irrefl 0) hm)
    | succ k => simp [shadowS, shadowExcess]
  refine ⟨hsat _ hi, hsat _ hj, ?_⟩
  exact (native_full_source_sets_disjoint_before_reset n t r i j ht hr hij hjq).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- The full least-prime-factor owners of two copies of one lane cannot
coincide before the next-prime clock resets. This includes all RSC depths. -/
theorem native_stage_lane_owners_distinct (n t r i j : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hij : i < j) (hjq : j < genPrimeAt (n + 1)) :
    ((generatedStage n).primorial * (t + i) + r).minFac ≠
      ((generatedStage n).primorial * (t + j) + r).minFac := by
  let W := (generatedStage n).primorial
  let xi := W * (t + i) + r
  let xj := W * (t + j) + r
  have hW2 : 2 ≤ W := by
    change 2 ≤ (generatedStage n).primorial
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hxi2 : 2 ≤ xi := by
    have hti : 1 ≤ t + i := by nlinarith
    have hmul := Nat.le_mul_of_pos_right W hti
    exact hW2.trans (hmul.trans (Nat.le_add_right _ _))
  have hxjne : xj ≠ 1 := by
    have hxj2 : 2 ≤ xj := by
      have htj : 1 ≤ t + j := by nlinarith
      have hmul := Nat.le_mul_of_pos_right W htj
      exact hW2.trans (hmul.trans (Nat.le_add_right _ _))
    intro heq
    rw [heq] at hxj2
    norm_num at hxj2
  have hxiNe : xi ≠ 1 := by
    intro heq
    rw [heq] at hxi2
    norm_num at hxi2
  have hp : Nat.Prime xi.minFac := Nat.minFac_prime hxiNe
  have hge : genPrimeAt (n + 1) ≤ xi.minFac :=
    native_stage_unit_composite_owner_ge_next n (t + i) r hr hxi2
  have hno : ¬ (xi.minFac ∣ xj) :=
    native_stage_source_releases_lane n t r i j xi.minFac hij hjq hp hge
      (Nat.minFac_dvd xi)
  intro heq
  have hdivj : xj.minFac ∣ xj := Nat.minFac_dvd xj
  rw [← heq] at hdivj
  exact hno hdivj

/-- The least-prime-factor map on one full next-prime cycle is injective.
This counts distinct owners on a *fixed lane*, not globally across lanes. -/
theorem native_stage_lane_owner_injective (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset) :
    Set.InjOn
      (fun i => ((generatedStage n).primorial * (t + i) + r).minFac)
      (↑(Finset.range (genPrimeAt (n + 1))) : Set ℕ) := by
  intro i hi j hj heq
  have hiq : i < genPrimeAt (n + 1) := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hjq : j < genPrimeAt (n + 1) := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (native_stage_lane_owners_distinct n t r i j ht hr hij hjq) heq
  · exact (native_stage_lane_owners_distinct n t r j i ht hr hji hiq) heq.symm

/-- Exactly `q` distinct LPF labels occur across `q` consecutive copies
of one generated-stage unit lane. If all copies are composite, each label
is a proper composite owner. -/
theorem native_stage_lane_owner_card_eq_next_prime (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset) :
    ((Finset.range (genPrimeAt (n + 1))).image
      (fun i => ((generatedStage n).primorial * (t + i) + r).minFac)).card =
      genPrimeAt (n + 1) := by
  rw [Finset.card_image_of_injOn (native_stage_lane_owner_injective n t r ht hr)]
  exact Finset.card_range _

/-- `#161` causal silence: multiplying a source from an old wave `w≥1`
by the next prime cannot place its product before the promoted wave. -/
theorem native_next_prime_rough_product_causal_silence (n w x : ℕ)
    (hw : 1 ≤ w)
    (hx : x ∈ ExactFlickerTheorem.Topologies.CoordinateGridTopology.waveGridFinset
      (generatedStage n).primorial w) :
    genPrimeAt (n + 1) ≤
      waveIndex0 (generatedStage n).primorial (genPrimeAt (n + 1) * x) := by
  have hA : 0 < (generatedStage n).primorial :=
    lt_of_lt_of_le (by norm_num : 0 < 2) (by
      rw [(generatedStage_invariant n).2.2.1]
      exact genPrimorial_two_le n)
  have hq : 0 < genPrimeAt (n + 1) := (genPrimeAt_prime (n + 1)).pos
  have hmem := Finset.mem_Ico.mp hx
  have hcone := (rough_multiplier_cone hA hq).1 hmem.1 hmem.2
  exact (Nat.le_mul_of_pos_right (genPrimeAt (n + 1)) hw).trans hcone.1

/-- A source in the upper half of the `q` old-wave prefix has no
nontrivial multiplicative descendant before old wave `q`. This is a
statement about descendants of that source, not about all strikes there. -/
theorem native_upper_half_source_causal_silence (n w k x : ℕ)
    (hw : genPrimeAt (n + 1) ≤ 2 * w) (hk : 2 ≤ k)
    (hx : x ∈ ExactFlickerTheorem.Topologies.CoordinateGridTopology.waveGridFinset
      (generatedStage n).primorial w) :
    genPrimeAt (n + 1) ≤
      waveIndex0 (generatedStage n).primorial (k * x) := by
  have hA : 0 < (generatedStage n).primorial :=
    lt_of_lt_of_le (by norm_num : 0 < 2) (by
      rw [(generatedStage_invariant n).2.2.1]
      exact genPrimorial_two_le n)
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num : 0 < 2) hk
  have hmem := Finset.mem_Ico.mp hx
  have hcone := multiplicative_cone_waveIndex0 hA hkpos hmem.1 hmem.2
  have htwo : 2 * w ≤ k * w := by
    simpa only [mul_comm] using Nat.mul_le_mul_right w hk
  exact hw.trans (htwo.trans hcone.1)

/-- `#161` confines a composite in an old pre-promotion wave to an LPF
source in Wave 0. The future source clock and old prefix are kept separate. -/
theorem native_pre_promotion_composite_owner_lt_width (n t r : ℕ)
    (ht : 1 ≤ t) (htW : t < (generatedStage n).primorial)
    (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hnp : ¬ Nat.Prime ((generatedStage n).primorial * t + r)) :
    ((generatedStage n).primorial * t + r).minFac <
      (generatedStage n).primorial := by
  let W := (generatedStage n).primorial
  have hW2 : 2 ≤ W := by
    change 2 ≤ (generatedStage n).primorial
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hWpos : 0 < W := lt_of_lt_of_le (by norm_num : 0 < 2) hW2
  have hrW : r < W := by
    change r < (generatedStage n).primorial
    rw [(generatedStage_invariant n).2.2.1]
    rw [(generatedStage_invariant n).2.2.2.1] at hr
    exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hmem : W * t + r ∈ ExactFlickerTheorem.Topologies.CoordinateGridTopology.waveGridFinset W t := by
    apply Finset.mem_Ico.mpr
    constructor
    · nlinarith
    · nlinarith
  have hidx : waveIndex0 W (W * t + r) = t :=
    (mem_waveGridFinset_iff_waveIndex hWpos).1.mp hmem
  have hbound : t ≤ W - 1 := Nat.le_sub_one_of_lt htW
  have hlo : 1 ≤ waveIndex0 W (W * t + r) := by rw [hidx]; exact ht
  have hhi : waveIndex0 W (W * t + r) ≤ W - 1 := by rw [hidx]; exact hbound
  have hcone := composite_in_waves_1_to_A_sub_1_lpf_lt_A hW2
    hlo hhi hnp
  exact hcone.1

/-- Exact eligible Wave-0 source bank in the early old-wave corridor. -/
def nativePrePromotionOwnerBank (n : ℕ) : Finset ℕ :=
  (Finset.Ico (genPrimeAt (n + 1)) (generatedStage n).primorial).filter Nat.Prime

/-- The exact finite owner bank allowed by both the Wave-0 causal cone
and the local square frontier of a `q`-copy physical block. -/
def nativeEarlySquareOwnerBank (n t r : ℕ) : Finset ℕ :=
  (nativePrePromotionOwnerBank n).filter (fun p =>
    p * p ≤ (generatedStage n).primorial * (t + genPrimeAt (n + 1) - 1) + r)

/-- A dead `q`-copy block in the early corridor must draw `q` distinct
LPF labels from the causally eligible Wave-0, square-frontier bank.
The bound retains the full source identity on each fixed physical lane. -/
theorem native_early_dead_q_run_requires_square_owners (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hpre : t + genPrimeAt (n + 1) ≤ (generatedStage n).primorial)
    (hdead : ∀ i : ℕ, i < genPrimeAt (n + 1) →
      ¬ Nat.Prime ((generatedStage n).primorial * (t + i) + r)) :
    genPrimeAt (n + 1) ≤ (nativeEarlySquareOwnerBank n t r).card := by
  let W := (generatedStage n).primorial
  let q := genPrimeAt (n + 1)
  let ownerSet := (Finset.range q).image (fun i => (W * (t + i) + r).minFac)
  have hW2 : 2 ≤ W := by
    change 2 ≤ (generatedStage n).primorial
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hsubset : ownerSet ⊆ nativeEarlySquareOwnerBank n t r := by
    intro p hpSet
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpSet
    have hiq : i < q := Finset.mem_range.mp hi
    have hti : 1 ≤ t + i := by nlinarith
    have hxi2 : 2 ≤ W * (t + i) + r := by
      have hmul := Nat.le_mul_of_pos_right W hti
      exact hW2.trans (hmul.trans (Nat.le_add_right _ _))
    have hp : Nat.Prime (W * (t + i) + r).minFac :=
      Nat.minFac_prime (by intro heq; rw [heq] at hxi2; norm_num at hxi2)
    have hqle : q ≤ (W * (t + i) + r).minFac :=
      native_stage_unit_composite_owner_ge_next n (t + i) r hr hxi2
    have htiW : t + i < W := by nlinarith [hpre]
    have hpW : (W * (t + i) + r).minFac < W :=
      native_pre_promotion_composite_owner_lt_width n (t + i) r hti htiW hr
        (hdead i hiq)
    have hsq : (W * (t + i) + r).minFac * (W * (t + i) + r).minFac ≤
        W * (t + i) + r := by
      have h := Nat.minFac_sq_le_self
        (lt_of_lt_of_le (by norm_num : 0 < 2) hxi2) (hdead i hiq)
      simpa only [pow_two] using h
    have hlast : t + i ≤ t + q - 1 := by
      have htq : 1 ≤ t + q := by nlinarith
      have hsub := Nat.sub_add_cancel htq
      nlinarith
    have hxiH : W * (t + i) + r ≤ W * (t + q - 1) + r := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left W hlast) r
    exact Finset.mem_filter.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqle, hpW⟩, hp⟩,
      hsq.trans hxiH⟩
  calc
    q = ownerSet.card := (native_stage_lane_owner_card_eq_next_prime n t r ht hr).symm
    _ ≤ (nativeEarlySquareOwnerBank n t r).card := Finset.card_le_card hsubset

/-- A strict causal/square owner deficit forces a prime in the block. -/
theorem native_early_q_run_survives_of_square_owner_deficit (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hpre : t + genPrimeAt (n + 1) ≤ (generatedStage n).primorial)
    (hdef : (nativeEarlySquareOwnerBank n t r).card < genPrimeAt (n + 1)) :
    ∃ i : ℕ, i < genPrimeAt (n + 1) ∧
      Nat.Prime ((generatedStage n).primorial * (t + i) + r) := by
  by_contra hno
  push Not at hno
  have hcap := native_early_dead_q_run_requires_square_owners n t r ht hr hpre hno
  exact Nat.not_lt_of_ge hcap hdef

/-- A dead block of `q` successive old waves before old wave `W` needs
at least `q` distinct eligible Wave-0 LPF sources on *each* unit lane.
This is a necessary capacity inequality, with no source double count on a lane. -/
theorem native_early_dead_q_run_requires_q_owners (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hpre : t + genPrimeAt (n + 1) ≤ (generatedStage n).primorial)
    (hdead : ∀ i : ℕ, i < genPrimeAt (n + 1) →
      ¬ Nat.Prime ((generatedStage n).primorial * (t + i) + r)) :
    genPrimeAt (n + 1) ≤ (nativePrePromotionOwnerBank n).card := by
  let W := (generatedStage n).primorial
  let q := genPrimeAt (n + 1)
  let ownerSet := (Finset.range q).image (fun i => (W * (t + i) + r).minFac)
  have hW2 : 2 ≤ W := by
    change 2 ≤ (generatedStage n).primorial
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hsubset : ownerSet ⊆ nativePrePromotionOwnerBank n := by
    intro p hpSet
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpSet
    have hiq : i < q := Finset.mem_range.mp hi
    have hti : 1 ≤ t + i := by nlinarith
    have hxi2 : 2 ≤ W * (t + i) + r := by
      have hmul := Nat.le_mul_of_pos_right W hti
      exact hW2.trans (hmul.trans (Nat.le_add_right _ _))
    have hp : Nat.Prime (W * (t + i) + r).minFac :=
      Nat.minFac_prime (by intro heq; rw [heq] at hxi2; norm_num at hxi2)
    have hqle : q ≤ (W * (t + i) + r).minFac :=
      native_stage_unit_composite_owner_ge_next n (t + i) r hr hxi2
    have htiW : t + i < W := by nlinarith [hpre]
    have hpW : (W * (t + i) + r).minFac < W :=
      native_pre_promotion_composite_owner_lt_width n (t + i) r hti htiW hr
        (hdead i hiq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqle, hpW⟩, hp⟩
  calc
    q = ownerSet.card := (native_stage_lane_owner_card_eq_next_prime n t r ht hr).symm
    _ ≤ (nativePrePromotionOwnerBank n).card := Finset.card_le_card hsubset

/-- A strict Wave-0 source deficit forces at least one prime in every
`q`-copy old-wave block that finishes before the old wave `W`. -/
theorem native_early_q_run_survives_of_owner_deficit (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hpre : t + genPrimeAt (n + 1) ≤ (generatedStage n).primorial)
    (hdef : (nativePrePromotionOwnerBank n).card < genPrimeAt (n + 1)) :
    ∃ i : ℕ, i < genPrimeAt (n + 1) ∧
      Nat.Prime ((generatedStage n).primorial * (t + i) + r) := by
  by_contra hno
  push Not at hno
  have hcap := native_early_dead_q_run_requires_q_owners n t r ht hr hpre hno
  exact Nat.not_lt_of_ge hcap hdef

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
