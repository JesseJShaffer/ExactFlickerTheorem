module

public import Goldbach.Research.FirstIncidenceCapacity
public import Goldbach.Research.MURPlacements

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave

@[expose] public section

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open FlickerWaveform.PrimeFlicker_Definitions (wavesetDepthPulse wavesetDepthPulse_eq_dvd_indicator)
open FlickerWaveform.Evolution.PseudoFibonacciGearTransitions (promoteExponent5Tuple)
open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff)
open Topologies.Domains.PvenDomains
open FTDM_Orthogonal_WaveModulator
open FTDMPulseLocalSet (ScopedFTDMCarrier FTDMCodedSample decodeFTDMSample)
open ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple)
open ExactSpecies.ExactSpecies_canonicalDefinitions (classify5Tuple)
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

/-- One sample of the existing Flicker phase clock on the specified wave grid. -/
def clockPulse (A q e n : ℕ) : ℤ := wavesetDepthPulse A q e (n/A) (n%A)

theorem clockPulse_eq {A q : ℕ} (hq : 1 ≤ q) (e n : ℕ) :
    clockPulse A q e n = if q^e ∣ n then 1 else 0 := by
  rw [clockPulse, wavesetDepthPulse_eq_dvd_indicator hq, Nat.div_add_mod]

/-- At every following wave quotient, the P(n+1) struck copy is the firing phase
of the actual Flicker clock. Within the first lift its complement is the next unit coset. -/
theorem pn1_clock_continuation (s : PnPlusOneEvolutionStep) (a j : ℕ) :
    (wavesetDepthPulse s.W_n s.p_next 1 j a = 1 ↔
      j % s.p_next = uniqueStruckCopyIndex s.W_n s.p_next a) ∧
    (a ∈ Topologies.ModularTopologies.unitResidueFinset s.W_n → j < s.p_next →
      ((a+j*s.W_n) ∈ Topologies.ModularTopologies.unitResidueFinset (s.p_next*s.W_n) ↔
        wavesetDepthPulse s.W_n s.p_next 1 j a ≠ 1)) := by
  have hc := (s.hp_next.coprime_iff_not_dvd.mpr s.h_not_dvd).symm
  have hf : wavesetDepthPulse s.W_n s.p_next 1 j a = 1 ↔
      j % s.p_next = uniqueStruckCopyIndex s.W_n s.p_next a := by
    simp [wavesetDepthPulse, FlickerWaveform.PrimeFlicker_Definitions.clockPeriod,
      uniqueStruckCopyIndex, hc.gcd_eq_one, Nat.mod_one]
  refine ⟨hf, fun ha hj => ?_⟩
  rw [pnPlusOne_unique_struck_copy_iff s ha hj]
  rw [Nat.mod_eq_of_lt hj] at hf
  exact (not_congr hf).symm

/-- On the next-prime squarorial return the quotient on the raw q-ray advances
by exactly j W². Every earlier p dividing W retains both its first and square pulse. -/
theorem squarorial_quotient_return {W q x : ℕ} (A B j : ℕ) (hq : q.Prime) (hx : q ∣ x) :
    let y := x + q*(j*W^2)
    y/q = x/q + j*W^2 ∧ clockPulse B q 1 y = 1 ∧
    ∀ p, p.Prime → p ∣ W → clockPulse B p 1 y = clockPulse A p 1 x ∧
      clockPulse B p 2 y = clockPulse A p 2 x := by
  intro y
  have hy : q ∣ y := dvd_add hx (dvd_mul_right q _)
  refine ⟨Nat.add_mul_div_left x (j*W^2) hq.pos,
    by simp [clockPulse_eq hq.pos, hy], ?_⟩
  intro p hp hw
  have hs : p^2 ∣ q*(j*W^2) := (pow_dvd_pow_of_dvd hw 2).trans
    ((dvd_mul_left (W^2) j).trans (dvd_mul_left (j*W^2) q))
  have h₁ : p ∣ q*(j*W^2) := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hs
  simp [y, clockPulse_eq hp.pos, Nat.dvd_add_left h₁, Nat.dvd_add_left hs]

/-- The seed is the default when no generated prime clock through the square root fires. -/
def firstPulseOwner (A n : ℕ) : ℕ :=
  let fired := (derivedGeneratorFinset n.sqrt).filter (fun q => clockPulse A q 1 n = 1)
  if h : fired.Nonempty then fired.min' h else n

theorem firstPulseOwner_eq {A n : ℕ} (hn : 2 ≤ n) : firstPulseOwner A n = n.minFac := by
  let fired := (derivedGeneratorFinset n.sqrt).filter (fun q => clockPulse A q 1 n = 1)
  have mem (q : ℕ) : q ∈ fired ↔ q ≤ n.sqrt ∧ q.Prime ∧ q ∣ n := by
    simp only [fired, Finset.mem_filter, mem_derivedGeneratorFinset_iff_prime]
    constructor
    · rintro ⟨⟨hs,hp⟩,hh⟩
      rw [clockPulse_eq hp.pos, pow_one] at hh
      exact ⟨hs,hp,by simpa using hh⟩
    · rintro ⟨hs,hp,hd⟩
      exact ⟨⟨hs,hp⟩, by simp [clockPulse_eq hp.pos, hd]⟩
  have hp := Nat.minFac_prime (by linarith : n ≠ 1)
  unfold firstPulseOwner
  change (if h : fired.Nonempty then fired.min' h else n) = _
  split
  · rename_i h
    obtain ⟨hb,hpr,hd⟩ := (mem _).mp (fired.min'_mem h)
    have hl := Nat.minFac_le_of_dvd hpr.two_le hd
    exact le_antisymm (fired.min'_le _ ((mem _).mpr ⟨hl.trans hb,hp,Nat.minFac_dvd n⟩)) hl
  · rename_i h
    by_contra hne
    have hc : ¬ n.Prime := fun hprime => hne hprime.minFac_eq.symm
    have hs := Nat.minFac_sq_le_self (by linarith) hc
    exact h ⟨_,(mem _).mpr ⟨Nat.le_sqrt.mpr (by simpa [sq] using hs),hp,Nat.minFac_dvd n⟩⟩

private theorem quotient_lt (A n : ℕ) (hn : 2 ≤ n) : n / firstPulseOwner A n < n := by
  rw [firstPulseOwner_eq hn]
  exact Nat.div_lt_self (by linarith) (Nat.minFac_prime (by linarith)).one_lt

/-- The entire source history with multiplicity, obtained by continuing on the quotient.
The unit has empty source history. The definition makes no primality test on the endpoint. -/
def pulseFactors (A : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | k+2 => firstPulseOwner A (k+2) :: pulseFactors A ((k+2) / firstPulseOwner A (k+2))
termination_by n => n
decreasing_by exact quotient_lt _ _ (Nat.le_add_left 2 k)

theorem pulseFactors_eq (A n : ℕ) : pulseFactors A n = n.primeFactorsList := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [pulseFactors, Nat.primeFactorsList_zero]
    | succ n =>
      cases n with
      | zero => rw [pulseFactors, Nat.primeFactorsList_one]
      | succ k =>
        rw [pulseFactors, Nat.primeFactorsList_add_two,
          ih _ (quotient_lt A (k+2) (Nat.le_add_left 2 k)), firstPulseOwner_eq (Nat.le_add_left 2 k)]

/-- All exponent clocks above log₂(n) are silent at a positive coordinate. -/
def clockDepth (A q n : ℕ) : ℕ :=
  ((Finset.Icc 1 n.log2).filter (fun e => clockPulse A q e n = 1)).card

theorem clockDepth_eq {q n : ℕ} (A : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    clockDepth A q n = eDepthExec n q := by
  let v := eDepthExec n q
  obtain ⟨hd,hm⟩ := eDepthExec_spec hn hq
  have hv : v ≤ n.log2 := (Nat.le_log2 (by linarith)).mpr
    ((Nat.pow_le_pow_left hq v).trans (Nat.le_of_dvd hn hd))
  have he (e : ℕ) : q^e ∣ n ↔ e ≤ v := by
    refine ⟨fun hh => le_of_not_gt (fun h => hm ((pow_dvd_pow q (Nat.succ_le_of_lt h)).trans hh)), ?_⟩
    exact fun h => (pow_dvd_pow q h).trans hd
  have hf : (Finset.Icc 1 n.log2).filter (fun e => clockPulse A q e n = 1) = Finset.Icc 1 v := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc, clockPulse_eq (by linarith : 1 ≤ q)]
    by_cases h : q^e ∣ n
    · have hle := (he e).mp h
      simp [h, hle, hle.trans hv]
    · have hgt : v < e := lt_of_not_ge (fun hh => h ((he e).mpr hh))
      simp [h, hgt]
  rw [clockDepth, hf, Nat.card_Icc]
  exact Nat.add_sub_cancel v 1

/-- Predict the entire RSC tuple by promoting the decoded cofactor along its owning
Pven. Repeated prime factors advance the actual exponent on that same channel. -/
def pulseRSC (A : ℕ) : ℕ → IndexedRSC5Tuple
  | 0 => ExactRSCBridge.bandDecodedIndexedRSC5 1
  | 1 => ExactRSCBridge.bandDecodedIndexedRSC5 1
  | k+2 =>
    let q := firstPulseOwner A (k+2)
    let t := (k+2)/q
    promoteExponent5Tuple (clockDepth A q t) (pulseRSC A t)
termination_by n => n
decreasing_by exact quotient_lt _ _ (Nat.le_add_left 2 k)

theorem pulseRSC_eq (A n : ℕ) (hn : 1 ≤ n) : pulseRSC A n = ExactRSCBridge.bandDecodedIndexedRSC5 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact absurd hn (by norm_num)
    | succ n =>
      cases n with
      | zero => rw [pulseRSC]
      | succ k =>
        let n := k+2
        let q := firstPulseOwner A n
        let t := n/q
        have hn₂ : 2 ≤ n := Nat.le_add_left 2 k
        have ho : q = n.minFac := firstPulseOwner_eq hn₂
        have hq : q.Prime := ho ▸ Nat.minFac_prime (by linarith)
        have hprod : q*t = n := Nat.mul_div_cancel' (ho ▸ Nat.minFac_dvd n)
        have ht : 1 ≤ t := by by_contra! h; simp [Nat.lt_one_iff.mp h] at hprod
        have hd := (eDepthExec_spec ht hq.two_le).1
        have hdepth : eDepthExec t q ≤ t := (eDepthExec t q).lt_two_pow_self.le.trans
          ((Nat.pow_le_pow_left hq.two_le _).trans (Nat.le_of_dvd ht hd))
        rw [pulseRSC]
        change promoteExponent5Tuple (clockDepth A q t) (pulseRSC A t) = _
        rw [ih t (quotient_lt A n hn₂) ht, clockDepth_eq A hq.two_le ht,
          ← ExactRSCBridge.bandDecodedDepth_eq_eDepthExec ht hq.two_le hdepth]
        exact (PvenFlickerFTDMBridge.decoded_pven_progression hq ht).1.trans (congrArg _ hprod)

theorem pulse_support_eq (A n : ℕ) (hn : 1 ≤ n) :
    (pulseFactors A n).toFinset = ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n := by
  rw [pulseFactors_eq, Nat.toFinset_factors]
  ext p
  exact (Nat.mem_primeFactors_of_ne_zero (by linarith)).trans (mem_primeDivisorSupport_iff hn).symm

open ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp)

def pulseTrace (A n : ℕ) (P : Finset ℕ) : ℕ × ℕ × ℕ :=
  (∏ p ∈ P, p ^ linExp (clockDepth A p n),
   ∏ p ∈ P, p ^ sqExp (clockDepth A p n),
   ∏ p ∈ P, p ^ cbExp (clockDepth A p n))

/-- Shared assembly of the native coded fields from the recovered prime support and depths. -/
def assembleSample (A n q g : ℕ) (P : Finset ℕ) (I : IndexedRSC5Tuple)
    (trace : ℕ × ℕ × ℕ) (depth : ℕ → ℕ) : FTDMCodedSample A :=
  let big := I.k + 2*I.B + 3*I.ell
  let small := I.k + I.j0 + I.ell
  { n := n, waveQuot := n/A, waveSlot := n%A
    lpfDivisor := q, lpfCofactor := n/q, gpfDivisor := g, gpfCofactor := n/g
    gpfShellPrecursor := n / g ^ depth g
    offsetFromLPF := n-q, offsetFromGPF := (n/g-1)*g
    rsc5 := I, bigOmega := big, smallOmega := small, repeatDelta := big-small
    oscRSC := trace
    oscSample := ⟨n,trace.1,trace.2.1^2,trace.2.2^3⟩
    species14 := classify5Tuple I, pseudo9 := ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of I
    rankA := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I
    rankB := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I
    mod12Rail := ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf n
    primeSubfamily := ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf n
    chiralBigOmega := ∑ p ∈ P.filter (fun q => q % 6 == 5), depth p
    chi4 := Topologies.ModularSignatures.chi4Nat n }

/-- Construct the native coded sample on a new wave slot using the finite Flicker
clocks, quotient recursion and the project's rail and rank projections. -/
def sampleFromPulses (A n : ℕ) : FTDMCodedSample A :=
  if n ≤ 1 then decodeFTDMSample A n else
  let P := (pulseFactors A n).toFinset
  let g := if h : P.Nonempty then P.max' h else 1
  assembleSample A n (firstPulseOwner A n) g P (pulseRSC A n) (pulseTrace A n P)
    (fun p => clockDepth A p n)

/-- Equality of full records, covering the oscillator, pseudo channels, divisor
and cofactor registers, quotient, slot, rail, ranks and Catalan-sign register. -/
theorem sampleFromPulses_eq (A n : ℕ) : sampleFromPulses A n = decodeFTDMSample A n := by
  by_cases h : n ≤ 1
  · simp [sampleFromPulses, h]
  have h₂ : 2 ≤ n := not_le.mp h
  have h₁ : 1 ≤ n := Nat.le_of_succ_le h₂
  let P := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  have primes {p : ℕ} (hp : p ∈ P) : p.Prime := ((mem_primeDivisorSupport_iff h₁).mp hp).1
  have hnP : P.Nonempty := ⟨n.minFac,(mem_primeDivisorSupport_iff h₁).mpr
    ⟨Nat.minFac_prime (by linarith),Nat.minFac_dvd n⟩⟩
  let g := FlickerWaveform.ExactFlicker.gpfMaxPrime n
  have hg : g ∈ P := by simpa [g, FlickerWaveform.ExactFlicker.gpfMaxPrime, P, hnP] using P.max'_mem hnP
  have depth (f : ℕ → ℕ) :
      (∏ p ∈ P, p ^ f (clockDepth A p n)) = ∏ p ∈ P, p ^ f (ExactRSCBridge.bandDecodedDepth p n n) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [clockDepth_eq A (primes hp).two_le h₁, (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical h₁).2 p hp]
  have ht : pulseTrace A n P = Experimental.PrimeEX_oscilloscope.bandOscilloscopeTraceAt P n := by
    unfold pulseTrace Experimental.PrimeEX_oscilloscope.bandOscilloscopeTraceAt
    rw [depth linExp, depth sqExp, depth cbExp]
  have hch : (∑ p ∈ P.filter (fun q => q%6 == 5), clockDepth A p n) =
      ExactSpecies.FourRailPrimeSpecies.minusOneChiralBigOmega n := by
    apply Finset.sum_congr rfl
    intro p hp
    exact clockDepth_eq A (primes (Finset.mem_filter.mp hp).1).two_le h₁
  obtain ⟨hy,hz,_⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div h₂
  unfold sampleFromPulses
  rw [ite_eq_right h, pulse_support_eq A n h₁, firstPulseOwner_eq h₂, pulseRSC_eq A n h₁]
  dsimp only [assembleSample]
  rw [show (if hp : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty then
    (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).max' hp else 1) = g from rfl,
    clockDepth_eq A (primes hg).two_le h₁, ht, hch]
  simp only [decodeFTDMSample, hy, hz]
  rfl

/-- The complete FTDM fields used by the paired calculation, read from generated
Flicker pulses and the successive quotients on their owning Pven channels. -/
theorem pulse_sample_fields {A n : ℕ} (S : ScopedFTDMCarrier A) (hn : n ∈ S.carrier) :
    let s := S.sampleAt n
    let P := (pulseFactors A n).toFinset
    let g := if h : P.Nonempty then P.max' h else 1
    s.waveQuot = n/A ∧ s.waveSlot = n%A ∧ A*s.waveQuot+s.waveSlot = n ∧
    s.lpfDivisor = firstPulseOwner A n ∧ s.lpfCofactor = n/firstPulseOwner A n ∧
    s.gpfDivisor = g ∧ s.gpfCofactor = n/g ∧
    s.rsc5 = pulseRSC A n ∧ s.species14 = classify5Tuple (pulseRSC A n) ∧
    s.pseudo9 = ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of (pulseRSC A n) ∧
    s.oscSample = Experimental.PrimeEX_oscilloscope.readBandOscilloscopeSample P n ∧
    s.lpfDivisor*s.lpfCofactor = n ∧ s.gpfDivisor*s.gpfCofactor = n := by
  have h₂ := S.h_pos n hn
  have h₁ : 1 ≤ n := Nat.le_of_succ_le h₂
  obtain ⟨hy,hz,hmul⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div h₂
  have hg := FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound (A := 1) le_rfl h₂
  rw [S.h_sample]
  dsimp only
  rw [pulseRSC_eq A n h₁, pulse_support_eq A n h₁, firstPulseOwner_eq h₂]
  exact ⟨rfl,rfl,Nat.div_add_mod n A,hy,hz,rfl,rfl,rfl,rfl,rfl,rfl,hmul,hg.2.2.2.1⟩

/-- A prime seed emits a raw pulse and contributes no composite owner. -/
def sampleOwners {A : ℕ} (s : FTDMCodedSample A) : Finset ℕ :=
  if s.species14 = .P_A then ∅ else {s.lpfDivisor}

theorem sample_prime_iff {A n : ℕ} (S : ScopedFTDMCarrier A) (hn : n ∈ S.carrier) :
    (S.sampleAt n).species14 = .P_A ↔ n.Prime := by
  rw [S.h_sample]
  change classify5Tuple (ExactRSCBridge.bandDecodedIndexedRSC5 n) = .P_A ↔ _
  rw [(ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical (Nat.le_trans (Nat.le_succ 1) (S.h_pos n hn))).1]
  exact FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime (S.h_pos n hn)

/-- The owner emitted by a decoded sample is precisely its physical scoped LPF fiber. -/
theorem sampleOwner_iff_channel {A n q : ℕ} (S : ScopedFTDMCarrier A) (hn : n ∈ S.carrier) :
    q ∈ sampleOwners (S.sampleAt n) ↔ n ∈ S.lpfFiber q := by
  have h₂ := S.h_pos n hn
  rw [S.h_lpf, S.h_comp]
  simp only [Finset.mem_filter, hn, true_and, Bool.not_eq_true', beq_eq_false_iff_ne,
    ← Finset.nonempty_iff_ne_empty, c01_detectionZeroSupport_nonempty_iff_composite h₂]
  have hd : (S.sampleAt n).lpfDivisor = unitYV4 n := by rw [S.h_sample]; rfl
  by_cases hp : n.Prime
  · simp [sampleOwners, (sample_prime_iff S hn).mpr hp, hp]
  · have hsp : (S.sampleAt n).species14 ≠ .P_A := fun h => hp ((sample_prime_iff S hn).mp h)
    simp only [sampleOwners, ite_eq_right hsp, Finset.mem_singleton, hd, hp, not_false_eq_true, true_and]
    exact eq_comm

/-- At a fixed target, pull the upper sample back to its paired lower coordinate.
An owner firing on both endpoints of one slot occurs just once in this set. -/
def pairedOwners {A B : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B) (E a : ℕ) :
    Finset ℕ := sampleOwners (L.sampleAt a) ∪ sampleOwners (U.sampleAt (E-a))

def pairedChannel {A B : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B)
    (E : ℕ) (R : Finset ℕ) (q : ℕ) : Finset ℕ :=
  R.filter (fun a => q ∈ pairedOwners L U E a)

/-- Both sides of every channel can be produced from their own wave grids before
consulting the scoped FTDM carrier or any endpoint species table. -/
theorem pairedOwners_from_pulses {A B : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B)
    (E a : ℕ) :
    pairedOwners L U E a = sampleOwners (sampleFromPulses A a) ∪
      sampleOwners (sampleFromPulses B (E-a)) := by
  simp only [pairedOwners, L.h_sample, U.h_sample, sampleFromPulses_eq]

/-- Certify one distinct-owner credit from a known lower owner and any proper
upper divisor pulse. When the lower owner misses E it cannot own the upper side. -/
theorem forced_credit_of_mirror_pulse {A B E a r : ℕ} (L : ScopedFTDMCarrier A)
    (U : ScopedFTDMCarrier B) (hl : a ∈ L.carrier) (hu : E-a ∈ U.carrier)
    (hlc : firstPulseOwner A a < a) (hmiss : ¬ firstPulseOwner A a ∣ E)
    (hr : 2 ≤ r) (hproper : r < E-a) (hpulse : clockPulse B r 1 (E-a) = 1) :
    (pairedOwners L U E a).card = 2 := by
  have ha₂ := L.h_pos a hl
  have hb₂ := U.h_pos (E-a) hu
  rw [firstPulseOwner_eq ha₂] at hmiss hlc
  have hd : r ∣ E-a := by simpa [clockPulse_eq (by linarith : 1 ≤ r)] using hpulse
  have hlp : ¬ a.Prime := fun h => hlc.ne h.minFac_eq
  have hup : ¬ (E-a).Prime := fun h => ((Nat.dvd_prime h).mp hd).elim (fun hr1 => by linarith) hproper.ne
  have hne : a.minFac ≠ (E-a).minFac := by
    intro h
    have hd' : a.minFac ∣ E-a := h ▸ Nat.minFac_dvd _
    have sum := dvd_add (Nat.minFac_dvd a) hd'
    exact hmiss (by rwa [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le Nat.two_pos hb₂)))] at sum)
  have owner {C x : ℕ} (S : ScopedFTDMCarrier C) (hx : x ∈ S.carrier) (hn : ¬ x.Prime) :
      sampleOwners (S.sampleAt x) = {x.minFac} := by
    have hs : (S.sampleAt x).species14 ≠ .P_A := fun h => hn ((sample_prime_iff S hx).mp h)
    rw [sampleOwners, ite_eq_right hs, S.h_sample]
    exact congrArg _ (c03_unitYV4_eq_minFac_and_unitZV4_eq_div (S.h_pos x hx)).1
  simp [pairedOwners, owner L hl hlp, owner U hu hup, hne]

theorem pairedChannel_eq_fibers {A B E q : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B)
    (R : Finset ℕ) (hR : ∀ a ∈ R, a ∈ L.carrier ∧ E-a ∈ U.carrier) :
    pairedChannel L U E R q = R.filter (fun a => a ∈ L.lpfFiber q ∨ E-a ∈ U.lpfFiber q) := by
  apply Finset.filter_congr
  intro a ha
  simp only [pairedOwners, Finset.mem_union, sampleOwner_iff_channel L (hR a ha).1,
    sampleOwner_iff_channel U (hR a ha).2]

/-- The bilateral square-root alphabet is complete on a seed-preserving screened window.
Taking z=0 gives the full physical composite spectrum. -/
theorem pairedOwners_subset_sqrt {A B E H z a : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B)
    (hl : a ∈ L.carrier) (hu : E-a ∈ U.carrier) (hlo : a ≤ H) (hhi : E-a ≤ H)
    (hsl : CofactorScreenMargin.passesOwnerScreen z a)
    (hsu : CofactorScreenMargin.passesOwnerScreen z (E-a)) :
    pairedOwners L U E a ⊆ OffsetTimingReciprocalWave.hardMiddlePrimes H z := by
  have owner {D x q : ℕ} (S : ScopedFTDMCarrier D) (hx : x ∈ S.carrier) (hb : x ≤ H)
      (hs : CofactorScreenMargin.passesOwnerScreen z x) (hh : q ∈ sampleOwners (S.sampleAt x)) :
      q ∈ OffsetTimingReciprocalWave.hardMiddlePrimes H z := by
    have h₂ := S.h_pos x hx
    have hnot : ¬ x.Prime := fun hp => by simp [sampleOwners, (sample_prime_iff S hx).mpr hp] at hh
    have hsp : (S.sampleAt x).species14 ≠ .P_A := fun h => hnot ((sample_prime_iff S hx).mp h)
    have hd : (S.sampleAt x).lpfDivisor = x.minFac := by
      rw [S.h_sample]; exact (c03_unitYV4_eq_minFac_and_unitZV4_eq_div h₂).1
    have heq : q = x.minFac := by simpa [sampleOwners, hsp, hd] using hh
    subst q
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.resolve_left (fun h => hnot h.2),
      Nat.le_sqrt.mpr (by simpa only [sq] using (Nat.minFac_sq_le_self (by linarith) hnot).trans hb)⟩,
      Nat.minFac_prime (by linarith)⟩
  intro q hq
  exact (Finset.mem_union.mp hq).elim (owner L hl hlo hsl) (owner U hu hhi hsu)

private theorem channel_card_sum {A B E : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B)
    (R Q : Finset ℕ) (hQ : ∀ a ∈ R, pairedOwners L U E a ⊆ Q) :
    ∑ q ∈ Q, (pairedChannel L U E R q).card = ∑ a ∈ R, (pairedOwners L U E a).card := by
  calc
    _ = ∑ q ∈ Q, ∑ a ∈ R, if q ∈ pairedOwners L U E a then 1 else 0 := by
      simp [pairedChannel]
    _ = ∑ a ∈ R, ∑ q ∈ Q, if q ∈ pairedOwners L U E a then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [Finset.inter_eq_right.mpr (hQ a ha)]

/-- Exact fixed-target MUR balance over the two FTDM samples. The credit counts
precisely the slots blocked by two different owners. It can be bounded by exhibiting slots. -/
theorem paired_channel_balance {A B E : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B)
    (R Q : Finset ℕ) (hR : ∀ a ∈ R, a ∈ L.carrier ∧ E-a ∈ U.carrier)
    (hQ : ∀ a ∈ R, pairedOwners L U E a ⊆ Q) :
    (R.filter (fun a => a.Prime ∧ (E-a).Prime)).card + ∑ q ∈ Q, (pairedChannel L U E R q).card =
    R.card + (R.filter (fun a => (pairedOwners L U E a).card = 2)).card := by
  rw [channel_card_sum L U R Q hQ]
  have row (a : ℕ) (ha : a ∈ R) :
      (if a.Prime ∧ (E-a).Prime then 1 else 0) + (pairedOwners L U E a).card =
      1 + (if (pairedOwners L U E a).card = 2 then 1 else 0) := by
    simp only [← sample_prime_iff L (hR a ha).1, ← sample_prime_iff U (hR a ha).2]
    by_cases hl : (L.sampleAt a).species14 = .P_A <;>
      by_cases hu : (U.sampleAt (E-a)).species14 = .P_A <;> simp [pairedOwners, sampleOwners, hl, hu]
    by_cases he : (L.sampleAt a).lpfDivisor = (U.sampleAt (E-a)).lpfDivisor <;> simp [he]
  have hs := Finset.sum_congr (s₁ := R) rfl row
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_one,
    Nat.cast_id] using hs

/-- Rational hit energy can use independently witnessed cross-owner overlap credits. -/
theorem pair_of_ftdm_energy {A B E credit : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B)
    (R Q : Finset ℕ) (hR : ∀ a ∈ R, a ∈ L.carrier ∧ E-a ∈ U.carrier)
    (hQ : ∀ a ∈ R, pairedOwners L U E a ⊆ Q)
    (hc : credit ≤ (R.filter (fun a => (pairedOwners L U E a).card = 2)).card)
    (k : ℕ → ℕ) (mean : ℕ → ℚ) {slope : ℚ} (hs : 0 ≤ slope)
    (hk : ∀ q ∈ Q, 2*(k q:ℚ)-1 ≤ 2*mean q+slope ∧ 2*mean q+slope ≤ 2*(k q:ℚ)+1)
    (he : ∑ q ∈ Q, (((pairedChannel L U E R q).card:ℚ)-mean q)^2 <
      slope*(R.card+credit : ℕ) + ∑ q ∈ Q, (((k q:ℚ)-mean q)^2 - slope*k q)) :
    ∃ a ∈ R, (L.sampleAt a).species14 = .P_A ∧ (U.sampleAt (E-a)).species14 = .P_A := by
  have hb := paired_channel_balance L U R Q hR hQ
  have hh := FirstIncidenceCapacity.hits_lt_of_energy_lt Q
    (fun q => (pairedChannel L U E R q).card) k mean hs hk he
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (R.filter (fun a => a.Prime ∧ (E-a).Prime)).card by linarith)
  obtain ⟨ha,hl,hu⟩ := Finset.mem_filter.mp ha
  exact ⟨a,ha,(sample_prime_iff L (hR a ha).1).mpr hl,(sample_prime_iff U (hR a ha).2).mpr hu⟩

/-- Read every paired prime on a clipped high-source window into the native five-term MUR ledger. -/
theorem pulse_pairs_le_MUR {A B M : ℕ} (L : ScopedFTDMCarrier A) (U : ScopedFTDMCarrier B)
    (R : Finset ℕ) (hR : ∀ a ∈ R, a ∈ L.carrier ∧ 2*M-a ∈ U.carrier ∧ 7 ≤ a ∧ a ≤ M) :
    (R.filter (fun a => (L.sampleAt a).species14 = .P_A ∧ (U.sampleAt (2*M-a)).species14 = .P_A)).card ≤
      (Operations.MUR.MURsummation.mkFiveTermMURLedger M).G_ge7 := by
  have heq : R.filter (fun a => (L.sampleAt a).species14 = .P_A ∧ (U.sampleAt (2*M-a)).species14 = .P_A) =
      R.filter (fun a => a.Prime ∧ (2*M-a).Prime) := by
    apply Finset.filter_congr
    intro a ha
    rw [sample_prime_iff L (hR a ha).1, sample_prime_iff U (hR a ha).2.1]
  rw [heq]
  exact MURPlacements.clipped_prime_pairs_le_MUR R (fun a ha => (hR a ha).2.2)

theorem pulse_species_prime_iff (A n : ℕ) (hn : 2 ≤ n) :
    classify5Tuple (pulseRSC A n) = .P_A ↔ n.Prime := by
  rw [pulseRSC_eq A n (Nat.le_of_succ_le hn), (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical (Nat.le_of_succ_le hn)).1]
  exact FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn

/-- Full unordered Goldbach carrier, including the diagonal and small prime seeds. -/
def pulsePrimePairs (A B E : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (E/2)).filter (fun a =>
    classify5Tuple (pulseRSC A a) = .P_A ∧ classify5Tuple (pulseRSC B (E-a)) = .P_A)

theorem pulsePrimePairs_iff_goldbach (A B E : ℕ) :
    (pulsePrimePairs A B E).Nonempty ↔ Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨hi,hl,hu⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₂,hm⟩ := Finset.mem_Icc.mp hi
    have h2a : a + a ≤ E := by linarith [Nat.div_mul_le_self E 2]
    have hle : a ≤ E - a := Nat.le_sub_of_add_le h2a
    exact ⟨⟨a,E-a,(pulse_species_prime_iff A a h₂).mp hl,
      (pulse_species_prime_iff B (E-a) (h₂.trans hle)).mp hu,hle,
      Nat.add_sub_of_le (hm.trans (Nat.div_le_self E 2))⟩⟩
  · rintro ⟨⟨a,b,hp,hq,hle,rfl⟩⟩
    change a.Prime at hp
    change b.Prime at hq
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,
      (Nat.le_div_iff_mul_le Nat.two_pos).mpr (by linarith)⟩,
      (pulse_species_prime_iff A a hp.two_le).mpr hp,?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact (pulse_species_prime_iff B b hq.two_le).mpr hq

/-- On the native high-source MUR radii the paired Flicker readout is exactly
the five-term winner count and the semiprime-witness count on the parabola. -/
theorem mur_and_witness_from_pulses (A B M : ℕ) (hM : 7 ≤ M) :
    let radii := Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M
    let winners := radii.filter (fun r => classify5Tuple (pulseRSC A (M-r)) = .P_A ∧
      classify5Tuple (pulseRSC B (M+r)) = .P_A)
    winners.card = (Operations.MUR.MURsummation.mkFiveTermMURLedger M).G_ge7 ∧
    winners.card = (radii.filter (fun r =>
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (M^2-r^2) = 2)).card := by
  intro radii winners
  have hm : winners.card = (Operations.MUR.MURsummation.mkFiveTermMURLedger M).G_ge7 := by
    classical
    change winners.card = (radii.filter (fun r =>
      (M-r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      (M+r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro r hr
    have hb := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    change r < M-6 at hb
    have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
    have hrM : r ≤ M := (le_of_lt hb).trans (Nat.sub_le M 6)
    have hsub : M - r + r = M := Nat.sub_add_cancel hrM
    exact and_congr (pulse_species_prime_iff A (M-r) (by linarith)) (pulse_species_prime_iff B (M+r) (by linarith))
  exact ⟨hm,hm.trans (MURPlacements.MUR_count_eq_parabolic_semiprimes hM)⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave
