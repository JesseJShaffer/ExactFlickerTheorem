module

public import Goldbach.Research.PairedFTDMWave
public import Operations.OMC.QuotientWaveShearCRT

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission

@[expose] public section

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open FlickerWaveform.PrimeFlicker_Definitions
open FTDM_Orthogonal_WaveModulator
open BurauGapRepresentation
open OrthogonalFrequencyTDMmultiplexor (wOrth)
open FTDMPulseLocalSet (FTDMCodedSample decodeFTDMSample)
open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.PrimeEX.PrimeExDefinitions
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple indexedRSC5Of)
open Operations.OMC.QuotientWaveShearCRT

/-- Signed orthogonal band transmitted on channel p, depth k, at wave address (j,b). -/
def flickerBand (A j b p k : ℕ) : ℤ :=
  (p : ℤ) * wavesetDepthPulse A p (k+1) j b - wavesetDepthPulse A p k j b

theorem flickerBand_eq_native {p : ℕ} (hp : 0 < p) (A j b k : ℕ) :
    flickerBand A j b p k = depthBand p k ((A*j+b : ℕ) : ℤ) := by
  simp only [flickerBand, wavesetDepthPulse_eq_dvd_indicator hp, depthBand, depthPulse,
    ← Int.natCast_pow, Int.natCast_dvd_natCast]

/-- The quotient and remainder at the p^k timing gate determine its signed harmonic. -/
theorem flickerBand_eq_timed {p : ℕ} (hp : 0 < p) (A j b k : ℕ) :
    let st := readTDMBurauState (p^k) (A*j+b)
    flickerBand A j b p k = if st.phase = 0 then wOrth p st.zExp 0 else 0 := by
  rw [flickerBand_eq_native hp, OrthogonalFrequencyTDMmultiplexor.depthBand_eq_gated_wOrth hp]
  simp only [readTDMBurauState, depthPulse, ← Int.natCast_pow, Int.natCast_dvd_natCast,
    Nat.dvd_iff_mod_eq_zero]
  split <;> simp_all

/-- Every threshold pulse, including the square absorber gate, is recoverable from the bands. -/
theorem recover_threshold {p : ℕ} (hp : 0 < p) (A j b e : ℕ) :
    1 + ∑ k ∈ Finset.range e, (p : ℤ)^k * flickerBand A j b p k =
      (p : ℤ)^e * wavesetDepthPulse A p e j b := by
  simp_rw [flickerBand_eq_native hp]
  rw [← reconstructedPulseNumerator, reconstructedPulseNumerator_eq, wavesetDepthPulse_eq_dvd_indicator hp]
  simp only [depthPulse, ← Int.natCast_pow, Int.natCast_dvd_natCast]

/-- The square-channel sum used in the native pseudo-Burau timing representation. -/
theorem pseudo_band_from_flicker {p : ℕ} (hp : 0 < p) (A j b D : ℕ) :
    ∑ k ∈ Finset.range D, flickerBand A j b p (2*k+1) =
      BurauPseudoGapRepresentation.pseudoSquareBandSignal p D (A*j+b : ℕ) := by
  simp only [flickerBand_eq_native hp, BurauPseudoGapRepresentation.pseudoSquareBandSignal]

/-- Finite transmission on the wave grid. Each row contains consecutive signed bands starting at zero. -/
structure Frame where
  address : TDMBurauState
  rows : List (ℕ × List ℤ)
  deriving DecidableEq, Repr

def transmit (A j b : ℕ) : Frame :=
  let n := A*j+b
  let primes := (derivedGeneratorFinset n.sqrt).sort (· ≤ ·)
  ⟨⟨j,b⟩, primes.map (fun p => (p, (List.range (Nat.log p n + 1)).map (flickerBand A j b p)))⟩

def Frame.channels (f : Frame) : Finset ℕ := (f.rows.map Prod.fst).toFinset

def Frame.smallDepth (f : Frame) (p : ℕ) : ℕ :=
  ((f.rows.lookup p).getD []).countP (fun v => 0 < v)

def Frame.peeledDivisor (f : Frame) : ℕ := ∏ p ∈ f.channels, p ^ f.smallDepth p

def Frame.support (f : Frame) (t : ℕ) : Finset ℕ :=
  let small := f.channels.filter (fun p => 0 < f.smallDepth p)
  if 1 < t then insert t small else small

def Frame.depth (f : Frame) (t p : ℕ) : ℕ :=
  if 1 < t ∧ p = t then 1 else f.smallDepth p

theorem transmitted_channels (A j b : ℕ) :
    (transmit A j b).channels = derivedGeneratorFinset (A*j+b).sqrt := by
  simp [Frame.channels, transmit, List.map_map, Function.comp_def]

private theorem lookup_rows (ps : List ℕ) (row : ℕ → List ℤ) (p : ℕ) :
    (ps.map (fun q => (q, row q))).lookup p = if p ∈ ps then some (row p) else none := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    by_cases h : p = q
    · subst q; simp
    · simp [List.lookup_cons, ih, h, beq_false_of_ne h]

private theorem positive_band_iff {p : ℕ} (hp : 2 ≤ p) (A j b k : ℕ) :
    0 < flickerBand A j b p k ↔ p^(k+1) ∣ A*j+b := by
  simp only [flickerBand, wavesetDepthPulse_eq_dvd_indicator (Nat.le_of_succ_le hp)]
  by_cases h : p^(k+1) ∣ A*j+b
  · simp [h, (pow_dvd_pow p (Nat.le_succ k)).trans h]
    linarith [show (2 : ℤ) ≤ p by exact_mod_cast hp]
  · by_cases h₀ : p^k ∣ A*j+b <;> simp [h, h₀]

theorem transmitted_smallDepth {A j b p : ℕ} (hn : 1 ≤ A*j+b)
    (hp : p ∈ derivedGeneratorFinset (A*j+b).sqrt) :
    (transmit A j b).smallDepth p = eDepthExec (A*j+b) p := by
  let n := A*j+b
  let v := eDepthExec n p
  have hpr := (mem_derivedGeneratorFinset_iff_prime.mp hp).2
  obtain ⟨hd,hm⟩ := eDepthExec_spec hn hpr.two_le
  have hv : v ≤ Nat.log p n := Nat.le_log_of_pow_le hpr.one_lt (Nat.le_of_dvd hn hd)
  have hpos (k : ℕ) : 0 < flickerBand A j b p k ↔ k < v := by
    rw [positive_band_iff hpr.two_le]
    exact ⟨fun h => by_contra fun hle => hm ((pow_dvd_pow p (Nat.succ_le_succ (not_lt.mp hle))).trans h),
      fun h => (pow_dvd_pow p (Nat.succ_le_of_lt h)).trans hd⟩
  simp only [Frame.smallDepth, transmit, lookup_rows, Finset.mem_sort, hp, ite_true, Option.getD_some]
  rw [List.countP_map]
  simp only [Function.comp_def, hpos, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range]
  convert Finset.card_range v
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  dsimp only [n, v] at hv ⊢
  exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (Nat.le_succ_of_le hv), h⟩⟩

theorem transmitted_divisor {A j b : ℕ} (hn : 1 ≤ A*j+b) :
    (transmit A j b).peeledDivisor = sqrtPeeledDivisor (A*j+b) := by
  let n := A*j+b
  have hset : derivedGeneratorFinset n.sqrt =
      (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec n)).filter
      (fun q => Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅) := by
    ext p
    rw [mem_derivedGeneratorFinset_iff_prime, Finset.mem_filter, Finset.mem_Icc,
      Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt, beq_iff_eq]
    exact ⟨fun ⟨hb,h⟩ => ⟨⟨h.two_le,hb⟩,(Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal h.two_le).1.mp h⟩,
      fun ⟨⟨h₂,hb⟩,hz⟩ => ⟨hb,(Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal h₂).1.mpr hz⟩⟩
  unfold Frame.peeledDivisor
  rw [transmitted_channels]
  change _ = sqrtPeeledDivisor n
  rw [sqrtPeeledDivisor, ite_eq_right (by simpa using (Nat.ne_of_gt hn : n ≠ 0)), ← hset]
  exact Finset.prod_congr rfl fun p hp => congrArg (p ^ ·) (transmitted_smallDepth hn hp)

/-- At every coordinate above the unit, a unit peeled divisor is exactly the prime readout. -/
theorem unit_peeled_iff_prime {A j b : ℕ} (hn : 2 ≤ A*j+b) :
    (transmit A j b).peeledDivisor = 1 ↔ (A*j+b).Prime := by
  let n := A*j+b
  have hn₁ : 1 ≤ n := Nat.le_of_succ_le hn
  let S := buildSqrtQuotientShearPeelState 1 le_rfl n hn₁
  have clear := (buildSqrtQuotientShearPeelState_sqrt_clear (A := 1) le_rfl hn₁).2.2
  have iffPrime := q_shear_eq_n_iff_prime S hn clear
  rw [transmitted_divisor hn₁]
  change S.d_peeled = 1 ↔ n.Prime
  refine ⟨fun h => iffPrime.mp ⟨h,?_⟩,fun h => (iffPrime.mpr h).1⟩
  simpa [h] using S.h_prod

private theorem depth_pos_iff {p n : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    0 < eDepthExec n p ↔ p ∣ n := by
  obtain ⟨hd,hm⟩ := eDepthExec_spec hn hp
  constructor
  · intro h
    exact (dvd_pow_self p (Nat.ne_of_gt h)).trans hd
  · intro h
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, h] at hm

/-- Above the square-root range, a prime divisor occurs once and is precisely the
residual quotient. This includes a prime seed whose entire value is the quotient. -/
theorem transmitted_large_source {A j b p : ℕ} (hn : 2 ≤ A*j+b)
    (hp : p.Prime) (hb : (A*j+b).sqrt < p) :
    let t := (A*j+b)/(transmit A j b).peeledDivisor
    (p ∣ A*j+b ↔ p = t) ∧ (p = t → eDepthExec (A*j+b) p = 1) := by
  let n := A*j+b
  have hn₁ : 1 ≤ n := Nat.le_of_succ_le hn
  let S := buildSqrtQuotientShearPeelState 1 le_rfl n hn₁
  have clear := (buildSqrtQuotientShearPeelState_sqrt_clear (A := 1) le_rfl hn₁).2.2
  rw [transmitted_divisor hn₁]
  change (p ∣ n ↔ p = S.q_shear) ∧ (p = S.q_shear → eDepthExec n p = 1)
  have hpD : ¬ p ∣ S.d_peeled := by
    intro h
    have h₀ : S.d_peeled ≠ 0 := Nat.ne_of_gt (sqrtPeeledDivisor_dvd_and_pos hn₁).2
    have hle := S.h_peeled_le_sqrt p hp h h₀
    rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt] at hle
    exact hb.not_ge hle
  have hiff : p ∣ n ↔ p = S.q_shear := by
    constructor
    · intro hd
      have hdt := (hp.dvd_mul.mp (S.h_prod ▸ hd)).resolve_left hpD
      have ht₀ : 0 < S.q_shear := by
        by_contra! h
        have hz := Nat.eq_zero_of_le_zero h
        have hprod := S.h_prod
        rw [hz,mul_zero] at hprod
        exact absurd hprod.symm (Nat.ne_of_gt hn₁)
      have ht := (q_shear_gt_one_above_sqrt_is_prime S hn clear
        (hp.one_lt.trans_le (Nat.le_of_dvd ht₀ hdt))).1
      exact (Nat.prime_dvd_prime_iff_eq hp ht).mp hdt
    · rintro rfl
      exact ⟨S.d_peeled, S.h_prod.symm.trans (Nat.mul_comm _ _)⟩
  refine ⟨hiff, fun he => ?_⟩
  have hv := (depth_pos_iff hn₁ hp.two_le).mpr (hiff.mpr he)
  have hs := Nat.sqrt_lt.mp hb
  obtain ⟨hd,_⟩ := eDepthExec_spec hn₁ hp.two_le
  by_contra hne
  exact hs.not_ge (Nat.le_of_dvd hn₁ ((show p*p ∣ p^(eDepthExec n p) by
    simpa [sq] using pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_le_of_ne hv (Ne.symm hne)))).trans hd))

/-- All prime rows and their exact exponents, including a possible final GPF channel. -/
theorem transmitted_sources {A j b : ℕ} (hn : 2 ≤ A*j+b) :
    let n := A*j+b
    let f := transmit A j b
    let t := n/f.peeledDivisor
    f.support t = primeSupportFinset n ∧
    ∀ p ∈ primeSupportFinset n, f.depth t p = eDepthExec n p := by
  intro n f t
  have hn₁ : 1 ≤ n := Nat.le_of_succ_le hn
  let S := buildSqrtQuotientShearPeelState 1 le_rfl n hn₁
  have ht : t = S.q_shear := by
    dsimp only [t,f]
    rw [transmitted_divisor hn₁]; rfl
  have clear := (buildSqrtQuotientShearPeelState_sqrt_clear (A := 1) le_rfl hn₁).2.2
  have tail (h : 1 < t) : t.Prime ∧ t ∣ n := by
    rw [ht] at h ⊢
    exact ⟨(q_shear_gt_one_above_sqrt_is_prime S hn clear h).1, ⟨S.d_peeled, S.h_prod.symm.trans (Nat.mul_comm _ _)⟩⟩
  have inChannels (p : ℕ) : p ∈ f.channels ↔ p ≤ n.sqrt ∧ p.Prime := by
    rw [show f.channels = _ from transmitted_channels A j b, mem_derivedGeneratorFinset_iff_prime]
  have small (p : ℕ) (h : p ∈ f.channels) : f.smallDepth p = eDepthExec n p :=
    transmitted_smallDepth hn₁ ((transmitted_channels A j b) ▸ h)
  have different (p : ℕ) (h : p ∈ f.channels) : p ≠ t := by
    obtain ⟨hb,hp⟩ := (inChannels p).mp h
    have hc := clear p hp (by rwa [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt])
    rintro rfl
    exact hc (ht ▸ dvd_refl _)
  constructor
  · ext p
    rw [show (p ∈ primeSupportFinset n) ↔ _ from mem_primeDivisorSupport_iff hn₁]
    have inSupport : p ∈ f.support t ↔
        (p ∈ f.channels ∧ 0 < f.smallDepth p) ∨ (1 < t ∧ p = t) := by
      by_cases h : 1 < t <;> simp [Frame.support,h,or_comm]
    rw [inSupport]
    constructor
    · rintro (⟨hc,he⟩ | ⟨hl,rfl⟩)
      · have hp := ((inChannels p).mp hc).2
        rw [small p hc] at he
        exact ⟨hp,(depth_pos_iff hn₁ hp.two_le).mp he⟩
      · exact tail hl
    · rintro ⟨hp,hd⟩
      by_cases hb : p ≤ n.sqrt
      · have hc := (inChannels p).mpr ⟨hb,hp⟩
        exact Or.inl ⟨hc,small p hc ▸ (depth_pos_iff hn₁ hp.two_le).mpr hd⟩
      · have he : p = t := (transmitted_large_source hn hp (lt_of_not_ge hb)).1.mp hd
        exact Or.inr ⟨he ▸ hp.one_lt,he⟩
  · intro p h
    obtain ⟨hp,hd⟩ := (mem_primeDivisorSupport_iff hn₁).mp h
    by_cases hb : p ≤ n.sqrt
    · have hc := (inChannels p).mpr ⟨hb,hp⟩
      simp [Frame.depth,different p hc,small p hc]
    · obtain ⟨hf,hv⟩ := transmitted_large_source hn hp (lt_of_not_ge hb)
      have he : p = t := hf.mp hd
      have hl : 1 < t := he ▸ hp.one_lt
      simp only [Frame.depth,hl,he,true_and,ite_true]
      simpa only [← he] using (hv he).symm

/-- Reconstruct a frequency band on demand, including primes beyond the transmitted range. -/
def Frame.bandAt (f : Frame) (A p k : ℕ) : ℤ :=
  let t := (A*f.address.zExp+f.address.phase)/f.peeledDivisor
  let v := if p ∈ f.support t then f.depth t p else 0
  if k < v then (p : ℤ)-1 else if k = v then -1 else 0

theorem transmitted_bandAt {A j b p : ℕ} (hn : 2 ≤ A*j+b) (hp : p.Prime) (k : ℕ) :
    (transmit A j b).bandAt A p k = flickerBand A j b p k := by
  let n := A*j+b
  let f := transmit A j b
  let t := n/f.peeledDivisor
  have hn₁ : 1 ≤ n := Nat.le_of_succ_le hn
  obtain ⟨hs,hd⟩ := transmitted_sources hn
  have hv : (if p ∈ f.support t then f.depth t p else 0) = eDepthExec n p := by
    change f.support t = primeSupportFinset n at hs
    rw [hs]
    split
    · exact hd p ‹_›
    · rename_i hh
      have hnd : ¬ p ∣ n := fun h => hh ((mem_primeDivisorSupport_iff hn₁).mpr ⟨hp,h⟩)
      exact (Nat.eq_zero_of_not_pos (mt (depth_pos_iff hn₁ hp.two_le).mp hnd)).symm
  let v := eDepthExec n p
  obtain ⟨hvpos,hmax⟩ := eDepthExec_spec hn₁ hp.two_le
  have hpow (i : ℕ) : p^i ∣ n ↔ i ≤ v :=
    ⟨fun hit => le_of_not_gt (fun hl => hmax ((pow_dvd_pow p (Nat.succ_le_of_lt hl)).trans hit)),
      fun hl => (pow_dvd_pow p hl).trans hvpos⟩
  change (if k < (if p ∈ f.support t then f.depth t p else 0) then (p : ℤ)-1
    else if k = (if p ∈ f.support t then f.depth t p else 0) then -1 else 0) = _
  rw [hv]
  simp only [flickerBand, wavesetDepthPulse_eq_dvd_indicator hp.pos, ← show n = A*j+b from rfl, hpow]
  change (if k < v then (p : ℤ)-1 else if k = v then -1 else 0) =
    (p : ℤ)*(if k+1 ≤ v then 1 else 0) - (if k ≤ v then 1 else 0)
  rcases lt_trichotomy k v with h | h | h
  · simp [h,h.le,Nat.succ_le_of_lt h]
  · subst k; simp
  · simp [h.ne',h.not_ge,not_lt.mpr h.le,not_le.mpr (Nat.lt_succ_of_lt h)]

theorem band_silent_above_exponent_cap {A j b p k : ℕ} (hn : 1 ≤ A*j+b) (hp : 2 ≤ p)
    (hk : Nat.log p (A*j+b) < k) : flickerBand A j b p k = 0 := by
  have h₀ : ¬ p^k ∣ A*j+b := fun h => hk.not_ge (Nat.le_log_of_pow_le hp (Nat.le_of_dvd hn h))
  have h₁ : ¬ p^(k+1) ∣ A*j+b := fun h => h₀ ((pow_dvd_pow p (Nat.le_succ k)).trans h)
  simp [flickerBand, wavesetDepthPulse_eq_dvd_indicator (Nat.le_of_succ_le hp), h₀, h₁]

def indexedFromRows (P : Finset ℕ) (d : ℕ → ℕ) : IndexedRSC5Tuple :=
  let total := fun (f : ℕ → ℕ) => ∑ p ∈ P, f (d p)
  let k := total linExp
  let j := total sqInd
  let s := total sharedInd
  let ell := total cbExp
  ⟨k, j, j-s, ell, ell-s, s, total sqExp⟩

def traceFromRows (P : Finset ℕ) (d : ℕ → ℕ) : ℕ × ℕ × ℕ :=
  let component := fun (f : ℕ → ℕ) => ∏ p ∈ P, p ^ f (d p)
  (component linExp, component sqExp, component cbExp)

/-- Receive a full native record using only the address, row labels and signed amplitudes.
The terminal quotient supplies the missing source when it exceeds one. -/
def receive (A : ℕ) (f : Frame) : FTDMCodedSample A :=
  let n := A*f.address.zExp+f.address.phase
  if n ≤ 1 then decodeFTDMSample A n else
  let t := n/f.peeledDivisor
  let P := f.support t
  let d := f.depth t
  let q := if h : P.Nonempty then P.min' h else 1
  let g := if h : P.Nonempty then P.max' h else 1
  PairedFTDMWave.assembleSample A n q g P (indexedFromRows P d) (traceFromRows P d) d

/-- Lossless finite transmission of all fields at every wave address. -/
theorem receive_transmit (A j b : ℕ) :
    receive A (transmit A j b) = decodeFTDMSample A (A*j+b) := by
  let n := A*j+b
  let f := transmit A j b
  change receive A f = decodeFTDMSample A n
  have haddr : A*f.address.zExp+f.address.phase = n := rfl
  unfold receive
  rw [haddr]
  by_cases h₀ : n ≤ 1
  · rw [ite_eq_left h₀]
  rw [ite_eq_right h₀, ← PairedFTDMWave.sampleFromPulses_eq, PairedFTDMWave.sampleFromPulses, ite_eq_right h₀]
  let t := n/f.peeledDivisor
  let P := primeSupportFinset n
  let d := f.depth t
  have hn₂ : 2 ≤ n := not_le.mp h₀
  have hn₁ : 1 ≤ n := Nat.le_of_succ_le hn₂
  obtain ⟨hS,hd⟩ := transmitted_sources hn₂
  change f.support t = P at hS
  change ∀ p ∈ P, d p = eDepthExec n p at hd
  dsimp only
  rw [hS,PairedFTDMWave.pulse_support_eq A n hn₁]
  have hm : n.minFac ∈ P := (mem_primeDivisorSupport_iff hn₁).mpr
    ⟨Nat.minFac_prime (Nat.ne_of_gt hn₂),Nat.minFac_dvd n⟩
  have hP : P.Nonempty := ⟨_,hm⟩
  have hg := P.max'_mem hP
  have hd' (p : ℕ) (hp : p ∈ P) : d p = PairedFTDMWave.clockDepth A p n := by
    rw [hd p hp,PairedFTDMWave.clockDepth_eq A ((mem_primeDivisorSupport_iff hn₁).mp hp).1.two_le hn₁]
  have hq : P.min' hP = PairedFTDMWave.firstPulseOwner A n := by
    rw [PairedFTDMWave.firstPulseOwner_eq hn₂]
    obtain ⟨hp,hv⟩ := (mem_primeDivisorSupport_iff hn₁).mp (P.min'_mem hP)
    exact le_antisymm (P.min'_le _ hm) (Nat.minFac_le_of_dvd hp.two_le hv)
  have hI : indexedFromRows P d = PairedFTDMWave.pulseRSC A n := by
    rw [PairedFTDMWave.pulseRSC_eq A n hn₁, (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn₁).1]
    have eqSum (g : ℕ → ℕ) : (∑ p ∈ P, g (d p)) = ∑ p ∈ P, g (eDepthExec n p) :=
      Finset.sum_congr rfl fun p hp => congrArg g (hd p hp)
    simp only [indexedFromRows, eqSum]
    rfl
  have htrace : traceFromRows P d = PairedFTDMWave.pulseTrace A n P := by
    have eqProd (g : ℕ → ℕ) : (∏ p ∈ P, p^(g (d p))) =
        ∏ p ∈ P, p^(g (PairedFTDMWave.clockDepth A p n)) :=
      Finset.prod_congr rfl fun p hp => congrArg (fun e => p^(g e)) (hd' p hp)
    simp only [traceFromRows, PairedFTDMWave.pulseTrace, eqProd]
  have hch : (∑ p ∈ P.filter (fun q => q%6 == 5), d p) =
      ∑ p ∈ P.filter (fun q => q%6 == 5), PairedFTDMWave.clockDepth A p n :=
    Finset.sum_congr rfl fun p hp => hd' p (Finset.mem_filter.mp hp).1
  change PairedFTDMWave.assembleSample A n (if h : P.Nonempty then P.min' h else 1)
    (if h : P.Nonempty then P.max' h else 1) P (indexedFromRows P d) (traceFromRows P d) d =
    PairedFTDMWave.assembleSample A n _ (if h : P.Nonempty then P.max' h else 1) P _ _ _
  simp only [dite_eq_left hP, hq, hI, htrace, PairedFTDMWave.assembleSample, hd' _ hg, hch]
  rfl

/-- The primorial lift fixes the first harmonic on the incoming Pven channel at every copy. -/
theorem next_coset_band (s : FlickerWaveform.Evolution.PnPlusOneFlickerEvolution.PnPlusOneEvolutionStep)
    (j b : ℕ) :
    flickerBand s.W_n j b s.p_next 0 =
      if j % s.p_next = FlickerWaveform.Evolution.PnPlusOneFlickerEvolution.uniqueStruckCopyIndex
          s.W_n s.p_next b then (s.p_next : ℤ)-1 else -1 := by
  have h := (PairedFTDMWave.pn1_clock_continuation s b j).1
  change (s.p_next : ℤ) * wavesetDepthPulse s.W_n s.p_next 1 j b - 1 = _
  split
  · rename_i hf
    rw [h.mpr hf,mul_one]
  · rename_i hf
    have h1 := mt h.mp hf
    have hz : wavesetDepthPulse s.W_n s.p_next 1 j b = 0 := by
      rw [wavesetDepthPulse_eq_dvd_indicator s.hp_next.pos] at h1 ⊢
      split at h1 <;> simp_all
    rw [hz,mul_zero,zero_sub]

/-- Read a pair of frames from a lower timing address and its target complement with borrow. -/
def pairedRead (A E : ℕ) (st : TDMBurauState) : FTDMCodedSample A × FTDMCodedSample A :=
  let mirror := LimitsAndBounds.CompositeKnowledgeRules.reflectedQRWithBorrow
    A (E/A) (E%A) st.zExp st.phase
  (receive A (transmit A st.zExp st.phase), receive A (transmit A mirror.1 mirror.2))

theorem pairedRead_at {A E a : ℕ} (hA : 0 < A) (ha : a ≤ E) :
    pairedRead A E (readTDMBurauState A a) = (decodeFTDMSample A a, decodeFTDMSample A (E-a)) := by
  obtain ⟨hq,hr⟩ := LimitsAndBounds.CompositeKnowledgeRules.signature_complement_qr_with_borrow hA ha
  simp only [pairedRead,readTDMBurauState,receive_transmit,← hq,← hr,Nat.div_add_mod]

/-- Advance by any finite list of shifts (including a primorial or squarorial return).
Carry transports the lower timestamp and borrow reflects it before either set of bands is emitted. -/
theorem pairedRead_after_steps {A E x : ℕ} (hA : 0 < A) (steps : List ℕ) (hx : x+steps.sum ≤ E) :
    pairedRead A E (steps.foldl (fun st h => stepTDMBurauState A h st) (readTDMBurauState A x)) =
      (decodeFTDMSample A (x+steps.sum), decodeFTDMSample A (E-(x+steps.sum))) := by
  rw [(tdmCarry_chain_and_fibShell_shift (F := 0) (s := 0) (a := 0) hA (by norm_num) steps).1]
  exact pairedRead_at hA hx

/-- Count the double prime signal, including seeds and the diagonal, on the complete unordered carrier. -/
def frameWinners (A E : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (E/2)).filter (fun a =>
    let pair := pairedRead A E (readTDMBurauState A a)
    pair.1.species14 = .P_A ∧ pair.2.species14 = .P_A)

theorem frameWinners_eq_pulsePrimePairs {A : ℕ} (hA : 0 < A) (E : ℕ) :
    frameWinners A E = PairedFTDMWave.pulsePrimePairs A A E := by
  apply Finset.filter_congr
  intro a ha
  obtain ⟨h₂,hm⟩ := Finset.mem_Icc.mp ha
  have he : a ≤ E := hm.trans (Nat.div_le_self E 2)
  have h2a : a + a ≤ E := by linarith [Nat.div_mul_le_self E 2]
  simp only [pairedRead_at hA he]
  change _ ↔ _
  rw [PairedFTDMWave.pulseRSC_eq A a (Nat.le_of_succ_le h₂),
    PairedFTDMWave.pulseRSC_eq A (E-a) ((Nat.le_of_succ_le h₂).trans (Nat.le_sub_of_add_le h2a))]
  rfl

theorem frameWinners_nonempty_iff_goldbach {A : ℕ} (hA : 0 < A) (E : ℕ) :
    (frameWinners A E).Nonempty ↔ Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  rw [frameWinners_eq_pulsePrimePairs hA, PairedFTDMWave.pulsePrimePairs_iff_goldbach]

/-- The received prime pairs on high-source radii have exactly the five-term MUR count
and the semiprime count on the procession-of-squares parabola at the prescribed midpoint. -/
theorem received_MUR_and_witness {A M : ℕ} (hA : 0 < A) (hM : 7 ≤ M) :
    let R := Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M
    let winners := R.filter (fun r =>
      let pair := pairedRead A (2*M) (readTDMBurauState A (M-r))
      pair.1.species14 = .P_A ∧ pair.2.species14 = .P_A)
    winners.card = (Operations.MUR.MURsummation.mkFiveTermMURLedger M).G_ge7 ∧
    winners.card = (R.filter (fun r => bigOmega (M^2-r^2) = 2)).card := by
  intro R winners
  have heq : winners = R.filter (fun r =>
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple (PairedFTDMWave.pulseRSC A (M-r)) = .P_A ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple (PairedFTDMWave.pulseRSC A (M+r)) = .P_A) := by
    apply Finset.filter_congr
    intro r hr
    have hb := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    change r < M-6 at hb
    have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
    have hrM : r ≤ M := (le_of_lt hb).trans (Nat.sub_le M 6)
    have hsub : M - r + r = M := Nat.sub_add_cancel hrM
    simp only [pairedRead_at hA (show M-r ≤ 2*M by linarith),
      show 2*M-(M-r) = M+r from Nat.sub_eq_of_eq_add (by linarith),
      PairedFTDMWave.pulseRSC_eq A (M-r) (by linarith), PairedFTDMWave.pulseRSC_eq A (M+r) (by linarith)]
    rfl
  rw [heq]
  exact PairedFTDMWave.mur_and_witness_from_pulses A A M hM

/-- Physical times on the prime and selected pseudo-species tracks of a finite carrier. -/
def timingTracks (A : ℕ) (W : Finset ℕ) (ps : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9) :
    Finset ℕ × Finset ℕ :=
  let atTime := fun n => receive A (transmit A (n/A) (n%A))
  (W.filter (fun n => (atTime n).species14 = .P_A),
   W.filter (fun n => 2 ≤ n ∧ (atTime n).pseudo9 = ps))

theorem timingTracks_eq {A : ℕ} (W : Finset ℕ) (hW : ∀ n ∈ W, 1 ≤ n)
    (ps : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9) :
    timingTracks A W ps = (W.filter Nat.Prime,
      W.filter (fun n => 2 ≤ n ∧ ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = ps)) := by
  simp only [timingTracks,receive_transmit,Nat.div_add_mod]
  congr 1
  · apply Finset.filter_congr
    intro n hn
    change ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
      (ExactRSCBridge.bandDecodedIndexedRSC5 n) = .P_A ↔ _
    rw [(ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical (hW n hn)).1]
    by_cases h : 2 ≤ n
    · exact FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime h
    · have he : n = 1 := le_antisymm (Nat.le_of_lt_succ (not_le.mp h)) (hW n hn)
      subst n
      have hS1 : ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hm := (mem_primeDivisorSupport_iff (by norm_num : 1 ≤ 1)).mp hp
        exact hm.1.not_dvd_one hm.2
      simp [ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of, hS1,
        ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple, Nat.not_prime_one]
  · apply Finset.filter_congr
    intro n hn
    change (2 ≤ n ∧ ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of
      (ExactRSCBridge.bandDecodedIndexedRSC5 n) = ps) ↔ _
    rw [(ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical (hW n hn)).1]
    rfl

/-- First subsequent events in both directions between the prime and square-pseudo tracks,
with their original physical endpoint positions in the clipped carrier. -/
theorem prime_pseudo_directed_timing {A : ℕ} (W : Finset ℕ) (hW : ∀ n ∈ W, 1 ≤ n) :
    let (P,S) := timingTracks A W .PS_SQ
    let D := FTDMWaveform.buildFTDMWindowDeconstruction W
    (BurauPseudoGapRepresentation.directedGapPairs P S, BurauPseudoGapRepresentation.directedGapPairs S P) =
      (BurauPseudoGapRepresentation.directedGapPairs D.primesPA D.chain2PseudoSq,
       BurauPseudoGapRepresentation.directedGapPairs D.chain2PseudoSq D.primesPA) := by
  rw [timingTracks_eq W hW]
  have h := (FTDMWaveform.ftdmWindowDeconstruction_exact_partition W hW).2.1
  simp only [h]
  rfl

open ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers (toSquareAbsorberPair fromSquareAbsorberPair)
open ExactSpecies.PrimeEX.RehydratingPrimeEx
open Experimental.PrimeEX_oscilloscope (bandOscilloscopeTraceAt)

/-- Apply the native square absorber to the received oscillator. The absorbed coordinate
and square multiplier reconstruct n, and their gcd recovers the original cube source. -/
theorem received_square_absorber {A j b : ℕ} (hn : 1 ≤ A*j+b) :
    let (R,S,C) := (receive A (transmit A j b)).oscRSC
    let (u,t) := toSquareAbsorberPair R S C
    u*t^2 = A*j+b ∧ Squarefree u ∧ Nat.gcd t u = C ∧ fromSquareAbsorberPair u t = (R,S,C) := by
  rw [receive_transmit]
  let n := A*j+b
  let D := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n
  let R := rehydrateR D
  let S := rehydrateS D
  let C := rehydrateC D
  have htr : (decodeFTDMSample A n).oscRSC = (R,S,C) := by
    have hall := (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn).2
    have hprod (g : ℕ → ℕ) :
        (∏ p ∈ primeSupportFinset n, p ^ g (ExactRSCBridge.bandDecodedDepth p n n)) =
        ∏ p ∈ primeSupportFinset n, p ^ g (eDepthExec n p) :=
      Finset.prod_congr rfl fun p hp => congrArg (fun e => p ^ g e) (hall p hp)
    change bandOscilloscopeTraceAt (primeSupportFinset n) n = _
    simp only [bandOscilloscopeTraceAt,hprod]
    rfl
  rw [htr]
  have hval : R*S^2*C^3 = n := rehydrateValue_dehydrateNat_eq hn
  have hr : 1 ≤ R := by by_contra! h; simp [Nat.lt_one_iff.mp h] at hval; exact absurd hval.symm (Nat.ne_of_gt hn)
  have hs : 1 ≤ S := by by_contra! h; simp [Nat.lt_one_iff.mp h] at hval; exact absurd hval.symm (Nat.ne_of_gt hn)
  have hc : 1 ≤ C := by by_contra! h; simp [Nat.lt_one_iff.mp h] at hval; exact absurd hval.symm (Nat.ne_of_gt hn)
  obtain ⟨hR,hC,hcop⟩ := rehydrateR_C_squarefree_and_coprime hn
  obtain ⟨hprod,_,hfree,hgcd,hrecover⟩ :=
    ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers.squareAbsorber_global_and_gcd_recovery
      hr hs hc hR hC hcop
  exact ⟨hprod.trans hval,hfree,hgcd,hrecover⟩

end
end ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
