# Stage 5 Specsheet — `FTDM_Orthogonal_WaveModulator/` (`16` Modules: `#049`–`#064`)

- **Folder:** [FTDM_Orthogonal_WaveModulator/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator) (`12` root modules + `4` in `Experimental/`)
- **Stage Role:** Formalizes the 2D/3D Time-Division / Frequency-Division Orthogonal Wave Modulator (`FTDM`), Exact & Pseudo Burau depth-band representations (`depthBand p k x = p D_{k+1} - D_k`), commuting Coset Tensor Bridge, integer comb orthogonality weight `wOrth(q, r, r_0)`, pointwise zero-crosstalk `chiLPF`, localized Parseval parabolic QR tail energy $q r_{\mathrm{tail}}(q - r_{\mathrm{tail}})$, Exact/Pseudo RSC & Pulse bridges, the `Experimental/` power-up sampler / PrimeEX oscilloscope / dual PrimeLike & PseudoPrimeLike rasters, and the unified `FTDMPulseLocalSet` localized window extractor.
- **Quarantine Summary:** `16 / 16` Main Discrete Backbone (`quarantined_rc: false`; all spectral comb weights and Parseval identities are exact integer `ℤ` identities with `0` `ℝ`/`ℂ` imports).

---

## `#049` — `FTDM_Orthogonal_WaveModulator.BurauGapRepresentation`
- **Stub:** [BurauGapRepresentation.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step229_ExactFlickerOrthogonalBurau_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step229_ExactFlickerOrthogonalBurau_v1.lean) (Tier 1, **`0` `omega`** across all `579` lines!).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.ExactFlicker
  public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import Topologies.CoordinateGridTopology

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Signed integer threshold pulse `D_{p,e}(x) ∈ {0, 1}` (`1` iff `p^e ∣ x`). -/
  def depthPulse (p e : ℕ) (x : ℤ) : ℤ :=
    if (p : ℤ) ^ e ∣ x then 1 else 0

  /-- Orthogonal Burau depth band `B_{p,k}(x) = p * D_{p,k+1}(x) - D_{p,k}(x)` over `ℤ` (`Step229`). -/
  def depthBand (p k : ℕ) (x : ℤ) : ℤ :=
    (p : ℤ) * depthPulse p (k + 1) x - depthPulse p k x

  /-- Integral pulse reconstruction numerator `1 + ∑_{k < e} p^k * B_{p,k}(x)`. -/
  def reconstructedPulseNumerator (p e : ℕ) (x : ℤ) : ℤ :=
    1 + ∑ k ∈ Finset.range e, (p : ℤ) ^ k * depthBand p k x
  ```
- **Exported Theorems:**
  ```lean
  theorem depthBand_mul_of_lt (p : ℕ) (x : ℤ) {k l : ℕ} (hkl : k < l) :
      depthBand p k x * depthBand p l x = ((p : ℤ) - 1) * depthBand p l x
  theorem depthBand_sq (p k : ℕ) (x : ℤ) :
      depthBand p k x ^ 2 = (p : ℤ) * ((p : ℤ) - 2) * depthPulse p (k + 1) x + depthPulse p k x
  theorem reconstructedPulseNumerator_eq (p e : ℕ) (x : ℤ) :
      reconstructedPulseNumerator p e x = (p : ℤ) ^ e * depthPulse p e x
  theorem complete_depthBand_orthogonal {p D k l : ℕ} (hp : 0 < p)
      (hk : k + 1 ≤ D) (hl : l + 1 ≤ D) (hne : k ≠ l) :
      (∑ n ∈ Finset.range (p ^ D), depthBand p k (n : ℤ) * depthBand p l (n : ℤ)) = 0
  theorem complete_depthBand_sq {p D k : ℕ} (hp : 0 < p) (hk : k + 1 ≤ D) :
      (∑ n ∈ Finset.range (p ^ D), depthBand p k (n : ℤ) ^ 2) =
        ((p : ℤ) - 1) * (p : ℤ) ^ (D - k)
  ```

---

## `#050` — `FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation`
- **Stub:** [BurauPseudoGapRepresentation.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/BurauPseudoGapRepresentation.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Folded Dual-Band / Triadic (`Band1_PA`, `Band2_SQA`, `Band3_CA`) Burau projection from `Step229` + `Step141` (`FDMBandFlag`).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Triadic harmonic band flag distinguishing linear (`Band1_PA`), square (`Band2_SQA`), and cube (`Band3_CA`) carriers. -/
  inductive FDMBandFlag where
    | Band1_PA  : FDMBandFlag
    | Band2_SQA : FDMBandFlag
    | Band3_CA  : FDMBandFlag
    deriving DecidableEq, Repr

  /-- Folded pseudo-Burau band sum grouping even-depth square transitions vs. odd-depth cube transitions up to `D`. -/
  def pseudoSquareBandSignal (p D : ℕ) (x : ℤ) : ℤ :=
    ∑ b ∈ Finset.range D, BurauGapRepresentation.depthBand p (2 * b + 1) x
  ```
- **Exported Theorems:**
  ```lean
  theorem complete_pseudoSquareBandSignal_zero_mean {p D M : ℕ}
      (hp : 0 < p) (hD : 2 * D ≤ M) :
      (∑ n ∈ Finset.range (p ^ M), pseudoSquareBandSignal p D (n : ℤ)) = 0
  theorem clipped_depthBand_cross_affine {p : ℕ} (hp : 0 < p) (A t_0 J : ℕ) (u : ℤ)
      {k l : ℕ} (hkl : k < l) :
      (∑ t ∈ Finset.Ico t_0 (t_0 + J),
        BurauGapRepresentation.depthBand p k ((A : ℤ) * (t : ℤ) + u) *
        BurauGapRepresentation.depthBand p l ((A : ℤ) * (t : ℤ) + u)) =
        ((p : ℤ) - 1) *
          ((p : ℤ) * (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ (l + 1)) t_0 J u : ℤ) -
            (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ l) t_0 J u : ℤ))
  ```

---

## `#051` — `FTDM_Orthogonal_WaveModulator.CosetTensorBridge`
- **Stub:** [CosetTensorBridge.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/CosetTensorBridge.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Multi-source commuting tensor orthogonality over coprime prime-power periods from [Step229_ExactFlickerOrthogonalBurau_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step229_ExactFlickerOrthogonalBurau_v1.lean) (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  public import FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation
  public import FlickerWaveform.PrefixCoset_Definition

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.CosetTensorBridge

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Commuting multi-strand Burau tensor evaluation `∏_{p ∈ S} B_{p, k_p}(x)` over finite prime support `S`. -/
  def multiStrandBurauTensor (S : Finset ℕ) (kOf : ℕ → ℕ) (x : ℤ) : ℤ :=
    ∏ p ∈ S, BurauGapRepresentation.depthBand p (kOf p) x
  ```
- **Exported Theorems:**
  ```lean
  theorem distinct_prime_depthBand_complete_orthogonal {p q a b : ℕ}
      (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
      (∑ n ∈ Finset.range (p ^ (a + 1) * q ^ (b + 1)),
        BurauGapRepresentation.depthBand p a (n : ℤ) *
        BurauGapRepresentation.depthBand q b (n : ℤ)) = 0
  theorem origin_collimation_vs_decollimated_scale_bound
      {W_s : ℕ} (S : Finset ℕ) (hW : 1 ≤ W_s)
      (h_primes : ∀ q ∈ S, Nat.Prime q ∧ ¬ (q ∣ W_s)) :
      W_s * (∏ q ∈ S, q) ≥ W_s
  ```

---

## `#052` — `FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor`
- **Stub:** [TimeDivisionGapMultiplexor.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/TimeDivisionGapMultiplexor.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Time-slot structures (`TDMTimeSlot`, `LocalizedWindowLedger`) and pointwise `chiLPF` zero-crosstalk from [Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean) (`tdm_fdm_lpf_zero_crosstalk`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.CosetTensorBridge
  public import FlickerWaveform.Evolution.LucasLimiters
  public import FlickerWaveform.Evolution.PseudoLucasLimiters

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Pointwise LPF time-division strike indicator over `ℤ`: `1` iff `X ≥ 2 ∧ X.minFac = q`, else `0`. -/
  def chiLPF (X q : ℕ) : ℤ :=
    if 2 ≤ X ∧ X.minFac = q then 1 else 0

  /-- 2D TDM time-slot record pairing forward `(Qf, rf)` and reflected `(Qref, rref)` QR coordinates. -/
  structure TDMTimeSlot where
    q : ℕ
    X : ℕ
    N : ℕ
    Qf : ℕ
    rf : ℕ
    h_forward : q * Qf + rf = X
    h_rf_lt : rf < q
  ```
- **Exported Theorems:**
  ```lean
  theorem tdm_lpf_zero_crosstalk (X p q : ℕ) (hne : p ≠ q) :
      chiLPF X p * chiLPF X q = 0
  theorem tdm_lpf_sum_eq_one_of_ge_two {X : ℕ} (hX : 2 ≤ X) :
      ∑ q ∈ (Finset.Icc 2 X).filter Nat.Prime, chiLPF X q = 1
  theorem tdm_lpf_composite_sum_le_isqrtExec {X : ℕ} (hX : 2 ≤ X) (hnp : ¬ Nat.Prime X) :
      ∑ q ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X)).filter Nat.Prime,
        chiLPF X q = 1
  ```

---

## `#053` — `FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor`
- **Stub:** [OrthogonalFrequencyTDMmultiplexor.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/OrthogonalFrequencyTDMmultiplexor.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean) (`wOrth`, `fdm_carrier_frame_identities`, `tdm_fdm_shear_covariance`, `localized_window_parseval_qr_tail_energy`; scrub `1` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Exact integer-scaled Ramanujan / comb orthogonality weight (`q - 1` on-slot, `-1` off-slot). -/
  def wOrth (q r r0 : ℕ) : ℤ :=
    if r % q = r0 % q then (q : ℤ) - 1 else -1

  structure FDMHarmonicMode where
    q : ℕ
    k : ℕ
    bandFlag : BurauPseudoGapRepresentation.FDMBandFlag
    deriving DecidableEq, Repr

  structure TDMFDMCell where
    slot : TimeDivisionGapMultiplexor.TDMTimeSlot
    mode : FDMHarmonicMode
    w_orth : ℤ
  ```
- **Exported Theorems:**
  ```lean
  theorem tdm_fdm_zero_one_anchor {q : ℕ} (hq : 2 ≤ q) :
      (0 / q = 0 ∧ 0 % q = 0 ∧ wOrth q 0 0 = (q : ℤ) - 1) ∧
      (1 / q = 0 ∧ 1 % q = 1 ∧ wOrth q 1 0 = -1)
  theorem tdm_fdm_shear_covariance {q X s r0 : ℕ} (hq : 0 < q) :
      (X + s * q) / q = X / q + s ∧
      (X + s * q) % q = X % q ∧
      wOrth q (X + s * q) r0 = wOrth q X r0
  theorem fdm_carrier_frame_identities (q : ℤ) :
      (q - 1) + (q - 1) * (-1) = 0 ∧
      (q - 1) ^ 2 + (q - 1) * (-1) ^ 2 = q * (q - 1) ∧
      2 * (q - 1) * (-1) + (q - 2) * (-1) ^ 2 = -q
  theorem localized_window_parseval_qr_tail_parabola (q r_tail : ℤ) :
      let E_tail := q * r_tail * (q - r_tail)
      4 * E_tail + q * (q - 2 * r_tail) ^ 2 = q ^ 3
  ```

---

## `#054` — `FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge`
- **Stub:** [PrimeWavePulseFrequencyBridge.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PrimeWavePulseFrequencyBridge.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room bridge proving `wOrth q X 0 + 1 = q * bPulse q X 0` for `X ≥ 1, q ≥ 1`.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
  public import PrimePulseGenerator.FTDMPrimeSourceGenerator

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Frequency-projected divisibility pulse `(wOrth q X 0 + 1)` scaled in `ℤ` without rational division. -/
  def scaledFreqPulse (q X : ℕ) : ℤ :=
    OrthogonalFrequencyTDMmultiplexor.wOrth q X 0 + 1
  ```
- **Exported Theorems:**
  ```lean
  theorem scaledFreqPulse_eq_q_mul_bPulse {q X : ℕ} (hq : 1 ≤ q) (hX : 1 ≤ X) :
      scaledFreqPulse q (X + 0) =
        (q : ℤ) * (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (X - 1) 1 : ℤ)
  theorem zero_scaledFreqPulse_le_sqrt_iff_prime {X : ℕ} (hX : 2 ≤ X) :
      (∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec X → scaledFreqPulse q X = 0) ↔
        X ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  ```

---

## `#055` — `FTDM_Orthogonal_WaveModulator.ExactRSCBridge`
- **Stub:** [ExactRSCBridge.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/ExactRSCBridge.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step230_ExactFlickerPhysicalClosure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step230_ExactFlickerPhysicalClosure_v1.lean) & [Step231_ExactFlickerSpeciesGapAndGear_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) (`bandDecodedIndexedRSC_eq_native`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
  public import ExactSpecies.RSC_canonicalDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactRSCBridge

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Decodes exact per-prime exponent depth `v_p(n)` from `reconstructedPulseNumerator` up to ceiling `D` (`p^D > n`). -/
  def bandDecodedDepth (p D n : ℕ) : ℕ :=
    ((Finset.Icc 1 D).filter (fun e =>
      BurauGapRepresentation.reconstructedPulseNumerator p e (n : ℤ) = (p : ℤ) ^ e)).card
  ```
- **Exported Theorems:**
  ```lean
  theorem bandDecodedDepth_eq_eDepthExec {p D n : ℕ}
      (hn : 1 ≤ n) (hp : 2 ≤ p) (hD : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ D) :
      bandDecodedDepth p D n = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  theorem ftdm_band_decoded_rsc_eq_canonical {n : ℕ} (hn : 1 ≤ n) :
      (∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        bandDecodedDepth p n n = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
  ```

---

## `#056` — `FTDM_Orthogonal_WaveModulator.PseudoRSCBridge`
- **Stub:** [PseudoRSCBridge.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PseudoRSCBridge.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step231_ExactFlickerSpeciesGapAndGear_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) (`decodedPseudoRanks_eq_native`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
  public import ExactSpecies.PseudoRSC_canonicalDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PseudoRSCBridge

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Projects `(Band1_PA, Band2_SQA, Band3_CA)` channel energies at coordinate `n` directly to `(k, B, ell)`. -/
  noncomputable def ftdmTriadicRankTriple (n : ℕ) : ℕ × ℕ × ℕ :=
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    (I.k, I.B, I.ell)
  ```
- **Exported Theorems:**
  ```lean
  theorem ftdmTriadicRankTriple_recovers_modelA_and_modelB (n : ℕ) :
      let (k, B, ell) := ftdmTriadicRankTriple n
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
      k + B + 2 * ell = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I ∧
      k + ell + Topologies.Domains.NaturalNumbers.natMin 1 (B + ell) =
        ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I
  ```

---

## `#057` — `FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform`
- **Stub:** [ExactFTDMWaveform.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/ExactFTDMWaveform.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis combining `ExactRSCBridge` and `PrimeWavePulseFrequencyBridge` into the exact 14-species FTDM waveform.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.ExactRSCBridge
  public import FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Exact FTDM sample at physical coordinate `n ≥ 1` bundling `(t_wave, r_slot)`, 5-tuple `IndexedRSC5Tuple`, and `ExactSpecies14`. -/
  structure ExactFTDMSample (A : ℕ) where
    n : ℕ
    grid : Topologies.CoordinateGridTopology.GridCoord A
    rsc5 : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
    species : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
  ```
- **Exported Theorems:**
  ```lean
  theorem exactFTDMSample_prime_iff_zero_freq_pulses {A : ℕ} (hA : 2 ≤ A) {n : ℕ} (hn : 2 ≤ n) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A ↔
        ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
          PrimeWavePulseFrequencyBridge.scaledFreqPulse q n = 0
  ```

---

## `#058` — `FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform`
- **Stub:** [PseudoFTDMWaveform.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PseudoFTDMWaveform.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room dual-band / Coarse-9 pseudo-waveform paired with `PseudoLucasLimiters`.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.PseudoRSCBridge
  public import FlickerWaveform.Evolution.PseudoLucasLimiters

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  structure PseudoFTDMSample where
    n : ℕ
    rankA : ℕ
    rankB : ℕ
    pseudoSpecies : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9
  ```
- **Exported Theorems:**
  ```lean
  theorem pseudoFTDMSample_chain2_bounded_by_lucasCap {lo hi : ℕ} (hlo : 2 ≤ lo) :
      ((Finset.Icc lo hi).filter
        (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)).card ≤
      FlickerWaveform.Evolution.PseudoLucasLimiters.pseudoSquareIntervalCap lo hi
  ```

---

## `#059` — `FTDM_Orthogonal_WaveModulator.FTDMWaveform`
- **Stub:** [FTDMWaveform.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/FTDMWaveform.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room master FTDM waveform welding `ExactFTDMWaveform` and `PseudoFTDMWaveform` (`Step141` Stage 4 Dual-Band 4-Way Spectral Balance).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
  public import FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Master FTDMDeconstruction (`M_E` / Window Spectral-Species Ledger):**
      Separates any localized window `W : Finset ℕ` into Exact `P_A` primes, Chain-2 `PS_SQ` PseudoSquares,
      Chain-3 `C` absorbers, and LPF-disjoint composite `chiLPF` channels. -/
  structure FTDMWindowDeconstruction (W : Finset ℕ) where
    primesPA : Finset ℕ
    chain2PseudoSq : Finset ℕ
    otherComposites : Finset ℕ
    units : Finset ℕ
  ```
- **Exported Theorems:**
  ```lean
  theorem ftdmWindowDeconstruction_exact_partition (W : Finset ℕ) (h_pos : ∀ n ∈ W, 1 ≤ n) :
      ∃ D : FTDMWindowDeconstruction W,
        D.units.card + D.primesPA.card + D.chain2PseudoSq.card + D.otherComposites.card = W.card ∧
        D.primesPA = W.filter Nat.Prime
  ```

---

## `#060` — `FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler`
- **Stub:** [PrimePulseWaveSampler.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimePulseWaveSampler.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Sequential channel power-up sampler (`W_0 → W_1 → ... → W_s`, activating one prime channel `q` at a time from unit `1`) modeled on `WaveCaterpillar` (`TP-CC.pdf` pp. 11–13) + `FTDMWaveform`.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.FTDMWaveform
  public import PrimePulseGenerator.PrimePulseGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Partial-channel pulse survivor state over an arbitrary finite active prime channel list `channels : List ℕ`. -/
  def partialChannelSurvivor (channels : List ℕ) (n : ℕ) : Bool :=
    channels.all (fun q => decide (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (n - 1) 1 = 0))
  ```
- **Exported Theorems:**
  ```lean
  theorem partialChannelSurvivor_antitone_append (c₁ c₂ : List ℕ) (n : ℕ) :
      partialChannelSurvivor (c₁ ++ c₂) n = true → partialChannelSurvivor c₁ n = true
  theorem partialChannelSurvivor_sound_for_primes {channels : List ℕ} {p : ℕ}
      (hp : Nat.Prime p) (h_lt : ∀ q ∈ channels, q < p) :
      partialChannelSurvivor channels p = true
  ```

---

## `#061` — `FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope`
- **Stub:** [PrimeEX_oscilloscope.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimeEX_oscilloscope.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room PrimeEX multi-trace depth oscilloscope inspecting `(linExp, sqExp, cbExp)` traces across a localized coordinate stretch `[lo, hi]`.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler
  public import ExactSpecies.PrimeEX.RehydratingPrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Per-coordinate PrimeEX oscilloscope trace `(n, R_trace, S_trace, C_trace)` over active channel support `P`. -/
  def oscilloscopeTraceAt (P : Finset ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
    (∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p),
     ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p),
     ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))
  ```
- **Exported Theorems:**
  ```lean
  theorem oscilloscopeTraceAt_dvd_n {P : Finset ℕ} {n : ℕ}
      (hn : 1 ≤ n) (hP : ∀ p ∈ P, Nat.Prime p) :
      let (R_t, S_t, C_t) := oscilloscopeTraceAt P n
      (R_t * S_t ^ 2 * C_t ^ 3) ∣ n
  theorem oscilloscopeTraceAt_complete_eq_n {n : ℕ} (hn : 1 ≤ n) :
      let (R_t, S_t, C_t) := oscilloscopeTraceAt (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n) n
      R_t * S_t ^ 2 * C_t ^ 3 = n
  ```

---

## `#062` — `FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster`
- **Stub:** [PrimeLike_Raster.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimeLike_Raster.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room 2D `(t_wave, mod12Rail)` raster of exact primes (`P_A`) partitioned across the 4 mod-12 unit rails `{1, 5, 7, 11}`.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope
  public import ExactSpecies.FourRailPrimeSpecies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- 2D mod-12 wave raster cell `(t_wave, rail)` extracting primes `12 * t_wave + r` for `t_wave ∈ [t_0, t_0 + J)`. -/
  noncomputable def primeMod12RasterSlice
      (rail : ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail) (t_0 J : ℕ) : Finset ℕ
  ```
- **Exported Theorems:**
  ```lean
  theorem primeMod12Raster_four_rail_union_eq_primes_in_waves {t_0 J : ℕ} (ht : 1 ≤ t_0) :
      primeMod12RasterSlice .R1 t_0 J ∪ primeMod12RasterSlice .R5 t_0 J ∪
      primeMod12RasterSlice .R7 t_0 J ∪ primeMod12RasterSlice .R11 t_0 J =
        (Finset.Ico (12 * t_0) (12 * (t_0 + J))).filter Nat.Prime
  ```

---

## `#063` — `FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster`
- **Stub:** [PseudoPrimeLike_Raster.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PseudoPrimeLike_Raster.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room 2D mod-12 / mod-24 raster of Chain-2 PseudoSquares (`PS_SQ`) and higher `W_s`-rough pseudo-primes, proving **mod-12 rail-`1` confinement** (`S^2 % 12 = 1` for all `gcd(S, 6) = 1`, leaving rails `5, 7, 11` 100% immune to Chain-2 PseudoSquares!).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope
  public import FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- 2D mod-12 wave raster of Chain-2 PseudoSquares (`PS_SQ`) on residue `r < 12` across `t ∈ [t_0, t_0 + J)`. -/
  noncomputable def pseudoSquareMod12RasterSlice (r t_0 J : ℕ) : Finset ℕ :=
    ((Finset.Ico t_0 (t_0 + J)).image (fun t => 12 * t + r)).filter
      (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)
  ```
- **Exported Theorems:**
  ```lean
  theorem rough_chain2_pseudoSquare_confined_to_rail_one {n : ℕ}
      (h_cop : Nat.Coprime n 6)
      (h_psq : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) :
      n % 12 = 1 ∧ n % 24 = 1
  theorem pseudoSquareMod12Raster_empty_on_rails_5_7_11 (t_0 J : ℕ) :
      pseudoSquareMod12RasterSlice 5 t_0 J = ∅ ∧
      pseudoSquareMod12RasterSlice 7 t_0 J = ∅ ∧
      pseudoSquareMod12RasterSlice 11 t_0 J = ∅
  ```

---

## `#064` — `FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet`
- **Stub:** [FTDMPulseLocalSet.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room Stage 5 terminal gateway bundling localized FTDM survivors, LPF-orthogonal composite channels, and mod-12 rail-separated Prime / PseudoPrime rasters for Stages 6, 8, and 9.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster
  public import FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Stage 5 Terminal Gateway (`FTDMLocalWindowSet`):**
      Packages a physical interval `[lo, hi]` (`2 ≤ lo ≤ hi`) with its √`hi` active prime channel set,
      its exact `UnifiedPrimeCarrier` survivor Finset, its LPF-disjoint composite channel fibers,
      and its `FTDMWindowDeconstruction`. -/
  structure FTDMLocalWindowSet (lo hi : ℕ) where
    activeChannels : Finset ℕ
    primeSet : Finset ℕ
    compositeSet : Finset ℕ
    h_disj : Disjoint primeSet compositeSet
    h_union : primeSet ∪ compositeSet = Finset.Icc lo hi
  ```
- **Exported Theorems:**
  ```lean
  theorem mkFTDMLocalWindowSet {lo hi : ℕ} (hlo : 2 ≤ lo) :
      ∃ L : FTDMLocalWindowSet lo hi,
        L.activeChannels = (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter Nat.Prime ∧
        L.primeSet = (Finset.Icc lo hi).filter
          (fun n => n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ∧
        L.compositeSet.card =
          ∑ q ∈ L.activeChannels, ((Finset.Icc lo hi).filter (fun n => q < n ∧ n.minFac = q)).card
  ```
