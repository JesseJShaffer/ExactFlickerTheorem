# Stage 5 Specsheet — `FTDM_Orthogonal_WaveModulator/` (`16` Modules: `#049`–`#064`)

- **Folder:** [FTDM_Orthogonal_WaveModulator/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator) (`12` root modules + `4` in `Experimental/`)
- **Authoritative Sources:**
  - [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) (pp. 2, 9, 11–12, 27–33)
  - [5UP_ExactSpecies_Flicker_RSC_Formulations_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_ExactSpecies_Flicker_RSC_Formulations_2026-11-09_v1.md) (`F7`–`F13`: Orthogonal Depth Bands & Localized Gram Matrix)
  - [README_5UP_RecordGap_BurauPrefixTensor_v4.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/README_5UP_RecordGap_BurauPrefixTensor_v4.md) (§§3–5: 4-Axis `MajorPrefixCosetTensor`, $B_t \otimes I_3$, and Odd-Interior Run $\mathcal{Z}_I(w)$)
  - [5UP_Fibonacci_ExactSignature_TDM_Burau_Goldbach_Lean_Expansion_2026-10-27_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Fibonacci_ExactSignature_TDM_Burau_Goldbach_Lean_Expansion_2026-10-27_v1.md) (§9: TDM Shear Operator $T_m(z)$ & Labelled Burau Event Geometry)
  - [BurauMultiStrandBraidAndEnergy_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/BurauMultiStrandBraidAndEnergy_v1.lean), [Step141](file:///home/nothideokuze/NewMagik/ES_Zeros/Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean), [Step229](file:///home/nothideokuze/NewMagik/ES_Zeros/Step229_ExactFlickerOrthogonalBurau_v1.lean), [Step231](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean), [Step232](file:///home/nothideokuze/NewMagik/ES_Zeros/Step232_ExactFlickerGapAndFibonacciSeries_v1.lean)
- **Stage Role (Receiving Stage 3 `ExactSpecies/` + Stage 4 `FlickerWaveform/`):**
  1. **Orthogonal Depth-Band Frequency Multiplexing & Localized Gram Matrix (`#049`, `#051`):** Extends `Step141`'s integer comb to $\mathcal{H}_{p,e} = p D_{p,e} - D_{p,e-1}$ (`F7`), proves exact threshold reconstruction (`F9`), complete-frame Gram orthogonality (`F8`), **localized clipped affine Gram diagonal (`F11`) & incomplete-frame cross-band interference (`F12`, `IdeasConvoContinued.pdf` p. 9)**, and distinct-prime localized cross-terms (`F13`).
  2. **Multi-Strand Reduced Burau Braid Action, Timing State & Labelled Gap Transport (`#049`, `#050`, `#052`):** Formalizes `burauHead3`, `burauAt`, `burauBraidWord` (span conservation, $t = 1$ involution, Yang–Baxter, far commutativity), crossing dissipation `localBurauEnergyDelta` vs. strike coalescence `localCoalesceEnergyGain`, derivative bridge $\mathcal{G}''(1) + \mathcal{G}'(1) = \sum \Delta_i^2$, 3-channel Kronecker operator $B_t \otimes I_3$, `TDMBurauState` quotient/phase carry chains (`tdmCarry_chain`, `reflectedShift_tdmCarry`), and `PhysicalGapLabel` / `directedGapPairs` / `markedInteriorGapPolynomial` so identically-spaced prime vs. composite runs are never conflated.
  3. **2D/3D TDM-FDM Comb Multiplexor, Band-to-RSC Decoder & Localized FTDM Waveform (`#053`–`#064`):** `chiLPF` zero-crosstalk, `wOrth` comb & gated `depthBand_eq_gated_wOrth`, localized Parseval QR tail parabola $q r_{\mathrm{tail}}(q - r_{\mathrm{tail}})$, exact `bandDecodedIndexedRSC` & species-gap recovery (`Step229`), `Experimental/` sampler / PrimeEX oscilloscope / mod-12 rasters, and `FTDMPulseLocalSet`.
- **Quarantine Summary:** `16 / 16` Main Discrete Backbone (`quarantined_rc: false`; all spectral comb weights, Gram matrices, and Parseval identities are exact integer/rational `ℤ`/`ℚ` identities with **`0` `ℝ`/`ℂ` imports**).

---

## `#049` — `FTDM_Orthogonal_WaveModulator.BurauGapRepresentation`
- **Live Module:** [BurauGapRepresentation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step229_ExactFlickerOrthogonalBurau_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step229_ExactFlickerOrthogonalBurau_v1.lean) (Tier 1, **`0` `omega`** across all `579` lines!) + [BurauMultiStrandBraidAndEnergy_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/BurauMultiStrandBraidAndEnergy_v1.lean) (scrub `3` trivial `omega`s on list lengths) + [Step231](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) (`physicalStepPolynomial_derivatives_eq_energy`, `reflectedShift_tdmCarry`) + `IdeasConvoContinued.pdf` p. 9 (`F7`–`F12`).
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
- **Exported Definitions & Types (`F7`–`F12`, Multi-Strand Burau Braid, Energy & TDM Timing State):**
  ```lean
  /-- Signed integer threshold pulse `D_{p,e}(x) ∈ {0, 1}` (`1` iff `p^e ∣ x`). -/
  def depthPulse (p e : ℕ) (x : ℤ) : ℤ :=
    if (p : ℤ) ^ e ∣ x then 1 else 0

  /-- Orthogonal exponent-depth band `B_{p,k}(x) = p * D_{p,k+1}(x) - D_{p,k}(x) = H_{p, k+1}(x)` (`F7`, `Step229`). -/
  def depthBand (p k : ℕ) (x : ℤ) : ℤ :=
    (p : ℤ) * depthPulse p (k + 1) x - depthPulse p k x

  /-- Integral pulse reconstruction numerator `1 + ∑_{k < e} p^k * B_{p,k}(x) = p^e * D_{p,e}(x)` (`F9`). -/
  def reconstructedPulseNumerator (p e : ℕ) (x : ℤ) : ℤ :=
    1 + ∑ k ∈ Finset.range e, (p : ℤ) ^ k * depthBand p k x

  /-- **TDM Quotient/Phase Timing State `(zExp := n / m, phase := n % m)` & Carry Step (`Step183`, `Step229`, `Gear` §6):** -/
  structure TDMBurauState where
    zExp : ℕ
    phase : ℕ
    deriving DecidableEq, Repr

  def readTDMBurauState (m n : ℕ) : TDMBurauState :=
    { zExp := n / m, phase := n % m }

  def stepTDMBurauState (m h : ℕ) (st : TDMBurauState) : TDMBurauState :=
    { zExp := st.zExp + (st.phase + h) / m, phase := (st.phase + h) % m }

  /-- **List-Level Reduced Burau Operator `B_t = [[1,1,0],[0,-t,0],[0,t,1]]` (`BurauMultiStrandBraidAndEnergy_v1`):**
      `(d₁, d₂, d₃) ↦ (d₁ + d₂, -t * d₂, t * d₂ + d₃)` preserving `d₁ + d₂ + d₃`. -/
  def burauHead3 {R : Type*} [CommRing R] (t : R) : List R → List R
    | d₁ :: d₂ :: d₃ :: rest => (d₁ + d₂) :: (-t * d₂) :: (t * d₂ + d₃) :: rest
    | ds => ds

  def burauAt {R : Type*} [CommRing R] (t : R) : ℕ → List R → List R
    | 0, ds => burauHead3 t ds
    | _ + 1, [] => []
    | k + 1, d :: rest => d :: burauAt t k rest

  def burauBraidWord {R : Type*} [CommRing R] (t : R) (word : List ℕ) (ds : List R) : List R :=
    word.foldl (fun acc k => burauAt t k acc) ds

  /-- **Quadratic Gap Energy, Crossing Dissipation & Strike Coalescence (`BurauMultiStrandBraidAndEnergy_v1`):** -/
  def listQuadraticEnergy {R : Type*} [CommRing R] (ds : List R) : R :=
    (ds.map (fun d => d ^ 2)).sum

  def localBurauEnergyDelta {R : Type*} [CommRing R] : ℕ → List R → R
    | 0, d₁ :: d₂ :: d₃ :: _ => 2 * d₂ * (d₁ + d₂ + d₃)
    | 0, _ => 0
    | _ + 1, [] => 0
    | k + 1, _ :: rest => localBurauEnergyDelta k rest

  def braidWordEnergyDelta {R : Type*} [CommRing R] : List ℕ → List R → R
    | [], _ => 0
    | k :: ks, ds => localBurauEnergyDelta k ds + braidWordEnergyDelta ks (burauAt (1 : R) k ds)

  def coalesceAt {R : Type*} [Add R] : ℕ → List R → List R
    | 0, d₁ :: d₂ :: rest => (d₁ + d₂) :: rest
    | 0, ds => ds
    | _ + 1, [] => []
    | k + 1, d :: rest => d :: coalesceAt k rest

  def localCoalesceEnergyGain {R : Type*} [CommRing R] : ℕ → List R → R
    | 0, d₁ :: d₂ :: _ => 2 * d₁ * d₂
    | 0, _ => 0
    | _ + 1, [] => 0
    | k + 1, _ :: rest => localCoalesceEnergyGain k rest

  /-- **`P_n+1` Part II Version 14 (`Step22` & `Step24` Part 1): Primorial-Burau Gap Replication, Coalescence Schedule & Cyclic Boundary Wrap-Around:** -/
  def repeatStepList {R : Type*} : ℕ → List R → List R
    | 0, _ => []
    | q + 1, ds => ds ++ repeatStepList q ds

  def coalesceSchedule {R : Type*} [Add R] (indices : List ℕ) (ds : List R) : List R :=
    indices.foldl (fun acc k => coalesceAt k acc) ds

  def coalesceScheduleEnergyGain {R : Type*} [CommRing R] : List ℕ → List R → R
    | [], _ => 0
    | k :: ks, ds => localCoalesceEnergyGain k ds + coalesceScheduleEnergyGain ks (coalesceAt k ds)

  def coalesceCyclicHead {R : Type*} [Add R] : List R → List R
    | d₀ :: d_last :: rest => (d₀ + d_last) :: rest
    | ds => ds

  def primorialBurauStage {R : Type*} [CommRing R]
      (t : R) (q : ℕ) (braidWord strikeIndices : List ℕ) (ds : List R) : List R :=
    coalesceSchedule strikeIndices (burauBraidWord t braidWord (repeatStepList q ds))

  structure PrimorialStageSpec where
    q : ℕ
    braidWord : List ℕ
    strikeIndices : List ℕ

  def runPrimorialTower {R : Type*} [CommRing R] (t : R) : List PrimorialStageSpec → List R → List R
    | [], ds => ds
    | s :: rest, ds => runPrimorialTower t rest (primorialBurauStage t s.q s.braidWord s.strikeIndices ds)

  /-- Clock-selected vs. TDM-phase-selected exact-depth Flicker positions & open-gap signatures (`Step229` lines 478–500). -/
  def tdmExactFlickerPositions (A p e a lo hi : ℕ) : Finset ℕ :=
    ((Finset.Icc lo hi).filter (fun t =>
      (readTDMBurauState (p ^ e) (A * t + a)).phase = 0 ∧
      (readTDMBurauState (p ^ (e + 1)) (A * t + a)).phase ≠ 0)).image (fun t => A * t + a)
  ```
- **Exported Theorems (`F8`–`F12`, Braid Relations, `P_n+1` Tower Gap/Energy Laws & TDM Carry Chains):**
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
  /-- **`F11` & `F12` (`IdeasConvoContinued.pdf` p. 2 & p. 9 — Localized Clipped Affine Gram Diagonal & Cross-Term):**
      For `k < l`, `∑_{t ∈ [t_0, t_0+J)} B_{p,k}(At+u) B_{p,l}(At+u) = (p - 1)(p C_{p^{l+1}} - C_{p^l})`,
      explicitly retaining incomplete-frame leakage when `p^{l+1} ∤ A * J`! -/
  theorem f11_f12_localized_affine_depthBand_gram {p : ℕ} (hp : 0 < p)
      (A t_0 J : ℕ) (u : ℤ) {k l : ℕ} (hkl : k < l) :
      (∑ t ∈ Finset.Ico t_0 (t_0 + J), depthBand p k ((A : ℤ) * (t : ℤ) + u) ^ 2) =
        (p : ℤ) * ((p : ℤ) - 2) *
          (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ (k + 1)) t_0 J u : ℤ) +
          (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ k) t_0 J u : ℤ) ∧
      (∑ t ∈ Finset.Ico t_0 (t_0 + J),
        depthBand p k ((A : ℤ) * (t : ℤ) + u) * depthBand p l ((A : ℤ) * (t : ℤ) + u)) =
        ((p : ℤ) - 1) *
          ((p : ℤ) * (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ (l + 1)) t_0 J u : ℤ) -
            (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ l) t_0 J u : ℤ))
  /-- **Multi-Strand Burau Braid Conservation, Involution, Yang–Baxter & Far Commutativity:** -/
  theorem burauBraidWord_length_and_span_invariant {R : Type*} [CommRing R]
      (t : R) (word : List ℕ) (ds : List R) :
      (burauBraidWord t word ds).length = ds.length ∧
      (burauBraidWord t word ds).sum = ds.sum
  theorem burauAt_involution_yang_baxter_and_far_comm {R : Type*} [CommRing R]
      (t : R) (k m : ℕ) (ds : List R) :
      burauAt (1 : R) k (burauAt (1 : R) k ds) = ds ∧
      burauAt t k (burauAt t (k + (m + 2)) ds) = burauAt t (k + (m + 2)) (burauAt t k ds) ∧
      (k + 4 ≤ ds.length →
        burauAt t k (burauAt t (k + 1) (burauAt t k ds)) =
          burauAt t (k + 1) (burauAt t k (burauAt t (k + 1) ds)))
  /-- **Quadratic Energy Crossing Law, Coalescence Gain & Polynomial Derivative Bridge (`Step231`):** -/
  theorem burau_energy_crossing_coalescence_and_derivative_bridge
      (word : List ℕ) (k : ℕ) (ds : List ℤ) (xs : List ℕ) :
      listQuadraticEnergy (burauBraidWord (1 : ℤ) word ds) =
        listQuadraticEnergy ds + braidWordEnergyDelta word ds ∧
      listQuadraticEnergy (coalesceAt k ds) =
        listQuadraticEnergy ds + localCoalesceEnergyGain k ds ∧
      listQuadraticEnergy ((ExactSpecies.ExactSpecies_canonicalDefinitions.adjacentStepList xs).map (fun d => (d : ℤ))) =
        (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG xs).derivative.derivative.eval 1 +
        (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG xs).derivative.eval 1
  /-- **`P_n+1` Part II Version 14 (`Step22` & `Step24` Part 1): Unbounded `W_n → P_{n+1} * W_n` Primorial-Burau Span & Energy Laws:**
      1. `primorialBurauStage` scales span by `q` (`q * W_n = W_{n+1}`) and shifts `t = 1` quadratic energy by `braidWordEnergyDelta + coalesceScheduleEnergyGain`,
      2. `coalesceCyclicHead` conserves span and adds `+ 2 * d₀ * d_last` at wrap-around boundary strikes,
      3. `runPrimorialTower` multiplies span by `∏ s.q` to arbitrary tower depth, and
      4. Every step `d ∈ ds` (`ds : List ℤ`) satisfies `d ^ 2 ≤ listQuadraticEnergy ds`! -/
  theorem primorialBurauStage_tower_and_cyclic_energy_laws
      (t : ℤ) (q : ℕ) (braidWord strikeIndices : List ℕ)
      (stages : List PrimorialStageSpec) (d₀ d_last d : ℤ) (ds rest : List ℤ) :
      (primorialBurauStage t q braidWord strikeIndices ds).sum = (q : ℤ) * ds.sum ∧
      listQuadraticEnergy (primorialBurauStage 1 q braidWord strikeIndices ds) =
        (q : ℤ) * listQuadraticEnergy ds +
        braidWordEnergyDelta braidWord (repeatStepList q ds) +
        coalesceScheduleEnergyGain strikeIndices (burauBraidWord 1 braidWord (repeatStepList q ds)) ∧
      (coalesceCyclicHead (d₀ :: d_last :: rest)).sum = (d₀ :: d_last :: rest).sum ∧
      listQuadraticEnergy (coalesceCyclicHead (d₀ :: d_last :: rest)) =
        listQuadraticEnergy (d₀ :: d_last :: rest) + 2 * d₀ * d_last ∧
      (runPrimorialTower t stages ds).sum = (stages.map (fun s => (s.q : ℤ))).prod * ds.sum ∧
      (d ∈ ds → d ^ 2 ≤ listQuadraticEnergy ds)
  /-- **TDM Carry Chain & Fibonacci Shell Offset Transport (`Step229.tdmCarry_chain` & `Step231.reflectedShift_tdmCarry`):** -/
  theorem tdmCarry_chain_and_fibShell_shift {m F s a x : ℕ} (hm : 0 < m) (ha : a ≤ 2 * F) (steps : List ℕ) :
      steps.foldl (fun st h => stepTDMBurauState m h st) (readTDMBurauState m x) =
        readTDMBurauState m (x + steps.sum) ∧
      stepTDMBurauState m (2 * s) (readTDMBurauState m (2 * F - a)) =
        readTDMBurauState m (2 * (F + s) - a)
  ```

---

## `#050` — `FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation`
- **Live Module:** [BurauPseudoGapRepresentation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/BurauPseudoGapRepresentation.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Folded Dual-Band / Triadic (`Band1_PA`, `Band2_SQA`, `Band3_CA`) Burau projection + **3-Channel Kronecker Operator $B_t \otimes I_3$** (`README_5UP_RecordGap_BurauPrefixTensor_v4` §4) + **Labelled Gap Event Transport, `directedGapPairs` & `markedInteriorGapPolynomial`** ([Step232](file:///home/nothideokuze/NewMagik/ES_Zeros/Step232_ExactFlickerGapAndFibonacciSeries_v1.lean) & `2026-10-27` §9.C).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation

  @[expose] public section
  ```
- **Exported Definitions & Types (`B_t ⊗ I_3`, `PhysicalGapLabel`, `directedGapPairs` & `markedInteriorGapPolynomial`):**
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

  /-- **3-Channel Kronecker Burau Action `B_t ⊗ I_3` (`BurauPrefixTensor_v4` §4):**
      Acts simultaneously by direct structural recursion on `(Band1_PA, Band2_SQA, Band3_CA)` 3-channel step vectors `List (R × R × R)`. -/
  def burauHead3Channel3 {R : Type*} [CommRing R] (t : R) : List (R × R × R) → List (R × R × R)
    | (a₁, b₁, c₁) :: (a₂, b₂, c₂) :: (a₃, b₃, c₃) :: rest =>
      (a₁ + a₂, b₁ + b₂, c₁ + c₂) :: (-t * a₂, -t * b₂, -t * c₂) ::
        (t * a₂ + a₃, t * b₂ + b₃, t * c₂ + c₃) :: rest
    | ds => ds

  def burauAtChannel3 {R : Type*} [CommRing R] (t : R) : ℕ → List (R × R × R) → List (R × R × R)
    | 0, ds => burauHead3Channel3 t ds
    | _ + 1, [] => []
    | k + 1, d :: rest => d :: burauAtChannel3 t k rest

  /-- **Complete Physical Gap Event Label (`Step232.PhysicalGapLabel` & `2026-10-27` §9.C):**
      Retains `(indexedRSC5, species14, pseudoRankA, pseudoRankB, lpf, gpf)` at every coordinate so identically-spaced
      prime vs. composite configurations (`(3,5,7,11)` vs. `(91,93,95,99)`) never collide! -/
  structure PhysicalGapLabel where
    indexed : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
    species14 : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
    sourceRankA : ℕ
    squareRankB : ℕ
    lpf : ℕ
    gpf : ℕ
    deriving DecidableEq, Repr

  def physicalGapLabelOf (n : ℕ) : PhysicalGapLabel :=
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    { indexed := I
      species14 := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
      sourceRankA := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I
      squareRankB := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I
      lpf := Topologies.Domains.PvenDomains.unitYV4 n
      gpf := FlickerWaveform.ExactFlicker.gpfMaxPrime n }

  /-- **Directed First-Target Gap Pairs & Interior-Species Marked Gap Polynomial (`Step232` lines 22–176):** -/
  def directedGapPairs (source destination : Finset ℕ) : Finset (ℕ × ℕ) :=
    (source ×ˢ destination).filter (fun ij =>
      ij.1 < ij.2 ∧ Disjoint (Finset.Ioo ij.1 ij.2) destination)

  noncomputable def interiorGapDegrees {Species : Type*} [DecidableEq Species]
      (label : ℕ → Species) (base step i j : ℕ) : Option Species →₀ ℕ :=
    Finsupp.single none (step * (j - i)) +
      ∑ k ∈ Finset.Ioo i j, Finsupp.single (some (label (base + step * k))) 1

  noncomputable def markedInteriorGapPolynomial {Species : Type*} [DecidableEq Species]
      (G : Finset ℕ) (label : ℕ → Species) (base step : ℕ) : MvPolynomial (Option Species) ℕ :=
    ∑ ij ∈ directedGapPairs G G,
      MvPolynomial.monomial (interiorGapDegrees label base step ij.1 ij.2) 1

  /-- Odd-prime interior composite-run generator `Z_I(w) = ∑ w^{(q - p)/2 - 1}` (`Step232.oddCompositeRunPolynomial` & `BurauPrefixTensor_v4` §5). -/
  def oddPrimeIndices (lo hi : ℕ) : Finset ℕ :=
    (Finset.Icc lo hi).filter (fun k => Nat.Prime (1 + 2 * k))

  noncomputable def oddCompositeRunPolynomial (lo hi : ℕ) : Polynomial ℚ :=
    ∑ ij ∈ directedGapPairs (oddPrimeIndices lo hi) (oddPrimeIndices lo hi),
      (Polynomial.X : Polynomial ℚ) ^ ((Finset.Ioo ij.1 ij.2).card)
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
  theorem burauAtChannel3_projections_eq_burauAt {R : Type*} [CommRing R]
      (t : R) (k : ℕ) (ds : List (R × R × R)) :
      (burauAtChannel3 t k ds).map (·.1) = BurauGapRepresentation.burauAt t k (ds.map (·.1)) ∧
      (burauAtChannel3 t k ds).map (·.2.1) = BurauGapRepresentation.burauAt t k (ds.map (·.2.1)) ∧
      (burauAtChannel3 t k ds).map (·.2.2) = BurauGapRepresentation.burauAt t k (ds.map (·.2.2))
  theorem burauAtChannel3_yang_baxter {R : Type*} [CommRing R]
      (t : R) (k : ℕ) (ds : List (R × R × R)) (hk : k + 4 ≤ ds.length) :
      burauAtChannel3 t k (burauAtChannel3 t (k + 1) (burauAtChannel3 t k ds)) =
        burauAtChannel3 t (k + 1) (burauAtChannel3 t k (burauAtChannel3 t (k + 1) ds))
  theorem markedInteriorGapPolynomial_coeff {Species : Type*} [DecidableEq Species]
      (G : Finset ℕ) (label : ℕ → Species) (base step : ℕ) (degree : Option Species →₀ ℕ) :
      (markedInteriorGapPolynomial G label base step).coeff degree =
        ((directedGapPairs G G).filter
          (fun ij => interiorGapDegrees label base step ij.1 ij.2 = degree)).card
  theorem interiorGapDegrees_speciesCount {Species : Type*} [DecidableEq Species]
      (label : ℕ → Species) (base step i j : ℕ) (s : Species) :
      interiorGapDegrees label base step i j (some s) =
        ((Finset.Ioo i j).filter (fun k => label (base + step * k) = s)).card
  /-- `2026-10-27` §9.C Non-Conflation Witness: `[3, 5, 7, 11]` and `[91, 93, 95, 99]` share open gaps `[1, 1, 3]`,
      but `physicalGapLabelOf` separates them on every element! -/
  theorem same_gap_different_species_nonconflation :
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactGapSignatureList [3, 5, 7, 11] =
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactGapSignatureList [91, 93, 95, 99] ∧
      (physicalGapLabelOf 3).species14 ≠ (physicalGapLabelOf 91).species14
  /-- `Step232.oddPrimeGapPolynomial_eq_compositeRuns`: Physical odd-prime gap polynomial equals `y^2 * Z_I(y^2)`! -/
  theorem oddPrimeGap_eq_X_sq_mul_compositeRun_comp_sq (lo hi : ℕ) :
      (∑ ij ∈ directedGapPairs (oddPrimeIndices lo hi) (oddPrimeIndices lo hi),
        (Polynomial.X : Polynomial ℚ) ^ (2 * (ij.2 - ij.1))) =
        (Polynomial.X : Polynomial ℚ) ^ 2 *
          (oddCompositeRunPolynomial lo hi).comp ((Polynomial.X : Polynomial ℚ) ^ 2)
  ```

---

## `#051` — `FTDM_Orthogonal_WaveModulator.CosetTensorBridge`
- **Live Module:** [CosetTensorBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/CosetTensorBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Multi-source commuting tensor orthogonality (`Step229`), **Distinct-Prime Localized Cross-Term (`F13` from `5UP_ExactSpecies_Flicker_RSC_Formulations` §5)**, and **4-Axis Sparse `MajorPrefixCosetTensor` ($\mathcal{T}_{j,i,q,e} = [q^e \mid n_i]$, `BurauPrefixTensor_v4` §§3, 8)**.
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
- **Exported Definitions & Types (`MajorPrefixCosetTensor` & `F13`):**
  ```lean
  /-- Commuting multi-strand Burau tensor evaluation `∏_{p ∈ S} B_{p, k_p}(x)` over finite prime support `S`. -/
  def multiStrandBurauTensor (S : Finset ℕ) (kOf : ℕ → ℕ) (x : ℤ) : ℤ :=
    ∏ p ∈ S, BurauGapRepresentation.depthBand p (kOf p) x

  /-- **4-Axis Sparse `MajorPrefixCosetTensor` Entry `T_{j, r, q, e} = [q^e ∣ j * A + r]` (`BurauPrefixTensor_v4` §§3, 8):**
      Kept explicitly distinct from the linear Burau operator; nested across `e` (`T_{j,r,q,e+1} ≤ T_{j,r,q,e}`) with
      universal segment return period `P_{q,e}(A) = clockPeriod A (q ^ e) = q^e / gcd(A, q^e)`! -/
  def prefixCosetOccupancyTensor (A j r q e : ℕ) : ℕ :=
    if q ^ e ∣ (j * A + r) then 1 else 0
  ```
- **Exported Theorems (`F13` Distinct-Prime Localized Gram & Tensor Return Period):**
  ```lean
  theorem distinct_prime_depthBand_complete_orthogonal {p q a b : ℕ}
      (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
      (∑ n ∈ Finset.range (p ^ (a + 1) * q ^ (b + 1)),
        BurauGapRepresentation.depthBand p a (n : ℤ) *
        BurauGapRepresentation.depthBand q b (n : ℤ)) = 0
  /-- **`F13` (`5UP_ExactSpecies_Flicker_RSC_Formulations` §5 — Distinct-Prime Localized Window Cross-Term):**
      `∑_{t ∈ [t_0, t_0+J)} H_{p,e}(At+u) H_{q,f}(At+u) = p*q*C_{p^e q^f} - p*C_{p^e q^{f-1}} - q*C_{p^{e-1} q^f} + C_{p^{e-1} q^{f-1}}`! -/
  theorem f13_distinct_prime_localized_depthBand_cross {p q : ℕ}
      (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
      (A t_0 J k l : ℕ) (u : ℤ) :
      let C := fun m => (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A m t_0 J u : ℤ)
      (∑ t ∈ Finset.Ico t_0 (t_0 + J),
        BurauGapRepresentation.depthBand p k ((A : ℤ) * (t : ℤ) + u) *
        BurauGapRepresentation.depthBand q l ((A : ℤ) * (t : ℤ) + u)) =
        (p : ℤ) * (q : ℤ) * C (p ^ (k + 1) * q ^ (l + 1)) -
        (p : ℤ) * C (p ^ (k + 1) * q ^ l) -
        (q : ℤ) * C (p ^ k * q ^ (l + 1)) +
        C (p ^ k * q ^ l)
  /-- Universal phase-return period `P_{q,e}(A)` and nested depth monotonicity of `prefixCosetOccupancyTensor`. -/
  theorem prefixCosetOccupancyTensor_nested_and_periodic (A j r q e : ℕ) (hq : 1 ≤ q) :
      let P_ret := FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A (q ^ e)
      prefixCosetOccupancyTensor A j r q (e + 1) ≤ prefixCosetOccupancyTensor A j r q e ∧
      prefixCosetOccupancyTensor A (j + P_ret) r q e = prefixCosetOccupancyTensor A j r q e
  theorem origin_collimation_vs_decollimated_scale_bound
      {W_s : ℕ} (S : Finset ℕ) (hW : 1 ≤ W_s)
      (h_primes : ∀ q ∈ S, Nat.Prime q ∧ ¬ (q ∣ W_s)) :
      W_s * (∏ q ∈ S, q) ≥ W_s
  ```

---

## `#052` — `FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor`
- **Live Module:** [TimeDivisionGapMultiplexor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/TimeDivisionGapMultiplexor.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Bilateral forward/reflected `TDMTimeSlot` (`Step141` & `Step229.burauDepthTimeSlot`), pointwise `chiLPF` zero-crosstalk (`tdm_fdm_lpf_zero_crosstalk`), and left-weighted Catalan gap polynomial terminal-mass conservation ([Step232](file:///home/nothideokuze/NewMagik/ES_Zeros/Step232_ExactFlickerGapAndFibonacciSeries_v1.lean) `directedGapPolynomial_eval_one_add_terminal`).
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

  /-- 2D bilateral TDM time-slot record pairing forward `(Qf, rf)` and reflected `(Qref, rref)` at `N - X` (`Step229.burauDepthTimeSlot`, `PREF-1` quotient retention). -/
  structure TDMTimeSlot where
    q : ℕ
    X : ℕ
    N : ℕ
    Qf : ℕ
    rf : ℕ
    Qref : ℕ
    rref : ℕ
    h_forward : q * Qf + rf = X
    h_rf_lt : rf < q
    h_reflected : q * Qref + rref = N - X
    h_rref_lt : rref < q

  def mkBurauDepthTimeSlot (m M n : ℕ) (hm : 0 < m) : TDMTimeSlot :=
    { q := m, X := n, N := 2 * M
      Qf := n / m, rf := n % m
      Qref := (2 * M - n) / m, rref := (2 * M - n) % m
      h_forward := Nat.div_add_mod n m
      h_rf_lt := Nat.mod_lt n hm
      h_reflected := Nat.div_add_mod (2 * M - n) m
      h_rref_lt := Nat.mod_lt (2 * M - n) hm }

  /-- Directed physical-step gap polynomial `∑_{(i,j) ∈ directedGapPairs S T} weight(i) * y^{step * (j - i)}` (`Step232`). -/
  noncomputable def directedGapPolynomial (source destination : Finset ℕ)
      (step : ℕ) (weight : ℕ → ℚ) : Polynomial ℚ :=
    ∑ ij ∈ BurauPseudoGapRepresentation.directedGapPairs source destination,
      Polynomial.monomial (step * (ij.2 - ij.1)) (weight ij.1)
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
  /-- `Step232.directedGapPolynomial_eval_one_add_terminal`: Evaluating `directedGapPolynomial` at `y = 1`
      plus the terminal element's weight recovers the total physical weight sum `∑_{i ∈ G} weight(base + step * i)`! -/
  theorem directedGapPolynomial_eval_one_add_terminal (G : Finset ℕ) (base step : ℕ) (weight : ℕ → ℚ) :
      (directedGapPolynomial G G step (fun i => weight (base + step * i))).eval 1 +
        Option.getD (Option.map weight
          (List.getLast? ((G.sort (· ≤ ·)).map (fun i => base + step * i)))) 0 =
          ∑ i ∈ G, weight (base + step * i)
  ```

---

## `#053` — `FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor`
- **Live Module:** [OrthogonalFrequencyTDMmultiplexor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/OrthogonalFrequencyTDMmultiplexor.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean) (`wOrth`, `fdm_carrier_frame_identities`, `tdm_fdm_shear_covariance`, `localized_window_parseval_qr_tail_energy`) + [Step229](file:///home/nothideokuze/NewMagik/ES_Zeros/Step229_ExactFlickerOrthogonalBurau_v1.lean) (`depthBand_eq_gated_wOrth`).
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
  /-- `Step229.depthBand_eq_gated_wOrth`: Higher Burau depth bands are `wOrth` evaluated on the preceding TDM quotient `⌊n / p^k⌋`,
      gated by the preceding zero-phase pulse `D_{p,k}(n)`! -/
  theorem depthBand_eq_gated_wOrth {p : ℕ} (hp : 0 < p) (k n : ℕ) :
      BurauGapRepresentation.depthBand p k (n : ℤ) =
        BurauGapRepresentation.depthPulse p k (n : ℤ) *
          wOrth p (BurauGapRepresentation.readTDMBurauState (p ^ k) n).zExp 0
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
- **Live Module:** [PrimeWavePulseFrequencyBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PrimeWavePulseFrequencyBridge.lean)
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
- **Live Module:** [ExactRSCBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/ExactRSCBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step229](file:///home/nothideokuze/NewMagik/ES_Zeros/Step229_ExactFlickerOrthogonalBurau_v1.lean) & [Step230](file:///home/nothideokuze/NewMagik/ES_Zeros/Step230_ExactFlickerPhysicalClosure_v1.lean) (`bandDecodedIndexedRSC_eq_native`, `bandDecodedSpeciesRows_eq_native`, `bandDecodedSpeciesBurauGaps_eq_native`, `0` `omega`).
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

  /-- Decodes the complete `IndexedRSC5Tuple` directly from orthogonal FTDM depth bands (`Step229.bandDecodedIndexedRSC`). -/
  def bandDecodedIndexedRSC5 (n : ℕ) : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple :=
    let S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
    let k := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.linExp (bandDecodedDepth p n n)
    let j := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd (bandDecodedDepth p n n)
    let ell := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (bandDecodedDepth p n n)
    let s := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd (bandDecodedDepth p n n)
    let B := ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (bandDecodedDepth p n n)
    { k := k, j := j, j0 := j - s, ell := ell, c0 := ell - s, s := s, B := B }
  ```
- **Exported Theorems:**
  ```lean
  theorem bandDecodedDepth_eq_eDepthExec {p D n : ℕ}
      (hn : 1 ≤ n) (hp : 2 ≤ p) (hD : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ D) :
      bandDecodedDepth p D n = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  theorem ftdm_band_decoded_rsc_eq_canonical {n : ℕ} (hn : 1 ≤ n) :
      bandDecodedIndexedRSC5 n = ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n ∧
      (∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        bandDecodedDepth p n n = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
  /-- `Step229.bandDecodedSpeciesBurauGaps_eq_native`: Any species filter decoded from FTDM frequency bands
      produces the identical sorted physical `exactGapSignatureList` as native `indexedRSC5Of`! -/
  theorem bandDecodedSpeciesBurauGaps_eq_canonical {rows : Finset ℕ}
      (hPos : ∀ n ∈ rows, 1 ≤ n)
      (keep : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple → Bool) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactGapSignatureList
        ((rows.filter (fun n => keep (bandDecodedIndexedRSC5 n))).sort (· ≤ ·)) =
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactGapSignatureList
        ((rows.filter (fun n => keep (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n))).sort (· ≤ ·))
  ```

---

## `#056` — `FTDM_Orthogonal_WaveModulator.PseudoRSCBridge`
- **Live Module:** [PseudoRSCBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PseudoRSCBridge.lean)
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
  /-- Projects `(Band1_PA, Band2_SQA, Band3_CA)` channel energies at coordinate `n` directly from `#049`'s `reconstructedPulseNumerator` (`R10` DAG-safe FTDM band decoder). -/
  def ftdmBandDepthAt (p n : ℕ) : ℕ :=
    ((Finset.Icc 1 (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec n p)).filter
      (fun e => BurauGapRepresentation.reconstructedPulseNumerator p e (n : ℤ) = (p : ℤ) ^ e)).card

  def ftdmTriadicRankTriple (n : ℕ) : ℕ × ℕ × ℕ :=
    let S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
    (∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.linExp (ftdmBandDepthAt p n),
     ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (ftdmBandDepthAt p n),
     ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (ftdmBandDepthAt p n))
  ```
- **Exported Theorems:**
  ```lean
  theorem ftdmTriadicRankTriple_recovers_modelA_and_modelB {n : ℕ} (hn : 1 ≤ n) :
      let (k, B, ell) := ftdmTriadicRankTriple n
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
      (k, B, ell) = (I.k, I.B, I.ell) ∧
      k + B + 2 * ell = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I ∧
      k + ell + Topologies.Domains.NaturalNumbers.natMin 1 (B + ell) =
        ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I
  ```

---

## `#057` — `FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform`
- **Live Module:** [ExactFTDMWaveform.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/ExactFTDMWaveform.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis combining `ExactRSCBridge` and `PrimeWavePulseFrequencyBridge` into the exact 14-species FTDM waveform (`v1.5.5` Carrier Continuity Lock).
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
    deriving DecidableEq, Repr

  /-- Computable FTDM band-decoded `ExactFTDMSample A` constructor (`v1.5.5` Carrier Continuity Lock). -/
  def decodeExactFTDMSample (A : ℕ) (hA : 1 ≤ A) (n : ℕ) : ExactFTDMSample A :=
    let rsc := ExactRSCBridge.bandDecodedIndexedRSC5 n
    { n := n
      grid := Topologies.CoordinateGridTopology.toGridCoord A hA n
      rsc5 := rsc
      species := ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple rsc }
  ```
- **Exported Theorems:**
  ```lean
  theorem exactFTDMSample_prime_iff_zero_freq_pulses {A : ℕ} (_hA : 2 ≤ A) {n : ℕ} (hn : 2 ≤ n) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A ↔
        ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
          PrimeWavePulseFrequencyBridge.scaledFreqPulse q n = 0
  theorem decodeExactFTDMSample_sound {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
      let S := decodeExactFTDMSample A hA n
      Topologies.CoordinateGridTopology.ofGridCoord S.grid = n ∧
      (1 ≤ n →
        S.rsc5 = ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n ∧
        S.species = ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n) ∧
      (2 ≤ n →
        (S.species = .P_A ↔
          ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
            PrimeWavePulseFrequencyBridge.scaledFreqPulse q n = 0))
  ```

---

## `#058` — `FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform`
- **Live Module:** [PseudoFTDMWaveform.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PseudoFTDMWaveform.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room dual-band / Coarse-9 pseudo-waveform paired with `PseudoLucasLimiters` (`v1.5.5` Carrier Continuity Lock decoding purely from `PseudoRSCBridge.ftdmTriadicRankTriple` via `j = 0 ↔ B = 0`).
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
    deriving DecidableEq, Repr

  def classifyCoarse9FromTriadicTriple (k B ell : ℕ) :
      ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9

  /-- Computable FTDM band-decoded `PseudoFTDMSample` constructor (`v1.5.5` Carrier Continuity Lock). -/
  def decodePseudoFTDMSample (n : ℕ) : PseudoFTDMSample :=
    let (k, B, ell) := PseudoRSCBridge.ftdmTriadicRankTriple n
    { n := n
      rankA := k + B + 2 * ell
      rankB := k + ell + Topologies.Domains.NaturalNumbers.natMin 1 (B + ell)
      pseudoSpecies := classifyCoarse9FromTriadicTriple k B ell }
  ```
- **Exported Theorems:**
  ```lean
  theorem pseudoFTDMSample_chain2_bounded_by_lucasCap {lo hi : ℕ} (hlo : 2 ≤ lo) :
      ((Finset.Icc lo hi).filter
        (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)).card ≤
      FlickerWaveform.Evolution.PseudoLucasLimiters.pseudoSquareIntervalCap lo hi
  theorem decodePseudoFTDMSample_sound {n : ℕ} (hn : 1 ≤ n) :
      let S := decodePseudoFTDMSample n
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
      S.rankA = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I ∧
      S.rankB = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I ∧
      S.pseudoSpecies = ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n
  ```

---

## `#059` — `FTDM_Orthogonal_WaveModulator.FTDMWaveform`
- **Live Module:** [FTDMWaveform.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/FTDMWaveform.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room master FTDM waveform welding `ExactFTDMWaveform`, `PseudoFTDMWaveform`, and `#146` `NativeOmegaV4_QuarterTurnRotor` (`Step141` Stage 4 Dual-Band 4-Way Spectral Balance + `IdeasConvoContinued.pdf` pp. 29–33 4-Stage Phase-Ray & `q_shear` Exact Closure + **`Step253a` Progressive 3-Regime Lighthouse + OFM Species Bridge** from [ResearchConvoBisections.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ResearchConvoBisections.pdf) pp. 5–7, 73–74).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
  public import FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform
  public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Progressive 3-Regime Lighthouse + OFM Channel Classification (`Step253a`, `ResearchConvoBisections.pdf` pp. 5–7, 73–74):**
      Distinguishes a progressive Lighthouse `W_s` coupled to Quotient Wave Shears from a static CRT anchor:
      - `LowerLocked`: `p ∣ W_s` (`H_{p,1} = -1`, `H_{p,e} = 0` for `e ≥ 2` on `Coprime X W_s`),
      - `HardMiddlePulse`: `¬ (p ∣ W_s) ∧ p ≤ isqrtExec X_hi` (nested `p^e` phase clocks peel `p^{v_p(X)}`),
      - `UpperQuotientShear`: `isqrtExec X_hi < p` (`p = Q_shear(X)` fires `H_{p,1} = p - 1` linearly at `m = 1` or `m = X / p`). -/
  inductive OFMLighthouseRegime where
    | LowerLocked        : OFMLighthouseRegime
    | HardMiddlePulse    : OFMLighthouseRegime
    | UpperQuotientShear : OFMLighthouseRegime
    deriving DecidableEq, Repr

  def classifyOFMChannelRegime (W_s X_hi p : ℕ) : OFMLighthouseRegime :=
    if p ∣ W_s then .LowerLocked
    else if p ≤ Topologies.Domains.NaturalNumbers.isqrtExec X_hi then .HardMiddlePulse
    else .UpperQuotientShear

  /-- **Master FTDMDeconstruction (`M_E` / Window Spectral-Species Ledger):**
      Separates any localized window `W : Finset ℕ` into Exact `P_A` primes, Chain-2 `PS_SQ` PseudoSquares,
      Chain-3 `C` (`ell ≥ 1`) absorbers, LPF-residual (`ell = 0`) composites, and LPF-disjoint `lpfChannelFiber` channels. -/
  structure FTDMWindowDeconstruction (W : Finset ℕ) where
    primesPA : Finset ℕ
    chain2PseudoSq : Finset ℕ
    chain3CubeAbsorbers : Finset ℕ
    lpfResidualComposites : Finset ℕ
    otherComposites : Finset ℕ
    units : Finset ℕ
    lpfChannelFiber : ℕ → Finset ℕ
    h_units : units = W.filter (· ≤ 1)
    h_primesPA : primesPA =
      W.filter (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A)
    h_chain2PseudoSq : chain2PseudoSq =
      W.filter (fun n => 2 ≤ n ∧ ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)
    h_chain3Cube : chain3CubeAbsorbers =
      W.filter (fun n =>
        2 ≤ n ∧
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A ∧
        ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
        1 ≤ (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell)
    h_lpfResidual : lpfResidualComposites =
      W.filter (fun n =>
        2 ≤ n ∧
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A ∧
        ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
        (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell = 0)
    h_other_eq : otherComposites = chain3CubeAbsorbers ∪ lpfResidualComposites
    h_disj_chain3_res : Disjoint chain3CubeAbsorbers lpfResidualComposites
    h_lpfFiber : ∀ q, lpfChannelFiber q =
      (chain2PseudoSq ∪ otherComposites).filter (fun n => n.minFac = q)
    h_union : units ∪ ((primesPA ∪ chain2PseudoSq) ∪ otherComposites) = W
    h_card : units.card + primesPA.card + chain2PseudoSq.card + otherComposites.card = W.card

  def buildFTDMWindowDeconstruction (W : Finset ℕ) : FTDMWindowDeconstruction W
  ```
- **Exported Theorems:**
  ```lean
  theorem ftdmWindowDeconstruction_exact_partition (W : Finset ℕ) (h_pos : ∀ n ∈ W, 1 ≤ n) :
      let D := buildFTDMWindowDeconstruction W
      D.units = W.filter (· = 1) ∧
      D.primesPA = W.filter Nat.Prime ∧
      D.chain2PseudoSq = W.filter (fun n => 2 ≤ n ∧ ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) ∧
      Disjoint D.primesPA D.chain2PseudoSq ∧
      Disjoint (D.primesPA ∪ D.chain2PseudoSq) D.otherComposites ∧
      D.units.card + D.primesPA.card + D.chain2PseudoSq.card + D.otherComposites.card = W.card
  /-- **`Step253a.ofm_three_regime_species_bridge` (`ResearchConvoBisections.pdf` pp. 5–7, 73–74):**
      On any coordinate `2 ≤ X ≤ X_hi` coprime to Lighthouse `W_s`:
      1. `LowerLocked` (`p ∣ W_s`): `depthBand p 0 (X : ℤ) = -1` and `∀ k ≥ 1, depthBand p k (X : ℤ) = 0`,
      2. `UpperQuotientShear` (`isqrtExec X_hi < p`, `Nat.Prime p`, `p ∣ X`): `eDepthExec X p = 1`,
         `depthBand p 0 (X : ℤ) = (p : ℤ) - 1`, `depthBand p 1 (X : ℤ) = -1`, `∀ k ≥ 2, depthBand p k (X : ℤ) = 0`,
         `Nat.Coprime (X / p) W_s`, `X / p = 1 ↔ Nat.Prime X` (`PRIME_SOURCE` `.P_A`), and `X / p < p`! -/
  theorem ofm_three_regime_lighthouse_species_bridge
      {W_s X_hi X p k : ℕ} (hX2 : 2 ≤ X) (hXhi : X ≤ X_hi) (h_cop : Nat.Coprime X W_s) (hp : Nat.Prime p) :
      (p ∣ W_s →
        BurauGapRepresentation.depthBand p 0 (X : ℤ) = -1 ∧
        (1 ≤ k → BurauGapRepresentation.depthBand p k (X : ℤ) = 0)) ∧
      (Topologies.Domains.NaturalNumbers.isqrtExec X_hi < p → p ∣ X →
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = 1 ∧
        BurauGapRepresentation.depthBand p 0 (X : ℤ) = (p : ℤ) - 1 ∧
        BurauGapRepresentation.depthBand p 1 (X : ℤ) = -1 ∧
        (2 ≤ k → BurauGapRepresentation.depthBand p k (X : ℤ) = 0) ∧
        Nat.Coprime (X / p) W_s ∧
        (X / p = 1 ↔ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf X = .P_A) ∧
        X / p < p)
  theorem ftdmWindowDeconstruction_lpfFiber_disjoint_and_sum
      {W : Finset ℕ} (D : FTDMWindowDeconstruction W) :
      (∀ q₁ q₂ : ℕ, q₁ ≠ q₂ → Disjoint (D.lpfChannelFiber q₁) (D.lpfChannelFiber q₂)) ∧
      (W.filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)).card =
        D.chain2PseudoSq.card + D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card ∧
      ∑ q ∈ (D.chain2PseudoSq ∪ D.otherComposites).image Nat.minFac,
        (D.lpfChannelFiber q).card =
          D.chain2PseudoSq.card + D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card
  theorem ftdmWindowDeconstruction_nativeOmegaV4_rotor_compat
      {W : Finset ℕ} (D : FTDMWindowDeconstruction W) {n : ℕ} :
      (n ∈ D.primesPA →
        let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
        ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
            (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n) =
          Topologies.Domains.SignedIntegerDomains.gaussI ∧
        ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
            (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n) =
          ExactSpecies.NativeOmegaV4_QuarterTurnRotor.triadicIndexedRotor I.k I.B I.ell ∧
        ExactSpecies.NativeOmegaV4_QuarterTurnRotor.triadicIndexedRotor I.k I.B I.ell =
          Topologies.Domains.SignedIntegerDomains.gaussI) ∧
      (n ∈ D.chain2PseudoSq →
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
          (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n)).im = 0)
  ```

---

## `#060` — `FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler`
- **Live Module:** [PrimePulseWaveSampler.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimePulseWaveSampler.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Sequential channel power-up sampler (`W_0 → W_1 → ... → W_s`, activating one prime channel `q` at a time from unit `1`) modeled on `WaveCaterpillar` (`TP-CC.pdf` pp. 11–13) + `FTDMWaveform` (`v1.5.5` Frequency-Wave Power-Up Bridge).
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
    channels.all (fun q => PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (n - 1) 1 == 0)

  /-- Partial-channel FTDM frequency-wave survivor state (`scaledFreqPulse q n == 0`). -/
  def partialFreqWaveSurvivor (channels : List ℕ) (n : ℕ) : Bool :=
    channels.all (fun q => PrimeWavePulseFrequencyBridge.scaledFreqPulse q n == 0)

  /-- Square-onset gated FTDM frequency-wave sampler (`!Nat.ble (q * q) n || scaledFreqPulse q n == 0`). -/
  def gatedFreqWaveSampler (channels : List ℕ) (n : ℕ) : Bool :=
    channels.all (fun q => !Nat.ble (q * q) n || (PrimeWavePulseFrequencyBridge.scaledFreqPulse q n == 0))
  ```
- **Exported Theorems:**
  ```lean
  theorem partialChannelSurvivor_antitone_append (c₁ c₂ : List ℕ) (n : ℕ) :
      partialChannelSurvivor (c₁ ++ c₂) n = true → partialChannelSurvivor c₁ n = true
  theorem partialChannelSurvivor_sound_for_primes {channels : List ℕ} {p : ℕ}
      (hp : Nat.Prime p) (h_ch : ∀ q ∈ channels, 2 ≤ q ∧ q < p) :
      partialChannelSurvivor channels p = true
  theorem partialChannelSurvivor_eq_partialFreqWaveSurvivor {channels : List ℕ} {n : ℕ}
      (hn : 1 ≤ n) (h_ch : ∀ q ∈ channels, 1 ≤ q) :
      partialChannelSurvivor channels n = partialFreqWaveSurvivor channels n
  theorem gatedFreqWaveSampler_iff_unifiedPrime_and_PA {channels : List ℕ} {n : ℕ}
      (hn : 2 ≤ n)
      (h_comp : PrimePulseGenerator.PrimeKnowledgeRules.IsSqrtCompletePrimeList channels n) :
      gatedFreqWaveSampler channels n = true ↔
        (n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
         (FTDMWaveform.buildFTDMWindowDeconstruction {n}).primesPA = {n})
  ```

---

## `#061` — `FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope`
- **Live Module:** [PrimeEX_oscilloscope.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimeEX_oscilloscope.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room PrimeEX multi-trace depth oscilloscope inspecting `(linExp, sqExp, cbExp)` and band-decoded `(R, S^2, C^3)` traces (`v1.5.5` Carrier Continuity Lock).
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
  /-- Named oscilloscope sample reading `R` as Frequency, `S^2` as Amplitude, and `C^3` as Phase (`ORT-2`). -/
  structure PrimeEXOscilloscopeSample where
    n : ℕ
    freqR : ℕ
    amplitudeSq : ℕ
    phaseCb : ℕ
    deriving DecidableEq, Repr

  /-- Per-coordinate PrimeEX oscilloscope trace `(R_trace, S_trace, C_trace)` over active channel support `P`. -/
  def oscilloscopeTraceAt (P : Finset ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
    (∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p),
     ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p),
     ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))

  def readOscilloscopeSample (P : Finset ℕ) (n : ℕ) : PrimeEXOscilloscopeSample :=
    let (r, s, c) := oscilloscopeTraceAt P n
    { n := n, freqR := r, amplitudeSq := s ^ 2, phaseCb := c ^ 3 }

  /-- FTDM-band-decoded oscilloscope trace `(R, S, C)` computed from `ExactRSCBridge.bandDecodedDepth p n n` (`v1.5.5`). -/
  def bandOscilloscopeTraceAt (P : Finset ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
    (∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
        (ExactRSCBridge.bandDecodedDepth p n n),
     ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
        (ExactRSCBridge.bandDecodedDepth p n n),
     ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
        (ExactRSCBridge.bandDecodedDepth p n n))

  /-- FTDM-band-decoded oscilloscope sample storing `(freqR := R, amplitudeSq := S^2, phaseCb := C^3)`. -/
  def readBandOscilloscopeSample (P : Finset ℕ) (n : ℕ) : PrimeEXOscilloscopeSample :=
    let (r, s, c) := bandOscilloscopeTraceAt P n
    { n := n, freqR := r, amplitudeSq := s ^ 2, phaseCb := c ^ 3 }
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
  theorem readBandOscilloscopeSample_eq_native_and_reconstruct {n : ℕ} (hn : 1 ≤ n) :
      let P := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
      let S := readBandOscilloscopeSample P n
      S = readOscilloscopeSample P n ∧
      S.freqR * S.amplitudeSq * S.phaseCb = n ∧
      Squarefree S.freqR ∧
      (S.amplitudeSq = 1 ↔ (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).B = 0) ∧
      (S.phaseCb = 1 ↔ (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell = 0)
  ```

---

## `#062` — `FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster`
- **Live Module:** [PrimeLike_Raster.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimeLike_Raster.lean)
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
  def primeMod12RasterSlice
      (rail : ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail) (t_0 J : ℕ) : Finset ℕ :=
    let r := ExactSpecies.FourRailPrimeSpecies.mod12RailResidue rail
    ((Finset.Ico t_0 (t_0 + J)).image (fun t => 12 * t + r)).filter
      (fun n => Nat.ble 2 n && Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅)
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
- **Live Module:** [PseudoPrimeLike_Raster.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PseudoPrimeLike_Raster.lean)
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
  def pseudoSquareMod12RasterSlice (r t_0 J : ℕ) : Finset ℕ :=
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
- **Live Module:** [FTDMPulseLocalSet.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room Stage 5 terminal gateway (`v1.5.5` FTDM Carrier Continuity Lock) bundling localized FTDM survivors, LPF/GPF-orthogonal composite channels, band-decoded oscilloscope `(R, S^2, C^3)`, genealogical offsets, `(6a-1)`-chiral `Ω_{-1}`, `χ_4` & rational Catalan weight, mod-12 rail-separated Prime / PseudoPrime rasters, and composable `ScopedFTDMCarrier` filters for Stages 6, 7, 8, and 9.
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
  /-- **Complete Modulator-Coded Coordinate Sample (`FTDMCodedSample`, `PREF-1` + `PREF-2` + `PREF-4`, `v1.5.5`):** -/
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

  def FTDMCodedSample.threeLevelAt {A : ℕ} (s : FTDMCodedSample A) (W : ℕ) :
      FlickerWaveform.WaveSegmentDefinition.ThreeLevelWaveCosetCoord A W :=
    { waveJ := s.waveQuot, cosetC := s.waveSlot / W, slotA := s.waveSlot % W }

  def FTDMCodedSample.catalanWeightQ {A : ℕ} (s : FTDMCodedSample A) : ℚ :=
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ s.n

  def decodeFTDMSample (A n : ℕ) : FTDMCodedSample A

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

  def buildFTDMLocalWindowSet (A lo hi : ℕ) (hlo : 2 ≤ lo) : FTDMLocalWindowSet A lo hi

  /-- **Composable Structure-Preserving Sub-Carrier (`ScopedFTDMCarrier`, `v1.5.5`):** -/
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

  def FTDMLocalWindowSet.toScopedCarrier {A lo hi : ℕ}
      (L : FTDMLocalWindowSet A lo hi) (hlo : 2 ≤ lo) : ScopedFTDMCarrier A

  def ScopedFTDMCarrier.filterBy {A : ℕ} (S : ScopedFTDMCarrier A)
      (pred : FTDMCodedSample A → Bool) : ScopedFTDMCarrier A

  def ScopedFTDMCarrier.sortedMembers {A : ℕ} (S : ScopedFTDMCarrier A) : List ℕ :=
    S.carrier.sort (· ≤ ·)

  def ScopedFTDMCarrier.gapLabels {A : ℕ} (S : ScopedFTDMCarrier A) :
      List BurauPseudoGapRepresentation.PhysicalGapLabel :=
    S.sortedMembers.map BurauPseudoGapRepresentation.physicalGapLabelOf

  def ScopedFTDMCarrier.burauStepEnergy {A : ℕ} (S : ScopedFTDMCarrier A) : ℤ :=
    BurauGapRepresentation.listQuadraticEnergy
      (S.sortedMembers |> ExactSpecies.ExactSpecies_canonicalDefinitions.adjacentStepList |>.map (fun d => (d : ℤ)))
  ```
- **Exported Theorems:**
  ```lean
  theorem composite_unitYV4_mem_window_channels {lo hi n : ℕ} (hlo : 2 ≤ lo)
      (hn : n ∈ (Finset.Icc lo hi).filter
        (fun m => !(Topologies.Domains.PvenDomains.detectionZeroSupport m == ∅))) :
      Topologies.Domains.PvenDomains.unitYV4 n ∈
        (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter
          (fun q => Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅)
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
        S.catalanWeightQ = (S.chi4 : ℚ) / ((S.n : ℚ) ^ 2))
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
      L.sampleAt = decodeFTDMSample A
  theorem scopedFTDMCarrier_filterBy_and_gap_conservation {A : ℕ}
      (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
      (pred : FTDMCodedSample A → Bool) :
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
        (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG S'.sortedMembers).derivative.eval 1
  ```
