# Stage 4 Specsheet — `FlickerWaveform/` (`15` Modules: `#034`–`#048`)

- **Folder:** [FlickerWaveform/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform) (`10` root modules + `5` in `Evolution/`)
- **Stage Role:** Builds the complete Stage 4A–4C Exact Flicker engine per [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) and [ExactFlicker.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactFlicker.leanholder):
  - **Stage 4A (`#034`–`#039`):** Prefix Cosets, Wave Segments $[tA, (t+1)A)$, Factorial/Primorial & Squareorial/Cuborial Lighthouses, Variable Anchor transport, and $P_7\# / P_8\#$ Obstruction-Density Bisection.
  - **Stage 4B (`#040`–`#043`):** $+T_{p,e}$-shifted `ℕ`-safe affine window clock counts $C_{p,e}(t_0, J, r)$ with $[g_{p,e} \mid r]$, Pulse-to-Flicker bridge, Exact/Pseudo Species Flicker bridge (including odd-restricted $3 \le p \le M$ Goldbach reflected species quotas for $E \ge 6$), and the unified `ExactFlicker` master theorem.
  - **Stage 4C (`#044`–`#048`):** Exact & Pseudo Fibonacci gear transitions, Lucas first-order wave-sum limiters ($(A+g)^2 - A^2 = (2A+g) + 2 \sum_{\mathrm{int}} m$), and $P_n \to P_{n+1}$ Flicker evolution.
- **Quarantine Summary:** `15 / 15` Main Discrete Backbone (`quarantined_rc: false`).

---

## `#034` — `FlickerWaveform.PrefixCoset_Definition`
- **Stub:** [PrefixCoset_Definition.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrefixCoset_Definition.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [PrefixWaveRecurrence.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/PrefixWaveRecurrence.lean) + `Step224` / `Step228` native prefix-coset definitions (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ModularTopologies
  public import PrimePulseGenerator.PrimeWavePulseGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Canonical Prefix Coset at anchor `A ≥ 2`: pairs unit residue slots `U_A = unitResidueFinset A`
      with bilateral reflection pairs `{r ∈ U_A | Coprime (E + A - r % A) A}` for target `E`. -/
  structure PrefixCoset (A : ℕ) where
    hA : 2 ≤ A
    survivors : Finset ℕ := Topologies.ModularTopologies.unitResidueFinset A

  def bilateralPrefixCoset (A E : ℕ) : Finset ℕ :=
    (Topologies.ModularTopologies.unitResidueFinset A).filter
      (fun r => Nat.Coprime (Topologies.ModularTopologies.modularReflect A E r) A)
  ```
- **Exported Theorems:**
  ```lean
  theorem one_mem_prefixCoset {A : ℕ} (hA : 2 ≤ A) :
      1 ∈ Topologies.ModularTopologies.unitResidueFinset A
  theorem symm_prefixCoset_reflect {A r : ℕ} (hA : 2 ≤ A)
      (hr : r ∈ Topologies.ModularTopologies.unitResidueFinset A) :
      A - r ∈ Topologies.ModularTopologies.unitResidueFinset A
  theorem card_prefixSurvivors_mul_prime {W q : ℕ}
      (hW : 1 ≤ W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
      (Topologies.ModularTopologies.unitResidueFinset (q * W)).card =
        (q - 1) * (Topologies.ModularTopologies.unitResidueFinset W).card
  ```

---

## `#035` — `FlickerWaveform.WaveSegmentDefinition`
- **Stub:** [WaveSegmentDefinition.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/WaveSegmentDefinition.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [CoordinateGridTopology](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage01_Topologies_Specsheet.md) + `IdeasConvoContinued.pdf` Wave Segment $[tA, (t+1)A)$ and First-Wave Square-Horizon Segment $[p_n^2, p_{n+1}^2)$.
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrefixCoset_Definition
  public import Topologies.CoordinateGridTopology

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Wave segment `t ≥ 1` lifted onto survivor lanes `r ∈ unitResidueFinset A`: `{A * t + r | r ∈ U_A}`. -/
  def waveSurvivorSegment (A t : ℕ) : Finset ℕ :=
    (Topologies.ModularTopologies.unitResidueFinset A).image (fun r => A * t + r)

  /-- Consecutive prime pair anchor `(p_curr, p_next)` defining the unobstructed square-root wave segment `[p_curr^2, p_next^2)`. -/
  structure ConsecutivePrimeSegmentAnchor where
    p_curr : ℕ
    p_next : ℕ
    h_curr_prime : Nat.Prime p_curr
    h_next_prime : Nat.Prime p_next
    h_lt : p_curr < p_next
    h_adjacent : ∀ m : ℕ, p_curr < m → m < p_next → ¬ Nat.Prime m

  def squareHorizonSegment (S : ConsecutivePrimeSegmentAnchor) : Finset ℕ :=
    Finset.Ico (S.p_curr * S.p_curr) (S.p_next * S.p_next)
  ```
- **Exported Theorems:**
  ```lean
  theorem waveSurvivorSegment_card (A t : ℕ) :
      (waveSurvivorSegment A t).card = (Topologies.ModularTopologies.unitResidueFinset A).card
  theorem mem_waveSurvivorSegment_iff {A t n : ℕ} (hA : 2 ≤ A) (ht : 1 ≤ t) :
      n ∈ waveSurvivorSegment A t ↔
        n ∈ Topologies.CoordinateGridTopology.waveGridFinset A t ∧ Nat.Coprime n A
  theorem composite_in_squareHorizonSegment_minFac_le_p_curr
      (S : ConsecutivePrimeSegmentAnchor) {n : ℕ}
      (hn : n ∈ squareHorizonSegment S) (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
      n.minFac ≤ S.p_curr
  ```

---

## `#036` — `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse`
- **Stub:** [FactorialPrimorial_Anchor_Lighthouse.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/FactorialPrimorial_Anchor_Lighthouse.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [FactorialDipoleCancellation.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Dipole/FactorialDipoleCancellation.lean) (Tier 2: scrub `omega`) + [FactorialPrimorialGeneratorSource](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage02_PrimePulseGenerator_Specsheet.md).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrefixCoset_Definition
  public import PrimePulseGenerator.FactorialPrimorialGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Primorial Lighthouse `L_prim(N) = primorialUpTo N` and Factorial Lighthouse `L_fact(N) = factorialExec N`. -/
  noncomputable def primorialLighthouse (N : ℕ) : ℕ :=
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo N

  def factorialLighthouse (N : ℕ) : ℕ :=
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec N

  /-- Dipole mirror window `[A - k, A + k]` centered at a Lighthouse anchor `A`. -/
  def lighthouseDipolePair (A k : ℕ) : ℕ × ℕ := (A - k, A + k)
  ```
- **Exported Theorems:**
  ```lean
  theorem primorialLighthouse_dvd_factorialLighthouse (N : ℕ) :
      primorialLighthouse N ∣ factorialLighthouse N
  theorem lighthouse_dipole_simultaneous_divisibility {A k d : ℕ}
      (hk : k ≤ A) (hdA : d ∣ A) :
      d ∣ (A - k) ↔ d ∣ (A + k)
  theorem lighthouse_dipole_prime_free_corridor {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
      ¬ Nat.Prime (factorialLighthouse N + k) ∧
      (k < factorialLighthouse N → ¬ Nat.Prime (factorialLighthouse N - k))
  ```

---

## `#037` — `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse`
- **Stub:** [SquariorialCuborial_Anchor_Lighthouse.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/SquariorialCuborial_Anchor_Lighthouse.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean) (`squareorial_dual_band_period_and_qr_carry_lock`) + Cuborial `C#` extension (`IdeasConvoContinued.pdf`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  public import Topologies.GeometricTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Squareorial Lighthouse `Sq#(N) = (primorialUpTo N)^2 = ∏_{p ≤ N} p^2`. -/
  noncomputable def squareorialLighthouse (N : ℕ) : ℕ :=
    (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N) ^ 2

  /-- Cuborial Lighthouse `Cb#(N) = (primorialUpTo N)^3 = ∏_{p ≤ N} p^3`. -/
  noncomputable def cuborialLighthouse (N : ℕ) : ℕ :=
    (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N) ^ 3
  ```
- **Exported Theorems:**
  ```lean
  theorem squareorial_dual_band_phase_and_carry_lock {N p X t : ℕ}
      (hp : Nat.Prime p) (hpN : p ≤ N) :
      let Sq := squareorialLighthouse N
      (X + t * Sq) % p = X % p ∧
      ((X + t * Sq) / p) % p = (X / p) % p ∧
      (X + t * Sq) % (p ^ 2) = X % (p ^ 2)
  theorem cuborial_triadic_rsc_depth_lock {N p X t : ℕ}
      (hp : Nat.Prime p) (hpN : p ≤ N) :
      let Cb := cuborialLighthouse N
      (X + t * Cb) % (p ^ 3) = X % (p ^ 3)
  ```

---

## `#038` — `FlickerWaveform.VariableAnchor`
- **Stub:** [VariableAnchor.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/VariableAnchor.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room formalization of Anchor Refinement & Variable Anchor Transport (`A₁ ∣ A₂` with magnification factor `κ = A₂ / A₁`) from `IdeasConvoContinued.pdf`.
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.VariableAnchor

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Anchor refinement morphism `A₁ ∣ A₂` (`A₂ = κ * A₁`, `κ ≥ 1`) transporting `(t₂, r₂)` to `(κ * t₂ + r₂ / A₁, r₂ % A₁)`. -/
  structure AnchorRefinement (A₁ A₂ : ℕ) where
    kappa : ℕ
    hA₁ : 1 ≤ A₁
    h_kappa : 1 ≤ kappa
    h_mul : kappa * A₁ = A₂
  ```
- **Exported Theorems:**
  ```lean
  theorem variableAnchor_grid_transport {A₁ A₂ : ℕ} (R : AnchorRefinement A₁ A₂) (n : ℕ) :
      n / A₁ = R.kappa * (n / A₂) + (n % A₂) / A₁ ∧
      n % A₁ = (n % A₂) % A₁
  theorem primorial_to_squareorial_refinement (N : ℕ) :
      ∃ R : AnchorRefinement
        (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N)
        (SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse N),
        R.kappa = FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N
  theorem squareorial_to_cuborial_refinement (N : ℕ) :
      ∃ R : AnchorRefinement
        (SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse N)
        (SquariorialCuborial_Anchor_Lighthouse.cuborialLighthouse N),
        R.kappa = FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N
  ```

---

## `#039` — `FlickerWaveform.NumberLine_ObstructionDensity_Bisection`
- **Stub:** [NumberLine_ObstructionDensity_Bisection.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/NumberLine_ObstructionDensity_Bisection.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Stage-selector bisection architecture (`s = 4 → P_4# = 210`, `s = 6 → P_6# = 30,030`, `s = 7 → P_7# = 510,510`, `s = 8 → P_8# = 9,699,690`) from [TP-CC.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TP-CC.pdf) and `ResearchConvoBisections.pdf`.
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.WaveSegmentDefinition
  public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Bisects any finite number-line window `I : Finset ℕ` by a Lighthouse modulus `W_s`:
      - `wheelEliminated`: coordinates sharing a factor with `W_s` (except primes `≤ N_s`),
      - `roughCosetSupply`: `W_s`-rough coordinates `{n ∈ I | Nat.Coprime n W_s}` where all remaining composite obstructions have `LPF > N_s`. -/
  def wheelEliminatedSlice (W_s : ℕ) (I : Finset ℕ) : Finset ℕ :=
    I.filter (fun n => ¬ Nat.Coprime n W_s)

  def roughCosetSlice (W_s : ℕ) (I : Finset ℕ) : Finset ℕ :=
    I.filter (fun n => Nat.Coprime n W_s)
  ```
- **Exported Theorems:**
  ```lean
  theorem bisection_disjoint_partition (W_s : ℕ) (I : Finset ℕ) :
      Disjoint (wheelEliminatedSlice W_s I) (roughCosetSlice W_s I) ∧
      wheelEliminatedSlice W_s I ∪ roughCosetSlice W_s I = I ∧
      (wheelEliminatedSlice W_s I).card + (roughCosetSlice W_s I).card = I.card
  theorem roughCoset_composite_minFac_gt_stage
      {N_s n : ℕ}
      (hn_rough : n ∈ roughCosetSlice (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s) (Finset.Icc 2 n))
      (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
      N_s < n.minFac ∧ (N_s + 1) ^ 2 ≤ n
  theorem roughCoset_sub_cubic_pure_semiprime_or_sqa
      {N_s q_next n : ℕ}
      (hq_min : ∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p)
      (hn_cop : Nat.Coprime n (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s))
      (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) (h_sub_cb : n < q_next ^ 3) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .SQ_A ∨
      (ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_B ∧
       (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).k = 2)
  ```

---

## `#040` — `FlickerWaveform.PrimeFlicker_Definitions`
- **Stub:** [PrimeFlicker_Definitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrimeFlicker_Definitions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step225_NativeFlickerClockAndPrimeEXPlacement_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step225_NativeFlickerClockAndPrimeEXPlacement_v1.lean) (`clockPeriod`, `clockPhase`, `dvd_wave_iff_clock`, Tier 1 `0` `omega`!) upgraded with the **`+T_{p,e}`-shifted `ℕ`-safe window count $C_{p,e}(t_0, J, r)$** from [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
  public import ExactSpecies.PvenDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Reduced clock period `T_m = m / gcd(A, m)` after removing anchor `A`'s gcd share `g_m = gcd(A, m)`. -/
  def clockPeriod (A m : ℕ) : ℕ := m / A.gcd m

  /-- Canonical nonnegative phase `τ_m(A, u) ∈ [0, T_m)` over `ℤ` (`Step225.clockPhase`), cast safely to `ℕ`. -/
  def clockPhaseInt (A m : ℕ) (u : ℤ) : ℤ :=
    let g := A.gcd m
    let T := clockPeriod A m
    (-(u / (g : ℤ)) * Nat.gcdA (A / g) T) % (T : ℤ)

  def clockPhaseNat (A m : ℕ) (u : ℤ) : ℕ :=
    (clockPhaseInt A m u).toNat

  /-- **`+T_{p,e}`-Shifted `ℕ`-Safe Window Hit Count `C_{A,m}(t_0, J, u)` (`IdeasConvoContinued.pdf` Locked Formula):**
      Counts `t ∈ [t_0, t_0 + J)` with `m ∣ A * t + u` using pure `ℕ` floor division with `+ T` shift so `t_0 = 0` never underflows `ℕ` subtraction:
      `if (A.gcd m : ℤ) ∣ u then (t_0 + J + T - 1 - τ) / T - (t_0 + T - 1 - τ) / T else 0`. -/
  def shiftedClockCountNat (A m t_0 J : ℕ) (u : ℤ) : ℕ :=
    let g := A.gcd m
    let T := clockPeriod A m
    let tau := clockPhaseNat A m u
    if (g : ℤ) ∣ u then
      (t_0 + J + T - 1 - tau) / T - (t_0 + T - 1 - tau) / T
    else 0

  /-- Exact-depth PrimeEX flicker count `F_{p,e}(A, t_0, J, u) = C_{A, p^e} - C_{A, p^{e+1}}` in `ℕ`. -/
  def exactDepthFlickerCount (A p e t_0 J : ℕ) (u : ℤ) : ℕ :=
    shiftedClockCountNat A (p ^ e) t_0 J u - shiftedClockCountNat A (p ^ (e + 1)) t_0 J u
  ```
- **Exported Theorems:**
  ```lean
  theorem clockPhaseNat_lt_period {A m : ℕ} (u : ℤ) (hm : 0 < m) :
      clockPhaseNat A m u < clockPeriod A m
  theorem dvd_wave_iff_clock {A m : ℕ} (j u : ℤ) (hm : 0 < m) :
      (m : ℤ) ∣ (A : ℤ) * j + u ↔
        (A.gcd m : ℤ) ∣ u ∧ j ≡ clockPhaseInt A m u [ZMOD (clockPeriod A m : ℤ)]
  theorem shiftedClockCountNat_eq_card_filter {A m t_0 J : ℕ} (u : ℤ) (hm : 0 < m) :
      shiftedClockCountNat A m t_0 J u =
        ((Finset.Ico t_0 (t_0 + J)).filter (fun t => (m : ℤ) ∣ (A : ℤ) * (t : ℤ) + u)).card
  theorem exactDepthFlickerCount_eq_card_exactDepth {A p e t_0 J r : ℕ}
      (hA : 1 ≤ A) (hp : 2 ≤ p) (hr : 1 ≤ A * t_0 + r) :
      exactDepthFlickerCount A p e t_0 J (r : ℤ) =
        ((Finset.Ico t_0 (t_0 + J)).filter
          (fun t => Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p = e)).card
  ```

---

## `#041` — `FlickerWaveform.PrimeWavePulseFlickerBridge`
- **Stub:** [PrimeWavePulseFlickerBridge.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrimeWavePulseFlickerBridge.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Welds Stage 2 `bPulse` / `UnifiedPrimeCarrier` directly to Stage 4B `shiftedClockCountNat` (`J = 1` single-wave-step evaluation equals `bPulse`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrimeFlicker_Definitions
  public import PrimePulseGenerator.FTDMPrimeSourceGenerator

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.PrimeWavePulseFlickerBridge

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Total proper P-ven clock hit sum across active primes `p ≤ isqrtExec X_hi` on slot `(A, t_0, J, r)`. -/
  noncomputable def windowPrimeWaveHitMass (A t_0 J r X_hi : ℕ) : ℕ :=
    ∑ p ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X_hi)).filter Nat.Prime,
      PrimeFlicker_Definitions.shiftedClockCountNat A p t_0 J (r : ℤ)
  ```
- **Exported Theorems:**
  ```lean
  theorem single_step_shiftedClockCount_eq_bPulse {A m t r : ℕ}
      (hm : 1 ≤ m) (hpos : 1 ≤ A * t + r) :
      PrimeFlicker_Definitions.shiftedClockCountNat A m t 1 (r : ℤ) =
        PrimePulseGenerator.PrimePulseGeneratorSource.bPulse m (A * t) r
  theorem zero_windowPrimeWaveHitMass_imp_all_prime
      {A t_0 J r : ℕ} (hA : 2 ≤ A) (ht : 1 ≤ t_0) (hr : r < A)
      (h_zero : windowPrimeWaveHitMass A t_0 J r (A * (t_0 + J) + r) = 0) :
      ∀ t ∈ Finset.Ico t_0 (t_0 + J),
        A * t + r ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  ```

---

## `#042` — `FlickerWaveform.ExactSpeciesBridge`
- **Stub:** [ExactSpeciesBridge.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactSpeciesBridge.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) (13-species & Coarse-9 pseudo-species window quotas + **odd-restricted $3 \le p \le M$ Goldbach reflected species quotas for $E = 2M \ge 6$**) + [Step230_ExactFlickerPhysicalClosure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step230_ExactFlickerPhysicalClosure_v1.lean) (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrimeFlicker_Definitions
  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import ExactSpecies.PseudoExactSpeciesDefinitions
  public import ExactSpecies.Catalan.AdditionalCatalan

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Exact 14-species count on affine progression `{A * t + r | t ∈ [t_0, t_0 + J)}`. -/
  noncomputable def affineExactSpeciesQuota
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (A t_0 J r : ℕ) : ℕ :=
    ((Finset.Ico t_0 (t_0 + J)).filter
      (fun t => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = sp)).card

  /-- Reflected Goldbach species quota on `{E - x | x ∈ odd candidates ≤ M}` (`E = 2M ≥ 6`),
      using strictly **odd-restricted** `3 ≤ x ≤ 2M - 3` (`x % 2 = 1`) per `IdeasConvoContinued.pdf`. -/
  noncomputable def oddReflectedGoldbachSpeciesQuota
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (M : ℕ) : ℕ :=
    (((Finset.Icc 3 (2 * M - 3)).filter (fun x => x % 2 = 1)).filter
      (fun x => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (2 * M - x) = sp)).card
  ```
- **Exported Theorems:**
  ```lean
  theorem affine_bigOmega_mass_eq_sum_shiftedClockCount
      {A t_0 J r X_hi : ℕ} (hA : 1 ≤ A) (hr_pos : 1 ≤ A * t_0 + r)
      (h_bound : A * (t_0 + J) + r ≤ X_hi) :
      (∑ t ∈ Finset.Ico t_0 (t_0 + J),
        let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (A * t + r)
        I.k + 2 * I.B + 3 * I.ell) =
      ∑ p ∈ (Finset.Icc 2 X_hi).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 1 X_hi,
          PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ e) t_0 J (r : ℤ)
  theorem oddReflectedGoldbachSpeciesQuota_partition {M : ℕ} (hM : 3 ≤ M) :
      ((Finset.Icc 3 (2 * M - 3)).filter (fun x => x % 2 = 1)).card =
        ∑ sp ∈ ([.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
                 .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] :
                   List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset,
          oddReflectedGoldbachSpeciesQuota sp M
  theorem oddReflectedGoldbach_PA_eq_odd_primes_in_corridor {M : ℕ} (hM : 3 ≤ M) :
      oddReflectedGoldbachSpeciesQuota .P_A M =
        ((Finset.Icc 3 (2 * M - 3)).filter Nat.Prime).card
  ```

---

## `#043` — `FlickerWaveform.ExactFlicker`
- **Stub:** [ExactFlicker.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactFlicker.leanholder) (`12,068` bytes of authoritative spec read and preserved)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [ExactFlicker.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactFlicker.leanholder) + [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) + [Step230_ExactFlickerPhysicalClosure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step230_ExactFlickerPhysicalClosure_v1.lean) (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrimeWavePulseFlickerBridge
  public import FlickerWaveform.ExactSpeciesBridge

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.ExactFlicker

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Master Exact Flicker Window Ledger (`ExactFlickerCertificate`):**
      Unifies the affine slot `(A, t_0, J, r)`, the `+T_{p,e}`-shifted clock counts, the 14 ExactSpecies quotas,
      and the Coarse-9 PseudoSpecies quotas into one zero-slack conservation record. -/
  structure ExactFlickerCertificate (A t_0 J r : ℕ) where
    windowCard : ℕ
    primePAQuota : ℕ
    pseudoSquareQuota : ℕ
    compositeOtherQuota : ℕ
    unitQuota : ℕ
    h_card_eq : windowCard = J
    h_conservation : unitQuota + primePAQuota + pseudoSquareQuota + compositeOtherQuota = windowCard
  ```
- **Exported Theorems:**
  ```lean
  theorem exactFlicker_master_conservation {A t_0 J r : ℕ} (hA : 1 ≤ A) (hr_pos : 1 ≤ A * t_0 + r) :
      ∃ C : ExactFlickerCertificate A t_0 J r,
        C.primePAQuota = ExactSpeciesBridge.affineExactSpeciesQuota .P_A A t_0 J r ∧
        C.pseudoSquareQuota =
          ExactSpeciesBridge.affineExactSpeciesQuota .SQ_A A t_0 J r +
          ExactSpeciesBridge.affineExactSpeciesQuota .SQ_B A t_0 J r +
          ExactSpeciesBridge.affineExactSpeciesQuota .SQ_SQ A t_0 J r
  theorem exactFlicker_square_horizon_pure_PA
      (S : WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      {A t_0 J r : ℕ} (hA : 2 ≤ A)
      (h_dvd_all : ∀ p : ℕ, Nat.Prime p → p ≤ S.p_curr → p ∣ A)
      (h_cop : Nat.Coprime r A)
      (h_in_seg : ∀ t ∈ Finset.Ico t_0 (t_0 + J), A * t + r ∈ WaveSegmentDefinition.squareHorizonSegment S) :
      ExactSpeciesBridge.affineExactSpeciesQuota .P_A A t_0 J r = J
  ```

---

## `#044` — `FlickerWaveform.Evolution.FibonacciGearTransitions`
- **Stub:** [FibonacciGearTransitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/FibonacciGearTransitions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step232_ExactFlickerGapAndFibonacciSeries_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step232_ExactFlickerGapAndFibonacciSeries_v1.lean) (Tier 1, `0` `omega`!) + Fibonacci composition counts on `(1, 2)` exponent/gap steps.
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.ExactFlicker
  public import ExactSpecies.Catalan.AdditionalCatalan

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Constructive Fibonacci sequence `fibExec 0 = 0, fibExec 1 = 1, fibExec (n + 2) = fibExec n + fibExec (n + 1)`. -/
  def fibExec : ℕ → ℕ
    | 0 => 0
    | 1 => 1
    | n + 2 => fibExec n + fibExec (n + 1)

  /-- Gear transition matrix step `(F_n, F_{n+1}) ↦ (F_{n+1}, F_n + F_{n+1})` governing `(1, 2)` exponent/stride compositions. -/
  def fibGearStep (state : ℕ × ℕ) : ℕ × ℕ := (state.2, state.1 + state.2)
  ```
- **Exported Theorems:**
  ```lean
  theorem fibGearStep_iter (n : ℕ) :
      fibGearStep^[n] (0, 1) = (fibExec n, fibExec (n + 1))
  theorem fibExec_cassini_int (n : ℕ) :
      (fibExec (n + 2) : ℤ) * (fibExec n : ℤ) - (fibExec (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1)
  theorem fibExec_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ fibExec n
  theorem fib_weighted_gap_generating_rec (n : ℕ) :
      fibExec (n + 2) = fibExec (n + 1) + fibExec n
  ```

---

## `#045` — `FlickerWaveform.Evolution.LucasLimiters`
- **Stub:** [LucasLimiters.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/LucasLimiters.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [LucasPullbackSquareorialBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/LucasPullbackSquareorialBridge_v1.lean) & [SquareOnsetWaveSumBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/SquareOnsetWaveSumBridge_v1.lean) (Tier 1, `0` `omega`!).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.Evolution.FibonacciGearTransitions
  public import Topologies.PureBaseN

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Constructive Lucas sequence `lucasExec 0 = 2, lucasExec 1 = 1, lucasExec (n + 2) = lucasExec n + lucasExec (n + 1)`. -/
  def lucasExec : ℕ → ℕ
    | 0 => 2
    | 1 => 1
    | n + 2 => lucasExec n + lucasExec (n + 1)

  /-- Interior coordinate sum strictly inside `(A, A + g)` (`TP-CC.pdf` / `LucasPullbackSquareorialBridge_v1`). -/
  def interiorGapSum (A : ℕ) : ℕ → ℕ
    | 0 => 0
    | 1 => 0
    | g + 2 => interiorGapSum A (g + 1) + (A + (g + 1))

  /-- First-order telescoping trapezoid wave sum across `[A, A + g)`. -/
  def trapezoidWaveSum (A : ℕ) : ℕ → ℕ
    | 0 => 0
    | g + 1 => trapezoidWaveSum A g + (2 * (A + g) + 1)
  ```
- **Exported Theorems:**
  ```lean
  theorem lucasExec_eq_fib_add (n : ℕ) :
      lucasExec (n + 1) = FibonacciGearTransitions.fibExec n + FibonacciGearTransitions.fibExec (n + 2)
  theorem sq_eq_add_trapezoidWaveSum (A g : ℕ) :
      (A + g) * (A + g) = A * A + trapezoidWaveSum A g
  theorem diff_sq_eq_endpoints_add_two_mul_interiorGapSum (A d : ℕ) :
      (A + (d + 1)) * (A + (d + 1)) - A * A =
        (A + (A + (d + 1))) + 2 * interiorGapSum A (d + 1)
  theorem add_sq_sub_sq_eq_mul (a g : ℕ) :
      (a + g) * (a + g) - a * a = g * (a + (a + g))
  ```

---

## `#046` — `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions`
- **Stub:** [PseudoFibonacciGearTransitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PseudoFibonacciGearTransitions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step231_ExactFlickerSpeciesGapAndGear_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) & [Step232_ExactFlickerGapAndFibonacciSeries_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step232_ExactFlickerGapAndFibonacciSeries_v1.lean) (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.Evolution.FibonacciGearTransitions
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoFibonacciGearTransitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- One-step prime-factor promotion on `IndexedRSC5Tuple` when multiplying by a prime `q`:
      tracks exact `(e = 0 → 1 → 2 → 3 → 4 → 2b+1 → 2b+2)` transitions from `TP-CC.pdf` p. 12 (`WaveCaterpillar`). -/
  def promoteExponent5Tuple (oldExp : ℕ) (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple) :
      ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
  ```
- **Exported Theorems:**
  ```lean
  theorem promoteExponent5Tuple_matches_indexedRSC5Of
      {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
      promoteExponent5Tuple
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q)
        (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n) =
      ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (n * q)
  theorem pseudoRankModelA_step_bound {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
      let r0 := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA
                  (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n)
      let r1 := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA
                  (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (n * q))
      r0 ≤ r1 ∧ r1 ≤ r0 + 1
  ```

---

## `#047` — `FlickerWaveform.Evolution.PseudoLucasLimiters`
- **Stub:** [PseudoLucasLimiters.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PseudoLucasLimiters.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room pseudo-rank / squareorial Lucas envelope linking Chain-2 PseudoSquare spacing `(m + 1)^2 - m^2 = 2m + 1` and Cube spacing `(m + 1)^3 - m^3 = 3m^2 + 3m + 1` to `LucasLimiters`.
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.Evolution.PseudoFibonacciGearTransitions
  public import FlickerWaveform.Evolution.LucasLimiters

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoLucasLimiters

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Maximum Chain-2 PseudoSquare hits `⌊√hi⌋ - ⌊√(lo - 1)⌋` on any positive interval `[lo, hi]`. -/
  def pseudoSquareIntervalCap (lo hi : ℕ) : ℕ :=
    Topologies.Domains.NaturalNumbers.isqrtExec hi -
      Topologies.Domains.NaturalNumbers.isqrtExec (lo - 1)
  ```
- **Exported Theorems:**
  ```lean
  theorem chain2PseudoSquare_card_le_pseudoSquareIntervalCap {lo hi : ℕ} (hlo : 2 ≤ lo) :
      ((Finset.Icc lo hi).filter
        (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)).card ≤
      pseudoSquareIntervalCap lo hi
  theorem adjacent_square_gap_lucas_floor {m : ℕ} (hm : 1 ≤ m) :
      (m + 1) * (m + 1) - m * m = 2 * m + 1
  theorem adjacent_cube_gap_floor {m : ℕ} (hm : 1 ≤ m) :
      (m + 1) ^ 3 - m ^ 3 = 3 * m ^ 2 + 3 * m + 1
  ```

---

## `#048` — `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution`
- **Stub:** [PnPlusOneFlickerEvolution.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step228_PrefixCosetPn1Continuance_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step228_PrefixCosetPn1Continuance_v1.lean) (`0` `omega`!) + `PrefixWaveRecurrence` + `VariableAnchor`.
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.Evolution.LucasLimiters
  public import FlickerWaveform.Evolution.PseudoLucasLimiters
  public import FlickerWaveform.VariableAnchor

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Stage transition package advancing Lighthouse `W_n = P_n#` to `W_{n+1} = p_{n+1} * P_n#`:
      replicates `W_n` `p_{n+1}` times, deletes the `p_{n+1}`-scaled strike copy `Z_{W_n, p_{n+1}}`,
      and shifts the unobstructed pure-`P_A` square onset from `p_{n+1}^2` to `p_{n+2}^2` by `LucasLimiters`. -/
  structure PnPlusOneEvolutionStep where
    W_n : ℕ
    p_next : ℕ
    p_after : ℕ
    hW_pos : 2 ≤ W_n
    hp_next : Nat.Prime p_next
    hp_after : Nat.Prime p_after
    h_not_dvd : ¬ (p_next ∣ W_n)
    h_lt : p_next < p_after
    h_adj : ∀ m : ℕ, p_next < m → m < p_after → ¬ Nat.Prime m
  ```
- **Exported Theorems:**
  ```lean
  theorem pnPlusOne_survivor_card_evolution (E : PnPlusOneEvolutionStep) :
      (Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n)).card =
        (E.p_next - 1) * (Topologies.ModularTopologies.unitResidueFinset E.W_n).card
  theorem pnPlusOne_square_onset_lucas_jump (E : PnPlusOneEvolutionStep) :
      E.p_after * E.p_after - E.p_next * E.p_next =
        (E.p_after - E.p_next) * (E.p_next + E.p_after)
  theorem pnPlusOne_first_nonUnit_survivor_is_p_after
      (E : PnPlusOneEvolutionStep)
      (h_all_le : ∀ q : ℕ, Nat.Prime q → q ≤ E.p_next → q ∣ (E.p_next * E.W_n))
      (h_lt_W : E.p_after < E.p_next * E.W_n) :
      E.p_after ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n) ∧
      ∀ m ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n), 2 ≤ m → E.p_after ≤ m
  ```
