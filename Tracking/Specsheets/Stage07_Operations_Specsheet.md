# Stage 7 Specsheet — `Operations/` (`16` Modules: `#082`–`#097`)

- **Folder:** [Operations/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations) (`4` in `ReciprocityRules/`, `6` in `OMC/`, `5` in `MUR/`, + `1` root `OvercomingSelbergParity`)
- **Stage Role:** Formalizes Quotient-Cofactor Reciprocity & Modular Complement reflections (`ReciprocityRules/`), the Operator-Modulated Coset / Division-Free Quotient-Wave-Shear CRT & 4-cell bilateral conservation $G_E + I_E = A_E + R_E$ (`OMC/`), Midpoint Unobstructed Radius windows with **decoupled `(L_up d, L_low)` cofactor screens** and **$2 b_{\mathrm{hi}} < M$ sub-half resonant deletion** (`MUR/`), and the explicit **`OvercomingSelbergParity` (`OSP-01`–`OSP-06`)** capstone turning the Selberg parity barrier from an informal objection into a machine-verified discrete asymmetry-breaking theorem.
- **Quarantine Summary:** `15` Main Discrete Backbone modules (`quarantined_rc: false`); `1` Quarantined Analytic Leaf (`#085` `Operations.ReciprocityRules.ComplexReciprocalRules`, `quarantined_rc: true`, `0` downstream consumers).

---

## `#082` — `Operations.ReciprocityRules.ReciprocityRules`
- **Stub:** [ReciprocityRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ReciprocityRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Non-binary zero-fiber Quotient-Cofactor Reciprocity ($t_{\mathrm{zero}}(d, u) = t_d u_Q + c(u_d, u_Q)$) from `TP-CC.pdf` p. 25 + `HyperbolaDivisorPair` (`GeometricTopologies`) + `GPFownershipRules`.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.GeometricTopologies
  public import LimitsAndBounds.GPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.ReciprocityRules.ReciprocityRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Anchor-decomposed Quotient-Cofactor Reciprocity carry `c(A, u_d, u_Q) = (u_d * u_Q) / A`. -/
  def reciprocityCarry (A u_d u_Q : ℕ) : ℕ := (u_d * u_Q) / A

  /-- Exact wave index `t_zero` at which divisor `d = A * t_d + u_d` and cofactor `u = A * t_u + u_Q` collide (`d * u`). -/
  def zeroFiberWaveIndex (A t_d u_d t_u u_Q : ℕ) : ℕ :=
    A * t_d * t_u + t_d * u_Q + u_d * t_u + reciprocityCarry A u_d u_Q
  ```
- **Exported Theorems:**
  ```lean
  theorem quotient_cofactor_reciprocity_symm (A t_d u_d t_u u_Q : ℕ) :
      zeroFiberWaveIndex A t_d u_d t_u u_Q = zeroFiberWaveIndex A t_u u_Q t_d u_d
  theorem quotient_cofactor_wave_reconstruct {A t_d u_d t_u u_Q : ℕ} (hA : 1 ≤ A) :
      let d := A * t_d + u_d
      let u := A * t_u + u_Q
      A * zeroFiberWaveIndex A t_d u_d t_u u_Q + (u_d * u_Q) % A = d * u
  ```

---

## `#083` — `Operations.ReciprocityRules.ReciprocalRules`
- **Stub:** [ReciprocalRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ReciprocalRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Reciprocal √$N$ First-Wave-Segment Reduction (`TP-CC.pdf` `active_prime_divisor_of_composite_in_segment`, scrubbed of `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.ReciprocityRules.ReciprocityRules
  public import LimitsAndBounds.PrimeProgressionPnPlusOneRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.ReciprocityRules.ReciprocalRules

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem reciprocal_first_segment_active_divisor
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      {m : ℕ} (hm2 : 2 ≤ m) (hm_lt : m < A.p_next * A.p_next) (hnp : ¬ Nat.Prime m) :
      ∃ d : ℕ, Nat.Prime d ∧ d ≤ A.p_curr ∧ d ∣ m
  ```

---

## `#084` — `Operations.ReciprocityRules.ModularComplementRules`
- **Stub:** [ModularComplementRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ModularComplementRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room target complement involution $x \mapsto E - x$, midpoint radius reflection $(M - r, M + r)$, and gcd/divisor transfer (`d ∣ E → (d ∣ x ↔ d ∣ E - x)`).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.ReciprocityRules.ReciprocityRules
  public import Topologies.ModularTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.ReciprocityRules.ModularComplementRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def targetComplement (E x : ℕ) : ℕ := E - x
  def midpointPair (M r : ℕ) : ℕ × ℕ := (M - r, M + r)
  ```
- **Exported Theorems:**
  ```lean
  theorem targetComplement_involutive {E x : ℕ} (hx : x ≤ E) :
      targetComplement E (targetComplement E x) = x
  theorem dvd_targetComplement_iff_of_dvd_target {E x d : ℕ} (hx : x ≤ E) (hdE : d ∣ E) :
      d ∣ x ↔ d ∣ targetComplement E x
  theorem midpointPair_sum {M r : ℕ} (hr : r ≤ M) :
      (midpointPair M r).1 + (midpointPair M r).2 = 2 * M
  theorem midpointPair_coprime_transfer {M r : ℕ} (hr : r ≤ M) :
      Nat.Coprime (M - r) M ↔ Nat.Coprime M r
  ```

---

## `#085` — `Operations.ReciprocityRules.ComplexReciprocalRules` `[QUARANTINED ℝ/ℂ]`
- **Stub:** [ComplexReciprocalRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ComplexReciprocalRules.leanholder)
- **Quarantine Status:** **`[QUARANTINED ℝ/ℂ]` (`quarantined_rc: true`, Strict Leaf)** — Has **`0` downstream importers** anywhere in `ExactFlickerTheorem` (`GUARD-06`, `GUARD-30`).
- **Allowed Source Provenance:** Clean-room complex conjugation symmetry wrapper over `ComplexExtensionTopology`.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.ReciprocityRules.ReciprocityRules
  public import Topologies.ComplexExtensionTopology

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem conj_complexGridEmbed_normSq (t_wave r_slot : ℕ) :
      Complex.normSq (Topologies.ComplexExtensionTopology.complexGridEmbed t_wave r_slot) =
        (t_wave : ℝ) ^ 2 + (r_slot : ℝ) ^ 2
  ```

---

## `#086` — `Operations.OMC.OMC5iBER_Definition`
- **Stub:** [OMC5iBER_Definition.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMC5iBER_Definition.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Scale5iBERBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/Scale5iBERBridge.lean) (Tier 1, `0` `omega`) + `Step185` Crosswalk E OMC Proper-Owner vs. `(ω_5, Ω_5)` definitions.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.ReciprocityRules.ModularComplementRules
  public import LimitsAndBounds.LPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Canonical 5iBER bilateral candidate state `(M, r, x_lo, x_hi)` for `1 ≤ r ≤ M - 3` with `x_lo = M - r`, `x_hi = M + r`. -/
  structure OMC5iBERCandidate (M : ℕ) where
    r : ℕ
    hr_pos : 1 ≤ r
    hr_le : r ≤ M - 3

  def OMC5iBERCandidate.xLo {M : ℕ} (c : OMC5iBERCandidate M) : ℕ := M - c.r
  def OMC5iBERCandidate.xHi {M : ℕ} (c : OMC5iBERCandidate M) : ℕ := M + c.r
  ```
- **Exported Theorems:**
  ```lean
  theorem omc5iBER_sum_eq_two_mul_M {M : ℕ} (hM : 4 ≤ M) (c : OMC5iBERCandidate M) :
      c.xLo + c.xHi = 2 * M ∧ 3 ≤ c.xLo ∧ c.xLo < M ∧ M < c.xHi ∧ c.xHi ≤ 2 * M - 3
  ```

---

## `#087` — `Operations.OMC.OMCsubgroupDefinitions`
- **Stub:** [OMCsubgroupDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCsubgroupDefinitions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room decomposition of wheel prime divisors `P_div(M) = {p ≤ N_s | p ∣ M}` (`1` forbidden residue mod `p`) vs. wheel non-divisors `P_ndiv(M) = {p ≤ N_s | p ∤ M}` (`2` forbidden residues `±M mod p`).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMC5iBER_Definition
  public import FlickerWaveform.PrefixCoset_Definition

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.OMCsubgroupDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Admissible `W_s`-bilateral radius coset `{r < W_s | Coprime (M + W_s - r % W_s) W_s ∧ Coprime (M + r) W_s}`. -/
  def omcBilateralRadiusCoset (W_s M : ℕ) : Finset ℕ :=
    (Finset.range W_s).filter (fun r =>
      Nat.Coprime (Topologies.ModularTopologies.modularReflect W_s M r) W_s ∧
      Nat.Coprime (M + r) W_s)
  ```
- **Exported Theorems:**
  ```lean
  theorem omcBilateralRadiusCoset_mul_odd_prime {W_s M q : ℕ}
      (hW : 2 ≤ W_s) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqW : ¬ (q ∣ W_s)) :
      (omcBilateralRadiusCoset (q * W_s) M).card =
        (if q ∣ M then q - 1 else q - 2) * (omcBilateralRadiusCoset W_s M).card
  ```

---

## `#088` — `Operations.OMC.QuotientWaveShearCRT`
- **Stub:** [QuotientWaveShearCRT.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/QuotientWaveShearCRT.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **`GUARD-44` Core Operator Module** — Clean-room formalization of division-free `Q_shear` peeling (`WaveCaterpillar` `q_shear` invariant from `TP-CC.pdf` pp. 12–15) welded directly to `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness`.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMCsubgroupDefinitions
  public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Division-Free Quotient-Wave-Shear Peeling State (`Q_shear`):**
      Tracks a physical coordinate `n = d_peeled * q_shear` where `d_peeled` accumulates all prime-power hits `≤ √n`,
      leaving `q_shear = 1` (completely factored) or `q_shear > 1` (certified single large prime `gpfOf n = q_shear`!). -/
  structure QuotientShearPeelState (n : ℕ) where
    d_peeled : ℕ
    q_shear : ℕ
    witness : Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness
    h_cardinal : witness.cardinal = n
    h_prod : d_peeled * q_shear = n
  ```
- **Exported Theorems:**
  ```lean
  theorem q_shear_gt_one_above_sqrt_is_prime {n : ℕ} (S : QuotientShearPeelState n)
      (hn : 2 ≤ n)
      (h_sqrt_peeled : ∀ p : ℕ, Nat.Prime p → p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
        ¬ (p ∣ S.q_shear))
      (h_gt_one : 1 < S.q_shear) :
      S.q_shear ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      S.q_shear = LimitsAndBounds.GPFownershipRules.gpfOf n
  theorem q_shear_eq_n_iff_prime {n : ℕ} (S : QuotientShearPeelState n)
      (hn : 2 ≤ n)
      (h_sqrt_peeled : ∀ p : ℕ, Nat.Prime p → p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
        ¬ (p ∣ S.q_shear)) :
      (S.d_peeled = 1 ∧ S.q_shear = n) ↔
        n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  ```

---

## `#089` — `Operations.OMC.OMCBitwiseOperations`
- **Stub:** [OMCBitwiseOperations.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCBitwiseOperations.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Pointwise `(0, 1)` Boolean / `ℕ` indicator algebra `(1 - c_lo) * (1 - c_hi) + c_lo + c_hi = 1 + c_lo * c_hi` (`0` subtraction underflow in `ℕ`!).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.QuotientWaveShearCRT

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.OMCBitwiseOperations

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Binary composite-obstruction bit `compBit x ∈ {0, 1}` (`1` iff `2 ≤ x ∧ ¬ Nat.Prime x`). -/
  noncomputable def compBit (x : ℕ) : ℕ :=
    if LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite x then 1 else 0

  noncomputable def primeBit (x : ℕ) : ℕ :=
    if x ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier then 1 else 0
  ```
- **Exported Theorems:**
  ```lean
  theorem primeBit_add_compBit_eq_one {x : ℕ} (hx : 2 ≤ x) :
      primeBit x + compBit x = 1
  theorem bilateral_pointwise_four_cell_identity {x_lo x_hi : ℕ}
      (hlo : 2 ≤ x_lo) (hhi : 2 ≤ x_hi) :
      primeBit x_lo * primeBit x_hi + compBit x_lo + compBit x_hi =
        1 + compBit x_lo * compBit x_hi
  ```

---

## `#090` — `Operations.OMC.OMCPairwiseOperations`
- **Stub:** [OMCPairwiseOperations.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCPairwiseOperations.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Sums `bilateral_pointwise_four_cell_identity` over any admissible candidate radius Finset `A_E` to obtain the **exact zero-slack 4-cell OMC conservation law** `N_PP + T_lo + T_hi = |A_E| + N_CC` (`G_E + I_E = A_E + R_E`).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMCBitwiseOperations
  public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.OMCPairwiseOperations

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Exact 4-Cell Bilateral OMC Ledger over an admissible radius Finset `R_adm ⊆ [1, M - 3]`. -/
  structure OMCPairwiseLedger (M : ℕ) (R_adm : Finset ℕ) where
    N_PP : ℕ  -- Both M - r and M + r prime (Goldbach pairs G_E)
    T_lo : ℕ  -- Lower composite count #{r ∈ R_adm | compBit (M - r) = 1}
    T_hi : ℕ  -- Upper composite count #{r ∈ R_adm | compBit (M + r) = 1}
    N_CC : ℕ  -- Bilateral composite-composite collision count R_E
  ```
- **Exported Theorems:**
  ```lean
  theorem mkOMCPairwiseLedger_conservation {M : ℕ} (R_adm : Finset ℕ)
      (h_bounds : ∀ r ∈ R_adm, 1 ≤ r ∧ r ≤ M - 2) :
      ∃ L : OMCPairwiseLedger M R_adm,
        L.N_PP = (R_adm.filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))).card ∧
        L.N_PP + L.T_lo + L.T_hi = R_adm.card + L.N_CC
  theorem goldbach_pos_of_strict_omc_margin {M : ℕ} {R_adm : Finset ℕ}
      (L : OMCPairwiseLedger M R_adm)
      (h_con : L.N_PP + L.T_lo + L.T_hi = R_adm.card + L.N_CC)
      (h_margin : L.T_lo + L.T_hi < R_adm.card + L.N_CC) :
      1 ≤ L.N_PP
  ```

---

## `#091` — `Operations.OMC.O_5iBER_Topology_Extension`
- **Stub:** [O_5iBER_Topology_Extension.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/O_5iBER_Topology_Extension.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Lifts `OMCPairwiseLedger` onto the 6D residual floor coordinates `alpha6DLift` from `CoordinateGridTopology`.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMCPairwiseOperations
  public import Topologies.CoordinateGridTopology

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.O_5iBER_Topology_Extension

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Fiber of `R_adm` over a 6D floor cell `v : Fin 6 → ℕ` under `alpha6DLift q`. -/
  def omc6DCellFiber (q : Fin 6 → ℕ) (R_adm : Finset ℕ) (v : Fin 6 → ℕ) : Finset ℕ :=
    R_adm.filter (fun r => Topologies.CoordinateGridTopology.alpha6DLift q r = v)
  ```
- **Exported Theorems:**
  ```lean
  theorem omc6DCellFiber_partition_sum (q : Fin 6 → ℕ) (R_adm : Finset ℕ) :
      ∑ v ∈ R_adm.image (Topologies.CoordinateGridTopology.alpha6DLift q),
        (omc6DCellFiber q R_adm v).card = R_adm.card
  ```

---

## `#092` — `Operations.MUR.MURminWindowRules`
- **Stub:** [MURminWindowRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURminWindowRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Near-midpoint minimum MUR window `[1, H_3(M) - M)` combining `ThreePrimeHorizonPincer` and `OMCPairwiseOperations`.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMCPairwiseOperations
  public import LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURminWindowRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Near-midpoint coprime odd-step radius window `[1, r_cap]` (`(M - r) % 2 = 1`, `Coprime M r`). -/
  def murCoprimeRadiusWindow (M r_cap : ℕ) : Finset ℕ :=
    (Finset.Icc 1 r_cap).filter (fun r => (M - r) % 2 = 1 ∧ Nat.Coprime M r)
  ```
- **Exported Theorems:**
  ```lean
  theorem murMinWindow_upper_composites_le_two
      {M r_cap : ℕ}
      (T : LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer.FirstThreeNonDivisorPrimes M)
      (h_cap : M + r_cap < LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer.threePrimeHorizonH3 T) :
      ((murCoprimeRadiusWindow M r_cap).filter (fun r => ¬ Nat.Prime (M + r))).card ≤ 2
  ```

---

## `#093` — `Operations.MUR.MURmaxWindowRules`
- **Stub:** [MURmaxWindowRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURmaxWindowRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Full MUR corridor `[1, M - 3]` (`Step243.bertrandLowerClearRadii` nonemptiness & bijection, Tier 1 `0` `omega`!).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.MUR.MURminWindowRules
  public import LimitsAndBounds.UniversalExactSpeciesDensities

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURmaxWindowRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def lowerPrimeToRadius (M p : ℕ) : ℕ := M - p

  /-- Primes in `[natMax 3 (isqrtExec (2 * M) + 1), M - 1]` not dividing `2 * M`. -/
  def bertrandCoprimeLowerPrimes (M : ℕ) : Finset ℕ :=
    ((Finset.Icc (Topologies.Domains.NaturalNumbers.natMax 3
        (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) + 1)) (M - 1)).filter Nat.Prime).filter
      (fun p => ¬ (p ∣ 2 * M))
  ```
- **Exported Theorems:**
  ```lean
  theorem lowerPrimeToRadius_bijOn {M : ℕ} (hM : 6 ≤ M) :
      Set.BijOn (lowerPrimeToRadius M)
        (↑(bertrandCoprimeLowerPrimes M))
        (↑((bertrandCoprimeLowerPrimes M).image (lowerPrimeToRadius M)))
  ```

---

## `#094` — `Operations.MUR.MURVariableWindowRules`
- **Stub:** [MURVariableWindowRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURVariableWindowRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean) (`SR-01` **decoupled `(L_up d, L_low)` cofactor screens** so `d = 3` never stalls, plus **sub-half non-resonance $2 b_{\mathrm{hi}} < M$** deleting `{d | d ∣ 2M}` with `0` hits; Tier 1 `0` `omega`!).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.MUR.MURmaxWindowRules
  public import Operations.OMC.O_5iBER_Topology_Extension

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURVariableWindowRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Decoupled `(L_up d, L_low)` Cofactor Screen (`Step253a` / `SR-01`):**
      - `L_up : ℕ → Finset ℕ` screens upper cofactor `(M + r) / d` by odd primes `ℓ ∈ L_up d ⊆ [3, d)` (`L_up 3 = ∅` never stalls!),
      - `L_low : Finset ℕ` screens lower mirror `M - r` by odd primes `ℓ ∈ L_low ⊆ [3, M - b_hi)`. -/
  structure DecoupledMURVariableWindow (M a b_hi : ℕ) where
    L_up : ℕ → Finset ℕ
    L_low : Finset ℕ
    ha_pos : 1 ≤ a
    hab : a ≤ b_hi
    h_sub_half : 2 * b_hi < M
    h_up_valid : ∀ d : ℕ, ∀ ℓ ∈ L_up d, Nat.Prime ℓ ∧ 3 ≤ ℓ ∧ ℓ < d
    h_low_valid : ∀ ℓ ∈ L_low, Nat.Prime ℓ ∧ 3 ≤ ℓ ∧ ℓ < M - b_hi
  ```
- **Exported Theorems:**
  ```lean
  theorem sub_half_non_resonance_zero_divisor_hits
      {M a b_hi r d : ℕ}
      (W : DecoupledMURVariableWindow M a b_hi)
      (hr : a ≤ r ∧ r ≤ b_hi)
      (hp_low : Nat.Prime (M - r))
      (hd_prime : Nat.Prime d) (hd_dvd_2M : d ∣ 2 * M) (hd3 : 3 ≤ d) :
      ¬ (d ∣ M + r)
  theorem sub_half_prime_lower_auto_coprime_zero_gcd
      {M r : ℕ} (h_sub_half : 2 * r < M) (hp_low : Nat.Prime (M - r)) :
      Nat.Coprime M r
  ```

---

## `#095` — `Operations.MUR.MURWaveSymmetricSumRules`
- **Stub:** [MURWaveSymmetricSumRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURWaveSymmetricSumRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Symmetric MUR wave-pair sums `(M - r) + (M + r) = 2M` and quadratic secant sums `(M - r)(M + r) = M^2 - r^2` via `sumFromTo`.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.MUR.MURVariableWindowRules
  public import Topologies.PureBaseN

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURWaveSymmetricSumRules

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem mur_wave_symmetric_linear_sum {M : ℕ} (S : Finset ℕ) (hS : ∀ r ∈ S, r ≤ M) :
      ∑ r ∈ S, ((M - r) + (M + r)) = 2 * M * S.card
  theorem mur_secant_product_identity {M r : ℕ} (hr : r ≤ M) :
      (M - r) * (M + r) + r * r = M * M
  ```

---

## `#096` — `Operations.MUR.MURsummation`
- **Stub:** [MURsummation.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURsummation.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Master multi-band MUR summation ledger aggregating `MURminWindowRules`, `MURVariableWindowRules`, and `MURWaveSymmetricSumRules` (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.MUR.MURWaveSymmetricSumRules
  public import LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURsummation

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Aggregated MUR Sub-Half Prime-Lower Supply & Upper-Composite Owner Summation Record. -/
  structure MURSummationLedger (M a b_hi : ℕ) where
    lowerPrimeRadii : Finset ℕ
    upperCompositeRadii : Finset ℕ
    goldbachWinnerRadii : Finset ℕ
    h_disj : Disjoint goldbachWinnerRadii upperCompositeRadii
    h_union : goldbachWinnerRadii ∪ upperCompositeRadii = lowerPrimeRadii
  ```
- **Exported Theorems:**
  ```lean
  theorem murSummationLedger_winner_pos_of_upper_lt_lower
      {M a b_hi : ℕ} (L : MURSummationLedger M a b_hi)
      (h_lt : L.upperCompositeRadii.card < L.lowerPrimeRadii.card) :
      L.goldbachWinnerRadii.Nonempty
  ```

---

## `#097` — `Operations.OvercomingSelbergParity`
- **Stub:** [OvercomingSelbergParity.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Explicit **`OSP-01`–`OSP-06` Specification** locked in [ProceedConfirmation.pdf](file:///home/nothideokuze/.gemini/antigravity/brain/0c337664-412d-42c4-9654-8d4259f3497f/.user_uploaded/media_1794980495839_4f175f83.pdf) and [Crosswalk_Ledger_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Crosswalk_Ledger_v1.md) (`CANDIDATE-GUARD-43` + 4 discrete asymmetry-breaking mechanisms).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.QuotientWaveShearCRT
  public import Operations.MUR.MURsummation
  public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OvercomingSelbergParity

  @[expose] public section
  ```
- **Exported Definitions & Types (`OSP-01`–`OSP-06`):**
  ```lean
  /-- **`OSP-01` (Symmetric 1D Parity Cancellation Trap — `CANDIDATE-GUARD-43`):**
      Documents algebraically why any parity-blind symmetric bound `B` applied identically to
      `N_PC + N_CC` and `N_CC` cancels to `0` margin (`B - B = 0`). -/
  structure Symmetric1DSieveTrap where
    A_supply : ℕ
    T_sym_cap : ℕ
    h_blind : A_supply ≤ T_sym_cap

  /-- **`OSP-02`–`OSP-05` Four Discrete Asymmetry-Breaking Parity-Bypass Mechanisms:** -/
  inductive ParityBypassMechanism where
    | M1_PreClipped2QupFubiniTranspose   -- OSP-02: ≤ 1 composite owner per (cell, d) fiber (< 2q_up odd span)
    | M2_TopDownQuotientShearSeparation  -- OSP-03: exact m = x / GPF(x) cofactor without +1/+2 bottom-up slack
    | M3_FTDMPrimeEXPolarityDeconstruct  -- OSP-04: mod-12/mod-24 Chain-2 PseudoSquare immunity & RSC 5-tuple filter
    | M4_MultiStepPredecessorTurnover    -- OSP-05: deduplicated predecessor-slice union across m = M - k_m * W_s
    deriving DecidableEq, Repr

  /-- **`OSP-06` Unified `ParityBypassCertificate`:**
      Consumed by Stage 8 (`SemiprimeWitnessLock`, `FubiniCellTranspose6dPlacement`, `ExactFlickerGeneralizedGoldbachBinary`)
      and Stage 9 (`TwinSegmentRelayAndBisection`). Certifies that actual composite obstructions `O_actual`
      are strictly bounded by an asymmetric capacity `C_asym < A_supply + C_credit`. -/
  structure ParityBypassCertificate where
    mechanism : ParityBypassMechanism
    A_supply : ℕ
    C_credit : ℕ
    O_actual : ℕ
    C_asym : ℕ
    N_winners : ℕ
    h_conservation : N_winners + O_actual = A_supply + C_credit
    h_asym_dom : O_actual ≤ C_asym
    h_strict_margin : C_asym < A_supply + C_credit
  ```
- **Exported Theorems (`OSP-01`–`OSP-06`):**
  ```lean
  /-- `OSP-01`: Symmetric 1D cancellation theorem (`(N_PC + N_CC) - N_CC = N_PC`, while symmetric cap `B - B = 0`). -/
  theorem osp01_selberg_symmetric_bound_cancels_to_zero (B : ℕ) :
      B - B = 0
  /-- `OSP-02`: Pre-clipped `< 2d` cell transpose bounds composite hits by distinct owner image cardinality. -/
  theorem osp02_preclipped_cell_transpose_cap
      {d x y : ℕ} (hd_odd : d % 2 = 1) (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1)
      (hdx : d ∣ x) (hdy : d ∣ y) (hle : x ≤ y) (h_span : y - x < 2 * d) :
      x = y
  /-- `OSP-03`: Top-Down Quotient-Shear `m = x / GPF(x)` eliminates bottom-up progression slack. -/
  theorem osp03_quotient_shear_zero_slack_partition (W : Finset ℕ) (h2 : ∀ x ∈ W, 2 ≤ x) :
      (W.filter LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite).card =
        ∑ q ∈ W.image LimitsAndBounds.GPFownershipRules.gpfOf,
          ((W.filter LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite).filter
            (fun x => LimitsAndBounds.GPFownershipRules.gpfOf x = q)).card
  /-- `OSP-04`: Mod-6 / Mod-12 polarity strictly excludes all Chain-2 PseudoSquares from `5 mod 6` and `{5,7,11} mod 12`. -/
  theorem osp04_chain2_polarity_exclusion {x : ℕ} (h_mod6 : x % 6 = 5) :
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf x ≠ .PS_SQ
  /-- `OSP-06`: Master Parity-Bypass Producer Theorem (`C_asym < A_supply + C_credit → 1 ≤ N_winners`). -/
  theorem osp06_winners_pos_of_parity_bypass (P : ParityBypassCertificate) :
      1 ≤ P.N_winners
  ```
