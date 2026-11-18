# Stage 6 Specsheet — `LimitsAndBounds/` (`17` Modules: `#065`–`#081`)

- **Folder:** [LimitsAndBounds/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds) (`10` root, `3` in `Shield_AntiShield/`, `4` in `PrimeGaps/`)
- **Stage Role:** Establishes exact composite divisibility horizons, Exact & Pseudo `LPF` (bottom-up first-owner) vs. `GPF` (top-down greatest-prime-factor cofactor $m = n / \mathrm{GPF}(n)$) ownership laws, universal & local modular exclusions, exact species density envelopes, bounded $P_n \to P_{n+1}$ prime/primorial clamps, the **`Shield_AntiShield/`** suite (incorporating the **guarded $q_E^2$ shield** `natMax M (2M - q_E^2) < g ≤ 2M - 3` and the **Three-Prime Horizon $H_3(M) = \mathrm{natMin}(q_1^2, q_0 q_2)$** with $\le 2$ exceptions), and the **`PrimeGaps/`** injectivity & Fibonacci/Lucas growth suite.
- **Quarantine Summary:** `17 / 17` Main Discrete Backbone (`quarantined_rc: false`).

---

## `#065` — `LimitsAndBounds.CompositeKnowledgeRules`
- **Stub:** [CompositeKnowledgeRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/CompositeKnowledgeRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of `Step243.not_prime_mul_of_primes` + `elim_mul` (`(a + 2) * (b + 2) = n → ¬ Nat.Prime n` from `Step253a`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
  public import PrimePulseGenerator.PrimeKnowledgeRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Proper composite predicate `2 ≤ n ∧ ¬ Nat.Prime n` (equivalently `4 ≤ n ∧ ∃ d u, 2 ≤ d ∧ d ≤ u ∧ d * u = n`). -/
  def IsProperComposite (n : ℕ) : Prop :=
    2 ≤ n ∧ ¬ (n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
  ```
- **Exported Theorems:**
  ```lean
  theorem not_prime_of_proper_product (a b : ℕ) {n : ℕ}
      (h_eq : (a + 2) * (b + 2) = n) : IsProperComposite n
  theorem isProperComposite_iff_balanced_factor_pair {n : ℕ} :
      IsProperComposite n ↔ ∃ d u : ℕ, 2 ≤ d ∧ d ≤ u ∧ d * u = n
  theorem composite_four_le {n : ℕ} (hc : IsProperComposite n) : 4 ≤ n
  ```

---

## `#066` — `LimitsAndBounds.LPFownershipRules`
- **Stub:** [LPFownershipRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/LPFownershipRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [JointOwnerPartition.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/JointOwnerPartition.lean) + `Step253a` `< 2d` odd-wheel LPF single-hit cell uniqueness (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.CompositeKnowledgeRules
  public import ExactSpecies.PvenDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Canonical least prime factor `lpfOf n := n.minFac` (`≥ 2` for `n ≥ 2`). -/
  def lpfOf (n : ℕ) : ℕ := n.minFac

  /-- Exact LPF cofactor `lpfCofactor n := n / n.minFac` (`≥ n.minFac` for composite `n`). -/
  def lpfCofactor (n : ℕ) : ℕ := n / n.minFac
  ```
- **Exported Theorems:**
  ```lean
  theorem lpfOf_mul_lpfCofactor (n : ℕ) : lpfOf n * lpfCofactor n = n
  theorem composite_lpfOf_le_lpfCofactor {n : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite n) :
      Nat.Prime (lpfOf n) ∧ lpfOf n ≤ lpfCofactor n ∧ lpfOf n ≤ Topologies.Domains.NaturalNumbers.isqrtExec n
  theorem odd_lpf_cell_at_most_one_hit {d x y : ℕ}
      (hd_odd : d % 2 = 1) (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1)
      (hdx : d ∣ x) (hdy : d ∣ y) (hxy_lt : x ≤ y) (h_span : y - x < 2 * d) :
      x = y
  ```

---

## `#067` — `LimitsAndBounds.PseudoLPFownershipRules`
- **Stub:** [PseudoLPFownershipRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PseudoLPFownershipRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean) (`V3-L01`, `V3-L02` One-Step LPF Cofactor Role Ladder).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.LPFownershipRules
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PseudoLPFownershipRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Classifies whether stripping `lpfOf n` removes a singleton `R`-factor (`v_{lpf}(n) = 1`)
      or peels inside a higher PrimeEX power (`v_{lpf}(n) ≥ 2`). -/
  def isSingletonLPFPeel (n : ℕ) : Bool :=
    decide (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n) = 1)
  ```
- **Exported Theorems:**
  ```lean
  theorem lpf_cofactor_chain2PseudoSquare_imp_even_power
      {n : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite n)
      (h_psq : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) :
      2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n) ∧
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n)) % 2 = 0
  ```

---

## `#068` — `LimitsAndBounds.GPFownershipRules`
- **Stub:** [GPFownershipRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/GPFownershipRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room formalization of Greatest Prime Factor `gpfOf n` and **Top-Down Quotient-Shear Cofactor `gpfCofactor n = n / gpfOf n`** (`TP-CC.pdf` p. 9 / `IdeasConvoContinued.pdf`: `0` $+1$ progression slack!).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.CompositeKnowledgeRules
  public import ExactSpecies.RSC_canonicalDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Greatest prime factor `gpfOf n` (`1` if `n ≤ 1`, `max'(primeSupportFinset n)` if `n ≥ 2`). -/
  noncomputable def gpfOf (n : ℕ) : ℕ :=
    if h : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty then
      (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).max' h
    else 1

  /-- Top-Down Quotient-Shear cofactor `m_QS(n) = n / gpfOf n` (`m_QS ≥ 2` iff `n` is composite). -/
  noncomputable def gpfCofactor (n : ℕ) : ℕ := n / gpfOf n

  /-- Maximum GPF over a finite window `W : Finset ℕ`. -/
  noncomputable def windowGPFMax (W : Finset ℕ) : ℕ :=
    W.sup gpfOf
  ```
- **Exported Theorems:**
  ```lean
  theorem gpfOf_prime_and_dvd {n : ℕ} (hn : 2 ≤ n) :
      Nat.Prime (gpfOf n) ∧ gpfOf n ∣ n ∧ gpfOf n * gpfCofactor n = n
  theorem gpfCofactor_eq_one_iff_prime {n : ℕ} (hn : 2 ≤ n) :
      gpfCofactor n = 1 ↔ n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  theorem composite_rough_gpfCofactor_ge_stage_next
      {W_s q_next n : ℕ}
      (hq_min : ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ W_s) → q_next ≤ p)
      (h_cop : Nat.Coprime n W_s)
      (hc : CompositeKnowledgeRules.IsProperComposite n) :
      q_next ≤ gpfCofactor n ∧ q_next ≤ gpfOf n
  theorem gpfFiber_pairwise_disjoint {W : Finset ℕ} {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
      Disjoint (W.filter (fun n => gpfOf n = q₁)) (W.filter (fun n => gpfOf n = q₂))
  ```

---

## `#069` — `LimitsAndBounds.PseudoGPFownershipRules`
- **Stub:** [PseudoGPFownershipRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PseudoGPFownershipRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of `LPF = GPF` pure-prime-power criterion (`ω_5(n) = 1 ↔ lpfOf n = gpfOf n`) and pseudo-species GPF bounds.
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.GPFownershipRules
  public import LimitsAndBounds.PseudoLPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  noncomputable def isSinglePrimePowerTower (n : ℕ) : Prop :=
    2 ≤ n ∧ LPFownershipRules.lpfOf n = GPFownershipRules.gpfOf n
  ```
- **Exported Theorems:**
  ```lean
  theorem isSinglePrimePowerTower_iff_omega_eq_one {n : ℕ} (hn : 2 ≤ n) :
      isSinglePrimePowerTower n ↔
        (let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
         I.k + I.j0 + I.ell = 1)
  theorem lpfOf_lt_gpfOf_of_multiPrime {n : ℕ} (hn : 2 ≤ n)
      (h_multi : 2 ≤ (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).card) :
      LPFownershipRules.lpfOf n < GPFownershipRules.gpfOf n
  ```

---

## `#070` — `LimitsAndBounds.UniversalModularRestrictions`
- **Stub:** [UniversalModularRestrictions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/UniversalModularRestrictions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Universal mod-3, mod-4, mod-6, mod-8, mod-12, and mod-24 square/cube exclusions (`TP-CC.pdf` Section 4 + `ModularSignatures`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.CompositeKnowledgeRules
  public import Topologies.ModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.UniversalModularRestrictions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Residue `r` modulo `W` is universally Square-Immune if no `T : ℕ` satisfies `(T * T) % W = r % W`. -/
  def IsSquareImmuneResidue (W r : ℕ) : Prop :=
    ∀ T : ℕ, (T * T) % W ≠ r % W
  ```
- **Exported Theorems:**
  ```lean
  theorem mod6_five_isSquareImmune : IsSquareImmuneResidue 6 5
  theorem mod12_five_seven_eleven_areSquareImmune :
      IsSquareImmuneResidue 12 5 ∧ IsSquareImmuneResidue 12 7 ∧ IsSquareImmuneResidue 12 11
  theorem odd_sq_mod8_eq_one {T : ℕ} (hOdd : T % 2 = 1) : (T * T) % 8 = 1
  ```

---

## `#071` — `LimitsAndBounds.LocalModularRestrictions`
- **Stub:** [LocalModularRestrictions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/LocalModularRestrictions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Localized `W_4 = 210` / `W_s` Non-QR & Non-Cubic power-free lane projections (`TP-CC.pdf` p. 18 `power_free_lanes`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.UniversalModularRestrictions
  public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.LocalModularRestrictions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Power-free unit residue lanes modulo `W`: unit residues in `[0, W)` that are neither unit QRs nor unit cubes mod `W`. -/
  def powerFreeUnitLanes (W : ℕ) : Finset ℕ :=
    (Topologies.ModularTopologies.unitResidueFinset W).filter (fun r =>
      r ∉ Topologies.ModularSignatures.unitQuadraticResidues W ∧
      r ∉ Topologies.ModularSignatures.unitCubicResidues W)
  ```
- **Exported Theorems:**
  ```lean
  theorem powerFreeUnitLane_excludes_chain2_and_pure_cubes {W n : ℕ}
      (hW : 2 ≤ W) (h_lane : n % W ∈ powerFreeUnitLanes W) :
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_C
  ```

---

## `#072` — `LimitsAndBounds.UniversalExactSpeciesDensities`
- **Stub:** [UniversalExactSpeciesDensities.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/UniversalExactSpeciesDensities.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Pure discrete `ℕ` / `ℚ` cumulative counting bounds for squares (`≤ isqrtExec N`), cubes, and higher powers on `[1, N]` (`0` `ℝ`/`ℂ`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.GPFownershipRules
  public import LimitsAndBounds.PseudoGPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.UniversalExactSpeciesDensities

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Exact species prefix count `N_sp(X) = #{n ∈ [1, X] | exactSpeciesOf n = sp}`. -/
  noncomputable def exactSpeciesPrefixCount
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) (X : ℕ) : ℕ :=
    ((Finset.Icc 1 X).filter (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)).card
  ```
- **Exported Theorems:**
  ```lean
  theorem chain2_prefix_count_eq_isqrtExec_sub_one {X : ℕ} (hX : 1 ≤ X) :
      exactSpeciesPrefixCount .SQ_A X + exactSpeciesPrefixCount .SQ_B X + exactSpeciesPrefixCount .SQ_SQ X =
        Topologies.Domains.NaturalNumbers.isqrtExec X - 1
  theorem sqa_prefix_count_eq_primes_le_isqrtExec (X : ℕ) :
      exactSpeciesPrefixCount .SQ_A X =
        ((Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X)).filter Nat.Prime).card
  ```

---

## `#073` — `LimitsAndBounds.PrimeProgressionPnPlusOneRules`
- **Stub:** [PrimeProgressionPnPlusOneRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeProgressionPnPlusOneRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Constructive Bertrand / Chebyshev $p_{n+1} < 2 p_n$ (`Nat.exists_prime_lt_and_le_two_mul`) + odd-prime step $p_n + 2 \le p_{n+1}$ (`Step243.odd_prime_step_ge_two`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import PrimePulseGenerator.PrimeKnowledgeRules
  public import FlickerWaveform.ExactFlicker
  public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeProgressionPnPlusOneRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Bounded consecutive-prime progression witness `p_curr < p_next ≤ 2 * p_curr` (`p_next < 2 * p_curr` for `p_curr ≥ 2`). -/
  structure BoundedNextPrimeClamp where
    anchor : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor
    h_bertrand : anchor.p_next < 2 * anchor.p_curr
  ```
- **Exported Theorems:**
  ```lean
  theorem odd_prime_step_ge_two {p q : ℕ}
      (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p) (hlt : p < q) :
      p + 2 ≤ q
  theorem exists_boundedNextPrimeClamp {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
      ∃ C : BoundedNextPrimeClamp, C.anchor.p_curr = p
  ```

---

## `#074` — `LimitsAndBounds.PrimorialProgressionPnPlusOneRules`
- **Stub:** [PrimorialProgressionPnPlusOneRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimorialProgressionPnPlusOneRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Primorial vs. square-onset dominance $p_{n+1}^2 < P_n\#$ for $n \ge 4$ (`P_4# = 210 > 11^2 = 121`) + `PnPlusOneFlickerEvolution`.
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.PrimeProgressionPnPlusOneRules
  public import LimitsAndBounds.LocalModularRestrictions
  public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimorialProgressionPnPlusOneRules

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem primorial_gt_nextPrime_sq_propagation
      {W_n p_curr p_next p_after : ℕ}
      (h_base : (p_next * p_next) < W_n)
      (hp_next : 5 ≤ p_next)
      (h_bertrand : p_after < 2 * p_next) :
      (p_after * p_after) < p_next * W_n
  ```

---

## `#075` — `LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence`
- **Stub:** [BilateralShieldCoalescence.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/BilateralShieldCoalescence.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **Guarded $q_E^2$ Upper-Prime Shield** from [Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean) (`GUARD-29`, `0` `omega`!) — explicitly baking in `natMax M (2 * M - q_E ^ 2) < g` so `M = 15, q_E = 5, g = 5` (`2M - g = 25 = 5^2`) can never occur!
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.LPFownershipRules
  public import LimitsAndBounds.LocalModularRestrictions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMax)

  /-- Least odd prime non-divisor `q_E ≥ 3` of `2 * M` (`q_E ∤ 2 * M` and every odd prime `3 ≤ ℓ < q_E` divides `M`). -/
  def IsFirstNonDivisorPrime (M q_E : ℕ) : Prop :=
    Nat.Prime q_E ∧ 3 ≤ q_E ∧ ¬ (q_E ∣ M) ∧
    ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q_E → ℓ ∣ M

  /-- **Guarded $q_E^2$ Upper-Prime Shield Zone (`Step253a` / `GUARD-29`):**
      Requires BOTH `M < g` AND `2 * M - q_E ^ 2 < g` (`natMax M (2 * M - q_E ^ 2) < g ∧ g ≤ 2 * M - 3`). -/
  def InGuardedUpperShieldZone (M q_E g : ℕ) : Prop :=
    natMax M (2 * M - q_E ^ 2) < g ∧ g ≤ 2 * M - 3
  ```
- **Exported Theorems:**
  ```lean
  theorem guarded_upper_shield_prime_ yields_goldbach_pair
      {M q_E g : ℕ}
      (hqE : IsFirstNonDivisorPrime M q_E)
      (hg_zone : InGuardedUpperShieldZone M q_E g)
      (hg_prime : Nat.Prime g) :
      Nat.Prime (2 * M - g) ∧ (2 * M - g) + g = 2 * M
  ```
  *(Exact identifier without space: `guarded_upper_shield_prime_yields_goldbach_pair`.)*

---

## `#076` — `LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover`
- **Stub:** [AntiShieldCountercaseCover.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/AntiShieldCountercaseCover.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean) (`ResidualMidpoint`, `residualMidpoint_six_le`, Tier 1 `0` `omega`!).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
  public import LimitsAndBounds.GPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Residual non-trivial Goldbach midpoint `M`: `4 ≤ M`, `M` is composite (`2M ≠ M + M` prime), and `2M - 3` is composite. -/
  def ResidualMidpoint (M : ℕ) : Prop :=
    4 ≤ M ∧ ¬ Nat.Prime M ∧ ¬ Nat.Prime (2 * M - 3)

  /-- Anti-Shield Countercase Hypothesis: every odd prime `p ∈ [3, M - 1]` has composite mirror `2 * M - p`. -/
  def AntiShieldCountercase (M : ℕ) : Prop :=
    ResidualMidpoint M ∧ ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p < M → ¬ Nat.Prime (2 * M - p)
  ```
- **Exported Theorems:**
  ```lean
  theorem residualMidpoint_six_le {M : ℕ} (hM : ResidualMidpoint M) :
      6 ≤ M ∧ M ≠ 5
  theorem antiShield_forces_empty_guarded_upper_shield_primes
      {M q_E : ℕ} (hAnti : AntiShieldCountercase M)
      (hqE : BilateralShieldCoalescence.IsFirstNonDivisorPrime M q_E) :
      ∀ g : ℕ, BilateralShieldCoalescence.InGuardedUpperShieldZone M q_E g → ¬ Nat.Prime g
  ```

---

## `#077` — `LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer`
- **Stub:** [ThreePrimeHorizonPincer.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/ThreePrimeHorizonPincer.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean) & `Step253b` (**`H_3(M) = natMin (q_1 ^ 2) (q_0 * q_2)`** with $\le 2$ exceptions `q_0^2 - M` and `q_0 * q_1 - M`; `0` `omega`, blocking the refuted `M = 18,754` `q_0 * q_1` / `< 2q_0` trap!).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
  public import LimitsAndBounds.PrimeProgressionPnPlusOneRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

  /-- Ordered triad `(q_0, q_1, q_2)` of the first three odd primes not dividing `M`. -/
  structure FirstThreeNonDivisorPrimes (M : ℕ) where
    q0 : ℕ
    q1 : ℕ
    q2 : ℕ
    h_primes : Nat.Prime q0 ∧ Nat.Prime q1 ∧ Nat.Prime q2
    h_order : 3 ≤ q0 ∧ q0 < q1 ∧ q1 < q2
    h_ndvd : ¬ (q0 ∣ M) ∧ ¬ (q1 ∣ M) ∧ ¬ (q2 ∣ M)
    h_complete : ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q2 → ℓ = q0 ∨ ℓ = q1 ∨ ℓ ∣ M

  /-- **Exact Three-Prime Horizon `H_3(M) = natMin (q_1 ^ 2) (q_0 * q_2)` (`Step243` / `Step253b`):** -/
  def threePrimeHorizonH3 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ :=
    natMin (T.q1 * T.q1) (T.q0 * T.q2)
  ```
- **Exported Theorems:**
  ```lean
  theorem threePrimeHorizon_at_most_two_composite_exceptions
      {M r : ℕ} (T : FirstThreeNonDivisorPrimes M)
      (hr_pos : 1 ≤ r) (hr_cop : Nat.Coprime M r)
      (h_lt_H3 : M + r < threePrimeHorizonH3 T)
      (h_comp : ¬ Nat.Prime (M + r)) :
      M + r = T.q0 * T.q0 ∨ M + r = T.q0 * T.q1
  ```

---

## `#078` — `LimitsAndBounds.PrimeGaps.MaxNextPrimeGap`
- **Stub:** [MaxNextPrimeGap.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxNextPrimeGap.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of consecutive composite run bounds & Bertrand gap cap $p_{n+1} - p_n < p_n$.
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.GPFownershipRules
  public import LimitsAndBounds.UniversalExactSpeciesDensities

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxNextPrimeGap

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- A consecutive odd composite run `[x_0, x_0 + 2 * (L - 1)]` of `L` odd composite coordinates. -/
  def IsOddCompositeRun (x_0 L : ℕ) : Prop :=
    3 ≤ x_0 ∧ x_0 % 2 = 1 ∧
    ∀ j < L, CompositeKnowledgeRules.IsProperComposite (x_0 + 2 * j)
  ```
- **Exported Theorems:**
  ```lean
  theorem oddCompositeRun_active_lpf_bound {x_0 L : ℕ}
      (hRun : IsOddCompositeRun x_0 L) {j : ℕ} (hj : j < L) :
      let x := x_0 + 2 * j
      3 ≤ LPFownershipRules.lpfOf x ∧
      LPFownershipRules.lpfOf x ≤ Topologies.Domains.NaturalNumbers.isqrtExec (x_0 + 2 * L)
  ```

---

## `#079` — `LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity`
- **Stub:** [MaxNextPrimeGapInjectivity.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxNextPrimeGapInjectivity.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** `< 2q_0` odd-wheel LPF owner injectivity on `W_s`-rough composite runs (`Step253a` `odd_wheel_preclipped_cell_composite_owner_bijOn` pattern, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
  public import LimitsAndBounds.LPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem rough_odd_composite_lpf_injOn_short_cell
      {W_s q_up x_0 : ℕ} (S : Finset ℕ)
      (h_odd : ∀ x ∈ S, x % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x)
      (h_rough : ∀ x ∈ S, q_up ≤ LPFownershipRules.lpfOf x)
      (h_cell : ∀ x ∈ S, x_0 ≤ x ∧ x < x_0 + 2 * q_up) :
      Set.InjOn LPFownershipRules.lpfOf (↑S : Set ℕ) ∧
      S.card ≤ (S.image LPFownershipRules.lpfOf).card
  ```

---

## `#080` — `LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator`
- **Stub:** [MaxPrimeGapGenerator.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxPrimeGapGenerator.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Origin-Collimated vs. Burau De-Collimated gap generator laws (`TP-CC.pdf` pp. 25–27 / `MaxGaps Research.pdf`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity
  public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Primorial-shifted Burau de-collimation anchor `N = X_0 * W_s` used to phase-shift `q ≥ q_up` onto `W_s`-rough slots. -/
  structure DeCollimatedGapCandidate where
    W_s : ℕ
    X_0 : ℕ
    halfSpan : ℕ
    hW : 2 ≤ W_s
    hX : 1 ≤ X_0
  ```
- **Exported Theorems:**
  ```lean
  theorem origin_collimated_vs_decollimated_crt_modulus
      (C : DeCollimatedGapCandidate) (strands : Finset ℕ)
      (h_cop : ∀ q ∈ strands, Nat.Prime q ∧ ¬ (q ∣ C.W_s)) :
      Nat.Coprime C.W_s (∏ q ∈ strands, q)
  ```

---

## `#081` — `LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate`
- **Stub:** [FibonacciGapGrowthRate.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/FibonacciGapGrowthRate.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** First-order wave-sum square-onset gap expansion (`TP-CC.pdf` `counter_case_gap_ge_four_expands_segment` + `LucasLimiters`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
  public import FlickerWaveform.Evolution.LucasLimiters

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem prime_gap_square_onset_wave_sum_identity
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) :
      A.p_next * A.p_next - A.p_curr * A.p_curr =
        (A.p_next - A.p_curr) * (A.p_curr + A.p_next)
  theorem gap_ge_four_expands_square_segment
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      (h_gap : 4 ≤ A.p_next - A.p_curr) :
      4 * (A.p_curr + A.p_next) ≤ A.p_next * A.p_next - A.p_curr * A.p_curr
  ```
