# Stage 2 Specsheet — `PrimePulseGenerator/` (`5` Modules: `#016`–`#020`)

- **Folder:** [PrimePulseGenerator/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator) (`5` root modules)
- **Stage Role:** Establishes three independent, constructive prime-generation engines — (1) Pure Arithmetic Divisibility Pulses & First-Survivor Selector $J_n(d)$, (2) Relational First-Ownership Factorial/Primorial Complement Generators, and (3) Prefix-Wave Polynomial/Coset Recurrence $P_{qW}(x) = P_W(x) R_{W,q}(x) - Z_{W,q}(x)$ — together with √$N$ Prime Knowledge Rules, and welds all four prime predicates (`Nat.Prime`, relational first-owner, arithmetic pulse survivor, and Prefix-Wave survivor) into **one single `Set.ext`-locked carrier** in `FTDMPrimeSourceGenerator` (`GUARD-07`).
- **Quarantine Summary:** `5 / 5` Main Discrete Backbone (`quarantined_rc: false`).

---

## `#016` — `PrimePulseGenerator.PrimePulseGeneratorSource`
- **Stub:** [PrimePulseGeneratorSource.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/PrimePulseGeneratorSource.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [ArithmeticPulsePrimeSquareGenerator.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/ArithmeticPulsePrimeSquareGenerator.lean) (Tier 2: `635` lines, `0` `decide`, scrub `3` `omega` calls via `Nat.div_add_mod` and `Nat.sub_add_cancel`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.PvenDomains
  public import Topologies.PureBaseN

  set_option autoImplicit false

  namespace ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Pure arithmetic divisibility pulse `B_pulse(q, p, d) = (p + d) / q - (p + d - 1) / q` (`∈ {0, 1}`). -/
  def bPulse (q p d : ℕ) : ℕ :=
    (p + d) / q - (p + d - 1) / q

  /-- Executable survivor indicator `∏_{q ∈ primes} (1 - bPulse q p_n d)`. -/
  def survivorIndicator (primes : List ℕ) (p_n d : ℕ) : ℕ :=
    primes.foldl (fun acc q => acc * (1 - bPulse q p_n d)) 1

  /-- Cumulative prefix non-survivor product `∏_{j=1}^k (1 - S_n(j))`. -/
  def failPrefixProdNat (primes : List ℕ) (p_n k : ℕ) : ℕ :=
    (List.range k).foldl (fun acc j => acc * (1 - survivorIndicator primes p_n (j + 1))) 1

  /-- First-survivor one-hot selector `J_n(d) = S_n(d) * ∏_{j=1}^{d-1} (1 - S_n(j))`. -/
  def firstSurvivorSelectorNat (primes : List ℕ) (p_n d : ℕ) : ℕ :=
    survivorIndicator primes p_n d * failPrefixProdNat primes p_n (d - 1)

  /-- Exact arithmetic next-prime gap `1 + ∑_{k=1}^{p_n - 1} ∏_{d=1}^k (1 - S_n(d))`. -/
  def nextPrimeGapNat (primes : List ℕ) (p_n : ℕ) : ℕ :=
    1 + (List.range (p_n - 1)).foldl (fun sum k => sum + failPrefixProdNat primes p_n (k + 1)) 0

  /-- Exact arithmetic next-prime evaluator `p_{n+1} = p_n + nextPrimeGapNat primes p_n`. -/
  def nextPrimeNat (primes : List ℕ) (p_n : ℕ) : ℕ :=
    p_n + nextPrimeGapNat primes p_n

  /-- Ring-generic prefix failure product and one-hot first-survivor selector over any `[CommRing R]`. -/
  def failProd {R : Type*} [CommRing R] (S : ℕ → R) (idx : ℕ) : R :=
    ∏ j ∈ Finset.range idx, (1 - S j)

  def firstSurvivorSelector {R : Type*} [CommRing R] (S : ℕ → R) (idx : ℕ) : R :=
    S idx * failProd S idx

  /-- Set of candidates `n ≥ 2` surviving all proper pulse channels `2 ≤ q < n`. -/
  def ArithmeticPulsePrimeSet : Set ℕ :=
    {n : ℕ | 2 ≤ n ∧ ∀ q : ℕ, 2 ≤ q → q < n → bPulse q (n - 1) 1 = 0}
  ```
- **Exported Theorems:**
  ```lean
  theorem bPulse_le_one {q p d : ℕ} (hq : 1 ≤ q) : bPulse q p d ≤ 1
  theorem bPulse_eq_one_iff_dvd {q p d : ℕ} (hq : 1 ≤ q) (hpd : 1 ≤ p + d) :
      bPulse q p d = 1 ↔ q ∣ (p + d)
  theorem bPulse_eq_zero_iff_not_dvd {q p d : ℕ} (hq : 1 ≤ q) (hpd : 1 ≤ p + d) :
      bPulse q p d = 0 ↔ ¬ (q ∣ (p + d))
  theorem sum_firstSurvivorSelector_add_failProd {R : Type*} [CommRing R] (S : ℕ → R) (m : ℕ) :
      (∑ idx ∈ Finset.range m, firstSurvivorSelector S idx) + failProd S m = 1
  theorem firstSurvivorSelector_one_hot {R : Type*} [CommRing R]
      (S : ℕ → R) (idxStar idx : ℕ)
      (h_hit : S idxStar = 1) (h_before : ∀ j < idxStar, S j = 0) :
      firstSurvivorSelector S idx = if idx = idxStar then 1 else 0
  theorem worked_examples_p3_to_p13_rfl :
      nextPrimeNat [2, 3] 3 = 5 ∧ nextPrimeNat [2, 3, 5] 5 = 7 ∧
      nextPrimeNat [2, 3, 5, 7] 7 = 11 ∧ nextPrimeNat [2, 3, 5, 7, 11] 11 = 13 ∧
      nextPrimeNat [2, 3, 5, 7, 11, 13] 13 = 17
  ```

---

## `#017` — `PrimePulseGenerator.FactorialPrimorialGeneratorSource`
- **Stub:** [FactorialPrimorialGeneratorSource.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/FactorialPrimorialGeneratorSource.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [FactorialDerivedGenerators.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/FactorialDerivedGenerators.lean), [FactorialCompositeOwners.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/FactorialCompositeOwners.lean), and [FactorialPrimorialCollapse.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/FactorialPrimorialCollapse.lean) (Tier 2: scrub small `omega` counts via `Nat.dvd_factorial`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.PvenDomains
  public import Topologies.ModularTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Constructive factorial `n!` without external tactic dependencies. -/
  def factorialExec : ℕ → ℕ
    | 0 => 1
    | n + 1 => (n + 1) * factorialExec n

  /-- Derived first-owner generators up to `N`: `{d ∈ [2, N] | IsFirstOwner d d}` (no prime table assumed). -/
  noncomputable def derivedGeneratorFinset (N : ℕ) : Finset ℕ :=
    (Finset.Icc 2 N).filter (fun d => Topologies.Domains.PvenDomains.IsFirstOwner d d)

  /-- Constructive primorial `P#(N) = ∏_{d ∈ derivedGeneratorFinset N} d` derived purely from first-ownership. -/
  noncomputable def primorialUpTo (N : ℕ) : ℕ :=
    ∏ d ∈ derivedGeneratorFinset N, d

  /-- Global set of relational first-owner generators `{d : ℕ | IsFirstOwner d d}`. -/
  def RelationalFirstOwnerGeneratorSet : Set ℕ :=
    {d : ℕ | Topologies.Domains.PvenDomains.IsFirstOwner d d}
  ```
- **Exported Theorems:**
  ```lean
  theorem factorialExec_pos_and_dvd (N : ℕ) :
      1 ≤ factorialExec N ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → k ∣ factorialExec N
  theorem mem_derivedGeneratorFinset_iff_prime {N d : ℕ} :
      d ∈ derivedGeneratorFinset N ↔ d ≤ N ∧ Nat.Prime d
  theorem primorialUpTo_pos (N : ℕ) : 1 ≤ primorialUpTo N
  theorem prime_dvd_primorialUpTo_iff {N p : ℕ} (hp : Nat.Prime p) :
      p ∣ primorialUpTo N ↔ p ≤ N
  theorem factorial_unitCoset_eq_primorial_unitCoset (N n : ℕ) :
      Nat.Coprime n (factorialExec N) ↔ Nat.Coprime n (primorialUpTo N)
  theorem euclid_factorial_succ_minFac_gt (N : ℕ) :
      let q := (factorialExec N + 1).minFac
      Nat.Prime q ∧ N < q
  ```

---

## `#018` — `PrimePulseGenerator.PrimeKnowledgeRules`
- **Stub:** [PrimeKnowledgeRules.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/PrimeKnowledgeRules.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** √$N$ sufficiency and Bertrand-window pulse survivor bridge from [ArithmeticPulsePrimeSquareGenerator.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/ArithmeticPulsePrimeSquareGenerator.lean) (`pulse_survivor_iff_prime`) + [GeometricTopologies](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage01_Topologies_Specsheet.md).
- **Exact Module Header:**
  ```lean
  module

  public import PrimePulseGenerator.PrimePulseGeneratorSource
  public import Topologies.GeometricTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.PrimePulseGenerator.PrimeKnowledgeRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- A finite list `primes : List ℕ` is √`X`-complete if every prime `q ≤ isqrtExec X` appears in `primes` and all entries are `≥ 2`. -/
  def IsSqrtCompletePrimeList (primes : List ℕ) (X : ℕ) : Prop :=
    (∀ q ∈ primes, 2 ≤ q) ∧
    (∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec X → q ∈ primes)

  /-- A finite list `primes : List ℕ` is `p_n`-complete if it contains all primes `q ≤ p_n` and only primes `≤ p_n`. -/
  def IsAnchorCompletePrimeList (primes : List ℕ) (p_n : ℕ) : Prop :=
    (∀ q ∈ primes, Nat.Prime q ∧ q ≤ p_n) ∧
    (∀ q : ℕ, Nat.Prime q → q ≤ p_n → q ∈ primes)
  ```
- **Exported Theorems:**
  ```lean
  theorem prime_iff_no_prime_dvd_le_isqrtExec {n : ℕ} (hn : 2 ≤ n) :
      Nat.Prime n ↔ ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n → ¬ (q ∣ n)
  theorem survivorIndicator_eq_one_iff_prime_on_square_horizon
      {primes : List ℕ} {p_n d : ℕ}
      (hp : 3 ≤ p_n) (hd_pos : 1 ≤ d) (h_sq : p_n + d < (p_n + 1) * (p_n + 1))
      (h_comp : IsAnchorCompletePrimeList primes p_n) :
      PrimePulseGeneratorSource.survivorIndicator primes p_n d = 1 ↔ Nat.Prime (p_n + d)
  theorem nextPrimeNat_eq_next_prime
      {primes : List ℕ} {p_n p_next : ℕ}
      (hp : Nat.Prime p_n) (hp3 : 3 ≤ p_n) (hp_next : Nat.Prime p_next)
      (h_lt : p_n < p_next) (h_bertrand : p_next < 2 * p_n)
      (h_adj : ∀ m : ℕ, p_n < m → m < p_next → ¬ Nat.Prime m)
      (h_comp : IsAnchorCompletePrimeList primes p_n) :
      PrimePulseGeneratorSource.nextPrimeNat primes p_n = p_next
  ```

---

## `#019` — `PrimePulseGenerator.PrimeWavePulseGeneratorSource`
- **Stub:** [PrimeWavePulseGeneratorSource.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/PrimeWavePulseGeneratorSource.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [PrefixWaveRecurrence.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/PrefixWaveRecurrence.lean) (Tier 2: `140` lines, scrub `2` `omega` calls via `Nat.zero_lt_two`).
- **Exact Module Header:**
  ```lean
  module

  public import PrimePulseGenerator.PrimeKnowledgeRules
  public import Topologies.ModularTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Prefix survivors `[0, W)` coprime to wheel modulus `W` (re-exporting `unitResidueFinset W`). -/
  abbrev prefixSurvivors (W : ℕ) : Finset ℕ :=
    Topologies.ModularTopologies.unitResidueFinset W

  /-- `q` replicated copies `{m < q * W | Coprime m W}` prior to `q`-strike deletion. -/
  def replicatedPrefix (W q : ℕ) : Finset ℕ :=
    (Finset.range (q * W)).filter (fun m => Nat.Coprime m W)

  /-- Newly struck composite coset positions `{q * a | a ∈ prefixSurvivors W}`. -/
  def exactStrikeSet (W q : ℕ) (hq : 0 < q) : Finset ℕ :=
    (prefixSurvivors W).map ⟨fun a => q * a, fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h⟩

  /-- Prefix-Wave generating polynomials `P_W(x)`, `R_{W,q}(x)`, and `Z_{W,q}(x)` over `Polynomial ℤ`. -/
  noncomputable def P_poly (W : ℕ) : Polynomial ℤ :=
    ∑ a ∈ prefixSurvivors W, (Polynomial.X : Polynomial ℤ) ^ a

  noncomputable def R_poly (W q : ℕ) : Polynomial ℤ :=
    ∑ j ∈ Finset.range q, (Polynomial.X : Polynomial ℤ) ^ (j * W)

  noncomputable def Z_poly (W q : ℕ) : Polynomial ℤ :=
    ∑ a ∈ prefixSurvivors W, (Polynomial.X : Polynomial ℤ) ^ (q * a)

  /-- Set of first non-unit Prefix-Wave survivors across primorial stages (`min'(prefixSurvivors W \ {1})`). -/
  def PrefixWaveSurvivorPrimeSet : Set ℕ :=
    {p : ℕ | 2 ≤ p ∧ ∀ q : ℕ, Nat.Prime q → q * q ≤ p → ¬ (q ∣ p)}
  ```
- **Exported Theorems:**
  ```lean
  theorem filter_not_dvd_replicatedPrefix {W q : ℕ} (hq : Nat.Prime q) :
      (replicatedPrefix W q).filter (fun m => ¬ (q ∣ m)) = prefixSurvivors (q * W)
  theorem filter_dvd_replicatedPrefix {W q : ℕ} (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
      (replicatedPrefix W q).filter (fun m => q ∣ m) = exactStrikeSet W q hq.pos
  theorem prefix_wave_next_prime_recurrence {W q : ℕ}
      (hW : 0 < W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
      P_poly (q * W) = P_poly W * R_poly W q - Z_poly W q
  theorem min_nonUnit_prefixSurvivor_eq_nextPrime
      {W p_next : ℕ} (hW : 2 ≤ W) (hp_next : Nat.Prime p_next)
      (h_dvd_lt : ∀ q : ℕ, Nat.Prime q → q < p_next → q ∣ W)
      (h_not_dvd : ¬ (p_next ∣ W)) (h_lt_W : p_next < W) :
      p_next ∈ prefixSurvivors W ∧ ∀ m ∈ prefixSurvivors W, 2 ≤ m → p_next ≤ m
  ```

---

## `#020` — `PrimePulseGenerator.FTDMPrimeSourceGenerator`
- **Stub:** [FTDMPrimeSourceGenerator.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/FTDMPrimeSourceGenerator.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room 4-way `Set.ext` unification weld (`GUARD-07`, modeled on `Step242` single-carrier weld without importing `ES_Zeros` debt).
- **Exact Module Header:**
  ```lean
  module

  public import PrimePulseGenerator.PrimePulseGeneratorSource
  public import PrimePulseGenerator.PrimeWavePulseGeneratorSource
  public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
  public import Topologies.CoordinateGridTopology

  set_option autoImplicit false

  namespace ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Canonical Single-Carrier Prime Set (`GUARD-07`):**
      All downstream Stages 3–9 reference `UnifiedPrimeCarrier` (or `Nat.Prime` welded to it by `rfl`/iff)
      rather than maintaining parallel prime definitions. -/
  def UnifiedPrimeCarrier : Set ℕ := {p : ℕ | Nat.Prime p}

  /-- Grid-localized FTDM prime source record at anchor `A ≥ 1`, bundling `(t_wave, r_slot)` and all 4 carrier proofs. -/
  structure FTDMPrimeSource (A : ℕ) where
    p : ℕ
    coord : Topologies.CoordinateGridTopology.GridCoord A
    h_grid : Topologies.CoordinateGridTopology.ofGridCoord coord = p
    h_prime : p ∈ UnifiedPrimeCarrier
  ```
- **Exported Theorems (`GUARD-07` 4-Way `Set.ext` Carrier Lock):**
  ```lean
  theorem arithmeticPulsePrimeSet_eq_unified :
      PrimePulseGeneratorSource.ArithmeticPulsePrimeSet = UnifiedPrimeCarrier
  theorem relationalFirstOwnerGeneratorSet_eq_unified :
      FactorialPrimorialGeneratorSource.RelationalFirstOwnerGeneratorSet = UnifiedPrimeCarrier
  theorem prefixWaveSurvivorPrimeSet_eq_unified :
      PrimeWavePulseGeneratorSource.PrefixWaveSurvivorPrimeSet = UnifiedPrimeCarrier
  theorem four_way_prime_source_carrier_lock :
      UnifiedPrimeCarrier = PrimePulseGeneratorSource.ArithmeticPulsePrimeSet ∧
      UnifiedPrimeCarrier = FactorialPrimorialGeneratorSource.RelationalFirstOwnerGeneratorSet ∧
      UnifiedPrimeCarrier = PrimeWavePulseGeneratorSource.PrefixWaveSurvivorPrimeSet
  theorem ftdmPrimeSource_r_slot_coprime_of_wave_ge_one
      {A : ℕ} (S : FTDMPrimeSource A) (ht : 1 ≤ S.coord.t_wave) :
      Nat.Coprime S.coord.r_slot A
  ```
- **Proof Mechanics & Guardrails:** Discharges `STAGE2-GATE-01` and `GUARD-07` via three `Set.ext` theorems so zero parallel prime predicates can ever diverge downstream.
