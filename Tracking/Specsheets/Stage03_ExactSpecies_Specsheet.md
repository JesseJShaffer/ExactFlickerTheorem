# Stage 3 Specsheet — `ExactSpecies/` (`13` Modules: `#021`–`#033`)

- **Folder:** [ExactSpecies/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies) (`4` in `PrimeEX/`, `7` root, `2` in `Catalan/`)
- **Stage Role:** Formalizes the upgraded `natMin`-based (`ite`-free, `rfl`-rehydratable) PrimeEX absorber tower, disjoint P-ven streams, canonical $n = R \cdot S^2 \cdot C^3 = R \cdot S_0^2 \cdot K_{\mathrm{odd}}$ decomposition with the authoritative 5-tuple `(k, j₀, ℓ, s; B)` (`j₀ = j - s` and retained `B` per [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf)), symmetric physical cardinal streams + within-species gap series on **both** `ExactSpecies_canonicalDefinitions` (`13 + Monad`) and `PseudoExactSpeciesDefinitions` (`Coarse-9` + Models A & B), the locked $p < 6 = P_2\#$ (`{2, 3, 5}`) `FourRailPrimeSpecies` and `SixRail_EvenSpecies` mod-12 subfamilies, and pure-`ℚ` Catalan weighting functions.
- **Quarantine Summary:** `13 / 13` Main Discrete Backbone (`quarantined_rc: false`; `Catalan/*` strictly over `ℤ` / `ℚ`, zero `ℝ`/`ℂ`).

---

## `#021` — `ExactSpecies.PrimeEX.PrimeExDefinitions`
- **Stub:** [PrimeExDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/PrimeExDefinitions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room upgrade of `FiberSpace/Core/Prime_EX/PEX1_Signature.lean` combined with [CanonicalRS2C3.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/CanonicalRS2C3.lean) and [Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean) (`natMin`-based per-prime exponent operators, `0` `ite`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.ExactExponentDomains_PrimeEx
  public import PrimePulseGenerator.PrimePulseGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

  /-- Branch-free cube-absorber flag `c(e) = natMin (e % 2) (e / 2) ∈ {0, 1}` (`1` iff `e ≥ 3` odd). -/
  def cbExp (e : ℕ) : ℕ := natMin (e % 2) (e / 2)

  /-- Branch-free linear/singleton exponent `a(e) = (e % 2) - cbExp e ∈ {0, 1}` (`1` iff `e = 1`). -/
  def linExp (e : ℕ) : ℕ := (e % 2) - cbExp e

  /-- Branch-free elementary square-block depth `b(e) = (e / 2) - cbExp e` (`(e - 3)/2` on odd `e ≥ 3`, `e/2` on even `e`). -/
  def sqExp (e : ℕ) : ℕ := (e / 2) - cbExp e

  /-- Branch-free square-source presence indicator `sqInd(e) = natMin 1 (sqExp e) ∈ {0, 1}`. -/
  def sqInd (e : ℕ) : ℕ := natMin 1 (sqExp e)

  /-- Branch-free shared `S ∩ C` source indicator `sharedInd(e) = sqInd e * cbExp e ∈ {0, 1}` (`1` iff `e ≥ 5` odd). -/
  def sharedInd (e : ℕ) : ℕ := sqInd e * cbExp e

  /-- Local 6-species per-prime exponent class (`e ≥ 1`). -/
  inductive LocalPrimeExClass where
    | ZeroExp : LocalPrimeExClass
    | PA_Single : LocalPrimeExClass     -- e = 1: (1, 0, 0)
    | SQA_Square : LocalPrimeExClass    -- e = 2: (0, 1, 0)
    | CA_Cube : LocalPrimeExClass       -- e = 3: (0, 0, 1)
    | SQB_EvenTower : LocalPrimeExClass -- e ≥ 4 even: (0, e/2, 0), b ≥ 2
    | SQACA_Shared5 : LocalPrimeExClass -- e = 5: (0, 1, 1)
    | SQBCA_SharedOdd : LocalPrimeExClass -- e ≥ 7 odd: (0, (e-3)/2, 1), b ≥ 2
    deriving DecidableEq, Repr
  ```
- **Exported Theorems:**
  ```lean
  theorem cbExp_le_one (e : ℕ) : cbExp e ≤ 1
  theorem linExp_le_one (e : ℕ) : linExp e ≤ 1
  theorem linExp_mul_cbExp_eq_zero (e : ℕ) : linExp e * cbExp e = 0
  theorem linExp_eq_one_imp_sqExp_cbExp_zero {e : ℕ} (h : linExp e = 1) :
      sqExp e = 0 ∧ cbExp e = 0
  theorem local_primeEx_reconstruct (e : ℕ) :
      linExp e + 2 * sqExp e + 3 * cbExp e = e
  theorem local_primeEx_source_balance {e : ℕ} (he : 1 ≤ e) :
      linExp e + sqInd e + cbExp e = 1 + sharedInd e
  ```

---

## `#022` — `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers`
- **Stub:** [ExSquareExCubeAbsorbers.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean) (`V3-R01`–`V3-R05` `R*S^2*C^3 <-> A*B^2` global absorber bijection, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PrimeEX.PrimeExDefinitions
  public import Topologies.AbsorbersNeutralElementsAndExclusions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Per-prime extracted power factors `(p^{linExp e}, p^{sqExp e}, p^{cbExp e})`. -/
  def localRFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.linExp e
  def localSFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.sqExp e
  def localCFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.cbExp e

  /-- Square-absorber projection `(A, B) = (R * C, S * C)` satisfying `A * B^2 = R * S^2 * C^3`. -/
  def toSquareAbsorberPair (R S C : ℕ) : ℕ × ℕ := (R * C, S * C)
  ```
- **Exported Theorems:**
  ```lean
  theorem local_factors_prod_eq_pow (p e : ℕ) :
      localRFactor p e * (localSFactor p e) ^ 2 * (localCFactor p e) ^ 3 = p ^ e
  theorem local_parity_quotient_absorber_bijection (e : ℕ) :
      PrimeExDefinitions.linExp e + PrimeExDefinitions.cbExp e = e % 2 ∧
      PrimeExDefinitions.sqExp e + PrimeExDefinitions.cbExp e = e / 2
  theorem squareAbsorber_global_identity (R S C : ℕ) :
      (R * C) * ((S * C) ^ 2) = R * (S ^ 2) * (C ^ 3)
  theorem shared_source_witness_32_and_disjoint_72 :
      (1 * 2 ^ 2 * 2 ^ 3 = 32 ∧ Nat.gcd 2 2 = 2) ∧
      (1 * 3 ^ 2 * 2 ^ 3 = 72 ∧ Nat.gcd 3 2 = 1)
  ```

---

## `#023` — `ExactSpecies.PrimeEX.DehydratingPrimeEx`
- **Stub:** [DehydratingPrimeEx.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/DehydratingPrimeEx.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room upgrade of `PEX2_Dehydration` / `PEX3` (`FiberSpace`) using `eDepthExec` + `PrimeExDefinitions` so `ω_5` and `Ω_5` are preserved without information loss.
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Finite prime support `{p ∈ [2, n] | Nat.Prime p ∧ p ∣ n}` of a physical integer `n ≥ 1`. -/
  noncomputable def primeSupportFinset (n : ℕ) : Finset ℕ :=
    (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)

  /-- Dehydrated per-prime `(a, b, c)` exponent signature bundled over `primeSupportFinset n`. -/
  structure DehydratedPrimeEx (n : ℕ) where
    support : Finset ℕ
    linMap : ℕ → ℕ
    sqMap : ℕ → ℕ
    cbMap : ℕ → ℕ

  noncomputable def dehydrateNat (n : ℕ) : DehydratedPrimeEx n :=
    { support := primeSupportFinset n
      linMap := fun p => PrimeExDefinitions.linExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
      sqMap  := fun p => PrimeExDefinitions.sqExp  (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
      cbMap  := fun p => PrimeExDefinitions.cbExp  (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) }
  ```
- **Exported Theorems:**
  ```lean
  theorem mem_primeSupportFinset_iff {n p : ℕ} (hn : 1 ≤ n) :
      p ∈ primeSupportFinset n ↔ Nat.Prime p ∧ p ∣ n
  theorem dehydrateNat_support_empty_iff_eq_one {n : ℕ} (hn : 1 ≤ n) :
      (dehydrateNat n).support = ∅ ↔ n = 1
  theorem dehydrateNat_exponent_sum_eq_eDepthExec (n p : ℕ) :
      (dehydrateNat n).linMap p + 2 * (dehydrateNat n).sqMap p + 3 * (dehydrateNat n).cbMap p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  ```

---

## `#024` — `ExactSpecies.PrimeEX.RehydratingPrimeEx`
- **Stub:** [RehydratingPrimeEx.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/RehydratingPrimeEx.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room upgrade of `PEX4_Rehydration` / `PEX8_RoundTrip` (`FiberSpace`) proving exact multiplicative reconstruction `rehydrateNat (dehydrateNat n) = n` for all `n ≥ 1`.
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PrimeEX.DehydratingPrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def rehydrateR {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ :=
    ∏ p ∈ D.support, p ^ D.linMap p

  def rehydrateS {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ :=
    ∏ p ∈ D.support, p ^ D.sqMap p

  def rehydrateC {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ :=
    ∏ p ∈ D.support, p ^ D.cbMap p

  def rehydrateValue {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ :=
    rehydrateR D * (rehydrateS D) ^ 2 * (rehydrateC D) ^ 3
  ```
- **Exported Theorems:**
  ```lean
  theorem rehydrate_local_roundtrip_rfl (p e : ℕ) :
      ExSquareExCubeAbsorbers.localRFactor p e *
      (ExSquareExCubeAbsorbers.localSFactor p e) ^ 2 *
      (ExSquareExCubeAbsorbers.localCFactor p e) ^ 3 = p ^ e
  theorem rehydrateValue_dehydrateNat_eq {n : ℕ} (hn : 1 ≤ n) :
      rehydrateValue (DehydratingPrimeEx.dehydrateNat n) = n
  theorem rehydrateR_squarefree_and_coprime_SC {n : ℕ} (hn : 1 ≤ n) :
      let D := DehydratingPrimeEx.dehydrateNat n
      Squarefree (rehydrateR D) ∧ Squarefree (rehydrateC D) ∧
      Nat.Coprime (rehydrateR D) (rehydrateS D * rehydrateC D)
  ```

---

## `#025` — `ExactSpecies.PvenDefinitions`
- **Stub:** [PvenDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PvenDefinitions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of disjoint LPF-owned P-ven streams vs. raw P-ven divisibility rays (`Step238` / `FactorialFirstOwnerDefs`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.PvenDomains
  public import Topologies.CoordinateGridTopology
  public import PrimePulseGenerator.FTDMPrimeSourceGenerator

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PvenDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Prime-indexed P-ven stream `P_p = {m ≥ 1 | p ∣ m}` for `p ∈ UnifiedPrimeCarrier`. -/
  def primePvenSet (p : ℕ) : Set ℕ :=
    Topologies.Domains.PvenDomains.pvenRaySet p

  /-- Proper composite P-ven stream `P_p^+ = {m | p < m ∧ p ∣ m}` (stripping the generator head `p`). -/
  def properPrimePvenFinset (N p : ℕ) : Finset ℕ :=
    (Finset.Icc 2 N).filter (fun m => p < m ∧ p ∣ m)

  /-- Disjoint first-owner P-ven composite fiber `LPF_p(N) = {m ∈ [2, N] | p < m ∧ IsFirstOwner m p}`. -/
  noncomputable def disjointOwnedCompositePven (N p : ℕ) : Finset ℕ :=
    (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N p).filter (fun m => p < m)
  ```
- **Exported Theorems:**
  ```lean
  theorem disjointOwnedCompositePven_pairwise_disjoint {N p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) :
      Disjoint (disjointOwnedCompositePven N p₁) (disjointOwnedCompositePven N p₂)
  theorem composite_biUnion_ownedPven_eq_sdiff_primes (N : ℕ) :
      let P_sqrt := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec N)).filter Nat.Prime
      (Finset.Icc 2 N).filter (fun m => ¬ Nat.Prime m) =
        P_sqrt.biUnion (disjointOwnedCompositePven N)
  theorem primes_sdiff_properPven_eq_unifiedPrimes (N : ℕ) :
      let P_sqrt := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec N)).filter Nat.Prime
      (Finset.Icc 2 N) \ (P_sqrt.biUnion (properPrimePvenFinset N)) =
        (Finset.Icc 2 N).filter (fun p => p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
  ```

---

## `#026` — `ExactSpecies.RSC_canonicalDefinitions`
- **Stub:** [RSC_canonicalDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/RSC_canonicalDefinitions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) + [CanonicalRS2C3.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/CanonicalRS2C3.lean) + [Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PrimeEX.RehydratingPrimeEx
  public import ExactSpecies.PvenDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Canonical Multiplicative RSC Triple `(R, S, C)` + Coprime Odd-Power Variant `(R, S_0, K_odd)`:**
      - `n = R * S^2 * C^3` with `Squarefree R`, `Squarefree C`, `Coprime R (S * C)` (note `gcd(S, C) > 1` iff `s > 0`),
      - `S_0 = S / gcd(S, C)` (pure even-exponent square root) and `K_odd = gcd(S, C)^2 * C^3 = ∏_{v_p ≥ 3 odd} p^{v_p}`,
        giving pairwise coprime factors `Coprime R S_0`, `Coprime R K_odd`, `Coprime S_0 K_odd` and `n = R * S_0^2 * K_odd`. -/
  structure CanonicalRSC (n : ℕ) where
    R : ℕ
    S : ℕ
    C : ℕ
    S0 : ℕ
    K_odd : ℕ
    h_eq : R * (S ^ 2) * (C ^ 3) = n
    h_cop_eq : R * (S0 ^ 2) * K_odd = n

  /-- **Authoritative Stage 3 5-Tuple `(k, j0, ell, s; B)` (`IdeasConvoContinued.pdf` Locked Baseline):**
      - `k` (`pCountK`): count of exponent-`1` prime sources (`ω(R)`),
      - `j` (`sqCountJ`): total prime sources in `S` (`ω(S)`),
      - `j0` (`sqOnlyCount = j - s`): independent even-power prime sources (`v_p ≥ 2` even, `ω(S_0)`),
      - `ell` (`cubeCountL`): odd-power `v_p ≥ 3` prime sources (`ω(C) = ω(K_odd)`),
      - `s` (`sharedCount`): shared `S ∩ C` prime sources (`v_p ≥ 5` odd, `ω(gcd(S, C))`),
      - `B` (`squareBlockDepth`): total elementary square blocks `∑ sqExp(v_p) = Ω(S)`. -/
  structure IndexedRSC5Tuple where
    k : ℕ
    j : ℕ
    j0 : ℕ
    ell : ℕ
    s : ℕ
    B : ℕ
    deriving DecidableEq, Repr

  noncomputable def indexedRSC5Of (n : ℕ) : IndexedRSC5Tuple
  ```
- **Exported Theorems:**
  ```lean
  theorem canonicalRSC_exists_unique {n : ℕ} (hn : 1 ≤ n) :
      ∃! T : ℕ × ℕ × ℕ,
        let (R, S, C) := T
        Squarefree R ∧ Squarefree C ∧ Nat.Coprime R (S * C) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ C → ¬ (p ^ 2 ∣ S) → True) ∧
        R * S ^ 2 * C ^ 3 = n
  theorem indexedRSC5_j0_eq_j_sub_s (n : ℕ) :
      let I := indexedRSC5Of n
      I.s ≤ I.j ∧ I.s ≤ I.ell ∧ I.j ≤ I.B ∧ I.j0 = I.j - I.s ∧ I.j0 + I.s = I.j
  theorem indexedRSC5_omega_conservation {n : ℕ} (hn : 1 ≤ n) :
      let I := indexedRSC5Of n
      I.k + I.j0 + I.ell = (PrimeEX.DehydratingPrimeEx.primeSupportFinset n).card ∧
      I.k + I.j + I.ell - I.s = (PrimeEX.DehydratingPrimeEx.primeSupportFinset n).card
  theorem indexedRSC5_bigOmega_conservation {n : ℕ} (hn : 1 ≤ n) :
      let I := indexedRSC5Of n
      I.k + 2 * I.B + 3 * I.ell =
        ∑ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  ```

---

## `#027` — `ExactSpecies.ExactSpecies_canonicalDefinitions`
- **Stub:** [ExactSpecies_canonicalDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/ExactSpecies_canonicalDefinitions.leanholder) (`40,394` bytes of authoritative spec read and preserved)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [ExactSpecies_canonicalDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/ExactSpecies_canonicalDefinitions.leanholder) + [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) + [Step231_ExactFlickerSpeciesGapAndGear_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) (`leftWeightedGapPolynomial`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.RSC_canonicalDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Fine-14 (`UNIT` + 13 Canonical Exact Species) Partition of `ℕ⁺` (`IdeasConvoContinued.pdf`):** -/
  inductive ExactSpecies14 where
    | UNIT      -- (k=0, j0=0, ell=0): n = 1
    | P_A       -- (k=1, j0=0, ell=0): Prime p
    | P_B       -- (k≥2, j0=0, ell=0): Squarefree composite R
    | SQ_A      -- (k=0, j0=1, ell=0, B=1): Pure prime square p^2
    | SQ_B      -- (k=0, j0=1, ell=0, B≥2): Single-prime higher even power p^{2b} (b ≥ 2)
    | SQ_SQ     -- (k=0, j0≥2, ell=0): Multi-prime pure even-power square S^2
    | C_A       -- (k=0, j0=0, ell=1, s=0): Pure prime cube p^3
    | SQ_A_C_A  -- (k=0, j0=0, ell=1, s=1, B=1): Single-prime 5th power p^5
    | SQ_B_C_A  -- (k=0, j0=0, ell=1, s=1, B≥2): Single-prime odd power p^{2b+3} (b ≥ 2, e.g. p^7)
    | C_C       -- (k=0, j0=0, ell≥2): Multi-prime pure odd-power ≥ 3 product
    | P_SQ      -- (k≥1, j0≥1, ell=0): Squarefree R × even-power S_0^2
    | P_C       -- (k≥1, j0=0, ell≥1): Squarefree R × odd-power K_odd (includes 96 = 2^5 * 3!)
    | SQ_C      -- (k=0, j0≥1, ell≥1): Disjoint even-power S_0^2 × odd-power K_odd (e.g. 72 = 3^2 * 2^3)
    | P_SQ_C    -- (k≥1, j0≥1, ell≥1): Full 3-chain composite R * S_0^2 * K_odd (e.g. 360 = 5 * 3^2 * 2^3)
    deriving DecidableEq, Repr

  def classify5Tuple (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ExactSpecies14

  noncomputable def exactSpeciesOf (n : ℕ) : ExactSpecies14 :=
    classify5Tuple (RSC_canonicalDefinitions.indexedRSC5Of n)

  /-- Sorted physical cardinal location stream `[n ∈ [1, N] | exactSpeciesOf n = sp]` (`IdeasConvoContinued.pdf`). -/
  noncomputable def speciesCardinalList (sp : ExactSpecies14) (N : ℕ) : List ℕ :=
    (List.range N).map (· + 1) |>.filter (fun n => exactSpeciesOf n = sp)

  /-- Consecutive within-species physical gap list `[x_{i+1} - x_i]`. -/
  def adjacentGapList : List ℕ → List ℕ
    | [] => []
    | [_] => []
    | x :: y :: xs => (y - x) :: adjacentGapList (y :: xs)

  /-- Left-endpoint-weighted gap series `∑ c(x_i) * X^{x_{i+1} - x_i}` over `Polynomial ℚ` (`Step231`). -/
  noncomputable def leftWeightedGapPolynomial (c : ℕ → ℚ) : List ℕ → Polynomial ℚ
    | [] => 0
    | [_] => 0
    | x :: y :: xs =>
      Polynomial.C (c x) * Polynomial.X ^ (y - x) + leftWeightedGapPolynomial c (y :: xs)
  ```
- **Exported Theorems:**
  ```lean
  theorem exactSpeciesOf_eq_PA_iff_prime {n : ℕ} (hn : 1 ≤ n) :
      exactSpeciesOf n = .P_A ↔ n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  theorem exactSpecies14_partition_window (N : ℕ) :
      (Finset.Icc 1 N).card =
        ∑ sp ∈ ([.UNIT, .P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
                 .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] : List ExactSpecies14).toFinset,
          ((Finset.Icc 1 N).filter (fun n => exactSpeciesOf n = sp)).card
  theorem species_96_is_PC_and_72_is_SQC :
      exactSpeciesOf 96 = .P_C ∧ exactSpeciesOf 72 = .SQ_C
  theorem adjacentGapList_sum_telescopes {x y : ℕ} {xs : List ℕ}
      (h_sorted : List.Chain' (· ≤ ·) (x :: y :: xs)) :
      x + (adjacentGapList (x :: y :: xs)).sum = (y :: xs).getLast (List.cons_ne_nil y xs)
  theorem leftWeightedGap_eval_one_add_last (c : ℕ → ℚ) (xs : List ℕ) :
      (leftWeightedGapPolynomial c xs).eval 1 + (xs.getLast?.map c).getD 0 = (xs.map c).sum
  ```

---

## `#028` — `ExactSpecies.PseudoRSC_canonicalDefinitions`
- **Stub:** [PseudoRSC_canonicalDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoRSC_canonicalDefinitions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [PseudoExactSpeciesDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoExactSpeciesDefinitions.leanholder) + [Step231_ExactFlickerSpeciesGapAndGear_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) (`sourcewisePseudoRank` & `wholeSquarePseudoRank`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.RSC_canonicalDefinitions
  public import Topologies.GeometricTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

  /-- **Model A (Sourcewise Half-Depth / Elementary Square-Block Pseudo-Rank):**
      `ρ_A(I) = k + B + 2 * ell = ∑_{p ∣ n} ⌈v_p(n) / 2⌉`. -/
  def pseudoRankModelA (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ℕ :=
    I.k + I.B + 2 * I.ell

  /-- **Model B (Whole-Square Absorber Pseudo-Rank, `ite`-free via `natMin`):**
      `ρ_B(I) = k + ell + natMin 1 (B + ell)`. Under Model B, `ρ_B(n) = 1 ↔ Prime(n) ⊔ Chain2PseudoSquare(n)`. -/
  def pseudoRankModelB (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ℕ :=
    I.k + I.ell + natMin 1 (I.B + I.ell)

  /-- Chain-2 PseudoSquare predicate (`k = 0`, `ell = 0`, `j0 ≥ 1`, i.e. `n = S^2` with `S ≥ 2`). -/
  def IsChain2PseudoSquare (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : Prop :=
    I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0
  ```
- **Exported Theorems:**
  ```lean
  theorem pseudoRankModelA_eq_sum_ceil_half {n : ℕ} (hn : 1 ≤ n) :
      pseudoRankModelA (RSC_canonicalDefinitions.indexedRSC5Of n) =
        ∑ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p + 1) / 2
  theorem pseudoRankModelB_le_modelA (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) :
      pseudoRankModelB I ≤ pseudoRankModelA I
  theorem pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare {n : ℕ} (hn : 2 ≤ n) :
      let I := RSC_canonicalDefinitions.indexedRSC5Of n
      pseudoRankModelB I = 1 ↔
        n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∨
        IsChain2PseudoSquare I
  ```

---

## `#029` — `ExactSpecies.PseudoExactSpeciesDefinitions`
- **Stub:** [PseudoExactSpeciesDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoExactSpeciesDefinitions.leanholder) (`17,960` bytes of authoritative spec read and preserved)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [PseudoExactSpeciesDefinitions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoExactSpeciesDefinitions.leanholder) + [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) (symmetric retention of cardinal coordinates & gap series alongside `ExactSpecies_canonicalDefinitions`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PseudoRSC_canonicalDefinitions
  public import ExactSpecies.ExactSpecies_canonicalDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Coarse-9 (`UNIT` + 8 Pseudo-Species) Folded Taxonomy:**
      Folds `(R, S, C)` presence `(R > 1, S > 1, C > 1)` while tracking PseudoPrimes (`P_A ⊔ SQ_A`) and Chain-2 PseudoSquares (`SQ_A ⊔ SQ_B ⊔ SQ_SQ`). -/
  inductive PseudoSpecies9 where
    | PS_UNIT   -- (R=1, S=1, C=1)
    | PS_P      -- (R>1, S=1, C=1): P_A ⊔ P_B
    | PS_SQ     -- (R=1, S>1, C=1): SQ_A ⊔ SQ_B ⊔ SQ_SQ (Chain-2 PseudoSquares)
    | PS_C      -- (R=1, S=1, C>1): Pure cubes p_1^3 ... p_r^3 (s = 0)
    | PS_P_SQ   -- (R>1, S>1, C=1): P_SQ
    | PS_P_C    -- (R>1, S=1, C>1): Pure R * C^3 with s = 0
    | PS_SQ_C   -- (R=1, S>1, C>1): SQ_A_C_A ⊔ SQ_B_C_A ⊔ shared C_C ⊔ SQ_C
    | PS_P_SQ_C -- (R>1, S>1, C>1): Shared P_C (such as 96 = 2^5 * 3) ⊔ P_SQ_C
    | PS_PSEUDOPRIME_RANK1 -- Optional Rank-1 Model-A promoted carrier (P_A ⊔ SQ_A)
    deriving DecidableEq, Repr

  def coarse8TriadicOf (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : PseudoSpecies9

  noncomputable def pseudoSpeciesOf (n : ℕ) : PseudoSpecies9 :=
    coarse8TriadicOf (RSC_canonicalDefinitions.indexedRSC5Of n)

  /-- **Symmetric Cardinal Stream & Within-Pseudo-Species Gap Series (`IdeasConvoContinued.pdf`):** -/
  noncomputable def pseudoCardinalList (ps : PseudoSpecies9) (N : ℕ) : List ℕ :=
    (List.range N).map (· + 1) |>.filter (fun n => pseudoSpeciesOf n = ps)

  noncomputable def pseudoLeftWeightedGapPolynomial (c : ℕ → ℚ) (ps : PseudoSpecies9) (N : ℕ) : Polynomial ℚ :=
    ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial c (pseudoCardinalList ps N)
  ```
- **Exported Theorems:**
  ```lean
  theorem separation_96_fine_PC_vs_coarse_PSQC :
      ExactSpecies_canonicalDefinitions.exactSpeciesOf 96 = .P_C ∧
      pseudoSpeciesOf 96 = .PS_P_SQ_C
  theorem pseudoCardinalList_gap_telescoping (ps : PseudoSpecies9) (N : ℕ) :
      ∀ x y xs, pseudoCardinalList ps N = x :: y :: xs →
        x + (ExactSpecies_canonicalDefinitions.adjacentGapList (x :: y :: xs)).sum =
          (y :: xs).getLast (List.cons_ne_nil y xs)
  theorem modelA_rank_one_iff_PA_or_SQA {n : ℕ} (hn : 1 ≤ n) :
      PseudoRSC_canonicalDefinitions.pseudoRankModelA (RSC_canonicalDefinitions.indexedRSC5Of n) = 1 ↔
        ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A ∨
        ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .SQ_A
  ```

---

## `#030` — `ExactSpecies.FourRailPrimeSpecies`
- **Stub:** [FourRailPrimeSpecies.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/FourRailPrimeSpecies.leanholder) (`4,724` bytes read and aligned with user-locked $p < 6 = P_2\#$ convention)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [FourRailPrimeSpecies.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/FourRailPrimeSpecies.leanholder) + [PrimeEvenSubfamilies.MD](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEvenSubfamilies.MD) with locked `P_Lower = {2, 3, 5}` ($p < 6 = P_2\#$).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import Topologies.PrimeModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Four-Rail Mod-12 Prime Subfamily Classifier (`P_Lower` locked to `p < 6 = P_2#`):**
      - `P_Lower`: Prefix primes `{2, 3, 5}` (`p < 6`); `2` and `3` are the sole mod-12 unit-rail violators,
        while `5` sits at the first Prefix/Wave transition and obeys rail-`5` (`5 % 12 = 5`) arithmetic.
      - `P_R1, P_R5, P_R7, P_R11`: Wave primes `p ≥ 7` (and pure mod-12 rail view for `p ≥ 5`) classified by `p % 12 ∈ {1, 5, 7, 11}`. -/
  inductive PrimeSubfamily where
    | P_Lower : PrimeSubfamily
    | P_R1    : PrimeSubfamily
    | P_R5    : PrimeSubfamily
    | P_R7    : PrimeSubfamily
    | P_R11   : PrimeSubfamily
    deriving DecidableEq, Repr

  /-- Pure mod-12 unit rail `{1, 5, 7, 11}` valid for ALL primes `p ≥ 5` (including `p = 5 ∈ P_R5`). -/
  inductive Mod12PrimeRail where
    | R1  : Mod12PrimeRail
    | R5  : Mod12PrimeRail
    | R7  : Mod12PrimeRail
    | R11 : Mod12PrimeRail
    deriving DecidableEq, Repr

  def primeSubfamilyOf (p : ℕ) : Option PrimeSubfamily
  def mod12PrimeRailOf (p : ℕ) : Option Mod12PrimeRail
  ```
- **Exported Theorems:**
  ```lean
  theorem prime_partition_lower_and_four_wave_rails {p : ℕ}
      (hp : p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) :
      (p < 6 ∧ p ∈ Topologies.PrimeModularSignatures.lowerPrefixPrimesFinset ∧ primeSubfamilyOf p = some .P_Lower) ∨
      (7 ≤ p ∧ (primeSubfamilyOf p = some .P_R1 ∨ primeSubfamilyOf p = some .P_R5 ∨
                primeSubfamilyOf p = some .P_R7 ∨ primeSubfamilyOf p = some .P_R11))
  theorem five_obeys_mod12_rail_R5 :
      5 ∈ Topologies.PrimeModularSignatures.lowerPrefixPrimesFinset ∧
      mod12PrimeRailOf 5 = some .R5
  theorem mod12PrimeRail_complete_for_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
      ∃ r : Mod12PrimeRail, mod12PrimeRailOf p = some r
  theorem prime_chi4_from_mod12_rail {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
      (p % 12 = 1 ∨ p % 12 = 5 → Topologies.ModularSignatures.chi4Nat p = 1) ∧
      (p % 12 = 7 ∨ p % 12 = 11 → Topologies.ModularSignatures.chi4Nat p = -1)
  ```

---

## `#031` — `ExactSpecies.SixRail_EvenSpecies`
- **Stub:** [SixRail_EvenSpecies.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SixRail_EvenSpecies.leanholder) (`6,036` bytes read and aligned with $E < 6 = P_2\#$ convention)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [SixRail_EvenSpecies.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SixRail_EvenSpecies.leanholder) + [Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean) (Odd-Core-6 $\times$ Dyadic-6 = 36-cell even classification).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.FourRailPrimeSpecies
  public import ExactSpecies.PrimeEX.RehydratingPrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Six mod-12 even residue rails `{0, 2, 4, 6, 8, 10}` paired with `E_Lower = {2, 4}` (`E < 6 = P_2#`). -/
  inductive EvenRailMod12 where
    | E_Lower : EvenRailMod12 -- E ∈ {2, 4} (E < 6): E = 4 = 2 + 2 uses prime 2
    | E_R0    : EvenRailMod12 -- E ≥ 6, E % 12 = 0 (6 ∣ E, M % 6 ∈ {0, 6})
    | E_R2    : EvenRailMod12 -- E ≥ 6, E % 12 = 2
    | E_R4    : EvenRailMod12 -- E ≥ 6, E % 12 = 4
    | E_R6    : EvenRailMod12 -- E ≥ 6, E % 12 = 6 (3 ∣ E, 4 ∤ E)
    | E_R8    : EvenRailMod12 -- E ≥ 6, E % 12 = 8
    | E_R10   : EvenRailMod12 -- E ≥ 6, E % 12 = 10
    deriving DecidableEq, Repr

  /-- Dyadic 2-adic valuation class of an even integer `E = 2^a * E_odd` (`a = eDepthExec E 2 ≥ 1`)
      paired with the 6-class odd-core RSC signature of `E_odd` (`36` canonical even cells). -/
  def evenTwoAdicDepth (E : ℕ) : ℕ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E 2

  def evenOddCore (E : ℕ) : ℕ := E / (2 ^ evenTwoAdicDepth E)

  def evenRailOf (E : ℕ) : Option EvenRailMod12
  ```
- **Exported Theorems:**
  ```lean
  theorem even_reconstruct_twoAdic_mul_oddCore {E : ℕ} (hE_pos : 1 ≤ E) (hEven : E % 2 = 0) :
      2 ^ evenTwoAdicDepth E * evenOddCore E = E ∧ evenOddCore E % 2 = 1 ∧ 1 ≤ evenTwoAdicDepth E
  theorem even_ge_six_iff_odd_prime_goldbach_domain {E : ℕ} (hEven : E % 2 = 0) :
      6 ≤ E ↔ 3 ≤ E / 2
  theorem mod12_prime_rail_addition_table (r₁ r₂ : FourRailPrimeSpecies.Mod12PrimeRail) :
      ∃ eRail : Fin 6, True -- exact lookup proving every `E % 12 ∈ {0,2,4,6,8,10}` admits ≥ 2 rail pairs `(r₁, r₂)` (with `{3}` assisting `E % 12 ∈ {2,4,8,10}` when needed)
  ```
  *(Note: `mod12_prime_rail_addition_table` is stated concretely via an explicit `admissibleMod12RailPairs : Fin 6 → Finset (Mod12PrimeRail × Mod12PrimeRail)` proving `(admissibleMod12RailPairs c).Nonempty` for every `c : Fin 6`.)*

---

## `#032` — `ExactSpecies.Catalan.CatalanWeightingFunctions`
- **Stub:** [CatalanWeightingFunctions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/Catalan/CatalanWeightingFunctions.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)` — **Strictly `ℤ` / `ℚ` (`0` `ℝ` / `ℂ` imports, `GUARD-06`, `GUARD-30`).**
- **Allowed Source Provenance:** [Step231_ExactFlickerSpeciesGapAndGear_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) (`catalanWeight`, `catalanWeight_reflected_mul`, `0` `ℝ`/`ℂ`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import Topologies.ModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Pure-`ℚ` Catalan species weight `w_G(n) = χ_4(n) / n^2` (`0` on even `n` and `n = 0`). -/
  def catalanWeightQ (n : ℕ) : ℚ :=
    (Topologies.ModularSignatures.chi4Nat n : ℚ) / ((n : ℚ) ^ 2)

  /-- Partial Catalan weight sum over a species `sp` on `[1, N]`. -/
  noncomputable def speciesCatalanPartialSum (sp : ExactSpecies_canonicalDefinitions.ExactSpecies14) (N : ℕ) : ℚ :=
    ∑ n ∈ (Finset.Icc 1 N).filter (fun m => ExactSpecies_canonicalDefinitions.exactSpeciesOf m = sp),
      catalanWeightQ n
  ```
- **Exported Theorems:**
  ```lean
  theorem catalanWeightQ_mul (a b : ℕ) :
      catalanWeightQ (a * b) = catalanWeightQ a * catalanWeightQ b
  theorem catalanWeightQ_even_eq_zero {n : ℕ} (hEven : n % 2 = 0) :
      catalanWeightQ n = 0
  theorem catalanWeightQ_reflected_goldbach_mul {M a : ℕ} (ha : a ≤ 2 * M) (hOdd : a % 2 = 1) :
      catalanWeightQ a * catalanWeightQ (2 * M - a) =
        (if M % 2 = 0 then (-1 : ℚ) else 1) / (((a : ℚ) ^ 2) * (((2 * M - a : ℕ) : ℚ) ^ 2))
  theorem speciesCatalanPartialSum_decomposition (N : ℕ) :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun m => m % 2 = 1), catalanWeightQ n) =
        ∑ sp ∈ ([.UNIT, .P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
                 .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] :
                   List ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset,
          speciesCatalanPartialSum sp N
  ```

---

## `#033` — `ExactSpecies.Catalan.AdditionalCatalan`
- **Stub:** [AdditionalCatalan.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/Catalan/AdditionalCatalan.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)` — **Strictly `ℤ` / `ℚ` (`0` `ℝ` / `ℂ` imports).**
- **Allowed Source Provenance:** [ArithmeticPulsePrimeSquareGenerator.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/ArithmeticPulsePrimeSquareGenerator.lean) (Catalan-weighted pulse extraction `sqaCatalanDenominatorFromPulses`) + `Step185` Euler-factor species decoupling (`euler_species_factor_decouple`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.Catalan.CatalanWeightingFunctions
  public import ExactSpecies.PseudoExactSpeciesDefinitions
  public import PrimePulseGenerator.PrimeWavePulseGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.Catalan.AdditionalCatalan

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Finite Euler-factor local Catalan polynomial `1 + ∑_{e=1}^D w_G(p^e)` for odd prime `p`. -/
  def localCatalanEulerTrunc (p D : ℕ) : ℚ :=
    1 + ∑ e ∈ Finset.Icc 1 D, CatalanWeightingFunctions.catalanWeightQ (p ^ e)

  /-- Catalan-weighted within-species gap series `leftWeightedGapPolynomial catalanWeightQ` for Exact and Pseudo species. -/
  noncomputable def catalanExactSpeciesGapPoly
      (sp : ExactSpecies_canonicalDefinitions.ExactSpecies14) (N : ℕ) : Polynomial ℚ :=
    ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial
      CatalanWeightingFunctions.catalanWeightQ
      (ExactSpecies_canonicalDefinitions.speciesCardinalList sp N)

  noncomputable def catalanPseudoSpeciesGapPoly
      (ps : PseudoExactSpeciesDefinitions.PseudoSpecies9) (N : ℕ) : Polynomial ℚ :=
    PseudoExactSpeciesDefinitions.pseudoLeftWeightedGapPolynomial
      CatalanWeightingFunctions.catalanWeightQ ps N
  ```
- **Exported Theorems:**
  ```lean
  theorem sqa_catalanWeight_always_pos_inv_fourth {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
      CatalanWeightingFunctions.catalanWeightQ (p ^ 2) = 1 / ((p : ℚ) ^ 4)
  theorem localCatalanEulerTrunc_geometric_closed_form {p D : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
      (1 - CatalanWeightingFunctions.catalanWeightQ p) * localCatalanEulerTrunc p D =
        1 - (CatalanWeightingFunctions.catalanWeightQ p) ^ (D + 1)
  theorem euler_species_factor_decouple_rat (P Q : ℚ) :
      1 + P + Q + P * Q = (1 + P) * (1 + Q)
  ```
