# Stage 1 Specsheet — `Topologies/` (`15` Modules: `#001`–`#015`)

- **Folder:** [Topologies/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies) (`4` modules in `Domains/` + `11` root modules)
- **Stage Role (Spatial, Geometric, Modular & Arithmetic Procession Spaces):**
  In 5UP / 5iBER architecture ([InitialIntendedStructureNotes.txt](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/InitialIntendedStructureNotes.txt#L75)), `Topologies/` defines the **spatial, geometric, and arithmetic coordinate spaces and Processions (`P_α : I_α → S_α`)** over the shared cardinal baseplate `X = N` in which integers, composites, and waves are embedded — **even for exploratory/comparative processions retained as reference coordinate spaces**:
  1. **Prime-Free V4 `UnitProcession` & `InverseProcession` (`#002`, `#007`):** `(N, Y_U(N), Z_U(N))` and `(N, Z_U(N), Y_U(N))` built from `detectionZeroSupport N = {2 ≤ d ≤ ⌊√N⌋ | N % d = 0}` without presupposing a prime list (`C01`–`C15`, `inverse_truncation`, `1 ↦ (1,1,1)` convention).
  2. **`OmegaProcession`, Exponent Fibers & Exact Factor-State `(Ω, ω, Δ, τ, λ)` (`#003`, `#006`):** `C14` (`V_N(b) ↔ L_e(N)`), `T5` (`Δ = Ω - ω`), sorted exponent partition `λ(N)`, and the disjoint 7-class composite taxonomy (`2026-10-05` §§2, 6–7).
  3. **`ScaleInvariantProcession` & Recursive Base-`B` Quotient Procession (`#005`):** Dyadic shells `(N, ⌊log_2 N⌋, N - 2^{⌊log_2 N⌋})` + `AffineScaleRel` & `quotientIter`.
  4. **New Comparative `GeometricLPFRailProcession` (`#007`):** `W(X) = 2(X + lpf(X))`, combined state `C(n) = (X, Y, Z, W, Ω, ω)`, slope-2 LPF rails `W = 2X + 2p` born at `X = p^2` with rail age `R_p(n) = n - p^2`, prime line `W = 4X`, and composite envelope (`T1`–`T4`, `2026-10-05` §§4–5).
  5. **`ModularProcession`, Lossless `QRCoordinate` Direct/Cross-Field Space & `TotientProcession` (`#008`):** `(N, ⌊N/F⌋, N mod F)`, `mod5DProcessionChart`, carry/borrow/rebase/cross-modulus `QRCoordinate` arithmetic, and `(N, φ(N), N / φ(N) ∈ ℚ)`.
  6. **`SquaresProcession` (`Procession of Squares`) & Square/Cube Shells (`#009`):** Prime-free `Y_□(N) = max ({1} ∪ detectionZeroSupport N)`, `Z_□(N) = N / Y_□(N)`, `C06`–`C07` square diagonal `Y_□ = Z_□ ↔ N = t^2`, `T9` prime-power ladder `(p^{⌊k/2⌋}, p^{⌈k/2⌉})`, and shell offset `s(n) = n - ⌊√n⌋^2`.
  7. **`CoordinateGridTopology` & Diagonal Modular Stack Shear (`#010`):** Prefix `[1, A) ⊔ ⨆_{t ≥ 1} [tA, (t+1)A)`, diagonal stack shear `diagX A p m = A + (m - p)` (`(A - p) % m = m - p`), and 6D Squarorial lift `alpha6DLift`.
  8. **`FullModularSignature` (`FMS`) vs. `PrimeModularSignature` (`PMS`) & Zero Surplus `Σ_0(n)` (`#011`, `#012`):** Complete `(Q, r)` signatures across all integer vs. prime fibers, proper zero counts `|F_0^*(n)| = τ(n) - 2` (`T7`) and `|P_0^*(n)| = ω(n)` (`T6`), and the **Semiprime Zero-Surplus Theorem `T8`** (`Σ_0(n) = 0 ↔ Ω(n) = 2` for composite `n ≥ 4`).
  9. **`GUARD-44` Wave-Shear Quotient CRT Guard (`#013`) & Complete 14-Procession `5UP` / `19UP` / `5iBER` Registry (`#014`):** Adds `ProximityProcession`, `PartitionProcession`, `SqrtPrimeBoundaryProcession`, `LeastOddFactorProcession`, `MidpointPrimeProcession`, `ComplementaryProcession`, dual `gpfProcessionChart`, `UnionSetBaseplate`, `NumericSignature5UP`, and `FiberEmbeddedRelation` (`5iBER`).
- **Quarantine Summary:** `13` Main Discrete Backbone modules (`quarantined_rc: false`); `2` Quarantined Analytic modules (`#004` `Topologies.Domains.RealNumbers`, `#015` `Topologies.ComplexExtensionTopology`, `quarantined_rc: true`).

---

## Canonical 14-Procession Spatial Map Across `Topologies/`

| # | Canonical Procession / Signature | Coordinate Rule `P_α : I_α → S_α` | Producer Module in `Topologies/` |
|---:|:---|:---|:---|
| 1 | `UnitProcession` | `N ↦ (N, unitYV4 N, unitZV4 N) = (N, lpf(N), N / lpf(N))` (`1 ↦ (1,1,1)`) | `#002` `Domains.PvenDomains` (& `#007`) |
| 2 | `SquaresProcession` *(Procession of Squares)* | `N ↦ (N, squareYV4 N, squareZV4 N)` where `Y_□ = max {d ∣ N : 1 ≤ d ≤ ⌊√N⌋}` | `#009` `GeometricTopologies` |
| 3 | `InverseProcession` | `N ↦ (N, inverseYV4 N, inverseZV4 N) = (N, N / lpf(N), lpf(N))` | `#002` `Domains.PvenDomains` (& `#007`) |
| 4 | `ModularProcession` | `(N, F) ↦ (N, ⌊N / F⌋, N mod F)` (`QRCoordinate` + `mod5DProcessionChart`) | `#008` `ModularTopologies` |
| 5 | `TotientProcession` | `N ↦ (N, φ(N), (N : ℚ) / φ(N))` (exact reduced rational reciprocal density) | `#008` `ModularTopologies` |
| 6 | `ProximityProcession` | `N ↦ (N, N - P_prev(N), P_next(N) - N)` (`Y + Z` = enclosing prime gap) | `#014` `FiveUP_19UPSpace` |
| 7 | `OmegaProcession` | `N ↦ (N, Ω(N), ω(N))` + `Δ(N) = Ω - ω`, `τ(N)`, and partition `λ(N)` | `#003` `Domains.ExactExponentDomains_PrimeEx` |
| 8 | `PartitionProcession` | `(E, R ∈ ℚ) ↦ (E, R, K_min)` around fracture anchors `(1/2 ± R)E` | `#014` `FiveUP_19UPSpace` |
| 9 | `ScaleInvariantProcession` | `N ↦ (N, ⌊log_2 N⌋, N - 2^{⌊log_2 N⌋})` (+ base-`B` `AffineScaleRel` / `quotientIter`) | `#005` `PureBaseN` |
| 10 | `SqrtPrimeBoundaryProcession` *(19UP)* | `E ↦ Option (min {p ∣ E : Prime p ∧ p > ⌊√E⌋}, E - Y)` | `#014` `FiveUP_19UPSpace` |
| 11 | `LeastOddFactorProcession` *(19UP)* | `E ↦ Option (min {p ∣ E : Prime p ∧ p > 2}, E - W)` | `#014` `FiveUP_19UPSpace` |
| 12 | `MidpointPrimeProcession` *(19UP)* | `E ↦ (E, S = min {p : Prime p ∧ p > E/2}, E - S)` | `#014` `FiveUP_19UPSpace` |
| 13 | `ComplementaryProcession` | `(E, p) ↦ (E, p, E - p)` layered over `3 ≤ p ≤ E / 2` | `#014` `FiveUP_19UPSpace` |
| 14 | `GeometricLPFRailProcession` *(2026-10-05)* | `n ↦ (n, W = 2(n + lpf(n)), Ω(n), ω(n))` (slope-`2` LPF rails born at `p^2`) | `#007` `ArithmeticTopologies` |
| — | `FullModularSignature` (`FMS`) | `m ∈ [2, n] ↦ (⌊n/m⌋, n mod m)` + `properFMSZeroSet` (`|F_0^*| = τ - 2`) | `#011` `ModularSignatures` |
| — | `PrimeModularSignature` (`PMS`) | `p prime ↦ (⌊n/p⌋, n mod p)` + `Σ_0(n) = |F_0^*| - |P_0^*|` (`Σ_0 = 0 ↔ Ω = 2`) | `#012` `PrimeModularSignatures` |

---

## `#001` — `Topologies.Domains.NaturalNumbers`
- **Live Module:** [NaturalNumbers.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/NaturalNumbers.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Topology.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Coordinates/Topology.lean) (Tier 1, `0` `omega`), [SquareOnsetWaveSumBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/SquareOnsetWaveSumBridge_v1.lean) (`natMin`, `sumFromTo`), `Step256a` (`isqrtExec`), and `5UP Procession Registry` §7 (`ProcessionMap`, `UnionSetBaseplate`).
- **Exact Module Header:**
  ```lean
  module

  public import Mathlib.Topology.Order
  public import Mathlib.Data.Finset.Basic
  public import Mathlib.Order.Interval.Finset.Nat
  public import Mathlib.Data.Finset.Prod
  public import Mathlib.Data.Finset.Sort
  public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
  public import Mathlib.Algebra.Order.Field.Rat
  public import Mathlib.Tactic.Linarith
  public import Mathlib.Tactic.Ring
  public import Mathlib.Tactic.NormNum

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.NaturalNumbers

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Extensible typed 5UP Procession interface `P_α : Index → State` (`5UP Registry` §7). -/
  abbrev ProcessionMap (Index State : Type) : Type := Index → State

  /-- Shared cardinal baseplate `X = N` (`UnionSets` alignment carrier over `[lo, hi]`). -/
  structure UnionSetBaseplate where
    carrier : Finset ℕ

  /-- Branch-free `ℕ` minimum (`GUARD-31`) and maximum. -/
  def natMin (a b : ℕ) : ℕ := a - (a - b)
  def natMax (a b : ℕ) : ℕ := a + (b - a)

  /-- Structural-recursion base-2 integer logarithm `⌊log_2 n⌋` (`0` for `n ≤ 1`) for exact dyadic shells. -/
  def ilog2ExecAux : ℕ → ℕ → ℕ
    | 0, _ => 0
    | fuel + 1, n => if 2 ≤ n then 1 + ilog2ExecAux fuel (n / 2) else 0

  def ilog2Exec (n : ℕ) : ℕ := ilog2ExecAux n n

  /-- $O(\log n)$ binary-halving integer square root `⌊√n⌋` (`GUARD-40`, `Step256a` pattern, reducible by `rfl` without `maxRecDepth` blowup). -/
  def isqrtLoop (n lo hi : ℕ) : ℕ → ℕ
    | 0 => lo
    | fuel + 1 =>
      cond (Nat.ble hi lo) lo
        (let mid := (lo + hi + 1) / 2
         cond (Nat.ble (mid * mid) n)
           (isqrtLoop n mid hi fuel)
           (isqrtLoop n lo (mid - 1) fuel))

  def isqrtExec (n : ℕ) : ℕ :=
    cond (Nat.ble n 1) n (isqrtLoop n 1 n (ilog2Exec n + 2))

  /-- Linear structural-recursion interval sum `∑_{m = a}^{a + len - 1} f m` (`GUARD-33`). -/
  def sumFromTo (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
    | 0 => 0
    | len + 1 => sumFromTo f a len + f (a + len)

  /-- Strictly positive natural carrier `{n : ℕ | 1 ≤ n}` and discrete clopen fiber chart. -/
  def NatPosSet : Set ℕ := {n : ℕ | 1 ≤ n}

  structure DiscreteFiberChart where
    memBool : ℕ → Bool
    carrier : Set ℕ := {n : ℕ | memBool n = true}
  ```
- **Exported Theorems:**
  ```lean
  theorem natMin_le_left (a b : ℕ) : natMin a b ≤ a
  theorem natMin_le_right (a b : ℕ) : natMin a b ≤ b
  theorem le_natMin_iff {c a b : ℕ} : c ≤ natMin a b ↔ c ≤ a ∧ c ≤ b
  theorem natMin_eq_min (a b : ℕ) : natMin a b = min a b
  theorem isqrtExec_spec (n : ℕ) :
      isqrtExec n * isqrtExec n ≤ n ∧ n < (isqrtExec n + 1) * (isqrtExec n + 1)
  theorem isqrtExec_eq_sqrt (n : ℕ) : isqrtExec n = Nat.sqrt n
  theorem ilog2Exec_spec {n : ℕ} (hn : 1 ≤ n) :
      2 ^ ilog2Exec n ≤ n ∧ n < 2 ^ (ilog2Exec n + 1)
  theorem sumFromTo_succ (f : ℕ → ℕ) (a len : ℕ) :
      sumFromTo f a (len + 1) = sumFromTo f a len + f (a + len)
  theorem discreteFiberChart_isClopen [TopologicalSpace ℕ] [DiscreteTopology ℕ]
      (C : DiscreteFiberChart) : IsClopen C.carrier
  ```

---

## `#002` — `Topologies.Domains.PvenDomains`
- **Live Module:** [PvenDomains.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/PvenDomains.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:**
  - **Prime-Free V4 Zero Support & Unit/Inverse Procession Constructors (`C01`–`C05`, `C08`–`C13`, `C15`):** [FactorialModularZeroSupport.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/FactorialModularZeroSupport.lean), [V4ZeroSupport.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/V4ZeroSupport.lean) (Tier 1, `0` `omega`!), [UnitModularProcessionCompatibility.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/UnitModularProcessionCompatibility.lean), [Topology.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Coordinates/Topology.lean), [UnitProgression.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Coordinates/UnitProgression.lean), and [InverseProcession.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Coordinates/InverseProcession.lean) (`inverse_truncation`, Tier 1 `0` `omega`!).
  - **Relational First-Ownership:** [FactorialFirstOwnerDefs.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/FactorialFirstOwnerDefs.lean) (Tier 1, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers
  public import Mathlib.Data.Nat.Prime.Basic
  public import Mathlib.Algebra.Squarefree.Basic
  public import Mathlib.Tactic.NormNum.Prime

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.PvenDomains

  @[expose] public section
  ```
- **Exported Definitions & Types (Prime-Free V4 Zero Support, `UnitProcession` & `InverseProcession`):**
  ```lean
  /-- Primitive quotient/remainder coordinate `(⌊n / d⌋, n mod d)` (`FactorialModularZeroSupport`). -/
  def modularCoordinate (n d : ℕ) : ℕ × ℕ := (n / d, n % d)

  /-- All nonunit integer moduli `[2, n]` (including terminal modulus `n`) and √`n` detection domain `[2, isqrtExec n]`. -/
  def fullModularDomain (n : ℕ) : Finset ℕ := Finset.Icc 2 n
  def detectionDomain (n : ℕ) : Finset ℕ := Finset.Icc 2 (NaturalNumbers.isqrtExec n)

  /-- All-integer zero-residual supports (constructed with **zero** prime list or `Nat.Prime` presupposition). -/
  def fullZeroSupport (n : ℕ) : Finset ℕ :=
    (fullModularDomain n).filter (fun d => (modularCoordinate n d).2 == 0)

  def detectionZeroSupport (n : ℕ) : Finset ℕ :=
    (detectionDomain n).filter (fun d => (modularCoordinate n d).2 == 0)

  /-- **Prime-Free V4 `UnitProcession` (`#1` in 5UP Registry):**
      `unitYV4 n = min(detectionZeroSupport n)` if nonempty else `n` (with `1 ↦ 1`), `unitZV4 n = n / unitYV4 n`. -/
  def unitYV4 (n : ℕ) : ℕ :=
    if n ≤ 1 then 1
    else if h : (detectionZeroSupport n).Nonempty then (detectionZeroSupport n).min' h else n

  def unitZV4 (n : ℕ) : ℕ := if n == 0 then 0 else n / unitYV4 n

  def unitProcessionChart (n : ℕ) : ℕ × ℕ × ℕ := (n, unitYV4 n, unitZV4 n)

  /-- **Prime-Free V4 `InverseProcession` (`#3` in 5UP Registry, LPF-Floor Spatial Orientation):**
      `inverseYV4 n = n / lpf(n)` (remaining/greatest factor), `inverseZV4 n = lpf(n)` (structural Z-floor). -/
  def inverseYV4 (n : ℕ) : ℕ := unitZV4 n
  def inverseZV4 (n : ℕ) : ℕ := unitYV4 n

  def inverseProcessionChart (n : ℕ) : ℕ × ℕ × ℕ := (n, inverseYV4 n, inverseZV4 n)

  /-- Relational first-owner predicate, full owner layers `E_d(n)`, √`n` bounded extraction `X_det(n)`,
      high-prime survivors `S_surv(n)`, and raw P-ven divisibility rays `P_d`. -/
  def IsFirstOwner (m d : ℕ) : Prop :=
    2 ≤ d ∧ d ∣ m ∧ ∀ j : ℕ, 2 ≤ j → j < d → ¬ (j ∣ m)

  instance instDecidableIsFirstOwner (m d : ℕ) : Decidable (IsFirstOwner m d) :=
    decidable_of_iff
      (2 ≤ d ∧ d ∣ m ∧ ∀ j ∈ Finset.Ico 2 d, ¬ (j ∣ m))
      ⟨fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j h2 hlt => hj j (Finset.mem_Ico.mpr ⟨h2, hlt⟩)⟩,
       fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j hmem =>
         hj j (Finset.mem_Ico.mp hmem).1 (Finset.mem_Ico.mp hmem).2⟩⟩

  def firstOwnerLayerFinset (n d : ℕ) : Finset ℕ :=
    (Finset.Icc 2 n).filter (fun m => IsFirstOwner m d)

  def extractedCompositeSet (n : ℕ) : Finset ℕ :=
    (Finset.Icc 2 (NaturalNumbers.isqrtExec n)).biUnion (firstOwnerLayerFinset n)

  def highStageSurvivorSet (n : ℕ) : Finset ℕ :=
    (Finset.Icc 2 n) \ extractedCompositeSet n

  def pvenRaySet (d : ℕ) : Set ℕ := {m : ℕ | 1 ≤ m ∧ d ∣ m}
  ```
- **Exported Theorems (`C01`–`C05`, `C08`–`C12`, `C15` & `inverse_truncation`):**
  ```lean
  /-- `C01`: Detection zero support is nonempty iff `n ≥ 2` is composite. -/
  theorem c01_detectionZeroSupport_nonempty_iff_composite {n : ℕ} (hn : 2 ≤ n) :
      (detectionZeroSupport n).Nonempty ↔ ¬ Nat.Prime n
  /-- `C02` & `C03`: Prime-free `unitYV4` equals the unique first owner AND `Nat.minFac` (`C15` adapter). -/
  theorem c03_unitYV4_eq_minFac_and_unitZV4_eq_div {n : ℕ} (hn : 2 ≤ n) :
      unitYV4 n = n.minFac ∧ unitZV4 n = n / n.minFac ∧ unitYV4 n * unitZV4 n = n
  /-- `C04`: Prime terminal equivalences across detection support, Unit Y, and Unit Z. -/
  theorem c04_prime_iff_unit_terminal {n : ℕ} (hn : 2 ≤ n) :
      (Nat.Prime n ↔ detectionZeroSupport n = ∅) ∧
      (detectionZeroSupport n = ∅ ↔ unitYV4 n = n) ∧
      (unitYV4 n = n ↔ unitZV4 n = 1)
  /-- `C05`: Inverse Procession compatibility & Geometric Truncation Lemma (`InverseProcession.lean`). -/
  theorem c05_inverseProcession_truncation {n : ℕ} (hn : 2 ≤ n) (h_comp : 2 ≤ inverseYV4 n) :
      inverseZV4 n ≤ (inverseYV4 n).minFac
  /-- `C08`–`C10`: Full owner layer correspondence, pairwise disjointness, and prime-stage nonemptiness. -/
  theorem c08_c10_ownerLayer_laws {n d j m : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) (hm2 : 2 ≤ m) :
      (m ∈ firstOwnerLayerFinset n d ↔ m ≤ n ∧ unitYV4 m = d) ∧
      (d ≠ j → Disjoint (firstOwnerLayerFinset n d) (firstOwnerLayerFinset n j)) ∧
      ((firstOwnerLayerFinset n d).Nonempty ↔ Nat.Prime d)
  /-- `C11`–`C12`: √`n` extraction covers all composites, leaving strictly primes `⌊√n⌋ < p ≤ n`. -/
  theorem c12_highStageSurvivorSet_eq_primes_above_sqrt (n : ℕ) :
      highStageSurvivorSet n =
        (Finset.Icc 2 n).filter (fun p => NaturalNumbers.isqrtExec n < p ∧ Nat.Prime p)
  ```

---

## `#003` — `Topologies.Domains.ExactExponentDomains_PrimeEx`
- **Live Module:** [ExactExponentDomains_PrimeEx.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/ExactExponentDomains_PrimeEx.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** `Unit Procession Compatibility` `C14` (`V_N(b) ↔ L_e(N)`), `Step255a` (`eDepthExec`), `Step72` (`primeEXChart`), and `2026-10-05` §§2, 7, 9 (`OmegaProcession`, `(Ω, ω, Δ, τ, λ)`, and **T5**).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.PvenDomains

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx

  @[expose] public section
  ```
- **Exported Definitions & Types (`OmegaProcession`, Exponent Fibers & Partition `λ`):**
  ```lean
  /-- Vertical exponent stack `V_N(b) = {e ∈ [1, N] | b^e ∣ N}` and horizontal base layer `L_e(N) = {b ∈ [2, N] | b^e ∣ N}` (`C14`). -/
  def verticalExponentFiber (N b : ℕ) : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun e => b ^ e ∣ N)

  def horizontalPowerLayer (e N : ℕ) : Finset ℕ :=
    (Finset.Icc 2 N).filter (fun b => b ^ e ∣ N)

  /-- Fuel-bounded exact base-power divisibility depth `eDepthExec n x = max {e : x^e ∣ n}` (`PEX7`/`PEX8`, valid for prime OR composite `x ≥ 2`). -/
  def eDepthAux (p : ℕ) : ℕ → ℕ → ℕ
    | 0, _ => 0
    | fuel + 1, m =>
      if 2 ≤ p ∧ 1 ≤ m ∧ m % p = 0 then 1 + eDepthAux p fuel (m / p) else 0

  def eDepthExec (n p : ℕ) : ℕ := eDepthAux p n n

  /-- Fuel-bounded integer logarithmic height ceiling `eMaxExec n x = ⌊log_x n⌋` (`PEX7`/`PEX8`, distinct from `eDepthExec`: e.g. `eDepthExec 360 2 = 3` vs. `eMaxExec 360 2 = 8`). -/
  def eMaxAux (x : ℕ) : ℕ → ℕ → ℕ
    | 0, _ => 0
    | fuel + 1, m =>
      if 2 ≤ x ∧ x ≤ m then 1 + eMaxAux x fuel (m / x) else 0

  def eMaxExec (n x : ℕ) : ℕ := eMaxAux x n n

  def eDepthOpt (n x : ℕ) : Option ℕ :=
    if n == 0 || x < 2 then none else some (eDepthExec n x)

  def eMaxOpt (n x : ℕ) : Option ℕ :=
    if n == 0 || x < 2 then none else some (eMaxExec n x)

  /-- **Canonical `PEX1` 4-Field (`Q, r, eQ, er`) & `PEX7`/`PEX8` 6-Field `(Q, r, eQ, er, eDepth, eMax)` PrimeEX Coordinates (`2 ≤ x` prime or composite):** -/
  structure PrimeEXCoord4 where
    Q : ℕ
    r : ℕ
    eQ : ℕ
    er : ℕ
    deriving DecidableEq, Repr

  structure PrimeEXSixField where
    Q : ℕ
    r : ℕ
    eQ : ℕ
    er : ℕ
    eDepth : Option ℕ
    eMax : Option ℕ
    deriving DecidableEq, Repr

  def encodePrimeEX4 (N x : ℕ) : PrimeEXCoord4 :=
    ⟨N / x, N % x, (N / x) / x, (N / x) % x⟩

  def encodePrimeEX6 (N x : ℕ) : PrimeEXSixField :=
    ⟨N / x, N % x, (N / x) / x, (N / x) % x, eDepthOpt N x, eMaxOpt N x⟩

  /-- PrimeEX Quotient–Residual–Valuation 3D chart `(⌊n/p⌋, n mod p, v_p(n))` (`Step72` Class 6). -/
  def primeEXChart (n p : ℕ) : ℕ × ℕ × ℕ := (n / p, n % p, eDepthExec n p)

  /-- Combined horizontal-owner + vertical-exponent fiber `{(m, b, e) | IsFirstOwner m d ∧ b^e ∣ m}` (`Native Prime Gen` §11). -/
  def ownerExponentFiberFinset (N d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 2 N ×ˢ (Finset.Icc 2 N ×ˢ Finset.Icc 1 N)).filter
      (fun mbe => PvenDomains.IsFirstOwner mbe.1 d ∧ (mbe.2.1 ^ mbe.2.2) ∣ mbe.1)

  /-- Computable prime divisor support `{p ∈ [2, n] | detectionZeroSupport p = ∅ ∧ p ∣ n}` (`C04` prime-free V4 detector). -/
  def primeDivisorSupport (n : ℕ) : Finset ℕ :=
    (Finset.Icc 2 n).filter (fun p => (PvenDomains.detectionZeroSupport p == ∅) && (n % p == 0))

  /-- **`OmegaProcession` (`#7` in 5UP Registry) & Canonical Factor-State `(Ω, ω, Δ, τ, λ)` (`2026-10-05` §2 & §7):** -/
  def bigOmega (n : ℕ) : ℕ :=
    ∑ p ∈ primeDivisorSupport n, eDepthExec n p

  def smallOmega (n : ℕ) : ℕ :=
    (primeDivisorSupport n).card

  def repeatIndexDelta (n : ℕ) : ℕ :=
    bigOmega n - smallOmega n

  def divisorCountTau (n : ℕ) : ℕ :=
    ∏ p ∈ primeDivisorSupport n, (eDepthExec n p + 1)

  /-- Descending-sorted exponent partition `λ(n) = (e_1 ≥ e_2 ≥ ... ≥ e_r)` separating `p^2 q^2 ↦ [2,2]` from `p^3 q ↦ [3,1]`. -/
  def exponentPartitionLambda (n : ℕ) : List ℕ :=
    ((((primeDivisorSupport n).sort (· ≤ ·)).map (fun p => eDepthExec n p)).mergeSort (· ≤ ·)).reverse

  def omegaProcessionChart (n : ℕ) : ℕ × ℕ × ℕ :=
    (n, bigOmega n, smallOmega n)
  ```
- **Exported Theorems (`C14` & `T5`):**
  ```lean
  theorem mem_primeDivisorSupport_iff {n p : ℕ} (hn : 1 ≤ n) :
      p ∈ primeDivisorSupport n ↔ Nat.Prime p ∧ p ∣ n
  theorem c14_vertical_iff_horizontal_power_incidence {N b e : ℕ}
      (hb : 2 ≤ b) (hbN : b ≤ N) (he1 : 1 ≤ e) (heN : e ≤ N) :
      e ∈ verticalExponentFiber N b ↔ b ∈ horizontalPowerLayer e N
  theorem eDepthExec_spec {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
      p ^ eDepthExec n p ∣ n ∧ ¬ (p ^ (eDepthExec n p + 1) ∣ n)
  theorem eDepthExec_mul {x y p : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : Nat.Prime p) :
      eDepthExec (x * y) p = eDepthExec x p + eDepthExec y p
  /-- `T5`: Multiplicity-support excess identity `Ω(n) - ω(n) = ∑_{p ∣ n} (v_p(n) - 1)`. -/
  theorem t5_repeatIndexDelta_eq_sum_pred_eDepth {n : ℕ} (hn : 1 ≤ n) :
      repeatIndexDelta n = ∑ p ∈ primeDivisorSupport n, (eDepthExec n p - 1)
  theorem repeatIndexDelta_eq_zero_iff_all_exp_one {n : ℕ} (hn : 1 ≤ n) :
      repeatIndexDelta n = 0 ↔ ∀ p ∈ primeDivisorSupport n, eDepthExec n p = 1
  theorem exponentPartitionLambda_separates_36_and_24 :
      bigOmega 36 = 4 ∧ smallOmega 36 = 2 ∧ exponentPartitionLambda 36 = [2, 2] ∧
      bigOmega 24 = 4 ∧ smallOmega 24 = 2 ∧ exponentPartitionLambda 24 = [3, 1]
  /-- **`PEX1`–`PEX8` Six-Field Reconstruction, Depth vs. Height Bracket, Composite-Base Valuation Minimum & Owner-Exponent Fiber Laws:**
      For `1 ≤ N`, `2 ≤ x`, and `2 ≤ d ≤ N` (`c = encodePrimeEX6 N x`):
      1. **Two-Level Reconstruction (`PEX2`):** `x ^ 2 * c.eQ + x * c.er + c.r = N`, `(c.r = 0 ↔ x ∣ N)`, and `(c.r = 0 ∧ c.er = 0 ↔ x ^ 2 ∣ N)`,
      2. **Depth vs. Height Bracket (`PEX8`):** `c.eDepth = some (eDepthExec N x)`, `c.eMax = some (eMaxExec N x)`,
         `x ^ eDepthExec N x ≤ N`, `x ^ eMaxExec N x ≤ N ∧ N < x ^ (eMaxExec N x + 1)`, and `eDepthExec N x ≤ eMaxExec N x`,
      3. **Composite-Base Valuation Minimum (`PrimeEX Analysis` §5, e.g. `d_6(360) = min(3,2) = 2`, `d_{12}(360) = min(1,2) = 1`):**
         `∀ j : ℕ, x ^ j ∣ N ↔ ∀ p ∈ primeDivisorSupport x, j * eDepthExec x p ≤ eDepthExec N p`,
      4. **Owner-Exponent Fiber (`Native Prime Gen` §11):** `(PvenDomains.firstOwnerLayerFinset N d).card ≤ (ownerExponentFiberFinset N d).card`
         and `((ownerExponentFiberFinset N d).Nonempty ↔ Nat.Prime d)`! -/
  theorem pex_sixField_reconstruct_compositeBase_and_ownerExpFiber
      {N x d : ℕ} (hN1 : 1 ≤ N) (hx2 : 2 ≤ x) (hd2 : 2 ≤ d) (hdN : d ≤ N) :
      let c := encodePrimeEX6 N x
      x ^ 2 * c.eQ + x * c.er + c.r = N ∧
      (c.r = 0 ↔ x ∣ N) ∧
      (c.r = 0 ∧ c.er = 0 ↔ x ^ 2 ∣ N) ∧
      c.eDepth = some (eDepthExec N x) ∧
      c.eMax = some (eMaxExec N x) ∧
      x ^ eDepthExec N x ≤ N ∧
      x ^ eMaxExec N x ≤ N ∧ N < x ^ (eMaxExec N x + 1) ∧
      eDepthExec N x ≤ eMaxExec N x ∧
      (∀ j : ℕ, x ^ j ∣ N ↔
        ∀ p ∈ primeDivisorSupport x, j * eDepthExec x p ≤ eDepthExec N p) ∧
      (PvenDomains.firstOwnerLayerFinset N d).card ≤ (ownerExponentFiberFinset N d).card ∧
      ((ownerExponentFiberFinset N d).Nonempty ↔ Nat.Prime d)
  ```

---

## `#004` — `Topologies.Domains.RealNumbers` `[QUARANTINED ℝ/ℂ]`
- **Live Module:** [RealNumbers.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/RealNumbers.lean)
- **Quarantine Status:** **`[QUARANTINED ℝ/ℂ]` (`quarantined_rc: true`)** — Strictly isolated off the discrete spine; imported **only** by `#015` `Topologies.ComplexExtensionTopology` (`GUARD-06`, `GUARD-30`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers
  public import Mathlib.Topology.Instances.Real.Lemmas
  public import Mathlib.Analysis.Real.Sqrt

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.RealNumbers

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  def natToRealEmbed (n : ℕ) : ℝ := (n : ℝ)
  def InRationalBracket (lo hi : ℚ) (y : ℝ) : Prop :=
    ((lo : ℚ) : ℝ) ≤ y ∧ y ≤ ((hi : ℚ) : ℝ)

  theorem natToRealEmbed_strictMono : StrictMono natToRealEmbed
  theorem certified_sqrt_bracket {a b lo hi : ℚ}
      (hlo : (0 : ℚ) ≤ lo) (hhi : (0 : ℚ) ≤ hi)
      (hl : lo ^ 2 ≤ a) (hh : b ≤ hi ^ 2) {y : ℝ}
      (hay : ((a : ℚ) : ℝ) ≤ y) (hyb : y ≤ ((b : ℚ) : ℝ)) :
      InRationalBracket lo hi (Real.sqrt y)
  ```

---

## `#005` — `Topologies.PureBaseN`
- **Live Module:** [PureBaseN.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/PureBaseN.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:**
  - **`ScaleInvariantProcession` (`#9` in 5UP Registry):** Exact dyadic shell `(N, ⌊log_2 N⌋, N - 2^{⌊log_2 N⌋})` (`5UP Registry` §9).
  - **Base-`B` Affine Scale & Recursive Quotient Procession:** [AffineScaleCore.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/AffineScaleCore.lean), [RecursiveQuotientProcession.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/RecursiveQuotientProcession.lean), [ScaleDepthFromQuotients.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/ScaleDepthFromQuotients.lean) (Tier 1, `0` `omega`), and [Scale5iBERBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/Scale5iBERBridge.lean) (Tier 1, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.PureBaseN

  @[expose] public section
  ```
- **Exported Definitions & Types (`ScaleInvariantProcession` & Recursive Quotient Tower):**
  ```lean
  /-- **`ScaleInvariantProcession` (`#9` in 5UP Registry, Exact Dyadic Shell Geometry):**
      `Y = ilog2Exec N = ⌊log_2 N⌋`, `Z = N - 2^Y` (`0` for `N = 0`). -/
  def scaleInvariantY (N : ℕ) : ℕ := Domains.NaturalNumbers.ilog2Exec N
  def scaleInvariantZ (N : ℕ) : ℕ := if N == 0 then 0 else N - 2 ^ scaleInvariantY N
  def scaleInvariantProcessionChart (N : ℕ) : ℕ × ℕ × ℕ :=
    (N, scaleInvariantY N, scaleInvariantZ N)

  /-- Exact dyadic shell `[2^k, 2^{k+1})`. -/
  def dyadicShellFinset (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

  /-- Canonical Base-`B` Affine-Scale Relation `N = M * B^e + C` (`1 < B`, `0 < M`, `0 < e`, `C < B`, `¬ B ∣ M`). -/
  def affineValue (B M e C : ℕ) : ℕ := M * B ^ e + C

  def AffineScaleRel (N B e M C : ℕ) : Prop :=
    1 < B ∧ 0 < M ∧ 0 < e ∧ C < B ∧ ¬ (B ∣ M) ∧ N = affineValue B M e C

  def affineOffset (B N : ℕ) : ℕ := N % B
  def affineCarrier (B N : ℕ) : ℕ := N - affineOffset B N

  /-- Recursive Quotient Procession `Q_k(B, N) = ⌊N / B^k⌋` and step residual `R_k(B, N) = Q_k % B`. -/
  def quotientIter (B : ℕ) : ℕ → ℕ → ℕ
    | 0, N => N
    | k + 1, N => quotientIter B k N / B

  def quotientResidual (B k N : ℕ) : ℕ := quotientIter B k N % B

  /-- Exact scale depth from iterated zero residuals (`ScaleDepthFromQuotients.lean`). -/
  def HasExactScaleDepth (B N e : ℕ) : Prop :=
    (∀ k < e, quotientResidual B k N = 0) ∧ quotientResidual B e N ≠ 0

  /-- **Linear Difference-of-Squares Wave Sums (`SquareOnsetWaveSumBridge_v1`, `GUARD-33`):**
      Built directly over `#001`'s 3-argument `Domains.NaturalNumbers.sumFromTo` with zero polynomial expansion. -/
  def interiorGapSum (A B : ℕ) : ℕ :=
    Domains.NaturalNumbers.sumFromTo (fun k => k) (A + 1) (B - (A + 1))

  def trapezoidWaveSum (A B : ℕ) : ℕ :=
    if A < B then (A + B) + 2 * interiorGapSum A B else 0
  ```
- **Exported Theorems:**
  ```lean
  theorem scaleInvariantProcession_reconstruct {N : ℕ} (hN : 1 ≤ N) :
      2 ^ scaleInvariantY N + scaleInvariantZ N = N ∧
      scaleInvariantZ N < 2 ^ scaleInvariantY N ∧
      N ∈ dyadicShellFinset (scaleInvariantY N)
  theorem affineScaleRel_offset_and_carrier {N B e M C : ℕ} (h : AffineScaleRel N B e M C) :
      affineOffset B N = C ∧ affineCarrier B N = M * B ^ e
  theorem quotientIter_eq_div_pow (B k N : ℕ) :
      quotientIter B k N = N / (B ^ k)
  theorem hasExactScaleDepth_iff_pow_dvd {B N e : ℕ} (hB : 1 < B) (hN : 1 ≤ N) :
      HasExactScaleDepth B N e ↔ B ^ e ∣ N ∧ ¬ (B ^ (e + 1) ∣ N)
  theorem sq_succ (n : ℕ) : (n + 1) * (n + 1) = n * n + 2 * n + 1
  theorem diff_sq_eq_two_mul_sumFromTo_sub {A B : ℕ} (hle : A ≤ B) :
      B * B - A * A =
        2 * Domains.NaturalNumbers.sumFromTo (fun k => k) A (B - A + 1) - (A + B)
  theorem diff_sq_eq_endpoints_add_two_mul_interiorGapSum {A B : ℕ} (hlt : A < B) :
      B * B - A * A = (A + B) + 2 * interiorGapSum A B ∧
      B * B - A * A = trapezoidWaveSum A B
  ```

---

## `#006` — `Topologies.AbsorbersNeutralElementsAndExclusions`
- **Live Module:** [AbsorbersNeutralElementsAndExclusions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/AbsorbersNeutralElementsAndExclusions.lean) (`18` bytes read and preserved)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [AbsorbersNeutralElementsAndExclusions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/AbsorbersNeutralElementsAndExclusions.lean) + **Disjoint 7-Class Composite Factor Taxonomy & `IsPerfectSquare` Flag (`2026-10-05` §6)**.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.ExactExponentDomains_PrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.AbsorbersNeutralElementsAndExclusions

  @[expose] public section
  ```
- **Exported Definitions & Types (`(0, 1)` Exclusions & `2026-10-05` §6 Disjoint Composite Taxonomy):**
  ```lean
  /-- Disjoint canonical classification of `ℕ` combining `(0, 1)` absorber/monad exclusions
      with the 7-class factor-state taxonomy of `2026-10-05` §6: -/
  inductive CanonicalFactorTaxonomy where
    | ZeroAbsorber          -- n = 0: universal zero-phase sink
    | UnitMonad             -- n = 1: neutral monad (1, 1, 1) plotting convention, excluded from primes
    | Prime                 -- Ω = 1, ω = 1
    | DistinctSemiprime     -- n = p * q (p ≠ q): (Ω, ω) = (2, 2)
    | PrimeSquare           -- n = p^2: (Ω, ω) = (2, 1)
    | SimpleComposite       -- n = p * q * r distinct: (Ω, ω, Δ) = (3, 3, 0)
    | HigherPrimePower      -- n = p^k (k ≥ 3): ω = 1, Ω ≥ 3
    | MixedSquareLike       -- ω ≥ 2, Ω > ω (e.g. p^2 q, p^3 q, p^2 q^2, p^2 q r)
    | HigherSquarefree      -- Ω = ω ≥ 4 (e.g. p q r s)
    deriving DecidableEq, Repr

  /-- Orthogonal perfect-square flag `isqrtExec n * isqrtExec n = n` (`2026-10-05` §6.8). -/
  def IsPerfectSquareNat (n : ℕ) : Prop :=
    Domains.NaturalNumbers.isqrtExec n * Domains.NaturalNumbers.isqrtExec n = n

  def ActiveWaveDomain : Set ℕ := {n : ℕ | 2 ≤ n}

  def classifyFactorTaxonomy (n : ℕ) : CanonicalFactorTaxonomy :=
    if n == 0 then .ZeroAbsorber
    else if n == 1 then .UnitMonad
    else
      let Ω := Domains.ExactExponentDomains_PrimeEx.bigOmega n
      let ω := Domains.ExactExponentDomains_PrimeEx.smallOmega n
      if Ω == 1 then .Prime
      else if Ω == 2 then (if ω == 2 then .DistinctSemiprime else .PrimeSquare)
      else if ω == 1 then .HigherPrimePower
      else if Ω == ω then (if Ω == 3 then .SimpleComposite else .HigherSquarefree)
      else .MixedSquareLike
  ```
- **Exported Theorems:**
  ```lean
  theorem activeWaveDomain_iff_ne_zero_ne_one (n : ℕ) :
      n ∈ ActiveWaveDomain ↔ n ≠ 0 ∧ n ≠ 1
  theorem classifyFactorTaxonomy_semiprime_union {n : ℕ} (hn : 2 ≤ n) :
      (classifyFactorTaxonomy n = .DistinctSemiprime ∨ classifyFactorTaxonomy n = .PrimeSquare) ↔
        Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2
  theorem isPerfectSquareNat_iff_all_even_exponents {n : ℕ} (hn : 1 ≤ n) :
      IsPerfectSquareNat n ↔
        ∀ p ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
          Domains.ExactExponentDomains_PrimeEx.eDepthExec n p % 2 = 0
  ```

---

## `#007` — `Topologies.ArithmeticTopologies`
- **Live Module:** [ArithmeticTopologies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ArithmeticTopologies.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **New Comparative Geometric LPF-Rail Procession (`2026-10-05` §§3–5, `T1`–`T4`)** unifying `UnitProcession` (`#1`), `InverseProcession` (`#3`), `GeometricLPFRailProcession` (`#14`), and arithmetic progression cylinders.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.PureBaseN
  public import Topologies.AbsorbersNeutralElementsAndExclusions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.ArithmeticTopologies

  @[expose] public section
  ```
- **Exported Definitions & Types (`GeometricLPFRailProcession` & Combined `C(n)` State):**
  ```lean
  /-- **New Comparative Geometric Procession Coordinate (`2026-10-05` §4):**
      `W(n) = 2 * (n + unitYV4 n)` comparing `X = n` directly against its LPF owner `Y = lpf(n)`. -/
  def geometricProcessionW (n : ℕ) : ℕ :=
    2 * (n + Domains.PvenDomains.unitYV4 n)

  /-- Combined 6-field comparative procession state `C(n) = (X, Y, Z, W, Ω, ω)` (`2026-10-05` §4). -/
  structure CombinedGeometricState where
    X : ℕ
    Y : ℕ
    Z : ℕ
    W : ℕ
    bigOmegaV : ℕ
    smallOmegaU : ℕ
    deriving DecidableEq, Repr

  def combinedGeometricStateOf (n : ℕ) : CombinedGeometricState :=
    { X := n
      Y := Domains.PvenDomains.unitYV4 n
      Z := Domains.PvenDomains.unitZV4 n
      W := geometricProcessionW n
      bigOmegaV := Domains.ExactExponentDomains_PrimeEx.bigOmega n
      smallOmegaU := Domains.ExactExponentDomains_PrimeEx.smallOmega n }

  /-- Fixed-LPF `p` rail age / offset `R_p(n) = n - p^2` from rail birth `X = p^2` (`2026-10-05` §5.1). -/
  def lpfRailAge (p n : ℕ) : ℕ := n - p * p

  /-- Arithmetic progression clopen cylinder `AP(A, r) = {n : ℕ | n % A = r % A}` (`A ≥ 1`). -/
  structure ArithmeticCylinder where
    modulus : ℕ
    phase : ℕ
    h_mod_pos : 1 ≤ modulus

  def ArithmeticCylinder.carrier (C : ArithmeticCylinder) : Set ℕ :=
    {n : ℕ | n % C.modulus = C.phase % C.modulus}

  def ArithmeticCylinder.memBool (C : ArithmeticCylinder) (n : ℕ) : Bool :=
    (n % C.modulus) == (C.phase % C.modulus)
  ```
- **Exported Theorems (`T1`–`T4` & Composite Rail Envelope):**
  ```lean
  /-- `T1`: Exact LPF recovery from `(X, W)` geometry: `W / 2 - X = lpf(X)`. -/
  theorem t1_geometric_lpf_recovery (n : ℕ) :
      geometricProcessionW n - 2 * n = 2 * Domains.PvenDomains.unitYV4 n ∧
      geometricProcessionW n / 2 - n = Domains.PvenDomains.unitYV4 n
  /-- `T2`: Fixed-LPF slope-`2` parallel rail theorem: `lpf(n) = p → W(n) = 2 * n + 2 * p`. -/
  theorem t2_fixed_lpf_parallel_rail {n p : ℕ} (h_lpf : Domains.PvenDomains.unitYV4 n = p) :
      geometricProcessionW n = 2 * n + 2 * p
  /-- `T3`: LPF rail birth at prime square `p^2`: any composite `n ≥ 2` on the `p`-rail satisfies `p^2 ≤ n`, with `lpfRailAge p (p^2) = 0`. -/
  theorem t3_lpf_rail_birth_at_prime_square {n p : ℕ}
      (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) (h_lpf : Domains.PvenDomains.unitYV4 n = p) :
      p * p ≤ n ∧ p * p + lpfRailAge p n = n ∧ lpfRailAge p (p * p) = 0
  /-- `T4`: Prime geometric line `W(p) = 4 * p` vs. Composite rail envelope `2n + 4 ≤ W(n) ≤ 2n + 2⌊√n⌋`. -/
  theorem t4_prime_line_and_composite_envelope {n : ℕ} (hn : 2 ≤ n) :
      (Nat.Prime n → geometricProcessionW n = 4 * n) ∧
      (¬ Nat.Prime n →
        4 ≤ n ∧
        2 * n + 4 ≤ geometricProcessionW n ∧
        geometricProcessionW n ≤ 2 * n + 2 * Domains.NaturalNumbers.isqrtExec n)
  ```

---

## `#008` — `Topologies.ModularTopologies`
- **Live Module:** [ModularTopologies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ModularTopologies.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:**
  - **`ModularProcession` (`#4` in 5UP Registry) & Lossless `QRCoordinate` Direct/Cross-Field Space:** [ModularSignatureDirectArithmetic_v3.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Modular_Signatures/ModularSignatureDirectArithmetic_v3.lean), [ModularSignatureKernelOperations.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Modular_Signatures/ModularSignatureKernelOperations.lean), and [ModularSignatureCrossFieldArithmetic_v2.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Modular_Signatures/ModularSignatureCrossFieldArithmetic_v2.lean) (**all Tier 1, `0` `omega` in `FiberSpace/`!**) + `Step72` `mod5DProcessionChart`.
  - **`TotientProcession` (`#5` in 5UP Registry):** `(N, φ(N), N / φ(N) ∈ ℚ)` + wheel unit residue cosets.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ArithmeticTopologies
  public import Mathlib.Data.Nat.Totient

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.ModularTopologies

  @[expose] public section
  ```
- **Exported Definitions & Types (`ModularProcession`, `QRCoordinate` Space & `TotientProcession`):**
  ```lean
  /-- Complete quotient/residual coordinate `(q, r)` representing `q * d + r` (`ModularSignatureDirectArithmetic_v3`). -/
  abbrev QRCoordinate : Type := ℕ × ℕ

  def qrEncode (N d : ℕ) : QRCoordinate := (N / d, N % d)
  def qrDecode (d : ℕ) (c : QRCoordinate) : ℕ := c.1 * d + c.2
  def QRCanonical (d : ℕ) (c : QRCoordinate) : Prop := c.2 < d

  /-- **`ModularProcession` (`#4` in 5UP Registry):** `(N, ⌊N / F⌋, N mod F)` and 5D Unit+Modular chart `(N, Y_U, Z_U, ⌊N/F⌋, N mod F)`. -/
  def modularProcessionChart (N F : ℕ) : ℕ × ℕ × ℕ := (N, N / F, N % F)

  def mod5DProcessionChart (N F : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
    (N, Domains.PvenDomains.unitYV4 N, Domains.PvenDomains.unitZV4 N, N / F, N % F)

  /-- Direct carry-aware addition, normalized multiplication, rebase, borrow-subtraction, and cross-modulus operations. -/
  def qrAdd (d : ℕ) (a b : QRCoordinate) : QRCoordinate :=
    (a.1 + b.1 + (a.2 + b.2) / d, (a.2 + b.2) % d)

  def qrMul (d : ℕ) (a b : QRCoordinate) : QRCoordinate :=
    (a.1 * b.1 * d + a.1 * b.2 + b.1 * a.2 + (a.2 * b.2) / d, (a.2 * b.2) % d)

  def qrRebase (d₁ d₂ : ℕ) (c : QRCoordinate) : QRCoordinate :=
    qrEncode (qrDecode d₁ c) d₂

  def qrSubBorrow (d : ℕ) (a b : QRCoordinate) : QRCoordinate :=
    if b.2 ≤ a.2 then (a.1 - b.1, a.2 - b.2)
    else (a.1 - b.1 - 1, a.2 + d - b.2)

  def qrCrossAdd (d₁ d₂ m : ℕ) (a b : QRCoordinate) : QRCoordinate :=
    qrEncode (qrDecode d₁ a + qrDecode d₂ b) m

  def qrCrossMul (d₁ d₂ m : ℕ) (a b : QRCoordinate) : QRCoordinate :=
    qrEncode (qrDecode d₁ a * qrDecode d₂ b) m

  /-- Wheel unit residue coset `U_W = {r < W | Coprime r W}`, survivor set, and modular reflection. -/
  def unitResidueFinset (W : ℕ) : Finset ℕ :=
    (Finset.range W).filter (fun r => Nat.Coprime r W)

  def wheelSurvivorSet (W : ℕ) : Set ℕ := {n : ℕ | Nat.Coprime n W}

  def modularReflect (W E r : ℕ) : ℕ := (E % W + W - (r % W)) % W

  /-- **`TotientProcession` (`#5` in 5UP Registry):**
      Pairs `φ(N) = (unitResidueFinset N).card` with exact reduced rational reciprocal density `N / φ(N) ∈ ℚ`. -/
  def totientY (N : ℕ) : ℕ := (unitResidueFinset N).card
  def totientReciprocalDensityQ (N : ℕ) : ℚ := (N : ℚ) / (totientY N : ℚ)
  def totientProcessionChart (N : ℕ) : ℕ × ℕ × ℚ :=
    (N, totientY N, totientReciprocalDensityQ N)
  ```
- **Exported Theorems:**
  ```lean
  theorem qrDecode_qrEncode (N d : ℕ) : qrDecode d (qrEncode N d) = N
  theorem qrEncode_injective (d : ℕ) : Function.Injective (fun N : ℕ => qrEncode N d)
  theorem qrDecode_qrAdd (d : ℕ) (a b : QRCoordinate) :
      qrDecode d (qrAdd d a b) = qrDecode d a + qrDecode d b
  theorem qrDecode_qrMul (d : ℕ) (a b : QRCoordinate) :
      qrDecode d (qrMul d a b) = qrDecode d a * qrDecode d b
  theorem qrCrossMul_eq_translate_then_mul (x y d₁ d₂ m : ℕ) :
      qrCrossMul d₁ d₂ m (qrEncode x d₁) (qrEncode y d₂) =
        qrMul m (qrRebase d₁ m (qrEncode x d₁)) (qrRebase d₂ m (qrEncode y d₂))
  theorem modularReflect_add_mod_and_involutive {W E r : ℕ} (hW : 1 ≤ W) (hr : r < W) :
      (r + modularReflect W E r) % W = E % W ∧
      modularReflect W E (modularReflect W E r) = r
  ```

---

## `#009` — `Topologies.GeometricTopologies`
- **Live Module:** [GeometricTopologies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/GeometricTopologies.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:**
  - **`SquaresProcession` (`Procession of Squares`, `#2` in 5UP Registry, `C06`–`C07` & `T9`):** [FactorialSquareCoordinateBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/FactorialSquareCoordinateBridge.lean), [V4ZeroSupport.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/V4ZeroSupport.lean) (`squarePointV4`), [UnitModularProcessionCompatibility.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/UnitModularProcessionCompatibility.lean) (`square_diagonal_iff_square`), and `2026-10-05` §§10–11 (`squareGap`, `squareRatioQ`, `T9` prime-power ladder, `squareShellOffset`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.PureBaseN
  public import Topologies.Domains.ExactExponentDomains_PrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.GeometricTopologies

  @[expose] public section
  ```
- **Exported Definitions & Types (`SquaresProcession` / Procession of Squares & Square/Cube Shells):**
  ```lean
  /-- **Prime-Free V4 `SquaresProcession` (`Procession of Squares`, `#2` in 5UP Registry):**
      Selects the factor pair `(A(n), B(n)) = (squareYV4 n, squareZV4 n)` closest to the `√n` boundary
      using `insert 1 (detectionZeroSupport n)` (zero prime list required!). -/
  def squareDivisorSet (n : ℕ) : Finset ℕ :=
    insert 1 (Domains.PvenDomains.detectionZeroSupport n)

  def squareYV4 (n : ℕ) : ℕ :=
    if n == 0 then 0
    else (squareDivisorSet n).max' (Finset.insert_nonempty 1 _)

  def squareZV4 (n : ℕ) : ℕ := if n == 0 then 0 else n / squareYV4 n

  def squaresProcessionChart (n : ℕ) : ℕ × ℕ × ℕ := (n, squareYV4 n, squareZV4 n)

  /-- Derived Procession-of-Squares balance coordinates `S_gap = B - A` and `S_ratio = B / A ∈ ℚ` (`2026-10-05` §10). -/
  def squareGap (n : ℕ) : ℕ := squareZV4 n - squareYV4 n
  def squareRatioQ (n : ℕ) : ℚ := (squareZV4 n : ℚ) / (squareYV4 n : ℚ)

  /-- Square-shell coordinates `k = ⌊√n⌋`, shell `[k^2, (k + 1)^2)` of width `2k + 1`, and offset `s(n) = n - k^2` (`2026-10-05` §11). -/
  def squareShellFinset (k : ℕ) : Finset ℕ := Finset.Ico (k * k) ((k + 1) * (k + 1))
  def squareShellOffset (n : ℕ) : ℕ :=
    let k := Domains.NaturalNumbers.isqrtExec n
    n - k * k

  def cubeShellFinset (k : ℕ) : Finset ℕ := Finset.Ico (k ^ 3) ((k + 1) ^ 3)

  structure HyperbolaDivisorPair (n : ℕ) where
    d : ℕ
    u : ℕ
    h_prod : d * u = n
    h_le : d ≤ u
  ```
- **Exported Theorems (`C06`, `C07`, `T9` & Shell Geometry):**
  ```lean
  theorem lt_of_mul_self_lt_mul_self {a b : ℕ} (h : a * a < b * b) : a < b
  /-- `C06`: `squareYV4 n` divides `n`, is `≤ ⌊√n⌋`, and is maximal among all divisors `≤ ⌊√n⌋`. -/
  theorem c06_squareYV4_greatest_le_sqrt {n : ℕ} (hn : 2 ≤ n) :
      squareYV4 n ∣ n ∧
      squareYV4 n ≤ Domains.NaturalNumbers.isqrtExec n ∧
      squareYV4 n ≤ squareZV4 n ∧
      squareYV4 n * squareZV4 n = n ∧
      (∀ d : ℕ, 1 ≤ d → d ∣ n → d ≤ Domains.NaturalNumbers.isqrtExec n → d ≤ squareYV4 n)
  /-- `C07`: Procession of Squares hits the diagonal `Y_□ = Z_□` (`squareGap = 0`) iff `n = t^2` (`t ≥ 2`),
      and hits a prime diagonal iff `n = p^2` (distinguishing `36 ↦ (36,6,6)` vs. Unit `(36,2,18)`). -/
  theorem c07_square_diagonal_iff_square {n : ℕ} (hn : 2 ≤ n) :
      (squareYV4 n = squareZV4 n ↔ ∃ t : ℕ, 2 ≤ t ∧ n = t ^ 2) ∧
      ((squareYV4 n = squareZV4 n ∧ Nat.Prime (squareYV4 n)) ↔
        ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2)
  /-- `T9`: Exact Prime-Power Procession-of-Squares Ladder (`2026-10-05` §10.1 & §20):
      `A(p^k) = p^{⌊k/2⌋}` and `B(p^k) = p^{⌈k/2⌉} = p^{(k + 1)/2}`. -/
  theorem t9_primePower_squaresProcession_ladder {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
      squareYV4 (p ^ k) = p ^ (k / 2) ∧ squareZV4 (p ^ k) = p ^ ((k + 1) / 2)
  theorem squareShell_card_and_offset {k n : ℕ} :
      (squareShellFinset k).card = 2 * k + 1 ∧
      (n ∈ squareShellFinset k ↔ Domains.NaturalNumbers.isqrtExec n = k) ∧
      squareShellOffset n < 2 * Domains.NaturalNumbers.isqrtExec n + 1
  theorem composite_minFac_le_isqrtExec {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
      n.minFac * n.minFac ≤ n ∧ n.minFac ≤ Domains.NaturalNumbers.isqrtExec n
  ```

---

## `#010` — `Topologies.CoordinateGridTopology`
- **Live Module:** [CoordinateGridTopology.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/CoordinateGridTopology.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** `IdeasConvoContinued.pdf` Prefix `[1, A) ⊔ ⨆_{t ≥ 1} [tA, (t+1)A)` & 6D `alpha6DLift` + Diagonal Stack Shear (`diagX`, `lighthouse_reflected_linear_residual`) from [ModularLighthouseAndPhaseCapacityBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/ModularLighthouseAndPhaseCapacityBridge.lean).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ModularTopologies
  public import Topologies.GeometricTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.CoordinateGridTopology

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Canonical 2D anchor-grid coordinate `(t_wave, r_slot)` (`t_wave = 0` = Prefix `[1, A)`, `t_wave ≥ 1` = Wave `t` `[tA, (t+1)A)`). -/
  structure GridCoord (A : ℕ) where
    t_wave : ℕ
    r_slot : ℕ
    h_slot_lt : r_slot < A
    deriving DecidableEq, Repr

  def toGridCoord (A : ℕ) (hA : 1 ≤ A) (n : ℕ) : GridCoord A :=
    ⟨n / A, n % A, Nat.mod_lt n hA⟩

  def ofGridCoord {A : ℕ} (c : GridCoord A) : ℕ := A * c.t_wave + c.r_slot

  def prefixGridFinset (A : ℕ) : Finset ℕ := Finset.Ico 1 A
  def waveGridFinset (A t : ℕ) : Finset ℕ := Finset.Ico (t * A) ((t + 1) * A)

  /-- Diagonal shear coordinate `diagX A p m = A + (m - p)` across vertical modulus fibers `m ≥ p` (`ModularLighthouseAndPhaseCapacityBridge`). -/
  def diagX (A p m : ℕ) : ℕ := A + (m - p)

  /-- **`2026-10-12` §7 Segment Coordinate Transport `(j, t) ↦ (j + h, t - h * γ)`:**
      Moves `h` full `A = γ * W` wave segments between the wave index `j` and the local `W`-coset index `t` (`h * γ ≤ t`). -/
  def transportWaveCosetPair (γ j t h : ℕ) : ℕ × ℕ :=
    (j + h, t - h * γ)

  /-- 6D Squarorial residual floor lift `α(r) = (r / q_0, ..., r / q_5)`. -/
  def alpha6DLift (q : Fin 6 → ℕ) (r : ℕ) : Fin 6 → ℕ := fun i => r / q i
  ```
- **Exported Theorems:**
  ```lean
  theorem ofGridCoord_toGridCoord {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
      ofGridCoord (toGridCoord A hA n) = n
  theorem natPos_partition_prefix_and_waves {A n : ℕ} (hA : 2 ≤ A) (hn : 1 ≤ n) :
      (n ∈ prefixGridFinset A ∧ n / A = 0) ∨ (1 ≤ n / A ∧ n ∈ waveGridFinset A (n / A))
  theorem diag_shear_invariant {A p m : ℕ} (hpm : p ≤ m) (hpA : p ≤ A) :
      diagX A p m - m = A - p
  theorem lighthouse_reflected_linear_residual {A p m : ℕ}
      (hdvd : m ∣ A) (hp0 : 0 < p) (hpm : p < m) (hmA : m ≤ A) :
      (A - p) % m = m - p
  /-- **Vertical-First Lighthouse Reverse-Residual Invariant & Reflected Primality Equivalence (`2026-09-30` Lighthouse Shear §§4–6):**
      1. Above the source modulus (`p < m ≤ A`, `m ∣ A`), `m - ((A - p) % m) = p` (constant reverse residual across ascending `0, 1, 2, ...` trace),
      2. Within a full-modular zero band (`∀ m ∈ [2, p), m ∣ A`, e.g. `A = N!` with `p ≤ N`), `p` is prime iff `A - p` has no zero residual on `2 ≤ m < p`! -/
  theorem lighthouse_reverse_residual_and_reflected_primality {A p m : ℕ}
      (hp2 : 2 ≤ p) (hpA : p ≤ A) :
      (m ∣ A → p < m → m ≤ A → m - ((A - p) % m) = p) ∧
      ((∀ d ∈ Finset.Ico 2 p, d ∣ A) →
        (Nat.Prime p ↔ ∀ d ∈ Finset.Ico 2 p, (A - p) % d ≠ 0))
  /-- **`2026-10-12` §6.3 Diagonal Quotient-Band Shear Step (`(X, m) ↦ (X + 1, m + 1)`):**
      Inside a fixed quotient band `X / m = Q` and `(X + 1) / (m + 1) = Q` (`1 ≤ Q`, `0 < m`),
      the residual shears downward by `Q - 1`: `(X + 1) % (m + 1) + (Q - 1) = X % m`. -/
  theorem diagonal_quotient_band_shear_step {X m Q : ℕ}
      (hm : 0 < m) (hQ1 : 1 ≤ Q) (h_lo : X / m = Q) (h_hi : (X + 1) / (m + 1) = Q) :
      (X + 1) % (m + 1) + (Q - 1) = X % m
  /-- **`2026-10-12` §7 Segment Coordinate Transport & Ray QR Progression:**
      1. Transporting `(j, t) ↦ (j + h, t - h * γ)` (`h * γ ≤ t`) preserves the physical coordinate `j * (γ * W) + t * W + u`,
      2. Advancing local `W`-coset index `t ↦ t + k * q` preserves `(t * W + u) % q` and advances `(t * W + u) / q` by `k * W`. -/
  theorem segment_coord_transport_and_ray_qr_progression {W γ j t h u k q : ℕ}
      (h_le : h * γ ≤ t) (hq : 0 < q) :
      let (j', t') := transportWaveCosetPair γ j t h
      j' * (γ * W) + t' * W + u = j * (γ * W) + t * W + u ∧
      ((t + k * q) * W + u) % q = (t * W + u) % q ∧
      ((t + k * q) * W + u) / q = (t * W + u) / q + k * W
  ```

---

## `#011` — `Topologies.ModularSignatures`
- **Live Module:** [ModularSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ModularSignatures.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:**
  - **`FullModularSignature` (`FMS`) & Multi-Modulus Vector Signatures:** [ModularLighthouseAndPhaseCapacityBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/ModularLighthouseAndPhaseCapacityBridge.lean) (`FullModularSignature`), [MURHPCSignatureArithmetic.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCSignatureArithmetic.lean) (Tier 1, **`0` `omega`**!), and `2026-10-05` §§8, 20 (**`T7` Proper FMS Zero Count** `|F_0^*(n)| = τ(n) - 2`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ModularTopologies
  public import Topologies.GeometricTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.ModularSignatures

  @[expose] public section
  ```
- **Exported Definitions & Types (`FullModularSignature`, Multi-Modulus `Signature k` & `F_0^*(n)`):**
  ```lean
  /-- **Full Modular Signature (`FMS`):** evaluates `(⌊n / m⌋, n mod m)` across **every** modulus fiber `m` (both prime and composite),
      keeping anchor type strictly orthogonal to signature type. -/
  def FullModularSignature (n m : ℕ) : ModularTopologies.QRCoordinate :=
    ModularTopologies.qrEncode n m

  /-- Multi-modulus `k`-channel `QRCoordinate` signature vector (`MURHPCSignatureArithmetic.lean`). -/
  abbrev SignatureVec (k : ℕ) : Type := Fin k → ModularTopologies.QRCoordinate

  def encodeSignatureVec {k : ℕ} (moduli : Fin k → ℕ) (n : ℕ) : SignatureVec k :=
    fun i => FullModularSignature n (moduli i)

  def signatureVecAdd {k : ℕ} (moduli : Fin k → ℕ) (a b : SignatureVec k) : SignatureVec k :=
    fun i => ModularTopologies.qrAdd (moduli i) (a i) (b i)

  def signatureVecMul {k : ℕ} (moduli : Fin k → ℕ) (a b : SignatureVec k) : SignatureVec k :=
    fun i => ModularTopologies.qrMul (moduli i) (a i) (b i)

  /-- **Proper Full-Modular Zero Set `F_0^*(n) = {2 ≤ m < n : m ∣ n}` (`2026-10-05` §8):**
      Excludes `1` and terminal `n` so primes have `F_0^*(p) = ∅`. -/
  def properFMSZeroSet (n : ℕ) : Finset ℕ :=
    (Finset.Ico 2 n).filter (fun m => (FullModularSignature n m).2 == 0)

  /-- Mod-4 Dirichlet character `χ_4`, unit quadratic residues, and unit cubic residues modulo `W`. -/
  def chi4Nat (n : ℕ) : ℤ :=
    if n % 2 == 0 then 0 else if n % 4 == 1 then 1 else -1

  def unitQuadraticResidues (W : ℕ) : Finset ℕ :=
    (ModularTopologies.unitResidueFinset W).image (fun u => (u * u) % W)

  def unitCubicResidues (W : ℕ) : Finset ℕ :=
    (ModularTopologies.unitResidueFinset W).image (fun u => (u ^ 3) % W)
  ```
- **Exported Theorems (`T7` & Residue Locks):**
  ```lean
  theorem signatureVecAdd_mul_exact {k : ℕ} (moduli : Fin k → ℕ) (x y : ℕ) (i : Fin k) :
      ModularTopologies.qrDecode (moduli i)
        (signatureVecAdd moduli (encodeSignatureVec moduli x) (encodeSignatureVec moduli y) i) = x + y ∧
      ModularTopologies.qrDecode (moduli i)
        (signatureVecMul moduli (encodeSignatureVec moduli x) (encodeSignatureVec moduli y) i) = x * y
  theorem properFMSZeroSet_empty_iff_prime {n : ℕ} (hn : 2 ≤ n) :
      properFMSZeroSet n = ∅ ↔ Nat.Prime n
  /-- `T7`: Proper Full-Modular zero count equals `τ(n) - 2` for all `n ≥ 2` (`2026-10-05` §§8, 20). -/
  theorem t7_properFMSZeroSet_card_add_two_eq_tau {n : ℕ} (hn : 2 ≤ n) :
      (properFMSZeroSet n).card + 2 = Domains.ExactExponentDomains_PrimeEx.divisorCountTau n
  theorem chi4Nat_mul (a b : ℕ) : chi4Nat (a * b) = chi4Nat a * chi4Nat b
  theorem sq_mod_three_ne_two (n : ℕ) : (n * n) % 3 ≠ 2
  theorem unit_sq_mod_twentyFour_eq_one {u : ℕ} (h2 : u % 2 = 1) (h3 : u % 3 ≠ 0) :
      (u * u) % 24 = 1 ∧ (u * u) % 12 = 1
  ```

---

## `#012` — `Topologies.PrimeModularSignatures`
- **Live Module:** [PrimeModularSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/PrimeModularSignatures.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:**
  - **`PrimeModularSignature` (`PMS`) vs. `FullModularSignature` (`FMS`), Zero Surplus `Σ_0(n)` & Central Semiprime Theorem (`T6` & `T8`):** [ModularLighthouseAndPhaseCapacityBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/ModularLighthouseAndPhaseCapacityBridge.lean) + `2026-10-05` §§8–9, 16, 20 (`properPMSZeroSet`, `compositeZeroFiberSet`, `fmsPmsZeroSurplus`, `T6`, `T8`).
  - **Mod-12 Prime Rails & `P_Lower = {2, 3, 5}` (`p < 6 = P_2#`):** Locked user convention.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ModularSignatures
  public import Topologies.Domains.PvenDomains

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.PrimeModularSignatures

  @[expose] public section
  ```
- **Exported Definitions & Types (`PMS`, `Σ_0(n)` Composite Depth & Mod-12 Prime Rails):**
  ```lean
  /-- **Prime Modular Signature (`PMS`):** exact restriction of `FullModularSignature` onto prime fibers `p`. -/
  def PrimeModularSignature (n : ℕ) (p : {p : ℕ // Nat.Prime p}) : ModularTopologies.QRCoordinate :=
    ModularSignatures.FullModularSignature n p.1

  /-- **Proper Prime-Modular Zero Set `P_0^*(n) = {p prime : p < n ∧ p ∣ n}` (`2026-10-05` §8).** -/
  def properPMSZeroSet (n : ℕ) : Finset ℕ :=
    (ModularSignatures.properFMSZeroSet n).filter
      (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅)

  /-- **Structured FMS \ PMS Composite Zero-Fiber Excess Set (`2026-10-05` §16):**
      All proper **composite** moduli `m < n` at which `FullModularSignature n m` has zero residual. -/
  def compositeZeroFiberSet (n : ℕ) : Finset ℕ :=
    ModularSignatures.properFMSZeroSet n \ properPMSZeroSet n

  /-- **Full/Prime Zero Surplus `Σ_0(n) = |F_0^*(n)| - |P_0^*(n)|` (`2026-10-05` §8):** -/
  def fmsPmsZeroSurplus (n : ℕ) : ℕ :=
    (ModularSignatures.properFMSZeroSet n).card - (properPMSZeroSet n).card

  /-- First-primorial prefix primes `P_Lower = {2, 3, 5}` (`p < 6 = P_2#`) and mod-12 unit rails `{1, 5, 7, 11}`. -/
  def lowerPrefixPrimesFinset : Finset ℕ := {2, 3, 5}
  def mod12UnitRailsFinset : Finset ℕ := {1, 5, 7, 11}
  ```
- **Exported Theorems (`T6`, `T8` & Mod-12 Prime Confinement):**
  ```lean
  theorem primeModularSignature_eq_restriction (n : ℕ) (p : {p : ℕ // Nat.Prime p}) :
      PrimeModularSignature n p = ModularSignatures.FullModularSignature n p.1
  theorem mem_properPMSZeroSet_iff {n m : ℕ} :
      m ∈ properPMSZeroSet n ↔ m ∈ ModularSignatures.properFMSZeroSet n ∧ Nat.Prime m
  /-- `T6`: For composite `n ≥ 4`, `|P_0^*(n)| = ω(n)` and `Σ_0(n) = (compositeZeroFiberSet n).card = τ(n) - 2 - ω(n)`. -/
  theorem t6_properPMSZeroSet_card_eq_smallOmega_of_composite {n : ℕ}
      (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) :
      (properPMSZeroSet n).card = Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
      fmsPmsZeroSurplus n = (compositeZeroFiberSet n).card ∧
      fmsPmsZeroSurplus n + 2 + Domains.ExactExponentDomains_PrimeEx.smallOmega n =
        Domains.ExactExponentDomains_PrimeEx.divisorCountTau n
  /-- **`T8` (Semiprime Zero-Surplus Theorem — `2026-10-05` §§8, 20):**
      For any composite `n ≥ 4`, `fmsPmsZeroSurplus n = 0 ↔ bigOmega n = 2` (semiprimes `p*q` and `p^2`
      are the unique composites introducing zero proper composite modular-zero fibers beyond `PMS`). -/
  theorem t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero {n : ℕ}
      (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) :
      fmsPmsZeroSurplus n = 0 ↔ Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2
  theorem prime_two_three_five : Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5
  theorem prime_mod_twelve_mem_unitRails {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
      p % 12 ∈ mod12UnitRailsFinset
  theorem sole_mod_twelve_violators {p : ℕ} (hp : Nat.Prime p) :
      p % 12 ∉ mod12UnitRailsFinset ↔ p = 2 ∨ p = 3
  ```

---

## `#013` — `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard`
- **Live Module:** [FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **`GUARD-44` (`Rule 16` — NO CRT-ALONE)** covering-space bundle guard welding `ModularProcession` / `QRCoordinate` (`#008`) to `CoordinateGridTopology` (`#010`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.CoordinateGridTopology
  public import Topologies.ArithmeticTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  /-- **`GUARD-44` Mandatory Coordinate-Complete Wave-Shear Quotient Witness:**
      Connects anchor grid `(A, t_wave, r_slot)` and `ModularProcession` `(u_cof, rem) = qrEncode n d`
      so bare 1D `n ≡ r (mod d)` congruences never appear without their physical quotient `u_cof`. -/
  structure WaveShearQuotientWitness where
    A : ℕ
    t_wave : ℕ
    r_slot : ℕ
    d : ℕ
    u_cof : ℕ
    rem : ℕ
    hA : 1 ≤ A
    hd : 1 ≤ d
    hr_lt : r_slot < A
    hrem_lt : rem < d
    h_grid_eq : A * t_wave + r_slot = d * u_cof + rem

  def WaveShearQuotientWitness.cardinal (W : WaveShearQuotientWitness) : ℕ :=
    W.A * W.t_wave + W.r_slot

  def WaveShearQuotientWitness.isZeroFiberHit (W : WaveShearQuotientWitness) : Prop :=
    W.rem = 0 ∧ W.cardinal = W.d * W.u_cof

  theorem mkWaveShearQuotientWitness (A : ℕ) (hA : 1 ≤ A) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
      ∃ W : WaveShearQuotientWitness,
        W.A = A ∧ W.d = d ∧ W.cardinal = n ∧
        (W.u_cof, W.rem) = ModularTopologies.qrEncode n d
  theorem zeroFiberHit_iff_dvd (W : WaveShearQuotientWitness) :
      W.isZeroFiberHit ↔ W.d ∣ W.cardinal
  theorem waveShear_quotient_carry_identity {A t_d u_d t_u u_Q : ℕ} (hA : 1 ≤ A) :
      let d := A * t_d + u_d
      let u := A * t_u + u_Q
      ModularTopologies.qrEncode (d * u) A =
        (A * t_d * t_u + t_d * u_Q + u_d * t_u + (u_d * u_Q) / A, (u_d * u_Q) % A)
  ```

---

## `#014` — `Topologies.FiveUP_19UPSpace`
- **Live Module:** [FiveUP_19UPSpace.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/FiveUP_19UPSpace.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:**
  - **Complete Canonical 13-Procession (+ Geometric LPF-Rail = 14) `5UP` / `19UP` / `5iBER` Registry (`5UP Procession Registry Checkpoint` `2026-10-03`):**
    Formalizes the remaining 6 canonical processions (`ProximityProcession`, `PartitionProcession`, `SqrtPrimeBoundaryProcession`, `LeastOddFactorProcession`, `MidpointPrimeProcession`, `ComplementaryProcession`) + dual `gpfProcessionChart` (`Step72`), `NumericSignature5UP`, `FiberEmbeddedRelation` (`5iBER` — 5UP Indexed Bundle of Embedded Relations), and `primorialLadder` (`5UP` `P_2# = 6` through `19UP` `P_8# = 9,699,690`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  public import Topologies.PrimeModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.FiveUP_19UPSpace

  @[expose] public section
  ```
- **Exported Definitions & Types (Complete 14-Procession `5UP` / `19UP` / `5iBER` Registry):**
  ```lean
  /-- Enumeration of the 14 canonical 5UP / 19UP Procession families (`2026-10-03` Registry + `2026-10-05` Geometric LPF-Rail). -/
  inductive ProcessionFamilyKind where
    | UnitProcession                -- #1: (N, lpf(N), N / lpf(N))
    | SquaresProcession             -- #2: (N, max {d ∣ N : d ≤ ⌊√N⌋}, N / Y_□)
    | InverseProcession             -- #3: (N, N / lpf(N), lpf(N))
    | ModularProcession             -- #4: (N, ⌊N / F⌋, N mod F)
    | TotientProcession             -- #5: (N, φ(N), N / φ(N) ∈ ℚ)
    | ProximityProcession           -- #6: (N, N - P_prev(N), P_next(N) - N)
    | OmegaProcession               -- #7: (N, Ω(N), ω(N))
    | PartitionProcession           -- #8: (E, R ∈ ℚ, K_min)
    | ScaleInvariantProcession      -- #9: (N, ⌊log_2 N⌋, N - 2^Y)
    | SqrtPrimeBoundaryProcession   -- #10 (19UP): Option (min {p ∣ E : Prime p ∧ p > ⌊√E⌋}, E - Y)
    | LeastOddFactorProcession      -- #11 (19UP): Option (min {p ∣ E : Prime p ∧ p > 2}, E - W)
    | MidpointPrimeProcession       -- #12 (19UP): (E, min {p prime : p > E/2}, E - S)
    | ComplementaryProcession       -- #13: (E, p, E - p) for 3 ≤ p ≤ E/2
    | GeometricLPFRailProcession    -- #14 (2026-10-05): (N, 2(N + lpf(N)), Ω(N), ω(N))
    deriving DecidableEq, Repr

  /-- `#6` `ProximityProcession`: `(N, N - P_prev(N), P_next(N) - N)` measuring external prime-desert span
      (`prevPrimeBelow N = max {p ∈ [2, N) | Prime p}` with `0` for `N ≤ 2`; `nextPrimeAbove N = min {p > N | Prime p}`). -/
  def prevPrimeBelow (N : ℕ) : ℕ :=
    let S := (Finset.Ico 2 N).filter (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅)
    if h : S.Nonempty then S.max' h else 0

  noncomputable def nextPrimeAbove (N : ℕ) : ℕ :=
    Nat.find (Nat.exists_infinite_primes (N + 1))

  noncomputable def proximityProcessionChart (N : ℕ) : ℕ × ℕ × ℕ :=
    (N, N - prevPrimeBelow N, nextPrimeAbove N - N)

  /-- `#13` `ComplementaryProcession`: layered Goldbach candidate space `(E, p, E - p)` over `3 ≤ p ≤ E / 2`. -/
  def complementaryProcessionLayer (E : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc 3 (E / 2)).filter
      (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅)).image (fun p => (E, p, E - p))

  /-- `#8` `PartitionProcession`: indexed by `(E, R ∈ ℚ)` with mirror fracture anchors `M_1 = (1/2 - R)E`, `M_2 = (1/2 + R)E` and `K_min`. -/
  def partitionLowerAnchorQ (E : ℕ) (R : ℚ) : ℚ := ((1 : ℚ) / 2 - R) * (E : ℚ)
  def partitionUpperAnchorQ (E : ℕ) (R : ℚ) : ℚ := ((1 : ℚ) / 2 + R) * (E : ℚ)
  def partitionKMinQ (E : ℕ) (R : ℚ) : Option ℚ :=
    let W := (complementaryProcessionLayer E).filter
      (fun t => Domains.PvenDomains.detectionZeroSupport t.2.2 == ∅)
    let D := W.image (fun t => |(t.2.1 : ℚ) - partitionLowerAnchorQ E R|)
    if h : D.Nonempty then some (D.min' h) else none

  /-- `#10` `SqrtPrimeBoundaryProcession` (`19UP` branch — distinct from `SquaresProcession`!):
      selects least prime divisor `p > ⌊√X⌋` and additive complement `X - Y` (`none` if none exists). -/
  def sqrtPrimeBoundaryProcession (X : ℕ) : Option (ℕ × ℕ) :=
    let S := (Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport X).filter
      (fun p => Domains.NaturalNumbers.isqrtExec X < p)
    if h : S.Nonempty then
      let Y := S.min' h
      some (Y, X - Y)
    else none

  /-- `#11` `LeastOddFactorProcession` (`19UP` branch): least odd prime divisor `W > 2` and additive complement `X - W`. -/
  def leastOddFactorProcession (X : ℕ) : Option (ℕ × ℕ) :=
    let S := (Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport X).filter (fun p => 2 < p)
    if h : S.Nonempty then
      let W := S.min' h
      some (W, X - W)
    else none

  /-- `#12` `MidpointPrimeProcession` (`19UP` branch): first prime `S > E / 2` and complement `T = E - S`. -/
  noncomputable def midpointPrimeProcessionChart (E : ℕ) : ℕ × ℕ × ℕ :=
    let S := nextPrimeAbove (E / 2)
    (E, S, E - S)

  /-- Dual GPF ownership view `(N, GPF(N), N / GPF(N))` (`Step72` Class 3B; retained as dual view, not replacing LPF). -/
  def gpfDualChart (N : ℕ) : ℕ × ℕ × ℕ :=
    if N == 0 then (0, 0, 0)
    else
      let S := Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport N
      let g := if h : S.Nonempty then S.max' h else 1
      (N, g, N / g)

  /-- **`NumericSignature5UP`:** heterogeneous bundle of compatible procession states over shared cardinal `X`
      (explicitly typed rather than forced into a fixed 19D Euclidean vector). -/
  structure NumericSignature5UP (X : ℕ) where
    unitState : ℕ × ℕ × ℕ
    inverseState : ℕ × ℕ × ℕ
    squaresState : ℕ × ℕ × ℕ
    geometricRailState : ArithmeticTopologies.CombinedGeometricState
    omegaState : ℕ × ℕ × ℕ
    totientState : ℕ × ℕ × ℚ
    scaleState : ℕ × ℕ × ℕ
    fmsZeroSurplus : ℕ

  def numericSignature5UPOf (X : ℕ) : NumericSignature5UP X :=
    { unitState := Domains.PvenDomains.unitProcessionChart X
      inverseState := Domains.PvenDomains.inverseProcessionChart X
      squaresState := GeometricTopologies.squaresProcessionChart X
      geometricRailState := ArithmeticTopologies.combinedGeometricStateOf X
      omegaState := Domains.ExactExponentDomains_PrimeEx.omegaProcessionChart X
      totientState := ModularTopologies.totientProcessionChart X
      scaleState := PureBaseN.scaleInvariantProcessionChart X
      fmsZeroSurplus := PrimeModularSignatures.fmsPmsZeroSurplus X }

  /-- **`FiberEmbeddedRelation` (`5iBER` — 5UP Indexed Bundle of Embedded Relations):**
      Typed relational bridge between two indexed procession maps `P₁ : I₁ → S₁` and `P₂ : I₂ → S₂`. -/
  structure FiberEmbeddedRelation {I₁ S₁ I₂ S₂ : Type}
      (P₁ : Domains.NaturalNumbers.ProcessionMap I₁ S₁)
      (P₂ : Domains.NaturalNumbers.ProcessionMap I₂ S₂) where
    alignIndex : I₁ → I₂ → Prop
    relState : S₁ → S₂ → Prop
    h_sound : ∀ i₁ i₂, alignIndex i₁ i₂ → relState (P₁ i₁) (P₂ i₂)

  /-- Primorial wheel ladder from `5UP` (`P_2# = 6`) through `19UP` (`P_8# = 19# = 9,699,690`). -/
  def primorialLadder : Fin 8 → ℕ
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 6
    | ⟨2, _⟩ => 30
    | ⟨3, _⟩ => 210
    | ⟨4, _⟩ => 2310
    | ⟨5, _⟩ => 30030
    | ⟨6, _⟩ => 510510
    | ⟨7, _⟩ => 9699690

  abbrev W_5UP : ℕ := 6
  abbrev W_19UP : ℕ := 9699690
  ```
- **Exported Theorems (Cross-Procession Bridges & `19UP` Pairing Laws):**
  ```lean
  theorem proximityProcession_gap_span {N : ℕ} (hN : 3 ≤ N) :
      let (_, y, z) := proximityProcessionChart N
      prevPrimeBelow N < N ∧ N < nextPrimeAbove N ∧
      y + z = nextPrimeAbove N - prevPrimeBelow N
  theorem leastOdd_lt_sqrtPrimeBoundary_when_both_defined {X W V Y Z : ℕ}
      (h_odd : leastOddFactorProcession X = some (W, V))
      (h_hi : sqrtPrimeBoundaryProcession X = some (Y, Z)) :
      W ≤ Y ∧ (X % 2 = 1 → ¬ Nat.Prime X → W < Y) ∧ Domains.NaturalNumbers.isqrtExec X < Y
  theorem midpointPrimeProcession_goldbach_criterion {E : ℕ} (hE : 6 ≤ E) (hEven : E % 2 = 0) :
      let (_, S, T) := midpointPrimeProcessionChart E
      T ≤ E / 2 ∧ E / 2 < S ∧ (Nat.Prime T → Nat.Prime S ∧ S + T = E)
  theorem unit_squares_agree_iff_prime_or_primeSquare_or_semiprime_minFac {N : ℕ} (hN : 2 ≤ N) :
      (¬ Nat.Prime N →
        (Domains.PvenDomains.unitYV4 N = GeometricTopologies.squareYV4 N ↔
          ∀ d : ℕ, 2 ≤ d → d ∣ N → d ≤ Domains.NaturalNumbers.isqrtExec N →
            d = Domains.PvenDomains.unitYV4 N))
  theorem primorialLadder_pos_and_dvd_succ (s : Fin 7) :
      1 ≤ primorialLadder s.castSucc ∧ primorialLadder s.castSucc ∣ primorialLadder s.succ
  theorem gpfDualChart_reconstruct {N : ℕ} (hN : 2 ≤ N) :
      let (x, g, u) := gpfDualChart N
      x = N ∧ Nat.Prime g ∧ g * u = N ∧
        ∀ p ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport N, p ≤ g
  theorem numericSignature5UPOf_fields (X : ℕ) :
      (numericSignature5UPOf X).unitState = Domains.PvenDomains.unitProcessionChart X ∧
      (numericSignature5UPOf X).inverseState = Domains.PvenDomains.inverseProcessionChart X ∧
      (numericSignature5UPOf X).squaresState = GeometricTopologies.squaresProcessionChart X ∧
      (numericSignature5UPOf X).geometricRailState = ArithmeticTopologies.combinedGeometricStateOf X ∧
      (numericSignature5UPOf X).omegaState = Domains.ExactExponentDomains_PrimeEx.omegaProcessionChart X ∧
      (numericSignature5UPOf X).totientState = ModularTopologies.totientProcessionChart X ∧
      (numericSignature5UPOf X).scaleState = PureBaseN.scaleInvariantProcessionChart X ∧
      (numericSignature5UPOf X).fmsZeroSurplus = PrimeModularSignatures.fmsPmsZeroSurplus X
  theorem partitionKMinQ_eq_none_iff_and_le_witness (E : ℕ) (R : ℚ) :
      (partitionLowerAnchorQ E R + partitionUpperAnchorQ E R = (E : ℚ)) ∧
      (partitionKMinQ E R = none ↔
        ∀ p : ℕ, 3 ≤ p → p ≤ E / 2 → ¬ (Nat.Prime p ∧ Nat.Prime (E - p))) ∧
      (∀ p : ℕ, 3 ≤ p → p ≤ E / 2 → Nat.Prime p → Nat.Prime (E - p) →
        ∃ d : ℚ, partitionKMinQ E R = some d ∧ d ≤ |(p : ℚ) - partitionLowerAnchorQ E R|)
  ```

---

## `#015` — `Topologies.ComplexExtensionTopology` `[QUARANTINED ℝ/ℂ]`
- **Live Module:** [ComplexExtensionTopology.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ComplexExtensionTopology.lean)
- **Quarantine Status:** **`[QUARANTINED ℝ/ℂ]` (`quarantined_rc: true`)** — Consumed **only** by `#085` `Operations.ReciprocityRules.ComplexReciprocalRules`, `#120` `RiemannHypothesis.ComplexBridge.DualChannelSQABackbone`, and opt-in `RiemannHypothesis.Research.*` (`0` downstream consumers on the discrete backbone).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.RealNumbers
  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.ModularTopologies
  public import Mathlib.Basic.Complex.Basic

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.ComplexExtensionTopology

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  noncomputable def complexGridEmbed (t_wave r_slot : ℕ) : ℂ :=
    (t_wave : ℂ) + Complex.I * (r_slot : ℂ)
  noncomputable def signedComplexGridEmbed (t_wave r_slot : ℤ) : ℂ :=
    (t_wave : ℂ) + Complex.I * (r_slot : ℂ)
  noncomputable def gaussIntToComplex :
      Topologies.Domains.SignedIntegerDomains.GaussInt →+* ℂ

  theorem complexGridEmbed_re_im (t_wave r_slot : ℕ) :
      (complexGridEmbed t_wave r_slot).re = (t_wave : ℝ) ∧
      (complexGridEmbed t_wave r_slot).im = (r_slot : ℝ)
  theorem complexGridEmbed_injective : Function.Injective2 complexGridEmbed
  theorem signedComplexGridEmbed_coe_nat (t r : ℕ) :
      signedComplexGridEmbed (t : ℤ) (r : ℤ) = complexGridEmbed t r
  theorem signedComplexGridEmbed_re_im (t_wave r_slot : ℤ) :
      (signedComplexGridEmbed t_wave r_slot).re = (t_wave : ℝ) ∧
      (signedComplexGridEmbed t_wave r_slot).im = (r_slot : ℝ)
  theorem signedComplexGridEmbed_injective : Function.Injective2 signedComplexGridEmbed
  theorem gaussIntToComplex_injective : Function.Injective gaussIntToComplex
  theorem gaussIntToComplex_conj (z : Topologies.Domains.SignedIntegerDomains.GaussInt) :
      gaussIntToComplex (Topologies.Domains.SignedIntegerDomains.gaussConj z) =
        starRingEnd ℂ (gaussIntToComplex z)
  ```
