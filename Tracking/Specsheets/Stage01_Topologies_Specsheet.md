# Stage 1 Specsheet — `Topologies/` (`15` Modules: `#001`–`#015`)

- **Folder:** [Topologies/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies) (`4` modules in `Domains/` + `11` root modules)
- **Stage Role:** Foundational discrete carrier domains, `natMin` / `isqrtExec` / `sumFromTo` constructive arithmetic primitives, base-$B$ recursive quotient towers, `(0, 1)` absorber/monad exclusions, clopen fiber-chart topologies (`TopologicalSpace` paired with computable `Set`/`Finset` charts), 2D/6D coordinate grid charts, modular/prime signatures, the **`GUARD-44` Wave-Shear Quotient CRT Bridge Guard**, and `5UP`–`19UP` ladder spaces (plus `2` quarantined `ℝ`/`ℂ` modules isolated from the discrete backbone).
- **Quarantine Summary:** `13` Main Discrete Backbone modules (`quarantined_rc: false`); `2` Quarantined Analytic modules (`#004` `Topologies.Domains.RealNumbers`, `#015` `Topologies.ComplexExtensionTopology`, `quarantined_rc: true`).

---

## `#001` — `Topologies.Domains.NaturalNumbers`
- **Stub:** [NaturalNumbers.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/NaturalNumbers.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of [Topology.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Coordinates/Topology.lean) (Tier 1, `0` `omega`), [SquareOnsetWaveSumBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/SquareOnsetWaveSumBridge_v1.lean) (`natMin`, `sumFromTo`, Tier 1), and `isqrtExec` from [Step256a_VerifiedSqrtPrimeEvaluatorAndPrefix5550Closure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step256a_VerifiedSqrtPrimeEvaluatorAndPrefix5550Closure_v1.lean) (Tier 1, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Mathlib.Topology.Order
  public import Mathlib.Data.Finset.Basic

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.NaturalNumbers

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Branch-free `ℕ` minimum (`GUARD-31`): avoids `ite`/`min` opacity in kernel reduction and `linarith`. -/
  def natMin (a b : ℕ) : ℕ := a - (a - b)

  /-- Branch-free `ℕ` maximum dual to `natMin`: `a + (b - a)`. -/
  def natMax (a b : ℕ) : ℕ := a + (b - a)

  /-- Structural-recursion integer square root (`GUARD-40`): `r^2 ≤ n < (r + 1)^2` reducible by `rfl`. -/
  def isqrtExecAux (n : ℕ) : ℕ → ℕ
    | 0 => 0
    | k + 1 =>
      let r := isqrtExecAux n k
      if (r + 1) * (r + 1) ≤ n then r + 1 else r

  def isqrtExec (n : ℕ) : ℕ := isqrtExecAux n n

  /-- Linear structural-recursion interval sum `∑_{m = a}^{a + len - 1} f m` (`GUARD-33`). -/
  def sumFromTo (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
    | 0 => 0
    | len + 1 => sumFromTo f a len + f (a + len)

  /-- Strictly positive natural carrier `{n : ℕ | 1 ≤ n}` for physical number-line coordinates. -/
  def NatPosSet : Set ℕ := {n : ℕ | 1 ≤ n}

  /-- Computable finite window `[lo, hi]` intersected with `NatPosSet`. -/
  def posWindowFinset (lo hi : ℕ) : Finset ℕ :=
    (Finset.Icc (natMax 1 lo) hi)

  /-- Clopen discrete fiber chart pairing a computable `ℕ → Bool` predicate with `DiscreteTopology ℕ`. -/
  structure DiscreteFiberChart where
    memBool : ℕ → Bool
    carrier : Set ℕ := {n : ℕ | memBool n = true}
  ```
- **Exported Theorems:**
  ```lean
  theorem natMin_le_left (a b : ℕ) : natMin a b ≤ a
  theorem natMin_le_right (a b : ℕ) : natMin a b ≤ b
  theorem le_natMin_iff {c a b : ℕ} : c ≤ natMin a b ↔ c ≤ a ∧ c ≤ b
  theorem natMin_comm (a b : ℕ) : natMin a b = natMin b a
  theorem natMin_eq_min (a b : ℕ) : natMin a b = min a b
  theorem isqrtExec_spec (n : ℕ) :
      isqrtExec n * isqrtExec n ≤ n ∧ n < (isqrtExec n + 1) * (isqrtExec n + 1)
  theorem isqrtExec_eq_sqrt (n : ℕ) : isqrtExec n = Nat.sqrt n
  theorem sumFromTo_succ (f : ℕ → ℕ) (a len : ℕ) :
      sumFromTo f a (len + 1) = sumFromTo f a len + f (a + len)
  theorem discreteFiberChart_isClopen [TopologicalSpace ℕ] [DiscreteTopology ℕ]
      (C : DiscreteFiberChart) : IsClopen C.carrier
  ```
- **Proof Mechanics & Guardrails:** Proved strictly via `Nat.sub_le`, `Nat.add_sub_of_le`, `le_antisymm`, structural induction on `k`/`len`, and `isClopen_discrete` (`GUARD-01`, `GUARD-31`, `GUARD-33`, `GUARD-40`).

---

## `#002` — `Topologies.Domains.PvenDomains`
- **Stub:** [PvenDomains.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/PvenDomains.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [FactorialFirstOwnerDefs.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/FactorialFirstOwnerDefs.lean) (Tier 1, `0` `omega`) and [FactorialFirstOwnerPrimeEquiv.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/FactorialFirstOwnerPrimeEquiv.lean) (Tier 2: scrub `2` `omega` lines via `Nat.minFac_prime` / `Nat.minFac_le_of_dvd`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers
  public import Mathlib.Data.Nat.Prime.Basic

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.PvenDomains

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Relational first-owner predicate (`LPF` without pre-assumed prime table):
      `d ≥ 2`, `d ∣ m`, and no `2 ≤ j < d` divides `m`. -/
  def IsFirstOwner (m d : ℕ) : Prop :=
    2 ≤ d ∧ d ∣ m ∧ ∀ j : ℕ, 2 ≤ j → j < d → ¬ (j ∣ m)

  /-- The raw `d`-divisible P-ven ray `P_d = {m ≥ 1 | d ∣ m}` (`2`-ven = evens, `3`-ven, `5`-ven, ...). -/
  def pvenRaySet (d : ℕ) : Set ℕ := {m : ℕ | 1 ≤ m ∧ d ∣ m}

  /-- Proper composite P-ven ray `{m | d < m ∧ d ∣ m}` excluding the generator head `d` itself. -/
  def properPvenRaySet (d : ℕ) : Set ℕ := {m : ℕ | d < m ∧ d ∣ m}

  /-- First-owned P-ven layer `{m ≥ 2 | IsFirstOwner m d}` (disjoint LPF fiber of `d`). -/
  def firstOwnerFiberSet (d : ℕ) : Set ℕ := {m : ℕ | 2 ≤ m ∧ IsFirstOwner m d}

  /-- Finite first-owner layer on `[2, N]`. -/
  noncomputable def firstOwnerLayerFinset (N d : ℕ) : Finset ℕ :=
    (Finset.Icc 2 N).filter (fun m => IsFirstOwner m d)
  ```
- **Exported Theorems:**
  ```lean
  theorem isFirstOwner_unique {m d₁ d₂ : ℕ}
      (h₁ : IsFirstOwner m d₁) (h₂ : IsFirstOwner m d₂) : d₁ = d₂
  theorem firstOwnerLayerFinset_disjoint {N d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
      Disjoint (firstOwnerLayerFinset N d₁) (firstOwnerLayerFinset N d₂)
  theorem isFirstOwner_iff_minFac_eq {m d : ℕ} (hm : 2 ≤ m) :
      IsFirstOwner m d ↔ m.minFac = d
  theorem prime_of_isFirstOwner {m d : ℕ} (hm : 2 ≤ m) (h : IsFirstOwner m d) : Nat.Prime d
  theorem isFirstOwner_self_iff_prime {p : ℕ} (hp2 : 2 ≤ p) :
      IsFirstOwner p p ↔ Nat.Prime p
  ```
- **Proof Mechanics & Guardrails:** Pure divisibility transitivity + `Nat.minFac_dvd` / `Nat.minFac_le_of_dvd`; reserves `d` for P-ven divisors (`GUARD-24`).

---

## `#003` — `Topologies.Domains.ExactExponentDomains_PrimeEx`
- **Stub:** [ExactExponentDomains_PrimeEx.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/ExactExponentDomains_PrimeEx.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of `eDepthExec` / `eMaxExec` (`Step255a` Tier-1 multiplicative valuation lemmas, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.PvenDomains

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Fuel-bounded exact exponent depth `v_p(n)` for `p ≥ 2` and `n ≥ 1` (returns `0` if `n = 0` or `p < 2`). -/
  def eDepthAux (p : ℕ) : ℕ → ℕ → ℕ
    | 0, _ => 0
    | fuel + 1, m =>
      if 2 ≤ p ∧ 1 ≤ m ∧ m % p = 0 then 1 + eDepthAux p fuel (m / p) else 0

  def eDepthExec (n p : ℕ) : ℕ := eDepthAux p n n

  /-- Exact prime-power divisor `p ^ (eDepthExec n p)` extracted from `n`. -/
  def eMaxExec (n p : ℕ) : ℕ := p ^ eDepthExec n p

  /-- Exact exponent cell `{n ≥ 1 | p^e ∣ n ∧ ¬ p^(e + 1) ∣ n}`. -/
  def exactExponentCell (p e : ℕ) : Set ℕ :=
    {n : ℕ | 1 ≤ n ∧ p ^ e ∣ n ∧ ¬ (p ^ (e + 1) ∣ n)}
  ```
- **Exported Theorems:**
  ```lean
  theorem eDepthExec_spec {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
      p ^ eDepthExec n p ∣ n ∧ ¬ (p ^ (eDepthExec n p + 1) ∣ n)
  theorem pow_dvd_iff_le_eDepthExec {n p e : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
      p ^ e ∣ n ↔ e ≤ eDepthExec n p
  theorem mem_exactExponentCell_iff {n p e : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
      n ∈ exactExponentCell p e ↔ eDepthExec n p = e
  theorem eDepthExec_mul {x y p : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : Nat.Prime p) :
      eDepthExec (x * y) p = eDepthExec x p + eDepthExec y p
  theorem exactExponentCell_disjoint {p e₁ e₂ : ℕ} (hp : 2 ≤ p) (hne : e₁ ≠ e₂) :
      Disjoint (exactExponentCell p e₁) (exactExponentCell p e₂)
  ```
- **Proof Mechanics & Guardrails:** Structural induction on fuel using `Nat.div_lt_self`, `Nat.dvd_iff_mod_eq_zero`, and `Nat.Prime.dvd_mul` (`GUARD-01`, `GUARD-37`).

---

## `#004` — `Topologies.Domains.RealNumbers` `[QUARANTINED ℝ/ℂ]`
- **Stub:** [RealNumbers.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/RealNumbers.leanholder)
- **Quarantine Status:** **`[QUARANTINED ℝ/ℂ]` (`quarantined_rc: true`)** — Strictly forbidden as an import to any non-quarantined module (`GUARD-06`, `GUARD-30`). Consumed **only** by `#015` `Topologies.ComplexExtensionTopology`.
- **Allowed Source Provenance:** Clean-room wrapper over `Mathlib.Topology.Instances.Real` + rational bracket interface from `FiveUPTernaryCrossover.sqrt_bracket` (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers
  public import Mathlib.Topology.Instances.Real

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.RealNumbers

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Order-embedding cast `ℕ → ℝ` for quarantined analytic comparison envelopes only. -/
  def natToRealEmbed (n : ℕ) : ℝ := (n : ℝ)

  /-- Certified rational bracket `[lo, hi]` around a real value `y : ℝ`. -/
  def InRationalBracket (lo hi : ℚ) (y : ℝ) : Prop :=
    ((lo : ℚ) : ℝ) ≤ y ∧ y ≤ ((hi : ℚ) : ℝ)
  ```
- **Exported Theorems:**
  ```lean
  theorem natToRealEmbed_strictMono : StrictMono natToRealEmbed
  theorem certified_sqrt_bracket {a b lo hi : ℚ}
      (hlo : (0 : ℚ) ≤ lo) (hhi : (0 : ℚ) ≤ hi)
      (hl : lo ^ 2 ≤ a) (hh : b ≤ hi ^ 2) {y : ℝ}
      (hay : ((a : ℚ) : ℝ) ≤ y) (hyb : y ≤ ((b : ℚ) : ℝ)) :
      InRationalBracket lo hi (Real.sqrt y)
  ```

---

## `#005` — `Topologies.PureBaseN`
- **Stub:** [PureBaseN.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/PureBaseN.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [AffineScaleCore.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/AffineScaleCore.lean) (Tier 2: scrub `1` `omega` at `cases e` via `Nat.not_lt_zero`), [RecursiveQuotientProcession.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/RecursiveQuotientProcession.lean) (Tier 2: scrub `2` `omega`), and [Scale5iBERBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/Scale5iBERBridge.lean) (Tier 1, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.PureBaseN

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Canonical affine value `M * B^e + C`. -/
  def affineValue (B M e C : ℕ) : ℕ := M * B ^ e + C

  /-- Canonical affine-scale relation `N = M * B^e + C` with `1 < B`, `0 < M`, `0 < e`, `C < B`, `¬ B ∣ M`. -/
  def AffineScaleRel (N B e M C : ℕ) : Prop :=
    1 < B ∧ 0 < M ∧ 0 < e ∧ C < B ∧ ¬ (B ∣ M) ∧ N = affineValue B M e C

  def affineOffset (B N : ℕ) : ℕ := N % B
  def affineCarrier (B N : ℕ) : ℕ := N - affineOffset B N

  /-- Iterated base-`B` quotient tower `Q_k(B, N) = ⌊N / B^k⌋`. -/
  def quotientIter (B : ℕ) : ℕ → ℕ → ℕ
    | 0, N => N
    | k + 1, N => quotientIter B k N / B

  /-- Base-`B` digit at place `k`: `quotientIter B k N % B`. -/
  def baseNDigit (B k N : ℕ) : ℕ := quotientIter B k N % B
  ```
- **Exported Theorems:**
  ```lean
  theorem affineValue_mod_base {B M e C : ℕ} (he : 0 < e) (hC : C < B) :
      affineValue B M e C % B = C
  theorem affineScaleRel_offset_eq {N B e M C : ℕ} (h : AffineScaleRel N B e M C) :
      affineOffset B N = C
  theorem affineScaleRel_carrier_eq {N B e M C : ℕ} (h : AffineScaleRel N B e M C) :
      affineCarrier B N = M * B ^ e
  theorem quotientIter_eq_div_pow (B k N : ℕ) :
      quotientIter B k N = N / (B ^ k)
  theorem baseN_div_mod_reconstruct (B N : ℕ) :
      B * (N / B) + (N % B) = N
  ```

---

## `#006` — `Topologies.AbsorbersNeutralElementsAndExclusions`
- **Stub:** [AbsorbersNeutralElementsAndExclusions.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/AbsorbersNeutralElementsAndExclusions.leanholder) (`209` bytes of architectural notes read and preserved)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Notes in `AbsorbersNeutralElementsAndExclusions.leanholder` + Stage 1 `(0, 1)` anchor laws from [Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean) (scrub `1` `omega` via `lt_of_lt_of_le Nat.one_lt_two hq`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.ExactExponentDomains_PrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.AbsorbersNeutralElementsAndExclusions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Fourfold foundational partition of `ℕ` before composite/prime wave analysis:
      `ZeroSink` (`0`, universal multiplicative absorber / zero-phase origin),
      `UnitMonad` (`1`, multiplicative neutral element / species `UNIT`),
      `PrimeSource` (`p` prime), and `CompositeBody` (`n ≥ 4` non-prime). -/
  inductive ArithmeticRoleClass where
    | ZeroSink : ArithmeticRoleClass
    | UnitMonad : ArithmeticRoleClass
    | PrimeSource : ArithmeticRoleClass
    | CompositeBody : ArithmeticRoleClass
    deriving DecidableEq, Repr

  /-- Non-absorber physical wave carrier `{n : ℕ | 2 ≤ n}` excluding `0` and `1`. -/
  def ActiveWaveDomain : Set ℕ := {n : ℕ | 2 ≤ n}

  /-- Universal zero-phase sink predicate: every modulus `m ≥ 1` divides `0` with quotient `0` and residue `0`. -/
  def IsZeroPhaseSink (x : ℕ) : Prop := ∀ m : ℕ, 1 ≤ m → m ∣ x ∧ x / m = 0 ∧ x % m = 0

  /-- Multiplicative neutral monad predicate: no modulus `m ≥ 2` divides `x`, and `eDepthExec x p = 0` for all `p ≥ 2`. -/
  def IsNeutralMonad (x : ℕ) : Prop :=
    1 ≤ x ∧ ∀ p : ℕ, 2 ≤ p → ExactExponentDomains_PrimeEx.eDepthExec x p = 0
  ```
- **Exported Theorems:**
  ```lean
  theorem zero_isZeroPhaseSink : IsZeroPhaseSink 0
  theorem isZeroPhaseSink_iff_eq_zero {x : ℕ} : IsZeroPhaseSink x ↔ x = 0
  theorem one_isNeutralMonad : IsNeutralMonad 1
  theorem isNeutralMonad_iff_eq_one {x : ℕ} : IsNeutralMonad x ↔ x = 1
  theorem activeWaveDomain_iff_ne_zero_ne_one (n : ℕ) :
      n ∈ ActiveWaveDomain ↔ n ≠ 0 ∧ n ≠ 1
  theorem activeWaveDomain_has_firstOwner {n : ℕ} (hn : n ∈ ActiveWaveDomain) :
      ∃ d : ℕ, PvenDomains.IsFirstOwner n d
  ```

---

## `#007` — `Topologies.ArithmeticTopologies`
- **Stub:** [ArithmeticTopologies.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ArithmeticTopologies.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of Furstenberg / Golomb arithmetic-progression clopen cylinder basis over `ℕ` paired with computable residue-fiber membership.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.PureBaseN
  public import Topologies.AbsorbersNeutralElementsAndExclusions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.ArithmeticTopologies

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Arithmetic progression cylinder `AP(A, r) = {n : ℕ | n % A = r % A}` for `A ≥ 1`. -/
  structure ArithmeticCylinder where
    modulus : ℕ
    phase : ℕ
    h_mod_pos : 1 ≤ modulus

  def ArithmeticCylinder.carrier (C : ArithmeticCylinder) : Set ℕ :=
    {n : ℕ | n % C.modulus = C.phase % C.modulus}

  def ArithmeticCylinder.memBool (C : ArithmeticCylinder) (n : ℕ) : Bool :=
    decide (n % C.modulus = C.phase % C.modulus)

  /-- The Furstenberg topology on `ℕ` generated by all `ArithmeticCylinder` sets. -/
  def furstenbergTopology : TopologicalSpace ℕ :=
    TopologicalSpace.generateFrom {S : Set ℕ | ∃ C : ArithmeticCylinder, S = C.carrier}
  ```
- **Exported Theorems:**
  ```lean
  theorem mem_cylinder_iff (C : ArithmeticCylinder) (n : ℕ) :
      n ∈ C.carrier ↔ C.memBool n = true
  theorem cylinder_compl_eq_biUnion (C : ArithmeticCylinder) :
      C.carrierᶜ = ⋃ r ∈ (Finset.range C.modulus).Erase (C.phase % C.modulus),
        (ArithmeticCylinder.mk C.modulus r C.h_mod_pos).carrier
  theorem cylinder_isOpen_furstenberg (C : ArithmeticCylinder) :
      @IsOpen ℕ furstenbergTopology C.carrier
  theorem cylinder_isClosed_furstenberg (C : ArithmeticCylinder) :
      @IsClosed ℕ furstenbergTopology C.carrier
  theorem cylinder_isClopen_furstenberg (C : ArithmeticCylinder) :
      @IsClopen ℕ furstenbergTopology C.carrier
  ```
  *(Note: use `(Finset.range C.modulus).erase (C.phase % C.modulus)` in Lean 4 Mathlib.)*

---

## `#008` — `Topologies.ModularTopologies`
- **Stub:** [ModularTopologies.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ModularTopologies.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of wheel-residue unit cosets, complement residue involutions, and coprime coset refinement laws (`PrefixWaveRecurrence.lean` Tier-1 patterns, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ArithmeticTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.ModularTopologies

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Canonical reduced residues `[0, W)` coprime to wheel modulus `W ≥ 1`. -/
  def unitResidueFinset (W : ℕ) : Finset ℕ :=
    (Finset.range W).filter (fun r => Nat.Coprime r W)

  /-- Wheel survivor set `{n : ℕ | Nat.Coprime n W}` on `ℕ`. -/
  def wheelSurvivorSet (W : ℕ) : Set ℕ :=
    {n : ℕ | Nat.Coprime n W}

  /-- Modular reflection `r ↦ (E + W - r % W) % W` inside `[0, W)` for target `E`. -/
  def modularReflect (W E r : ℕ) : ℕ :=
    (E % W + W - (r % W)) % W
  ```
- **Exported Theorems:**
  ```lean
  theorem mem_unitResidueFinset_iff {W r : ℕ} :
      r ∈ unitResidueFinset W ↔ r < W ∧ Nat.Coprime r W
  theorem mod_mem_unitResidueFinset_iff {W n : ℕ} (hW : 1 ≤ W) :
      n % W ∈ unitResidueFinset W ↔ n ∈ wheelSurvivorSet W
  theorem wheelSurvivorSet_antitone_of_dvd {W₁ W₂ : ℕ} (hdvd : W₁ ∣ W₂) :
      wheelSurvivorSet W₂ ⊆ wheelSurvivorSet W₁
  theorem modularReflect_lt {W E r : ℕ} (hW : 1 ≤ W) :
      modularReflect W E r < W
  theorem modularReflect_add_mod {W E r : ℕ} (hW : 1 ≤ W) :
      (r + modularReflect W E r) % W = E % W
  theorem modularReflect_involutive {W E r : ℕ} (hW : 1 ≤ W) (hr : r < W) :
      modularReflect W E (modularReflect W E r) = r
  ```

---

## `#009` — `Topologies.GeometricTopologies`
- **Stub:** [GeometricTopologies.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/GeometricTopologies.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of square/cube power horizons, hyperbola divisor balance $d \le \sqrt{n} \lor n/d \le \sqrt{n}$, and integer root shells (`TP-CC.pdf` `lt_of_mul_self_lt_mul_self` / `minFac_mul_minFac_le` scrubbed of `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.PureBaseN
  public import Topologies.Domains.ExactExponentDomains_PrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.GeometricTopologies

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Consecutive square shell `[m^2, (m + 1)^2)` indexing geometric root horizon `m = ⌊√n⌋`. -/
  def squareShellFinset (m : ℕ) : Finset ℕ :=
    Finset.Ico (m * m) ((m + 1) * (m + 1))

  /-- Consecutive cube shell `[m^3, (m + 1)^3)`. -/
  def cubeShellFinset (m : ℕ) : Finset ℕ :=
    Finset.Ico (m ^ 3) ((m + 1) ^ 3)

  /-- Divisor-cofactor hyperbola pair `(d, u)` satisfying `d * u = n` and `d ≤ u`. -/
  structure HyperbolaDivisorPair (n : ℕ) where
    d : ℕ
    u : ℕ
    h_prod : d * u = n
    h_le : d ≤ u
  ```
- **Exported Theorems:**
  ```lean
  theorem lt_of_mul_self_lt_mul_self {a b : ℕ} (h : a * a < b * b) : a < b
  theorem mem_squareShellFinset_iff_isqrtExec {m n : ℕ} :
      n ∈ squareShellFinset m ↔ NaturalNumbers.isqrtExec n = m
  theorem squareShellFinset_card (m : ℕ) :
      (squareShellFinset m).card = 2 * m + 1
  theorem hyperbola_divisor_le_isqrtExec {n : ℕ} (P : HyperbolaDivisorPair n) :
      P.d ≤ NaturalNumbers.isqrtExec n
  theorem composite_minFac_le_isqrtExec {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
      n.minFac * n.minFac ≤ n ∧ n.minFac ≤ NaturalNumbers.isqrtExec n
  ```

---

## `#010` — `Topologies.CoordinateGridTopology`
- **Stub:** [CoordinateGridTopology.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/CoordinateGridTopology.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Topology.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Coordinates/Topology.lean) (`FiberCoord`, Tier 1, `0` `omega`), [UnitProgression.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Coordinates/UnitProgression.lean) (Tier 1, `0` `omega`), plus `IdeasConvoContinued.pdf` Prefix $[1, A) \sqcup \bigsqcup_{t \ge 1} [tA, (t+1)A)$ decomposition and 6D residual lift $\alpha(r) = (\lfloor r / q_i \rfloor)_{i=1}^6$.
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
  /-- Canonical 2D anchor-grid coordinate `(t_wave, r_slot)` for anchor `A ≥ 1`:
      `t_wave = 0` is the Prefix `[1, A)`, and `t_wave ≥ 1` is Wave `t` `[t*A, (t+1)*A)`. -/
  structure GridCoord (A : ℕ) where
    t_wave : ℕ
    r_slot : ℕ
    h_slot_lt : r_slot < A
    deriving DecidableEq, Repr

  def toGridCoord (A : ℕ) (hA : 1 ≤ A) (n : ℕ) : GridCoord A :=
    ⟨n / A, n % A, Nat.mod_lt n hA⟩

  def ofGridCoord {A : ℕ} (c : GridCoord A) : ℕ :=
    A * c.t_wave + c.r_slot

  /-- Prefix cell `[1, A)` (`t_wave = 0`, `1 ≤ r_slot < A`). -/
  def prefixGridFinset (A : ℕ) : Finset ℕ := Finset.Ico 1 A

  /-- Wave cell `t ≥ 1`: `[t * A, (t + 1) * A)`. -/
  def waveGridFinset (A t : ℕ) : Finset ℕ := Finset.Ico (t * A) ((t + 1) * A)

  /-- 6D residual floor lift `α(r) = (r / q₀, r / q₁, r / q₂, r / q₃, r / q₄, r / q₅)` for a 6-modulus frame. -/
  def alpha6DLift (q : Fin 6 → ℕ) (r : ℕ) : Fin 6 → ℕ :=
    fun i => r / q i
  ```
- **Exported Theorems:**
  ```lean
  theorem ofGridCoord_toGridCoord {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
      ofGridCoord (toGridCoord A hA n) = n
  theorem toGridCoord_ofGridCoord {A : ℕ} (hA : 1 ≤ A) (c : GridCoord A) :
      toGridCoord A hA (ofGridCoord c) = c
  theorem natPos_partition_prefix_and_waves {A n : ℕ} (hA : 2 ≤ A) (hn : 1 ≤ n) :
      (n ∈ prefixGridFinset A ∧ n / A = 0) ∨
      (1 ≤ n / A ∧ n ∈ waveGridFinset A (n / A))
  theorem prefix_disjoint_waveGrid {A t : ℕ} (ht : 1 ≤ t) :
      Disjoint (prefixGridFinset A) (waveGridFinset A t)
  theorem waveGrid_disjoint {A t₁ t₂ : ℕ} (hA : 1 ≤ A) (hne : t₁ ≠ t₂) :
      Disjoint (waveGridFinset A t₁) (waveGridFinset A t₂)
  theorem waveGridFinset_card (A t : ℕ) :
      (waveGridFinset A t).card = A
  ```

---

## `#011` — `Topologies.ModularSignatures`
- **Stub:** [ModularSignatures.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ModularSignatures.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of mod-4 / mod-6 / mod-8 / mod-12 / mod-24 residue signatures, quadratic/cubic residue Finsets, and $\chi_4$ parity laws (`TP-CC.pdf` `sq_mod_three_ne_two` scrubbed of `omega` via `Fin 3` or `Nat.div_add_mod`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ModularTopologies
  public import Topologies.GeometricTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.ModularSignatures

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Mod-4 Dirichlet character `χ_4(n) ∈ {-1, 0, 1}` over `ℤ` (`0` on evens, `+1` on `1 mod 4`, `-1` on `3 mod 4`). -/
  def chi4Nat (n : ℕ) : ℤ :=
    if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

  /-- Set of quadratic residues `{u^2 % W | u ∈ unitResidueFinset W}` for unit wheel `W`. -/
  def unitQuadraticResidues (W : ℕ) : Finset ℕ :=
    (ModularTopologies.unitResidueFinset W).image (fun u => (u * u) % W)

  /-- Set of cubic residues `{(u^3) % W | u ∈ unitResidueFinset W}` for unit wheel `W`. -/
  def unitCubicResidues (W : ℕ) : Finset ℕ :=
    (ModularTopologies.unitResidueFinset W).image (fun u => (u ^ 3) % W)
  ```
- **Exported Theorems:**
  ```lean
  theorem chi4Nat_mul (a b : ℕ) : chi4Nat (a * b) = chi4Nat a * chi4Nat b
  theorem chi4Nat_sq_of_odd {n : ℕ} (hodd : n % 2 = 1) : chi4Nat n * chi4Nat n = 1
  theorem sq_mod_three_ne_two (n : ℕ) : (n * n) % 3 ≠ 2
  theorem sq_mod_four_eq_zero_or_one (n : ℕ) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1
  theorem unit_sq_mod_twentyFour_eq_one {u : ℕ}
      (h2 : u % 2 = 1) (h3 : u % 3 ≠ 0) : (u * u) % 24 = 1
  theorem unit_sq_mod_twelve_eq_one {u : ℕ}
      (h2 : u % 2 = 1) (h3 : u % 3 ≠ 0) : (u * u) % 12 = 1
  ```

---

## `#012` — `Topologies.PrimeModularSignatures`
- **Stub:** [PrimeModularSignatures.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/PrimeModularSignatures.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of prime mod-6 (`{1, 5}`) and mod-12 (`{1, 5, 7, 11}`) confinement for $p \ge 5$, constructive primality of `2, 3, 5` (`Step243.prime_five_constructive`, `0` `omega`/`decide`), and `P_Lower = {2, 3, 5}` ($p < 6 = P_2\#$) alignment.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ModularSignatures
  public import Topologies.Domains.PvenDomains

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.PrimeModularSignatures

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- First-primorial prefix primes `P_Lower = {2, 3, 5}` (`p < 6 = P_2#`), locked by user spec. -/
  def lowerPrefixPrimesFinset : Finset ℕ := {2, 3, 5}

  /-- The four invertible residue rails modulo `12`: `{1, 5, 7, 11}`. -/
  def mod12UnitRailsFinset : Finset ℕ := {1, 5, 7, 11}
  ```
- **Exported Theorems:**
  ```lean
  theorem prime_two_three_five : Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5
  theorem mem_lowerPrefixPrimes_iff_prime_lt_six {p : ℕ} :
      p ∈ lowerPrefixPrimesFinset ↔ Nat.Prime p ∧ p < 6
  theorem prime_odd_of_ge_three {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) : p % 2 = 1
  theorem prime_mod_six_of_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
      p % 6 = 1 ∨ p % 6 = 5
  theorem prime_mod_twelve_mem_unitRails {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
      p % 12 ∈ mod12UnitRailsFinset
  theorem sole_mod_twelve_violators {p : ℕ} (hp : Nat.Prime p) :
      p % 12 ∉ mod12UnitRailsFinset ↔ p = 2 ∨ p = 3
  ```

---

## `#013` — `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard`
- **Stub:** [FiveUP_WaveShear_Quotient_CRT_BridgeGuard.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room architectural guard implementing **`GUARD-44` (`Rule 16` — NO CRT-ALONE)** and non-binary zero-fiber Quotient-Cofactor Reciprocity ($t_{\mathrm{zero}}(d, u) = t_d u_Q + c(u_d, u_Q)$).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.CoordinateGridTopology
  public import Topologies.ArithmeticTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **`GUARD-44` Mandatory Coordinate-Complete Wave-Shear Quotient Witness:**
      Forbids bare 1D `n ≡ r (mod q)` usage by packaging:
      - anchor modulus `A ≥ 1`, wave index `t_wave`, and residue slot `r_slot < A`,
      - physical cardinal coordinate `n = A * t_wave + r_slot`,
      - divisor/modulus `d ≥ 1`, exact quotient cofactor `u_cof = n / d`, and remainder `rem = n % d`,
      - anchor-decomposed divisor `(t_d, u_d)` and cofactor `(t_u, u_Q)` with `d = A * t_d + u_d` and `u_cof = A * t_u + u_Q`. -/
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

  /-- Zero-fiber hit (`d ∣ cardinal W`) requires `rem = 0` AND carries the exact physical quotient `u_cof`. -/
  def WaveShearQuotientWitness.isZeroFiberHit (W : WaveShearQuotientWitness) : Prop :=
    W.rem = 0 ∧ W.cardinal = W.d * W.u_cof
  ```
- **Exported Theorems:**
  ```lean
  theorem mkWaveShearQuotientWitness (A : ℕ) (hA : 1 ≤ A) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
      ∃ W : WaveShearQuotientWitness,
        W.A = A ∧ W.d = d ∧ W.cardinal = n ∧ W.t_wave = n / A ∧ W.u_cof = n / d
  theorem zeroFiberHit_iff_dvd (W : WaveShearQuotientWitness) :
      W.isZeroFiberHit ↔ W.d ∣ W.cardinal
  theorem waveShear_quotient_carry_identity
      {A t_d u_d t_u u_Q : ℕ} (hA : 1 ≤ A) :
      let d := A * t_d + u_d
      let u := A * t_u + u_Q
      (d * u) / A = A * t_d * t_u + t_d * u_Q + u_d * t_u + (u_d * u_Q) / A ∧
      (d * u) % A = (u_d * u_Q) % A
  theorem scale_separation_crt_jump_gt_window
      {A d u₁ u₂ : ℕ} (hd : 1 ≤ d) (h_lt : u₁ < u₂) :
      d * u₁ + d ≤ d * u₂
  ```
- **Proof Mechanics & Guardrails:** Enforces **`GUARD-44`** structurally: downstream `FiveUP_19UPSpace` and `Operations.OMC.QuotientWaveShearCRT` require `WaveShearQuotientWitness` rather than bare modulo predicates.

---

## `#014` — `Topologies.FiveUP_19UPSpace`
- **Stub:** [FiveUP_19UPSpace.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/FiveUP_19UPSpace.leanholder)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [UnitProgression.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Coordinates/UnitProgression.lean) (Tier 1, `0` `omega`), [Scale5iBERBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/Scale5iBERBridge.lean) (Tier 1, `0` `omega`), plus `TP-CC.pdf` primorial ladder $P_2\# = 6 \to P_3\# = 30 \to P_4\# = 210 \to P_6\# = 30{,}030 \to P_7\# = 510{,}510 \to P_8\# = 19\# = 9{,}699{,}690$.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  public import Topologies.PrimeModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.FiveUP_19UPSpace

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Named primorial wheel stages from `5UP` (`P_2# = 6`, first active prime `5`) through `19UP` (`P_8# = 19# = 9,699,690`, first active prime `23`). -/
  def primorialLadder : Fin 8 → ℕ
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 6
    | ⟨2, _⟩ => 30
    | ⟨3, _⟩ => 210
    | ⟨4, _⟩ => 2310
    | ⟨5, _⟩ => 30030
    | ⟨6, _⟩ => 510510
    | ⟨7, _⟩ => 9699690

  /-- `5UP` canonical base wheel `P_2# = 6` (`6k ± 1` / `6t + r` space). -/
  abbrev W_5UP : ℕ := 6

  /-- `19UP` (`P_8# = 19#`) Gate-1 Square-Onset Saddle-Point wheel `9,699,690`. -/
  abbrev W_19UP : ℕ := 9699690

  /-- Stage-indexed coordinate witness bundling `WaveShearQuotientWitness` on `primorialLadder s`. -/
  structure StageUPSpaceCoord (s : Fin 8) where
    witness : FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness
    h_anchor : witness.A = primorialLadder s
  ```
- **Exported Theorems:**
  ```lean
  theorem primorialLadder_pos (s : Fin 8) : 1 ≤ primorialLadder s
  theorem primorialLadder_dvd_succ (s : Fin 7) :
      primorialLadder s.castSucc ∣ primorialLadder s.succ
  theorem survivor_refinement_fiveUP_to_nineteenUP :
      ModularTopologies.wheelSurvivorSet W_19UP ⊆ ModularTopologies.wheelSurvivorSet W_5UP
  theorem fiveUP_unitResidues_eq :
      ModularTopologies.unitResidueFinset W_5UP = {1, 5}
  ```

---

## `#015` — `Topologies.ComplexExtensionTopology` `[QUARANTINED ℝ/ℂ]`
- **Stub:** [ComplexExtensionTopology.leanholder](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ComplexExtensionTopology.leanholder)
- **Quarantine Status:** **`[QUARANTINED ℝ/ℂ]` (`quarantined_rc: true`)** — Consumed **only** by `#085` `Operations.ReciprocityRules.ComplexReciprocalRules` (a pure leaf with `0` downstream consumers in Stages 1–9).
- **Allowed Source Provenance:** Clean-room wrapper over `Mathlib.Analysis.Complex.Basic` + `Topologies.Domains.RealNumbers` (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.RealNumbers
  public import Topologies.ModularTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.ComplexExtensionTopology

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Discrete-to-complex grid embedding `(t_wave, r_slot) ↦ (t_wave : ℂ) + Complex.I * (r_slot : ℂ)` for quarantined harmonic projections. -/
  noncomputable def complexGridEmbed (t_wave r_slot : ℕ) : ℂ :=
    (t_wave : ℂ) + Complex.I * (r_slot : ℂ)
  ```
- **Exported Theorems:**
  ```lean
  theorem complexGridEmbed_re_im (t_wave r_slot : ℕ) :
      (complexGridEmbed t_wave r_slot).re = (t_wave : ℝ) ∧
      (complexGridEmbed t_wave r_slot).im = (r_slot : ℝ)
  theorem complexGridEmbed_injective :
      Function.Injective2 complexGridEmbed
  ```
