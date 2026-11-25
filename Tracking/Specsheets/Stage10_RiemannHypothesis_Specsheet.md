# Stage 10 Specsheet — `RiemannHypothesis/` (`5` Modules: `#119`–`#123`, Activated `v1.9.0`, Complex Bridge Strictly Quarantined)

- **Folder Architecture:**
  - **Discrete Core (`1` module, `quarantined_rc: false`):** [SingleSourceFlickerAndGaussBurau.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean) (`#119`) — **100% pure `ℕ / ℤ`, `0` `ℝ` / `ℂ` imports**, opt-in `[[lean_lib]] RiemannHypothesisDiscrete`.
  - **Quarantined Complex Analytic Bridge (`4` modules, `quarantined_rc: true`):** [RiemannHypothesis/ComplexBridge/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge) (`#120`–`#123`) — **strictly isolated opt-in `[[lean_lib]] RiemannHypothesisComplexBridge`, NEVER added to `defaultTargets`, `0` imports from Stages 1–9 (`#001`–`#118`) or `#119`**.
- **Stage Role:** Clean-room formalization of the **Exact Species Riemann Hypothesis (ESRH) / GRH / Riemann Spectrum Analyzer Bridge** synthesized from:
  - [Prime Gaps and Fibonacci Gears.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears.pdf) & [Prime Gaps and Fibonacci Gears-endESRHpart.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears-endESRHpart.pdf) (ESRH v1–v3, Pillars A–G, `SignedRootSquareFiber`, $\mathbb{Z}[i]$ 4-beat Burau supercycle, OFM sine-to-theta derivative),
  - [ESRH.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ESRH.pdf),
  - [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (referee audit of Voronin universality, Mellin parameter isolation, pole-cleared $\xi$-absorber, Siegel-zero effectivity polarity, and `#119`–`#123` architecture),
  - Direct discrete integration of the **$k$-Root Reciprocal Tower** (`kRoot_reciprocal_liouville_flip`, `kLike_dual_reciprocal_prod`), **K-orial Lighthouse Mirrors** (`korial`, `factorial_dvd_korial`), and **Discrete Prime-Splitting Partition** (`splitPrimeCountUpTo`, `inertPrimeCountUpTo`, `ramifiedPrimeCountUpTo`) inside `#119`, keeping future Stage 11 (`FirstIncidenceGaps/`, `#124`–`#127`) 100% discrete with zero numbering collision,
  - Audited clean-room excerpts from legacy `ES_Zeros/` reference files (`ZetaLighthouseDipoleCancellation.lean`, `WaveSegmentQuadrupoleBound.lean`, `ExactSpeciesGlobalFactorization.lean`, `ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean`, `Step233_NativeSpeciesEulerDirichlet_v1.lean`, `Step234_ExactSpeciesDirichletSubfamilies_v1.lean`, `AnalyticContinuationPrimeSquareAndPrefixWave.lean`, and pure algebraic Part 1 of `Step30_Branch02AndSQCTelescopingRHCertificate_v1.lean`), strictly excluding all Voronin-falsified uniform off-line dominance claims.
- **Quarantine Summary:** `1 / 5` Discrete `ℕ / ℤ` (`#119`, `quarantined_rc: false`) + `4 / 5` Quarantined Complex Analytic Bridge (`#120`–`#123`, `quarantined_rc: true`). **`0` Main Backbone modules (`#001`–`#114`) and `0` `TwinPrimes/` modules (`#115`–`#118`) import any Stage 10 module.**
- **Toolchain Contract:** `leanprover/lean4:v4.36.0` + pinned Mathlib `v4.36.0`, `module`, `set_option autoImplicit false`, `@[expose] public section`, `< 900` lines/file (`< 1,200` hard cap), `0` executable `omega`, `sorry`, `admit`, `decide`, `native_decide`, `bv_decide`, or custom `axiom` (`axioms ⊆ {propext, Classical.choice, Quot.sound}`).

---

## 1. Four-Wall Complex-Bridge Quarantine Architecture (`LAW-4` / `GUARD-06` / `GUARD-30` / `RH-GUARD-07`)

Stage 10 enforces **physical, build-system, DAG, and auditor quarantine** so the `118`-module discrete `ExactFlickerTheorem` spine (`Stages 1–9`) plus discrete `#119` remain strictly isolated from `ℝ`, `ℂ`, `MeasureTheory`, `LSeries`, and `JacobiTheta`.

```text
  STAGES 1–8 MAIN BACKBONE (#001–#114)      STAGE 9 (#115–#118)
  (111 discrete + 3 quarantined leaves)     (4/4 discrete TwinPrimes)
            │
            │  (strictly ONE-WAY discrete imports: #011, #027, #036, #049)
            ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ WALL 1A — STAGE 10 DISCRETE CORE (quarantined_rc: false, 0 ℝ/ℂ)     │
  │   #119  RiemannHypothesis.SingleSourceFlickerAndGaussBurau          │
  │         • 6 single-source Λ(n) channels, Liouville (-1)^(k+ℓ)       │
  │         • FiveiBERSquareTiers classifier, SignedRootSquareFiber     │
  │         • Native GaussInt (ℤ × ℤ) 4-beat Burau supercycle           │
  │         • Pure-ℤ Lighthouse dipole/quadrupole, Branch-02 telescope  │
  │         • k-Root reciprocal Liouville flip, K-orials, split/inert   │
  └───────────────────────────────┬─────────────────────────────────────┘
                                  │
  ════════════════════════════════╪══════════════════════════════════════
  ║  HARD QUARANTINE BOUNDARY     ▼   (OPT-IN ONLY — NEVER IN default)  ║
  ═══════════════════════════════════════════════════════════════════════
  │ WALL 1B — QUARANTINED COMPLEX BRIDGE (quarantined_rc: true)         │
  │   Subpackage: RiemannHypothesis/ComplexBridge/                      │
  │   Opt-in Lake lib: [[lean_lib]] name = "RiemannHypothesisComplexBridge"
  │                                                                     │
  │   #120  RiemannHypothesis.ComplexBridge.DualChannelSQABackbone      │
  │     │                                                               │
  │     ├──▶ #121  ...ComplexBridge.LighthouseQuadrupoleContinuation    │
  │     │                                                               │
  │     └──▶ #122  ...ComplexBridge.ClockToThetaMellinAbsorber          │
  │            │                                                        │
  │            └──▶ #123  ...ComplexBridge.SpectralPositivityAndSiegelGate
  │                         (one-way discrete import of #097 OSP)       │
  └─────────────────────────────────────────────────────────────────────┘
```

### Quarantine Enforcement Rules (All 4 Walls Verified by `audit_eft_skeleton_and_hygiene.py`)

1. **Wall 1 — Physical Directory & Opt-In `lakefile.toml` Isolation:** `#119` builds via `lake build RiemannHypothesisDiscrete` (`0` `ℝ`/`ℂ`); `#120`–`#123` live inside `RiemannHypothesis/ComplexBridge/` and build strictly via opt-in `lake build RiemannHypothesisComplexBridge`. Neither library appears in `defaultTargets`.
2. **Wall 2 — Strictly One-Way DAG Barrier (`0` Back-Edges):** `0` modules in Stages 1–9 (`#001`–`#118`) and `0` discrete modules (`#119`) import `RiemannHypothesis.ComplexBridge.*`.
3. **Wall 3 — Automated Hygiene & Transitive Mathlib Closure Gate:** `audit_eft_skeleton_and_hygiene.py` (`MODULES_123`) verifies full transitive Mathlib `.lean` closure across all `116` discrete modules (`0` `Real`, `Complex`, `Analysis`, `MeasureTheory`, `LSeries`, `JacobiTheta`, `EulerProduct`) and hard-fails if `RiemannHypothesisComplexBridge` enters `defaultTargets`.
4. **Wall 4 — Contract Honesty & Anti-Mirage Quarantine (`RH-GUARD-01`–`RH-GUARD-07`):** `0` custom `axiom`s; all open RH/GRH/Siegel gates are typed `Prop` contracts (`GUARD-38`, `GUARD-42`).

---

## 2. Mathematical Guardrails (`RH-GUARD-01`–`RH-GUARD-07`) & Hardening Fixes

| Guard ID | Falsified / Fragile Pattern Barred | Enforced Clean-Room Rule in Stage 10 |
|---|---|---|
| **`RH-GUARD-01`** | **Voronin-Refuted Reverse-Triangle Off-Line Exclusion:** Claiming finite prime-prefix bounds force $\zeta(s) \neq 0$ on $\frac{1}{2} < \sigma < 1$. | **BANNED.** Only pure algebraic Branch-02 valuation telescoping (`#119`) and continuation tail envelopes (`#121`) are retained. |
| **`RH-GUARD-02`** | **Conflating Analytic Continuation with Zero Exclusion.** | `#121` scopes Lighthouse dipole/quadrupole screening strictly to absolute convergence & analytic continuation on $\mathrm{Re}(s) > -1$ ($s \neq 1$). |
| **`RH-GUARD-03`** | **Mellin Variable-Pulling & Wrong $\xi$ Pole Prefactor.** | `#122` locks the 10-digit-verified formula $\xi(\frac{1}{2}+z) = \frac{1}{2} - \frac{1}{2}A\int_1^\infty (\Theta(t)-1)t^{-3/4}\cosh(\frac{z}{2}\log t)\,dt$ ($A = s(1-s)$), proved first via Mathlib's entire `completedRiemannZeta₀` with zero pole guards (`s = 0, 1` included), and derives `completedRiemannZeta` as a 3-line corollary. |
| **`RH-GUARD-04`** | **Inverted Siegel-Zero Polarity.** | A Landau–Siegel zero forces **hyper-inertness** ($\chi(p)=-1$); `#123` uses the exact contrapositive linking `#119`'s discrete `splitPrimeCountUpTo` lower bound to ruling out $L(\beta, \chi) = 0$. |
| **`RH-GUARD-05`** | **Conflating Logarithmic ($2\log p$) and Positional ($p^2$) Frequencies.** | `#120` isolates critical-line $2\log p$ phasors; `#122` bridges positional $n^2$ theta kernels strictly via Mellin transform. |
| **`RH-GUARD-06`** | **Unverified Analytic Axioms / Hidden `sorry`s.** | `0` custom `axiom`s; `completedXiAbsorber_noSiegelZero` and `completedXiAbsorber_nonzero_on_real_critical_interval` are proved **truly unconditionally** in `#123` via $\frac{1}{2}A\int_1^\infty (\Theta(t)-1)t^{-3/4}K_{\cosh}\,dt \le \frac{e^{-\pi}}{4\pi(1-e^{-\pi})} < \frac{1}{2}$, while open RH/GRH/Siegel gates stay typed `Prop`s. |
| **`RH-GUARD-07`** | **Complex-Bridge Leak, Pole-Junk Reliance, or Unbounded `tsum`.** | `#120` enforces `(hs_ne : s ≠ (1 / 2 : ℂ))` so `globalOddSquareBackbone` never relies on Mathlib's junk value at $\zeta(1)$; `#122` splits `ofmWave_odd_eq_pure_sine` (`h_odd + h_bdd`) from `odd_theta_eq_neg_I_deriv_ofmWave` (`h_bdd` alone); `FiveiBERSquareTiers` lives in discrete `#119`. |

---

## 3. Declaration-Level Module Specifications (`#119`–`#123`)

---

## `#119` — `RiemannHypothesis.SingleSourceFlickerAndGaussBurau`
- **Live Module:** [SingleSourceFlickerAndGaussBurau.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean)
- **Quarantine Status:** `Discrete Pure ℕ / ℤ Core (quarantined_rc: false; 0 ℝ/ℂ imports; opt-in lib RiemannHypothesisDiscrete)`
- **Allowed Source Provenance:** [Prime Gaps and Fibonacci Gears.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears.pdf) (Pillars A, B, D, E), [ESRH.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ESRH.pdf), [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (`#119` spec), $k$-Root Reciprocal Tower & K-orial Lighthouse hardening, plus pure-`ℤ` mirror/dipole/quadrupole/Branch-02 identities from legacy `ZetaLighthouseDipoleCancellation.lean`, `WaveSegmentQuadrupoleBound.lean`, and `Step30` Part 1.
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.ModularSignatures
  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def isSingleSourceSpecies14 : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 → Bool
  def isSingleSourceFlicker (n : ℕ) : Bool
  def liouvilleParityZ (n : ℕ) : ℤ

  /-- Typed 4-tier `5iBER` square-power hierarchy (kept in discrete `#119` for both Stage 10 and Stage 11!). -/
  inductive FiveiBERSquareTiers where
    | Tier1_SQA_PrimeSq
    | Tier2_SQB_FourthPower
    | Tier3_SQB_HigherEven
    | Tier4_SQ_MixedEvenCore
    deriving DecidableEq, Repr

  def classifySquareTier (n : ℕ) : Option FiveiBERSquareTiers

  structure SignedRootSquareFiber where
    rootMag : ℕ
    q1Sign : ℤ
    q2Sign : ℤ
    hq1 : q1Sign = 1 ∨ q1Sign = -1
    hq2 : q2Sign = 1 ∨ q2Sign = -1
    deriving DecidableEq, Repr

  def signedFiberProduct (f : SignedRootSquareFiber) : ℤ
  def canonicalFourStateRootFibers (q : ℕ) : List SignedRootSquareFiber

  /-- Native Gaussian integers `ℤ[i]` (`0` `ℝ`/`ℂ` imports). -/
  structure GaussInt where
    re : ℤ
    im : ℤ
    deriving DecidableEq, Repr

  def gaussZero : GaussInt
  def gaussOne  : GaussInt
  def gaussI    : GaussInt
  def gaussConj (z : GaussInt) : GaussInt
  def gaussNormSq (z : GaussInt) : ℤ
  def chiBurauParam (chiVal : ℤ) : GaussInt
  def burau3Gauss (t : GaussInt) (d : GaussInt × GaussInt × GaussInt) : GaussInt × GaussInt × GaussInt
  def burau3GaussPow (t : GaussInt) : ℕ → GaussInt × GaussInt × GaussInt → GaussInt × GaussInt × GaussInt

  def lighthouseCoprimeSlots (A : ℕ) : Finset ℕ
  def lighthouseCenteredDipoleZ (A u : ℕ) : ℤ
  def lighthouseQuadrupoleNumeratorZ (A u : ℕ) : ℤ
  def lighthouseDipoleSqSumZ (A : ℕ) : ℤ

  def rPowDivisibleOffsets (B r e : ℕ) (WindowOffsets : Finset ℕ) : Finset ℕ
  def b02DivisibleWeightSum {R : Type*} [CommRing R] (B r : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ) (e : ℕ) : R
  def b02ExactValuationWeight {R : Type*} [CommRing R] (B r : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ) (e : ℕ) : R

  /-- Windowed rising factorial `K(a, L) = ∏_{j < L} (a + j)` and discrete prime-splitting counters. -/
  def korial (a L : ℕ) : ℕ
  def primeCountUpTo (X : ℕ) : ℕ
  def splitPrimeCountUpTo (χ : ℕ → ℤ) (X : ℕ) : ℕ
  def inertPrimeCountUpTo (χ : ℕ → ℤ) (X : ℕ) : ℕ
  def ramifiedPrimeCountUpTo (χ : ℕ → ℤ) (X : ℕ) : ℕ
  ```
- **Exported Theorems:**
  ```lean
  theorem isSingleSourceFlicker_iff_primePow {n : ℕ} (hn : 1 ≤ n) :
      isSingleSourceFlicker n = true ↔ ∃ p e : ℕ, Nat.Prime p ∧ 1 ≤ e ∧ n = p ^ e
  theorem liouvilleParityZ_eq_neg_one_pow_bigOmega_and_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
      liouvilleParityZ n = (-1 : ℤ) ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n) ∧
      liouvilleParityZ (m * n) = liouvilleParityZ m * liouvilleParityZ n ∧
      liouvilleParityZ (n * n) = 1
  theorem classifySquareTier_spec {n : ℕ} (hn : 2 ≤ n) :
      (classifySquareTier n = some .Tier1_SQA_PrimeSq ↔
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .SQ_A) ∧
      (classifySquareTier n = some .Tier4_SQ_MixedEvenCore ↔
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .SQ_SQ)
  theorem canonicalFourStateRootFibers_signed_sum_zero (q : ℕ) :
      ((canonicalFourStateRootFibers q).map signedFiberProduct).sum = 0 ∧
      ((canonicalFourStateRootFibers q).map (fun f => (signedFiberProduct f) ^ 2)).sum =
        4 * ((q : ℤ) ^ 4)
  theorem burau3Gauss_universal_supercycle_and_conjugate_sheet (t : GaussInt)
      (d : GaussInt × GaussInt × GaussInt) :
      ((burau3Gauss t d).1 + (burau3Gauss t d).2.1 + (burau3Gauss t d).2.2 =
        d.1 + d.2.1 + d.2.2) ∧
      (burau3GaussPow gaussOne 2 d = d) ∧
      (burau3GaussPow gaussI 4 d = d ∧ (burau3GaussPow gaussI 2 d).2.1 = -d.2.1) ∧
      (burau3GaussPow gaussZero 2 d = burau3Gauss gaussZero d) ∧
      (let c := fun x : GaussInt × GaussInt × GaussInt => (gaussConj x.1, gaussConj x.2.1, gaussConj x.2.2)
       c (burau3Gauss t d) = burau3Gauss (gaussConj t) (c d))
  theorem burau3Gauss_eq_burauHead3 (t : GaussInt) (d₁ d₂ d₃ : GaussInt) :
      let r := burau3Gauss t (d₁, d₂, d₃)
      FTDM_Orthogonal_WaveModulator.BurauGapRepresentation.burauHead3 t [d₁, d₂, d₃] =
        [r.1, r.2.1, r.2.2]
  theorem lighthouse_pure_int_odd_and_antisymmetric_moment_cancellation
      {A : ℕ} (hA : 3 ≤ A) (m : ℕ) (χ : ℕ → ℤ)
      (h_anti : ∀ u ∈ lighthouseCoprimeSlots A, χ (A - u) = -χ u) :
      (∑ u ∈ lighthouseCoprimeSlots A, (lighthouseCenteredDipoleZ A u) ^ (2 * m + 1)) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots A, χ u * (lighthouseCenteredDipoleZ A u) ^ (2 * m)) = 0
  theorem lighthouseQuadrupoleNumeratorZ_mirror_symm {A u : ℕ} (hu : u ≤ A) :
      lighthouseQuadrupoleNumeratorZ A (A - u) = lighthouseQuadrupoleNumeratorZ A u
  theorem b02_window_power_termination_and_telescoping {R : Type*} [CommRing R]
      (B r E : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ)
      (h_term : rPowDivisibleOffsets B r (E + 1) WindowOffsets = ∅) :
      (∑ e ∈ Finset.Icc 1 E, b02ExactValuationWeight B r w WindowOffsets e) =
        b02DivisibleWeightSum B r w WindowOffsets 1
  theorem kRoot_reciprocal_liouville_flip {n : ℕ} (hn : 4 ≤ n) (hcomp : ¬ Nat.Prime n) :
      let k := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
      let p₁ := n.minFac
      let C₁ := n / p₁
      2 ≤ k ∧ p₁ ^ k ≤ n ∧ p₁ ^ (k - 1) ≤ C₁ ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega C₁ = k - 1 ∧
      liouvilleParityZ n = -liouvilleParityZ C₁
  theorem kLike_dual_reciprocal_prod (ps : List ℕ) (hne : ps ≠ []) (hpos : ∀ p ∈ ps, 1 ≤ p) :
      (ps.map (fun p => ps.prod / p)).prod = ps.prod ^ (ps.length - 1)
  theorem factorial_dvd_korial (a L : ℕ) :
      Nat.factorial L ∣ korial a L
  theorem korial_lighthouse_mirror_cancellation {a L R : ℕ} (hR : 3 ≤ R) (_hRdvd : R ∣ korial a L)
      (m : ℕ) (χ : ℕ → ℤ)
      (h_anti : ∀ u ∈ lighthouseCoprimeSlots R, χ (R - u) = -χ u) :
      (∑ u ∈ lighthouseCoprimeSlots R, (lighthouseCenteredDipoleZ R u) ^ (2 * m + 1)) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots R, χ u * (lighthouseCenteredDipoleZ R u) ^ (2 * m)) = 0
  theorem prime_split_inert_ramified_partition (χ : ℕ → ℤ) (X : ℕ)
      (hχ : ∀ p : ℕ, Nat.Prime p → χ p = 1 ∨ χ p = -1 ∨ χ p = 0) :
      splitPrimeCountUpTo χ X + inertPrimeCountUpTo χ X + ramifiedPrimeCountUpTo χ X =
        primeCountUpTo X
  theorem split_minus_inert_eq_prime_char_sum (χ : ℕ → ℤ) (X : ℕ)
      (hχ : ∀ p : ℕ, Nat.Prime p → χ p = 1 ∨ χ p = -1 ∨ χ p = 0) :
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, χ p) =
        (splitPrimeCountUpTo χ X : ℤ) - (inertPrimeCountUpTo χ X : ℤ)
  theorem inert_prime_bias_forces_split_deficit {χ : ℕ → ℤ} {X minSplit : ℕ}
      (hχ : ∀ p : ℕ, Nat.Prime p → χ p = 1 ∨ χ p = -1 ∨ χ p = 0)
      (h_bias : (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, χ p) +
          (primeCountUpTo X : ℤ) - (ramifiedPrimeCountUpTo χ X : ℤ) < 2 * (minSplit : ℤ)) :
      splitPrimeCountUpTo χ X < minSplit
  ```

---

## `#120` — `RiemannHypothesis.ComplexBridge.DualChannelSQABackbone` **[QUARANTINED `ℂ`]**
- **Live Module:** [DualChannelSQABackbone.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/DualChannelSQABackbone.lean)
- **Quarantine Status:** `QUARANTINED Complex Analytic Bridge (quarantined_rc: true; opt-in lib RiemannHypothesisComplexBridge; NEVER in defaultTargets; 0 Stage 1–9 imports)`
- **Allowed Source Provenance:** [Prime Gaps and Fibonacci Gears.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears.pdf) (Pillar C), [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (`#120` spec + pole-free non-vacuity upgrade), legacy `ExactSpeciesGlobalFactorization.lean`, `Step233`, `Step234`, and `AnalyticContinuationPrimeSquareAndPrefixWave.lean`.
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  public import Topologies.ComplexExtensionTopology
  public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
  public import Mathlib.NumberTheory.LSeries.RiemannZeta
  public import Mathlib.NumberTheory.LSeries.Nonvanishing
  public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  noncomputable def finiteEulerChannel (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ
  noncomputable def squarefreeSpine (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ
  noncomputable def sharedSQABackbone (S : Finset ℕ) (s : ℂ) : ℂ
  noncomputable def globalOddSquareBackbone (s : ℂ) : ℂ
  noncomputable def complexLocalSpeciesBundle (S : Finset ℕ) (phase : ℕ → ℂ) (s : ℂ) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.GlobalExactSpeciesFormulaBundle ℂ
  ```
- **Exported Theorems:**
  ```lean
  theorem dual_channel_sqa_factorization_and_backbone_nonzero
      (S : Finset ℕ) (χ : ℕ → ℤ) {s : ℂ}
      (hS : ∀ p ∈ S, Nat.Prime p ∧ (χ p = 1 ∨ χ p = -1))
      (hs : 0 < s.re) :
      finiteEulerChannel S χ s = squarefreeSpine S χ s * sharedSQABackbone S s ∧
      sharedSQABackbone S s ≠ 0

  /-- Pole-free global odd square-backbone zero isolation on `1/2 ≤ Re(s)` with explicit `s ≠ 1/2` pole guard (`RH-GUARD-07`). -/
  theorem globalOddSquareBackbone_ne_zero_and_zero_isolation
      {s L_val H_factor : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) (hs_ne : s ≠ (1 / 2 : ℂ))
      (h_fac : L_val = H_factor * globalOddSquareBackbone s) :
      globalOddSquareBackbone s ≠ 0 ∧ (L_val = 0 ↔ H_factor = 0)

  theorem complexLocalSpeciesBundle_decouples_HP_HQ
      (S : Finset ℕ) (phase : ℕ → ℂ) {s : ℂ}
      (hS : ∀ p ∈ S, Nat.Prime p)
      (h_unit : ∀ p ∈ S, ‖phase p‖ ≤ 1)
      (hs : 0 < s.re) :
      let B := complexLocalSpeciesBundle S phase s
      B.H_PQC = B.H_P * B.H_Q

  theorem phasor_sq_critical_line_even_odd_split {p : ℕ} (hp : 2 ≤ p) (t : ℝ) :
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      ‖(p : ℂ) ^ (-(2 * s))‖ = (p : ℝ)⁻¹ ∧
      ((p : ℂ) ^ (-(2 * s))).re = (p : ℝ)⁻¹ * Real.cos (2 * t * Real.log p) ∧
      ((p : ℂ) ^ (-(2 * s))).im = -(p : ℝ)⁻¹ * Real.sin (2 * t * Real.log p)
  noncomputable def singleSourceVonMangoldtR (n : ℕ) : ℝ
  noncomputable def singleSourcePrimePowerEnergy (N_cut : ℕ) (f : ℕ → ℂ) : ℝ
  theorem singleSourcePrimePowerEnergy_support_and_nonneg (N_cut : ℕ) (f : ℕ → ℂ) :
      singleSourcePrimePowerEnergy N_cut
        (fun n => if SingleSourceFlickerAndGaussBurau.isSingleSourceFlicker n then f n else 0) =
        singleSourcePrimePowerEnergy N_cut f ∧
      0 ≤ singleSourcePrimePowerEnergy N_cut f
  ```

---

## `#121` — `RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation` **[QUARANTINED `ℂ`]**
- **Live Module:** [LighthouseQuadrupoleContinuation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/LighthouseQuadrupoleContinuation.lean)
- **Quarantine Status:** `QUARANTINED Complex Analytic Bridge (quarantined_rc: true; opt-in lib RiemannHypothesisComplexBridge; NEVER in defaultTargets; 0 Stage 1–9 imports)`
- **Allowed Source Provenance:** [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (`#121` spec + `RH-GUARD-02`), legacy `ZetaLighthouseDipoleCancellation.lean`, `WaveSegmentQuadrupoleBound.lean`, `ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean`, and `Step30` multipole continuation envelopes.
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
  public import Mathlib.Analysis.PSeries
  public import Mathlib.Analysis.Calculus.MeanValue

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  noncomputable def rawLighthouseWaveBlock (A j : ℕ) (s : ℂ) : ℂ
  noncomputable def screenedWaveBlock (A j : ℕ) (s : ℂ) : ℂ
  noncomputable def signedLighthouseWaveBlock (A j : ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ
  noncomputable def multipoleClosedEnvelope (p_exp C : ℝ) (j₀ : ℕ) : ℝ
  ```
- **Exported Theorems:**
  ```lean
  theorem lighthouse_mirror_dipole_sum_zero {A j : ℕ} (hA : 3 ≤ A) :
      let center : ℂ := ((j : ℂ) + (1 / 2 : ℂ)) * (A : ℂ)
      (∑ u ∈ SingleSourceFlickerAndGaussBurau.lighthouseCoprimeSlots A,
        (((j * A + u : ℕ) : ℂ) - center)) = 0
  /-- Explicit quadrupole constant bound directly scaling `#119`'s `lighthouseDipoleSqSumZ A`! -/
  theorem screenedWaveBlock_quadrupole_decay {A : ℕ} (hA : 3 ≤ A) {s : ℂ} (hs : -1 < s.re) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
        ‖screenedWaveBlock A j s‖ ≤
          C * ((SingleSourceFlickerAndGaussBurau.lighthouseDipoleSqSumZ A : ℝ) + 1) *
            (j : ℝ) ^ (-(s.re + 2))
  theorem screenedWaveBlock_summable_of_neg_one_lt_re {A : ℕ} (hA : 3 ≤ A) {s : ℂ} (hs : -1 < s.re) :
      Summable (fun j : ℕ => ‖screenedWaveBlock A (j + 1) s‖)
  theorem signedLighthouseWaveBlock_summable_of_pos_re
      {A : ℕ} (hA : 3 ≤ A) {χ : ℕ → ℤ}
      (h_anti : ∀ u ∈ SingleSourceFlickerAndGaussBurau.lighthouseCoprimeSlots A, χ (A - u) = -χ u)
      {s : ℂ} (hs : 0 < s.re) :
      Summable (fun j : ℕ => ‖signedLighthouseWaveBlock A (j + 1) χ s‖)
  theorem multipole_tail_telescoping_bound {p_exp C : ℝ} {j₀ N : ℕ}
      (hp : 1 < p_exp) (hC : 0 ≤ C) (hj₀ : 1 ≤ j₀) :
      (∑ j ∈ Finset.Icc j₀ (j₀ + N), C * (j : ℝ) ^ (-p_exp)) ≤
        C * (j₀ : ℝ) ^ (-p_exp) + multipoleClosedEnvelope p_exp C j₀
  ```

---

## `#122` — `RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber` **[QUARANTINED `ℂ`]**
- **Live Module:** [ClockToThetaMellinAbsorber.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean)
- **Quarantine Status:** `QUARANTINED Complex Analytic Bridge (quarantined_rc: true; opt-in lib RiemannHypothesisComplexBridge; NEVER in defaultTargets; 0 Stage 1–9 imports)`
- **Allowed Source Provenance:** [Prime Gaps and Fibonacci Gears.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears.pdf) (Pillars F, G), [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (`#122` spec + verified pole-cleared $\xi$ prefactor + `completedRiemannZeta₀` route + `h_bdd`/`h_odd` split).
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
  public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
  public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
  public import Mathlib.Analysis.Calculus.Deriv.Basic
  public import Mathlib.Analysis.Calculus.SmoothSeries
  public import Mathlib.Analysis.Calculus.ParametricIntegral
  public import Mathlib.MeasureTheory.Integral.Bochner.Set
  public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
  public import Mathlib.NumberTheory.LSeries.RiemannZeta
  public import Mathlib.NumberTheory.LSeries.DirichletContinuation
  public import Mathlib.NumberTheory.LSeries.HardyZ

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  inductive CharParity where
    | even0
    | odd1
    deriving DecidableEq, Repr

  noncomputable def spectralAbsorberA (z : ℂ) : ℂ
  noncomputable def absorberCoshKernel (A u : ℂ) : ℂ
  noncomputable def ofmSignedThetaWave (q : ℕ) (χ : ℤ → ℤ) (t : ℝ) (θ : ℂ) : ℂ
  noncomputable def parityThetaKernel (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (t : ℝ) : ℂ
  noncomputable def completedXiAbsorber (A : ℂ) : ℂ
  noncomputable def completedCharAbsorber (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (A : ℂ) : ℂ
  ```
- **Exported Theorems:**
  ```lean
  theorem spectralAbsorberA_critical_line_and_siegel_window (s : ℂ) (t σ : ℝ) :
      spectralAbsorberA (s - (1 / 2 : ℂ)) = s * (1 - s) ∧
      spectralAbsorberA ((t : ℂ) * Complex.I) = (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ) ∧
      ((1 / 2 : ℝ) < σ → σ < 1 →
        spectralAbsorberA ((σ - 1 / 2 : ℝ) : ℂ) = ((σ * (1 - σ) : ℝ) : ℂ) ∧
        0 < σ * (1 - σ) ∧ σ * (1 - σ) < 1 / 4)
  theorem absorberCoshKernel_eq_cosh (z u : ℂ) :
      absorberCoshKernel (spectralAbsorberA z) u = Complex.cosh (z * u)
  theorem parityThetaKernel_principal_eq_jacobiTheta {t : ℝ} (ht : 0 < t) :
      parityThetaKernel 1 (fun _ => 1) .even0 t = jacobiTheta (Complex.I * (t : ℂ))
  theorem ofmWave_odd_eq_pure_sine
      {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t) (θ : ℂ)
      (h_odd : ∀ n : ℤ, χ (-n) = -χ n)
      (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
      ofmSignedThetaWave q χ t θ =
        2 * Complex.I * ∑' n : ℕ, (χ ((n + 1 : ℕ) : ℤ) : ℂ) *
          Complex.sin (((n + 1 : ℕ) : ℂ) * θ) *
          Complex.exp (-((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)))
  theorem odd_theta_eq_neg_I_deriv_ofmWave
      {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t)
      (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
      -Complex.I * deriv (fun θ : ℂ => ofmSignedThetaWave q χ t θ) 0 =
        parityThetaKernel q χ .odd1 t
  theorem completedAbsorbers_entire
      {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} (ε : CharParity)
      (h_zero : χ 0 = 0)
      (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
      Differentiable ℂ completedXiAbsorber ∧
      Differentiable ℂ (completedCharAbsorber q χ ε)
  /-- Global pole-free bridge to Mathlib's entire `completedRiemannZeta₀` (holds for ALL `s : ℂ`, including `s = 0, 1`). -/
  theorem completedXiAbsorber_eq_completedRiemannZeta₀ (s : ℂ) :
      completedXiAbsorber (s * (1 - s)) =
        (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)
  /-- Immediate 3-line corollary linking `completedXiAbsorber` to `completedRiemannZeta`. -/
  theorem completedXiAbsorber_eq_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
      completedXiAbsorber (s * (1 - s)) =
        (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s
  ```

---

## `#123` — `RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate` **[QUARANTINED `ℂ`]**
- **Live Module:** [SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean)
- **Quarantine Status:** `QUARANTINED Complex Analytic Bridge (quarantined_rc: true; opt-in lib RiemannHypothesisComplexBridge; NEVER in defaultTargets; 0 Stage 1–9 imports)`
- **Allowed Source Provenance:** [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (§§8–11, `#123` spec, `RH-GUARD-04`, `RH-GUARD-06`), unconditional elementary $\xi$-positivity proof on $A \in (0, \frac{1}{4})$, plus one-way discrete reference to Stage 7 [OvercomingSelbergParity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean) (`#097`).
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  public import RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge
  public import Operations.OvercomingSelbergParity
  public import Mathlib.NumberTheory.LSeries.ZetaZeros

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def RiemannHypothesisTarget : Prop
  def GeneralizedRiemannHypothesisTarget : Prop
  def NoSiegelZeroPositivityContract (F : ℂ → ℂ) : Prop
  noncomputable def jensenPoly (γ : ℕ → ℝ) (d n : ℕ) : Polynomial ℝ
  def IsHyperbolicRealPoly (P : Polynomial ℝ) : Prop
  def AllJensenHyperbolicContract (γ : ℕ → ℝ) : Prop
  def WeilExplicitPositivityContract (Q_weil : (ℕ → ℂ) → ℝ) : Prop
  def EffectiveSplitPrimeDensityContract (χ : ℕ → ℤ) (X minSplit : ℕ) : Prop
  structure SiegelZeroParityInterface (q : ℕ) (χ : ℕ → ℤ) where
    betaLower : ℝ
    h_window : 1 / 2 < betaLower ∧ betaLower < 1
    noExceptionalZero : Prop
    parityBypassWitness : Prop
    h_dichotomy : noExceptionalZero ∨ parityBypassWitness
  def principalSiegelZeroParityInterface {β₀ : ℝ} (h_lo : 1 / 2 < β₀) (h_hi : β₀ < 1) :
      SiegelZeroParityInterface 1 (fun _ => 1)
  def siegelZeroParityInterface_of_parityBypass (q : ℕ) (χ : ℕ → ℤ)
      {β₀ : ℝ} (h_lo : 1 / 2 < β₀) (h_hi : β₀ < 1)
      (cert : Operations.OvercomingSelbergParity.ParityBypassCertificate) :
      SiegelZeroParityInterface q χ
  def siegelZeroParityInterface_of_charAbsorber_positivity {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
      (χ : DirichletCharacter ℂ N) (χZ : ℤ → ℤ)
      (h_prim : χ.IsPrimitive) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
      (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N))
      (h_pos : NoSiegelZeroPositivityContract
        (ClockToThetaMellinAbsorber.completedCharAbsorber N χZ (if χ.Even then .even0 else .odd1)))
      {β₀ : ℝ} (h_lo : 1 / 2 < β₀) (h_hi : β₀ < 1) :
      SiegelZeroParityInterface N (fun n => χZ n)
  ```
- **Exported Theorems:**
  ```lean
  theorem absorberCoshKernel_pos_on_siegel_window {A u : ℝ} (hA_pos : 0 < A) (hA_lt : A < 1 / 4) :
      (ClockToThetaMellinAbsorber.absorberCoshKernel (A : ℂ) (u : ℂ)).im = 0 ∧
      (1 : ℝ) ≤ (ClockToThetaMellinAbsorber.absorberCoshKernel (A : ℂ) (u : ℂ)).re
  theorem conditional_no_siegel_zero_of_absorber_positivity
      {F : ℂ → ℂ} (h_pos : NoSiegelZeroPositivityContract F)
      {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
      F ((σ * (1 - σ) : ℝ) : ℂ) ≠ 0
  theorem completedXiAbsorber_noSiegelZero :
      NoSiegelZeroPositivityContract ClockToThetaMellinAbsorber.completedXiAbsorber
  theorem completedXiAbsorber_nonzero_on_real_critical_interval
      {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
      riemannZeta (σ : ℂ) ≠ 0
  theorem conditional_rh_of_jensen_hyperbolicity_bridge
      {γ : ℕ → ℝ}
      (h_polya_jensen : AllJensenHyperbolicContract γ → RiemannHypothesisTarget)
      (h_hyp : AllJensenHyperbolicContract γ) :
      RiemannHypothesisTarget
  theorem conditional_no_siegel_zero_of_split_prime_supply
      {χ : ℕ → ℤ} {X minSplit : ℕ} {L_at_beta : ℂ}
      (h_inert_pileup : L_at_beta = 0 →
        SingleSourceFlickerAndGaussBurau.splitPrimeCountUpTo χ X < minSplit)
      (h_supply : EffectiveSplitPrimeDensityContract χ X minSplit) :
      L_at_beta ≠ 0
  theorem discrete_parity_bypass_independent_of_siegel_gate
      (cert : Operations.OvercomingSelbergParity.ParityBypassCertificate) :
      1 ≤ cert.N_winners
  theorem grh_implies_riemannHypothesisTarget
      (h_grh : GeneralizedRiemannHypothesisTarget) :
      RiemannHypothesisTarget
  theorem dirichlet_LFunction_ne_zero_of_one_le_re {N : ℕ} [NeZero N]
      (χ : DirichletCharacter ℂ N) {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
      DirichletCharacter.LFunction χ s ≠ 0
  theorem primitive_dirichlet_rootNumber_ne_zero {N : ℕ} [NeZero N]
      {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) :
      χ.rootNumber ≠ 0
  theorem primitive_dirichlet_LFunction_zero_symm_one_sub {N : ℕ} [NeZero N]
      {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {s : ℂ}
      (h0 : 0 < s.re) (h1 : s.re < 1) :
      DirichletCharacter.LFunction χ s = 0 ↔ DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0
  theorem completedCharAbsorber_even_eq_completedLFunction {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
      {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
      (h_prim : χ.IsPrimitive) (h_even : χ.Even) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
      (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) (s : ℂ) :
      ClockToThetaMellinAbsorber.completedCharAbsorber N χZ .even0 (s * (1 - s)) =
        (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s
  theorem completedCharAbsorber_odd_eq_completedLFunction {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
      {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
      (h_prim : χ.IsPrimitive) (h_odd : χ.Odd) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
      (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) (s : ℂ) :
      ClockToThetaMellinAbsorber.completedCharAbsorber N χZ .odd1 (s * (1 - s)) =
        (N : ℂ) ^ ((s + 1) / 2) * DirichletCharacter.completedLFunction χ s
  theorem dirichlet_LFunction_nonzero_on_real_critical_interval_of_charAbsorber_positivity
      {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
      {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
      (h_prim : χ.IsPrimitive) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
      (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N))
      (h_pos : NoSiegelZeroPositivityContract
        (ClockToThetaMellinAbsorber.completedCharAbsorber N χZ (if χ.Even then .even0 else .odd1)))
      {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
      DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0
  theorem jensenPoly_deg1_hyperbolic {γ : ℕ → ℝ} {n : ℕ} (h_lead : γ (n + 1) ≠ 0) :
      IsHyperbolicRealPoly (jensenPoly γ 1 n)
  theorem jensenPoly_deg2_hyperbolic_iff_turan {γ : ℕ → ℝ} {n : ℕ} (h_lead : γ (n + 2) ≠ 0) :
      IsHyperbolicRealPoly (jensenPoly γ 2 n) ↔ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2
  theorem allJensenHyperbolic_imp_turan_inequality {γ : ℕ → ℝ}
      (h : AllJensenHyperbolicContract γ) (n : ℕ) (h_lead : γ (n + 2) ≠ 0) :
      γ n * γ (n + 2) ≤ γ (n + 1) ^ 2
  theorem singleSourcePrimePowerEnergy_satisfies_weilPositivityContract (N_cut : ℕ) :
      WeilExplicitPositivityContract (DualChannelSQABackbone.singleSourcePrimePowerEnergy N_cut)
  ```

## GRH research note of 21 November 2026

FiberSpace’s signed translated hit count defines an entire periodic L-function for each fixed midpoint, modulus and finite set of radii. For $N>1$, center $M=5N$ and radii $S=\{2N\}$ give $\Phi_N(a)=N\mathbf 1_{a=0}-1$. Its untwisted function equals $(N^{1-s}-1)\zeta(s)$ for $s\ne1$. The factor is nonzero on $\operatorname{Re}s<1$, giving exactly the zeta zeros there. The kernel’s own external-strike count gives the same coefficients with $A=W=2$, odd $N>1$, and initial block $(N-1)/2$. [Source inventory](../FiberSpace_ESRH_Research_Inventory_2026-11-21.md) · [Checked proofs on both Lean versions](../Build_Audits/FiberSpace_ESRH_Phase_Verification_2026-11-21.md)

For every Dirichlet character $\chi\bmod N$ with $N>1$, the matching-modulus twist satisfies $\Phi_N(a)\chi(a)=-\chi(a)$, hence $L(\Phi_N\chi,s)=-L(s,\chi)$. This identifies the character function itself and transfers its zeros in both directions. Nonprincipal characters give entire functions. The principal character retains its pole at $s=1$. At modulus one the current kernel already identifies the principal L-function with zeta. The primitive-character symmetry also exchanges $\chi$ and $\chi^{-1}$ under $s\mapsto 1-s$. [Character proof](../Build_Audits/FiberSpace_ESRH_Phase_Verification_2026-11-21.md#periodiccontinuationlean) · [Modulus-one specialization](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L326) · [Primitive symmetry](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L359)

The GRH target quantifies over all complex zeros with $0<\operatorname{Re}s<1$. Establishing $\operatorname{Re}s=1/2$ for those zeros remains open. The existing absorber identities assume a primitive, self-inverse character with root number one and integer-valued coordinates. Their real-interval exclusion additionally assumes character-specific positivity. The finite cancellation and the twist identity supply neither that positivity nor an off-line complex zero bound. [Full GRH target](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L28) · [Even absorber](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L793) · [Odd absorber](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L913) · [Real-interval theorem](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L1019)

## Riemann’s prime-power jumps and the fourteen Exact Species

Riemann began with Euler’s product for $\zeta(s)$ and used its logarithm to recover a counting function whose jump at $p^k$ is $1/k$. In his inversion formula the value at a jump is the mean of the two one-sided values. The six single-source Exact Species in Stage 10 identify exactly the positions $p^k$. If $w(n)$ is the kernel’s `singleSourceVonMangoldtR`, then $w(n)=\Lambda(n)$ at every coordinate. Weighting the same pulse by $j(n)=w(n)/\log n$ gives $j(p^k)=1/k$ for $k\ge1$ and zero elsewhere, with $j(1)=0$. Lean checks $\exp(\sum_{n\ge1}j(n)n^{-s})=\zeta(s)$ on $\operatorname{Re}s>1$. It checks the logarithmic derivative $-\zeta'(s)/\zeta(s)$ from $w$, the prefix sum $\psi(x)$ from those same coefficients, and $-L'(s,\chi)/L(s,\chi)$ after multiplying the coefficients by a Dirichlet character. [Riemann’s 1859 paper, English translation](https://www.claymath.org/wp-content/uploads/2023/04/Wilkins-translation.pdf) · [Six single-source species](../../RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean#L27) · [Prime-power support theorem](../../RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean#L455) · [Kernel weight](../../RiemannHypothesis/ComplexBridge/DualChannelSQABackbone.lean#L210)

The sum over **all fourteen** species uses a different weight. Each $n\ge1$ contributes $n^{-s}$ to the series for its unique FTDM tag, including the unit at $n=1$. The fourteen series together equal $\zeta(s)$ on $\operatorname{Re}s>1$. For instance, $9$ and $15$ both contribute to zeta. The prime-square species contains $9$, which contributes a jump of $1/2$ to Riemann’s staircase. The squarefree composite species contains $15$, where that staircase has no jump. Off-line zero exclusion would require an additional analytic bound on the recombined function or its prime-power counting error. [FTDM tag and exponent at each coordinate](../../FTDM_Orthogonal_WaveModulator/ExactRSCBridge.lean#L58) · [Checked fourteen-species identity](../ES_Zeros_ESRH_Research_Inventory_2026-11-21.md#L238)

<details>
<summary>Reproduce the seven prime-power and character identities on Lean 4.36.0</summary>

The check imports the two Stage 10 files at their working-tree contents and uses the kernel’s pinned Mathlib. It passed with warnings treated as errors. Each printed theorem depended on `propext`, `Classical.choice` and `Quot.sound`.

```lean
import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option autoImplicit false
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone

namespace RiemannFlicker

theorem weight_eq (n : ℕ) : singleSourceVonMangoldtR n = ArithmeticFunction.vonMangoldt n := by
  have support : isSingleSourceFlicker n = true ↔ IsPrimePow n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [show isSingleSourceFlicker 0 = false by rfl]
      simp [not_isPrimePow_zero]
    · rw [isSingleSourceFlicker_iff_primePow hn, isPrimePow_nat_iff]
      exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
        and_congr Iff.rfl eq_comm
  unfold singleSourceVonMangoldtR
  rw [ArithmeticFunction.vonMangoldt_apply, if_congr support rfl rfl]

noncomputable def jump (n : ℕ) : ℝ := singleSourceVonMangoldtR n / Real.log n

theorem jump_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    jump (p^k) = 1 / (k : ℝ) := by
  rw [jump, weight_eq, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem jump_zero_of_not_prime_power {n : ℕ} (hn : ¬ IsPrimePow n) : jump n = 0 := by
  simp [jump, weight_eq, ArithmeticFunction.vonMangoldt_apply, hn]

theorem jumps_recover_zeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (fun n : ℕ => (jump n : ℂ)) s) = riemannZeta s := by
  simpa only [jump, weight_eq, Complex.ofReal_div] using riemannZeta_eq_exp_LSeries hs

theorem flicker_log_derivative {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (singleSourceVonMangoldtR n : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s := by
  simpa only [weight_eq] using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

theorem flicker_psi (x : ℝ) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, singleSourceVonMangoldtR n) = Chebyshev.psi x := by
  simp only [weight_eq, Chebyshev.psi]

theorem character_flicker_log_derivative {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ n * (singleSourceVonMangoldtR n : ℂ)) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs, DirichletCharacter.LFunction_eq_LSeries χ hs]
  have ht := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s = _ at ht
  simpa only [weight_eq] using ht

#print axioms weight_eq
#print axioms jump_prime_power
#print axioms jump_zero_of_not_prime_power
#print axioms jumps_recover_zeta
#print axioms flicker_log_derivative
#print axioms flicker_psi
#print axioms character_flicker_log_derivative

end RiemannFlicker
```

</details>
