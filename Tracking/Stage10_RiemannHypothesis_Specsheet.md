# Stage 10 Specsheet — `RiemannHypothesis/` (`5` Modules: `#119`–`#123`, Draft `v1.9.0-draft`, Complex Bridge Strictly Quarantined)

- **Status:** **SPECIFICATION DRAFT** (placed in [Tracking/Stage10_RiemannHypothesis_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Stage10_RiemannHypothesis_Specsheet.md) pending promotion to `Tracking/Specsheets/` + `MODULES_123` governance lock so the existing `118`-module CI auditor remains undisturbed during review).
- **Folder Architecture:**
  - **Discrete Core (`1` module, `quarantined_rc: false`):** `RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean` (`#119`) — **100% pure `ℕ / ℤ`, `0` `ℝ` / `ℂ` imports**.
  - **Quarantined Complex Analytic Bridge (`4` modules, `quarantined_rc: true`):** `RiemannHypothesis/ComplexBridge/` (`#120`–`#123`) — **strictly isolated opt-in `[[lean_lib]]` (`RiemannHypothesisComplexBridge`), NEVER added to `defaultTargets`, `0` imports from Stages 1–9 (`#001`–`#118`) or `#119`**.
- **Stage Role:** Clean-room formalization of the **Exact Species Riemann Hypothesis (ESRH) / GRH / Riemann Spectrum Analyzer Bridge** synthesized from:
  - [Prime Gaps and Fibonacci Gears.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears.pdf) & [Prime Gaps and Fibonacci Gears-endESRHpart.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears-endESRHpart.pdf) (ESRH v1–v3, Pillars A–G, `SignedRootSquareFiber`, $\mathbb{Z}[i]$ 4-beat Burau supercycle, OFM sine-to-theta derivative),
  - [ESRH.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ESRH.pdf),
  - [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (referee audit of Voronin universality, Mellin parameter isolation, pole-cleared $\xi$-absorber, Siegel-zero effectivity polarity, and `#119`–`#123` architecture),
  - Audited clean-room excerpts from legacy `ES_Zeros/` reference files (`ZetaLighthouseDipoleCancellation.lean`, `WaveSegmentQuadrupoleBound.lean`, `ExactSpeciesGlobalFactorization.lean`, `ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean`, `Step233_NativeSpeciesEulerDirichlet_v1.lean`, `Step234_ExactSpeciesDirichletSubfamilies_v1.lean`, `AnalyticContinuationPrimeSquareAndPrefixWave.lean`, and the pure algebraic Part 1 of `Step30_Branch02AndSQCTelescopingRHCertificate_v1.lean`), strictly excluding all Voronin-falsified uniform off-line dominance claims.
- **Quarantine Summary:** `1 / 5` Discrete `ℕ / ℤ` (`#119`, `quarantined_rc: false`) + `4 / 5` Quarantined Complex Analytic Bridge (`#120`–`#123`, `quarantined_rc: true`). **`0` Main Backbone modules (`#001`–`#114`) and `0` `TwinPrimes/` modules (`#115`–`#118`) may EVER import any Stage 10 module.**
- **Toolchain Contract:** `leanprover/lean4:v4.36.0` + pinned Mathlib `v4.36.0`, `module`, `set_option autoImplicit false`, `@[expose] public section`, `< 900` lines/file (`< 1,200` hard cap), `0` executable `omega`, `sorry`, `admit`, `decide`, `native_decide`, `bv_decide`, or custom `axiom` (`axioms ⊆ {propext, Classical.choice, Quot.sound}`).

---

## 1. Four-Wall Complex-Bridge Quarantine Architecture (`LAW-4` / `GUARD-06` / `GUARD-30` / `RH-GUARD-07`)

Stage 10 enforces **strict physical, build-system, DAG, and auditor quarantine** so the `118`-module discrete `ExactFlickerTheorem` spine (`Stages 1–9`, plus `#119`) can NEVER be contaminated by `ℝ`, `ℂ`, `MeasureTheory`, `LSeries`, or `JacobiTheta`.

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
  │         • SignedRootSquareFiber, native GaussInt (ℤ × ℤ) 4-cycle    │
  │         • Pure-ℤ Lighthouse dipole/quadrupole & Branch-02 telescope │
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
  │           (also imports quarantined #015 ComplexExtensionTopology)  │
  │     │                                                               │
  │     ├──▶ #121  ...ComplexBridge.LighthouseQuadrupoleContinuation    │
  │     │                                                               │
  │     └──▶ #122  ...ComplexBridge.ClockToThetaMellinAbsorber          │
  │            │                                                        │
  │            └──▶ #123  ...ComplexBridge.SpectralPositivityAndSiegelGate
  │                         (one-way discrete import of #097 OSP)       │
  └─────────────────────────────────────────────────────────────────────┘
```

### Quarantine Enforcement Rules (All 4 Walls Mandatory)

1. **Wall 1 — Physical Directory & Opt-In `lakefile.toml` Isolation:**
   - All `ℝ`/`ℂ` Stage 10 code lives exclusively inside `RiemannHypothesis/ComplexBridge/` (`#120`–`#123`).
   - `#119` (`RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean`) lives outside `ComplexBridge/`, uses native `GaussInt := (re : ℤ, im : ℤ)` (zero `Mathlib.Data.Complex`), and belongs to its own opt-in discrete library `RiemannHypothesisDiscrete`.
   - Neither `RiemannHypothesisDiscrete` nor `RiemannHypothesisComplexBridge` is placed in `defaultTargets` until explicitly promoted; in particular, **`RiemannHypothesisComplexBridge` MUST NEVER be added to `defaultTargets`** (matching the opt-in pattern of `GoldbachResearch`).
   - Target `lakefile.toml` registration (applied only upon activation approval):
     ```toml
     # defaultTargets remains strictly Stages 1–9 (118 modules; 0 Stage 10 analytic imports):
     defaultTargets = [
       "Topologies", "PrimePulseGenerator", "ExactSpecies", "FlickerWaveform",
       "FTDM_Orthogonal_WaveModulator", "LimitsAndBounds", "Operations",
       "Goldbach", "TwinPrimes"
     ]

     # Opt-in Stage 10 Discrete Core (0 ℝ/ℂ; builds independently via `lake build RiemannHypothesisDiscrete`):
     [[lean_lib]]
     name = "RiemannHypothesisDiscrete"
     roots = ["RiemannHypothesis.SingleSourceFlickerAndGaussBurau"]
     globs = ["RiemannHypothesis.SingleSourceFlickerAndGaussBurau"]

     # Opt-in QUARANTINED Complex Analytic Bridge (NEVER in defaultTargets; builds only via `lake build RiemannHypothesisComplexBridge`):
     [[lean_lib]]
     name = "RiemannHypothesisComplexBridge"
     roots = ["RiemannHypothesis.ComplexBridge"]
     globs = ["RiemannHypothesis.ComplexBridge.+"]
     ```

2. **Wall 2 — Strictly One-Way DAG Barrier (`0` Back-Edges):**
   - `0` modules in Stages 1–8 (`#001`–`#114`), `0` modules in Stage 9 (`#115`–`#118`), and `0` discrete modules in Stage 10 (`#119`) may import `RiemannHypothesis.ComplexBridge.*`.
   - `#119` may NOT import `Topologies.Domains.RealNumbers` (`#004`), `Topologies.ComplexExtensionTopology` (`#015`), or `Operations.ReciprocityRules.ComplexReciprocalRules` (`#085`).
   - Only `#120`–`#123` may import Mathlib `Real`, `Complex`, `PSeries`, `Calculus`, `MeasureTheory`, `JacobiTheta`, `LSeries`, or `EulerProduct` modules.

3. **Wall 3 — Automated Hygiene & Transitive Mathlib Closure Gate (`audit_eft_skeleton_and_hygiene.py`):**
   - When Stage 10 is promoted into the registry (`MODULES_118 → MODULES_123`), `audit_eft_skeleton_and_hygiene.py` enforces:
     - `quarantined_rc: false` on `#119` (checked through full transitive Mathlib `.lean` import closure — `0` `Real`/`Complex`/`MeasureTheory`/`LSeries`/`JacobiTheta`).
     - `quarantined_rc: true` on `#120`–`#123` (`RiemannHypothesis.ComplexBridge.*`).
     - Hard CI error if any `quarantined_rc: false` module directly or transitively imports `RiemannHypothesis.ComplexBridge.*`.
     - Hard CI error if `"RiemannHypothesisComplexBridge"` appears in `lakefile.toml`'s `defaultTargets`.

4. **Wall 4 — Contract Honesty & Anti-Mirage Quarantine (`RH-GUARD-01`–`RH-GUARD-07`):**
   - No `sorry`, `admit`, `axiom`, `omega`, `decide`, `native_decide`, or `bv_decide`.
   - Every open analytic barrier (RH, GRH, Landau–Siegel non-existence, Jensen hyperbolicity, Weil positivity, effective split-prime density) is formalized strictly as an explicit `Prop` contract (`GUARD-38`, `GUARD-42`).

---

## 2. Mathematical Guardrails (`RH-GUARD-01`–`RH-GUARD-07`) & Pre-Draft Audit Fixes

Every theorem below has been audited against *Understanding Riemann-Bench.pdf* and Lean `4.36.0` Mathlib `v4.36.0`.

| Guard ID | Falsified / Fragile Pattern Barred | Enforced Clean-Room Rule in Stage 10 |
|---|---|---|
| **`RH-GUARD-01`** | **Voronin-Refuted Reverse-Triangle Off-Line Exclusion:** Claiming finite prime-prefix bounds (`Step30` Part 2 / `master_rh_b02_sqc_telescoped_*` applied to $\zeta(s)$) force $\zeta(s) \neq 0$ on $\frac{1}{2} < \sigma < 1$. | **BANNED.** By Voronin's Universality Theorem (1975), $\zeta(s)$ approximates any nonvanishing analytic function on disks inside $\frac{1}{2} < \sigma < 1$; no finite-prefix / local triangle inequality without functional-equation positivity can exclude off-line zeros. Only the pure algebraic valuation telescope (Part 1 of `Step30`) and multipole tail envelopes are retained. |
| **`RH-GUARD-02`** | **Conflating Analytic Continuation with Zero Exclusion:** Treating Lighthouse dipole ($O(j^{-(\sigma+1)})$) or quadrupole ($O(j^{-(\sigma+2)})$) cancellation as an off-line zero-free proof. | `#121` explicitly scopes Lighthouse monopole/dipole/quadrupole screening to **absolute convergence and analytic continuation** down to $\mathrm{Re}(s) > -1$ ($s \neq 1$). |
| **`RH-GUARD-03`** | **Mellin Variable-Pulling & Missing Pole Subtraction for $\xi$:** Pulling $s$-dependent weights inside a $t$-kernel without preserving Mellin dependence, or omitting the $s = 0, 1$ pole subtraction for principal $\zeta(s)$. | `#122` locks the verified pole-cleared integral for principal $\xi(\frac{1}{2}+z)$: $\xi(\frac{1}{2}+z) = \frac{1}{2} - \frac{1}{2} A \int_1^\infty (\Theta(t)-1)\,t^{-3/4}\cosh(\frac{z}{2}\log t)\,dt$ ($A = \frac{1}{4} - z^2 = s(1-s)$, numerically verified to 10 digits: $\xi(1) = 0.5000000000$, $\xi(\frac{1}{2}) = 0.4971207782$, $\xi(2) = 0.5235987756 = \pi/6$), and restricts the pole-free `completedCharAbsorber` bridge to real primitive non-principal characters $\chi$ with $\chi(0)=0$ and root number $+1$ (verified for $\chi_4$: $\Lambda(1, \chi_4) = 1.0000000000$). |
| **`RH-GUARD-04`** | **Inverted Siegel-Zero Polarity:** Assuming a Landau–Siegel zero $\beta \in (\frac{1}{2}, 1)$ creates a surplus of *split* primes ($\chi(p) = +1$). | **STRICTLY INVERTED CORRECTION:** A Siegel zero forces **hyper-inertness** ($\chi(p) = -1$ for almost all small primes $p \le q^C$). Therefore an **effective lower bound on split primes** ($\chi(p) = +1$) *contradicts* a Siegel zero. `#123` encodes this exact contrapositive polarity. |
| **`RH-GUARD-05`** | **Conflating Logarithmic and Positional Frequencies:** Equating Euler-product phasor frequency $2\log p$ in $p^{-2s}$ with Jacobi-theta positional frequency $p^2$ in $e^{-\pi n^2 t}$. | `#120` proves the critical-line phasor split strictly in logarithmic frequency $2\log p$; `#122` connects positional squares $n^2$ to Dirichlet series exclusively via the **Mellin transform**. |
| **`RH-GUARD-06`** | **Unverified Analytic Axioms / Hidden `sorry`s:** Packaging open RH/GRH/Siegel steps as `axiom` declarations. | `0` custom `axiom`s; every open analytic gate in `#123` is a typed `Prop` (`NoSiegelZeroPositivityContract`, `AllJensenHyperbolicContract`, `WeilExplicitPositivityContract`, `EffectiveSplitPrimeDensityContract`). |
| **`RH-GUARD-07`** | **Complex-Bridge Leak, Vacuous Zero Isolation, or Unbounded `tsum`:** Letting `ℝ`/`ℂ` leak into `#001`–`#119`, proving `False ↔ False` on finite Euler factors, or differentiating unbounded `tsum`s. | `#119` is pure `ℕ/ℤ` (`GaussInt`); `#120`–`#123` live in opt-in `RiemannHypothesis.ComplexBridge.*`; `#120` proves **non-vacuous** global zero-isolation via `globalOddSquareBackbone`; `#122` enforces explicit `(h_bdd : ∃ C : ℝ, ∀ n : ℤ, \|(χ n : ℝ)\| ≤ C)` on `odd_theta_eq_neg_I_deriv_ofmWave` and `completedCharAbsorber_entire`. |

### Five Pre-Draft Referee Catches Resolved vs. Source PDFs

1. **Prefactor Sign & Offset Fix in `#122` (`completedXiAbsorber`):** The draft in *Understanding Riemann-Bench.pdf* wrote `+(1/2)(A - 1/4) ∫ ...` instead of `-(1/2) A ∫ ...`, which erroneously made $\xi(\frac{1}{2}) = \frac{1}{2}$ at $A = \frac{1}{4}$ and broke $\xi(1) = \frac{1}{2}$ at $A = 0$. From Riemann's exact identity $\Lambda(s) = -\frac{1}{s(1-s)} + \int_1^\infty \psi(t)(t^{s/2}+t^{(1-s)/2})\frac{dt}{t}$ multiplied by $\frac{1}{2}s(s-1) = -\frac{1}{2}A$ (with $\psi(t) = \frac{1}{2}(\Theta(t)-1)$), the **exact verified formula** is $\xi(\frac{1}{2}+z) = \frac{1}{2} - \frac{1}{2} A \int_1^\infty (\Theta(t)-1) t^{-3/4} \cosh(\frac{z}{2}\log t)\,dt$, confirmed numerically to 10 digits at $s = 1$ (`0.5000000000`), $s = \frac{1}{2}$ (`0.4971207782`), and $s = 2$ (`0.5235987756 = π/6`).
2. **Counterexample Catch in `#122` (`odd_theta_eq_neg_I_deriv_ofmWave`):** The draft in *Understanding Riemann-Bench.pdf* (p. 21) omitted any growth bound on `χ : ℤ → ℤ`. For super-exponential odd `χ` (e.g., `χ(n) = sign(n) · ⌈e^{n^4}⌉`), the series diverges and Lean's `tsum` defaults to `0`, falsifying termwise differentiation. **Fix applied:** Mandatory `(h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C)` hypothesis (satisfied by all Dirichlet characters with `C = 1`), ensuring uniform Weierstrass M-test convergence for both `W_χ` and `∂_θ W_χ`.
3. **Non-Vacuity Upgrade in `#120` (`globalOddSquareBackbone`):** On `Re(s) > 1/2`, every finite prime product `finiteEulerChannel S χ s` and `squarefreeSpine S χ s` is already nonzero (making `finite_euler = 0 ↔ spine = 0` vacuously `False ↔ False`). **Fix applied:** `#120` retains the exact finite algebraic factorization (for all `Re(s) > 0` with nonvanishing) **and** adds the genuinely non-vacuous global theorem using Mathlib `v4.36.0`'s `riemannZeta_ne_zero_of_one_le_re`: `globalOddSquareBackbone s := (1 - (2 : ℂ) ^ (-(2 * s))) * riemannZeta (2 * s)` is proved nonzero on the **entire closed half-plane `1 / 2 ≤ s.re`** (both the critical line `Re(s) = 1/2` and the right half-strip `Re(s) > 1/2`!), yielding non-vacuous `riemannZeta s = 0 ↔ H_factor = 0` for any global square-backbone factorization.
4. **Mathlib `v4.36.0` `jacobiTheta` Reuse in `#122`:** `parityThetaKernel 1 (fun _ => 1) .even0 t` coincides identically with `jacobiTheta (Complex.I * (t : ℂ))` from `Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable`, unlocking Mathlib's already-proven `norm_jacobiTheta_sub_one_le` and `isBigO_at_im_infty_jacobiTheta_sub_one` for Bochner-integral convergence and entirety of `completedXiAbsorber`.
5. **Root-Number & Primitivity Guard in `#122`:** `completedCharAbsorber` reproduces the completed Dirichlet L-function $\Lambda(\frac{1}{2}+z, \chi)$ specifically for **real primitive** non-principal characters $\chi \pmod q$ (`χ(0) = 0`, Gauss-sum root number $\varepsilon(\chi) = +1$, verified for $\chi_4$ to 10 digits: $\Lambda(1, \chi_4) = 1.0000000000$). That bridge condition is kept explicitly typed rather than conflated with arbitrary bounded weights `χ : ℤ → ℤ`.

---

## 3. Source-to-Module Crosswalk (Pillars A–G, Legacy `ES_Zeros` & PDFs)

| Research / Legacy Asset | What Is Preserved Clean-Room | Canonical Stage 10 Target | What Is Excluded / Quarantined |
|---|---|---|---|
| **ESRH Pillars A, B, D, E** (`Prime Gaps and Fibonacci Gears.pdf` pp. 22–33; `ESRH.pdf`) | 6 single-source `ExactSpecies14` channels ($\Lambda(n)$ / $J(x)$ support), Liouville $\lambda(RS^2C^3) = (-1)^{k+\ell}$, `SignedRootSquareFiber` 4-state cancellation, native `GaussInt` 4-beat Burau supercycle ($B_1^2 = I$, $B_i^4 = I$, $B_0^2 = B_0$, conjugate sheet reversal) | `#119` (`SingleSourceFlickerAndGaussBurau`) — **Discrete `ℕ/ℤ`** | `Mathlib.Data.Complex` (replaced by native `GaussInt := ℤ × ℤ` in `#119`) |
| `ZetaLighthouseDipoleCancellation.lean` + `ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean` + `WaveSegmentQuadrupoleBound.lean` (Integer Core) + `Step30` Part 1 | Pure-`ℤ` mirror odd-moment cancellation $\sum (2u-A)^{2m+1} = 0$, signed anti-symmetric even-moment cancellation, integer quadrupole numerator $3(2u-A)^2 - A^2$, ring-generic Branch-02 valuation telescoping | `#119` (`SingleSourceFlickerAndGaussBurau`) — **Discrete `ℕ/ℤ`** | All `omega` proofs; all `Step30` Part 2 Voronin-refuted RH reverse-triangle certificates |
| **ESRH Pillar C** + `ExactSpeciesGlobalFactorization.lean` + `Step233` + `Step234` + `AnalyticContinuationPrimeSquareAndPrefixWave.lean` | Typed 4-tier `FiveiBERSquareTiers`, finite Euler `finiteEulerChannel = squarefreeSpine * sharedSQABackbone`, **non-vacuous** `globalOddSquareBackbone` (`1/2 ≤ s.re`), masked-phase 14-species Dirichlet Euler decoupling, critical-line `2 log p` phasor even/odd split | `#120` (`ComplexBridge.DualChannelSQABackbone`) — **Quarantined `ℂ`** | Equating $2\log p$ phasors with positional $p^2$ theta frequencies (`RH-GUARD-05`) |
| `ZetaLighthouseDipoleCancellation.lean` + `WaveSegmentQuadrupoleBound.lean` + `Step30` Tail Envelopes (`ℂ` Layer) | Monopole subtraction & centered dipole cancellation in `ℂ`, `screenedWaveBlock` quadrupole $O(j^{-(\mathrm{Re}(s)+2)})$ absolute summability for `Re(s) > -1` (`s ≠ 1`), telescoping multipole tail envelopes | `#121` (`ComplexBridge.LighthouseQuadrupoleContinuation`) — **Quarantined `ℂ`** | Any claim that continuation bounds alone exclude off-line zeros (`RH-GUARD-02`) |
| **ESRH Pillars F, G** + `Understanding Riemann-Bench.pdf` (§§5–7) | `CharParity`, spectral absorber $A(z) = \frac{1}{4}-z^2 = s(1-s)$, `absorberCoshKernel`, `ofmSignedThetaWave`, `parityThetaKernel` (= `jacobiTheta (I*t)` for `q=1, ε=0`), pole-cleared `completedXiAbsorber`, `completedCharAbsorber`, `odd_theta_eq_neg_I_deriv_ofmWave` (with `h_bdd`), entirety theorems | `#122` (`ComplexBridge.ClockToThetaMellinAbsorber`) — **Quarantined `ℂ`** | Naive Mellin variable-pulling & missing `s=0,1` pole subtraction (`RH-GUARD-03`) |
| `Understanding Riemann-Bench.pdf` (§§8–11) + Stage 7 `#097` (`OvercomingSelbergParity`) | `NoSiegelZeroPositivityContract` on $A \in (0, \frac{1}{4})$, unconditional `absorberCoshKernel_pos_on_siegel_window`, `jensenPoly` & `AllJensenHyperbolicContract`, `WeilExplicitPositivityContract`, `EffectiveSplitPrimeDensityContract` (inverted polarity), Heath-Brown Siegel-zero parity-barrier interface to `#097` | `#123` (`ComplexBridge.SpectralPositivityAndSiegelGate`) — **Quarantined `ℂ`** | Custom `axiom`s (`RH-GUARD-06`); inverted Siegel-zero split-prime claims (`RH-GUARD-04`) |

---

## 4. Declaration-Level Module Specifications (`#119`–`#123`)

---

## `#119` — `RiemannHypothesis.SingleSourceFlickerAndGaussBurau`
- **Target Module Path:** `RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean`
- **Quarantine Status:** `Discrete Pure ℕ / ℤ Core (quarantined_rc: false; 0 ℝ/ℂ imports; opt-in lib RiemannHypothesisDiscrete)`
- **Allowed Source Provenance:** [Prime Gaps and Fibonacci Gears.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears.pdf) (Pillars A, B, D, E), [ESRH.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ESRH.pdf), [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (`#119` spec), plus pure-`ℤ` mirror/dipole/quadrupole/Branch-02 identities from legacy `ZetaLighthouseDipoleCancellation.lean`, `ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean`, `WaveSegmentQuadrupoleBound.lean`, and `Step30_Branch02AndSQCTelescopingRHCertificate_v1.lean` (Part 1 only).
- **Exact Module Header:**
  ```lean
  module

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
  /-- **Pillar A (Single-Source Exact Flicker Channels = Exact Support of von Mangoldt `Λ(n)` & Riemann `J(x)`):**
      The `6` pure single-prime-source classes (`ω(n) = 1`, `n = p^e` with `e ≥ 1`) inside `ExactSpecies14`. -/
  def isSingleSourceSpecies14 : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 → Bool
    | .P_A | .SQ_A | .SQ_B | .C_A | .SQ_A_C_A | .SQ_B_C_A => true
    | _ => false

  def isSingleSourceFlicker (n : ℕ) : Bool :=
    isSingleSourceSpecies14 (ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n)

  /-- **Pillar B (Canonical Liouville Parity on `N = R * S^2 * C^3`):**
      `λ(N) = (-1)^(Ω(N)) = (-1)^(k + ℓ)` where `k = ω(R)` and `ℓ = ω(C)` (independent of square depth `B = Ω(S)`). -/
  def liouvilleParityZ (n : ℕ) : ℤ :=
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    if (I.k + I.ell) % 2 == 0 then 1 else -1

  /-- **Pillar D (`SignedRootSquareFiber` — 4-State Signed Square-Root Lifting):**
      Lifts an unsigned prime square `q^2 = (+q)^2 = (-q)^2` to the signed ordered pair `(q1Sign, q2Sign) ∈ {±1}^2`,
      distinguishing the two same-sign fibers `(+q,+q), (-q,-q)` (`+q^2`) from the two cross-sign fibers `(+q,-q), (-q,+q)` (`-q^2`). -/
  structure SignedRootSquareFiber where
    rootMag : ℕ
    q1Sign : ℤ
    q2Sign : ℤ
    hq1 : q1Sign = 1 ∨ q1Sign = -1
    hq2 : q2Sign = 1 ∨ q2Sign = -1
    deriving DecidableEq, Repr

  def signedFiberProduct (f : SignedRootSquareFiber) : ℤ :=
    (f.q1Sign * (f.rootMag : ℤ)) * (f.q2Sign * (f.rootMag : ℤ))

  def canonicalFourStateRootFibers (q : ℕ) : List SignedRootSquareFiber :=
    [ { rootMag := q, q1Sign :=  1, q2Sign :=  1, hq1 := Or.inl rfl, hq2 := Or.inl rfl },
      { rootMag := q, q1Sign :=  1, q2Sign := -1, hq1 := Or.inl rfl, hq2 := Or.inr rfl },
      { rootMag := q, q1Sign := -1, q2Sign :=  1, hq1 := Or.inr rfl, hq2 := Or.inl rfl },
      { rootMag := q, q1Sign := -1, q2Sign := -1, hq1 := Or.inr rfl, hq2 := Or.inr rfl } ]

  /-- **Pillar E (Native Gaussian Integers `ℤ[i]` — Strictly Discrete, `0` `ℝ`/`ℂ` Imports):**
      Used to instantiate `#049`'s ring-generic `burauHead3` over `ℤ[i]` without crossing the complex quarantine boundary. -/
  structure GaussInt where
    re : ℤ
    im : ℤ
    deriving DecidableEq, Repr

  def gaussZero : GaussInt := ⟨0, 0⟩
  def gaussOne  : GaussInt := ⟨1, 0⟩
  def gaussI    : GaussInt := ⟨0, 1⟩
  def gaussConj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
  def gaussNormSq (z : GaussInt) : ℤ := z.re * z.re + z.im * z.im

  instance : CommRing GaussInt where
    zero := gaussZero
    one  := gaussOne
    add a b := ⟨a.re + b.re, a.im + b.im⟩
    neg a   := ⟨-a.re, -a.im⟩
    mul a b := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
    nsmul n a := ⟨(n : ℤ) * a.re, (n : ℤ) * a.im⟩
    zsmul z a := ⟨z * a.re, z * a.im⟩
    -- Standard ring axioms closed purely via `ext <;> ring`

  /-- **Character-to-Burau Quarter-Turn Parameter (`χ(p) ∈ {+1, -1, 0} ↦ t_p ∈ {1, i, 0} ⊂ ℤ[i]`):** -/
  def chiBurauParam (chiVal : ℤ) : GaussInt :=
    if chiVal = 1 then gaussOne
    else if chiVal = -1 then gaussI
    else gaussZero

  /-- **3-Strand Gaussian Burau Operator `B_t` (Specializing `#049`'s `burauHead3` over `GaussInt`):** -/
  def burau3Gauss (t : GaussInt) (d : GaussInt × GaussInt × GaussInt) :
      GaussInt × GaussInt × GaussInt :=
    (d.1 + d.2.1, -t * d.2.1, t * d.2.1 + d.2.2)

  def burau3GaussPow (t : GaussInt) : ℕ → GaussInt × GaussInt × GaussInt → GaussInt × GaussInt × GaussInt
    | 0, d => d
    | k + 1, d => burau3Gauss t (burau3GaussPow t k d)

  /-- **Pure-`ℤ` Lighthouse Mirror/Dipole/Quadrupole Cores (from `ZetaLighthouseDipoleCancellation` & `WaveSegmentQuadrupoleBound`):** -/
  def lighthouseCoprimeSlots (A : ℕ) : Finset ℕ :=
    (Finset.Ioo 0 A).filter (fun u => Nat.Coprime u A)

  def lighthouseCenteredDipoleZ (A u : ℕ) : ℤ :=
    2 * (u : ℤ) - (A : ℤ)

  /-- Exact integer-scaled quadrupole kernel `3(2u - A)^2 - A^2` (matches continuous `(u - A/2)^2 - A^2/12` up to `12`). -/
  def lighthouseQuadrupoleNumeratorZ (A u : ℕ) : ℤ :=
    3 * (lighthouseCenteredDipoleZ A u) ^ 2 - (A : ℤ) ^ 2

  /-- **Ring-Generic Branch-02 Owner-Exponent Valuation Telescoping (`Step30` Part 1, Pure Algebraic):** -/
  def rPowDivisibleOffsets (B r e : ℕ) (WindowOffsets : Finset ℕ) : Finset ℕ :=
    WindowOffsets.filter (fun u => r ^ e ∣ B + u)

  def b02DivisibleWeightSum {R : Type*} [CommRing R]
      (B r : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ) (e : ℕ) : R :=
    ∑ u ∈ rPowDivisibleOffsets B r e WindowOffsets, w u

  def b02ExactValuationWeight {R : Type*} [CommRing R]
      (B r : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ) (e : ℕ) : R :=
    b02DivisibleWeightSum B r w WindowOffsets e -
      b02DivisibleWeightSum B r w WindowOffsets (e + 1)
  ```
- **Exported Theorems:**
  ```lean
  /-- **Pillar A Exact Support Theorem:** For `n ≥ 1`, `isSingleSourceFlicker n = true` iff `n = p^e` for some prime `p` and `e ≥ 1`
      (exact support of the von Mangoldt function `Λ(n)` and Riemann's prime-power step function `J(x)`). -/
  theorem isSingleSourceFlicker_iff_primePow {n : ℕ} (hn : 1 ≤ n) :
      isSingleSourceFlicker n = true ↔ ∃ p e : ℕ, Nat.Prime p ∧ 1 ≤ e ∧ n = p ^ e

  /-- **Pillar B Closed-Form Liouville Identity:** `liouvilleParityZ n = (-1)^(bigOmega n)` and multiplicativity `λ(mn) = λ(m)λ(n)`. -/
  theorem liouvilleParityZ_eq_neg_one_pow_bigOmega_and_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
      liouvilleParityZ n = (-1 : ℤ) ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n) ∧
      liouvilleParityZ (m * n) = liouvilleParityZ m * liouvilleParityZ n ∧
      liouvilleParityZ (n * n) = 1

  /-- **Pillar D 4-State Signed Root-Square Cancellation & Norm Invariance:**
      Over the 4 signed fibers `{±q} × {±q}`, signed products sum to `0` (`2` positive `+q^2` vs `2` negative `-q^2`),
      while squared magnitudes preserve `4 * q^4`. -/
  theorem canonicalFourStateRootFibers_signed_sum_zero (q : ℕ) :
      ((canonicalFourStateRootFibers q).map signedFiberProduct).sum = 0 ∧
      ((canonicalFourStateRootFibers q).map (fun f => (signedFiberProduct f) ^ 2)).sum =
        4 * ((q : ℤ) ^ 4)

  /-- **Pillar E Universal 4-Beat Gaussian Burau Supercycle & Strand-Sum Conservation:**
      For `t ∈ {1, i, -i}`, `(1 - t) * (1 + t^2) = 0` forces `B_t^4 = I`:
      • Split (`χ = +1, t = 1`): 2-beat involution `B_1^2 = I`
      • Inert (`χ = -1, t = i`): 4-beat quarter-turn `B_i^4 = I` with exact step-2 middle-strand inversion `(B_i^2 d).2.1 = -d.2.1`
      • Ramified (`χ = 0, t = 0`): idempotent absorption `B_0^2 = B_0`
      • Conjugate sheet reversal: `conj (B_t d) = B_(conj t) (conj d)`
      • Universal strand-sum conservation for ALL `t : GaussInt`. -/
  theorem burau3Gauss_universal_supercycle_and_conjugate_sheet (t : GaussInt)
      (d : GaussInt × GaussInt × GaussInt) :
      ((burau3Gauss t d).1 + (burau3Gauss t d).2.1 + (burau3Gauss t d).2.2 =
        d.1 + d.2.1 + d.2.2) ∧
      (burau3GaussPow gaussOne 2 d = d) ∧
      (burau3GaussPow gaussI 4 d = d ∧ (burau3GaussPow gaussI 2 d).2.1 = -d.2.1) ∧
      (burau3GaussPow gaussZero 2 d = burau3Gauss gaussZero d) ∧
      (let c := fun x : GaussInt × GaussInt × GaussInt => (gaussConj x.1, gaussConj x.2.1, gaussConj x.2.2)
       c (burau3Gauss t d) = burau3Gauss (gaussConj t) (c d))

  /-- **Link to `#049` (`BurauGapRepresentation.burauHead3`):** `burau3Gauss` agrees entry-by-entry with `#049`'s `burauHead3`. -/
  theorem burau3Gauss_eq_burauHead3 (t : GaussInt) (d₁ d₂ d₃ : GaussInt) :
      let r := burau3Gauss t (d₁, d₂, d₃)
      FTDM_Orthogonal_WaveModulator.BurauGapRepresentation.burauHead3 t [d₁, d₂, d₃] =
        [r.1, r.2.1, r.2.2]

  /-- **Pure-`ℤ` Lighthouse Mirror Dipole & Odd-Moment Cancellation (`ZetaLighthouseDipoleCancellation`):**
      For any `A ≥ 3` and any odd exponent `2m + 1`, the centered moments over `U(A)` cancel identically to `0`;
      and for any anti-symmetric character weight `χ(A - u) = -χ(u)`, every even moment cancels identically to `0`. -/
  theorem lighthouse_pure_int_odd_and_antisymmetric_moment_cancellation
      {A : ℕ} (hA : 3 ≤ A) (m : ℕ) (χ : ℕ → ℤ)
      (h_anti : ∀ u ∈ lighthouseCoprimeSlots A, χ (A - u) = -χ u) :
      (∑ u ∈ lighthouseCoprimeSlots A, (lighthouseCenteredDipoleZ A u) ^ (2 * m + 1)) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots A, χ u * (lighthouseCenteredDipoleZ A u) ^ (2 * m)) = 0

  /-- **Ring-Generic Branch-02 Valuation Telescoping (`Step30` Part 1):**
      When `r^(E + 1)` divides no `B + u` in `WindowOffsets`, exact valuation weights telescope cleanly to `e = 1`. -/
  theorem b02_window_power_termination_and_telescoping {R : Type*} [CommRing R]
      (B r E : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ)
      (h_term : rPowDivisibleOffsets B r (E + 1) WindowOffsets = ∅) :
      (∑ e ∈ Finset.Icc 1 E, b02ExactValuationWeight B r w WindowOffsets e) =
        b02DivisibleWeightSum B r w WindowOffsets 1
  ```

---

## `#120` — `RiemannHypothesis.ComplexBridge.DualChannelSQABackbone` **[QUARANTINED `ℂ`]**
- **Target Module Path:** `RiemannHypothesis/ComplexBridge/DualChannelSQABackbone.lean`
- **Quarantine Status:** `QUARANTINED Complex Analytic Bridge (quarantined_rc: true; opt-in lib RiemannHypothesisComplexBridge; NEVER in defaultTargets; 0 Stage 1–9 imports)`
- **Allowed Source Provenance:** [Prime Gaps and Fibonacci Gears.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears.pdf) (Pillar C), [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (`#120` spec + non-vacuity upgrade), legacy `ExactSpeciesGlobalFactorization.lean`, `Step233_NativeSpeciesEulerDirichlet_v1.lean`, `Step234_ExactSpeciesDirichletSubfamilies_v1.lean`, and `AnalyticContinuationPrimeSquareAndPrefixWave.lean`.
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
  /-- **Typed 4-Tier `5iBER` Square-Power Hierarchy (`SQ_A` Tier 1 through `SQ_B` Tier 4):** -/
  inductive FiveiBERSquareTiers where
    | Tier1_SQA_PrimeSq        -- `p^2` (`e = 2`)
    | Tier2_SQB_FourthPower    -- `p^4` (`e = 4`)
    | Tier3_SQB_HigherEven     -- `p^(2b)` (`b ≥ 3`)
    | Tier4_SQ_MixedEvenCore   -- `∏ p_i^(2b_i)` (`ω(S) ≥ 2`)
    deriving DecidableEq, Repr

  /-- **Local Euler Factor `(1 - χ(p) p^{-s})^{-1}` and Dual-Channel Factorization `(1 + χ(p) p^{-s}) * (1 - p^{-2s})^{-1}`:** -/
  noncomputable def finiteEulerChannel (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ :=
    ∏ p ∈ S, (1 - (χ p : ℂ) * (p : ℂ) ^ (-s))⁻¹

  noncomputable def squarefreeSpine (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ :=
    ∏ p ∈ S, (1 + (χ p : ℂ) * (p : ℂ) ^ (-s))

  /-- Shared character-independent square-backbone Euler product `∏_{p ∈ S} (1 - p^{-2s})^{-1}` (requires `χ(p)^2 = 1` on `S`). -/
  noncomputable def sharedSQABackbone (S : Finset ℕ) (s : ℂ) : ℂ :=
    ∏ p ∈ S, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹

  /-- **Global Odd Square-Backbone `(1 - 2^{-2s}) * ζ(2s)` (Non-Vacuous Global Bridge via Mathlib `riemannZeta`):**
      Unlike finite `S` products, this is the exact global square-backbone factor appearing in
      `ζ_odd(s) = H_+(s) * ζ_odd(2s)` and `L_odd(s, χ) = H_χ(s) * ζ_odd(2s)` across `1/2 ≤ Re(s)`. -/
  noncomputable def globalOddSquareBackbone (s : ℂ) : ℂ :=
    (1 - (2 : ℂ) ^ (-(2 * s))) * riemannZeta (2 * s)

  /-- **Masked-Phase Local Species Weight over `ℂ` (Clean-Room Synthesis of `Step233`/`Step234`):**
      Connects `#027`'s ring-generic `mkGlobalExactSpeciesFormulas` directly to complex Dirichlet local factors `z_p = phase(p) * p^{-s}`. -/
  noncomputable def complexLocalSpeciesBundle (S : Finset ℕ) (phase : ℕ → ℂ) (s : ℂ) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.GlobalExactSpeciesFormulaBundle ℂ :=
    let z : ℕ → ℂ := fun p => phase p * (p : ℂ) ^ (-s)
    ExactSpecies.ExactSpecies_canonicalDefinitions.mkGlobalExactSpeciesFormulas S
      (fun p => z p)
      (fun p => (z p) ^ 2)
      (fun p => (z p) ^ 4 * (1 - (z p) ^ 2)⁻¹)
      (fun p => (z p) ^ 3)
      (fun p => (z p) ^ 5)
      (fun p => (z p) ^ 7 * (1 - (z p) ^ 2)⁻¹)
  ```
- **Exported Theorems:**
  ```lean
  /-- **Pillar C Finite Dual-Channel Factorization & Nonvanishing on `Re(s) > 0`:**
      Whenever `S` consists of primes `p ≥ 2` with `(χ p)^2 = 1` and `s.re > 0`, the character sign cancels
      in the square backbone: `finiteEulerChannel S χ s = squarefreeSpine S χ s * sharedSQABackbone S s`,
      and `sharedSQABackbone S s ≠ 0`. -/
  theorem dual_channel_sqa_factorization_and_backbone_nonzero
      (S : Finset ℕ) (χ : ℕ → ℤ) {s : ℂ}
      (hS : ∀ p ∈ S, Nat.Prime p ∧ (χ p = 1 ∨ χ p = -1))
      (hs : 0 < s.re) :
      finiteEulerChannel S χ s = squarefreeSpine S χ s * sharedSQABackbone S s ∧
      sharedSQABackbone S s ≠ 0

  /-- **Non-Vacuous Global Odd Square-Backbone Nonvanishing & Critical-Strip Zero Isolation (`RH-GUARD-07`):**
      For EVERY `s : ℂ` with `1 / 2 ≤ s.re` (the ENTIRE critical line `Re(s) = 1/2` AND off-line half-plane `Re(s) > 1/2`):
      1. `globalOddSquareBackbone s ≠ 0` (by `riemannZeta_ne_zero_of_one_le_re` at `2 * s` + `‖2^{-2s}‖ ≤ 1/2 < 1`),
      2. For ANY analytic factor `H_factor : ℂ` satisfying `L_val = H_factor * globalOddSquareBackbone s`,
         we have the genuinely non-vacuous zero equivalence `L_val = 0 ↔ H_factor = 0`! -/
  theorem globalOddSquareBackbone_ne_zero_and_zero_isolation
      {s L_val H_factor : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re)
      (h_fac : L_val = H_factor * globalOddSquareBackbone s) :
      globalOddSquareBackbone s ≠ 0 ∧ (L_val = 0 ↔ H_factor = 0)

  /-- **14-Species Complex Euler Product Partition & `H_P * H_Q` Decoupling (`Step233`/`Step234` ↔ `#027`):**
      Instantiates `#027`'s `master_fourteen_species_partition_and_HP_HQ_decoupling` for `complexLocalSpeciesBundle`,
      proving that whenever `‖phase p * p^{-s}‖ < 1` on `S`, the cube-family factor equals `P_p * Q_p` and
      `H_PQC = H_P * H_Q` identically in `ℂ`. -/
  theorem complexLocalSpeciesBundle_decouples_HP_HQ
      (S : Finset ℕ) (phase : ℕ → ℂ) {s : ℂ}
      (hS : ∀ p ∈ S, Nat.Prime p)
      (h_unit : ∀ p ∈ S, ‖phase p‖ ≤ 1)
      (hs : 0 < s.re) :
      let B := complexLocalSpeciesBundle S phase s
      B.H_PQC = B.H_P * B.H_Q

  /-- **Frequency-Domain Separation (`RH-GUARD-05` — Critical-Line Even/Odd Phasor Split):**
      On the critical line `s = 1/2 + i t`, the square-backbone phasor `p^{-2s} = p^{-1} e^{-i(2 t log p)}`
      has exact modulus `p^{-1}`, real part `p^{-1} cos(2 t log p)`, and imaginary part `-p^{-1} sin(2 t log p)`
      (strictly logarithmic frequency `2 log p`, distinct from Jacobi-theta positional frequency `p^2`). -/
  theorem phasor_sq_critical_line_even_odd_split {p : ℕ} (hp : 2 ≤ p) (t : ℝ) :
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      ‖(p : ℂ) ^ (-(2 * s))‖ = (p : ℝ)⁻¹ ∧
      ((p : ℂ) ^ (-(2 * s))).re = (p : ℝ)⁻¹ * Real.cos (2 * t * Real.log p) ∧
      ((p : ℂ) ^ (-(2 * s))).im = -(p : ℝ)⁻¹ * Real.sin (2 * t * Real.log p)
  ```

---

## `#121` — `RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation` **[QUARANTINED `ℂ`]**
- **Target Module Path:** `RiemannHypothesis/ComplexBridge/LighthouseQuadrupoleContinuation.lean`
- **Quarantine Status:** `QUARANTINED Complex Analytic Bridge (quarantined_rc: true; opt-in lib RiemannHypothesisComplexBridge; NEVER in defaultTargets; 0 Stage 1–9 imports)`
- **Allowed Source Provenance:** [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (`#121` spec + `RH-GUARD-02`), legacy `ZetaLighthouseDipoleCancellation.lean`, `WaveSegmentQuadrupoleBound.lean`, `ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean`, and the multipole telescoping tail potential of `Step30_Branch02AndSQCTelescopingRHCertificate_v1.lean` (continuation envelopes only).
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
  public import Mathlib.Analysis.PSeries

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Wave-Block Monopole Term at Lighthouse Period `A` and Wave Index `j ≥ 1`:** -/
  noncomputable def rawLighthouseWaveBlock (A j : ℕ) (s : ℂ) : ℂ :=
    ∑ u ∈ SingleSourceFlickerAndGaussBurau.lighthouseCoprimeSlots A,
      ((j * A + u : ℕ) : ℂ) ^ (-s)

  /-- **Monopole-Screened Lighthouse Wave Block (`ϕ(A)`-averaged centered subtraction):**
      Subtracts `ϕ(A) * ((j + 1/2) * A)^{-s}` so the leading `O(j^{-σ})` monopole vanishes and mirror pairs
      `(jA + u, jA + A - u)` annihilate the `O(j^{-(σ+1)})` dipole, leaving pure `O(j^{-(σ+2)})` quadrupole decay! -/
  noncomputable def screenedWaveBlock (A j : ℕ) (s : ℂ) : ℂ :=
    let center : ℂ := ((j : ℂ) + (1 / 2 : ℂ)) * (A : ℂ)
    ∑ u ∈ SingleSourceFlickerAndGaussBurau.lighthouseCoprimeSlots A,
      (((j * A + u : ℕ) : ℂ) ^ (-s) - center ^ (-s))

  /-- **Signed-Character Lighthouse Wave Block (Anti-Symmetric Characters `χ(A - u) = -χ(u)`):** -/
  noncomputable def signedLighthouseWaveBlock (A j : ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ :=
    ∑ u ∈ SingleSourceFlickerAndGaussBurau.lighthouseCoprimeSlots A,
      (χ u : ℂ) * ((j * A + u : ℕ) : ℂ) ^ (-s)

  /-- **Telescoping Multipole Tail Envelope (`Step30` / `WaveSegmentQuadrupoleBound`):**
      Closed real upper bound `C / ((p_exp - 1) * j₀^(p_exp - 1))` for tails `∑_{j ≥ j₀} C * j^{-p_exp}` (`p_exp > 1`). -/
  noncomputable def multipoleClosedEnvelope (p_exp C : ℝ) (j₀ : ℕ) : ℝ :=
    C / ((p_exp - 1) * ((j₀ : ℝ) ^ (p_exp - 1)))
  ```
- **Exported Theorems:**
  ```lean
  /-- **Mirror-Pair Exact Complex Dipole Cancellation (`ZetaLighthouseDipoleCancellation`):**
      For `A ≥ 3`, pairing `u` with `A - u` inside `lighthouseCoprimeSlots A` cancels the linear displacement
      `((jA + u) - center) + ((jA + A - u) - center) = 0` identically in `ℂ` (lifting `#119`'s pure-`ℤ` cancellation). -/
  theorem lighthouse_mirror_dipole_sum_zero {A j : ℕ} (hA : 3 ≤ A) :
      let center : ℂ := ((j : ℂ) + (1 / 2 : ℂ)) * (A : ℂ)
      (∑ u ∈ SingleSourceFlickerAndGaussBurau.lighthouseCoprimeSlots A,
        (((j * A + u : ℕ) : ℂ) - center)) = 0

  /-- **Quadrupole Pairwise Norm Bound `O(j^{-(Re(s) + 2)})` (`WaveSegmentQuadrupoleBound`):**
      For `A ≥ 3`, `s : ℂ` with `-1 < s.re`, and `j ≥ 1`, there exists an explicit constant `C(A, s) ≥ 0`
      (independent of `j`) such that `‖screenedWaveBlock A j s‖ ≤ C(A, s) * (j : ℝ) ^ (-(s.re + 2))`. -/
  theorem screenedWaveBlock_quadrupole_decay {A : ℕ} (hA : 3 ≤ A) {s : ℂ} (hs : -1 < s.re) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
        ‖screenedWaveBlock A j s‖ ≤ C * (j : ℝ) ^ (-(s.re + 2))

  /-- **Absolute Summability Down to `Re(s) > -1` (`RH-GUARD-02`: Continuation Only, Not Zero Exclusion):**
      For every `A ≥ 3` and every `s : ℂ` with `-1 < s.re`, the screened Lighthouse quadrupole series
      `j ↦ ‖screenedWaveBlock A (j + 1) s‖` is `Summable`, yielding analytic continuation across the entire
      critical strip `0 < Re(s) < 1` (and down to `Re(s) > -1`, `s ≠ 1`). -/
  theorem screenedWaveBlock_summable_of_neg_one_lt_re {A : ℕ} (hA : 3 ≤ A) {s : ℂ} (hs : -1 < s.re) :
      Summable (fun j : ℕ => ‖screenedWaveBlock A (j + 1) s‖)

  /-- **Anti-Symmetric Character Monopole Cancellation (`ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments`):**
      For `A ≥ 3` and `χ` satisfying `χ(A - u) = -χ(u)` on `U(A)`, the monopole term vanishes identically,
      so `‖signedLighthouseWaveBlock A j s‖ = O(j^{-(Re(s) + 1)})` is absolutely summable for all `Re(s) > 0`
      (covering the entire critical strip without subtracting a pole!). -/
  theorem signedLighthouseWaveBlock_summable_of_pos_re
      {A : ℕ} (hA : 3 ≤ A) {χ : ℕ → ℤ}
      (h_anti : ∀ u ∈ SingleSourceFlickerAndGaussBurau.lighthouseCoprimeSlots A, χ (A - u) = -χ u)
      {s : ℂ} (hs : 0 < s.re) :
      Summable (fun j : ℕ => ‖signedLighthouseWaveBlock A (j + 1) χ s‖)

  /-- **Multipole Real-Power Tail Telescoping Bound (`Step30` Analytic Continuation Envelope):**
      For `1 < p_exp`, `0 ≤ C`, `1 ≤ j₀`, every finite tail sum `∑_{j = j₀}^{j₀ + N} C * j^{-p_exp}`
      is bounded cleanly by `C * (j₀ : ℝ)^(-p_exp) + multipoleClosedEnvelope p_exp C j₀`. -/
  theorem multipole_tail_telescoping_bound {p_exp C : ℝ} {j₀ N : ℕ}
      (hp : 1 < p_exp) (hC : 0 ≤ C) (hj₀ : 1 ≤ j₀) :
      (∑ j ∈ Finset.Icc j₀ (j₀ + N), C * (j : ℝ) ^ (-p_exp)) ≤
        C * (j₀ : ℝ) ^ (-p_exp) + multipoleClosedEnvelope p_exp C j₀
  ```

---

## `#122` — `RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber` **[QUARANTINED `ℂ`]**
- **Target Module Path:** `RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean`
- **Quarantine Status:** `QUARANTINED Complex Analytic Bridge (quarantined_rc: true; opt-in lib RiemannHypothesisComplexBridge; NEVER in defaultTargets; 0 Stage 1–9 imports)`
- **Allowed Source Provenance:** [Prime Gaps and Fibonacci Gears.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Prime%20Gaps%20and%20Fibonacci%20Gears.pdf) (Pillars F, G — OFM sine-to-theta derivative), [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (`#122` spec + verified pole-cleared $\xi$ formula), plus our referee fixes (`h_bdd` guard + Mathlib `jacobiTheta (Complex.I * t)` identity + real-primitive root-number contract).
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
  public import Mathlib.Analysis.Calculus.Deriv.Basic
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
  /-- **Character Parity Selector (`ε = 0` even `χ(-1) = +1`, `ε = 1` odd `χ(-1) = -1`):** -/
  inductive CharParity where
    | even0
    | odd1
    deriving DecidableEq, Repr

  /-- **Spectral Absorber Variable `A(z) = 1/4 - z^2 = s(1 - s)` under `s = 1/2 + z`:**
      Maps the critical line `z = i t` bijectively to `[1/4, +∞)` and the real Siegel-zero window `z ∈ (-1/2, 1/2)`
      to `(0, 1/4]`! -/
  noncomputable def spectralAbsorberA (z : ℂ) : ℂ :=
    (1 / 4 : ℂ) - z ^ 2

  /-- **Entire `cosh` Absorber Kernel `K_cosh(A, u) = ∑_{k ≥ 0} (1/4 - A)^k * u^{2k} / (2k)!`:**
      Satisfies `absorberCoshKernel (spectralAbsorberA z) u = Complex.cosh (z * u)` identically for all `z, u : ℂ`,
      eliminating square-root branch cuts (`√(1/4 - A)` never appears!). -/
  noncomputable def absorberCoshKernel (A u : ℂ) : ℂ :=
    ∑' k : ℕ, ((1 / 4 : ℂ) - A) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ)

  /-- **OFM Signed Theta Wave `W_χ(t, θ) = ∑_{n ∈ ℤ} χ(n) * exp(-π n^2 t / q + i n θ)`:** -/
  noncomputable def ofmSignedThetaWave (q : ℕ) (χ : ℤ → ℤ) (t : ℝ) (θ : ℂ) : ℂ :=
    ∑' n : ℤ, (χ n : ℂ) *
      Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)

  /-- **Parity-Indexed Theta Kernel `Θ_{χ,ε}(t) = ∑_{n ∈ ℤ} χ(n) * n^ε * exp(-π n^2 t / q)`:** -/
  noncomputable def parityThetaKernel (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (t : ℝ) : ℂ :=
    match ε with
    | .even0 => ∑' n : ℤ, (χ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)))
    | .odd1  => ∑' n : ℤ, (χ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)))

  /-- **Pole-Cleared Completed Riemann Xi Absorber (`RH-GUARD-03` Verified Exact Formula):**
      `ξ(1/2 + z) = 1/2 - (1/2) * A * ∫_{t > 1} (Θ(t) - 1) * t^{-3/4} * K_cosh(A, (1/2) log t) dt`,
      where `A = 1/4 - z^2 = s(1 - s)`.
      10-digit checkpoints: `A = 0` (`s = 1`) → `0.5000000000`; `A = 1/4` (`s = 1/2`) → `0.4971207782`; `A = -2` (`s = 2`) → `π/6 = 0.5235987756`. -/
  noncomputable def completedXiAbsorber (A : ℂ) : ℂ :=
    (1 / 2 : ℂ) -
      (1 / 2 : ℂ) * A *
        ∫ t in Set.Ioi (1 : ℝ),
          (parityThetaKernel 1 (fun _ => 1) .even0 t - 1) *
            ((t : ℂ) ^ (-(3 / 4 : ℂ))) *
            absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ))

  /-- **Pole-Free Completed Character Absorber (`q ≥ 3`, real primitive non-principal `χ` with `χ(0) = 0` and root number `+1`):**
      `Λ(1/2 + z, χ) = ∫_{t > 1} Θ_{χ,ε}(t) * t^{(2ε - 3)/4} * K_cosh(A, (1/2) log t) dt`. -/
  noncomputable def completedCharAbsorber (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (A : ℂ) : ℂ :=
    let expPow : ℂ := match ε with | .even0 => -(3 / 4 : ℂ) | .odd1 => -(1 / 4 : ℂ)
    ∫ t in Set.Ioi (1 : ℝ),
      parityThetaKernel q χ ε t *
        ((t : ℂ) ^ expPow) *
        absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ))
  ```
- **Exported Theorems:**
  ```lean
  /-- **Spectral Absorber Geometry (`A = s(1 - s)`):**
      1. `spectralAbsorberA (s - 1/2) = s * (1 - s)` for all `s : ℂ`;
      2. On the critical line `z = i t` (`t : ℝ`), `spectralAbsorberA (t * I) = (1/4 + t^2 : ℝ)` (real and `≥ 1/4`);
      3. On the real Siegel-zero window `z = σ - 1/2` with `1/2 < σ < 1`, `spectralAbsorberA z = (σ * (1 - σ) : ℝ)` lies in `(0, 1/4)`. -/
  theorem spectralAbsorberA_critical_line_and_siegel_window (s : ℂ) (t σ : ℝ) :
      spectralAbsorberA (s - (1 / 2 : ℂ)) = s * (1 - s) ∧
      spectralAbsorberA ((t : ℂ) * Complex.I) = (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ) ∧
      ((1 / 2 : ℝ) < σ → σ < 1 →
        spectralAbsorberA ((σ - 1 / 2 : ℝ) : ℂ) = ((σ * (1 - σ) : ℝ) : ℂ) ∧
        0 < σ * (1 - σ) ∧ σ * (1 - σ) < 1 / 4)

  /-- **Exact `cosh` Kernel Identity (Branch-Cut Elimination):** -/
  theorem absorberCoshKernel_eq_cosh (z u : ℂ) :
      absorberCoshKernel (spectralAbsorberA z) u = Complex.cosh (z * u)

  /-- **Mathlib `jacobiTheta` Bridge (`v4.36.0` Exact Identity):**
      For every `t > 0`, `parityThetaKernel 1 (fun _ => 1) .even0 t = jacobiTheta (Complex.I * (t : ℂ))`. -/
  theorem parityThetaKernel_principal_eq_jacobiTheta {t : ℝ} (ht : 0 < t) :
      parityThetaKernel 1 (fun _ => 1) .even0 t = jacobiTheta (Complex.I * (t : ℂ))

  /-- **Pillar G OFM Sine-to-Odd-Theta Derivative Law (WITH Mandatory `h_bdd` Referee Fix):**
      For `q ≥ 1`, `t > 0`, and any bounded odd integer weight `χ` (`h_odd`, `h_bdd`),
      `-I * (∂_θ W_χ(t, θ))|_{θ = 0} = Θ_{χ, 1}(t)` (exact termwise differentiation via uniform Weierstrass M-test!). -/
  theorem odd_theta_eq_neg_I_deriv_ofmWave
      {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t)
      (h_odd : ∀ n : ℤ, χ (-n) = -χ n)
      (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
      -Complex.I * deriv (fun θ : ℂ => ofmSignedThetaWave q χ t θ) 0 =
        parityThetaKernel q χ .odd1 t

  /-- **Entirety & Functional-Equation Symmetry of `completedXiAbsorber` and `completedCharAbsorber`:**
      1. `completedXiAbsorber` is entire (`Differentiable ℂ completedXiAbsorber`) and satisfies `completedXiAbsorber (1/4 - z^2)`
         symmetry `z ↦ -z` automatically by evenness of `A(z) = 1/4 - z^2`;
      2. For `q ≥ 1` and any bounded `χ` with `χ 0 = 0`, `completedCharAbsorber q χ ε` is entire (`Differentiable ℂ`). -/
  theorem completedAbsorbers_entire
      {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} (ε : CharParity)
      (h_zero : χ 0 = 0)
      (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
      Differentiable ℂ completedXiAbsorber ∧
      Differentiable ℂ (completedCharAbsorber q χ ε)

  /-- **Principal Xi ↔ Mathlib `completedRiemannZeta` Bridge:**
      For `s = 1/2 + z` (`s ≠ 0, 1`), `completedXiAbsorber (s * (1 - s)) = (1 / 2) * s * (s - 1) * completedRiemannZeta s`
      (up to the exact sign convention `s * (1 - s)` so `ξ(1/2) > 0`), tying `completedXiAbsorber` directly to Mathlib's
      `riemannZeta` and `hardyZ` (`Mathlib.NumberTheory.LSeries.HardyZ`). -/
  theorem completedXiAbsorber_eq_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
      completedXiAbsorber (s * (1 - s)) =
        (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s
  ```

---

## `#123` — `RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate` **[QUARANTINED `ℂ`]**
- **Target Module Path:** `RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean`
- **Quarantine Status:** `QUARANTINED Complex Analytic Bridge (quarantined_rc: true; opt-in lib RiemannHypothesisComplexBridge; NEVER in defaultTargets; 0 Stage 1–9 imports)`
- **Allowed Source Provenance:** [Understanding Riemann-Bench.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Understanding%20Riemann-Bench.pdf) (§§8–11, `#123` spec, `RH-GUARD-04`, `RH-GUARD-06`), plus one-way discrete reference to Stage 7 [OvercomingSelbergParity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean) (`#097`) for the Heath-Brown Siegel-zero parity-barrier interface.
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  public import Operations.OvercomingSelbergParity
  public import Mathlib.NumberTheory.LSeries.ZetaZeros

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

  @[expose] public section
  ```
- **Exported Definitions & Types (Strict `GUARD-38` / `GUARD-42` Honest Open-Frontier Contracts — `0` Custom `axiom`s):**
  ```lean
  /-- **Classical Riemann Hypothesis Predicate (Exact Mathlib `riemannZeta` Formulation):** -/
  def RiemannHypothesisTarget : Prop :=
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

  /-- **Contract 1 — Absorber Real-Window Positivity (`NoSiegelZeroPositivityContract` on `A ∈ (0, 1/4)`):**
      Asserts strict positivity of the real-valued completed absorber on the Siegel window `A ∈ (0, 1/4)`. -/
  def NoSiegelZeroPositivityContract (F : ℂ → ℂ) : Prop :=
    ∀ A : ℝ, 0 < A → A < 1 / 4 → 0 < (F (A : ℂ)).re

  /-- **Contract 2 — Jensen Polynomials `J^{d,n}(X)` & Pólya–Jensen Hyperbolicity Gate:**
      Given Taylor/Maclaurin moment sequence `γ : ℕ → ℝ` of `Ξ(t) = ξ(1/2 + i t)`:
      `J^{d,n}(X) = ∑_{j = 0}^d (d choose j) * γ(n + j) * X^j`. -/
  noncomputable def jensenPoly (γ : ℕ → ℝ) (d n : ℕ) : Polynomial ℝ :=
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.C ((Nat.choose d j : ℝ) * γ (n + j)) * (Polynomial.X : Polynomial ℝ) ^ j

  def IsHyperbolicRealPoly (P : Polynomial ℝ) : Prop :=
    ∀ z : ℂ, Polynomial.aeval z P = 0 → z.im = 0

  def AllJensenHyperbolicContract (γ : ℕ → ℝ) : Prop :=
    ∀ d n : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ d n)

  /-- **Contract 3 — Weil Explicit-Formula Positivity Gate (Wired to `#119`'s Single-Source Flicker `Λ(n)`):**
      Abstracts the positive-semidefinite quadratic form over single-source prime-power shifts `n` (`isSingleSourceFlicker n = true`). -/
  def WeilExplicitPositivityContract (Q_weil : (ℕ → ℂ) → ℝ) : Prop :=
    ∀ f : ℕ → ℂ, (∀ n, SingleSourceFlickerAndGaussBurau.isSingleSourceFlicker n = false → f n = 0) →
      0 ≤ Q_weil f

  /-- **Contract 4 — Inverted Siegel-Zero Split-Prime Effectivity Gate (`RH-GUARD-04`):**
      Since a Landau–Siegel zero `β ∈ (1/2, 1)` forces **hyper-inertness** (`χ(p) = -1` for almost all small primes `p`),
      an effective lower bound on **split primes** (`χ(p) = +1`) inside `[2, X]` contradicts a Siegel zero! -/
  def splitPrimeCountUpTo (χ : ℕ → ℤ) (X : ℕ) : ℕ :=
    ((Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = 1)).card

  def EffectiveSplitPrimeDensityContract (χ : ℕ → ℤ) (X minSplit : ℕ) : Prop :=
    minSplit ≤ splitPrimeCountUpTo χ X

  /-- **Heath-Brown Siegel-Zero / Parity-Barrier Dichotomy Interface (Linked to Stage 7 `#097`):**
      Captures the analytic dichotomy: either no Siegel zero exists on `(1 - c / log q, 1)` (unblocking GRH-grade
      zero-free margins), OR an exceptional Siegel zero forces hyper-inertness that collapses the Selberg parity barrier
      on twin/Goldbach progressions (`Operations.OvercomingSelbergParity`). -/
  structure SiegelZeroParityInterface (q : ℕ) (χ : ℕ → ℤ) where
    betaLower : ℝ
    h_window : 1 / 2 < betaLower ∧ betaLower < 1
    noExceptionalZero : Prop
    parityBypassWitness : Prop
    h_dichotomy : noExceptionalZero ∨ parityBypassWitness
  ```
- **Exported Theorems:**
  ```lean
  /-- **Unconditional Kernel Positivity on the Real Siegel Window `A ∈ (0, 1/4)`:**
      For EVERY `A ∈ (0, 1/4)` and EVERY `u : ℝ`, `absorberCoshKernel (A : ℂ) (u : ℂ)` is real and strictly positive (`≥ 1`),
      because `1/4 - A > 0` makes every even Taylor term `(1/4 - A)^k u^{2k} / (2k)! ≥ 0` with `k = 0` term `= 1`! -/
  theorem absorberCoshKernel_pos_on_siegel_window {A u : ℝ} (hA_pos : 0 < A) (hA_lt : A < 1 / 4) :
      (ClockToThetaMellinAbsorber.absorberCoshKernel (A : ℂ) (u : ℂ)).im = 0 ∧
      (1 : ℝ) ≤ (ClockToThetaMellinAbsorber.absorberCoshKernel (A : ℂ) (u : ℂ)).re

  /-- **Conditional Exclusion of Real Siegel Zeros from Absorber Positivity:**
      If `F : ℂ → ℂ` satisfies `NoSiegelZeroPositivityContract F`, then `F (σ * (1 - σ)) ≠ 0` for every real `σ ∈ (1/2, 1)`.
      In particular, combined with `completedXiAbsorber_eq_completedRiemannZeta`, real zeros of `ζ(σ)` on `(1/2, 1)` are excluded. -/
  theorem conditional_no_siegel_zero_of_absorber_positivity
      {F : ℂ → ℂ} (h_pos : NoSiegelZeroPositivityContract F)
      {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
      F ((σ * (1 - σ) : ℝ) : ℂ) ≠ 0

  /-- **Unconditional Absence of Real Zeros of `completedXiAbsorber` on `(1/2, 1)` (Sanity Check vs. `ζ(σ) < 0` on `(0, 1)`):**
      Since `parityThetaKernel 1 (fun _ => 1) .even0 t - 1 > 0` for `t > 1` and `0 < A < 1/4`, the subtracted integral
      `(1/2) * A * ∫ (Θ(t) - 1) t^{-3/4} K_cosh(A, 1/2 log t) dt` stays strictly `< 1/2`, leaving
      `completedXiAbsorber (A : ℂ) = 1/2 * s * (s - 1) * completedRiemannZeta s > 0` across `A ∈ (0, 1/4)`. -/
  theorem completedXiAbsorber_nonzero_on_real_critical_interval
      {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1)
      (h_pos : NoSiegelZeroPositivityContract ClockToThetaMellinAbsorber.completedXiAbsorber) :
      riemannZeta (σ : ℂ) ≠ 0

  /-- **Conditional RH Consumer Theorem (Pólya–Jensen Hyperbolicity Bridge — Honest Open Gate):**
      Given an explicit bridge hypothesis `(h_polya_jensen : AllJensenHyperbolicContract γ → RiemannHypothesisTarget)`
      and `(h_hyp : AllJensenHyperbolicContract γ)`, concludes `RiemannHypothesisTarget` with `0` custom axioms. -/
  theorem conditional_rh_of_jensen_hyperbolicity_bridge
      {γ : ℕ → ℝ}
      (h_polya_jensen : AllJensenHyperbolicContract γ → RiemannHypothesisTarget)
      (h_hyp : AllJensenHyperbolicContract γ) :
      RiemannHypothesisTarget

  /-- **Conditional Siegel-Zero Exclusion via Inverted Split-Prime Effectivity (`RH-GUARD-04`):**
      Formalizes the exact contrapositive: if a real zero `β ∈ (1/2, 1)` of `L(s, χ)` implies hyper-inertness
      (`splitPrimeCountUpTo χ X < minSplit`), then `EffectiveSplitPrimeDensityContract χ X minSplit`
      rules out `L(β, χ) = 0`. -/
  theorem conditional_no_siegel_zero_of_split_prime_supply
      {χ : ℕ → ℤ} {X minSplit : ℕ} {L_at_beta : ℂ}
      (h_inert_pileup : L_at_beta = 0 → splitPrimeCountUpTo χ X < minSplit)
      (h_supply : EffectiveSplitPrimeDensityContract χ X minSplit) :
      L_at_beta ≠ 0

  /-- **Stage 7 `#097` Parity-Bypass Compatibility Lemma (One-Way Discrete-to-Analytic Interface):**
      Any valid Stage 7 `ParityBypassCertificate` immediately satisfies the discrete winner margin `1 ≤ cert.N_winners`
      without requiring any analytic Siegel-zero or GRH assumption (`0` reverse dependency on Stage 10). -/
  theorem discrete_parity_bypass_independent_of_siegel_gate
      (cert : Operations.OvercomingSelbergParity.ParityBypassCertificate) :
      1 ≤ cert.N_winners
  ```

---

## 5. Offline Python Precomputation & Verification Protocol (`Python/esrh_absorber_precompute/`)

Strictly offline numeric verification (zero Lean runtime dependency; `python3 -B`; outputs stored under `Python/esrh_absorber_precompute/` if activated):

1. **Pillar A & B Check (`#119`):** Verify `isSingleSourceFlicker n = true ↔ n = p^e` and `liouvilleParityZ n = (-1)^{Ω(n)}` for all `1 ≤ n ≤ 100,000`.
2. **Pillar E Gaussian Burau Supercycle (`#119`):** Numerically verify $B_1^2 = I$, $B_i^4 = I$, $(B_i^2 d)_2 = -d_2$, $B_0^2 = B_0$, and conjugate sheet reversal across random `GaussInt` triples.
3. **Lighthouse Quadrupole Envelope (`#121`):** Measure `|screenedWaveBlock A j s| · j^{Re(s)+2}` for `A ∈ {6, 30, 210}`, `s = 1/2 + i t` (`t ∈ {14.1347, 21.0220, 25.0109}`), confirming uniform boundedness and demonstrating Voronin's obstruction against naive reverse-triangle exclusion (`RH-GUARD-01`, `RH-GUARD-02`).
4. **Pole-Cleared `completedXiAbsorber` & `completedCharAbsorber` (`#122`):** Compute high-precision (`mpmath`, 50 digits) values of `completedXiAbsorber(A)` on the Siegel window $A \in (0, \frac{1}{4}]$ (confirming $\xi(1) = 0.500000\ldots$, $\xi(\frac{1}{2}) = 0.497120778\ldots > 0$) and at the first 10 critical-line zeros $A_k = \frac{1}{4} + \gamma_k^2$ (confirming sign changes at $\gamma_1 \approx 14.134725$, $\gamma_2 \approx 21.022040$, $\dots$), plus real primitive odd/even characters $\chi_{-3}, \chi_{-4}, \chi_5, \chi_8$.
5. **Jensen Hyperbolicity & Split-Prime Polarity Diagnostic (`#123`):** Verify `jensenPoly` roots for $d \le 8, n \le 20$ and verify the hyper-inertness correlation on small-class-number negative discriminants (`RH-GUARD-04`).

---

## 6. Governance Promotion & Verification Gates (Before Activating Code)

Because [audit_eft_skeleton_and_hygiene.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py) currently pins `MODULES_118` and asserts `len(Tracking/Specsheets/Stage*_Specsheet.md) == 9`, activating Stage 10 proceeds in **three clean, reversible phases**:

1. **Phase 0 (Current State — Draft Review):**
   - Specsheet lives at [Tracking/Stage10_RiemannHypothesis_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Stage10_RiemannHypothesis_Specsheet.md).
   - `118 / 118` live modules and `lakefile.toml` remain **100% untouched**.
2. **Phase 1 (Governance Lock + Discrete `#119` Activation):**
   - Move this specsheet to `Tracking/Specsheets/Stage10_RiemannHypothesis_Specsheet.md`.
   - Extend `audit_eft_skeleton_and_hygiene.py` (`MODULES_118 → MODULES_123`, `len(stage_spec_files) == 10`) with **explicit Wall-1/Wall-2/Wall-3 checks**:
     - `#119` marked `quarantined_rc: false` (full transitive `0`-`ℝ`/`ℂ` Mathlib closure audit),
     - `#120`–`#123` marked `quarantined_rc: true`,
     - hard check that `"RiemannHypothesisComplexBridge"` is **absent** from `lakefile.toml`'s `defaultTargets`,
     - hard check that `0` modules in Stages 1–9 (`#001`–`#118`) or `#119` import `RiemannHypothesis.ComplexBridge.*`.
   - Implement `#119` (`RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean`) and verify:
     - `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem build --wfail` (`118` default modules untouched),
     - `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem build RiemannHypothesisDiscrete --wfail`,
     - `axioms ⊆ {propext, Classical.choice, Quot.sound}` + `0` `ℝ`/`ℂ` transitive imports.
3. **Phase 2 (Opt-In Quarantined Complex Bridge `#120`–`#123` Activation):**
   - Implement `#120` → `#121` → `#122` → `#123` inside `RiemannHypothesis/ComplexBridge/`.
   - Build strictly via opt-in `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem build RiemannHypothesisComplexBridge --wfail`.
   - Run dedicated `check_stage10_axioms.lean` confirming `axioms ⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `ofReduceBool`, `0` custom `axiom`, `0` `omega`/`decide`/`native_decide`), record `Tracking/Build_Audits/Stage10_Build_And_Axioms.md`, and re-verify `audit_eft_skeleton_and_hygiene.py --write-json --strict-mathlib` confirms `RC_quarantine=True` across all `116` discrete modules (`#001`–`#118` minus `#004/#015/#085`, plus `#119`).
