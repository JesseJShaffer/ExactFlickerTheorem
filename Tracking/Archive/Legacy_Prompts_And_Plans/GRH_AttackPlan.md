# GRH & Stage 10 (`RiemannHypothesis/`) — Master Closure Spec Sheet & Attack Plan (`2026-11-21`)

> [!NOTE]
> **STATUS (`2026-11-21`, GIT CHECKPOINT): PRIORITY B (`GRH4` — Csordas–Norfolk–Varga 1986) & PRIORITY C (`GRH3` — General Complex Absorber + Universal Crossover Engine + 10 Certified Discriminants + Gate 4 Weld) 100% COMPLETE & VERIFIED! PAUSED FOR JESSE'S `.git` UPDATE & NEXT STAGE; PRIORITY A (`GRH2`) QUEUED FOR RESUME.**
> - **Detailed Resume & Error Log:** [GRH_Stage10_Research_Running_Log.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/GRH_Stage10_Research_Running_Log.md) (complete module census, every Lean `v4.36.0` error & fix, `Probe GRH-1..4` receipts, and exact `GRH2` + `6! = 720` bisection resume instructions).
> - **Canonical Stage 10 (`RiemannHypothesis/`, `#119`–`#123`):** Frozen and clean (`5` modules, `3,730` lines, `52` public theorems, `58/58` clean axioms, `4`-wall `LAW-4` quarantine verified: `RC_quarantine=True`, `1,704` transitive Mathlib files checked, `0` `ℝ`/`ℂ` in `#001`–`#119`, `defaultTargets` untouched).
> - **Completed & Verified (`#085` + `10` `RiemannHypothesis/Research/` Modules = `6,945` lines, ALL `< 900` lines, `0` forbidden tokens, `48/48` `#print axioms` clean):**
>   - `#085` [ComplexReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ComplexReciprocalRules.lean) (`271` lines, `9/9` clean axioms, `lake build Operations --wfail` → **PASS**).
>   - **`GRH1`** [UnitCircleLiLaguerreAndFlickerBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/UnitCircleLiLaguerreAndFlickerBridge.lean) (`655` lines, `7/7` clean axioms).
>   - **`GRH4` (Priority B / Track 3 — 4-Module Unconditional Closure, ALL `< 900` lines, `10/10` clean axioms):**
>     - [PolyaKernelAndXiMomentsBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaKernelAndXiMomentsBridge.lean) (`887` lines, `3/3` clean axioms).
>     - [PolyaChebyshevMomentEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaChebyshevMomentEngine.lean) (`312` lines, `2/2` clean axioms).
>     - [PolyaLogDeriv4Decomposition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaLogDeriv4Decomposition.lean) (`605` lines, `3/3` clean axioms).
>     - [CsordasNorfolkVargaTuranTheorem.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CsordasNorfolkVargaTuranTheorem.lean) (`896` lines, `2/2` clean axioms → **`csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic (n : ℕ)`**!).
>   - **`GRH3` (Priority C / Track 2 — 5-Module Unconditional Closure, ALL `< 900` lines, `31/31` clean axioms):**
>     - [GeneralComplexCharAbsorber.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/GeneralComplexCharAbsorber.lean) (`888` lines, `4/4` clean axioms: general complex primitive theta FE, $\|\varepsilon_\chi\|=1$, Mellin bridge, unit-disk analyticity, **full multi-character GRH $\iff$ all-primitive unit-disk non-vanishing**).
>     - [RealThetaKernelAndAntiderivFTC.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/RealThetaKernelAndAntiderivFTC.lean) (`694` lines, `8/8` clean axioms: `IsRealCharLift`, `realParityTheta`, `oddThetaAntideriv` termwise FTC, primitive real lifts, `#123` discharge wrapper).
>     - [SiegelCrossoverPositivityEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/SiegelCrossoverPositivityEngine.lean) (`694` lines, `6/6` clean axioms: Tier-A dominance, $m=2$ negative-box & gap certifiers, **universal $A$-elimination crossover box positivity engine**, **one-way Gate 4 Korial-3 weld** to `#119` & `#123`).
>     - [CertifiedSiegelFixedPointEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CertifiedSiegelFixedPointEngine.lean) (`729` lines, `11/11` clean axioms: `10^5` fixed-point binary-squaring engine, Taylor `exp` bracket, list certifiers, pure-algebraic Legendre evaluators, `CertifiedNoSiegelZero`).
>     - [CertifiedNoSiegelZeroDiscriminants.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CertifiedNoSiegelZeroDiscriminants.lean) (`585` lines, `2/2` master theorems clean: **10 fundamental discriminants unconditionally certified Siegel-zero-free** — 7 Tier-A `d = -3, -4, -7, -8, -11, +5, +8` + 3 Tier-B Heegner inert champions `d = -19, -43, -67` with formal `RH-GUARD-10` witnesses $\Theta_\chi(1) < 0$!).
>   - `lake build RiemannHypothesisResearch --wfail` → **PASS (`7,724` jobs, `0` errors, `0` warnings, `0` forbidden tokens, `48/48` clean axioms)**.
> - **All 4 Pre-Flight Python Probes Complete:** `probe_grh1`–`probe_grh4` (`RH-GUARD-08`–`RH-GUARD-10` + `Probe GRH-3` regulator-zero falsification on `resonantPhase` + `Probe GRH-4` Siegel crossover landscape). On resume for `GRH2`, add `Probe GRH-3b` testing Jesse's `6! = 720` bisection (~66% noise cancellation) on regulated Laguerre channels!

---

## 0. Scope, Provenance & Synthesis

This closure spec sheet synthesizes four converging inputs into one disciplined, falsification-first Stage 10 GRH proof architecture:

1. **Astra's Unit-Circle / Li–Laguerre / Jensen Program:** Converting the `#085` reciprocal circle $u = 1 - 1/s$ into an exact unit-disk RH/GRH detector via $A = s(1-s) = -u/(1-u)^2$, targeting coefficient growth $\limsup_{n\to\infty}|\lambda_n|^{1/n} \le 1$, linking prime-power FTDM channels via associated Laguerre polynomials $L_{n-1}^{(1)}(k\log p)$, running dual-side absorber-vs-arithmetic checks, and connecting to Pólya–Jensen polynomials.
2. **Real-Space ($\mathbb{R}$) `LAW-4` Architectural Assessment:** Enforcing zero `ℝ`/`ℂ` leakage into discrete Stages 1–9 (`#001`–`#118`), discrete Stage 10 (`#119`), and `TwinPrimesResearch`, while quarantining all smooth, Mellin, unit-disk, and complex-analytic machinery strictly inside opt-in `RiemannHypothesisComplexBridge` and `RiemannHypothesisResearch`.
3. **HideoKuze (Gemini Neon) Stage 10 Hardening & Attack Audit:** Completing `#085` Möbius/$k$-root/Hilbert-90 formalization, hardening `#123`'s `WeilExplicitPositivityContract` into `TrueWeilExplicitFormulaContract`, promoting the `7` `RiemannFlicker` and `3` `PeriodicContinuation` theorems into live modules, attacking real-line Siegel zeros on `completedCharAbsorber`, wiring `#122`'s actual $\xi$ moments into `#123`'s Pólya–Jensen Turán bridge, and generalizing `#123` to arbitrary complex primitive characters.
4. **Twin Primes Gate 4 (`R10`–`R13b`) Cross-Conjecture Synergy:** Connecting discrete inert-champion / split-prime conservation ([Gate4CharacterFTDMOriginWeld.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/Research/Gate4CharacterFTDMOriginWeld.lean), [Gate4JacobsthalCharacterConservation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/Research/Gate4JacobsthalCharacterConservation.lean), [Gate3SlackAndGate4Korial3SiegelParity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/Research/Gate3SlackAndGate4Korial3SiegelParity.lean)) one-way to `#119`'s `splitPrimeCountUpTo` and `#123`'s `SiegelZeroParityInterface`.

- **Canonical Reference Specsheet:** [Stage10_RiemannHypothesis_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage10_RiemannHypothesis_Specsheet.md) (`#119`–`#123`, `RH-GUARD-01`–`RH-GUARD-07`).
- **Completed `#085` Handoff Record:** [GRH_ComplexReciprocalRules_Handoff_Note.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/GRH_ComplexReciprocalRules_Handoff_Note.md).
- **Toolchain & Hygiene Invariants:** Lean `v4.36.0` + pinned Mathlib `v4.36.0`, `module`, explicit `public import`, `set_option autoImplicit false`, `@[expose] public section`, `< 900` lines soft / `< 1,200` hard cap, `0` `omega`/`sorry`/`admit`/`decide`/`native_decide`/`bv_decide`/custom `axiom`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`, `0` unused public `def`s.

---

## 1. Verified Ground-Truth Baseline & Immediate Hardening Receipts (`2026-11-21`)

### 1.1 Canonical Stage 10 Core (`#119`–`#123`, Frozen — Zero Edits Required)

| ID | Module | Quarantine / Lib | Lines | Public Thms | Verified Unconditional Content |
|:---|:---|:---|---:|---:|:---|
| **`#119`** | [SingleSourceFlickerAndGaussBurau.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean) | Discrete `ℕ/ℤ` (`0 ℝ/ℂ`, `RiemannHypothesisDiscrete`) | `886` | `16` | Exact prime-power support (`isSingleSourceFlicker ↔ ∃ p e, p^e`), Liouville parity, `FiveiBERSquareTiers`, `GaussInt` 4-beat Burau supercycle, pure-`ℤ` lighthouse dipole/quadrupole cancellation, Branch-02 valuation telescoping, $k$-root Liouville flip, `korial` mirror cancellation, discrete `split - inert = ∑ χ(p)` bias. |
| **`#120`** | [DualChannelSQABackbone.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/DualChannelSQABackbone.lean) | Quarantined (`RiemannHypothesisComplexBridge`) | `239` | `5` | Finite & global $\zeta = H_P \cdot \zeta(2s)$ square-backbone zero isolation on $\operatorname{Re}(s) \ge 1/2$ (`s ≠ 1/2` pole guard), critical-line $2\log p$ phasor split, `singleSourceVonMangoldtR`, `singleSourcePrimePowerEnergy`. |
| **`#121`** | [LighthouseQuadrupoleContinuation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/LighthouseQuadrupoleContinuation.lean) | Quarantined (`RiemannHypothesisComplexBridge`) | `607` | `5` | Quadrupole decay $O(j^{-(\operatorname{Re}(s)+2)})$ scaling `#119`'s `lighthouseDipoleSqSumZ`; absolute summability on $\operatorname{Re}(s) > -1$ (and $\operatorname{Re}(s) > 0$ for signed blocks); multipole telescoping envelopes. |
| **`#122`** | [ClockToThetaMellinAbsorber.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean) | Quarantined (`RiemannHypothesisComplexBridge`) | `831` | `8` | Entire pole-cleared absorber `completedXiAbsorber (s*(1-s)) = (1/2) s (s-1) completedRiemannZeta₀ s + 1/2` for all $s \in \mathbb{C}$, `completedCharAbsorber`, `absorberCoshKernel_eq_cosh`, `ofmWave_odd_eq_pure_sine`, `odd_theta_eq_neg_I_deriv_ofmWave`. |
| **`#123`** | [SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean) | Quarantined (`RiemannHypothesisComplexBridge`) | `1,167` | `18` | Unconditional `completedXiAbsorber_noSiegelZero` (`e^(-π)/(4π(1-e^(-π))) ≈ 0.003594 < 0.5`, `139.1×` safety factor) → `ζ(σ) ≠ 0` on $(1/2, 1)$; primitive real even/odd `completedCharAbsorber = N^{(s+ε)/2} Λ(s, χ)`; `jensenPoly_deg1_hyperbolic`, `jensenPoly_deg2_hyperbolic_iff_turan`; `SiegelZeroParityInterface`; `RiemannHypothesisTarget` & `GeneralizedRiemannHypothesisTarget`. |
| **Total** | **`#119`–`#123`** | **4-Wall Quarantined** | **`3,730`** | **`52`** | **`58/58` `#print axioms` clean, `0` `sorry`/`omega`/`decide`/custom `axiom`** |

### 1.2 Immediate Hardening Landed & Verified (`2026-11-21`)

| Hardening Item | Target Module / File | Verified Status & Receipt |
|:---|:---|:---|
| **`H-1`: `#085` Möbius Unit-Circle, $k$-Root Tower, Hilbert-90 & Astra Coordinate Bridge** | [ComplexReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ComplexReciprocalRules.lean) (`#085`, `271` lines, `0` new imports) | **DONE & VERIFIED:** Preserved `conj_complexGridEmbed_normSq`; added `5` defs (`mobiusUnitInversion`, `mobiusUnitInversionInv`, `mobiusUnitDiskU`, `hilbert90GridUnit`, `kRootTowerGridLift`) + `8` theorems proving `w(s)=(1-s)/s`, `u(s)=1-1/s=-w(s)`, `s(1-s)=-u/(1-u)^2`, $k$-root tower `|w-(k-1)|^2 - k^2 = (1-2kσ)/|s|^2`, Hilbert-90 collapse `(w-(k-1))/k = \bar{s}/s`, critical-strip crescent, and grid lifts. `lake build Operations --wfail` → **PASS (`4,692` jobs, `9/9` clean axioms)**. |
| **`H-2`: Opt-In `RiemannHypothesisResearch` Lake Target** | [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml) (lines `93`–`97`) | **DONE & VERIFIED:** Added opt-in `[[lean_lib]] RiemannHypothesisResearch` (`roots = ["RiemannHypothesis.Research"]`, `globs = ["RiemannHypothesis.Research.+"]`), strictly outside `defaultTargets`. |
| **`H-3`: `GRH1` Unit-Circle RH/GRH Disk Equivalence, `RiemannFlicker`, `PeriodicContinuation`, Associated Laguerre Channel Expansion & Hardened Weil Contract** | [UnitCircleLiLaguerreAndFlickerBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/UnitCircleLiLaguerreAndFlickerBridge.lean) (`655` lines `< 900`, `6` defs, `7` thms) | **DONE & VERIFIED:** `lake build RiemannHypothesisResearch --wfail` → **PASS (`7,656` jobs, `0` errors, `0` warnings, `0` forbidden tokens, `7/7` clean axioms `[propext, Classical.choice, Quot.sound]`)**. Full theorem inventory in §1.3 below. |
| **`H-4`: Handoff Hygiene & Quarantine Audit** | [GRH_ComplexReciprocalRules_Handoff_Note.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/GRH_ComplexReciprocalRules_Handoff_Note.md) + [audit_eft_skeleton_and_hygiene.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py) | **DONE & VERIFIED:** Relocated handoff note out of `TwinPrimes/Research/` into `Tracking/` and updated status. Read-only hygiene audit confirms `RC_quarantine=True (mathlib_files=1693)`, `DAG_acyclic=True`, `namespaces=True`, `specsheets=123/123`, `stubs=0`. *(Note: `#123` remains `1,167 < 1,200` hard cap, soft-cap warn only; updating `audit_eft_skeleton_and_hygiene.py`'s research-lib allowlist for `TwinPrimesResearch` & `RiemannHypothesisResearch` is deferred to a clean shared-audit sync.)* |

### 1.3 Verified `GRH1` Theorem Inventory ([UnitCircleLiLaguerreAndFlickerBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/UnitCircleLiLaguerreAndFlickerBridge.lean))

1. **`GRH1.1` (`xiUnitDiskH_origin_and_circle_ray`):** $H(0) = \tfrac{1}{2}$, $H(u(s)) = \texttt{completedXiAbsorber}(s(1-s))$ for $s \neq 0$, and on the unit circle $u = e^{i\theta} \neq 1$:
   $$A(e^{i\theta}) = -\frac{e^{i\theta}}{(1 - e^{i\theta})^2} = \frac{1}{4\sin^2(\theta/2)} \ge \frac{1}{4}.$$
2. **`GRH1.2` (`riemannHypothesisTarget_iff_unitDisk_nonzero` — Astra Step 1 for $\zeta$):** Exact equivalence
   $$\texttt{RiemannHypothesisTarget} \iff \forall u \in \mathbb{C},\ \|u\| < 1 \implies \texttt{xiUnitDiskH}(u) \neq 0.$$
3. **`GRH1.3` (`dirichlet_grh_iff_charUnitDiskH_nonzero` — Astra Step 1 for Primitive Real $\chi$):** Exact equivalence for every primitive real character $\chi$ ($N \ge 2$, $\chi^{-1} = \chi$, $\chi.\mathrm{rootNumber} = 1$, $\chi_Z$):
   $$\mathrm{GRH}(\chi) \iff \forall u \in \mathbb{C},\ \|u\| < 1 \implies \texttt{charUnitDiskH}\ N\ \chi_Z\ \varepsilon\ u \neq 0.$$
4. **`GRH1.4` (`singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge` — Promoted `RiemannFlicker`, `7`-part):** Proves `singleSourceVonMangoldtR = Λ`, prime-power staircase jumps $j(p^k) = 1/k$ ($0$ off prime powers), $\exp(L(j, s)) = \zeta(s)$, $L(w, s) = -\zeta'(s)/\zeta(s)$, $\sum_{n \le x} w(n) = \psi(x)$, and $L(\chi w, s) = -L'(s, \chi)/L(s, \chi)$ on $\operatorname{Re}(s) > 1$.
5. **`GRH1.5` (`resonantPhase_zeta_and_character_continuation` — Promoted `PeriodicContinuation`, `3`-part):** For $\Phi_p(a) = p\mathbf{1}_{a=0} - 1$: $L(\Phi_p, s) = (p^{1-s} - 1)\zeta(s)$ ($s \neq 1$), exact zero preservation $L(\Phi_p, s) = 0 \iff \zeta(s) = 0$ for $\operatorname{Re}(s) < 1$ ($p > 1$), and $L(\Phi_N \chi, s) = -L(s, \chi)$ for every $\chi \bmod N$ ($N > 1$).
6. **`GRH1.6` (`assocLaguerre1_generating_and_regulated_primePow_channel` — Astra Step 3 Exact Channel Identity):** Proves $L_0^{(1)}(x) = 1$, $L_1^{(1)}(x) = 2 - x$, the exact complex generating series on $\|u\| < 1$:
   $$\sum_{n=0}^{\infty} L_n^{(1)}(x)\, u^n = (1 - u)^{-2} \exp\!\left(-\frac{x u}{1 - u}\right),$$
   and the exact regulated single-source $(p, k)$ FTDM channel identity for every prime $p$, $k \ge 1$, $\delta \in \mathbb{R}$, $\|u\| < 1$, and arbitrary channel twist $c \in \mathbb{C}$ ($c = 1$ for $\zeta$, $c = \chi(p^k)$ for GRH):
   $$-\frac{c\,\texttt{singleSourceVonMangoldtR}(p^k)}{(p^k)^{\delta + 1/(1-u)}}\cdot \frac{1}{(1-u)^2} = \sum_{n=0}^{\infty} \left(-\frac{c\log p}{(p^k)^{1+\delta}}\, L_n^{(1)}(k\log p)\right) u^n.$$
7. **`GRH1.7` (`trueWeilExplicitFormulaContract_refines_weil_and_bars_unlinked_energy` — HideoKuze Audit #1 / `RH-GUARD-06`):** Proves `TrueWeilExplicitFormulaContract Q_weil zeroSum` strictly refines `#123`'s `WeilExplicitPositivityContract` and forces $0 \le \texttt{zeroSum}(f)$ on single-source-supported sequences, while proving that `#123`'s `singleSourcePrimePowerEnergy N_cut` CANNOT satisfy `TrueWeilExplicitFormulaContract` against any `zeroSum` taking a negative value.

---

## 2. Empirical Falsification Receipts (Probes GRH-1 & GRH-2) & New `LAW-5` Guardrails (`RH-GUARD-08`–`RH-GUARD-10`)

Before building downstream proof layers, we ran two fast pure-stdlib falsification probes (`0.41s` total runtime) that directly tested Astra's Step 4, HideoKuze's Turán suggestion, and HideoKuze's real-line Siegel attack:

### 2.1 Probe GRH-1 Receipts ([probe_grh1_li_laguerre_dual_side.py](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh1_li_laguerre_dual_side.py) → [probe_grh1_li_laguerre_dual_side.json](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh1_li_laguerre_dual_side.json))

1. **`#122 completedXiAbsorber` Reproduces Classical Keiper–Li Coefficients to `10–13` Digits:**

   | $n$ | $\lambda_n$ from `#122 completedXiAbsorber(-u/(1-u)^2)` | Keiper–Li Reference | $|\Delta|$ |
   |---:|---:|---:|---:|
   | `1` | `0.02309570896634` | `0.02309570896612` | `2.17e-13` |
   | `2` | `0.09234573523021` | `0.09234573522805` | `2.16e-12` |
   | `3` | `0.20763892056399` | `0.20763892055433` | `9.66e-12` |
   | `4` | `0.36879047952120` | `0.36879047949224` | `2.90e-11` |
   | `5` | `0.57554271452964` | `0.57554271446118` | `6.85e-11` |
   | `6` | `0.82756601242087` | `0.82756647704158` | `4.65e-07` |
   | `7` | `1.12446011782179` | — | — |
   | `8` | `1.46575567756539` | — | — |

2. **Primitive Dirichlet Characters (`χ_{-4}`, `χ_{-7}`) Match Dual-Side Immediately at `δ = 0.25, X = 50,000` (No Pole Trap):**
   - `χ_{-4}`: `n = 1`: absorber `0.116249` vs. Laguerre arithmetic `0.116396` (`|Δ| = 1.47e-04`); `n = 5`: `2.062940` vs. `2.062404` (`|Δ| = 5.37e-04`); `n = 6`: `2.888594` vs. `2.894054` (`|Δ| = 5.46e-03`).
   - `χ_{-7}`: `n = 1`: absorber `0.190018` vs. Laguerre arithmetic `0.189743` (`|Δ| = 2.75e-04`); `n = 5`: `3.264259` vs. `3.264833` (`|Δ| = 5.75e-04`); `n = 6`: `4.514344` vs. `4.503614` (`|Δ| = 1.07e-02`).
   - **Cancellation signature:** At `n = 3` on `χ_{-4}`, signed prime-power sum is `+0.0967` while raw absolute prime-power sum is `9.30` (`96×` cancellation!); on `ζ(s)` at `δ = 0.25`, dyadic-block cancellation ratio stays `0.949`–`1.000`, proving that naive dyadic grouping does NOT cancel the Laguerre oscillations.

3. **Spurious-Pole Regulator Trap Exposed on Raw `(s - 1)ζ(s)`:**
   - Setting $s = \delta + \frac{1}{1-u}$ inside $(s - 1)\zeta(s)$ introduces a **spurious interior-disk zero** at $u = -\frac{\delta}{1-\delta}$ (`u = -1/3` at `δ = 0.25`, `u = -3/17` at `δ = 0.15`), causing the completion term $\frac{d}{du}\log(s - 1)$ to explode geometrically as $\bigl(-\frac{1-\delta}{\delta}\bigr)^n$:
     - `δ = 0.25`: `comp_term` grows `3.50 → -8.79 → +27.09 → -80.89 → +243.24 → -728.54 → +2,187.77 → -6,559.85` (`(-3)^n`), creating a truncation residual of `6,561.7` at `n = 8` (`X = 50,000`)!
     - `δ = 0.15`: `comp_term` hits `-33,110.1` at `n = 6` (`(-5.67)^n`), vs. true regulated `#122` absorber value `0.8679`!
   - **Exact Fix (already proved in `GRH1.5`):** For $\zeta(s)$, replace $(s - 1)\zeta(s)$ with `ZMod.LFunction (resonantPhase p) s = (p^{1-s} - 1) ζ(s)` (`p = 2` or `3`): the $s = 1$ pole cancels cleanly with **zero spurious zeros in $\operatorname{Re}(s) > 1$** (and in the open unit disk `‖u‖ < 1` under $s = \delta + 1/(1-u)$)!

### 2.2 Probe GRH-2 Receipts ([probe_grh2_siegel_absorber_and_turan.py](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh2_siegel_absorber_and_turan.py) → [probe_grh2_siegel_absorber_and_turan.json](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh2_siegel_absorber_and_turan.json))

1. **Raw `#122` Moments Are Log-Convex, While Pólya–Jensen `γ_n = n! c_n` Are Strictly Log-Concave (`n = 0..11`):**

   | $n$ | Raw Moment Ratio $M_n M_{n+2}/M_{n+1}^2$ (`≥ 1` Log-Convex) | $B_{\cosh}$ Ratio | $c_n(\xi)$ Ratio | Pólya–Jensen Turán Ratio $\gamma_n\gamma_{n+2}/\gamma_{n+1}^2$ (`< 1` Log-Concave) |
   |---:|---:|---:|---:|---:|
   | `0` | `3.76578` | `0.62763` | `0.46518` | `0.93037` |
   | `1` | `1.77879` | `0.71151` | `0.62731` | `0.94096` |
   | `2` | `1.42501` | `0.76340` | `0.71137` | `0.94849` |
   | `5` | `1.16435` | `0.84447` | `0.82470` | `0.96214` |
   | `11` | `1.06697` | `0.90610` | `0.89957` | `0.97454` |

   Cauchy–Schwarz on `#122`'s positive integrand proves the **opposite direction** ($M_{n+1}^2 \le M_n M_{n+2}$); degree-2 Turán hyperbolicity ($\gamma_n\gamma_{n+2} \le \gamma_{n+1}^2$) requires the **upper bound**
   $$\frac{M_n M_{n+2}}{M_{n+1}^2} \le \frac{2n + 3}{2n + 1}$$
   (proved unconditionally by Csordas–Norfolk–Varga 1986 via log-concavity of the Pólya kernel $\Phi(u)$).

2. **Pointwise `Θ_χ(t) > 0` Fails on Every Inert Champion `D ≥ 19`, Yet `completedCharAbsorber` Stays Strictly Positive:**

   | Fundamental $-D$ | $\Theta_\chi(1)$ | $\Theta_+(1)/\Theta_-(1)$ | $L(1/2, \chi_{-D})$ | $\min_{\sigma\in[0.5, 0.99]} \texttt{completedCharAbsorber}$ | All Positive? |
   |---:|---:|---:|---:|---:|:---:|
   | `4` | `+0.907` | `178.50` | `0.66769` | `+0.98071` | `True` |
   | `7` | `+1.841` | `18.40` | `1.14659` | `+2.56243` | `True` |
   | `11` | `+0.776` | `1.61` | `0.99158` | `+3.11023` | `True` |
   | `19` | **`-0.961`** | `0.719` | `0.80442` | `+3.80162` | `True` |
   | `43` | **`-2.970`** | `0.640` | `0.52477` | `+4.57609` | `True` |
   | `67` | **`-4.167`** | `0.671` | `0.37293` | `+4.53528` | `True` |
   | `163` | **`-8.117`** | `0.729` | `0.06853` | `+1.62351` | `True` |
   | `419` | `+16.306` | `1.279` | `2.72613` | `+131.10776` | `True` |
   | `10343` | **`-1,032.762`** | `0.522` | `0.76557` | `+407.74896` | `True` |

   Even at the deep inert champion `D = 10,343` where $\Theta_\chi(1) = -1,032.76$, the full absorber stays strongly positive (`+407.75` at $\sigma = 1/2$, `+4,177.39` at $\sigma = 0.99$) solely because the $n = 1$ leading term $+2 e^{-\pi t/D}$ dominates the large-$t$ tail $t \gtrsim D/\pi$ where $t^{-1/4} K_{\cosh}(A, \frac{1}{2}\log t)$ carries heavier weight than the negative inert valley $t \in [1, D/(4\pi)]$.

### 2.3 New Stage 10 Anti-Mirage Guardrails (`RH-GUARD-08`–`RH-GUARD-10`)

Extending `RH-GUARD-01`–`RH-GUARD-07` from [Stage10_RiemannHypothesis_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage10_RiemannHypothesis_Specsheet.md):

| Guard ID | Falsified Trap / Mirage | Enforced Rule in `RiemannHypothesisResearch` |
|:---|:---|:---|
| **`RH-GUARD-08`** | **Spurious Interior-Disk Zero from $(s - 1)$ Regulation & Triangle-Inequality Laguerre Bounds:** Multiplying $\zeta(\delta + \frac{1}{1-u})$ by $(s - 1)$ creates a pole-induced zero at $u = -\delta/(1-\delta)$ inside the unit disk (exploding as $\bigl(-\frac{1-\delta}{\delta}\bigr)^n$), while Fejér's asymptotic $L_n^{(1)}(x) \sim \pi^{-1/2} e^{x/2} x^{-3/4} n^{1/4} \cos(\dots)$ destroys any absolute-value prime-power bound. | **ENFORCED:** On $\zeta(s)$, regulate strictly with `resonantPhase` $(p^{1-s} - 1)\zeta(s)$ (`GRH1.5`) or work directly on pole-free primitive characters $\chi \neq \chi_0$. Never attempt triangle-inequality bounds on $\sum_{p^k} |\Lambda(p^k) L_n^{(1)}(k\log p)|$. |
| **`RH-GUARD-09`** | **Conflating Raw-Moment Log-Convexity with Turán Log-Concavity:** Applying Cauchy–Schwarz to `#122`'s positive integral gives $M_{n+1}^2 \le M_n M_{n+2}$ (log-convexity), the **opposite** inequality from Turán $\gamma_n\gamma_{n+2} \le \gamma_{n+1}^2$. | **ENFORCED:** Formalize raw-moment log-convexity cleanly as its own fact, and route degree-2 Pólya–Jensen Turán strictly through the upper ratio bound $M_n M_{n+2}/M_{n+1}^2 \le (2n+3)/(2n+1)$ via Csordas–Norfolk–Varga log-concavity of $\Phi(u)$. |
| **`RH-GUARD-10`** | **Attempting Pointwise $\Theta_\chi(t) > 0$ on `completedCharAbsorber`:** Falsified for EVERY inert-champion fundamental discriminant $D \ge 19$ (`Θ_χ(1) = -1,032.76` at `D = 10,343`). | **ENFORCED:** Real-line Siegel-window positivity proofs MUST split the Mellin integral at an explicit crossover $t_0(D)$ (`∫_1^{t_0} + ∫_{t_0}^∞`), bounding the negative inert valley against the $n=1$ positive tail surplus. |

---

## 3. `LAW-4` Real-Space ($\mathbb{R}$) Boundary Policy & Multi-Conjecture Synergy

### 3.1 Why Real-Space ($\mathbb{R}$) Stays Strictly Quarantined

| Layer | Number System | Policy & Rationale |
|:---|:---|:---|
| **Stages 1–9 Backbone (`#001`–`#118`), `#119`, `TwinPrimesResearch`, `GoldbachResearch`** | Pure `ℕ / ℤ / ℚ` (`0 ℝ/ℂ` except 3 isolated legacy leaves `#015, #085, #094`) | Exact combinatorial, CRT, FTDM, Korial-3, and discrete character-conservation theorems remain 100% decidable-free, float-free, and immune to Mathlib analytic churn (`1,693`-file transitive closure verified `0 ℝ/ℂ`). |
| **`#085` (`ComplexReciprocalRules.lean`)** | Quarantined `ℝ/ℂ` Leaf | Pure algebraic Möbius / $k$-root / Hilbert-90 coordinate layer (`0` MeasureTheory/LSeries imports), consumed one-way by `RiemannHypothesisResearch`. |
| **`RiemannHypothesisComplexBridge` (`#120`–`#123`) & `RiemannHypothesisResearch` (`GRH1`–`GRH5`)** | Full `ℝ / ℂ / MeasureTheory / LSeries / JacobiTheta` | Strictly opt-in (`NEVER` in `defaultTargets`). All smooth test functions, Mellin integrals, unit-disk Taylor series, Pólya–Jensen derivatives, and explicit-formula contours live here. |

### 3.2 Cross-Conjecture Bridge: Twin Primes Gate 4 ↔ Stage 10 Siegel Gate

```mermaid
flowchart LR
    TP_G4["Twin Primes Gate 4 (R10, R11b, R13b): Pure N/Z Korial-3 & Split Conservation"]
    S10_D["Stage 10 Discrete Core (#119): Pure N/Z splitPrimeCountUpTo"]
    S10_C["Stage 10 Quarantined (#123): SiegelZeroParityInterface & Absorber Contract"]
    GRH3["RiemannHypothesisResearch (GRH3): Crossover Split t_0(D) & Certified Families"]

    TP_G4 -->|"One-way discrete import"| S10_D
    S10_D -->|"One-way quarantine crossing"| S10_C
    GRH3 -->|"Discharges NoSiegelZeroPositivityContract"| S10_C
    S10_C -.->|"Heath-Brown Dichotomy: No Siegel Zeros OR Gate 4 TP-inf"| TP_G4
```

**Strategic payoff:** Every bound proved on `completedCharAbsorber` for inert-champion discriminants $D$ (Track 2 / `GRH3`) simultaneously advances **GRH real-line zero exclusion** AND calibrates the **exact Heath-Brown dichotomy** feeding Twin Primes Gate 4 (`R13b`).

---

## 4. Master 4-Track GRH Attack Plan (`GRH2` – `GRH5`)

All four tracks live strictly inside opt-in `RiemannHypothesis/Research/` (`[[lean_lib]] RiemannHypothesisResearch`), obey `< 900` lines soft / `< 1,200` hard cap per module, and pair every Lean milestone with a pre-flight Python falsification probe.

### Track 1 (`GRH2`) — Astra Unit-Circle Li–Laguerre Growth Route *(QUEUED FOR RESUME — PRIORITY A)*
- **Target Module:** `RiemannHypothesis/Research/UnitCircleLiGrowthCriterion.lean` (`< 900` lines)
- **Pre-Flight Probes (`Probe GRH-3` DONE; `Probe GRH-3b` QUEUED ON RESUME):**
  - `Probe GRH-3` ([probe_grh3_resonant_li_and_burau_grouping.py](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh3_resonant_li_and_burau_grouping.py) → [JSON](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh3_resonant_li_and_burau_grouping.json)): **Falsification receipt:** `resonantPhase` $(p^{1-s}-1)\zeta(s)$ eliminates the real-axis $u = -\delta/(1-\delta)$ zero, **but** creates vertical complex regulator zeros at $s = 1 + 2\pi i k/\log p$ (`|u_1| = 0.996974` at `p = 2, δ = 0.25`, `0.99397` at `δ = 0`), while naive 4-prime blocks only reduce $L^1$ norm to `0.857–0.999`.
  - **`Probe GRH-3b` (Queued on Resume — Jesse's `6! = 720` Bisection Tip):** Test a simple bisection at `6! = 720` (~66% noise cancellation) on the regulated FTDM prime-power Laguerre channels (`L_{n-1}^{(1)}(k\log p)`) for $\zeta$ and primitive $\chi_{-4}, \chi_{-7}$ before formalizing `GRH2.4`.
- **Unconditional Lean Deliverables (`GRH2.1`–`GRH2.4`):**
  1. **`GRH2.1` (`xiUnitDiskH_analyticOn_unitDisk`):** Lift `#122`'s `completedAbsorbers_entire` through $u \mapsto -u/(1-u)^2$ to prove analyticity of `xiUnitDiskH` on `Metric.ball 0 1` + $H(0) = 1/2 \neq 0$ (general complex `generalCharUnitDiskH` analyticity is ALREADY proved in `GRH3a.3`!).
  2. **`GRH2.2` (`unitDisk_nonzero_iff_li_limsup_le_one` — Astra Step 2):** Using Mathlib's `FormalMultilinearSeries.radius_inv_eq_limsup` (`RadiusLiminf.lean`) + `Complex.hasSum_taylorSeries_on_ball`, prove for any analytic $H$ on `Metric.ball 0 1` with $H(0) \neq 0$ and $H'(u)/H(u) = \sum_{n\ge 1} \lambda_n u^{n-1}$:
     $$(\forall u,\ \|u\| < 1 \implies H(u) \neq 0) \iff \limsup_{n\to\infty} \|\lambda_n\|^{1/n} \le 1,$$
     instantiated directly to `RiemannHypothesisTarget` (`GRH1.2`) and **full multi-character `GeneralizedRiemannHypothesisTarget`** (`GRH3a.4`!).
  3. **`GRH2.3` (`resonantPhase_zero_locus_and_primitive_zeroFree_disk`):** Formalize the exact `RH-GUARD-08` + `Probe GRH-3` zero-locus theorem for $(p^{1-s} - 1)\zeta(s)$ vs. pole-free primitive characters $\chi \neq \chi_0$.
  4. **`GRH2.4` (`regulated_ftdm_laguerre_channel_aggregation`):** Sum `GRH1.6` over all prime powers $p^k$ via Fubini / absolute summability on $\|u\| < \frac{\delta}{1+\delta}$, isolating the finite FTDM channel sum, explicit tail remainder, and any `6! = 720` bisection identity confirmed by `Probe GRH-3b`.
- **Irreducible Open Wall:** Controlling $\limsup_{n\to\infty} |\lambda_n|^{1/n} \le 1$ as $\delta \downarrow 0$ requires proving genuine cancellation across the signed Laguerre sum $\sum_{p^k} \chi(p^k) \frac{\log p}{p^{k(1+\delta)}} L_{n-1}^{(1)}(k\log p)$ below Fejér's $O(n^{1/2})$ amplitude envelope — equivalent to RH/GRH.

### Track 2 (`GRH3`) — Real-Line Siegel-Zero Crossover Attack & General Complex Character Absorber *(100% COMPLETE & VERIFIED — 5 Modules, ALL `< 900` Lines)*
- **Verified Modules (`3,590` lines total, `31/31` clean axioms):**
  1. **`GRH3a`** [GeneralComplexCharAbsorber.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/GeneralComplexCharAbsorber.lean) (`888` lines, `4/4` clean axioms): General complex primitive theta FE, $\|\varepsilon_\chi\| = 1$, real Gauss-sum sign criterion, exact Mellin bridge for ALL primitive complex $\chi$, entireness & unit-disk analyticity, and **full multi-character `generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero`**.
  2. **`GRH3b1`** [RealThetaKernelAndAntiderivFTC.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/RealThetaKernelAndAntiderivFTC.lean) (`694` lines, `8/8` clean axioms): `IsRealCharLift`, `realParityTheta`, `oddThetaAntideriv` exact termwise FTC, geometric tail bounds, primitive real lifts (`oddPrimeQuadCharC`, `char4C`, `char8EvenC`, `char8OddC`), `#123` discharge wrapper.
  3. **`GRH3b2`** [SiegelCrossoverPositivityEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/SiegelCrossoverPositivityEngine.lean) (`694` lines, `6/6` clean axioms): Tier-A monotone dominance, $m=2$ scaled negative-box sign engine, gap lower bound, **universal $A$-elimination crossover box engine** (`RH-GUARD-10` compliant), and **one-way Gate 4 Korial-3 / inert-champion weld** (`gate4_korial3_inert_champion_to_siegelZeroParityInterface_weld`).
  4. **`GRH3c1`** [CertifiedSiegelFixedPointEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CertifiedSiegelFixedPointEngine.lean) (`729` lines, `11/11` clean axioms): `10^5` fixed-point binary-squaring arithmetic, degree-5 Taylor `exp` bracket, list certifiers, pure-algebraic Legendre evaluators, `CertifiedNoSiegelZero`.
  5. **`GRH3c2`** [CertifiedNoSiegelZeroDiscriminants.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CertifiedNoSiegelZeroDiscriminants.lean) (`585` lines, `2/2` master theorems clean): **10 fundamental discriminants unconditionally certified Siegel-zero-free** — **7 Tier-A** (`d = -3, -4, -7, -8, -11, +5, +8`) + **3 Tier-B Heegner inert champions** (`d = -19, -43, -67`) with formal `RH-GUARD-10` witnesses $\Theta_\chi(1) < 0$! *(Note: `d = -163` has only `8.4%` tail/valley margin and failed `P = 10^5` certification; deferred cleanly to optional `GRH3d` with `P = 10^6` / `m = 3` scaling.)*
- **Pre-Flight Probe (`Probe GRH-4` DONE):** [probe_grh4_siegel_crossover_landscape.py](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh4_siegel_crossover_landscape.py) → [JSON](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh4_siegel_crossover_landscape.json).
- **Irreducible Open Wall:** Eliminating Landau–Siegel zeros *uniformly* across all fundamental discriminants $D \to \infty$ (effective Siegel bound) remains open; the engine is ready to certify additional explicit discriminants cleanly on demand.

### Track 3 (`GRH4`) — Pólya–Jensen Moments & Unconditional All-$n$ Degree-2 Turán Hyperbolicity *(100% COMPLETE & VERIFIED — 4 Modules, ALL `< 900` Lines)*
- **Verified Modules (`2,700` lines total, `10/10` clean axioms):**
  1. [PolyaKernelAndXiMomentsBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaKernelAndXiMomentsBridge.lean) (`887` lines, `3/3` clean axioms): `xiPolyaJensenGamma`, Pólya kernel $\Phi_*$, evenness, positivity, exact `#122` moment bridge.
  2. [PolyaChebyshevMomentEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaChebyshevMomentEngine.lean) (`312` lines, `2/2` clean axioms): `RH-GUARD-09` raw-moment log-convexity + radial log-slope monotonicity $\implies$ all-$n$ degree-2 Turán & `#123` hyperbolicity.
  3. [PolyaLogDeriv4Decomposition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaLogDeriv4Decomposition.lean) (`605` lines, `3/3` clean axioms): Exact $C^4$ decomposition $L'''' = L_1'''' + (\log(1+R))''''$ on $u > -1/10$.
  4. [CsordasNorfolkVargaTuranTheorem.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CsordasNorfolkVargaTuranTheorem.lean) (`896` lines, `2/2` clean axioms): Unconditional $L''''(u) \le 0$ for all $u \ge 0$ $\implies$ **`∀ n : ℕ, IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 2 n)`**!
- **Irreducible Open Wall:** Higher degrees $d \ge 3$ for small shifts $n$ (Griffin–Ono–Rolen–Zagier 2019 holds asymptotically for $n \ge N(d)$ per fixed $d$, leaving all-$(d, n)$ hyperbolicity equivalent to RH).

### Track 4 (`GRH5`) — Long-Horizon Guinand–Weil Explicit Formula & Burau/FTDM Spectral Operators
- **Target Module:** `RiemannHypothesis/Research/GuinandWeilExplicitFormulaBridge.lean` (`< 900` lines)
- **Unconditional Lean Deliverables (`GRH5.1`–`GRH5.2`):**
  1. **`GRH5.1` (`smoothed_explicit_formula_primes_eq_zeros`):** Connect `GRH1.4` (`singleSourceVonMangoldtR = Λ`, `ψ(x)`) and `GRH1.6` (`assocLaguerre1`) to a smoothed Guinand–Weil explicit formula binding a concrete prime-power functional `Q_weil` to `zeroSum` — instantiating the *identity half* of `GRH1`'s `TrueWeilExplicitFormulaContract` without any placeholder energy.
  2. **`GRH5.2` (`burau_and_hilbert90_kernel_symmetry_audit`):** Test whether `#085`'s `hilbert90GridUnit` and `#119`'s `GaussInt` 4-beat Burau supercycle induce positive-definite / self-adjoint Toeplitz kernels on the explicit formula, with pre-flight Python falsification before any positivity claim.
- **Irreducible Open Wall:** Proving `0 ≤ zeroSum f` across a dense class of admissible test functions $f$ is strictly equivalent to RH/GRH.

---

## 5. Module Dependency DAG, Execution Queue & Hygiene Protocol

### 5.1 Opt-In Stage 10 Research Architecture

```mermaid
flowchart TD
    S085["#085 ComplexReciprocalRules.lean (271 lines, PASS)"]
    S119["#119 SingleSourceFlickerAndGaussBurau.lean (Discrete N/Z, 886 lines, PASS)"]
    S120_123["#120-#123 ComplexBridge (Quarantined Opt-In, 2,844 lines, PASS)"]
    TP_G4["TwinPrimes Gate 4 (R13b Gate4CharacterFTDMOriginWeld, PASS)"]

    GRH1["GRH1 UnitCircleLiLaguerreAndFlickerBridge (655 lines, PASS)"]
    GRH4["GRH4 Polya-Jensen & Csordas-Norfolk-Varga (4 modules, 2,700 lines, PASS)"]
    GRH3["GRH3 Complex Absorber + Crossover + 10 Certs + Gate 4 Weld (5 modules, 3,590 lines, PASS)"]
    GRH2["GRH2 UnitCircleLiGrowthCriterion (QUEUED ON RESUME: Astra Step 2 + 6! Bisection)"]
    GRH5["GRH5 GuinandWeilExplicitFormulaBridge (Long Horizon)"]

    S085 --> GRH1
    S119 --> S120_123
    S120_123 --> GRH1
    S120_123 --> GRH4
    GRH1 --> GRH3
    TP_G4 --> GRH3
    GRH1 --> GRH2
    GRH3 --> GRH2
    GRH2 --> GRH5
```

### 5.2 Execution Status & Resume Order (Jesse's Priority: B → C → A)

1. **COMPLETED — Immediate Hardening (`#085` + `GRH1`):** `PASS` (`--wfail`, clean axioms).
2. **COMPLETED — Priority B (`GRH4`, Track 3: Unconditional Csordas–Norfolk–Varga Degree-2 Turán):** `4` modules (`2,700` lines, all `< 900` lines, `10/10` clean axioms) → `PASS`!
3. **COMPLETED — Priority C (`GRH3`, Track 2: Complex Primitive Absorber + Universal Crossover Engine + 10 Certified Discriminants + Gate 4 Weld):** `5` modules (`3,590` lines, all `< 900` lines, `31/31` clean axioms) → `PASS`!
4. **QUEUED ON RESUME — Priority A (`GRH2`, Track 1: Unit-Circle Li Growth Criterion + `6! = 720` Bisection Probe):**
   - Run `Probe GRH-3b` testing Jesse's `6! = 720` bisection (~66% noise cancellation) on regulated Laguerre FTDM channels.
   - Formalize & verify **`GRH2`** (`UnitCircleLiGrowthCriterion.lean`) under `lake build RiemannHypothesisResearch --wfail`.
5. **Long Horizon — `GRH5` (Track 4: Guinand–Weil Explicit Formula) & Optional `GRH3d` (`d = -163` / even discriminants).**

### 5.3 Mandatory Per-Module Verification Gate & Multi-Agent Scope Boundaries

- **Every new `RiemannHypothesis/Research/*.lean` module MUST satisfy:**
  1. `< 900` lines soft cap (`< 1,200` hard cap); split cleanly if approaching `900` lines.
  2. `lake --dir /home/nothideokuze/NewMagik/ExactFlickerTheorem build RiemannHypothesisResearch --wfail` → `0` errors, `0` warnings.
  3. `#print axioms` on every public theorem `⊆ {propext, Classical.choice, Quot.sound}`; `0` `omega`, `sorry`, `admit`, `decide`, `native_decide`, `bv_decide`, or custom `axiom`; `0` unused public `def`s.
  4. **Never** add `RiemannHypothesis*` or `*Research` to `lakefile.toml` `defaultTargets`; **never** import `RiemannHypothesis/Research/*` from `#001`–`#123` or `TwinPrimes/Research/`.
- **Pending Shared-Maintenance Items (Do Not Modify Silently During Parallel Multi-Agent Work):**
  - Update [audit_eft_skeleton_and_hygiene.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py) allowlist to recognize opt-in `TwinPrimesResearch` (`TwinPrimes.Research.*`) and `RiemannHypothesisResearch` (`RiemannHypothesis.Research.*`) alongside `GoldbachResearch`.
  - Optionally split canonical `#123` (`1,167` lines `< 1,200` hard cap) below the `900`-line soft cap if `MODULES_123` ever bumps to `v1.10`.
- **Active Multi-Agent Boundary:** Keep hands strictly off `Goldbach/Research/`, `Tracking/Goldbach_*`, `Tracking/Outstanding_Hypotheses_Tracker.*`, and `research/`.
