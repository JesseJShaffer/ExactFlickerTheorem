# GRH & Stage 10 Research (`RiemannHypothesis/Research/`) — Detailed Running Log & Resume Handoff (`2026-11-21`)

> [!IMPORTANT]
> **CHECKPOINT STATUS (`2026-11-21`, Pre-Git Commit Pause):**
> - **Immediate Hardening (`#085` + `GRH1`):** **100% COMPLETE & VERIFIED** (`--wfail`, clean axioms).
> - **Priority B (`GRH4` — Track 3, Unconditional Csordas–Norfolk–Varga 1986 All-$n$ Degree-2 Turán / Jensen Hyperbolicity):** **100% COMPLETE & VERIFIED** (`4` modules, all `< 900` lines).
> - **Priority C (`GRH3` — Track 2, General Complex Primitive Absorber + Universal $A$-Elimination Crossover Engine + 10 Certified Fundamental Discriminants + Gate 4 Weld):** **100% COMPLETE & VERIFIED** (`5` modules, all `< 900` lines).
> - **Priority A (`GRH2` — Track 1, Unit-Circle Li Growth Criterion $\limsup \|\lambda_n\|^{1/n} \le 1$, `Probe GRH-3` Regulator-Zero Receipt, FTDM Laguerre Aggregation + Jesse's `6! = 720` Bisection Noise-Cancellation Test):** **QUEUED FOR RESUME** after Jesse's `.git` update and the upcoming new stage.
> - **Build Receipt:** `lake --dir /home/nothideokuze/NewMagik/ExactFlickerTheorem build RiemannHypothesisResearch --wfail` → **PASS (`7,724` jobs, `0` errors, `0` warnings, `0` forbidden tokens, `48/48` `#print axioms` clean `⊆ {propext, Classical.choice, Quot.sound}`)**.
> - **Quarantine Receipt:** `audit_eft_skeleton_and_hygiene.py` → **`RC_quarantine=True (mathlib_files=1704)`**, **`DAG_acyclic=True`**, **`namespaces=True`**, **`specsheets=123/123`**, **`stubs=0`**, `defaultTargets` untouched, canonical `#119`–`#123` untouched, zero edits to Codex files (`Goldbach/Research/`, `Tracking/Goldbach_*`, `Tracking/Outstanding_Hypotheses_Tracker.*`, `research/`).

---

## 1. Verified Module & Probe Census (`2026-11-21`)

### 1.1 Hardened Core Leaf (`#085`, Stage 7)

| ID | File | Lines | Pub Defs | Pub Thms | Axioms | Build Target |
|:---|:---|---:|---:|---:|:---|:---|
| **`#085`** | [ComplexReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ComplexReciprocalRules.lean) | `271` | `6` | `9` | `9/9` clean | `lake build Operations --wfail` (`PASS`) |

### 1.2 Opt-In `RiemannHypothesisResearch` Modules (`10` Modules — ALL `< 900` Lines!)

| Track / ID | File | Lines | `< 900`? | Pub Defs | Pub Thms | `#print axioms` | Core Unconditional Achievement |
|:---|:---|---:|:---:|---:|---:|---:|:---|
| **`GRH1`** | [UnitCircleLiLaguerreAndFlickerBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/UnitCircleLiLaguerreAndFlickerBridge.lean) | `655` | Yes | `6` | `7` | `7/7` clean | Unit-disk RH/real-GRH equivalence, promoted `RiemannFlicker` (`7`-part) & `PeriodicContinuation` (`3`-part), associated Laguerre $L_n^{(1)}$ FTDM channel expansion, hardened `TrueWeilExplicitFormulaContract`. |
| **`GRH4a`** | [PolyaKernelAndXiMomentsBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaKernelAndXiMomentsBridge.lean) | `887` | Yes | `7` | `3` | `3/3` clean | Pólya kernel $\Phi_*(u)$, evenness, strict positivity, exact `#122` $\leftrightarrow$ Pólya integral & $\gamma_n(\xi)$ moment/series bridge. |
| **`GRH4b`** | [PolyaChebyshevMomentEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaChebyshevMomentEngine.lean) | `312` | Yes | `0` | `2` | `2/2` clean | `RH-GUARD-09` raw-moment log-convexity + radial log-slope monotonicity $\implies$ all-$n$ degree-2 Turán & `#123` Jensen hyperbolicity. |
| **`GRH4c`** | [PolyaLogDeriv4Decomposition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/PolyaLogDeriv4Decomposition.lean) | `605` | Yes | `11` | `7` | `3/3` clean | Exact $C^4$ decomposition $L'''' = L_1'''' + (\log(1+R))''''$ on $u > -1/10$. |
| **`GRH4d`** | [CsordasNorfolkVargaTuranTheorem.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CsordasNorfolkVargaTuranTheorem.lean) | `896` | Yes | `0` | `2` | `2/2` clean | Unconditional $L''''(u) \le 0$ for all $u \ge 0$ (binary-squaring `exp` ladder + 7 monotone boxes + $x \ge 5.5$ tail) $\implies$ **`∀ n : ℕ, IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 2 n)`**! |
| **`GRH3a`** | [GeneralComplexCharAbsorber.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/GeneralComplexCharAbsorber.lean) | `888` | Yes | `3` | `4` | `4/4` clean | General complex primitive theta FE, $\|\varepsilon_\chi\| = 1$, 1-line Gauss-sum sign criterion ($\Theta_\chi(1) \neq 0 \implies \varepsilon_\chi = 1$), exact Mellin bridge for ALL primitive complex $\chi$, entireness & unit-disk analyticity, **full multi-character `GeneralizedRiemannHypothesisTarget ↔` all-primitive unit-disk non-vanishing**! |
| **`GRH3b1`** | [RealThetaKernelAndAntiderivFTC.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/RealThetaKernelAndAntiderivFTC.lean) | `694` | Yes | `7` | `8` | `8/8` clean | `IsRealCharLift`, `realParityTheta`, `oddThetaAntideriv`, primitive real lifts (`oddPrimeQuadCharC`, `char4C`, `char8EvenC`, `char8OddC`), exact termwise FTC $F' = -\Theta_{\mathrm{odd}}$, geometric tails, 1-line `#123` discharge wrapper. |
| **`GRH3b2`** | [SiegelCrossoverPositivityEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/SiegelCrossoverPositivityEngine.lean) | `694` | Yes | `0` | `6` | `6/6` clean | Tier-A monotone dominance, $m = 2$ scaled negative-box sign engine, tight gap lower bound, **universal $A$-elimination crossover box positivity engine** on $A \in (0, 1/4)$, and **one-way Gate 4 Korial-3 / inert-champion weld** to `#119` & `#123`. |
| **`GRH3c1`** | [CertifiedSiegelFixedPointEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CertifiedSiegelFixedPointEngine.lean) | `729` | Yes | `7` | `11` | `11/11` clean | Zero-`decide` `10^5` fixed-point `ℕ/ℤ` binary-squaring engine (`loPowAux`, `hiPowAux`, `sumNatLoop`, `sumIntLoop`), `Real.pi` + degree-5 Taylor `exp` bracket, list-based Tier-A / $m=2$ / gap / antiderivative certifiers, pure-algebraic Legendre evaluators (`qchar_sq`, `qchar_nonsq`, `qchar_mul`), `CertifiedNoSiegelZero` bundle. |
| **`GRH3c2`** | [CertifiedNoSiegelZeroDiscriminants.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/CertifiedNoSiegelZeroDiscriminants.lean) | `585` | Yes | `0` | `9` | `2/2` clean | **10 Fundamental Discriminants Certified Unconditionally Siegel-Zero-Free:** 7 Tier-A (`d = -3, -4, -7, -8, -11, +5, +8`) + 3 Tier-B Heegner inert champions (`d = -19, -43, -67`) with formal `RH-GUARD-10` witnesses ($\Theta_\chi(1) < 0$ on all three)! |
| **Total** | **`10` Opt-In Research Modules** | **`6,945`** | **`10/10`** | **`41`** | **`59`** | **`48/48` clean** | **`0` errors, `0` warnings (`--wfail`), `0` forbidden tokens (`omega`/`sorry`/`admit`/`decide`/`native_decide`/`bv_decide`/custom `axiom`).** |

*(Note: The `11` public theorems without explicit `#print axioms` lines are `7` trivial `Fact (Nat.Prime p) := ⟨by norm_num⟩` witnesses in `CertifiedNoSiegelZeroDiscriminants` and `4` intermediate $C^4$ decomposition helpers in `PolyaLogDeriv4Decomposition`, all transitively verified by the `48` `#print axioms`-checked theorems.)*

### 1.3 Completed Pre-Flight Python Falsification Probes (`Python/grh_stage10_research/`)

| Probe | Script & JSON Receipt | Runtime | Key Empirical Verdict |
|:---|:---|---:|:---|
| **Probe GRH-1** | [probe_grh1_li_laguerre_dual_side.py](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh1_li_laguerre_dual_side.py) → [JSON](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh1_li_laguerre_dual_side.json) | `0.2s` | `#122` absorber reproduces Keiper–Li $\lambda_1\dots\lambda_6$ to `10–13` digits; primitive $\chi_{-4}, \chi_{-7}$ match dual-side immediately; exposed `(-3)^n` spurious-pole blowup on raw `(s-1)ζ(s)` (`RH-GUARD-08`). |
| **Probe GRH-2** | [probe_grh2_siegel_absorber_and_turan.py](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh2_siegel_absorber_and_turan.py) → [JSON](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh2_siegel_absorber_and_turan.json) | `0.2s` | Exposed `RH-GUARD-09` (raw moments log-convex, Turán log-concave) and `RH-GUARD-10` ($\Theta_\chi(1) < 0$ for all inert champions $D \ge 19$, down to `-1,032.76` at $D = 10,343$, while full absorber stays `+407.75 > 0`). |
| **Probe GRH-3** | [probe_grh3_resonant_li_and_burau_grouping.py](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh3_resonant_li_and_burau_grouping.py) → [JSON](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh3_resonant_li_and_burau_grouping.json) | `0.13s` | **CRITICAL FALSIFICATION:** `resonantPhase` $(p^{1-s}-1)\zeta(s)$ eliminates the real-axis $u = -\delta/(1-\delta)$ zero, **but** introduces complex vertical-line zeros $s = 1 + 2\pi i k/\log p$ inside the unit disk (`|u_1| = 0.996974` at `p = 2, δ = 0.25`, `0.99397` at `δ = 0`; `inv_u1 = 1.003036`), AND naive 4-prime blocks only reduce $L^1$ norm to `0.857–0.999` (`0%–14%` cancellation). **Next step on resume:** test Jesse's `6! = 720` bisection (~66% noise cancellation)! |
| **Probe GRH-4** | [probe_grh4_siegel_crossover_landscape.py](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh4_siegel_crossover_landscape.py) → [JSON](file:///home/nothideokuze/NewMagik/Python/grh_stage10_research/probe_grh4_siegel_crossover_landscape.json) | `0.49s` | Mapped optimal $t_0(D)$, valley $I_-$, tail $I_+$, and ratio $I_+/|I_-|$ across odd $D \in \{3..10343\}$ and even $D \in \{5..229\}$ (`d = -19: 10.68×`, `-43: 2.45×`, `-67: 1.73×`, `-163: 1.084×`, `-10343: 1.20×`), plus verified complex $\chi_5$ FE to `7e-16`! |

---

## 2. Detailed Record of Certified Results & Key Proof Techniques

### 2.1 Track 3 (`GRH4`): Unconditional Csordas–Norfolk–Varga (1986) Degree-2 Turán Theorem
- **Main Theorem (`CsordasNorfolkVargaTuranTheorem.lean`):**
  `csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic (n : ℕ)` proves:
  1. `0 < xiPolyaJensenGamma n`,
  2. `xiPolyaJensenGamma n * xiPolyaJensenGamma (n + 2) ≤ xiPolyaJensenGamma (n + 1) ^ 2`, and
  3. `IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 2 n)` — wired directly into `#123`'s `jensenPoly_deg2_hyperbolic_iff_turan`!
- **Proof Architecture:**
  - `PolyaKernelAndXiMomentsBridge.lean`: Connects `#122`'s `completedXiAbsorber` to Pólya's kernel $\Phi_*(u) = \sum_{m=1}^\infty (2\pi^2 m^4 e^{9u} - 3\pi m^2 e^{5u}) e^{-\pi m^2 e^{4u}}$, proving evenness, strict positivity, and the exact $\gamma_n(\xi)$ moment representation.
  - `PolyaChebyshevMomentEngine.lean`: Formalizes `RH-GUARD-09` (Cauchy–Schwarz raw-moment log-convexity) AND proves that $\frac{d}{du}\bigl(\frac{\Phi_*'(u)}{\Phi_*(u)}\bigr) \le 0$ on $u \ge 0$ implies radial log-slope monotonicity $\implies$ $\gamma_n \gamma_{n+2} \le \gamma_{n+1}^2$ for all $n$.
  - `PolyaLogDeriv4Decomposition.lean`: Proves exact $C^4$ decomposition $L''''(u) = L_1''''(u) + (\log(1+R))''''(u)$ on $u > -1/10$.
  - `CsordasNorfolkVargaTuranTheorem.lean`: Closes $L''''(u) \le 0$ for all $u \ge 0$ via fast binary-squaring `exp` ladder + 7 monotone intervals covering $x \in [1, 5.5]$ + analytic tail bound on $x \ge 5.5$.

### 2.2 Track 2 (`GRH3`): Complex Character Absorber, Universal $A$-Elimination Crossover Engine & 10 Certified Discriminants
- **General Complex GRH Equivalence (`GeneralComplexCharAbsorber.lean`):**
  - `complexParityThetaKernel_feq_and_rootNumber_norm`: General complex parity theta functional equation, $\|\varepsilon_\chi\| = 1$, and 1-line real Gauss-sum sign criterion ($\chi^{-1} = \chi \land \Theta_\chi(1) \neq 0 \implies \chi.\mathrm{rootNumber} = 1$).
  - `generalCharAbsorber_eq_completedLFunction`: Exact Mellin bridge for ALL primitive complex Dirichlet characters $\chi \pmod N$ ($N \ge 2$) — strictly generalizing `#123`.
  - `generalCharAbsorber_differentiable_and_unitDisk_analytic`: Entireness + `AnalyticOnNhd` on `Metric.ball 0 1` + $H_\chi(0) \neq 0$.
  - `generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero`: **Full multi-character GRH $\iff$ unit-disk non-vanishing across all primitive characters** (via Schwarz reflection + conductor reduction).
- **Universal $A$-Elimination Crossover Engine (`RealThetaKernelAndAntiderivFTC.lean` + `SiegelCrossoverPositivityEngine.lean`):**
  - Key mathematical trick (eliminates the spectral parameter $A \in (0, 1/4)$ completely!):
    For any $t_0 \ge 1$ and $A \in (0, 1/4)$, the ratio $r_A(t) := K_{\cosh}(A, \frac{1}{2}\log t) / K_{\cosh}(A, \frac{1}{2}\log t_0)$ satisfies $0 < r_A(t) \le 1$ for $t \in [1, t_0]$ and $r_A(t) \ge 1$ for $t \ge t_0$. Therefore:
    - On negative valley $[1, t_1]$ ($\Theta \le 0$): $r_A(t) \Theta(t) \ge \Theta(t)$,
    - On crossover gap $[t_1, t_0]$ ($\Theta \ge -M_{\mathrm{gap}}$): $r_A(t) \Theta(t) \ge -M_{\mathrm{gap}}$,
    - On positive tail $[t_0, \infty)$ ($\Theta \ge 0$): $r_A(t) \Theta(t) \ge \Theta(t)$.
    Hence the SINGLE $A$-independent inequality
    $$\int_1^{t_1} \Theta_{\mathrm{odd}}(t)\,t^{-1/4}\,dt - M_{\mathrm{gap}}\cdot \frac{4}{3}(r_0^3 - r_1^3) + \int_{t_0}^\infty \Theta_{\mathrm{odd}}(t)\,t^{-1/4}\,dt > 0$$
    (with $t_1 = r_1^4, t_0 = r_0^4$) unconditionally discharges `NoSiegelZeroPositivityContract` for ALL $A \in (0, 1/4)$!
  - Box integration uses the exact termwise antiderivative `oddThetaAntideriv` ($F'(t) = -\Theta_{\mathrm{odd}}(t)$) and $t^{-1/4} \in [1/r_b, 1/r_a]$ on $[r_a^4, r_b^4]$.
  - **Cross-Conjecture Gate 4 Weld (`gate4_korial3_inert_champion_to_siegelZeroParityInterface_weld`):** One-way import of `TwinPrimes.Research.Gate4CharacterFTDMOriginWeld` linking Gate 4 `P_split` / `R13.6` inert-champion survival to `#119` `splitPrimeCountUpTo` and `#123` `SiegelZeroParityInterface`.
- **10 Certified Fundamental Discriminants (`CertifiedSiegelFixedPointEngine.lean` + `CertifiedNoSiegelZeroDiscriminants.lean`):**
  - **7 Tier-A ($t_0 = 1$, direct monotone dominance $< 1$):**
    - $d = -3$ (`0.0865`), $d = -4$ (`0.0057`), $d = -7$ (`0.0830`), $d = -8$ (`0.0005`), $d = -11$ (`0.8496`), $d = +5$ (`0.1584`), $d = +8$ (`0.0433`).
  - **3 Tier-B Heegner Inert Champions ($\Theta_\chi(1) < 0$ formally proved alongside global positivity!):**
    - $d = -19$ (`2` negative boxes + gap `[1.15^4, 1.20^4]` + `2` positive boxes; $M = 8, L = 840$, `m2 ≤ -0.072`, `dom = 0.908 < 1`, `s_lo = 0.21`),
    - $d = -43$ (`3` negative boxes + gap `[1.40^4, 1.45^4]` + `2` positive boxes; $M = 12, L = 27720$, `m2 ≤ -0.104`, `dom = 0.988 < 1`, `s_lo = 0.065`),
    - $d = -67$ (`4` negative boxes + gap `[1.57^4, 1.62^4]` + `3` positive boxes; $M = 15, L = 360360$, `m2 ≤ -0.104`, `dom = 0.989 < 1`, `s_lo = 0.056`).
  - **Why $d = -163$ Was Deferred:** Tested in Python at `P = 10^5` with `11 + 10` boxes: failed (`max_m2 = +0.247`, `tot = -1.518`) because $I_+/|I_-| = 1.0837$ leaves only `8.4%` margin. Certifying $d = -163$ later is feasible in a standalone `GRH3d` module using `P = 10^6`, finer boxes, or $m = 3$ scaling for the earliest box.

---

## 3. Complete Error, Pitfall & Lean `v4.36.0` Fix Catalogue (Lessons Learned)

Record of EVERY non-trivial bug, mathematical mirage, and Lean `v4.36.0` / Mathlib pitfall encountered during `#085` + `GRH1` + `GRH4` + `GRH3`, with the exact verified fix so we never re-hit any of them on resume:

### 3.1 Mathematical & Strategic Traps
1. **`RH-GUARD-08` (Spurious Interior-Disk Zero from $(s - 1)\zeta(s)$):** Under $s = \delta + 1/(1-u)$, $(s - 1)$ vanishes at $u = -\delta/(1-\delta)$ inside the unit disk, creating `(-(1-δ)/δ)^n` explosion (`(-3)^n` at `δ = 0.25`).
2. **`Probe GRH-3` Regulator-Zero Falsification on `resonantPhase`:** $(p^{1-s} - 1)\zeta(s)$ removes the $s = 1$ pole and has NO negative-real zero, **but** creates complex vertical-line zeros at $s = 1 + 2\pi i k/\log p$ (`|u_1| = 0.996974` at `p = 2, δ = 0.25`), so its logarithmic derivative STILL grows as `(1/|u_1|)^n` (~`1.003^n`). Always separate regulator-zero radius from true `#122` `xiUnitDiskH` / primitive-character `charUnitDiskH` (which have ZERO spurious zeros!).
3. **`RH-GUARD-09` (Raw-Moment Log-Convexity vs. Turán Log-Concavity):** Cauchy–Schwarz on `#122` gives $M_{n+1}^2 \le M_n M_{n+2}$ (opposite of Turán!). Degree-2 Turán requires the upper ratio $M_n M_{n+2}/M_{n+1}^2 \le (2n+3)/(2n+1)$ via Csordas–Norfolk–Varga log-concavity of $\Phi_*$.
4. **`RH-GUARD-10` (Pointwise $\Theta_\chi(t) > 0$ Fails on Every Inert Champion $D \ge 19$):** Must use the crossover split $t_0(D)$ + universal $A$-elimination.
5. **Naive 4-Prime Grouping Fails on Laguerre Sums (`Probe GRH-3`):** Consecutive 4-prime blocks only achieve `0.857–0.999` $L^1$ ratio (`0–14%` cancellation). **Jesse's tip to test on resume:** simple bisection at `6! = 720` (~66% noise cancellation)!

### 3.2 Lean `v4.36.0` & Mathlib Pitfalls & Proven Recipes
1. **Forbidden Tokens Even in Comments:** Avoid writing words like `decide` or `omega` even inside `--` comments so automated grep audits return `0` matches cleanly.
2. **Hard `900`-Line Soft Cap Discipline:** `CertifiedNoSiegelZeroDiscriminants.lean` initially hit `1,255` lines; splitting the fixed-point engine into `CertifiedSiegelFixedPointEngine.lean` (`729` lines) + `CertifiedNoSiegelZeroDiscriminants.lean` (`585` lines) brought ALL `10` modules cleanly under `900` lines and dramatically improved build modularity.
3. **Avoid `match ε` Inline Inside Integrals/Sums (`RealThetaKernelAndAntiderivFTC.lean`):** Inline `match ε` inside `abs`/integral terms caused `whnf` heartbeat timeouts on `norm_tsum_le_tsum_norm`. **Fix:** Factor out `private def parityWeight` and `private noncomputable def parityExpR`.
4. **Deprecated `Real.exp_nat_mul`:** Replaced with `Real.exp_natCast_mul` in Lean `v4.36.0` / Mathlib.
5. **`hasSum_int_iff_hasSum_nat_and_neg` & `integral_ofReal` & `MulChar.star_apply'` Missing/Renamed:**
   - For $\mathbb{Z} \to \mathbb{N}$ sum splitting: use explicit `intBoolNatEquiv : Bool × ℕ ≃ ℤ` + `Summable.tsum_prod` + `Fintype.sum_bool`.
   - For complex lift of real integrals: use `Complex.ofRealCLM.integral_comp_comm hintR`.
   - For $\overline{\chi(n)} = \chi^{-1}(n)$: prove directly from unit-norm values instead of `MulChar.star_apply'`.
6. **Avoid `rw [← Real.rpow_one]` / `rw [← Complex.cpow_one]`:** Use `calc` chains instead to avoid rewriting unintended subterms.
7. **Avoid `rw [← heq, pow_succ]` Inside Recursive Induction (`loPowAux_le` / `hiPowAux_ge`):** Rewrites `m + 1` inside the recursive call `loPowAux fuel a ((m + 1) / 2)`. **Fix:** Prove `have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) * e := by rw [← pow_succ, heq]` and rewrite ONLY `hpow_eq`.
8. **`Real.pi_gt_d4` / `Real.pi_lt_d4` vs `norm_num`:** `norm_num` reduces `31415 / 10000` to `6283 / 2000`, which isn't defeq to `3.1415`. **Fix:** Use `linarith [Real.pi_gt_d4]` and `linarith [Real.pi_lt_d4]`.
9. **No `le_inv_iff₀` in Mathlib:** Rewrite `x⁻¹` with `inv_eq_one_div` and use `le_div_iff₀` / `div_le_iff₀`.
10. **Never Bare `rw [mul_div_assoc]` When `-Real.pi * t / D` Is Present:** Lean matches `(-Real.pi * m) * t / D` first and corrupts the `Real.exp` argument into `-Real.pi * m * (t / D)`. **Fix:** Always use targeted `rw [show a * b / c = a * (b / c) by ring]`.
11. **Never `push_cast` Over `(((L / (i + 1)) * k : ℕ) : ℤ)`:** `push_cast` turns `L / (i + 1)` into an `Int` division `↑L / (↑i + 1)`! **Fix:** Use `simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]` (putting `Int.cast_mul` after `Nat.cast_mul`, because `Nat.cast_mul` fires on `((a * b : ℕ) : ℤ)` first!).
12. **`linarith` Refuses Beta-Redex Under `Finset.sum`:** When `tierA_monotone_dominance_positivity` leaves `(fun n => match ...) (k + 2)` under `Finset.sum`, `dsimp only` doesn't descend into the binder and `linarith` treats it as a distinct atom. **Fix:** Close directly with `exact lt_of_le_of_lt (add_le_add hfin_le htail_le) hcheck` (kernel definitional equality handles beta-reduction!).
13. **`by norm_num; exact ht.1` vs `simpa only [Nat.cast_ofNat]`:** `norm_num` evaluates `((28 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) ^ 4` all the way to `614656 / 390625`, breaking `exact ht.1` where `ht.1 : (28 / 25 : ℝ) ^ 4 ≤ t`. **Fix:** Use `simpa only [Nat.cast_ofNat] using ht.1`.
14. **`first | norm_num | linarith` Trap:** Bare `norm_num` counts as "succeeding" whenever it simplifies a subterm even if it doesn't close the goal, so `first` never tries `linarith`! **Fix:** Always write `first | (norm_num; done) | linarith`.
15. **`letI` in `Prop` Warning & `Fact` Visibility & `maxRecDepth`:**
    - `private theorem fact_prime3` cannot appear inside a public theorem signature (`letI := fact_prime3`); make `fact_prime*` public `theorem`s, and inside `by` proof blocks use `have := fact_prime3` (registers typeclass instances without triggering Lean's `letI`-in-Prop warning under `--wfail`!).
    - Pass explicit Python-computed fixed-point numerals instead of `_` before `norm_num` so `norm_num` always sees concrete numerals while `rfl` verifies `loPowAux`/`hiPowAux`/`sumNatLoop`/`sumIntLoop` in `< 1 ms`.
    - Use `set_option maxRecDepth 8192` when `rfl` evaluates `sumIntLoop` over `M = 15` (`15` calls to `hiPowAux 10` on `n^2 ≤ 225` inside a single certificate theorem).
    - Remember `lake build` needs `BypassSandbox: true` because `/home/nothideokuze/.elan` is read-only inside the standard sandbox; keep `wc`, `grep`, `python3` sandboxed.

---

## 4. Exact Resume Blueprint (When Returning After the Next Stage)

### 4.1 Immediate Next Target: Priority A (`GRH2` — Track 1: Unit-Circle Li Growth Criterion)
- **Target File:** `ExactFlickerTheorem/RiemannHypothesis/Research/UnitCircleLiGrowthCriterion.lean` (`< 900` lines; split cleanly if approaching `850`).
- **Mathlib Building Blocks Already Located & Verified Present in Pin `v4.36.0`:**
  - `FormalMultilinearSeries.radius_inv_eq_limsup` in `Mathlib/Analysis/Analytic/RadiusLiminf.lean` (exact Cauchy–Hadamard radius-of-convergence $\iff \limsup$ theorem!).
  - `Complex.hasSum_taylorSeries_on_ball` and `DifferentiableOn.hasFPowerSeriesOnBall` in `Mathlib/Analysis/Complex/TaylorSeries.lean`.
- **Pre-Flight Probe to Run FIRST on Resume (`Probe GRH-3b`):**
  - `Python/grh_stage10_research/probe_grh3b_6fact_bisection_laguerre.py`: Implement **Jesse's simple bisection at `6! = 720` (~66% noise cancellation)** on the regulated prime-power Laguerre channels (`L_{n-1}^{(1)}(k log p)` for both $\zeta$ and primitive $\chi_{-4}, \chi_{-7}$), comparing `L1` / variance cancellation against ungrouped primes and 4-prime blocks (`Probe GRH-3` baseline `0.857–0.999`).
- **Unconditional Lean Deliverables (`GRH2.1`–`GRH2.4`):**
  1. **`GRH2.1` (`xiUnitDiskH_analyticOn_unitDisk`):** Analyticity of `xiUnitDiskH` on `Metric.ball 0 1` + `xiUnitDiskH 0 = 1/2 ≠ 0` (matching `GRH3a.3` which already proved this for all general primitive complex `generalCharUnitDiskH`!).
  2. **`GRH2.2` (`unitDisk_nonzero_iff_li_limsup_le_one` — Astra Step 2):** For any analytic $H$ on `Metric.ball 0 1` with $H(0) \neq 0$ and power series $H'(u)/H(u) = \sum_{n\ge 1} \lambda_n u^{n-1}$:
     $$(\forall u,\ \|u\| < 1 \implies H(u) \neq 0) \iff \limsup_{n\to\infty} \|\lambda_n\|^{1/n} \le 1,$$
     instantiated immediately to **`RiemannHypothesisTarget`** (via `GRH1.2`) AND **full multi-character `GeneralizedRiemannHypothesisTarget`** (via `GRH3a.4`!).
  3. **`GRH2.3` (`resonantPhase_zero_locus_and_primitive_zeroFree_disk`):** Formalize the exact `RH-GUARD-08` + `Probe GRH-3` dichotomy: $(p^{1-s}-1)$ removes the $s = 1$ pole without real-axis zeros on $(-1, 0]$ while placing vertical zeros at $s = 1 + 2\pi i k/\log p$, whereas primitive $\chi \neq \chi_0$ are holomorphic on all of $\mathbb{C}$ with zero regulator artifact.
  4. **`GRH2.4` (`regulated_ftdm_laguerre_channel_aggregation`):** Sum `GRH1.6` over all prime powers $p^k$ via Fubini / absolute summability on $\|u\| < \delta/(1+\delta)$, separating finite FTDM channels + explicit tail + any `6! = 720` bisection block identity confirmed by `Probe GRH-3b`.

### 4.2 Secondary Follow-Ups (Post-`GRH2`)
- **Track 4 (`GRH5` — `GuinandWeilExplicitFormulaBridge.lean`):** Wire smoothed Guinand–Weil explicit formula into `GRH1`'s `TrueWeilExplicitFormulaContract` (identity half) + Burau/Hilbert-90 Toeplitz kernel audit.
- **Optional Track 2 Expansion (`GRH3d`):** Certify remaining Tier-A even discriminants (`+12, +13, +17, +21, +24, +29, +37, +41`) and/or `d = -163` (`P = 10^6` + finer boxes / `m = 3` scaling).

### 4.3 Non-Negotiable Hygiene & Multi-Agent Rules on Resume
- **Strict `< 900` lines soft cap (`< 1,200` hard cap)** on EVERY `.lean` file.
- **Zero forbidden tokens** (`omega`, `sorry`, `admit`, `decide`, `native_decide`, `bv_decide`, custom `axiom`), `--wfail` clean, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`, `0` unused public `def`s.
- **4-Wall `LAW-4` Quarantine:** NEVER add `RiemannHypothesis*` or `*Research` to `lakefile.toml` `defaultTargets`; NEVER edit canonical `#119`–`#123`; NEVER import `RiemannHypothesis/Research/*` from `#001`–`#123` or `TwinPrimes/Research/`.
- **Codex Multi-Agent Boundary:** Keep hands strictly off `Goldbach/Research/`, `Tracking/Goldbach_*`, `Tracking/Outstanding_Hypotheses_Tracker.*`, and `research/`.
- **Known Deferred Audit Item:** `audit_eft_skeleton_and_hygiene.py` currently flags `TwinPrimesResearch` & `RiemannHypothesisResearch` as non-canonical `[[lean_lib]]` only because its allowlist predates those two opt-in libraries (confirmed `RC_quarantine=True`, `DAG_acyclic=True`, `specsheets=123/123`). Update only during an explicit shared-audit sync.
