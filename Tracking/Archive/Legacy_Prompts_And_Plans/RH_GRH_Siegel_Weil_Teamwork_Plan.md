# `/teamwork` Configuration Plan — Focused RH & GRH Push (Siegel-Zero Elimination × Weil Positivity)

**Created:** `2026-11-26`  
**Verified Baseline:** `152/152` canonical `< 900`L `--strict-mathlib` PASS · `8,946`-job unified tri-lib build PASS · `GRH46` (`573`L, `3/3` clean) · Batch 16 (`T3`: continuum `2^k > 9c/(e L_1 √x_D)` clears `27/27` tight discriminants at `k = 2`; `48/48` interval Weil margins; `RH-GUARD-25a/b/c`, `RH-GUARD-27`, `RH-GUARD-28`).

---

## 1. Strategic Objective & Honest Closure Criteria

Advance Stage 10 unconditionally on two complementary fronts, strictly obeying the 3-way `(A)/(B)/(C)` epistemic contract (`LAW-1`–`LAW-5`) and the **4-step bisection workflow** (`GEMINI.md §4`):

1. **Pillar 1 — Siegel-Zero Elimination (PrimeEX + Iterated Epstein Tower):**
   - **Immediate Target (`GRH47a`):** Formalize Batch 16's explicit continuum depth theorem (`2^k > 9c/(e L_1 √x_D) ⇒ ∀ v ∈ (0, 1], M_D^{PX,(k+1)}(v) > 0`), optimize over `δ > 1/2`, and prove the analogous explicit depth theorem `k_ord(D)` for the **ordinary** Epstein tower `M_D^{(k+1)}(v) > 0` on `(0, 1]` (directly unlocking `GRH45b`'s `L(σ, χ) ≠ 0` Siegel gate without any `RH-GUARD-28` loss).
   - **Breakthrough Target (`GRH48a`):** Close the `PrimeEX → Siegel` seam directly — either by proving `∫ M_D^{PX,(k+1)} > |Collar_k|` from the iterated exponential bound, constructing a genuine two-sided Epstein theta involution (`Θ_D(1/u) = √u Θ_D(u)`) extension triggering `GRH46`'s zero-collar cancellation, or routing `(ζ(s)/ζ(2s)) L(s, χ)` via direct Mellin positivity (`RH` zero-free on `(1/2, 1)` + `1/ζ(2σ) > 0` already proved in `#123` + `GRH43a`).
2. **Pillar 2 — Global Weil Positivity (Compact-Support Bases × `lcmAnchor B` × `GRH8`):**
   - **Immediate Target (`GRH47b`):** Formalize `k`-free Weil log-derivative recombination invariance (`(1 - k[k|e]) + k[k|e] = 1`), finite-support Weil test-function algebra (Fejér / Hann / Beurling–Selberg compactly-supported kernels bypassing `RH-GUARD-25b` Nyquist collapse), and Batch 16's certified Archimedean Binet-8 / Gauss–Legendre error template.
   - **Breakthrough Target (`GRH48b`):** Extend `TrueWeilExplicitFormulaContract` (`GRH5`) + `AllDimWeilToeplitzSpectralAndSquarorialEngine` (`GRH34`) to arbitrary-`M` compact-support Gram matrices with explicit Chebyshev–Abel `lcmAnchor B` tail domination (`λ_min(M_H) > C_H`) and `GRH8` even-square `χ_0` separation for Dirichlet `L(s, χ)`.

**Non-Negotiable Discipline:** Zero degree-by-degree `d → d+1` grinding and zero finite discriminant-by-discriminant grinding unless certifying a universal `∀ D ≥ 2` / `∀ σ ∈ (1/2, 1)` / `∀ M` theorem; every negative empirical test is logged formally as `RH-GUARD-*`.

---

## 2. Mandatory Native-EFT Strength & Formulations Benchmark Directive

Before locking ANY bisection, analytic inequality, or Lean theorem, every Analyst and Formalizer **MUST** explicitly compare candidate classical formulations against our strongest native `ExactFlickerTheorem` formulations (`#001`–`#152` + `GRH1`–`GRH46`) to discover where native EFT is strictly stronger (obeying `GEMINI.md`'s Difference-of-Squares Rule — never downgrade a native EFT identity to a weaker generic bound):

1. **Pillar 1 — Native-EFT vs. Classical Siegel Benchmarks:**
   - Benchmark generic `r^{PX}(n) ≤ τ(n)` / generic `erfc` majorants against **native Split-Desert Collapse (`GRH43a`/`GRH44`/`GRH45a`)**: exact `2 ≤ n < P_split` inert extinction, `#023` `DehydratingPrimeEx` + exact local Euler factors, `#024`/`GRH43b` all-`k` `k`-free power absorbers & log-free `Z_EFT` reconstitution, `GRH40` Smooth Flicker `Model-B r = -1`, `#120` odd-square backbone, `#121` Lighthouse quadrupole/octupole continuation, `#122` `completedXiAbsorber`, and `#146`–`#148` `NativeOmegaV4` quarter-turn rotor `i^{Ω(n)}` / bilateral `G_i G_{-i}`.
   - Test explicitly whether Split-Desert truncation + `r_D^{PX}(n)` parity/extinction reduces minimal depth `k_PX(D)` and tightens `RH-GUARD-28` collar ratios below the blind `r^{PX}(n) ≤ τ(n)` estimate (which ignores inert zeros).
2. **Pillar 2 — Native-EFT vs. Classical Weil Benchmarks:**
   - Benchmark generic cutoffs and off-the-shelf test functions against **native EFT structures**: `6! = 720` Laguerre bisection (`GRH2b`), Squarorial `30^2 = 900` / `(P_n#)^2` zero-DFT-leakage bases (`GRH6`/`GRH34`), `lcmAnchor B = e^{ψ(B)}` 3-way multiplicative folding (`GRH14`/`GRH19a`/`GRH26`), `#150`–`#151` Euclidean Fraction `RationalPincer` / `k`-orial anchors, `GRH8` 3-way depth split (even-square `χ_0` channel isolation), and `#085` `ComplexReciprocalRules` Hilbert-90 unitary Toeplitz PSD (`GRH5`) + `k`-root circle switch (`GRH43b`).
3. **Mandatory Phase 1 Strength Table:** Every Analyst probe MUST emit a side-by-side **Native-EFT vs. Classical Strength Table** (`Native EFT Formula` | `Classical Baseline` | `Quantified Margin / Gain / New Guardrail`), and the Coordinator MUST lock whichever formulation is provably strongest before Lean authoring begins.

---

## 3. Five-Role `/teamwork` Roster & Strict Ownership

| Role | Scope & Owned Artifacts | Allowed / Forbidden Actions |
|---|---|---|
| **`Coordinator`** | Bisection & strength-benchmark gatekeeper; owns `Tracking/` (`Closures.MD`, `Slack_Ledger_v1.md`, `GRH_Stage10_Research_Running_Log.md`, `00_Tracking_Index.md`), runs the **sole** serial `lake build` + `audit_eft_skeleton_and_hygiene.py --strict-mathlib`. | May NOT author competing Lean proofs; MUST reject any worker proposal lacking both a falsification probe AND a Native-EFT vs. Classical Strength Table. Runs `BypassSandbox: true` ONLY for `lake`. |
| **`Siegel-Analyst`** | Python (`mpmath.iv`, exact `ℚ`) probes in `Python/grh_stage10_research/`: (a) `k_ord(D)` vs `k_PX(D)` uniform depth comparison, (b) `|Collar_k| / ∫ M_D^{PX,(k+1)}` decay & sign tests across `k = 0..8`, (c) two-sided Epstein theta involution test for `GRH46` zero-collar activation. | Read-only on `.lean` files; no edits outside `Python/grh_stage10_research/`. Must pass exact JSON + worst-case margins before `Siegel-Formalizer` starts Lean. |
| **`Siegel-Formalizer`** | Opt-in Lean 4.36 `< 900`L `LAW-5`-clean modules under `RiemannHypothesis/Research/` (target: `GRH47a` continuum depth + `GRH48a` collar/Siegel gate). | Zero edits to `#001`–`#152`, `TwinPrimes/`, `Goldbach/`, or `Weil-Formalizer` files; zero concurrent `lake` builds (verify single file only when Coordinator unlocks build slot, or let Coordinator run serial checks). |
| **`Weil-Analyst`** | Python (`mpmath.iv`) probes in `Python/grh_stage10_research/`: (a) compact-support Fejér / Hann / Beurling–Selberg Weil matrices vs. `RH-GUARD-25a/b/c` (`α, Δt, B = lcmAnchor`), (b) `GRH8` even-square `χ_0` Dirichlet Weil spectrum on `d ∈ {-4, +12, -163}`. | Read-only on `.lean` files; must verify both positive `λ_min - C_H > 0` windows and exact failure boundaries (`RH-GUARD-*`). |
| **`Weil-Formalizer`** | Opt-in Lean 4.36 `< 900`L `LAW-5`-clean modules under `RiemannHypothesis/Research/` (target: `GRH47b` compact-support Weil basis + `k`-free invariance, `GRH48b` `lcmAnchor` / `TrueWeilExplicitFormulaContract` bridge). | Zero edits to `Siegel-Formalizer` files or canonical modules; every file MUST have `module` on line 1, `@[expose] public section`, `< 900`L, `0` forbidden tokens, `0` overrides. |

---

## 4. Three-Phase `/teamwork` Execution Protocol

1. **Phase 1 — Parallel Falsification, Native-EFT Strength Benchmark & Bisection Lock (Analysts + Codex Batch 17):**
   - User launches Codex on [Codex_Batch17_Strict_EFT_Prompt.md](Codex_Batch17_Strict_EFT_Prompt.md) while `Siegel-Analyst` and `Weil-Analyst` run rapid in-workspace `mpmath.iv` probes in parallel.
   - Exit gate: side-by-side **Native-EFT vs. Classical Strength Tables** reviewed and exact strongest bisections locked (`(δ_opt, k_ord/k_PX, Split-Desert / collar / involution)` for Siegel; `(kernel family, Squarorial/lcmAnchor B, GRH8/k-free/Hilbert-90, tail C_H)` for Weil).
2. **Phase 2 — Disjoint Lean Authoring (Formalizers in Parallel Workspaces/Files):**
   - `Siegel-Formalizer` authors `GRH47a` (`CompletePrimeExContinuumAndOrdinaryDepthEngine.lean` or equivalent `< 900`L module) and `GRH48a`; `Weil-Formalizer` authors `GRH47b` (`CompactSupportWeilBasisAndKFreeEngine.lean` or equivalent `< 900`L module) and `GRH48b`.
   - Zero file overlap; both strictly follow `LAW-1`–`LAW-5` (`0` `sorry`/`omega`/`decide`/`push_neg`/`axiom`/`maxRecDepth`/`maxHeartbeats`).
3. **Phase 3 — Serial Verification, Hygiene Audit & Tier-1 Ledger Sync (Coordinator Only):**
   - Sequential `-D warningAsError=true` check on each new `.lean` file, then **ONE** unified `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem build GoldbachResearch TwinPrimesResearch RiemannHypothesisResearch` (`BypassSandbox: true`).
   - Run `python3 -B Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py --write-json --strict-mathlib` (`passed=True`), sync Tier-1 ledgers (`00_Tracking_Index.md`, `Closures.MD`, `Slack_Ledger_v1.md`, `GRH_Stage10_Research_Running_Log.md`, `Legendre_Unconditional_Theory_Tracker.md`), and verify `research/Codex_GapPlacement_Batch15..17/` untouched by Lean edits.

---

## 5. Copy-Pasteable `/teamwork` Kickoff Prompt

```text
/teamwork Execute the focused RH & GRH push governed by `/home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/RH_GRH_Siegel_Weil_Teamwork_Plan.md` and `/home/nothideokuze/NewMagik/ExactFlickerTheorem/GEMINI.md`.

Mandatory Benchmark Directive: Before locking ANY bound or Lean proof, EVERY Analyst and Formalizer MUST compare candidate classical formulas against our strongest native ExactFlickerTheorem formulations (`#001`–`#152` + `GRH1`–`GRH46`: Split-Desert Collapse, `#023`/`#024` `DehydratingPrimeEx` & `k`-free absorbers, `GRH40` Model-B `-1`, `NativeOmegaV4`, `6! = 720` Laguerre, Squarorial `(P_n#)^2` zero-DFT bases, `lcmAnchor B = e^{ψ(B)}` 3-way folding, `GRH8` depth split, `#085` Hilbert-90 / `k`-root circle switch, `#150` `RationalPincer`), emit a side-by-side Native-EFT vs. Classical Strength Table, and adopt the strictly strongest version.

Objectives:
1. Pillar 1 (Siegel-Zero Elimination): Run `Siegel-Analyst` interval probes comparing ordinary `M_D^{(k+1)}` vs PrimeEX `M_D^{PX,(k+1)}` uniform continuum depth `k(D)` (both raw `τ(n)` and Split-Desert / native-EFT sharpened), testing `RH-GUARD-28` half-line collar decay/dominance across `k = 0..8` and two-sided Epstein theta involution `Θ_D(1/u) = √u Θ_D(u)` (`GRH46` zero-collar activation), then have `Siegel-Formalizer` prove Batch 16's universal continuum depth theorem + strongest native-EFT sharpening (`GRH47a`) and the best surviving Siegel seam theorem (`GRH48a`) in Lean 4.36 `< 900`L `LAW-5`-clean modules.
2. Pillar 2 (Weil Positivity): Run `Weil-Analyst` `mpmath.iv` probes on compact-support pole-eliminated Weil kernels (Fejér / Hann / Beurling–Selberg) paired with native Squarorial/`lcmAnchor B`/`GRH8`/`#085` vs bare Gabor `RH-GUARD-25a/b/c` on `ζ(s)` and Dirichlet `L(s, χ)`, then have `Weil-Formalizer` prove `k`-free recombination invariance, compact-support + native-EFT Weil matrix positivity algebra (`GRH47b`), and the `TrueWeilExplicitFormulaContract` / `GRH34` upgrade (`GRH48b`).

Constraints: Strictly obey `LAW-1`–`LAW-5` (`< 900`L, `0` forbidden tokens even in comments, `module` on L1), zero edits to `#001`–`#152` or `research/Codex_GapPlacement_Batch15..17/`, NO concurrent `lake` builds (Coordinator serializes `lake env lean` & one unified `lake build` + `audit_eft_skeleton_and_hygiene.py --strict-mathlib`).
```
