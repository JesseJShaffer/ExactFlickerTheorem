# Codex Batch 18 Strict-EFT Prompt & Generalized-Output Specification

**Created:** `2026-11-26`  
**Supersedes Seed:** [Codex_Batch17_Strict_EFT_Prompt.md](Codex_Batch17_Strict_EFT_Prompt.md)  
**Verified Upstream Baseline:** `152/152` canonical `< 900`L `--strict-mathlib` PASS (`passed=True`), `8,954`-job unified tri-lib build PASS (`GoldbachResearch`, `TwinPrimesResearch`, `RiemannHypothesisResearch`), `GRH47a` (`680`L, `6/6` clean), `GRH48a` (`746`L, `3/3` clean), `GRH47b` (`261`L, `3/3` clean), `GRH48b` (`184`L, `3/3` clean) (`189` `RH/Research` modules `117,996`L), `G2.53` (`213`L, `3/3` clean) + `G2.54` (`177`L, `3/3` clean) (`56/56` new `LAW-5`-clean Goldbach core), `R16` (`246`L, `4/4` clean, `21` `TwinPrimes/Research`), plus verified Batch 17 receipts (`byte_identical=true`, `soundness_violations=0`, `failed_checks=[]`, T3 `90.13%` CPU / `93.04%` wall, Goldbach `1.01%` CPU / `0.80%` wall).

---

## Copy-Pasteable Strict-EFT Codex Batch 18 Prompt

```text
You are executing Codex GapPlacement Batch 18 inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch18/`.

VERIFIED UPSTREAM BASELINE (DO NOT RE-PROVE OR ALTER):
- Canonical kernel `152/152` `< 900`L `--strict-mathlib` PASS (`passed=True`); unified tri-lib `lake build GoldbachResearch TwinPrimesResearch RiemannHypothesisResearch` PASS (`8,954` jobs).
- Newly verified Stage 10 Lean 4.36 modules (`189` `RH/Research` modules, `117,996`L):
  * `GRH47a` (`CompletePrimeExContinuumDepthEngine.lean`, `680`L): universal continuum depth (`∀ v ∈ (0, 1]`) + Native-EFT Split-Desert `4^{-k}` sharpening (`9 → 1 + 9 / P_split`).
  * `GRH48a` (`OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean`, `746`L): ordinary Epstein tower exact series, `δ > 1/2` / `δ = 1` / `δ = 2` continuum positivity, and `universal_siegel_zero_finite_point_reduction_all_D` reducing `[1/2, 1)` Siegel exclusion unconditionally to `K + 1` even-index boundary checks at `v = 1`.
  * `GRH47b` (`CompactSupportWeilBasisAndKFreeEngine.lean`, `261`L) & `GRH48b` (`CompactSupportZeroTailWeilPositivityBridge.lean`, `184`L): `kFree_vonMangoldt_recombination_invariance`, exact `C_H = 0` compact-support `ppFinset H` truncation + `GRH8` 3-way split, codimension-2 pole annihilation, zero-tail `Matrix.PosDef`, `GRH5` bridge, and `30 ⊆ 210 ⊆ 720 ⊆ 900 ⊆ lcmAnchor B`.
- Batch 17 receipts (`byte_identical=true`, `soundness_violations=0`): `30/30` quadratic characters excluded on `[1/2, 1)` (`29` at `K=0`, `D=462,883` at `K=1`); monotone Tonelli collar continuation (`k_0 ≤ 4` for all 30 conductors); `1,545` positive / `39` undecided / `0` negative compact Weil spans (`H ≤ 12,252,240`, `C_H = 0`); Legendre `641,963` onset / `641,970` moment-certified `g = 5` at `S = 10^{11}`; Twin `+31` subperiod Gate 4 surplus at `q = 31, D = 1,442,491`; Goldbach `7!` retaining `≥ 2` old winners across all `72` apertures through `15!`.

PRIORITY ALLOCATION (RH & GRH PUSH — SIEGEL `v = 1` / ABEL SEAM & MULTI-DIM COMPACT WEIL):
- Allocate ≥ 65% of batch engineering & compute budget to **Track T3 (Stage 10 RH/GRH)** as the flagship centerpiece of Batch 18.
- Allocate remaining ≤ 35% cleanly to the sharp Batch 17 seams in Tracks T1, T2, and T4, while keeping Goldbach (`T4`) strictly `< 15%` of total batch CPU and active wall time.

HARD WORKSPACE, GENERALIZATION, NATIVE-EFT BENCHMARK & EPISTEMIC RULES (NON-NEGOTIABLE):
1. File Isolation: Write ONLY inside `ExactFlickerTheorem/research/Codex_GapPlacement_Batch18/`. Do NOT edit any `.lean` file, `lakefile.toml`, `Tracking/`, canonical specsheets, or `research/Codex_GapPlacement_Batch15..17/`. Do NOT run `git commit` or `git push`.
2. Mandatory Native-EFT vs. Classical Strength Benchmarking:
   - Before locking ANY analytic bound or numerical criterion, compare classical formulations side by side against our strongest native ExactFlickerTheorem formulations (`GRH47a` Split-Desert `1 + 9 / P_split` `4^{-k}`, `#023`/`#024` `DehydratingPrimeEx` & `k`-free absorbers, `GRH40` `Model-B` `-1`, `GRH8` 3-way depth split, `6! = 720` / Squarorial `(P_n#)^2` / `lcmAnchor B` horizons, `#085` Cayley / Hilbert-90, `#150` `RationalPincer`). Emit an explicit Native-EFT vs. Classical strength comparison table in `REPORT_Codex_GapPlacement_Batch18.md` and adopt the strictly stronger version wherever it wins (or honestly document the exact boundary where a classical term wins, e.g. ordinary `r_D(p^2) = 1` vs. PrimeEX `ζ(2)⁻¹` slope factor).
3. Generalized Results Mandate (USE FINITE TABLES ONLY AS ESTIMATES & FALSIFICATION PROBES):
   - Treat Batch 17's finite measurements (`30` conductors `D ≤ 485,347`, `M = 2` Weil matrices, `S ≤ 10^{11}`, `q ≤ 31`, `10! → 15!`) strictly as calibration estimates and falsification baselines, NEVER as final deliverables.
   - For EVERY track (`T3`, `T1`, `T2`, `T4`), derive, falsify against existing guardrails (`RH-GUARD-25a/b/c`, `RH-GUARD-27`, `RH-GUARD-28`, `LEG-GUARD-05`, `TP-GUARD-03/04`, `GB-GUARD-12/13/15/16`), and emit **generalized, scale-parametric theorems and envelopes** in `ARITHMETIC_IDENTITIES_Batch18.md` strictly separated into:
     * **Tier (A) — Universal All-Scale Identities & Exact Laws** (zero finite cutoffs baked in).
     * **Tier (B) — Parametric Scope Envelopes & Exact Phase/Failure Boundaries** (explicit inequalities in `(D, L_1, P_split, k, K, σ, M, w, h, Δt, H, S, W, α, q, N!, d)` plus explicit counter-witnesses where sufficient tests fail).
     * **Tier (C) — Replay-Identical Receipts** (exact integer arithmetic or outward-rounded `mpmath.iv` / MPFR interval enclosures; `0` silent extrapolations).
4. Enforce All 8 ExactFlickerTheorem Invariants:
   - Pure `PA-PA` (`1 & 1` only) from exact `Φ_{0→t}`; disjoint LPF/GPF first-ownership (`#067` `minFac`, zero double-counting); full uncollapsed OMC 6-cardinality conservation + Subset-2 tensor + `F37` + chiral `χ_4` Catalan weight `χ_4(n)/n^2` (NEVER cancel `χ_4(x_L) χ_4(E - x_L)`); `A.7` One-Arm Ratchet Repeating Middle (`W_1 = W_0 - K + J + R - B`); Master factorial `N!` + K-orials + Primorial `P_k#` contributor limits (`G2.49`); Mod-12 3-pair split (`E00/E06`, `E04/E10`, `E02/E08` exact CRT `T - 2S + J_s`) & `#149` Twin Mod-30; Mirrored Smooth Flicker `Model-B` `r = -1`.
5. Audit, Runtime & Custody Requirements:
   - Emit `prospective_batch18_spec.json` BEFORE running heavy sweeps; rebuild every track in a fresh interpreter (`byte_identical = true` for `t3, t1, t2, t4`); emit `b18_batch.py`, `batch18_summary.csv`, `batch18_audit.json`, `ARITHMETIC_IDENTITIES_Batch18.md`, and `REPORT_Codex_GapPlacement_Batch18.md`.
   - Enforce `soundness_violations = 0` and `failed_checks = []`. Keep Goldbach (`T4`) strictly `< 15%` of total batch CPU and active wall time.

FOUR REQUIRED GENERALIZED TRACKS (T3 FLAGSHIP FIRST, PLUS T1, T2, T4):

- Track T3 (FLAGSHIP ≥ 65% BUDGET — Stage 10 RH/GRH: All-`D` Siegel Boundary Seam & Multi-Dimensional Compact Pole-Killed Weil):
  1. **Siegel-Zero `v = 1` Boundary Seam, Split-Desert Collar Continuation & Abel Route (`GRH47a` + `GRH48a` + Batch 17 `T3`):**
     - `GRH48a` reduces `[1/2, 1)` Siegel exclusion for EVERY fundamental negative discriminant `-D` unconditionally to the finite even-order endpoints `M_{o, 0}(1) > 0` and `M_{o, 2j}(1) ≥ 0` (`j = 0..K`). Screen and certify the tightest small-`L(1, χ)` / large-inert-desert negative fundamental discriminants up to `D ≤ 10^7` (extending well past Batch 17's `D ≤ 485,347`, targeting at least `50` extreme small-`L_1` / large-`P_split` champions), measuring:
       (a) The exact scaling of `M_{o, 0}(1)` and `M_{o, 2j}(1)` (`j = 0..K`) and whether ANY discriminant produces `M_{o, 0}(1) ≤ 0` or `M_{o, 2}(1) ≤ 0`, plus a generalized **Tier (B) sufficient lower-bound envelope** on `M_{o, 2j}(1)` as a function of `(D, L_1, P_split)`.
       (b) Side-by-side **Native-EFT Split-Desert vs. Classical `τ(n)`** comparison for BOTH continuum depth `k_PX^{SD}(D)` vs. `k_PX^{cl}(D)` vs. `k_ord(D)` AND Batch 17's monotone Tonelli collar-continuation threshold `∫_0^∞ B_{p,k}(t) dt < 2 (1 - e^{-μ_*})` (`k_0^{SD}(D)` vs. `k_0^{cl}(D)`).
       (c) Generalized **Abel Character-Sum Certificate** (`L(σ, χ)/σ = ∫_1^∞ A(t) t^{-σ-1} dt` with period mean `h T^{-σ}/σ` minus centered-primitive IBP bound `B T^{-σ-1}`) benchmarked head-to-head against the Epstein tower on the same extreme `D ≤ 10^7` champions — AND test whether Native-EFT `DehydratingPrimeEx` / `k`-free / `Model-B (-1)` weights yield a strictly tighter real-axis lower bound on `[1/2, 1]`.
  2. **Multi-Dimensional Compact Pole-Killed Weil Positivity (`GRH47b` + `GRH48b` + Batch 17 `f = φ(·-h) - 2 cosh(h/2) φ + φ(·+h)`):**
     - First, **resolve ALL 39 undecided Batch 17 2D enclosures** (especially the `9` at `H = 12,252,240` where `C_H = 0` identically) via sharpened origin-cell / microcell interval quadrature and optimal generator scaling.
     - Second, scale the exact hyperbolic-cosine pole-annihilated compact generators (Fejér tent, Hann, Sonine `(1 - 4x^2)_+`, and one `C^2` B-spline / Beurling–Selberg-matched compact window) from `M = 2` to **multi-dimensional Gram/Toeplitz matrices `M ∈ {2, 4, 8, 16, 32}`** across EFT horizons `H ∈ {30, 210, 720, 900, 27720, 360360, 720720, 12252240}` on `ζ(s)`, `χ_{-4}`, `χ_{12}`, `D = 163`, `D = 462,883`, and top `10^7`-scale small-`L_1` discriminants.
     - Derive a generalized **Tier (A/B) spectral scaling law** for `λ_min(M_H) - C_H` (and Gershgorin / Bochner Rayleigh floors) as explicit functions of `(M, w, h, Δt, Q, H)`, verifying exact `C_H = 0` once `log H` exceeds total support `|d_max| + 2h + w`, and retaining `GRH8` / `k`-free recombination invariance diagnostics.

- Track T1 (Legendre — Whole-Shell Anchor DP Switching Law & `e - k_m` Growth Law Defeating `LEG-GUARD-05`):
  1. Derive the generalized **whole-shell anchor-switching boundary** for Batch 17's DP recurrence `V_A(j) = min_{i < j} { V_A(i) + min(m, ∑_{i < t ≤ j} r_t) G(D_{A,j}) }` across `{210, 2310, 4620, 30030, 60060}` over `S ∈ [10^7, 10^{11}]` (explaining analytically why `2310` beat `210` at `S = 10^8` while `210` beat `2310` at `S = 10^9`).
  2. Derive and falsify a parametric upper-envelope estimate for the terminal-strip onset width `W_*(S, m) = 1 + e - k_m` and test the pure-`ℕ`/`ℚ` moment pincer `g ≥ s_-^{total} - s_+^{composite}` at larger `m` and higher `S`, stating clearly where strip-only density bounds stop vs. whole-shell covering.

- Track T2 (Twin Primes — `α ≥ 0.625` Selective Parent Refinement & Larger-`q` Proper-Subperiod Gate 4 Scaling):
  1. Do NOT re-tune dead `α = 0.60` prime cutoffs (`TP-GUARD-03` settled). Instead, derive and certify the generalized scaling of Batch 17's exact selective parent-refinement credit `∑ min(P_j, N_j)` across `α ∈ {0.625, 0.65, 0.675}` (minimum parent fraction needed for strict positive surplus as `X` grows).
  2. Extend Batch 17's physical-origin proper-subperiod (`u ≡ 0 mod m, m | D`) Cauchy–Schwarz Gate 4 surplus (`+6` at `q=23`, `+31` at `q=31`) to larger `q ∈ {31, 37, 41, 43, 47}` and multi-conductor CRT portfolios (with exact shared-factor conditioning), deriving the explicit **Tier (B) scaling condition** under which the proper-subperiod surplus stays strictly positive as `q → ∞`.

- Track T4 (Goldbach — Predictive Shifted-LPF Upper Caps `∑ U_p / H` Across `7!` vs. `11!` & Full Transition Balance, Strictly `< 15%` Runtime):
  1. Extend Batch 17's `7!` (`5,040`) factorial-ratchet retention test over **`10! → 17!`** comparing shifts `d ∈ {2, 4!, 7!, 11# = 2310, 11!}` and measuring BOTH actual blocking ratio `∑_{p ∤ d} b_p / H` AND **non-oracle predictive LPF upper-cap ratios** `∑_{p ∤ d} U_p / H` (testing whether a predictive cap certifies `< 1` across factorial rungs, or whether the full transition balance `W_1 = H - B + R + J` with releases `R` and entrants `J` is strictly necessary).
  2. Keep the exact Mod-`4 W_N` CRT bilateral square-immune count `T - 2S + J_s` on `E ≡ 2 mod 6`, cubic `Model-B (-1)` `U/F` readout, and chiral `χ_4` Catalan `#150` `RationalPincer` ratio under the strict `< 15%` of total batch CPU and active wall time.
```
