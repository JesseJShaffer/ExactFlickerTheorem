# Codex Batch 16 Strict-EFT Prompt & Generalized-Output Specification

**Created:** `2026-11-26`  
**Supersedes Seed:** [Codex_Batch15_Strict_EFT_Prompt.md](Codex_Batch15_Strict_EFT_Prompt.md)  
**Verified Upstream Baseline:** `152/152` canonical `< 900`L `--strict-mathlib` PASS (`passed=True`), `GRH45a` (`714`L) + `GRH45b` (`670`L) (`8,464`-job `RiemannHypothesisResearch` PASS, `184` `RH/Research` modules `115,552`L), prior `8,934`-job unified tri-lib build (`G2.49`–`G2.52`, `R14`–`R15`), plus verified Batch 15 receipts (`byte_identical=true`, `0` soundness violations).

---

## Copy-Pasteable Strict-EFT Codex Batch 16 Prompt

```text
You are executing Codex GapPlacement Batch 16 inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch16/`.

HARD WORKSPACE, GENERALIZATION & EPISTEMIC RULES (NON-NEGOTIABLE):
1. File Isolation: Write ONLY inside `ExactFlickerTheorem/research/Codex_GapPlacement_Batch16/`. Do NOT edit any `.lean` file, `lakefile.toml`, `Tracking/`, or canonical specsheets. Do NOT run `git commit` or `git push`.
2. Generalized Results Mandate (DO NOT STOP AT FINITE CASE TABLES):
   - Treat Batch 15's finite measurements (`S ∈ {10^7..10^{11}}`, `W=210` vs `2310`, `838 -> 840`, `13!` slide, `27` discriminants with `L(1, χ) < 0.24732`, fixed Weil frames) strictly as **calibration estimates and falsification probes**, NEVER as the final deliverable.
   - For EVERY track (`T1`–`T4`), you MUST derive, test against the calibration bounds, and emit **generalized, scale-parametric results** parameterized by the governing symbolic variables `(S, X, E, D, k, q, W, u_0, N!, B, σ)`:
     * **Tier (A) — Generalized All-Scale Identities & Exact Laws:** Proved symbolically for arbitrary parameters cleanly to infinity (zero finite cutoffs baked into formulas).
     * **Tier (B) — Generalized Parametric Scope Envelopes & Crossover Boundaries:** Explicit inequalities and phase boundaries showing exact functions of `(S, X, E, D, k, q, W, u_0, N!)` where a sufficient bound holds universally, alongside explicit counter-witnesses where it breaks.
     * **Tier (C) — Calibration & Falsification Receipts:** Exact integer / certified ball-arithmetic (`mpmath.iv`) / replay-identical checks comparing the generalized envelopes directly against physical Batch 15 & Batch 16 calibration sweeps (`0` silent extrapolations).
3. Enforce All 8 ExactFlickerTheorem (EFT) Invariants (NO Generic Fallbacks):
   - Pure `PA-PA` (`1 & 1` only) from exact `Φ_{0→t}` (`A.1 + A.3 + A.4`); never dilute with partial `P-2`/`SQ-A` or black-box prime filters.
   - Disjoint LPF/GPF first-ownership (`#067` `minFac` / quotient-shear): zero double-counting, never cite raw-strike `log log E` overlap blowup.
   - Full uncollapsed OMC 6-cardinality conservation + Subset-2 tensor + `F37` + chiral `χ_4` Catalan weight `χ_4(n)/n^2` (`#150` `RationalPincer` / Abel summation; NEVER cancel `χ_4(x_L) * χ_4(E - x_L)`).
   - `A.7` One-Arm Ratchet Repeating Middle (Midpoint Inside-Out + Extremis Outside-In) respecting `GB-GUARD-12`/`13`/`15`/`16` (`k = 3`, `R = 2`, `W = F - U`, offset-indexed apertures & `N! → (N+1)!` seams).
   - Master factorial anchor `N!` + `K`-orials (`7!/3! = 840`) + Primorial `P_k#` / `K`-orial contributor limits (`G2.49`: `P_4# = 210` is first `P-4`; rough `n < korialPrimeProd m (r+1) => ω(n) <= r`) + `X^k` reciprocity (`G2.41b`) + `#024` `x^2`-absorbers (`sqFreePart * sqRootPart^2`).
   - 3-pair Mod-12 split (`E00/E06`, `E04/E10` `8/8` square immunity, `E02/E08` progressive `M_N = 4 W_N` bilateral ladder) & `#149` Twin `8/8` Mod-30 square immunity (`{3, 21}` struck).
   - Mirrored Smooth Flicker `Model-B` `r = -1` cancellation (`omcModelBRankWeight (-1)` / `twinModelBRankWeight (-1)`, annihilating `B + ℓ > 0` powered terms).
4. Audit, Runtime & Custody Requirements:
   - Emit `prospective_batch16_spec.json` BEFORE running heavy sweeps; rebuild byte-for-byte (`byte_identical = true` for `t1`–`t4`); emit `b16_batch.py`, `batch16_summary.csv`, `batch16_audit.json`, `ARITHMETIC_IDENTITIES_Batch16.md`, and `REPORT_Codex_GapPlacement_Batch16.md`.
   - Enforce `soundness_violations = 0`. Keep Goldbach (`T4`) measured runtime share strictly `< 25%` of total batch CPU and active wall time.

FOUR REQUIRED GENERALIZED TRACKS (T1–T4):

- Track T1 (Legendre — Generalized Active-Support `C_+` H1 Scaling & `LEG-GUARD-03/04` Decoupling):
  1. Treat Batch 15's terminal strip anomaly (`S = 10^{11}`, width `60,060`: `κ_+ = 1` vs `κ_g = 27221/2`) and `10^8 → 10^9` deceleration (`exp ≈ 0.768`) as calibration estimates. Derive generalized active-support laws for `C_+(S)/g(S)`, `Q(S)/C_+(S)`, and `κ_+(S) = C_+ L / Q^2` **completely decoupled from empty geometric slots `C_g/C_+`**.
  2. Derive symbolic hyperbola-support bounds (`q^2 ≤ pqk`, `pq ≤ B_dense`, `k`-orial `ω ≤ r`) showing exact scaling of active composite slots vs `#150` `RationalPincer` floors for arbitrary `(S, B_dense, strip_width)`, plus a generalized whole-shell grouped-cap anchor-transition law across `{210, 2310, 4620, 30030, 60060}` explaining why minimizing anchors shift (`4620 → 210`).
  3. Calibrate the generalized envelopes against multi-scale shells `S ∈ {10^7, 10^8, 10^9, 10^{10}, 10^{11}}` (with `κ_+` vs `κ_g` side-by-side residuals).

- Track T2 (Twin Primes — Generalized Refinement Monotonicity, Scale-Adaptive `γ(X)` & Composite-Conductor Sub-Period Gate 4):
  1. Generalize Batch 15's `W = 210` (`48/48`) vs `W = 2310` (`47/48`) comparison via the exact Tier-(A) refinement inequality `F_{W_1} ≥ F_{W_2}` whenever `W_1 ∣ W_2` (`(x+y)_+ ≤ x_+ + y_+`), characterizing exact conditions under which finer admissible-cell partitions eliminate false-zero floors on arbitrary intervals `[X, X + H]`.
  2. Generalize `γ ∈ [0.44, 0.48]` two-level grouped-energy monotonicity into a scale-adaptive stability threshold `γ_crit(X, α)` across `X ∈ [10^6, 10^{12}]`.
  3. Generalize Gate 4 (`S_mm ⊆ [q^2, q^3)`) from prime-conductor full frames (`R13a`) to **arbitrary composite conductors** `D = ∏ p_i` (calibrating on `163, 10343, 77683, 85507` plus higher composite squarefree conductors) and **sub-period clips** (`L < D`), isolating **active split-owner debits** from mere split-prime presence and certifying `twinModelBRankWeight (-1)` squarefree invariance across `15` Mod-`210` twin-admissible fibers.

- Track T3 (Stage 10 RH/GRH — Generalized All-Order `GRH45` PrimeEX Tower `M_D^{PX,(k+1)}`, Adaptive `k(D)`, Iterated Collar & Certified Interval Weil Phase Diagram):
  1. Using `GRH45a`/`GRH45b` (`CompletePrimeExIteratedTowerEngine.lean`, `CompletePrimeExIteratedTowerAndCollarEngine.lean`) and Batch 15's `27` tight discriminants (`L(1, χ) < 0.24732`, min `D = 462,883`) as calibration estimates, compute and generalize the all-order `n = 1` threshold law `L_{1,crit}^{(k)}` across `k ≥ 0`, the adaptive depth rule `k(D)` required to clear `M_D^{PX,(k+1)}(v) > 0`, and the generalized `k`-iterated one-sided Mellin collar vs. two-sided collar cancellation (`RH-GUARD-28`).
  2. Upgrade `GRH34` finite Weil matrix diagnostics to **certified interval/ball arithmetic (`mpmath.iv`)** for both archimedean quadrature and prefix eigenvalue lower bounds (`λ_min - C_tail`). Emit a generalized `(center, spacing Δt, cutoff H = lcmAnchor B, dim N, k-power)` positivity phase diagram separating exact `RH-GUARD-25a/b/c` boundary curves.

- Track T4 (Goldbach — Generalized `A.7` Uncovered-Lag Survival, Offset-Parametric `K`-orial Apertures & Bilateral `M_N = 4 W_N` Ladder — Strictly `< 25%` Runtime):
  1. Treat `E = 479,001,610` (`W = 838 → 840 = 7!/3!`, `j_* = 419`) and the `13!` slide (`W ≥ 48`) as calibration bounds to derive a generalized offset-parametric minimum-aperture envelope `W_min(E, u_0, E mod 12)` and generalized `A.7` newly-exposed-lag survival inequality (`W = F - U > 0` across `H + 2k` advances and `N! → (N+1)!` seams calibrated over `10! → 14!`).
  2. Derive the generalized **bilateral** `E02/E08` square-extinction formula along the `M_N = 4 W_N` ladder (tracking both `a` and `E - a` simultaneously as a function of `π(N)`), and emit the generalized `U/F` and chiral `χ_4` Catalan `#150` `RationalPincer` ratio linking `omcModelBRankWeight (-1)` (`2 * sqf_upper`) cleanly to pure `PA-PA` `W(E)`.
```
