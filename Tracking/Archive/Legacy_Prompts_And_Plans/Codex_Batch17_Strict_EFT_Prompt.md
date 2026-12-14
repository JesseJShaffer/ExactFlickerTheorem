# Codex Batch 17 Strict-EFT Prompt & Generalized-Output Specification

**Created:** `2026-11-26`  
**Supersedes Seed:** [Codex_Batch16_Strict_EFT_Prompt.md](Codex_Batch16_Strict_EFT_Prompt.md)  
**Verified Upstream Baseline:** `152/152` canonical `< 900`L `--strict-mathlib` PASS (`passed=True`), `8,946`-job unified tri-lib build PASS (`GoldbachResearch`, `TwinPrimesResearch`, `RiemannHypothesisResearch`), `GRH46` (`573`L, `3/3` clean, `185` `RH/Research` modules `116,125`L), `G2.53` (`213`L, `3/3` clean) + `G2.54` (`177`L, `3/3` clean) (`56/56` new `LAW-5`-clean Goldbach core), `R16` (`246`L, `4/4` clean, `21` `TwinPrimes/Research`), plus verified Batch 16 receipts (`byte_identical=true`, `soundness_violations=0`, `1,229` summary rows, Goldbach `6.41%` CPU / `13.86%` active wall).

---

## Copy-Pasteable Strict-EFT Codex Batch 17 Prompt

```text
You are executing Codex GapPlacement Batch 17 inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch17/`.

PRIORITY ALLOCATION (RH/GRH PUSH — SIEGEL-ZERO ELIMINATION & WEIL POSITIVITY):
- Allocate ≥ 50% of batch engineering & compute budget to **Track T3 (Stage 10 RH/GRH — Siegel-Zero Elimination & Certified Weil Positivity)** as the flagship centerpiece of Batch 17.
- Allocate remaining budget cleanly to the three crystal-clear Batch 16 seams in Tracks T1, T2, and T4, while keeping Goldbach (`T4`) strictly `< 25%` of total batch CPU and active wall time.

HARD WORKSPACE, GENERALIZATION & EPISTEMIC RULES (NON-NEGOTIABLE):
1. File Isolation: Write ONLY inside `ExactFlickerTheorem/research/Codex_GapPlacement_Batch17/`. Do NOT edit any `.lean` file, `lakefile.toml`, `Tracking/`, or canonical specsheets. Do NOT run `git commit` or `git push`.
2. Generalized Results Mandate (DO NOT STOP AT FINITE CASE TABLES):
   - Treat Batch 16's finite measurements (`D ∈ {163, 10343, 77683, 85507, 462883}`, `27` tight Batch 15 discriminants, `48` Gabor Weil frames, fixed `60,060` strip at `S = 10^{11}` with `g = 0`, `10^6 -> 10^7` at `α = 0.60`, `10! -> 14!` at `W = 30,030`) strictly as **calibration estimates and falsification probes**, NEVER as the final deliverable.
   - For EVERY track (`T1`–`T4`), derive, falsify against the Batch 16 guardrails (`RH-GUARD-25a/b/c`, `RH-GUARD-27`, `RH-GUARD-28`, `LEG-GUARD-05`, `TP-GUARD-03/04`), and emit **generalized, scale-parametric results** parameterized by the governing symbolic variables `(S, X, E, D, k, q, W, u_0, N!, B, σ, Δt, α)`:
     * **Tier (A) — Generalized All-Scale Identities & Exact Laws:** Proved symbolically for arbitrary parameters cleanly to infinity (zero finite cutoffs baked into formulas).
     * **Tier (B) — Generalized Parametric Scope Envelopes & Crossover Boundaries:** Explicit inequalities and phase boundaries showing exact functions of `(S, X, E, D, k, q, W, u_0, N!, B, σ, Δt, α)` where a sufficient bound holds universally, alongside explicit counter-witnesses where it breaks.
     * **Tier (C) — Calibration & Falsification Receipts:** Exact integer / certified interval arithmetic (`mpmath.iv` with outward rounding) / replay-identical checks verifying every generalized theorem and envelope (`0` silent extrapolations).
3. Enforce All 8 ExactFlickerTheorem (EFT) Invariants (NO Generic Fallbacks):
   - Pure `PA-PA` (`1 & 1` only) from exact `Φ_{0→t}` (`A.1 + A.3 + A.4`); never dilute with partial `P-2`/`SQ-A` or black-box prime filters.
   - Disjoint LPF/GPF first-ownership (`#067` `minFac` / quotient-shear): zero double-counting, never cite raw-strike `log log E` overlap blowup.
   - Full uncollapsed OMC 6-cardinality conservation + Subset-2 tensor + `F37` + chiral `χ_4` Catalan weight `χ_4(n)/n^2` (`#150` `RationalPincer` / Abel summation; NEVER cancel `χ_4(x_L) * χ_4(E - x_L)`).
   - `A.7` One-Arm Ratchet Repeating Middle (Midpoint Inside-Out + Extremis Outside-In) respecting `GB-GUARD-12`/`13`/`15`/`16` (`W_new = W_old + R - B + J - K`, retained reserve `W_old - K - ∑ b_p`, `N! → (N+1)!` seams).
   - Master factorial anchor `N!` + `K`-orials (`7!/3! = 840`) + Primorial `P_k#` / `K`-orial contributor limits (`G2.49`: `P_4# = 210` is first `P-4`; rough `n < korialPrimeProd m (r+1) => ω(n) <= r`) + `X^k` reciprocity (`G2.41b`) + `#024` `x^2`-absorbers.
   - 3-pair Mod-12 split (`E00/E06`, `E04/E10` `8/8` square immunity, `E02/E08` progressive `M_N = 4 W_N` `T - 2S + J` bilateral ladder) & `#149` Twin `8/8` Mod-30 square immunity (`{3, 21}` struck).
   - Mirrored Smooth Flicker `Model-B` `r = -1` cancellation (`omcModelBRankWeight (-1)` / `twinModelBRankWeight (-1)`, annihilating `B + ℓ > 0` powered terms).
4. Audit, Runtime & Custody Requirements:
   - Emit `prospective_batch17_spec.json` BEFORE running heavy sweeps; rebuild byte-for-byte (`byte_identical = true` for `t1`–`t4`); emit `b17_batch.py`, `batch17_summary.csv`, `batch17_audit.json`, `ARITHMETIC_IDENTITIES_Batch17.md`, and `REPORT_Codex_GapPlacement_Batch17.md`.
   - Enforce `soundness_violations = 0`. Keep Goldbach (`T4`) measured runtime share strictly `< 25%` of total batch CPU and active wall time.

FOUR REQUIRED GENERALIZED TRACKS (T3 FLAGSHIP FIRST, PLUS T1, T2, T4):

- Track T3 (FLAGSHIP ≥ 50% BUDGET — Stage 10 Siegel-Zero Elimination & Certified Interval Weil Positivity):
  1. **Closing the PrimeEX → Ordinary Siegel Seam (`GRH45`–`GRH46` + Batch 16 `T3`):**
     - Quantify and derive the exact half-line `RH-GUARD-28` collar-to-integral ratio `|Collar_k(σ)| / ∫_0^∞ e^{α t} M_D^{PX,(k+1)}(e^{-t}) dt` across `k = 0..8` and `σ ∈ (1/2, 1)` on `D ∈ {163, 10343, 77683, 85507, 462883}` and all `27` tight Batch 15 discriminants, checking sign stability and decay rate with `k`.
     - Test analytically and with `mpmath.iv` whether Epstein's theta involution `Θ_D(1/u) = √u Θ_D(u)` (or a Mellin-self-dual reflected/completed kernel) induces a genuinely Möbius-transported integrable full-line extension activating `GRH46`'s `twoSided_moebius_mellin_collar_cancellation`, OR whether a direct Mellin/Perron positivity transform of `(ζ(s)/ζ(2s)) L(s, χ)` closes `L(σ, χ) ≠ 0` without passing through `RH-GUARD-28`.
     - Optimize Batch 16's explicit continuum depth formula `sup_{x ≥ x_D} T_k(x) ≤ c (δ/e)^δ ζ(δ+1/2)^2 x_D^{1/2-δ} / (2δ)^k` over `δ > 1/2`, AND derive + interval-calibrate the analogous explicit uniform-depth bound `k_ord(D)` for the **ordinary** Epstein tower `M_D^{(k+1)}(v) > 0` on `(0, 1]` (directly feeding `GRH45b`'s `completePrimeEx_allOrder_tower_siegel_gate_and_scope` to rule out real zeros `L(σ, χ) = 0`), comparing `k_ord(D)` vs. `k_PX(D)` across all `27` tight discriminants.
  2. **Weil Positivity Beyond Gabor Obstructions (`GRH5`, `GRH26`, `GRH34`, `#085`):**
     - Upgrade Batch 16's certified interval (`mpmath.iv`) Weil operator diagnostics from bare Gabor Gaussians (`RH-GUARD-25a/b/c`) to **pole-eliminated / compactly-supported test bases** (Fejér, Hann, Beurling–Selberg / Sonine-type compact-support windows) on **both** `ζ(s)` and primitive Dirichlet `L(s, χ)` (`d ∈ {-4, +12, -163}` + tight inert champions), mapping certified `λ_min(M_H) - C_H > 0` vs. negative directions `< -C_H` along growing `lcmAnchor B` (`27,720`, `360,360`, `720,720`, `L_17 = 12,252,240`).
     - Quantify how `GRH8` even-square `χ_0` channel isolation and `k`-free log-derivative recombination `(1 - k[k | e]) + k[k | e] = 1` modify the certified Dirichlet Weil phase diagram.

- Track T1 (Legendre — Scale-Growing Strip Widths `W(S)` Defeating `LEG-GUARD-05` & Lower-Envelope Anchor Law):
  1. Replace Batch 16's fixed `60,060` terminal strip (which starved to `g = 0` at `S = 10^{11}` despite flat `κ_+ = 1`, `LEG-GUARD-05`) with **scale-growing strip widths `W(S)`** (K-orial / primorial ladder scaling with `S^{1/3}` / `S^{1/2}`) so active prime cofactors `g(S)` grow strictly with `S`.
  2. Derive generalized active-support moment pincers `(c_-, c_+, C_+/g, κ_+, centered PA floor)` as functions of `(S, W(S), B_dense)` and derive the generalized whole-shell lower-envelope `min_A V_A(S)` anchor-switching law across `{210, 2310, 4620, 30030, 60060}` anchored to Batch 16's `S = 99,999,996` (`2310` wins) vs. `999,999,996` (`210` wins) transition.

- Track T2 (Twin Primes — Window-Adaptive Cutoff Rule Defeating `TP-GUARD-03` & Composite Gate 4 Scaling Defeating `TP-GUARD-04`):
  1. Derive and test a window-normalized / prime-crossover adaptive cutoff rule `γ_adapt(X, α, origin)` replacing fixed `γ ∈ [0.44, 0.48]` (`TP-GUARD-03`, where NO `γ ∈ [0.44, 0.48]` stabilized `10^6 -> 10^7, α = 0.60`), plus tighten the exact refinement repair condition `F_{W_1} - F_{W_2} = ∑ min(P, N)` on mixed-sign cells.
  2. Test larger-clip (`q`-rough) and multi-conductor combined Gate 4 subperiod variance floors (`C(T)` + Cauchy–Schwarz `min X` from Batch 16 `T2`) overcoming `TP-GUARD-04` short-clip character scarcity on composite conductors (e.g., `D = 200,011, 1,080,703, 1,442,491`).

- Track T4 (Goldbach — Retained-Winner Blocking Ratio & Growing-Width Factorial Seam Scaling, Strictly `< 25%` Runtime):
  1. Generalize Batch 16's LPF-disjoint retained-winner reserve `W_old - K - ∑_{p ∤ d} b_p ≤ W_new` by measuring and bounding the blocking ratio `(∑_{p ∤ d} b_p)/(W_old - K)` across ordinary shift `d = 2` vs. factorial-divisible shifts `d = k!` (automatic `b_p = 0` for all `p ≤ k`) and **growing donor widths `W(N)`** (K-orial / primorial widths scaling with `(log N!)^2`) over `10! -> 15!` transitions.
  2. Combine the bilateral `E02/E08` `(t_p, s_p, j_p)` square-immunity ladder (`T - 2S + J`), cubic `Model-B (-1)` `U/F` envelope, and chiral `χ_4` Catalan `#150` `RationalPincer` ratio under the strict `< 25%` runtime ceiling.
```
