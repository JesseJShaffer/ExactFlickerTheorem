# Codex Research Handoff — Batch 2 (`Codex_GapPlacement_Batch2`)

**Date:** `2026-11-23`  
**Prepared by:** Antigravity (synced with verified Lean `v1.15.0` / `G2.34`: `#150` + `H1`–`H4` + promoted `SignedPvenFoldLedger.lean`)  
**Output Directory:** `ExactFlickerTheorem/research/Codex_GapPlacement_Batch2/`  
**Upstream Baseline:** [REPORT_Codex_GapPlacement_Batch1.md](../Codex_GapPlacement_Batch1/REPORT_Codex_GapPlacement_Batch1.md) · [ARITHMETIC_IDENTITIES_Batch1.md](../Codex_GapPlacement_Batch1/ARITHMETIC_IDENTITIES_Batch1.md)

---

## 0. Mandatory Methodology & Workspace Guardrails (Carry Forward from Batch 1)

1. **Strict Prospective-Before-Audit Protocol:** Every script must support `--prospective-only` (freezing a byte-exact prospective receipt with **zero upper-arm prime oracle**) and `--audit` (rebuilding the prospective object byte-for-byte before generating an independent upper-prime audit mask). Target **`0` soundness violations** across every test.
2. **Exact Arithmetic Only for Certified Inequalities:** Use pure integer (`int`) or exact rational (`fractions.Fraction`) arithmetic for every certified bound, floor, or identity. Floats are permitted strictly for display/diagnostic columns (like `ρ` or ratios).
3. **All 8 ExactFlickerTheorem Invariants Preserved (`GEMINI.md`):**
   - Pure `PA-PA` witness channel (never dilute into partial-screen leaks);
   - Disjoint LPF/GPF first-ownership kept separate from raw bipartite cross-terms;
   - Full 6-cardinality OMC tuple `(|C|, |L|, |U|, |A_miss|, |CC|, W)` + uncancelled chiral sum `∑ χ_4(a)` preserved in every Goldbach receipt;
   - All 6 Mod-12 families (`E00, E02, E04, E06, E08, E10`) and all 3 centered couplings (`W-+, W++, W--`) reported explicitly.
4. **Workspace Isolation:** Write ONLY inside `ExactFlickerTheorem/research/Codex_GapPlacement_Batch2/`. Do **not** edit any `.lean` files, `Tracking/`, `Codex_GapPlacement_Batch1/`, `research_euclidean_fractions/`, `Newtons_Shadow_Clock_MK2/`, or `5UP_Newtons_Shadow_Clock_v2/`.
5. **Explicitly Pruned from Batch 1 (Do NOT Repeat):**
   - Do **not** chase additional `Q_M/C_M/F_3` tile-placement rescues at `M ≥ 500k` or Legendre `S ≥ 50k` (Batch 1 `T3A` proved `0` count-inconclusive cells there; `H2` is already hardened in Lean).
   - Do **not** chase multi-lag frozen-catalog Newton/Bernstein spans (Batch 1 `T3B` proved max stable run = `1` lag across all `63` traces).

---

## Topic 1 (`B2-T1`) — Scaled Singular-Series `D(P_opt + B)` Decomposition & 100% Lag-Free `H1`/`H4` Extremis Moment Scaling (`10! → 13!`)

### Motivation (Direct Follow-Up to Batch 1 `T1B` + Lean `H4`)
Batch 1 revealed two decisive facts on strict `A.7` Extremis resets (`10!–12!`):
1. `H1`'s guarded wide-band functional achieved **`100.00%` zero-slack equality** across all `6,300` targets, and **`mod-5` refinement cleared every tested configuration** (`Δ ∈ {120, 720, 5040}`).
2. MK.2's unweighted periodic projection `P` overshot the true oscillation amplitude by `~5×` (`D_P ≈ 27 D_M`, forcing `ρ(P, B) ∈ [-0.997, -0.975]`), whereas the first-order `F7–F13` diagonal variance sat within **`0.67–1.18×`** of the true empirical variance! Meanwhile, our Lean theorem `ExtremisResetGuardedMomentTransfer.signed_projection_fourth_moment_transfer` (`H4`) currently applies the triangle inequality `8(M_4(P) + M_4(B)) < S^4` (which loses the negative cross-term unless `P` is properly scaled!).

### Required Experiments & Receipts (`b2_t1_scaled_projection_and_lagfree_reset.py`)
1. **Part 1A — Properly Scaled Singular-Series / `F7–F13` Ramanujan Projection `P_Ram(E; Q_cut)`:**
   - On `10!, 11!, 12!` across `Δ ∈ {120, 720, 5040}` (plus `Δ = 40,320` on `11!` and `12!`, and `Δ ∈ {120, 720, 5040}` on `13! = 6,227,020,800` on its `H1`-clipped Extremis sliver if feasible within ~60s/1GB; otherwise document exact `13!` band width & bank size):
   - Construct exact rational / scaled integer projections `P_Ram(E; Q_cut)` from **lower-bank residue histograms ONLY** (zero upper-arm reads!), testing `Q_cut ∈ {5, 7, 11, 13, 35, 210, 385}` using:
     - exact Euler/Ramanujan multiplicative weights (where prime `p ≥ 5` contributes its exact centered singular-series mode `(p - 1)^{-1} c_p(E)` scaled by the prospective family mean); AND
     - exact integer-scaled best-fit rational projection `P_scaled = (num / den) * P_MK2` derived purely from the prospective `z`-rough survival factor (no upper-arm fit!).
   - Record for every `(N!, Δ, family, Q_cut)`:
     - `D(P_Ram)`, `D(B_Ram)` (`B_Ram = M - P_Ram`), `D(P_Ram, B_Ram)`, `ρ(P_Ram, B_Ram)`, variance reduction `D(B_Ram) / D(M)`;
     - **Direct Lean `H4` `signed_projection_fourth_moment_transfer` check:** does `8 (M_4(P_Ram) + M_4(B_Ram)) < S^4` (and exact 2nd-moment `2 (D(P_Ram) + D(B_Ram))`) now pass **unpartitioned** on `Δ = 5,040` and `40,320`?
     - **Exact signed-cross-term identity check:** `D(M) = D(P) + D(B) + 2 D(P, B)` and the 4th-moment expansion with cross-terms preserved.
2. **Part 1B — 100% Lag-Free Prospective Family Mean Lower Bound & Clipped Gram Variance Upper Bound (Zero Upper-Arm Oracle!):**
   - Exploit the **2D Box-Sum Property of `H1`**: summing the exact guarded bipartite functional over a family `F` of `N` stride-`s` targets (`s = 12` unsplit, `s = 60` `mod-5`, `s = 420` `mod-35`, `s = 4620` `mod-385`) turns `∑_{E ∈ F} M(E)` into a sum over known lower donors `a ∈ D` of arithmetic progressions `b = E - a` of length `N`.
   - Derive and test a **100% prospective (zero-upper-arm-oracle) integer lower bound** `S_lo(F) ≤ ∑_{E ∈ F} M(E)` AND **upper bound** `V_hi(F) ≥ D(M)` (combining complete-period `F7–F13` diagonal + shared-phase off-diagonal + exact integer clipped-boundary remainder bound).
   - Measure:
     - Tightness ratio `S_lo(F) / S_exact(F)` and `V_hi(F) / D_exact(M)` across all 6 families and `{unsplit, mod-5, mod-35, mod-385}`;
     - **Certified 100% lag-free floor** `floor_lagfree(F)` vs. `exact_min(F)` (verify `0` soundness violations: `floor_lagfree(F) ≤ exact_min(F)` everywhere!);
     - **Maximum certifiable reset step `Δ_max(N!)`** across `10!, 11!, 12!` (and `13!` if in budget) compared directly against BOTH the maximal prime gap `g(N!)` (for `G2` renewal) AND `W_ext(N!)` (for `J1` full-block renewal).

---

## Topic 2 (`B2-T2`) — Wide-Band `4 B^{2/3}` Deterministic Edge-Period Crossover (`pq ≤ W`), Stitched `H1` Prefix Scaling (`100M`) & Legendre / 3D Cubic Shell Prospective Floors

### Motivation (Direct Follow-Up to Batch 1 `T1A` + Lean `H1` + `GRH14`)
In `H1` (`WideBandGuardedBipartiteGapCap.lean`), we proved exact zero-slack across every wide band $I_c = [(c-1)c^2+1, (c+1)^3-1]$ of width $W_c = 4 c^2 + 3 c \approx 4 B^{2/3}$ AND every 3D cubic shell $(C^3, (C+1)^3)$ for all $C \ge 1$.
Crucially, there is a **major structural crossover** on `4 B^{2/3}` wide bands that does **not** exist on single Legendre shells (width $2 B^{1/2}$):
- On a single Legendre shell, every bipartite edge $(p, q) \in A_{\mathrm{mid}} \times B_{\mathrm{hi}}$ has period $pq > B^{7/12} \gg 2 B^{1/2}$, so $\lfloor W / (pq) \rfloor = 0$ identically.
- On an `H1` **`4 B^{2/3}` wide band**, $pq$ starts at $B^{7/12} \ll 4 B^{2/3}$ (ratio $4 B^{1/12} \to \infty$!), so the entire dense core $pq \le W_c$ has **$\lfloor W_c / (pq) \rfloor \ge 1$ deterministically guaranteed edge hits** with zero oracle!

### Required Experiments & Receipts (`b2_t2_wideband_crossover_legendre_cubic.py`)
1. **Part 2A — Deterministic Edge-Period Crossover (`pq ≤ W_c`) on `4 B^{2/3}` Wide Bands & 3D Cubic Shells:**
   - Sweep wide bands $c \in \{20, 50, 100, 150, 200, 300, 464\}$ (up to $B \approx 10^8$) and 3D cubic shells $C \in \{1..200\}$ plus checkpoints $C \in \{300, 464, 1000\}$:
   - Partition all bipartite edge pairs $(p, q) \in A_{\mathrm{mid}} \times B_{\mathrm{hi}}$ into **Dense/Periodic (`pq ≤ W`)** vs. **Sparse (`pq > W`)**.
   - Measure:
     - Exact share of total bipartite edge mass `∑|S_{pq}^guard|` carried by `pq ≤ W` vs. `pq > W` as $c \to \infty$;
     - Tightness of the **100% prospective (zero-oracle) integer floor** on `|T_z|`, upper bound on `∑|S_p^guard|`, and lower bound on `∑_{pq ≤ W} |S_{pq}^guard|` (using exact `z`-rough wheel / Period-$p$ Quadratic Sawtooth / `R027` conductor caps);
     - Whether the **100% prospective zero-oracle floor** on `π(I_c)` and `π((C³, (C+1)³))` is **strictly positive** at each scale, and what exact fraction of true `π` it certifies!
2. **Part 2B — Consecutive Legendre-Shell Blocks Inside One `4 B^{2/3}` Wide Band & `GRH14` Anchor-Jump Separation:**
   - Inside wide bands around $S \in \{1{,}000,\; 10{,}561,\; 50{,}000,\; 100{,}000,\; 1{,}000{,}000\}$, decompose `I_c` into its $\approx 2 B^{1/6}$ constituent Legendre shells $(S^2, (S+1)^2)$:
   - Compute both the exact Period-$p$ Quadratic Sawtooth residual (`NSC-9`), the `H1` guarded bipartite shell count, `ls2` and `m4` across the shells inside ONE `I_c` band (remember Legendre shells have NO singular-series spikes!), AND the **`GRH14` `log L_B = ψ(B)` jump ratio** (`primorial` vs. `oddGeThreePow` vs. exact `√`-cancelled `L_S`).
3. **Part 2C — Stitched `H1` Gap-Cap & Seam-Overhead Audit at `X = 10^8` (Preparing Lean `H5` Stitched-Prefix Theorem):**
   - Extend `T1A`'s clip-and-stitch wide-band audit to **`X = 100,000,000`** on all 7 carriers (`odd`, `R± mod 6`, `R1/5/7/11 mod 12`) — or segmented high-band audit if full `10^8` exceeds RAM budget — explicitly measuring:
     - Exact count of band seams in `[3, X]`, exact max seam-crossing gap vs. interior gap, and exact remaining FI candidates;
     - Minimal seam-stitching invariants needed to formalize `clip_and_stitch_wideBand_prefix` as a `< 300`-line `LAW-5`-clean Lean theorem (`H5`).

---

## Topic 3 (`B2-T3`) — Stage-2 Mixed-Radix Euclidean Signatures (`#151` Pre-Flight), Lossless Harmonic Species Separation & Prospective Single-Tile LPF Packing (`10! → 12!`)

### Motivation (Direct Follow-Up to `#150` + Batch 1 `T2C` & `T3C`)
Canonical `#150` ([EuclideanFractionSignatures.lean](../../Topologies/EuclideanFractionSignatures.lean)) is now compiled and registered in `Topologies/`. Batch 1 `T3C` proved to infinity the **Harmonic-Denominator Exponent Law** on `1/a + 1/b = E/(ab) = 2/H`, flagged two critical edge cases (`a ∥ b` with `a ∣ 1 + b/a`, and `b = 2023 = 7·17²` where `K(d) = 34 > GPF(b) = 17`), and flagged legitimate prime-pair Gaussian poles (`2,357` events on `E00`). Meanwhile, Batch 1 `T2C` achieved strictly positive single-tile floors (`+21` to `+49`) across all 6 families at `10!` using `K_joint = K_bip`, leaving open how tight a **truncated/prospective** single-tile packing stays at `10!–12!`.

### Required Experiments & Receipts (`b2_t3_stage2_mixed_radix_and_tile_packing.py`)
1. **Part 3A — Stage-2 Mixed-Radix (`#151`) Exhaustive Edge-Case & Reciprocal-Harmonic Bridge Audit:**
   - Test the exact **Euclidean ↔ Mixed-Radix Bridge** across all four EFT anchor schedules — **Factorial (`N!`)**, **Primorial (`P_k#`)**, **Squarorial (`(P_k#)^2`)**, and **K-orial (`K(a, L)` / Half-Factorials like `7!/3! = 840`)** — matching [01_euclidean_fraction_signatures_probe.py](../research_euclidean_fractions/01_euclidean_fraction_signatures_probe.py) and `#150`:
   - Audit the **exact `e = 1` harmonic-denominator cancellation edge case** (`a` prime, `a ∥ b`, `a ∣ (1 + b/a)`, e.g. `a = 5, b = 45`) across all odd pairs up to `M = 20,000`: prove/verify the **exact sharp statement** of `max_vp(den(E/(ab)))` vs. `max_vp(b)` with zero exceptions!
   - Measure **Kempner-depth (`K(den(E/(ab)))`) separation** across all 6 Mod-12 families at `M ∈ {10^3, 10^4, 10^5}`:
     - Exact distribution of `K(den) / b` for `PA-PA` primes (`= 1` always!) vs. `P-2` semiprimes (`≤ 1/5`), `SQ-A` squares (`≤ 2/√b`), `C-A` cubes (`≤ 3/b^{2/3}`), and `K > GPF(b)` prime-power anomalies.
   - Measure **Lossless Gaussian-Pole Separation**: for all pole events `q ∣ M² + r²` (`q ≡ 1 mod 4`), test whether pairing `q ∣ M² + r²` with the `#150` reciprocal harmonic denominator / `(M² - r²)` arithmetic mirror separates `100%` of legitimate prime-pair poles from composite poles (zero false prime rejections!).
2. **Part 3B — Truncated / Prospective Single-Tile LPF Packing (`10! → 12!`) & Structured Deterministic Record-Gap Stencils:**
   - Extend `T2C`'s `2,310`-tile (and `30,030`-tile) joint LPF packing to **`10!, 11!, 12!`** across all 6 Mod-12 families, comparing:
     - Exact full-horizon `K_bip` (baseline);
     - **Truncated / Prospective `K_bip(z_cut, c_cut)`** where `S_p` is bounded purely from `p ≤ c` + prospective cofactor/stride caps on `B_hi` (no `B_hi` upper-prime oracle!) — does the single-tile floor stay strictly positive at `11!` and `12!`?
   - On all `33` maximal record prime gaps from Batch 1 (`g = 2` through `g = 652` at `2.61 × 10^{12}`), test a **zero-search, purely deterministic wheel-selected backward stencil rule** (e.g., selecting the first `k` backward primes covering distinct `mod-6` / `mod-30` / `mod-210` residues, or greedy-by-lower-arm-density without upper-prime search) and report exact `size(g, P)`, `span(g, P)`, and whether it achieves `0` uncovered shifts across all `33/33` records.

---

## Required Deliverables in `ExactFlickerTheorem/research/Codex_GapPlacement_Batch2/`

1. Three independent `--prospective-only` / `--audit` Python scripts:
   - `b2_t1_scaled_projection_and_lagfree_reset.py`
   - `b2_t2_wideband_crossover_legendre_cubic.py`
   - `b2_t3_stage2_mixed_radix_and_tile_packing.py`
2. Frozen prospective JSON receipts + independent audit JSON receipts (`0` soundness violations!) + unified `batch2_summary.csv` covering all 6 Mod-12 families and 3 centered couplings.
3. `ARITHMETIC_IDENTITIES_Batch2.md` — exact statements with sharp hypotheses (separating **All Admissible Parameters** vs. **Verified Finite Domains**, explicitly flagging every edge case discovered, just like Batch 1!).
4. `REPORT_Codex_GapPlacement_Batch2.md` — concise summary tables + **recommended Lean hardening order (`H5` / `#151` / `H4b`)** ranked strictly by verified scaling strength.
