# Strict Native-EFT Prompt for Codex — Batch 23 (`Goldbach`, `Legendre`, `Siegel/Collar`, `Weil`, `Twins`, Optional `PrefixGoal`)

> **Usage:** Paste verbatim into Codex. Every track preserves Jesse's ExactFlickerTheorem (`GEMINI.md` 8-point checklist + Section 1.5 Coordinate Grid `#010`/`#013`, Anchored Prefix/Wave-Tail Bisection, Square Cutoff Only, Disjoint Pvens `> 2`, Chiral `W^±`), enforces `Generalize First, Guardrail Second`, and enforces exact outward/floor arithmetic (banning `int(gmpy2.mpfr(...))`).

---

## Global Rules & Hard Gates (Mandatory Across All Tracks)

1. **Workspace & Clean Output Boundary:**
   - Work strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch23/` (Python, JSON, CSV, Markdown certificates & independent verifiers ONLY — do **NOT** touch any `.lean` files, `Tracking/`, canonical `#001`–`#152`, or git history).
   - Print every table, summary, and certificate path cleanly; emit `batch23_audit.json` with deterministic replay verification (fresh Python process reproducing every numerical artifact byte-for-byte).
2. **Ban on `int(gmpy2.mpfr(...))` Truncation (Batch 20 Erratum Fix):**
   - **NEVER** call `int(gmpy2.mpfr(...))` or `int(float(...))` when computing floor/ceiling lattice coordinates or MPFR outward-rounded interval bins (where `int(-1.55) == -1 != -2` caused the historical Batch 20 Tier-`(C)` `[0.328206581, 0.328366997]` → `[0.324644987972, 0.324645490809]` bin-shift).
   - **ALWAYS** use exact integer division (`//`), `math.floor`, `math.ceil`, `gmpy2.floor`, `gmpy2.ceil`, `mpfr` directed rounding (`mpfr_floor`/`mpfr_ceil`), and verify every bracket by explicit interval containment checks.
3. **Section 1.5 Native-EFT Structural Gates:**
   - **Full `(t_wave, r_slot, u_cof, rem)` Carrier (`#010`/`#013`):** Every modular arithmetic decomposition MUST retain quotient/wave shear (`A * t_wave + r_slot = d * u_cof + rem`) — zero naked 1D CRT proxies.
   - **Anchored Prefix / Wave-Tail Bisection:** Freeze Wave 0 `[1, A)` and track symbolic/exact Wave Tails `t >= 1` (never binary-halve across anchored Catalan or `lcm(D, W_s)` boundaries).
   - **Square Cutoff Only (`q <= floor(sqrt(U))`):** Zero `CubeShell` `[p_{n+1}^2, p_{n+1}^3)` prime-sieve approximations; track physical-bank identity per square-cutoff product.
   - **Disjoint Pvens `q > 2` & Chiral `W^±` Split:** Use disjoint Pven least-prime-factor ownership `q > 2` and explicit chiral `W^±` (`χ_4`) split lanes without cancelling signs prematurely.
4. **Generalize First, Guardrail Second:**
   - For every observed boundary, reversal, non-monotonicity, or failure case, extract the exact all-scale / all-degree / all-conductor algebraic or analytic identity first, and attach the Batch 23 finite table strictly as a sharpness witness.

---

## Batch 23 Experiments (`T1`–`T4` Required, `T5` Optional)

### `T1` — Goldbach Factorial Windows `23!`–`24!` With Physical-Bank Product Retention
- Extend Batch 22 (`20!`–`22!`) to apertures around `23!` and `24!` (covering `3!`-anchor `E00/E06`, Extremis `E04/E10`, and Square-Group `E02/E08` mod-12 classes plus sub-half windows).
- Retain exact **physical bank (`bank 0` vs `bank 1`)** per square-cutoff `q <= floor(sqrt(U))` product, rather than collapsing banks onto coarse `2310`/mod-`30` margin sums.
- Output independently checkable prime-pair witnesses (`winners23.json`, `winners24.json` — deterministic small-footprint certificate format, plus minimum certified reserve across all apertures).

### `T2` — Legendre Shell `S = 10^{12}` & Deeper `K = 3, 4` Screens
- Extend Batch 22 (`S = 10^{11}`) to the complete source-only shell `S = 10^{12}` (`[S^2, (S+1)^2)`), replaying native-EFT `210` / `2310` charts and testing depths `K = 3` and `K = 4` alongside `2z` and `4z` screens.
- Report exact source prime count, shell survival fraction, minimum screen surplus, and exact `#010`/`#013` square-cutoff ownership balance (no `CubeShell` shortcuts).

### `T3-A` — Siegel Order-8 (`K = 4`) Local Conductor Ladder Above `1.43314 × 10^{15}` & PrimeEX Fine-Grid Collar
- Extend Batch 22's local conductor ladder (`order 4` up to `4.919735×10^{11}` and `order 6` up to `1.433141×10^{15}`) to **Order-8 (`K = 4`)** rectangular / triangular-pivot polynomial certificates above `1.433141293946685 × 10^{15}`.
- Recompute the PrimeEX normalized one-sided collar at `σ = 3/4` (`k = 8`, `D = 1,000,003` and next benchmark conductors) at `>= 192-bit` precision with `h >= 2048`, **strictly using `gmpy2.floor` / `gmpy2.ceil`** (zero `int(mpfr)` truncation) and cross-checking against the exact `-Δ` Möbius clipped collar series.

### `T3-B` — Unscaled Coercive `D_coerc` vs. Fixed-`w` Exponential-Support `H(M)` Weil Ladder
- Evaluate finite signed pencils and Toeplitz/Gram matrices up to `M = 512` comparing:
  1. Condition-number scaling (`κ(G_M)`) under fixed window width (`w`), demonstrating any non-monotonicity / breakdown witness (`RH-GUARD-36` generalization);
  2. Unscaled coercive metric floor `D_coerc` (`b_φ * w^5 / 16` pole-symbol Rayleigh floor) under constant-step (`w > 0`) exponential-support `H(M)` test functions (`λ_min(Re G_M)` stability across `M`).
- Export exact MPFR tables and independent triangular-congruence (`L⁻¹ G L⁻ᵀ` Gershgorin margin) verification packets.

### `T4` — Twin Prime Rough-Carrier `2q^3` vs. `4q^3` LPF/Right-Edge Decomposition
- Across full conductor pairs and triples on the native `#010`/`#013` carrier, extend Batch 22's decomposition separating **LPF tightening** (`q <= sqrt(U)`) from **right-edge extension** (`2q^3` vs `4q^3`) on historical secant reversals.
- Report exact pass/fail counts, minimum normalized margin, and closed-form ratio formula separating the two regimes.

### `T5` (Optional Track B — `PrefixGoal` Global Attack)
- Test Walsh matched-factor conjugate blocks (`p(X) = X^{d-2}((X + d)^2 + B_*)`, `p + L p' = X^{d-3} Q`) for `d = 13..256` against the all-degree disk margin `h * (|1/L - 1| + (h + 2)/(d - h)) < 1`, plus Bessel/Pólya `B_{p,K}` even-join 4th-derivative sign profiles across `p = 2, 3, 5, 7` and finite-prefix `0 <= n < N_0(d)` exhaustion margins (`d >= 13`).
- Document verification precision and strict validity intervals cleanly inside `Codex_GapPlacement_Batch23/t5_prefixgoal_notes.md`.

---

## Independent Verifier & Deliverable Checklist

1. Independent zero-dependency replay script `verify_batch23.py` validating all `T1`–`T4` (and `T5` if run) JSON/CSV/MPFR outputs from scratch.
2. `ARITHMETIC_IDENTITIES_Batch23.md` listing every exact algebraic identity, generalization theorem statement, and verified numerical table (verbatim to `>= 12` digits / exact integers).
3. `REPORT_Codex_GapPlacement_Batch23.md` + `batch23_audit.json` (`zero` soundness violations, `zero` `int(mpfr)` occurrences verified by AST/grep check).
