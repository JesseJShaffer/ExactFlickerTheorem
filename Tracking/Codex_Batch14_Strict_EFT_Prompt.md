# Codex Batch 14 Strict-EFT Prompt Archive, Verified Receipts & Batch 15 Seed

---

## 1. Strict-EFT Codex Batch 14 Execution Protocol (Archived Reference)

This protocol governed the Codex Batch 14 verification run across Legendre, Twin Primes, Composite Concentration, and Goldbach:

1. **Force Native EFT Arithmetic (No Generic Fallbacks):**
   - **T1 (Legendre Occupancy):** Use `#017` `gcd`-reduced clipped quotient clocks (`t ≡ -(r/g)(A/g)^{-1} mod (p^e/g)`), `#125` nested depth cancellation (`H_e = p D_e - D_{e-1}`), disjoint LPF owner fibers, and `G2.47` (`Batch13HeadHullSparsityAndLiftedVetoTransfers.lean`) balanced endpoint ceilings & `lastCutGroupedCap` across physical anchors `{30, 210, 720, 900, 4620}` — NEVER revert to period-only caps.
   - **T2 (Twin Primes):** Use `#149` signed Mod-30 square immunity (`{3, 21}` disjoint from all 8 unit lanes), aligned Mod-210 physical Fréchet quotient cells (`⌊x/210⌋`), `G2.47` two-level grouped occupancy, and exact `Gate4CharacterFTDMOriginWeld.lean` (`R13a→R13b`) frame-locked exponential Chernoff contraction under explicit 4-distinct-root displacement hypotheses.
   - **T3 (Composite Concentration):** Use `#067` guarded H1 quotient-zone bounds `[max(c+1, ⌈L/(pk)⌉), min(⌊R/(pk)⌋, ⌊B_dense/p⌋, pk)]`, zero-hit stripping (`C_{feas} = C_+`), `G2.47` active-support concentration `κ_C = (C/C_+) κ_{C,+}` with both centered and uncentered integer Cauchy–Schwarz prime floors, and Fine-14 (`e = ρ + 2s + 3c`) species separation.
   - **T4 (Goldbach & Polygonal Carriers):** Use `#042`/`#067`/`A.7`/`A.9`/`G2.47` exact cubic rough debit `W = F - U` (`(z+1)^3 > max U`), lifted squarefree CRT fiber-complement transforms over `{720, 840, 900, 4620, 60060}` retaining complete physical residues and unit donor-self correction, all six Mod-12 rails (`E00/E06`, `E02/E08`, `E04/E10`) & chiral counts, doubled prime-gonal identity `P_p(b+L)-P_p(b) = L U ⟺ (p-2)(b+(L-1)/2) = U-1`, and `ExactSpecies/Catalan/CatalanWeightingFunctions.lean` pure-`ℚ` weights `χ_4(n)/n^2` + Abel summation.
2. **Mandatory 3-Way Epistemic Separation (`ARITHMETIC_IDENTITIES_Batch14.md`):**
   - **(A) Universal all-scale exact identities** kept strictly separate from
   - **(B) Mathematical scope of sufficient conditions** (with explicit witness/boundary for each sufficient test) and
   - **(C) Verified finite computational domains** (never falsely extrapolated as universal proofs).
3. **Hard Execution, Audit & Runtime Budget Rules:**
   - Freeze prospective JSON specs first, rebuild byte-for-byte with SHA-256 verification, and pass independent soundness audits with `0` violations.
   - Keep Goldbach measured topic time `< 25%` of total measured batch runtime.
   - Emit `ARITHMETIC_IDENTITIES_Batch14.md` (`G2.48` handoff), `REPORT_Codex_GapPlacement_Batch14.md`, `batch14_summary.csv`, `batch14_audit.json`, and reproducible `b14_batch.py`.

---

## 2. Verified Batch 14 Execution & Audit Record (`batch14_audit.json` & Report)

- **Custody & Overall Audit:**
  - Prospective receipts frozen, rebuilt byte-for-byte (`byte_identical = true` for `t1`–`t4`), and independently audited with **`soundness_violations = 0`**.
  - `summary_rows = 11,932`, `summary_sha256 = 1eb353d724b0587f5e4513855dcfd365402d4b478bdcaf93c7151bd440f77b86`.
  - `Goldbach_measured_share = 87046126023/521853704549` (`16.6801778476% < 25%`).
  - `workers = 6`, `peak_process_rss_KiB = 4418096`.

| Track | SHA-256 Digest | Verified Computational Domain & Key Results |
| --- | --- | --- |
| **T1 · Legendre occupancy** | `33331b88664ab4bb28039c117eda13e2f030ee4b58eb530e7dc050df22a888f9` | `112/112` shells cleared across `{30, 210, 720, 900, 4620}` (`9,066,639,944` physical odd slots); worst cap/collapse ratio near `10^9` improved from `54,167,522` (B13 period-only) and `0.00000968134691137` (B13 grouped) to **`0.00000123914705231`** (B14 native physical blocks); `10^7` and `10^8` decades cleared `10^4 R_2^5 < R_1^5`, while the final `10^9` decade declined below the `S^{-4/5}` rate; `soundness_violations = 0`. |
| **T2 · Twin primes** | `c3b2b4f39b58b9744b9a53cdded76f45d43bc302ddeb1dac46a97b4853b91836` | `48/48` twin windows & `16` grouped-energy cases across 4 scale anchors (`10^7..10^{10}`); aligned Mod-210 Fréchet cells cleared `48/48` at **`β = .34`** (min floor `30`; min `\|A ∩ B\| - \|J_small\| = 71`), first tested joint cutoff `(β, γ) = (.34, .45)` giving strict decline in each placement; `48/48` `R13` character-weld checks floored to `0` (`D = 7, Q_sel = {5}, N ∈ [225, 45174]`); `soundness_violations = 0`. |
| **T3 · Composite concentration** | `88878344f94de94b6df9d8993da80930d89a2f5b30ddfae641df934f5b420c56` | `128/128` terminal dense H1 shells through `3×10^8` (`896` direct quotient checks) cleared weighted concentration `< 2.5` on active support (up from `20/128` in B13); empty-slot dilution factor collapsed `198637/11690 → 1` across the full terminal band (`3407/34 → 1` on `299,999,997`); minimum high-scale H1 floor rose from `12,606,841` to **`12,613,960`**; `soundness_violations = 0`. |
| **T4 · Goldbach, polygonal & Catalan** | `b23c7b4b5323d49e5fc3177759fcb69b1838620837a04aacfa1daa07ec3d775e` | **`21,772,803 / 21,772,803`** full-slide lags certified strictly positive across `10!`, `11!`, `12!` via exact cubic debit `W = F - U` (`0` chord-safety passes → `21,772,803` cubic passes; min `F/U`: `2.325673` at `10!`, `2.405397` at `11!`, `2.443092` at `12!`; min PA–PA `1,943`, `16,061`, `146,682`); `270` clipped fixtures & `1,620` polygon rows (`p ∈ {3, 5, 7, 11, 13, 19}`); narrow local aperture at `E = 479,001,610` (`W0–W0`, width `720`) recorded exact `F = U = 4` (empty local aperture, explicitly separated from full-slide clearance); `soundness_violations = 0`. |

*(Note: Full details reside in [`REPORT_Codex_GapPlacement_Batch14.md`](../research/Codex_GapPlacement_Batch14/REPORT_Codex_GapPlacement_Batch14.md), [`ARITHMETIC_IDENTITIES_Batch14.md`](../research/Codex_GapPlacement_Batch14/ARITHMETIC_IDENTITIES_Batch14.md), [`batch14_summary.csv`](../research/Codex_GapPlacement_Batch14/batch14_summary.csv), [`batch14_audit.json`](../research/Codex_GapPlacement_Batch14/batch14_audit.json), and [`b14_batch.py`](../research/Codex_GapPlacement_Batch14/b14_batch.py).)*

---

## 3. Next Strict-EFT Pre-Verification Seed (Codex Batch 15 + Stage 10 Follow-On)

Use these exact targets exposed by Batch 14 for the next Codex verification run:
1. **T1 (Legendre Scale-Uniform Local Occupancy):** Measure exact dyadic head-block occupancy & normalized spend ratio `(K/m) C̄/(m+1)` across wider factorial/primorial anchors `{2310, 4620, 30030, 60060}` and shells beyond `10^9` (`10^{10}`–`10^{11}`), pinpointing the local occupancy mechanism behind the `10^8 → 10^9` sub-`S^{-4/5}` deceleration.
2. **T2 (Twin Primes Below `β = .34` & Mod-2310 Fréchet Cells):** Sweep `β ∈ [.20, .34]` with physical `⌊x / 2310⌋` Fréchet cells vs `⌊x / 210⌋`, test grouping cutoffs `γ ∈ [.40, .45]`, and separate the frame-locked `R13` displacement regime cleanly from physical divisor horizons.
3. **T3 (`10^9` Active H1 Cofactor Producer Upgrade):** Widen the reused H1 middle-conductor index representation beyond 16-bit indices (the table reaches `78,498` entries at `10^9`) so `10^9` H1 active-support `C_{feas} = C_+` and centered Cauchy–Schwarz prime floors run with zero table overflow.
4. **T4 (Non-Empty Local Aperture Conditions & Higher Factorial Slides):** Diagnose sufficient geometric width/offset conditions avoiding isolated `F = U = 4` local apertures like `E = 479,001,610` (`W0–W0`, width `720`), extend full-slide & `W0↔W0` / `W0↔W1` half-bridge lifts to `13!` (`6,227,020,800`), and record species-filtered Catalan prefix sums `C_s(X)` separately from unweighted cardinalities.
5. **Stage 10 Complement (`M_D(v)` Deep Inert Scan):** Extend verified `M_D(v)` scanning beyond `D ≤ 10,000` (all `2,030/2,030` passed) to locate the first discriminant satisfying both `D > 64π²` and `L(1, χ_{-D}) < 0.24732` and measure whether its double-integrated (`N_D(v)`) or WaveSet-modulated kernel stays positive where single-integrated `M_D(8π/√D)` enters the mathematical dip zone.
