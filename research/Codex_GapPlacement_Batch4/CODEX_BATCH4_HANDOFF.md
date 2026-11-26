# Codex Research Handoff — Gap Placement & Surviving-Lane Scaling Batch 4 (`B4-T1`–`B4-T3`)

**Date:** `2026-11-23`  
**Output Directory (ONLY write here):** `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch4/`  
**Read-Only Inputs:**
- `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch3/` (`REPORT_Codex_GapPlacement_Batch3.md`, `ARITHMETIC_IDENTITIES_Batch3.md`, `batch3_summary.csv`)
- `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Antigravity_Path_Elimination_and_Ratchet_Probe/bakeoff_and_ratchet_summary.json`
- `/home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/` (`WideBandGuardedBipartiteGapCap.lean`, `StitchedWideBandGapAndFirstIncidence.lean`, `SignedClippedGramPhaseReset.lean`, `HarmonicDepthPrimalityAndKorialSchedule.lean`, `BitmapShearCompulsoryCrossingCredit.lean`)

> **Hard Custody & Fidelity Rules (Zero Exceptions):**
> 1. **All writes MUST stay strictly inside `research/Codex_GapPlacement_Batch4/`.** Do NOT modify any `.lean` file, `Tracking/` file, canonical `#001`–`#151`, or prior Batch 1–3 / Antigravity folders.
> 2. **Prospective-Only + Independent Audit Discipline:** Every topic MUST first write its prospective receipt (`--prospective-only`) without reading upper prime masks, then rebuild byte-for-byte with matching SHA-256 and run an independent full-mask / segmented-sieve audit (`--audit`) recording `soundness_violations: 0`.
> 3. **ExactFlickerTheorem 8-Point Fidelity Invariants:**
>    - Keep Subset 3 strictly pure `PA-PA` (`1 & 1` only; never leak `P-2` / `SQ-A` into `PA-PA`).
>    - Keep exact disjoint LPF and GPF owner maps separate from raw strike counts $U, P_2, P_3$.
>    - Retain the full 6-cardinality OMC tuple $(|W_{\mathrm{win}}|, |\mathcal{P}_{\mathrm{low}}|, |\mathcal{P}_{\mathrm{up}}|, |A_{\mathrm{miss}}|, |\mathrm{CC}|, W(E))$ and chiral mod-4 Catalan sign $\sum \chi_4(a)$ uncollapsed on every audited family.
>    - Report all 6 Mod-12 families (`E00, E02, E04, E06, E08, E10`) and all 3 couplings (`W-+, W++, W--`) separately in every summary table and CSV.
>    - Never claim asymptotic closure from finite scale; keep every open inequality explicitly separated from exact proved arithmetic identities.

---

## Context From Batch 3 & Path-Elimination Bake-Off

1. **Batch 3 Breakthrough (`p_i p_j > u / p_* ⇒ C_{ij} = 0`):** On a rough-screened carrier with proper square onset ($b \ge p_j^2$), every rough-sparse pair ($p_i p_j > u / p_*$) has zero intersections identically. Separating those deterministic zero-intersection pairs flipped the remaining **rough-dense covariance ($p_i p_j \le u / p_*$) strictly POSITIVE (`+0.407%` to `+0.759%` of $|F|$)** across 100% of `13!` targets (`0` negative rough-dense rows anywhere at `13!`).
2. **Growing-Cutoff `BS-2`/`BS-3` Survival ($z = \lfloor E^{1/(R+1)} \rfloor$):** Unlike fixed-$k$ anchor forests (which fail via diverging Mertens tail — now formally logged as `GB-GUARD`), `H6` `BS-2`/`BS-3` with growing cutoff $z = E^{1/(R+1)}$ has bounded Mertens sum $s \to \ln((R+1)/2)$ and survives to $E \to \infty$ for $R \in \{2, 3, 4, 5, 6\}$. Moreover, at $R = 2, 3$ its quadratic main term is unconditionally positive for EVERY $U$ (`(U-|F|)^2 + |F|^2 ≥ |F|^2` and `(2U-3|F|)^2 + 3|F|^2 ≥ 3|F|^2`).
3. **Jesse's Bijective 4-Line Anchor MUR Ratchet + Mod-35 (`step 420`) Sub-Poisson Split:** Starting on $E_0 = N!$ (`E00`/`E12`), the ratchet `+2, +4, -2, +4, +4, -2, ...` bijects onto ALL evens $\ge N!$ with `0%` external LPF persistence (`q ≥ 5`) on every step, activates all 4 prime lines `{1,5,7,11}` on every `E00`/`E06` anchor $A_k = N! + 6k$, splits cleanly into disjoint `{5,11}` (`A_k - 2`: `E04/E10`) and `{1,7}` (`A_k + 2`: `E08/E02`) halves with free zero-retest twin/cousin carryover, and under Mod-35 (`step 420 = 12 × 35`) collapses `var/mean` from `3.0–6.0` down to **`0.56–1.15` (5/6 sub-Poisson)**!
4. **Legendre $S = 10^7$ (`H1/H5` `M4` & Ambient Dense-Only Floor):** Achieved `M4 = 618,667` vs exact min `619,260` (`99.904%`) and ambient dense-only floor `31,354,034 / 34,740,795 = 90.25%` across 56 whole shells.

---

## Topic 1 (`B4-T1`) — Rough-Dense `BS-3` Covariance Scaling (`14!` & Growing-$R$) + Jesse's 4-Line Anchor Ratchet × Mod-35 Split

### Goals
1. **Dense-Only `BS-3` Exact Decomposition & Sign Audit (`10!–14!`):**
   - Formalize and compute the exact dense-only `BS-3` split at cutoff $p_i p_j \le u / p_*$:
     $$R|F|W \ge \underbrace{R|F|(|F|-U) + 2\sum_{p_i p_j \le u/p_*} |S_i||S_j|}_{\text{dense main } M_{\mathrm{dense}}} + \underbrace{2\sum_{p_i p_j \le u/p_*} (|F|C_{ij} - |S_i||S_j|)}_{\text{dense cov } \mathrm{Cov}_{\mathrm{dense}}}.$$
   - Test across strict A.7 frames at **`11!`, `12!`, `13!`, AND `14!` (`H = 87,178,291,200`)** for $\Delta = 5{,}040$ and $\Delta = 40{,}320$ (for `14!`, use an exact segmented/C++17 OpenMP prospective + independent audit slice over all 6 Mod-12 families; target budget `< 180s`, `< 2.5 GB` RSS).
   - Measure: (a) whether **`Cov_dense ≥ 0` holds pointwise on 100% of `13!` and `14!` targets** (and exact minimum normalized `Cov_dense / (R |F|^2)` across all 6 families), (b) exact `M_dense / (R |F|^2)` vs `BS-2` floor, and (c) first positive anchor count $K$ at `14!`.
2. **Growing-Cutoff `BS-2`/`BS-3` (`z = floor(E^{1/(R+1)})`, `R = 2, 3, 4, 5`) Exact Audit Across Scales (`10^6, 10!, 10^7, 11!, 10^8`):**
   - For each $R \in \{2, 3, 4, 5\}$ across all 6 Mod-12 families, compute exact $|F|$, $W$, $U$, $P_2$, `BS-2` floor, `M_dense / (R|F|^2)`, `Cov_dense / (R|F|^2)`, and `Cov_sparse / (R|F|^2)` — tracking whether `Cov_dense` is nonnegative AND how `M_dense / (R|F|^2)` approaches its asymptotic limit as $E$ scales from $10^6 \to 10^8$.
3. **Jesse's 4-Line Anchor MUR Ratchet (`+2, +4, -2, +4, +4, -2, ...`) × Mod-35 (`step 420`) & Mod-385 (`step 4,620`) Audit:**
   - Run Jesse's exact bijective walk starting at $E_0 \in \{10!, 11!, 12!, 13!\}$ across `Δ = 40,320` (and `120,960` where memory permits):
     - Confirm `0` shared external LPFs ($q \ge 5$) on every `+2, +4, -2` transition;
     - Measure exact zero-retest twin carryover ($A_k \to A_k \pm 2$) and cousin carryover ($A_k + 2 \to A_{k+1}$) minimums across all anchor blocks;
     - Compare `var / mean`, `LS2`, and `M4` floors on: (i) unsplit `step 12`, (ii) Jesse's 3-point anchor trio `{A_k - 2, A_k, A_k + 2}`, (iii) Mod-35 (`step 420`) per rail, and (iv) Mod-385 (`step 4,620`) per rail — explicitly checking whether Mod-35 remains strictly sub-Poisson (`var/mean < 1.0`) at `12!` and `13!`.

---

## Topic 2 (`B4-T2`) — Legendre Wide-Band `H1`/`H5` `M4` & Ambient Dense-Only Floor Push to $S = 10^8$ (`10^{16}` Scale)

### Goals
1. **Push Whole-Shell Wide-Band `H1`/`H5` Legendre Audit from $S = 10^7$ to $S = 10^8$ ($s \approx 10^8$, integers $\approx 10^{16}$!):**
   - Pick an exact contiguous whole-shell clip centered near $S = 10^8$ inside one H1 ambient wide band $I_c$ (e.g., `24`–`40` whole consecutive open shells $(s^2, (s+1)^2)$, inclusive physical clip width `~4.8–8.0 × 10^9`, budgeted `< 180s` and `< 2.5 GB` RSS via C++17 OpenMP segmented sieve — remember $\sqrt{10^{16}} = 10^8$ needs only primes up to $10^8$, which takes `< 20 MB` packed!).
   - Compute prospectively (without reading upper prime masks) and audit independently:
     - Exact prime counts $\pi(J_s)$ per shell, exact minimum $\min \pi(J_s)$,
     - Exact `LS2` and **`M4` fourth-moment integer-root floors** (`⌈(S - ⌊Q_4^{1/4}⌋)/n⌉`) and exact ratios `LS2 / min` and `M4 / min`,
     - Exact **clip-width dense-only floor** and **ambient-width dense-only floor** (`p_i p_j ≤ W_amb`), comparing the `90.25%` ($S = 10^7$) ratio against $S = 10^8$ to test monotonic convergence toward `100%`,
     - Exact `GRH14` $L_B = P_B L_{\lfloor\sqrt{B}\rfloor} O_B$ open-shell verification (unit $\sqrt{\cdot}$-factor + exact list of odd proper prime powers $p^{2k+1}$ inside the clip).
2. **Cross-Scale Trajectory Table ($S = 10^4, 10^5, 10^6, 10^7, 10^8$):**
   - Produce one clean apples-to-apples table tracking `min π(J_s)`, `LS2 / min`, `M4 / min`, `dense_ambient_floor / exact`, and `odd_prime_powers` across five orders of magnitude in $S$ (`10` orders of magnitude in $n \approx S^2$).

---

## Topic 3 (`B4-T3`) — High-Scale Surviving-Lane Bake-Off (`10^7`–`10^8+`) & `GB-GUARD` Confirmation Ledger

### Goals
1. **Apples-to-Apples Surviving-Lane Bake-Off Across $E \in \{10^6, 10!, 10^7, 11!, 5 \times 10^7, 10^8\}$ (All 6 Mod-12 Rails):**
   - Evaluate the **three surviving Goldbach lanes** head-to-head on identical targets:
     1. **Lane S1 (`H6` Growing-$R$ Dense-Only `BS-3`, $R = 2, 3, 4$):** exact `BS-2` floor, dense main term `M_dense / (R|F|^2)`, and dense covariance `Cov_dense / (R|F|^2)`.
     2. **Lane S2 (`Species-Split + Jesse Ratchet + H4b Mod-35` Short-Lag `M4`/`LS2`):** exact `var/mean`, `LS2 / min_W`, and `M4 / min_W` on fixed `L = 60` and `L = 96` phase-split windows (`step 420`).
     3. **Lane S3 (`R025`/`R027` Universal Benchmark):** exact `S_z - U_z == PP - SS` and ratio `(PP - SS) / PP` tracking convergence toward $1 - (\ln 2)^2 \approx 0.5195$.
   - Also check **local tile-level Burau `P3-E07` Max-Gap** ($D_S > D_R$) at $10^7$ and $10^8$ to confirm whether local `P3-E07` continues to clear `100%` where global `P3-E08` fails.
2. **Exact Arithmetic Scaling Ledger (`ARITHMETIC_IDENTITIES_Batch4.md`):**
   - Separate **all-scale proved identities** (with exact hypotheses) from **verified finite scaling certificates** cleanly.
   - Recommend the sharpest next Lean formalization or analytic target based strictly on which surviving lane shows the tightest, cleanest asymptotic margin behavior at `10^8` / `14!` / $S = 10^8$.

---

## Required Deliverables (Strictly Inside `research/Codex_GapPlacement_Batch4/`)
1. `b4_t1_*.py` / `.cpp`, `b4_t1_prospective.json`, `b4_t1_audit.json`
2. `b4_t2_*.py` / `.cpp`, `b4_t2_prospective.json`, `b4_t2_audit.json`
3. `b4_t3_*.py` / `.cpp`, `b4_t3_prospective.json`, `b4_t3_audit.json`
4. `batch4_summary.csv` (unified, covering all 6 Mod-12 families & all 3 couplings, with `soundness_violations` column)
5. `ARITHMETIC_IDENTITIES_Batch4.md` (all-scale identities with explicit hypotheses + verified finite domains)
6. `REPORT_Codex_GapPlacement_Batch4.md` (concise executive report + key tables + reproduction commands + recommended next mathematical target)
