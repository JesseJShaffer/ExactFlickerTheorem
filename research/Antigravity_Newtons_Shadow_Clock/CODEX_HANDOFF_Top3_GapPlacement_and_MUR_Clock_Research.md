# Codex Research Handoff — Top 3 Gap-Placement & MUR Clock-Timing Investigations (`NSC-16`–`NSC-18`)

**Date:** `2026-11-23`  
**Prepared By:** Antigravity (after `G2.33` Lean 4.36 formalization + `NSC-13`–`NSC-15` gap-placement & kernel audit)  
**Authoritative Baseline & Receipts:**
- Compendium: [REPORT_Antigravity_NSC_Investigation.md](REPORT_Antigravity_NSC_Investigation.md) (`17` scripts + `17` JSON receipts: `nsc1`–`nsc15`)
- Compiled `G2.33` `LAW-5`-clean Lean 4.36 Base (`2,140`L, `46` pub thms, `41/41` axioms clean, `-D warningAsError=true`):
  - [FourthRootBipartiteLegendreIdentity.lean](../../Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean)
  - [PythagoreanPentagonalAndCubicSpawningBridge.lean](../../Goldbach/Research/PairedContinuation/PythagoreanPentagonalAndCubicSpawningBridge.lean)
  - [PtolemyPythagorasEnergyPincerAndMomentFloor.lean](../../Goldbach/Research/PairedContinuation/PtolemyPythagorasEnergyPincerAndMomentFloor.lean)
- Active Peer Workbenches (Read-Only Reference — Do Not Overwrite):
  - [Newtons_Shadow_Clock_MK2/README.md](../Newtons_Shadow_Clock_MK2/README.md) (`Grouped_Lag_Gram.md`, `Full_Lag_Capacity.md`, `Dual_Gear_And_Cofactor_Clock.md`)
  - [5UP_Newtons_Shadow_Clock_v2/gap_shadow_clock_research.py](../5UP_Newtons_Shadow_Clock_v2/gap_shadow_clock_research.py)
  - [research_euclidean_fractions/01_euclidean_fraction_signatures_probe.py](../research_euclidean_fractions/01_euclidean_fraction_signatures_probe.py)

---

## 0. Core Mission & Mandatory Guardrails (Read First)

**Central Question:** *Why does the overlapped MUR bitmap stay unconditionally true ($W(E) \ge 1$) across every even subspecies (`E00..E10` / centered 3-coupling `W--, W-+, W++`) and every prime gap — using **clock timing** and **physical gap placement**?*

### Non-Negotiable ExactFlickerTheorem Rules for Every Script Codex Writes
1. **Strict Zero-Oracle Prospective Discipline:** Never use an upper-arm prime bitmap, `sympy.isprime`, or probabilistic primality to construct ANY certificate, gap cap, catalog prune, or moment floor. Run a **prospective-only** pass first, then verify soundness post-hoc against an independent prime sieve (asserting `floor <= actual` at every single target/window/cell).
2. **Preserve All 8 EFT Invariants (`GEMINI.md`):**
   - Pure `PA-PA` channel from native proper-square-onset strikes ($p^2 \le n$) — never silently downgrade to unguarded raw strikes or conflate disjoint LPF ownership with raw-strike overlap blowup.
   - Keep **raw-strike overlap graphs** (forests / static bipartite $A_{\mathrm{mid}} \times B_{\mathrm{hi}}$) strictly separated from **already-disjoint LPF owner partitions** (never subtract collision credit twice!).
   - Report **all 6 Mod-12 rails (`E00, E02, E04, E06, E08, E10`)** and **all 3 centered couplings (`W--, W-+, W++`)** individually — never mask one family's weakness inside a combined sum.
   - Pure discrete arithmetic (`int` / `Fraction` / `bytearray` / `array`) for all certified inequalities (zero floating-point comparisons in certificate logic; floats only for summary display percentages/CVs).
3. **Workspace Hygiene:** Put all new scripts, CSVs, JSON receipts, and markdown reports in a clean dedicated subfolder (e.g. `ExactFlickerTheorem/research/Codex_GapPlacement_Batch1/`). Do **not** edit canonical `#001`–`#149`, `lakefile.toml`, `LegendreClosure/**`, `Antigravity_Newtons_Shadow_Clock/`, or existing Lean files during this number-crunching pass.
4. **Honest Reporting:** Record negative scaling trends, slack creep, and counterexample cells just as prominently as wins. Every table must cite its exact script, CLI arguments, runtime, and saved JSON receipt.

---

## Topic 1 (Priority #1 — Highest Immediate Leverage): Large-Scale Scaling of the Universal $4 B^{2/3}$ Guarded Fourth-Root Bipartite Identity on Gap-Placement Caps & `A.7` Extremis MUR Resets (`10! → 11! → 12!`)

### Mathematical Background & Why This Is #1
In `NSC-13` and `NSC-15`, upgrading `FourthRootBipartiteLegendreIdentity.lean` from unguarded `divSet` to Jesse's native **proper-square-onset guarded divisor set**
$$D_P^{\mathrm{guard}}(n) \;=\; \{p \in P : p \mid n \;\wedge\; p^2 \le n\}$$
unlocked a **brand-new unconditional wide-band theorem**:
- For ANY $c \ge 2$, set $B_{\max} = (c + 1)^3 - 1$, $A_{\mathrm{lo}} = (c - 1)c^2 + 1$ (width **$4 c^2 + 3 c \approx 4 B^{2/3}$** — $2 B^{1/6}\times$ wider than a Legendre shell!), $z = \lfloor B_{\max}^{1/4} \rfloor$ (so $B_{\max} < (z+1)^4$), $A_{\mathrm{mid}} = (z, c] \cap \mathbb{P}$, and $B_{\mathrm{hi}} = (c, \lfloor\sqrt{B_{\max}}\rfloor] \cap \mathbb{P}$.
- Because $q_2^2 > q_1 q_2$ kills the larger factor on **every** semiprime, $p^2 > p$ kills **every** prime (including $C = 1$'s $n = 2$), and $(z+1)^2 > \sqrt{B_{\max}}$ forces all 3 factors of every 3-factor composite to pass the square-onset guard, the guarded bipartite functional
  $$M_{\mathrm{bip}}^{\mathrm{guard}}(U) \;=\; |U| \;-\; \sum_{p \in A_{\mathrm{mid}} \cup B_{\mathrm{hi}}} \bigl|S_p^{\mathrm{guard}}(U)\bigr| \;+\; \sum_{(p, q) \in A_{\mathrm{mid}} \times B_{\mathrm{hi}}} \bigl|S_{pq}^{\mathrm{guard}}(U)\bigr|$$
  equals **$\pi(U)$ with literal ZERO slack** on **EVERY subset $U \subseteq T_z \cap [A_{\mathrm{lo}}, B_{\max}]$** (verified `0` mismatches across all `149` wide bands $c = 2..150$ = `705,794` rough sites, `c = 200` spanning `28.2` Legendre shells, and **`5,964 / 5,964 = 100.0000%`** on the entire `10!` `A.7` Extremis sliver $W_{\mathrm{ext}} = 90{,}720$!).
- Simultaneously, on `[3, 500,000]`, it crushed `v2`'s worst-case certified prime-gap cap from `402` (`3.53×`) down to **`118` (`1.035×` of true maximal gap `114`)** and eliminated **`99.9%`** of First-Incidence earlier gap starts (`30×` fewer remaining candidates than `v2`!).

### Exact Experiments for Codex to Crunch
1. **Experiment 1A — Asymptotic Gap-Placement Cap Scaling (`X = 5×10^5, 2×10^6, 10^7, 5×10^7`):**
   - Run segmented/streaming computations across all `7` carriers (`odd`, `R+ mod 6`, `R- mod 6`, `R1 mod 12`, `R5 mod 12`, `R7 mod 12`, `R11 mod 12`) comparing:
     1. `v2` pointwise `path/star` forest (`z = 13`),
     2. Global Guarded Fourth-Root Bipartite ($z_4 = \lfloor X^{1/4} \rfloor, c = \lfloor X^{1/3} \rfloor$),
     3. **Sliding $4 B^{2/3}$ Zero-Slack Band Partition** (partitioning $[3, X]$ into disjoint $4 c^2$-wide zero-slack bands $[(c_k - 1) c_k^2 + 1, (c_k + 1)^3 - 1]$ where EVERY band has `0` slack!).
   - **Outputs to Measure:**
     - Worst-case certified gap cap `gap_cap` vs. true `observed_max_gap` and tightness ratio `gap_cap / observed_max_gap` at each scale $X$ — does the sliding $4 B^{2/3}$ band partition hit **`1.000×` (exact observed maximal gap)** across all 7 carriers?
     - First-Incidence exclusion rate (`%` of earlier `W_30030` starts certified empty) and exact remaining count at each scale $X$.
     - Exact edge-density & memory/compute cost of `A_mid × B_hi` pairs as $X \to 5\times 10^7$.
2. **Experiment 1B — Strict `A.7` Extremis MUR Reset & Grouped-Return `D(P, B)` Scaling (`10! → 11! = 39,916,800 → 12! = 479,001,600`):**
   - Replicate MK.2 `Grouped_Lag_Gram.md`'s exact strict `A.7` Extremis reset geometry (`W_ext`, fixed lower subclip $2\Delta < a < W_{\mathrm{ext}} - \Delta$) at:
     - `10! = 3,628,800` (`Δ = 120, 720, 5040`),
     - `11! = 39,916,800` (`Δ = 120, 720, 5040`),
     - `12! = 479,001,600` (`Δ = 120, 720` on clipped `W_ext` matching the `4 B^{2/3}` zero-slack horizon!).
   - Notice the key scaling ratio: at `10!`, $4 B^{2/3} \approx 94{,}400 > W_{\mathrm{ext}} = 90{,}720$ (`100.00%` zero slack!). At `11!`, $4 B^{2/3} \approx 466{,}000$; at `12!`, $4 B^{2/3} \approx 2{,}450{,}000$! Choose $W_{\mathrm{ext}} \le 4 c^2$ so the **ENTIRE `A.7` Extremis sliver stays inside the zero-slack $4 B^{2/3}$ band**!
   - **Outputs to Measure per Mod-12 Family (`E00..E10`):**
     - Exact `min M_bip^guard(E)` vs. `actual_min W(E)` (verify `100.0000%` exact zero slack across all 6 families!).
     - Whole-family 2nd-moment (`ls2`) and 4th-moment (`m4`) Laguerre–Samuelson floors, plus `mod-5`, `mod-7`, `mod-11`, and `mod-35` phase-child `ls2` and `m4` floors!
     - **MK.2 `Grouped_Lag_Gram` Exact Signed-Projection Audit on `M_bip^guard`:** Compute exact $S_c, D(P_c), D(B_c), D(P_c, B_c)$ (zero ghost-cofactor noise!) and track the dimensionless **signed-transport ratio** $\rho_c = \frac{D(P_c, B_c)}{\sqrt{D(P_c) D(B_c)}}$ and **margin slack ratio** $\frac{2 D(P_c, B_c) + D(P_c) + D(B_c)}{S_c^2 / (N_c - 1)}$ from `10! → 11! → 12!` — testing whether the strong negative periodic-vs-clipped cancellation (`D(P, B) < 0`) is a universal structural law or weakens with scale!
     - **100% Lag-Free Symbolic Bipartite `F7–F13` Gram Floor:** Compare exact symbolic diagonal variance vs. empirical variance (`var_emp / var_sym`) across `10! → 11! → 12!`.

### Decision Criterion / What Would Trigger Lean Hardening `H1` + `H4`
- If sliding $4 B^{2/3}$ zero-slack bands hold tightness $\le 1.15\times$ through $5 \times 10^7$ AND the `M_bip^guard` 4th-moment / `mod-5` / `D(P, B)` floors stay strongly positive and growing from `10! → 11! → 12!` on all 6 rails, we immediately crystallize `H1` + `H4` into Lean 4.36.

---

## Topic 2 (Priority #2 — Direct Attack on *"Why Is the MUR Bitmap Always True Across Every Prime Gap?"*): Minimal Backward Replay-Stencil Gap Placement, Owner-Diversity Obstruction Floors & Cross-Lag Clock Avoidance

### Mathematical Background & Why This Is #2
In [ForwardBitmapStepping.lean](../../Goldbach/Research/ForwardBitmapStepping.lean) (`replayed_hits_add_pven_losses`, `gap282_every_shift`) and `NSC-14B`:
- Every even target $E \in [P + 3, Q + 1]$ across a consecutive prime gap $(P, Q)$ of width $g = Q - P$ corresponds to shift $s \in [0, g/2 - 1]$.
- Fixing ANY backward prime stencil $J \subseteq \{j : P - 2j \text{ prime}\}$ embeds its exact gap-placement pattern into the low prefix $[3 + 2s,\; 3 + 2s + 2 j_{\max}]$ via $a_j(s) = 3 + 2(s + j)$. A zero-hit MUR target at shift $s$ forces **every single translate $3 + 2(s + j)$ ($j \in J$) to be composite simultaneously**!
- `NSC-14B` revealed two striking facts:
  1. Across ALL `12` record prime gaps from `g = 14` (`113..127`) through `g = 112` (`370,261..370,373`, `56` shifts), **just `2` to `5` fixed upper primes** cover `100%` of shifts (`11–12` shifts/prime; `gap282` needs only `7`!).
  2. Across ALL five small step widths $\Delta \in \{+2, +4, +6, +8, +12\}$, external LPF-owner persistence ($q \ge 5$) is **identically `0.0000%`**, and centered 4-slot blocks $B_i \cup B_{i+1} = (6i-1, 6i+1, 6i+5, 6i+7)$ are mutually pairwise coprime with directional $(2u, m - 2u)$ opposite-channel return clocks (`PythagoreanPentagonalAndCubicSpawningBridge.lean`).

### Exact Experiments for Codex to Crunch
1. **Experiment 2A — Complete Record-Gap Minimal Stencil & Short-Window Owner-Diversity Census (All Record Prime Gaps up to $10^9$, incl. $g = 154, 210, 282, 354, 464, 514, 652$):**
   - For every record prime gap $(P, Q)$ up to $10^9$ (or top 25 record gaps from standard maximal-gap list verified locally by segmented sieve around each $P$):
     1. Compute minimal backward prime stencil size $|J_{\min}|$ (greedy + exact/ILP check for small $|J|$) and its spatial span $D_J = 2 j_{\max}$ and max lower translate $L_{\max} = 3 + g - 2 + D_J$.
     2. Test **non-greedy deterministic stencil families** (zero search!): e.g., taking ALL upper primes in $[P - W_{\mathrm{back}}, P]$ for $W_{\mathrm{back}} = 2 g,\; 4 g,\; g \ln P,\; \sqrt{P}$ — how small can $W_{\mathrm{back}}$ be while guaranteeing $\min_{0 \le s < g/2} |J \cap \mathrm{shiftedOverlapHits}(P, s)| \ge 1$?
     3. **Short-Window Simultaneous Blocking Cost:** At the worst shift $s^*$ of each gap, take the translated lower footprint $A(s^*) = \{3 + 2(s^* + j) : j \in J\} \subseteq [3 + 2s^*, L_{\max}]$. Compute:
        - How many elements of $A(s^*)$ survive small wheels $W_{30}, W_{210}, W_{2310}$ (zero-oracle lower-arm property!)?
        - How many **distinct external LPF owners** $q > p_k$ MUST fire inside $[3 + 2s^*, L_{\max}]$ to block all surviving stencil elements simultaneously — comparing against:
          - Anti-Shield diameter exclusion ($D_J < 2 q_{\min} \implies$ each $q \ge q_{\min}$ hits **at most 1** stencil slot!),
          - Centered 4-slot pairwise coprimality & Mod-12 `12 q` same-rail stride,
          - Exact-depth $U(W_p)$ wavelet lock $[p^e p_{\mathrm{next}}, p^e p_{\mathrm{next}}^2)$ and Mahler smooth-run ceilings!
2. **Experiment 2B — Cross-Lag Ordered Clock-Avoidance & Centered 3-Coupling Transition Audit (`8! → 9! → 10! → 11!`, `W--, W-+, W++`):**
   - On the worst-case (minimum-$W$) lags of `8!`, `9!`, `10!`, `11!` (split strictly by `W-- (E04/E10)`, `W-+ (E00/E06)`, `W++ (E02/E08)`):
     - Measure exact `E → E + 2`, `E → E + 6`, `E → E + 12` **witness survival, release, and handoff matrices** (`PS09`/`PS10` `carried`, `rescued_by_owner_q`, `newly_blocked`).
     - Specifically test **Adjacent-Lag Coupling Lock:** When target $E_k = 6k - 2$ (`W--`) is at a local minimum, what happens to its exact neighbors $6k$ (`W-+`) and $6k + 2$ (`W++`) and $6(k+1)-2$ (`W--`, step `+6`)? Measure the exact fraction of blocked donors whose owners at $E$ are **arithmetically forbidden** from returning at $E + 2, E + 4, E + 6, E + 8, E + 12$ and measure how many distinct *new* owners must step in (`distinct-owner handoff load`)!
     - Run a **Minimum-Countercase Adversarial Packing Test (MK.2 Producer P5):** Given fixed donor bank $F$ on a `10!` tile, solve (or upper-bound via exact integer relaxation) the **maximum simultaneous composite cover** obeying: (i) Coset cell capacity $K_p^{\mathrm{Coset}}$, (ii) phase-filtered cross-owner $k_p k_q \le J_{p,q}$, (iii) `12 q` same-rail + 4-slot coprimality exclusion, and (iv) Guarded Fourth-Root Bipartite `A_mid × B_hi` edge cap — how tight does the combined `K_joint` ceiling get relative to $|F|$?

### Decision Criterion / What Would Trigger Lean Hardening `H3`
- Identify the exact structural threshold where **required distinct-owner handoffs** or **Anti-Shield short-window stencil capacity** forces a strictly positive survival floor without relying on `decide +kernel`, giving us the exact theorem statement to generalize `ForwardBitmapStepping.gap282_every_shift` cleanly under `LAW-5`.

---

## Topic 3 (Priority #3 — Geometry, Placement Order & Jesse's Euclidean/Lighthouse Fractions): Unified Two-Sided Gap-Placement Pincer `(oldB ∨ totB ∨ Q_M ∨ C_M ∨ 3D F_3)`, Terminating Newton Breakpoints & Euclidean `(Q, r)` / Mixed-Radix Lighthouse Coupling

### Mathematical Background & Why This Is #3
This topic bridges our `G2.33` geometric placement pincer (`PtolemyPythagorasEnergyPincerAndMomentFloor.lean`) directly to Jesse's active probe [01_euclidean_fraction_signatures_probe.py](../research_euclidean_fractions/01_euclidean_fraction_signatures_probe.py) and `DualCayleyEndpointDecoder.lean`:
1. **Two-Sided Gap-Placement Pincer & Terminating Newton Evolution (`NSC-10`, `NSC-14`, `NSC-15B`):**
   - `Q_M` (outward-weighted Pythagorean semicircle), `C_M` (inward-weighted Ptolemaic circle), and `3D F_3` (Euclidean cone lift) separate **identical unordered gap multisets** strictly by **physical gap placement** (`NSC-15B` showed `+18` rescues beyond `oldB` on `128`-tile pruned cells, splitting `5` `Q_M`-only and `5` `C_M`-only, confirming `oldB ∨ totB ∨ Q_M ∨ C_M ∨ F_3` is strictly stronger than any single criterion).
   - Meanwhile, `NSC-14B` verified $\Delta_M^3(Q_M^{\mathrm{int}}) = 0$ identically with **`0.0` physical catalog swaps per step** on a sparse late-owner tile at `M = 10,000` — raising the genuine question of whether **exact integer Bernstein / polynomial lower bounds across breakpoint-free intervals** can certify whole lag segments symbolically!
2. **Direct Structural Coupling to Jesse's Euclidean `(Q, r)` + Mixed-Radix Lighthouse System (`01_euclidean_fraction_signatures_probe.py`):**
   - Jesse's reciprocal pair identity $\frac{a + b}{ab} = \frac{1}{a} + \frac{1}{b} = \frac{E}{ab}$ IS identically $\frac{2}{H}$, where $H = \frac{2ab}{a+b}$ is the **exact Harmonic Mean** of our Pythagorean `(A, G, H, C)` right triangle and Ptolemaic circle point $z_M(r) = \frac{H}{C} + i\frac{g}{C}$!
   - Jesse's **Primorial vs. Squarorial Lighthouse termination laws** (`terminates iff max v_p(v_red) ≤ 1` vs. `≤ 2`) applied to reduced Cayley slopes $w = r/p$ (`den = p/g`), $v = r/s$ (`den = s/g`), and reciprocal target fractions $E/(ab)$ cleanly classify Exact Species (`P-A/P-B` squarefree $\leftrightarrow$ Primorial termination; `SQ-A` $\leftrightarrow$ Squarorial-only termination; `C-A`/higher $\leftrightarrow$ non-terminating in Squarorial)!

### Exact Experiments for Codex to Crunch
1. **Experiment 3A — Large-Scale Stage-1-Pruned `(oldB ∨ totB ∨ Q_M ∨ C_M ∨ 3D F_3)` Pincer & Greedy Cauchy–Schwarz Cardinality Scaling (`M = 10^5, 5×10^5, 10^6` + Legendre Shells `S = 10^4, 5×10^4, 10^5`):**
   - Build Stage-1-pruned upper catalogs $S_W$ for progressive lower-arm wheels $W \in \{210, 2310, 30030\}$ (zero upper-prime oracle!) across `16, 64, 128, 256`-tile spatial partitions on ALL 3 centered couplings `(W--, W-+, W++)`.
   - Measure:
     - Exact cell rescue rates for `count`, `oldB`, `totB`, `Q_M`, `C_M`, `3D F_3`, and their **union**;
     - Exact **Cauchy–Schwarz diminishing-capacity cardinality yield** ($\sum_{\text{tiles}} k_{\text{pincer}}$ vs. actual witnesses $W(E)$) on BOTH Goldbach targets and Legendre shells `(S^2, (S+1)^2)` (extending `NSC-10`'s `+481 / 1,101` at `S = 10,561` to `S = 50,000` and `100,000`!);
     - **Systematic Gap-Placement Asymmetry Metric:** On matched-count cells ($|R| = |S|$), measure the exact ratio $E_R / E_S$ and radial center-of-mass bias $\bar{r}(R) - \bar{r}(S)$ across `M = 10^5 → 10^6` — is there a systematic, quantifiable placement bias separating prime donors `R` from pruned rough semiprimes `S`?
2. **Experiment 3B — Terminating Newton Breakpoint-Interval Distribution Across Real `J1` Phase Branches:**
   - Across `100` consecutive MUR steps ($M \mapsto M + 1$ and $M \mapsto M + 3$ and $M \mapsto M + 105$) at `M = 10^4, 10^5, 10^6`, measure on tiles of widths `500, 2310, 10000`:
     - Exact distribution of **breakpoint-free run lengths** (steps between membership/order swaps in $R(M)$ and $S(M)$);
     - Whether the degree-2 (`Q_M^{\mathrm{int}}`) / degree-4 (`Q_M^{\mathrm{anch}}`) exact integer polynomial deficit $\Delta(M) = E_S(M) - E_R(M)$ stays strictly positive across entire breakpoint-free runs via exact integer Bernstein coefficients — OR honestly document if breakpoint frequency grows too fast ($O(1)$ steps per swap) for interval-level polynomial certification!
3. **Experiment 3C — Pure-Discrete Euclidean `(Q, r)` & Mixed-Radix Lighthouse Coupling on Goldbach `(A, G, H, C)` & Cayley Endpoints (Zero-Float Extension of `01_euclidean_fraction_signatures_probe.py`):**
   - For Goldbach pairs & composite-mirror pairs $(a, b)$ with $a + b = E = 2M$ across $M \in [1000, 1060]$ and $M \in [10000, 10020]$:
     - Run exact Euclidean `(Q, r)` continued-fraction chains (`euclidean_qr_chain`) and Primorial / Squarorial / Factorial Lighthouse signatures (`mixed_radix_signature`) on:
       1. The reciprocal harmonic fraction $\frac{E}{ab} = \frac{1}{a} + \frac{1}{b} = \frac{2}{H}$,
       2. The Cayley slopes $w = \frac{r}{b}$ and $v = \frac{r}{a}$,
       3. The Ptolemaic circle rational coordinates $\left(\frac{ab}{M^2 + r^2},\; \frac{2Mr}{M^2 + r^2}\right)$.
     - Verify `100%` exact **Primorial vs. Squarorial Exact-Species Separation** (`PA-PA` & squarefree `P-B` vs. `SQ-A` vs. `C-A`) AND check whether:
       - the **Kempner factorial depth $K(\mathrm{den}(E/(ab)))$** cleanly isolates prime endpoints ($K = \max(a, b)$ when $a, b$ are prime vs. strictly smaller $\mathrm{GPF}(ab) \ll b$ for smooth/low-GPF composites!), and
       - the **modular Gaussian pole condition** $z_M(r) \equiv \pm i \pmod q$ ($0$ denominator poles for inert $q \equiv 3 \pmod 4$, `2` poles for Pythagorean $q \equiv 1 \pmod 4$) accelerates Stage-1 catalog pruning on `E00..E10`!

---

## Deliverable Checklist Expected Back From Codex

For each of the 3 topics (`T1`, `T2`, `T3`), return inside `ExactFlickerTheorem/research/Codex_GapPlacement_Batch1/`:
1. **Reproducible pure-stdlib (or clearly documented) Python scripts** (`t1_wide_band_bipartite_scaling.py`, `t2_replay_stencil_and_clock_avoidance.py`, `t3_gap_placement_pincer_newton_lighthouse.py`) supporting `--prospective-only` vs. `--audit` modes and verifying byte-identical prospective outputs.
2. **Saved JSON receipts + summary CSVs** with exact integer counts, per-rail (`E00..E10`) & per-coupling (`W--, W-+, W++`) breakdowns, and `0` soundness violations asserted.
3. **One concise `REPORT_Codex_GapPlacement_Batch1.md`** explicitly stating:
   - What scaled cleanly as $X, M, N!$ grew,
   - What degraded or hit a structural wall (honest guardrails!), and
   - Which of Antigravity's four Lean kernel hardenings (`H1` Wide-Band $4 B^{2/3}$ Guarded Bipartite + Gap Cap, `H2` Unified Tile-Level Burau/Ptolemy/Pythagoras Gate, `H3` `SignedPvenFoldLedger` Clean Promotion + `0%` Owner Persistence + Stencil Cover, `H4` `A.7` Extremis Moment & `D(P, B)` Transfer) has the strongest verified asymptotic leverage to formalize first.
