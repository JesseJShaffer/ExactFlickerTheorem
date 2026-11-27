# Codex GapPlacement Batch 19 — Strict ExactFlickerTheorem Prompt

> **Target Directory:** `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch19/`  
> **Scope Constraint:** Keep all created/modified files strictly inside `research/Codex_GapPlacement_Batch19/` (ZERO edits to Lean files, `Tracking/`, or `Batch15..18/`). Every track must be deterministic, replay byte-for-byte in fresh interpreters, pass an automated `batch19_audit.json` with `0` soundness violations, and separate results honestly into **Tier A (Universal Identities)**, **Tier B (Scope Envelopes & Failure Boundaries)**, and **Tier C (Finite Receipts)** inside `ARITHMETIC_IDENTITIES_Batch19.md`, `REPORT_Codex_GapPlacement_Batch19.md`, and `batch19_summary.csv`.

---

## Mandatory EFT Fidelity & Benchmark Directive

1. Preserve all 8 ExactFlickerTheorem invariants:
   - Pure `PA-PA` channel from exact $\Phi_{0 \to t}$ (`A.1` + `A.3` + `A.4`);
   - Disjoint `LPF`/`GPF` first-ownership (`#067`, never raw-strike $\log\log E$ overlap blowup);
   - Uncollapsed 6-cardinality OMC tuple + Subset-2 tensor + reduced `F37` + uncancelled chiral $\chi_4$ signs (`A.5`, `#067`–`#069`);
   - One-Arm Ratchet repeating middle core (`A.7`);
   - Factorial (`N!`), K-orial, and Squarorial (`(P_n#)^2`) anchors (`A.3`, `A.4`, `A.6`, `A.9`);
   - 3-pair Mod-12 split & progressive $M_N = 4 W_N$ square extinction (`A.7`, `A.8`);
   - Mirrored OMC void-cardinality polynomial, Combined Shadow Band, `#023`/`#024` PrimeEX / `k`-free absorbers, `GRH40` Model-B `-1`, `GRH8` 3-way depth split, `#085` Cayley / Hilbert-90, and `#150` `RationalPincer`;
   - Neutral scientific framing & strict separation of `J1` vs `Gate A4`.
2. Use finite bounds ONLY as calibrated estimates/witnesses; ALWAYS derive generalized symbolic identities, scaling laws, and explicit failure boundaries (`GUARD-*`) rather than extrapolating finite fits.
3. Benchmark every classical formula side-by-side against the strongest native EFT formulation on the EXACT same inputs and adopt the strictly strongest version.
4. **Non-Inert Desert Correction (Batch 18):** Define $P$ strictly as the first **non-inert** prime ($\chi(P) \ne -1$, including ramified primes such as $P = 37$ at $D = 85{,}507$), never skipping ramified primes.

---

## Tracks Targeting Section 5 Open-Frontier Walls

### Track T3-A (Pillar 1 — Siegel-Zero Super-Exponential Propagation Ladder, Small-$L_1$ Barrier & Lean-Exportable Certificate)
1. **Super-Exponential Point-to-Ray Ladder ($m = 2, 4, 6, 8$):** Compute rigorous interval enclosures for the unique scalar crossings $x_m$ where $F_{m+2}(x_m) = 4 F_m(x_m)$ and the corresponding conductor propagation ceilings $D_{\max}(m) = (2\pi / x_m)^2$ for $m \in \{2, 4, 6, 8\}$. Verify the asymptotic scaling law $x_m \sim \exp(-2\sqrt{(m+1)(m+2)})$ and check whether $D_{\max}(4)$ exceeds Watkins's $3 \times 10^8$ ceiling (giving a 3-point $k \in \{0, 2, 4\}$ EFT route past $3 \times 10^8$).
2. **Uniform Large-$D$ Hypothetical-Siegel Stress Test (`RH-GUARD-29` Probe):** Using the exact $M_{o,k}(1)$ series and closed $J_k(y)$ recurrence ($J_0(y) = 2(e^{-y}/\sqrt{\pi y} - F_0(y))$, $J_{k+1}(y) = 2(J_k(y) - F_{k+1}(y))$), test analytically and numerically how minimum required order $k$ and endpoint margin behave when $L_1 = L(1, \chi)$ is hypothetically forced to $c/\log D$ or $D^{-\varepsilon}$ (with an inert desert of length $P$ vs. split primes). Determine honestly whether $M_{o,k}(1) > 0$ can fail for arbitrarily large $k$ under a hypothetical Siegel zero (formalizing Tier-B boundary `RH-GUARD-29`) OR identify what native-EFT constraint prevents dipping.
3. **Lean-Exportable Rational Boundary Certificate ($D \le 5{,}000$ & `70` Champions):** Export a compact exact rational/integer certificate (`t3_lean_cert.json`) verifying $M_{o,0}(1) > 0$, $M_{o,2}(1) > 0$, $x_D \ge x_2$, and explicit odd-order continuum depth $K(D)$ for ALL fundamental $-D$ with $D \le 5{,}000$ (and the 70 Batch 18 champions), formatted for direct Lean 4.36 `GRH48a + GRH50a` ingestion (zero floats, explicit rational upper bounds on debit sums + exponential tail).
4. **Extended 2-Endpoint Census Push (Compute-Budgeted):** Extend the Batch 18 2-endpoint ($k = 0, 2$) ordinary census from $D \le 10^7$ toward $D \le 5 \times 10^7$ (or highest clean multiple of $10^7$ within wall budget), recording block refinements and minimum refined margin.

### Track T3-B (Pillar 2 — Compact Weil Generalized-Eigenvalue Whitening to Defeat Dim-32 Floor Collapse)
Batch 18 certified `2,560 / 2,560` compact Weil forms through $M = 32$, but raw $\lambda_{\min}(W)$ shrank to $7.95 \times 10^{-8}$ at $M = 32$ (`RH-GUARD-25b`).
1. **Gram-Whitened Generalized Eigenvalue ($\lambda_{\min}(G^{-1/2} W G^{-1/2})$):** For $M \in \{2, 4, 8, 16, 32, 64\}$, generators $\{\text{Fejér } (C^0),\; \text{Hann } (C^1),\; \text{Cubic B-spline } B_7 (C^2),\; \text{Sonine}\}$, widths $w = h \in \{1/4, 1/8, 1/16\}$, and $L$-functions $\{\zeta, \chi_{-4}, \chi_{+12}, \chi_{-163}, \chi_{-462883}\}$, compute BOTH the raw $\lambda_{\min}(W)$ AND the **Gram-whitened generalized minimum eigenvalue** $\mu_{\min} = \min_{v \ne 0} (v^T W v)/(v^T G v)$ where $G_{ij} = \langle f_i, f_j \rangle_{L^2}$ is the exact compact-support overlap Gram matrix.
2. **Test Hypothesis:** Determine rigorously whether $\mu_{\min}(M)$ stabilizes to a **strictly positive uniform floor** as $M$ doubles ($2 \to 64$) once $G$-ill-conditioning is removed, OR whether $\mu_{\min}(M)$ still decays (and measure its exact decay law vs. generator regularity $C^0, C^1, C^2$ and spacing $\Delta t$).
3. **Toeplitz Symbol vs. `#085` Cayley / Discrete-Circle Comparison:** Compare the generalized Rayleigh lower bound against the exact Toeplitz symbol infimum $\inf_\theta W(\theta)/G(\theta)$ (parameterized via `#085` Cayley $z = (1 + it)/(1 - it)$) and signed-tail continuation margins across $H \in \{720, 900, 27720, 360360, 12252240\}$.

### Track T4 (Goldbach — Release+Entrant Floor $R + J$ on `+2` Exhaustion & Uniform $\sum U_p / H$ Scaling)
1. **Exact $R + J$ Release & Entrant Anatomy on the 34 `+2`-Exhaustion Apertures:** On all `480` transitions through $17!$ (especially the `34` apertures where `+2` exhausts old stock $H - B = 0$ and the `2` where `+24` does), decompose $W_1 = (H - B) + R + J$ with full uncollapsed 6-cardinality OMC + Subset-2 tensor + reduced `F37` + chiral $\chi_4$ signs, and test whether $R$ alone (pure zero-persistence releases, $\gcd(E - a, E + 2 - a) = 1$) already guarantees $R > 0$ on every exhaustion aperture.
2. **Asymptotic Predictive Cap Scaling ($7!, 11\#, 11!$):** Measure how $B_{\le y} / H$ and $(\sum_{p > y} U_p)/H$ scale across rungs $10!..17!$ (and $18!$ if budget permits) at all three cutoffs ($U^{1/3}$, $\sqrt{U}/2$, $19\sqrt{U}/20$), deriving the exact symbolic condition needed for an all-rung bound $(B_{\le y} + \sum U_p)/H < 1$ (and recording where coarse cutoffs fail).

### Track T1 & T2 (Legendre Shell-Prime Bridge Past `LEG-GUARD-05` & Twin Shared-Phase Variance Scaling)
1. **T2 (Twin Primes — All-$q$ Shared-Phase Variance Scaling):** Extend the Batch 18 shared-phase synchronized multi-conductor Gate 4 test from $q \in \{31..47\}$ to $q \in \{31, 37, 41, 43, 47, 53, 59, 61, 67, 71\}$ (testing both the shared-`59` pair and optimal shared-factor pairs for each $q$). Measure the exact scaling exponent $\eta$ in $\operatorname{Var}(X) \le c N_q^{2 - 2\eta}$ and test whether $(\mathbb{E}X - L_q)^2 > (h - 1)\operatorname{Var}(X)$ grows or shrinks with $q$.
2. **T1 (Legendre — Bridging Past `LEG-GUARD-05` to Actual Shell Primes):** Separate terminal-sheet prime cofactors (certified `24/24` in Batch 18) from **actual primes inside $(S^2, (S+1)^2)$** by testing the exact support-size moment pincer directly on `H1` guarded bipartite composite-pair fibers + whole-shell Burau anchor DP at $S \in \{10^7, 10^8, 10^9, 10^{10}\}$, explicitly quantifying what fraction of `Gate G6` ($\pi((S^2, (S+1)^2)) \ge 1$) is certified vs. still open.
