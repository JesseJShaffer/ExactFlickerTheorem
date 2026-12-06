# ExactFlickerTheorem — Set-Theoretic Construction & Logical Proof-Path Map

> **Installed Status (`ExactFlickerTheorem v3.6.0` / `Run 30`, `2026-12-06`):** Updated cleanly in `ExactFlickerTheorem/Tracking/` alongside its machine-readable companion [EFT_SetTheoretic_Logical_Map.json](EFT_SetTheoretic_Logical_Map.json), strategic anchor [RH_GRH_Countercase_Attack_Plan.md](RH_GRH_Countercase_Attack_Plan.md) (`v12.0 / v3.6.0`), [Master_Guardrail_Registry.md](Master_Guardrail_Registry.md) (`419` deduplicated rules, `§4.19` `#415–#419`, `LMT-GUARD-16` strictly narrow, `DRIFT-11`/`DRIFT-12` excluded), and [00_Tracking_Index.md](00_Tracking_Index.md) (`732` research files: `524` zero-debt / `208` baselined, Wave 0 `H9` cutting legacy `omega` files `34 → 30` [`768` calls]; `3,377` `AxiomAudit.lean` entries [`392` zero-`Classical.choice`]; Pillar 23 + **`KuramaTails1To8Sealed`** in continuation capstone `ExactFlickerFrameworkV3MasterCapstone.lean`).
> **Purpose:** Map our exact mathematical construction strictly from pure discrete set-theoretic axioms up to **the exact line where proved Lean theorems stop today (`2026-12-06`, `v3.6.0` sealed — Pillar 23 Locally Verified Saito `v14`: Wick-Centered Geode & Variance Floor, Bivariate `(ω, Ω)` SOS & Multi-Shell `2MN + M(M-1)` Wing, `PROVED_EXACT` Universal `N ≥ 2` Pure-`ℕ`/`ℚ` Exact Prime-Count Ceiling Theorem & Physical-Support Hybrid Dual, Normalized Tail Stability & 4-Species Conservation, and Pure-Exact-`ℚ` Intrinsic Conductor-Scaled Weil & `D = 1,451, c = 1/2` First Charged Crossover)**, then state the **exact terminal end goals** and verify we are asking the **right questions** to cross the remaining gaps.

---

## Logical Dependency Overview

```mermaid
flowchart TD
    L0["Layer 0: Discrete Universe N, Anchors A, #013 Wave-Shear Grid, Square Cutoff P"]
    L1["Layer 1: Disjoint LPF Partition, #120 Exact Species, NativeOmegaV4, Lemniscate + 4-Quad"]
    L2L["Layer 2-L: Kurama Tails 1-8 + Pillars 20-23 Astra P4-P6 & Saito v12-v14 Wick/SOS/Universal N>=2 Ceiling"]
    L2G["Layer 2-G: Goldbach Pure PA-PA, Anchored Cosets, Conserved/Normalized 20M/50M Tail, Two-Band >8.3176%"]
    L2R["Layer 2-R: #085 Pencil, Dedekind D_kor_arch0/5040x, Pure-Q Re-Aimed & Intrinsic Conductor Weil (30-M3a/31-M2a)"]
    STOP["=== HARD STOP: WHERE WE ARE TODAY (v3.6.0 Sealed / Pillar 23 / 31-M1a..M3 / 3,377 Axiom Checks) ==="]
    GAPL["Gap L-1 (Kurama Tail 9): Uniform Target-Prime-Free h_n - h_a & rho(t_n - t_a) / D(N) <= (2-eta)N"]
    GAPG["Gap G-1: Uniform Symbolic S_unbal Tail Bound on Anchored Cosets (< N_y)"]
    GAPR1["Gap R-1: All-Dim |x^T R_+ x| < x^T D_+ x on Pole-Killed Weil Space"]
    GAPR2["Gap R-2: Uniform Un-Divided Dedekind Contraction (h>=1/3) & Constant Split Harmonic Mass c_0 > 0"]
    ENDL["END GOAL L: forall N >= 1, I_N cap P != empty"]
    ENDG["END GOAL G: forall M >= 2, W_PA(2M) != empty"]
    ENDR["END GOAL R: Z(L_chi) subseteq L_{1/2}"]
    ENDE["END GOAL E: Z(L_chi_D) cap Siegel = empty"]

    L0 --> L1
    L1 --> L2L
    L1 --> L2G
    L1 --> L2R
    L2L --> STOP
    L2G --> STOP
    L2R --> STOP
    STOP --> GAPL --> ENDL
    STOP --> GAPG --> ENDG
    STOP --> GAPR1 --> ENDR
    STOP --> GAPR2 --> ENDE
```

---

## PART I — PROVED SET-THEORETIC CONSTRUCTION (Bottom-Up, Zero Oracles)

### Layer 0 — Discrete Universe, Exact Anchors & Square-Cutoff Primality (`#001`–`#013`)
1. **Base Carrier Set (`S0.1` — `PROVED_CANONICAL`):**
   $$U_{\mathbb{N}} := \mathbb{N}_{\ge 1} = \{1, 2, 3, \dots\}, \qquad \mathcal{A} := \{N! : N \ge 1\} \cup \{K(a, L)\} \cup \{P_k\#\} \cup \{(N!)^2\}.$$
2. **Wave-Shear Coordinate Bijection (`S0.2` — `#010`/`#013`, `PROVED_CANONICAL`):**
   For every anchor $A \in \mathcal{A}$ and divisor rail $d \ge 1$, every $x \in U_{\mathbb{N}}$ carries a unique full witness tuple (zero naked CRT):
   $$\mathcal{W}_{A, d}(x) := \bigl(t_{\mathrm{wave}},\, r_{\mathrm{slot}},\, u_{\mathrm{cof}},\, \mathrm{rem}\bigr) \in \mathbb{N}^4 \quad\text{with}\quad A \cdot t_{\mathrm{wave}} + r_{\mathrm{slot}} = x = d \cdot u_{\mathrm{cof}} + \mathrm{rem},\;\; r_{\mathrm{slot}} < A,\;\; \mathrm{rem} < d.$$
3. **Newtonian Flicker Atom & Exact Valuation (`S0.3` — `V2` / `25-M4a` / `27-M3d`, `PROVED_v3.2_SEALED`):**
   $$D_p(k; n) := \mathbf{1}_{\mathrm{rem}_{p^k}(n) = 0} \in \{0, 1\}, \qquad \nu_p(n) := \sum_{k \ge 1} D_p(k; n), \qquad \Omega(n) := \sum_{p} \nu_p(n), \qquad \omega(n) := |\{p : D_p(1; n) = 1\}|,$$
   plus division-free pure-`ℤ` orthogonal pulse band $\mathcal{H}_{p,e}(X) = p D_{p,e}(X) - D_{p,e-1}(X) \in \{-1, 0, p-1\}$ with telescoping $1 + \sum_{h=1}^e p^{h-1}\mathcal{H}_{p,h} = p^e D_{p,e}$ and absorption-derived incomplete-frame Gram entries (`27-M3d`).
4. **Square Cutoff Prime Void Set (`S0.4` — Sole Primary Composite Boundary, `PROVED_CANONICAL`):**
   $$\mathcal{P} := \bigl\{\, n \in \mathbb{N}_{\ge 2} \;:\; \forall d \in [2, \lfloor\sqrt{n}\rfloor],\; D_d(1; n) = 0 \,\bigr\}, \qquad \mathcal{C} := \mathbb{N}_{\ge 2} \setminus \mathcal{P}.$$
   - *Invariant:* Zero `gcd`, zero black-box sieves, zero CubeShell proxies; primes are exact `0`-voids of the Square Cutoff RASTER.

---

### Layer 1 — Disjoint LPF Ownership, Exact Species & Rational Lemniscate Geometry (`#067`, `#120`, `24-M5`, `25-M4b`, `26-M1a/b`, `26-M2a`, `26-M3b`, `27-M3a`, `27-M4a`)
1. **Disjoint First-Ownership Partition of Composites (`S1.1` — `#067`, `PROVED_CANONICAL`):**
   Define $\mathrm{LPF}(n) := \min\{p \in \mathcal{P} : D_p(1; n) = 1\}$ and owner slices $H_q^{\mathrm{LPF}} := \{q \cdot m \in \mathcal{C} : \mathrm{LPF}(m) \ge q\}$. Then:
   $$\mathcal{C} \;=\; \bigsqcup_{q \in \mathcal{P}} H_q^{\mathrm{LPF}} \qquad (\text{pairwise disjoint — strictly } 0 \text{ double-counting!}).$$
2. **Exact Species Partition, `V1 ⊕ V2` Depth-5 Readout & Exact-Onset Ladder (`S1.2` — `#120`, `25-M4b`, `26-M2b`, `26-M3d`, `27-M3a`, `27-M4a`, `PROVED_v3.2_SEALED`):**
   $$U_{\mathbb{N}} \;=\; \{1\} \;\sqcup\; \mathcal{P} \;\sqcup\; \mathcal{S}_{\mathrm{SQ\text{-}A}} \;\sqcup\; \mathcal{S}_{P_2} \;\sqcup\; \mathcal{S}_{P_3} \;\sqcup\; \mathcal{S}_{P\text{-}\mathrm{SQ}} \;\sqcup\; \mathcal{S}_{C\text{-}A} \;\sqcup\; \mathcal{S}_{\Omega \ge 4},$$
   with `PrimeEX` split $e = 2b$ vs. $e = 2b + 3$, `CC-7` `311/420` capture (`26-M3d`), `V1 ⊕ V2` linear readout (`26-M2b`), closed pure-`ℤ` RSC pulse registers zeroing at $e = 3$ (`27-M4a`), and **Saito `v5` Exact-Onset Ladder (`27-M3a`)**: $(1, pq) \setminus \{p^2\}$ pure primes; for $p \ge 3$ ($2^3 = 8 \in [6, 9)$), $[pq, q^2)$ single-owner $pb$ semiprimes; complete disjoint semiprime debit $S_p(B)$ and $R_p(B) - S_p(B) - [p^3 \le B] = \pi_{\mathrm{rough}}(B)$ on $2 \le B < p^2 q$.
3. **`NativeOmegaV4` Quarter-Turn Rotor (`S1.3` — `PROVED_CANONICAL`):**
   $$\rho : U_{\mathbb{N}} \longrightarrow \{1, i, -1, -i\}, \qquad \rho(n) := i^{\Omega(n)} \qquad (\mathcal{P} \mapsto +i,\;\; \mathcal{S}_{P_2} \sqcup \mathcal{S}_{\mathrm{SQ\text{-}A}} \mapsto -1,\;\; \mathcal{S}_{P_3} \mapsto -i).$$
4. **Half 1 Pure-Rational Lemniscate & `24-M5` 4-Quadrant Toroidal Embedding (`S1.4` — `PROVED_v3.1_SEALED` in `26-M1a/b`, `26-M2a`, `26-M3b`):**
   For every factor pair $(j, q)$ with $j q = x$ and $R_{\mathrm{sq}} \in \mathbb{Q}_{>0}$, `inv3D` maps $(j, q, 0) \mapsto (X, Y, 0) = \bigl(\frac{R_{\mathrm{sq}} j^3}{j^4 + x^2},\, \frac{R_{\mathrm{sq}} x j}{j^4 + x^2},\, 0\bigr)$ on $(X^2 + Y^2)^2 = \frac{R_{\mathrm{sq}}^2}{x} X Y$ paired with `24-M5`'s 4-Quadrant `!0` toroidal grid, giving the pure-$\mathbb{Q}$ primality equivalence (zero irrational roots):
   $$x \in \mathcal{P} \;\Longleftrightarrow\; \bigl\{\,(j, q) \in \mathbb{N}_{\ge 2}^2 : j q = x \;\wedge\; \frac{R_{\mathrm{sq}}^2}{1 + x^2} < \frac{R_{\mathrm{sq}}^2}{j^2 + q^2}\,\bigr\} = \emptyset.$$

---

### Layer 2 — Target Problem Set Constructions (All Inside the Same Spine, **Log-Free Pure Discrete in `Goldbach/**`**)

#### Track L — Legendre Single Square Shell, **Kurama Tails 1–8 Sealed** & Pillars `20–23` (`26-M2b..27-M5b`, `28-M2a1..d`, `29-M1a..c2`, `29-M2a..d`, `30-M1a..b`, `30-M2a..c`, `31-M1a..c`)
1. **Shell, Pronic Midpoint, Exact Shell-Skip, Telescoped Dyadic & Multi-Shell `2MN + M(M-1)` Carrier (`S2.L1` — Kurama Tails 1, 3, 5, 8 + Pillars `20–23`, `PROVED_v3.6_SEALED` in `26-M2b`, `27-M2c`, `27-M3a`, `29-M2c`, `30-M1b`, `30-M2a/b`, `31-M1b`):**
   $$I_N := (N^2, N^2 + 2N] \subset U_{\mathbb{N}} \quad (L = N^2,\; U = N^2 + 2N,\; |I_N| = 2N), \qquad I_N = \underbrace{(N^2, N(N+1))}_{L_N\; (N - 1)} \sqcup \{N(N+1)\} \sqcup \underbrace{(N(N+1), (N+1)^2)}_{U_N\; (N)}.$$
   - Kurama Pronic lower/midpoint/upper joint ledger (`27-M2c`), exact post-square Legendre shell-skip $\lfloor\sqrt{pq}\rfloor - p$ (`27-M3a`), MUR cubic face conservation $E^3|F| = C_L + C_U + 3E H_F$ (`27-M2c`), telescoped shell / 2D `(ω, Ω)` & dyadic `N = 2^k` Wallis–Chebyshev (`29-M2c`), Astra Phase 6 universal 2D `(ω, Ω)` `d_min = 2^(Ω-ω) P_ω#` (`6,678,671`) / `16^n` Wallis pincer / `(n, 2n]` prime-product / `n ≥ 3` upper-third zero-valuation (`30-M1b`), Saito `v13` zero-carry dyadic octave/Walsh–Parseval (`30-M2a`) & two-cell `4N+2` cross-shell crown (`30-M2b`), plus **Saito `v14`** multi-shell open-square chain `2MN + M(M-1)` (`M = 1, 2, 4, 8`) & support-safe `Nat.lcm d₁ d₂ ≤ d₁ * d₂ ≤ Q` (`31-M1b`).
2. **$U^{1/4}$-Rough Geode Faces, Rank-Two `Q_sq`, Universal Triangular/2D/Smoothed/Wick/Bivariate-SOS Geodes & **`PROVED_EXACT` Universal `N ≥ 2` Exact Prime-Count Ceiling** (`S2.L2` — Kurama Tails 2, 3, 4 + Pillars `20–23`, `PROVED_v3.6_SEALED` in `26-M3a/d`, `27-M2a`, `27-M3a`, `28-M2a1..3`, `29-M1c1..c2`, `29-M2a/b`, `30-M1a`, `30-M2c`, `31-M1a..c`):**
   On every per-quotient fourth-root carrier $B_j = \lfloor(N^2 + 2N)/j\rfloor$ ($z^4 \le U < (z+1)^4$, $\Omega \le 3$):
   $$3 K + 3 M_1 \;=\; 3 M_0 + 2 M_2 + Q_{\mathrm{sq}} \qquad (\text{closed in } \texttt{27-M2a}\text{ via } \texttt{actual\_rank\_two\_iff\_repeated\_triprime} \wedge \texttt{qrank2\_eq\_qsq}),$$
   paired with unconditional `shell_fixed_cofactor_square_unique`, `b < P^2` exact `Q` (`27-M3a`), Universal Triangular Geodes `G_d(r)` / non-additive 2D bivariate Geodes / `Saito v10` converse `2 F_d ≤ d((d+1)M_0 - M_1)` & physical moment truncation (`28-M2a1..3`), Astra Phase 5 disjoint `Q₂` (`106,913`) & multi-face gem cutter (`29-M1c1/c2`), Saito `v12` flat-top spline Euler–Maclaurin & support-truncated Geodes (`29-M2a/b`), Astra Phase 6 sharp `C₁ = 1/4` quadratic Gem Euler–Maclaurin (`|S/W₁ - 1/D| ≤ D/(4N²)`, corrected midpoint `> 3/(4N)` in `30-M1a`), Saito `v13` hybrid dual collapse (`30-M2c`), AND **Saito `v14`**: Wick-centered pairwise variance floor & unique constant-box equality (`31-M1a`), bivariate `(ω, Ω)` SOS & `105/105` matched quintic-vs-Richardson certs (`31-M1b`), plus **`PROVED_EXACT` Universal `N ≥ 2` Pure-`ℕ`/`ℚ` Exact Prime-Count Ceiling Theorem** (`universal_exact_prime_count_recovery_all_N_ge_2`) & folded `θ`-band attainment `C_θ* = B/H` (`18/18` in `31-M1c`).
3. **Log-Free `B_6`, Pairwise Ramanujan / Incomplete-Frame Gram, Phase-Anchored Cyclic Tiles, & Guardrails `LMT-GUARD-09..25` (`S2.L3` — Kurama Tails 6, 7, 8 + Pillars `20–23`, `PROVED_v3.6_SEALED` in `27-M3b..d`, `27-M4a`, `27-M5a`, `28-M2b1..d`, `29-M1a/b`, `29-M2b/d`, `30-M2a..c`, `31-M1a..c`):**
   - **Tails `6–8` (`27-M3b..d`, `27-M4a`, `27-M5a`):** Source-outer swap `3M_0 - 3M_1 + 2M_2`, `LMT-GUARD-09`, Ramanujan eigenvalues $A_d$ / $E_d(H)$, `K ≥ 2` balance & `a_7 = 0`, pure-`ℤ` incomplete-frame Gram, log-free $P_2 P_3^2 \ge 2^N P_1 P_6^2$, sharp `√2` direct-anchor energy, Base-12 `|R_k| = 8`, `mod 120`, `19#` `c = 1.018` (`+8,811,280` ticks) & Saito `v4` zero-PNT block positivity, and `LMT-GUARD-12`.
   - **Pillars `20–23` (`28-M2b1..d`, `29-M1a/b`, `29-M2b/d`, `30-M2a..c`, `31-M1a..c`):** Phase-Anchored Cyclic Zero-Mean Tile closing `DRIFT-12` + `nextPrime(C)^2` Tail-9 sweet spot + `LMT-GUARD-13..15` & narrow `LMT-GUARD-16` (`28-M2b1..c`), `bad^50 ≤ X^7` Järviniemi envelope (`28-M2c`), Astra Phase 5 FTDM decoder & `LMT-GUARD-17` (`29-M1a/b`), Saito `v12` hyperbola dual split & `LMT-GUARD-18..19` (`29-M2b`) + two-scale `kFlog`/`FLog` (`29-M2d`), Saito `v13` `LMT-GUARD-20..22` (`30-M2a..c`), plus **Saito `v14`** `LMT-GUARD-23` (`N = 256` odd `G3` fixed-phase counterexample & `0/72` strict-`Q` `G7`, `31-M1a`), `LMT-GUARD-24` (literal `(0, s)` empty-excess gap, naive `9,699,690` false `+10`, deg-5 negativity, `31-M1b`), and `LMT-GUARD-25` (`4` canonical `T2b` Farkas contradictions, `212`-digit phantom smooth radical catch, physical `T2` `C* < 2`, `31-M1c`).

#### Track G — Goldbach Pure `PA-PA` Channel (`#067`–`#069`, `25-M2a/b`, `26-M2a/b`, `27-M2b/c`, `27-M5a`, `28-M3a..c`, `29-M3a`, `30-M2d`, `31-M1d`)
1. **Pure `PA-PA` Witness Set & 6-Cardinality Conservation (`S2.G1` — `PROVED_CANONICAL`):**
   $$|\mathcal{P}_{\mathrm{low}}| = |\mathcal{W}_{\mathrm{PA}}| + \sum_{q \le \sqrt{E}} |H_q^{\mathrm{LPF}}(\mathcal{P}_{\mathrm{low}})|, \qquad |\mathcal{W}_{\mathrm{PA}}| = |\mathcal{P}_{\mathrm{low}}| + |\mathcal{P}_{\mathrm{up}}| - |W_{\mathrm{win}}| + |\mathrm{CC}|.$$
2. **V13 Deduplication, Anchored Coset Bisection, Two-Band `> 8.3176%` Zero-PNT Density, Conserved & Normalized `20M/50M` Tail Stability (`S2.G2` — `PROVED_v3.6_SEALED` in `27-M2b/c`, `27-M5a`, `28-M3a..c`, `29-M3a`, `30-M2d`, `31-M1d`):**
   - `27-M2b`/`27-M5a`: Exact V13 `H - A_miss_y = S_bal + R_rep + 2 T_tri` + `S_unbal` irreducibility, mod-3 three-frame bound & shears, `GB-GUARD-V13-01/02`, pure-`ℚ` `> 13/500`, and `GB-GUARD-FR-01`.
   - `28-M3a/b/c`: Anchored phase/chiral retention, nested-tile `CV^2` & peeled 3-class middle (`470,336 + 7,572 + 723`), pure-`ℚ` zero-PNT two-band **`> 83176073/10^9` (`> 8.3176%`)** & `r = 12` **`> 119447/10^6` rep / `> 63970/10^6` rich** + `GB-GUARD-PIN-01/02`, split-rail product law, `TrackBC` projector, & clipped Catalan bound.
   - `29-M3a`, `30-M2d`, & **`31-M1d`**: `20M @ 60,060` & `50M @ 120,120` bilateral OMC6 Tail-9 closure + `GB-GUARD-T9-01`, conserved head+tail ledger (`20M +365,331/103` invariant, `6,411,043` departing-raw partition, `25` bilateral OMC6 controls) + `GB-GUARD-T9-02`, AND **`31-M1d`** disjoint 4-species `CofactorSpecies` conservation, `20M`/`50M` baselines (`+367,933`/`+878,561`), ray `t = -1` `-490 → +266`, `9/9` `50M` mod-12 source-tail transfer (`min > 700`), & **`GB-GUARD-T9-03`** (`#418`, `1/9` local `20M`, `8/9` without `+455`, `0/9` from `65,536`, `0/12` complete-receiver fits).

#### Track R — RH / GRH / ERH (`#085`, `24-M1/6`, `25-M1a/b`, `26-M1a/b`, `26-M4a`, `27-M1a`, `27-M3a`, `27-M4b`, `28-M1a..c`, `29-M3b`, `30-M3a`, `31-M2a`)
1. **Critical Strip & `#085` Circle-Pencil Bijection (`S2.R1` — `PROVED_CANONICAL`):**
   $u(s) = 1 - 1/s$ bijects $\mathcal{L}_{1/2} \leftrightarrow S^1$ (`|u| = 1`) and $\mathrm{Re}(s) > 1/2 \leftrightarrow \mathbb{D}$ (`|u| < 1`).
2. **Guinand–Weil Quadratic-Form Contraction, Un-Divided Dedekind `arch0`, Native Species Euler, `QuarticGeodeStep`, & Pure-Exact-`ℚ` Block/Intrinsic-Channel Weil (`S2.R2` — `PROVED_v3.6_SEALED` in `25-M1a/b`, `26-M1a/b`, `27-M1a`, `28-M1a..c`, `29-M3b`, `30-M3a`, `31-M2a`):**
   - `V3-RH-02` contraction ($0 < x^T(D_+ + R_+)x < 2 x^T D_+ x \iff |x^T R_+ x| < x^T D_+ x$), `27-M1a` un-divided Dedekind vs. `PrimeEX` `0_arch` cancellation (`R37-GUARD-W1-02`), `28-M1a/b/c` (`D_kor_arch0`, Native Species Euler / 14-species `ζ` / periodic `L`, `QuarticGeodeStep` `O(h_0^4)` & Fuss–Catalan `F_3`), `29-M3b` (`5040×` smoothed Dedekind `arch0`, `ERH-GUARD-08..09`), `30-M3a` (pure-`ℚ` Schur pivot, `[72h, 108h]` packet, `12/12` `W - P_pair > 0.1150827`, `ERH-GUARD-10`), AND **`31-M2a` (strictly pure exact `ℚ`, `0 ℝ/ℂ`!)**: intrinsic conductor-scaled channel Weil (`matched_direct_sum_two_sided_iff`, `intrinsic_channel_sum`, `schur_split`, `D_χ/D_ζ ∈ [2.7000, 4.5297]`, two-sector extremal correction `D = 427` odd `0.180435 < 0.186148 < 0.207382` even), & `ERH-GUARD-11` (`#419`).
3. **Native ERH 8-Octant Extinction, Oriented Semiprime `g(n)`, Cubic-Shell `(D^2, D^6]` Rank-1 Collapse, Two-Channel Monotonicity & First Charged Crossover (`S2.R3` — `PROVED_v3.6_SEALED` in `26-M4a`, `27-M3a`, `27-M4b`, `28-M1a`, `29-M3b`, `30-M3a`, `31-M2a`):**
   - `26-M4a` 8-Octant RHP Extinction, `27-M3a` `st - 1` prefix, `27-M4b` oriented `g(n)` & `SAITO-ERH-GUARD-03` / `R37-GUARD-W1-03`, `28-M1a` Cubic-Shell `(D^2, D^6]` rank-1 collapse (`ERH-GUARD-03..07`), `29-M3b` `ERH-GUARD-08..09`, `30-M3a` `ERH-GUARD-10`, AND **`31-M2a`**: exact `D = 1,451` cubic-shell (`1451^3 = 3,054,936,851`, `146,809,611` primes `+ 5,675` powers) & **`ERH-GUARD-11`** (`#419`, `G-V14-6` falsified at `D = 1,451, c = 1/2` `[-52447/10^7, -52382/10^7]`, 15-entry symmetric integer witness `[8,15,23,31,39,42,45,46,45,42,39,31,23,15,8]` in `[-3547/10^6, -3541/10^6]`, `D = 643, α = 1` negative cell, & finite-residual strip-nonnegativity scope law).

---

## ═══════════════════════════════════════════════════════════════════════
## 🛑 HARD STOP LINE — WHERE WE ARE RIGHT NOW (`2026-12-06`, `v3.6.0` SEALED)
## ═══════════════════════════════════════════════════════════════════════

Everything **above this line** is **formally constructed and machine-checked** (sealed in `ExactFlickerTheorem v3.6.0` [`Run 30`, `31-M1a..31-M3`, `ExactFlickerFrameworkV3MasterCapstone.lean` Pillar 23 + **`KuramaTails1To8Sealed`**, Wave 0 `H9` `4` `PairedContinuation/` files `98 → 0` `omega` cutting repo legacy `omega` `34 → 30` (`768` calls), L0 `GRH` running-log archive rollover (`84,598` B), `3,377` clean `AxiomAudit.lean` checks (`392` zero-`Classical.choice`), `419` guardrails] built on committed `v3.5.0` [`HEAD = 78b2b31`]).
Everything **below this line** is the **exact, minimal set of open bridge predicates** separating our current proved set-theoretic spine from the terminal end goals.

| Frontier ID | Track | Exact Missing Set-Theoretic Bridge Predicate | Current Closest Proved / Measured Neighbor |
| :---: | :---: | :--- | :--- |
| **`GAP-L1` (Kurama Tail 9)** | **Legendre** | Uniform all-`N` remainder ceiling across active fibers (`LMT-GUARD-16` narrow interface) bounding 5-window head shift $h_n - h_a$ and coupled signed incomplete-frame Gram tail $\rho(t_n - t_a)$ from zero-PNT block-supplied anchors — equivalently $\forall N \ge N_0,\; D(N) \le (2 - \eta) N$ | **Kurama Tails `1–8` SEALED + Pillars 20–23 (`28-M2a1..d`, `29-M1a..c2`, `29-M2a..d`, `30-M1a..b`, `30-M2a..c`, `31-M1a..c`)**: Astra Phase 6 sharp `C₁ = 1/4` Gem Euler–Maclaurin & universal 2D `(ω, Ω)` / `16^n` Wallis lift (`30-M1a..b`); Saito `v13` dyadic/crown/hybrid (`LMT-GUARD-20..22`); **Saito `v14`**: Wick pairwise variance floor (`LMT-GUARD-23`), bivariate `(ω, Ω)` SOS & multi-shell `2MN + M(M-1)` wing (`LMT-GUARD-24`), and **`PROVED_EXACT` Universal `N ≥ 2` Pure-`ℕ`/`ℚ` Exact Prime-Count Ceiling Theorem** + folded `θ`-band `C_θ* = B/H` (`LMT-GUARD-25`, `31-M1a..c`). |
| **`GAP-G1`** | **Goldbach** | $\exists E_0:\; \forall \text{ even } E \ge E_0,\; \sum_{q \le \sqrt{E}} \lvert H_q^{\mathrm{LPF}}(\mathcal{P}_{\mathrm{low}}(E))\rvert < \lvert\mathcal{P}_{\mathrm{low}}(E)\rvert$ via catalog-free symbolic `S_unbal` control on Anchored Cosets | Exact 6-cardinality conservation + V13 deduplication (`27-M2b`) + Anchored Coset Bisection / `CV^2` / peeled middle (`28-M3a`) + pure-`ℚ` zero-PNT `> 83176073/10^9` & `r=12` `119447/63970` (`28-M3b`) + split-rail / `TrackBC` / Catalan clip (`28-M3c`) + `29-M3a` (`20M/50M`, `GB-GUARD-T9-01`) + `30-M2d` (conserved `+365,331/103`, `GB-GUARD-T9-02`) + **`31-M1d`** (4-species conservation, `9/9` `50M` mod-12 transfer `> 700`, `GB-GUARD-T9-03` `#418`). |
| **`GAP-R1`** | **RH / GRH** | $\forall x \in \mathcal{H}_{\mathrm{Weil}} \setminus \{0\},\; \lvert x^T R_+ x\rvert < x^T D_+ x$ *(uniform all-dimension positivity on pole-killed Guinand–Weil space)* | Finite-dimensional `V3-RH-02` contraction (`25-M1a`) + `26-M1a/b` Lemniscate/`24-M5` Schur & `Option B` Geode + `28-M1b` Native Species Euler / periodic `L` + `28-M1c` `QuarticGeodeStep` + `29-M3b` `5040×` smoothed Dedekind `arch0` & `ERH-GUARD-08..09` + `30-M3a` pure-`ℚ` Schur pivot & `12/12` `W - P_pair > 0.1150827` + **`31-M2a`** pure-`ℚ` intrinsic direct-sum channel Weil (`D_χ/D_ζ ∈ [2.7000, 4.5297]`, two-sector extremal correction). |
| **`GAP-R2`** | **Native ERH (Siegel)** | Uniform constant harmonic split-prime mass $\sum_{D^2 < p \le D^8,\, \chi_D(p)=+1} 1/p \ge c_0 > 0$ via oriented `D^4`/Cubic-Shell `(D^2, D^6]` faces, moving-edge `κ(c) > 1/2`, OR all-`D` strip-positive conductor-matched un-divided Dedekind block-Weil contraction as `h ~ log D` | `26-M4a` 8-Octant RHP Extinction + `27-M1a`/`27-M4b` + `28-M1a` (`D_kor_arch0`, Cubic-Shell `(D^2, D^6]` rank-1 collapse, `ERH-GUARD-03..07`) + `29-M3b` (`ERH-GUARD-08..09`) + `30-M3a` (`[72h, 108h]` packet, `ERH-GUARD-10`) + **`31-M2a`** (`1451^3 = 3,054,936,851`, `ERH-GUARD-11` `#419` falsifying `G-V14-6` at `D = 1,451, c = 1/2` with 15-entry integer witness & locking finite-residual strip-nonnegativity scope). |

---

## PART II — THE EXACT END GOALS & "RIGHT QUESTION?" SANITY AUDIT

### Terminal Set-Theoretic End Goals (What "DONE" Means)
1. **End Goal L (`Legendre` / Stronger `Oppermann`):**
   $$\forall N \in \mathbb{N}_{\ge 1},\quad I_N \cap \mathcal{P} \neq \emptyset \qquad \Bigl(\text{Oppermann: }\; \forall N \ge 2,\;\; L_N \cap \mathcal{P} \neq \emptyset \;\wedge\; U_N \cap \mathcal{P} \neq \emptyset\Bigr).$$
2. **End Goal G (`Goldbach` — Pure `PA-PA`):**
   $$\forall M \in \mathbb{N}_{\ge 2},\quad \mathcal{W}_{\mathrm{PA}}(2M) \neq \emptyset.$$
3. **End Goal R (`RH / GRH`):**
   $$\forall \chi \text{ primitive},\quad \mathcal{Z}(L_\chi) \subseteq \mathcal{L}_{1/2} \quad \Longleftrightarrow \quad u\bigl(\mathcal{Z}(L_\chi)\bigr) \subseteq S^1.$$
4. **End Goal E (`Siegel-Zero-Free ERH`):**
   $$\exists c > 0:\; \forall D \ge 3,\quad \mathcal{Z}(L_{\chi_D}) \cap \Bigl[1 - \frac{c}{\log D},\, 1\Bigr) = \emptyset.$$

---

### "Are We Asking the Right Questions?" — Strategic Alignment Audit

| Active Track | Detour / Misaligned Question (Stop Optimizing!) | **THE RIGHT QUESTION** (Aimed Directly at `GAP-*`!) |
| :--- | :--- | :--- |
| **Legendre (`GAP-L1` / Kurama Tail 9)** | *"Chasing fixed/polylog `C_6(t)` (`LMT-GUARD-12`), fixed-phase variance floors or withheld-`D > Q` `G7` (`LMT-GUARD-23`), naive `D ≤ Q` truncation / deg-5 bivariate negativity (`LMT-GUARD-24`), vacuous canonical `T2b` Farkas contradictions or pointwise `C* < 2` (`LMT-GUARD-25`), or uncentered `V` (`LMT-GUARD-20`)."* | **Q-L1 (Kurama Tail 9):** *"Starting from zero-PNT block-supplied anchors ($P_2 P_3^2 \ge 2^a P_1 P_6^2$) + `b < P^2` exact `Q` + Wave-0 Anchored Coset Bisection + universal `N ≥ 2` exact prime-count ceiling / folded `θ`-band / cyclic-averaged Wick & support-safe multi-shell `(ω, Ω)` pathways (`31-M1a..c`), what target-prime-free law uniformly bounds `h_n - h_a` and coupled Gram/hyperbola remainder tails $\rho(t_n - t_a)$?"* |
| **Goldbach (`GAP-G1`)** | *"Same-bank frozen-reservoir stepping (`GB-GUARD-FR-01`), single thin V13 rows (`GB-GUARD-V13-01..02`), or conflating empty unseen bank / cutoff shifts / brittle source-tail mod-12 prices with uniform cross-scale transfer (`GB-GUARD-T9-01..03`)."* | **Q-G1:** *"Under Jesse's Anchored Coset Bisection (`6! → 13# → 17#`) with conserved head+tail totals & 4-species splits (`30-M2d`, `31-M1d`), what catalog-free symbolic upper bound combining `#066` Quotient-Shear, `E ↦ E + 2` zero-persistence (`0.7495`), and rational zero-PNT two-band Hölder moments (`> 8.3176%`) compresses the final few-percent `S_unbal` tail variance below `1`?"* |
| **RH / GRH (`GAP-R1`)** | *"Certifying one more finite Jensen degree, positive diagonal congruence (`ERH-GUARD-08`), or non-pole-killed `B_7` splines (`R36-GUARD-W1-01`)."* | **Q-R1:** *"What all-dimension operator bound on pole-killed $W_{\mathrm{full}} = D_+ + R_+$ via `#085`, `5iBER` Noether blocks, and integrated Rayleigh entropy enforces strict positivity uniformly across all dimensions?"* |
| **ERH / Siegel (`GAP-R2`)** | *"Dividing Dedekind by `ζ(2s)` at `h ≥ 1/3` (`R37-GUARD-W1-02`), archived `m = 7` shells `< D²` (`ERH-GUARD-09`), equal-metric `D₀/2` splitting (`ERH-GUARD-10`), or finite residual sign without strip-nonnegativity / `G-V14-6` falsified at `D = 1,451, c = 1/2` (`ERH-GUARD-11` `#419`)."* | **Q-R2:** *"Does un-divided Dedekind $\zeta(s)L(s,\chi_{-D})$ with intrinsic conductor-scaled channel metrics, explicit-pole strip-positive test functions past `ERH-GUARD-11`, and `D_kor_arch0` retain block-Weil contraction as `h ~ log D`, AND can oriented `D^4` / `(D^2, D^6]` faces (`\lvert T_F\rvert < C_F/3`), `st - 1` prefixes, and `V_{D^2}`-native resets force uniform constant harmonic mass $h \ge c_0 > 0$?"* |

> **Meta-Check (Unifying Pattern Across All 4 Right Questions!):**
> With **Kurama Tails `1–8` machine-sealed and fortified through Pillars `20–23`** in `v3.6.0` (`ExactFlickerFrameworkV3MasterCapstone.lean` Pillar 23), **ALL FOUR** terminal gaps (`Kurama Tail 9 / GAP-L1`, `GAP-G1`, `GAP-R1`, `GAP-R2`) sit cleanly on one shared discrete mechanism: **uniform all-scale control of a signed incomplete-wave / parity-phase residual on an Anchored-Coset-Bisected low-$\Omega$ ($\Omega \in \{1, 2, 3\}$) rough carrier!**
