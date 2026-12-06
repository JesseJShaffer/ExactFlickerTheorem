# ExactFlickerTheorem — Set-Theoretic Construction & Logical Proof-Path Map

> **Installed Status (`ExactFlickerTheorem v3.4.0` / `Run 28`, `2026-12-06`):** Updated cleanly in `ExactFlickerTheorem/Tracking/` alongside its machine-readable companion [EFT_SetTheoretic_Logical_Map.json](EFT_SetTheoretic_Logical_Map.json), strategic anchor [RH_GRH_Countercase_Attack_Plan.md](RH_GRH_Countercase_Attack_Plan.md) (`v10.0 / v3.4.0`), [Master_Guardrail_Registry.md](Master_Guardrail_Registry.md) (`409` deduplicated rules, `§4.17` `#404–#409`, `LMT-GUARD-16` strictly narrow, `DRIFT-11`/`DRIFT-12` excluded), and [00_Tracking_Index.md](00_Tracking_Index.md) (`718` research files: `502` zero-debt / `216` baselined, `Goldbach/Research/` root `23/23` & `ProofPathChecks/` `20/20` zero-`omega`, `38` legacy `omega` files [`910` calls]; `3,122` `AxiomAudit.lean` entries [`366` zero-`Classical.choice`]; Pillar 21 + **`KuramaTails1To8Sealed`** in continuation capstone `ExactFlickerFrameworkV3MasterCapstone.lean`).
> **Purpose:** Map our exact mathematical construction strictly from pure discrete set-theoretic axioms up to **the exact line where proved Lean theorems stop today (`2026-12-06`, `v3.4.0` sealed — Pillar 21 Sealed Astra Phase 5 + Locally Verified Saito `v12` Smoothed Gems, Hyperbola Dual Split, Telescoped Shell & Dyadic Wallis–Chebyshev, Two-Scale `kFlog`/`FLog`, `20M/50M` Tail-9 Closure, and Positive-Shift ERH Congruence)**, then state the **exact terminal end goals** and verify we are asking the **right questions** to cross the remaining gaps.

---

## Logical Dependency Overview

```mermaid
flowchart TD
    L0["Layer 0: Discrete Universe N, Anchors A, #013 Wave-Shear Grid, Square Cutoff P"]
    L1["Layer 1: Disjoint LPF Partition, #120 Exact Species, NativeOmegaV4, Lemniscate + 4-Quad"]
    L2L["Layer 2-L: Kurama Tails 1-8 + Pillars 20-21 Astra P5, Smoothed Gems & Telescoped Shell"]
    L2G["Layer 2-G: Goldbach Pure PA-PA, Anchored Cosets, 20M/50M Tail-9 Closure, Two-Band >8.3176%"]
    L2R["Layer 2-R: #085 Pencil, Dedekind D_kor_arch0/5040x Smoothed/ERH-GUARD-08..09, Native Euler & QuarticGeode"]
    STOP["=== HARD STOP: WHERE WE ARE TODAY (v3.4.0 Sealed / Pillar 21 / 29-M1a..M4 / 3,122 Axiom Checks) ==="]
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

#### Track L — Legendre Single Square Shell & **Kurama Tails 1–8 Sealed** (`26-M2b`, `26-M3a–d`, `27-M2a/c`, `27-M3a–d`, `27-M4a`, `27-M5a/b`)
1. **Shell, Pronic Midpoint & Exact Shell-Skip Carrier (`S2.L1` — Kurama Tails 1, 3, 5, 8, `PROVED_v3.2_SEALED` in `26-M2b`, `27-M2c`, `27-M3a`):**
   $$I_N := (N^2, N^2 + 2N] \subset U_{\mathbb{N}} \quad (L = N^2,\; U = N^2 + 2N,\; |I_N| = 2N), \qquad I_N = \underbrace{(N^2, N(N+1))}_{L_N\; (N - 1)} \sqcup \{N(N+1)\} \sqcup \underbrace{(N(N+1), (N+1)^2)}_{U_N\; (N)}.$$
   - Kurama Pronic lower/midpoint/upper joint ledger (`27-M2c`), exact post-square Legendre shell-skip $\lfloor\sqrt{pq}\rfloor - p$ (`0` twins, `1` at `(7, 11)`, `27-M3a`), and MUR cubic face conservation $E^3|F| = C_L + C_U + 3E H_F$ (`27-M2c`).
2. **$U^{1/4}$-Rough Geode Faces, Rank-Two `Q_sq` Closure & `b < P^2` Exact `Q` (`S2.L2` — Kurama Tails 2, 3, 4, `PROVED_v3.2_SEALED` in `26-M3a/d`, `27-M2a`, `27-M3a`, `27-M5a`):**
   On every per-quotient fourth-root carrier $B_j = \lfloor(N^2 + 2N)/j\rfloor$ ($z^4 \le U < (z+1)^4$, $\Omega \le 3$):
   $$3 K + 3 M_1 \;=\; 3 M_0 + 2 M_2 + Q_{\mathrm{sq}} \qquad (\text{closed in } \texttt{27-M2a}\text{ via } \texttt{actual\_rank\_two\_iff\_repeated\_triprime} \wedge \texttt{qrank2\_eq\_qsq}),$$
   paired with unconditional `shell_fixed_cofactor_square_unique` ($\forall t \ge 1$, `27-M2a`), unitary triprime moment $\sum (2^\omega - 2)(2^\omega - 4) = 24|F_N|$ (`26-M3a`), and **Saito `v5` `b < P^2` Exact Mixed-Triprime Lemma (`27-M3a`)**: $V < P^4 \wedge u \ge P \wedge u^2 b \le V \implies b < P^2$, making `Q` 100% exact by head-cleared owner counts (`0` target primality tests!).
3. **Log-Free Four-Class Receiver `B_6`, Pairwise Ramanujan / Incomplete-Frame Gram, & Shared-Residue Zero-PNT Block Dual (`S2.L3` — Kurama Tails 6, 7, 8, `PROVED_v3.2_SEALED` in `27-M3b/c/d`, `27-M4a`, `27-M5a`):**
   - **Tail 6 (`27-M3c/d`):** Source-outer swap `3M_0 - 3M_1 + 2M_2`, `LMT-GUARD-09` single-fibre degeneracy (`2N < n`), zero-mean all-phase variance bound `W (D s)^2 ≤ (W - 1) ∑ (D t)^2`, Distributed-Reset Ramanujan eigenvalues $A_d$ & real mode energy $E_d(H)$, `K ≥ 2` multi-group balance & `a_7 = 0` silencing (`R37-GUARD-W3-01`), plus pure-`ℤ` incomplete-frame Gram & `Int.ediv` clipped phase counts (`27-M3d`).
   - **Tail 7 (`27-M4a`, 100% Log-Free):** Conductor-6 $c_6$ & semiprime $c_{pq}$ zero-drift cancellation, multiplicative Chebyshev form $P_2 P_3^2 \ge 2^N P_1 P_6^2$, pure squared-rational sharp `√2` direct-anchor energy $2\mathcal{E} - D_0^2 = (D_0 - 2D_1)^2/3 \ge 0$, all-depth Base-12 square-one lift $|R_k| = 8\;\forall k \ge 2$, and pure-CRT `mod 120` power-slot law (`0 omega`, `0 decide`).
   - **Tail 8 (`27-M3b`, `27-M5a`):** CRT shared-residue face gluing, density-2 `|f - 1| ≤ 1`, block endpoints $L = (\lambda - 1) - (\lambda + 1)e$, `19#` `15×15` Bareiss Schur midpoint closure & `c = 509/500 = 1.018` (`+8,811,280` ticks `> 0`) + Saito `v4` `c = 1.00022/1.00040` zero-PNT block positivity, exact-`Q` (`b < P^2`) direct-anchor transport wrapper, two-sided block anchor-spacing lemma ($\le m - k$), and `LMT-GUARD-12` retiring fixed `C_6(t)`.

#### Track G — Goldbach Pure `PA-PA` Channel (`#067`–`#069`, `25-M2a/b`, `26-M2a/b`, `27-M2b/c`, `27-M5a`)
1. **Pure `PA-PA` Witness Set & 6-Cardinality Conservation (`S2.G1` — `PROVED_CANONICAL`):**
   $$|\mathcal{P}_{\mathrm{low}}| = |\mathcal{W}_{\mathrm{PA}}| + \sum_{q \le \sqrt{E}} |H_q^{\mathrm{LPF}}(\mathcal{P}_{\mathrm{low}})|, \qquad |\mathcal{W}_{\mathrm{PA}}| = |\mathcal{P}_{\mathrm{low}}| + |\mathcal{P}_{\mathrm{up}}| - |W_{\mathrm{win}}| + |\mathrm{CC}|.$$
2. **V13 Two-Clock Exact Deduplication, Mod-3 Renewal, Counterexamples & Pure-Rational `> 13/500` Zero-PNT Density (`S2.G2` — `PROVED_v3.2_SEALED` in `26-M2a/b`, `27-M2b/c`, `27-M5a`):**
   - `27-M2b`: Exact multi-hit removal `H - A_miss_y = S_bal + R_rep + 2 T_tri` + `S_unbal` single-hit irreducibility (`R37-GUARD-W2-01`), `M ≡ 1 (mod 3)` transport disjointness + three-frame bound $\sum_{i=0}^2 W(M+i,\ell) \ge n - B_2 + P_2$, mod-3 renewal shears `(-2+6k, 4-6k)`, and counterexamples `GB-GUARD-V13-01` (`M = 342, ℓ = 19` + infinite `ℓ ≡ 4 mod 15` family) & `GB-GUARD-V13-02` (`M = 3319, ℓ = 73`).
   - `27-M5a` (`0 Real.log`): Pure-rational zero-PNT upper-pinned Goldbach density inequality **`> 13/500` (`> 2.6066%`)** via rational IBP + 15th-power Hölder, plus `GB-GUARD-FR-01` (`15,015 ∣ H` twin-prime barrier retiring same-bank frozen-reservoir stepping in favor of **Anchored Coset Bisection**).

#### Track R — RH / GRH / ERH (`#085`, `24-M1/6`, `25-M1a/b`, `26-M1a/b`, `26-M4a`, `27-M1a`, `27-M3a`, `27-M4b`)
1. **Critical Strip & `#085` Circle-Pencil Bijection (`S2.R1` — `PROVED_CANONICAL`):**
   $u(s) = 1 - 1/s$ bijects $\mathcal{L}_{1/2} \leftrightarrow S^1$ (`|u| = 1`) and $\mathrm{Re}(s) > 1/2 \leftrightarrow \mathbb{D}$ (`|u| < 1`).
2. **Guinand–Weil Quadratic-Form Contraction, Order-$k$ Fuss–Catalan, `Option B` Geode & Un-Divided Dedekind Separation (`S2.R2` — `PROVED_v3.2_SEALED` in `25-M1a/b`, `26-M1a/b`, `27-M1a`):**
   - `V3-RH-02` direct quadratic-form equivalence ($0 < x^T(D_+ + R_+)x < 2 x^T D_+ x \iff |x^T R_+ x| < x^T D_+ x$), `26-M1a/b` Lemniscate/`24-M5`/Geode `RationalPincer`, AND **`27-M1a`**: exact even-prime-power shift $\Lambda_{\mathrm{Ded}} - \Lambda_{\mathrm{PX}} = 2\Lambda_\zeta(p^{m/2})\mathbf{1}_{2\mid m}$ + exact `0_arch` (`log(D/4)`) completed Gamma cancellation (`R37-GUARD-W1-02`), `ERH-GUARD-01`-tagged `3 ≤ D < 8192` interface bridge into `24-M6`, `D^4` PrimeEX split $T_{PX}^{(2)} = 2h_2 + 2h_1^2 + 4X + R_3$ ($R_3 \le 2h_1^3$), 3-Geode `(4s + 4s^2)h` & `J` harmonic receivers, and parameterized `8 * eγ / 31` (`η_z = 31/4`).
3. **Native ERH 8-Octant Extinction, Oriented Semiprime `g(n)` & `st - 1` Seam (`S2.R3` — `PROVED_v3.2_SEALED` in `26-M4a`, `27-M3a`, `27-M4b`):**
   - `26-M4a` 8-Octant Right-Half-Plane Extinction (`Q1 ⊔ Q4 = ∅`, `2^Ω - 4 = 0` on `Q3 = P-2 ∪ SQ-A`, `r_D^{PX} = 2^ω`, `+2D` parity-flip split prime), `27-M3a` split-prime `st - 1` PrimeEX prefix, AND **`27-M4b`**: exact semiprime incidence `g(n) = 2[χ(n)=+1](1 + χ(a))`, `D^4`-seam face split `C_{lo} + C_{cross}`, `SAITO-ERH-GUARD-03` (`∑ χ(u^2 - 1) = 0`, `8 ∣ x^2 - 1 ⇒ r^{PX} = 0`, `D = 7` twin semiprimes `1439·3329` vs. `1151·3041`), sharp `Φ_odd = 0` vs. `-2`, and `R37-GUARD-W1-03` (`W_s` absorption inside `V_{D^2}` for all $D \ge 3$).

---

## ═══════════════════════════════════════════════════════════════════════
## 🛑 HARD STOP LINE — WHERE WE ARE RIGHT NOW (`2026-12-06`, `v3.4.0` SEALED)
## ═══════════════════════════════════════════════════════════════════════

Everything **above this line** is **formally constructed and machine-checked** (sealed in `ExactFlickerTheorem v3.4.0` [`Run 28`, `29-M1a..29-M4`, `ExactFlickerFrameworkV3MasterCapstone.lean` Pillar 21 + **`KuramaTails1To8Sealed`**, Wave 0 `H7` `Goldbach/Research/` root `23/23` zero-`omega`, `3,122` clean `AxiomAudit.lean` checks (`366` zero-`Classical.choice`), `409` guardrails] built on committed `v3.3.0` [`HEAD = 27a6d05`]).
Everything **below this line** is the **exact, minimal set of open bridge predicates** separating our current proved set-theoretic spine from the terminal end goals.

| Frontier ID | Track | Exact Missing Set-Theoretic Bridge Predicate | Current Closest Proved / Measured Neighbor |
| :---: | :---: | :--- | :--- |
| **`GAP-L1` (Kurama Tail 9)** | **Legendre** | Uniform all-`N` remainder ceiling across active fibers (`LMT-GUARD-16` narrow interface) bounding 5-window head shift $h_n - h_a$ and coupled signed incomplete-frame Gram tail $\rho(t_n - t_a)$ from zero-PNT block-supplied anchors — equivalently $\forall N \ge N_0,\; D(N) \le (2 - \eta) N$ | **Kurama Tails `1–8` SEALED + Pillars 20–21 (`28-M2a1..d`, `29-M1a..c2`, `29-M2a..d`)**: Sealed Astra Phase 5 band energy / FTDM decoder & `LMT-GUARD-17` / rank-2 species partition / multi-face gem cutter & triangular Geodes; Saito `v12` flat-top spline Euler–Maclaurin & smoothed gems, support-truncated Geode & hyperbola dual split (`LMT-GUARD-18..19` + narrow `LMT-GUARD-16`), telescoped shell / 2D `(ω, Ω)` / dyadic `N = 2^k` Wallis–Chebyshev, & two-scale `kFlog`/`FLog` lifts. |
| **`GAP-G1`** | **Goldbach** | $\exists E_0:\; \forall \text{ even } E \ge E_0,\; \sum_{q \le \sqrt{E}} \lvert H_q^{\mathrm{LPF}}(\mathcal{P}_{\mathrm{low}}(E))\rvert < \lvert\mathcal{P}_{\mathrm{low}}(E)\rvert$ via catalog-free symbolic `S_unbal` control on Anchored Cosets | Exact 6-cardinality conservation + V13 deduplication (`27-M2b`) + Anchored Coset Bisection / `CV^2` / `R^2` / peeled middle (`28-M3a`) + pure-`ℚ` zero-PNT `> 83176073/10^9` & `r=12` `119447/63970` (`28-M3b`) + split-rail / `TrackBC` projector / Catalan clip (`28-M3c`) + **`29-M3a`** (`20M @ 60,060` & `50M @ 120,120` Tail-9 sweet-spot closure, bilateral OMC6, `GB-GUARD-T9-01` `#407`). |
| **`GAP-R1`** | **RH / GRH** | $\forall x \in \mathcal{H}_{\mathrm{Weil}} \setminus \{0\},\; \lvert x^T R_+ x\rvert < x^T D_+ x$ *(uniform all-dimension positivity on pole-killed Guinand–Weil space)* | Finite-dimensional `V3-RH-02` quadratic-form contraction (`25-M1a`) + `26-M1a/b` Lemniscate/`24-M5` Schur & `Option B` K-orial Geode + `28-M1b` Native Species Euler / 14-species `ζ` / periodic `L` + `28-M1c` `QuarticGeodeStep` `O(h_0^4)` & Fuss–Catalan `F_3` + **`29-M3b`** `5040×` smoothed Dedekind `arch0` & `ERH-GUARD-08..09`. |
| **`GAP-R2`** | **Native ERH (Siegel)** | Uniform constant harmonic split-prime mass $\sum_{D^2 < p \le D^8,\, \chi_D(p)=+1} 1/p \ge c_0 > 0$ via oriented `D^4`/Cubic-Shell `(D^2, D^6]` faces, moving-edge `κ(c) > 1/2`, OR all-`D` `D_kor_arch0` un-divided Dedekind contraction as `h ~ log D` | `26-M4a` 8-Octant RHP Extinction + `27-M1a`/`27-M4b` + `28-M1a` (`D_kor_arch0` `24/24`, Cubic-Shell `(D^2, D^6]` rank-1 collapse, moving-edge `δ_crit`, `ERH-GUARD-03..07`) + **`29-M3b`** (`5040×` smoothed Dedekind `arch0`, `C(δ_w - δ_crit_w) = P_real - W`, `ERH-GUARD-08` positive diagonal congruence sector invariance, `ERH-GUARD-09` archived `m = 7` shell emptiness `< D²`). |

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
| **Legendre (`GAP-L1` / Kurama Tail 9)** | *"Chasing fixed/polylog `C_6(t)` triple credit (`LMT-GUARD-12` `#371`), chaining single prime steps (`LMT-GUARD-11`), using unsplit `K = 1` resets (`R37-GUARD-W3-01`), or grinding `D_species` (`R37-GUARD-W3-03`)."* | **Q-L1 (Kurama Tail 9):** *"Starting from zero-PNT block-supplied anchors ($P_2 P_3^2 \ge 2^a P_1 P_6^2$) + `b < P^2` exact `Q` + Wave-0 Anchored Coset Bisection (preserving head–tail covariance!), what target-prime-free law uniformly bounds `h_n - h_a` and coupled incomplete-frame Gram tails $\rho(t_n - t_a)$?"* |
| **Goldbach (`GAP-G1`)** | *"Same-bank frozen-reservoir stepping (`GB-GUARD-FR-01` `#377`: Twin Prime barrier!), single thin V13 rows (`GB-GUARD-V13-01..02` `#375–#376`), or catalog-only deduplication (`R37-GUARD-W2-02`)."* | **Q-G1:** *"Under Jesse's Anchored Coset Bisection (`6! → 13# → 17#` freezing Wave 0 so small primes vanish), what catalog-free symbolic upper bound combining `#066` Quotient-Shear, `E ↦ E + 2` zero-persistence (`0.7495`), and rational zero-PNT Hölder moments (`> 13/500`) compresses the final few-percent `S_unbal` tail variance below `1`?"* |
| **RH / GRH (`GAP-R1`)** | *"Certifying one more finite Jensen degree or grinding non-pole-killed `B_7` splines (`R36-GUARD-W1-01`)."* | **Q-R1:** *"What all-dimension operator bound on pole-killed $W_{\mathrm{full}} = D_+ + R_+$ via `#085`, `5iBER` Noether blocks, and integrated Rayleigh entropy enforces strict positivity uniformly across all dimensions?"* |
| **ERH / Siegel (`GAP-R2`)** | *"Dividing Dedekind by `ζ(2s)` at `h ≥ 1/3` (`R37-GUARD-W1-02`), using fixed `W_s ∈ {30, 210}` inside `V_{D^2}` (`R37-GUARD-W1-03`), or dropping oriented LPF arithmetic (`SAITO-ERH-GUARD-03`)."* | **Q-R2:** *"Does un-divided Dedekind $\zeta(s)L(s,\chi_{-D})$ with re-weighted archimedean / `D_kor` norms retain whitened contraction at `h ≥ 1/3, 2/5`, AND can oriented `D^4` face control (`\lvert T_F\rvert < C_F/3`), `st - 1` prefixes, and `V_{D^2}`-native character resets force uniform constant harmonic mass $h \ge c_0 > 0$?"* |

> **Meta-Check (Unifying Pattern Across All 4 Right Questions!):**
> With **Kurama Tails `1–8` machine-sealed** in `v3.2.0` (`ExactFlickerFrameworkV3MasterCapstone.lean` Pillar 19), **ALL FOUR** terminal gaps (`Kurama Tail 9 / GAP-L1`, `GAP-G1`, `GAP-R1`, `GAP-R2`) sit cleanly on one shared discrete mechanism: **uniform all-scale control of a signed incomplete-wave / parity-phase residual on an Anchored-Coset-Bisected low-$\Omega$ ($\Omega \in \{1, 2, 3\}$) rough carrier!**
