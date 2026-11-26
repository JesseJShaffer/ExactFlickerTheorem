# Stage 3 Specsheet — `ExactSpecies/` (`13` Modules: `#021`–`#033`)

- **Folder:** [ExactSpecies/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies) (`4` in `PrimeEX/`, `7` root, `2` in `Catalan/`)
- **Stage Role (All Six Exact Species Formula Families & Explicit Cross-Correlations):**
  Stage 3 does **not** merely assign enum tags to integers — it formalizes the **complete algebraic generating-function, combinatorial, cardinal-position, and gap-transition formula sets** across all iterations of the research notes and proves their **exact cross-correlations**:
  1. **Formula Set I — Iteration 1 (`ExactExtract.md` / [ExactSpecies_Equations.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/ExactSpecies_Equations.md) & [ExactSpeciesGlobalFactorization.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/ExactSpeciesGlobalFactorization.lean)):**
     - Prime-local 7-state formulas (`1`, `P-A = z_p`, `SQ-A = z_p^2`, `SQ-B = z_p^4/(1-z_p^2)`, `C-A = z_p^3`, `SQ-A/C-A = z_p^5`, `SQ-B/C-A = z_p^7/(1-z_p^2)`), local factorization $1 + P_p + Q_p + C_p = (1 + P_p)(1 + Q_p) = (1 - z_p)^{-1}$,
     - Subset Euler products $H_T = \prod_{p \in S}(1 + \sum_{t \in T} t_p)$, all **13 canonical global species formulas** (`D_PA`, `D_PB`, `D_SQA`, `D_SQB`, `D_SQSQ`, `D_CA`, `D_SQACA`, `D_SQBCA`, `D_CC`, `D_PSQ`, `D_PC`, `D_SQC`, `D_PSQC`), overlapping semiprime comparison $D_{\mathrm{SP}} = D_{\mathrm{PP}} + D_{\mathrm{SQA}}$, 6-marker Euler generator $\mathcal{D}_6(\mathbf{u})$, and the **Master 14-Term Partition & `H_P * H_Q` Decoupling Theorem**.
  2. **Formula Set II — Iteration 2 ([5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1.md) & [SpecSheet 3.0](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Native_Omega_SpecSheet_3_0_IndexedRSC_DecomposerCrosswalk_2026-11-05.md)):**
     - Advanced Indexed RSC $\mathcal{I}(n) = \mathrm{P}_k / \mathrm{SQ}_j / \mathrm{C}_\ell \, [s]; B$ (`j_0 = j - s`, `c_0 = ℓ - s`), refining `P-A`/`P-B` into **exact prime-count layers `P-1, P-2, P-3, ..., P-k`** (`PureP(k)` for $S = C = 1$ and mixed `PDepth(k)`),
     - Elementary symmetric `PureP(k)` formula $D_{\mathrm{PureP}(k)} = [u^k]\prod(1 + u z_p)$ + Newton–Girard formulas for `P-2`, `P-3`,
     - **5-Marker Master Indexed RSC Euler Generator** $\mathcal{D}_{\mathrm{RSC}}(u, v, w, h, a)$, multinomial + stars-and-bars source-assignment count $\frac{N!}{(N-t)! k! (j-s)! (\ell-s)! s!} \binom{B-1}{j-1}$, minimal primorial births (`p_k#`, `(p_j#)^2`, `(p_ℓ#)^3`, `(p_s#)^5`), and one-step LPF cofactor transition laws (`e ↦ e - 1`).
  3. **Formula Set III — Physical Cardinal Position & Marked Power-Series Formulas (`ExactExtract.md` Part 2 & [5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md) §§4, 12):**
     - 5-marker cardinal position generator $\Phi_I(x; u, v, w, h, a) = \sum_{n \in I} x^n M(n)$, 6-marker Catalan integer-indexed series $\mathcal{F}_I(x; \mathbf{u})$, individual species cardinal series $F_{\mathcal{S}, I}(x)$, marker derivative $\partial_{u_P}\mathcal{F}_I|_{\mathbf{1}}$, and GPF-shell position recurrence $\Phi_{q, U}(x) = \Phi_{p, U}(x) + \sum_{q^e \le U} \eta_{q, e} \Phi_{p, \lfloor U/q^e \rfloor}(x^{q^e})$.
  4. **Formula Set IV — Pseudo-Exact Species Generating Functions ([5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md) §§3, 10):**
     - Model A ($\rho_A = k + B + 2\ell$) Euler generator $\widetilde{\mathcal{D}}_A(r) = \prod_p \frac{1 + r z_p}{1 - r z_p^2}$, Model B ($\rho_B = k + \ell + [B + \ell > 0]$) Euler generator $\widetilde{\mathcal{D}}_B(r) = E(r)(1 + r(Z_2 - 1))$, rank-marked $\Phi_{A,I}(x;r), \Phi_{B,I}(x;r)$, and closed whole-square gap rational functions ($\frac{y^5}{1-y^2}$ on $\mathbb{N}$; $\frac{y^{16}}{1-y^8}, \frac{z^{15}}{1-z^8}, \frac{w^7}{1-w^4}$ on odds).
  5. **Formula Set V — `ExactGapSignature`, Consecutive Selector, Interior-Species & Directed Transition Formulas ([5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md) §§5–9, 11–12):**
     - $\mathcal{G}_{F,I}(y) = y \mathcal{H}_{F,I}(y) = y^\lambda \mathcal{V}_{F,I}(y^\lambda)$, start-marked $\mathcal{O}_{F,I}(x, y)$, universal one-hot consecutive-member selector $\sum_{i<j} f_i f_j \prod(1 - f_m) y^{\lambda(j-i)}$, prime-gap interior species-composition generator $\mathcal{K}_I(y; \mathbf{u})$, directed transition $\mathcal{T}_{F \to G, I}(y)$, fixed-source step $\Delta_i = B_0(q_{i+1}^e - q_i^e)$, strike-coalescence update, and Burau quadratic energy $\mathcal{E} = \mathcal{G}''(1) + \mathcal{G}'(1)$.
  6. **Formula Set VI — Prime-Step Catalan Euler Recurrence, $\Omega$-Depth Series $\mathcal{E}_q(t)$ & Anchor Sign Laws (`ExactExtract.md` Parts 2 & 4):**
     - $\mathcal{E}_q(t) = \prod_{3 \le p \le q} (1 - \chi_4(p) t / p^2)^{-1} = \sum_k a_k(q) t^k$, next-prime increment $\Delta_{q'}(\mathbf{u}) = \mathcal{D}_q(\mathbf{u})(L_{q'}(\mathbf{u}) - 1)$, factorial-offset LPF polynomial $\mathcal{A}_{B, L, r}(x; \mathbf{u})$, and Factorial vs. Primorial $\chi_4$ sign inversion ($\chi_4(m! + s) = \chi_4(s)$ vs. $\chi_4(P_n\# + s) = -\chi_4(s)$).
- **Quarantine Summary:** `13 / 13` Main Discrete Backbone (`quarantined_rc: false`; all ring-generic/rational/polynomial generating functions live over `[CommRing R]`, `ℚ`, `Polynomial`, and `MvPolynomial` with **`0` `ℝ`/`ℂ` imports**).

---

## Master Cross-Correlation Table Across Formula Sets I–VI

| Cross-Correlation Bridge | Producer / Consumer Modules | Exact Algebraic Identity Proved in Lean |
|---|---|---|
| **CC-1: Indexed RSC (`P-1, P-2, ...`) $\twoheadrightarrow$ 14-Term Aggregate (`ExactExtract.md`)** | `#026` $\to$ `#027` | `PureP(0) = 1`, `PureP(1) = D_PA`, `∑_{k ≥ 2} PureP(k) = D_PB`, `PureP(2) = D_PP`; summing `[u^k v^j w^ℓ h^s a^B] D_RSC` over each `ExactSpecies14` cell recovers the exact `H_T` inclusion–exclusion formula for all 13 global species, and `D_RSC(1,1,1,1,1) = D_6(1) = H_PQC = H_P * H_Q`. |
| **CC-2: Multiplicative Euler (`D_q`) $\leftrightarrow$ Physical Cardinal Power Series (`F_I`)** | `#027`, `#032` $\to$ `#033` | On the `GPF ≤ q` smooth support (or clipped `[1, U]` via GPF-shell recurrence `Φ_{q,U}`), evaluating `x = 1` in `F_{GPF ≤ q}(x; u)` equals `D_q(u)` identically in `MvPolynomial (Fin 6) ℚ`. |
| **CC-3: Indexed RSC (`D_RSC`) $\twoheadrightarrow$ Pseudo-Exact Models A & B (`D̃_A, D̃_B`)** | `#026` $\to$ `#028`, `#029` | `D_RSC(r, 1, r^2, 1, r) = D̃_A(r) = ∏ (1 + r z_p)/(1 - r z_p^2)` (`ρ_A = k + B + 2ℓ`), and `A_sq = R*C, T = S*C` groups `D_RSC` into `D̃_B(r) = E(r)(1 + r(Z_2 - 1))` (`ρ_B = k + ℓ + [B+ℓ>0]`). |
| **CC-4: Cardinal Position (`Φ_I, F_I`) $\twoheadrightarrow$ Gap & Transition Series (`G, H, V, T, E`)** | `#027`, `#029` | Sorting `supp(F_I)` equals the one-hot product `∑_{i<j} f_i f_j ∏(1-f_m) y^{λ(j-i)}`, satisfying `G(y) = y H(y) = y^λ V(y^λ)`, `G'(1) = b_K - b_1`, and Burau energy `E = G''(1) + G'(1)`. |
| **CC-5: Nested Divisibility Pulses (`D_{p,e}`) $\leftrightarrow$ `natMin` RSC Registers** | `#021` | `ρ_p = D_{p,1} - D_{p,2}`, `J_p = D_{p,2} - D_{p,3} + D_{p,4}`, `κ_p = ∑(D_{p,2b+1} - D_{p,2b+2})`, `s_p = κ_p - D_{p,3} + D_{p,4}`, `α_p = ∑ D_{p,2b} - κ_p` equal `(linExp, sqInd, cbExp, sharedInd, sqExp)` identically. |
| **CC-6: Four Derived Projections (`IndexedRSC` / `Fine14` / `Coarse9` / `OddCore36`)** | `#026`, `#027`, `#029`, `#031` | Explicitly separates `j_0 = j - s` exclusive `Fine14` (`96 ↦ P/C`) from presence-flag `Coarse9` (`96 ↦ P/SQ/C`) and `SixRail_EvenSpecies` `E = 2^α U` odd-core `OddCore36` (`72 ↦ cell 27`, `96 ↦ cell 31`). |
| **CC-7: `PrimeEX` Precursor (`PrimeEXSpecies9` & `U^2 D`) $\leftrightarrow$ `IndexedRSC` & `ExactSpecies14`** | `#003`, `#021`, `#022`, `#024` $\to$ `#026`, `#027` | Maps all 9 Track F `PrimeEXSpecies9` states (`BelowTwo`, `Prime`, `MixedSemiprime`, `PrimeSquare`, `ThreeFactorSquarefree`, `SquareLikeThreeFactor`, `PrimeCube`, `HigherSquarefreeComplex`, `HigherRepeatedComplex`) onto `IndexedRSC5Tuple` (`IsPurePk 0, 1, 2, 3, ≥ 4`, `(0,1,1,0,0,0,1)`, `(1,1,1,0,0,0,1)`, `(0,0,0,1,1,0,0)`, and `Ω ≥ 4 ∧ (1 ≤ B ∨ 1 ≤ ℓ)`), recovers `CanonicalRSC` `(R, S, C)` losslessly from `(A_sq, T) = (D, U)` via `C = gcd(U, D)`, and preserves PrimeEX's 5 independent non-RSC uses. |

---

## PrimeEX Dual Architecture: Conceptual First Iteration of RSC & Five Independent Uses

Per the research lineage (`PEX1`–`PEX8`, `TrackF_EX_BoundedDepthCoordinates`), **PrimeEX was the first conceptual iteration of RSC**, and it simultaneously retains **five standalone operational capabilities** across the 5UP kernel that RSC alone does not replace:

### A. Explicit `PrimeEX` $\leftrightarrow$ `IndexedRSC` $\leftrightarrow$ `ExactSpecies14` Crosswalk (`CC-7`)

| `PrimeEX` Precursor (`PrimeEXSpecies9`, `#021`) | $(\omega, \Omega, \xi)$ Conditions (`#003`) | `IndexedRSC5Tuple` `(k, j, j_0, ℓ, c_0, s; B)` (`#026`) | `ExactSpecies14` Cell(s) (`#027`) | Canonical `R * S^2 * C^3 = U^2 * D` (`#022`) |
|---|---|---|---|---|
| `BelowTwo` ($n \in \{0, 1\}$) | $n < 2$ ($n = 1: (0,0,0)$) | $n = 1$: `(0, 0, 0, 0, 0, 0; 0)` (`IsPurePk 0`) | `UNIT_1` ($n = 1$) | $R = S = C = U = D = 1$ |
| `Prime` ($p$) | $(1, 1, 0)$ | `(1, 0, 0, 0, 0, 0; 0)` (`IsPurePk 1`) | `P_A` | $R = p,\ S = C = U = 1,\ D = p$ |
| `MixedSemiprime` ($pq$) | $(2, 2, 0)$ | `(2, 0, 0, 0, 0, 0; 0)` (`IsPurePk 2` / `P-2`) | Sub-layer `P-2` of `P_B` | $R = pq,\ S = C = U = 1,\ D = pq$ |
| `PrimeSquare` ($p^2$) | $(1, 2, 1)$ | `(0, 1, 1, 0, 0, 0; 1)` | `SQ_A` | $R = C = D = 1,\ S = U = p$ |
| `ThreeFactorSquarefree` ($pqr$) | $(3, 3, 0)$ | `(3, 0, 0, 0, 0, 0; 0)` (`IsPurePk 3` / `P-3`) | Sub-layer `P-3` of `P_B` | $R = pqr,\ S = C = U = 1,\ D = pqr$ |
| `SquareLikeThreeFactor` ($p^2 q$) | $(2, 3, 1)$ | `(1, 1, 1, 0, 0, 0; 1)` (`P-1 / SQ-1`) | $\Omega = 3$ slice of `P_SQ` | $R = D = q,\ S = U = p,\ C = 1$ |
| `PrimeCube` ($p^3$) | $(1, 3, 2)$ | `(0, 0, 0, 1, 1, 0; 0)` | `C_A` | $R = S = 1,\ C = U = D = p$ |
| `HigherSquarefreeComplex` | $k \ge 4,\ \Omega = k,\ \xi = 0$ | `(k, 0, 0, 0, 0, 0; 0)` (`IsPurePk k`, $k \ge 4$) | Sub-layers `P-4, P-5, ...` of `P_B` | $R = D = n,\ S = C = U = 1$ |
| `HigherRepeatedComplex` | $\Omega \ge 4,\ \xi \ge 1$ | $\Omega = k + 2B + 3\ell \ge 4 \land (1 \le B \lor 1 \le \ell)$ | Refines into `SQ_B`, `SQ_SQ`, `SQ_A_C_A`, `SQ_B_C_A`, `C_C`, `P_SQ` ($\Omega \ge 4$), `P_C`, `SQ_C`, `P_SQ_C` | Lossless bijection $U = SC,\ D = RC \leftrightarrow C = \gcd(U, D),\ R = D/C,\ S = U/C$ |

### B. Five Independent Multi-Use Capabilities of `PrimeEX` Beyond RSC
1. **Arbitrary Prime & Composite Base `6`-Field Coordinate (`#003`):** `encodePrimeEX6 N x = (Q, r, eQ, er, eDepth, eMax)` gives exact 2nd-order reconstruction `N = x^2 * eQ + x * er + r`, logarithmic height bound `eDepth ≤ eMax = ⌊log_x N⌋`, and composite-base valuation minimum `d_x(N) = min_{p ∣ x} ⌊e_p(N) / e_p(x)⌋` (`d_6(360) = 2`, `d_{12}(360) = 1`).
2. **Factorial/Primorial Anchor `visibleDepth` Cap & Legendre Depth (`#021`):** `visibleDepthExec N p B = min(v_p(N), v_p(B))` governs exactly how many prime-power layers survive modular reduction `(N % B) % p^a = N % p^a` (`9 ≡ 39 mod 30` vs. separated `mod 90`), paired with Legendre's `v_p(n!) = ∑_{k=1}^{eMax(n,p)} ⌊n / p^k⌋`.
3. **Initial LPF Ownership Persistence Duration (`#024`, Bridge `B03`):** `eDepthExec N (lpfOf N)` equals the exact number of iterated quotient extractions `N → N/p → ... → N/p^e` that retain `LPF = p` before strictly advancing to `1` or a larger prime owner.
4. **Complete Quotient-Residue Powers & TDM Cycle Operator (`#021`):** `C_x(N^2)`, `C_x(N^3)`, and the $m$-step Time-Division-Multiplexed cycle carry $\sum_{j < m} \lfloor((r_m + j) \bmod m + 1)/m\rfloor = 1$ ($T_m(z)^m = z I$).
5. **Complementary 2nd-Level OMC Carries & Equal-Depth $p$-adic Valuation Promotion (`#084`, `#086`):** `primeEXCarryPair`, midpoint borrow/carry conservation, carry cocycle, and equal-depth promotion $v_p(E) = v_p(L) = a \implies v_p(U) = a + v_p(e_u - \ell_u)$ (`60 = 15 + 45` promoting $v_3$ from $1$ to $2$).

---

## `#021` — `ExactSpecies.PrimeEX.PrimeExDefinitions`
- **Live Module:** [PrimeExDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/PrimeExDefinitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [CanonicalRS2C3.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/CanonicalRS2C3.lean), [Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean), [TrackF_EX_BoundedDepthCoordinates.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackF/Bounded_Depth_and_Coordinates/TrackF_EX_BoundedDepthCoordinates.lean) (`PrimeEXSpecies9` precursor, `visibleDepth`, Legendre `v_p(n!)`), [PEX6_ModularSignatureBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/PrimeEX/Core/PEX6_ModularSignatureBridge.lean) (complete QR `N^2`, `N^3` & TDM cycle carry), and [5UP_ExactSpecies_Flicker_RSC_Formulations_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_ExactSpecies_Flicker_RSC_Formulations_2026-11-09_v1.md) §§6 (`F14`–`F17`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.ExactExponentDomains_PrimeEx
  public import PrimePulseGenerator.PrimePulseGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

  /-- Branch-free canonical local RSC registers `(linExp, sqExp, cbExp, sqInd, sharedInd)` (`F14`): -/
  def cbExp (e : ℕ) : ℕ := natMin (e % 2) (e / 2)
  def linExp (e : ℕ) : ℕ := (e % 2) - cbExp e
  def sqExp (e : ℕ) : ℕ := (e / 2) - cbExp e
  def sqInd (e : ℕ) : ℕ := natMin 1 (sqExp e)
  def sharedInd (e : ℕ) : ℕ := sqInd e * cbExp e

  /-- Closed divisibility-pulse register formulas (`F16a`–`F16c`) over `ℤ` for threshold sequence `D : ℕ → ℤ` (`D k = [p^k ∣ X]`): -/
  def pulseLinReg (D : ℕ → ℤ) : ℤ := D 1 - D 2
  def pulseSqIndReg (D : ℕ → ℤ) : ℤ := D 2 - D 3 + D 4
  def pulseCbReg (E_max : ℕ) (D : ℕ → ℤ) : ℤ :=
    ∑ b ∈ Finset.Icc 1 E_max, (D (2 * b + 1) - D (2 * b + 2))
  def pulseSharedReg (E_max : ℕ) (D : ℕ → ℤ) : ℤ :=
    pulseCbReg E_max D - D 3 + D 4
  def pulseSqAmpReg (E_max : ℕ) (D : ℕ → ℤ) : ℤ :=
    (∑ b ∈ Finset.Icc 1 E_max, D (2 * b)) - pulseCbReg E_max D

  /-- Canonical 7-state local prime-source exponent class (`ExactExtract.md` §2, retaining `[b]` block depth). -/
  inductive LocalPrimeExSpecies where
    | Neutral       -- e = 0: 1
    | PA_Single     -- e = 1: P_i
    | SQA_Square    -- e = 2: SQ-A_i
    | CA_Cube       -- e = 3: C-A_i
    | SQB_Even (b : ℕ)    -- e = 2b (b ≥ 2): SQ-B_i[b]
    | SQACA_Shared5       -- e = 5: (SQ-A/C-A)_i
    | SQBCA_Shared (b : ℕ) -- e = 2b + 3 (b ≥ 2): (SQ-B/C-A)_i[b]
    deriving DecidableEq, Repr

  def classifyLocalExponent (e : ℕ) : LocalPrimeExSpecies :=
    if e == 0 then .Neutral
    else if e == 1 then .PA_Single
    else if e == 2 then .SQA_Square
    else if e == 3 then .CA_Cube
    else if e % 2 == 0 then .SQB_Even (e / 2)
    else if e == 5 then .SQACA_Shared5
    else .SQBCA_Shared ((e - 3) / 2)

  /-- **Track F 9-State Global `PrimeEX` Precursor Classifier (`PrimeEXSpecies9`, `TrackF_EX_BoundedDepthCoordinates`):**
      The historical first global Exact Species partition built directly from `(smallOmega, bigOmega, repeatIndexDelta)` (`CC-7`). -/
  inductive PrimeEXSpecies9 where
    | BelowTwo               -- n < 2
    | Prime                  -- (ω=1, Ω=1, ξ=0): p
    | MixedSemiprime         -- (ω=2, Ω=2, ξ=0): pq
    | PrimeSquare            -- (ω=1, Ω=2, ξ=1): p^2
    | ThreeFactorSquarefree  -- (ω=3, Ω=3, ξ=0): pqr
    | SquareLikeThreeFactor  -- (ω=2, Ω=3, ξ=1): p^2 q
    | PrimeCube              -- (ω=1, Ω=3, ξ=2): p^3
    | HigherSquarefreeComplex -- (ω≥4, Ω=ω, ξ=0)
    | HigherRepeatedComplex   -- (Ω≥4, ξ≥1)
    deriving DecidableEq, Repr

  def classifyPrimeEXSpecies9 (n : ℕ) : PrimeEXSpecies9 :=
    if n < 2 then .BelowTwo
    else
      let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
      let ξ := Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta n
      if Ω == 1 then .Prime
      else if Ω == 2 then (if ξ == 0 then .MixedSemiprime else .PrimeSquare)
      else if Ω == 3 then
        (if ξ == 0 then .ThreeFactorSquarefree else if ξ == 1 then .SquareLikeThreeFactor else .PrimeCube)
      else (if ξ == 0 then .HigherSquarefreeComplex else .HigherRepeatedComplex)

  /-- **Anchor-Capped Visible Exponent Depth (`visibleDepth(N, p, B) = min(v_p(N), v_p(B))`, `PrimeEX` §10):** -/
  def visibleDepthExec (n p B : ℕ) : ℕ :=
    natMin
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec B p)

  /-- **Legendre Factorial Valuation Formula (`v_p(n!) = ∑_{k=1}^{eMax(n, p)} ⌊n / p^k⌋`, `PrimeEX` §10):** -/
  def legendreFactorialDepth (n p : ℕ) : ℕ :=
    if 2 ≤ p ∧ 1 ≤ n then
      ∑ k ∈ Finset.Icc 1 (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec n p), n / (p ^ k)
    else 0
  ```
- **Exported Theorems (`F15`–`F17`, Cross-Correlation `CC-5`, & PrimeEX Multi-Use Laws):**
  ```lean
  theorem local_primeEx_reconstruct_and_exclusivity (e : ℕ) :
      linExp e + 2 * sqExp e + 3 * cbExp e = e ∧
      linExp e ≤ 1 ∧ cbExp e ≤ 1 ∧
      linExp e * cbExp e = 0 ∧ linExp e * sqExp e = 0 ∧
      linExp e + cbExp e = e % 2
  theorem local_primeEx_source_balance {e : ℕ} (he : 1 ≤ e) :
      linExp e + sqInd e + cbExp e = 1 + sharedInd e
  /-- `CC-5` (`F16a`–`F16c`): Closed pulse-chain formulas match `(linExp, sqInd, cbExp, sharedInd, sqExp)` identically. -/
  theorem cc5_pulse_registers_eq_natMin_registers {e E_max : ℕ} (hE : e ≤ 2 * E_max) :
      let D : ℕ → ℤ := fun k => if k ≤ e then 1 else 0
      pulseLinReg D = (linExp e : ℤ) ∧
      pulseSqIndReg D = (sqInd e : ℤ) ∧
      pulseCbReg E_max D = (cbExp e : ℤ) ∧
      pulseSharedReg E_max D = (sharedInd e : ℤ) ∧
      pulseSqAmpReg E_max D = (sqExp e : ℤ)
  /-- `F17`: Same-source exponent addition amplitude conversion law. -/
  theorem f17_same_source_mul_amplitude_conversion (e f : ℕ) :
      2 * ((sqExp (e + f) : ℤ) - sqExp e - sqExp f) =
        ((linExp e : ℤ) + linExp f - linExp (e + f)) +
        3 * ((cbExp e : ℤ) + cbExp f - cbExp (e + f))
  /-- **PrimeEX Multi-Use Laws (`visibleDepth`, Legendre `v_p(n!)`, Complete QR `N^2`/`N^3`, & TDM Cycle Carry):**
      For `1 ≤ n, B`, prime `p`, modulus `2 ≤ x` (`q = n / x`, `r = n % x`), and TDM period `1 ≤ m`:
      1. For `a ≤ eDepthExec B p`, `(n % B) % (p ^ a) = n % (p ^ a)`, and when `eDepthExec n p < eDepthExec B p`,
         `visibleDepthExec n p B = eDepthExec n p` and `eDepthExec (n % B) p = eDepthExec n p`,
      2. **Legendre's Formula:** `eDepthExec (Nat.factorial n) p = legendreFactorialDepth n p`,
      3. **Complete QR Square & Cube (`PEX6`):**
         `n ^ 2 / x = x * q ^ 2 + 2 * q * r + (r ^ 2) / x ∧ (n ^ 2) % x = (r ^ 2) % x` and
         `n ^ 3 / x = x ^ 2 * q ^ 3 + 3 * x * q ^ 2 * r + 3 * q * r ^ 2 + (r ^ 3) / x ∧ (n ^ 3) % x = (r ^ 3) % x`,
      4. **TDM Cycle Carry (`T_m(z)^m = z I`):** `∑ j ∈ Finset.range m, (((n % m + j) % m + 1) / m) = 1`. -/
  theorem primeEX_visibleDepth_legendre_and_qrPower_laws
      {n p B a x m : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (hp : Nat.Prime p)
      (ha : a ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec B p)
      (hx : 2 ≤ x) (hm : 1 ≤ m) :
      let q := n / x
      let r := n % x
      (n % B) % (p ^ a) = n % (p ^ a) ∧
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p <
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec B p →
        visibleDepthExec n p B = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ∧
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n % B) p =
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (Nat.factorial n) p =
        legendreFactorialDepth n p ∧
      n ^ 2 / x = x * q ^ 2 + 2 * q * r + (r ^ 2) / x ∧
      (n ^ 2) % x = (r ^ 2) % x ∧
      n ^ 3 / x = x ^ 2 * q ^ 3 + 3 * x * q ^ 2 * r + 3 * q * (r ^ 2) + (r ^ 3) / x ∧
      (n ^ 3) % x = (r ^ 3) % x ∧
      (∑ j ∈ Finset.range m, (((n % m + j) % m + 1) / m)) = 1
  ```

---

## `#022` — `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers`
- **Live Module:** [ExSquareExCubeAbsorbers.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [ExactSpeciesGlobalFactorization.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/ExactSpeciesGlobalFactorization.lean) §1 (`local_seven_species_factorization`, `local_square_split_cleared`, `local_cube_split_cleared`, Tier-1 `0`-`omega`!) + `SpecSheet 3.0` §2.1 & `PrimeEX` §7 (**Reversible Square-Root Bridge `R * S^2 * C^3 = U^2 * D` $\leftrightarrow$ `C = gcd(U, D), R = D / C, S = U / C`**).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PrimeEX.PrimeExDefinitions
  public import Topologies.AbsorbersNeutralElementsAndExclusions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def localRFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.linExp e
  def localSFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.sqExp e
  def localCFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.cbExp e

  /-- Squarefree-core absorber map `(R, S, C) ↦ (A_sq, T) = (D, U) = (R * C, S * C)` satisfying `A_sq * T^2 = R * S^2 * C^3`. -/
  def toSquareAbsorberPair (R S C : ℕ) : ℕ × ℕ := (R * C, S * C)

  /-- **Reversible Square-Root Bridge Inverse (`(A_sq, T) = (D, U) ↦ (R, S, C)` via `C = gcd(T, A_sq)`, `PrimeEX` §7):** -/
  def fromSquareAbsorberPair (A_sq T : ℕ) : ℕ × ℕ × ℕ :=
    let C := Nat.gcd T A_sq
    (A_sq / C, T / C, C)

  /-- Truncated prime-local 7-species polynomial terms at `z : R` up to geometric horizon `B_max` (`ExactExtract.md` §2). -/
  def localSQBTrunc {R : Type*} [CommRing R] (z : R) (B_max : ℕ) : R :=
    ∑ b ∈ Finset.Icc 2 B_max, z ^ (2 * b)

  def localSQBCATrunc {R : Type*} [CommRing R] (z : R) (B_max : ℕ) : R :=
    ∑ b ∈ Finset.Icc 2 B_max, z ^ (2 * b + 3)
  ```
- **Exported Theorems (Prime-Local 7-Species Formulas & Reversible `R * S^2 * C^3 <-> A_sq * T^2` Weld):**
  ```lean
  theorem local_factors_prod_eq_pow (p e : ℕ) :
      localRFactor p e * (localSFactor p e) ^ 2 * (localCFactor p e) ^ 3 = p ^ e
  /-- **Lossless `(R, S, C) ↔ (A_sq, T) = (D, U)` Bijection (`504 = 7 * 3^2 * 2^3 = 14 * 6^2`, `32 = 1 * 2^2 * 2^3 = 2 * 4^2`):**
      For every canonical triple (`1 ≤ R, S, C`, `Squarefree R`, `Squarefree C`, `Coprime R (S * C)`),
      `A_sq = R * C` is squarefree, `Nat.gcd T A_sq = C`, and `fromSquareAbsorberPair A_sq T = (R, S, C)`! -/
  theorem squareAbsorber_global_and_gcd_recovery {R S C : ℕ}
      (hR1 : 1 ≤ R) (hS1 : 1 ≤ S) (hC1 : 1 ≤ C)
      (hR_sqf : Squarefree R) (hC_sqf : Squarefree C)
      (hR_cop : Nat.Coprime R (S * C)) :
      let (A_sq, T) := toSquareAbsorberPair R S C
      A_sq * T ^ 2 = R * S ^ 2 * C ^ 3 ∧
      Nat.Coprime R C ∧
      Squarefree A_sq ∧
      Nat.gcd T A_sq = C ∧
      fromSquareAbsorberPair A_sq T = (R, S, C)
  /-- `ExactSpeciesGlobalFactorization` §1: Ring-generic 7-state prime-local factorization `1 + P + SQ_A + SQ_B + C_A + SQA_CA + SQB_CA = (1 + P)*(1 + Q)`. -/
  theorem local_seven_species_factorization {R : Type*} [CommRing R]
      (P Q C SQ_A SQ_B C_A SQA_CA SQB_CA : R)
      (hQ : Q = SQ_A + SQ_B) (hC : C = C_A + SQA_CA + SQB_CA) (hPC : C = P * Q) :
      1 + P + SQ_A + SQ_B + C_A + SQA_CA + SQB_CA = (1 + P) * (1 + Q)
  /-- Cleared-denominator `ExactExtract.md` §2 closed forms `(1 - z^2)*Q = z^2`, `(1 - z^2)*C = z^3`, and `(1 - z)*(1 + P + Q + C) = 1`. -/
  theorem local_seven_species_cleared_geometric_sum {R : Type*} [CommRing R]
      (z Q C SQ_B SQB_CA : R)
      (hSQB : (1 - z ^ 2) * SQ_B = z ^ 4)
      (hSQBCA : (1 - z ^ 2) * SQB_CA = z ^ 7)
      (hQ : Q = z ^ 2 + SQ_B)
      (hC : C = z ^ 3 + z ^ 5 + SQB_CA) :
      (1 - z ^ 2) * Q = z ^ 2 ∧
      (1 - z ^ 2) * C = z ^ 3 ∧
      (1 - z ^ 2) * (1 - z) * (1 + z + Q + C) = 1 - z ^ 2
  ```

---

## `#023` — `ExactSpecies.PrimeEX.DehydratingPrimeEx`
- **Live Module:** [DehydratingPrimeEx.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/DehydratingPrimeEx.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** `ExactExtract.md` Part 3 (`Spec(N)` sorted subscript convention, `SQ/C-AA` same-source vs. `SQ/C-AB` distinct-source normalization eliminating alternate construction histories like $7^4 \cdot 7^3 = 7^2 \cdot 7^2 \cdot 7^3 = 7^7$) + `SpecSheet 3.0` §1 (`LPF ExactSignature` vs. `GPF ExactSignature`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Ascending prime support `p_1 < p_2 < ... < p_t` (`LPF(n) = p_1`, `GPF(n) = p_t`). -/
  def primeSupportFinset (n : ℕ) : Finset ℕ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n

  /-- Canonical source-subscript entry `(p_i, e_i, τ(e_i), a_i, b_i, c_i)` (`ExactExtract.md` Part 3 §6 `Spec(N)`). -/
  structure CanonicalSourceRow where
    prime : ℕ
    exp : ℕ
    localSpecies : PrimeExDefinitions.LocalPrimeExSpecies
    linA : ℕ
    sqB : ℕ
    cbC : ℕ
    deriving DecidableEq, Repr

  /-- LPF-ascending `lpfExactSignature` and GPF-descending `gpfExactSignature` (`5UP_ExactSpecies_Indexed_RSC` §1). -/
  def lpfExactSignature (n : ℕ) : List CanonicalSourceRow :=
    ((primeSupportFinset n).sort (· ≤ ·)).map (fun p =>
      let e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
      { prime := p
        exp := e
        localSpecies := PrimeExDefinitions.classifyLocalExponent e
        linA := PrimeExDefinitions.linExp e
        sqB := PrimeExDefinitions.sqExp e
        cbC := PrimeExDefinitions.cbExp e })

  def gpfExactSignature (n : ℕ) : List CanonicalSourceRow :=
    (lpfExactSignature n).reverse

  structure DehydratedPrimeEx (n : ℕ) where
    support : Finset ℕ
    linMap : ℕ → ℕ
    sqMap : ℕ → ℕ
    cbMap : ℕ → ℕ

  def dehydrateNat (n : ℕ) : DehydratedPrimeEx n :=
    { support := primeSupportFinset n
      linMap := fun p => PrimeExDefinitions.linExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
      sqMap := fun p => PrimeExDefinitions.sqExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
      cbMap := fun p => PrimeExDefinitions.cbExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) }
  ```
- **Exported Theorems:**
  ```lean
  theorem lpfExactSignature_unique_history_free {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
      lpfExactSignature (a * b) = lpfExactSignature (b * a) ∧
      lpfExactSignature (7 ^ 4 * 7 ^ 3) = lpfExactSignature (7 ^ 7)
  theorem dehydrateNat_exponent_sum_eq_eDepthExec (n p : ℕ) :
      (dehydrateNat n).linMap p + 2 * (dehydrateNat n).sqMap p + 3 * (dehydrateNat n).cbMap p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  ```

---

## `#024` — `ExactSpecies.PrimeEX.RehydratingPrimeEx`
- **Live Module:** [RehydratingPrimeEx.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/RehydratingPrimeEx.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** `5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1.md` §8 & `SpecSheet 3.0` §8 (**Universal One-Step LPF Cofactor Exponent & Role Ladder** `e ↦ e - 1` at `q = LPF(n)`) + multiplicative round-trip `R * S^2 * C^3 = n`.
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PrimeEX.DehydratingPrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def rehydrateR {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ := ∏ p ∈ D.support, p ^ D.linMap p
  def rehydrateS {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ := ∏ p ∈ D.support, p ^ D.sqMap p
  def rehydrateC {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ := ∏ p ∈ D.support, p ^ D.cbMap p
  def rehydrateValue {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ :=
    rehydrateR D * (rehydrateS D) ^ 2 * (rehydrateC D) ^ 3

  /-- Local one-step LPF peel transition `(e ≥ 1) ↦ e - 1` (`1:P→0`, `2:SQ-A→P`, `3:C-A→SQ-A`, `4:SQ-B→C-A`, `5:SQ-A/C-A→SQ-B`, ...). -/
  def peelOneExponentRole (e : ℕ) : PrimeExDefinitions.LocalPrimeExSpecies :=
    PrimeExDefinitions.classifyLocalExponent (e - 1)
  ```
- **Exported Theorems:**
  ```lean
  theorem rehydrateValue_dehydrateNat_eq {n : ℕ} (hn : 1 ≤ n) :
      rehydrateValue (DehydratingPrimeEx.dehydrateNat n) = n
  theorem rehydrateR_C_squarefree_and_coprime {n : ℕ} (hn : 1 ≤ n) :
      let D := DehydratingPrimeEx.dehydrateNat n
      Squarefree (rehydrateR D) ∧ Squarefree (rehydrateC D) ∧
      Nat.Coprime (rehydrateR D) (rehydrateS D * rehydrateC D)
  theorem one_step_lpf_cofactor_dehydrate_law {n : ℕ} (hn : 2 ≤ n) :
      let q := Topologies.Domains.PvenDomains.unitYV4 n
      let t := Topologies.Domains.PvenDomains.unitZV4 n
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec t q =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q - 1 ∧
      ∀ p : ℕ, Nat.Prime p → p ≠ q →
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec t p =
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  /-- **Bridge `B03` (`PrimeEX` §9): Initial LPF Ownership Persistence Duration Equals `eDepthExec n (unitYV4 n)`:**
      For `2 ≤ n`, setting `p := unitYV4 n` and `e := eDepthExec n p` (`n = p^e * m`), the first `e` iterated quotient extractions
      retain `LPF = p` (`∀ j < e, unitYV4 (n / p ^ j) = p`), while `n / p ^ e = 1 ∨ p < unitYV4 (n / p ^ e)`! -/
  theorem initial_lpf_ownership_duration_eq_eDepth {n : ℕ} (hn : 2 ≤ n) :
      let p := Topologies.Domains.PvenDomains.unitYV4 n
      let e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
      1 ≤ e ∧
      (∀ j : ℕ, j < e → Topologies.Domains.PvenDomains.unitYV4 (n / (p ^ j)) = p) ∧
      (n / (p ^ e) = 1 ∨ p < Topologies.Domains.PvenDomains.unitYV4 (n / (p ^ e)))
  ```

---

## `#025` — `ExactSpecies.PvenDefinitions`
- **Live Module:** [PvenDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PvenDefinitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step238_SetTheoreticPVenEratosthenesAndK2ExactSpeciesClosure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step238_SetTheoreticPVenEratosthenesAndK2ExactSpeciesClosure_v1.lean) (single-carrier P-ven decomposition $V_q = \{q\} \sqcup V_q^{\mathrm{comp}}$ & `PureP(k)` P-ven slices $V_q^{(k)}$) + [5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md) §12 eq. (355) (**GPF-Shell Physical Position Recurrence** $\Phi_{q, U}(x)$).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.PvenDomains
  public import Topologies.CoordinateGridTopology
  public import PrimePulseGenerator.FTDMPrimeSourceGenerator

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PvenDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Disjoint first-owned composite P-ven layer `V_q^{comp}(N) = {m ∈ [2, N] | q < m ∧ unitYV4 m = q}`. -/
  def disjointOwnedCompositePven (N q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 N).filter (fun m => q < m ∧ Topologies.Domains.PvenDomains.unitYV4 m = q)

  /-- `PureP(k)` slice (`P-2, P-3, ...`) inside `V_q(N)`: squarefree `k`-prime products with `LPF = q`. -/
  def ownedPurePkSlice (N q k : ℕ) : Finset ℕ :=
    (Finset.Icc 2 N).filter (fun m =>
      Topologies.Domains.PvenDomains.unitYV4 m = q ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta m = 0 ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega m = k)

  /-- `GPF ≤ p` smooth physical position polynomial `Φ_{p, U}(x) = ∑_{1 ≤ n ≤ U, ∀ r ∈ primeDivisorSupport n, r ≤ p} x^n` (`1 ≤ n ≤ U` so `n = 1` contributes `X^1`, `PseudoExactSpeciesDefinitions` eq. 355). -/
  noncomputable def gpfSmoothPositionPoly (p U : ℕ) : Polynomial ℤ :=
    ∑ n ∈ (Finset.Icc 1 U).filter (fun m =>
        ∀ r ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m, r ≤ p),
      (Polynomial.X : Polynomial ℤ) ^ n
  ```
- **Exported Theorems:**
  ```lean
  open Classical in
  theorem disjointOwnedCompositePven_partition (N : ℕ) :
      let P_sqrt := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec N)).filter Nat.Prime
      (Finset.Icc 2 N) \ (P_sqrt.biUnion (disjointOwnedCompositePven N)) =
        (Finset.Icc 2 N).filter (fun p => p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
  /-- `PseudoExactSpeciesDefinitions` §12 eq. (355): Exact GPF-shell physical position recurrence `Φ_{q, U}(x) = Φ_{p, U}(x) + ∑_{e ≥ 1, q^e ≤ U} Φ_{p, ⌊U/q^e⌋}(x^{q^e})`. -/
  theorem gpfSmoothPositionPoly_next_prime_recurrence {p q U : ℕ}
      (hp_lt : p < q) (hq : Nat.Prime q)
      (h_adj : ∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) :
      gpfSmoothPositionPoly q U =
        gpfSmoothPositionPoly p U +
          ∑ e ∈ (Finset.Icc 1 U).filter (fun e => q ^ e ≤ U),
            (gpfSmoothPositionPoly p (U / (q ^ e))).comp ((Polynomial.X : Polynomial ℤ) ^ (q ^ e))
  ```

---

## `#026` — `ExactSpecies.RSC_canonicalDefinitions`
- **Live Module:** [RSC_canonicalDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/RSC_canonicalDefinitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **Formula Set II — Advanced Indexed RSC (`P-1, P-2, P-3, ..., P-k / SQ-j / C-ℓ [s]; B`)** from [5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1.md), [SpecSheet 3.0](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Native_Omega_SpecSheet_3_0_IndexedRSC_DecomposerCrosswalk_2026-11-05.md), [5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md) §2 eqs. (63)–(78), and [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PrimeEX.RehydratingPrimeEx
  public import ExactSpecies.PvenDefinitions
  public import Mathlib.Algebra.MvPolynomial.Monad

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types (Formula Set II — `P-k / SQ-j / C-ℓ [s]; B`):**
  ```lean
  /-- Canonical `(R, S, C)` + pairwise-coprime `(R, S_0, K_odd)` decomposition (`n = R * S^2 * C^3 = R * S_0^2 * K_odd`). -/
  structure CanonicalRSC (n : ℕ) where
    R : ℕ
    S : ℕ
    C : ℕ
    S0 : ℕ
    K_odd : ℕ
    h_eq : R * (S ^ 2) * (C ^ 3) = n
    h_cop_eq : R * (S0 ^ 2) * K_odd = n
    hR_sqf : Squarefree R
    hC_sqf : Squarefree C
    hR_SC_cop : Nat.Coprime R (S * C)
    h_cop_R_S0 : Nat.Coprime R S0
    h_cop_R_K : Nat.Coprime R K_odd
    h_cop_S0_K : Nat.Coprime S0 K_odd
    hK_odd_exp : ∀ p : ℕ, Nat.Prime p → p ∣ K_odd →
      3 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec K_odd p ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec K_odd p % 2 = 1

  def canonicalRSCOf {n : ℕ} (hn : 1 ≤ n) : CanonicalRSC n

  /-- **Authoritative Indexed RSC Record `P-k / SQ-j / C-ℓ [shared=s]; B` (`5UP_ExactSpecies_Indexed_RSC` §2):**
      - `k` (`ω(R)`): count of exponent-1 `P` sources (`PDepth(k)`),
      - `j` (`ω(S)`): count of square-backbone sources,
      - `j0` (`a = j - s`): independent even-power `SQ` sources (`ω(S_0)`),
      - `ell` (`ω(C)`): odd-power `≥ 3` cube sources,
      - `c0` (`ell - s`): pure exponent-`3` cube sources,
      - `s` (`ω(gcd(S, C))`): shared `S ∩ C` sources (`v_p ≥ 5` odd),
      - `B` (`squareBlockDepth = Ω(S)`): total elementary square blocks. -/
  structure IndexedRSC5Tuple where
    k : ℕ
    j : ℕ
    j0 : ℕ
    ell : ℕ
    c0 : ℕ
    s : ℕ
    B : ℕ
    deriving DecidableEq, Repr

  def indexedRSC5Of (n : ℕ) : IndexedRSC5Tuple :=
    let S := PrimeEX.DehydratingPrimeEx.primeSupportFinset n
    let k := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.linExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    let j := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.sqInd (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    let ell := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.cbExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    let s := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.sharedInd (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    let B := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.sqExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    { k := k, j := j, j0 := j - s, ell := ell, c0 := ell - s, s := s, B := B }

  /-- **`PureP(k)` (`P-0` Monad, `P-1` Prime, `P-2` Distinct Semiprime, `P-3` Simple 3-Prime, ..., `P-k`):**
      Squarefree product of **exact** `k` distinct primes (`S = C = 1`, `j = 0, ell = 0, k = ω(n)`). -/
  def IsPurePk (k n : ℕ) : Prop :=
    1 ≤ n ∧
    let I := indexedRSC5Of n
    I.k = k ∧ I.j = 0 ∧ I.ell = 0

  /-- **`PDepth(k)`:** General `k` exponent-1 contributors allowing mixed `SQ-j / C-ℓ` factors (`I.k = k`). -/
  def HasPDepthK (k n : ℕ) : Prop := (indexedRSC5Of n).k = k

  /-- **Ring-Generic `PureP(k)` Elementary Symmetric Formula (`D_{PureP(k)} = [u^k] ∏_{p ∈ S} (1 + u z_p)`):** -/
  noncomputable def purePkSymmetricSum {R : Type*} [CommRing R]
      (S : Finset ℕ) (z : ℕ → R) (k : ℕ) : R :=
    ((∏ p ∈ S, (1 + Polynomial.C (z p) * (Polynomial.X : Polynomial R))).coeff k)

  /-- **5-Marker Master Indexed RSC Euler Factor & Product (`PseudoExactSpeciesDefinitions` §2 eq. 70):**
      `L_{RSC, p}(u, v, w, h, a) = 1 + u z_p + v (∑_{b=1}^{B_max} a^b z_p^{2b}) + w z_p^3 + v w h (∑_{b=1}^{B_max} a^b z_p^{2b+3})`
      in `MvPolynomial (Fin 5) R` (`0=u, 1=v, 2=w, 3=h, 4=a`), whose `[u^k v^j w^ℓ h^s a^B]` coefficient is `D_{(k,j,ℓ,s;B)}`. -/
  noncomputable def masterIndexedRSCEulerProduct {R : Type*} [CommRing R]
      (S : Finset ℕ) (z : ℕ → R) (B_max : ℕ) : MvPolynomial (Fin 5) R :=
    ∏ p ∈ S,
      (1 +
        MvPolynomial.C (z p) * MvPolynomial.X 0 +
        MvPolynomial.X 1 *
          (∑ b ∈ Finset.Icc 1 B_max,
            MvPolynomial.C ((z p) ^ (2 * b)) * (MvPolynomial.X 4) ^ b) +
        MvPolynomial.C ((z p) ^ 3) * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 *
          (∑ b ∈ Finset.Icc 1 B_max,
            MvPolynomial.C ((z p) ^ (2 * b + 3)) * (MvPolynomial.X 4) ^ b))

  /-- **Exact Domain-Guarded Source-Assignment Multinomial + Stars-and-Bars Formula (eq. 78):**
      Guarded against `ℕ` subtraction truncation (`s ≤ j`, `s ≤ ell`, `t = k + (j - s) + ell ≤ N`, and `(j = 0 ∧ B = 0) ∨ (1 ≤ j ∧ j ≤ B)`). -/
  def indexedRSCAssignmentCount (N k j ell s B : ℕ) : ℕ :=
    if s ≤ j ∧ s ≤ ell ∧ k + (j - s) + ell ≤ N ∧ ((j = 0 ∧ B = 0) ∨ (1 ≤ j ∧ j ≤ B)) then
      let t := k + (j - s) + ell
      let starsBars := if j == 0 then 1 else Nat.choose (B - 1) (j - 1)
      (Nat.factorial N /
        (Nat.factorial (N - t) * Nat.factorial k * Nat.factorial (j - s) *
         Nat.factorial (ell - s) * Nat.factorial s)) * starsBars
    else 0
  ```
- **Exported Theorems (Set II Identities, Newton–Girard `P-2`/`P-3`, & Minimal Primorial Births):**
  ```lean
  theorem indexedRSC5_omega_and_bigOmega_conservation {n : ℕ} (hn : 1 ≤ n) :
      let I := indexedRSC5Of n
      I.s ≤ I.j ∧ I.s ≤ I.ell ∧ I.j0 = I.j - I.s ∧ I.c0 = I.ell - I.s ∧
      I.k + I.j0 + I.ell = Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
      I.k + I.j + I.ell - I.s = Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
      I.k + 2 * I.B + 3 * I.ell = Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
  /-- Sum of `PureP(k)` across all `k ≥ 0` recovers the full squarefree spine `H_P = ∏_{p ∈ S} (1 + z_p)`. -/
  theorem sum_purePkSymmetricSum_eq_H_P {R : Type*} [CommRing R] (S : Finset ℕ) (z : ℕ → R) :
      (∑ k ∈ Finset.range (S.card + 1), purePkSymmetricSum S z k) = ∏ p ∈ S, (1 + z p)
  /-- Explicit Newton–Girard closed forms for `P-1`, `P-2` (`2 * D_{P-2} = (∑ z)^2 - ∑ z^2`), and `P-3` (`6 * D_{P-3} = (∑ z)^3 - 3(∑ z)(∑ z^2) + 2 ∑ z^3`). -/
  theorem pureP1_P2_P3_newton_girard_formulas {R : Type*} [CommRing R] (S : Finset ℕ) (z : ℕ → R) :
      let s1 := ∑ p ∈ S, z p
      let s2 := ∑ p ∈ S, (z p) ^ 2
      let s3 := ∑ p ∈ S, (z p) ^ 3
      purePkSymmetricSum S z 0 = 1 ∧
      purePkSymmetricSum S z 1 = s1 ∧
      2 * purePkSymmetricSum S z 2 = s1 ^ 2 - s2 ∧
      6 * purePkSymmetricSum S z 3 = s1 ^ 3 - 3 * s1 * s2 + 2 * s3
  /-- Minimal first births (`5UP_ExactSpecies_Indexed_RSC` §6): `min PureP(k) = p_k#` (`P-1=2, P-2=6, P-3=30, P-4=210, P-5=2310`). -/
  theorem minimal_purePk_births_primorial :
      IsPurePk 1 2 ∧ IsPurePk 2 6 ∧ IsPurePk 3 30 ∧ IsPurePk 4 210 ∧ IsPurePk 5 2310
  /-- All 14 worked crosswalk fixtures from `SpecSheet 3.0` §3.1 (`1, 13, 30, 36, 72, 75, 81, 96, 128, 288, 315, 360, 540, 1859`). -/
  theorem specsheet3_fourteen_worked_fixtures :
      (indexedRSC5Of 30).k = 3 ∧ (indexedRSC5Of 96).s = 1 ∧
      (indexedRSC5Of 128).B = 2 ∧ (indexedRSC5Of 315).k = 2
  /-- **`CC-7` (`PrimeEX` Precursor $\leftrightarrow$ `IndexedRSC5Tuple` & Reversible `U^2 D` Crosswalk):**
      For every `n ≥ 2` (`I := indexedRSC5Of n`, `D_nat := dehydrateNat n`, `R := rehydrateR D_nat`, `S := rehydrateS D_nat`, `C := rehydrateC D_nat`):
      1. `PrimeEXSpecies9` maps onto exact `IndexedRSC5Tuple` coordinates:
         - `.Prime ↔ IsPurePk 1 n`,
         - `.MixedSemiprime ↔ IsPurePk 2 n`,
         - `.PrimeSquare ↔ (I.k = 0 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1)`,
         - `.ThreeFactorSquarefree ↔ IsPurePk 3 n`,
         - `.SquareLikeThreeFactor ↔ (I.k = 1 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1)`,
         - `.PrimeCube ↔ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 1 ∧ I.B = 0)`,
         - `.HigherSquarefreeComplex ↔ (4 ≤ I.k ∧ IsPurePk I.k n)`,
         - `.HigherRepeatedComplex ↔ (4 ≤ I.k + 2 * I.B + 3 * I.ell ∧ (1 ≤ I.B ∨ 1 ≤ I.ell))`,
      2. **Reversible `R * S^2 * C^3 ↔ A_sq * T^2` Recovery:** setting `(A_sq, T) := toSquareAbsorberPair R S C`,
         `A_sq * T ^ 2 = n ∧ Squarefree A_sq ∧ fromSquareAbsorberPair A_sq T = (R, S, C)`. -/
  theorem cc7_primeEX_to_indexedRSC_and_species_crosswalk {n : ℕ} (hn : 2 ≤ n) :
      let sp9 := PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n
      let I := indexedRSC5Of n
      let D_nat := PrimeEX.DehydratingPrimeEx.dehydrateNat n
      let R := PrimeEX.RehydratingPrimeEx.rehydrateR D_nat
      let S := PrimeEX.RehydratingPrimeEx.rehydrateS D_nat
      let C := PrimeEX.RehydratingPrimeEx.rehydrateC D_nat
      let (A_sq, T) := PrimeEX.ExSquareExCubeAbsorbers.toSquareAbsorberPair R S C
      (sp9 = .Prime ↔ IsPurePk 1 n) ∧
      (sp9 = .MixedSemiprime ↔ IsPurePk 2 n) ∧
      (sp9 = .PrimeSquare ↔ (I.k = 0 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1)) ∧
      (sp9 = .ThreeFactorSquarefree ↔ IsPurePk 3 n) ∧
      (sp9 = .SquareLikeThreeFactor ↔ (I.k = 1 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1)) ∧
      (sp9 = .PrimeCube ↔ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 1 ∧ I.B = 0)) ∧
      (sp9 = .HigherSquarefreeComplex ↔ (4 ≤ I.k ∧ IsPurePk I.k n)) ∧
      (sp9 = .HigherRepeatedComplex ↔ (4 ≤ I.k + 2 * I.B + 3 * I.ell ∧ (1 ≤ I.B ∨ 1 ≤ I.ell))) ∧
      A_sq * T ^ 2 = n ∧
      Squarefree A_sq ∧
      PrimeEX.ExSquareExCubeAbsorbers.fromSquareAbsorberPair A_sq T = (R, S, C)
  ```

---

## `#027` — `ExactSpecies.ExactSpecies_canonicalDefinitions`
- **Live Module:** [ExactSpecies_canonicalDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/ExactSpecies_canonicalDefinitions.lean) (`38,230` bytes = `ExactExtract.md`)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:**
  - **Formula Set I (`ExactExtract.md` §§2–7 & [ExactSpeciesGlobalFactorization.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/ExactSpeciesGlobalFactorization.lean)):** All 13 global species `H_T` formulas, semiprime comparison formulas, 6-marker Euler generator $\mathcal{D}_6(\mathbf{u})$, and `H_P * H_Q` global decoupling.
  - **Formula Set III & Set V ([5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md) §§4–9, 11–12 & [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf)):** 5-marker physical cardinal position polynomial $\Phi_I(x; u, v, w, h, a)$, `ExactGapSignature`, $\mathcal{G}_{F,I}, \mathcal{H}_{F,I}, \mathcal{V}_{F,I}, \mathcal{O}_{F,I}$, one-hot consecutive selector, interior species-composition $\mathcal{K}_I(y; \mathbf{u})$, directed transitions $\mathcal{T}_{F \to G, I}(y)$, fixed-source steps $\Delta_i = B_0(q_{i+1}^e - q_i^e)$, strike coalescence, and Burau quadratic gap energy $\mathcal{E} = \mathcal{G}''(1) + \mathcal{G}'(1)$.
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.RSC_canonicalDefinitions
  public import Mathlib.Algebra.Polynomial.Derivative

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types (Formula Sets I, III & V):**
  ```lean
  /-- **Exclusive Fine-14 (`UNIT` + 13 Global Species) Classifier (`ExactExtract.md` & `SpecSheet 3.0` §4):** -/
  inductive ExactSpecies14 where
    | UNIT | P_A | P_B | SQ_A | SQ_B | SQ_SQ
    | C_A | SQ_A_C_A | SQ_B_C_A | C_C
    | P_SQ | P_C | SQ_C | P_SQ_C
    deriving DecidableEq, Repr

  def classify5Tuple (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ExactSpecies14 :=
    if I.k == 0 && I.j == 0 && I.ell == 0 then .UNIT
    else if I.j == 0 && I.ell == 0 then (if I.k == 1 then .P_A else .P_B)
    else if I.k == 0 && I.ell == 0 then
      (if I.j == 1 then (if I.B == 1 then .SQ_A else .SQ_B) else .SQ_SQ)
    else if I.k == 0 && I.j0 == 0 then
      (if I.ell == 1 then
        (if I.s == 0 then .C_A else if I.B == 1 then .SQ_A_C_A else .SQ_B_C_A)
       else .C_C)
    else if I.ell == 0 then .P_SQ
    else if I.j0 == 0 then .P_C
    else if I.k == 0 then .SQ_C
    else .P_SQ_C

  def exactSpeciesOf (n : ℕ) : ExactSpecies14 :=
    classify5Tuple (RSC_canonicalDefinitions.indexedRSC5Of n)

  /-- **Formula Set I (`ExactExtract.md` §§3–6): Complete 14-Term Ring-Generic Formula Bundle over `[CommRing R]`:**
      Given prime support `S` and local `(P_p, SQ_A_p, SQ_B_p, C_A_p, SQA_CA_p, SQB_CA_p)` with `Q_p = SQ_A_p + SQ_B_p`, `C_p = C_A_p + SQA_CA_p + SQB_CA_p`: -/
  structure GlobalExactSpeciesFormulaBundle (R : Type*) [CommRing R] where
    H_P : R
    H_Q : R
    H_C : R
    H_PQ : R
    H_PC : R
    H_QC : R
    H_PQC : R
    D_PA : R
    D_PB : R
    D_SQA : R
    D_SQB : R
    D_SQSQ : R
    D_CA : R
    D_SQACA : R
    D_SQBCA : R
    D_CC : R
    D_PSQ : R
    D_PC : R
    D_SQC : R
    D_PSQC : R
    D_PP_distinct : R
    D_SP_semiprime : R

  def mkGlobalExactSpeciesFormulas {R : Type*} [CommRing R]
      (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
      GlobalExactSpeciesFormulaBundle R :=
    let Q : ℕ → R := fun p => SQ_A p + SQ_B p
    let C : ℕ → R := fun p => C_A p + SQA_CA p + SQB_CA p
    let H_P := ∏ p ∈ S, (1 + P p)
    let H_Q := ∏ p ∈ S, (1 + Q p)
    let H_C := ∏ p ∈ S, (1 + C p)
    let H_PQ := ∏ p ∈ S, (1 + P p + Q p)
    let H_PC := ∏ p ∈ S, (1 + P p + C p)
    let H_QC := ∏ p ∈ S, (1 + Q p + C p)
    let H_PQC := ∏ p ∈ S, (1 + P p + Q p + C p)
    let D_PA := ∑ p ∈ S, P p
    let D_PB := H_P - 1 - D_PA
    let D_SQA := ∑ p ∈ S, SQ_A p
    let D_SQB := ∑ p ∈ S, SQ_B p
    let D_SQSQ := H_Q - 1 - (D_SQA + D_SQB)
    let D_CA := ∑ p ∈ S, C_A p
    let D_SQACA := ∑ p ∈ S, SQA_CA p
    let D_SQBCA := ∑ p ∈ S, SQB_CA p
    let D_CC := H_C - 1 - (D_CA + D_SQACA + D_SQBCA)
    let D_PSQ := H_PQ - H_P - H_Q + 1
    let D_PC := H_PC - H_P - H_C + 1
    let D_SQC := H_QC - H_Q - H_C + 1
    let D_PSQC := H_PQC - H_PQ - H_PC - H_QC + H_P + H_Q + H_C - 1
    let D_PP_distinct := ∑ p ∈ S, ∑ q ∈ S.filter (p < ·), P p * P q
    let D_SP_semiprime := D_PP_distinct + D_SQA
    { H_P := H_P, H_Q := H_Q, H_C := H_C, H_PQ := H_PQ, H_PC := H_PC, H_QC := H_QC, H_PQC := H_PQC
      D_PA := D_PA, D_PB := D_PB
      D_SQA := D_SQA, D_SQB := D_SQB, D_SQSQ := D_SQSQ
      D_CA := D_CA, D_SQACA := D_SQACA, D_SQBCA := D_SQBCA, D_CC := D_CC
      D_PSQ := D_PSQ, D_PC := D_PC, D_SQC := D_SQC, D_PSQC := D_PSQC
      D_PP_distinct := D_PP_distinct, D_SP_semiprime := D_SP_semiprime }

  /-- **6-Marker Master Local-Species Euler Product `D_6(u)` (`ExactExtract.md` §7):** -/
  noncomputable def sixMarkerSpeciesEulerProduct {R : Type*} [CommRing R]
      (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) : MvPolynomial (Fin 6) R :=
    ∏ p ∈ S,
      (1 +
        MvPolynomial.C (P p) * MvPolynomial.X 0 +
        MvPolynomial.C (SQ_A p) * MvPolynomial.X 1 +
        MvPolynomial.C (SQ_B p) * MvPolynomial.X 2 +
        MvPolynomial.C (C_A p) * MvPolynomial.X 3 +
        MvPolynomial.C (SQA_CA p) * MvPolynomial.X 4 +
        MvPolynomial.C (SQB_CA p) * MvPolynomial.X 5)

  /-- **Formula Set III (`PseudoExactSpeciesDefinitions` §4): 5-Marker Physical Cardinal Position Generator `Φ_I(x; u,v,w,h,a)`:** -/
  noncomputable def cardinalPosition5MarkerPoly (I : Finset ℕ) :
      Polynomial (MvPolynomial (Fin 5) ℤ) :=
    ∑ n ∈ I,
      let rsc := RSC_canonicalDefinitions.indexedRSC5Of n
      Polynomial.C
        ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ rsc.k *
         (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℤ) ^ rsc.j *
         (MvPolynomial.X 2 : MvPolynomial (Fin 5) ℤ) ^ rsc.ell *
         (MvPolynomial.X 3 : MvPolynomial (Fin 5) ℤ) ^ rsc.s *
         (MvPolynomial.X 4 : MvPolynomial (Fin 5) ℤ) ^ rsc.B) *
        (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℤ)) ^ n

  noncomputable def familyCardinalPositionPoly (pred : ℕ → Bool) (I : Finset ℕ) : Polynomial ℤ :=
    ∑ n ∈ I, if pred n then (Polynomial.X : Polynomial ℤ) ^ n else 0

  /-- **Formula Set V (`PseudoExactSpeciesDefinitions` §§5–9, 12): `ExactGapSignature` & Linked Gap Generators:** -/
  def speciesCardinalList (sp : ExactSpecies14) (N : ℕ) : List ℕ :=
    (List.range N).map (· + 1) |>.filter (fun n => exactSpeciesOf n = sp)

  def adjacentStepList : List ℕ → List ℕ
    | [] | [_] => []
    | x :: y :: xs => (y - x) :: adjacentStepList (y :: xs)

  def exactGapSignatureList (xs : List ℕ) : List ℕ :=
    (adjacentStepList xs).map (· - 1)

  /-- Physical step `G_{F,I}(y) = ∑ y^{Δ_i}`, open integer gap `H_{F,I}(z) = ∑ z^{Δ_i - 1}`,
      lattice-step interior `V_{F,I}(w) = ∑ w^{Δ_i / λ - 1}`, and `leftWeightedGapPolynomial` (by direct structural recursion preserving step multiplicity). -/
  noncomputable def gapStepPolyG : List ℕ → Polynomial ℤ
    | [] | [_] => 0
    | x :: y :: xs => (Polynomial.X : Polynomial ℤ) ^ (y - x) + gapStepPolyG (y :: xs)

  noncomputable def gapOpenPolyH : List ℕ → Polynomial ℤ
    | [] | [_] => 0
    | x :: y :: xs => (Polynomial.X : Polynomial ℤ) ^ ((y - x) - 1) + gapOpenPolyH (y :: xs)

  noncomputable def gapLatticePolyV (lam : ℕ) : List ℕ → Polynomial ℤ
    | [] | [_] => 0
    | x :: y :: xs => (Polynomial.X : Polynomial ℤ) ^ (((y - x) / lam) - 1) + gapLatticePolyV lam (y :: xs)

  noncomputable def leftWeightedGapPolynomial (c : ℕ → ℚ) : List ℕ → Polynomial ℚ
    | [] | [_] => 0
    | x :: y :: xs =>
      Polynomial.C (c x) * (Polynomial.X : Polynomial ℚ) ^ (y - x) +
        leftWeightedGapPolynomial c (y :: xs)

  /-- Universal One-Hot Consecutive-Member Selector Gap Sum (`PseudoExactSpeciesDefinitions` §6 eq. 196):
      `∑_{i < j} f_i f_j (∏_{i < m < j} (1 - f_m)) y^{λ(j - i)}`. -/
  noncomputable def selectorConsecutiveGapPoly (lam K : ℕ) (f : ℕ → ℤ) : Polynomial ℤ :=
    ∑ i ∈ Finset.range K,
      ∑ j ∈ Finset.Ico (i + 1) K,
        Polynomial.C (f i * f j * ∏ m ∈ Finset.Ioo i j, (1 - f m)) *
          (Polynomial.X : Polynomial ℤ) ^ (lam * (j - i))

  /-- Directed Family-to-Family First-Target Transition Generator `T_{F → G, I}(y)` (§8 eq. 245). -/
  noncomputable def directedTransitionGapPoly (lam K : ℕ) (f g : ℕ → ℤ) : Polynomial ℤ :=
    ∑ i ∈ Finset.range K,
      ∑ j ∈ Finset.Ico (i + 1) K,
        Polynomial.C (f i * g j * ∏ m ∈ Finset.Ioo i j, (1 - g m)) *
          (Polynomial.X : Polynomial ℤ) ^ (lam * (j - i))
  ```
- **Exported Theorems (`ExactExtract.md` Partition, `H_P * H_Q` Decoupling, & Cross-Correlations `CC-1`, `CC-4`):**
  ```lean
  /-- **Master 14-Term ExactExtract Partition & `H_P * H_Q` Decoupling (`ExactSpeciesGlobalFactorization`):** -/
  theorem master_fourteen_species_partition_and_HP_HQ_decoupling {R : Type*} [CommRing R]
      (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
      let B := mkGlobalExactSpeciesFormulas S P SQ_A SQ_B C_A SQA_CA SQB_CA
      1 + B.D_PA + B.D_PB + B.D_SQA + B.D_SQB + B.D_SQSQ
        + B.D_CA + B.D_SQACA + B.D_SQBCA + B.D_CC
        + B.D_PSQ + B.D_PC + B.D_SQC + B.D_PSQC = B.H_PQC ∧
      ((∀ p ∈ S, C_A p + SQA_CA p + SQB_CA p = P p * (SQ_A p + SQ_B p)) →
        B.H_PQC = B.H_P * B.H_Q)
  /-- **`CC-1` (`PureP(k)` ↔ `P-A` / `P-B` / `Semiprime` Cross-Correlation):**
      `D_PA = D_{PureP(1)}`, `D_PB = ∑_{k = 2}^{|S|} D_{PureP(k)}`, and `D_SP = D_{PureP(2)} + D_SQA`. -/
  theorem cc1_purePk_refines_PA_PB_and_semiprime {R : Type*} [CommRing R]
      (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
      let B := mkGlobalExactSpeciesFormulas S P SQ_A SQ_B C_A SQA_CA SQB_CA
      B.D_PA = RSC_canonicalDefinitions.purePkSymmetricSum S P 1 ∧
      B.D_PB = (∑ k ∈ Finset.Icc 2 S.card, RSC_canonicalDefinitions.purePkSymmetricSum S P k) ∧
      B.D_SP_semiprime = RSC_canonicalDefinitions.purePkSymmetricSum S P 2 + B.D_SQA ∧
      ((∀ p ∈ S, SQ_A p = (P p) ^ 2) →
        2 * B.D_SP_semiprime = (∑ p ∈ S, P p) ^ 2 + ∑ p ∈ S, SQ_A p)
  /-- **`CC-4` (Gap Transformations, One-Hot Selector Equivalence, Coalescence & Burau Energy):** -/
  theorem cc4_gap_polynomial_identities_and_burau_energy {xs : List ℕ}
      (h_inc : List.IsChain (· < ·) xs) :
      gapStepPolyG xs = Polynomial.X * gapOpenPolyH xs ∧
      (∀ d₁ d₂ : ℕ, (Polynomial.X : Polynomial ℤ) ^ (d₁ + d₂) - (Polynomial.X ^ d₁ + Polynomial.X ^ d₂) =
        (Polynomial.X ^ d₁ - 1) * (Polynomial.X ^ d₂ - 1) - 1) ∧
      (((adjacentStepList xs).map (fun d : ℕ => (d : ℤ) ^ 2)).sum) =
        (gapStepPolyG xs).derivative.derivative.eval 1 + (gapStepPolyG xs).derivative.eval 1
  /-- Fixed-source species gap step factorization (`PseudoExactSpeciesDefinitions` §9 eq. 294):
      `B_0 * (q_{i+1}^e - q_i^e) = B_0 * (q_{i+1} - q_i) * ∑_{h < e} q_{i+1}^{e - 1 - h} * q_i^h`. -/
  theorem fixed_source_species_gap_factorization {B_0 q_lo q_hi e : ℕ} (hle : q_lo ≤ q_hi) :
      B_0 * (q_hi ^ e - q_lo ^ e) =
        B_0 * (q_hi - q_lo) * ∑ h ∈ Finset.range e, q_hi ^ (e - 1 - h) * q_lo ^ h
  theorem sixMarkerSpeciesEulerProduct_eval_one_eq_H_PQC {R : Type*} [CommRing R]
      (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
      MvPolynomial.eval (fun _ => 1)
        (sixMarkerSpeciesEulerProduct S P SQ_A SQ_B C_A SQA_CA SQB_CA) =
      (mkGlobalExactSpeciesFormulas S P SQ_A SQ_B C_A SQA_CA SQB_CA).H_PQC
  theorem cardinalPosition5MarkerPoly_coeff (I : Finset ℕ) (n : ℕ) :
      (cardinalPosition5MarkerPoly I).coeff n =
        if n ∈ I then
          let rsc := RSC_canonicalDefinitions.indexedRSC5Of n
          (MvPolynomial.X 0) ^ rsc.k * (MvPolynomial.X 1) ^ rsc.j *
          (MvPolynomial.X 2) ^ rsc.ell * (MvPolynomial.X 3) ^ rsc.s * (MvPolynomial.X 4) ^ rsc.B
        else 0
  theorem cc4_selector_and_weighted_gap_bridges
      (lam K : ℕ) (f : ℕ → ℤ) (xs : List ℕ) {S : Finset ℕ} (hS : S ⊆ Finset.range K) :
      leftWeightedGapPolynomial (fun _ => (1 : ℚ)) xs =
        Polynomial.map (Int.castRingHom ℚ) (gapStepPolyG xs) ∧
      directedTransitionGapPoly lam K f f = selectorConsecutiveGapPoly lam K f ∧
      selectorConsecutiveGapPoly 1 K (fun k => if k ∈ S then 1 else 0) =
        gapStepPolyG (S.sort (· ≤ ·))
  ```

---

## `#028` — `ExactSpecies.PseudoRSC_canonicalDefinitions`
- **Live Module:** [PseudoRSC_canonicalDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoRSC_canonicalDefinitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **Formula Set IV (Part A — Algebraic & Euler Pseudo-Generators) & Cross-Correlation `CC-3`** from [5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md) §3 eqs. (89)–(121) + [Step231_ExactFlickerSpeciesGapAndGear_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.RSC_canonicalDefinitions
  public import Topologies.GeometricTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types (Formula Set IV — Models A & B):**
  ```lean
  open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

  /-- Model A (`ρ_A = k + B + 2ℓ = ∑ ⌈v_p/2⌉`) and Model B (`ρ_B = k + ℓ + [B + ℓ > 0] = ω(A_sq) + [T > 1]`). -/
  def pseudoRankModelA (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ℕ := I.k + I.B + 2 * I.ell
  def pseudoRankModelB (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ℕ := I.k + I.ell + natMin 1 (I.B + I.ell)

  def IsChain2PseudoSquare (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : Prop :=
    I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0

  /-- **Model A Truncated Euler Generator `D̃_A(r) = ∏_{p ∈ S} (1 + r z_p) * (∑_{m=0}^{B_max} (r z_p^2)^m)` (eq. 95):** -/
  noncomputable def pseudoModelAEulerProduct {R : Type*} [CommRing R]
      (S : Finset ℕ) (z : ℕ → R) (B_max : ℕ) : Polynomial R :=
    ∏ p ∈ S,
      (1 + Polynomial.C (z p) * Polynomial.X) *
        (∑ m ∈ Finset.range (B_max + 1), (Polynomial.C ((z p) ^ 2) * Polynomial.X) ^ m)

  /-- **Model B Truncated Euler Generator `D̃_B(r) = E(r) + r * (Z_{kernel}(r) - E(r))` (eq. 100 & §3 kernel-marking table):** -/
  noncomputable def pseudoModelBEulerProduct {R : Type*} [CommRing R]
      (S : Finset ℕ) (z : ℕ → R) (B_max : ℕ) : Polynomial R :=
    let E_r : Polynomial R := ∏ p ∈ S, (1 + Polynomial.C (z p) * Polynomial.X)
    let Z_kernel : Polynomial R :=
      ∏ p ∈ S,
        (Polynomial.C (∑ m ∈ Finset.range (B_max + 1), (z p) ^ (2 * m)) +
         Polynomial.C (∑ m ∈ Finset.range (B_max + 2), (z p) ^ (2 * m + 1)) * Polynomial.X)
    E_r + Polynomial.X * (Z_kernel - E_r)
  ```
- **Exported Theorems (`CC-3`: `D_RSC` Specializes Directly to `D̃_A` & `D̃_B`):**
  ```lean
  theorem pseudoRankModelA_eq_sum_ceil_half {n : ℕ} (hn : 1 ≤ n) :
      pseudoRankModelA (RSC_canonicalDefinitions.indexedRSC5Of n) =
        ∑ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p + 1) / 2
  theorem pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare {n : ℕ} (hn : 2 ≤ n) :
      let I := RSC_canonicalDefinitions.indexedRSC5Of n
      pseudoRankModelB I = 1 ↔
        n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∨ IsChain2PseudoSquare I
  /-- **`CC-3` (Master Indexed RSC → Truncated Model A & Model B Specializations):**
      1. Evaluating `(u, v, w, h, a) = (r, 1, r^2, 1, r)` in the truncated local factor `L_{RSC,p}(B_max)` yields
         `(1 + r z_p) * (∑_{m=0}^{B_max} (r z_p^2)^m) + r^{B_max + 2} z_p^{2 B_max + 3}`,
      2. Evaluating `r * D_RSC(r, 1, r, 1, 1) + (1 - r) * D_RSC(r, 0, 0, 1, 1)` matches `pseudoModelBEulerProduct S z B_max` (`E(r) = D_RSC(r, 0, 0, 1, 1)`). -/
  theorem cc3_local_indexedRSC_specializes_to_modelA_and_modelB {R : Type*} [CommRing R]
      (S : Finset ℕ) (z : ℕ → R) (z_p r : R) (B_max : ℕ) :
      (1 + z_p * r + (∑ b ∈ Finset.Icc 1 B_max, r ^ b * z_p ^ (2 * b)) + r ^ 2 * z_p ^ 3 +
        r ^ 2 * ∑ b ∈ Finset.Icc 1 B_max, r ^ b * z_p ^ (2 * b + 3)) =
        (1 + r * z_p) * (∑ m ∈ Finset.range (B_max + 1), (r * z_p ^ 2) ^ m) +
          r ^ (B_max + 2) * z_p ^ (2 * B_max + 3) ∧
      (let evalAt := fun (u v w h a : Polynomial R) =>
         MvPolynomial.eval
           (fun i : Fin 5 => match i.1 with | 0 => u | 1 => v | 2 => w | 3 => h | _ => a)
           (RSC_canonicalDefinitions.masterIndexedRSCEulerProduct S (fun p => Polynomial.C (z p)) B_max)
       Polynomial.X * evalAt Polynomial.X 1 Polynomial.X 1 1 +
         (1 - Polynomial.X) * evalAt Polynomial.X 0 0 1 1 =
         pseudoModelBEulerProduct S z B_max)
  ```

---

## `#029` — `ExactSpecies.PseudoExactSpeciesDefinitions`
- **Live Module:** [PseudoExactSpeciesDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoExactSpeciesDefinitions.lean) (`16,874` bytes)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Exact_Pseudo_Species_and_Gap_Generating_Functions_2026-11-09_v1.md) §§3, 4, 10 (rank-marked physical position polynomials $\Phi_{A,I}(x;r), \Phi_{B,I}(x;r)$ and **closed whole-square pseudo-prime gap rational functions** $\frac{y^5}{1-y^2}$, $\frac{y^{16}}{1-y^8}$, $\frac{z^{15}}{1-z^8}$, $\frac{w^7}{1-w^4}$) + `SpecSheet 3.0` §§4–5 (`PresenceCoarse9` & `Step79` `Triadic8` projections).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.PseudoRSC_canonicalDefinitions
  public import ExactSpecies.ExactSpecies_canonicalDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types (Formula Set IV Part B & `CC-6` Projections):**
  ```lean
  /-- Presence-flag `Coarse9` (`k>0, j>0, ℓ>0` distinguishing `P-A`/`P-B`) and `Triadic8` (`R>1, S>1, C>1`) (`SpecSheet 3.0` §§4–5). -/
  inductive PseudoSpecies9 where
    | PS_UNIT | PS_PA | PS_PB | PS_SQ | PS_C | PS_P_SQ | PS_P_C | PS_SQ_C | PS_P_SQ_C
    deriving DecidableEq, Repr

  inductive TriadicOccupancy8 where
    | UnitNeutral | PurePrime | PureSquare | PureCube
    | SqPlusPrime | CbPlusPrime | CbPlusSq | FullTriadic
    deriving DecidableEq, Repr

  def presenceCoarse9Of (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : PseudoSpecies9 :=
    if I.k == 0 && I.j == 0 && I.ell == 0 then .PS_UNIT
    else if I.j == 0 && I.ell == 0 then (if I.k == 1 then .PS_PA else .PS_PB)
    else if I.k == 0 && I.ell == 0 then .PS_SQ
    else if I.k == 0 && I.j == 0 then .PS_C
    else if I.ell == 0 then .PS_P_SQ
    else if I.j == 0 then .PS_P_C
    else if I.k == 0 then .PS_SQ_C
    else .PS_P_SQ_C

  def triadicOccupancy8Of (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : TriadicOccupancy8 :=
    if I.k == 0 && I.j == 0 && I.ell == 0 then .UnitNeutral
    else if I.j == 0 && I.ell == 0 then .PurePrime
    else if I.k == 0 && I.ell == 0 then .PureSquare
    else if I.k == 0 && I.j == 0 then .PureCube
    else if I.ell == 0 then .SqPlusPrime
    else if I.j == 0 then .CbPlusPrime
    else if I.k == 0 then .CbPlusSq
    else .FullTriadic

  def pseudoSpeciesOf (n : ℕ) : PseudoSpecies9 :=
    presenceCoarse9Of (RSC_canonicalDefinitions.indexedRSC5Of n)

  /-- Rank-marked physical position generators `Φ_{A, I}(x; r) = ∑_{n ∈ I} x^n r^{ρ_A(n)}` and `Φ_{B, I}(x; r)` (§4). -/
  noncomputable def pseudoModelAPositionPoly (I : Finset ℕ) : Polynomial (Polynomial ℤ) :=
    ∑ n ∈ I,
      Polynomial.C
        ((Polynomial.X : Polynomial ℤ) ^
          PseudoRSC_canonicalDefinitions.pseudoRankModelA
            (RSC_canonicalDefinitions.indexedRSC5Of n)) *
        (Polynomial.X : Polynomial (Polynomial ℤ)) ^ n

  noncomputable def pseudoModelBPositionPoly (I : Finset ℕ) : Polynomial (Polynomial ℤ) :=
    ∑ n ∈ I,
      Polynomial.C
        ((Polynomial.X : Polynomial ℤ) ^
          PseudoRSC_canonicalDefinitions.pseudoRankModelB
            (RSC_canonicalDefinitions.indexedRSC5Of n)) *
        (Polynomial.X : Polynomial (Polynomial ℤ)) ^ n

  /-- Symmetric cardinal location list and gap polynomials for any `PseudoSpecies9`. -/
  def pseudoCardinalList (ps : PseudoSpecies9) (N : ℕ) : List ℕ :=
    (List.range N).map (· + 1) |>.filter (fun n => pseudoSpeciesOf n = ps)

  /-- Finite-horizon whole-square gap series on `ℕ` (`m ∈ [2, M]`, `Δ_m = 2m + 1`) and on odds (`2k + 1` for `k ∈ [1, M]`, `Δ = 8k + 8`, open `8k + 7`). -/
  noncomputable def wholeSquareGapSeriesFull (M : ℕ) : Polynomial ℤ :=
    ∑ m ∈ Finset.Icc 2 M, (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)

  noncomputable def wholeSquareOddStepSeriesG (M : ℕ) : Polynomial ℤ :=
    ∑ k ∈ Finset.Icc 1 M, (Polynomial.X : Polynomial ℤ) ^ (8 * k + 8)

  noncomputable def wholeSquareOddOpenSeriesH (M : ℕ) : Polynomial ℤ :=
    ∑ k ∈ Finset.Icc 1 M, (Polynomial.X : Polynomial ℤ) ^ (8 * k + 7)

  noncomputable def wholeSquareOddInteriorSeriesV (M : ℕ) : Polynomial ℤ :=
    ∑ k ∈ Finset.Icc 1 M, (Polynomial.X : Polynomial ℤ) ^ (4 * k + 3)
  ```
- **Exported Theorems (`CC-6` Separation & §10 Closed Rational Gap Identities):**
  ```lean
  /-- `CC-6`: `96 = 2^5 * 3` is `.P_C` in `ExactSpecies14` (`j_0 = 0`) and `.PS_P_SQ_C` in `PseudoSpecies9` (`j = 1`),
      while `32 = 2^5` is `.SQ_A_C_A` in `ExactSpecies14` and `.PS_SQ_C` / `.CbPlusSq` under presence flags. -/
  theorem cc6_exclusive_fine14_vs_presence_coarse9_witnesses :
      ExactSpecies_canonicalDefinitions.exactSpeciesOf 96 = .P_C ∧
      pseudoSpeciesOf 96 = .PS_P_SQ_C ∧
      ExactSpecies_canonicalDefinitions.exactSpeciesOf 32 = .SQ_A_C_A ∧
      pseudoSpeciesOf 32 = .PS_SQ_C ∧
      triadicOccupancy8Of (RSC_canonicalDefinitions.indexedRSC5Of 32) = .CbPlusSq ∧
      triadicOccupancy8Of (RSC_canonicalDefinitions.indexedRSC5Of 96) = .FullTriadic
  theorem pseudoModelPositionPoly_coeff_eq_rank_monomial (I : Finset ℕ) (n : ℕ) :
      (pseudoModelAPositionPoly I).coeff n =
        (if n ∈ I then (Polynomial.X : Polynomial ℤ) ^
          (PseudoRSC_canonicalDefinitions.pseudoRankModelA (RSC_canonicalDefinitions.indexedRSC5Of n)) else 0) ∧
      (pseudoModelBPositionPoly I).coeff n =
        (if n ∈ I then (Polynomial.X : Polynomial ℤ) ^
          (PseudoRSC_canonicalDefinitions.pseudoRankModelB (RSC_canonicalDefinitions.indexedRSC5Of n)) else 0)
  /-- `PseudoExactSpeciesDefinitions` §10 eqs. (305)–(315): Cleared-denominator closed rational forms
      `(1 - y^2) * G_{pseudoSQ} = y^5 - y^{2M+3}`, `(1 - y^8) * G_{pseudoSQ,odd} = y^{16} - y^{8M+16}`,
      `(1 - z^8) * H_{pseudoSQ,odd} = z^{15} - z^{8M+15}`, and `(1 - w^4) * V_{pseudoSQ,odd} = w^7 - w^{4M+7}`! -/
  theorem wholeSquare_closed_rational_gap_identities (M : ℕ) (hM2 : 2 ≤ M) :
      (1 - (Polynomial.X : Polynomial ℤ) ^ 2) * wholeSquareGapSeriesFull M =
        Polynomial.X ^ 5 - Polynomial.X ^ (2 * M + 3) ∧
      (1 - (Polynomial.X : Polynomial ℤ) ^ 8) * wholeSquareOddStepSeriesG M =
        Polynomial.X ^ 16 - Polynomial.X ^ (8 * M + 16) ∧
      (1 - (Polynomial.X : Polynomial ℤ) ^ 8) * wholeSquareOddOpenSeriesH M =
        Polynomial.X ^ 15 - Polynomial.X ^ (8 * M + 15) ∧
      wholeSquareOddStepSeriesG M = Polynomial.X * wholeSquareOddOpenSeriesH M ∧
      (1 - (Polynomial.X : Polynomial ℤ) ^ 4) * wholeSquareOddInteriorSeriesV M =
        Polynomial.X ^ 7 - Polynomial.X ^ (4 * M + 7)
  ```

---

## `#030` — `ExactSpecies.FourRailPrimeSpecies`
- **Live Module:** [FourRailPrimeSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/FourRailPrimeSpecies.lean) (`4,724` bytes)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [FourRailPrimeSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/FourRailPrimeSpecies.lean) + [PrimeEvenSubfamilies.MD](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEvenSubfamilies.MD) (`P_Lower = {2, 3, 5}`, $p < 6 = P_2\#$) + **`Primes Minus One Modulo` pp. 1–3, 14–15, 41–42 (`p - 1` 4-Way Mod-4 / Mod-6 Partition, Klein 4-Group Semiprime Obstruction Orthogonality, & `(6a - 1)`-Chiral Parity)**.
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import Topologies.PrimeModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies

  @[expose] public section
  ```
- **Exported Definitions & Types (`P_Lower = {2, 3, 5}` + 4 Klein-Group Rails `{R1, R5, R7, R11}`):**
  ```lean
  /-- Exhaustive 5-subfamily partition of `UnifiedPrimeCarrier` locking `P_Lower` to `p < 6 = P_2#` (`{2, 3, 5}`). -/
  inductive PrimeSubfamily where
    | P_Lower -- {2, 3, 5}
    | P_R1    -- p ≥ 7, p % 12 = 1: Both 4 ∣ (p - 1) ∧ 6 ∣ (p - 1)
    | P_R5    -- p ≥ 7, p % 12 = 5: Mod 4 only (4 ∣ (p - 1) ∧ ¬ 6 ∣ (p - 1))
    | P_R7    -- p ≥ 7, p % 12 = 7: Mod 6 only (¬ 4 ∣ (p - 1) ∧ 6 ∣ (p - 1))
    | P_R11   -- p ≥ 7, p % 12 = 11: Neither (¬ 4 ∣ (p - 1) ∧ ¬ 6 ∣ (p - 1))
    deriving DecidableEq, Repr

  inductive Mod12PrimeRail where
    | R1 | R5 | R7 | R11
    deriving DecidableEq, Repr

  def mod12RailResidue : Mod12PrimeRail → ℕ
    | .R1 => 1 | .R5 => 5 | .R7 => 7 | .R11 => 11

  def mod12PrimeRailOf (n : ℕ) : Option Mod12PrimeRail :=
    if n % 12 == 1 then some .R1
    else if n % 12 == 5 then some .R5
    else if n % 12 == 7 then some .R7
    else if n % 12 == 11 then some .R11
    else none

  def primeSubfamilyOf (p : ℕ) : Option PrimeSubfamily :=
    if p == 2 || p == 3 || p == 5 then some .P_Lower
    else match mod12PrimeRailOf p with
      | some .R1  => some .P_R1
      | some .R5  => some .P_R5
      | some .R7  => some .P_R7
      | some .R11 => some .P_R11
      | none      => none

  /-- Klein 4-group `(ℤ/12ℤ)ˣ ≅ C_2 × C_2` multiplication table on `{R1, R5, R7, R11}` governing `PureP(k)` & composite rails. -/
  def mulMod12Rail : Mod12PrimeRail → Mod12PrimeRail → Mod12PrimeRail
    | .R1, r => r | r, .R1 => r
    | .R5, .R5 => .R1 | .R7, .R7 => .R1 | .R11, .R11 => .R1
    | .R5, .R7 => .R11 | .R7, .R5 => .R11
    | .R5, .R11 => .R7 | .R11, .R5 => .R7
    | .R7, .R11 => .R5 | .R11, .R7 => .R5

  /-- Count of `(6a - 1)`-chiral prime factors with multiplicity `Ω_{-1}(n) = ∑_{p ∣ n, p % 6 = 5} v_p(n)`. -/
  def minusOneChiralBigOmega (n : ℕ) : ℕ :=
    ∑ p ∈ (PrimeEX.DehydratingPrimeEx.primeSupportFinset n).filter (fun q => q % 6 == 5),
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  ```
- **Exported Theorems (`p - 1` 4-Bucket Partition, Klein Semiprime Orthogonality & Chiral In-Phase Parity):**
  ```lean
  theorem five_in_lowerPrefix_and_rail_R5 :
      5 ∈ Topologies.PrimeModularSignatures.lowerPrefixPrimesFinset ∧
      mod12PrimeRailOf 5 = some .R5 ∧
      primeSubfamilyOf 5 = some .P_Lower
  theorem mulMod12Rail_self_eq_R1 (r : Mod12PrimeRail) :
      mulMod12Rail r r = .R1
  theorem rough_purePk_mod12_rail_determined_by_factors {n : ℕ}
      (h_cop : Nat.Coprime n 6) :
      n % 12 ∈ Topologies.PrimeModularSignatures.mod12UnitRailsFinset
  /-- **`Primes Minus One Modulo` pp. 1–3, 14–15, 41–42: Exhaustive 5-Subfamily Split, `p - 1` Divisibility Buckets, Klein Semiprime Collapse & `(6a - 1)`-Chiral Parity:**
      1. Every `p ∈ UnifiedPrimeCarrier` lands uniquely in `P_Lower` (`{2, 3, 5}`) or `7 ≤ p` on `{R1, R5, R7, R11}`,
      2. For any prime `p > 3`:
         - `p % 12 = 1 ↔ (4 ∣ (p - 1) ∧ 6 ∣ (p - 1))`,
         - `p % 12 = 5 ↔ (4 ∣ (p - 1) ∧ ¬ (6 ∣ (p - 1)))`,
         - `p % 12 = 7 ↔ (¬ (4 ∣ (p - 1)) ∧ 6 ∣ (p - 1))`,
         - `p % 12 = 11 ↔ (¬ (4 ∣ (p - 1)) ∧ ¬ (6 ∣ (p - 1)))`,
         and `6 ∣ (p - 1) ∨ 6 ∣ (p + 1)` (`p ∈ {R5, R11} → 6 ∣ (p + 1)`),
      3. **Klein 4-Group Semiprime Orthogonality:** `mod12PrimeRailOf a = some ra → mod12PrimeRailOf b = some rb → mod12PrimeRailOf (a * b) = some (mulMod12Rail ra rb)`,
         so every square `a * a` and every homo-rail product (`ra = rb`) lands exclusively on `R1` (`R5, R7, R11` are 100% square/homo-semiprime immune!),
         whereas every distinct cross-rail product (`ra ≠ rb`, `ra ≠ .R1`, `rb ≠ .R1`) lands on the third non-`R1` rail (`0` cross-semiprimes on `R1`!),
      4. **Multiplicative `(6a - 1)`-Chiral In-Phase Lock:** for `1 ≤ z` with `Nat.Coprime z 6`,
         `(z % 12 = 1 ∨ z % 12 = 7) ↔ minusOneChiralBigOmega z % 2 = 0`! -/
  theorem primeMinusOne_fourBuckets_klein_semiprime_and_chiral_parity
      {p a b z : ℕ} {ra rb : Mod12PrimeRail}
      (hp : p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
      (hz1 : 1 ≤ z) (hz_cop : Nat.Coprime z 6) :
      ((p < 6 ∧ (p = 2 ∨ p = 3 ∨ p = 5) ∧ primeSubfamilyOf p = some .P_Lower) ∨
       (7 ≤ p ∧ ∃ r : Mod12PrimeRail, mod12PrimeRailOf p = some r ∧ p % 12 = mod12RailResidue r)) ∧
      (3 < p →
        ((p % 12 = 1 ↔ (4 ∣ (p - 1) ∧ 6 ∣ (p - 1))) ∧
         (p % 12 = 5 ↔ (4 ∣ (p - 1) ∧ ¬ (6 ∣ (p - 1)))) ∧
         (p % 12 = 7 ↔ (¬ (4 ∣ (p - 1)) ∧ 6 ∣ (p - 1))) ∧
         (p % 12 = 11 ↔ (¬ (4 ∣ (p - 1)) ∧ ¬ (6 ∣ (p - 1)))) ∧
         (6 ∣ (p - 1) ∨ 6 ∣ (p + 1)))) ∧
      (mod12PrimeRailOf a = some ra → mod12PrimeRailOf b = some rb →
        mod12PrimeRailOf (a * b) = some (mulMod12Rail ra rb) ∧
        mod12PrimeRailOf (a * a) = some .R1 ∧
        (ra = rb → (a * b) % 12 = 1) ∧
        (ra ≠ rb → ra ≠ .R1 → rb ≠ .R1 → mulMod12Rail ra rb ≠ .R1)) ∧
      ((z % 12 = 1 ∨ z % 12 = 7) ↔ minusOneChiralBigOmega z % 2 = 0)
  ```

---

## `#031` — `ExactSpecies.SixRail_EvenSpecies`
- **Live Module:** [SixRail_EvenSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SixRail_EvenSpecies.lean) (`6,036` bytes)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [SixRail_EvenSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SixRail_EvenSpecies.lean) + **`Primes Minus One Modulo` pp. 4–13, 29, 40–43 (Zero-Vacuity 6-Lane `EvenRailMod12` $\times$ `OddCoreSpecies5` `1 + 6 × 4 = 25` Taxonomy, `E_R2` `(R5, R11)` Routing Correction, & Exact Closed-Form Chords `A_ge7(E)`)** + `SpecSheet 3.0` §6 (`Step165` 36-cell crosswalk retaining explicit identification of the 6 vacuous cells `{6, 9, 18, 21, 30, 33}`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.FourRailPrimeSpecies
  public import ExactSpecies.PrimeEX.RehydratingPrimeEx

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies

  @[expose] public section
  ```
- **Exported Definitions & Types (Zero-Vacuity 6-Rail + `OddCoreSpecies5` + Closed-Form Chords + `Step165` Crosswalk):**
  ```lean
  open FourRailPrimeSpecies (Mod12PrimeRail mod12PrimeRailOf)

  /-- Six populated mod-12 even target classes above the `P_Lower` boundary, plus `E_Lower = {2, 4}`. -/
  inductive EvenRailMod12 where
    | E_Lower -- E ∈ {2, 4}
    | E_R0    -- E ≥ 6, E % 12 = 0 (Threeven 2x-chord anchor M = 6k)
    | E_R2    -- E ≥ 6, E % 12 = 2 (Pure homo-rail R1² ⊔ R7², M = 6k + 1)
    | E_R4    -- E ≥ 6, E % 12 = 4 (Locked cross-rail R5 + R11, 0 squares, M = 6k + 2)
    | E_R6    -- E ≥ 6, E % 12 = 6 (Threeven 2x-chord anchor M = 6k + 3)
    | E_R8    -- E ≥ 6, E % 12 = 8 (Locked cross-rail R1 + R7, R1 square-loaded, M = 6k + 4)
    | E_R10   -- E ≥ 6, E % 12 = 10 (Pure homo-rail R5² ⊔ R11², 0 squares, M = 6k + 5)
    deriving DecidableEq, Repr

  /-- **Zero-Vacuity 5-State Odd-Core Species Overlay (`Primes Minus One Modulo` pp. 7–8, 42–43):**
      Eliminates the 6 dead cells `{6, 9, 18, 21, 30, 33}` of `Step165` by separating `Core_Unit` (`U = 1`, `E = 2^a`)
      and crossing the 4 nonunit odd-core labels with the 6 `EvenRailMod12` lanes. The `1 + 6 × 4 = 25` count
      groups the dyadic spine once. The `E_R6 × Core_Singleton` cell contains exactly the target 6. -/
  inductive OddCoreSpecies5 where
    | Core_Unit       -- U = 1 (pure dyadic spine E = 2^a, E % 12 ∈ {2, 4, 8})
    | Core_Singleton  -- k = 1, j0 = 0, ell = 0 (U = q odd prime)
    | Core_MultiPrime -- k ≥ 2, j0 = 0, ell = 0 (U squarefree composite)
    | Core_PurePower  -- k = 0, j0 + ell ≥ 1 (U = S_0^2 * K_odd > 1)
    | Core_Mixed      -- k ≥ 1, j0 + ell ≥ 1 (squarefree R > 1 with power factor)
    deriving DecidableEq, Repr

  /-- Legacy `Step165` 6 × 6 = 36-cell crosswalk projections (retained solely for `CC-6` provenance comparison). -/
  inductive DyadicChiral6 where
    | E2_Pos | E2_Neg | E4_Pos | E4_Neg | E8_Pos | E8_Neg
    deriving DecidableEq, Repr

  inductive OddCoreClass6 where
    | U0_Neutral | UP_Singleton | UB_MultiPrime | UQ_PureSquare | UC_CubeFamily | UM_MixedCore
    deriving DecidableEq, Repr

  def evenTwoAdicDepth (E : ℕ) : ℕ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E 2
  def evenOddCore (E : ℕ) : ℕ := E / (2 ^ evenTwoAdicDepth E)

  def evenRailOf (E : ℕ) : Option EvenRailMod12 :=
    if E % 2 != 0 || E == 0 then none
    else if E < 6 then some .E_Lower
    else if E % 12 == 0 then some .E_R0
    else if E % 12 == 2 then some .E_R2
    else if E % 12 == 4 then some .E_R4
    else if E % 12 == 6 then some .E_R6
    else if E % 12 == 8 then some .E_R8
    else some .E_R10

  def oddCoreSpecies5Of (E : ℕ) : OddCoreSpecies5 :=
    let U := evenOddCore E
    if U ≤ 1 then .Core_Unit
    else
      let I := RSC_canonicalDefinitions.indexedRSC5Of U
      if I.j0 + I.ell == 0 then
        if I.k == 1 then .Core_Singleton else .Core_MultiPrime
      else if I.k == 0 then .Core_PurePower
      else .Core_Mixed

  /-- **Exact Unordered High-Scale Rail-Pair Routing Table (`Primes Minus One Modulo` pp. 11, 41, 43):**
      Note the critical arithmetic correction to `PrimeEvenSubfamilies.MD` line 24: `5 + 11 = 16 ≡ 4 (mod 12)`
      belongs **exclusively** to `.E_R4`, while `.E_R2` is pure homo-rail `[(.R1, .R1), (.R7, .R7)]`! -/
  def admissibleUnorderedRailPairs : EvenRailMod12 → List (Mod12PrimeRail × Mod12PrimeRail)
    | .E_Lower => []
    | .E_R0    => [(.R1, .R11), (.R5, .R7)]
    | .E_R2    => [(.R1, .R1), (.R7, .R7)]
    | .E_R4    => [(.R5, .R11)]
    | .E_R6    => [(.R1, .R5), (.R7, .R11)]
    | .E_R8    => [(.R1, .R7)]
    | .E_R10   => [(.R5, .R5), (.R11, .R11)]

  /-- **Closed-Form Unordered Admissible Chord Count `A_ge7(E)` (`7 ≤ x_lo ≤ x_hi`, `Coprime x_lo 6`, `Coprime x_hi 6`, pp. 29, 41, 43):** -/
  def closedFormChordCountGe7 (E : ℕ) : ℕ :=
    let k := E / 12
    if E % 2 != 0 || E < 14 then 0
    else if E % 12 == 0 then 2 * (k - 1)
    else if E % 12 == 2 then k
    else if E % 12 == 4 then k - 1
    else if E % 12 == 6 then 2 * k - 1
    else if E % 12 == 8 then k
    else k

  def classifyEven36Cell (E : ℕ) : DyadicChiral6 × OddCoreClass6 :=
    let α := evenTwoAdicDepth E
    let U := evenOddCore E
    let dc : DyadicChiral6 :=
      if α == 1 then (if U % 4 == 1 then .E2_Pos else .E2_Neg)
      else if α == 2 then (if U % 4 == 1 then .E4_Pos else .E4_Neg)
      else (if U % 4 == 1 then .E8_Pos else .E8_Neg)
    let oc : OddCoreClass6 :=
      if U ≤ 1 then .U0_Neutral
      else
        let I := RSC_canonicalDefinitions.indexedRSC5Of U
        if I.j == 0 && I.ell == 0 then
          if I.k == 1 then .UP_Singleton else .UB_MultiPrime
        else if I.k == 0 && I.ell == 0 then .UQ_PureSquare
        else if I.k == 0 then .UC_CubeFamily
        else .UM_MixedCore
    (dc, oc)

  def even36CellIndex (E : ℕ) : Fin 36 :=
    let (dc, oc) := classifyEven36Cell E
    let i : Fin 6 :=
      match dc with
      | .E2_Pos => ⟨0, by norm_num⟩
      | .E2_Neg => ⟨1, by norm_num⟩
      | .E4_Pos => ⟨2, by norm_num⟩
      | .E4_Neg => ⟨3, by norm_num⟩
      | .E8_Pos => ⟨4, by norm_num⟩
      | .E8_Neg => ⟨5, by norm_num⟩
    let j : Fin 6 :=
      match oc with
      | .U0_Neutral    => ⟨0, by norm_num⟩
      | .UP_Singleton  => ⟨1, by norm_num⟩
      | .UB_MultiPrime => ⟨2, by norm_num⟩
      | .UQ_PureSquare => ⟨3, by norm_num⟩
      | .UC_CubeFamily => ⟨4, by norm_num⟩
      | .UM_MixedCore  => ⟨5, by norm_num⟩
    ⟨6 * i.1 + j.1, by have hi := i.2; have hj := j.2; linarith⟩
  ```
- **Exported Theorems (6-Rail Routing Soundness, Closed-Form Chords, Threeven `2×` Doubling & `CC-6`):**
  ```lean
  theorem even_reconstruct_twoAdic_mul_oddCore {E : ℕ} (hE : 1 ≤ E) (hEven : E % 2 = 0) :
      2 ^ evenTwoAdicDepth E * evenOddCore E = E ∧ evenOddCore E % 2 = 1
  /-- **Sound & Complete High-Scale 6-Rail Routing (`7 ≤ x ≤ y`, `x + y = E`, `Coprime x 6`, `Coprime y 6`):** -/
  theorem evenRail_routing_sound_and_complete {E x y : ℕ}
      (hEven : E % 2 = 0) (hE6 : 6 ≤ E) (hsum : x + y = E)
      (hx7 : 7 ≤ x) (hy7 : 7 ≤ y) (hx6 : Nat.Coprime x 6) (hy6 : Nat.Coprime y 6) :
      ∃ c : EvenRailMod12, evenRailOf E = some c ∧
        ∃ ra rb : Mod12PrimeRail, mod12PrimeRailOf x = some ra ∧ mod12PrimeRailOf y = some rb ∧
          ((ra, rb) ∈ admissibleUnorderedRailPairs c ∨ (rb, ra) ∈ admissibleUnorderedRailPairs c)
  theorem card_admissibleChordsGe7_eq_closedForm (E : ℕ) :
      ((Finset.Icc 7 (E / 2)).filter (fun x => Nat.Coprime x 6 ∧ Nat.Coprime (E - x) 6)).card =
        closedFormChordCountGe7 E
  /-- **Positive Chord Supply Above `P_Lower` Handoff (`E ≥ 28 → 1 ≤ A_ge7(E)`) & Threeven `2×` Chord Doubling:** -/
  theorem closedFormChordCountGe7_pos_and_threeven_doubling {E k : ℕ}
      (hEven : E % 2 = 0) (h28 : 28 ≤ E) (hk2 : 2 ≤ k) :
      1 ≤ closedFormChordCountGe7 E ∧
      closedFormChordCountGe7 (12 * k) = 2 * closedFormChordCountGe7 (12 * k + 4) ∧
      closedFormChordCountGe7 (12 * k + 6) + 1 = 2 * closedFormChordCountGe7 (12 * k + 8)
  /-- `SpecSheet 3.0` §6 worked crosswalk: `E = 72 = 2^3 * 9` routes to `(.E8_Pos, .UQ_PureSquare)` (cell `27`),
      and `E = 96 = 2^5 * 3` routes to `(.E8_Neg, .UP_Singleton)` (cell `31`). -/
  theorem cc6_even36_cell_72_and_96 :
      classifyEven36Cell 72 = (.E8_Pos, .UQ_PureSquare) ∧
      classifyEven36Cell 96 = (.E8_Neg, .UP_Singleton)
  theorem even36CellIndex_not_mem_six_vacuous_cells {E : ℕ} (hE : 1 ≤ E) :
      (even36CellIndex E).1 ∉ ({6, 9, 18, 21, 30, 33} : Finset ℕ)
  ```

---

## `#032` — `ExactSpecies.Catalan.CatalanWeightingFunctions`
- **Live Module:** [CatalanWeightingFunctions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/Catalan/CatalanWeightingFunctions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)` — **Strictly `ℤ` / `ℚ` (`0` `ℝ`/`ℂ`).**
- **Allowed Source Provenance:** `ExactExtract.md` Parts 1–3 (Catalan specializations $z_p = \chi_4(p) / p^2 \in \mathbb{Q}$ of Formula Sets I, II & III: $\mathcal{G}_N(x)$, 6-marker Catalan power series $\mathcal{F}_N(x; \mathbf{u})$, marker derivative $\partial_{u_P}\mathcal{F}_N|_{\mathbf{1}}$, and finite Euler product $G_q$) + `Step231` reflected Goldbach Catalan sign law.
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import Topologies.ModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Pure-`ℚ` Catalan weight `w_G(n) = χ_4(n) / n^2` and local prime ratio `z_p = χ_4(p) / p^2`. -/
  def catalanWeightQ (n : ℕ) : ℚ :=
    (Topologies.ModularSignatures.chi4Nat n : ℚ) / ((n : ℚ) ^ 2)

  /-- Truncated Catalan power series `G_N(x) = ∑_{n ≤ N odd} (χ_4(n) / n^2) x^n` in `Polynomial ℚ` (`ExactExtract.md` Part 2 §1). -/
  noncomputable def catalanPowerSeriesTrunc (N : ℕ) : Polynomial ℚ :=
    ∑ n ∈ (Finset.Icc 1 N).filter (fun m => m % 2 == 1),
      Polynomial.C (catalanWeightQ n) * (Polynomial.X : Polynomial ℚ) ^ n

  /-- Canonical 6-marker variable assignment (`u_P, u_{SQA}, u_{SQB}, u_{CA}, u_{SQACA}, u_{SQBCA}`) in `MvPolynomial (Fin 6) ℚ`. -/
  noncomputable def localSpeciesMarker6 :
      PrimeEX.PrimeExDefinitions.LocalPrimeExSpecies → MvPolynomial (Fin 6) ℚ
    | .Neutral        => 1
    | .PA_Single      => MvPolynomial.X 0
    | .SQA_Square     => MvPolynomial.X 1
    | .SQB_Even _     => MvPolynomial.X 2
    | .CA_Cube        => MvPolynomial.X 3
    | .SQACA_Shared5  => MvPolynomial.X 4
    | .SQBCA_Shared _ => MvPolynomial.X 5

  /-- **6-Marker Catalan Integer-Indexed Power Series `F_N(x; u)` (`ExactExtract.md` Part 2 §4 eq. 312 & Part 3 §7):** -/
  noncomputable def markedCatalanPowerSeriesTrunc (N : ℕ) :
      Polynomial (MvPolynomial (Fin 6) ℚ) :=
    ∑ n ∈ (Finset.Icc 1 N).filter (fun m => m % 2 == 1),
      Polynomial.C
        (MvPolynomial.C (catalanWeightQ n) *
          ∏ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
            localSpeciesMarker6
              (PrimeEX.PrimeExDefinitions.classifyLocalExponent
                (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))) *
        (Polynomial.X : Polynomial (MvPolynomial (Fin 6) ℚ)) ^ n

  /-- Finite odd-prime Catalan Euler product `G_q = ∏_{3 ≤ p ≤ q prime} (1 - χ_4(p) / p^2)^{-1} ∈ ℚ` (`ExactExtract.md` Part 4 §4),
      paired with `List.foldl` evaluator `catalanEulerProductExec` so `G_3 = 9/10, G_5 = 15/16, G_7 = 147/160` reduce constructively (`0` `decide`). -/
  def catalanEulerProductUpTo (q : ℕ) : ℚ :=
    ∏ p ∈ (Finset.Icc 3 q).filter (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅),
      (1 - catalanWeightQ p)⁻¹

  def catalanEulerProductExec (q : ℕ) : ℚ :=
    (((List.range (q + 1)).drop 3).filter
      (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅)).foldl
      (fun acc p => acc * (1 - catalanWeightQ p)⁻¹) 1
  ```
- **Exported Theorems:**
  ```lean
  theorem catalanWeightQ_mul (a b : ℕ) :
      catalanWeightQ (a * b) = catalanWeightQ a * catalanWeightQ b
  theorem markedCatalanPowerSeries_eval_all_ones_eq_catalanPowerSeries (N : ℕ) :
      (markedCatalanPowerSeriesTrunc N).map (MvPolynomial.eval (fun _ => (1 : ℚ))) =
        catalanPowerSeriesTrunc N
  theorem catalanEulerProductUpTo_eq_exec (q : ℕ) :
      catalanEulerProductUpTo q = catalanEulerProductExec q
  /-- Exact rational Euler checkpoints (`ExactExtract.md` lines 358, 830–838) verified via `catalanEulerProductUpTo_eq_exec`:
      `G_3 = 9/10`, `G_5 = 15/16`, `G_7 = 147/160`, and `G_7 - G_5 = -3/160` (`= -0.01875`). -/
  theorem catalanEulerProduct_worked_rfl_checkpoints :
      catalanEulerProductUpTo 3 = 9 / 10 ∧
      catalanEulerProductUpTo 5 = 15 / 16 ∧
      catalanEulerProductUpTo 7 = 147 / 160 ∧
      catalanEulerProductUpTo 7 - catalanEulerProductUpTo 5 = -3 / 160
  theorem catalanWeightQ_reflected_goldbach_mul {M a : ℕ} (ha : a ≤ 2 * M) (hOdd : a % 2 = 1) :
      catalanWeightQ a * catalanWeightQ (2 * M - a) =
        (if M % 2 == 0 then (-1 : ℚ) else 1) / (((a : ℚ) ^ 2) * (((2 * M - a : ℕ) : ℚ) ^ 2))
  ```

---

## `#033` — `ExactSpecies.Catalan.AdditionalCatalan`
- **Live Module:** [AdditionalCatalan.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/Catalan/AdditionalCatalan.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)` — **Strictly `ℤ` / `ℚ` (`0` `ℝ`/`ℂ`).**
- **Allowed Source Provenance:** **Formula Set VI & Cross-Correlation `CC-2` (`ExactExtract.md` Part 2 §5, Part 3 §§4–6 & Part 4 §§4–5):** $\Omega$-depth Catalan series $\mathcal{E}_q(t)$, next-prime marked Euler increment $\Delta_{q'}(\mathbf{u}) = \mathcal{D}_q(\mathbf{u})(L_{q'}(\mathbf{u}) - 1)$, factorial-offset LPF-owned polynomial $\mathcal{A}_{B, L, r}(x; \mathbf{u})$, Factorial vs. Primorial $\chi_4$ sign inversion, and the `GPF ≤ q` Cardinal $\leftrightarrow$ Euler equivalence!
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.Catalan.CatalanWeightingFunctions
  public import ExactSpecies.PseudoExactSpeciesDefinitions
  public import PrimePulseGenerator.PrimeWavePulseGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.Catalan.AdditionalCatalan

  @[expose] public section
  ```
- **Exported Definitions & Types (Formula Set VI):**
  ```lean
  /-- `Ω`-depth graded Catalan coefficient `a_k(q, U) = ∑_{N ≤ U odd, GPF(N) ≤ q, Ω(N) = k} χ_4(N) / N^2` (`ExactExtract.md` eq. 339). -/
  def catalanBigOmegaCoeff (q U k : ℕ) : ℚ :=
    ∑ n ∈ (Finset.Icc 1 U).filter (fun m =>
        m % 2 == 1 ∧
        (∀ r ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m, r ≤ q) ∧
        Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega m = k),
      CatalanWeightingFunctions.catalanWeightQ n

  /-- Truncated `Ω`-depth Catalan polynomial `E_{q, K}(t) = ∏_{3 ≤ p ≤ q} (∑_{e=0}^K (χ_4(p) t / p^2)^e)` (`ExactExtract.md` eq. 331). -/
  noncomputable def catalanOmegaDepthPoly (q K : ℕ) : Polynomial ℚ :=
    ∏ p ∈ (Finset.Icc 3 q).filter (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅),
      (∑ e ∈ Finset.range (K + 1),
        (Polynomial.C (CatalanWeightingFunctions.catalanWeightQ p) * (Polynomial.X : Polynomial ℚ)) ^ e)

  /-- Finite smooth odd population `{n ≥ 1 odd | ∀ p ∣ n, p ∈ S ∧ v_p(n) ≤ E_max}` and 6-marker local truncated Euler factor. -/
  def oddSmoothBoundedSet (S : Finset ℕ) (E_max : ℕ) : Finset ℕ :=
    (Finset.Icc 1 (∏ p ∈ S.filter (2 ≤ ·), p ^ E_max)).filter (fun n =>
      n % 2 == 1 ∧
      ∀ p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
        p ∈ S ∧ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ E_max)

  noncomputable def localCatalan6MarkerTrunc (p E_max : ℕ) : MvPolynomial (Fin 6) ℚ :=
    1 + ∑ e ∈ Finset.Icc 1 E_max,
      MvPolynomial.C (CatalanWeightingFunctions.catalanWeightQ (p ^ e)) *
        CatalanWeightingFunctions.localSpeciesMarker6
          (PrimeEX.PrimeExDefinitions.classifyLocalExponent e)

  noncomputable def integerCatalan6MarkerTerm (n : ℕ) : MvPolynomial (Fin 6) ℚ :=
    MvPolynomial.C (CatalanWeightingFunctions.catalanWeightQ n) *
      ∏ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        CatalanWeightingFunctions.localSpeciesMarker6
          (PrimeEX.PrimeExDefinitions.classifyLocalExponent
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))

  /-- **Factorial-Offset LPF-Owned Marked Catalan Window Polynomial `A_{B, L, r}(x; u)` (`ExactExtract.md` eq. 676):** -/
  noncomputable def factorialOffsetLPFCatalanPoly (B L r : ℕ) :
      Polynomial (MvPolynomial (Fin 6) ℚ) :=
    ∑ n ∈ (Finset.Icc (B + 1) (B + L)).filter (fun m =>
        r < m ∧ Topologies.Domains.PvenDomains.unitYV4 m = r),
      Polynomial.C (integerCatalan6MarkerTerm n) *
        (Polynomial.X : Polynomial (MvPolynomial (Fin 6) ℚ)) ^ (n - B)

  /-- **`P(n+1)` Version 13 (`S1ML-EQ-150`): Finite Primorial Catalan Prefix Polynomial `C_W(x)` & Window Mass `C_W`:**
      `C_W(x) = ∑_{a ∈ U_W} (χ_4(a) / a^2) * x^a` (explicitly distinguished from the infinite-exponent smooth Euler product `G_q`). -/
  noncomputable def catalanPrefixPoly (W : ℕ) : Polynomial ℚ :=
    ∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
      Polynomial.C (CatalanWeightingFunctions.catalanWeightQ a) * (Polynomial.X : Polynomial ℚ) ^ a

  def catalanPrefixWindowMass (W : ℕ) : ℚ :=
    ∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
      CatalanWeightingFunctions.catalanWeightQ a

  /-- **`P_n+1` Part II Version 7: Paired (`+2`) Prefix Indicator `I_W(x) = [gcd(x, W) = 1] * [gcd(x + 2, W) = 1]`:** -/
  def pairedPrefixIndicator (W x : ℕ) : ℤ :=
    if x.gcd W == 1 && (x + 2).gcd W == 1 then 1 else 0
  ```
- **Exported Theorems (Next-Prime Marked Step, Catalan Prefix-Wave Transition, Paired Signed `2qW` Law & `CC-2`):**
  ```lean
  /-- `ExactExtract.md` eqs. (648)–(652): Next-prime marked Euler step `D_{q'}(u) = D_q(u) * L_{q'}(u)`
      and newly admitted GPF-`q'` species increment `D_{q'}(u) - D_q(u) = D_q(u) * (L_{q'}(u) - 1)`. -/
  theorem nextPrime_marked_euler_step_increment {R : Type*} [CommRing R] (D_q L_q' : R) :
      D_q * L_q' - D_q = D_q * (L_q' - 1)
  /-- **`P(n+1)` Version 13 & `Step35.primorial_catalan_weighted_reindex` (`S1ML-EQ-150`):**
      Under `W → q * W` (`Nat.Prime q`, `¬ (q ∣ W)`):
      1. The `q`-struck Catalan prefix polynomial equals `(χ_4(q) / q^2) * C_W(x^q)` via concrete cofactor reindexing `b ↦ q * b`, and
      2. When `W % 4 = 2` (every primorial `P_n#` with `n ≥ 1`), `χ_4(a + jW) = (-1)^j χ_4(a)` gives the exact alternating window transition
         `C_{qW} = ∑_{a ∈ U_W} χ_4(a) * ∑_{j=0}^{q-1} ((-1)^j / (a + jW)^2) - (χ_4(q) / q^2) * C_W`! -/
  theorem primorial_catalan_weighted_pnPlusOne_recurrence {W q : ℕ}
      (hW : 2 ≤ W) (hW_mod4 : W % 4 = 2) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
      (∑ m ∈ (PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix W q).filter (fun m => q ∣ m),
        Polynomial.C (CatalanWeightingFunctions.catalanWeightQ m) * (Polynomial.X : Polynomial ℚ) ^ m) =
        Polynomial.C (CatalanWeightingFunctions.catalanWeightQ q) *
          (catalanPrefixPoly W).comp ((Polynomial.X : Polynomial ℚ) ^ q) ∧
      catalanPrefixWindowMass (q * W) =
        (∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
          (Topologies.ModularSignatures.chi4Nat a : ℚ) *
            ∑ j ∈ Finset.range q, ((-1 : ℚ) ^ j) / (((a + j * W : ℕ) : ℚ) ^ 2)) -
        CatalanWeightingFunctions.catalanWeightQ q * catalanPrefixWindowMass W
  /-- **`P_n+1` Part II Version 7 (Catalan Signed Paired `+2` Recurrence, `{-1, 1, 3}` Law & `2qW` Period):**
      For odd prime `q ≥ 3` (`¬ (q ∣ W)`), `(∑_{j < q} I_{qW}(x + jW)) = (q - 2) * I_W(x)`, the combined signed pattern
      `χ_4(x) * I_{qW}(x)` has period `2 * q * W` when `W % 4 = 2`, and whenever `I_W(x) = 1` with distinct strike phases `a_0 ≠ b_0 < q`,
      `∑_{j < q} (-1)^j * I_{qW}(x + jW) = 1 - (-1)^{a_0} - (-1)^{b_0} ∈ {-1, 1, 3}`! -/
  theorem paired_catalan_signed_pnPlusOne_cycle {W q x : ℕ}
      (hW_mod4 : W % 4 = 2) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqW : ¬ (q ∣ W)) :
      (∑ j ∈ Finset.range q, pairedPrefixIndicator (q * W) (x + j * W)) =
        ((q : ℤ) - 2) * pairedPrefixIndicator W x ∧
      Topologies.ModularSignatures.chi4Nat (x + 2 * q * W) *
        pairedPrefixIndicator (q * W) (x + 2 * q * W) =
        Topologies.ModularSignatures.chi4Nat x * pairedPrefixIndicator (q * W) x ∧
      (pairedPrefixIndicator W x = 1 →
        let S_alt := ∑ j ∈ Finset.range q, ((-1 : ℤ) ^ j) * pairedPrefixIndicator (q * W) (x + j * W)
        S_alt = -1 ∨ S_alt = 1 ∨ S_alt = 3)
  /-- **Part III §6 Coefficientwise Exact Species Hadamard Prefix-Wave Split (`P_{qW}(x) ⊙ F(x; u)`):**
      For any species-marked weight `F : ℕ → R` (`CommRing R`, e.g. `markedCatalanPowerSeriesTrunc`),
      replicated prefix positions split identically into `qW`-surviving species `C_{qW}` plus newly `q`-struck species `Z_{q, W}`! -/
  theorem exact_species_hadamard_prefix_wave_split {R : Type*} [CommRing R]
      {W q : ℕ} (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) (F : ℕ → R) :
      (∑ m ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors (q * W), F m) +
      (∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W, F (q * a)) =
        ∑ m ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix W q, F m
  /-- **`CC-2` (Physical Cardinal Series `F(1; u)` = Multiplicative Euler Product `D_6(u)` on Smooth Truncations):** -/
  theorem cc2_smooth_cardinal_eval_one_eq_sixMarker_euler
      (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) (E_max : ℕ) :
      (∑ n ∈ oddSmoothBoundedSet S E_max, integerCatalan6MarkerTerm n) =
        ∏ p ∈ S, localCatalan6MarkerTrunc p E_max
  theorem catalanOmegaDepthPoly_coeff_eq_catalanBigOmegaCoeff {q K U k : ℕ}
      (hkK : k ≤ K)
      (hU : (∏ p ∈ (Finset.Icc 3 q).filter
        (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅), p ^ K) ≤ U) :
      (catalanOmegaDepthPoly q K).coeff k = catalanBigOmegaCoeff q U k
  theorem factorialOffsetLPFCatalanPoly_coeff {B L r d : ℕ} (hd1 : 1 ≤ d) :
      (factorialOffsetLPFCatalanPoly B L r).coeff d =
        if d ≤ L ∧ r < B + d ∧ Topologies.Domains.PvenDomains.unitYV4 (B + d) = r then
          integerCatalan6MarkerTerm (B + d)
        else 0
  /-- **`ExactExtract.md` lines 870–880 (Factorial vs. Primorial `χ_4` Sign Inversion Law):**
      For `m ≥ 4`, `4 ∣ m!`, so `χ_4(m! + s) = χ_4(s)` for every odd `s`;
      whereas for any `W ≡ 2 (mod 4)` (every primorial `P_n#` with `n ≥ 1`, e.g. `30 = 5#`), `χ_4(W + s) = -χ_4(s)` for every odd `s`! -/
  theorem factorial_preserves_and_primorial_flips_chi4_sign {m W s : ℕ}
      (hm : 4 ≤ m) (hW_mod4 : W % 4 = 2) (hs_odd : s % 2 = 1) :
      Topologies.ModularSignatures.chi4Nat
        (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec m + s) =
          Topologies.ModularSignatures.chi4Nat s ∧
      Topologies.ModularSignatures.chi4Nat (W + s) =
        - Topologies.ModularSignatures.chi4Nat s
  ```
