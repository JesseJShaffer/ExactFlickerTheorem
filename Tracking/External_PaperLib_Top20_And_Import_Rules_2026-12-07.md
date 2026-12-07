# External Library Audit: `google-deepmind/formal-papers` (`PaperLib`) — Top 20 Import Candidates & Mandatory Import Rules

- **Source Reviewed:** [`https://github.com/google-deepmind/formal-papers/tree/main/PaperLib`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib) (Apache-2.0)
- **Audit Date:** `2026-12-07`
- **Toolchain Compatibility:** **Exact 1:1 match** with `ExactFlickerTheorem` — `leanprover/lean4:v4.36.0` + `mathlib4 v4.36.0`
- **Upstream Scale Audited:** `PaperLib/NumberTheory` (`6,520` `.lean` files, `184` subdirectories), `PaperLib/Analysis`, `PaperLib/Combinatorics`, `PaperLib/KnotTheory` (`406` `.lean` files); `31` candidate source files audited directly + `1`-hop transitive `PaperLib` import audit for hidden `megatheorem` axioms.
- **Core Policy:** **Selective porting & scrubbing only — NEVER add `PaperLib` or `TauCeti` wholesale to frozen `lakefile.toml`, and NEVER proof-import any `megatheorem` (custom axiom).** `megatheorem` files are restricted strictly to **testing guidelines / benchmark targets / sharpness-counterexample checklists**.

---

## 1. Ranked Top 20 `PaperLib` Proof-Import Candidates (Verified `0` Direct & `0` 1-Hop `megatheorem`s)

> **Ranking Criteria:** Mathematical leverage on active `ExactFlickerTheorem` frontiers (`Track R` Stage 10 RH/GRH `GAP-R1`/`GAP-R2`, `Run 39A/39C` Quotient-Ray/Jacobsthal & Pocklington primality proofs, Chiral $\chi_4$ & Catalan, Burau) weighted by porting friction (**Tier A: Pure Mathlib-only** $\to$ **Tier B: `PaperLib`-only, `0` `TauCeti`** $\to$ **Tier C: `TauCeti`-assisted**).
>
> **Legend:** `L` = line count; `om` / `dec` = occurrences of `omega` / `decide` requiring `LAW-5` scrubbing; `Deps` = `MATHLIB` (`0` `TauCeti`, `0` `PaperLib`), `PLib(k)` (`k` `PaperLib` imports, `0` `TauCeti`), or `Tau(j)+PL(k)`.

| Rank | Tier | `PaperLib` Path | Deps | `L` (`om` / `dec`) | Target EFT Track | Why It Is Useful & Porting Notes |
|---:|:---:|---|---:|---:|---|---|
| **1** | **A** | `NumberTheory/SelbergClass/LiFactor.lean` | `MATHLIB` | `1,471` (`6` / `0`) | **Stage 10 `GAP-R2`** | **Pure Mathlib-only!** Proves Möbius Li factors & unconditional Bombieri–Lagarias equivalence. Split into `< 900`L modules & scrub only `6` `omega` calls. |
| **2** | **A** | `NumberTheory/SelbergClass/BombieriLagariasKernel.lean` | `MATHLIB` | `1,320` (`17` / `0`) | **Stage 10 `GAP-R2`** | **Pure Mathlib-only!** Proves Bombieri–Lagarias truncated test functions $f_{a,n,X}$, exact Mellin–Laplace transforms, bounded variation regularity, and exact Weil arithmetic sum identities. |
| **3** | **B** | `NumberTheory/ExplicitPrimeBounds/Pocklington.lean` | `PLib(1)` | `425` (`13` / `23`) | **`Run 39C` (`R39C-LEAN-04`)** | **Immediate discrete win (`0` `TauCeti`)!** Proves Pocklington's primality theorem (`prime_of_pocklington_powMod`) + recursive `PocklingtonCert` soundness. Replace `Nat.gcd`/`decide` with Run 39C's pure-`ℕ` Bezout inverse `(u * x) % p = 1` to certify our `52–53`-digit clean prime-gap endpoints in Lean 4.36. |
| **4** | **A** | `NumberTheory/Jacobsthal/Basic.lean` | `MATHLIB` | `713` (`48` / `52`) | **`Run 39A/39C` / `#124`** | **Pure Mathlib-only!** Formalizes primorials & Jacobsthal's function (maximum gap between consecutive $W$-coprime integers), directly complementing `#124` `wOpenInteriorCount` and `c_k(a)` quotient-ray lower bounds. |
| **5** | **B** | `NumberTheory/LSeries/RiemannXi/MellinTheta.lean` | `PLib(2)` | `903` (**`0` / `0`**) | **Stage 10 `GAP-R2`** | **Zero `omega`, zero `decide`, zero `TauCeti`!** Proves Riemann's $\Phi$-kernel, Mellin transform of $\xi$, and Mellin–Fourier inversion — almost `LAW-5`-clean out of the box (split slightly under `900`L). |
| **6** | **B** | `Analysis/PositiveDefinite/CaratheodoryToeplitz.lean` | `PLib(1)` | `715` (`4` / `0`) | **Stage 10 `GAP-R2`** | **`0` `TauCeti`, `< 900`L, only `4` `omega`!** Proves Hermitian Toeplitz matrix positivity, circle moment uniqueness, and Carathéodory–Toeplitz — directly supports Weil / Schur–Herglotz positivity cones. |
| **7** | **B** | `Analysis/SpecialFunctions/CatalanConstant.lean` | `PLib(4)` | `862` (`7` / `0`) | **Stage 10 / `Run 39B-W2` Ref** | **`0` `TauCeti`, `< 900`L!** Proves Catalan's constant identities, alternating trigamma differences, and order-2 Clausen identities (analytic comparator for chiral $W^\pm$ Catalan Flicker; keep quarantined out of discrete spines). |
| **8** | **B** | `NumberTheory/Jacobsthal/CoveringDuality.lean` | `PLib(1)` | `1,477` (`83` / `13`) | **`Run 39A/39C` Floors** | **`0` `TauCeti`!** Proves residue covering duality & primorial lower bounds for Jacobsthal's function — strong structural companion to `Run 39C`'s Quotient-Ray joint-block floor (`R39C-LEAN-01`). |
| **9** | **B** | `NumberTheory/JensenPolynomial/XiHermiteLimit.lean` | `PLib(3)` | `1,399` (`74` / `0`) | **Stage 10 `GAP-R2` (All-$d$)** | **`0` `TauCeti`!** Proves Hermite convergence & eventual hyperbolicity for Riemann $\xi$ Jensen polynomials (all-degree mechanism; aligns directly with `GEMINI.md` §4 all-$d$ rule!). |
| **10** | **C** | `NumberTheory/JensenPolynomial/PolyaCriterion.lean` | `Tau(1)+PL(1)` | `414` (`2` / `0`) | **Stage 10 `GAP-R2` (All-$d$)** | **Tiny (`414`L, `2` `omega`, only `1` `TauCeti` import: Hurwitz)!** Proves full Pólya equivalence `RiemannHypothesis ↔ ∀ d ≥ 1, (jensenPoly riemannXiGamma d 0).IsHyperbolic`. |
| **11** | **C** | `NumberTheory/JensenPolynomial/PolyaEffective.lean` | `Tau(1)+PL(1)` | `1,151` (`3` / `0`) | **Stage 10 `GAP-R2`** | Only `3` `omega` & `1` `TauCeti` import; proves the forward direction of Pólya's criterion + unconditional hyperbolicity for $1 \le d \le 8$. |
| **12** | **C** | `Analysis/Polynomial/LaguerreInequality.lean` | `Tau(1)+PL(0)` | `677` (`20` / `6`) | **Stage 10 `GAP-R2` (All-$d$)** | `< 900`L, `0` `PaperLib` deps! Proves Laguerre and Foster–Krasikov derivative inequalities for real-rooted / Laguerre–Pólya polynomials. |
| **13** | **C** | `NumberTheory/SelbergClass/ExplicitFormula.lean` | `Tau(1)+PL(4)` | `1,471` (`10` / `0`) | **Stage 10 `GAP-R2`** | Only `1` `TauCeti` import (`SectorialDigamma`)! Proves the **unconditional Weil / Rudnick–Sarnak Explicit Formula** (`IsSelbergClass.weilExplicitFormula`) for all $u \in C_c^2(\mathbb{R}, \mathbb{C})$. |
| **14** | **C** | `NumberTheory/LSeries/RiemannXi/Basic.lean` | `Tau(2)+PL(2)` | `911` (**`0` / `0`**) | **Stage 10 `GAP-R2`** | **Zero `omega`, zero `decide`!** Entire $\xi$, vertical-strip decay, and vertical-line contour shifting. |
| **15** | **C** | `NumberTheory/LSeries/Chi4LogBounds.lean` | `Tau(4)+PL(3)` | `761` (`1` / `0`) | **Stage 10 `GAP-R1` / Chiral $\chi_4$** | `< 900`L, only `1` `omega`! Unconditional de la Vallée Poussin zero-free domain, holomorphic `logLFunctionChi4` (`log(π/4)` at `1`), and Borel–Carathéodory bounds specifically for our chiral **$\chi_4$** character! |
| **16** | **C** | `NumberTheory/LFunctions/DirichletZeroFree.lean` | `Tau(2)+PL(4)` | `881` (`9` / `0`) | **Stage 10 `GAP-R1`** | `< 900`L! Unconditional zero-free region for prime-power Dirichlet $L$-functions. |
| **17** | **C** | `NumberTheory/LFunctions/DirichletExplicitFormula.lean` | `Tau(8)+PL(3)` | `881` (`1` / `0`) | **Stage 10 `GAP-R1` / `GAP-R2`** | `< 900`L, only `1` `omega`! Unconditional truncated explicit formula for `Chebyshev.psiTwist χ x` across all primitive nonprincipal characters (`2 ≤ T ≤ x`). |
| **18** | **C** | `NumberTheory/LFunctions/CompletedPartialFraction.lean` | `Tau(7)+PL(1)` | `1,271` (`3` / `0`) | **Stage 10 `GAP-R1` / `GAP-R2`** | Only `3` `omega`! Proves Hadamard partial fraction expansion for order-$\le 1$ self-dual completed $L$-functions. |
| **19** | **C** | `NumberTheory/RiemannHypothesis/Dedekind.lean` | `Tau(6)+PL(4)` | `843` (**`0` / `0`**) | **Stage 10 `GAP-R1` (Dedekind)** | **Zero `omega`, zero `decide`, `< 900`L!** Unconditional entire `dedekindXi K`, functional equation, strip confinement, `OrderLE 1`, and equivalence to `DedekindRiemannHypothesis`. |
| **20** | **C** | `KnotTheory/Burau/SquierForm.lean` | `Tau(1)+PL(2)` | `876` (`20` / `0`) | **Burau / `#049` / `#119`** | `< 900`L, only `1` `TauCeti` import! Reversal symmetrizers, mirror-flip conjugacy, and Squier's sesquilinear form on Burau representations (algebraic foundation for expanding `TDMBurauState`). |

> **Honorable Mentions (Also Audited `1`-Hop Clean):** `LFunctions/LandauSiegel.lean` (`1,495`L, `Tau(3)+PL(7)` — Landau–Page zero-free region & Siegel's theorem), `Analysis/MellinTransform/Inversion.lean` (`769`L, `0` `omega`/`decide`, `Tau(1)+PL(1)`), `ClassFieldHecke/ArtinFactorization.lean` (`1,481`L, `Tau(14)+PL(2)` — Abelian Artin $L$-function factorization), and `EulerProduct/ChebyshevBias.lean` (`882`L, `Tau(1)+PL(1)`).

---

## 2. Quarantined `megatheorem` Files — **TESTING GUIDELINES ONLY (NEVER PROOF-IMPORTED)**

The following high-interest files were **caught during our direct + 1-hop source audit** using custom `megatheorem` axioms. Under Rule `EXT-IMP-01`, they are **STRICTLY BARRED** from proof imports and may ONLY be used as **testing guidelines, target-statement specifications, or sharpness-counterexample checklists**:

| `PaperLib` Path | Axiom Catch | Permitted Testing-Only Use |
|---|---|---|
| `NumberTheory/ClassGroup/ClassNumberBounds.lean` | **Direct `megatheorem`** (`effective_imagQuad_classNumber_bounds` / Goldfeld–Gross–Zagier + `BrauerSiegel`) | Reference target spec & sharpness counterexamples (`Δ = 12, 20, 0`) for our un-divided Dedekind `h ~ log D` track (`GAP-R1`); only its unmarked elementary lemmas (Oesterlé product, conductor-order inequality) may ever be considered for porting after `#print axioms` verification. |
| `Analysis/Spectral/CanonicalSystem/DeBranges.lean` | **Direct `megatheorem`** (`deBranges_transferMatrix_comparability`) | Testing guideline & sharpness counterexamples (`not_transferMatrix_comparability_without_*`) for de Branges / canonical-system spectral attacks (`GAP-R2`); only its unmarked polynomial/linear-singular base case is axiom-free. |
| `NumberTheory/PartialDedekindZeta/RealQuadraticZeta.lean` | **Direct `megatheorem`** (Lang / Siegel–Zagier formula at $s = -1$) | Statement-benchmark & test target only for real-quadratic Dedekind checks. |
| `NumberTheory/ExplicitPrimeBounds/RosserSchoenfeldSharp.lean` | **1-Hop Transitive `megatheorem`** via `ExplicitPrimeAbundancy/RosserSchoenfeldBounds` | **Key Audit Lesson:** Looked clean at depth 0, caught at 1-hop! Use ONLY as a numerical test comparator for explicit prime-counting floors, NEVER as a proof import. |

*(Also skip `BoundedPrimeGaps/LegendreConjecture.lean` [statement + `m ≤ 5` only], `NumberTheory/Sieve/` [`133` textbook sieve files], and `NumberTheory/Prime/Goldbach/` [circle method] for discrete proof spines — see Rule `EXT-IMP-07`.)*

---

## 3. Mandatory `ExactFlickerTheorem` External Import & Porting Rules (`EXT-IMP-01` – `EXT-IMP-10`)

Before porting ANY definition, lemma, or theorem from `PaperLib` (or any future external Lean 4 GitHub repo) into `ExactFlickerTheorem`, **all 10 rules below are non-negotiable**:

1. **`EXT-IMP-01` — Zero `megatheorem` / Custom-Axiom Proof Imports (Testing Guidelines ONLY):**
   - **NEVER** import, copy, or depend on any `@[megatheorem]`, `megatheorem`, `@[megatheorem_corollary]`, or custom `axiom` declaration in any proof file.
   - `megatheorem` declarations may ONLY be used as **testing guidelines**, **target theorem signatures**, or **sharpness-counterexample checklists** for independent probes or unconditional proof attempts.
2. **`EXT-IMP-02` — Mandatory Transitive `#print axioms` Verification (Never Trust Surface Inspection):**
   - Because an apparently clean file can import a `megatheorem` transitively (e.g., `RosserSchoenfeldSharp.lean` caught at 1-hop), every ported declaration MUST pass `#print axioms <decl> ⊆ {propext, Classical.choice, Quot.sound}` inside Lean `v4.36.0` — zero exceptions.
3. **`EXT-IMP-03` — Freeze `lakefile.toml` (No Wholesale `PaperLib` / `TauCeti` / `cslib` Dependencies):**
   - Do **NOT** add `PaperLib`, `TauCeti`, or `cslib` to `ExactFlickerTheorem/lakefile.toml`.
   - Prefer **Tier A (`MATHLIB`-only)** and **Tier B (`0` `TauCeti`)** files first; for **Tier C (`TauCeti`-assisted)** gems (such as `PolyaCriterion.lean`'s single Hurwitz import), port only the minimal self-contained lemma chain cleanly on top of Mathlib `v4.36.0` inside opt-in research namespaces (`RiemannHypothesis/Research/`, `Goldbach/Research/PairedContinuation/`).
4. **`EXT-IMP-04` — Strict `LAW-5` Hygiene, Line Budget & Tactic Scrub:**
   - Strip Lean 4.36 experimental `module` / `public import` / `@[expose] public section` headers where incompatible with `ExactFlickerTheorem`'s build setup.
   - Split any file `≥ 900` lines cleanly into `< 900`-line modules (`LAW-5`).
   - Scrub **100% of forbidden tokens (even in comments!)**: `0` `sorry`, `0` `admit`, `0` `omega`, `0` `lia`, `0` `decide`, `0` `native_decide`, `0` `bv_decide`, `0` custom `axiom`, `0` `maxRecDepth` / `maxHeartbeats` overrides; compile cleanly with `-D warningAsError=true`.
5. **`EXT-IMP-05` — Strict `LAW-4` Pure-Discrete Quarantine:**
   - **NEVER** import `ℝ`/`ℂ` analytic `PaperLib` ports (`SelbergClass`, `LFunctions`, `LSeries`, `JensenPolynomial`, `Dedekind`, `CatalanConstant`, `MellinTransform`) into discrete Goldbach, Legendre, or Twin spines (`Topologies`–`Operations`, `Goldbach`, `TwinPrimes`, `LegendreClosure`, `RiemannHypothesisDiscrete`).
   - All analytic ports stay strictly inside opt-in quarantined `RiemannHypothesis/Research/`. Only pure-`ℕ`/`ℤ` discrete ports (e.g., `Pocklington.lean`, `Jacobsthal/Basic.lean`, `CoveringDuality.lean`) may enter discrete research namespaces.
6. **`EXT-IMP-06` — Independent Statement-Fidelity Audit (DeepMind `"Expect Mistakes"` Rule):**
   - `formal-papers` is an AI-generated corpus where formal statements can subtly diverge from textbook claims (missing boundary conditions, vacuous hypotheses, or non-standard normalizations like `dedekindZetaC K 1 = 0`).
   - Before relying on ANY ported statement, audit its exact Lean type signature, definitions, boundary cases (`0`, `1`, poles, degenerate conductors), and non-vacuity witnesses line by line.
7. **`EXT-IMP-07` — Preserve Native EFT Architecture (No Textbook-Sieve Substitution):**
   - **NEVER** import `PaperLib/NumberTheory/Sieve/` (`133` Selberg/beta/large-sieve files) or `Prime/Goldbach/` (circle method) to replace or dilute Jesse's native `PA-PA` $\Phi_{0 \to t}$ carrier, `#010/#013` `(t_wave, r_slot, u_cof, rem)`, Exact 14-Species, `#024` `x²`-Absorber, or Square-Cutoff spines. Use classical sieve modules strictly as external comparators.
8. **`EXT-IMP-08` — Pure-`ℕ` Certificate Discipline (Bezout Witness Over `Nat.gcd` / `decide`):**
   - When porting discrete certificate checkers (such as `Pocklington.lean`), replace `Nat.gcd` / `decide` branches with pure-`ℕ` Bezout inverse witnesses `(u * x) % p = 1` and algebraic proof terms matching `Run 39C` and `LAW-5`.
9. **`EXT-IMP-09` — Mandatory Apache-2.0 Attribution & Adaptation Ledger:**
   - Every ported file MUST carry a header citing the exact upstream repo (`google-deepmind/formal-papers`), Apache-2.0 license notice, upstream file path, and an explicit list of local `LAW-5` scrubs and statement adaptations.
10. **`EXT-IMP-10` — Unified Build & Hygiene Gate Before Acceptance:**
    - Every ported module MUST pass sequential `lake env lean -D warningAsError=true`, `#print axioms` audit (`⊆ {propext, Classical.choice, Quot.sound}`), and `Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py --strict-mathlib` (`passed=True`) before any downstream theorem imports it.
