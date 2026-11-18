# 5UP Native Omega — Specification Sheet 3.0
## Prime Pulse × PrimeEX × Omega-Modular-Complement × Canonical R(S²)(C³) × Indexed Decomposers

**Version:** 3.0  
**Date:** 2026-11-05 (America/Phoenix)  
**Kernel target:** `Working/NewKernel/ES_Zeros` / `FiberSpaceESRHLibrary` and `compute/FiveUPComputeLibrary`  
**Historical source to preserve:** `5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1(1).md` and `.json` (indexed schema version `1.0.0`), plus Native Omega Specification 2.0.  
**Status:** Source-aligned **implementation design and proof contract**, not a claim that the new v3 APIs or crosswalks have compiled.  
**Change policy:** Versioned, source-preserving; update the owning Lean module or decomposer rather than adding a detached certification tower. No Drive modifications are performed by this sheet.  
**Proof acceptance:** No `sorry`, `admit`, `decide`, `native_decide`, or added axioms. Kernel checking, `#print axioms`, and exact empirical comparison are separate required gates.

---

## 0. Executive architecture decision

**Make the complete LPF-ordered prime-exponent signature the shared source of truth.** PrimeEX is the lossless quotient/modular view at any base; the positive prime-indexed exact-depth ledger is its complete multiplicative-contributor projection. Derive from that *one ledger*:

1. `omega5UP`, `bigOmega5UP` and exponent excess (unchanged numeric meanings).
2. Canonical **R(S²)(C³)** numbers, prime-to-component source assignments, and **indexed** `P-k / SQ-j / C-ℓ [shared=s]` coordinates with square-block depth `B`.
3. The existing exclusive 13-family classifier + Monad, the separate coarse nine-family classifier, the Step79 eight triadic occupancy families, and Step165 six odd-core / 36 even-cell classifier, using **explicitly different projection rules**.
4. The LPF/GPF and one-step cofactor decomposers, including exact local exponent transitions.
5. Omega-Modular-Complement (OMC) proper source/complement obstruction sets and the MUR paired physical-carrier interfaces.
6. The no-knowledge-next-prime Pulse provider, optional squareorial/cubeorial phase caches, and window/BigInt compute implementations.

```text
Certified complete prior-prime prefix ──▶ Prime Pulse discovers the next rail
                                                  │
                           certified factor extraction / QR quotient reduction
                                                  │
                            ordered PrimeEX exact-prime-depth ledger
                                                  │
                  ┌───────────────────────────────┼───────────────────────────────┐
                  ▼                               ▼                               ▼
             native ω, Ω                 canonical R · S² · C³             source/complement
                  │                               │                          OMC proper owners
                  │                 ┌─────────────┼────────────┐                  │
                  │                 ▼             ▼            ▼                  │
                  │           P-k/SQ-j/C-ℓ   13 + Monad   6×6 even cell          │
                  │           [shared=s], B   and coarse9  and triadic8           │
                  │                 │             │            │                  │
                  └─────────────────┴─────────────┴────────────┴──────────────────┘
                                         native source/owner ledger
                                         exact MUR/Compute projections
```

The full modular signature remains accessible for nonprime bases through native PrimeEX; aggregate factors and indexed counts are **views**, never a replacement for QR placement or prime-source identity.

---

## 1. Version 2.0 compatibility — immutable semantic contracts

**Existing** `omega5UP n = card(nativePrimeSupport n)`. **Existing** `bigOmega5UP n = ∑ p ∈ nativePrimeSupport n, padicValNat p n`. Both return zero for `0` and `1` under the historical finite-support convention. For `n>0`, exact prime depth is finite; for `n=0`, PrimeEX power depth is separately represented as unavailable/exceptional.

For `n≥1`, the canonical factorization is

\[
n=\prod_{i=1}^{t}p_i^{e_i},\quad p_1<\cdots<p_t,\ e_i\ge1,
\qquad \mathcal E_n=[(p_1,e_1),\ldots,(p_t,e_t)].
\]

- **Prime Pulse** discovers a new prime using a *complete known prior-prime prefix*. No next-prime value is an input. Its minimality/completeness theorem and square-onset horizon are mandatory for using the provider as a trusted prime source.
- **PrimeEX** at base `x` retains `(Q,r,eQ,er,eDepth,eMax)`; `eQ=(n/x)/x` and `eDepth` are distinct fields. For prime `p`, `eDepth(n,p)=e_p` with native `Option` guards.
- **OMC** for even `E=2M`, strict prime source `src<M`, complement `c=E-src≥2` is based on `O_E(src)={p prime : p²≤c ∧ p|c}`. This may contain several proper primes; **one** `LPF(c)` is the composite's unique counting owner. The OMC source-only ledger must be transported to a physical MUR carrier with proof of source orientation, endpoint and diagonal conventions.

**New in 3.0:** canonical source-wise RSC and indexed decomposer records become first-class, *proof-preserving* projections of exactly this ledger; no new primality, factoring, or owner definition is introduced by a naming change.

---

## 2. Canonical R(S²)(C³) normalization — authoritative indexed convention

For every **actual prime source** `p` with exponent `e=e_p`, use precisely the source's canonical rule:

| `e` | `r_p` in R | `a_p` in S | `b_p` in C | Role |
|---:|---:|---:|---:|---|
| 0 | 0 | 0 | 0 | absent |
| 1 | 1 | 0 | 0 | exponent-one P source |
| `2h ≥ 2` | 0 | `h` | 0 | even-power SQ source |
| `2h+3 ≥ 3` | 0 | `h` | 1 | odd-power cube; if `h≥1`, shared SQ/C source |

\[
\boxed{e_p=r_p+2a_p+3b_p},\qquad
R=\prod_p p^{r_p},\quad S=\prod_p p^{a_p},\quad C=\prod_p p^{b_p},\quad
\boxed{n=R\,S^2\,C^3}.
\]

**Invariants:** `R≥1, S≥1, C≥1`; `Squarefree(R)` and `Squarefree(C)`; `Coprime(R,S*C)`; `S` and `C` **can share** an actual prime. The canonical rule fixes the local branch for exponent `6` as `S=p³,C=1`, for exponent `5` as `S=p,C=p`, and for exponent `7` as `S=p²,C=p`. This establishes uniqueness of the normalized triple from the actual exponent ledger.

**Existing Lean source:** `FiveUP.ExactSpecies.expA`, `expB`, `expC`, `canonical_exponent_reconstruct`, `canonical_exponent_unique` in `CanonicalRS2C3.lean`; Step79 `linExp`, `sqExp`, `cbExp`, and `triadic_exponents_eq_canonicalRS2C3`. Reuse these functions; the new work is the **global ledger fold, correctness and data transport**.

**Important source correction:** `audit_reports/step160_172_empirical_lab/verify_step160_172_36cell_certificates.py` says `(R,S,C)` are “pairwise coprime.” Its executable decomposition is canonical, but this docstring is broader than its mathematics: for `32=2⁵`, `(R,S,C)=(1,2,2)` and `gcd(S,C)=2`. Update that comment at the decomposer owner when implementing v3; preserve the shared-source cases.

### 2.1 The *different* squarefree-core square-shell decomposition

The absorber form `n=A*B²` uses

\[
A=\prod_p p^{e_p\bmod2},\qquad B=\prod_p p^{\lfloor e_p/2\rfloor}.
\]

`A` is squarefree and `n=A*B²`. Its conversion from canonical RSC is **exact**:

\[
\boxed{A=R\,C,\qquad B=S\,C},\qquad
R(SC)^2 C = R S^2 C^3=n.
\]

Conversely, `A` and `B` alone reconstruct `R,S,C` by **examining each prime's exponent**: an odd residual exponent-one source belongs to `R`; an odd source with exponent at least three belongs to `C`; the canonical `S` exponent follows from the remaining depth. A raw split `n=A B²` cannot tell which primes in `A` had exponent one versus exponent at least three without the depth data carried in `B`.

For this canonical mapping, `C = gcd(A,B)` and `R=A/C`, `S=B/C` when the roots are derived from the same exact factorization (`n>0`). **Do not use generic noncanonical square decompositions for this inverse.** This supplies the requested direct weld from square-absorber decomposers to RSC.

---

## 3. Indexed RSC: exact P-k / SQ-j / C-ℓ [shared=s]

The November 5 Indexed RSC specification defines `P-k` specifically as **exponent-one** sources, not every distinct prime of `n`.

| Field / coordinate | Exact definition | Meaning |
|---|---|---|
| `k` / `p_count_k` | `omega(R)` | count of prime sources with `e=1` |
| `j` / `sq_count_j` | `omega(S)` | distinct sources with positive square backbone |
| `ℓ` / `cube_count_l` | `omega(C)` | distinct cube-correction sources (`e` odd ≥3) |
| `s` / `shared_count_s` | `omega(gcd(S,C))` | sources simultaneously in S and C |
| `a` / `sq_only_count_a` | `j−s` | independent SQ sources absent from C |
| `c₀` / `pure_cube_count` | `ℓ−s` | odd-power sources with exponent **exactly 3** |
| `B` / `square_block_depth_B` | `bigOmega5UP(S)` | total elementary SQ blocks (can exceed `j`) |

Exact identities:

\[
\boxed{0\le s\le\min(j,\ell)},\qquad
\boxed{\omega_5(n)=k+j+\ell-s},\qquad
\boxed{\Omega_5(n)=k+2B+3\ell}.
\]

**Naming safeguard:** `P-k` = `ω(R)`; `primeSupportCount=ω(n)=k+j+ℓ−s`. The latter must have its own field. `B` is the *square-block* depth `Ω(S)`, not the Model-B square-shell root and not `Ω(n)`; spell it `squareBlockDepth` in new Lean code. Use `src` for the OMC source and `shared` for the RSC overlap, avoiding overload of `s`.

`PureP(k)` adds `S=C=1` and yields the squarefree `k`-source family. `P-A=PureP(1)` and `P-B=⋃_{k≥2}PureP(k)` on the pure-P carrier. Mixed P-k classes retain `S,C` and do not collapse into P-B.

**Index tuple is a population signature**, not an integer identifier. The ordered **actual** prime/exponent ledger or canonical numerical `(R,S,C)` is needed to reconstruct a specific integer. For instance `360` and `540` both have `(k,j,ℓ,s)=(1,1,1,0)` with different SQ/C role assignments and different LPF owners.

### 3.1 Worked table — full-source crosswalk

| n | R | S | C | `(k,j,ℓ,s;B)` | `(ω,Ω)` | LPF | Fine species |
|---:|---:|---:|---:|---|---|---:|---|
| 1 | 1 | 1 | 1 | `(0,0,0,0;0)` | `(0,0)` | — | Monad |
| 13 | 13 | 1 | 1 | `(1,0,0,0;0)` | `(1,1)` | 13 | P-A |
| 30 | 30 | 1 | 1 | `(3,0,0,0;0)` | `(3,3)` | 2 | P-B / PureP(3) |
| 36 | 1 | 6 | 1 | `(0,2,0,0;2)` | `(2,4)` | 2 | SQ/SQ |
| 72 | 1 | 3 | 2 | `(0,1,1,0;1)` | `(2,5)` | 2 | SQ/C |
| 75 | 3 | 5 | 1 | `(1,1,0,0;1)` | `(2,3)` | 3 | P/SQ |
| 81 | 1 | 9 | 1 | `(0,1,0,0;2)` | `(1,4)` | 3 | SQ-B |
| 96 | 3 | 2 | 2 | `(1,1,1,1;1)` | `(2,6)` | 2 | P/C (exclusive fine) |
| 128 | 1 | 4 | 2 | `(0,1,1,1;2)` | `(1,7)` | 2 | SQ-B/C-A |
| 288 | 1 | 6 | 2 | `(0,2,1,1;2)` | `(2,7)` | 2 | SQ/C (exclusive fine) |
| 315 | 35 | 3 | 1 | `(2,1,0,0;1)` | `(3,4)` | 3 | P/SQ |
| 360 | 5 | 3 | 2 | `(1,1,1,0;1)` | `(3,6)` | 2 | P/SQ/C |
| 540 | 5 | 2 | 3 | `(1,1,1,0;1)` | `(3,6)` | 2 | P/SQ/C |
| 1859 | 11 | 13 | 1 | `(1,1,0,0;1)` | `(2,3)` | 11 | P/SQ |

**Check the 96 example:** `96=2⁵*3`; shared source 2 contributes one square block and one cube block; source 3 contributes one P. Its fine exclusive source-type class is **P/C** (there is *no independent* SQ-only source), whereas the *presence-flag* nine-family classifier places it in **P/SQ/C**. Both outputs are legitimate named projections of the same ledger.

---

## 4. Crosswalk A — existing exclusive 13 classes + Monad

Source: `5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1(1).md/.json`; existing Lean tag type: `ESRH.TrackAFourPrinciples.CanonicalSpecies13` in `Step45_TDMBurauCanonical13SpeciesAndExceptionClasses_v1.lean`.

Use `a=j−shared`; `k=omega(R)` and `ℓ=omega(C)`:

| Legacy fine class | Canonical indexed predicate (additional exact source tests where needed) | Example |
|---|---|---:|
| Monad | `n=1` | 1 |
| P-A (`PA`) | `k=1, a=0, ℓ=0` | 7 |
| P-B (`PB`) | `k≥2, a=0, ℓ=0` | 15 |
| SQ-A (`SQA`) | `k=0,a=1,ℓ=0`, one exponent exactly 2 | 4 |
| SQ-B (`SQB`) | `k=0,a=1,ℓ=0`, one even exponent ≥4 | 16 |
| SQ/SQ (`SQ_SQ`) | `k=0,a≥2,ℓ=0` | 36 |
| C-A (`CA`) | `k=0,a=0,ℓ=1`, one exponent exactly 3 | 8 |
| SQ-A/C-A (`SQA_CA`) | `k=0,a=0,ℓ=1,shared=1`, one exponent exactly 5 | 32 |
| SQ-B/C-A (`SQB_CA`) | same support, one odd exponent ≥7 | 128 |
| C/C (`C_C`) | `k=0,a=0,ℓ≥2` (shared C/SQ permitted) | 216 |
| P/SQ (`P_SQ`) | `k≥1,a≥1,ℓ=0` | 12 |
| P/C (`P_C`) | `k≥1,a=0,ℓ≥1` | 24 |
| SQ/C (`SQ_C`) | `k=0,a≥1,ℓ≥1` | 72 |
| P/SQ/C (`P_SQ_C`) | `k≥1,a≥1,ℓ≥1` | 360 |

**Compatibility warning:** This is the **exclusive source-type** partition of the November 5 indexed record. A shared `p^5` source counts in `C` but is not by itself an *independent* square-only source. The older **coarse nine-family** presence flags instead use `k>0`, `j>0`, `ℓ>0`; there `p^5` occupies SQ/C. Do not derive the fine 13-family tag from occupancy flags alone. Preserve both named projections.

**Step45 source-comment precision:** The `CA` constructor comment refers broadly to `p^(3k)`, while the November 5 canonical branch assigns `p^6` to **SQ-B** and `p^9` to **SQ-B/C-A**. V3 uses the canonical *exact-exponent predicate* for fine-class routing and retains the original constructor name. This prevents overlaps between `CA`, `SQB`, and `SQBCA` at exponents divisible by three.

**Step45 limitation:** The file declares the `CanonicalSpecies13` type and `species13_RSC_occupancy`; it does not by that declaration alone establish a total integer-to-13-class classification algorithm. V3 requires a total `classifyLegacy13FromIndexed` function and extensional agreement with the indexed JSON's explicit predicates. The existing `ExactSpeciesGlobalFactorization.lean` contains conditional ring/Euler-factor algebra for formal class weights; **integer membership ↔ weight/coefficient extraction** needs a separate exact proof with its local hypotheses.

---

## 5. Crosswalk B — Step79 triadic occupancy, square absorbers and R#C# notation

**Step79** `classifyTriadicFamily(A,B,C)` tests component presence (`>1`) and produces **eight** occupancy vertices, including neutral. Its `TriadicSpeciesCert` stores roots called `A,B,C`, `omegaA`, `omegaC`, and `rankModB`; *these are NOT automatically the same as indexed `k,j,ℓ,s`*. Its separate **`R#C#`** coordinate uses `R=rankModB` and `C=Omega(N)`; these symbols are **not** the canonical `R,S,C` roots.

| Step79 triadic class | Presence of canonical R/S/C | Example | Indexed signature |
|---|---|---:|---|
| `UnitNeutral` | none | 1 | `0,0,0,0` |
| `PurePrime` | R only | 30 | `3,0,0,0` |
| `PureSquare` | S only | 36 | `0,2,0,0` |
| `PureCube` | C only | 8 | `0,0,1,0` |
| `SqPlusPrime` | R and S | 12 | `1,1,0,0` |
| `CbPlusPrime` | R and C, S absent | 24 | `1,0,1,0` |
| `CbPlusSq` | S and C, R absent | 72 or 32 | `0,1,1,0` or `0,1,1,1` |
| `FullTriadic` | R, S, C present | 360 or 96 | `1,1,1,0` or `1,1,1,1` |

The **local** triadic rank in Step79 is not the **Model A absorbed count** `∑ceil(e/2)`, and the global `TriadicSpeciesCert.triadicRank` is not `bigOmega5UP`. Expose each as a separately named field/projection; do not silently substitute the rank for the Omega count.

Convert the canonical `(R,S,C)` to the squarefree absorber pair by `A=R*C`, `B=S*C`. Then Model A rank is `Σ_p ceil(e_p/2)` and Model B rank is `omega(A)+I[B>1]`. The exact prime rows carry the difference between `32=2⁵` (shared source) and `72=2³*3²` (distinct sources), both of which occupy `CbPlusSq`.

---

## 6. Crosswalk C — Step165 6×6 even species: **decompose the odd core, not E**

For positive even target `E`, Step165's `dyadicValuation`, `oddPart`, `classifyDyadicChiral`, and `classifyOddCoreRS2C3` operate on

\[
\boxed{E=2^{\alpha}U,\quad \alpha\ge1,\quad U\ \mathrm{odd}}.
\]

The **36-cell tag** is `cellIndex36(dc,oc)=6*dcIndex(dc)+ocIndex(oc)`:

- `dc` is one of `.E2_Pos`, `.E2_Neg`, `.E4_Pos`, `.E4_Neg`, `.E8_Pos`, `.E8_Neg`. The last two aggregate **every** dyadic depth `α≥3`, separated by `U mod 4`.
- `oc` is the class of the *odd core U*: `U0_Neutral`, `UP_Singleton`, `UB_MultiPrime`, `UQ_PureSquare`, `UC_CubeFamily`, `UM_MixedCore`.

| Step165 odd class | Exact normalized `(R_U,S_U,C_U)` condition | Corresponding exclusive 13+Monad aggregation on **U** |
|---|---|---|
| `U0_Neutral` | `R=S=C=1` | Monad (U=1) |
| `UP_Singleton` | `S=C=1`, `R` prime | P-A |
| `UB_MultiPrime` | `S=C=1`, `R` composite squarefree | P-B |
| `UQ_PureSquare` | `R=C=1`, `S>1` | SQ-A, SQ-B, SQ/SQ |
| `UC_CubeFamily` | `R=1`, `C>1` | C-A, SQ-A/C-A, SQ-B/C-A, C/C, SQ/C |
| `UM_MixedCore` | `R>1`, `S>1` or `C>1` | P/SQ, P/C, P/SQ/C |

**Example `E=72`:** `α=3, U=9`, odd-core `(R,S,C)=(1,3,1)`, `dc=E8_Pos`, `oc=UQ_PureSquare`, **cell 27**. On the entire integer `72`, `(R,S,C)=(1,3,2)` and indexed tag is `P-0/SQ-1/C-1 [0]`. These are two different carrier projections, both stored by v3.

**Example `E=96`:** `α=5,U=3`, odd core is `UP_Singleton`, `U≡3 mod4`, so `dc=E8_Neg` and **cell 31**; the full integer has a shared SQ/C prime at 2. Keep the full-integer signature alongside the odd-core tag.

`Step172` routes the 36-cell partition and specifically its 6 UB plus 6 UM cells; the v3 adapter should call the existing classifier rather than reproduce its logic. A fine-13 tag of the **entire E** cannot be mapped to a unique even36 tag without the dyadic/odd-core decomposition and orientation data.

---

## 7. Crosswalk D — Step173 PrimeEX cube tower and full-depth classification

Step173's `PEXCubeTower(n,q)` carries `Q1,r1,Q2,r2,Q3,r3` and proves `q^t|n` for `t=1,2,3` by sequential zero remainders. It is an **efficient local prefix** to the full PrimeEX `eDepth(n,p)`; later quotient stages extend any exponent beyond three.

**Local producer contract:** Given prime `p`, compute full `e_p` by repeating quotient-zero extraction until its first nonzero remainder (for `n>0`). Convert `e_p` to `(r_p,a_p,b_p)` using existing `expA/B/C`. The cube tower's first three tests must agree exactly with `e_p≥1`, `e_p≥2`, `e_p≥3`.

**Owner rail naming correction:** Step173's `U_SquarefreeThreePlus` predicate means **LPF depth one, composite cofactor**; `75=3*5²` satisfies it but the cofactor `25` is squareful. Keep the existing theorem and consumer compatibility, expose an accurately named alias, and derive global squarefreeness only after checking *all* prime-depth rows.

**Do not cap** the ledger at cube depth. `p^4`, `p^5`, `p^7` and arbitrarily large powers must remain exact, with the tower serving as a fast front-end to full-length factor extraction.

---

## 8. Crosswalk E — native LPF/GPF decomposers, one-owner cofactor transition

Let `n≥2`, `q=LPF(n)`, `n=q*t`. The new ledger transitions by decreasing **only** exponent `e_q` by one, leaving every other prime row intact; delete row `q` if its depth reaches zero. Recompute the canonical `(R,S,C)` and indexed `(k,j,ℓ,shared,B)` of `t` by applying the local transformation.

| LPF exponent before | Before local role | After stripping one `q` |
|---:|---|---|
| 1 | P | absent |
| 2 | SQ-A | P |
| 3 | C-A | SQ-A |
| 4 | SQ-B | C-A |
| 5 | SQ-A/C-A | SQ-B |
| 6 | SQ-B | SQ-A/C-A |
| 7 | SQ-B/C-A | SQ-B |
| `e≥8` | according to parity and canonical branch | classify `e−1` by the same rule |

`omega(n/q) = omega(n) − [e_q=1]`, `bigOmega(n/q)=bigOmega(n)−1`, and LPF/GPF update only from the retained positive-depth rows. This is the **O(1)-local-role update** once a source's exact exponent and the remaining ordered ledger are cached. `n/q` need not have `GPF(n)` as its new owner.

The cofactor's **RSC species may differ sharply**: `315=3²*5*7` is `P-2/SQ-1/C-0`, while `315/3=105` is `PureP(3)`; `1859=11*13²` has an exponent-one LPF owner 11, leaving cofactor `169=13²` (SQ-A). These fixtures exercise the owner/SQ/C transition.

**MUR / OMC placement:** for strict prime source `src` at even target `E`, compute complement `c=E-src`, its full PrimeEX ledger, `RSC(c)`, and the proper OMC obstruction set `{p in support(c) | p²≤c}`. The first-owner partition uses *only LPF(c)* when c is composite; SQ/C shared-source counts are additional **species dimensions**, not extra first-owner counts. A pair's full Omega product depth is additive: `Ω(L*U)=Ω(L)+Ω(U)` for positive endpoints. Preserve the physical clipped carrier and paired collision corrections from v2.0.

**Shared target modulus:** for `E=2M` and prime `p`, the complementary `p^j` strike classes merge exactly when `p^j|E`. The full depth rows provide the required `eDepth(E,p)` phase threshold without scanning unrelated moduli.

---

## 9. Existing decomposers — source-level API integration map

| Existing file | Source-confirmed functionality | v3 adapter/action |
|---|---|---|
| `CanonicalRS2C3.lean` | `expA/B/C`, reconstruction, uniqueness | Keep local functions; fold them over **certified actual-prime ledger** |
| `Step79_TriadicExactSpeciesAndR2C3AbsorberWeld_v1.lean` | local `lin/sq/cb` identity, eight occupancy classes, historical `R#C#` ranks | Reuse proof; add typed numeric/indexed/triadic views; avoid overloaded `R,C` names |
| `Step45_TDMBurauCanonical13SpeciesAndExceptionClasses_v1.lean` | `CanonicalSpecies13` and occupancy map | Add exact indexed→fine13 classifier theorem with explicit shared-source rules |
| `Step75_PrimeEXOmegaSpeciesAndRealExponentBridge_v1.lean` | `bigOmegaExec` and numeric Omega laws | Prove exact equality to both fast counters + RSC indexed numeric formulas |
| `Step165_EvenSpecies36ClassificationReductionsAndPortfolioDispatch_v1.lean` | oddPart/dyadic valuation; six odd core tags; `cellIndex36` | Derive `(α,U,R_U,S_U,C_U)` from ledger, feed existing class functions |
| `Step170_SquareorialSecondFibonacciGearSQAUniquenessAndPowerfulCoreReduction_v1.lean` | squareorial/SQA stage rules | Reuse verified SQ-depth support and narrow-window hypotheses; do not replace factor proofs with phase masks |
| `Step172_MultiPrimeAndMixedCoreTwelveCellsAndComplete36CellMasterDispatch_v1.lean` | UB/UM and full 36 dispatch | Supply canonical odd-core and indexed witness into existing dispatcher |
| `Step173_PrimeEXQuotientTowerExactSpeciesSquareCubeDecomposition_v1.lean` | three QR depth stages, higher-depth rails | Full-depth remainder iterator; accurate LPF-one/squareful-cofactor label |
| `ExactSpeciesGlobalFactorization.lean` | formal 14-term and Euler-product identities under explicit algebraic hypotheses | Establish integer-membership to finite population/weight bridge before using analytical conclusions |
| `audit_reports/step160_172_empirical_lab/verify_step160_172_36cell_certificates.py` | canonical odd-core `decompose_rs2c3` and 36-cell verifier | Preserve numeric outputs; fix coprimality docstring; cross-check Lean-generated RSC |
| `run_5up_full_species_extractor.py` | actual-prime exponent ledger; square absorber A/B; triadic R/S/C; JSON | Keep existing keys; add versioned `indexed_rsc` subrecord and exact proof status |
| `run_5up_4096_unified_species_lab.py` | partial multiray/factor stack and unresolved-core reporting | Return *partial* factor/species records until full prime certificates are available |
| `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean` | QR/OMC/square-absorption weld and Step165 handoff | Downstream crosswalk using both RSC roots and existing owner layers |
| `compute/FiveUPComputeLibrary.lean` | public Compute import root | Export only compiled crosswalk/adapter; avoid backwards import cycle |

**Compute trust boundary:** `is_prime_exact_multiscale` and `is_prime_multiscale` in the Python extractors use a **fixed set of Miller–Rabin bases**; for arbitrary large inputs these are computational tests, not universal `Nat.Prime` proof objects. A v3 certified output requires an independently checked prime certificate (or a Lean-proved factor extraction); unresolved rough cores remain present as `partial` and cannot be silently counted as complete `ω,Ω,RSC`. Source-level identity tests and bounded arithmetic fixtures are separate from full kernel certification.

---

## 10. Proposed Lean API: design signatures (not new installed declarations)

Use existing namespaces where possible; any cross-spine adapter lives **downstream** in Compute and imports owner modules rather than making the proof spine import Compute.

```lean
-- DESIGN SHAPES ONLY. Translate to the installed namespaces and concrete API.
-- Existing public omega5UP, bigOmega5UP, PrimeEX, Step165 and Step173 remain intact.

structure SourceExponentRole where
  prime : Nat
  depth : Nat
  rBit : Nat            -- expA depth
  sqBlocks : Nat        -- expB depth
  cBit : Nat            -- expC depth

structure IndexedRSC where
  pCountK : Nat         -- omega(R)
  sqCountJ : Nat        -- omega(S)
  cubeCountL : Nat      -- omega(C)
  sharedCount : Nat     -- omega(gcd(S,C))
  sqOnlyCount : Nat     -- j-shared
  pureCubeCount : Nat   -- ell-shared
  squareBlockDepth : Nat -- bigOmega5UP(S)

structure NativeRSCView where
  R : Nat
  S : Nat
  C : Nat
  index : IndexedRSC
  -- sourceRoles : Array SourceExponentRole
  -- exact ledger + validation certificate provided by caller

-- Proposed derived functions, with actual names finalized in the owning files:
-- nativeRSCFromLedger : CertifiedFactorLedger n → NativeRSCView
-- nativeIndexedRSCFromLedger : CertifiedFactorLedger n → IndexedRSC
-- nativeLegacy13FromIndexed : CertifiedFactorLedger n → CanonicalSpecies13
-- nativeCoarseNineFromIndexed : CertifiedFactorLedger n → CoarseNineSpecies
-- nativeTriadicFromRSC : CertifiedFactorLedger n → TriadicFamily
-- nativeEven36FromLedger : CertifiedFactorLedger E → Option EvenCell36
-- nativeOwnerCofactorRSC : CertifiedFactorLedger n → ...
-- nativeOMCSourceRSC : CertifiedOMCFrame → ...
-- nativeDecomposerResult : Nat → Certified | Partial | Exceptional
```

**Proof-carrying ledger design:** ordered duplicate-free actual prime rows `[(p,e)]` with `Nat.Prime p`, `e>0`, strictly increasing `p`, `∏p^e=n` for `n≥1`, and completeness `p|n ↔ p occurs` for every prime. For `n=1`, empty list; `n=0`, special case. A compact executable `Array` can share the same logical certificate via a verified conversion to the proof-side `Finset`/factorization. Avoid inserting external C/Python data as Lean axioms.

**Profile result policy:** `ExceptionalZero` / `Unit` / `Certified` / `Partial` cases are **different result constructors**. Only `Certified` may assert equalities to the existing total Omega functions; `Partial` retains unresolved cofactors and lower bounds on discovered multiplicity, along with an explicit unresolved factor product.

---

## 11. Proposed proof ledger for 3.0

All names are **proposal identifiers**. Reuse existing theorem bodies and replace only the missing transport logic.

| ID | Proof contract | Required hypotheses / output |
|---|---|---|
| V3-R01 | `ledger_to_canonical_RSC_reconstruct` | `n≥1`, complete prime ledger; `R*S²*C³=n` |
| V3-R02 | `canonical_RSC_source_unique` | per-prime `expA/B/C` branch, uniqueness of `R,S,C` |
| V3-R03 | `R_C_squarefree_and_R_coprime_SC` | canonical branch; `Squarefree R`, `Squarefree C`, `Coprime R (S*C)` |
| V3-R04 | `rsc_to_absorber_AB` | `A=R*C`, `B=S*C`, `n=A*B²` |
| V3-R05 | `absorber_AB_to_canonical_RSC` | positive `n`, squarefree `A`, canonical `A,B`, full depth evidence; `C=gcd(A,B)` |
| V3-I01 | `indexedRSC_validity` | `shared≤j`, `shared≤ℓ`, `B≥j` when j>0 |
| V3-I02 | `omega5UP_eq_indexedRSC` | `n≥1`; `ω(n)=k+j+ℓ−shared` |
| V3-I03 | `bigOmega5UP_eq_indexedRSC` | `n≥1`; `Ω(n)=k+2B+3ℓ` |
| V3-I04 | `indexed_sources_complete` | LPF-ordered prime rows are exactly union of R-, S-, C-sources; overlap S∩C accounted once |
| V3-I05 | `indexed_to_legacy13_correct` | `n≥2`; total exclusive classification agrees with indexed JSON predicates |
| V3-I06 | `indexed_to_coarseNine_correct` | `n≥1`; independent presence-flag classification, not fine13 alias |
| V3-T01 | `indexed_to_triadicFamily` | valid RSC; Step79 `classifyTriadicFamily R S C` |
| V3-T02 | `indexed_to_step165_oddCore` | positive odd U; six odd-core classifier returns correct class |
| V3-T03 | `ledger_to_step165_even36` | even E>0; dyadic alpha, odd part, index `6*dc+oc` |
| V3-P01 | `cubeTower_depth_prefix_eq_primeex` | `n>0`, prime p; first three zero tests iff depth ≥1/2/3 |
| V3-P02 | `pulse_ledger_indexedRSC_exact` | complete pulse prefix and fully certified extraction; RSC equals reference |
| V3-L01 | `ownerCofactor_index_transition` | `n≥2`, q=LPF(n); one local exponent e↦e−1 |
| V3-L02 | `ownerCofactor_Omega_transition` | `n≥2`; bigOmega drops 1, ω drops iff e=1 |
| V3-O01 | `omcRSC_properSupport_eq_primeEX` | valid strict source frame; `p²≤c`, `eDepth(c,p)>0` |
| V3-O02 | `omcOwner_unique_and_RSC_preserved` | c≥2 composite; single LPF owner, all RSC contributors retained |
| V3-O03 | `omc_source_to_physical_species` | typed oriented source↔physical MUR carrier, diagonal and clipping preserved |
| V3-C01 | `fullSpeciesExtractor_json_semantic_agreement` | certified ledger; old JSON fields + `indexed_rsc` agree with Lean |
| V3-C02 | `even36_python_lean_agreement` | even E>0; `decompose_rs2c3(oddPart E)` matches Step165/172 routing |
| V3-C03 | `partial_bigint_no_false_complete_certificate` | unresolved core / unproved primality remains explicit partial result |

**Strict-capacity boundary:** Results V3-Rxx through V3-Oxx provide exact arithmetic views and owner accounting. Any Goldbach closure inequality still requires the separately stated MUR physical first-owner budget, its clipped proper strikes, and the genuine strict capacity argument. Preserve existing `M≥129` assumptions and countercase conditions in the closure consumer.

---

## 12. Decomposer data contract (additive schema extension)

The **November 5 indexed JSON** is the authoritative field-name reference. New compute payload should keep existing fields and add an `indexed_rsc` object, preserving actual prime IDs and exact exponents. For very large integers, serialize `n`, `R`, `S`, `C`, `LPF`, `GPF` and prime keys as decimal **strings** to avoid JSON number precision loss. Example for `n=96`:

```json
{
  "indexed_rsc_schema": "5UP_ExactSpecies_IndexedRSC/1.0.0",
  "status": "certified",
  "n": "96",
  "exactSignature": [{"p":"2","e":5},{"p":"3","e":1}],
  "R":"3", "S":"2", "C":"2",
  "indexed_rsc": {
    "p_count_k":1, "sq_count_j":1, "cube_count_l":1,
    "shared_count_s":1, "sq_only_count_a":0,
    "pure_cube_count":0, "square_block_depth_B":1
  },
  "omega":2, "bigOmega":6,
  "legacySpeciesExclusive":"PC",
  "coarseNinePresence":"PSQC",
  "lpf":"2", "gpf":"3"
}
```

For `E=96`, the **even36** object is separate: `alpha=5`, `oddPart=3`, `dc=E8_Neg`, `oc=UP_Singleton`, `cellIndex=31`. The `status` field may say `certified` **only when each prime factor and completeness/coverage evidence has passed the native certificate validator**, even if the original Python code's heuristic function happens to be named `is_prime_exact_multiscale`.

**Legacy key preservation:** `exponent_ledger`, `multiplicative_invariants`, `square_absorber_pseudoprime_family`, `step142_145_triadic_power_shells`, `qr_cutline_anchor`, and `compute_metrics` remain unchanged in `run_5up_full_species_extractor.py`. New fields are additive. The `4096` extractor keeps `fully_resolved_to_primes`, `unresolved_rough_composite_cores`, and the factorization trace, supplemented by an independent native proof/certificate status.

---

## 13. Acceptance fixtures and error traps

1. **Zero/unit**: `omega5UP 0=0`, `bigOmega5UP 0=0`, PrimeEX depth at zero exceptional, RSC at zero absent; `n=1` empty ledger, `(R,S,C)=(1,1,1)`, Monad.
2. **Index versus numeric Omega**: `36=2²3²` has `k=0,j=2,ℓ=0,shared=0,B=2`, `ω=2,Ω=4`; `128=2⁷` has `k=0,j=1,ℓ=1,shared=1,B=2`, `ω=1,Ω=7`.
3. **Shared SQ/C sources**: `32=2⁵` has `(R,S,C)=(1,2,2)`, `shared=1`; `72=2³3²` has `(1,3,2)`, `shared=0`. Distinct even when both have S/C occupancy.
4. **Fine-exclusive versus coarse presence**: `96=2⁵*3` is *fine* `P/C` and *coarse* `P/SQ/C`; `p⁵` is fine `SQ-A/C-A` and coarse `SQ/C`.
5. **Source identity beyond index**: `360` and `540` have identical `(k,j,ℓ,shared,B)` but different PrimeEX rows, LPF source roles and physical owner correlations.
6. **LPF exponent-one is not global squarefree**: `75=3*5²` and `1859=11*13²` exercise Step173/cofactor interface.
7. **Odd-core versus entire-even integer**: `72→(α=3,U=9)→cell27`; `96→(α=5,U=3)→cell31`; `120→(α=3,U=15)→cell32`.
8. **Prime powers**: check `p^e` for all `e=1..32` plus `e≥100`; `e=6` is square-only RSC (`S=p³`), `e=9` is shared (`S=p³,C=p`); local `R,C` are squarefree.
9. **Square absorber inverse**: for every tested `n≥1`, `A=R*C`, `B=S*C`, `C=gcd(A,B)`, `R=A/C`, `S=B/C`; both RSC and `AB²` reconstruct `n`.
10. **Owner transition**: strip one LPF from `315`, `1859`, `32`, `72`, `96`; check exact local role/count changes and new cofactor owner.
11. **OMC**: `E=100,src=19,c=81` has proper set `{3}`, `ω(c)=1`, `Ω(c)=4`; `src=23,c=77` has proper set `{7}`, `ω(c)=Ω(c)=2`; `src=47,c=53` has empty proper set.
12. **Partial huge input**: unresolved BigInt cores must never manufacture complete RSC or a fully certified `bigOmega` result; BigInt fixed-base probable primality is distinguished from a formal prime certificate.

**Test protocol:** compare all positive `n≤100,000` against the November 5 Indexed RSC source classifier and both existing Python decomposers; compare all even `E≤40,000` against Step165/172's empirical 36-cell labels, including the 10 reduced/26 active split; run extended deterministic adversarial cases `p^e`, shared SQ/C, exact square-root boundary, and random mixed-prime inputs. Separately run `lake build FiberSpaceESRHLibrary FiveUPComputeLibrary` in the project's Lean toolchain and `#print axioms` on each promoted theorem. All compute benchmarks are *comparative acceptance evidence*, not proof authorities.

---

## 14. Implementation sequence and definition of completion

**P0 — Freeze references:** pin current signatures, source hashes, old JSON field names, imports and theorem names from 2.0; pin indexed RSC schema `1.0.0`.

**P1 — Canonical folded source record:** in existing owning module, fold `expA/B/C` over certified prime exponent rows and prove `R S² C³=n`, squarefreeness/uniqueness and the absorber conversion.

**P2 — Indexed counts:** implement `(k,j,ℓ,shared,a,c₀,B)` from actual prime-row predicate sets; prove `ω=k+j+ℓ−shared`, `Ω=k+2B+3ℓ` and source identity.

**P3 — Decomposer crosswalks:** expose legacy fine13, coarse9, Step79 triadic occupancy/ranks and Step165 odd-core/even36 adapters; preserve each classifier's own semantics.

**P4 — PrimeEX/Step173 + Pulse:** use quotient-tower zero tests for local depth, cache complete previous-prime prefix and square-onset, finish each factor row with certifiable exact exponent depth.

**P5 — OMC/LPF cofactor:** attach full RSC/indices to source/complement and physical endpoints; prove unique proper owner and local cofactor transition; reuse existing first-owner partition without double-counting.

**P6 — Compute adapters:** add `indexed_rsc` payloads to full extractor and 4096 resolver while retaining old fields and distinguishing partial/complete proof outcomes; normalize data into Lean trusted validator.

**P7 — Acceptance:** match existing source fixtures, compile current proof and Compute roots, audit axioms and forbidden-token policy, benchmark native ω/Ω/OMC/decomposer throughput and memory on the same hardware.

**Definition of complete v3:** one verified actual-prime depth ledger producing the historical `omega5UP`, `bigOmega5UP`, canonical unique `R(S²)(C³)`, indexed P-k/SQ-j/C-ℓ with exact SQ/C source overlap, certified all-projection decomposer outputs, exact OMC first-owner and source→physical translation, and reproducible Lean build/proof/benchmark artifacts.

---

## 15. Source ledger and verification boundaries

### Source basis inspected

- **Authoritative Indexed RSC handoff:** Library `5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1(1).md` and `.json`; in particular `P-k=omega(R)`, `B=Omega(S)`, shared-source and fine-exclusive vs coarse-nine distinctions. Its companion JSON reports example checks and coverage through 100,000, with Lean integration proposed.
- **Existing v2 sheet:** `/mnt/data/5UP_Native_Omega_SpecSheet_2_0_PrimeEX_OMC_Pulse_2026-11-05.md` in this conversation; all PrimeEX/OMC/Prime Pulse source and trust-boundary contracts carried forward.
- [CanonicalRS2C3.lean](https://drive.google.com/file/d/18p9ia1IYb01FjgAHr_h_aqq1DLtlBDcg/view) — canonical `expA/B/C` reconstruction and uniqueness.
- [Step79 Triadic R2C3 weld](https://drive.google.com/file/d/19sj7R616A5bYAa4Y5m9lJAtxdXfWMfqK/view) — local triadic exponents, eight families, R#C# rank terminology.
- [Step45 Canonical13 species](https://drive.google.com/file/d/11dTiwJE2iVAK31vz5XnNF6Wcf26VkrKB/view) — existing thirteen tag type and occupancy projection.
- [Step75 PrimeEX Omega bridge](https://drive.google.com/file/d/12hqIbR7MFxHyAAbg_uE-Llz3pP5emKJm/view) — executable multiplicity count and complementary depth identities.
- [Step165 even36 classifier](https://drive.google.com/file/d/1WnT2JvG0k4tNY_QdGKcATtefBXvD61vy/view), [Step172 full36 dispatcher](https://drive.google.com/file/d/1AYFOh_DQWo4VfBd_KLyPeYNt5c4ryGNb/view), [Step173 QR cube tower](https://drive.google.com/file/d/1IZorr7LIW8m7IqtPLMSgwO5b7MP3T-9W/view) — odd-core, even cells, owner/quotient depth.
- [ExactSpeciesGlobalFactorization.lean](https://drive.google.com/file/d/1gzwS5BGCID8-cDBGPo0V-OyjhvQZtkD4/view) — algebraic fourteen-term formal identities subject to local operator hypotheses.
- `run_5up_full_species_extractor.py`, `run_5up_4096_unified_species_lab.py`, and `audit_reports/step160_172_empirical_lab/verify_step160_172_36cell_certificates.py` inside the same ES_Zeros folder — active Python decomposition and validation logic.

### Evidence separation

**Established mathematics:** unique prime factorization; canonical prime-local exponent rule; RSC reconstruction; indexed identities; exact square-absorber/RSC conversion; complementary divisibility and LPF owner criteria.

**Existing source:** the named Lean definitions and theorem declarations above and the Python source behavior inspected. This sheet records source contents, rather than a new successful Lean compile.

**New v3 proposals:** total certified folded ledger, indexed/numeric/13/coarse9/triadic/even36 adapters, OMC RSC state transport, partial BigInt certificate discipline, and measured runtime improvements. All enter the kernel only after verified proof and reproducible acceptance checks.
