# 5UP Native Omega — Specification Sheet 2.0
## Signature-First PrimeEX × Omega-Modular-Complement × No-Knowledge Prime Pulse

**Version:** 2.0  
**Date:** November 5, 2026  
**Target:** `Working/NewKernel/ES_Zeros`, especially `FiberSpaceESRHLibrary`, `compute/FiveUPComputeLibrary`, and the installed native Omega / PrimeEX / MURHPC interfaces  
**Status:** Source-grounded design and staged Lean implementation contract. The new v2.0 API and theorems below are **proposed**, rather than claims of newly compiled declarations.  
**Change policy:** Read-only inspection; preserve public APIs and theorem signatures; update owning source files after authorization and versioned integration.  
**Proof policy:** Lean kernel accepted proofs; Mathlib foundations; no proof holes, `decide`, `native_decide`, custom axioms, or unverified external compute claims.

---

## 0. Executive decision

**Build one signature-first native factor/exponent engine with three different exact projections:**

1. **PrimeEX** is the primary lossless modular/quotient coordinate representation; its finite prime-indexed positive-depth subprofile is the common factor ledger. The complete signature remains available **on demand for other moduli**. A list of prime factors alone does not replace the full grid's quotient/remainder placement.
2. **`omega5UP` and `bigOmega5UP`** are distinct numeric projections of the contributor ledger, counting support and exponent multiplicity, respectively.
3. **OMC (Omega-Modular-Complement)** is an **oriented source-prime/complement** projection of those same contributor rows, restricted to proper square-root obstruction primes and with **one** composite LPF owner for counting. It is not a synonym for either Omega counter.

The **no-knowledge Prime Pulse** supplies certified primes incrementally. The runtime never requires an advance list or the numerical value of the next prime. Only the already-generated prime prefix and its completeness certificate are maintained. Sieve masks, squareorial locks, and MUR reciprocal carries are optional accelerators, with the above semantics fixed.

**Main design relation:**

```text
complete prior prime prefix
      │
      ▼
Prime Pulse (new prime + proof; square-onset frontier)
      │
      ▼
full PrimeEX QR coordinates, lazily evaluated where needed
      │
      ├── prime-indexed exact-depth rows: (p, eDepth(n,p))
      │       ├── omega5UP / bigOmega5UP / excess
      │       ├── LPF, GPF, P-k / SQ-j / C-l and canonical R(S²)(C³)
      │       └── square shell and power-depth masks
      │
      └── complement-paired PrimeEX rows (E, source, E-source)
              ├── OMC proper sqrt-horizon obstruction set
              ├── unique LPF owner and non-owner strike incidences
              ├── raw power-depth collisions and exact strata
              └── source-only OMC ledger → proved carrier bridge → MUR/physical budgets
```

---

## 1. Grounded existing interface inventory

### 1.1 Native Omega — existing semantic contract

The 2026-10-09 native API checkpoint records `TrackF_ES12A_OwnerDepthCompatibility.lean`:

```lean
def nativePrimeSupport (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ p ∣ n

def nativeExponentValue (n p : ℕ) : ℕ := padicValNat p n

def omega5UP (n : ℕ) : ℕ := (nativePrimeSupport n).card

def bigOmega5UP (n : ℕ) : ℕ :=
  ∑ p ∈ nativePrimeSupport n, nativeExponentValue n p
```

Established target identity: `bigOmega5UP n = omega5UP n + exponentExcess5UP n`. The prior audit also records nonzero-input bridges to `n.primeFactors` and `ArithmeticFunction.cardFactors` (in `L2C_NativeDepthArithmetic.lean`). **Both counters return zero at `0` and `1` under the historical finite-support convention**; PrimeEX's maximal depth at zero is a separate, undefined/`none` situation.

### 1.2 PrimeEX — retain all six fields

`FiveUP.UnitModular.PrimeEX` in PEX1–PEX8 supplies:

\[
\mathrm{PrimeEX}(n,x)=(Q,r,eQ,er,eDepth,eMax)
\]

\[
Q=\lfloor n/x\rfloor,\quad r=n\bmod x,\quad
 eQ=\lfloor Q/x\rfloor,\quad er=Q\bmod x.
\]

For `n>0`, `x≥2`, `eDepth` is the exact number of initial zero remainders in the repeated quotient chain; for **prime** `p`, `eDepth(n,p)=v_p(n)`. The `eMax` field is the integer logarithm bound `Nat.log x n` (the floor of the base-`x` logarithm for positive inputs), **not** the actual depth. Crucially, **`eQ` is the second quotient, not the exponent count**.

Actual source anchors:

- PEX1: `Coordinate`, `encode`, `encode_Q`, `encode_r`, `encode_eQ`, `encode_er`.
- PEX4: `first_zero_iff_dvd`, `two_zero_iff_sq_dvd`, `depth_iff_powers`.
- PEX6: `es_native_exponent_primeDepth`, `es_profile_primeDepth`.
- PEX7/PEX8: `encode6`, `eDepth`, `eMax`, `eDepth_eq_some_iff_pow_dvd`, `es_native_exponent_eq_visibleDepth`.
- ES_Zeros Step 173: `PEXCubeTower`, `pexCubeTower_reconstruct`, `pexCubeTower_depth_iff`, `pexCubeTower_pure_square_and_cube_iff`. **Step 173 has its own proof-spine three-stage tower; its existing definitions are retained, with an adapter to the PEX1–PEX8 coordinates added in the Compute layer.**

### 1.3 OMC — source/complement plus physical owners

The September `5UP / 5iBER Research Architecture v3` explicitly expands **OMC = Omega-Modular-Complement**, defined for even target `E=2M` with prime source `s`, complement `c=E-s`, and local-square obstruction set

\[
\boxed{O_E(s)=\{p:\operatorname{Prime}(p),\ p^2\le c,\ p\mid c\}.}
\]

The exact modular condition is `p | c ↔ s ≡ E (mod p)`. For `c≥2`, `O_E(s)=∅ ↔ Prime(c)`. To make blocked-complement sets disjoint, assign a composite complement to its **single LPF**, `minFac(c)`, while retaining the full obstruction set for multiplicity/collision analysis.

Established source distinctions:

- **Strict lower prime source:** typically `3≤s<M`, with `s` prime; count this one-sided population separately. If `s=M` is prime, treat the diagonal `(M,M)` separately.
- **Physical paired MUR radius:** may have either or both endpoints composite; the four endpoint regimes PP / PC / CP / CC are a larger domain.
- `MURHPCFirstOwnership.lean` contains `firstObstruction`, `ownerLayer`, partition and first-hit disjointness theorems. `MURHPCOMCBridge.lean` defines `omcOffset` and `omcComplement`; `UnitModularComplementaryOwnerCofactor.lean` and `UnitModularJointOwnerCofactor.lean` provide owner/cofactor matching. `Step160` supplies `properLPFUpper`, `properLPFLower` and the bilateral exact ledger.

**Source-boundary rule:** no source-only OMC owner count may be substituted into the complete physical MUR capacity without a *typed, orientation-preserving carrier equivalence* and the appropriate endpoint/diagonal correction.

### 1.4 Prime Pulse — no next-prime oracle

`ArithmeticPulsePrimeSquareGenerator.lean` contains `bPulse`, `survivorIndicator`, `firstSurvivorSelectorNat`, `nextPrimeGapNat`, `nextPrimeNat`, `sqaPositionFromPulses` and the survivor/prime bridge. Its theorem hypotheses require an already known **complete** prime prefix through the current prime. This is precisely the acceptable “no prior knowledge of the next prime” interface; it is not a zero-information start.

---

## 2. Canonical mathematics: one row per contributing prime

For `n≥2`, define the certified finite prime-depth profile

\[
\mathcal E(n)=\{(p,e_p):p\text{ prime},\ e_p=v_p(n)>0\}
\]

with every row carrying its PrimeEX coordinates or a reference allowing them to be recovered. Then

\[
\boxed{\omega_5(n)=\#\mathcal E(n),\quad
\Omega_5(n)=\sum_{(p,e)\in\mathcal E(n)}e,\quad
\operatorname{excess}_5(n)=\sum(e-1).}
\]

One LPF owner is `min{p:(p,e)∈𝔈(n)}`, GPF is the maximal contributor, and the product `∏p^e=n` reconstructs the carrier.

For a composite base `x=∏p^{f_p}` with `x≥2`, preserve the full PrimeEX semantics:

\[
eDepth(n,x)=\min_{p\mid x}\left\lfloor\frac{e_p}{f_p}\right\rfloor \quad(n≥1).
\]

This is a **proposed crosswalk theorem** from the prime-row ledger to *composite-base* PrimeEX depth. It must preserve absent primes as exponent zero and the `Option` return type on the native interface.

**Structural safeguard:** The prime-indexed factor ledger is the complete *multiplicative contributor summary*. The complete modular signature also includes `(Q,r,eQ,er)` for **nonprime moduli**, retrieved by `encode6 n x` as needed. Keep the underlying QR grid lossless.

---

## 3. OMC direct projection from the shared PrimeEX ledger

Let `E=2M`, strict source `s` with `3≤s<M` and `Prime(s)`, and `c=E-s≥2`. Define:

\[
\begin{aligned}
\operatorname{OMCRaw}(E,s)&=\{p:(p,e_p)∈\mathcal E(c),\ p^2≤c\},\\
\operatorname{OMCDepth}(E,s)&=|\operatorname{OMCRaw}(E,s)|,\\
\operatorname{OMCBlocked}(E,s)&\iff \operatorname{OMCRaw}(E,s)\ne\varnothing,\\
\operatorname{OMCFirstOwner}(E,s)&=\begin{cases}\operatorname{LPF}(c),&c\text{ composite},\\\mathrm{none},&c\text{ prime}.\end{cases}
\end{aligned}
\]

The `OMCRaw` set is **equal** to the historical `O_E(s)` by the PrimeEX `eDepth>0 ↔ p|c` bridge. It is a finite set, potentially with several members, whereas the OMC owner is a single `Option Nat`.

**Important inequivalence:** In general `OMCDepth(c) ≠ omega5UP(c) ≠ bigOmega5UP(c)`. For `c=77=7·11`, `OMCRaw={7}`, so `OMCDepth=1`, `ω=2`, `Ω=2`. For `c=81=3^4`, `OMCRaw={3}`, `OMCDepth=1`, `ω=1`, `Ω=4`. For a prime `c=13`, `OMCDepth=0`, `ω=Ω=1`. These distinctions are **required acceptance fixtures**.

**First-owner semantics:** `OMCFirstOwner` applies to a *composite complement*. Ordinary prime self-zero `qrCell(c,c)=(1,0)` is a prime endpoint, not a proper obstruction. The first proper LPF has `p²≤c`, equivalently `p<c` with `p=minFac(c)` for composite `c`. Other prime contributors with `p²≤c` remain additional raw OMC strikes without creating duplicate first-owner counts.

### 3.1 Exact prime-source partition

Let `S_E` be the certified set of strict lower prime sources. Define `G_E = {s∈S_E : Prime(E-s)}` and `U_E={s∈S_E : OMCBlocked(E,s)}`. Then the **proposed Lean bridge** is the extensional partition

\[
\boxed{S_E=G_E\sqcup U_E,\qquad |S_E|=|G_E|+|U_E|.}
\]

Further partition `U_E` by the unique composite owner `p=minFac(E-s)`; use the existing `ownerLayer`/`properLPF*` equivalences to transport to MUR physical radii **only after checking orientation and membership**. The central consistency gate is `∑_p |U_{E,p}|=|U_E|`, not `∑_p |\{s:p|c\}|=|U_E|` (raw strike sets can overlap).

### 3.2 Mirrored prime-power and target-depth coupling

For any paired physical endpoints `a=M-K`, `c=M+K`, `0≤K≤M`, and a prime `p`, exponent `j≥1`,

\[
 p^j\mid a \iff K\equiv M\pmod{p^j},\qquad
 p^j\mid c \iff K\equiv -M\pmod{p^j}.
\]

The two raw offset classes coincide **iff** `p^j|E`; for `E>0`, the distinct unfiltered residue-class count is

\[
\boxed{b_{p,j}(E)=\begin{cases}1,&j\le eDepth(E,p),\\2,&j>eDepth(E,p).\end{cases}}
\]

This counts **one-prime-power residue classes**, *not* clipped physical radii or independent capacity credits. It is a promising direct way to reuse a target PrimeEX depth row to construct paired OMC masks.

For positive `a,c` and `E=a+c`, the other exact bridge is:

\[
 u=v_p(a),\ v=v_p(c),\ t=v_p(E):\quad
 u\ne v\Rightarrow t=\min(u,v),\quad u=v\Rightarrow t≥u.
\]

This must be encoded with the native `eDepth ... = some ...` guard. Use first- and second-level quotient carries as in the existing PrimeEX/OMC research B04; reuse the general (arbitrary `E%d`) MUR carry rule, not the aligned-only shortcut when `E%d≠0`.

---

## 4. Proposed Lean 4 API — *design signatures*, not installed code

Suggested namespace for the integration code: `FiveUP.NativeOmegaV2`. Public `omega5UP`, `bigOmega5UP`, PrimeEX and MURHPC names stay unchanged. Do **not** define a new kind of `omega` tactic.

```lean
-- DESIGN ONLY: these are type/API contracts to implement in owning modules.
-- Existing proof-spine declarations are not redefined here.

structure PrimeDepthAtom where
  p : Nat
  exponent : Nat
  prime : Nat.Prime p
  positiveDepth : 0 < exponent

structure OmegaNumericProfile where
  omega : Nat
  bigOmega : Nat
  exponentExcess : Nat
  lpf : Option Nat
  gpf : Option Nat
  squarefreeCore : Nat
  squareShell : Nat
  modelARank : Nat
  modelBRank : Nat

-- FactorLedger n:
--   finite, ordered, duplicate-free PrimeDepthAtom rows
--   reconstructed product = n (for n >= 1)
--   exact exponents: p^e | n and p^(e+1) does not divide n
--   complete support: every prime dividing n occurs once
--   explicit Zero / Unit / PositiveFactorized cases for n = 0,1,>=2

-- pulseState : complete certified prime prefix through lastPrime
-- pulseNext : pulseState -> new prime + complete extended prefix
-- omegaLedgerPulse : Nat -> certified FactorLedger
-- omegaNumericFromLedger : FactorLedger -> OmegaNumericProfile
-- omega5UPPulse : Nat -> Nat
-- bigOmega5UPPulse : Nat -> Nat

-- PrimeEXProjection: encode6 n p / exact depth for each prime ledger row;
--                 arbitrary modulus x remains available via native encode6 n x
-- OMCSourceFrame: E=2*M, s prime, 3 <= s, s < M, c=E-s >= 2
-- OMCRaw: Finset of p with prime p, p^2 <= c, eDepth(c,p)>0
-- OMCFirstOwner: Option Nat for composite c
-- OMCSourceProfile: Omega profiles for source, complement, and target;
--                   raw proper strikes, unique owner, mirrored depth masks
-- MURPairProfile: (M,r) with physical endpoint guards and two Omega profiles
```

The dependent proof version of `FactorLedger` should use a `Finset Nat` + exact exponent map for proof convenience. The native execution version should use a compact sorted `Array (Nat × Nat)` with a separate `LedgerValid n` certificate checked/proved at the Lean boundary. External C/OpenMP results are **candidate data**, not proof authorities. Use precise `Option` return types for invalid PrimeEX depths/empty owners; never invent an LPF for `0` or `1`.

---

## 5. No-knowledge Prime Pulse: how it supplies the ledger

**State:** start from a certified bootstrap prefix `[2,3]`, preserving a strictly increasing sequence and the theorem that **every prime ≤ current frontier** appears exactly once.

**Prime generation:** use existing `nextPrimeNat` / survivor pulse at the current largest prime `p`; prove it returns the **least** prime greater than `p`, then append its certificate. The next prime is discovered at runtime; its value is not an API input or a preloaded oracle. The completeness invariant is essential: otherwise a composite surviving an incomplete prefix could be mistaken for a prime.

**Factor extraction for a positive integer `n`:** maintain residual `m=n`, ordered ledger, and next unprocessed prime `p`.

1. If `n=0` or `1`, return the exact legacy special profile.
2. At each certified prime `p`, if `p>m/p`, finish: if `m>1`, the residual is prime and supplies the final depth-one row (with a proof from cleared lower prime rails).
3. Otherwise, use the PrimeEX/QR first residual to check `m%p=0`, and while it is zero divide by `p`, accumulating exact depth `e` and the repeated quotient coordinates.
4. Emit **one** atom `(p,e)` if `e>0`, plus its PrimeEX depth certificate; update `m` and advance the pulse state.
5. Return a reconstruction proof, complete prime support, and both Omega counters from the same atoms.

**Why step 2 is safe:** if `m` were composite, a prime divisor `q≤⌊√m⌋<p` would exist. Previously processed complete prime rails would have removed it. This is the native square-root reciprocity/LPF completeness gate. Use `p>m/p` rather than `p*p>m` in bounded `UInt64` C paths to prevent multiplication overflow; formal Lean `Nat` remains exact.

**Window execution:** generate prime prefix **once** to the necessary square-root limit; reuse it for segmented complement/sources, LPF owner arrays, exponent counts and OMC masks. The same cached prime rail is added to primorial/squareorial/cubeorial phase support where applicable. All nonzero residual cofactors are certified before use as prime contributors.

**Complexity boundary:** the pulse avoids *advance knowledge* of the next prime, but finding it and testing potential factors still costs arithmetic. Source-reported G4, primorial-lock, and crystal benchmarks are only component-level evidence; v2 requires new isolated `omega5UP`/`bigOmega5UP`/OMC execution benchmarks.

---

## 6. Exact Species and absorber projections

From each `e_p`, define **canonical** single-prime square/cube branch parameters

\[
(r_p,a_p,b_p)=
\begin{cases}
(0,0,0),&e_p=0,\\
(1,0,0),&e_p=1,\\
(0,e_p/2,0),&e_p\ge2\text{ even},\\
(0,(e_p-3)/2,1),&e_p\ge3\text{ odd}.
\end{cases}
\]

Then `e_p=r_p+2a_p+3b_p`, and for positive `n`

\[
\boxed{n=R\,S^2\,C^3,\quad
 R=\prod_{r_p=1}p,\ S=\prod p^{a_p},\ C=\prod_{b_p=1}p.}
\]

Retain the existing indexed `P-k / SQ-j / C-l` counts and shared-source labels as projections of **the full per-prime rows**. The aggregate identities alone cannot indicate which primes contributed or the LPF owner. Model A and B remain **distinct derived** rank fields:

\[
\rho_A(n)=\sum_p\lceil e_p/2\rceil,\quad
n=A(n)B(n)^2,\quad
\rho_B(n)=\omega(A(n))+\mathbf1_{B(n)>1}.
\]

`A(n)` is the unique squarefree core, `B(n)` the canonical square root shell; this is different from the canonical triadic `R,S,C` arrangement for odd powers `e≥3`. State each normalization rule in the module, and prove the conversions rather than assuming the symbols mean the same decomposition.

**Step 173 normalization:** the source rail called `U_SquarefreeThreePlus` is an **LPF-exponent-one, composite-cofactor** rail. A true global squarefree test requires every positive `e_p` to equal one. `75=3·5²` is the regression case. Rename via a compatibility lemma and preserve consumers during migration.

---

## 7. Required cross-system theorem ledger

Each name is a **proposed v2 name**. Use existing theorem bodies/lemmas wherever they already provide the result, and establish only the missing equality transport.

| ID | Intended theorem or interface | Scope / necessary guard | Status |
|---|---|---|---|
| V2-P01 | `pulseNext_completePrimePrefix` | Certified prefix through prime `p`; returns least next prime and complete updated prefix | Source Pulse generator provides recurrence; adapter/proof gate |
| V2-P02 | `pulseLedger_reconstruct` | `n≥1`; ∏ prime powers equals `n`, unique support | Proposed certified extraction |
| V2-P03 | `pulseLedger_depth_eq_PrimeEX` | `n>0`, prime `p`; ledger exponent agrees with `(encode6 n p).eDepth=some e` | Reuse PEX6/PEX8; equality adapter |
| V2-P04 | `omegaPulse_eq_omega5UP` | All naturals, explicit `0/1` convention | Proposed native semantic equivalence |
| V2-P05 | `bigOmegaPulse_eq_bigOmega5UP` | All naturals, explicit `0/1` convention | Proposed native semantic equivalence |
| V2-P06 | `bigOmega_eq_omega_add_excess` | All naturals | Preserve existing established identity |
| V2-X01 | `primeRows_to_compositeBaseDepth` | `n>0`, `x≥2`, option-valued depth | Proposed crosswalk B01 |
| V2-X02 | `Step173_tower_eq_PrimeEX_firstThree` | Any positive base; match Q1–Q3, r1–r3 | Proposed duplicate-interface adapter |
| V2-O01 | `omcRaw_eq_pexProperSupport` | `E=2M`, prime `s<M`, `c≥2`; p²≤c | Proposed full OMC/PEX bridge |
| V2-O02 | `omcBlocked_iff_composite` | Valid source; complement `c≥2` | Exact arithmetic; proposed Lean adapter |
| V2-O03 | `omcOwner_unique_and_mem_raw` | Blocked `c`, `minFac c`; proper horizon | Reuse OMC/LPF first-owner topology |
| V2-O04 | `omcSource_partition_by_owner` | Strict prime-source finite carrier; diagonal excluded | Proposed finite-set equality and disjointness |
| V2-O05 | `omcSource_to_physicalMUR` | Orientation-preserving finite carrier equivalence, explicit parity and endpoints | Required before physical capacity use |
| V2-M01 | `pex_bilateral_carry_level0_level1` | `E=a+c`, `x≥2`; arbitrary `E%x` | Proposed PrimeEX B04 adapter |
| V2-M02 | `pex_val_sum_unequal_min` | Positive endpoints, prime modulus, exact depth option | Proposed B05 adapter |
| V2-M03 | `omc_mirrorPrimePower_collision_iff` | `E=2M>0`, `p` prime, `j≥1` | Proposed B06 transport |
| V2-S01 | `omegaProfile_canonical_RS2C3` | `n≥1`; normal form and invertibility | Reuse Exact Species + Step 173/absorption |
| V2-S02 | `globalSquarefree_iff_all_primeDepth_one` | `n≥1`; distinguishes LPF-only predicate | Proposed fix |
| V2-C01 | `segmentedOMC_equals_pureOMC` | Valid source window and complete prime prefix to sqrt frontier | Proposed compute refinement |

**No strict-capacity theorem is silently strengthened.** The OMC-to-physical carrier and any reduction in blocked mass require their own injectivity, overlap, clipping, and numerical inequality arguments. Preserve the project’s existing `M≥129` regime and conditional assumptions in closure consumers.

---

## 8. Source-preserving module integration map

| Owning source area | Existing names verified or historically documented | v2 change within that owner |
|---|---|---|
| `TrackF_ES12A_OwnerDepthCompatibility.lean` | `nativePrimeSupport`, `nativeExponentValue`, `omega5UP`, `bigOmega5UP` | Keep public semantic reference; prove fast wrappers equal reference |
| `ArithmeticPulsePrimeSquareGenerator.lean` | `nextPrimeNat`, `nextPrimeGapNat`, `pulse_survivor_iff_prime` and stage selectors | Add complete-prefix state/least-prime streaming adapter; preserve original recurrence |
| `PEX1`–`PEX8` in `compute/` | `encode6`, `eDepth`, `eMax`, `es_native_exponent_eq_visibleDepth` | Expose finite contributor iterator / certified ledger equality; retain six fields and arbitrary-base ability |
| `Step173_...PrimeEXQuotientTower...lean` | `pexCubeTower`, depth, square/cube, 4-way obstruction partition | Retain proof-spine tower; provide Compute-side equivalence; rectify misleading species name by adapter |
| `MURHPCOMCBridge.lean` | `omcOffset`, `omcComplement` | Add oriented `OMCSourceProfile` and exact finite raw-owner set |
| `MURHPCFirstOwnership.lean` | `firstObstruction`, `ownerLayer`, owner-layer partition | Prove OMC unique-LPF-owner compatibility under explicit policy/stage carrier |
| `UnitModularComplementaryOwnerCofactor.lean`, `UnitModularJointOwnerCofactor.lean` | Owner/cofactor correspondence, paired owner equality | Attach both endpoint PrimeEX depth profiles to the same pair certificate |
| `Step160_ProperLPFChannels...lean` | `properLPFUpper`, `properLPFLower`, bilateral exact ledger | Transport typed OMC owner sets to physical proper-strike fibers; retain union/overlap budget |
| `Step170_...Squareorial...lean` | Squareorial locks, SQA window theorem | Reuse locks as optional masks; preserve actual narrow interval hypothesis |
| `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean` | QR reciprocity, MUR carries, absorber ranks and Step160/165/166 welds | Connect to pulse/Omega/PrimeEX certified views; canonicalize shell/core witnesses |
| `compute/FiveUPComputeLibrary.lean` | Root Compute import surface includes PEX1–PEX8 and OMC bridge | Export new wrappers and acceptance theorems through existing root; avoid import cycles |

**Dependency constraint:** The pure ES_Zeros proof spine must not import the full Compute root. Place shared mathematical definitions in existing proof-spine owner modules, then transport to Compute; any Step173 ↔ PEX1–PEX8 equivalence can live in a downstream Compute bridge that imports both, never in a cycle.

---

## 9. Exact acceptance fixtures

### 9.1 Arithmetic factor/profile cases

| `n` | Exact prime depths | `ω` | `Ω` | LPF | Square-depth concern |
|---:|---|---:|---:|---:|---|
| 0 | special zero | 0 | 0 | — | `eDepth` unavailable; no unrestricted zero-power incidence |
| 1 | empty ledger | 0 | 0 | — | unit row, `0! = 1` |
| 13 | `(13,1)` | 1 | 1 | 13 | prime self birth; no proper OMC owner |
| 36 | `(2,2),(3,2)` | 2 | 4 | 2 | both prime-square depths retained |
| 72 | `(2,3),(3,2)` | 2 | 5 | 2 | LPF duration three; additional 3² shell |
| 75 | `(3,1),(5,2)` | 2 | 3 | 3 | LPF depth one **yet not squarefree** |
| 77 | `(7,1),(11,1)` | 2 | 2 | 7 | only `7` is a local-square OMC obstruction |
| 81 | `(3,4)` | 1 | 4 | 3 | one OMC owner; four PrimeEX depth layers |
| 899 | `(29,1),(31,1)` | 2 | 2 | 29 | reciprocal zero cells `(29,31,0)`,`(31,29,0)` |

### 9.2 OMC frame cases

For `E=100`, `M=50`:

| Source `s` | Complement `c` | `OMCRaw` | `OMCDepth` | Owner | OMC status |
|---:|---:|---|---:|---|---|
| 19 | 81 | `{3}` | 1 | 3 | blocked; `eDepth(81,3)=4` |
| 23 | 77 | `{7}` | 1 | 7 | blocked; `eDepth(77,7)=1`, `eDepth(77,11)=1` |
| 31 | 69=`3·23` | `{3}` | 1 | 3 | blocked; separate contributor 23 |
| 47 | 53 | `∅` | 0 | none | prime complement; unblocked |

For `E=100`, `p=5`, target `eDepth(E,p)=2`; mirrored strike residues coincide mod `5` and `25`, and separate mod `125`. Test the paired offset modulus and the physical-window clipping separately.

### 9.3 Regression and benchmark gates

- Full-domain `0..100,000` comparison of `(omega5UPPulse, bigOmega5UPPulse)` to the legacy functions, plus `0,1`, primes, prime powers, mixed source primes and two-prime semiprimes.
- Prime Pulse prefix: verify sortedness, primality, full prefix completeness, least-next-prime minimality, and each `p²` onset. Test sequences `2,3,5,7,11,13,17,...` without preloading the future prime.
- PrimeEX: verify six-field reconstruction, `Option` boundary behavior, `eQ ≠ eDepth`, Step173 first-three-coordinate agreement, prime-depth and composite-base depth.
- OMC: compare full `O_E(s)` to projection from the complement PrimeEX ledger on small and randomized targets; compare blocked status and unique LPF owner; measure raw-strike overlap vs once-owned blocked population.
- MUR: compare target and endpoint prime-power masks, arbitrary target residues, G4 generalized borrow, class collisions when `p^j|E`, and physical offset/domain corrections.
- Compute: compare same-machine profiling against old `nativeSpeciesStats`, segmented source counts, native API v0.4.3 7-window baseline, and Prime Pulse provider overhead. Capture execution time, peak RSS, generated primes, modular operations, and per-source cache hits. C/C++ SIMD/OpenMP results require deterministic Lean certificate validation.
- Build and audit both `FiberSpaceESRHLibrary` and `FiveUPComputeLibrary`; run `#print axioms` for new bridge theorems and the accepted scanner for forbidden proof constructs; pin source hashes and output proofs.

**Reference benchmarks remain historical**, including the v15 G4 aligned-modulus 2.11× component speedup and W420 folded slowdown. These do not constitute a measured Omega 2.0 end-to-end speedup.

---

## 10. Exact implementation order (no additional certification-only layer)

1. **Confirm ownership and public theorems:** reconcile existing source names; freeze `omega5UP`, `bigOmega5UP`, PEX1–PEX8 and OMC semantics; record hashes and import graph.
2. **Pulse frontier:** implement a cached certified prefix with no next-prime argument, show it is complete, and connect square-onset horizon; reuse existing Prime Pulse mathematics.
3. **PrimeEX extraction:** implement one descending-quotient ledger with full reconstruction and exact-depth evidence; preserve the ability to access all six fields for arbitrary moduli.
4. **Omega equality:** prove both fast counters and exponent excess equal the legacy definitions for every natural; preserve original API and consumers.
5. **Direct OMC bridge:** derive proper owner set `p²≤c` from the *same* PrimeEX rows, prove blocked⇔composite and disjoint LPF owner partition over the **strict source** universe.
6. **Mirrored power-depth bridge:** add B04/B05/B06 carry, valuation, and `p^j|E` collision interfaces; attach paired endpoint source/complement profiles.
7. **Physical transport:** bridge OMC source-only profiles through existing MURHPC/Step160 first-owner carrier maps, with parity, stage, diagonal, orientation and overlap corrections proved.
8. **Species/absorber projections:** reuse Step170/173 and R(S²)(C³), indexed P-k/SQ-j/C-l; repair LPF-one rail nomenclature and prove global squarefreeness test.
9. **Window engine and acceptance:** add segmented prefix reuse, run precise corpus equivalence and all kernel/axiom checks, then document speed and memory improvements separately.

**Definition of completion:** A kernel-compiling native function backed by an exact pulse-generated prime prefix, a reconstructible PrimeEX factor ledger, full equivalence to both Omega counters, correct OMC raw/unique-owner output on the proper source carrier, MUR transport proofs under explicit hypotheses, and reproducible benchmark receipts. No upstream source files are modified by this specification alone.

---

## 11. Primary sources (source-derived vs proposed design)

**Direct source/code inspected:**

- `Working/NewKernel/ES_Zeros` Nov 5 `ES_Zeros_Nov5_Step160_173_Complete_Bundle.tar.gz`: Steps 160, 165, 166, 170, 173; `compute/FiveUPComputeLibrary.lean`, `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean`.
- `ArithmeticPulsePrimeSquareGenerator.lean`: `bPulse`, `survivorIndicator`, `nextPrimeNat`, certified survivor bridges.
- `PEX1_PrimeEXCoordinate.lean`, `PEX4_PrimeEXDepthBridge.lean`, `PEX6_PrimeEXSpeciesBridge.lean`, `PEX8_PrimeEXDepthCertified.lean`.
- `MURHPCOMCBridge.lean`, `MURHPCFirstOwnership.lean`, `UnitModularComplementaryOwnerCofactor.lean`, `UnitModularJointOwnerCofactor.lean`.

**Project research documentation:**

- [5UP/5iBER Research Architecture v3 — Coset / OMC, September 21](https://drive.google.com/file/d/1hc-nQZgZWIImKHmq_qrd18DUaxjJ8fEz/view) — expansion of OMC acronym, exact local-square owner definition, source/physical distinctions.
- [Signature-First PrimeEX, Exact Species, Owner and OMC Handoff, October 17](https://drive.google.com/file/d/10un0uS9F2rbVA4rHXtWIdPO_tVzocWmJ/view) — six fields, contributor ledger, source-complement relations.
- [PrimeEX / Species / Reciprocity / OMC Bridges, October 18](https://drive.google.com/file/d/1WKvNnk3pj5QbpK5zGZa5PgigTupbJuIw/view) — B01 and B04–B06, owner-persistence and mirrored depth.
- [Full Modular OMC Ordered Cosets, October 23](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view) — historical defect versus prime-source OMC, strict source ledger, typed physical transport.
- [Native API v0.4.4 Zero-Fiber Omega Engineering, October 9](https://drive.google.com/file/d/1NIsxWEq0Vf5ACehZNrmvakWPtSYv8Pd5/view) — native semantics, bottleneck, previous performance comparator; its v0.4.4 release remained a proposal.
- [Native Omega Design Specification 1.0](5UP_Native_Omega_BigOmega_Lean_DesignSpec_2026-11-05_v1.md) — prior single-ledger numeric and absorber design, extended here with direct PrimeEX / OMC / Prime Pulse integration.

**Evidence boundary:** Existing named theorems above have been read at source level or reported from source-specific prior reviews. All v2.0 theorem labels, inter-module API shapes, and performance improvements are proposed acceptance work, awaiting local compilation, kernel axiom auditing, and benchmark verification.
