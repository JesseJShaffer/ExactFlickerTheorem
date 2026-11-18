---
title: "5UP / 5iBER — Track A Geometric Sets, Dual-Outcome Countercase, and Inversion: Revised Lean & Python Path"
date: "2026-10-12"
project: "5UP / MUR / FiberSpace / 5iBER"
document_type: "Versioned Lean formalization path and proposed empirical Python research plan"
revision_of: "5UP_Geometric_Coset_Inversion_TrackA_A6_Research_Lean_Path_2026-10-11.md"
current_kernel_read_only: "FiberSpace-Oct11_A6_v58"
status: "Planning and exact mathematical specification; no new Lean compilation or Python experiment performed"
---

# Track A — Construct the Geometric Sets First
## A neutral, two-outcome formalization of the Goldbach witness and counterexample spaces

**Governing decision (October 12):** The immediate objective is to **construct exact sets**, whether or not they are inhabited. The positive target is the Goldbach witness set; the negative target is the set of targets whose witness set is empty, together with complete, verifiable countercase-cover certificates. Either an unconditional proof that the negative set is empty **or one rigorously verified member of it** would resolve the corresponding conjecture. Until one is established, neither outcome is assumed. The research is designed to learn the actual structure, including unexpected counterexamples to intermediate claims.

**Scope:** Revise the accepted Track A development *path* and specify proposed Lean theorems and empirical Python tests. This is documentation, **not** a Lean patch, new API, actual Python test run, integration, or permission to alter the kernel. Supersedes the *proposed* stage order in the October 11 plan, but does not replace accepted A1–A6 proofs. Keep the last checkpoint as an immutable predecessor.

## 1. Research objective: exact sets without a presupposed answer

Fix an even target `E=2M`, `M≥3`. The ordinary Goldbach conjecture concerns the existence of prime endpoints on a constant-sum physical shell. We construct the shell without a prime predicate; then construct the witness subset and the blocked complement **as sets**, and separately construct the set of targets with no witnesses.

The positive and counterexample directions have symmetric logical status:

- `W(M) ≠ ∅`: obtain an explicit `R`, two prime endpoints `L=M−R`, `U=M+R`, and a Goldbach witness for `2M`.
- `W(M) = ∅`: every admissible physical `R` has at least one *proper* endpoint-divisor owner. This is a complete local countercase cover, which must be verified on exactly the same shell.
- `Z = {M≥3 : W(M)=∅}`: a **global set of counterexample midpoints**, not a claim that its members exist. `Z.Nonempty` gives a counterexample target `E=2M`; `Z=∅` expresses the conjecture over the declared domain.

**Terminology lock:** `Z` above is the **counterexample-target zero set**, distinct from `ZeroFiber(p)={x:p∣x}`, the zero-phase shadow of an individual prime. The user's phrase “counter-proof-zero-set” is retained as an informal alias for the target set and/or its complete-cover certificates; the mathematical objects are given separate names to eliminate ambiguity. A *counterexample* must have no Goldbach pair across the **entire** declared physical domain, not just a selected Wave block.

## 2. Exact physical carrier and invariants

Use existing `FiveUP.midpointParitySpace M` and its proved cardinality/membership API. Equivalently, at `M≥3`:

\[
\mathcal R_M=\{R\in\mathbb N:0\le R\le M-3,\ R\bmod2\ne M\bmod2\}.
\]

For each `R∈𝓡_M`, define

\[
L_M(R)=M-R,\quad U_M(R)=M+R,\quad C_M(R)=L_M(R)U_M(R)=M^2-R^2.
\]

Then `L+U=2M`, `3≤L≤M≤U≤2M−3`, both endpoints odd, and

\[
|\mathcal R_M|=\left\lfloor\frac{M-1}{2}\right\rfloor,
\qquad 6M-9\le C_M(R)\le M^2.
\]

The product coordinate is a **quadratic conic**, not a genus-one elliptic curve. For `x=L`, `f_E(x)=Ex−x²`; its constant second derivative and integer second difference are `−2`. This is an invariant *quadratic coefficient/second difference*, not constant Euclidean curvature. The vertex product grows quadratically as `M²`, not exponentially.

### Two distinct inversions

**Arithmetic inverse placement** is already exact. A proposed product `C` is physically realized iff there exists `R∈𝓡_M` with `C=M²−R²`. This demands that `M²−C` be a nonnegative perfect square with a valid parity/range root. For nonnegative physical radii, `R↦C` is injective. Endpoint products that pass an ES size test but fail this square-and-placement test do **not** occupy the curve.

**Geometric sphere inversion** is a separate exploratory operation in `ℝ⁴`: `I(v)=v/‖v‖²`, away from the origin. It exchanges the inside/outside of the unit `S³` and fixes all points on `S³`. It is not automatically a map of integer/coset configurations or an arithmetic existence theorem.

## 3. First-class sets — the formal construction target

For `M≥3`, define the following finite sets on the **same** `𝓡_M`:

\[
\begin{aligned}
W_M &= \{R\in\mathcal R_M:\operatorname{Prime}(L_M(R))\land\operatorname{Prime}(U_M(R))\},\\
B_M &= \{R\in\mathcal R_M:\operatorname{Composite}(L_M(R))\lor\operatorname{Composite}(U_M(R))\},\\
P_M &= \{C_M(R):R\in W_M\}\quad\text{(physically placed witness products)},\\
Z &= \{M\in\mathbb N: M\ge3\land W_M=\varnothing\}.
\end{aligned}
\]

**Exact unconditional local partition (for `M≥3`):**

\[
\mathcal R_M=W_M\sqcup B_M,
\qquad |\mathcal R_M|=|W_M|+|B_M|.
\]

This identity explicitly allows `W_M` to be empty. The product map is injective on `𝓡_M`, hence gives a bijection from `W_M` to `P_M`; `Ω(C_M(R))=2` iff both endpoints are prime, because `L,U>1`. The **product's** semiprimality (Role A) is distinct from a **semiprime endpoint** (Role B).

The globally quantified dual-outcome propositions are:

\[
Z=\varnothing\iff \forall M\ge3,\ W_M\ne\varnothing,
\qquad Z\ne\varnothing\iff \exists M\ge3,\ W_M=\varnothing.
\]

These are equivalences of specified sets and propositions, **not** theorems claiming which outcome holds.

### Proper Zero Fiber ownership

For a prime `p`, a proper lower/upper hit at `R` is

\[
\begin{aligned}
\operatorname{ProperLower}(M,R,p)&:\Longleftrightarrow \operatorname{Prime}(p)\land p<L_M(R)\land p\mid L_M(R),\\
\operatorname{ProperUpper}(M,R,p)&:\Longleftrightarrow \operatorname{Prime}(p)\land p<U_M(R)\land p\mid U_M(R).
\end{aligned}
\]

Let `O_M(R)` be the finite set of primes with a proper hit on either endpoint, and set `b_M(R)=|O_M(R)|`. With a complete prime horizon through `⌊√(2M)⌋`, every composite endpoint has such a proper divisor, and

\[
R\in W_M\iff O_M(R)=\varnothing\iff b_M(R)=0,
\quad R\in B_M\iff b_M(R)>0.
\]

The endpoint-equality rescue is mandatory: at `E=10`, `(L,U)=(3,7)` is a PP witness although `3∣21`. Raw product zero residues are **not** identical to proper composite owners. `b` counts distinct proper owner primes, not exponent depth `Ω`, and is not the same as the canonical **single** first owner. Preserve all three types.

### Countercase-cover certificate set (may be empty)

A **complete cover assignment** at `M` assigns to **every** `R∈𝓡_M` a prime proper divisor, an endpoint side, and the requisite divisibility/properness proof. Define `CoverAssignments(M)` as the **set of such total assignments**. Equivalently, a canonical V58 first-owner function can provide the assignment on the blocked set, subject to its exact-domain adapter.

Prove the pair of implications, with all domain guards:

\[
\operatorname{CoverAssignments}(M)\ne\varnothing
\iff B_M=\mathcal R_M
\iff W_M=\varnothing.
\]

This turns a proposed negative proof into a checkable finite object. If a counterexample exists, `CoverAssignments(M)` contains a concrete certified total cover, not just a numerical zero. Conversely, showing `CoverAssignments(M)=∅` for a particular `M` supplies a positive witness. Do **not** assume the universal emptiness of either object.

## 4. Native arithmetic and geometry restrictions (same carrier; no replacement)

### 4.1 Goldbach Shears and quotient/residual rays

The exact raw modular phase shadows are

\[
p\mid L_M(R)\iff R\equiv M\pmod p,\qquad
p\mid U_M(R)\iff R\equiv -M\pmod p.
\]

A raw shadow becomes a proper obstruction only after the endpoint `p<x` test; retain the Shear quotient `x=pQ+ρ`, with `ρ=0`, and owner/cofactor/ES compatibility. For `L=a+tW`, the full reflected native equation is `E−a−tW=pQ+ρ`. The physical coset lift `(t,a)` is needed; repeating a residual does not preserve endpoint species. When `p∣M`, the two reflected phases collapse; handle diagonal and resonance explicitly.

`(ℤ/Wℤ,+)` is a group and its unit residues form a multiplicative group, but the **paired-safe residue subset** subject to both endpoints generally is not a subgroup or a single coset. Affine forbidden sets are cosets of `pℤ` in the integer coordinate, not automatically geometric hyperplanes in `ℝ⁴` without a specified embedding.

### 4.2 Cube cutoff = *availability* on its declared prefix-safe domain

If `E=2M < (y+1)^3`, and an endpoint `x<E` has no **proper** prime divisor `≤y`, then `Ω(x)≤2`: a composite with three prime factors, each `>y`, would exceed the cube threshold. A prime `x≤y` remains allowed by its equality exception. For the paired proper-prefix-safe subdomain, endpoint depths lie in `{1,2}`; its product depths therefore lie in `{2,3,4}`:

- `C₂`: PP product, `Ω(LU)=2`, including diagonal prime square;
- `C₃`: PS/SP, `Ω(LU)=3`;
- `C₄`: SS, `Ω(LU)=4`, retaining square/mixed exponent profiles.

The exact identity `|SafePhysical|=|C₂|+|C₃|+|C₄|` holds **on this restricted carrier**. It must **not** be asserted for all `𝓡_M` without demonstrating the extra class exclusions. Do not infer Goldbach from this classification alone.

### 4.3 ES/PrimeEX = bounds on *actual number classes*

Native `omega5UP`, `bigOmega5UP`, LPF/GPF, full exponent profiles, `PEX8` depth certificates, `TrackF_ES_MinimumProductBounds`, `TrackF_ES_RepeatedSignatureMinima`, physically clipped ES/BC owner slots and V58 canonical ownership constrain the **actual factor classes** that could occupy a particular physical pair. For any class with a proved minimum product greater than `M²`, its **physical product** cell is empty. Similarly an endpoint-class lower bound greater than that endpoint's physical ceiling excludes it. Signature-specific minima and quotient/GPF constraints may exclude further placements.

**Do not confuse:** (i) an actual finite number-class population, (ii) an ES upper *envelope* of possible class placements, (iii) a cube-available subset, (iv) the exact physical shell, and (v) observed PP winners. Class minimum bounds must be certified independently of whether a given target has a PP witness.

### 4.4 Intersection with exact placement

For a window/carrier `D⊆𝓡_M`, an exact feasible class set is built by intersecting actual condition predicates:

\[
\operatorname{PlacedClass}(M,D,s)
=\{R\in D:\operatorname{ESClass}(L_M(R),U_M(R))=s\}.
\]

For an *upper-envelope predicate* replace `=` with a proved necessary condition and prove `PlacedClass⊆EnvelopeClass`. If the predicate is merely a necessary filter, report it as a **superset**, never as the observed exact population. The inverse product route must include perfect-square, parity, actual reflected sum, both QR states, and proper owner exceptions. Construct the two routes and prove equality of their exact **sets of tuples** `(R,L,U,C)`, not merely equality of aggregated counts.

## 5. Four-dimensional inversion: two separately typed models

`S³={v∈ℝ⁴: ‖v‖=1}` is a three-dimensional hypersurface in four-dimensional Euclidean space. The usual inversion `I(v)=v/‖v‖²` fixes every vector on the sphere and exchanges the norm regions `<1` and `>1`; it does not guarantee that the image of the finite physical configuration set meets the sphere.

**Model X — exact classification embedding (constructible, not an independent proof):** choose a normalized direction `u_M(R)∈S³`, e.g. an injective rational stereographic encoding of `R` into an equatorial circle in `ℝ⁴`. Set

\[
\Phi_{\mathrm{cert}}(M,R)=(1+b_M(R))u_M(R).
\]

Then for each physical point, `‖Φ_cert‖=1+b_M(R)`, hence

\[
I(\Phi_{\mathrm{cert}}(M,R))=\Phi_{\mathrm{cert}}(M,R)
\iff b_M(R)=0\iff R\in W_M.
\]

This faithfully realizes the user's **boundary-fixed witness equivalence**, and sends obstructed states outside the unit sphere to inside under inversion. However, it uses the proper owner count in its definition: it is **an exact recoding/classifier**, not proof that any boundary-fixed point exists. Nor do inverse points of composite states necessarily belong to the original discrete image.

**Model Y — independently derived coset/phase embedding (research hypothesis):** specify an explicit four-coordinate map `Φ_phase(M,R,W)` from native `(Q,ρ)`, mirrored Goldbach Shears, supported prime-modular signatures and/or arithmetic product/radius coordinates **without consulting the already-computed PP membership or `b=0`**. Investigate whether a computable boundary equation is equivalent to actual PP ownership under complete proper-factor semantics. Record both false-positive and false-negative fixtures. A single global complex exponential sum takes values in `ℂ≈ℝ²`, not automatically `ℝ⁴`; a zero residual gives phase `exp(i0)=1`, not the zero vector. A phase-depth coordinate needs a separate name from native multiplicative `Ω`.

**Stop/go rule:** Model X may be Lean-formalized as an exact inversion theorem independently of any existence claim. Model Y should not be promoted to an existence strategy until a real **noncircular geometric restriction** is established and its discrete physical/image reconstruction proved. Continuous positive volume is not a substitute for a finite lattice point; no Selberg parity-barrier bypass is claimed here.

## 6. Dual-outcome Lean 4 development path (proposed; no source compiled)

**Rules:** Additive modules, isolated/staged proof candidates only; do not alter the active `FiberSpace-Oct11_A6_v58` kernel or prior accepted A1–A6 modules without separate permission. Reuse exact native namespaces and types after a read-only API/source-pin audit. No `sorry`, `admit`, user axioms, `decide` or `native_decide`; permitted proof-axiom reports remain `[propext, choice, Quot.sound]` where needed. Every stage has a theorem inventory, source hash, Lean host compilation and `#print axioms` gate. The labels below are **proposals**, not declarations already in the kernel.

| Gate | Proposed Lean module | Main objects and theorem statements | Dependency surface | Acceptance criterion |
|---|---|---|---|---|
| L0 | `TrackA_GeometricCarrierSets_v0_8_2` | `physicalRadii`, `endpointL/U`, `productAt`; radius/endpoint reconstruction, cardinality, quadratic/discrete second difference, product injectivity and bounds | `FiveUP.midpointParitySpace`, A3, original v0.5.1 | All physical tuples exact; no primality hypothesis |
| L1 | `TrackA_WitnessCounterSets_v0_8_2` | `witnessRadii`, `blockedRadii`, `counterMidpoints`, `witnessProducts`; disjoint partition, Role A iff native `Ω(product)=2`, positive/negative equivalences; no nonempty axiom | L0, existing Goldbach/native Ω APIs | Sets defined for all `M`, even if empty; finite fixtures match |
| L2 | `TrackA_ProperZeroFiberCover_v0_8_2` | `properHit`, `properOwnerPrimes`, `obstructionDepth`, `totalCoverAssignments`; first-owner V58 adaptation; `W=∅ ↔ totalCover.Nonempty`, source-equality rescue | L1, V58, Zero Fiber, A4 | Both directions exact on full shell; no PIE needed |
| L3 | `TrackA_ActualSpeciesPlacement_v0_8_2` | class predicates on *actual* `(L,U,C)`; cube-safe restricted 2/3/4 partition; exact native exponent profiles and certified ES minima; bound-driven empty-cell lemmas | L0–L2, A2/A5, Track F ES, PEX8, BC | No class bound silently promoted to global universal |
| L4 | `TrackA_InversePlacedClassEquiv_v0_8_2` | product/radius-square placement predicate, exact tuple bijection and intersection commutation; full coset `(j,a)` and Goldbach Shear quotient mapping | L0–L3, A3/A4, native Wave/Shear | Point-by-point set equality, not just cardinalities |
| L5 | `TrackA_CounterCoverGeometry_v0_8_2` | `CounterConfiguration` as a **finite set of complete compatible assignments**; totality iff counterexample, feasibility certification, optional non-surjectivity/contradiction theorem with explicit premise | L1–L4, V58, A6 signed ledger | Construct the countercase set **without** assuming emptiness or a positive witness |
| LX | `TrackA_SphereInversionClassification_v0_1_0` | `unitDirection`, `certEmbedding`, `sphereInverse`, image-relative fixed-point iff `witnessRadii`; optional phase-only hypothesis separately | L1–L2, mathlib ℝ⁴, native modular signatures | Exact classification only; optional noncircular boundary theorem is a separate research gate |

### Precise theorem-signature sketch (not syntactically validated against the kernel)

```lean
-- Definitions are finite and meaningful independently of set occupancy.
noncomputable def witnessRadii (M : ℕ) : Finset ℕ :=
  (FiveUP.midpointParitySpace M).filter
    (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))

def counterMidpoints : Set ℕ :=
  {M | 3 ≤ M ∧ (witnessRadii M).card = 0}

-- Schematic targets: all require precise namespace and hypotheses.
-- witnessRadii M ∪ blockedRadii M = physicalRadii M
-- Disjoint (witnessRadii M) (blockedRadii M)
-- R ∈ witnessRadii M ↔ bigOmega5UP ((M-R)*(M+R)) = 2
-- witnessRadii M = ∅ ↔ (totalCoverAssignments M).Nonempty
-- M ∈ counterMidpoints ↔ 3 ≤ M ∧ witnessRadii M = ∅
-- counterMidpoints = ∅ ↔ ∀ M, 3 ≤ M → (witnessRadii M).Nonempty
-- counterMidpoints.Nonempty ↔ ∃ M, 3 ≤ M ∧ (witnessRadii M).card = 0
-- [optional] I (certEmbedding M R) = certEmbedding M R ↔ R ∈ witnessRadii M
```

**Note on Lean implementation:** `counterMidpoints : Set ℕ` is infinite in definition but does not demand any infinite enumeration; each `witnessRadii M` is finite. `totalCoverAssignments M` can be a dependent finite function/structure (e.g. assign an `OwnerCertificate` to each `R∈𝓡_M`), so its nonemptiness means an actual witness-bearing certificate exists in the **negative** direction. If we merely defined the set as an abstract `Set` with an unspecified compatibility predicate, later proofs must still identify exactly which arithmetic certificates inhabit it. Preserve the canonical V58 owner policy where it maps to this same full physical carrier.

### Dual success contracts

**Positive result at a target:** exhibit `R∈witnessRadii M` with certified primality of both endpoints. A *universal* positive result requires every `M≥3`.

**Negative result at a target:** exhibit a particular `M≥3` with `witnessRadii M = ∅`, plus a complete finite cover certificate or independent exhaustive verified proof across all physical `R`. One valid `M` is enough to refute the universal conjecture. **A failed proposed bound, a fully blocked subwindow, or an empty approximate envelope does not qualify.**

## 7. Recommended Python empirical testing (proposal only — not executed)

The empirical program should falsify incorrect **set definitions, inverse mappings, signature filters and countercase constructions** before attempting universal bounds. It should never be reported as a proof of universal Goldbach or of 4D existence. Compare exact members, not only totals.

| Test | What to enumerate / independently verify | Expected invariant / acceptance | Priority |
|---|---|---|---|
| P0 — Physical carrier oracle | Build `(M,R,L,U,C)` directly for all even `E=6..2000`; separately generate odd `L=3..M` and compare sorted tuples | Exact bijection, `|𝓡_M|=(M−1)//2`, bounds, diagonal parity, second differences | First |
| P1 — Bidirectional primality and proper owner | Two independent prime/composite routines (sieve and trial division), direct `Nat`-like proper divisor test, canonical first owner, `b_M(R)` | `W⊔B=𝓡`, `b=0 ↔ PP`, equality rescues, owner fiber uniqueness | First |
| P2 — Inverse placement | For every physical `C`, reconstruct `R` by integer `isqrt(M²−C)`; include nonphysical `C` from numerical product envelope | Pointwise equality of tuple sets; reject nonsquare/parity/out-of-range candidates | First |
| P3 — Native species and cube/ES intersection | Factor both endpoints independently, tabulate `ω`, `Ω`, exact exponent profiles, LPF/GPF, endpoint and product minima, cube-safe labels | Actual class partitions exact, excluded species truly empty; measure envelope slack separately | Next |
| P4 — Wave/Shear/Zero Fiber | Compare native quotient/residual pair and modular `R≡±M`, source equality, resonance `p|M`, diagonal, complete owner-fiber projection | Every raw/proper distinction and source-to-ray map reconciles exactly | Next |
| P5 — Positive and counterexample dual certificates | Materialize `witnessRadii`, `counterTarget` Boolean, all proper-hit cover assignments (or canonical function); on no-witness case emit complete machine-checkable owner listing | Both-direction equivalence for every tested `M`; any apparent counterexample independently rerun with a distinct implementation | Next |
| P6 — Sphere inversion, two modes | First certificate-encoded `Φ_cert`, then candidate independent `Φ_phase`; test `‖Φ‖`, involution, inside/outside swap, boundary-vs-PP confusion matrix, discrete-image preservation | Model X exact classifier; Model Y reports **all** false positives/negatives and its construction inputs | Exploratory |
| P7 — Adversarial scaling and phase transitions | Sample aligned `E mod 30/210/2310`, primorial boundaries, `p²`/`p³` near activation, midpoint `R=0`, `p|M`, ES minima near `M²`, V58 ownership and A4 signed changes | Frozen reproducible fixture set; minimal counterexample for any failed conjectured lemma | Conditional |

### Mandatory fixtures and falsification cases

- `E=6`: the prime-square diagonal `(3,3)` is a witness (`R=0`, `C=9`).
- `E=10`: both `(3,7)` and `(5,5)` are witnesses; raw divisibility by an endpoint itself must **not** count as composite blockage.
- `E=16`: `(7,9)` is fully blocked in one Wave segment while `(5,11)` and `(3,13)` are witnessed elsewhere; do not assert every block contains a witness.
- `E=18`: midpoint `(9,9)` is an SS nonwitness; other radii include PP; the diagonal is **not automatically** a witness.
- `E=100`: known Role A products `(3·97, 11·89, 17·83)` must map back to distinct physical radii. The product `3·97` has a raw phase zero at 3 but remains a PP witness.
- `E=92`: the pair `(15,77)` is an SS physical pair with `Ω(15·77)=4`; cube class projection applies only after actual prefix-safety checks.
- High boundary targets from historical Step 17–18 (`E=761378`, `808942`) may be used **after** small-gate success for shared factors, H4 and square resonance; do not imply those older runs have been reproduced here.

### Measurements / evidence record

For each `M`, record `E`, frame `W`, cutoff `y`, exact `𝓡` tuples, physical product, source/upper QR states, actual endpoint species and exponent profiles, raw versus proper zero hits, unique canonical owner, `b`, both construction-order membership flags, `W/B` classification, and (when tested) four-coordinate embedding/norm/inversion status. Count a **counterexample candidate** only if the entire physical set is exhausted; emit the candidate plus all owner certificates and a second independent verification receipt. Use stable integer algorithms (`math.isqrt`, exact modular arithmetic, complete factorization within the declared finite bound); no stochastic primality verdict for certification.

**Resource / reproducibility guidance:** Keep within the established local policy of at most 6 CPU cores and 12 GB aggregate RAM; stream/generate rows rather than retain enormous product sets in memory, checkpoint hashes, freeze cutoff selection **before** evaluating target outcomes, and preserve both failure cases and passes. Suggested first exhaustive domain `E=6..2000` follows the Track A seed; expansion to `E≤100000`, larger stratified controls, and native API cross-checks are separate optional experiments subject to approval. No script, test execution or new API endpoint is included in this checkpoint.

### Research decision gates

1. **P0–P2 accepted:** true physical set and both inverse constructions coincide exactly, independent of prime witness counts.
2. **P1/P3/P4 accepted:** proper owner and native species filters agree with independent arithmetic while keeping over-envelopes distinct from actual classes.
3. **P5 accepted:** positive and negative certificate logic is pointwise correct and no partial-window emptiness is treated as a universal target counterexample.
4. **P6 assessed:** retain sphere inversion as a useful new theorem **only if** Model Y adds nontrivial phase/geometric constraints; Model X alone is an exact recoding.
5. **Lean candidate promotion:** stage only named, unconditionally true set equivalences first; any uniform noncoverage statement or explicit counterexample is advanced only with a separate complete certificate and audited proof.

## 8. Integration with accepted A1–A6 and v58 work

| Existing stage | Reported acceptance/status | Use without inferring unproved existence |
|---|---|---|
| A1 `v0.7.0` | Staged host compile and axiom audit PASS | Primorial raw residues, exact generator counts, first owner partition |
| A2 `v0.7.1` | Staged host compile and axiom audit PASS | Native species / GPF / size-bound population bridges |
| A3 `v0.7.2` | Staged host compile and axiom audit PASS | Physically clipped paired Wave frames, radius mapping |
| A4 `v0.7.3` | Staged host compile and axiom audit PASS (42 reports) | Proper first-owner, signed Flicker, conservation |
| A5 `v0.7.4` ProofFix1 | Staged host compile and axiom audit PASS (22 reports) | ES/PrimeEX physical-window certificates; conditional strictness |
| A6 `v0.8.0` | Staged host compile and axiom audit PASS (12 reports) | Aggregated owner/witness identities, conditional gap |
| A6 clipped `v0.8.1` | Staged host compile and axiom audit PASS (8 reports) | Tighter clipped upper envelope, still non-strict in many windows |
| V58 kernel `FiberSpace-Oct11_A6_v58` | Native source reviewed read-only; latest host build not rerun here | Proper physical strike projection, canonical disjoint owner fibers |
| Track F / PEX8 / ES minimum bounds | Existing native source and earlier acceptance per dated checkpoints | Actual class signatures, depth, minima, reflected ES cells |

The accepted A6 v0.8.0/v0.8.1 **conditional bridge is preserved as one possible application**, not a prerequisite for constructing `W_M`, `B_M`, `Z`, or `CoverAssignments(M)`. In particular, a complete-period density, finite Goldbach census, or positive volume inside a 4D representation is never substituted for a theorem about a nonempty integer witness set.

## 9. Source registry and version discipline

1. [Predecessor LedgerLog geometric coset/inversion checkpoint (2026-10-11)](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view) and [idea register](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view).
2. User-supplied `5UP_TrackA_Lean_Path_Primorial_Flicker_Exact_Populations_2026-10-11(1).md`, `geometric_inversion_and_semiprime_witnesses (1)(1).md`, `5up_zero_fiber_research_and_lean_4_roadmap (1)(1).md`.
3. [FiberSpace-Oct11_A6_v58 kernel snapshot](https://drive.google.com/drive/folders/1KY9PhKR0x16i1RFFsIafI8sTtJi2wwJm).
4. [ForReview: Lighthouses, Rays and Shears](https://drive.google.com/file/d/18sOvsZ08tlql3FaPIKAPz6_8zjhUBYHT/view), [complete Shear–Wave map](https://drive.google.com/file/d/19jbgoHiPrOZR7kOxoeYk-i8QWjijpGNu/view), [MUR Zero Fiber checkpoint](https://drive.google.com/file/d/1MULM-z92h7bmjILzDKt-9qv4W_hmDUdx/view).
5. [LedgerLog ES actual-class minimum bounds](https://drive.google.com/file/d/1GdGrn-Pxt9O9tziv0OimFvdH-UDqV8qM/view), [Track F ES12C accepted integration](https://drive.google.com/file/d/1_cd7qftOxNtr-LYj4teHio68271145t8/view), [primorial-frame witness spectrum](https://drive.google.com/file/d/1rWHSE-cHA01anjjnsB7-I9WjlN4YdaNm/view).
6. [ForReview cube Lighthouse / H4 research](https://drive.google.com/file/d/1IO76sKBbKI7t_SR5tzn4XVbIB8fM4Ub5/view), including exact finite factor-box and coverage-reconstruction findings.

**Source status discipline:** `algebraically exact`, `host Lean staged PASS`, `native source present / not freshly compiled`, `finite empirical observation`, `proposed proof candidate`, and `open existence/counterexample question` are separate statuses. Proposed module names and signatures require exact source/API reconciliation before compiling.

## 10. Final implementation decision

**Build the finite sets before evaluating whether they are inhabited.** The first Lean deliverable is the exact `𝓡_M`, `W_M`, `B_M`, `Z`, `P_M`, `O_M(R)`, and `CoverAssignments(M)` interface and their reversible implications, with no presumed Goldbach result. The first Python deliverable (if separately approved) is a pointwise set-equivalence and proper-owner test suite with independent oracles, not an attempt to produce favorable positivity statistics. Follow with class/ES placement, inverse route, countercase occupancy and optional hypersphere inversion. A genuine witness or a genuine counterexample is accepted as evidence only with the full appropriate certificate.
