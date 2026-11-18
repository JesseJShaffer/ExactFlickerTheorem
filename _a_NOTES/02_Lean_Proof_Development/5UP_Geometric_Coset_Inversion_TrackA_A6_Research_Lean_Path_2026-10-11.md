# 5UP / MUR / 5iBER — Geometric Complement-Curve, Coset Inversion, and A6 Proof Paths

**Checkpoint date:** 2026-10-11 (America/Phoenix)  
**Record type:** Consolidated research thesis, existing-work inventory, proposed research path, and proposed Lean 4 development path  
**Source priority:** User's October 11 geometric clarification and three supplied MD documents; accepted Track A reports; native ES/PrimeEX, V58 and Zero Fiber interfaces; LedgerLog and ForReview references.  
**Current kernel reference (read-only):** `FiberSpace-Oct11_A6_v58`  
**Track A source status:** A1–A6 v0.8.0 and the A6 v0.8.1 clipped-capacity refinement have reported successful **staged** Lean compile/axiom audits; these do *not* establish a universal strict inequality or imply installation/merge.  
**Change authorization:** This checkpoint is documentation only. No Lean edits, API changes, installation, new experiment, or reclassification/moving of ForReview files is authorized by creating it.  
**Paired machine-readable record:** `5UP_Geometric_Coset_Inversion_TrackA_A6_Research_Lean_Path_2026-10-11.ideas.json`.

## 1. Research objective and user clarification

The project pursues an **exact geometric solution** rather than requiring every proof step to be an aggregate sieve-capacity estimate. First identify which integer points can physically occur on the fixed-sum complement curve. Then investigate three compatible routes:

1. **Physical-point-first filtering:** construct the actual admissible curve/lattice positions and filter non-solutions with native Wave, Shear, proper Zero Fiber and ES/PrimeEX number-class restrictions.
2. **Inversion-first filtering:** invert the curve's product/radius relationship (and, separately, investigate a true geometric inversion), use independently certified class/ray restrictions on the inverted coordinates, and reconstruct only physically valid integer pairs.
3. **Counter-case crowding / impossibility:** assume every candidate physical point is blocked; require each obstruction to possess a valid arithmetic first owner and a compatible Shear ray, coset phase, cofactor, exponent signature, and physical product coordinate; attempt to prove this complete arrangement cannot exist.

**Crucial October 11 distinction:** The cube cutoff bounds which configurations are **available** under its domain/cutoff hypotheses. Native ES/PrimeEX bounds constrain **actual arithmetic number classes**, factor profiles and cardinalities. They can be imposed **together** on the same physically placed curve points. A cube reduction to semiprime endpoint cases is not, alone, mathematical progress toward Goldbach; it may be a useful dimension reduction *if integrated* with actual ES restrictions and geometry. This document retracts the earlier unqualified description of the cube restriction as 'stronger' than the October 11 ES bounds.

### Hyperspheroid/coset inversion — user's exploratory hypothesis

Construct a modular coset state, potentially embedded in four-dimensional Euclidean geometry, such that the **valid Goldbach semiprime witness products** occupy a distinguished boundary (a 3-sphere / 3-dimensional hyperspheroid in a 4-dimensional ambient space). Apply a geometric inversion which swaps interior and exterior. The desired **fixed points within the admissible embedded discrete states** would be *exactly* the true prime–prime complement pairs; non-solutions would change under inversion. This is the user's **proposed equivalence to construct**, **not** a proved theorem, an existing embedding, or a claim about the natural fixed-target curve.

Use the correct two semiprime meanings:

- **Role A, witness semiprime product:** `C=L*U` at a *physical fixed-sum pair* `L+U=2M`, with `L,U>1` and `Ω(C)=2`; equivalently both endpoints are prime. Include the diagonal `L=U=M`, where `C=M²` is a prime square when `M` is prime.
- **Role B, composite semiprime endpoint:** one endpoint itself has `Ω=2`, for instance `L=ab` or `U=qr`. These are potential obstructions, **not** witness products. Never equate an arbitrary semiprime integer in a numerical product interval with a Role A constant-sum witness.

## 2. Exact geometric carrier (what is established algebraically)

For every even `E=2M≥6`, the physical odd-endpoint oriented domain is

```text
F(E) = { L : 3 ≤ L ≤ M, L odd }
U = E − L
R = M − L
C = L*U
```

The physical radii satisfy `0≤R≤M−3` with `R` opposite parity to `M`; the midpoint `R=0` is retained exactly when `M` is odd. We intentionally do not restrict the universe to lower-prime-source positions unless the theorem's predicate says so.

Exact identities:

\[
L=M-R,\quad U=M+R,\quad L+U=2M,
\]
\[
\boxed{C=LU=M^2-R^2},\qquad \boxed{E^2-(U-L)^2=4C}.
\]

The **physical product envelope** is `6M−9 ≤ C ≤ M²` (inclusive). At `L=3`, `C=3(E−3)` is a geometric extremal position, not necessarily a prime-pair witness. At the midpoint, `C=M²` is geometrically allowed only under its parity/range conditions, and is a witness only if `M` is prime.

The user has referred to an 'elliptic complement curve'. In ordinary algebraic-geometry terminology, the fixed-`M` relation `C=M²−R²` is a discrete set on a **parabola/conic**, not automatically an elliptic curve (genus one). A 4-dimensional hyperspheroid or 3-sphere is a **separate proposed embedding** and must not silently replace this exact quadratic physical carrier.

### Arithmetic inversion, which is already exact

Given an integer product candidate `C`, the putative radius must satisfy `R²=M²−C`; equivalently `E²−4C=(2R)²`. This is a **necessary discriminant-square and integer placement test**; it is sufficient for a physical pair only together with the parity, positivity, orientation and range guards. The map `R ↦ C=M²−R²` is injective on nonnegative physical radii and can be inverted there by the unique nonnegative square root when that root exists. This is distinct from a topological sphere inversion.

An ES-certified product interval `[C_lo,C_hi]` gives the reversed radius-square interval `M²−C_hi ≤ R² ≤ M²−C_lo` after clipping to `[6M−9,M²]`. Stronger class-specific factor/product exclusions delete impossible **positions** only after this inverse placement test; an interval's members do not automatically solve `L+U=E`.

## 3. Native modular cosets, Goldbach Shears, and rays

For primorial frame `W=P_n#`, a lower endpoint can be written `L=jW+a`, with full placement `(j,a)`, `0≤a<W`; the upper endpoint is `U=E−jW−a`. The residue `a` belongs to `ZMod W`, but the finite physically valid positions are a **subset of coset lifts**, generally **not a subgroup**. Quotient `j` cannot be discarded: actual primality, class limits, square/frontier activation and physical clipping vary between lifts even when residues repeat.

At any prime modulus `q`, the **Goldbach Shear** is the projection of endpoint zero fibers to two mirrored radius congruences:

\[
q\mid L \iff R\equiv M\pmod q,\qquad
q\mid U \iff R\equiv -M\pmod q.
\]

Their phase shadows coincide when `q|M` (for odd `q`). In the complete native QR representation `U=qQ_q(U)+r_q(U)`, the Wave residual **and** Shear quotient are retained. For a lower Wave channel `L=a+tW`, `E−a−tW=qQ+ρ`. At zero phase `ρ=0`, a proper divisor hit needs the matching actual endpoint and properness requirements; the quotient and ES/PrimeEX cofactor class restrict what can really occupy that ray. A translated ray `L_k=kW+a` preserves base-prime phases but not actual species/owner populations.

**Proper-hit exception:** raw `q|x` is not necessarily a composite hit when `x=q` is prime. For example `E=10`, `(L,U)=(3,7)` is a witness and `3` divides the product `21`. Any area/modular rule that rejects all products divisible by primes up to `sqrt(E)` **without endpoint-equality rescue** is false. Use `q|x ∧ q<x` for proper hits, or equivalent canonical first-owner semantics. The required full horizon for primality must be justified endpoint by endpoint; finite small-prime raw avoidance alone is not a proof of survival.

### Overlap removal already available

The V58 kernel adds exact raw-proper-strike projection to physically blocked rays, canonical owner fibers, a disjointness theorem, and `blocked_card = sum canonical owner-fiber card`; it is **not necessary to perform PIE** to remove duplicate incidence in that exact-owner accounting. Prior `LPFPriorOverlapLedger`, MUR first-owner and Zero Fiber layers supply related disjointifications. Retain multiplicity/depth as a *separate* invariant where an overlap credit or an impossibility argument requires it. First-owner disjointification alone is not an inequality forcing noncoverage.

## 4. How the cube and ES/PrimeEX restrictions intersect

### Cube cutoff: available physical configurations

For a stated cutoff `N` with `2M < (N+1)^3`, an endpoint `x ≤ 2M−3` **that survives all proper prime factors ≤N**, and is greater than `N`, cannot have three or more prime factors counted with multiplicity; otherwise each prime factor is at least `N+1` and `x ≥ (N+1)^3`. Thus `Ω(x)∈{1,2}` for such a safe endpoint; the paired safe state can project to `PP, PS, SP, SS` (and square-versus-mixed semiprimes must remain distinct). This is a conditional **availability restriction**, not a Goldbach existence theorem and not a blanket bound on the entire physical domain. Some valid prime endpoints `≤N` must be admitted separately via proper-hit/equality rules.

### ES/PrimeEX: actual number-class restrictions

The native `omega5UP`, `bigOmega5UP`, exact prime-support, exponent profiles, LPF/GPF, PEX8 depth certificates, and ES minimum-product bounds constrain which **specific number-class configurations** are arithmetically realizable. For any proposed physical product class with certified class minimum `B_class`, if `B_class>M²`, it cannot occur at any curve point for target `E`. For proposed endpoint class of `L` or `U`, compare its independently certified minimum to the actual endpoint's allowed interval, **not automatically to `M²`**. Apply stronger signature-aware minima before reducing to a coarse Ω-only rule. For odd physical endpoints the coarse product bound `3^Ω(C)≤C≤M²` also holds, but it is only a weak preliminary pruning rule.

Track F's Oct 10 **native full-exponent product-bound** plan explicitly distinguishes: (1) factor-profile product proof, (2) distinct-prime/primorial activation, (3) repeated-factor signature minima, (4) physical species-cell activation/clipping, and (5) bounded counts/capacity integration. Their historical implementation statuses should be checked individually in the Oct 11 snapshot, not inferred from the document's earlier schedule. Earlier accepted `TrackF_ES12C6` combines native demand and capacity with explicitly conditional Goldbach existence bridges. The eight native endpoint classes and 64 ordered pair classes in accepted ES12C are a complete classification tool, not an assertion that all those classes can occupy a particular physical window.

### Intersection, not substitution

A proposed obstructing point must satisfy **simultaneously**:

1. Actual fixed-sum physical placement `L+U=E`, with `C=M²−R²`, parity and range;
2. The correct primorial coset lift and exact Wave/Shear quotient and reflected residuals;
3. Physical availability conditions under the chosen cube/cutoff domain (or the full uncut species taxonomy);
4. Actual class/exponent/LPF/GPF minima and upper constraints from ES/PrimeEX;
5. A proper canonical blocking owner with valid endpoint quotient/cofactor; no self-prime false strike;
6. The appropriate first-owner and cross-endpoint uniqueness/overlap rules.

There is no presumed equality between raw phase capacity, independently realizable number-class count, actual blocked set, and Goldbach survivor count. A useful certificate proves that **the joint configuration is unrealizable** or that the canonical occupation map cannot saturate the physical points.

## 5. Exploratory S³/hyperspheroid inversion and what it would need to prove

**Proposed geometry, not a current theorem.** A 3-sphere `S³(a)={v∈ℝ⁴ : ||v||=a}` is the standard round boundary in 4-dimensional ambient Euclidean space; a positive-definite quadratic form defines a hyperspheroid/ellipsoid boundary. If `v≠0`, Euclidean sphere inversion `I_a(v)=a² v/||v||²` interchanges `||v||<a` and `||v||>a` and fixes **every point** of the sphere, with `I_a(I_a(v))=v`. A general ellipsoid can be treated by conjugating inversion through a known invertible linear normalization; the exact map must be specified.

The user proposes a **nontrivial coset-derived embedding** `Φ_(E,W): physicalPair(E) → ℝ⁴ \ {0}` such that, *within this admissible image*, `||Φ_(E,W)(R)||=a` exactly when the physical product `C(R)` is a Role A semiprime witness, `Ω(C(R))=2`, and equivalently `L,U` are prime. Then inversion fixes exactly those **embedded valid witnesses**; other embedded points move inside↔outside. This is the desired *boundary/fixed-point equivalence* to construct, not something implied by inversion alone. An arbitrary point on the entire sphere remains fixed, so the equivalence must explicitly quantify over `range Φ` rather than over all `ℝ⁴`.

**Noncircularity test:** `Φ` and `a` cannot be defined by already knowing which rows contain Goldbach witnesses (e.g. setting the radius by `if Prime L ∧ Prime U then a else ...`) if the construction is supposed to *prove their existence*. Proposed coordinates should be specified using existing independent native modular QR/coset, product, owner/exponent and Shear structure. If primality/Ω is used in an exact boundary characterization, the characterization may be useful for classification but is not automatically an independent existence proof. Inversion does not automatically preserve integers, modular coset lifts, finite physical intervals or their occupied cardinality. The proof must either establish a lattice-/coset-preserving map or explicitly intersect the inverse image with the discrete admissible set and prove a fixed point exists.

**Potential proof-facing obligations for this optional hypothesis:**

- `cosetPhysicalLift` is well-defined and reflects actual `W` quotient/remainder geometry, not just a periodic residue.
- `Φ` is explicitly constructed and well-defined; specify injectivity or account for multiplicity.
- Round sphere or ellipsoidal boundary equation has a noncircular arithmetic meaning on physical states.
- `Φ(R)` on boundary **iff** `Ω(C(R))=2` in the physical domain; give separate proof from the basic exact Goldbach product lemma and prevent circular definitions.
- `I∘I=id` away from the inversion center; interior/exterior swap; boundary fixed-point equivalence **relative to the image**.
- Transport back to actual `R,L,U,C` with parity, limits, whole-number roots and proper Zero Fiber equality exceptions.
- Existence/non-saturation: establish at least one image point on boundary via independent geometry/coset/ray obstruction argument; a fixed-point equivalence alone is not the sought existence proof.

**Decision rule:** If no natural and noncircular four-coordinate embedding yields stronger occupation constraints than the simpler 2-dimensional conic and native `(Q,r)` lattice, keep the 4D model as exploratory and prioritize exact finite geometry. Do not manufacture an embedding solely so the definition of 'on sphere' restates primality.

## 6. Three geometric proof routes, with concrete A6 proof obligations

### Route A — direct physical filtering

1. Enumerate/represent `physicalPoint(E)` exactly from the existing `midpointParitySpace`/A3–A4 clipped Wave rows; prove each point maps uniquely to a real `L,U,R,C` integer configuration.
2. Apply ES/PrimeEX minimum-product and exponent-class feasibility to eliminate impossible **arithmetic** placements, without filtering by already measured PP count.
3. Apply the proper Goldbach Shear zero-fiber ownership relation to delete truly composite endpoints once each, handling source equality and diagonal.
4. Seek a *nonempty surviving physical point* by explicit rank/prefix, injectivity failure of complete blocking, or geometric nonintersection—not solely by a complete-period residue count.

### Route B — inverted product/radius filtering

1. Start with certified attainable **number-class** product bands and minimum product fronts; intersect with `6M−9 ≤ C ≤ M²`.
2. Apply `M²−C = R²`, parity/range and exact phase/coset lift to reconstruct actually placeable integer points; use Shear quotient restrictions and endpoint reconstruction to eliminate spurious product values.
3. Independently compare the set obtained here with Route A using a bijective/restricted-set commuting diagram; do not assume a global ES theorem is automatically window-restricted.
4. Optionally add the new S³ inversion if it supplies an independent placement or boundary criterion.

### Route C — overfilled counter-case and contradiction

1. Assume no physical Role A witness for a given `E`; then every physical candidate point has a proper blocking owner (at least one composite endpoint).
2. Canonically assign an owner/side/signature/GPF and Shear quotient to each blocked point via V58/MUR first ownership; retain raw multiple incidences separately if they can yield structural credits.
3. Demand simultaneous satisfaction of cube availability, ES/PrimeEX class minima, lower/upper complement fixed sum, prime-source resonance, square/factor-frontier exceptions, coset phase and physical interval.
4. Attempt to contradict complete occupation via a structural impossibility: non-surjective owner-to-point mapping; a Hall-type finite injection obstruction with proved neighborhood deficit; incompatible ray/phase lifts; rigidity of inversion-fixed boundary points; or a signed advance/surplus certificate. These are **candidate strategies**, not current theorems.
5. If employing capacity, the meaningful bound is on **jointly realizable physical owners** under the same domain, not an unconstrained sum of nominal ES floor envelopes.

These routes may provide proofs of the same result but are not to be conflated. An exact identity `physical = blocked ⊔ witness`, or a counter-case cover equivalence, merely exposes the mathematical obligation; it does not discharge it.

## 7. Existing Track A and adjacent Lean progress — status lock

| Stage | Actual work/status | What it gives; what remains |
|---|---|---|
| A1 `v0.7.0` | User host staged compile/axiom audit PASS | Exact primorial generator, residue and first-owner populations; only complete raw periods are periodic. |
| A2 `v0.7.1` | User host staged compile/axiom audit PASS | Fixed-GPF species combinatorics, bounded-size species filters and native arithmetic adapters; finite block count is separately clipped. |
| A3 `v0.7.2` | User host staged compile/axiom audit PASS | Paired Wave phases, actual MUR physical clipping, proper source exceptions, radius association. |
| A4 `v0.7.3` | User host staged compile/axiom audit PASS; 42 reports | Proper first ownership, shared-support Flicker, actual witness-loss/recovery and signed conservation. |
| A5 `v0.7.4 ProofFix1` | User host staged compile/axiom audit PASS; 22 reports | Native ES physical-window radius/owner capacity and PEX endpoint depth; strict bound remains conditional. |
| A6 `v0.8.0` | User host staged compile/axiom audit PASS; 12 reports | Aggregate accounting and conditional strict-capacity gate; universally strict inequality **OPEN**. |
| A6 clipped `v0.8.1` | User host staged compile/axiom audit PASS; 8 reports | Physically clipped ES floor upper bound, still too loose in many finite examples; globally strict bound **OPEN**. |
| Track BC `V58` | Present in `FiberSpace-Oct11_A6_v58`; source reviewed read-only | Proper-strike physical ray projection and disjoint canonical owner fibers; no demonstrated universal saturation impossibility. |
| Track F ES12C and PrimeEX PEX8 | Earlier accepted native kernel interfaces, source reviewed | Full class profile, `Ω/ω`, factor minima, exact ES demand, reflected cells, phase/credit; preserve their domain hypotheses. |

**Counterexample to per-block strictness:** For `E=16`, `M=8`, width `W=6`, physical block 0 contains witnesses `(3,13),(5,11)` while physical block 1 contains `(7,9)`, which is fully blocked. A6 must permit empty-witness subblocks and use a covering family, inverse placement, or an overfull-occupation contradiction on the relevant full domain. `A6 v0.8.0` finite study: 400 target/frame cases, 13,726 physical row visits, 10,928 owners and 2,798 witnesses; all 400 tested had a witness but this is finite evidence only. `A6 v0.8.1` clipping improved some bounds but did not establish uniform strictness.

**Interpretation of earlier Track A plan:** Its final strictness criterion `ownerMass < prefixRows.card` is *one sufficient route* after same-domain alignment, **not a mandate to pursue only that route**. The plan itself recognized non-surjectivity, geometry of total coverage, and signed transfer as alternatives. New work should add a non-saturation/geometry branch, not rewrite or retroactively claim that A6's accepted conditional reduction proved Goldbach.

## 8. Proposed research path (read-only first; explicit gates)

### R0 — Freeze the exact domain and class-contract ledger

- Take a read-only inventory/hash of `FiberSpace-Oct11_A6_v58` interfaces, the A1–A6 staged manifests, and the native `TrackF_ES_MinimumProductBounds`, `TrackF_ES_RepeatedSignatureMinima`, PEX8 depth, `TrackBC_V58*`, `MURZeroFiber*`, and Wave/Shear API.
- Freeze `E,M,R,L,U,C,W,j,a`, physical odd/diagonal conditions, cutoffs `N`, endpoint/species classes, and Role A/Role B semantics. Write a precise mapping between full MUR pairs and ES prime-source subsets; reject invalid set equivalences instead of weakening them.
- Gate: each compared count or theorem refers to the **same** finite carrier or a proved injection/subset. No changes to kernel or API.

### R1 — Independent geometric occupancy catalog

- Build/derive exact radius-to-product and inverse product-to-physical-radius set maps, preserving prime-independent physical placement. Track complete coset lifts `(j,a)` and both endpoint QR signatures.
- Make *fixed, predeclared* ES factor-profile and product minimum filters; separate raw phase feasibility from actual arithmetic class occupancy. List classes impossible by `M²`, by endpoint interval, by factor frontiers, by square/discriminant failure, and by mirrored Shear compatibility.
- Gate: full finite accounting, no duplicate placements, no witness-labeled inputs to a claimed independent certificate. Use small adversarial cases (diagonal, `E=10`, `E=16`, resonant primes, square rails) for falsification.

### R2 — Cross-check two filter orders / inversion

- Compare `physical-points→ES-feasible→proper-owner` versus `ES-number-class→inverse-radius-square→physical placement→proper-owner`. Supply an explicit set equivalence or counterexample/required correction, not just totals.
- Use native Wave and Shear quotient maps, not an ad hoc replacement with CRT-averaged populations. Native full-period formulas may be regression checks only.
- Gate: same actual physical point identifiers and actual class labels under both orders; exact clipping/equality rescued.

### R3 — Counter-case compatibility and crowding

- Begin with the complete blocked-cover hypothesis and V58 disjoint owner ledger. Attach actual ES/PrimeEX class minima and quotient/GPF restrictions to every canonical owner fiber.
- Classify missing capacity as (a) phantom nonphysical ray, (b) impossible exponent/signature class, (c) invalid proper-strike / equality exception, (d) double incidence already collapsed, (e) incompatible mirrored Shear phase, (f) endpoint size/frontier, (g) actual feasible blocked placement.
- Test counter-case *feasibility of simultaneous assignments*, not merely size of an unconstrained envelope; consider deterministic impossibility certificates, finite matching and signed Flicker, with all assumptions explicit.
- Gate: an independently proved certificate that at least one physical point cannot be assigned a valid blocker (or an equivalent structural contradiction), not just positive finite Goldbach counts.

### R4 — Optional 4D coset/hyperspheroid inversion hypothesis

- First specify candidate four-component coordinate/state using native coset/QR, complementary product/radius, and certified factor profiles. Do not define a coordinate from the final survivor Boolean.
- Test proposed boundary equation against both false positives (composite endpoint on boundary) and false negatives (prime pair off boundary). Prove sphere/ellipsoid inversion statements separately from arithmetic identification.
- Check whether inverse points remain in the physical discrete coset image. The fixed-point characterization must be image-relative, not `all points on S³ are Goldbach`.
- Gate: either obtain a genuinely **noncircular** boundary equivalence and arithmetic gain, or label the model *exploratory/unproductive* and do not allow it to delay the exact conic/coset route.

### R5 — Promote only completed structure into Lean

- Only after R0–R3 identify exact mathematical statements, stage the narrow bridge modules below. No main-kernel installation unless separately authorized.
- Run finite adversarial oracles before host compilation; preserve JSON/MD theorem registry, dependency/source hashes, root-free isolated `lake env lean` staging, and `#print axioms` audit (`propext`, `choice`, `Quot.sound` permitted; no `sorry`, `sorryAx`, `admit`, additional axioms, `decide` or `native_decide` certificates).
- Gate: a genuinely quantified **strict non-saturation theorem** or geometric existence witness, not a conditionally rephrased Goldbach theorem.

## 9. Proposed Lean 4 path — candidate modules, *not* code currently implemented

All proposed modules are **additive staging candidates**; actual namespace paths and theorem signatures must be reconciled with the v58 source APIs in R0. Prefer native arithmetic and existing module imports.

| Order | Proposed module | Core definitions and theorem obligations | Depends on | Acceptance |
|---|---|---|---|---|
| L0 | `TrackA_GeometricCosetDomain_v0_8_2.lean` | `PhysicalComplementPoint`, `(R↔L↔U)`, `product=M²−R²`, `cosetLift (j,a)`, diagonal/equality exceptions, unique physical inverse discriminant | A3/A4, MUR midpoint, native Wave QR | domain and injectivity exact |
| L1 | `TrackA_ESClassPlacement_v0_8_2.lean` | native ES profile/PEX8 to endpoint/product minima, class emptiness above `M²`, endpoint-bound-specific pruning; universe-preserving species-to-placed-point adapter | A2/A5, ES bound layers, PEX8 | no actual position filtered incorrectly |
| L2 | `TrackA_GoldbachShearZeroFiberBridge_v0_8_2.lean` | proper `q|L/U`, `R≡±M(mod q)`, QR quotient conditions, `q=x` rescue, V58 canonical first owner on same physical carrier | A3/A4, V58, `MURZeroFiber*`, native Shear | exact image/fiber equality |
| L3 | `TrackA_InversePlacementEquiv_v0_8_2.lean` | commutation of filter-first and inverse-first exact sets after class/phase/physical clipping; sum-to-product inverse with square/parity guards | L0–L2 | equivalence or documented false candidate |
| L4 | `TrackA_CountercaseGeometricCrowding_v0_8_2.lean` | countercase ↔ complete properly owned cover, finite compatible assignment map, optional non-surjectivity/matching/phase-incompatibility certificate and Goldbach consequence | L0–L3, A6, V58 | **new noncircular strict/contradiction obligation** |
| LX | `TrackA_HyperspheroidInversionResearch_v0_1_0.lean` | optional `S³`/ellipsoid normalization and inversion; coset embedding; image-relative fixed-boundary iff Role A, discrete reconstruction | L0, L3; only after R4 gate | mathematical construction first; no unproved boundary axiom |

**Schematic mathematical theorem targets (not Lean-compiled statements):**

```text
(1) physical(R) ⟺ ∃! (L,U,C), L+U=E ∧ L≤U ∧ C=L*U ∧ C=M²−R² ∧ physicalGuards
(2) physicallyPlaced(E,C) ⟺ ∃ R physical, R²=M²−C
(3) properPrimeStrike(E,R,q,side) ⟺ a correctly guarded GoldbachShearZero(E,R,q,side)
(4) validOwnerCell(E,R,signature,q) → ESProfileFeasible(E,R,signature) ∧ ProperStrike(E,R,q)
(5) allBlocked(E) → existence of a total compatible owner assignment on all physical points
(6) ¬(existence of such a total compatible assignment) → ∃ physical R, Prime(L_R) ∧ Prime(U_R)
(7) [optional] Φ(R) fixed by inversion ⟺ R is a Role A witness, under noncircular Φ and image conditions
```

Statements (5)–(6) are **conditional reductions** until the independently impossible-assignment theorem is established. The actual missing Goldbach step is proving the premise `¬ total compatible assignment` uniformly or otherwise producing a witness. A sphere fixed-point equivalence by itself does not prove existence of a sphere point in the admissible image.

## 10. Source/provenance registry and epistemic labels

- **USER-PROPOSED / UNPROVED:** Coset/hyperspheroid embedding with only valid Goldbach semiprime products fixed under inversion; three-route geometric exploration; the new 'cube availability vs ES actual number class' interpretive priority. Source: October 11 user clarifications and supplied `geometric_inversion_and_semiprime_witnesses (1)(1).md`, `5up_zero_fiber_research_and_lean_4_roadmap (1)(1).md`.
- **ALGEBRAIC EXACT:** Fixed-target complement quadratic, `R²=M²−C`, native Goldbach Shear congruences, unique nonnegative physical inverse when it exists, proper-divisor equality exception. Sources: above supplied geometric document; `5UP_Lighthouses_Rays_Shears_Reference_2026-10-06.md`, `5UP_Shear_Wave_Complete_Modular_Map_Prime_Interference_2026-10-05.md`.
- **LEAN ACCEPTED STAGED (per user host logs):** A1–A6 and v0.8.1 exact bookkeeping/conditional gate, not uniform strictness. Source: accepted stage outputs in October 11 Track A discussions and roadmap; kernel reference `FiberSpace-Oct11_A6_v58`.
- **LEAN PRESENT IN KERNEL, INDEPENDENT RECOMPILE NOT RUN HERE:** V58 canonical blocked-owner/physical Wave–Shear/proper strike/AntiShield sources; native ES/PrimeEX and older Zero Fiber modules. Source: read-only snapshot folder and 2026-10-10 ES12C integration checkpoint.
- **FINITE OBSERVATION ONLY:** A6 checked targets and capacity counterexamples, earlier ES12C numeric margins/stratified tests, H4 finite Lighthouse reconstructions. None proves a universal Goldbach theorem.
- **OPEN:** Noncircular, universally valid geometric non-saturation / independent existence certificate, and any 4D boundary-is-exactly-Role-A inversion equivalence with an arithmetic existence consequence.

### Source links

1. Track A roadmap (user-uploaded) — `5UP_TrackA_Lean_Path_Primorial_Flicker_Exact_Populations_2026-10-11(1).md`.
2. Geometric inversion and semiprime witnesses (user-uploaded) — `geometric_inversion_and_semiprime_witnesses (1)(1).md`.
3. Zero Fiber research and Lean roadmap (user-uploaded) — `5up_zero_fiber_research_and_lean_4_roadmap (1)(1).md`.
4. [LedgerLog: Oct 10 native ES minimum bounds upgrades](https://drive.google.com/file/d/1GdGrn-Pxt9O9tziv0OimFvdH-UDqV8qM/view).
5. [LedgerLog: ES12C accepted final integration](https://drive.google.com/file/d/1_cd7qftOxNtr-LYj4teHio68271145t8/view).
6. [LedgerLog: Oct 11 primorial-frame semiprime witness spectrum](https://drive.google.com/file/d/1rWHSE-cHA01anjjnsB7-I9WjlN4YdaNm/view).
7. [LedgerLog: Oct 10 ES-constrained bidirectional witness plan](https://drive.google.com/file/d/1G-tHd-wim29E6iOHK-XG5Wg828Rwyz5q/view).
8. [ForReview: Lighthouse, Rays and Shears reference](https://drive.google.com/file/d/18sOvsZ08tlql3FaPIKAPz6_8zjhUBYHT/view).
9. [ForReview: Complete Shear–Wave Modular Map](https://drive.google.com/file/d/19jbgoHiPrOZR7kOxoeYk-i8QWjijpGNu/view).
10. [ForReview: MUR Zero Fiber Set checkpoint](https://drive.google.com/file/d/1MULM-z92h7bmjILzDKt-9qv4W_hmDUdx/view).
11. [ForReview: Step 17–18 cube Lighthouse / Bonferroni](https://drive.google.com/file/d/1IO76sKBbKI7t_SR5tzn4XVbIB8fM4Ub5/view).
12. [ForReview: Oct 4 integrated capacity/Lighthouse/Flicker/GPF plan](https://drive.google.com/file/d/1W-KY17ETrfdbjzlfq3QM9a2CsppBdNwE/view).
13. [ForReview: October 10 ES12C4 exact-set directions](https://drive.google.com/file/d/1x3S4h6nLPpRivxaYA7av74uFhfuOxQN8/view).
14. [Kernel snapshot folder: FiberSpace-Oct11_A6_v58](https://drive.google.com/drive/folders/1KY9PhKR0x16i1RFFsIafI8sTtJi2wwJm).

## 11. Decision and next handoff

**Decision:** Keep geometric placement as the organizing object. Treat cube bounds as availability restrictions, ES/PrimeEX as actual-class constraints, and Wave/Shear/Zero Fiber as physical incidence/quotient coordinates. Pursue direct filtering, inverse placement, and counter-case crowding in parallel **conceptually**; prioritize exact set equivalences and falsifiable arithmetic statements before any new Lean candidate. Treat 4D hyperspheroid inversion as an interesting but unconstructed, separately gated hypothesis. No direction is asserted to have proved Goldbach.

**Proposed first actionable step, pending separate approval:** a read-only R0 interface and domain audit pinned to the current v58 snapshot, followed by an R1 exact physical point/class placement comparison. Do not implement additional scripts, source files, or kernel modifications automatically on the strength of this checkpoint alone.
