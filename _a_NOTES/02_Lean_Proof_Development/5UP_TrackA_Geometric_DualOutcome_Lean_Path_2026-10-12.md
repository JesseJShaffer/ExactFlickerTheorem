---
title: "5UP / 5iBER — Track A Geometric Sets: Lean 4 Formalization Path"
date: "2026-10-12"
project: "5UP / MUR / FiberSpace / 5iBER"
document_type: "Lean formalization and theorem-obligation handoff"
status: "Revised staged Lean development plan; no new .lean source written, compiled, installed or merged"
companion: "5UP_TrackA_Geometric_Empirical_Research_Handoff_2026-10-12.md"
kernel_reference_read_only: "FiberSpace-Oct11_A6_v58"
---

# Track A — Lean 4 Path for Exact Geometric Sets and Dual Outcomes
## Construct first; establish equivalences; then investigate occupancy

**Development location:** Continue Lean design and implementation in the present ChatGPT conversation. A separate empirical Python effort uses the companion document. **No Lean patch or new research run is authorized by this planning file itself.** Keep accepted A1–A6 and the V58 kernel unchanged unless a later user instruction explicitly authorizes installation, import-graph edits, API changes or a merge.

## 0. Governing mathematical objective and status discipline

The first theorem target is **the exact set**, *not a proof it is inhabited*. The positive target is the Goldbach witness set on the physical MUR shell. The negative target is the counterexample-target zero set and a complete, checkable owner-cover representation. An empty witness set is allowed by the definitions; an empty counterexample-target set is not assumed. The research is successful when it discovers and formally establishes the actual mathematics, whether positive, negative or structural.

Retain three distinct levels of result:

- **Exact set construction/equivalence:** unconditional finite definitions, bijections and partition theorems, even if `W_M` or the cover set is empty.
- **Conditional criterion:** e.g., a strict capacity comparison, a forbidden covering configuration or a phase theorem **implies** a positive witness; a total cover certificate **implies** that target has no witness. Do not silently discharge the condition.
- **Outcome theorem:** `∀ M≥3, W_M.Nonempty` (a universal positive result) **or** an explicitly verified `M≥3` with `W_M=∅` (a Goldbach counterexample). Neither result is inherited from a definition, finite census, local Wave block, or 4D boundary classification.

**Primary baseline:** `FiberSpace-Oct11_A6_v58`; staged Track A A1 v0.7.0, A2 v0.7.1, A3 v0.7.2, A4 v0.7.3, A5 v0.7.4 ProofFix1, A6 v0.8.0 and clipped A6 v0.8.1, as reported in user host acceptance logs. Native V58 source was read in the preceding review; no fresh full-kernel compile has been run in this document. Uniform strict A6 inequality is **open**.

## 1. Exact carrier and named sets (type lock)

For each `M : Nat` with `3 <= M`, write `E=2*M`, and use the native `FiveUP.midpointParitySpace M` (not a newly invented different carrier):

\[
\mathcal R_M=\{R:0\le R\le M-3,\;R\bmod2\ne M\bmod2\}.
\]

It has `floor((M-1)/2)` radii. A physical point has

\[
L_M(R)=M-R,\quad U_M(R)=M+R,\quad C_M(R)=L_M(R)U_M(R)=M^2-R^2.
\]

All endpoints are odd and at least 3; `L <= M <= U`, and `6M-9 <= C <= M²`. Preserve the diagonal iff `M` is odd; when `M` is prime it is a positive PP witness. Prime pair products and semiprime **endpoints** are distinct roles.

**Positive set:**

\[
W_M=\{R\in\mathcal R_M:\operatorname{Prime}(L_M(R))\land\operatorname{Prime}(U_M(R))\}.
\]

**Blocked complement:** `B_M = R_M \ W_M`, equivalently a composite endpoint on this range. **Witness products:** `P_M={C_M(R):R in W_M}`. **Counterexample-target zero set:**

\[
Z=\{M\in\mathbb N:3\le M\land W_M=\varnothing\}.
\]

Do not conflate `Z` with a prime zero fiber `Z_p={n:p|n}`. An optional target-even version is `ZE={E:E=2M, M in Z}`; fix the midpoint domain as authoritative and prove any bridge separately. `E=4` (`2+2`) is outside this odd-physical study; its separate classic case does not affect the `E>=6` target.

**Proper obstruction relation:**

\[
\begin{aligned}
\operatorname{LowerHit}(M,R,p)&\iff p\text{ prime}\land p<L\land p\mid L,\\
\operatorname{UpperHit}(M,R,p)&\iff p\text{ prime}\land p<U\land p\mid U.
\end{aligned}
\]

Let `O_M(R)` be their union over a **complete finite prime horizon**, and `b_M(R)=(O_M(R)).card`. Choose the horizon and any `Finset` bound from the actual maximum endpoint (`U<=2M-3`), conservatively `p <= isqrt(2M)`; formalize divisibility and natural-number corner guards in Lean. The canonical first owner is **one** deterministic, certified prime/side; it is not the multiplicity `b`, not the exponent `Omega`, and not a duplicate raw incidence.

**Negative certificate set:** Define a type `OwnerCertificate(M,R)` carrying `side : Lower|Upper`, `p`, primality, divisor/properness, and when needed quotient/cofactor evidence. Then define `CoverAssignments(M)` as a `Set` of functions assigning an `OwnerCertificate(M,R)` to every `R` in the **entire** physical subtype `R_M`. This definition remains meaningful when the set has no elements. A later fully finite enumerated representation is optional; avoid a premature enormous Cartesian-product computation.

## 2. Source/API reconciliation gate G0 — required before Lean coding

Freeze real source hashes and imports. Inspect, do **not** rewrite:

| Existing surface | Required use / potential interface |
|---|---|
| `FiveUP.midpointParitySpace`, `mem_midpointParitySpace_iff`, `card_midpointParitySpace` | Canonical radius set and exact cardinality; use actual namespace/signature in the snapshot |
| Original `TrackA_RestrictedFrame_v0_3_1` | `ownerMass_add_pp_eq_prefix`, `ownerMass_lt_prefix_iff_pp_pos`, `goldbach_pos_of_frame_owner_bound` |
| A1 v0.7.0 / A2 v0.7.1 | Exact generator ownership, native species, GPF and factor-size minima |
| A3 v0.7.2 / A4 v0.7.3 | Physical Wave clips, row/radius bridges, exact first owner, signed Flicker conservation |
| A5 v0.7.4 | `ESPhysicalWindowV074.wave_radius_mem_physical`, `es_window_radius_card`; ES species and PrimeEX physical-window bridge |
| A6 v0.8.0 | `A6AggregateWindowsV080.aggregate_population_conservation`, `aggregate_strict_iff_positive`, conditional `exists_pair_of_aggregate_capacity`; `A6StrictUniformGateV080` conditional result |
| A6 clipped v0.8.1 | `A6ClippedFloorCapacityV081.owner_card_le_clipped_capacity`, `aggregate_owner_le_clipped_capacity` |
| V58 proper-strike/canonical owner family | V58 full physical ray population, raw-to-proper projection, unique owner fibers and disjointness; check **set equality** with this document's `R_M` |
| `TrackF_ES_MinimumProductBounds`, repeated signature minima, PEX8, ES12C6 | Native total/distinct exponent semantics, class minima and physical restrictions, source demand/credit interfaces under their own hypotheses |
| Existing `MURZeroFiber*`, C4 signed QR / Shear interfaces | Raw congruence, proper hits, anchor and quotient-phase correspondence |

**G0 artifact (when authorized to work):** `DEPENDENCY_MAP.md` with exact path, namespace, `#check` declarations, source SHA-256, toolchain/manifest, accepted staged archives and theorem inventories. Identify missing or changed symbols *before* authoring imports. Staged modules are not presumed installed in the umbrella kernel. Stop on substantive baseline drift and ask before broadening scope.

## 3. Staged Lean path — set constructions first

The following are **proposed names/theorem contracts**, not claims that Lean has compiled them. Each gate is independently reviewable; output staged files rather than installing new modules. Version label `v0_8_2` starts after the accepted A6 clipped v0.8.1 but does not change A6's meaning.

### L0 — `TrackA_GeometricCarrierSets_v0_8_2.lean`: physical points only

**Definitions:** Native `physicalRadii M` alias; `lowerEndpoint`, `upperEndpoint`, `productAt`, `gapAt`; optional `PhysicalComplementPoint` bundled as `R` plus proof of membership.

**Proof obligations:**

1. `mem_iff_odd_ordered_endpoints`: `R ∈ R_M` iff associated physical ordered odd `(L,U)` satisfies all range/sum/offset conditions (include converse and uniqueness).
2. `physicalRadii_card`: native exact cardinality, **no separate new proof** if existing theorem suffices.
3. `sum_eq`, `product_difference_of_squares`, `product_envelope`, `product_injective_on_physical`.
4. `diagonal_iff_M_odd`; root reconstruction by `C=M²-R²`, including natural subtraction non-underflow from physical membership.
5. `discrete_second_difference_odd_step`: if viewing `f(L)=EL-L²` along successive odd `L`, the second difference is `−8` **over integers**; algebraic second derivative `−2` is a conceptual note, not required for Lean Nat arithmetic.

**Deliverable:** Exact point/coordinate type and bijection. **Do not introduce primality or assert witness occupancy.** Python crosscheck: P0 and Q00–Q01.

### L1 — `TrackA_WitnessCounterSets_v0_8_2.lean`: positive and negative sets

**Definitions:** `witnessRadii M`, `blockedRadii M`, `witnessProducts M`, global `counterMidpoints : Set ℕ`. Both are defined for every `M`; theorem statements carry `3<=M`.

**Proof obligations:**

1. `witness_subset_physical`, `blocked_subset_physical`.
2. `witness_disjoint_blocked`, `witness_union_blocked_eq_physical`; exact `card_witness_add_card_blocked`.
3. `witnessRadii_mem_iff_prime_endpoints`; `blocked_iff_composite_endpoint` using `2<=L,U` and the correct kernel predicate.
4. `witnessProducts_image_injective` and equality of cardinalities on the physical carrier.
5. `bigOmega_product_eq_two_iff_PP` via **the native** `bigOmega5UP` / ES bridge and appropriate native hypotheses, not a new competing definition of `Omega`.
6. `counterMidpoints_mem_iff`, `counterMidpoints_empty_iff_all_witness`, `counterMidpoints_nonempty_iff_exists_empty_witness`. All logical equivalences; do **not** prove either extreme conclusion here.

**Deliverable:** Precise two-outcome mathematical contract. Python crosscheck: P1, Q02, Q09. **No existence lemma is required for acceptance.**

### L2 — `TrackA_ProperZeroFiberCover_v0_8_2.lean`: exact proper ownership and complete certificates

**Definitions:** Raw lower/upper zero fibers separately from `properLowerHit`, `properUpperHit`; `properOwnerPrimes M R`, `obstructionDepth M R` (`b`); `OwnerSide`, `OwnerCertificate M R`, `CoverAssignments M` as total dependent functions on the finite physical subtype. Full horizon through sufficient square-root bound; equality exception retained.

**Proof obligations:**

1. `raw_lower_iff` / `raw_upper_iff`: raw zeros ↔ `p|L/U` without asserting compositeness.
2. `proper_lower_iff_composite_certificate` and analog for upper: composite endpoint iff some **proper prime** divisor exists, using arithmetic support and endpoint positivity.
3. `witness_iff_no_proper_owners`, `blocked_iff_owner_nonempty`, `depth_zero_iff_witness`.
4. `first_owner_unique` (canonical deterministic first owner; compare with V58 after a proved carrier adapter), and `first_owner_fibers_disjoint` / `owner_fibers_union_blocked`.
5. **Dual-direction theorem:**

   \[
   \operatorname{CoverAssignments}(M).\mathrm{Nonempty}
   \iff B_M=\mathcal R_M
   \iff W_M=\varnothing.
   \]

   Construct `OwnerCertificate` for each composite endpoint using its prime divisor, not by assuming a counterexample theorem. Conversely, every assigned proper hit forces a blocked row.
6. `no_complete_cover_of_witness` and `counterMidpoints_mem_iff_complete_cover` as useful corollaries (membership only, not global existence).

**Deliverable:** The negative set is an **actual checkable object**, not an anti-Goldbach axiom. Python crosscheck: P1/P3/P4, Q03/Q07/Q09. No PIE is necessary for canonical first-owner cardinality accounting.

### L3 — `TrackA_GoldbachShearRayBridge_v0_8_2.lean`: phase-to-proper-hit geometry

**Definitions:** `goldbachLowerShadow`, `goldbachUpperShadow`, exact native QR representation of both endpoints, `WaveCell`/`CosetLift` only by reusing the actual A3/A4/C4 types, `properShadow` with the `p<endpoint` condition. Preserve row/block/prime-support parameters.

**Proof obligations:**

1. `lower_zero_iff_radius_mod`, `upper_zero_iff_radius_mod`: `p|L ↔ R≡M mod p`, `p|U ↔ R≡−M mod p` with natural/Int modular conventions proved rather than assumed.
2. `proper_shadow_iff_proper_hit`, with `p=endpoint` rescued, and `p|M` phase collapse classified.
3. `quotient_zero_iff_divisible`; when `endpoint=p*Q` and `p` prime, properness iff `Q>=2` (under positive endpoint divisibility) to expose the Shear cofactor.
4. `lifted_wave_shadow_eq_physical`, preserving `(block,phase)` and physical clipping; compare to V58 first-owner fiber only when exact set equality and owner policy have been established.

**Deliverable:** A geometrically precise modular interface, not just raw residues. Python crosscheck: P3, Q07/Q10.

### L4 — `TrackA_ActualESPlacement_v0_8_2.lean`: cube *availability* and actual-class restrictions

**Definitions:** Native endpoint ES/exponent labels on `(L,U)`; `properPrefixSafe M y R`, `cubeAvailable M y R`; `productSpeciesCell M alpha beta` and its physically placed subgroup; class-bound admissibility predicate parameterized by *certified* native minima and physical endpoint ceilings.

**Proof obligations:**

1. `cube_safe_endpoint_depth_le_two` under `E<(y+1)^3`, `x<E`, proper prefix-safety and `x>1`. Prime-equality cases for `x<=y` remain prime and are not thrown out by a raw sieve.
2. `cube_safe_species_exact_partition`: **on safe physical radii only**, the disjoint cells `C2/C3/C4` exhaust the set; C2 equals its witness intersection, C3 equals PS/SP, C4 equals SS. Retain prime squares/mixed semiprimes; do not assume the partition for all physical radii.
3. `native_ES_actual_floor_le_endpoint_or_product`: source theorems from `TrackF_ES_MinimumProductBounds` / repeated signatures / PrimeEX, with complete exponent profiles, LPF/GPF fronts, and actual carrier guards.
4. `exclude_impossible_placed_cell`: a candidate species with certified minimum greater than its allowed actual endpoint/product upper bound has **no physically placed members**.
5. `actual_member_survives_all_necessary_filters`: one-sided necessary-condition preservation; the converse is **not** claimed without sufficient criteria.
6. `intersection_is_same_carrier`: joint cube/species/physical/phase filter has explicit set intersections on the canonical radius universe; no mixing prime-source, raw-ray, and whole-shell counts.

**Deliverable:** Actual-class exclusions and admissible empty-cell theorems. The cube projection does not replace native ES bounds. Python crosscheck: P2, Q04–Q06.

### L5 — `TrackA_InversePlacedEquivalence_v0_8_2.lean`: two orders of construction

**Definitions:** `ProductPlacement M C`: `C<=M²`, `M²-C` is a square with integer square root `R`, `R∈R_M`, exact sum/product reconstruction. Include optional inverse carrier built from native species/phase conditions without substituting only a coarse product interval.

**Proof obligations:**

1. `physical_point_iff_product_placement`: explicit inverse map and forward map are inverses on properly typed sets; exact cardinalities and pointwise equality.
2. `productAt_injective`: uniqueness of `R>=0` on the physical shell.
3. `inversion_commutes_with_exact_filter`: evaluating the *same physical* class/phase/proper predicate before or after inverse placement produces identical result sets. Be cautious: an endpoint-sensitive filter cannot be applied to product `C` alone until endpoints have been uniquely reconstructed.
4. `inverse_witness_products_eq_direct_image` and `inverse_blocked_products_eq_direct_image`.

**Deliverable:** Genuine equality of placements, not a statement that every numeric `C` in `[6M−9,M²]` occurs. Python crosscheck: P0/P4, Q01/Q08.

### L6 — `TrackA_CounterCoverGeometry_v0_8_2.lean`: constructive counter-case configurations

**Definitions:** `CounterConfiguration M` with **all** physical radii, a total proper-owner certificate, reflected QR/ray placement, native ES actual-class compatibility, and any explicitly required canonical-owner/fiber constraints. Avoid building this by filtering for `W_M=∅`; define its arithmetic data and predicates first.

**Proof obligations:**

1. `counterConfiguration_implies_complete_cover` and `counterConfiguration_iff_coverAssignments` **only if** the extra compatibility data are proved recoverable from every actual proper owner; otherwise prove a one-way implication and document the missing reverse bridge.
2. `counterMidpoints_mem_iff_counterConfiguration_exists` if and only if L2–L5 provide all needed completion theorems.
3. `countercase_compatible_all_species`, `countercase_compatible_shears`, `countercase_first_owner_disjoint` as **necessary** constraints on any complete countercase.
4. **Optional future research outcomes (not part of base acceptance):** independently prove the full countercase configuration set empty for every `M` (positive Goldbach), or produce a concrete `M` with a complete verified instance (negative counterexample).
5. Preserve A6 `aggregate_population_conservation` and conditional strict capacity as optional corollaries. Do not reintroduce an unjustified pointwise-per-Wave strictness hypothesis; `E=16` already supplies an empty-witness block.

**Deliverable:** A formal **counterexample-certificate space that may be inhabited or empty**. Python crosscheck: P4, Q09/Q12.

### LX — `TrackA_SphereInversionClassification_v0_1_0.lean` (optional, independent)

**Control embedding (Model X):** Let `u(M,R)` be an explicitly defined unit vector in `R^4` (and verify nonzero/unit). With `b=obstructionDepth M R` define `Phi_cert=(1+b)u`. For nonzero `v`, `I(v)=v/||v||²`. Prove `I(Phi_cert)=Phi_cert iff b=0 iff R∈W_M`; inversion exchanges norms greater/less than 1 and fixes norm 1. These results classify already-known primality status; do not infer witness existence.

**Optional research embedding (Model Y):** Define four coordinates from *predeclared* modular signatures, phases, quotients and geometric placement **without calling `Nat.Prime`, `W_M`, `b`, or the owner oracle as features**. Do not treat a one-complex-number exponential sum as automatically `R^4`. State normalizations, denominator and zero-vector exclusions, target/coset invariance, and whether inversion preserves the embedded discrete image. Any `fixedPoint iff PP` must be proved or rejected from arithmetic, not stipulated. A positive continuous interior volume never implies a physical integer witness without an independent discrete existence theorem.

**Deliverable:** Optional classification theorem and a separately tracked noncircular phase-geometry research obligation. Python crosscheck: P5, Q11. This is not a prerequisite for L0–L6 or either final outcome.

## 4. Schematic Lean signatures (design sketches, NOT compiled code)

```lean
-- Exact namespace/imports and computability flags require G0 audit.
namespace FiveUP.TrackA.GeometricDualOutcome

noncomputable def physicalRadii (M : ℕ) : Finset ℕ :=
  FiveUP.midpointParitySpace M

noncomputable def witnessRadii (M : ℕ) : Finset ℕ :=
  (physicalRadii M).filter
    (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))

noncomputable def blockedRadii (M : ℕ) : Finset ℕ :=
  (physicalRadii M) \ (witnessRadii M)

def counterMidpoints : Set ℕ :=
  {M | 3 ≤ M ∧ (witnessRadii M).card = 0}

-- owner certificate fields to be defined and proved before this interface:
-- structure OwnerCertificate (M : ℕ) (R : physicalRadii M) where
--   p : ℕ; side : OwnerSide; prime : Nat.Prime p
--   proper : p < chosenEndpoint M R side
--   divides : p ∣ chosenEndpoint M R side
--
-- def CoverAssignment (M : ℕ) :=
--   (R : {r : ℕ // r ∈ physicalRadii M}) → OwnerCertificate M R
-- def coverAssignments (M : ℕ) : Set (CoverAssignment M) := Set.univ
-- Existence is *not* assumed by defining this set.

-- Theorems to prove (with 3 ≤ M and exact carrier conditions):
-- witnessRadii M ∪ blockedRadii M = physicalRadii M
-- Disjoint (witnessRadii M) (blockedRadii M)
-- R ∈ witnessRadii M ↔ properOwnerPrimes M R = ∅
-- (∃ c : CoverAssignment M, True) ↔ witnessRadii M = ∅
-- M ∈ counterMidpoints ↔ 3 ≤ M ∧ witnessRadii M = ∅
-- counterMidpoints = ∅ ↔ ∀ M, 3 ≤ M → (witnessRadii M).Nonempty
-- counterMidpoints.Nonempty ↔ ∃ M, 3 ≤ M ∧ witnessRadii M = ∅

end FiveUP.TrackA.GeometricDualOutcome
```

**Important:** The above is schematic, not tested against the actual `FiveUP` namespaces, `Finset` decidable predicates or V58 types. In particular, `OwnerCertificate` must be indexed by the physical `R` subtype with its proof, and the existence of a total function must be justified from per-row arithmetic certificates; it cannot be filled by definition if a witness exists. The sketch uses `Set.univ` on a *function type* to encode every candidate function—its possible **emptiness comes from the function type itself**, not from a `Set` definition that presumes a cover.

## 5. Stage dependencies, stop conditions and required receipts

| Gate | Needs | Minimum acceptance | If a lemma fails |
|---|---|---|---|
| G0 | Current V58 snapshot, accepted ZIPs, manifest | Exact declaration/type/hash/import reconciliation | Stop on unexpected snapshot drift or missing imported theorem |
| L0 | G0, native midpoint, geometry | All physical equivalences and product bounds compile/axiom-clean | Repair only stated arithmetic/typing, no invented domain |
| L1 | L0, native Goldbach, Ω bridge | Exact two-outcome sets and partition, no existence assumption | Check semantic Ω endpoint role, preserve empty-set possibility |
| L2 | L1, proper zero fibers/V58 | Both directions of full-cover certificate equivalence | Distinguish proper hit vs raw zero, single owner vs incidence |
| L3 | L2, Wave/Shear QR | Same physical ray and proper-hit membership | Resolve source-equality and residue/quotient guards, don't relabel raw hit |
| L4 | L1–L3, native ES/PEX8/BC | Certified actual-class **necessary** restrictions and safe-domain cube classes | Scope cutoff and count universes; don't discard real members |
| L5 | L0–L4 | Pointwise inverse-set equality with square/parity guards | Find smallest failed placement; no weakening to equal totals |
| L6 | L2–L5, A6 | Correct total-cover/countercase type and exact necessary compatibility | Retain one-way relation if full completion is not proved |
| LX | L1–L2, optional mathlib vectors | Inversion classification exact **without** existence implication | Separate phase candidate from encoded witness classification |

For **each authorized stage**, deliver one versioned source module/package with hash-pinned dependencies, a theorem inventory, isolated `lake env lean` compilation, `#print axioms` outputs, exact warnings/errors, and a result manifest. The user's current host setup uses Lean `v4.35.0-rc3`, up to six CPUs and a **12 GiB aggregate RAM safeguard**; follow host toolchain/manifest if they differ, only after explicit alignment. A proof acceptance should depend on no `sorry`, `admit`, `sorryAx`, user axioms, `decide`, or `native_decide`. The permitted standard axiom reports are `propext`, `choice`, `Quot.sound`, as appropriate. Do not edit `lakefile.toml`, install into the main source tree, merge, or expose API methods without separate approval.

**Proof receipt rule:** Only actual host compiler and axiom-audit results turn a planned lemma into an accepted Lean theorem. Staged previous gates do not silently become installed imports.

## 6. Mathematical outcome interfaces (positive AND negative)

### Local positive proof

Given `M≥3` and `R∈W_M`, produce concrete `L=M−R`, `U=M+R`, `Nat.Prime L`, `Nat.Prime U`, and `L+U=2M`. The established Goldbach definition bridge must identify exactly this result with `goldbachSet M` under the same endpoint parity/domain. Conversely, given a `goldbachSet M` member with odd endpoints, recover `R∈W_M`.

### Local negative proof

Given `M≥3` and a complete `CoverAssignment M`, prove **every** physical pair has an actual proper composite endpoint, hence `W_M=empty`, hence `M∈counterMidpoints`. A complete host-verified proof for **one** explicit `M` would be a counterexample to the universal Goldbach claim over `E≥6`. Partial-wave coverage and hypothetical absence of a witness are insufficient.

### Universal positive / negative logical relations (not conclusions of this plan)

\[
\begin{aligned}
Z=\varnothing&\iff\forall M\ge3,\ W_M\ne\varnothing;\\
Z\ne\varnothing&\iff\exists M\ge3,\ W_M=\varnothing.
\end{aligned}
\]

Both equivalences can be proved before knowing either truth value. A6's `UniformStrictCapacity` remains a **conditional** route to `Z=empty`, not an axiom and not a requirement for constructing `Z`.

## 7. What the Python team returns to the Lean thread

Use exact question IDs from the companion empirical handoff, not another uncontrolled methodology. The key handoffs to Lean are:

- **Q00/Q01 → L0/L5:** canonical physical tuple equivalence, exact inverse placement, all square/parity failures and smallest counterexamples.
- **Q02/Q03/Q09 → L1/L2/L6:** physical `W⊔B` sets, full proper-owner certificates, first-owner uniqueness, proof that `W=empty` iff a *complete* total cover exists.
- **Q04–Q06 → L4:** actual native ES/PrimeEX class minima versus declared cube-safe available classes, never mixing counts from different universes.
- **Q07/Q10 → L3/L6:** precise raw/proper phase and V58 first-owner fiber correspondence, signed owner changes with identical physical indices.
- **Q08 → L5:** exact direct/inverse set equality; a near-equality of counts does not establish the isomorphism.
- **Q11 → LX:** separately documented encoded control and independent phase embedding, including false positives, zeros, and non-discrete-image behavior.
- **Q12 → L6:** minimal empirical counterexample to any proposed unsaturability lemma, or a fully specified, unproved candidate mathematical statement ready for Lean.

No Python-generated fact is inserted as a Lean axiom or trusted opaque computation; use Python for falsification, independent finite regression and theorem selection. If an apparent global counterexample is reported, review its complete certificate before making any claim beyond the stated target.

## 8. Local next action in this Lean conversation

**Begin with G0, the read-only native interface and source/hash map**, then stage **L0** only: the canonical physical carrier, complement endpoints, product/radius bijection and exact bounds. Do not prebuild `LX` or jump straight to a universal strictness theorem. After L0 compiler/axiom acceptance, proceed to L1, then L2 and the remaining gates in order, always retaining the positive and negative set outcomes symmetrically. The user may approve individual stage development separately.

### Source registry

- Revised checkpoint: `5UP_TrackA_Geometric_Sets_DualOutcome_Lean_and_Python_Path_2026-10-12.md` and `.ideas.json` (LedgerLog, previous conversation).
- Geometric coset/inversion predecessor (October 11), original `5UP_TrackA_Lean_Path_Primorial_Flicker_Exact_Populations_2026-10-11.md`.
- Read-only `FiberSpace-Oct11_A6_v58`; accepted staged A1–A6 sources and host receipts.
- `5UP_Lighthouses_Rays_Shears_Reference_2026-10-06.md`, `5UP_MUR_Zero_Fiber_Set_Checkpoint_2026-09-26.md`.
- `5UP_TrackF_Exact_Goldbach_ES12C_Final_Integration_Checkpoint_2026-10-10.md`, `5UP_ES_Upgrades_Native_Minimum_Bounds_Plan_2026-10-10.md`.
- `5UP_Step17_18_Cube_Lighthouse_Bonferroni_Checkpoint_2026-10-04.md`, `5UP_Primorial_Frame_Semiprime_Witness_Spectrum_Research_Plan_2026-10-11.md`.

**Final scope lock:** This is a theorem-construction path. It defines both mathematical outcomes but presupposes neither. Existing A1–A6/V58 structures are inputs, not permission to alter them or claim unconditional Goldbach existence.
