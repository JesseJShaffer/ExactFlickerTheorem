---
title: "5UP Track A — L0–L4 Installation and Mathematical Implementation Handoff"
date: "2026-10-13"
timezone: "America/Phoenix"
accepted_stage: "L4 v0.9.3 Fix1, staged host acceptance"
host_checkout: "~/Fork/FiberSpaceCombined"
staging_root: "~/Development/ScriptSpace/"
installation_state: "Installation instructions only; kernel integration not executed"
---

# Track A L0–L4 installation and handoff

## 1. Accepted delivery and installation scope

The installation candidate is **`5UP_TrackA_L4_SecantInversePlacement_v0_9_3_Fix1.zip`**. Its consolidated Lean source contains the accepted L0 physical carrier/inverse placement, L1 witness/blocked sets, L2 proper owner/zero-phase bridges, L3 retained-source Wave/Shear transport, and L4 secant/inverse-filter geometry.

The user supplied terminal output records **`L4_FIX1_EXIT_STATUS=0`**. The uploaded Fix1 log was compared with the source's expected audit names: all **95 designated audit reports** appear exactly once, with no missing or unexpected report names, Lean errors, `sorryAx`, or unexpected foundations. The log itself contains Lean output; the runner's exit marker is supplied by the terminal transcript separately.

**Accepted state:** staged host compilation and the designated audit inventory. **Installation state:** main-kernel registration and integration have not been executed or verified in this conversation. This handoff documents the installation and receiving-developer obligations; it creates no additional Lean module or experiment.

| Stage | Accepted revision | Implementation namespace | Designated audit reports |
|---|---|---|---:|
| G0 | Native interface audit, source-reported accepted in roadmap | Existing kernel interfaces; not a new namespace in this source | Separate from 95 |
| L0 | v0.8.3 Fix1 | `FiveUP.TrackA.GeometricCarrierV082` and `FiveUP.TrackA.GeometricCarrierV083` | 6 + 11 = 17 |
| L1 | v0.9.0 Fix1 | `FiveUP.TrackA.GeometricWitnessV090` | 24 |
| L2 | v0.9.1 Fix2 | `FiveUP.TrackA.GeometricStrikeV091` | 16 |
| L3 | v0.9.2 | `FiveUP.TrackA.GeometricContinuanceV092` | 17 |
| L4 | v0.9.3 Fix1 | `FiveUP.TrackA.GeometricInverseV093` | 21 |
| **Consolidated L0–L4** | **v0.9.3 Fix1** | All six namespaces above | **95** |

These are counts of the source's designated `#print axioms` commands, not an assertion that the file contains only 95 theorem declarations. The L4 section has 21 theorem declarations and 21 corresponding audit commands.

The attached `FUTURE_GEOMETRY_MODULES(1).md` predates the successful Fix1 run: its statement that L4 awaits host verification is now superseded by the supplied exit-zero run. Its future-module definitions remain proposals. The package manifest's preparation-time `HOST_COMPILE_PENDING` status is likewise historical; retain the package bytes and attach the successful run as acceptance evidence.

## 2. Source custody and dependencies

### 2.1 Installation source

```text
5UP_TrackA_L4_SecantInversePlacement_v0_9_3_Fix1/
  TrackA_L4_SecantInversePlacement_v0_9_3_Fix1.lean
  RUN_L4.sh
  README.md
  FUTURE_GEOMETRY_MODULES.md
  SOURCE_SHA256.json
```

The accepted source is **57,139 bytes**, with SHA-256:

```text
c0d3e8d8032e756ae74b30980846f0d15820ac7c3d73de30bbc712259d396049
```

The original v0.9.3 source had SHA-256 `ad0478093ad28cdd88b4dd39aa7ff07996b074f6c303d97e081441700fde160c`. Fix1 deletes exactly one ASCII space at line 1093, replacing the malformed block-comment terminator `- /` with `-/`. All Lean declarations, proofs, imports and namespaces are unchanged. The original failed run printed only the 74 inherited reports because the L4 section remained inside the open comment.

### 2.2 Native imports, exactly as implemented

```lean
import TrackBC_V58AntiShieldCoverage
import TrackBC_V59CRedundancyExcess
import LPFMidpointParitySpace
import TrackBC_V58PhysicalWaveShear
```

The source sets `autoImplicit false`. It uses the existing native objects through aliases and proved bridges. These imports must resolve in the receiving checkout under its existing Lake configuration.

**Install the consolidated source once.** Earlier staged L0/L1/L2/L3 files contain declarations included in L4; importing those cumulative predecessors alongside L4 creates duplicate declaration names. Preserve the earlier packages and logs as history, and use L4 as the single consolidated declaration provider in a consumer's import closure.

The existing kernel may already contain earlier Track A declarations. Before registering L4, inspect those names and the current import closure. Reconcile any existing provider explicitly rather than assuming that a different filename creates a different namespace.

## 3. Staged installation and acceptance commands

Place the Fix1 ZIP in `~/Development/ScriptSpace/`. The following reproduces the accepted staging arrangement and performs a fresh host verification:

```bash
unzip -oq \
  ~/Development/ScriptSpace/5UP_TrackA_L4_SecantInversePlacement_v0_9_3_Fix1.zip \
  -d ~/Development/ScriptSpace/

sha256sum \
  ~/Development/ScriptSpace/5UP_TrackA_L4_SecantInversePlacement_v0_9_3_Fix1/TrackA_L4_SecantInversePlacement_v0_9_3_Fix1.lean

bash \
  ~/Development/ScriptSpace/5UP_TrackA_L4_SecantInversePlacement_v0_9_3_Fix1/RUN_L4.sh
```

Expected SHA-256 is the value in section 2.1. The runner defaults to `~/Fork/FiberSpaceCombined`, respects an explicitly supplied `FIBERSPACE_ROOT`, and returns the Lean process status through the `tee` pipeline. It writes the log beside the staged source:

```text
~/Development/ScriptSpace/5UP_TrackA_L4_SecantInversePlacement_v0_9_3_Fix1/
  TrackA_L4_SecantInversePlacement_v0_9_3_Fix1.log
```

Preserve the accepted historical log before rerunning: the runner overwrites the log at this location. Earlier separately uploaded evidence remains the acceptance record for the reviewed run.

### Main-kernel integration procedure

The staged `lake env lean <absolute-source-path>` command checks the source against the kernel dependencies. Permanent importable installation additionally requires source placement, Lake registration and a built module artifact.

1. Record the receiving checkout's `lean-toolchain`, Lake configuration, dependency revisions and current source/import layout. The terminal transcript identifies the checkout path, but supplies no complete revision receipt or Lake registration file.
2. Locate the current Lake library/source-root configuration used by the four native imports. Choose the destination and registration by that existing convention. The source filename can remain `TrackA_L4_SecantInversePlacement_v0_9_3_Fix1.lean`; the actual logical import path depends on the configured source root.
3. Copy the accepted source byte-for-byte into that verified location. Confirm its SHA-256 equals section 2.1 after copying. Retain the original staging package and acceptance log.
4. Register the module in the existing Lake structure and designated Track A aggregator, if that structure requires explicit registration. Ensure only one provider for each of the six namespaces is present in any consumer's import closure.
5. Build the registered target under the pinned host environment. Verify a consumer can import the chosen logical module and resolve representative declarations from every stage listed below.
6. Run the receiving kernel's established required build/audit checks for the integration. Retain the installed source hash, logical import path, build target, exit status and audit output together as the installation receipt.

The precise destination, logical import path and Lake target cannot be verified from the staged package alone. No unverified Lake-file edit or guessed import path is prescribed here. The receiving developer should use the current checkout's configuration for these three entries.

No Mathlib or Batteries changes are part of this installation. Their existing local-change warnings appeared in the successful host run. The inherited unused `Nat.mul_mod` simp argument at line 989 is a linter warning; it did not prevent acceptance and remains unchanged in the accepted source.

## 4. Mathematical carrier: one object in three coordinates

For `M ≥ 3`, set `E = 2M` and use the existing finite carrier:

\[
\mathcal R_M=\{R\in\mathbb N:R\le M-3,\ R\bmod2\ne M\bmod2\}.
\]

Define

\[
L=M-R,\qquad U=M+R,\qquad C=LU.
\]

Its exact laws are

\[
L+U=2M,\qquad C+R^2=M^2,\qquad
|\mathcal R_M|=\left\lfloor\frac{M-1}{2}\right\rfloor.
\]

The physical endpoints are odd and at least 3. The legal diagonal `R=0` occurs exactly when `M` is odd. `R` is the half-gap; the full endpoint gap is `2R`.

Implementation aliases in `GeometricCarrierV082`:

| Interface | Implementation |
|---|---|
| `physicalRadii M` | `FiveUP.midpointParitySpace M` |
| `lowerEndpoint M R` | `v58Lower M R` |
| `upperEndpoint M R` | `v58Upper M R` |
| `productAt M R` | Product of the native lower and upper endpoints |

Use `v56_offsets_eq_native`, `mem_physicalRadii_iff`, `physical_pair_sum`, `physical_product_parabola`, and `diagonal_mem_iff_odd_midpoint` to move between these representations. State the midpoint and physical-membership hypotheses explicitly where required.

### Exact integer inverse

In `GeometricCarrierV083`:

```lean
radiusOfProduct M X := Nat.sqrt (M * M - X)
physicalProducts M := (physicalRadii M).image (productAt M)
```

`squarePlacement M X` requires all four guards:

1. `X ≤ M*M`;
2. the reconstructed radius squared equals `M*M-X`;
3. radius at most `M-3`;
4. physical parity.

These guards make the integer square root an exact inverse on admitted products. They also control natural-number subtraction and prevent a rounded square-root candidate from becoming a false placement.

The central interfaces are `radiusOfProduct_productAt`, `productAt_injOn_physical`, `mem_physicalProducts_iff_squarePlacement`, `productAt_radiusOfProduct`, and `physicalRadiusProductEquiv`. The equivalence has domain the subtype of physical radii and codomain the subtype of physical products. Product and endpoint-pair cardinalities are transported through these exact maps.

## 5. Witness, blocked and proper-owner implementation

### L1: exact positive/blocked sets

`GeometricWitnessV090` filters the same physical carrier with the native `v56PrimePairAt M R` predicate:

\[
W_M=\{R\in\mathcal R_M:\operatorname{Prime}(L)\land\operatorname{Prime}(U)\},
\qquad B_M=\mathcal R_M\setminus W_M.
\]

The implemented objects are `witnessRadii`, `blockedRadii`, `witnessProducts`, `blockedProducts`, `witnessEndpointPairs`, `allBlockedNative` and `countercaseTargetsNative`.

`witness_blocked_cover`, `witness_blocked_disjoint` and `native_radius_card_split` give the exact finite partition. Product-image disjointness and cardinality preservation follow from L0 injectivity. `allBlockedNative_iff_witness_empty`, `allBlockedNative_iff_v58ProperFull` and `allBlockedNative_iff_perfectAntiShield` retain the full physical-domain countercase interface already provided by V56/V58.

### L2: proper zero phase and owner ledger

`GeometricStrikeV091` implements:

```lean
properZeroPhase n q := Nat.Prime q ∧ n % q = 0 ∧ q < n
properPairZeroPhase M R q :=
  properZeroPhase (v58Lower M R) q ∨
  properZeroPhase (v58Upper M R) q
```

The strict inequality preserves prime-endpoint equality: an endpoint equal to `q` has raw zero residual but is not properly obstructed by itself. `properZeroPhase_iff_strike` and `properPairZeroPhase_iff_rayStrike` connect these predicates to native proper strikes.

`rawFiber_nonempty_iff_blockedRadii`, `selectedLpf_properZeroPhase`, `selectedLpf_mem_rawFiber` and `blockedOwnerKey_eq_selectedLpf` connect the blocked set to the existing selected owner and raw row/prime fiber. The selected owner is inherited from the native convention; do not substitute a newly invented minimum across endpoint factors.

Let `I` be the cardinality of `v58RawAntiShieldIncidences M`, `B` the blocked cardinality, `G` the witness cardinality, `P` the physical cardinality and `X` the native V59C redundancy excess. The installed bridges prove

\[
I=B+X,\qquad I+G=P+X.
\]

Relevant declarations are `blocked_card_eq_ownerFiber_sum`, `rawRayPrime_card_eq_blocked_add_excess`, `rawRayPrime_witness_balance`, `rawRayPrime_witnessProduct_balance` and `allBlocked_rawRayPrime_balance`.

Although the native identifier contains “Raw”, this bridged incidence ledger uses the established proper row/prime semantics. Preserve its native meaning rather than interpreting the name as a count of every self-divisibility zero. A distinct `(R,q)` key merges the two sides for the same prime; prime-power exponent multiplicity is a separate quantity. First-owner fibers, distinct-prime incidences and side-labelled incidences must retain their own keys.

`selectedOwner_wave_reconstruct` retains the complete native quotient/residual Wave address and reconstructs the selected endpoint.

## 6. L3 retained-source target advance

For `k ∈ ℕ`, the coupled transport is

\[
(M,R)\longmapsto(M+k,R+k),\quad E'=E+2k,
\]

\[
L'=L,\qquad U'=U+2k,\qquad C'=C+2kL.
\]

`GeometricContinuanceV092` supplies `transport_physical`, `transport_lower`, `transport_upper`, `transport_product` and `transport_product_parabola`. Lower-endpoint equality requires `R ≤ M`; physical membership supplies that bound.

`carriedRadii M k` is the image of the old carrier under `R ↦ R+k`. `entrantRadii M k` is the new physical carrier minus that image. `carried_subset_new`, `entrant_mem_iff` and `carried_or_entrant` support complete-domain accounting.

The unchanged lower source retains its complete native Wave address. Upper zero phases persist under the explicit alignment condition `q ∣ 2*k`; the properness and raw-incidence transport lemmas retain their own hypotheses. Use `transport_upper_mod`, `transport_properPairPhase`, `transport_raw_incidence` and `transport_blocked_of_aligned_phase` accordingly. `transport_raw_incidence_qstep` specializes to `k=q`.

This motion advances the target while retaining the source. Fixed-target radius motion and fixed-width wave-block motion have different coordinate maps and should receive distinct interfaces.

## 7. L4 secant/parabola and placed-class inverse

### 7.1 Exact integer geometry

`GeometricInverseV093` defines, over integers,

\[
\operatorname{squareHeight}(x)=x^2,\quad
\operatorname{secantHeight}(E,C,x)=Ex-C,\quad
\operatorname{affineShear}(E,x,y)=y-Ex.
\]

For `E=L+U` and `C=LU`:

\[
x^2-(Ex-C)=(x-L)(x-U).
\]

The secant intersects the square parabola at exactly the two roots, with the diagonal handled by the same factorization. At `L=U=M`, the gap is `(x-M)^2`; there is no division by `U-L`.

The affine shear gives

\[
x^2-2Mx=(x-M)^2-M^2,\qquad (Ex-C)-Ex=-C.
\]

This affine coordinate transformation has its own implemented definition. Native modular Wave/Shear remains the quotient/residual interface provided by the existing kernel.

The retained-source pivot obeys

\[
\operatorname{secantHeight}(E+h,C+hL,x)
-\operatorname{secantHeight}(E,C,x)=h(x-L).
\]

The value at `x=L` is fixed. `physical_secant_pivot` specializes this identity to L3's natural-number transport with `h=2k`. `physical_secant_hits_endpoints` connects the native physical pair directly to the secant.

For the signed product parabola `F_E(x)=Ex-x²`, L4 also proves

\[
F_E(b)-F_E(a)=(b-a)(E-a-b),
\]

\[
F_E(x)-[F_E(a)+(x-a)(E-a-b)]=(x-a)(b-x).
\]

These are exact integer identities; interpreting the latter as a nonnegative interior deficit adds the ordering hypothesis `a ≤ x ≤ b`.

### 7.2 General predicate placement

For any exact radius predicate `P : ℕ → Prop`, L4 implements

```lean
radiusClass M P := (physicalRadii M).filter P
productClass M P :=
  (physicalProducts M).filter (fun X => P (radiusOfProduct M X))
```

For `M ≥ 3`, `productClass_eq_radiusImage` proves that filtering before or after the native radius/product bijection yields the same set. `card_productClass` preserves its cardinality. Specializing `P` to `v56PrimePairAt M`, or its negation, recovers the accepted L1 witness and blocked radius/product sets.

This is the implementation hook for actual native species placement: supply the genuine native class predicate and its arithmetic proof obligations, then reuse this equivalence. A necessary species envelope and an actual species class retain separate predicates unless their equality has been proved.

## 8. Receiving-developer handoff and outstanding modules

The accepted prefix now supplies physical placement, exact inverse reconstruction, native witness/blocked classification, proper owner accounting, retained-source transport and class-filter equivalence.

| Named module from roadmap | Remaining mathematical/implementation role | State |
|---|---|---|
| `TrackA_ActualSpeciesPlacement` | Bridge actual native ES/PrimeEX signatures and minima into clipped L/U/C classes; prove actual-class inclusion in independently generated envelopes | Next outstanding obligation; proposed L3S/auxiliary label |
| `TrackA_PhaseSpeciesSlotGeometry` | Optional native phase-compatible slots with parity, clipping, exact prime-power depth and properness | Proposed optional companion |
| `TrackA_CounterCoverGeometry` | Certificate-bearing total proper-owner assignments; inhabitation iff full physical witness set is empty | Original L5 role; proposed |
| `TrackA_IndependentCapacityContinuance` | Apply independently proved loss/gain bounds to carried/entrant fibers, with every-target positive reserve | Contingent L6 proposal |
| `TrackA_SphereInversionClassification` | Certificate-dependent normalized classifier, retaining discrete reconstruction and diagonal | Optional LX proposal |
| `TrackA_PhaseSphereIndependentAudit` | Separately specified phase-only research embedding and its controls | Separate optional LX-Phase proposal |

**Numbering reconciliation:** the original roadmap used L3 for actual species placement. The staged L3 instead implements Wave/Shear target transport. L4 supplies general inverse-filter geometry. Retain `TrackA_ActualSpeciesPlacement` as the outstanding named responsibility; acceptance of L3/L4 does not complete that native bridge.

### Species bridge contract

Use actual native ES/PrimeEX exponent signatures and minimum-assignment interfaces. For independently certified endpoint floors `fL,fU`, establish `fL ≤ L` and `fU ≤ U` and intersect them with physical parity and range. Express subtractions over integers or retain direct natural-number inequalities to respect truncated subtraction. Prove actual members lie in the generated envelope before using its cardinality.

Carry distinct support `ω`, total multiplicity `Ω`, exact valuations, owner ordering and odd-endpoint restrictions separately. Square/cube births and the cube-safe species partition retain their prefix-safe hypotheses and prime-equality exceptions. The receiving implementation should reuse the native signature definitions and proved minima rather than creating parallel signature arithmetic.

For the optional phase-slot companion, preserve the compatibility formula `gcd(dL,dU) ∣ E` and the associated common period as mathematical conditions. Implement the coordinates through the project's native Wave/Shear and divisibility interfaces. Exact exponent depth requires divisibility by `q^a` and nondivisibility by `q^(a+1)`.

### Continuation endpoint

The target certificate, with entrants included in its declared gain convention, is

\[
\underline G_0+\sum_{i<t}\underline{\mathrm{Gain}}_i
-\sum_{i<t}\overline{\mathrm{Loss}}_i>0
\quad\text{for every intermediate target index }t.
\]

Bounds must be justified on the same transported physical domain. L3 supplies the transport; L4 supplies the geometric pivot and class-image equivalence. The native species bridge and independent capacity estimates remain separate inputs to this endpoint.

## 9. Integration acceptance record

Retain the following together for the installed module:

- accepted source filename, byte count and SHA-256;
- pinned toolchain, current Lake registration and dependency revisions;
- actual installed physical source path, logical import name and built target;
- zero build exit status and required kernel integration checks;
- the 95 designated report names, with the six namespace counts in section 1;
- axiom dependencies limited to `propext`, `choice`/`Classical.choice`, and `Quot.sound`, allowing reports with fewer or no axioms;
- no `sorry`/`admit`/`decide`/`native_decide` or custom axioms introduced by the integration;
- preserved prime equality, legal diagonal, inverse-square admission and full-carrier semantics;
- explicit installed-versus-proposed status for each module in section 8.

For representative consumer checks, resolve `physicalRadiusProductEquiv`, `allBlockedNative_iff_witness_empty`, `rawRayPrime_witness_balance`, `transport_product`, `productClass_eq_radiusImage` and `physical_secant_pivot` from their namespaces in section 1. A consumer import check complements the source's staged compilation.

## 10. Source register and evidence boundary

1. Attached `FUTURE_GEOMETRY_MODULES(1).md`: future module definitions, original/staged numbering reconciliation and custody rules. Its historical L4-pending status is superseded here.
2. `5UP_TrackA_L4_SecantInversePlacement_v0_9_3_Fix1.zip`: reviewed consolidated source, manifest and runner.
3. Attached `TrackA_L4_SecantInversePlacement_v0_9_3_Fix1.log`: all 95 designated audits; terminal transcript separately records exit zero.
4. [Track A v2 continuity checkpoint](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view): anchored populations → species/ownership → reflected placement → signed continuation.
5. [Track A research results through ET6](https://drive.google.com/file/d/1vOZ9t7G9GHED79Rl_eztqyod-hc9FrTh/view): finite exact-set research and native correspondence boundaries. Its reported results were reviewed earlier in this conversation, not rerun for this handoff.
6. `5UP_Secant_Parabola_Species_Phase_Tracks_Handoff_2026-10-13.md` and the Post-L0 primorial/exponent-depth handoff: mathematical context reviewed earlier; historical stage statuses yield to the successful subsequent host evidence.

This document creates installation instructions and mathematical/implementation handoff information only. No kernel installation, dependency modification, new Lean module, empirical run or LedgerLog upload was performed to create it.

## Appendix A. Exact designated audit inventory

Names below are taken from the consolidated accepted source and matched to the uploaded Fix1 log. Preserve them in this order when comparing the installation receipt.

### FiveUP.TrackA.GeometricCarrierV082 (6 reports)

```text
FiveUP.TrackA.GeometricCarrierV082.v56_offsets_eq_native
FiveUP.TrackA.GeometricCarrierV082.card_v56PhysicalOffsets
FiveUP.TrackA.GeometricCarrierV082.physical_endpoint_bounds
FiveUP.TrackA.GeometricCarrierV082.physical_pair_sum
FiveUP.TrackA.GeometricCarrierV082.physical_product_parabola
FiveUP.TrackA.GeometricCarrierV082.diagonal_mem_iff_odd_midpoint
```

### FiveUP.TrackA.GeometricCarrierV083 (11 reports)

```text
FiveUP.TrackA.GeometricCarrierV083.radiusOfProduct_productAt
FiveUP.TrackA.GeometricCarrierV083.productAt_injOn_physical
FiveUP.TrackA.GeometricCarrierV083.mem_physicalProducts_iff_squarePlacement
FiveUP.TrackA.GeometricCarrierV083.radiusOfProduct_mem_physicalRadii
FiveUP.TrackA.GeometricCarrierV083.productAt_radiusOfProduct
FiveUP.TrackA.GeometricCarrierV083.physicalRadiusProductEquiv
FiveUP.TrackA.GeometricCarrierV083.card_physicalProducts
FiveUP.TrackA.GeometricCarrierV083.mem_physicalEndpointPairs_iff
FiveUP.TrackA.GeometricCarrierV083.physicalEndpointPairs_injOn
FiveUP.TrackA.GeometricCarrierV083.card_physicalEndpointPairs
FiveUP.TrackA.GeometricCarrierV083.signedProduct_secondDifference_oddStep
```

### FiveUP.TrackA.GeometricWitnessV090 (24 reports)

```text
FiveUP.TrackA.GeometricWitnessV090.mem_witnessRadii_iff
FiveUP.TrackA.GeometricWitnessV090.mem_blockedRadii_iff
FiveUP.TrackA.GeometricWitnessV090.witnessRadii_eq_v56
FiveUP.TrackA.GeometricWitnessV090.blockedRadii_eq_v56
FiveUP.TrackA.GeometricWitnessV090.blockedRadii_eq_v58Proper
FiveUP.TrackA.GeometricWitnessV090.blockedRadii_eq_v58RawCovered
FiveUP.TrackA.GeometricWitnessV090.witness_blocked_cover
FiveUP.TrackA.GeometricWitnessV090.witness_blocked_disjoint
FiveUP.TrackA.GeometricWitnessV090.native_radius_card_split
FiveUP.TrackA.GeometricWitnessV090.witnessProducts_eq_v56
FiveUP.TrackA.GeometricWitnessV090.mem_witnessProducts_iff
FiveUP.TrackA.GeometricWitnessV090.mem_blockedProducts_iff
FiveUP.TrackA.GeometricWitnessV090.product_image_cover
FiveUP.TrackA.GeometricWitnessV090.product_image_disjoint
FiveUP.TrackA.GeometricWitnessV090.card_witnessProducts
FiveUP.TrackA.GeometricWitnessV090.card_blockedProducts
FiveUP.TrackA.GeometricWitnessV090.mem_witnessEndpointPairs_iff
FiveUP.TrackA.GeometricWitnessV090.card_witnessEndpointPairs
FiveUP.TrackA.GeometricWitnessV090.allBlockedNative_iff_v56
FiveUP.TrackA.GeometricWitnessV090.allBlockedNative_iff_witness_empty
FiveUP.TrackA.GeometricWitnessV090.allBlockedNative_iff_v58ProperFull
FiveUP.TrackA.GeometricWitnessV090.allBlockedNative_iff_perfectAntiShield
FiveUP.TrackA.GeometricWitnessV090.countercaseTargetsNative_eq_v56
FiveUP.TrackA.GeometricWitnessV090.countercaseTargetsNative_eq_v58
```

### FiveUP.TrackA.GeometricStrikeV091 (16 reports)

```text
FiveUP.TrackA.GeometricStrikeV091.properZeroPhase_iff_strike
FiveUP.TrackA.GeometricStrikeV091.properPairZeroPhase_iff_rayStrike
FiveUP.TrackA.GeometricStrikeV091.properZeroPhase_self_false
FiveUP.TrackA.GeometricStrikeV091.mem_blockedRadii_iff_properPhase
FiveUP.TrackA.GeometricStrikeV091.mem_rawRayPrime_iff_properPhase
FiveUP.TrackA.GeometricStrikeV091.rawFiber_nonempty_iff_blockedRadii
FiveUP.TrackA.GeometricStrikeV091.selectedLpf_properZeroPhase
FiveUP.TrackA.GeometricStrikeV091.selectedLpf_mem_rawFiber
FiveUP.TrackA.GeometricStrikeV091.blockedOwnerKey_eq_selectedLpf
FiveUP.TrackA.GeometricStrikeV091.blockedOwnerKey_ne_none
FiveUP.TrackA.GeometricStrikeV091.blocked_card_eq_ownerFiber_sum
FiveUP.TrackA.GeometricStrikeV091.rawRayPrime_card_eq_blocked_add_excess
FiveUP.TrackA.GeometricStrikeV091.rawRayPrime_witness_balance
FiveUP.TrackA.GeometricStrikeV091.rawRayPrime_witnessProduct_balance
FiveUP.TrackA.GeometricStrikeV091.allBlocked_rawRayPrime_balance
FiveUP.TrackA.GeometricStrikeV091.selectedOwner_wave_reconstruct
```

### FiveUP.TrackA.GeometricContinuanceV092 (17 reports)

```text
FiveUP.TrackA.GeometricContinuanceV092.transport_physical
FiveUP.TrackA.GeometricContinuanceV092.transport_lower
FiveUP.TrackA.GeometricContinuanceV092.transport_upper
FiveUP.TrackA.GeometricContinuanceV092.transport_product
FiveUP.TrackA.GeometricContinuanceV092.transport_product_parabola
FiveUP.TrackA.GeometricContinuanceV092.carried_subset_new
FiveUP.TrackA.GeometricContinuanceV092.entrant_mem_iff
FiveUP.TrackA.GeometricContinuanceV092.carried_or_entrant
FiveUP.TrackA.GeometricContinuanceV092.transport_lower_wave_address
FiveUP.TrackA.GeometricContinuanceV092.transport_upper_mod
FiveUP.TrackA.GeometricContinuanceV092.transport_lower_properPhase_iff
FiveUP.TrackA.GeometricContinuanceV092.transport_upper_properPhase
FiveUP.TrackA.GeometricContinuanceV092.transport_properPairPhase
FiveUP.TrackA.GeometricContinuanceV092.transport_raw_incidence
FiveUP.TrackA.GeometricContinuanceV092.transport_raw_incidence_qstep
FiveUP.TrackA.GeometricContinuanceV092.transport_blocked_of_aligned_phase
FiveUP.TrackA.GeometricContinuanceV092.transport_upper_wave_reconstruct
```

### FiveUP.TrackA.GeometricInverseV093 (21 reports)

```text
FiveUP.TrackA.GeometricInverseV093.secant_hits_lower
FiveUP.TrackA.GeometricInverseV093.secant_hits_upper
FiveUP.TrackA.GeometricInverseV093.secant_factorization
FiveUP.TrackA.GeometricInverseV093.secant_intersections_iff
FiveUP.TrackA.GeometricInverseV093.sheared_parabola_vertex
FiveUP.TrackA.GeometricInverseV093.sheared_secant_level
FiveUP.TrackA.GeometricInverseV093.diagonal_tangent_deficit
FiveUP.TrackA.GeometricInverseV093.retained_source_secant_pivot
FiveUP.TrackA.GeometricInverseV093.retained_source_pivot_fixed
FiveUP.TrackA.GeometricInverseV093.product_parabola_chord_difference
FiveUP.TrackA.GeometricInverseV093.product_parabola_chord_deficit
FiveUP.TrackA.GeometricInverseV093.mem_radiusClass_iff
FiveUP.TrackA.GeometricInverseV093.mem_productClass_iff
FiveUP.TrackA.GeometricInverseV093.productClass_eq_radiusImage
FiveUP.TrackA.GeometricInverseV093.card_productClass
FiveUP.TrackA.GeometricInverseV093.prime_radiusClass_eq_witness
FiveUP.TrackA.GeometricInverseV093.prime_productClass_eq_witness
FiveUP.TrackA.GeometricInverseV093.nonprime_radiusClass_eq_blocked
FiveUP.TrackA.GeometricInverseV093.nonprime_productClass_eq_blocked
FiveUP.TrackA.GeometricInverseV093.physical_secant_hits_endpoints
FiveUP.TrackA.GeometricInverseV093.physical_secant_pivot
```
