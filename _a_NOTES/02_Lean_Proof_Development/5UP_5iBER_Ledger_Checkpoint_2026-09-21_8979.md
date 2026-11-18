# 5UP / 5iBER / FiberSpace — Ledger Checkpoint

**Date:** 2026-09-21  
**Branch/working kernel:** FiberSpace current physical-telescope line  
**Purpose:** Quick resumable checkpoint after completion of the prime-denominator, midpoint, first-owner, and cumulative owner-union bridges.

## 1. Newly compiled modules

| Module | Reported build | Status |
|---|---:|---|
| `PrimeDenominatorAnchor.lean` | 8,950 jobs | FORMALIZED_COMPILED |
| `PrimeDenominatorPairedPhase.lean` | 8,951 jobs | FORMALIZED_COMPILED |
| `PartitionAnchorCollision.lean` | 8,965 jobs | FORMALIZED_COMPILED |
| `PartitionMidpointBridge.lean` | 8,952 jobs | FORMALIZED_COMPILED |
| `PairedFirstOwnerBridge.lean` | 8,978 jobs | FORMALIZED_COMPILED |
| `LPFPhysicalOwnerUnion.lean` | 8,979 jobs | FORMALIZED_COMPILED |

For the reported critical theorems, `#print axioms` shows only the accepted Lean/Mathlib foundations:

```text
[propext, choice, Quot.sound]
```

No `sorryAx` appeared in the successful final reports supplied for these modules.

## 2. Exact bridge now in the kernel

The new formal chain is:

```text
prime-denominator Partition anchors
        ↓
paired modular phase modulo sign
        ↓
Partition one-cell defect = FiberSpace localRayCount - 1
        ↓
Partition witness distance = midpoint-offset distance
        ↓
physical first-owner set = stageNewHitsOdd
        ↓
|first-owner set| = physicalNewHitsOdd = N_p
        ↓
first-owner stage uniqueness / disjointness
        ↓
cumulative physical owner unions
```

The key first-owner identity is now formal:

\[
N_p
=
|\operatorname{pairedFirstOwnerSet}(M,p)|.
\]

The cumulative-union layer now gives the subtraction-free stage identity for active odd stages:

\[
\boxed{
U_{\le p}=U_{<p}+N_p.
}
\]

It also identifies the prior owner union as the complement of the pre-stage survivor set inside the parity-valid midpoint universe, giving:

\[
\boxed{
U_{<p}+S_p
=
|\Omega_M|
=
\left\lfloor\frac{M-1}{2}\right\rfloor.
}
\]

These identities put both variable terms in

\[
\Delta_p=pN_p-\nu_pS_p
\]

into exact owner-union language.

## 3. Frozen physical proof spine

Retain the current exact physical telescope as the terminal interface:

\[
|Goldbach(M)|=A(M)-D(M),
\]

and therefore

\[
\boxed{
|Goldbach(M)|>0\iff D(M)<A(M).
}
\]

The final objective remains a uniform proof of:

\[
\boxed{D(M)<A(M).}
\]

## 4. Legacy-route review correction

The historical CRT-anchor capstones (`FiberSpaceTerminal`, `FiberSpaceMasterTheorem`, `FiberSpaceUnconditional`) should be treated as **conditional reduction theorems**, because their terminal extraction retains an explicit `h_bridge` premise. Comments describing those results as already unconditional should not be used as status claims.

Likewise, raw `ZRayCapacity` prefix/tail bounds remain valid scaffolding but are too coarse for the final closure because they bound new hits using all possible raw ray intercepts and therefore discard prior-owner overlap information.

The direct-reserve/certificate line must not be used as an independent positivity proof when the reserve is defined using the final survivor count itself.

## 5. Current proof-critical direction

Do **not** return to phase-shifted CRT closure or raw-ray capacity as the primary terminal argument.

The current direction is:

```text
PairedFirstOwnerBridge              [compiled]
        ↓
LPFPhysicalOwnerUnion               [compiled]
        ↓
generic finite Bonferroni
        ↓
LPFAffineCosetResidues
        ↓
LPFCRTCosetIntersections
        ↓
physical T4/T5 specialization
        ↓
OwnerRefinedGeometricBound
        ↓
sharper N_p / Δ_p bounds
        ↓
physical weighted discrepancy
        ↓
D(M) < A(M)
```

Mathematical target at the overlap layer:

\[
T_{4,<p}\le U_{<p},
\qquad
U_{\le p}\le T_{5,\le p},
\]

hence

\[
\boxed{
N_p+T_{4,<p}\le T_{5,\le p}.
}
\]

This is the proposed route to replace the coarse raw-ray ceiling with a first-owner/overlap-aware bound.

## 6. 5UP / 5iBER terminology to preserve

- **5UP** remains the unbounded umbrella framework.
- **Procession** = indexed typed arithmetic state map.
- **5UP Numeric Signature** = compatible procession states over a declared base.
- **5iBER** = **5UP Indexed Bundle of Embedded Relations**.
- **OMC** = **Omega-Modular-Complement**, retained for source-prime/complement/owner construction.
- **19UP** is a historical/experimental integrated configuration, not a declaration of exactly 19 permanent dimensions.
- Quotient/residual coordinates remain intrinsic arithmetic fields; do not redefine the modulo-1 field as a scale/exponent field.
- Affine modular/coset structure should be modeled additively: obstruction layers are translates of modular kernels; cosets classify overlap rather than eliminate it.

## 7. Immediate next file

Recommended next module:

```text
LPFPhysicalBonferroni.lean
```

First prove the finite combinatorial Bonferroni inequality abstractly, independent of CRT. Then specialize it to the exact physical owner layers and use affine CRT/coset modules to evaluate the intersection terms.

## 8. Provenance requirement

For the next preserved V5+ checkpoint, record together:

- exact `.lean` source files;
- build log;
- `#print axioms` output;
- Lean version;
- Mathlib revision;
- SHA-256 for each source;
- grep audit for `sorry`, `admit`, project-added `axiom`, `by decide`, `native_decide`;
- branch/source snapshot identifier.

Build-job counts alone are not sufficient provenance.
