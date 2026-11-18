# 5UP Exact Species — ES1 native exponent prototype v0.1.0

This is the first implementation probe for the Exact Arithmetic Species branch.
It is intentionally small and does **not** modify the combined kernel.

## What it tests

- finite native prime support without using `Nat.factorization` as the canonical object;
- exact exponent multiplicity through `FiveUP.HasExactScaleDepth`;
- squarefree versus repeated-prime/squarelike predicates;
- explicit higher squarefree complex species (four or more distinct prime factors, all exponent one).

## Run against the current kernel

From the current `FiberSpaceCombined` checkout:

```bash
lake env lean ~/Downloads/5UP_ExactSpecies_ES1_v0_1_0/NativeExponentSpecies.lean
```

Adjust the path if the package is unpacked elsewhere.

## Acceptance gate

The file must compile with no `sorry`, no `native_decide`, and no custom axiom.
If an import path or current API name differs in the live checkout, return the Lean error output; the next patch should reconcile names rather than create duplicate arithmetic definitions.

## Next after a clean compile

1. prove exact exponent uniqueness;
2. construct the native total multiplicity `Omega5UP` as the sum of exact depths over `nativePrimeSupport`;
3. prove squarefree iff `Omega5UP = nativeDistinctCount`;
4. define the generic exponent-signature species key;
5. lift the unique species key to both endpoints of `midpointParitySpace`.
