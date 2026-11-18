# FiberSpace-Oct6_Combined
## Composite Geometry / Signature API Extension Specification

**Date:** 2026-10-06  
**Target kernel:** `Lean4_Workspace/FiberSpace-Oct6_Combined`  
**Lean toolchain observed:** `leanprover/lean4:v4.35.0-rc3`  
**Current Lean service:** `murhpc-api-v1`, service version `0.1.0`  
**Python distribution:** `0.1.1` relocation-aware wrapper

## 1. Existing API status

The current API is healthy and intentionally narrow. It exposes:

- `health`
- `bezout`
- `affine_bounds`
- `paired_family`
- `family_point`
- `family_page`
- `parameter_at`
- `parameter_index`

Its Lean arithmetic adapter is based on paired-owner coordinates/bounds. The service explicitly does not claim primality or first ownership at runtime.

This is a good boundary and should be preserved.

## 2. Relevant kernel modules already present

The combined kernel already has useful ingredients:

- `ExponentFiber.lean`
  - `exponentStack`
  - `exponentLayer`
  - `pow_dvd_of_succ_pow_dvd`
  - `VerticalShieldDepth`
- `UnitModularExponentFiber.lean`
  - bounded exponent stacks/layers
  - `exponentIncidence`
  - `ownerExponentFiber`
- `ModularSignatureKernelOperations.lean`
  - canonical quotient/remainder reconstruction and arithmetic
- `SquareRootBridge.lean`
  - natural/real square-root bridge

These should be reused rather than duplicated.

## 3. New proof-facing core module

Recommended additive module:

```text
CompositeSignatureCore.lean
```

This module should define exact factor-shape invariants from an exponent list
`es : List Nat`.

Recommended definitions:

```text
bigOmega(es)              = sum es
smallOmega(es)            = length es
tauFromExponents(es)      = product (e+1)
zeroSurplus(es)           = tau - 2 - omega
squareDivisorCount(es)    = product (floor(e/2)+1)
divisorDepthCoeffs(es)    = coefficients of product (1+t+...+t^e)
centralDepth(es)          = bigOmega(es) / 2
centralCapacity(es)       = divisorDepthCoeffs(es)[centralDepth]
```

Require positive exponent entries for factorization semantics.

## 4. First exact theorem targets

### T1. Polynomial coefficient semantics

For exponent vector `e₁,...,eᵣ`,

\[
D(t)=\prod_i(1+t+\cdots+t^{e_i})
\]

has coefficient `j` equal to the number of exponent choices

\[
(f_1,\ldots,f_r),\quad 0\le f_i\le e_i,
\]

with

\[
\sum_i f_i=j.
\]

This is the abstract divisor-depth theorem and does not depend on prime labels.

### T2. Palindromicity

\[
[t^j]D(t)=[t^{\Omega-j}]D(t).
\]

This supplies the exact pairing of divisor-depth layers around the midpoint.

### T3. Even midpoint

If

\[
\Omega=2m,
\]

then depth `m` is an exact central layer.

### T4. Odd midpoint pair

If

\[
\Omega=2m+1,
\]

then the two central layers are `m` and `m+1`, and palindromicity gives equal cardinality.

### T5. Tau identity

\[
\sum_j [t^j]D(t)
=
D(1)
=
\prod_i(e_i+1)
=
\tau.
\]

### T6. Square-divisor formula

\[
S_\square
=
\prod_i\left(\lfloor e_i/2\rfloor+1\right).
\]

### T7. Zero-surplus interpretation

For a genuine prime factorization,

\[
\Sigma_0=\tau-2-\omega
\]

is the number of proper composite divisors.

### T8. Rail-depth bound

For a genuine prime factorization with least prime `p` and total depth `k`,

\[
p^k\le n.
\]

This can bridge to the existing exponent-fiber stack.

## 5. Runtime API design

Do **not** make generic `factor(n)` a required operation.

For very large research inputs, Python already knows the exact factorization because the samples are constructed from known factors. Lean should verify and derive from supplied data.

### Operation A: `exponent_signature`

Input:

```json
{
  "exponents": ["7", "2", "2"]
}
```

Output:

```json
{
  "Omega": "11",
  "omega": "3",
  "tau": "72",
  "zero_surplus": "67",
  "square_divisor_count": "16",
  "parity": "odd",
  "central_depth": "5",
  "central_capacity": "9",
  "depth_coefficients": ["1", "..."]
}
```

This operation needs no primality claims.

### Operation B: `factored_composite_profile`

Input:

```json
{
  "factors": [
    {"base": "101", "exponent": "7"},
    {"base": "103", "exponent": "2"},
    {"base": "107", "exponent": "2"}
  ]
}
```

Recommended checks:

- bases >= 2;
- exponents >= 1;
- bases distinct;
- optionally bases strictly increasing;
- reconstruct `n = product base^exponent`.

Return:

- reconstructed `n`;
- exponent signature from Operation A;
- least supplied base;
- geometric `W = 2(n + least_base)`;
- `least_base^Omega <= n`;
- `primality_checked: false` unless an explicit checked mode is later added.

This preserves the current service's careful distinction between arithmetic and primality/ownership claims.

### Operation C: `depth_polynomial`

Optional separate operation if `exponent_signature` output becomes too large.

Input exponent list; return only:

- degree `Omega`;
- coefficient count;
- central coefficient(s);
- optional paged coefficient slice.

For large Omega, paging is preferable to returning the entire vector on every request.

## 6. Square-pair API

Defer this to a second API extension.

A generic exact closest-factor operation can be expensive when tau is large.

If added, use supplied factors and return exact integer data:

```text
A
B
A*B
gap = B-A
balance_square_num = A^2
balance_square_den = n
```

Avoid making `Real.sqrt` or floating-point beta part of the trusted runtime protocol.

The exact rational quantity

\[
\beta^2=A^2/n
\]

contains the same ordering information as beta and is kernel-friendly.

## 7. Python client additions

Recommended methods:

```python
api.exponent_signature(exponents)
api.factored_composite_profile(factors)
api.depth_polynomial(exponents, offset=0, limit=...)
```

Add dataclasses for the compact outputs.

Keep the existing persistent JSON-lines transport, CPU/RSS caps, project fingerprint verification, and relocation verification unchanged.

## 8. API versioning

Recommended:

```text
Lean service protocol: murhpc-api-v1
service version: 0.2.0
Python package: 0.2.0
```

The protocol can remain `v1` because this is additive, but bump the service/API version so receipts pin the new surface.

`health()` should add:

```text
scope = "paired_factor_arithmetic+composite_signature"
```

and list the new operations.

## 9. Audit requirements

The integration should preserve the existing no-`sorry` standard and produce:

- build success;
- axiom report for every new theorem;
- interpreter protocol tests;
- source hashes / relocation receipt update;
- regression checks showing all existing 319 protocol checks still pass;
- new checks for V2/V3/V6 canonical examples.

Minimum canonical API tests:

```text
[1,1]       -> Omega=2, omega=2, tau=4, Sigma0=0, Ssquare=1
[2]         -> Omega=2, omega=1, tau=3, Sigma0=0, Ssquare=2
[2,1]       -> Omega=3, omega=2, tau=6, Sigma0=2, Ssquare=2
[1,1,1]     -> Omega=3, omega=3, tau=8, Sigma0=3, Ssquare=1
[7,2,2]     -> Omega=11, omega=3, tau=72, Sigma0=67, Ssquare=16, central=9
[5,5,1]     -> Omega=11, omega=3, tau=72, Sigma0=67, Ssquare=9, central=11
[11,3,3,3]  -> Omega=20, omega=4, tau=768, Sigma0=762, Ssquare=48, central=64
[7,7,5,1]   -> Omega=20, omega=4, tau=768, Sigma0=762, Ssquare=48, central=78
```

## 10. Recommended integration order

1. Add `CompositeSignatureCore.lean`.
2. Compile and axiom-audit it independently.
3. Add `MURHPCPythonAPIComposite.lean` as a thin adapter.
4. Extend `MURHPCPythonAPIService.lean` dispatch.
5. Extend Python models/client.
6. Update fingerprints/relocation receipts.
7. Run old API regression suite.
8. Run new composite-signature protocol suite.
9. Only then add square-pair/geometry operations.

This gives us enough API surface to test the new formal lemmas without making the API responsible for difficult integer factorization.
