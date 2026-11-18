# 5UP / FiberSpace Kernel API Guide — Accepted C4 Fix2

**Date:** 2026-10-06 (America/Phoenix)  
**Working checkout:** `~/Fork/FiberSpaceCombined`  
**Accepted checkpoint:** **C4 `1.0.0-Fix2`** over accepted C3b Fix3  
**Canonical Lean sources:** **417**  
**Lean toolchain:** `leanprover/lean4:v4.35.0-rc3`  
**Public JSON protocol:** `murhpc-api-v1`  
**Lean service / Python distribution:** `0.1.0 / 0.1.1`

This is the developer-facing interface guide for scripts and Lean modules that need to call the accepted 5UP/FiberSpace kernel.

> **Compatibility boundary:** the accepted kernel is ahead of the public Python protocol. The public `murhpc-api-v1` service still exposes eight paired-factor arithmetic operations and reports `ownership_checked = false`. C2b/C3b owner/query layers and C4 signed QR/Shear layers are accepted in Lean but are not new public v1 service operations.

C4 acceptance passed **1,686 combined foundation reports, 782 API+C2b+C3a+C3b+C4 reports, 2,970 Shear checks, 2,426 query checks, 3,060 owner checks, 319 public API checks, and the guarded Python client**.

---

## 1. Interface map

| Layer | Status | Entry point | Main use |
|---|---|---|---|
| Public Python client | stable accepted API | `from murhpc_api import LeanHPC` | External paired-family arithmetic |
| Raw JSON-lines service | stable accepted API | `lake env lean --run API/Lean/MURHPCPythonAPIService.lean` | Custom clients / protocol testing |
| C2b owner masks | accepted Lean | `import MURHPCPairedOwnerBounds.Masks` | Exact first-owner residue masks |
| C3b finite queries | accepted Lean | `import MURHPCPairedOwnerBounds.OwnerQueries` | Exact clipped owner-window counts |
| C3b fiber bridge | accepted Lean | `import MURHPCPairedOwnerBounds.QueryFiber` | Row/radius/cofactor cardinality bridge |
| C4 signed QR | accepted Lean | `import MURHPCSignatureArithmetic.SignedQR` | Canonical signed quotient/residual arithmetic |
| C4 Shear | accepted Lean | `import MURHPCPairedOwnerCoordinates.ShearWave` | Rays, inverse phases, residual fibers |
| C4 natural bridge | accepted Lean | `import MURHPCSignatureArithmetic.ShearBridge` | Natural modular signature ↔ signed Shear |
| C4 umbrella | accepted Lean | `import MURHPCPairedOwnerBounds.Shear` | Load the C4 signed surface together |
| Owner/query/Shear smoke protocols | acceptance harness | generated smoke executables | Regression testing only; not public v1 |

---

## 2. Quick start: Python

Install the accepted client wheel:

```bash
python3 -m pip install --no-deps \
  ~/Fork/FiberSpaceCombined/API/dist/murhpc_api-0.1.1-py3-none-any.whl
```

Run the shipped example:

```bash
python3 ~/Fork/FiberSpaceCombined/API/example_api.py \
  ~/Fork/FiberSpaceCombined
```

Minimal client:

```python
from pathlib import Path
from murhpc_api import LeanHPC

project = Path("~/Fork/FiberSpaceCombined").expanduser()

with LeanHPC(project, backend="interpreter") as api:
    print(api.health())
    print(api.bezout(3, 5))
    family = api.paired_family(28, 3, 5, a0=1, b0=5)
    print(family)
    for point in api.iter_family(28, 3, 5, a0=1, b0=5):
        print(point)
```

The accepted Python models are:

```text
Bezout(q, s, gcd, u, v, identity)
Bounds(lower, upper, count)
Family(branch, E, M, q, s, a0, b0, endpoint_step, lower, upper,
       count, k_parity, index_parity, first_odd_k, odd_count,
       ownership_checked)
Point(k, a, b, left, right, radius, index, physical, odd, odd_physical)
Page(family, offset, total, points, next_offset)
```

Exceptions:

- `LeanAPIError`: a request was rejected by Lean.
- `ProtocolError`: protocol/version/request-id/result-shape failure.
- `BackendError`: receipt/fingerprint/startup/timeout/RSS/process failure.

---

## 3. Public service contract

The public client owns one persistent Lean process. Transport is serialized JSON Lines over stdin/stdout. There is **no HTTP server, no network port, and no independent Python arithmetic fallback**.

Accepted `health` response:

```json
{
  "id": "1",
  "ok": true,
  "protocol": "murhpc-api-v1",
  "result": {
    "backend": "lean",
    "kernel_checkpoint": "v8_CP2a_Fix1",
    "operations": [
      "health",
      "bezout",
      "affine_bounds",
      "paired_family",
      "family_point",
      "family_page",
      "parameter_at",
      "parameter_index"
    ],
    "ownership_checked": false,
    "scope": "paired_factor_arithmetic",
    "version": "0.1.0"
  }
}
```

The `operations` array in `health` is authoritative for the public `murhpc-api-v1` surface.

### Integer contract

The client:

- accepts Python `int` only; `bool` and `float` are rejected;
- accepts at most 128 decimal digits per input integer;
- serializes integers as decimal strings;
- validates response integers as canonical decimal strings;
- rejects response integer strings above 1,024 characters;
- caps one public request frame at 4,096 bytes.

### Public-client resources

Current `LeanHPC` source enforces Linux + `/proc`, `taskset`, up to 6 CPUs, `LEAN_NUM_THREADS=6`, `OMP_NUM_THREADS=6`, an **8,000,000,000 byte** aggregate process-group RSS cap, and a four-hour session cap.

This is distinct from the **C4 acceptance gate**, which was authorized at 12 GB. C4 did not modify the public client/service bytes.

---

## 4. Public `murhpc-api-v1` operations

### `health`

```python
api.health()
```

### `bezout(q, s)`

```python
api.bezout(3, 5)
```

Exact accepted example response:

```json
{
  "id": "2",
  "ok": true,
  "protocol": "murhpc-api-v1",
  "result": {
    "gcd": "1",
    "identity": "1",
    "q": "3",
    "s": "5",
    "u": "2",
    "v": "-1"
  }
}
```

### `affine_bounds(lower, upper, c, d)`

```python
api.affine_bounds(lower, upper, c, d)
```

Returns `Bounds(lower, upper, count)`.

### `paired_family(E, q, s, *, a0=None, b0=None)`

```python
family = api.paired_family(30, 3, 5, a0=-10, b0=12)
```

`a0` and `b0` must be supplied together or omitted together. When omitted, the Lean service selects its accepted default origin. The returned public `Family.ownership_checked` field remains `false`.

### `family_point(E, q, s, k, *, a0=None, b0=None)`

Evaluates one affine-family parameter and returns cofactors/endpoints/radius plus physical and odd-physical flags.

### `family_page(...)`

```python
page = api.family_page(
    30, 3, 5,
    offset=0,
    limit=256,
    odd_only=True,
    a0=-10,
    b0=12,
)
```

The client validates the exact page fields and rejects a backend page containing more than 4,096 points.

### `iter_family(...)`

This is a Python convenience iterator, not a separate Lean operation. It repeatedly calls `family_page` and refuses a non-advancing `next_offset`.

### `parameter_at(lower, n)` / `parameter_index(lower, k)`

```python
k = api.parameter_at(-100, 19)       # -81
i = api.parameter_index(-100, -81)   # 19
```

These form the accepted signed-index coordinate round trip.

---

## 5. Raw JSON-lines protocol

Start the service:

```bash
cd ~/Fork/FiberSpaceCombined
lake env lean --run API/Lean/MURHPCPythonAPIService.lean
```

Request:

```json
{
  "protocol": "murhpc-api-v1",
  "id": "2",
  "op": "bezout",
  "args": {
    "q": "3",
    "s": "5"
  }
}
```

Success:

```json
{
  "id": "2",
  "ok": true,
  "protocol": "murhpc-api-v1",
  "result": {
    "gcd": "1",
    "identity": "1",
    "q": "3",
    "s": "5",
    "u": "2",
    "v": "-1"
  }
}
```

Error shape:

```json
{
  "error": {
    "code": "invalid_request",
    "message": "unknown operation: unknown"
  },
  "id": "301",
  "ok": false,
  "protocol": "murhpc-api-v1"
}
```

Prefer `LeanHPC` for ordinary use because it verifies installation receipts, organized source fingerprints, toolchain/dependencies, protocol ID, response ID, and exact dataclass result fields.

---

## 6. Direct Lean integration

C2b/C3b/C4 features beyond the public service are consumed directly from Lean.

### 6.1 C2b exact owner masks

```lean
import MURHPCPairedOwnerBounds.Masks

open MURHPC.PairedOwnerMasks

#check affineStrike_iff_forbidden
#check smallerSafe_iff_primeSafe
#check ownerMask
#check ownerMask_iff_naturalOwners
#check ownedParameter_iff_bounds_reducedMask
#check sameOwnerMask
#check ownedSameParameter_iff_bounds_reducedMask
```

Principal concepts: `affineStrike`, `forbiddenResidues`, `smallerSafe`, `primeSafe`, `ownerMask`, `oddOwnerMask`, `sameOwnerMask`, `ownedParameter`, `ownedSameParameter`, and `maskPeriod`.

**Invariant:** raw divisibility and first ownership are not interchangeable.

### 6.2 C3b finite owner-prefix queries

```lean
import MURHPCPairedOwnerBounds.OwnerQueries
import MURHPCPairedOwnerBounds.QueryFiber

#check MURHPC.FiniteOwnerPrefix.prefixCount
#check MURHPC.FiniteOwnerPrefix.query
#check MURHPC.FiniteOwnerPrefix.segmentCount

#check MURHPC.PairedOwnerQueries.ownerBuildWithin
#check MURHPC.PairedOwnerQueries.sameOwnerBuildWithin
#check MURHPC.PairedOwnerQueries.ownerQuery_full
#check MURHPC.PairedOwnerQueries.sameOwnerQuery_full

#check MURHPC.PairedOwnerQueryFiber.ownerQuery_eq_radius_card
#check MURHPC.PairedOwnerQueryFiber.ownerQuery_eq_row_card
#check MURHPC.PairedOwnerQueryFiber.ownerQuery_eq_cofactor_card
```

This layer supports signed windows, clipping, exact prefix/query counts, segment-count agreement, bounded materialization with cap refusal, distinct/equal owner branches, and full-window agreement with the accepted physical fibers.

For exact inferred argument order/types, use `#check` in the accepted checkout; the declaration names above are part of the accepted C3b audit surface.

---

## 7. C4 signed quotient/residual API

```lean
import MURHPCSignatureArithmetic.SignedQR
open MURHPC.SignedQR
```

Exact core definitions:

```lean
def encode (X q : ℤ) : ℤ × ℤ := (X / q, X % q)
def decode (q : ℤ) (c : ℤ × ℤ) : ℤ := q * c.1 + c.2
def Canonical (q : ℤ) (c : ℤ × ℤ) : Prop := 0 ≤ c.2 ∧ c.2 < q

def normalize (q : ℤ) (c : ℤ × ℤ) : ℤ × ℤ :=
  (c.1 + c.2 / q, c.2 % q)

def add (q : ℤ) (c d : ℤ × ℤ) : ℤ × ℤ :=
  normalize q (c.1 + d.1, c.2 + d.2)
```

Principal theorems:

```lean
#check decode_encode
#check encode_canonical
#check canonical_unique
#check encode_decode
#check encode_of_reconstruction
#check unique_coordinate
#check normalize_eq_encode
#check encode_shift
#check residual_zero_iff
#check zero_fiber_reconstruct
#check add_encoded
```

Canonical uniqueness and canonical residual bounds use `q > 0`.

---

## 8. C4 Shear/Wave API

```lean
import MURHPCPairedOwnerCoordinates.ShearWave
open MURHPC.ShearWave
```

The accepted Wave coordinate is

```text
X = j*Gamma*W + t*W + a
(Q,rho) = SignedQR.encode X q
```

Core definitions:

```lean
def coordinate (q j Gamma W a t : ℤ) : ℤ × ℤ
def quotient   (q j Gamma W a t : ℤ) : ℤ
def residual   (q j Gamma W a t : ℤ) : ℤ
def base       (j Gamma W a : ℤ) : ℤ

def inversePhase (q u j Gamma W a rho : ℤ) : ℤ :=
  (u * (rho - base j Gamma W a)) % q

def inverseQuotient (q u v j Gamma W a rho : ℤ) : ℤ :=
  -v * (rho - base j Gamma W a)
  - W * ((u * (rho - base j Gamma W a)) / q)
```

With checked certificate `W*u + q*v = 1`, use:

```lean
#check inverse_reconstruct
#check inverse_coordinate
#check residual_iff_phase
#check residual_fiber_iff
#check phase_unique
#check inverse_ray_coordinate
```

Exact fiber law:

```text
residual = rho  iff  exists k, t = inversePhase(...) + k*q
```

Ray transport:

```text
coordinate(t + k*q) = (quotient(t) + k*W, residual(t))
```

Zero fiber:

```lean
#check zero_residual_iff
#check zero_fiber_cofactor
#check zero_fiber_phase
```

Segment transport:

```text
(j,t) -> (j+h, t-h*Gamma)
```

preserves the full signed coordinate:

```lean
#check segment_transport
#check inverse_segment_transport
```

---

## 9. C4 natural-signature bridge

```lean
import MURHPCSignatureArithmetic.ShearBridge
open MURHPC.ShearBridge

#check liftSignature
#check lift_decodes
#check lift_canonical
#check natural_encode
#check canonical_lift_roundtrip
#check natural_add
#check natural_mul
#check natural_rebase
#check natural_wave
#check coprimePhase
#check coprime_phase_exact
#check coprime_phase_unique
```

This bridges the accepted natural modular-signature API to the signed C4 coordinate. Natural coprime `(W,q)` steps reuse the accepted C2a Bézout implementation.

Convenience import:

```lean
import MURHPCPairedOwnerBounds.Shear
```

---

## 10. Acceptance-smoke operation surfaces

These were exercised in the accepted checkpoint but are **not** listed by the public `murhpc-api-v1` health response.

### Owner harness — 3,060 checks

```text
smaller_mask(c,d,q,k)
owner_mask(q,s,a0,b0,k)
same_owner_mask(q,a0,b0,k)
owner_family(M,q,s,a0,b0)
same_owner_family(M,q,a0,b0)
```

### C3b query harness — 2,426 checks

```text
finite_window(pattern,cap,stop,start,length)
owner_query(M,q,s,a0,b0,cap,stop,start,length)
same_owner_query(M,q,a0,b0,cap,stop,start,length)
```

### C4 Shear harness — 2,970 checks

```text
signed_qr(q,X,Y,k)
signed_normalize(q,Q,rho)
natural_bridge(q,N)
wave(q,j,Gamma,W,a,t,k,h)
inverse_wave(q,j,Gamma,W,a,rho,u,v,k,h)
```

Do not send these operation names to `MURHPCPythonAPIService.lean` unless a future API checkpoint explicitly promotes them.

---

## 11. Recommended stack for new proof/research modules

```text
C2b owner masks
    -> C3b exact finite owner-prefix queries
    -> C4 signed QR / Shear phase coordinate
    -> new deterministic discrepancy/capacity theorem
```

Typical imports:

```lean
import MURHPCPairedOwnerBounds.OwnerQueries
import MURHPCPairedOwnerBounds.QueryFiber
import MURHPCPairedOwnerBounds.Shear

open MURHPC.PairedOwnerMasks
open MURHPC.PairedOwnerQueries
open MURHPC.ShearWave
```

Do not reimplement signed normalization, inverse residual phases, finite prefix/rank counting, first-owner masks, or paired affine family bounds when the accepted modules already provide them.

---

## 12. Promoting a future public API operation

A Lean theorem becoming accepted does not itself make it a public Python API operation. A public extension should update together:

1. Lean service routing and exact JSON result.
2. Python client method.
3. Python result model, when appropriate.
4. Fingerprint/source inventories.
5. API axiom audit.
6. Live request/response corpus.
7. Independent reference checks.
8. Guarded client acceptance.
9. Protocol/service version if compatibility requires it.

Planned research names already discussed, but **not current public endpoints**:

```text
cofactor_forbidden_residue
cofactor_local_J
cofactor_E_step
prefixmask_rank_interval
```

---

## 13. Verification commands

```bash
cd ~/Fork/FiberSpaceCombined
lake build
lake env lean Verification/API/MURHPCPythonAPIAudit.lean
lake env lean --run API/Lean/MURHPCPythonAPIService.lean
```

C4 modules:

```bash
lake --rehash build +MURHPCSignatureArithmetic.SignedQR:leanArts
lake --rehash build +MURHPCPairedOwnerCoordinates.ShearWave:leanArts
lake --rehash build +MURHPCSignatureArithmetic.ShearBridge:leanArts
lake --rehash build +MURHPCPairedOwnerBounds.Shear:leanArts
```

---

## 14. Semantic invariants for interface users

1. Raw divisibility is not first ownership.
2. Proper obstruction is not raw endpoint divisibility.
3. Distinct-owner and equal-owner branches stay separate.
4. Signed coordinates remain signed until an explicit valid conversion.
5. C4 canonical uniqueness assumes positive modulus.
6. Inverse Shear phases use checked Bézout certificates.
7. Finite-query allocation caps are part of the contract.
8. Semantic arithmetic remains exact integer arithmetic.
9. Floating point is for timing/reporting only.
10. Acceptance-smoke operations are not silently public API operations.

---

## 15. Accepted checkpoint evidence

```text
C4 Fix2 PASS
6 C4 modules
417 canonical Lean sources
1686 combined foundation reports
782 API+C2b+C3a+C3b+C4 reports
2970 Shear checks
2426 query checks
3060 owner checks
319 public API checks
Python client PASS
```

C4 payload manifest SHA-256:

```text
69f7405b76afa62ceabbd88e2620fb621d5db1152a01b7be6e3935ce25ef727e
```

---

## 16. Source-of-truth paths

Public API:

```text
API/Lean/MURHPCPythonAPIService.lean
API/Lean/MURHPCPythonAPIArithmetic.lean
API/Python/murhpc_api/client.py
API/Python/murhpc_api/models.py
API/Python/murhpc_api/__init__.py
API/example_api.py
MURHPCPythonAPIReceipt.json
```

C2b/C3b:

```text
.../MURHPCPairedOwnerBounds/Masks.lean
.../MURHPCPairedOwnerBounds/FinitePrefix.lean
.../MURHPCPairedOwnerBounds/OwnerQueries.lean
.../MURHPCPairedOwnerBounds/QueryFiber.lean
```

C4:

```text
Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/
  MURHPCSignatureArithmetic/SignedQR.lean
  MURHPCSignatureArithmetic/ShearBridge.lean

Computational_and_Arithmetic/HPC/Paired_Owners/
  MURHPCPairedOwnerCoordinates/ShearWave.lean
  MURHPCPairedOwnerBounds/Shear.lean
```

Verification:

```text
Verification/API/MURHPCPythonAPIAudit.lean
Verification/HPC/MURHPCPairedOwnerBoundsAudit/Queries.lean
Verification/HPC/MURHPCPairedOwnerBoundsAudit/Shear.lean
```
