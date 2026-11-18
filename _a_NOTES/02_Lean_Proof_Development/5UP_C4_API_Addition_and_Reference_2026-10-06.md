# 5UP / MUR / FiberSpace
# C4 API Addition — Signed QR, Shear/Wave Coordinates, and Integration Reference

**Local checkpoint date:** 2026-10-06 (America/Phoenix)  
**UTC acceptance date:** 2026-10-07  
**Project:** 5UP / MUR / 5iBER / FiberSpace  
**Kernel line:** `FiberSpaceCombined`  
**C4 accepted package:** `1.0.0-Fix2`  
**Status:** **C4 ACCEPTED**  
**Primary purpose:** document the addition of the C4 signed quotient/remainder and Shear API, its relationship to the accepted C1–C3b stack, and the production Lean API surface.

---

# 0. Scope and source review

This reference was prepared from three context layers:

1. the `checkpoint_2026-10-05` folder;
2. the project conversations **Review RC6 Optimizations** and **Review HPC Optimizations V2**;
3. the accepted C4 source/audit material and the later C4 acceptance checkpoint.

The `checkpoint_2026-10-05` material provides the conceptual state immediately before C4:

- exact MUR/OMC owner geometry;
- Full Modular Signature / QR state;
- PrefixMask and finite-prefix counting;
- paired-owner affine coordinates;
- Rays, WaveSets, Shears, and Lighthouse transport;
- the rule that an optimized representation may discard information only after proving the requested output is unchanged.

The relevant checkpoint references include:

- `5UP_MUR_HPC_Crossover_Research_Architecture_2026-10-05`
- `5UP_CRT_Full_Modular_Wave_Prefix_Shear_Lighthouse_Reference_2026-10-05`
- `5UP_ForReview_Lessons_Canonical_Definitions_Reference_2026-10-05`
- `MUR_OMC_Framework_Processions_Uses_Discoveries_2026-10-05`
- `5UP_Factor_Geometry_Unit_Squares_Inverse_LPF_GPF_Cube_Rails_2026-10-05`
- `5UP_Project_Overview_and_Reference_Guide_2026-10-05`

The later accepted checkpoint used for the final C4 status is:

- `5UP_HPC_Flicker_Capacity_C4_Accepted_Checkpoint_2026-10-06.md`

---

# 1. Executive summary

C4 adds the exact **signed quotient/remainder + Shear transport layer** that was missing between the accepted modular-signature API and the accepted paired-owner / PrefixMask execution stack.

The pre-C4 architecture already had:

```text
physical paired domain
        ↓
proper modular hits
        ↓
first-owner / incidence state
        ↓
paired-owner affine coordinates
        ↓
periodic masks / PrefixMask
        ↓
finite-prefix exact queries
```

C4 adds:

```text
signed canonical QR coordinate
        ↓
signed normalization / carry
        ↓
Wave QR coordinate
        ↓
inverse residual phase
        ↓
complete residual fiber
        ↓
zero-fiber / cofactor reconstruction
        ↓
segment Shear transport
        ↓
bridge back to the accepted natural Signature API
```

The integrated proof/computation stack is therefore:

```text
C1/C2/C3 owner + mask + finite-prefix layer
        ↓
C4 signed QR / Shear coordinate layer
        ↓
Flicker / finite-prefix discrepancy
        ↓
owner/cofactor arithmetic
        ↓
capacity / non-saturation theorem targets
```

C4 does **not** replace the owner, mask, query, or physical-domain APIs.

It gives those APIs a canonical signed coordinate language for:

- negative intermediate coordinates;
- exact quotient/residual reconstruction;
- residual-fiber inversion;
- zero-fiber cofactor interpretation;
- aligned segment transport;
- natural-API interoperability.

---

# 2. Why C4 was added

## 2.1 Lesson from Review RC6 Optimizations

The RC6 line established an important execution rule:

\[
\boxed{
\text{requested output determines which state may be discarded}
}
\]

The project learned to keep separate:

- owner-only state;
- full incidence/depth state;
- owner + exponent/fiber state;
- compact mask/query state.

An optimization that preserves only primality rejection can still be wrong for overlap, owner, or incidence questions.

The RC6 work therefore pushed the architecture toward typed exact state rather than a single compressed bitmap.

C4 is a direct continuation of that discipline.

It preserves the **full signed QR coordinate** rather than reducing Wave/Shear calculations to a residual-only phase label.

---

## 2.2 Lesson from Review HPC Optimizations V2

The later HPC work progressively formalized:

- paired physical-domain coordinates;
- paired-owner affine intersections;
- periodic residue masks;
- unique owner indices/fibers;
- finite-prefix exact query counts;
- owner/query API correspondence.

By C3b, the project could already count exact clipped periodic intervals.

The missing piece was a canonical coordinate layer for transformations such as:

\[
X=qQ+\rho
\]

when:

- \(X\) may be negative;
- the residual must be canonical;
- quotient carry must be explicit;
- a Wave parameter \(t\) must be recovered from a desired residual \(\rho\);
- the same physical Wave value must be transported between segments.

That gap is C4.

---

# 3. Architectural role of C4

A useful way to classify the accepted layers is:

| Layer | Responsibility |
|---|---|
| Physical paired domain | candidate/radius/endpoints |
| Owner layer | least valid owner / first obstruction |
| Periodic mask layer | recurring residue exclusions |
| PrefixMask/query layer | exact finite interval cardinality |
| **C4 SignedQR** | canonical signed \(X=qQ+\rho\) coordinate |
| **C4 ShearWave** | QR coordinates on Wave values and inverse phase |
| **C4 ShearBridge** | compatibility with the accepted natural Signature API |
| Audit/examples | executable proof checks and API inventory |

C4 is therefore a **coordinate and transport API**, not a new sieve semantics.

---

# 4. C4 mathematical model

## 4.1 Signed canonical QR state

For positive modulus \(q\),

\[
\boxed{
X=qQ+\rho,
\qquad
0\le \rho<q.
}
\]

C4 represents the coordinate as

\[
\boxed{
(Q,\rho)
=
\left(
X/q,\;
X\bmod q
\right)
}
\]

using Lean integer division/remainder semantics.

The canonical predicate is:

\[
\boxed{
\operatorname{Canonical}(q,(Q,\rho))
\iff
0\le\rho<q.
}
\]

This works uniformly for positive and negative \(X\).

Example:

\[
-1 = 5(-1)+4
\]

so:

\[
\boxed{
\operatorname{encode}(-1,5)=(-1,4).
}
\]

---

## 4.2 Wave coordinate

C4 operates on the accepted paired-owner Wave coordinate:

\[
\boxed{
X
=
j\Gamma W+a+tW.
}
\]

Equivalently,

\[
X=(j\Gamma+t)W+a.
\]

The C4 Wave coordinate at modulus \(q\) is:

\[
\boxed{
\operatorname{coordinate}(q,j,\Gamma,W,a,t)
=
\operatorname{SignedQR.encode}(X,q).
}
\]

Its projections are:

\[
\boxed{
Q=\operatorname{quotient}(\cdots)
}
\]

and

\[
\boxed{
\rho=\operatorname{residual}(\cdots).
}
\]

The base value is the \(t=0\) Wave value:

\[
\boxed{
B=j\Gamma W+a.
}
\]

---

# 5. Inverse Wave phase

Assume a Bézout certificate

\[
\boxed{
Wu+qv=1.
}
\]

For a desired canonical residual \(\rho\), define

\[
\boxed{
t_0
=
u(\rho-B)\bmod q.
}
\]

C4 calls this:

```lean
inversePhase q u j Gamma W a rho
```

The corresponding quotient is:

\[
\boxed{
Q_0
=
-v(\rho-B)
-
W\left\lfloor\frac{u(\rho-B)}q\right\rfloor.
}
\]

C4 calls this:

```lean
inverseQuotient q u v j Gamma W a rho
```

The exact reconstruction theorem is:

\[
\boxed{
\operatorname{waveValue}(j,\Gamma,W,a,t_0)
=
qQ_0+\rho.
}
\]

Thus C4 does not merely find the correct residue class.

It reconstructs the **full canonical QR coordinate**.

---

# 6. Complete residual fiber

If \(t_0\) is the canonical phase for residual \(\rho\), then all Wave parameters with that residual are:

\[
\boxed{
t=t_0+kq,
\qquad
k\in\mathbb Z.
}
\]

C4 proves:

\[
\boxed{
\operatorname{residual}(\cdots,t)=\rho
\iff
\exists k,\;
t=t_0+kq.
}
\]

Along that ray:

\[
\boxed{
Q=Q_0+kW
}
\]

while

\[
\boxed{
\rho\text{ remains fixed}.
}
\]

This is the exact C4 Ray law:

\[
\boxed{
(t,Q,\rho)
\mapsto
(t+kq,\;Q+kW,\;\rho).
}
\]

---

# 7. Zero fibers and cofactor reconstruction

The residual-zero condition is:

\[
\boxed{
\rho=0
\iff
q\mid X.
}
\]

On a zero fiber,

\[
\boxed{
X=qQ.
}
\]

Therefore the quotient coordinate is the exact cofactor.

C4 packages this as:

```lean
zero_residual_iff
zero_fiber_cofactor
zero_fiber_phase
```

This is especially important for the MUR/OMC owner geometry because a modular zero event now has an exact signed cofactor coordinate attached to it.

---

# 8. Segment Shear transport

C4 proves the exact segment transform

\[
\boxed{
(j,t)
\mapsto
(j+h,\;t-h\Gamma).
}
\]

Under this transformation:

\[
\boxed{
\operatorname{waveValue}
(j+h,\Gamma,W,a,t-h\Gamma)
=
\operatorname{waveValue}
(j,\Gamma,W,a,t).
}
\]

Therefore the complete QR coordinate is unchanged:

\[
\boxed{
\operatorname{coordinate}
(q,j+h,\Gamma,W,a,t-h\Gamma)
=
\operatorname{coordinate}
(q,j,\Gamma,W,a,t).
}
\]

This is the formal C4 **Shear transport theorem**.

For inverse phases:

\[
\boxed{
t_0(j+h)
=
\bigl(t_0(j)-h\Gamma\bigr)\bmod q.
}
\]

This is the exact arithmetic basis for transporting phase information between aligned Wave segments.

---

# 9. Natural Signature API bridge

The accepted pre-C4 signature API uses natural-number signatures.

C4 introduces signed coordinates over \(\mathbb Z\), but it does not fork the arithmetic model.

`MURHPC.ShearBridge` proves exact compatibility.

If:

```lean
c : MURHPC.Signature
```

then:

```lean
liftSignature c : ℤ × ℤ
```

casts the accepted natural signature to the signed coordinate.

C4 proves compatibility for:

- decode;
- canonicality;
- encode;
- round trip;
- addition;
- multiplication;
- rebase;
- Wave encoding.

For natural coprime \(W,q\), C4 also reuses the accepted C2a Bézout implementation to construct the inverse phase certificate.

Thus the signed API and the accepted natural API are two representations of the same arithmetic state.

---

# 10. Production import

The intended C4 import entry point is:

```lean
import MURHPCPairedOwnerBounds.Shear
```

That module imports:

```lean
import MURHPCSignatureArithmetic.SignedQR
import MURHPCPairedOwnerCoordinates.ShearWave
import MURHPCSignatureArithmetic.ShearBridge
```

Use the umbrella import for normal downstream C4 consumers.

Use individual imports only when deliberately minimizing dependencies.

---

# 11. Namespace map

The production C4 API is organized into three namespaces.

| Namespace | Role |
|---|---|
| `MURHPC.SignedQR` | signed canonical quotient/remainder arithmetic |
| `MURHPC.ShearWave` | Wave coordinate, inverse phase, rays, zero fibers, segment transport |
| `MURHPC.ShearBridge` | bridge to accepted natural `MURHPC.Signature` arithmetic |

A fourth namespace:

```lean
MURHPC.ShearExamples
```

contains validation/example theorems and is not the main production API.

---

# 12. API reference — `MURHPC.SignedQR`

## 12.1 Core data operations

### `encode`

```lean
def encode (X q : ℤ) : ℤ × ℤ
```

Returns:

\[
(X/q,\;X\bmod q).
\]

---

### `decode`

```lean
def decode (q : ℤ) (c : ℤ × ℤ) : ℤ
```

Returns:

\[
q\,c.1+c.2.
\]

---

### `Canonical`

```lean
def Canonical (q : ℤ) (c : ℤ × ℤ) : Prop
```

Definition:

\[
0\le c.2<q.
\]

---

## 12.2 Reconstruction and uniqueness

### `decode_encode`

```lean
theorem decode_encode (X q : ℤ) :
  decode q (encode X q) = X
```

Exact signed QR reconstruction.

---

### `encode_canonical`

```lean
theorem encode_canonical {q : ℤ} (hq : 0 < q) (X : ℤ) :
  Canonical q (encode X q)
```

Encoded residual is canonical for positive modulus.

---

### `canonical_unique`

```lean
theorem canonical_unique {q : ℤ} (hq : 0 < q)
  {c d : ℤ × ℤ}
  (hc : Canonical q c)
  (hd : Canonical q d)
  (h : decode q c = decode q d) :
  c = d
```

Canonical signed QR coordinates are unique.

---

### `encode_decode`

```lean
theorem encode_decode {q : ℤ} (hq : 0 < q)
  {c : ℤ × ℤ}
  (hc : Canonical q c) :
  encode (decode q c) q = c
```

Canonical coordinate round trip.

---

### `encode_of_reconstruction`

```lean
theorem encode_of_reconstruction
  {X q Q rho : ℤ}
  (hq : 0 < q)
  (hX : X = q * Q + rho)
  (hr : 0 ≤ rho ∧ rho < q) :
  encode X q = (Q, rho)
```

Primary theorem for proving a proposed QR pair is the canonical coordinate.

---

### `encode_injective`

```lean
theorem encode_injective (q : ℤ) :
  Function.Injective (fun X => encode X q)
```

Signed encoding is injective.

---

### `unique_coordinate`

```lean
theorem unique_coordinate {q : ℤ} (hq : 0 < q) (X : ℤ) :
  ∃! c : ℤ × ℤ,
    Canonical q c ∧ decode q c = X
```

Every signed integer has one canonical QR coordinate at positive modulus.

---

# 13. API reference — Signed normalization

### `normalize`

```lean
def normalize (q : ℤ) (c : ℤ × ℤ) : ℤ × ℤ
```

Normalizes an arbitrary quotient/residual-like pair by moving residual carry into the quotient:

\[
\boxed{
(Q,r)
\mapsto
\left(Q+\left\lfloor r/q\right\rfloor,\;r\bmod q\right).
}
\]

This is essential for negative residuals and signed carry.

---

### `normalize_decodes`

```lean
theorem normalize_decodes (q : ℤ) (c : ℤ × ℤ) :
  decode q (normalize q c) = decode q c
```

Normalization preserves represented integer.

---

### `normalize_canonical`

```lean
theorem normalize_canonical {q : ℤ} (hq : 0 < q)
  (c : ℤ × ℤ) :
  Canonical q (normalize q c)
```

Normalization creates a canonical coordinate.

---

### `normalize_eq_encode`

```lean
theorem normalize_eq_encode {q : ℤ} (hq : 0 < q)
  (c : ℤ × ℤ) :
  normalize q c = encode (decode q c) q
```

Normalization equals decode-then-canonical-encode.

---

### `normalize_fixed`

```lean
theorem normalize_fixed {q : ℤ} (hq : 0 < q)
  {c : ℤ × ℤ}
  (hc : Canonical q c) :
  normalize q c = c
```

Canonical coordinates are normalization fixed points.

---

# 14. API reference — shifts and zero fibers

### `encode_shift`

```lean
theorem encode_shift {q : ℤ} (hq : 0 < q) (X k : ℤ) :
  encode (X + q * k) q =
    ((encode X q).1 + k, (encode X q).2)
```

Adding \(qk\) increments quotient by \(k\) and preserves residual.

---

### `quotient_shift`

```lean
theorem quotient_shift {q : ℤ} (hq : 0 < q) (X k : ℤ) :
  (encode (X + q * k) q).1 =
    (encode X q).1 + k
```

---

### `residual_shift`

```lean
theorem residual_shift {q : ℤ} (hq : 0 < q) (X k : ℤ) :
  (encode (X + q * k) q).2 =
    (encode X q).2
```

---

### `residual_zero_iff`

```lean
theorem residual_zero_iff (X q : ℤ) :
  (encode X q).2 = 0 ↔ q ∣ X
```

---

### `zero_fiber_reconstruct`

```lean
theorem zero_fiber_reconstruct {X q : ℤ}
  (h : (encode X q).2 = 0) :
  X = q * (encode X q).1
```

The signed quotient is the exact cofactor on a zero fiber.

---

# 15. API reference — signed addition

### `add`

```lean
def add (q : ℤ) (c d : ℤ × ℤ) : ℤ × ℤ
```

Adds two QR coordinates and canonicalizes residual carry.

---

### `add_decodes`

```lean
theorem add_decodes (q : ℤ) (c d : ℤ × ℤ) :
  decode q (add q c d) =
    decode q c + decode q d
```

---

### `add_canonical`

```lean
theorem add_canonical {q : ℤ} (hq : 0 < q)
  (c d : ℤ × ℤ) :
  Canonical q (add q c d)
```

---

### `add_encoded`

```lean
theorem add_encoded {q : ℤ} (hq : 0 < q) (X Y : ℤ) :
  add q (encode X q) (encode Y q) =
    encode (X + Y) q
```

---

# 16. API reference — `MURHPC.ShearWave`

## 16.1 Wave coordinate accessors

### `coordinate`

```lean
def coordinate
  (q j Gamma W a t : ℤ) :
  ℤ × ℤ
```

Definition:

```lean
SignedQR.encode (waveValue j Gamma W a t) q
```

---

### `quotient`

```lean
def quotient
  (q j Gamma W a t : ℤ) :
  ℤ
```

First projection of `coordinate`.

---

### `residual`

```lean
def residual
  (q j Gamma W a t : ℤ) :
  ℤ
```

Second projection of `coordinate`.

---

### `base`

```lean
def base
  (j Gamma W a : ℤ) :
  ℤ
```

Definition:

```lean
waveValue j Gamma W a 0
```

---

### `inversePhase`

```lean
def inversePhase
  (q u j Gamma W a rho : ℤ) :
  ℤ
```

Computes:

\[
u(\rho-B)\bmod q.
\]

---

### `inverseQuotient`

```lean
def inverseQuotient
  (q u v j Gamma W a rho : ℤ) :
  ℤ
```

Computes the exact signed quotient corresponding to the inverse phase.

---

# 17. API reference — ShearWave reconstruction

### `reconstruct`

```lean
theorem reconstruct
  (q j Gamma W a t : ℤ) :
  waveValue j Gamma W a t =
    q * quotient q j Gamma W a t +
    residual q j Gamma W a t
```

---

### `canonical`

```lean
theorem canonical {q : ℤ} (hq : 0 < q)
  (j Gamma W a t : ℤ) :
  0 ≤ residual q j Gamma W a t ∧
  residual q j Gamma W a t < q
```

---

# 18. API reference — Wave rays

### `coordinate_ray`

```lean
theorem coordinate_ray {q : ℤ} (hq : 0 < q)
  (j Gamma W a t k : ℤ) :
  coordinate q j Gamma W a (t + k * q) =
    (quotient q j Gamma W a t + k * W,
     residual q j Gamma W a t)
```

Primary exact Ray theorem.

---

### `quotient_ray`

```lean
theorem quotient_ray {q : ℤ} (hq : 0 < q)
  (j Gamma W a t k : ℤ) :
  quotient q j Gamma W a (t + k * q) =
    quotient q j Gamma W a t + k * W
```

---

### `residual_ray`

```lean
theorem residual_ray {q : ℤ} (hq : 0 < q)
  (j Gamma W a t k : ℤ) :
  residual q j Gamma W a (t + k * q) =
    residual q j Gamma W a t
```

---

# 19. API reference — inverse phase

### `inversePhase_bounds`

```lean
theorem inversePhase_bounds {q : ℤ} (hq : 0 < q)
  (u j Gamma W a rho : ℤ) :
  0 ≤ inversePhase q u j Gamma W a rho ∧
  inversePhase q u j Gamma W a rho < q
```

The returned phase is canonical.

---

### `inverse_reconstruct`

```lean
theorem inverse_reconstruct
  {q W u v : ℤ}
  (hbezout : W * u + q * v = 1)
  (j Gamma a rho : ℤ) :
  waveValue j Gamma W a
    (inversePhase q u j Gamma W a rho) =
  q * inverseQuotient q u v j Gamma W a rho +
  rho
```

---

### `inverse_coordinate`

```lean
theorem inverse_coordinate
  {q W u v : ℤ}
  (hq : 0 < q)
  (hbezout : W * u + q * v = 1)
  (j Gamma a : ℤ)
  {rho : ℤ}
  (hr : 0 ≤ rho ∧ rho < q) :
  coordinate q j Gamma W a
    (inversePhase q u j Gamma W a rho) =
  (inverseQuotient q u v j Gamma W a rho, rho)
```

---

### `residual_iff_phase`

```lean
theorem residual_iff_phase
  {q W u v : ℤ}
  (hq : 0 < q)
  (hbezout : W * u + q * v = 1)
  (j Gamma a t : ℤ)
  {rho : ℤ}
  (hr : 0 ≤ rho ∧ rho < q) :
  residual q j Gamma W a t = rho ↔
  t % q =
    inversePhase q u j Gamma W a rho
```

Exact residual-to-phase inversion.

---

### `residual_fiber_iff`

```lean
theorem residual_fiber_iff
  {q W u v : ℤ}
  (hq : 0 < q)
  (hbezout : W * u + q * v = 1)
  (j Gamma a t : ℤ)
  {rho : ℤ}
  (hr : 0 ≤ rho ∧ rho < q) :
  residual q j Gamma W a t = rho ↔
  ∃ k : ℤ,
    t =
      inversePhase q u j Gamma W a rho +
      k * q
```

Complete affine description of a residual fiber.

---

### `phase_unique`

```lean
theorem phase_unique
  {q W u v : ℤ}
  (hq : 0 < q)
  (hbezout : W * u + q * v = 1)
  (j Gamma a : ℤ)
  {rho : ℤ}
  (hr : 0 ≤ rho ∧ rho < q) :
  ∃! t : ℤ,
    (0 ≤ t ∧ t < q) ∧
    residual q j Gamma W a t = rho
```

There is exactly one canonical phase \(t\in[0,q)\) for each canonical residual.

---

### `inverse_ray_coordinate`

```lean
theorem inverse_ray_coordinate
  {q W u v : ℤ}
  (hq : 0 < q)
  (hbezout : W * u + q * v = 1)
  (j Gamma a k : ℤ)
  {rho : ℤ}
  (hr : 0 ≤ rho ∧ rho < q) :
  coordinate q j Gamma W a
    (inversePhase q u j Gamma W a rho + k * q) =
  (inverseQuotient q u v j Gamma W a rho + k * W,
   rho)
```

Full canonical coordinate of every point on the residual ray.

---

# 20. API reference — zero fibers

### `zero_residual_iff`

```lean
theorem zero_residual_iff
  (q j Gamma W a t : ℤ) :
  residual q j Gamma W a t = 0 ↔
  q ∣ waveValue j Gamma W a t
```

---

### `zero_fiber_cofactor`

```lean
theorem zero_fiber_cofactor
  {q j Gamma W a t : ℤ}
  (h : residual q j Gamma W a t = 0) :
  waveValue j Gamma W a t =
    q * quotient q j Gamma W a t
```

---

### `zero_fiber_phase`

```lean
theorem zero_fiber_phase
  {q W u v : ℤ}
  (hq : 0 < q)
  (hbezout : W * u + q * v = 1)
  (j Gamma a t : ℤ) :
  q ∣ waveValue j Gamma W a t ↔
  t % q =
    inversePhase q u j Gamma W a 0
```

Gives the exact Wave phase of the zero fiber.

---

# 21. API reference — segment transport

### `segment_transport`

```lean
theorem segment_transport
  (q j Gamma W a t h : ℤ) :
  coordinate q (j + h) Gamma W a
    (t - h * Gamma) =
  coordinate q j Gamma W a t
```

This is the primary C4 Shear theorem.

---

### `inverse_segment_transport`

```lean
theorem inverse_segment_transport
  {q W u v : ℤ}
  (hq : 0 < q)
  (hbezout : W * u + q * v = 1)
  (j Gamma a h : ℤ)
  {rho : ℤ}
  (hr : 0 ≤ rho ∧ rho < q) :
  inversePhase q u (j + h) Gamma W a rho =
    (inversePhase q u j Gamma W a rho -
      h * Gamma) % q
```

Transport law for the canonical inverse residual phase.

---

# 22. API reference — `MURHPC.ShearBridge`

## 22.1 Natural/signed conversion

### `liftSignature`

```lean
def liftSignature
  (c : MURHPC.Signature) :
  ℤ × ℤ
```

Casts natural quotient/residual components into integers.

---

### `lift_decodes`

```lean
theorem lift_decodes
  (q : ℕ)
  (c : MURHPC.Signature) :
  SignedQR.decode (q : ℤ) (liftSignature c) =
    (MURHPC.decodeSignature q c : ℤ)
```

---

### `lift_canonical`

```lean
theorem lift_canonical
  {q : ℕ}
  {c : MURHPC.Signature}
  (hc : MURHPC.CanonicalSignature q c) :
  SignedQR.Canonical (q : ℤ) (liftSignature c)
```

---

### `natural_encode`

```lean
theorem natural_encode
  {q : ℕ}
  (hq : 0 < q)
  (N : ℕ) :
  SignedQR.encode (N : ℤ) (q : ℤ) =
    liftSignature (MURHPC.encodeSignature N q)
```

Primary natural/signed encoding equivalence.

---

### `canonical_lift_roundtrip`

```lean
theorem canonical_lift_roundtrip
  {q : ℕ}
  (hq : 0 < q)
  {c : MURHPC.Signature}
  (hc : MURHPC.CanonicalSignature q c) :
  SignedQR.encode
    (MURHPC.decodeSignature q c : ℤ)
    (q : ℤ) =
  liftSignature c
```

---

# 23. API reference — natural arithmetic compatibility

### `natural_add`

```lean
theorem natural_add
  {q : ℕ}
  (hq : 0 < q)
  (X Y : ℕ) :
  liftSignature
    (MURHPC.signatureAdd q
      (MURHPC.encodeSignature X q)
      (MURHPC.encodeSignature Y q)) =
  SignedQR.add (q : ℤ)
    (SignedQR.encode (X : ℤ) (q : ℤ))
    (SignedQR.encode (Y : ℤ) (q : ℤ))
```

---

### `natural_mul`

```lean
theorem natural_mul
  {q : ℕ}
  (hq : 0 < q)
  (X Y : ℕ) :
  liftSignature
    (MURHPC.signatureMul q
      (MURHPC.encodeSignature X q)
      (MURHPC.encodeSignature Y q)) =
  SignedQR.encode
    ((X : ℤ) * (Y : ℤ))
    (q : ℤ)
```

---

### `natural_rebase`

```lean
theorem natural_rebase
  {source target : ℕ}
  (ht : 0 < target)
  (c : MURHPC.Signature) :
  liftSignature
    (MURHPC.signatureRebase source target c) =
  SignedQR.encode
    (SignedQR.decode
      (source : ℤ)
      (liftSignature c))
    (target : ℤ)
```

---

### `natural_wave`

```lean
theorem natural_wave
  {q N : ℕ}
  (hq : 0 < q)
  {j Gamma W a t : ℤ}
  (hX :
    MURHPC.PairedOwnerCoordinates.waveValue
      j Gamma W a t = (N : ℤ)) :
  ShearWave.coordinate
    (q : ℤ) j Gamma W a t =
  liftSignature
    (MURHPC.encodeSignature N q)
```

Exact bridge from signed Wave coordinate to the accepted natural Signature API.

---

# 24. API reference — natural coprime phase

### `coprimePhase`

```lean
def coprimePhase
  (q W : ℕ)
  (j Gamma a rho : ℤ) :
  ℤ
```

Computes the inverse phase using the accepted C2a Bézout coefficient:

```lean
bezoutLeft W q
```

---

### `coprime_phase_exact`

```lean
theorem coprime_phase_exact
  {q W : ℕ}
  (hq : 0 < q)
  (hc : Nat.Coprime W q)
  (j Gamma a t : ℤ)
  {rho : ℤ}
  (hr : 0 ≤ rho ∧ rho < (q : ℤ)) :
  ShearWave.residual
    (q : ℤ) j Gamma (W : ℤ) a t = rho ↔
  t % (q : ℤ) =
    coprimePhase q W j Gamma a rho
```

---

### `coprime_phase_unique`

```lean
theorem coprime_phase_unique
  {q W : ℕ}
  (hq : 0 < q)
  (hc : Nat.Coprime W q)
  (j Gamma a : ℤ)
  {rho : ℤ}
  (hr : 0 ≤ rho ∧ rho < (q : ℤ)) :
  ∃! t : ℤ,
    (0 ≤ t ∧ t < (q : ℤ)) ∧
    ShearWave.residual
      (q : ℤ) j Gamma (W : ℤ) a t = rho
```

Natural-number wrapper around the signed inverse-phase uniqueness theorem.

---

# 25. API size

The accepted C4 source surface contains:

- **24** declarations in `MURHPC.SignedQR`;
- **23** declarations in `MURHPC.ShearWave`;
- **12** declarations in `MURHPC.ShearBridge`;
- **14** example/validation theorems in `MURHPC.ShearExamples`.

Total:

\[
\boxed{
24+23+12+14=73
}
\]

audited C4 declarations.

The **production core** is the first 59 declarations.

The 14 `ShearExamples` declarations are executable validation examples.

---

# 26. Validation examples

The accepted example module checks representative edge cases.

Namespace:

```lean
MURHPC.ShearExamples
```

The 14 examples are:

```text
signed_negative
signed_negative_multiple
negative_residual_normalization
signed_carry
positive_wave
inverse_nonzero
inverse_zero
negative_ray
negative_wave
nonunit_forward
symbolic_inverse_ray
symbolic_zero_ray
arbitrary_segment_transport
natural_api_bridge
```

Notable checks include:

\[
\operatorname{encode}(-1,5)=(-1,4),
\]

\[
\operatorname{encode}(-15,5)=(-3,0),
\]

\[
\operatorname{normalize}(5,(2,-7))=(0,3),
\]

and symbolic ray/segment transport theorems.

These examples are useful as integration smoke tests.

---

# 27. Six C4 modules

The accepted C4 payload adds six Lean modules.

| Module | Role |
|---|---|
| `MURHPCSignatureArithmetic.SignedQR` | signed canonical QR arithmetic |
| `MURHPCPairedOwnerCoordinates.ShearWave` | Wave QR coordinate, inverse phase, rays, zero fibers, segment transport |
| `MURHPCSignatureArithmetic.ShearBridge` | natural Signature ↔ signed QR bridge |
| `MURHPCPairedOwnerBounds.Shear` | production umbrella import |
| `MURHPCPairedOwnerBoundExamples.Shear` | executable validation examples |
| `MURHPCPairedOwnerBoundsAudit.Shear` | C4 + predecessor axiom/API inventory |

The accepted canonical source count moved from:

\[
411
\]

to:

\[
\boxed{
417.
}
\]

---

# 28. Source hashes

Accepted C4 source SHA-256 values:

| Source | SHA-256 |
|---|---|
| `SignedQR.lean` | `93db3f82c5396935d229529ee1304923ae6c8ec2970e6d0ab01210c62250c45a` |
| `ShearWave.lean` | `fd498d6896df4f651e743ab59d1c4fce9cb52d8b297d65f73e0337a881fdaf1f` |
| `ShearBridge.lean` | `d3f4486eec04942dbe45d5498612df9c36ebd1677b05db6bc9f3dd2633f2e795` |
| `MURHPCPairedOwnerBounds/Shear.lean` | `80d31b783522786409f4a926850752ce6a2133f91a0e8975bd9a2f7904bb5370` |
| `MURHPCPairedOwnerBoundExamples/Shear.lean` | `597b800b0cb79d84e1b38c97b55281213fe4f7a21d6411a683b253b0f618d324` |
| `MURHPCPairedOwnerBoundsAudit/Shear.lean` | `e04949186abfd052797ea3135cc653fb287cdc98ed896dd1b4496f00e1b7c7b8` |

Accepted payload manifest SHA-256:

```text
69f7405b76afa62ceabbd88e2620fb621d5db1152a01b7be6e3935ce25ef727e
```

---

# 29. Build and installation reference

Original package name:

```text
MURHPC_Combined_C4_v1_0_0.zip
```

Installer command:

```bash
python3 install_shear.py ~/Fork/FiberSpaceCombined \
  --install \
  --build \
  --cpus 6
```

Resource policy:

```text
CPUs: 6
aggregate RSS cap: 12,000,000,000 bytes
deadline: 14,400 seconds
```

Pinned Lean:

```text
Lean 4.35.0-rc3
commit 470d5ce1400764999581fd26d5d72b00d990b0f4
```

Preparation gate before formal acceptance had already passed:

```text
45 guard tests
521,439 finite arithmetic comparisons
```

---

# 30. C4 build chronology

## 30.1 Initial v1.0.0 attempt

The initial C4 package reached:

```text
MURHPCSignatureArithmetic.SignedQR
```

and failed during Lean compilation.

The failure was not a resource-limit event.

Recorded peak RSS:

```text
7,906,758,656 bytes
```

Main issues were Lean 4.35/API elaboration compatibility:

- unknown `Int.ediv_add_emod`;
- need to use `Int.mul_ediv_add_emod`;
- one `Canonical q (Q,rho)` proof needed explicit packaging;
- a signed quotient/remainder reconstruction subgoal needed updated proof handling.

The mathematical C4 design was not changed.

---

## 30.2 Fix1

Fix1 updated the Lean implementation for the current toolchain.

Key repairs included:

```text
Int.ediv_add_emod
    ↓
Int.mul_ediv_add_emod
```

plus explicit canonical-pair proof packaging and stabilized projection/simplification proofs.

Fix1 result:

- all six C4 modules compiled;
- examples compiled;
- C4/API audit compiled;
- default build passed;
- **782-report API+C2b+C3a+C3b+C4 audit passed**.

The remaining failure was in the **combined audit driver**, not a C4 theorem.

The combined 1,686-name driver imported the wrong predecessor example scope rather than the accepted C4 audit chain.

---

## 30.3 Fix2

Fix2 changed only the combined-audit import path.

No C4 source theorem or mathematical definition changed between Fix1 and Fix2.

Fix2 is the accepted package:

```text
1.0.0-Fix2
```

---

# 31. Final C4 acceptance

The accepted gate reported:

```text
C4 PASS:
6 modules;
1686 combined / 782 API+C2b+C3a+C3b+C4 reports;
2970 Shear checks;
2426 query / 3060 owner / 319 API checks;
Python client passed.
```

Independent review of the uploaded results confirmed:

- checkpoint: `C4`;
- status: `PASS`;
- accepted predecessor: organized C3b Fix3;
- all 19 acceptance stages exited `0`;
- all six C4 modules built;
- default targets passed;
- 782 foundation/API axiom reports passed;
- 1,686 combined reports passed;
- 2,970 live Shear checks passed;
- 2,426 live C3b query checks passed;
- 3,060 live owner checks passed;
- 319 live API checks passed;
- guarded Python client passed;
- predecessor payload preserved;
- dependency state unchanged.

Peak monitored RSS in the accepted run:

```text
7,422,402,560 bytes
```

during the combined C2b/C3a/C3b/C4 axiom stage.

Summed recorded stage time:

```text
409.716 seconds
```

---

# 32. Axiom status

C4 introduces no project-specific axioms.

The audited theorems use only the accepted ordinary Lean/Mathlib foundations appearing elsewhere in the kernel, such as:

```text
propext
Classical.choice / choice
Quot.sound
```

Some elementary C4 definitions/theorems require no axioms at all.

C4 therefore remains within the project’s existing kernel discipline.

---

# 33. Relationship to the existing Python/API layer

The C4 Lean addition preserves the existing external API contract.

The accepted package retained:

```text
service API version: 0.1.0
client API version:  0.1.1
```

C4 does not require a new Python payload format to use the previously accepted owner/query service.

The important integration change is internal/formal:

```text
natural API payload
      ↕
ShearBridge
      ↕
signed QR / Shear coordinate
```

The guarded Python client passed the C4 acceptance gate unchanged.

---

# 34. Relationship to C3b PrefixMask/query APIs

C3b already supplies exact finite interval counting.

Typical role split:

```text
C4:
  where is the coordinate?
  what is its signed QR state?
  what phase produces residual rho?
  how does it transport between segments?

C3b:
  how many admissible coordinates occur
  in the requested finite interval?
```

This division is important.

C4 should not reimplement PrefixMask/rank/query logic.

Instead:

\[
\boxed{
\text{C4 phase normalization}
+
\text{C3b finite-prefix query}
}
\]

is the intended combined tool.

---

# 35. Relationship to owner APIs

The owner layer answers:

```text
which prime/stage owns this physical obstruction?
```

C4 answers:

```text
what is the exact QR/cofactor/phase coordinate of that event,
and how does it transport?
```

On a zero fiber:

\[
X=qQ
\]

so C4’s quotient \(Q\) is the exact cofactor.

This makes C4 especially useful for:

- paired-owner affine rails;
- owner/cofactor classification;
- zero-fiber reconstruction;
- segment-normalized owner comparison;
- Flicker stage transport.

C4 does not change first-owner semantics.

---

# 36. Relationship to Full Modular Signature

The checkpoint references define the primitive Full Modular Signature by:

\[
\boxed{
\operatorname{QR}_m(X)
=
\left(
\left\lfloor X/m\right\rfloor,\;
X\bmod m
\right).
}
\]

The accepted natural API already encoded this for \(\mathbb N\).

C4 extends the same idea to signed integer coordinates required by affine and Shear transformations.

Therefore:

\[
\boxed{
\text{SignedQR is the signed completion of the existing QR coordinate model.}
}
\]

It is not a second modular-signature theory.

---

# 37. Relationship to Rays and Shears

The checkpoint references distinguish:

- residual-preserving Rays;
- quotient-governed Shears;
- Wave segment translation.

C4 formalizes all three in one coordinate system.

## Ray

\[
t\mapsto t+kq
\]

preserves residual.

## Quotient transport

\[
Q\mapsto Q+kW.
\]

## Segment Shear

\[
(j,t)
\mapsto
(j+h,\;t-h\Gamma)
\]

preserves the physical Wave value.

The C4 API therefore gives exact Lean objects to the previously geometric Ray/Shear language.

---

# 38. Relationship to Flicker

Flicker compares aligned Wave segments where lower structure is fixed and higher phases/owners move.

C4 contributes the phase-normalization layer.

For a desired residual \(\rho\):

\[
t_0(j+h)
=
(t_0(j)-h\Gamma)\bmod q.
\]

This lets a Flicker comparison be expressed in normalized phase coordinates rather than recomputing each segment independently.

A proof-facing pipeline is:

```text
C4 inverse phase
    ↓
normalize segment
    ↓
C3b exact finite-prefix count
    ↓
owner classification
    ↓
signed Flicker discrepancy
```

---

# 39. Recommended usage patterns

## 39.1 Encode an arbitrary signed integer

```lean
open MURHPC.SignedQR

#check encode
#check decode
#check encode_canonical
#check decode_encode
```

Use when affine manipulations may create negative coordinates.

---

## 39.2 Prove a proposed QR pair

Use:

```lean
SignedQR.encode_of_reconstruction
```

Given:

```lean
X = q * Q + rho
0 ≤ rho
rho < q
```

the theorem proves:

```lean
SignedQR.encode X q = (Q, rho)
```

This is preferable to ad hoc integer division proofs.

---

## 39.3 Normalize a carried residual

Use:

```lean
SignedQR.normalize
```

with:

```lean
normalize_decodes
normalize_canonical
normalize_eq_encode
```

This is the preferred carry-normalization path.

---

## 39.4 Follow a Wave residual ray

Use:

```lean
ShearWave.coordinate_ray
ShearWave.quotient_ray
ShearWave.residual_ray
```

for:

\[
t\mapsto t+kq.
\]

---

## 39.5 Invert a desired residual

For a known Bézout certificate:

```lean
W * u + q * v = 1
```

use:

```lean
ShearWave.inversePhase
ShearWave.inverseQuotient
ShearWave.inverse_coordinate
```

For natural coprime `W q`, prefer:

```lean
ShearBridge.coprimePhase
ShearBridge.coprime_phase_exact
ShearBridge.coprime_phase_unique
```

because these reuse the accepted C2a certificate.

---

## 39.6 Reconstruct a zero-fiber cofactor

Use:

```lean
ShearWave.zero_residual_iff
ShearWave.zero_fiber_cofactor
```

to move from divisibility to exact cofactor QR state.

---

## 39.7 Compare aligned segments

Use:

```lean
ShearWave.segment_transport
ShearWave.inverse_segment_transport
```

instead of independently recomputing equivalent Wave points.

---

## 39.8 Bridge natural Signature code

Use:

```lean
ShearBridge.natural_encode
ShearBridge.natural_add
ShearBridge.natural_mul
ShearBridge.natural_rebase
ShearBridge.natural_wave
```

when a downstream proof already uses the accepted natural `MURHPC.Signature` API.

---

# 40. Small integration example

A typical C4 workflow is:

```lean
import MURHPCPairedOwnerBounds.Shear

open MURHPC
open MURHPC.ShearWave
open MURHPC.ShearBridge
```

Suppose:

```text
q > 0
gcd(W,q)=1
desired residual = rho
```

Then:

1. obtain `coprimePhase q W ... rho`;
2. use `coprime_phase_exact` to characterize every matching `t`;
3. use `coordinate` or `inverse_coordinate` to recover full signed QR;
4. if `rho = 0`, use `zero_fiber_cofactor`;
5. use `segment_transport` to move to an aligned segment;
6. use C3b PrefixMask/query APIs to count the resulting finite physical interval.

The intended principle is:

\[
\boxed{
\text{normalize coordinates once, count exact intervals separately}.
}
\]

---

# 41. What C4 intentionally does not do

C4 does not define:

- the physical Goldbach candidate universe;
- least-prime-factor ownership;
- owner overlap semantics;
- PrefixMask construction;
- finite-prefix rank queries;
- full incidence depth;
- exponent-depth ownership;
- Goldbach/Twin survivor existence.

Those belong to other accepted modules.

C4 supplies exact coordinate arithmetic used by them.

---

# 42. C4 and 5iBER execution/storage interpretation

The HPC/5iBER discussion maps the formal pieces to a systems architecture.

A useful interpretation is:

| Formal object | Systems interpretation |
|---|---|
| `SignedQR` | exact logical ↔ physical block coordinate |
| PrefixMask | recurring eligibility/owner mask |
| prefix rank/query | exact slot/range lookup |
| owner merge | deterministic tier arbitration |
| owner buffer | compact owner state |
| segment transport | streamed block equivalence |
| regeneration theorem | encoded block correctness |

This is why C4 is relevant beyond the immediate number-theory proof line.

It gives an exact coordinate primitive for Wave-native storage and streamed execution.

---

# 43. C4 dependency chain

The accepted hierarchy is:

```text
organized combined baseline
        ↓
C1
        ↓
C2a
        ↓
C2b Fix1
        ↓
C3a
        ↓
C3b Fix3
        ↓
C4 Fix2
```

C4 assumes the accepted predecessor surface rather than re-proving it.

Especially important dependencies are:

- accepted natural modular signature arithmetic;
- accepted Bézout certificate code;
- accepted paired-owner Wave coordinate;
- accepted C3b finite-prefix/query layer.

---

# 44. Recommended downstream theorem pattern

A common proof should now be structured as:

```text
1. express physical event as Wave value
2. use C4 to canonicalize signed QR
3. invert the required residual phase
4. reduce to a finite affine residue family
5. use C3b PrefixMask/query to count the clipped interval
6. apply owner semantics
7. compare obstruction count to survivor/capacity margin
```

This matches the current project convergence:

\[
\boxed{
\text{bounded interval}
+
\text{periodic exclusions}
+
\text{exact owner state}
+
\text{signed Shear transport}.
}
\]

---

# 45. Current proof-facing use

The accepted C4 checkpoint identifies the strongest near-term route as:

\[
\boxed{
\text{C4 Shear normalization}
+
\text{C3b exact finite-prefix count}
+
\text{T5 signed discrepancy recurrence}
+
\text{owner/composite partition}.
}
\]

The goal is to bound the positive finite-stage obstruction discrepancy and compare it against available survivor/capacity slack.

C4 is therefore now a proof dependency for:

- deterministic Flicker bounds;
- periodic exclusion capacity;
- owner/cofactor rail counts;
- Track C residual-slack work;
- Twin-Flicker +2 finite-stage capacity;
- Wave-native HPC execution.

---

# 46. Canonical C4 terminology

### Signed QR coordinate

> The unique canonical pair \((Q,\rho)\) satisfying \(X=qQ+\rho\) and \(0\le\rho<q\), over signed integer \(X\).

### Wave coordinate

> The signed QR coordinate of an accepted paired-owner `waveValue`.

### Inverse phase

> The unique canonical Wave parameter modulo \(q\) that realizes a requested residual \(\rho\), under a Bézout certificate for \(W\) modulo \(q\).

### Residual fiber

> The affine family \(t=t_0+kq\) sharing one residual phase.

### Zero fiber

> A residual fiber with \(\rho=0\), equivalently a divisibility fiber.

### Shear transport

> The segment transformation \((j,t)\mapsto(j+h,t-h\Gamma)\) that preserves the represented Wave value and therefore its complete QR coordinate.

### Natural bridge

> The theorem layer proving the signed C4 representation agrees with the accepted natural `MURHPC.Signature` representation.

---

# 47. Quick API index

## `MURHPC.SignedQR`

```text
encode
decode
Canonical
decode_encode
encode_canonical
canonical_unique
encode_decode
encode_of_reconstruction
encode_injective
unique_coordinate
normalize
normalize_decodes
normalize_canonical
normalize_eq_encode
normalize_fixed
encode_shift
quotient_shift
residual_shift
residual_zero_iff
zero_fiber_reconstruct
add
add_decodes
add_canonical
add_encoded
```

## `MURHPC.ShearWave`

```text
coordinate
quotient
residual
base
inversePhase
inverseQuotient
reconstruct
canonical
coordinate_ray
quotient_ray
residual_ray
inversePhase_bounds
inverse_reconstruct
inverse_coordinate
residual_iff_phase
residual_fiber_iff
phase_unique
inverse_ray_coordinate
zero_residual_iff
zero_fiber_cofactor
zero_fiber_phase
segment_transport
inverse_segment_transport
```

## `MURHPC.ShearBridge`

```text
liftSignature
lift_decodes
lift_canonical
natural_encode
canonical_lift_roundtrip
natural_add
natural_mul
natural_rebase
natural_wave
coprimePhase
coprime_phase_exact
coprime_phase_unique
```

---

# 48. Recommended imports by task

### General C4 consumer

```lean
import MURHPCPairedOwnerBounds.Shear
```

### Only signed QR arithmetic

```lean
import MURHPCSignatureArithmetic.SignedQR
```

### Wave / inverse phase / segment transport

```lean
import MURHPCPairedOwnerCoordinates.ShearWave
```

### Natural Signature interoperability

```lean
import MURHPCSignatureArithmetic.ShearBridge
```

### Examples / smoke checks

```lean
import MURHPCPairedOwnerBoundExamples.Shear
```

The audit module should normally be used for verification rather than ordinary theorem development.

---

# 49. Integration guardrails

1. **Require \(q>0\) for canonical uniqueness and canonical residual bounds.**

2. **Do not assume an inverse phase without a Bézout/coprimality certificate.**

3. **Use `normalize` for arbitrary signed residual carries.**

4. **Use `zero_fiber_cofactor` only after proving zero residual.**

5. **Do not replace PrefixMask finite-prefix counting with C4.**
   C4 normalizes coordinates; C3b counts physical intervals.

6. **Do not replace owner semantics with zero fibers.**
   A divisibility event is not automatically the unique first owner.

7. **Prefer `ShearBridge.coprimePhase` for natural coprime inputs.**
   It reuses the accepted C2a certificate.

8. **Use segment transport to prove equality of represented values, not as an informal geometric assumption.**

9. **Keep signed and natural APIs linked through `ShearBridge` rather than parallel ad hoc casts.**

10. **Treat examples as validation, not as production interfaces.**

---

# 50. Final checkpoint statement

C4 closes a specific architecture gap.

Before C4, the project already had exact physical ownership and exact finite-prefix counting, but the Wave/Shear coordinate manipulations were not yet packaged as a canonical signed API.

After C4:

\[
\boxed{
\text{every signed Wave value}
\longleftrightarrow
\text{unique canonical QR coordinate}
}
\]

and, under a valid inverse certificate,

\[
\boxed{
\text{desired residual}
\longleftrightarrow
\text{unique canonical Wave phase}
}
\]

with complete fibers

\[
\boxed{
t=t_0+kq,\qquad
Q=Q_0+kW.
}
\]

Aligned segment transport is exact:

\[
\boxed{
(j,t)
\sim
(j+h,t-h\Gamma).
}
\]

Natural and signed signature arithmetic are formally bridged.

The resulting accepted stack is:

\[
\boxed{
\text{owner/mask/query arithmetic}
+
\text{signed QR/Shear normalization}
}
\]

which is the current formal basis for the next deterministic Flicker, capacity, and 5iBER execution layers.

---

# 51. Source reference

## Reviewed checkpoint folder

`checkpoint_2026-10-05`

with particular use of:

- `5UP_MUR_HPC_Crossover_Research_Architecture_2026-10-05`
- `5UP_CRT_Full_Modular_Wave_Prefix_Shear_Lighthouse_Reference_2026-10-05`
- `5UP_ForReview_Lessons_Canonical_Definitions_Reference_2026-10-05`
- `MUR_OMC_Framework_Processions_Uses_Discoveries_2026-10-05`

## Reviewed conversation context

- `Review RC6 Optimizations`
- `Review HPC Optimizations V2`

## Accepted C4 source modules

- `Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCSignatureArithmetic/SignedQR.lean`
- `Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerCoordinates/ShearWave.lean`
- `Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCSignatureArithmetic/ShearBridge.lean`
- `Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/Shear.lean`
- `Verification/HPC/MURHPCPairedOwnerBoundExamples/Shear.lean`
- `Verification/HPC/MURHPCPairedOwnerBoundsAudit/Shear.lean`

## Acceptance checkpoint

- `5UP_HPC_Flicker_Capacity_C4_Accepted_Checkpoint_2026-10-06.md`

---

**End of C4 API reference**
