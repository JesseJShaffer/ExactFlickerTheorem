# Modular signature building blocks for agents

## Canonical interfaces

Start with `import ModularSignatureCrossFieldArithmetic_v2` for arithmetic.
The additional pedagogical interface is
`import FiberSpace.Addendum.ModularSignature.Kernel`.
The working-kernel constructor `coordinate N d` and `qrEncode N d` agree by
`qrEncode_eq_kernelCoordinate`; reuse that bridge instead of making a new
constructor in FiveUP.UnitModular.

| Task | Canonical declaration / theorem | Conditions |
|---|---|---|
| Encode N at modulus d | qrEncode N d | All natural d; physical signatures use d >= 2 |
| Recover value from (q,r) | qrDecode d c; qrDecode_qrEncode | d must be known |
| Compare complete encoded values | qrEncode_injective | One fixed common d |
| Normalize an arbitrary pair | qrEncode (qrDecode d c) d | Pair need not already be canonical |
| Recover the exact pair after normalization | qrEncode_decode_canonical | 0 < d; QRCanonical d c |
| Add with carry | qrAdd; qrAdd_encoded | Encoded operands give encoded sum |
| Multiply with carry | qrMul; qrMul_encoded | Encoded operands give encoded product |
| Subtract with borrow | qrSubBorrow; qrSubBorrow_encoded | p <= E and 0 < d |
| Subtract with natural underflow | Reference.coordinateSub | Total; underflow gives encoding of zero |
| Powers / direct square / cube | qrPow, qrSquare, qrCube | Use corresponding decode/encoded theorems |
| Change modulus | qrRebase; qrRebase_encoded | Complete coordinate and old modulus known |
| Direct modulus conversion | qrRebaseDirect_eq_rebase | Target modulus m > 0 |
| Different-modulus arithmetic | qrCrossAdd / qrCrossMul | Explicit source d1,d2 and target m |
| Residue equality | SameResidual d x y | MODULUS FIRST; means x % d = y % d |
| Complement obstruction | signature_collision_iff_dvd_complement | p <= E |
| First proper complement owner | firstProperCollision_iff_firstOwner | p <= E; retains sqrt condition |

Canonical declarations above are in FiveUP.UnitModular. Reference names are
in FiveUP.UnitModular.Reference. Avoid opening both namespaces globally when
using the residual helper names; qualify them at the use site.

## Semantics to retain

1. A full (quotient,remainder) coordinate with its modulus represents an exact
   natural value. A residue alone normally specifies only a congruence class.
2. The reference coordinateAdd/coordinateMul are decode/operate/encode
   specifications. qrAdd/qrMul are explicit carry formulas. DirectBridge.lean
   proves their agreement on encoded inputs, so agents can use either view.
3. Natural subtraction truncates at zero. The direct borrow theorem requires
   non-underflow. Never drop p <= E from a complement argument.
4. Most encoding theorems permit d = 0 by Lean's total arithmetic convention.
   That is separate from physical signatures, where 2 <= d <= N.
5. modularSignature is a function on all natural moduli. fullModularSignature
   is a finite display set indexed by d in [2,N]. After an operation, the active
   domain may grow or shrink. Coordinatewise laws apply at a fixed known d;
   they are not a proof that an old finite list already contains new coordinates.
   The finite display is empty at both N=0 and N=1; do not infer its unrestricted
   injectivity from the injectivity of a single complete coordinate.
6. “Cross-field” in legacy names means cross-modulus coordinate arithmetic.
   These modules do not establish an algebraic Field structure.
7. Prime-source offsets are a restriction of the full physical MUR domain.
   Use unitPrimeSource_success_eq_survivors when relating successful sets;
   do not equate all obstruction counts across these domains.

## Reference module map

| Module | Purpose |
|---|---|
| Definitions | Aliases of audited encoding/decoding plus explicit finite modulus domain |
| Recovery | Exact recovery and injectivity |
| Arithmetic | Total semantic operations on coordinates |
| Coordinatewise | Laws at each modulus of the indexed family |
| ResidualArithmetic | Congruence formulas with modulus-first predicate |
| DirectBridge | Equality with kernel carry, borrow, power and rebase operations |
| Examples | Seven named small examples |
| Kernel | One import for the addendum |

## Relation to the proof goal

This is an interface and reference layer for the existing arithmetic. It makes
proof construction and review easier; it does not establish new prime-density
or uniform Anti-Shield strictness estimates. Continue the proof-critical work
on the independently defined tail capacity being strictly smaller than the
certified base population. Keep the actual hypotheses of each gate visible.
