# 5UP PrimeEX — additive six-module Lean 4 batch

**Checkpoint:** 2026-10-10 | **Target:** FiberSpaceCombined, October 9 v0.4.6 snapshot | **Status:** authored, *NOT yet Lean-compiled in this environment*.  The target host must compile and audit it before accepting it as a Lean proof checkpoint.

## Purpose and mathematics

The existing two-field complete modular signature `(Q,r)` is extended, **for every modulus `x ≥ 2`**, to the exact four-field coordinate `(Q,r,eQ,er)`:

```
(Q,r)   = qrEncode N x
(eQ,er) = qrEncode Q x
N       = x^2 * eQ + x * er + r
```

`er=0` **alone does not mean the exponent of `x` is at least two**. Both `r=0` and `er=0` are required. Furthermore, `eQ` itself is a quotient, **not** a numeric exponent. An exact exponent certificate at depth `k` is the existing native `FiveUP.HasExactScaleDepth x N k`, with the proved equivalence `x^k ∣ N ∧ ¬x^(k+1) ∣ N` when `x≥2`. For prime bases, `PrimeDepth` is a typed specialization and the final module connects it to the *existing* ES `nativeExponentValue`.

The quotient/residual coordinate is defined for every natural `x` to keep total functions. The *public arithmetic contract* assumes `2 ≤ x` and positive `N` when making maximal-depth claims. Zero has no finite exact depth. Generic composite base depths are **not** prime valuations and no false valuation-additivity theorem is asserted.

### Module order

1. `PEX1_PrimeEXCoordinate.lean` — native `(Q,r)` projection, new four-field coordinate, old field preservation.
2. `PEX2_PrimeEXAlgebra.lean` — exact two-level reconstruction, injectivity, residual bounds.
3. `PEX3_PrimeEXQuotientBridge.lean` — equality to existing `FiveUP.quotientIter` and `FiveUP.quotientResidual`; tail formula and two-residual prefix.
4. `PEX4_PrimeEXDepthBridge.lean` — divisibility by `x`, `x²`, exact depth two, arbitrary exact-depth/power equivalence and zero exclusion.
5. `PEX5_PrimeEXPrimeArithmetic.lean` — strict prime-indexed predicate, uniqueness, prime-power examples, zero exclusion.
6. `PEX6_PrimeEXSpeciesBridge.lean` — equality with the installed ES exponent semantics for each supported prime.

`tests/PEX_PrimeEXSmoke.lean` covers 180 modulo 2/3/5, 12407 modulo 10 (critical false-positive case), two-level divisibility, exact depth, and reconstruction.

## Original native dependencies verified in the October 9 source snapshot

The source tree exposes:

- `FiveUP.UnitModular.qrEncode`, `qrDecode`, `qrDecode_qrEncode` in `ModularSignatureDirectArithmetic_v3.lean` (re-exported through `ModularSignatureKernelOperations.lean`)
- `FiveUP.quotientIter`, `FiveUP.quotientResidual`, `quotientIter_add` in `RecursiveQuotientProcession.lean`
- `FiveUP.ZeroResidualPrefix`, `FiveUP.HasExactScaleDepth` in `ScaleDepthFromQuotients.lean`
- `FiveUP.hasExactScaleDepth_iff` in `BasePowerScaleDepthEquiv.lean`
- `FiveUP.TrackF.ExactSpecies.nativeExponentValue`, `nativePrimeSupport`, `nativeExponentValue_exact` in `TrackF_ES12A_OwnerDepthCompatibility.lean`

**Do not change these existing declarations.** The October 9 v0.4.6 API already exposes `primeex_qr_projection` as a bounded native *projection*, explicitly **not** as the full theorem layer. This batch adds the theorem layer but **does not change the API or its version**. API exposure of the certified depth should be considered as a subsequent, independently tested change.

## Deployment to the user's host

From the extracted package directory:

```bash
python3 scripts/install_primeex.py ~/Fork/FiberSpaceCombined
python3 scripts/install_primeex.py ~/Fork/FiberSpaceCombined --install --build
```

The first command runs a precheck only. The second copies **only the seven new `.lean` files** and then compiles them in dependency order via `lake env lean -o`. The installer never overwrites an existing file with different bytes and never edits any original `.lean`, API service, or Lake configuration. Compilation uses the **user's existing** `lean-toolchain`, Mathlib, `.lake`, and already-built kernel dependencies. It writes one `BUILD_<module>.log` per file in the extracted package directory and produces `LOCAL_RUN_RECEIPT.json` if successful. All `.olean` outputs are written to the target kernel root; imports of the new modules are therefore resolved in dependency order.

If the actual project chooses a different root module directory, follow its existing import/olean conventions rather than rewire the original kernel. Re-run the precheck in the correct root. If compilation fails, send the first error log rather than silently adding axioms, `sorry`, `decide`, `native_decide`, or changing any existing declarations.

### Acceptance gates

- PEX1–PEX3 compile and prove exact reconstruction / native quotient compatibility.
- PEX4 and PEX5 compile with no `sorry`/custom axioms and no division-by-zero depth claim.
- PEX6 compiles against the user's *actual* ES12A and certifies the existing exponent profile without altering ES species.
- Smoke proofs pass, including `N=12407, x=10` where `er=0` but `r≠0`.
- Collect `#print axioms` reports for the main new theorem names, including `reconstruct`, `two_zero_iff_sq_dvd`, `depth_iff_powers`, and `es_exponent_eq_of_primeDepth`.
- Record exact Lean/Lake/Mathlib revision, build logs, API health/version before and after, and unchanged hashes of original files.

## Deferred scope (deliberate)

- No ES #8 species population theorem is asserted by these six modules; existing species remain unchanged. The separate October 8 developer memo specifies finite signature counts and open bounded Goldbach intersections.
- The historical September 21 `M * B^E + C` generative exponent and modular exponent-phase field are **not identified** with `eQ` or with prime valuation. A future typed extension can bridge them under normalization.
- No claimed new Goldbach or Twin Prime result, no CRT, no replacement for 5iBER native arithmetic, no inferred API optimization.

See `BASELINE_SOURCE_SHA256.json` and `VALIDATION.json`. **Kernel compilation has not been performed in the present execution environment, where Lean/Lake are absent.**
