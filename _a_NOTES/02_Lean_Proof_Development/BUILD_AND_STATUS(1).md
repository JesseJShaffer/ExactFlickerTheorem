# 5UP UnitModular compatibility — Gates A–F and G0 preflight

**Date:** 2026-09-22. **Source status:** Authored against supplied V2 source and the earlier FactorialFirstOwner kernel; **NOT independently Lake/Lean compiled**. The user reports that the earlier six files, the V2 modular-zero/Unit/square files, and the FactorialPrimorialCRTAdapter environment are available; this package makes no independent certification claim.

## Install

Copy the seven `UnitModular*.lean` files to the **same Lean source root** as the already compiled files. The earlier uploads named `FactorialModularZeroSupport(1).lean`, `FactorialUnitCoordinateBridge(1).lean`, `FactorialSquareCoordinateBridge(1).lean` must remain in that project under the original importable basenames **without `(1)`**:

- `FactorialModularZeroSupport.lean`
- `FactorialUnitCoordinateBridge.lean`
- `FactorialSquareCoordinateBridge.lean`

Do not overwrite/redefine the six first-owner modules or the three certified V2 files. This package imports them as prerequisites. `UnitModularCRTPreflight.lean` additionally imports the user's `FactorialPrimorialCRTAdapter.lean` and whatever pinned CRT files *that* adapter already imports.

## Build sequence

```bash
set -e
lake build UnitModularZeroDefs.lean
lake build UnitModularOwnerPrime.lean
lake build UnitModularProcessionCompatibility.lean
lake build UnitModularOwnerLayers.lean
lake build UnitModularFactorialBridge.lean
lake build UnitModularExponentFiber.lean
lake build UnitModularCRTPreflight.lean
```

After the successful build, check all new files for prohibited proof escapes (comments containing the words are not proofs):

```bash
for f in UnitModular{ZeroDefs,OwnerPrime,ProcessionCompatibility,OwnerLayers,FactorialBridge,ExponentFiber,CRTPreflight}.lean; do
  grep -nE '^\s*(sorry|axiom|native_decide|decide)\b' "$f" || true
done
```

Suggested axiom audit (use one statement per module after successful build):

```lean
#print axioms FiveUP.UnitModular.unitZ_eq_one_iff_prime
#print axioms FiveUP.UnitModular.square_diagonal_iff_square
#print axioms FiveUP.UnitModular.extractedProduct_mul_survivorProduct
#print axioms FiveUP.UnitModular.standardPrimeProduct_factorization
#print axioms FiveUP.UnitModular.stack_layer_duality
#print axioms FiveUP.UnitModular.derivedGenerators_at_cutoff_eq_existing
```

## Gate mapping

| Gate | File | Content / limitations |
|---|---|---|
| A | `UnitModularZeroDefs.lean` | Aliases of previously compiled V2 zero-support, Unit/Inverse/Square constructors and all-integer owner layers. No duplicate kernel. |
| B | `UnitModularOwnerPrime.lean` | Reuses compiled first-owner, detection and `minFac` equivalence; extends C04 with `unitY=n ↔ prime` and `unitZ=1 ↔ prime`. |
| C | `UnitModularProcessionCompatibility.lean` | C05/C06/C07/C08 and C15 comparisons to historical `UnitProgression.Y`, `Z`, `Y_inv`, `Z_inv`. If the *pinned* axis names changed, adapt **this file only**. |
| D | `UnitModularOwnerLayers.lean` | C09–C12 and exact finite extracted/survivor partition; distinguishes full owner layers from sqrt-limited extraction. |
| E | `UnitModularFactorialBridge.lean` | C13 exact products against `domainProduct n = ∏ m∈[2,n],m` and finite prime product; **`domainProduct n = n!` as a Lean theorem is still a separate Mathlib bridge**. |
| F | `UnitModularExponentFiber.lean` | C14 finite exponent-stack/exponent-layer duality, plus bounded pair incidence and owner × exponent state. **Completeness beyond bounded representation and exponent nesting are future lemma targets.** |
| G0 | `UnitModularCRTPreflight.lean` | Import-chain and generator/CRT period compatibility only. **Not** an obstruction-family replacement or global PIE/Bonferroni elimination. |

## Mathematical boundary and follow-up

- `unitY` still represents the least prime factor for n≥2; `inverseY` is its cofactor and `inverseZ` its least prime factor. The square selector is the *largest divisor no greater than sqrt n*, which gives a diagonal for **all** nontrivial perfect squares, not only prime squares.
- V4 first-owner layers partition integers horizontally without overlap; MUR reflected-pair or incidence overlap budgets remain separate.
- The next C13 substep is to **prove** `domainProduct n = Nat.factorial n` using the pinned Mathlib, then specialize the low-owner/high-survivor product as the primorial identity. Do not silently treat the theorem about `domainProduct` as a kernel proof about `Nat.factorial`.
- To build a real Gate G, supply the current source definitions of the specific MUR obstruction set, the precise current overlap count to replace, and the pinned FiberSpace/CRT imports. The uploaded `FactorialPrimorialCRTAdapter.lean` gives generator and period compatibility, not the obstruction-level equivalence.
- A failed build diagnostic is useful: return the **first** error and its surrounding source lines; don't skip failing gates.
