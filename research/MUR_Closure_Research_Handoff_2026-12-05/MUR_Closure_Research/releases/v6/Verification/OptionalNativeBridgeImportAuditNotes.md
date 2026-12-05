# Optional concrete native bridge: dependency scope

This is a separate, read-only source-import audit of `native_integration_audit/ConcreteCarrierBridgeAudit.lean`. It does not replace the standalone three-module audit or certify that the native project was rebuilt from newly downloaded sources.

## Findings

The optional harness resolves **3,755 source modules**, including the three new modules and **41 cached native project modules**. No import is unresolved. Its full reachable closure contains **no `Mathlib.Analysis`, `Mathlib.Data.Real`, or `Mathlib.Data.Complex` module**.

No actual real or complex mathematical carrier was observed. The lexical scan reports one additional candidate, which remains visible in the JSON: `Mathlib.Algebra.Star.Basic:373`, `alias Complex.conj_conj := starRingEnd_self_apply`. Source inspection shows that this aliases a theorem for an arbitrary `R` with `[CommSemiring R] [StarRing R]`; it neither introduces nor instantiates the complex carrier. The receipt records the source hash, generic context, aliased theorem, and classification. Quoted module names in the directory linter are also retained as metadata references. This is a source-level audit, not a separately formalized type-dependency theorem.

The optional harness and all three new module sources contain zero prohibited raw tokens. The cached native project closure contains exactly two prohibited raw-token occurrences, both in comments:

| Native module | Line | Raw occurrence | Code candidate count |
|---|---:|---|---:|
| `ExactSpecies.Catalan.CatalanWeightingFunctions` | 45 | `decide` in “0 decide” | 0 |
| `Topologies.Domains.NaturalNumbers` | 38 | `maxRecDepth` in documentation | 0 |

No prohibited code candidate was found in the 41 cached native source files after the documented lexical comment/string filter. The filter is not a complete Lean term parser. Because the user's literal rule includes comments, these two occurrences still fail that literal native-project requirement. The full Lean/Mathlib/package closure also contains prohibited source tokens, as recorded separately in the JSON. Those source counts are not theorem axiom dependencies and do not replace the independent axiom and kernel checks.

## Current-source coverage

Four native files were freshly downloaded and rechecked byte-for-byte against the cache:

- `PrimePulseGenerator/FTDMPrimeSourceGenerator.lean`
- `PrimePulseGenerator/FactorialPrimorialGeneratorSource.lean`
- `Topologies/CoordinateGridTopology.lean`
- `FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.lean`

All four comparisons pass and all four files occur in this closure. The remaining **37 native dependencies** are evidence from the retained cached baseline. The complete native closure was not freshly retrieved or rebuilt by this audit. Hashes for all 41 native files and the four current-source comparisons are in the receipt.

## Packaging and preservation

The optional source does not introduce an observed Analysis/Real/Complex import problem, but its closure cannot be labeled compliant with the literal all-transitive zero-token contract. Keep its proof source and receipts clearly separate from the three standalone deliverable modules, and label its native evidence as cache-backed with four current-source matches. It does not establish full invariant wiring, a canonical receiver connection, or a uniform positive margin.

All three frozen module hashes match the standalone audit. That audit and its manifest remain byte-for-byte unchanged. This audit did not edit Lean sources, compile modules, or repeat kernel replay; the optional bridge's compile, axiom, and replay evidence lives in its own existing receipt.
