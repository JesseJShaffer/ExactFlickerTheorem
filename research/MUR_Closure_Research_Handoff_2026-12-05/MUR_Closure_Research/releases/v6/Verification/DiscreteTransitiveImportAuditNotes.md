# Source closure audit

The read-only audit follows declared module-header imports, including public and meta imports, and each module's implicit Init dependency. It resolves only the reachable files in the pinned Lean, Mathlib and package source roots. The final walk resolves 3,010 distinct source modules with no unresolved imports.

| Selected module | Reachable source modules | Project modules in its closure | Own raw prohibited-token hits |
|---|---:|---:|---:|
| GroupedCreditAdmission | 2,907 | 1 | 0 |
| PureDiscreteFrameRatchetAndRatEnergy | 3,003 | 1 | 0 |
| GrowingFullWaveKorialObstruction | 2,661 | 1 | 0 |

All three selected source hashes match the frozen proof receipts and were unchanged during and after the audit. Each project closure consists only of that new module; no prior MUR project helper is imported.

## Discrete import boundary

No module under `Mathlib.Analysis`, `Mathlib.Data.Real`, or `Mathlib.Data.Complex` occurs in any of the three full import closures. No mathematical real/complex carrier reference was found in the lexically filtered reachable source after distinguishing quoted module-name metadata.

The `Mathlib.Tactic.Linarith` closure was walked separately: 2,508 source modules, zero imports under those three prefixes, and zero mathematical real/complex carrier references. The directory-dependency linter mentions quoted names such as `Mathlib.Algebra.Order.Archimedean.Real` and `Mathlib.Analysis`; those are names in its directory-policy data, not imports or number-system carriers. The JSON preserves these references explicitly rather than reporting them as mathematical imports or concealing them.

## Literal toolchain-wide contract

The new project sources pass their raw scans, including comments. The stronger requirement that every transitive Lean/Mathlib/package source have zero listed tokens does not hold. Concrete reachable examples include:

- `Init/Coe.lean`, line 313: `coe := decide p`.
- `Init/Util.lean`, line 90: `unsafe opaque ptrAddrUnsafe ...`.
- `Init/Util.lean`, line 179: `@[implemented_by withPtrAddrUnsafe]`.
- `Mathlib/Tactic/Common.lean`, line 160: `register_hint 200 omega`.
- `Mathlib/Order/Cover.lean`, lines 501–502: finite Boolean order proofs using `decide`.
- `Batteries/Data/UInt.lean`, line 208: an `omega` proof.

Raw occurrence totals, categorized examples and per-origin counts are recorded in the audit JSON. The source manifest pins every reachable file by path and hash. Raw occurrences are distinct from theorem foundation dependencies. In particular, a source token `axiom` does not by itself establish a new custom axiom, and tactic implementation tokens do not establish a theorem dependency on an additional foundation. The three public theorem audits remain the separate evidence for their foundation sets.

The code-candidate filter is a lexical aid, not a replacement for Lean's full term parser. Raw counts are authoritative for the user's literal anywhere-including-comments condition. Imports are read only from module headers, so later quoted command examples and interpolated diagnostic messages are not mistaken for dependencies.

## Combined import

The final three modules were imported together by `Verification/CombinedImportCheck.lean`. Strict compilation with warnings as errors exited successfully with an empty log. The receipt records each frozen source hash. This checks their joint import compatibility in the same namespace; it does not certify integration with all native FTDM declarations or the eight native invariants.

No selected Lean source was edited, and no mathematical proof or broad kernel build was performed by this audit.
