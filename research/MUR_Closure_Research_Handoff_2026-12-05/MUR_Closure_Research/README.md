# MUR Closure Research handoff

**5 December 2026 · ExactFlickerTheorem supplement, V6 through V12, with the December Pven diagnostic reconstruction**

The seven releases contain 26 production Lean modules and 528 public theorem entries. Their original compilation, axiom and kernel-checker records accompany the sources. V6 also includes a separate optional ten-theorem native bridge audit. The historical 485-theorem inventory predates these releases and overlaps them.

## Read the handoff

| Location | Contents |
|---|---|
| [Release history](guide/History.md) | The original research sources, the baseline, seven release summaries, finite improvements and mathematical corrections. |
| [Verified mathematics and open proofs](guide/Verified_math_and_open_proofs.md) | Exact Species, full indexed RSC, actual LPF/GPF bounds, native square-onset counts, phase-clock recurrence, conditional FTDM interface and closure obligations. |
| [Pven status and reconstruction](guide/Pven_status.md) | Recovered native source references, the missing draft, exact owner/multiplier coordinates, all twelve reconstructed rows and the upper-owner selector. |
| [December kernel comparison](guide/Current_kernel.md) | The v2.9.0 / Run 23 tracker, pinned toolchain, matched native source hashes, relevant three-pair and Exact Species modules, and integration status. |
| [Production module index](guide/Module_index.md) | Link to every production source, its line and theorem count, its release receipt and optional object checkpoints. |
| [Complete research Page](ledger/MUR_Coverage_and_Formal_Closure.md) | A Markdown export of all 1,051 blocks through section 39, Page revision 23. This historical snapshot timestamps its findings independently of the December kernel comparison. |
| `releases/v6` through `releases/v12` | The 450 files from the seven proof packages, with file bytes and per-release relative paths preserved. Each version includes its production sources, original evidence and delivered diagnostics. |
| `diagnostics/pven_reconstruction` | The December finite Python check and deterministic result. |
| `provenance` and `SHA256SUMS` | Original archive identities, production-source checks, scope of the December comparison and package integrity. |

## Mathematical result

For even target E = 2M, the full upper-prime rail consists of primes g with M < g ≤ 2M−3. Its lower reflection x = 2M−g is at least 3. Every composite reflection has one least-prime owner, and its physical address also has an indexed Exact Species record. Pven ownership identifies which prime receives the loss. RSC describes its exponent structure. FTDM preserves the physical address on which the two endpoints must pair.

The V12 selected obstruction uses actual LPF, actual GPF, complete indexed registers at both endpoints, both reciprocal clips and the physical square-onset Flicker pulse. These give exact counts on the chosen support. In the twelve diagnostic rows the summed single-cell ceilings remained weaker than the shared cofactor prime window. At M = 2,097,153 and upper owner 1,451 the final bound was 189 and the exact obstruction count was 152. Other stages have quantitative successes. In particular, the admission row at p = 17 and r = 31 advanced from a floor of 0 to 132, then 306 and finally the exact count of 341 in V11.

The closure objective is a uniform proof that the total of the disjoint composite-reflection owner buckets plus one fits within the upper-prime rail. This leaves a physical prime pair. The V12 FTDM receiver accepts a strict comparison as an explicit hypothesis. Its donor pulse already counts upper primes with prime reflections. Chapter 7 of the V12 update and the proof ledger describe the missing independent inequality, its possible promotion through anchor/coset bisection, and the full decoder obligations. The reported historical ES_Zeros dependency on `sorryAx` in `full_MUR_success` remains unresolved.

## What can be reproduced

From the extracted archive root, the finite reconstruction runs with the Python standard library. It checks its two archived V12 input files, recovers the native support under the LPF/GPF and species screens, and verifies the support, selected, and full-key catalog digests for every row.

```sh
python3 diagnostics/pven_reconstruction/pven_pairs.py --v12-dir releases/v12/Diagnostics --output pven_replay.json
cmp pven_replay.json diagnostics/pven_reconstruction/results.json
```

For package integrity on a system providing GNU coreutils, run the following from the extracted root.

```sh
sha256sum -c SHA256SUMS
```

For a Lean replay, use a separate working copy with the recorded native dependencies and the pinned Lean 4.36.0 / Mathlib environment. Build V6–V12 in dependency order. The module index follows each release's recorded order. The version directories preserve the original diagnostics, scripts and recorded command lines. Some original commands reference machine-local absolute paths and the stored runner. V8 and V9 supply portable replay helpers, and the V12 verifier accepts explicit runner and object-root arguments. The freeze and runtime records in V12 identify the exact prerequisites. The linked pre-V6 package contains the original native source snapshot. The optional compiled-object base and deltas remain available separately from this source handoff.

This delivery checked archive contents, source digests, recorded gate outcomes and the finite Python reconstruction. The original Lean receipts apply to their recorded environments. Fresh integration against the user-supplied December kernel and the result of the build Jesse reported in progress remain unverified.
