# Growing full wave and Korial obstruction

The module has 35 public theorems, 13 definitions and four private helpers in 564 lines. It imports only standard discrete arithmetic, finite-set and tactic modules. It uses the requested native namespace with the current module/public import/exposed-section header. No old supplement or project kernel module is imported.

## Checked statements

- `discrete_gap_phase_iff` proves the exact half-open tile/open-gap condition: a tile fits between P and Q iff `2*W - P%W <= Q-P`, under positive W and P<=Q. The double-width corollary, the 113..127 width-ten failure, and E=46/W=6 primal-versus-paired separation are proved.
- A factorial corridor gives an aligned primal-blocked tile beyond every initial quotient, hence a first blocked quotient. The proof does not estimate an efficient numerical first occurrence.
- Every width-W tile is the disjoint union of W/w aligned width-w tiles when w divides W and w is positive. A local witness transfer uses only those actual subtiles; the predicate remains unchanged. It does not transfer between incompatible clips or between different source banks.
- `korialWidth a L` is `a.ascFactorial L`. Its factorial ratio, divisibility under length extension, both requested divisibility chains and the value `korialWidth 4 4 = 840` are proved. The ratio requires a>0.
- Reflection n -> E-n is a bijection between the exact stated interiors when W>0, W divides E and `(q+1)*W <= E`. The final guard prevents natural subtraction from folding out-of-frame addresses onto zero. The result holds for every interior integer and consequently for the appropriately parity-restricted interior.
- The finite CRT construction gives, beyond every initial quotient, an aligned tile whose every slot has a proper assigned prime divisor greater than W. The assigned primes form a strictly increasing sequence, so assignments are distinct. Their least-factor identity is not asserted.
- `discrete_surviving_schedule_unbounded` proves a precise necessary growing-width conclusion: if a positive width schedule has a prime witness in every positive-quotient full tile of every scanned prefix beyond an anchor, its widths must be unbounded. One factorial corridor simultaneously blocks every width up to any proposed bound. No sufficient growth rate is claimed.

## Correction to the distinct-LPF request

The distinct-LPF formulation is false for W=14. The rough offsets are 1,3,5,9,11,13. For every positive quotient q, two corresponding addresses have least prime factor 3:

| q modulo 3 | Repeated-owner offsets |
|---|---|
| 0 | 3 and 9 |
| 1 | 1 and 13 |
| 2 | 5 and 11 |

At q=0, offset 3 is prime, so an entirely composite rough tile is impossible. `discrete_width14_distinct_lpf_impossible` proves that no quotient satisfies both total rough-slot compositeness and injective LPF assignment.

The current Batch11 arithmetic source itself uses distinct assigned primes and separately counts the image of the LPF assignment. The corrected CRT theorem follows that actual source distinction.

## Integration and evidence limits

The physical finite sets are self-contained `Finset Nat` definitions. Their native-carrier identities have not been asserted or replaced with lookalike native structures. The paired separation theorem uses literal endpoint primality on its stated interval; it is not a claim of a newly imported FTDM `frameWinners` identity. The Korial formula matches the mathematical ratio of the current shifted native schedule, but no theorem equating its `AnchorSeq` object has been imported.

All 35 public theorems are audited individually, and independent kernel replay passes with only the three permitted foundations. The raw delivered source contains none of the prohibited identifiers, including comments. This source-level result does not assert the stronger literal prohibition over every transitive Lean/Mathlib implementation file; that contract is audited separately by the parent task.

The exact current research and native source hashes and provider links are in `GrowingFullWaveKorialObstructionSources.json`. No numerical sweep, old kernel duplication or source modification is part of this module.
