# ShortCreditUnion mathematical and carrier review

Reviewed source: `MURClosure/ShortCreditUnion.lean`.
Source SHA-256: `f4b7a58e911908bfe3be1354c5e1a9e0f641acc4e34344a93dc35b7adbc07089`.
Inventory at review: 12 public theorems and 7 definitions.
This is a read-only mathematical review. Root owns the strict compile, axiom audit and kernel replay; this review did not edit proofs or rerun those checks.

## Conclusion

The first-source partition, overlap subtraction, combined credit floor and selected-stage receiver are mathematically sound. No double-credit error, reversed intersection bound, missing low-owner branch or unjustified positive natural difference was found. The final target budget remains an explicit strict hypothesis.

## Exact first-selected-source partition

`firstSelectedCreditRow ell` is the actual proper-credit set for ell with the union of all strictly earlier selected sources removed. For any physical address in the selected credit union, the finite nonempty set of selected sources striking that address has a least member. The address belongs to that member's first-source row. Distinct first-source rows are disjoint. This proves exact cardinal conservation for arbitrary finite Q, including sparse and empty banks.

The owner here is the least *selected* proper source. It need not be the reflected endpoint's global least prime factor if that factor is absent from Q. The code and theorem names preserve that distinction.

## Direction of the quantitative overlap bound

For each source ell, the earlier removed intersection is a union of pair intersections with t<ell. The union bound gives an upper bound on that removed cardinal. Each actual pair intersection is contained in the intersection of its two raw carriers, so the raw-pair cardinal is a valid upper ceiling. Individual `shortCreditLowerBound` values are lower bounds on actual source-credit cardinalities.

Therefore each expression `lower(ell) - sum earlierOverlap(ell,t)` is below the corresponding first-source row. Natural subtraction truncates separately for each row before the rows are summed. Multiple intersections may be subtracted more than once within a row; this only weakens that row's lower estimate. It cannot create extra credit. Triple overlaps require no positive correction because the argument is a conservative union bound inside the exact first-source partition.

## Combined floor and loss cap

The four retained estimates are the old later-source whole-period maximum, the incorporated-source whole-period maximum, the best single-source short-window estimate, and the additive first-source estimate. Each is bounded by the same actual credit union. Taking maxima therefore preserves them without adding overlapping credit.

The union-floor results require positive selected sources where the short-window bound needs them. The actual loss-cap theorem strengthens this to primality of every source in Q, which is the required hypothesis for the credit union to be contained in reflected-composite rejections. Thus a merely positive nonprime source bank is not silently accepted by the final receiver.

For p<5, `murUpperShortCreditRowCap` returns the old row cap unchanged. In the full even-target ledger, p=2 remains absent by the existing proved resonance pruning; p=3 is retained whenever nonresonant. No high-owner collision mask is incorrectly applied to the p=3 branch. Earlier and full owner sets retain all cofactor ranks.

For p>=5, the new row cap is the minimum of the previous valid cap and joint-owned cardinal minus the combined credit floor. Because the floor is at most actual rejected cardinal and the existing joint balance is exact, this subtraction remains above actual aligned losses. The minimum preserves the old fixed-Q cap.

## Selected-stage receiver

The receiver selects the canonical square-horizon native stage through `exists_square_horizon_stage`. The earlier-owner sum is still strict in p<q and excludes target-dividing owners, while the final-source cap is zero when q divides 2M. This avoids charging the final source twice. The source bank Q is explicitly prime-certified.

The strict margin `earlierShortCap + guardedFinalCap < supply` implies that the guarded final capacity is below the actual earlier-clear candidate cardinal. The natural-subtraction step uses the strict margin and does not infer positivity from a truncated zero. The conclusion is an actual frame winner below M for the same fixed target 2M. No cross-target transport or all-target positivity is claimed.

## Material limits for reporting and computation

- The actual credit union grows with Q, but the additive first-source lower estimate is not proved monotone in Q. Adding an earlier source can increase overlap deductions from later rows while its own lower bound is small. The combined maximum preserves its component estimates for a fixed Q; it does not prove preservation of a previous combined value after changing Q. No such monotonicity theorem appears in the module.
- Large conservative raw intersections can drive several per-source floors to zero. The maximum with the single-source and whole-period estimates protects against that loss for the same Q, but does not establish a positive credit or a strict target margin.
- Raw pair intersections are exact finite physical carrier intersections, with all square guards retained. This module does not itself turn two differently square-clipped raw windows into a single explicit lcm residue-window formula. The imported individual raw-window equalities support such a bridge; until one is supplied, any diagnostic's direct CRT pair-count formula should be described as a computational evaluation with its own checks, rather than as a separately proved pair-clock identity.
- The low p=3 branch retains its previous actual aligned-row information. The full cap should not be described as consisting solely of independent symbolic prime-distribution bounds.
- No primality test on reflected addresses is introduced in the raw carrier or its pair intersections. Prime-source certification and the existing proper-square guards provide the link from credit to rejected composites.

## Related reviewed modules

- `MURClosure/ShortWindowCredit.lean` — exact raw-minus-veto identity, single-source lower bound and individual small-period windows.
- `MURClosure/IncorporatedCreditClock.lean` — incorporated-source whole-period coefficient and lower bound.
- `MURClosure/SquareHorizonStage.lean` — canonical stage selection and square-horizon guards.
- `MURClosure/PromotionOwnerLedger.lean` — exact earlier-clear candidate conservation.
