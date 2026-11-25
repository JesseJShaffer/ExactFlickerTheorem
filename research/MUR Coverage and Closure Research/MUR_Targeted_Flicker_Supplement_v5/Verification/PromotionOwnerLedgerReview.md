# PromotionOwnerLedger mathematical and carrier review

Reviewed source: `MURClosure/PromotionOwnerLedger.lean`.
Source SHA-256: `ef43e66f43d75066b9acc6789a2a91a334f6fc28af5a6e4761bb6dbb1ae21b28`.
Inventory at review: 9 public theorems and 2 definitions.
This is a read-only mathematical review. Compilation and axiom verification are recorded by the separate module audit; this review did not rerun them.

## Conclusion

The exact carrier identities and the guarded conditional receiver are mathematically sound. No missing rank class, prime-self loss, double charge of the final owner, or unsafe natural subtraction was found. The module gives an explicit quantitative sufficient condition for a native winner at the fixed target. It does not establish that condition for every target.

## Carrier and ownership checks

1. `not_earlierOwnersClear_iff_composite_minFac` correctly excludes prime seeds. For an endpoint at least 2, failure of clearance is exactly compositeness together with a least prime factor strictly below the new source. It does not replace the native disjunctive clearance predicate by roughness on prime endpoints.
2. `earlier_clear_card_add_owner_rows` partitions failed donor addresses by their actual endpoint LPF. Every composite LPF satisfies its square bound and therefore belongs to the full owner set. The fibers are disjoint because each physical address has one LPF. This identity needs no square-stop or cube restriction.
3. The specialization uses the same upper prime bank `(M, 2M-3]`, whose complements lie in `[3, M-1]`. Converting donor rows to aligned owned-cofactor rows preserves that physical alignment. The supply is exactly `pi(2M-3)-pi(M)`.
4. Target-dividing earlier owners are absent for a proved reason: a prime donor struck by such a source would have to equal the source, whereas the owner's square bound places it below every donor on this upper bank. Source 2 is consequently removed; source 3 remains whenever it does not divide the target. Inner credit sources are not erroneously subjected to this outer-owner pruning.
5. The strict owner cutoff `p < q` keeps the final source outside the earlier sum. All earlier Pven ranks remain available in `alignedOwnedPvenCofactors`; no semiprime assumption is imposed there. The prime-cofactor restriction is confined to the final row, where LastSourceCapacity proves it from earlier clearance and the square/cube bounds.

## Bounds and guarded receiver

The earlier cap takes the minimum of two valid upper bounds for each row: the existing collision cap and the joint-owned cardinal minus an overlap-safe credit union. Primality of every member of the credit-source bank Q is required where the cap is used to bound actual loss. The purely finite-set monotonicity statements correctly do not need that hypothesis.

Natural subtraction in the candidate floor is sound. It gives zero when the earlier cap exceeds supply; it does not create a positive candidate count in that case. The receiver instead assumes the strictly stronger usable inequality `earlierCap + guardedFinalCap < supply`. Combined with the exact candidate balance and earlier-loss bound, that inequality implies `guardedFinalCap < actualCandidateCard`, which is exactly the proved last-source receiver's input.

The final guarded cap is zero when q divides 2M and otherwise is `pi(floor((M-1)/q))-pi(q-1)`. Its resonance pruning is proved on the actual failure bank. The square is retained in the nonresonant reciprocal interval. The conclusion is an actual native winner strictly below M, not an unproved transport of a winner from another target or copy.

## Material qualifications

- The strict supply/capacity margin remains an explicit hypothesis. Neither full-period promotion growth nor this ledger alone proves a uniform positive margin.
- The prime-counting supply is exact, but the earlier cap and final reciprocal cap can be larger than actual losses. The sufficient inequality need not be necessary. The final reciprocal catalog can include products whose reflected donors are not in the actual prime bank.
- The p=3 collision branch retains its existing actual aligned-row information. The resulting cap is therefore not entirely independent symbolic prime-distribution data.
- Enlarging Q can improve the earlier cap, but using every credit source through the donor square-root horizon amounts to explicit primality exclusion on that finite bank. This alone is not a uniform symbolic lower bound for all targets. Even complete earlier credits do not make the separate ambient final-source cap an exact final-loss count.
- A `PnPlusOneEvolutionStep` is an input. The theorems require q>=5 and `M-1 < p_after^2`; they do not require q to be the last prime below the square-root horizon. That interpretation needs a selection adapter if claimed.

## Existing source-selection APIs and remaining adapter

No assembled constructor selecting a `PnPlusOneEvolutionStep` at `q <= sqrt(M-1) < r` was found in the retrieved compiled native source set. This is a scoped source finding, not a claim about every file in the wider project.

Available native APIs are:

- `ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource.exists_unique_nextPrimeAboveCutoff (N : Nat) : exists unique q, IsNextPrimeAboveCutoff N q`.
- In the same namespace, `prime_dvd_primorialUpTo_iff`, with a prime p, states `p divides primorialUpTo N` iff `p <= N`; `primorialUpTo_pos` supplies positivity.
- `ExactFlickerTheorem.LimitsAndBounds.PrimeProgressionPnPlusOneRules.exists_boundedNextPrimeClamp`, for a prime p>=3, constructs a consecutive-prime anchor starting at p and with next prime below 2p. LastSourceCapacity already reuses this result.
- `ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping.unique_step` uses `Nat.findGreatest Nat.Prime (E-3)` to select the last prime below a finite cutoff. Its actual conclusion concerns even-target stepping, so it is a selection pattern rather than the desired square-root theorem.

A direct adapter can set `H=M-1`, `N=H.sqrt`, `q=Nat.findGreatest Nat.Prime N`, choose r using the native next-prime theorem, and set `W=primorialUpTo(q-1)`. For H>=25, the prime 5 witnesses nonemptiness and gives q>=5. Maximality gives N<r, hence H<r^2. The native primorial divisibility characterization proves q does not divide W, that all prime divisors of W are below q, and that W>=2, supplying the remaining structure fields. This adapter was not implemented or independently audited in this review.

A literal last-prime-below-square-root selection with q>=5 needs M>=26. For 6<=M<26 the current receiver can instead use a separately constructed fixed 5-to-7 stage, because H<25<49; alternatively handle that finite initial range separately. Do not silently impose q>=5 on a smaller last source.

## Native source references

- [FactorialPrimorialGeneratorSource](https://drive.google.com/file/d/1aQI6UNESMlZze2o4Kmwe5rrtakdZPIUs/view) — next-prime existence and primorial divisibility.
- [PrimeProgressionPnPlusOneRules](https://drive.google.com/file/d/1jb-_0MacY0BoaHUNYFGYEKNdR7E6yg4W/view) — bounded next-prime clamp.
- [PnPlusOneFlickerEvolution](https://drive.google.com/file/d/11t6UloT-M2CN6q2XIiq2-ZEVeiJ923X5/view) — exact `PnPlusOneEvolutionStep` fields.
- [ForwardBitmapStepping](https://drive.google.com/file/d/1hh3DLiqi4frbSUiBIc8dMvYcOzFkKHlO/view) — finite greatest-prime selection pattern in `unique_step`.

## Subsequent verified selection adapter

The local selection obligation identified above is now closed by `MURClosure/SquareHorizonStage.lean` (SHA-256 `18b02c2baceac0909366e9ed6f6afe1eb9e3a60b462dc56e4074cd5b274d7c5d`). `exists_square_horizon_stage` constructs the actual native stage with the canonical last source, complete preceding primorial, and both square bounds for every M>=26. `square_horizon_guarded_budget_winner` selects this stage internally and requires only the explicit proper-credit-floor plus guarded-final-cap inequality at that selected source. The new module passed strict compilation, all three public theorem axiom audits, and leanchecker replay; see `Verification/SquareHorizonStageAudit.json`. The strict budget inequality remains unproved uniformly. The earlier finding that the retrieved native files did not already package this adapter remains a source-provenance observation, no longer an outstanding local construction task.
