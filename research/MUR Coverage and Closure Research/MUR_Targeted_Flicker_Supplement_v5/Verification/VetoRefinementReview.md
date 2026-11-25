# Read-only review of the grouped-veto refinement

## Finding and scope

No material mathematical correctness gap was found in the requested review of `MURClosure/VetoOwnerLedger.lean` and `MURClosure/VetoCreditBudget.lean`. The source statements and proofs preserve the actual cofactor carrier, earlier-owner veto set, proper reflected-source onset, overlap-safe cardinality direction, full owner horizon, and native selected-stage receiver.

This is an independent source and mathematical review. No proof source was edited and no compilation, axiom audit, or replay was rerun. The root agent owns those verification records. The reviewed source hashes are recorded at the end of this note.

## 1. The selected block cannot add a spurious veto

For one row, write `R = shortCreditRaw E L U p ell` and `T = shortCreditVetoSources E p ell`. The actual block is `T ∩ B`, as defined by `shortBlockSources`. Its grouped raw carrier is

\[
G=R\setminus\bigcup_{t\in T\cap B}V_t,
\qquad V_t=\{k\in R:t\mid k\}.
\]

The remaining charges range over `T \ B`, and each remaining veto is restricted to `G`. Thus elements of `B` outside `T` have no effect, and `B` need not itself be a prime set. This is distinct from `Q`, whose entries must be prime in the final credit-to-rejected-address and loss-cap arguments.

The underlying `T` consists of the native earlier primes through `p−1`, with the reflected source's self-veto omitted only when it is impossible because that source does not divide the target. The inherited `jointProperCredit_eq_shortCreditRaw_sdiff` proves that pruning under `ell>0`; it is not an independence approximation. `VetoOwnerLedger` then proves the exact decomposition

\[
\text{jointProperCredit}
 =G\setminus\bigcup_{t\in T\setminus B}(G\cap V_t).
\]

The first-veto rows are also an exact disjoint partition of the physical exclusion union. The selected numerical minimum assigns each excluded address once. No excluded address is assumed to have a unique prime divisor.

## 2. Empty/full blocks and empty physical windows

`shortBlockLowerBound_empty` gives exactly the preceding lower bound at `B=∅`. `shortBlockLowerBound_full` gives exactly the actual single-row owned credit when `B=T`, under the inherited guards `5≤p` and `0<ell`.

All objects are finite-set filters and set differences on the original raw carrier. An empty raw carrier, including an inverted or inactive physical window, makes every veto and both floors empty/zero. Natural subtraction is intentionally truncated; no unsigned subtraction is silently treated as an integer identity. The exact full-block theorem does not need a nonempty-window or positive-credit assumption.

**Qualification:** exactness at `B=T` concerns one individual credit row. It does not make the multi-source additive union floor exact: summing pair-intersection ceilings can still overcharge an address lying in several earlier selected credit rows. The existing maximum with other certified floors remains valid but can remain conservative.

## 3. The lower-bound improvement has the correct subtraction direction

Let `V` be the union removed by the grouped block, let `v=|V|`, and let `s_G` be the sum of remaining veto counts restricted to `G`. The proof establishes

\[
|G|=|R|-v,
\qquad
v+s_G\le\sum_{t\in T}|V_t|.
\]

The first inequality uses the block union bound and the fact that remaining grouped vetoes are subsets of the corresponding original vetoes. Using the valid natural-number identity `(a−b)−c=a−(b+c)` gives

\[
|R|-\sum_{t\in T}|V_t|
\le (|R|-v)-s_G.
\]

This is exactly `shortCreditLowerBound_le_shortBlockLowerBound`. It remains valid if either displayed subtraction truncates to zero. Separately, the remaining-veto union cardinal is at most its sum, so subtracting that sum gives a lower bound on actual owned credit. The proof never reverses a truncated-subtraction inequality.

## 4. Grouped pair ceilings bound the actual owned intersections

For each selected credit source `ell`, the actual owned credit is a subset of its grouped raw carrier. Consequently,

\[
|C_{ell}\cap C_t|\le |G_{ell}\cap G_t|.
\]

The code uses these intersections of actual finite physical carriers, even though the effective veto block can differ between rows because each row intersects `B` with its own `T`. No equality of those row-specific veto sets is assumed.

Each source's subtraction includes only the earlier selected sources `t<ell`; the inherited exact first-selected-credit partition justifies the resulting additive lower bound on the union. The subtraction is truncated separately within each row. Grouping improves the individual floors and can only decrease the raw pair ceilings, so `shortCreditFirstSourceFloor_le_blockCreditFirstSourceFloor` has the correct direction.

`blockCreditCombinedFloor` takes a maximum of the old combined floor, the best grouped single-row floor, and the grouped first-source sum. Every component bounds the same actual union. Taking their maximum avoids crediting their overlaps a second time.

## 5. Physical loss caps, the source-three branch, and arbitrary rank

For prime selected credit sources, the proper condition `ell²≤E−p*k` excludes the prime-self false positive. Therefore `jointCreditUnion_subset_rejected` places every credited cofactor in the actual reflected-composite rejection set. The exact row balance is

\[
|\text{aligned loss}|+|\text{rejected}|=|\text{joint owned carrier}|.
\]

Since the grouped floor is no larger than the rejection count, subtracting it yields a genuine upper bound on aligned losses. The new row cap is the minimum of this bound and the preceding cap, so it does not weaken the preceding estimate.

For `p<5`, the definition delegates to the preceding low-source branch. Following that branch through `ShortCreditUnion`, `ProperCreditBudget`, and `UpperRasterCollision` preserves the exact aligned source-three count: the collision cap is exact there, the later-source floor has its `5≤p` guard disabled, and the aligned count is no larger than the owned carrier. Source two is removed by the exact target-dividing condition, since `2 | 2M`; it is not omitted from an incomplete owner classification.

The full aggregate ranges over every prime owner through `sqrt(M−1)`, excluding only target-dividing rows. Its underlying `ownedPvenCofactors` allows arbitrary composite cofactors subject to the native prior-primorial ownership gate. There is no cubic cutoff, semiprime-only replacement, or omitted higher-rank tail. The promotion sum restricts this same full owner bank to `p<q`; the final selected source is handled separately by the existing guarded capacity theorem.

## 6. Scope of the final selected-stage receiver

`square_horizon_blockCredit_budget_winner` requires `A>0`, `M≥26`, and primality of every selected source in `Q`. It internally obtains the actual native stage whose next source is the greatest prime with square at most `M−1`, together with the next-prime square-stop guarantee. The stage is not left as an external existence assumption.

Its remaining numerical hypothesis is precisely

\[
\text{earlier grouped loss cap}
+\begin{cases}
0,&q\mid2M,\\
\pi(\lfloor(M-1)/q\rfloor)-\pi(q-1),&q\nmid2M
\end{cases}
<\pi(2M-3)-\pi(M).
\]

The earlier-candidate balance and the guarded final-source capacity convert this strict hypothesis into an actual `a ∈ frameWinners A (2*M)` with `a<M`. Natural truncation in the candidate floor is handled through `Nat.lt_sub_iff_add_lt`; the strict summed premise supplies exactly the needed positivity.

The theorem does not establish that strict inequality for all targets, nor certify a particular numerical diagnostic. It also does not prove that a fixed small block or source bank suffices uniformly. Those are quantitative application obligations, not gaps in the proved implication. Full-block single-row exactness does not remove the remaining multi-source overlap conservatism noted above.

## Reviewed source identity

The hashes below identify the exact source text read for this review; they do not represent a new compile or replay claim.

- `MURClosure/VetoOwnerLedger.lean`: SHA256 `253c0a31f36cd0a37aa2df42d843fcd331384f4e6ca1b03aa069501122a9602d`; 11 public theorem declarations.
- `MURClosure/VetoCreditBudget.lean`: SHA256 `60e476d23d845caba105d6e78cf72d222c4d202ee11cc1e04324f5fc621f1c78`; 7 public theorem declarations.
