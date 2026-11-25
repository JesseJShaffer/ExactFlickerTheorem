# Anchored prefix/tail bisection: source findings and new proof bridge

## What is now formally checked

`MURClosure/AnchoredCosetBisection.lean` has 25 public theorems. It compiled with
warnings treated as errors, all 25 declarations were individually axiom-audited,
and independent `leanchecker` replay succeeded. The only listed foundations are
`propext`, `Classical.choice`, and `Quot.sound`. The whole new source passes the
project forbidden-token check and has no resource overrides. Native sources
were not modified.

The module uses bisection in the user's intended sense: retain an established
finite prefix at an arbitrary anchor H, then express the complete symbolic tail
without resetting that prefix. An incidental ordinary-halving identity is named
`card_residueWindow_two_halves`, to distinguish it from the anchored argument.

For a fixed modulus D and canonical residue pattern R contained in [0,D), write
C(a,n) for the number of physical addresses k in [a,a+n) with k mod D in R. The
central exact law is

    C(a,H+tD+r) = C(a,H) + t|R| + C(a+H,r).

The starting phase a+H of the final tail is retained. H need not align with D,
and the formula holds without requiring r<D. Choosing the ordinary quotient
and remainder gives the sharper bounded-tail statement

    C(a,n) = floor(n/D)|R| + C(a,n mod D),
    floor(n/D)|R| <= C(a,n)
      <= floor(n/D)|R| + min(n mod D, |R|).

For D>0, the signed integer discrepancy

    Delta(a,n) = D*C(a,n) - n*|R|

satisfies exact complete-period cancellation and a uniform bound:

    Delta(a,tD) = 0,
    Delta(a,n) = Delta(a,n mod D),
    |Delta(a,n)| <= D*|R|,
    Delta(a,H+tD+r) = Delta(a,H) + Delta(a+H,r).

These are proved discrete laws, not a density approximation or an assumed
positive surplus. They give the required symbolic propagation for a frozen
periodic mask. They do not make donor primality periodic.

## Native row specializations and joint patterns

For fixed owner p, let W be the native `primorialUpTo (p-1)`. The canonical
pattern consists of the residues coprime to W, and its cardinality is exactly
W.totient. The new module proves that `ownedPvenCofactors L U p` equals the
corresponding residue window starting at `lowerCofactor L p`, of length
`U/p + 1 - lowerCofactor L p`. Empty intervals are handled by natural-number
truncation. The lower endpoint retains p and the reciprocal lower bound,
so proper composite ownership starts at p squared and excludes the prime head.

`ownedPvenCofactors_exact_periods` supplies an exact totient-period-plus-tail
count. For prime p, `nativeOwnedCompositeWindow_exact_periods` transports that
count to the actual native composite endpoint set through the previously proved
injective product map. No cofactor primality or rank cutoff is imposed.

The same bridge identifies `cofactorCollisionSlots` with its exact mod-12 residue
window and decomposes `cofactorCollisionClockCount` into complete periods and its
actual clipped tail. The six-family envelope retains its exact coefficient,
4 if 3 divides E and 2 otherwise, under the existing even-target and source
coprimality hypotheses. This does not replace the exact starting phase by a
proportion. The pattern itself is unchanged under E -> E+12t for a fixed source;
the physical interval and activated owner set can still change.

The general `jointResiduePattern D1 R1 D2 R2` lives modulo lcm(D1,D2).
`residueWindow_intersection` proves equality with the actual intersection of
both masks on the same physical clip. Its exact quotient/remainder formula uses
the cardinality of that joint pattern, not the minimum of separate counts.
This API supports the owner/phase intersection with D1=W and D2=12 without
depending on the concurrently developed joint-credit module. The finite
owner-sum anchor theorem preserves each row's own modulus, anchor, and phase.

## Residual domain and anchor evidence

The current native definition is

    ResidualMidpoint M := 4 <= M and not Prime M and not Prime(2*M-3).

The native `residualMidpoint_six_le` strengthens this to M>=6. A requirement
M>=129 is not part of this definition and was not located in the inspected MUR,
Goldbach, or Shield source interfaces. Such a threshold would be an additional
post-prefix restriction, not a replacement for the current larger closed prefix.

The source evidence levels must remain distinct:

| Result | Exact finite range | Evidence in this workspace |
|---|---|---|
| `OtherLocalLawsAndLimits.constructive_small_prefix_goldbach_closure` | 3<=M<=30030, target E=2M | Older compiled baseline theorem; superseded by the larger baseline below. |
| `SquareTailCoverage.goldbach_through_4194304` | Every even 4<=E<=4194304, hence M<=2097152 | Available compiled native baseline. Its certificate is a kernel-checked finite bitmap proof; historical source uses decision evaluation and larger resource settings. The unchanged centered-cap chain was separately replayed against this baseline. |
| `MirroredMUR.goldbach_through_223093290` in Stage23DonorWindow | Every even 4<=E<=223093290, hence M<=111546645 | Actual latest source retrieved and read. Not independently replayed here. Both direct provider sources have now been retrieved; the current missing Stage23 dependency frontier is BitmapRemainder, PrimorialWaveBank, and PeanoCofactorBand. This is stronger evidence than a tracker-only assertion, but is not relabeled a completed local replay. |

The actual stronger provider is
`Goldbach.Research.MirroredMUR.Stage23DonorWindow`, not a module under
PairedContinuation or ProofPathChecks. Its prefix proof joins imported
`goldbach_through_223092868` to the 211 even offsets c=0,2,...,420 at
23#=223092870. The new seam proves at least two native winners per offset.
Balanced Boolean phase trees close by `rfl`; sixteen old upper-prime donors use
explicit Lucas primality witnesses. The file has no placeholder proof, native
decision shortcut, new axiom declaration, or resource override. This observation
concerns the retrieved source, not an audit of its missing dependency closure.

The direct provider sources `Goldbach.Research.MirroredMUR.MovingDonorWindow`
and `Goldbach.Research.PairedContinuation.PrimorialWaveStage19` have now been
retrieved under `native_reference/anchor_update`, with exact hashes and observed
URLs in `extra_source_manifest.json`. They have not been locally replayed. Their
current missing source/object frontier is `Goldbach.Research.MirroredMUR.BitmapRemainder`,
`Goldbach.Research.PairedContinuation.PrimorialWaveBank`, and
`Goldbach.Research.PairedContinuation.PeanoCofactorBand`. Replaying Stage23 still
requires these dependencies; it is not a completed one-file replay.

The current `Mod12ZeroOverlapChildMUR.goldbach_prefix_through_223093290`
repackages this provider as all even 4<=E<223093292. Its extracted minimum
counterexample therefore starts at E>=223093292. The factorial anchor wrappers
at (6!)^2=518400 and (7!)^2=25401600, and the inclusive primorial23 anchor,
are derived from the same stronger prefix. They are valid anchor choices in
their source formulations, but should not replace the maximum already stated
closed range when defining the unresolved domain.

## What the existing bisection and tail theorems establish

`ProofPathChecks.PrimorialBisection` is a particular rail-8 physical construction:
E(t)=7292+37777740t, childEnd=510510*floor(37t/2), and a square-root half-head.
It proves the aligned cut, lower primality after the head, the exact clipped
upper-tail floor, and equality of upper-tail survivors with native frame winners
on the child. It does not prove that this survivor set is nonempty for every t.

`PairedContinuation.TargetEnvelopeBisection` supplies a finite target-tree
algorithm. Its children preserve the full reflected envelope for lower donors
3 through K. Soundness transfers a successful tree to each original target;
completeness says depth h-l suffices when every point already satisfies the
pointwise cap. This is finite algorithmic convergence, distinct from the user's
prefix/tail bisection. Its `bisected_frame_budget` retains the explicit
H/z<z^2 and `earlierOwnersClear` guards of its underlying product construction.
It does not certify omitted higher-rank species outside those guards.

The compiled centered-chain theorem `binary_goldbach_of_six_rail_mass` uses the
verified baseline prefix and assumes

    forall M>2097152, ResidualMidpoint M ->
      railCap6(2M) < centeredMass 6 (2M).

The finite competing coefficients are proved. The all-target phase-mass surplus
is still an input. The newer factorial-coset capstones similarly require
`FactorialCosetSteppingSurvivalGate`; they do not discharge it merely by naming
the tail or by providing an anchor.

## Important source-level limit on a frozen donor bank

Stage23 contains both `stage23_each_incoming_phase` and
`stage23_simultaneous_offsets`: every multiplier class modulo 29 has arbitrarily
large successful copies, with the latter providing at least 75 simultaneous
offsets from one of two donors. These are unbounded-existence results, not
success on every copy.

The same file proves `stage23_blocked_copies`: in every multiplier class, there
are arbitrarily large copies where all sixteen old donor distances produce
composite upper endpoints. Thus the actual source already demonstrates why a
fixed finite donor bank cannot by itself prove all-target persistence. New
donors, stage promotion, and phase-aware credit are required in the continuation.

## Remaining quantitative bridge

The new module closes the exact periodic part of the anchored argument. A
global tail result must still compare actual prime-donor supply with the full
aligned loss sum while controlling (i) changing source activation at square
onsets, (ii) stage promotion and new residue patterns, (iii) moving physical
clips and their phases, and (iv) genuine donor primality and rejected-composite
credits. Frozen patterns can now be transported with exact complete-period mass
and bounded residual discrepancy, including their real joint intersections.
No theorem currently in this module asserts a monotonic all-target margin or
that these remaining terms have favorable drift.

The attached source receipt preserves the observed source URLs and hashes.
