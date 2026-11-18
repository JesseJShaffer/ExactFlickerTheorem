# Scope check: below-square primality in the sliding and Track C branches

## Exact lemma

For `x≥2`, `x<B²`, and no prime divisor of `x` at most `B`, the number
`x` is prime. If it were composite, its least prime factor `q` would
satisfy `q²≤x<B²`, hence `q<B`, contradicting the excluded divisors.

The lower boundary and `x=1` matter. A **window of length** `B²` is not
enough unless every point to which the claim is applied also satisfies
`x<B²`. For example, with `B=5`, the interval `[25,50)` has length `25`
and contains `49=7²`; it has no prime divisor at most `5`.

## Where it changes the budget

In the quoted sliding branch, a lower endpoint contribution vanishes only
for those stage points with all three hypotheses: `2≤x`, `x<B²`, and
absence of prime factors at most `B`. A full replacement of
`slidingStageFirstLoss` by complement-only loss requires these hypotheses
for **every** point in the stage. A Bonferroni depth of two additionally
requires an independent bound of two tail-prime factors for the upper
complement, such as the cube cutoff used in Track C.

Track C already defines `baseSafeSources` inside `lowerPrimeCandidates`.
Those lower sources are prime by construction; its fresh tail and GPF
fibers describe the **complement's** composite obstruction. Thus the
below-square lemma does not halve the current Track C budget a second
time. It is potentially useful in a sliding module whose lower points
are only base-wheel survivors, after its exact stage geometry is checked.

No modification to the sliding branch is made here because its eight
module definitions and `hstage` range are not in this staged Track C
checkout. The port target is a standalone pointwise lemma followed by
a proof that the stage range satisfies its strict bound; only then should
the capacity certificate change.

## Current Lean build status

The v9 manifest reports `gpf_window_compile_status=0` and
`horizontal_signature_compile_status=1`. The horizontal error was an
extra `tauto` after `simp only` had already discharged the goal.
`TrackC_HorizontalSignatureAnchor_V2_2026-09-27.lean` removes that line;
v10 awaits a local build.
