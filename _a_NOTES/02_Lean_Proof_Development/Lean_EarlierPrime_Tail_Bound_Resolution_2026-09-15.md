# 5UP Lean Recommendations — Earlier-Prime Tail Bound Resolution

**Checkpoint date:** 2026-09-15  
**Status:** Research checkpoint after review of `Checkpoint-V2-Sept_15_1533`.

## Material finding

The current specialization

```text
goldbach_verified_of_earlierPrimeTail_lt_half
```

asks for

```text
slidingCoverageEarlierPrimeTailUpper M 1 2 < (M-1)/2.
```

The newly reviewed definitions show that this is probably the wrong global
lemma to pursue.

At `L=1`, `slidingStageEarlierPrimeUpper` is exactly the earlier-prime-free
endpoint multiplier count.  Summing over odd owner primes `p>2` classifies odd
composite endpoint values by their least prime factor.

The intended formal research lemma is therefore a bijection:

```text
Σ_{p>2 active} slidingEarlierPrimeMultiplierCount M p
=
# { odd composite n | 3 <= n <= 2*M-3 }.
```

If established, it immediately explains why the `z=2` strict half-capacity
hypothesis cannot hold uniformly: it compares an endpoint-incidence count to
an offset capacity.

Do not attempt to prove the false/over-strong specialization.

## Correct use of the existing reserve theorem

Keep the cutoff `z` free.

The project already has the right extraction shape:

```text
tail first loss after z < reserve after z
```

The next research question is whether one can choose a scale-dependent
`z=z(M)` for which both sides admit symbolic bounds.

## Exact endpoint/offset correction

On the parity-valid lattice define:

```text
Ecomp = number of distinct odd composite endpoint values
CCpos = number of positive offsets with both endpoints composite
Bad   = number of obstructed offsets
C     = parity-valid offset capacity.
```

Then target the exact finite identity

```text
Bad = Ecomp - CCpos
Good = C - Ecomp + CCpos.
```

`CCpos` must exclude the midpoint `R=0` when `M` is odd, because that offset
has one distinct endpoint value, not two.

This identifies precisely what the one-sided endpoint upper throws away:
the composite/composite pair credit.

## Procession-of-Squares tail

For an arbitrary cutoff `z`, every tail composite has least prime factor
greater than `z`.

If

```text
z^3 > 2*M-2,
```

then every such tail composite has exactly two prime factors with
multiplicity:

```text
Omega(n)=2.
```

So the tail is a semiprime / prime-square layer and can be represented in the
Procession of Squares.

This is the most promising place to reconnect the current Lean branch with the
earlier square-tail research.

## Recommended formal research modules

Do not edit the frozen successful branch yet.

Prepare a separate research fork:

```text
LPFSlidingCoverageTailEndpoint.lean
LPFSlidingCoverageTailCutoff.lean
LPFSlidingCoverageTailSemiprime.lean
```

Suggested theorem sequence:

```text
earlierPrimeTailTwo_eq_oddCompositeEndpoints
tailFirstLoss_le_tailEndpointUpper
bad_eq_endpointComposite_sub_CCcredit
tail_lpf_gt_cutoff_cube_imp_Omega_two
```

Only after those statements are proved should a new quantitative bound module
be attempted.

## Current unresolved theorem

The proof still needs a deterministic scale-dependent cutoff and bounds:

```text
∃ z=z(M),
  TailEndpointUpper(M,z) < Reserve(M,z).
```

The generated Python audit is designed to determine whether the cube-threshold
or another scale coordinate is a plausible theorem candidate.

## Proof discipline

```text
lake build <Module>
lake build
rg -n '^\s*axiom\b|(:=|exact)\s+sorry\b|\bsorryAx\b|\badmit\b' --glob '*.lean' .
#print axioms FiveUP.<critical_theorem>
```

Finite cutoff success is evidence only.
