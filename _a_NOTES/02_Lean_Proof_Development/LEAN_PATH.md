# TrackB Lean Path — after TB-O1

## Accepted

TB-O1 establishes:

```text
|freshTailOverlapSources| = filteredTailT2
freshTailFirstMoment = |freshTailBlocked| + |freshTailOverlapSources|
```

and the exact closure certificate

```text
L <= |baseSafe|
F <= U
K <= |overlap|
U < K + L
----------------
Goldbach
```

## TB-O2 — this package

Construct an independently described lower-credit population from the
canonical semiprime structure:

```text
q = minFac(2M-p)
r = (2M-p)/q
q < r
r <= sqrt(2M)
```

Prove that every such source has two distinct active tail-prime incidences.

Result:

```text
structural semiprime credit <= exact T2 overlap credit
```

## TB-O3

Formalize / reuse the independently estimated weighted first-moment upper
envelope selected by ES12C research.

Target:

```text
freshTailFirstMoment M N <= U(M,N)
```

with no use of final Goldbach survivors.

## TB-O4

Produce an independent lower bound:

```text
L(M,N) <= card(baseSafeSources M N)
```

using exact prefix / wheel / source-count structure.

## TB-O5 — proof-critical quantitative inequality

Prove uniformly on the legal cutoff policy:

```text
U(M,N) < K(M,N) + L(M,N)
```

where `K` is a certified lower bound obtained from the TB-O2 structural
semiprime credit (and potentially strengthened by later phase/resonance
credits).

TB-O1 then closes the finite combinatorial argument.
