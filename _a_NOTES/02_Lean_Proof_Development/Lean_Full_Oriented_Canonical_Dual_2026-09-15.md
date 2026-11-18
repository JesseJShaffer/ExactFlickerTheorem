# 5UP Lean Coordination — Remove the Midpoint Boundary

**Checkpoint date:** 2026-09-15

The q0-core audit completed cleanly:

```text
74 core nodes
63 roots
52 sinks
11 merge credit
63 = 52 + 11
```

The core consists of 6 GOOD nodes, 44 MULTI nodes, and 24 M1 nodes; there
were no prime-power q0-core nodes in this finite target.  The two fixed q0
sinks are source primes 3 and 7 in this run.  These counts are finite only.

The stronger structural correction is to stop restricting contradiction
dynamics to `P<=M`.

For fixed even `E`, use the full ORIENTED prime-source domain:

```text
3 <= P <= E-3
Prime P.
```

A hypothetical Goldbach counterexample makes `E-P` composite for every such
P, including P>M.

For any non-prime-power M1 source:

```text
E-P=A*S
P+S=H+q0
```

with canonical strict pair `(H,q0)`:

```text
q0 <= min(P,S)
H >= max(P,S)
H+q0 = P+S < E.
```

Thus H and q0 are both again prime sources for the same original E.  The
midpoint boundary is artificial.

This produces two boundary-free monotone reductions:

```text
H branch:  H>=P, strict unless H=P
q0 branch: q0<=P, strict unless q0=P.
```

Equality:

```text
H=P  <-> q0=S
q0=P <-> H=S.
```

Under a Goldbach counterexample, neither branch may terminate at GOOD.

Recommended Lean direction:

```text
OrientedPrimeSource
canonicalOutputs_mem_orientedSources
canonicalSmall_le_min
max_le_canonicalLarge
canonicalLarge_eq_source_iff
canonicalSmall_eq_source_iff
fullLarge_strictEscalation
fullSmall_strictDescent
counterexample_fullLarge_terminal_trichotomy
counterexample_fullSmall_terminal_trichotomy
```

The accompanying script computes only the previously omitted upper-half
sources; it reuses the existing lower source and canonical ledgers.
