# 5UP Lean Coordination — Canonical Owner Persistence

**Checkpoint date:** 2026-09-15

The next research bridge combines the target-phase view with canonical-anchor
escalation.

For an M1 source:

```text
E-P = r^a*S
P+S = H+q0
```

and therefore:

```text
H-P = S-q0.
```

Because `r | E-P`:

```text
r | E-H  <->  r | H-P.
```

Since `P,H` are odd primes and `r` is odd:

```text
r | H-P  <->  2*r | H-P.
```

Hence the canonical owner-persistence theorem target is:

```text
r | E-H  <->  2*r | (S-q0).
```

If the canonical destination `H<M` is again single-owner, this says exactly
whether the next unique owner remains `r` or must change.

Recommended Lean targets:

```text
canonical_displacement_eq_terminal_sub_partner
canonical_originalOwner_persists_iff_dvd_displacement
canonical_originalOwner_persists_iff_two_mul_dvd
canonical_originalOwner_persists_iff_terminal_partner_phase
canonicalM1_nextOwner_eq_iff_persists
canonicalM1_nextOwner_ne_of_not_dvd
```

This should be formalized only after the existing single-owner factorization
and canonical-anchor bridge compile.

Totient and Omega remain ancillary:
- Totient / Prime Modulo controls admissible locations and target phases.
- Omega / distinct-owner multiplicity supplies overlap credit.
- canonical escalation controls transport of the hard M1 remainder.
