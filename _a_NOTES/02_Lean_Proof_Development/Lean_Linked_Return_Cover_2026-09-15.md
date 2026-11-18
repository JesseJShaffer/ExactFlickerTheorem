# 5UP Lean Coordination — Linked Return Cover

**Checkpoint date:** 2026-09-15

The translation/extremal compatibility audit completed with zero identity
failures on all 119,024 non-prime-power bridge edges.

A notable finite observation is that only two bridge pairs were already
extremal.  Canonicalization almost always replaces the bridge's smaller prime
by a still smaller prime `q0` and enlarges the large anchor.

The exact algebra to preserve is:

```text
E-P = A*S
T=P+S=H+q0
R=E-H
```

hence

```text
R=(A-1)*S+q0.
```

If `R` is prime, then `E=H+R` is a Goldbach representation.

Thus a hypothetical counterexample forces every returned `R` to be composite.
Its LPF owner `d` then satisfies a second reflected signature law:

```text
d | E-H
H ≡ E (mod d)
(A-1)*S + q0 ≡ 0 (mod d).
```

This creates a linked two-cover system:

```text
first owner  r :  E-P = r^a*S
return owner d : E-H = (r^a-1)*S + q0.
```

The next research target is whether these two owner relations can jointly
cover the entire single-owner source image.

Suggested Lean targets after the single-owner classification and extremal
bridge compile:

```text
singleOwner_extremal_return_identity
return_prime_gives_goldbach
counterexample_return_composite
returnOwner_anchor_congruent
returnOwner_linked_residue
```

No observed owner-frequency or extremal-partner bound should enter the kernel.
