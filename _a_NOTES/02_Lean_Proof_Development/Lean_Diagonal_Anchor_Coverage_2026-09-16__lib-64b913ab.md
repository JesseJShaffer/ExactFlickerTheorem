# 5UP first-cell residual ramp and `2p` anchor correction

Checkpoint date: 2026-09-16

## Decision

Use two different quantities.

- `K_min(E)` is the minimum witness radius for one even target `E`.
- `L(p)` is a guaranteed consecutive coverage span beginning at the anchor
  `2p`, using a retained first prime no larger than `p`.

These quantities have different quantifiers and must not share a symbol.

## Exact coverage definition

For an odd prime `p`, define `AnchorCoverage p L` by

```text
for every even h with 0 <= h <= L,
there are primes a,b with a <= p and 2p+h = a+b.
```

Then `L(p)` is the largest even `L` satisfying `AnchorCoverage p L`, when
such a maximum is being discussed.  A finite run normally proves only
`AnchorCoverage p L0`, equivalently the lower bound `L(p) >= L0`.

If `q` is the next prime after `p`, the bridge requirement is

```text
L(p) >= 2(q-p)-2.
```

This covers every even target in `[2p,2q)`.  The endpoint `2q` is covered by
the next anchor `q+q`.  Consequently, the universal bridge theorem plus the
base anchor at `p=3` implies the even Goldbach statement.

This is the clean interval-cover theorem for Lean.  It does not itself supply
the difficult universal lower bound on `L(p)`.

## Why `2p` is a genuine modular anchor

For modulus `p`, write the modulo-procession coordinates as

```text
W_p(x) = floor(x/p),
V_p(x) = x mod p.
```

On the first staggered modular cell, `x=p+t` with `0<=t<p`, so

```text
(W_p(x),V_p(x)) = (1,t).
```

Thus `V_p` is strictly increasing on `[p,2p)`, from `(1,0)` through
`(1,p-1)`, and then resets to the zero spine `(2,0)` at `x=2p`.  Call these
facts `FirstCellRamp p` and `ZeroSpineAnchor p`.  They hold for every modulus;
they are not conditional on an M1 source appearing in a fixed-target ledger.

If `q` is the next prime after prime `p`, Bertrand gives `p<q<2p`.  Hence `q`
lies in this first cell and

```text
V_p(q) = q-p.
```

The next-prime gap is therefore exactly the forward residual of `q` in the
modulus-`p` procession.  The bridge requirement can be written equivalently as

```text
L(p) >= 2*V_p(q)-2.
```

At `E=2p`, the pair `p+p` is known.  The prime-modulus row `p` divides the
reflected complement `p`, but this is an endpoint equality, not evidence that
the complement is composite.  Therefore the anchor cell must be separated
from ordinary obstruction counts.

For an extension target

```text
E = 2p+h,  h > 0 even,
```

and a retained source prime `a <= p`, the complement `b=E-a` satisfies
`b>p`.  Hence a divisibility hit by any prime row `r<=p` is now a genuine
proper-divisor obstruction.

Let `q` be the next prime after `p`, and restrict to `E<=2q-2`.  Since `a>=3`,

```text
b <= 2q-5.
```

For `p>=5`, Bertrand gives `q<2p`, and therefore

```text
b < 4p-5 < p^2.
```

Every composite `b` in this interval has a prime divisor at most `p`.
Accordingly, the prime modular signature through `p` is complete:

```text
b is prime
iff
for every prime r<=p, r does not divide b
iff
for every prime r<=p, a mod r != E mod r.
```

The final equivalence requires the explicit facts `b>p` and `b<p^2`; these
remove the endpoint alias and the possibility of an unseen larger least
factor.

## Conditional M1 collision correction

For a non-prime-power M1 source in the full oriented system,

```text
E-P = A*S,  A=r^a.
```

The conditional collision class is

```text
S=P.
```

It has the exact identities

```text
E=(A+1)P,
T=P+S=2P,
P^2>E,
A+1<P.
```

Do not ask for a distinct-prime representation of `2P`.  Override the
canonical translated pair by

```text
q0=P, H=P,
```

and classify the source as `M1_DIAGONAL_COLLISION`.  This intentionally invalidates the
old statement that both canonical outputs can never be fixed.  That statement
remains valid only on the non-collision strict-pair domain.

The collision lands on the universal anchor `2P`; it does not create that
anchor and does not by itself
prove the original target `E=(A+1)P`.  Therefore collision sources must be
routed to the anchor-coverage argument, not deleted from the proof.

## Corrected graph partition

The full non-prime-power M1 domain must be partitioned into:

```text
M1_DIAGONAL_COLLISION:  S=P, canonical pair (P,P)
NONDIAGONAL:            S!=P, canonical strict pair q0<H exists using (P,S)
```

Only `NONDIAGONAL` vertices belong to the strict dual-M1 graph.  A theorem
proving acyclicity of that graph would still reduce only the non-diagonal M1
class to `MULTI` or `PRIME_POWER`.  Separate arguments are still required for
`M1_DIAGONAL_COLLISION`, `MULTI`, and `PRIME_POWER`.

## Lean targets

```text
GoldbachWitnessRadius
AnchorCoverage
anchorCoverage_mono
anchorCoverage_bridge_interval
universal_anchor_bridges_imply_goldbach

FirstCellRamp
ZeroSpineAnchor
firstCell_residue_strictMono
nextPrime_firstCell_residual_eq_gap

M1DiagonalCollision
m1DiagonalCollision_iff_terminal_eq_source
m1DiagonalCollision_target_eq_two_mul
m1DiagonalCollision_original_eq_ownerPowerSucc_mul
m1DiagonalCollisionCanonicalPair

extension_complement_gt_anchor
extension_complement_lt_anchor_sq
primeSignature_reflection_complete_on_bridge
```

Do not formalize `strictDualM1_acyclic` until a single well-founded invariant
for alternating `q0/H` edges is proved.  Branchwise decrease/increase alone is
not enough.

## Audit package

`mur_diagonal_anchor_signature_audit.py` generates the universal prime-anchor
inventory from an explicit prime range.  It may also read the existing
`full_m1_edge_ledger.csv` to identify conditional `S=P` collisions and apply
the `(P,P)` override.  A zero collision count is not a zero anchor count.

The audit writes:

- `diagonal_cases.csv`
- `anchor_coverage.csv`
- `anchor_target_witnesses.csv`
- `identity_failures.csv`
- `run_manifest.json`
- `audit.log`

Finite output is theorem-discovery evidence only.
