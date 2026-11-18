# Track C: target-dependent cosets under the countercase

## Build checkpoint

The v6 log compiled the base, first-owner, semiprime, and canonical-owner
modules. The GPF module had one Lean error: `Nat.mod_add_div E a` states
`E % a + a * (E / a) = E`; its drafted type reversed the addition. The
reported `sorryAx` on the final theorem follows from that error. The
versioned V3 source corrects the equation order and awaits a local build.

## Two distinct signature roles

Let the even target be `E = 2*M`. For an unequal Goldbach pair
`E = a + b` with `a > b`, the **target's** full signature at modulus `a`
contains `(E / a, E % a) = (1, b)`. A signature truncated at `E/2` omits
this upper-half entry. For the diagonal `a = b = M`, the entry at modulus
`M` is `(2, 0)` and needs separate treatment.

For a fresh loss, the **complement** `y = E-p` is composite with canonical
prime factors `q <= r`. The GPF stage `r` divides `y`, hence its prime
source `p` lies in the target-dependent coset

`p % r = E % r`.

These are different signatures: the first reads a Goldbach pair directly
from the target at its larger prime modulus; the second locates a composite
obstruction among base-safe prime sources. Both are needed when comparing
survivors to losses.

## Exact countercase cover

The next module defines

`C_r = {p in baseSafeSources M N | p % r = E % r}`

for physically possible prime GPF stages `r > N` satisfying
`(N+1)*r <= E`. It proves `freshTailGPFFiber M N r` is contained in `C_r`.
If `goldbachSet M` is empty, every base-safe prime source must lie in the
union of these `C_r`. The cosets can overlap, so their summed cardinality
is only an upper bound on losses. A proof that this sum is strictly below
the base-safe source count would refute the countercase, but such a bound
has not been established. The physically filtered coset placement is the
next object to analyze; complete CRT-period density is insufficient for
an arbitrary physical interval.

The direct witness theorem states the sharper target: exhibit a base-safe
prime source `p` outside every physical `C_r`. It then belongs to
`goldbachSet M`. This requires a local placement argument, not merely the
positivity of residue classes over a whole CRT period.
