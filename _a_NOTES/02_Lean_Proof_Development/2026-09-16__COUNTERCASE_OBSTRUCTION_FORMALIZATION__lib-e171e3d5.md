# Counter-Case Obstruction Formalization

Date: 2026-09-16  
Purpose: state exactly what the Complementary Procession must prove in order to
invalidate the Goldbach counter-case. The already-developed forward-shadow
construction is treated as the forward orientation of the same incidence
relation.

## 1. Complementary coordinates

Let `E=2M >= 10` be even. The strict complementary layers are

`P_E = {p : p is an odd prime and 3 <= p < M}`.

For each layer define

`Z_E(p) = E-p`.

The midpoint is not mixed into the strict layers:

`D(E)=1` when `M` is prime, and `D(E)=0` otherwise.

For a strict layer, `Z_E(p)>M` and `Z_E(p)` is odd.

## 2. Exact obstruction signature of Z

Let

`R_E = {r : r is an odd prime and r <= floor(sqrt(E-3))}`.

Define the obstruction incidence

`I_E(p,r)=1` exactly when `r | Z_E(p)`.

Equivalently,

`I_E(p,r)=1  <=>  p == E (mod r)`.

This is the required cross-procession link: the Complementary coordinate
`Z=E-p` is passed through the prime modular signature, and a zero residual at
an active prime `r` is an obstruction certificate.

### Lemma 1 — completeness

For every `p in P_E`,

`Z_E(p) is composite  <=>  there exists r in R_E with I_E(p,r)=1`.

Proof. If `Z_E(p)` is composite, its least prime factor is at most
`sqrt(Z_E(p))`, and `Z_E(p) <= E-3`; hence that factor lies in `R_E`. In the
other direction, every `r in R_E` is smaller than `M`, while `Z_E(p)>M`. Thus
`r | Z_E(p)` is a proper divisor and `Z_E(p)` is composite. ∎

The canonical obstruction certificate for a composite `Z` is

`(lpf(Z), Z/lpf(Z))`.

It verifies both multiplication and properness. The complete modular
obstruction signature may additionally retain every active `r` with
`I_E(p,r)=1` so overlaps are not lost.

## 3. Forward shadow and fixed-E counter-slice

For fixed odd primes `p` and `r`, the parity-refined forward shadow is

`Sh(p,r) = {E even : E>2p, E == p+r (mod 2r), (E-p)/r >= 3}`.

The congruence modulo `2r` says that `E-p` is an odd multiple of `r`; the
multiplier bound removes the prime self-case `E-p=r`.

For fixed `E`, define the obstruction slice

`A_r(E) = {p in P_E : p == E (mod r)}`.

These are the same incidences viewed in opposite directions:

`E in Sh(p,r)  <=>  p in A_r(E)`

whenever `r in R_E`. The forward case studies one prime layer while `E`
moves. The counter-case fixes one `E` and asks whether its obstruction slices
cover every prime layer.

## 4. Exact counter-case theorem

Let

`K(E)=|P_E|`

and

`U(E)=| union_{r in R_E} A_r(E) |`.

### Theorem 2 — counter-case equivalence

`E` has no odd-prime Goldbach representation if and only if

`D(E)=0` and `U(E)=K(E)`.

Proof. If `D(E)=1`, then `E=M+M`. Otherwise every Goldbach representation has
a unique smaller prime `p in P_E`. By Lemma 1, its complement is composite
exactly when `p` lies in the obstruction union. Hence there is no strict
representation exactly when that union covers all of `P_E`. ∎

Therefore the universal statement that must be proved is

`for every even E>=10:  D(E) + K(E) - U(E) >= 1`.

This is the formal invalidation of the counter-case. A computation showing a
pair for each tested `E` verifies only a finite range. A universal proof must
show that a complete obstruction cover cannot occur.

## 5. Owner structure and exact intersections

For a nonempty finite subset `S` of `R_E`, let

`d_S = product_{r in S} r`.

Then

`intersection_{r in S} A_r(E)
 = {p in P_E : p == E (mod d_S)}`.

This follows from the Chinese Remainder Theorem because the owner primes are
distinct.

### Lemma 3 — coalesced owners

If `r | E`, then `A_r(E)` contains only the layer `p=r`, and therefore has
capacity at most one. In the strict domain it has capacity exactly one.

Proof. From `r | E` and `r | E-p`, we obtain `r | p`. Since `p` is prime,
`p=r`. Also `r in R_E` implies `r<M`, so the strict layer exists; and
`E-r>r`, so its complement is composite. ∎

More generally:

- if `gcd(E,d_S)=1`, the intersection is a single reduced prime residue class
  modulo `d_S` below `M`;
- if `gcd(E,d_S)` contains two distinct owner primes, the intersection is
  empty;
- if `gcd(E,d_S)=r` is one prime, the only possible layer is `p=r`, and it is
  present exactly when `d_S | E-r`.

These rules are exact and are the structural advantage supplied by the
Complementary orientation.

## 6. Inclusion-exclusion proof obligation

Define the exact moments

`S_j(E) = sum_{S subset R_E, |S|=j} |intersection_{r in S} A_r(E)|`.

For an odd truncation order `t`, Bonferroni gives

`U(E) <= T_t(E) = S_1-S_2+...+S_t`.

Thus either of the following is a rigorous sufficient condition:

1. `D(E)=1`; or
2. `T_t(E)<K(E)` for some odd `t`.

The audit script computes these quantities exactly for selected finite
targets. The still-missing theorem is a target-independent estimate proving
one of these alternatives for every even `E`.

The proof must not substitute heuristic independence, average prime density,
or a tested upper limit for this inequality. It must control the prime counts
in the residue-class intersections and their overlap error uniformly.

## 7. Why the problem is genuinely difficult

The statement `U(E)<K(E)` is equivalent to the strong Goldbach assertion for
the target `E`. Rephrasing it as a residue cover does not make the universal
step automatic. In conventional sieve language, the obstruction is the parity
problem: a sieve can upper-bound numbers with small prime factors much more
readily than it can force a surviving number to be prime.

The 5UP/MUR route can still succeed only if it proves an additional structural
inequality that standard coarse sieve bounds do not supply. The most promising
places to seek it are:

- the exact one-layer capacity of coalesced owners;
- forced empty intersections containing two coalesced owners;
- the reflection relation between the forward shadow and the fixed-E slice;
- a guaranteed coverage-span theorem whose intervals overlap with no gaps;
- a uniform bound on the high-multiplicity remainder in one of the two
  reflected orientations.

## 8. Required certificate levels

Keep these claims separate:

1. **Layer certificate:** for one `(E,p)`, record `Z`, and either a primality
   certificate for `Z` or `(lpf(Z),Z/lpf(Z))` plus the full active-owner list.
2. **Target certificate:** for one `E`, verify `D(E)=1` or `U(E)<K(E)`, with
   checked intersection identities.
3. **Interval theorem:** prove every even target in a stated interval has a
   target certificate without unverified sampling.
4. **Universal theorem:** prove the interval construction covers every even
   `E>=4`.

Only level 4 proves Goldbach. The current aggregate survivor audit supplies a
checked level-2 counting identity for selected finite targets, but it does not
retain a level-1 certificate for every layer. The 11D exhaustive run supplies
level-3 finite verification for its stated interval. A full Complementary
audit must retain or reproducibly regenerate the layer certificates rather
than treating the aggregate count as the primary object.

The accompanying counter-case tool gives direct LPF/cofactor certificates for
composite `Z`. For prime `Z`, it proves the finite computational classification
by exhausting the complete active-owner set and cross-checking deterministic
64-bit Miller-Rabin. A standalone formal proof object would additionally
require a Pratt/Pocklington certificate or a formal verification of that
bounded primality procedure.

## 9. Next proof task

Use the established forward-shadow theorem as a lemma only after writing it in
the form

`for every [explicit prime/anchor parameters], every even E in [explicit
interval] has [an explicit non-obstructed layer p]`.

Then verify:

- the interval endpoints are exact;
- adjacent intervals overlap or touch;
- the diagonal case is included separately;
- no conclusion depends on an empirical maximum gap;
- the quantified intervals extend without a final uncovered tail.

If the forward result proves only the location or periodicity of shadows, it
supplies the incidence relation above but not yet the non-covering inequality.
