# Rectangle state space: rigorous review and Lean continuation

Date: 2026-10-12, America/Phoenix.

## Assessment

The exploration contains useful exact coordinate identities, but its successive
claims of a parity bypass and a forced capacity gap do not follow from them.
The strongest immediate contribution is an injective product-coordinate map,
with exact finite differences and explicit transport of the existing physical
sets. These are suitable for Lean. The hypersphere claims are not suitable
as proof premises in their present form.

The final secant formulation does not replace the parabola: a secant joins two
points of that same quadratic relation. Neither formulation by itself constrains
whether the endpoints are prime.

## Baseline alignment

The attachment refers to `FiberSpace-Oct9_CMB_API_0_4_6`. I located that actual
Drive folder and the October 10 objectives checkpoint. The checkpoint says
the September source-owner ledger plan has largely evolved into Track C.
Consequently I have not recreated the old September batch or applied an old
import repair to the October source.

Directly read for this continuation:

- `UnitProgression.lean`, including the accepted `goldbachSet` definition;
- `MURZeroFiberPhysicalSets.lean`;
- `MURZeroFiberDepthFour.lean`;
- `TrackF_ES12B_GlobalCapacityBridge.lean`;
- `UnitModularArithmeticPairMatching.lean`;
- the October 10 objectives review and the complete 27-page rectangle PDF.

This is a focused continuation, not a new full-kernel audit. The earlier
9,394-job success remains user-reported evidence for the September checkpoint.
No new full-kernel build is claimed here.

## Exact geometry worth retaining

For positive rectangle sides l,w, set E=l+w and k=|l-w|. Then

    4lw = E²-k².

The conditions E>k and E≡k (mod 2) recover positive integral sides. For
E=2M, write the ordered endpoints as l=M-R and w=M+R. Then

    C_M(R) = (M-R)(M+R) = M²-R²,
    C_M(S)-C_M(R) = -(R+S)(S-R),
    C_M(R+2h)-2C_M(R+h)+C_M(R) = -2h².

The second difference is -2 for unit steps and -8 for the physical parity
step h=2. Signed subtraction belongs in Int; in Nat, use the balance identity
`(M-R)(M+R)+R²=M²` under R≤M.

For distinct R,S the rational secant slope is -(R+S). The undivided identity
also handles R=S and avoids division assumptions. It applies to all endpoint
species, so its validity at a point supplies no primality evidence.

For M≥3, the odd-endpoint physical set is

    R_M = { R : 0≤R≤M-3, R%2 ≠ M%2 }.

It has floor((M-1)/2) elements, and

    3(2M-3) ≤ C_M(R) ≤ M²,
    M²-3(2M-3) = (M-3)².

The upper bound is attained at R=0 when M is odd; when M is even the maximum
on this parity set is M²-1. The area span grows quadratically, while the number
of radius slots grows linearly. Counting the area span as available candidate
capacity would be a serious overcount.

The graph has constant second derivative -2 in its ordinary (Y,X) chart,
but its Euclidean curvature is `2/(1+(E-2Y)²)^(3/2)`, not the constant -2.
The shape is a translate of a fixed parabola in that chart. No calculus is
needed to define its integral points or prove the polynomial identities.

The supplied progression script assigns `curvature = -2` directly. Seeing
that same value in every output row is not an independent empirical check.
Its floating-point square root is also unnecessary: the exact radius bound
is simply M-3 for M≥3.

For a sliding anchor, the exact formula is

    (a+k)(E-a-k) = a(E-a)+(E-2a)k-k².

## Semiprime witnesses need side constraints

If l,w≥2, then lw is a semiprime exactly when both l and w are prime.
Unique factorization proves the reverse implication: two nonunit factors
must each consume one of the product's two prime factors. Without l,w≥2,
the claim is false: the rectangle 1×15 has semiprime area 15 and composite
side 15. Its semiperimeter is 16, not 3+5.

The rectangle perimeter is 2E when its side sum is E. The exploration
sometimes switches between these conventions.

For fixed E, p(E-p) belongs to the GPF rail of p only when p≥E/2 and the
complement is prime. If p<E/2, a valid witness lies on the larger complement's
rail. A rail indexed by the nth prime has n semiprimes when 2 is included,
including its square; an odd-prime-only indexing changes that count. At a
fixed target and fixed larger prime, there is at most one possible partner,
namely E-p. A finite rail count alone gives no lower bound on intersections
with the target's curve.

## Correct the sieve before using any phase data

For prime q,

    q | lw  iff  q | l or q | w.

This includes prime self-division. Thus sieving the area by all primes through
sqrt(E) deletes some valid Goldbach pairs: at E=100, 3×97 is divisible by 3;
already E=10 has the valid pair 3+7 with area 21 divisible by 3.

On an arbitrary physical pair, the correct obstruction predicate is

    (q | l and q < l) or (q | w and q < w).

With l,w≥2 and both below E, testing this predicate for prime q≤isqrt(E)
is sufficient and necessary to detect a composite endpoint. The PDF's
comment that testing to E/2 is necessary for exact verification is incorrect.

The existing zero-fiber module uses a different, correctly restricted test:
the source p is already prime, 2≤p≤M, and only its complement 2M-p is tested.
For M≥3, that complement is at least M>sqrt(2M). A prime complement therefore
cannot equal a tested divisor. This is why the module's raw **complement**
zero fibers are exact while the proposed raw **area** fibers are not.

The early k-coordinate script also includes q=2 in the condition k≡±E mod q.
Since E and k are even, it marks every candidate as a hit. Dividing E±k by 2
requires treating modulus 2 separately; cancellation of 2 modulo an odd prime
cannot be reused at modulus 2.

The proposed API script labels `zero_hits == 0` as `ownership_checked` and
defines BASE by R<sqrt(M). Neither label is a proof of correspondence with
the existing first-owner predicate or parameterized base/tail definitions.
The exact adapter equivalences must be proved before interpreting these
columns as kernel data. It also requests eight workers, above the agreed six.

## The complex-phase hypersphere argument fails

Define the proposed phase sum as Phi(C)=Σ_q exp(2πi(C mod q)/q). Keep Phi
separate from Ω(C), the total number of prime factors with multiplicity.

One zero residue contributes 1 to Phi; it does not pin the sum to zero, to a
hyperplane, or to a boundary of a sphere. For E=100, R=35 gives l=15,w=85 and
C=1275. With q=2,3,5,7 the sum is exactly

    -1 + 1 + 1 + exp(2πi/7) = 1 + exp(2πi/7),

which is nonzero despite two composite endpoints and zero hits at 3 and 5.
Skipping zero-residue terms, as a later script does, changes the definition
again; it still does not yield a boundary classification.

There is no specified embedding into S³, fixed norm, relevant measure, or
theorem connecting positive volume to an admissible integer point. A finite
set of embedded integer states has zero ordinary continuous volume. Merely
introducing complex exponentials does not supply the circle method's estimates
or overcome the sieve parity problem. Exact counting is legitimate, but an
independent lower bound remains necessary.

## Cube-cutoff and capacity: preserve the actual domain

Suppose each endpoint is greater than 1, has no prime factor ≤y, and is less
than E<(y+1)³. Then each endpoint has at most two prime factors counted with
multiplicity: three such factors would make it at least (y+1)³. On this
**filtered paired domain** T, one obtains

    |T| = C2 + C3 + C4,

where these count product depths 2,3,4. The raw physical count
floor((M-1)/2) cannot replace |T| without accounting for the prefix losses.
The cutoff by itself, without the prime-factor lower bound, is insufficient.

At most four distinct proper tail factors across two endpoints gives exact
inclusion-exclusion termination at order four. Repeated factors reduce the
number of distinct hits; squarefreeness is not required. In the existing
**prime-source** zero-fiber domain only the complement is sieved, and the
reviewed `MURZeroFiberDepthFour` source proves the stronger tail-hit bound
of two. Introducing a second paired IE4 ledger there would obscure the
already stronger source-domain result.

Track F's current capacity theorem explicitly requires lower and upper bounds
L≤|baseSafeSources| and |freshTailBlocked|≤U together with U<L. The rectangle
identities do not supply U<L. Finite obstruction rails grow with the target;
their finiteness does not prove that they grow more slowly than |T|.

The quoted crossover M=4,169,432 is a claim in the conversation. Its precise
quantity, conditions, and certified data are not supplied by the rectangle
attachment. It cannot be promoted to an induction base plus an unproved
induction step.
An external exhaustive finite computation also needs a checked certificate
or equivalent formal verification before it becomes a Lean theorem.

## Wave, reflection, and frontier corrections

For a block width W and integer slot u, the raw hit condition is

    q | jW+u  iff  u ≡ -jW (mod q).

If gcd(W,q)=1, solving instead for j gives j≡-u W^(-1) (mod q). The PDF
mixes these two coordinates in one formula. Its example W=210,q=11 happens
to have W≡1 mod q, which hides the error. For W=30,q=7,j=1,u=19, the point
49 is a hit even though u is not congruent to -j modulo 7.

A fixed slot has exactly one raw q-hit as j runs through a complete q-cycle.
It has only ten non-hits for q=11, not ten guaranteed prime realizations.
A rejected base slot stays divisible in subsequent blocks; a prefix-safe
composite does not necessarily stay composite. The unit slot 1 is odd and
neither prime nor composite.

For E=qW and 0<u<W, reflection sends jW+u to

    (q-j-1)W + (W-u).

The u=0 boundary needs a different block representation. A general target E
does not use this same block involution. Reflecting the central block alone
does not generate the other blocks; corresponding opposite blocks must be
paired. Signed-radius reflection acts on a signed domain, not on the
nonnegative representative set R_M.

The correct real frontier width for A=N! is

    sqrt((j+1)A)-sqrt(jA) = sqrt(A)/(sqrt(j+1)+sqrt(j)).

It shrinks as j grows for fixed A, but the integer prime count in successive
frontiers need not decrease monotonically. The widths telescope to a growing
square root; their infinite sum does not converge. Previously activated
primes continue to own composites: with A=30, 203=7×29 is in block [180,210),
although 7² is far earlier. New-square activation is not all new loss.

Finally, the intersection of the subgroups pZ for distinct primes p is their
primorial multiple subgroup. It is not generally N!Z; prime powers are needed
to obtain that larger modulus. Units modulo W form a multiplicative group,
but the paired survivor condition (both x and E-x units) is generally only a
subset, not a subgroup or a single additive coset.

## Work delivered and validation

The new Lean drafts implement the exact secant arithmetic and an additive
bridge from the accepted Goldbach set to product coordinates. The key planned
result is equality of cardinalities under an injective map on the lower half.
It preserves the diagonal and introduces no modified Goldbach predicate.

Static inspection found no `sorry`, `admit`, added axiom declarations, or
`decide`/`native_decide` in the three draft modules. Their proofs still require
successful elaboration. Lean startup was blocked before source checking;
the accompanying verifier is the necessary next executable check.

The one-core Python audit completed through E=2000:

| Check | Count |
|---|---:|
| Even targets, 6 through 2000 | 998 |
| Physical offsets | 249,500 |
| Adjacent secant checks | 248,502 |
| Lower-prime complement checks | 92,040 |
| Genuine pairs falsely rejected by raw area sieving | 2,520 |

All exact assertions passed. These are finite regression results, not a
universal capacity estimate. A four-hour sweep is unnecessary for identities
that can be proved algebraically.

The next proof-critical question remains precise: can a quotient/GPF restriction
bound the existing fresh-tail blocked set by an independently defined U that
is strictly below a proved lower bound for the same base-safe population?
The rectangle map can transport that count without loss. It does not yet
provide the strict bound. The required next advance is theoretical, not more
sampling of a constant second derivative.

## Sources

- User attachment: `Rectangle State Space.pdf`, 27 pages, exported 2026-10-12.
- Current reviewed folder: https://drive.google.com/drive/folders/1UEoUAFJzqlAFs_jopFOofTpRar-CmMKd
- October 10 objectives checkpoint: https://drive.google.com/file/d/1tQAASugr5f8Nrj4mTopt2lxQvZJQqvgR/view
- Zero-fiber physical source: https://drive.google.com/file/d/1EzYsAySnPvk71AZNzOIFRzisPyxSTh49/view
- Tail depth source: https://drive.google.com/file/d/1hgkZ0k7LpUZlOAoZ0sIL3GLQx8DZ-y32/view
- Track F capacity bridge: https://drive.google.com/file/d/1_i_B2Lt5dpXuEW0TqijufrZnbAEUdZ7u/view
- Tao, *254A, Notes 4: Some sieve theory*, for the scope of the parity limitation:
  https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/
