# Prime-product cutoffs in the physical rough carrier

Write p for the **first unsifted prime**, q for the next prime, and r for the prime after q. A survivor here means an integer x>1 with LPF(x)≥p. In the convention “sift through Y” we take p as the first prime strictly greater than Y. In a Pven that includes its seed, p is still its first address; p² is the first *proper composite* owned by p. A bound on rough composites does not change the classification of numbers already struck by smaller owners.

## Onsets, with multiplicity and exact endpoints

The minimum product of k≥2 allowed prime factors is pᵏ. The smallest such product other than pᵏ is pᵏ⁻¹q, uniquely. Sort the factors. Once one exceeds p it is at least q, and equality forces each other factor to be p. The first product with k distinct prime contributors is the product of the first k unsifted primes. Multiplicity and the number of distinct contributors give different RSC information.

* Below pq, the only composite survivor is p². At pq the first distinct semiprime enters. The exact integer endpoint after deleting just p² is pq−1. If the screen includes p as well, q² is its first composite.
* Below p²q, the only survivor of rank at least three is p³. At p²q the first rank-three product with two distinct contributors enters. No rank-four survivor enters before p²q, since p⁴>p²q. Here q<p² follows, for example, from Bertrand's inequality q<2p for p≥2. Up to but excluding pqr every rank-three product has a repeated factor.
* For p≥3, on [pq,q²) every composite survivor is exactly p·b, where b is prime and q≤b≤⌊(q²−1)/p⌋. A composite without owner p is at least q², and p³>q². The latter follows from q<2p for p≥5; p=3 gives 27>25 directly. For p=2 the band [6,9) also contains 8.
* The exact band count for the distinct semiprimes is π(⌊(q²−1)/p⌋)−π(q−1). At p=7 it gives 77,91,119. At p=29 it gives 899 alone. A local gap divided by log p supplies no universally valid approximation to this individual count.

Let R_p(B) count all survivors ≤B. On 2≤B<p²q define the complete semiprime debit, including squares,

    S_p(B) = Σ_{p≤u≤√B, u prime} [ π(⌊B/u⌋) − π(u−1) ].

Then the prime count on the rough carrier is R_p(B)−S_p(B)−[p³≤B]. This is an exact owner disjoint sum. An arbitrary interval uses the difference of prefix counts at its two actual endpoints. In a weighted mask the summands carry their original address weights, and in a character gate they carry the corresponding factor signs. The v4.5 cross-seam X is just the distinct lower–upper part of one such weighted ledger; subtracting that X alone would leave prime squares and same-side semiprimes.

## Exactly how many Legendre shells can be skipped

Put g=q−p. The first post-square composite owned by p is pq, which is not a square. It belongs to the shell with index m=⌊√(pq)⌋ both for (m²,(m+1)²) and for the project's (m²,m²+2m]. Thus exactly ⌊√(pq)⌋−p complete consecutive shells **starting at p** contain no new p-owned composite. For odd p and g≥4 the first shell clears. For a twin q=p+2, pq=(p+1)²−1 is the final address of the first project shell. At p=7, q=11 only the index-7 shell clears: 77 hits the index-8 shell. A claim of another g/2−1 clear shells *after* the first one fails at this example. In general p(p+g)=(p+g/2)²−(g/2)².

The exact ratio pq/p² is 1+g/p. A uniform g=O(log p) substitution is false; prime gaps divided by log p are unbounded. Under PNT one has q/p→1, which suffices to distinguish this finite correction from an exponent gain. [Ford, Green, Konyagin, Maynard and Tao](https://arxiv.org/abs/1412.5029)

## A sharper seam on the actual PrimeEX support

Let Y=D². Above Y the positive rough PrimeEX carrier has only split prime factors. Let s<t be the first two primes >Y with χ=+1. The first nonprime with positive PrimeEX weight is s², and the first distinct semiprime is st. Up to B=st−1 the rough PrimeEX mass, excluding 1, is exactly 2Σ_{Y<u≤B, split prime}1/u + 2/s² if s²≤B, with the last term omitted otherwise. The two arms a=b and a<b retain their correct weights. The original D⁴ split still gives the useful unclipped lower triangle up to D⁸. If its algebraic seam moves, products near the new upper corner must again be clipped at D⁸. The same warning applies to a twisted receiver whose address is jp.

| D | First rough p,q | First split s,t | Last address before first active distinct semiprime minus D⁴ |
|---:|---|---|---:|
|7|53 / 59|53 / 67|1,149|
|11|127 / 131|137 / 157|6,867|
|163|26,573 / 26,591|26,573 / 26,591|690,881|
|427|182,333 / 182,339|182,333 / 182,339|2,552,645|
|907|822,667 / 822,671|822,671 / 822,673|37,842,381|
|1,483|2,199,299 / 2,199,311|2,199,299 / 2,199,311|70,377,467|
|2,683|7,198,523 / 7,198,537|7,198,523 / 7,198,553|705,454,097|
|5,923|35,081,933 / 35,081,939|35,081,933 / 35,081,939|491,147,045|

These finite cutoffs bring the post-dispatch suggestion directly onto both research carriers. Their arithmetic is independent of a model for prime gaps. The executable tests all prime owners through 43 on the small rank-three domains, and finds each of the eight character-specific seams by unbounded successor search with endpoint-derived trial divisors.

## Lean promotion statements

1. Establish the minimum and next distinct value of a sorted nonempty multiset of k≥2 prime factors above the sieve head.
2. Specialize to k=2,3 and bound the next higher rank by its pure-power onset.
3. Identify the square and the cube as singletons in the strictly clipped intervals. Prove a Finset equivalence between semiprimes of owner u and prime cofactors v in [u,⌊B/u⌋].
4. Sum these disjoint fibers, add the physical weight or character predicate, then specialize to a strict raster shell and to split PrimeEX. The unit and Pven seed conventions should be explicit arguments of the wrappers.

These are paper arguments and finite replays. No new Lean build is represented here.

## Where the prime-product extension can affect the GAP-L1 square correction

On the fourth-root rail, Q counts mixed triprimes v=u²b with distinct primes u,b above the head z_j. Let P and P′ be the first two primes above z_j. The physical upper endpoint V=⌊U/j⌋ satisfies V<(z_j+1)⁴≤P⁴. Since u≥P, the actual reciprocal cofactor strip satisfies b≤V/u²<P². This holds for every scale. Neither b=P² nor the additional interval P²<b<PP′ can occur in this supplier.

The first-prime gap and original head clearance on b do matter. Intersect the integer strip b>z_j with its reciprocal endpoints, exclude b=u, and sieve by every prime ≤z_j. All surviving b are prime because b<P². This gives Q exactly by owner counts, without testing a target quotient for primality. The clipped sum weights each actual address by log(u²b) and keeps its original j phase. Both b<u and b>u are allowed. This formulation is also available by inclusion–exclusion on the reciprocal b intervals.

The matched experiment keeps the source floors, endpoints, moment arrays and phase receiver fixed. At bottleneck n=1,000,455 with source 1,000,000, the six-wheel floor is 0.784885n. Deleting the empty first-prime interval raises it to 0.784932n. Clearing the full original head below P² raises it to 0.825391n even when the receiver uses the resulting Q only as an upper bound. Extending that head-clear test to PP′ produces precisely zero additional gain. The matched checks at 10,018 and 10,037 have the same saturation. Knowing Q exactly also permits a narrower receiver that puts Q at the actual count instead of anywhere between zero and the cap. The seam receipt and accompanying ablation note distinguish these two uses of the same count.

The PrimeEX interval and the LPF/GPF Goldbach semiprime debit have their own physical product clips. This fourth-root argument explains why the post-dispatch extension enlarges the former prime prefix, yet saturates earlier on the GAP-L1 correction.
