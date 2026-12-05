# Exact finite JointPrefixEnvelope application to W=30 late waves

## Physical cells

Use the balanced W=30 factorial weights at β=9/8. We tested nine waves, fixed before inserting primes, at N=1024, 4096 and 10000. At each N take the first complete wave starting above j=30, the middle complete wave, and the last complete wave whose quotient windows have their lower endpoints above the cutoff. For each wave and each prime wheel cutoff c=13 or 47 the sampled 30 quotient intervals are **disjoint**. For j≤N/2 this follows from (N²+2N)/(j+1)≤N²/j. In the late range at N sufficiently large, j≤(N²+2N)/N^β<N/2. The experiment checks the actual integer endpoints as well. The intervals appear in ascending prime coordinate when j is in descending order.

Set Q=256. For a positive cell [l,h], use the upper coefficient floor(Q log₂ h)+1. For a negative cell use the upper coefficient −floor(Q log₂ l). The objective is in units (log 2)/Q, an exact common positive scaling. The floor is computed as the bit length of the integer h^Q minus one. Each mass is an integer prime **count** in the cell. This yields a valid rational/integer objective majorizing the requested real logarithmic objective. Each cap C_i is the count of positions remaining after all proper p²-onset strikes with p≤c.

## Coupled suppliers and a rational dual

Partition the ordered wave into six consecutive groups of five j-values; signs and prime positions do not enter the choice of groups. For each group, compute separately:

- A contiguous physical prime-coordinate prefix total spanning the five windows. Include all integers between them as a zero-weight gap cell. Gaps between groups can be discarded, since the constraints and the objective are local to each group.
- A masked prefix total on the union of the five quotient windows, excluding gaps. It requires information on the indicated disconnected set.

For each aggregate we compare two input strengths. The first uses a proper-strike wheel through primes ≤2c on the given aggregate and obtains a rigorous pair [L,U]. U counts its surviving slots. Subtract from U, with saturation at 0, the sum of all surviving proper p-strike cardinalities for 2c<p≤√h to obtain L. Every remaining composite has a proper striking prime in this range. Counting a slot several times only weakens L. The calculation uses small primes and divisibility of slots; it does not query which individual target q is prime. The second input uses an exact count of primes in each prescribed aggregate as a finite benchmark. The producer of those benchmark counts is a finite sieve. Both are supplied on the same groups for every case.

For a group with coefficient u_i on cell i, use a constant rational price λ. The upper bound is
\[
  \sum_i C_i\max(u_i-\lambda,0)+\max(\lambda L,\lambda U).
\]
It follows by writing each term as (u_i−λ)m_i+λm_i. This is the group-constant specialization of the supplied JointPrefixEnvelope. At successive group boundaries the given cumulative prefix bounds are the sums of the corresponding individual bounds. Equivalently, apply the standard prefix identity within each group after resetting its initial prefix to zero. Sorting u_i yields the optimizing group price. With a fixed exact total K the primal allocation saturates highest-weight cells first. With L≤K≤U choose K=U if total positive-weight capacity exceeds U, choose K=L if total nonnegative-weight capacity is less than L, otherwise choose λ=0. The script verifies the primal and dual values agree for the one-total cap relaxation. This proves optimality for the specified information.

## Results

Of 18 cases the proper-strike contiguous prefix improves the cap-only upper bound in 6. The proper-strike masked union improves it in 12. Exact aggregate totals improve the cap-only value in 8 contiguous cases and 15 masked cases. All upper bounds contain an independently computed enclosure for the true signed logarithmic mass.

| N | j range | Wheel c | Cap only | Proper-strike contiguous | Proper-strike masked | Exact contiguous | Exact masked | Actual score interval |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1,024 | 391–420 | 47 | 20,326 | 11,617 | 11,617 | 11,617 | 11,617 | [11,605, 11,615] |
| 4,096 | 1,411–1,440 | 47 | 17,306 | 1 | 1 | 1 | 1 | [−6,926, −6,920] |
| 10,000 | 31–60 | 13 | 3,804,081 | 3,804,081 | 3,804,081 | 3,804,081 | 3,653,421 | [−74,813, −74,312] |
| 10,000 | 31–60 | 47 | 2,824,725 | 2,824,725 | 2,824,725 | 2,824,725 | 2,824,725 | [−74,813, −74,312] |

In the last case, there are 13,700 integer addresses in the 30 quotient windows and 1,546,085 integer addresses in the intervening gaps. Even the exact five-window union counts allow a cap-only saturating allocation. In the first row the actual wave contribution is strictly positive, refuting universal per-wave nonpositivity. These results give finite joint improvements and an exact saturation obstruction for the chosen constraints. A global conclusion would require all waves, cutoff remainders and uniform sufficiently sharp prefix bounds at every residual N.

Reproduce with Python 3 from the directory containing both files:
```sh
python3 wave_prefix.py --output replay.json
cmp replay.json wave_prefix.json
```

The JSON includes every physical interval, wheel capacity, aggregate count interval, dual price, dual upper bound and actual wave enclosure. The finite proper-strike supplier goes up to √h as required for completeness. Successful finite prefix bounds therefore do not by themselves give an all-scale analytic estimate for the sum of group duals.
