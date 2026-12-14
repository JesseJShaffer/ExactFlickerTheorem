# Direct-anchor transfer using fourth-root owner moments

## What a target supplies

Fix β=9/8 in the finite receipts, L=n², U=n²+2n, and j≥2. Set J_j=(max(n^β,L/j),U/j], z_j=⌊(U/j)^(1/4)⌋. Every candidate v in J_j is larger than z_j. Its physical address is m=jv. M₀ is the log v mass after striking all divisors among primes through z_j. M₁ counts one copy of that log weight for each proper prime owner p dividing v with p²≤v. M₂ counts one copy for each unordered pair of distinct such owners. These are owner-incidence counts. A distinct prime factor and a multiplicity of the same factor contribute differently. Head and tail retain their residues j mod 6 on 2≤j≤6 and j>6, respectively, with the original physical endpoints.

Write H=M₀−M₁+2M₂/3 on each such cell and let Q be the log mass of head-clear v with three prime factors, exactly two distinct. Every head-clear factor is greater than (U/j)^(1/4). There are at most three. For a triprime, the other two factors have product greater than √v, so all of its distinct factors qualify as proper owners. A square, cube, and distinct semiprime each have one proper owner. A repeated noncube triprime has two, and a squarefree triprime has three. Substituting these multiplicities gives exact late prime mass H+Q/3.

Only H involves the three requested moments. The following increasing amounts of square information give testable, target-prime-free alternatives for the correction.

1. Moment envelope. The number of h=2 addresses has mass at most min(M₂,M₁−M₂). Indeed M₂ counts it once and counts each h=3 address three times. M₁−M₂ counts the h=1 and h=2 addresses once each.
2. Broad square cap. Count all v=p²b in J_j with p a prime greater than z_j and b>z_j integral. All other prime strikes are ignored, including any on b. Cubes may be counted. Each genuine Q incidence has one such representation.
3. Filter b≠p and require b clear the primes dividing 6 (or 30) up to z_j. The exponent and least-prime bounds for Q imply all these filters, so the surviving count still bounds Q above. Its finite work reduces to reciprocal clips and a fixed-period wheel. The wheel does not test whether b is prime.
4. Exact square incidence. Start with the head-cleared domain and count p²|v, b=v/p²>z_j, b≠p. The three-factor ceiling forces b prime; no primality query at b or v is needed. Each repeated triprime is counted once. This branch uses additional, exact square information.

Each upper cap is intersected with the moment envelope. We certify intervals for head change and tail energy with uncertainty on both source and target. The three-moment path retains all three signed moments together before bounding the norm. Charging their separate norms could lose the cancellation under investigation. Original anchor lower bounds use the v4 6|j intersection and partial LPF triple credit C₆(16). Their measured one-prime marginals are source inputs. None of the new target calculations supply primality decisions at the target candidate or test the residual integer for primality.

## A formula from clipped strike counts

The same inputs admit an implementation that never enumerates surviving primes. Let A(d;l,u) be the log mass of multiples of d in (l,u]. It is determined by c=⌊u/d⌋, e=⌊l/d⌋ as (c−e)log d + log(c! / e!), with value zero for an empty window. For the fourth-root head, take the Möbius sum of A(d;l,u) over divisors of the product of the primes through z_j. For a fixed single proper strike p>z_j, substitute dp for d and clip the lower endpoint by p²−1. For two distinct proper strikes p<s, substitute dps and clip the lower endpoint by s²−1. Summing yields precisely M₀,M₁,M₂ in their original cofactor phases. The square cap at p uses the integer interval

    max(z_j, floor(max(n^β,L/j)/p²)) < b ≤ floor(U/(jp²)).

A residue sum over this interval, with log weight log(p²b), computes the wheel cap completely from reciprocal endpoints. Removing b=p is essential to the stated filtered cap. The head-clear square term instead keeps all the original head strikes. This formula and the finite algorithm specify different ways to compute the same incidences.

The executable traverses the short shell of physical products, marking divisibility by prime powers from source primes ≤⌊√(U/2)⌋. For these β and tested scales, each possible j lies within this source horizon. Divisor addresses j are formed from those marks; only ratios v=m/j that lie on their actual clipped windows contribute. No factor beyond the source horizon is constructed. The engine accumulates head clearance, proper-owner strikes and pair collisions, and the independent square marks. It never selects a target by a zero-proper-hit test or by testing whether the unfactored integer is prime. A separate direct factorization at n=50 checks all incidence counts with independent decimal log weights. Compiler integer-width guards are derived from U and the complete quotient candidate-count bound. Every published comparison uses directed integer intervals. The calculation still measures the target's occupied owner incidences and square progressions.

## Conditional receiver and an unconditional error estimate

Use w(j)=−(1−2[2|j])(1−3[3|j]) for the jump and define the radius ρ(u)=√(2E(u)) on six-residue histograms. E is the average squared score over all six common translations. With first two scores x,y the translated vector is (x,y,y−x,−x,−y,x−y), giving ρ²=4(x²−xy+y²)/3. Its maximum on any box of uncertain residue weights occurs at one of the 64 vertices by convexity. The same sign of the head and the same physical tail stay coupled in

    B₆(n) ≥ B₆(a) + (h_n−h_a) − ρ(t_n−t_a).

The exact five-window head change equals ΔΘ₂+2ΔΘ₃+ΔΘ₄−ΔΘ₅−2ΔΘ₆ where Θ_j is the log prime mass on J_j and Δ denotes target minus source. Each Θ_j is enclosed by the owner ledger. At the macro scales all five smooth windows have full width and their signed change is 53(n−a)/30. For a desired normalized margin τ and a source lower certificate A(a), the sufficient physical head condition is h_n−h_a ≥ τn−A(a)+ρ(t_n−t_a). Proving this jointly can be weaker than proving positive mass in every individual fixed-j window. For a smooth-centered variant write ℓ for the six tail length coordinates in the same windows. Add w·(ℓ_n−ℓ_a) to the head change and subtract ρ((t_n−ℓ_n)−(t_a−ℓ_a)). Comparisons preserve the shared starting phase, and the centered pre-Q discrepancy records its signed twice head–tail covariance.

There is an all-scale reduction involving only the three owner moments. Use H on both rails in place of exact prime masses; sign its head by w and take its tail as a six-vector. Since ρ of a unit residue point is 2, the total loss from removing Q on both ends, including both head and tail, is at most 2[Q_total(a)+Q_total(n)]/3. The previous inequality with that additional subtraction is unconditional. For the log-weighted correction the following argument removes the logarithm from the worst exponent. Put Y=n^(β/4). In any true incidence v=p²b the distinct primes p,b exceed Y. For fixed m and p there are O_β(1) choices of b dividing m/p² because their product divides m. For Y<p≤n^(2/3) there are at most 2n/p²+1 choices of m. The elementary Chebyshev upper bound on primes and dyadic summation give Σ_{p>Y}p⁻²≪1/(Y log Y). Multiplication by log U to allow the full log weight now costs O_β(n/Y+n^(2/3)log n). For p>n^(2/3) write m=p²d. There are O(n^(2/3)) choices for d; for each, (n/√d,√(U/d)] has length less than one. This gives the same subordinate error. Since 1−β/4>2/3 throughout the mission range, Q_total(n)=O_β(n^(1−β/4)), in particular O(n^(23/32)) at β=9/8. This supplies a uniform o(n) loss when a is comparable with n. The finite tests use the explicit square caps instead of substituting an unknown big-O constant.

Generating all the moments, even without identifying any target primes, is still much more information than knowing the source alone. The remaining uniform problem is a signed estimate on three target moment differences together with the five-window head at each required n. Estimates for individual shifted primes, independent residue marginals, or aggregation of absolute one-step losses do not supply it. The zero-PNT block theorem guarantees some anchor in a fixed-ratio block; it does not identify the preselected anchors or give every guaranteed anchor the C₆(16) margins observed here.

## Consecutive shells and macro reach

Each entry below is the worst outward lower floor on B₆(n)/n from the C₆(16) anchor in that row. Every integer in each range was tested. The last row includes the preceding 801 targets.

| Anchor | Target range | Moment envelope | Broad square cap | Wheel 6 square cap | Wheel 30 square cap | Measured exact square incidence |
|---:|---|---:|---:|---:|---:|---:|
| 10,000 | 9,950–10,049 | −1.155601 | 0.643156 | 1.059220 | 1.095700 | 1.239369 |
| 100,000 | 99,950–100,049 | −2.113483 | 0.847558 | 1.091241 | 1.115057 | 1.204492 |
| 250,000 | 249,950–250,049 | −2.636569 | 0.779947 | 0.984553 | 1.005313 | 1.081007 |
| 1,000,000 | 999,600–1,000,400 | −3.376269 | 0.673988 | 0.805489 | 0.818802 | 0.870095 |
| 1,000,000 | 998,100–1,001,900 | −3.376269 | 0.655249 | 0.784885 | 0.797854 | 0.848938 |

The moment rectangles alone certify the three anchors and no other shell on the three 100-target ladders. The broad square cap certifies all 300 positive and 298 above log 2. Its only two misses are n=10,018 and 10,037. The 6-wheel cap certifies all 300 above log 2 while leaving many possible repeated-triprime addresses in its upper bound. On the full large band the broad cap certifies 3,683 above log 2 and all 3,801 positive; the 6-wheel cap certifies all 3,801 above log 2. The weakest point for that cap there is n=1,000,455. The separate length-centered version gives minima of 1.064452, 1.091309, 0.984679, 0.805375 and 0.785307 in the same table order. The small differences change sign across samples. In the 3,800 nontrivial large-band comparisons, the signed twice head–tail covariance for the length-centered pre-Q discrepancy was provably negative in 2,747 and positive in 1,034; rounding leaves 19 unresolved. This covariance uses the shared translated phase at both ends of every comparison.

Repricing the same computed target costs at a source certificate of only B₆(a)≥a log 2, the 6-wheel cap still yields finite positive minima of 0.073545, 0.407042, 0.464568, 0.523131 and 0.502706. These use log 2≥0.693147 and report the resulting conservative floors. In the full wide test a source of B₆(a)≥0.883676a would suffice to meet n log 2 throughout the band given the measured target moments. The actual partial source floor is 0.975454a, and the block-only promise is smaller. A positive source density supplies locations but gives code no numerical information about subsequent owner changes. The calibrated repricing quantifies precisely that distinction.

For the wide test the following are the means of the true square-incidence radius ρ(t_n−t_a)/n. Each group includes both directions and every distance shown. The upper endpoint of the observed maximum at any distance is 0.109483 and the largest upper endpoint for |h_n−h_a|/n is 0.041417.

| Absolute distance | Mean radius / n enclosure |
|---|---:|
| 1–10 | [0.031749, 0.031946] |
| 11–50 | [0.031905, 0.032103] |
| 51–100 | [0.027896, 0.028094] |
| 101–200 | [0.030472, 0.030670] |
| 201–400 | [0.030447, 0.030645] |
| 401–800 | [0.031090, 0.031288] |
| 801–1,200 | [0.030787, 0.030985] |
| 1,201–1,600 | [0.030013, 0.030211] |
| 1,601–1,900 | [0.030547, 0.030744] |

These values are nearly flat with respect to the target distance in this test. One fixed value of a cannot yield a decay exponent as a→∞. On actual inter-anchor scale jumps, the raw radius is much larger. The exact-square path gives these outward upper radii and lower floors, with the upper bound on the length-centered radius in the fourth column.

| Transport | Raw radius / n | Raw B₆ floor / n | Centered radius / n | Centered B₆ floor / n |
|---|---:|---:|---:|---:|
| 10,000→100,000 | 0.520244 | 1.215748 | 0.028243 | 1.917681 |
| 100,000→250,000 | 0.365052 | 1.266293 | 0.053039 | 1.718321 |
| 250,000→1,000,000 | 0.428923 | 1.207600 | 0.022165 | 1.789360 |
| 7!→8! | 0.411762 | 1.351257 | 0.165596 | 1.801360 |
| 8!→9! | 0.525969 | 1.216093 | 0.019178 | 1.930360 |

Raw radii fail monotone decrease even on the three main macro-steps. The length version retains the known physical drift before applying the quadratic norm. The fixture uses anchor lower bounds independently regenerated in the anchors track and cross-checks its complete source scores there. The CSV contains one row for each of the 4,101 distinct direct local targets, with raw lower floors by method and selected head/radius intervals. The JSON preserves summary intervals, sign counts, and checksums of the ordered full arrays. Run python3 -B run.py with a C++17 compiler supporting 128-bit products to recompute from the shell and cofactor endpoints.
