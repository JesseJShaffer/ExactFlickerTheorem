# Wave-0 at one shell and one-arm transport between adjacent shells

## Unconditional derivations

Fix β=9/8 in the receipts. On I_N=(N²,N²+2N], every late prime q>N^β produces a mark m=jq, j≥2. Wave-0 at cutoff K contains 2≤j≤K. Its complement is j>K, including the final clipped wave and every GPF phase. A period W and the head cutoff K are separate parameters. In particular one can keep the B₆ jump unchanged and move K from 6 to 30 to 210. Finitely many full j-windows each have exact length 2N/j for sufficiently large N.

For W=6 the smooth-length part of the physical head at K=6 is exactly (53/30)N. This follows from 2Σ_{j=2}^6 (−C₆(j))/j=53/30. The full length reference is 2N+o(N), using summation by parts of the bounded periodic prefix and the harmonic cancellation Σ_{d|6}μ(d)log d=0. Thus the smooth-length part of the *raw* tail is (7/30)N+o(N). At K=30 and K=210 the analogous geometric tail coefficients are approximately 0.06224643 and 0.00943312. These are length measures. A fixed j head window near x=N²/j has length approximately (2/√j)√x. The audited fixed-ratio block estimate covers a different scale. A lower bound on prime mass in these individual intervals would require additional input.

**A sharp finite ratchet inequality.** For shell n let h_n be the physical B₆ head value and let t_n(r) be its entire late log-GPF tail measure at cofactor residue r mod 6. For anchor a and target b put u=t_b−t_a as a signed measure on these six residues. Write U_{d,k}=Σ_{r≡k (mod d)}u(r). The translation energy of the tail change is
$$
 E(u)=6\sum_k U_{6,k}^2-3\sum_k U_{3,k}^2
             -2\sum_k U_{2,k}^2+U_{1,0}^2 .
$$
It averages the square of the tail change over the same six translated phases. It is invariant when all six residues are rotated together. The difference in the actual phase is at most √(2E). For example the conductor-six translation vector is (x,y,y−x,−x,−y,x−y). Its mean square is 2(x²−xy+y²)/3, which is at least x²/2. The factor √2 is optimal by taking y=x/2. The energy identity follows by multiplying the six jumps and summing over all translates, or by expanding the displayed congruence collisions.

Consequently
$$
 B_6(b)\ge B_6(a)+h_b-h_a-\sqrt{2E(t_b-t_a)} .
$$
The adjacent-step version subtracts the sum of the one-step energy radii along the path. It keeps a lower bound at the next address but loses cancellation between changes. Direct comparison to the same anchor avoids that accumulated loss. The finite suppliers are one certified anchor, the head at the target and a rotation-invariant quadratic bound on the change of the tail. The last input still involves arithmetic on the target shell. The finite results do not predict an unseen tail from the anchor alone.

**Separation of adjacent carriers.** Distinct m in I_N and m' in I_{N+1} are at distance at most 4N+2. When N^β>4N+2, a late q cannot divide both m and m'. At the two larger tested ladders this holds throughout. Their positive transport comes from comparable residue mass, with replacement of every individual GPF. Also N(N+1) has all prime factors at most N+1. For N^β>N+1 it produces neither a late mark nor a prime-shell contribution. The pronic singleton is recorded separately, between the two open half-shell interiors.

## Exact finite receipts

The original v3 table used pairs of **proper prime strike owners** a<b with product v=ab in the broad band N<v≤N^(3/2). Both quoted RMS columns use that band. The second also restricts the cofactor to j>W. The phase statistic uses the whole signed pair component and rational lower ticks for log(U/j). At N=10⁶ we independently reproduced all six printed integer RMS ticks. The 2N<v overlay yields different tail values, namely .012086, .010486 and .008304. Wave-0 changes RMS by factors of about 16.9, 18.1 and 45.9 on the reported broad band. Those factors apply before squaring to get the variance.

| Bank and head cutoff | Broad-pair full RMS | Broad-pair tail RMS | Full raw receiver fluctuation, tail RMS | Full length-centered pair expression, tail RMS |
|---|---:|---:|---:|---:|
| B₆, K=6 | .643669 | .192995 | .407795 | .015646 |
| B₆, K=30 | .643669 | .048678 | .076333 | .018013 |
| B₆, K=210 | .643669 | .018678 | .018836 | .031879 |
| Canonical 30, K=30 | .232034 | .013713 | .032973 | .004695 |
| Min-jump 30, K=30 | .217338 | .011981 | .028465 | .004212 |
| Two-group 210, K=210 | .540227 | .011769 | .024646 | .014719 |

Entries are lower endpoints of outward millionth-N intervals with upper endpoints at most one tick higher. The broad interval is computed both with true log q and with the literal v3 quantization; the quoted v3 columns agree at this precision. The full centered pair expression is computed with true logarithms as Σ(−a_{j+s})[log-prime mass−|J_j|−log-weighted Q_j/3]. For a legacy bank this chooses the sign of its prime receiver; the v3 Dpair convention takes the opposite sign. RMS is invariant under this reversal. The stored physical sign is explicitly labeled. The additive legacy drift constant is omitted from the variation. The JSON also supplies the corrected full log-prime expression after adding the Q term back.

At the same N the raw B₆ physical head and tail are 1.777322N and 0.222420N at K=6, 1.958060N and 0.041683N at K=30, and 2.017551N and −0.017808N at K=210. The complete B₆ is 1.999743N. The corresponding standalone ratios of tail variance to full variance are approximately 7.3923%, 0.2590%, and 0.0157%. The variance identity includes twice the signed head-tail covariance, approximately +0.488516N², +0.142130N² and −0.050333N² respectively. Treating variances as disjoint positive shares loses this cross-term. At K=6 the raw tail RMS over the five benchmarks ranges from .398502N to .420907N. Each head, tail and full interval, signal ratio, variance ratio, covariance and actual tail extremum is in wave_ratchet.json for all five indices and all head cutoffs.

## Exact neighboring-shell tests and remaining barriers

Each ladder contains precisely 100 consecutive indices from A−50 through A+49. The common anchor is A. The cold levels are B₆(n)/n. The increments are (B₆(n+1)−B₆(n))/n. Lag correlations compare the 99 adjacent pairs of normalized levels. The lower, singleton and upper contributions to B₆ and to the independently counted shell-prime mass appear on every row.

| Anchor A | Cold RMS | Increment RMS | Centered cold variance | Centered increment variance | Lag-one correlation |
|---:|---:|---:|---:|---:|---:|
|10,000|2.001404|.155055|.009036–.009037|.024040–.024041|−.327626 to −.327613|
|100,000|2.001922|.052461|.001155–.001157|.002752–.002753|−.197225 to −.197189|
|250,000|1.999190|.037289|.000591–.000592|.001390–.001391|−.179338 to −.179289|

The small increment RMS relative to the raw positive level removes the large common mean. After centering, increments have *larger* variance than the cold levels on each ladder. The lag-one correlations are negative on each tested interval. This rules out positively correlated persistence as an explanation of these samples.

| A | Min observed B₆/n | Min observed θ(I_n)/n, conservative | K=6 chain, positive window | K=6 direct-anchor positive window | Min direct-anchor lower bound / n |
|---:|---:|---:|---|---|---:|
|10,000|1.714344|1.916467|9,991–10,013|9,950–10,049|1.474473|
|100,000|1.926862|1.969581|99,978–100,017|99,950–100,049|1.808355|
|250,000|1.945862|1.978851|249,969–250,035|249,950–250,049|1.832931|

The direct anchored inequality puts all 300 shells above the N log 2 four-face threshold at K=6. Separate physical prime checks found prime mass in all 300. The receiver relation B₆=θ(I_n)+o(n) need not identify these two finite measures, so they were measured independently. The bound supplied by the quadratic energy uses no physical target-tail sign, but its finite computation uses the target's phase-resolved prime placements. A universal result still requires an independent uniform bound on that energy and sufficient head mass, or a replacement arithmetic relation that controls their sum. An RMS near 0.01N for a selected species term alone supplies neither input.

Run `python3 -B run.py` here, or use the package verifier. The benchmark fourth-root census uses the existing package arithmetic. The consecutive-shell program derives primes only from the square horizon. Optional C++17 accelerates the census in bounded integer ranges, with the identical Python arbitrary-integer calculation available as fallback. A separate low ladder must reproduce all branch outputs under both implementations whenever the compiler is present. All sign, correlation and threshold decisions use integers or outward rational endpoints.
