# Incremental factorial pins and the two-arm phase change

## Transport of the sparse bank

Take successive first-excluded primes q < q′. Write the centered bank as the Möbius prefix on d < q plus a finite balancing vector β(q) supported above that prefix. For the one-balance example here, s is the first even squarefree integer in (q,2p], p is the preceding prime, and β_s(q) = −s Σ_{d<q} μ(d)/d. Every divisor in the support divides p#. The new coefficient vector is obtained by adding

    Δb_d = μ(d) 1_{q≤d<q′} + β_d(q′) − β_d(q).

This retains the old balancing address even when the next prefix absorbs it. For every positive integer j the new height is w_q(j) + Σ_d Δb_d ⌊j/d⌋. Below q the update vanishes. Below q′ the new height is one by Möbius inversion. Two successive updates telescope in the original physical phase. Each bank is centered, hence bounded as a function of j. Its absolutely convergent physical norm has exact increment

    e(q′) − e(q) = Σ_{j≥q} ( |1−w_q(j)−Δw(j)| − |1−w_q(j)| )/[j(j+1)].

For q=17,29,43 the old balances 22 and 30 both enter the next pinned head. Exact rational checks on every j from 1 through 400 reproduce the direct and composed heights. On the two steps, respectively 190 and 241 of those 400 addresses have a *larger* absolute residual after promotion, even as their finite weighted norm sums fall. The first worsening in the first step is at j=29, from 153/455 to 1. Prefix extension alone supplies neither pointwise tail monotonicity nor a bound on the infinite norm difference. The transfer above also applies to each balancing component of the v4 multi-balance bank. Uniform decay of these physical norms would imply PNT through the project’s factorial receiver.

## Two moving arms at the forced renewal phase

Write E=2M with E≡2 (mod 6), and restrict to oriented witnesses (x,p) with 3<x<M<p, x+p=E. Each endpoint is 1 mod 3. On the next even E+2 both unit prime endpoints must be 2 mod 3. Any one-arm transport that keeps an actual prime endpoint from the old winning pair cannot produce a unit winning pair in the new frame. A pinned upper *carrier* remains valuable because an old obstruction can release a different witness there. The seed 3 is tracked separately by the global fourth-root census.

The smallest joint moves in maximum absolute displacement are (Δx,Δp)=(−2,+4) and (+4,−2). Indeed both displacements are even and congruent to 1 mod 3, and they sum to 2. Writing Δx=−2+6k gives Δp=4−6k. In MUR radius r=M−x these two shears take r to r+3 and r−3. The orientation and reciprocal clips are enforced after the move. Count a child only if both new endpoints survive. For sets T₋ and T₊ of landed lower addresses the lower bound for the next frame is |T₋|+|T₊|−|T₋∩T₊|. The overlap matters at both the smallest and largest tested transitions.

| Old E | Old unit witnesses | Next unit witnesses | Children by (−2,+4) | Children by (+4,−2) | Children counted twice | Distinct children |
|---:|---:|---:|---:|---:|---:|---:|
|686|15|16|5|4|2|7|
|6,638|68|91|8|10|0|18|
|4,194,308|14,601|18,766|506|465|0|971|
|75,562,772|180,792|218,187|5,666|5,612|68|11,210|

At the largest frame the pair (193,75,562,579) maps to (191,75,562,583). Direct integer sieving verifies every endpoint and separately counts the entire successor set. The two shears reach about 5.14% of its unit witnesses. A general lower bound would require simultaneous survival at the shifted prime endpoints; the two-arm identity by itself counts an empty landing set as readily as a nonempty one. These edges are a finite secondary diagnostic, separate from the one-arm bounds tested on all 30 and 120 frames.

## Transport from a partial Exact Species certificate

The anchor score itself can be supplied by the v4 LPF triple credit. For the original phase define the transfer contribution at target n to be the measured head difference h_n−h_a less the rotation-invariant radius √(2E(t_n−t_a)). This quantity can be computed without any value for B₆(a). The shell receipt exposes an outward lower endpoint for that contribution divided by n. If v4 supplies B₆(a)/a≥L, then aL/n plus the transfer endpoint is a lower bound for B₆(n)/n. Each term is rounded down in integer millionths.

We compare two bounds L on the same anchor, keeping all 300 target head and tail inputs fixed. The first uses the v4 proper species cap on the 6|j intersection. The second credits distinct triple placements with U<j LPF(n′)⁴≤16U on that same intersection, where n′ is the head-cleared factorization variable. All three 100-shell baselines have a maximum floor below 0.5. After adding that credit, every one of their 300 floors exceeds 0.7, and therefore log 2. The target computation uses physical quotient heads and tail residue energies in both cases. The sign and placement of an unseen target tail still need arithmetic control. The receipts are generated jointly from the tower census and the shell histograms, with no lookup of the measured full anchor score.

## Conditional link to the principal positive-drift inequality

On W=6 choose rational weights (b₁,b₂,b₃,b₆)=(1,−2,−3/2,3). This is the half-and-half mixture of the prime mode (1,−2,0,0) and the composite conductor-six mode (1,−2,−3,6). The reciprocal sum vanishes and the drift is A=(log 2)/2. By linearity the mixed late sum equals (S_prime-mode−B₆)/2 with the same β and physical j-windows. Apply the project's stated factorial projection to the prime mode, whose drift is log 2. Nonnegativity of the square-shell prime mass gives S_prime-mode≤2N log 2+o(N). Consequently a uniform anchored floor B₆(N)≥cN for a constant c>0 would give the desired mixed inequality for any fixed 0<δ<c/2 eventually. This is an explicit admissible bank and a conditional transfer. The uniform target supply of the anchored inequality remains open.
