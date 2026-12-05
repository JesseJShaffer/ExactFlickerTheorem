# Saito v5 · Anchored transport, step induction, and prime-product cutoffs

5 December 2026 · 5UP / ExactFlickerTheorem · Research report for HQ

The period-six bound on mixed triprimes certifies all 300 original square-shell targets and all 3,801 consecutive targets from 998,100 through 1,001,900 above n log 2 using target owner counts. The fixed t=16 **source** certificate nevertheless changes from positive at n=81,000,068 to negative at the very next shell. A proof on fixed-ratio blocks explains this difference. The source loses positive capacity through uncredited squarefree triples; the target correction concerns mixed triples with a repeated prime. These are distinct Exact Species with different signs and growth rates.

The D⁴ character split gives |T_F|<C_F/3 on each of the two physical semiprime faces at eight conductors. The revised Goldbach argument gives more than 2.6% rich residual midpoints in every sufficiently large midpoint block of ratio 1.0005, and also exhibits an infinite residual progression where the tested finite-wheel frozen reservoir floor vanishes at step one.

The two locked dispatch files appear under mission/. The square and cubic prime-product cutoffs are a post-dispatch extension. All universal GAP targets remain open. The analytic arguments below are paper derivations; finite claims have executable integer or outward-interval receipts. This package adds no compiled Lean declaration.

## T1 · The direct-anchor calculation without prime tests at target addresses

Write a for the source shell, n for the target, and h_n for the five-window j=2..6 signed head. Let t_n be the six-vector of the j>6 late tail at the original cofactor phases. Define ρ(u)=√(2E(u)) from the common-translate mean square. At each residue the physical prime log mass is M₀−M₁+(2M₂+Q)/3, after the proper fourth-root head. Q counts mixed triprimes v=p²b, b≠p. The receiver is

    B₆(n) ≥ B₆(a) + h_n − h_a − ρ(t_n−t_a).

Here B₆ is the signed period-six receiver whose shell-to-prime-mass relation B₆(n)=ϑ(n²+2n)−ϑ(n²)+o(n) is supplied by the earlier project work. A positive uniform lower bound on B₆(n)/n would pass through that relation.

The finite operator counts strikes from primes through the address-derived horizon, retaining proper square onset and collisions. It never calls a primality test on a target quotient v, nor filters for a zero-hit target. Source generators are primes and the supplied C₆(16) anchor floor uses the v4 measured marginals. Counts of owner placements at the *target* remain inputs. This removes the need for a target prime oracle without converting the calculation into a prediction from the anchor alone.

The broad square cap bounds Q on the reciprocal p²b strips. Requiring b>z_j, b≠p and gcd(b,6)=1 when the head contains 2,3 narrows it before taking a single joint energy bound over the allowed corrections. The same original j phases are used for all three moments. The centered calculation transports the signed smooth-length change separately and keeps the head–tail covariance. A matched ablation found that clearing the original head on b already recovers Q exactly on this rail. The new prime-product cutoff supplies a separate extension on PrimeEX.

| Tested targets | Source n | Exact square floor, min B₆/n | Period-six upper cap, min B₆/n | Period-six cap, number >log 2 |
|---|---:|---:|---:|---:|
|9,950–10,049|10,000|1.239369|1.059220|100 / 100|
|99,950–100,049|100,000|1.204492|1.091241|100 / 100|
|249,950–250,049|250,000|1.081007|0.984553|100 / 100|
|999,600–1,000,400|1,000,000|0.870095|0.805489|801 / 801|
|998,100–1,001,900|1,000,000|0.848938|0.784885|3,801 / 3,801|

The 801-index block is contained in the 3,801-index block. The unfiltered square cap passes 298/300 and 3,683/3,801. Moment-only rectangular uncertainty passes just the anchors on the original ladders. This last count tests that particular conservative bound, not every possible use of the three moments. The weakest period-six result in the wide block is at n=1,000,455. Supplying only B₆(a)≥a log 2 lowers its guaranteed minimum on the block to 0.502706n, still positive throughout. A source floor of 0.883676a is sufficient to keep this entire tested band above n log 2. With exact square placement the broad-band mean ρ/n stayed near 0.028–0.032 across distance groups, and the observed maximum was at most 0.109483. These are finite results at a single large anchor, with no n^−α asymptotic conclusion.

For macro-steps 10,000→100,000→250,000→1,000,000 the length-centered exact-square lower floors are respectively 1.917681, 1.718321, 1.789360 times the destination n. For 7!→8!→9! they are 1.801360 and 1.930360. The corresponding uncentered energy radii across all five links are approximately 0.520, 0.365, 0.429, 0.412 and 0.526. Absolute distance alone supplies no monotone decay. The separate five-window head obligation for a target floor τn and a supplied source value A(a) is h_n−h_a ≥ τn−A(a)+ρ(t_n−t_a). Its smooth reference change is 53(n−a)/30 once all five windows are fully above cutoff.

There is also a uniform reduction. The actual log-weighted repeated-triprime mass is O_β(n^(1−β/4)), so dropping Q entirely from both ends of the joint head/energy calculation costs at most two thirds of the sum of their true Q masses, hence o(n) for comparable anchors. At β=9/8 the exponent is 23/32. The reciprocal-square sum over prime repeated factors saves the logarithm needed to handle actual log weights. The finite floors use explicit caps, rather than a hidden constant in this asymptotic. The remaining uniform supplier must bound the joint moment differences and the five-window head loss at every required target.

## T3 · The anchor credit and its growth law

Unconditionally, if D_n is the log mass of all distinct proper fourth-root triprimes at 6|j and C_n(t) is the credited part with U<j LPF(v)⁴≤tU, then

    L(n;t) = B₆(n)/n − 6 [D_n−C_n(t)]/n.

The measured t=16 floor falls from about 1.68247 at 10,000 to 0.66910 at four million and −0.10580 at 128 million. At that last anchor the complete B₆/n is about 2.00002. A sign bisection found adjacent shells: L(81,000,068;16) lies in [0.00246393,0.00246548], and L(81,000,069;16) lies in [−0.00152597,−0.00152441]. These are rigorous outward intervals. The search establishes one exact transition; the first crossing after any specified initial anchor is still undetermined. The minimum integer t for the log-2 threshold at one, four, sixteen, sixty-four and 128 million is 10, 17, 29, 50 and 65. For a floor of 1 the matching values are 17, 31, 54, 96 and 127. Every threshold retains both endpoint log enclosures. These data are measurements on individual anchors.

For a fixed λ>1 write H_X=Σ_{X≤n<λX} n. The physical multiples j∈6ℕ supply the following block results.

* With the prime number theorem, Σ C_n(t)/H_X tends to (4/9) log 2 · log(2/β) · log t for fixed t≥1. For t=16, β=9/8 this is about 0.491441. A fixed logarithmic power t=(log n)^d gives the corresponding leading multiple of d log log X.
* Even **without PNT**, every choice eventually bounded by n^γ for fixed γ<2/3 (including fixed and polylogarithmic schedules) has weighted mean floor at most −c log X+O(1) for some c>0. Pick three ordered prime exponent bands near v between max(γ,β/3) and 2/3. They contribute actual uncredited triprimes at a positive harmonic mass. Their individual cofactor addresses are sparse in one shell but have positive reciprocal supply across a block. Thus the individual-floor liminf is −∞. This does not determine a pointwise limit at every n.
* More sharply, put t(n)=n^(2/3) exp(−k(log n)^(2/3)) for fixed k>0. On the same block normalization, the mean of nL(n;t(n)) tends to **2−(81/128)k³**, using PNT for the mean of the complete B₆. The missed-triple exponent domain has volume 3/64. Its strict ordering and its physical product clip account for the coefficient. The mean crosses 1 at k≈1.16477 and log 2 at k≈1.27346. A pointwise lower bound does not follow from a higher mean.
* Full credit is guaranteed on any individual shell once t≥(U/6)^(1/3). Then L=B₆/n exactly and the original all-shell arithmetic obligation remains.

The fixed-ratio block anchor, the partial-triple anchor and a small positive prime-mass anchor have different guarantees. If at least a fraction f of the m indices in a block are anchors, every index is within m−⌈fm⌉ of a nearest anchor when transport is available in both directions. A run against a block edge realizes that distance. A strictly forward ratchet also needs a preceding anchor at the starting edge. Järviniemi's exceptional-set theorem yields O_ε(X^(7/50+ε)) failures for a sufficiently small positive square-shell mass. A bridge of X^(7/50+2ε) can span the resulting exceptional runs at the matching strength. The theorem does not assert a log-2 anchor or supply a bound on the cost of transport. [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11)

## T2 · Oriented semiprimes across D⁴

Split the genuine distinct semiprimes a<b by b≤D⁴ and b>D⁴. Always impose a>D², ab≤D⁸, χ(ab)=1 and the shifted gate χ(a²−1)≥0 on the LPF. Each face F has split–split mass P_F, inert–inert mass I_F, C_F=P_F+I_F and T_F=P_F−I_F. The cross face clips b≤⌊D⁸/a⌋. These are physical signed incidences.

All eight conductors give |T_F|<C_F/3 on **each** face, and |T|<0.306C on the union. At D=7 the lower and cross ratios are −0.012920 and +0.006439. At D=11 they are −0.126971 and −0.112686. At D=5923 both large-face signs remain unresolved, with absolute enclosures below 0.3186 and 0.3321. Increasing the directly counted prefix from 8D² to 64D² matters: at identical input budget the direct union bounds the full ratio by 0.305902, while combining the separate faces at 5923 yields 0.324090. The geometric split gives independent face bounds; the larger prefix accounts for the improvement in the full ratio over v4.

Under the eventual premise T≥−C/2 the oriented LPF and GPF integrals now imply liminf h>0.07558 (previously 0.0486). The lower-face premise alone implies liminf h₁>0.06176. A separate cross-face premise would imply liminf h>0.09581. None of these uniform premises has been obtained from the eight-conductor calculation. In the hypothetical regime D,η_z→∞ the ratios on both populated faces approach −1. The leading relation η_z L(1,χ)G_{D²}→2 exp(γ) gives 31/4 upon equating leading terms. It establishes no finite transition or all-conductor mild-regime exclusion there. A separate elementary character-period computation certifies the absence of real zeros on (0,1) for these eight conductors. [Matomäki–Merikoski, Lemma 2.2 and equation (26)](https://doi.org/10.1093/imrn/rnad069) · [Bennett–Martin–O’Bryant–Rechnitzer](https://arxiv.org/pdf/1802.00085)

## T4 · Global PA–PA counts, frozen reservoirs, and two-arm renewal

A placed semiprime debit uses the actual upper anchor bank and the disjoint ordered prime strips p>y, p≤q, l≤pq≤u. Surviving lower target endpoints need no primality query. The finite shear benchmark separately tests primality of both endpoints.

| Starting E | Frames | Minimum original mod-3 floor | Minimum mod-210 floor | Minimum from the fully placed debit |
|---|---:|---:|---:|---:|
|4,194,306|30|3,622|3,731|3,898|
|4,194,306|120|3,017|3,138|3,300|
|4,194,306|480|2,612|2,733|2,903|
|75,562,772|30|49,668|51,040|52,976|
|75,562,772|120|37,913|39,264|41,260|
|75,562,772|480|34,317|35,668|37,736|

There is a decisive obstruction to extrapolating these finite floors. Take H a multiple of 15,015. The initial reservoir rule uses prime old lowers or old composites with LPF≤13. With the upper prime g fixed in the middle, gcd(2H−g,15015)=1, so only prime old lowers enter. At the very next frame the post-head reservoir has size O(H log log H / log³ H), whereas its mod-3 and mod-210 unplaced semiprime debits are ≫H/log²H. Consequently both truncated floors are **zero at step one** for every sufficiently large such H and fixed L≥2, also for L=o(H). Extra CRT conditions can make both adjacent midpoints residual. Uniform survival even in the fully placed *same* bank along this progression would imply infinitely many twin primes. This eliminates a particular step-induction supplier, while leaving the global PA–PA carrier free to renew elsewhere.

On the forced unit phase 2→4 modulo 6, symmetric shear radii 2,5,10 landed 14,16,16 of 16 children at E=686; 3,241,7,479,11,372 of 18,766 at E=4,194,308; and 25,488,59,579,102,672 of 218,187 at E=75,562,772. The first symmetric radius covering at least half is respectively 1,8,11. For a fixed shear a landing requires all four shifted prime endpoints. An elementary four-form upper sieve shows that any band reaching a fixed positive fraction on rich large successors must have radius at least of order (log H/log log H)². This necessary growth rate does not supply landing witnesses.

Call a midpoint M residual when both M and 2M−3 are composite at the scales in question. A unit witness is an oriented pair of primes 3<x<M<p with x+p=2M. A separate zero-PNT density argument gives **more than 2.6% of all midpoints** in each sufficiently large (X,1.0005X] simultaneously residual and carrying ≥0.7M/log²M unit witnesses. Pinning the upper prime first makes the prefix error apply to the smaller moving lower interval. The normalized first moment increases from 0.73712 to more than 1.576361. The elementary Selberg bound has leading coefficient 16C₂ times the actual divisor factor A(M); the fifteenth moment controls the sparse high-capacity midpoints. The rational comparison passes 0.026066. This uses the earlier audited fixed factorial-bank error. There is no effective starting X or assertion for every midpoint.

## Post-dispatch prime-product extension

If p is the first unsifted prime and q is next, p² is the first rough composite, pq the first distinct rough semiprime. Deleting p² alone permits an exact prime count through pq−1. At the next rank p³ is the first cube and p²q the first multiplicity pattern (2,1). Below p²q the complete disjoint semiprime debit plus the single cube recovers exact primes. Specifically, for a physical prefix up to B<p²q the exact debit for semiprimes is the sum, over primes p≤u≤√B, of π(⌊B/u⌋)−π(u−1). The reciprocal cofactor strip includes squares, with each LPF counted once. For the positive PrimeEX carrier one can instead use the first two *split* primes s,t above D² and debit just the weighted square s² below st. At D=11 this gives s=137,t=157 and an endpoint of 21,508, 6,867 addresses past D⁴.

For the original prime p the first post-square owner hit is in shell ⌊√(pq)⌋. At p=7, 77 hits shell 8; only shell 7 clears fully. Also p=2 contributes the cube 8 to [6,9). The exact relative extension is 1+(q−p)/p; a uniform replacement of the gap by O(log p) fails. The new cutoff has a precise limit on the fourth-root GAP-L1 correction. Write P for the first prime above z_j and v=u²b for the mixed triprime. Then v≤⌊U/j⌋<P⁴ and u≥P force b<P². The extension from P² to PP′ can therefore never add a target on this rail. In a matched ablation at n=1,000,455 the six-wheel floor rose from 0.784885n to 0.784932n after the first prime gap, then to 0.825391n after clearing the original head on b while still using Q as an upper cap. Every further prime-product extension gave exactly zero additional gain. At n=10,018 and 10,037 the corresponding capped floors rose from 1.067203n to 1.142392n and from 1.059220n to 1.131481n. Inserting that same cofactor count as an equality gives 0.848938n, 1.239369n and 1.242786n on these three targets (1,000,455, then 10,018 and 10,037). Every exact interval matches the independently computed native square receiver at the original phase. The extension note gives the proofs, physical endpoint tests and four Lean promotion steps. [Large prime gaps](https://arxiv.org/abs/1412.5029)

## Replay and evidence

From the extracted folder run `python3 -B verify_v5.py` with Python 3 and a C++17 compiler supporting 128-bit integers. The verifier checks the manifest and recomputes the finite receipts. Files under transport/ distinguish the target-owner-only calculations from the measured source. Files under anchors/ give the finite census and block proofs. Files under character/ distinguish full exact small conductors from theorem-based large-conductor enclosures. Files under renewal/ give the reservoir and density proofs. The growth and asymptotic statements use the displayed arguments and named source inputs; they have a different status from the executable finite checks.
