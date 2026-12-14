# GAP-L1 and the V12 physical owner clocks

**5UP research ledger · 5 December 2026**

The principal open inequality is a positive lower bound for the prime mass of every sufficiently large square shell. The V12 clock transfer produced a finite Goldbach result and sharper upper bounds on some Legendre waves. A new distributed primorial reset preserves a growing positive drift with subpower coefficient mass. None of these results proves the all-shell bound. The finite checks retain the physical integer endpoints and do not assume equidistribution of primes.

## What the receiver measures

Write \(L=N^2\), \(U=N^2+2N\), \(T=N^\beta\), and \(\Delta\vartheta_N=\vartheta(U)-\vartheta(L)\). For a fixed admissible bank the verified analytic derivation yields
\[
2A_W-S_W(N)/N=\Delta\vartheta_N/N+o(1).
\]
Thus \(\liminf_N\Delta\vartheta_N/N>0\) is **equivalent** to the requested positive slack. It would yield \(\gg N/\log N\) primes per shell. A single prime per shell would contribute only order \(\log N\) to the required prime mass. A finite verification through the eventual threshold would still be needed for the classical all-integer statement. The direct receiver incurs no triprime species debit. No change of fixed admissible bank can change the asymptotic drift-adjusted lower limit.

The explicit error is \(O_\epsilon(\lVert b\rVert_1 N^{(4+7\beta)/12+\epsilon})\) for \(W\le N^{1/500}\). The divisor norm matters when weights change. The derivation applies the dyadic reciprocal-prime estimate of Liu, Wu and Yang at the two original endpoints, controls the floor remainders, and deals separately with proper prime powers. At \(\beta=9/8\), the sharp primorial reset in the brief has a power saving of \(101/12000\) before \(\epsilon\). For arbitrary unbounded rational coefficients the condition on the period alone is insufficient. See medium.md and weight_algebra.md. [Liu, Wu and Yang, Proposition 4.1](https://arxiv.org/pdf/2105.10844)

For a fixed bank, Järviniemi's Theorem 3.2 gives, for every \(\epsilon>0\), some \(\delta_\epsilon>0\) with at most \(O_\epsilon(X^{7/50+\epsilon})\) failures among \(X\le N\le 2X\). Its test intervals are the disjoint lower half-shells \([N^2,N^2+N]\). It gives no obligation for a prescribed exceptional index to succeed. The same transfer works for a schedule with a uniform-in-index \(o(N)\) error. The detailed proof is in exception.md. A complementary result gives one index of slack at least \(0.18-o(1)\) in every block of \(\lceil X^{1/20}/2\rceil\) consecutive indices starting at large integer \(X\). This follows from the prime-count lower bound of Baker, Harman and Pintz. [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11) · [Baker, Harman and Pintz, final inequality](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

## A period-19# block certificate below 1.02

Set \(c=509/500=1.018\). With \(\psi(x)=\sum_{p^a\le x}\log p\) and \(A_{30}\) the canonical drift, the exact price certificate gives
\[
\liminf_{x\to\infty}\frac{\psi(c^2x)-\psi(x)}{A_{30}x}\ \ge\ \frac{8{,}811{,}280}{10^{10}}>0 .
\]
Proper prime powers carry \(o(x)\) mass in this block. Taking \(x=X^2\) therefore yields positive prime mass of order \(X^2\) distributed across the square shells from \(X\) to approximately \(1.018X\). Square endpoints and a final fractional shell change the estimate by \(O(X\log X)\). In fact one shell in each such block attains drift-adjusted slack at least \(1/25\) for all sufficiently large \(X\), for any fixed bank admitting the receiver. The average lower coefficient for \(\Delta\vartheta_n/n\) is at least \(2A_{30}(0.000881128)/(c^2-1)>1/25\), using \(A_{30}>9/10\). The block contains order \(X\) shells. It cannot identify a specified shell. This elementary block calculation uses the balanced factorial and finite rational capacities throughout and requires no prime number theorem as an input.

At \(19\#=9{,}699{,}690\) the 15-dimensional Schur system yields 256 rational coefficients with the first nonzero jump after 1 at 23. All period heights reproduce the exact Jordan-totient variance. The drift lies in \([1.023932581949,1.023932581950]\), and the crest span is \(42146141855851692/7051355130294475\). The ratio proof combines the native crest with capacities from binomial coefficients on the ordered physical quotient axis. It starts with the elementary interval \([1,6/5]\) for the limiting normalized prefix, applies 24 certified refinements, and uses 13,442 atoms at the two final endpoints. At 6,720 quotient slots, the final prior enclosure in units of \(10^{-10}\) is \([10617167730,11089731248]\).

The direct price verifier reconstructed each tightening from the summed Abel inequalities. The final price vector has 151 constant runs and terminal price zero. The positive lower ticks are 8,811,280 at \(c=1.018\). At \(c=1.017\) the strongest lower result from this sweep is −11,913,904 ticks. That sign is a limit of the tested certificate. It says nothing negative about actual prime mass in the block. A 3,360-slot computation gives positive lower ticks at \(c=1.019\); 840 slots give positive lower ticks at \(c=1.022\). The supplied Phase 2 numbers and the 268 original duals were not inputs for this independent calculation. It does not update the stronger net-species block ratio.

## Distributed resets with an honest uniform error

Let \(W=p_k\#\), \(\rho=\varphi(W)/W\), and \(K=\max(1,\lfloor\sqrt{\log k}\rfloor)\). Assign successive head primes to the group with the smallest current product, using a fixed tie break. Write the resulting coprime group products as \(g_1,\ldots,g_K\). Put a jump of 1 on the clear class, \(-\varphi(g_i)/K\) on the exact class \((j,W)=g_i\), and zero on the remaining classes. Möbius inversion gives the rational divisor coefficients explicitly. The drift is the sharp-reset drift divided by \(K\), and grows at least as fast as a constant times \(\sqrt{\log k}\). At all sufficiently large stages every address \(2\le j\le p_k\) still has a zero jump.

Indeed the final group log products differ by at most \(\log p_k\); hence \(W^{1/K}/p_k\le g_i\le p_k W^{1/K}\). The original negative jump has magnitude \(\varphi(W)=W^{1-o(1)}\). The new maximum debit and the sum of the absolute divisor coefficients are both \(W^{o(1)}\). Each bank has the smallest possible period-average absolute jump, \(2\rho\), since any balanced jump positive on the clear class contributes that positive mass twice in absolute value. Applied at the largest primorial \(W\le N^{1/500}\), the construction therefore supports the stated receiver with a power-saving error for **every fixed** \(9/8\le\beta<8/7\). It controls the cost of the reset and preserves head silence. It still needs a bound on how the late primes occupy its positive and negative cells. The proof and all inversion coefficients are in reset.md.

## The V12 transfer at the actual endpoints

Each late marked integer has the unique representation \(n=jq\), with \(q=P^+(n)>T\) its actual GPF and \(j\ge2\). For sufficiently large \(N\), \(q\) is coprime to the period. The summand is \(c_{(n,W)}\log q\), where \(c_g=\sum_{d\mid g}b_d\). This projects an exact physical cell to its jump weight. One can further partition any such cell on LPF, GPF, native species, RSC or prime-cofactor rank without changing the sum. The period-30 experiment needs only the projected coordinate. The finite Goldbach reproduction uses the complete V12 keys.

For every prime \(q>N\), the endpoints imply \(j\le N\). Set \(z=\lfloor\sqrt N\rfloor\). A head-clear cofactor \(j\ge2\) has LPF greater than \(z\) and therefore is prime. The corresponding integer is a genuine P-2 with LPF \(j\) and GPF \(q\). On the head-hit side write \(j=su\) with \(s\) its actual LPF. For prime \(s\nmid W\), \(a_{su}=a_u\). In the canonical bank all negative cells have LPF 2 or 3. Their underlying divisibility masks overlap at multiples of 30; LPF-owned fibers are already disjoint. A positive jump can occur on a head-hit cofactor.

The V12 prime pulse has a pointwise indicator equality on physical inputs from 2 up to the horizon. Multiply it by an enclosure of \(\log q\) to obtain the weighted finite input. For any fixed finite horizon the primality gate can also be expanded into proper-square-onset strike exclusions. A single CRT compatibility test merges specified modular conditions. It does not, on its own, supply a lower count of primes in a short quotient interval. The Pven implication for prime \(\ell\), \(\ell\le k<\ell^2\), follows because a composite \(k\) has a prime factor less than \(\ell\), while a prime \(k\ge\ell\) makes \(\ell\) first. Its reconstructed statement and the head-clear test have distinct ranges.

The quotient geometry differs from the overlapping bounding intervals of the Goldbach cells. Distinct products with the same \(q>T\ge2N\) cannot both lie in a shell of length \(2N\). Even the continuous adjacent windows are separated whenever both are active in this regime, since \(U/(j+1)\le L/j\) for \(j\le N/2\). The last active adjacent pair has \(j+1<U/T\le N/2+1\). Coupling across the prime axis must account for zero-score gaps. At any fixed admissible \(\beta\) the cofactor scale is \(U/T\asymp N^{2-\beta}\), giving order \(N^{2-\beta}/W\) complete index waves when this tends to infinity.

## A sharp criterion for a prefix to improve the bound

For the canonical weights, aggregate plus, zero and minus cells within one ordered block. Let \(C_+,C_0,C_-\) bound their masses, and let \(L_0\le P\le U_0\) bound their total. Include any intervening physical gaps in \(C_0\). For nonnegative divisible masses subject only to these constraints and with a feasible interval, the optimal signed upper bound is exactly
\[
p_*-[L_0-p_*-C_0]_+,\qquad p_*=\min(C_+,U_0).
\]
Increase positive mass up to \(p_*\), use free mass to meet the minimum total, and use negative mass only for the remaining deficit. This produces the maximizing feasible assignment. The same argument works with integer capacities and total bounds for integer counts. In particular, if \(U_0\ge C_+\) and \(L_0\le C_++C_0\), the independent upper bound \(C_+\) is attained in this relaxation. No price can improve it. This applies to log-mass capacities with constant signs. The numerical checker uses integer prime counts and per-cell signed logarithmic endpoint enclosures, where the general sorted-price version is required.

For ordered cells with mass \(m_i\), capacity \(C_i\), prefix \(P_i\in[L_i,U_i]\), score \(v_i\), and terminal price \(p_n=0\), the upper certificate is
\[
\sum_i v_i m_i\le \sum_i (v_i-p_i)_+C_i+
\sum_i\max\{(p_i-p_{i+1})L_i,(p_i-p_{i+1})U_i\}.
\]
Indeed \(\sum_i p_i m_i=\sum_i(p_i-p_{i+1})P_i\). Aggregating cells first is valid only when the aggregate capacities and prefixes enclose their true occupied mass. This certificate works for finite Goldbach incidence counts and for the discretely weighted prime windows. Its proof is algebraic. Its strength is entirely determined by the occupancy information supplied to it.

In nine predetermined quotient waves with two per-cell sieve cutoffs, the arithmetic prefix bound improved 6 of 18 contiguous-span upper bounds. Restricting the arithmetic supplier to the union of each group of five windows improved 12 of 18. These are paired configurations, not 18 independent samples. The supplier counts wheel survivors and subtracts remaining proper prime strikes with a union bound for a lower enclosure. It does not require prime counts in the target windows. A separate exact aggregate prime-count calculation measures the best result possible with those constraints. All scores in the following examples are in units of \(\log(2)/256\).

| \(N\) | Cofactor window | Cell sieve cutoff | Independent upper | Arithmetic five-window upper | Actual wave interval |
|---:|---:|---:|---:|---:|---:|
| 4,096 | 1,411–1,440 | 47 | 17,306 | 1 | [−6,926, −6,920] |
| 10,000 | 31–60 | 47 | 2,824,725 | 2,824,725 | [−74,813, −74,312] |

In the second example even exact five-window totals yield the same upper bound. The event demonstrates how much information aggregation can discard despite the actual wave being negative. Another complete wave, \(N=1024\), \(j=391,\ldots,420\), has a strictly positive score in \([11605,11615]\) ticks. An all-wave nonpositivity lemma in this unrestricted form is false.

## A finite V13 Goldbach incidence result

At \(M=2{,}097{,}153\), \(\ell=1451\), all admissible prime cofactors lie in a window containing 189 primes. The 366 pre-prime physical cells have keys consisting of lower LPF, lower GPF and both native RSC records. Reconstruct their catalog and their reciprocal clips before filtering on cofactor primality. Use the forced singleton branch equation when applicable, followed by the necessary reflected divisibilities \(p\mid 2M-\ell k\) and \(g\mid 2M-\ell k\) from the lower LPF and GPF. Candidate sets use the labels and clips. Their intersection with the prime-cofactor register can be compared after construction with the archived occupied-address digest.

| Constraints | Singleton-branch addresses | Higher non-pure addresses | Shared between branches | Union |
|---|---:|---:|---:|---:|
| Clips and forced singleton identity | 81 | 189 | 81 | 189 |
| Add LPF divisibility | 81 | 117 | 46 | 152 |
| Add both LPF and GPF divisibility | 81 | 71 | 0 | 152 |

The final union matches the archived prime-address digest. This recovers all 37 excess slots and identifies the exact branch decomposition on this row. In a second calculation, shared block prefix prices derived from explicit prime counts give 183, 171 and 154 at widths 30, 12 and 4 under the small cofactor wheel, and 152 at width 2. Width 2 exposes essentially individual odd candidates. Its exactness depends on having fine prime-count information. The native two-clock result and the price computation have different inputs. A bound for all higher-rank cells still needs a theorem controlling the candidate union uniformly as the midpoint and owner vary. No live kernel edit or V13 compilation was made.

Applying exactly the same necessary LPF/GPF clocks to all twelve frozen rows reduces a summed shared ceiling of 7,602 to 4,873 against 4,760 selected addresses. Six rows are exact; the largest row excess is 37. An additional remaining-factor envelope reduces the sum only to 4,869. Every extra prime address in the two-clock calculation reflects to a multiple of 3. Restoring the pre-existing native constraint \(\gcd(2M-\ell k,6)=1\) to each candidate edge recovers all twelve actual sets and their archived hashes. This particular refinement was prompted by the six failures and tested on the same twelve rows.

There is a paper explanation independent of those counts. A candidate key witnesses \(p\mid x\) with \(p^h\le x\), \(h\ge2\), \(5\le p<q_0\), where \(q_0\) is the native lower-owner cutoff. Thus \(x\) is composite and its true least prime factor is below \(q_0\). Clearing 2 and 3 places that least factor at or above 5. These are the lower selection predicates on the physical row. Every truly selected address supplies its own true nonempty key in the reverse direction. The resulting union equality uses the admissible pre-prime key catalog and prime cofactor coordinates. It does not determine cheaply how many addresses occur, nor guarantee key-by-key exact recovery. See goldbach.md for the full twelve-row table.

## Period-30 weights fitted to physical prime placements

For each \(g\mid30\), let \(U_g\) be the log-GPF mass on late composites with \((n,30)=g\). Write \(c_g=-\varphi(g)\lambda_g\) for \(g>1\), with \(c_1=1\). Under nonpositive jumps on the hit states, balance is exactly \(\lambda_g\ge0,\ \sum\lambda_g=1\). The canonical bank assigns \((1/2,1/4,1/8,1/8)\) to \(g=(6,10,15,30)\). The objective is the actual signed sum \(S=\sum\lambda_g(U_1-\varphi(g)U_g)\). Requiring the same drift adds three rational equations fixing the mass of subsets containing each of 2, 3 and 5. Rational independence of the logarithms of distinct primes justifies this equivalence. The resulting feasible polytope has six vertices.

We minimized the largest \(S(N)/N\) over \(64\le N\le1023\) in this polytope. The optimum lies in \([0.257434490,0.257434491]\). A rational feasible bank supplies the upper bound. A rational convex combination of the shell objectives at \(136,207,306\) supplies the lower bound at all six vertices. The implementation uses a floating optimizer to propose the two strategies. The proof checker verifies both bounds using rational arithmetic and integer enclosures of every logarithm. Testing on the disjoint range \(1024\le N\le2048\) gave the following enclosures on the maxima.

| Bank at the canonical drift | Fit range maximum | Held-out maximum |
|---|---:|---:|
| Canonical | [0.328567039, 0.328567040] | [0.211700506, 0.211700507] |
| Minimum jump second moment | [0.318282166, 0.318282167] | [0.169050114, 0.169050115] |
| Finite physical minimax | [0.257434490, 0.257434491] | [0.151418610, 0.151418611] |

The finite minimax bank raises the score on some shells. At \(N=4000\) it changes a negative canonical sum to a positive one. Its fitted inequality places no constraint on untested indices.

For the second-moment bank, in divisor order \((1,2,3,5,6,10,15,30)\), use numerators \((20,-21,-21,-20,5,5,5,-5)\) over 20. The uniform jump second moment falls from \(8/15\) to \(77/150\) and the crest range expands from 1 to \(8/5\). To see optimality, with uniform residue \(Z\) the fixed rational drift fixes all three moments \(\mathbb E[c(Z)1_{p\mid Z}]\), where centering fixes \(\mathbb E[c(Z)]\). A feasible variation is zero on the head-clear class. On every other class the proposed optimum equals \(3/4-(4/5)1_{2\mid Z}-(4/5)1_{3\mid Z}-(3/4)1_{5\mid Z}\). It is orthogonal to every feasible variation, giving uniqueness by the quadratic norm identity. This norm measures jumps. The Jordan-totient diagonalization in the brief measures crest variance.

At the five supplied anchors the canonical ratios reproduce to the reported precision, allowing for truncation versus rounding. In the consecutive scan \(64\le N\le2048\), 190 of 1,985 canonical sums were strictly positive. For instance \(S_{30}(1026)/1026\in[0.012482323,0.012482324]\); both the cofactor-first quotient windows and the GPF-first physical shell give the same marks. Direct comparison of positive and negative prime products certifies its sign independently. The three higher supplied anchors and the additional \(N=250000\) are outside the fitting interval. The report of negative values on the Director's selected shells remains accurate.

## Proof sequence after the finite checks

1. Formalize the transport of a weighted finite sum through the pointwise prime-pulse equality on the exact clipped quotient window. Preserve the first LPF owner, actual GPF, P-2 split and any finer Exact Species/RSC key used upstream.
2. Formalize the signed rational prefix certificate over ordered disjoint atoms, including optional zero-weight gaps. Add an integer fixed-point log enclosure as a separate interface when prime counts carry logarithmic weights. The rational checker can be used on the Goldbach count specialization without logarithms.
3. For Goldbach, prove the necessary LPF and GPF clock edges for every native cell and the inclusion of the true obstruction into the candidate-address union. The finite result above supplies a regression row. An all-row bound must pay for admissible key catalogs and for the union of the higher-rank candidates.
4. For Legendre, supply upper and lower prime-mass bounds on groups of disconnected quotient windows using the exact proper-onset masks, with total error charged over every wave and both incomplete ends. The one-block criterion gives a direct test of whether the proposed inputs can possibly yield a gain. The unresolved quantitative target is a total signed discrepancy below \((2-\eta)N\) for some fixed \(\eta>0\), on every sufficiently large shell. The deterministic exact-window reference is \(2N(A_W-1)+O(\lVert b\rVert_1N^{\beta-1})\).
5. A different route could prove that one bad shell forces many distinct low-prime half-shells at comparable scales. For any fixed \(\epsilon>0\), replication by at least \(X^{7/50+2\epsilon}\) would contradict the exceptional-set bound for large \(X\). Such a promotion must preserve the low prime mass and distinct square-shell starts. A modular or radius shift alone proves neither property.

All new analytical statements in this package are mathematical derivations or deductions from explicitly cited results. The numerical statements above have finite integer/rational certificates. The V12 formal declarations and their archived verification logs are a separate level of evidence. No uniform GAP-L1, GAP-G1, GAP-R2, or all-scale FTDM closure is claimed.
