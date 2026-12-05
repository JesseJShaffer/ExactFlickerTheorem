# Single-shell occupancy with common strike phases

**Result.** On the requested wave \(N=10{,}000,\ j=31,\ldots,60\), the shared-phase and proper-owner constraints clear the old independent ceiling. For the canonical bank, the signed upper bound is strictly negative already at intersection order two on the positive side and order one on the negative side. The signed result changes with the bank. Uniform discrepancy on all sufficiently large shells is open.

## A simultaneous constraint on disconnected windows

Use the integer windows \([A_j,B_j]\) of the mission with the original strict lower cutoff. In the canonical bank, positive addresses have \(\gcd(j,30)=1\). A position is the integer pair \((j,q)\). First strike all Proper Pven clocks through 47, each with its own \(p^2\) onset. For a subsequent prime \(p\) and positive cell \(j\), let \(h_{jp}(r)\) be the total of the positive cell's upper log weight at eligible positions \(q\ge p^2\), \(q\equiv r\pmod p\), after the actual earlier clocks have struck. Then the following three lower debits are ordered:
\[
 \sum_j\min_r h_{jp}(r)\ \le\ \min_r\sum_j h_{jp}(r)
 \ \le\ \sum_j h_{jp}(0).
\]
The middle bound allows an unknown phase but requires that phase to be common to every disconnected window. The rightmost is the original physical phase. Summing valid debits over successive prime owners is safe since the evaluated zero-phase sets are disjoint at their first strike. We use exact signed-cell weights, integer downward and upward bounds on \(256\log_2 q\), and actual indexed quotient intervals. Period-30 ownership is retained; general banks use their own exact gcd classes. At primes outside the period, cofactor shear preserves the weight since \((su,W)=(u,W)\). The six-shell verifier tests this identity on each actual cofactor and records contributions split by first-owner clearance and signed gcd class.

| Step | Canonical signed upper in units of \(\log 2/256\) |
|---|---:|
| Original 47-head caps | 2,824,725 |
| Independent minimum phases, prime stages 53 through 97 | 2,819,189 |
| Common minimum phase across the positive windows | 2,684,020 |
| Original phase at each stage | 2,418,168 |
| Two residual proper strikes on the positive side, one on the negative side, by inclusion–exclusion | −47,109 |
| Upper through order four, lower through order three | −74,283 |
| Actual score, independently enclosed | [−74,813, −74,312] |

Thus the shared-phase improvement over independently minimized phases is exactly 135,169 ticks. The true-phase and residual-intersection data supply additional information. The pronic split brings the second/first-order upper down another 22 ticks, to −47,131. On the same wave the fixed two-group 210 reset has a positive score in [556,409, 556,747] ticks. The first genuine two-group asymptotic stage has zero jump at all 30 tested cofactor indices. The sign of one canonically weighted wave is not a transfer theorem for other banks.

## The signed first-owner remainder

For an upper-prime candidate \(q\) surviving the 97-head, let \(h(q)\) count distinct eligible prime divisors \(p>97\) with \(p^2\le q\). Primality is exactly \(h=0\) on these late windows. Each moment \(\sum_q \binom{h(q)}{v}\) counts \(v\)-way simultaneous strikes. For any choice of distinct primes their intersection uses one lcm and the largest proper-square onset, with both physical endpoints retained. For \(h>0\), the alternating polynomial truncated at order \(b\) equals \((-1)^b\binom{h-1}{b}\); for \(h=0\) it equals one. Even truncations give upper counts, odd truncations lower counts. With signed jumps one uses the appropriate orientation before adding across cells. This gives a specific residual obligation on higher-rank *proper* incidences and keeps the finite prime checks independent of the bound's proof. For example, the order-two positive excess is supported on at least three distinct residual strikes, and the order-three negative shortfall on at least four. The endpoint enclosure replaces a within-cell log weight by its top or bottom according to the sign.

There is also an exact version requiring only small-prime inputs. Let \(R=\lfloor B_j^{1/3}\rfloor\), let \(a=\pi(R)\), and let \(\Phi(n,a)\) count integers in \([1,n]\) relatively prime to the first \(a\) primes. When \(A_j>R\), the count of primes in a nonempty window is
\[
 K_j=\Phi(B_j,a)-\Phi(A_j-1,a)-
 \sum_{R<p\le\sqrt{B_j}}
 \left[\Phi(\lfloor B_j/p\rfloor,a)
      -\Phi(\lfloor(\max(A_j,p^2)-1)/p\rfloor,a)\right].
\]
A composite above the head is exactly a semiprime, including a square, and only its true LPF passes the proper-square onset. The displayed subtraction is consequently disjoint. The checker computes \(\Phi\) by its divisor floor recurrence. For the wall example it reproduces all 30 counts and the upper score of −74,283 using only a basis of primes at most 1,796. Its inputs exclude the target prime coordinates.

This is also a uniform arithmetic replacement for the remaining discrepancy test. In a sufficiently large shell, \(T>\sqrt U\); every marked physical composite has a unique late GPF, so \(\sum_j K_j\le2N\). On every nonempty interval the ratio between the log endpoint arguments is at most \(U/L=1+2/N\). Writing \(C=\max_j |a_j|\), therefore,
\[
\left|D(N)-\sum_{j\ge2} a_j\left(K_j\log(U/j)-|J_j|\right)\right|
\le 2NC\log(1+2/N)\le4C.
\]
Here empty intervals have count and length zero. For the distributed schedule \(C=N^{o(1)}\). The two-sided prime locations inside these cells have thus been replaced by exact smaller-prime floor counts at a total cost \(o(N)\). Bounding the resulting signed floor expression strictly below \((2-\eta)N\) uniformly is still required. The finite computation benefits from retaining exact prime multiplicities; this identity by itself gives no uniform lower prime supply.

## Six finite shells and the actual primorial schedule

For all six requested values, \(N<2^{500}\). The largest admissible primorial at most \(N^{1/500}\) is the empty product. The genuine nontrivial growing schedule has no instance here. The experiment therefore freezes and explicitly labels three reset comparisons. The sharp \(W=30,K=1\) bank is exactly the one-group rule. The \(W=210,K=2\) bank is an early two-group stress test, with \(g_i=10,21\), hence debits \(-2,-6\) on those exact gcd classes. The first actual two-group stage in the prescribed \(K=\lfloor\sqrt{\log k}\rfloor\) rule occurs at \(k=55\), largest head prime 257. We also freeze that exact bank. Its group products are larger than every tested cofactor so its reset classes are unsampled at these scales. Outcomes for it mostly measure head silence.

The table entries are the directed **upper endpoints** for \(D/N\), in millionths. The full receipt includes lower endpoints, signed masses, geometric sums, both pronic halves, complete-wave totals and end-wave totals, and every excitation class used. The four-clock column is a certificate from proper incidence moments and log endpoints for the two-group 210 bank.

| \(N\) | Canonical 30 | Minimum-jump 30 | Sharp 30 | Two-group 210 | Frozen 257# | Two-group 210 four-clock upper |
|---:|---:|---:|---:|---:|---:|---:|
| 1000 | -103495 | -75754 | 60154 | -176962 | 46848 | -176765 |
| 4000 | 151125 | 153677 | 179581 | 202530 | 12201 | 202582 |
| 14400 | -44037 | -33491 | 52355 | -100225 | 9844 | -100210 |
| 48925 | 30114 | 29062 | 29954 | 32087 | 7287 | 32092 |
| 100000 | 8844 | 11277 | 28784 | 37563 | 3284 | 38809 |
| 250000 | -6347 | -5225 | 4782 | -214 | 3208 | 10777 |

At 250,000 the first/two-strike canonical discrepancy upper is 2.462085 per index, so it fails even the slack-zero test. The third/fourth-order upper is 0.007942 and the actual discrepancy is in [−0.006349, −0.006347]. A finite higher-rank correction can decide a shell on which the cheaper bound fails. No all-scale estimate for the higher intersection sums was assumed.

## Pronic transfer and replication

Each half has physical length \(N\), with \(P=N(N+1)\). The inclusive choice for the occupied midpoint does not affect late prime marks here, since every prime factor of \(P\) is at most \(N+1<T\). Each of the half-shells may have a different signed discrepancy. At \(N=100000\) the canonical lower half contributes at least 0.011720 times the full index; the upper contributes at most −0.002878 times the full index. The equality \((N-d)(N+1+d)=P-d(d+1)\) gives even products in that parametrized family. Ordinary symmetric prime pairs about the pronic midpoint do exist: at \(N=4\) they include 17 and 23 about 20. Similarly 55 and 57 about 56 are both odd semiprimes. An argument excluding those entire symmetric classes would drop physical slots.

A consequence of Järviniemi's disjoint-interval theorem applies to **both** pronic halves at once. For every fixed \(\epsilon>0\) there exists \(b_\epsilon>0\) such that, with at most \(O_\epsilon(X^{7/50+\epsilon})\) exceptions among \(X\le N\le2X\), each half contains at least \(b_\epsilon N\) log-prime mass. Apply Theorem 3.2 with \(c=1/2\) separately to the disjoint families starting at \(m=N^2\) and \(m=P\). The integer points in \((P,P+\sqrt P]\) are exactly \((P,P+N]\). Each family is pairwise disjoint and its starting points fit in a bounded number of physical dyadic bands at scale \(X^2\). Pay the union of the two exceptional sets and use \(\log p\ge\log x\) in each physical band starting at \(x\). This proves simultaneous typical supply; splitting once creates two tests per shell and supplies no exponent improvement or certified bad-shell replication. [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11)

## Replay

Run `python benchmark.py`, then `python common_phase.py` and `python cube_windows.py`. The first command uses a temporary C++17 executable. The compiler's square-root seed is corrected by integer comparisons. The physical j-first prime-mark address sets are checked against independent m-first GPF factorizations. The exact cutoff uses an eighth root and directed integer ticks. Every sign or bound uses integer enclosures. For the six-shell log check, reduction to a 1/1024 mantissa bin uses a truncated atanh series at its endpoint with an explicit geometric tail, followed by \(t-t^2/2\le\log(1+t)\le t\). The wall test uses exact bit lengths of 256th powers. Scripts use standard exploratory arithmetic.
