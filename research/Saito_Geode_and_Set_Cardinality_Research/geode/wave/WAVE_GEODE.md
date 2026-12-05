# Two face layers and the square branch on signed prime waves

The paper’s subdigon series \(S\) solves \(S=1+\sum_{k\ge2}t_kS^k\). Its Theorem 12 proves \(S-1=(\sum_k t_k)G\). The product has a meaning as a formal series even where a particular specialization of the linear factor vanishes. In the binary restriction \(t_2=y,\ t_{k>2}=0\), one has \(S(y)=\sum_{d\ge0}C_dy^d\) and \(G(y)=S(y)^2=\sum_{d\ge0}C_{d+1}y^d\) with \(C_d=\binom{2d}{d}/(d+1)\). [Wildberger and Rubine, Theorems 6 and 12](https://doi.org/10.1080/00029890.2025.2460966) · [Author-hosted article](https://compasstech.com.au/gxwcatalan/hcgeode.pdf)

The following application to proper prime strikes and the square-debit estimate are derivations for 5UP. Their arithmetic comes from physical lower owners, the reciprocal interval, and the Exact Species ranks.

## Specialization on a physical quotient cell

For an integer interval \(I=[A,B]\) with \(A\ge2\), let \(C\) be the set surviving all proper head strikes through \(z\): \(p\mid q,\ p^2\le q,\ p\le z\). Each prime seed in the interval survives. At \(q\in C\), let \(h(q)\) count distinct residual proper prime clocks \(p>z\) with \(p\mid q,\ p^2\le q\). Then \(h(q)=0\) if and only if \(q\) is prime. Define \(M_s=\sum_{q\in C}\binom{h(q)}s\). These count intersections of different residual clocks at the *same physical address*. A composite still has exactly one LPF first owner. Higher clock moments record overlapping divisibilities before disjoint first-owner allocation. In particular \(M_0=|C|\).

The value \(t_2=f h(q)\) in the pointwise function ring on \(C\) is a valid formal substitution because it has positive degree in \(f\). Apply the finite linear sum \(\sum_{q\in C}\) after the substitution. The integrated Geode layers are
\[
  G_d=C_{d+1}\sum_{q\in C}h(q)^d,\qquad
  G_1=2M_1,\qquad G_2=5(M_1+2M_2).
\]
A finite specialization to one variable therefore encodes every required degree-two incidence statistic. Summing over the carrier before multiplying would replace diagonal intersections by products of independent marginal counts.

## Pointwise Exact Species lemma

Let \(u\) be the least prime above the head. Assume \(B<u^4\), which holds for every \(B\) with \(z=\lfloor B^{1/4}\rfloor\). Any surviving composite is \(u\)-rough, since its LPF would have been a proper head strike otherwise. There are at most three prime factors counted with multiplicity. In a triprime \(abc\) with \(u\le a\le b\le c\), one has \(c\le B/u^2<u^2\le ab\), so every distinct prime factor is a proper clock. Hence the following list is exhaustive.

| Physical species | Distinct proper residual hits \(h\) |
|---|---:|
| Prime (including a head seed) | 0 |
| P-2 with two distinct factors, any prime square, or a prime cube | 1 |
| Repeated triprime \(p^2r,\ p\ne r\) | 2 |
| Squarefree triprime | 3 |

Write \(Q_{\rm sq}=\#\{q\in C:q=p^2r,\ p,r>z\text{ distinct primes}\}\). The pointwise equality
\[
  3\,\mathbf1_{\mathrm{prime}}(q)
     =(h(q)-1)(h(q)-3)+\mathbf1_{\{q=p^2r,\ p\ne r\}}
\]
holds by the table. Summing gives three equivalent exact forms for \(K=\#\{q\in I:\ q\text{ prime}\}\):
\[
  K=M_0-M_1+\frac{2M_2+Q_{\rm sq}}{3},
  \qquad 15K=15M_0-10G_1+G_2+5Q_{\rm sq},
  \qquad M_3=(M_2-Q_{\rm sq})/3 .
\]
The square term can be evaluated by a disjoint sum over the repeated owner \(p>z\). For each \(p\le\sqrt{B/u}\), count head-clear integers \(r\) in
\[
  [\max(u,\lceil A/p^2\rceil),\,\lfloor B/p^2\rfloor]
\]
and subtract the diagonal \(r=p\) when present. Every such head-clear \(r\) is prime, by the strict bound \(r<u^2\). Pair strikes for distinct \(p<r\) use the interval for \(s=q/(pr)\) with lower endpoint \(\max(u,\lceil A/(pr)\rceil,\lceil r/p\rceil)\) and upper endpoint \(\lfloor B/(pr)\rfloor\). Each term is an exact rough interval count. The extra bound \(r\le B/(pu)\) reduces the owner pairs to be visited.

The two integrated Geode layers alone lose the distinction needed for *exact* recovery. With head \(z=3\), the contiguous intervals \([239,325]\) and \([329,415]\), both width 87 in the integer count convention, have identical \((M_0,M_1,M_2)=(30,18,3)\) and \((G_1,G_2)=(36,120)\). Their repeated-triprime counts are 3 and 0, and their prime counts are 15 and 14, respectively.

## The signed test wave

At the canonical \(N=10{,}000,\ j=31,\ldots,60\) wave using the historical head through 97, the full rank histogram is \((960,734,0,7)\). Its binomial moments are \((1701,755,21,7)\), and \((G_1,G_2)=(1510,3985)\). These unweighted totals recover the 960 prime marks. The signed test retains each cell's actual bank weight and log endpoints.

| Available input on each cell | Upper signed contribution in units of \(\log(2)/256\) |
|---|---:|
| Positive side through pairs, negative side through singles (v2) | −47,109 |
| First two moments and the bound \(h\le3\), retaining exact integer histogram constraints | **−68,813** |
| First two moments and the repeated-triprime count | **−74,283** |

For the middle row put \(D=M_0-M_1+M_2\). Then \(K=D-M_3\) and nonnegative integer histogram bins give
\[
 \max(0,\lceil(2M_2-M_1)/3\rceil)\le M_3
 \le\min(\lfloor M_2/3\rfloor,D).
\]
Every integer in the interval gives a nonnegative integer histogram for ranks 0 through 3. This is a sharp bound from those summaries; further arithmetic constraints may rule out a particular histogram. It already determines 23 of the 30 original full cells exactly. The square-tagged formula recovers the prior fourth/third-order signed upper on all cells and needs only pair intersections and square axes. At the historical head the repeated-triprime count is zero throughout this particular wave. Re-evaluating each cell at its own fourth-root head reproduces every prime count.

The common-phase minimization for a prime \(p\) still needs compatible phase labels across cells. If two indexed residue histograms are \((1,0),(0,1)\), the minimum of the pooled histogram is 1. Taking \((1,0),(1,0)\) keeps the per-cell totals and minima and changes the pooled minimum to 0. Thus dropping phases before the cross-cell alignment can discard the precise saving that the hard-wave test exploited. The moment reduction above removes residual-owner labels *after* actual intersections and preserves the earlier common-phase test.

## Uniformly discharging the square term at shell scale

Let \(L=N^2,\ U=N^2+2N\), \(N^\beta<q\), \(L<jq\le U\), and for each \(j\ge2\) use \(B_j=\lfloor U/j\rfloor,\ z_j=\lfloor B_j^{1/4}\rfloor\). For an occurrence \(q=p^2r\) on the repeated-triprime axis, both \(p,r>B_j^{1/4}\ge q^{1/4}>N^{\beta/4}\). Let \(m=jq\in(L,U]\).

Split the repeated owner at \(P=N^{2/3}\). For \(N^{\beta/4}<p\le P\), the number of possible \(m\) divisible by \(p^2\) is at most \(2N/p^2+1\) per owner. Summing even over all integers in that owner range costs \(O(N^{1-\beta/4}+P)\). For \(p>P\), write \(m=p^2t\), so \(t\le U/P^2=O(N^{2/3})\). At fixed \(t\), the interval \(N/\sqrt t<p\le\sqrt U/\sqrt t\) has length less than one. Hence this upper range gives \(O(N^{2/3})\) possible pairs \((m,p)\). For each pair the distinct prime choices \(r\mid m\) above \(N^{\beta/4}\) are bounded by \(\log U/((\beta/4)\log N)=O_\beta(1)\); each fixes \(j=m/(p^2r)\). Thus
\[
 \sum_{j\ge2}Q_{{\rm sq},j}
     \ll_\beta N^{1-\beta/4}+N^{2/3}.
\]
No prime distribution theorem enters. In the project range \(9/8\le\beta<8/7\), the first power dominates. With the project’s \(\max_j|a_j|=N^{o(1)}\) and \(\log(U/j)=O(\log N)\), the weighted square correction is at most \(N^{1-\beta/4+o(1)}\), in particular \(N^{23/32+o(1)}\) throughout the stated range.

The earlier physical endpoint argument gives an absolute error at most \(4\max|a_j|\) on replacing the logarithm at a prime mark by \(\log(U/j)\): the unique late GPF gives at most \(2N\) marks, and the log variation per cell is at most \(\log(1+2/N)\). Consequently the original discrepancy has the **all-scale second-order reduction**
\[
 D(N)=\sum_{j\ge2}a_j
   \left[\left(M_{0,j}-M_{1,j}+\frac23 M_{2,j}\right)
             \log(U/j)-|J_j|\right]
   + O_\beta\!\left(N^{1-\beta/4+o(1)}\right).
\]
The counts are zero on empty integer cells; \(|J_j|\) keeps the original real geometric length. The proof requires each actual fourth-root head, the strict late cutoff, the physical interval on \(m\), and the stated subpower coefficient bound. The remaining strict upper bound on the signed combination of \(M_0,M_1,M_2\) is open. The proof eliminates the higher-order incidence input uniformly; it gives no automatic cancellation between positive and negative cofactor classes.

| \(N\) | Exact repeated-triprime marks across all \(j\) at the adaptive head |
|---:|---:|
| 1,000 | 34 |
| 4,000 | 104 |
| 10,000 | 178 |
| 14,400 | 211 |
| 48,925 | 497 |
| 100,000 | 758 |
| 250,000 | 1,391 |

The full-shell numbers use \(\beta=9/8\). Each per-\(j\) correction was recovered twice, first by physical square multiples \(m=p^2t\), then by the quotient-first head-clear interval on the residual prime. The guaranteed asymptotic saving follows from the counting proof above.

## Replay

The file `quartic_geode.py` computes the two-moment-and-square formula directly with the set-cardinality counter. It makes no third- or fourth-order intersection queries. The other script compares it with independent higher moments, a cube-root prime rank, two physical counterexample windows, and 145 small direct interval oracles. A separate full-shell comparison checks the repeated-triprime counts.

~~~sh
python3 -B geode_wave.py --sets PATH_TO_SET_AUDIT/shell --output wave_receipt.json
python3 -B square_aggregate.py --sets PATH_TO_SET_AUDIT/shell --output square_aggregate.json
~~~

These are mathematical derivations and finite reproducible checks; no Lean replay was performed.
