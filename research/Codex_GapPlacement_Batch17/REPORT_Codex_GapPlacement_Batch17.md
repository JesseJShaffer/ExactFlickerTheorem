# GapPlacement Batch 17

**The ordinary Epstein gate excludes real zeros on \([1/2,1)\) for all 30 distinct negative fundamental discriminants in the requested set.** This covers all 27 tight Batch 15 cases and all five named conductors, with two overlaps. At \(D=462{,}883\) the first odd tower test genuinely fails. The next admissible odd order, together with the two required boundary values, closes that individual case. A separate character-sum integral also certifies positivity there. The calculations instantiate hypotheses of an existing Lean theorem at research-certificate level. No new Lean proof term was built. [Gate source](../../RiemannHypothesis/Research/CompletePrimeExIteratedTowerAndCollarEngine.lean#L559) · [Certificates](t3.json)

**The collar has an all-order continuation.** At each of these conductors the signed half-line ratio \(C_k/I_{\rm PX,k}\) is strictly negative for every \(k\ge4\) and every \(1/2<\sigma<1\), with \(I_{\rm PX,k}>0\). The quantitative start is conductor-dependent in the general theorem. The tower recurrence makes the total normalized PrimeEX debit decrease at each step. A single certified order below the sign threshold therefore covers every higher order. The ratio's magnitude approaches \(1-\zeta(2)/\zeta(2\sigma)\) at fixed interior \(\sigma\). At low orders the denominator itself can cross zero. [Derivation and scope](ARITHMETIC_IDENTITIES_Batch17.md) · [Tower implementation](tower17.py)

## T3 · Stage 10

### Ordinary real-zero gate and two-sided transport

| \(D\) | \(h(-D)\) | Ordinary \(k\), optimized majorant / first certified positive grid order | PrimeEX \(k\), same two tests | First successful gate \(K\) |
|---:|---:|---:|---:|---:|
| 163 | 1 | 2 / 0 | 3 / 1 | 0 |
| 10,343 | 43 | 3 / 0 | 3 / 1 | 0 |
| 77,683 | 22 | 5 / 1 | 6 / 2 | 0 |
| 85,507 | 22 | 5 / 1 | 6 / 2 | 0 |
| 462,883 | 46 | 6 / 2 | 7 / 2 | 1 |

The grid test encloses the entire continuum, including its infinite tail. The optimized majorant minimizes over every \(\delta>1/2\) and gives a sufficient depth for arbitrary eligible conductors. The real-zero gate uses order \(2K+1\) and separately requires endpoint values at the even orders. Twenty-nine conductors pass at \(K=0\). For \(462{,}883\), the endpoint enclosures are \(M_{o,0}(1)\in[0.534524691,0.838654061]\), \(M_{o,1}(1)\in[-2.181706953,-0.754748127]\), and \(M_{o,2}(1)\ge71.344534623\). The normalized uniform margin at \(k=3\) is at least \(0.483310435\). All 30 class numbers were checked anew by integer character sums. The \(n=1\) guard independently certifies 28 low-order dips across the cases. [All conductor comparisons](batch17_summary.csv)

The Abel integral gives independent lower bounds for \(L(s,\chi)/s\) throughout the **closed** interval \([1/2,1]\): \(0.121447353\) at \(D=163\) and \(0.040054459\) at \(D=462{,}883\). It uses signed period means, bounded centered primitives and interpolation with a second-derivative bound. It does not use Epstein coefficients or a numerical sampling assumption. [Abel certificate method](abel17.py)

At \(D=462{,}883,\ k=0\), the normalized PrimeEX integral lies in \([-0.031379490,-0.020188391]\) at \(\sigma=5/8\) and \([0.098025048,0.108484871]\) at \(3/4\). The ordinary normalized integral stays above \(0.047709140\) throughout the intervening cells. Continuity gives a genuine singularity of the ratio. Across all 30 conductors the continuum partition has 259 denominator-uncertain cells at \(k=0\) and none at \(k=1,\ldots,8\). Uncertain cells are recorded explicitly. The first whole-strip sign certificates occur at \(k=1,2,3,4\) for respectively \(1,1,4,24\) conductors. For arbitrary \(D\), the optimized bound also implies eventual sign stability, with the threshold depending on \(D\) and \(L_1\).

The theta involution has an additive exponential term. Even-reflecting the ordinary and PrimeEX profiles separately gives a certified full-line transform defect between \(0.812376128\) and \(0.899778631\) at \(D=163,\sigma=3/4,k=0\). Defining a transported negative half gives an integrable pair, but an identification with the analytic completion is still needed for that route. The ordinary gate above bypasses this identification for the named conductors. General real-zero elimination would still require the ordinary boundary inequalities for every required character. GRH also concerns nonreal zeros. [Reflection and class-sum checks](theta17.py)

### Certified compact Weil spans

The experiment covered zeta, \(\chi_{-4},\chi_{12}\), and all 30 negative-discriminant characters. Three compact generators, two dilations and two translate spacings produce 396 two-dimensional tests per horizon. The quarter-width control was added after the unit-width zeta tests remained unresolved. Every generator is filtered to eliminate both poles. The prime side covers all 595,877 prime powers through the largest physical support.

| lcm horizon \(H\) | Certified positive | Undecided | Certified negative direction |
|---:|---:|---:|---:|
| 27,720 | 387 | 9 | 0 |
| 360,360 | 384 | 12 | 0 |
| 720,720 | 387 | 9 | 0 |
| 12,252,240 | 387 | 9 | 0 |
| **All tests** | **1,545** | **39** | **0** |

At the final horizon every omitted prime tail is exactly zero. The nine unresolved cases there reflect numerical enclosure width. For the quarter-width zeta tent with spacing \(1/8\), the full smallest eigenvalue lies in \([0.131514521,0.607824768]\). For the unit-width tent at spacing \(13\) and \(H=360{,}360\), the prefix smallest eigenvalue is below \(-155.24\) while the certified tail norm bound exceeds \(155.78\). This explains why an apparent negative direction on a truncated form fails the full test.

The even-square-only prefixes have 24 certified negative smallest eigenvalues. The bare \(k\)-free prefixes have 27 at \(k=2\) and 12 at \(k=3\). Recombination restores each arithmetic entry before eigenvalue testing. These are diagnostics of finite spans and supplied cutoffs. A universal Weil positivity result would require every admissible test function. [Intervals and independent phase channels](compact17.py) · [Explicit-formula normalization](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/DirichletZeros_DFandSJM_240arxiv.pdf)

## T1 · Legendre terminal strips

| Shell index \(S\) | \(g\) at width 60,060 | First width reaching target | Rounded width | \(g\) and independently certified support floor |
|---:|---:|---:|---:|---:|
| \(10^7\) | 76 | 909 | 1,050 | 1 |
| \(10^8\) | 12 | 18,255 | 18,270 | 2 |
| \(10^9\) | 5 | 27,483 | 27,510 | 3 |
| \(10^{10}\) | 1 | 231,969 | 232,050 | 4 |
| \(10^{11}\) | 0 | 641,963 | 641,970 | 5 |

The \(\sqrt S\) widths rounded to multiples of 210 give \(2,0,3,1,2\) active prime cofactors. Monotone width growth alone fails to force increasing support. Counting clipped quotient placements locates the exact onset of each target \(g\). In these five adaptive strips the total-support lower pincer minus the composite-support upper pincer certifies the advertised count. Width minus one at each exact onset misses its target. Here \(g\) concerns prime **cofactors** on a dense composite-product sheet. The whole-shell step uses a different ledger. Reoptimizing its archived physical stages gives anchor 2,310 a cost advantage of 36,542,270 over 210 at \(S=99{,}999{,}996\), and anchor 210 an advantage of 431,893,404 over 2,310 at \(999{,}999{,}996\). The recurrence supplies the pairwise switching criterion at any shell with stage data. [T1 receipts](t1.json)

## T2 · Twin prime window and Gate 4

Every admissible source cutoff at each binding window gives the **same** optimized two-level score there, including all interior choices. At \(\alpha=0.60\) the score increases from \(976/7875\) to \(8946/37733\). Moving the exponent or changing the percentile of the prime cutoff cannot repair this transition. At \(\alpha=0.65\) both common-origin and disjoint windows improve. The selective refinement formula identifies the exact credits for splitting each mixed-sign parent, including how many of the highest-credit parents are needed to obtain strict surplus. [Cut spectra and parent ledgers](t2.json)

The three character masks have synchronized period 5,284,712,172,584,117. Two conductors share the factor 59. Conditioning on it yields an exact sum minimum without iterating that full period. Physical union minima are lower bounds derived from the sum, individual channels and partitioned lanes.

| \(q\) | Exact minimum of channel sum | Certified distinct floor | Origin losses | Observed distinct PA–PA |
|---:|---:|---:|---:|---:|
| 11 | 10 | 4 | 25 | 22 |
| 17 | 59 | 23 | 66 | 57 |
| 23 | 159 | 58 | 127 | 119 |
| 31 | 379 | 144 | 286 | 230 |

The unconditional union floor fails to pay the origin losses in every row. Keeping the origin congruence improves the result. At \(q=23,D=1{,}442{,}491\), the Cauchy–Schwarz floor on the proper subperiod \(u\equiv0\bmod62{,}717\) pays all physical losses with six rows to spare. At \(q=31\) the same method gives 31 there and 20 for \(D=1{,}080{,}703,\ u\equiv0\bmod83{,}131\). Charging owners address by address before applying the shifted character mask gives positive complete-period minima on all three fixed clips for \(q=17,23,31\). These latter bounds use the screened physical address set as input.

## T4 · Factorial Goldbach seams

There are 216 shift comparisons over 72 base apertures, including all six even rails and the promotion to \(15!\). The \(10!\) entry supplies a lower baseline, and the subsequent rungs cover every requested promotion. Each comparison counts the common old stock, its first LPF debits, releases, entrants and departures separately.

| Shift | Minimum observed blocking ratio | Maximum | Least retained stock |
|---:|---:|---:|---:|
| \(2\) | \(9/13\) | \(1\) | 0 |
| \(4!=24\) | \(13/20\) | \(1\) | 0 |
| \(7!=5040\) | \(14/23\) | \(15/16\) | 2 |

At \(15!\) with width 25,410, the common old stock is 492. The three shifts block respectively 469, 444 and 413. On the \(2\)-shift from \(3{,}628{,}802\), the narrow aperture loses all 25 common old winners and obtains 16 new winners through releases. This is a direct counterexample to strict retention on every sampled shift. The \(7!\) row meets strict retention throughout the sampled set. Extending it to every factorial frame would require a uniform bound on the active shifted LPF placements. All 72 cubic aperture readouts retain the square and distinct-semiprime debits and the signed chiral ratio with its certified denominator. [Aperture and owner data](t4.json)

## Replay and custody

| Accepted first run plus fresh replay | CPU seconds | Active wall seconds |
|---|---:|---:|
| T3 | 244.216 | 242.393 |
| T1 | 2.431 | 1.597 |
| T2 | 21.589 | 14.435 |
| T4 | 2.723 | 2.091 |

T3 received **90.13% of CPU and 93.04% of active wall time**. T4 used **1.01% and 0.80%**. These are serialized computation times, excluding drafting and development probes. The engineering proxy is 371 of 666 new track-specific nonblank, noncomment implementation lines for T3 (55.7%). It measures the implementation allocation; developer time was not independently clocked.

The acceptance run rebuilt each track in a separate interpreter and compared its canonical payload byte for byte. The four pairs match. The named soundness, coverage, source-hash, guard and allocation checks report zero violations. A tuple/list representation difference in the Goldbach fixture comparison was repaired by comparing its canonical serialization; the accepted first run and replay both use that repair. The work is isolated in this batch folder. [Frozen specification](prospective_batch17_spec.json) · [Audit](batch17_audit.json) · [Summary CSV](batch17_summary.csv)

To reproduce from this folder with assertions enabled, run the four tracks in the sequence \(\mathrm{T3,T1,T2,T4}\), followed by the independent audit. The first invocation for a track writes its payload and the second recomputes and compares it.

~~~bash
for track in t3 t1 t2 t4; do
  ~/VirtualFiles/venv/bin/python -B b17_batch.py "$track" first &&
  ~/VirtualFiles/venv/bin/python -B b17_batch.py "$track" replay || exit 1
done
~/VirtualFiles/venv/bin/python -B publish17.py
~~~

