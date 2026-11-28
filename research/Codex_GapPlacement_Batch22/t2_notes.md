# T2 · Twin portfolios at two physical square cutoffs

## Tier A · Phase variance and physical placement

For \(h=2,4\), each carrier uses the same odd lower addresses \(q^2\le a\) with \(a+2<hq^3\). Increasing prime sources first mark their proper products at square onset. An unmarked address supplies its own prime header. Dividing by that first owner and continuing recovers GPF, \(\Omega\), multiplicity and Exact Species. The committed 210-grid retains the physical address, wave, slot, LPF, quotient, remainder, exact owner depth, owner power and its quotient/remainder, GPF, \(\Omega\) and species. The unit is recorded separately. Prefix digests through the last odd address of the first wave, each lower seam and each upper edge identify the physical stream. The report retains both chiral slices of the ordered species tensor and the six OMC counts on each support. Every source placed below a particular upper edge already obeys its own square horizon. [Native placement and phase histogram](twins22_kernel.cpp)

The fixed prime \(p\) shared by the conductors provides \(p\) phases. With \(S=\operatorname{lcm}_{D\in\mathcal D}(D/p)\), at phase \(j\) a row fires when at least one \(-D\) has both characters equal to \(-1\) at \(a+jS,a+2+jS\). The two sign tests must come from the same conductor. The implementation first aggregates the available complementary sign pairs at each physical \(p\)-slot into a four-bit set, then replays all ramified-source phases against this set. Independent binary Kronecker evaluations check full physical addresses in three clips per portfolio and verify the next joint wave at both end phases. The mod-4 chiral sign changes when the physical address advances from \(a\) to \(a+2\). The mass certificate retains separable lower/upper reciprocal-square sums at these physical endpoints on the full carrier, origin selections and origin prime-pair selections, with denominator \(2^{60}\). Each interval runs from the sum of the individual floors to that sum plus the recorded population. [Verifier and receipt schema](twins22.py)

For phase counts \(x_j\), put \(s=\sum_j x_j\), \(V=p\sum_j x_j^2-s^2\), and let \(L\) be the actual composite loss at phase zero. The guaranteed surplus is \(\lceil(s-\sqrt{(p-1)V})/p\rceil-L\). Strict positivity is equivalent to \(s>pL\) and \((s-pL)^2>(p-1)V\). At increasing carrier sizes \(N_1<N_2\) with positive variance, the sign of the secant exponent \(1-\log(V_2/V_1)/(2\log(N_2/N_1))\) equals the sign of \(V_1N_2^2-V_2N_1^2\).

For two consecutive \(q_1<q_2\), the complete rough phase vector admits the exact partition
\[
  x_2=x_1-x_{\rm left}-x_{\rm owner}+x_{\rm right}.
\]
The left clip removes \([q_1^2,q_2^2)\) at the old roughness threshold. On the overlapping physical middle the owner debit removes rows with bilateral minimum LPF in \([q_1,q_2)\). The right contribution adds the new physical addresses at the new roughness threshold. The verifier checks this equality at **every phase** for each triple, also for origin wins and each chiral mass. The change in \(V/N^2\) telescopes across these three stages. This attributes reversals in a specified physical order, including the variance cross terms induced by each change. For \(z\) a signed row increment, those terms are \(2(p\sum_j x_jz_j-(\sum_jx_j)(\sum_jz_j))\) in \(V(x+z)-V(x)-V(z)\).

## Tier B · Scope and failure boundaries

The disjoint paired channel \(W_b\) is defined by \(\min(\mathrm{LPF}(a),\mathrm{LPF}(a+2))=b\). Individual lower- and upper-arm LPF channels are also recorded for 3, 5, 7 and 13. Including \(W_{11}\) completes the disjoint split of the odd carrier into five small-owner slices and the through-13 survivor. These slice identities hold for every phase and mass. Every physical address exceeds 13, so the origin prime-pair mass on each indicated small-owner slice is exactly zero. A positive pointwise \(C=1\) exponent provides no implication of positive surplus or positive consecutive-scale secant.

At \(h=4\) the conductor pair \(1{,}080{,}703,2{,}905{,}123\) with shared source 13 fails the strict rough-carrier certificate at \(q=97,127,131,137,139,149,151\). At \(q=149\) the phase lower bound is 61,845 and the origin loss is 62,362. The negative certificate surplus is −517 while the actual origin contains 32,761 prime pairs. Extending a successful physical carrier can reduce the certified margin.

## Tier C · Exact portfolio counts

Each support has 26 prime scales from 31 to 151, 21 conductor pairs and six triples. All 432 earlier portfolios on the \(2q^3\) supports through \(q=101\) reproduced in each of three carriers and in their four rough origin chiral mass channels.

| Carrier | Strict pairs at \(2q^3\) / 546 | Strict triples at \(2q^3\) / 156 | Strict pairs at \(4q^3\) / 546 | Strict triples at \(4q^3\) / 156 |
| --- | ---: | ---: | ---: | ---: |
| Odd | 368 | 130 | 430 | 144 |
| Through 13 | 520 | 156 | 520 | 156 |
| Both endpoints \(q\)-rough | 546 | 156 | 539 | 156 |
| Each of \(W_3,W_5,W_7,W_{13}\) | 0 | 0 | 0 | 0 |

On the rough triples, 49/150 consecutive secants are nonpositive at \(2q^3\), including the original 24/90. The corresponding count at \(4q^3\) is 60/150. The right extension supplied the largest increase in normalized variance for 30 and 39 of these reversals respectively. LPF tightening supplied it for the remaining 19 and 21. Among the historical 24 reversals the split was 13 right extensions and 11 tightenings.

For the triple \(85{,}507,1{,}534{,}723,2{,}888{,}923\) at \(37\to41\), the exact successive \((N,V)\) pairs at \(2q^3\) are \((3115,567102),(3108,564328),(2944,574788),(4022,1387488)\). Tightening and extension both increase normalized variance. At \(4q^3\) the four states are \((6246,1227898),(6239,1223846),(5908,2409202),(8067,4017322)\). Here the extension partially offsets the increase caused by tightening. The rough high-depth population, with at least one endpoint of \(\Omega\ge3\), totals 1,560 and 14,867 across the respective 26 scales. [All support, carrier and phase receipts](twins22.json)
