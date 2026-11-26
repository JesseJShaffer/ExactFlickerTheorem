# Exact arithmetic ledger for Gap Placement Batch 1

The statements under **All admissible parameters** hold for every parameter satisfying their hypotheses. **Verified finite domains** records the experiments and their exact carriers. The [batch report](REPORT_Codex_GapPlacement_Batch1.md) gives the measured values and reproducible commands.

## All admissible parameters

### Guarded fourth-root functional and physical wide bands

Let \(2\le n\le B\) and \(B<(z+1)^4\). A guarded strike is \(p\mid n,\ p^2\le n\) for prime \(p\le\lfloor\sqrt B\rfloor\). Let \(T_z\) be the carrier that avoids the guarded strikes from \(p\le z\). On \(T_z\), let \(a,b\) count distinct guarded sources in the two bands \((z,c]\) and \((c,\lfloor\sqrt B\rfloor]\). The raw bipartite functional is

\[
1-a-b+ab=(1-a)(1-b).
\]

The cross-term counts raw strike intersections. A disjoint LPF partition separately gives each composite one first-owner count.

A composite in \(T_z\) has all prime factors beyond \(z\), by the guarded least factor. The fourth-root hypothesis gives \(\Omega(n)\le3\). A prime has \(a=b=0\). A composite has \(1\le a+b\le3\), and the functional is at most zero. Outside \(T_z\), the assigned value is zero and the early guarded strike certifies compositeness. The functional is therefore a pointwise prime-count lower bound on every admissible finite carrier.

For every integer \(c\ge2\), take

\[
A=(c-1)c^2+1,\qquad B=(c+1)^3-1.
\]

On \([A,B]\), a composite with two prime factors counted with multiplicity contributes one guarded source. For a three-factor composite, every distinct factor is guarded. Its largest factor \(q\) satisfies \(q\le n/(z+1)^2<\sqrt n\). A prime cube gives one source. If a three-factor composite has at least two distinct factors and all factors are at most \(c\), its product is at most \((c-1)c^2\). If all factors exceed \(c\), its product is at least \((c+1)^3\). Both endpoints lie outside the declared band. Thus the guarded sources meet both bands and give \((a,b)\in\{(1,1),(1,2),(2,1)\}\) in the case of two or three distinct factors. Each composite contributes zero and each prime contributes one.

The band length is \(4c^2+3c\). The equality holds pointwise, on each subset, and on every disjoint stitch of admissible band cells. The odd base interval \([3,7]\) has the same equality directly from the proper guards. For any finite odd prefix, choose \(c=\lfloor\sqrt[3]{X}\rfloor\) at the current right edge \(X\), assign the clipped covered interval, and continue at the preceding edge. This establishes the band identity and the clip-and-stitch rule to infinity. At each scale the gap bound is obtained from the resulting ordered physical carrier. [Canonical guarded source and band consumer](../../Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean)

For a raw strike forest, a site with \(m>0\) active sources contributes at most \(m-1\) induced overlap edges. Raw count minus edge count upper-bounds the obstruction indicator. Selecting the largest valid forest credit at a site preserves the lower bound. If every \(L\)-site window on a rail of step \(d\) has positive prime-count margin, consecutive prime endpoints in that carrier differ by at most \(dL\). An earlier exact-width candidate is excluded by a certified composite endpoint or a certified interior prime. [Forest cap](../../Goldbach/Research/PairedContinuation/OverlapFrontiersAndForestCapsArchiveImport.lean)

### A.7 transport, OMC ledger, and finite moments

With even old bitmap bound \(H\), even reset width \(\Delta\), and Extremis width \(V\), choose odd donors with \(2\Delta<a<V-\Delta\). For \(E\) even in \([H+2,H+\Delta]\), their mirrors \(b=E-a\) lie in \([H-V+\Delta,H-\Delta)\). Substituting the extremal values gives both inequalities. The actual A.7 coordinates are \(s=(E-H-2)/2\) and \(j=(H-1-b)/2\). At fixed \(V,\Delta\), a second consecutive reset uses the same donor bank. Its largest target is \(H+2\Delta\), so the same donor lower clip gives \(b\le H-1\). The old source horizon suffices for both cycles when the exact chart and band cover their physical mirror union.

On the unconditioned clipped odd carrier \(C\), put \(L=\{a\in C:a\text{ prime}\}\), \(U=\{a\in C:E-a\text{ prime}\}\), \(A_{\rm miss}=L\setminus U\), \(CC=C\setminus(L\cup U)\), and \(W=|L\cap U|\). The two exact conservation laws are

\[
|L|=W+|A_{\rm miss}|,\qquad W=|L|+|U|-|C|+|CC|.
\]

First-owner cells partition \(A_{\rm miss}\). The chiral sum assigns each witness its own \(\chi_4(a)\) on the physical address. For the centered pair \(6i+\sigma,6j+\tau\), the target is \(6(i+j)+\sigma+\tau\), which assigns E04/E10 to W--, E00/E06 to W-+, and E02/E08 to W++. [A.7 and six-cardinality kernel](../../Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean)

For any finite integer sequence \(m_1,\ldots,m_N\), put \(S=\sum m_i\), \(Q=\sum m_i^2\), \(v_i=Nm_i-S\). For \(N>1\), \(\sum v_i=0\), and Cauchy on the other \(N-1\) entries gives \(v_i^2\le(N-1)(NQ-S^2)\). A floor for every entry is

\[
\left\lceil\frac{S-\lfloor\sqrt{(N-1)(NQ-S^2)}\rfloor}{N}\right\rceil.
\]

At \(N=1\) this gives \(m_1=S\). The fourth-moment version follows from \(|v_i|^4\le\sum v_j^4\). A disjoint cover by source-phase children gives a whole-family floor equal to the minimum of the child floors. Each child carries its own physical quotient interval. [Moment consumers](../../Goldbach/Research/PairedContinuation/PtolemyPythagorasEnergyPincerAndMomentFloor.lean)

For a signed ray representation \(m=P+B\), the centered spread is \(D(P)+D(B)+2D(P,B)\), where \(D(f,g)=N\sum fg-(\sum f)(\sum g)\). Split the product sum into complete joint periods and the clipped suffix. Over one joint return of periods \(d,e\), each compatible phase pair occurs once. The centered complete-return contribution is the inner product of shared \(\gcd(d,e)\)-phase masses, with zero covariance for coprime periods. The clipped interaction is obtained by summing signed residuals in each actual phase. On a stride-12 odd chart, the reduced period of a square-free conductor \(d\) is \(d/\gcd(d,12)\ge d/3\). The complete component with at least two hits is thus determined by \(d\le3(N-1)\); every other contribution stays in the signed clipped term. These are exact identities at arbitrary scale. [FTDM clipped Gram law](../../Goldbach/Research/PairedContinuation/Mod12BilateralWaveAndGram.lean) · [MK.2 grouped return analysis](../Newtons_Shadow_Clock_MK2/Grouped_Lag_Gram.md)

### Backward stencils and source exclusion

For odd prime endpoints \(P<Q\), let \(g=Q-P\). A certified upper coordinate \(P-2j\) and its lower translation \(3+2(s+j)\) sum to \(P+3+2s\). A stencil covers that target exactly when at least one lower translation is prime. The indices \(0\le s<g/2\) retain the complete even span. Exhausting all smaller cardinalities gives a minimum stencil on the declared candidate pool. A greedy cover and a proved lower bound give a size interval when the search stops at its recorded budget. [Forward replay producer](../../Goldbach/Research/ForwardBitmapStepping.lean)

For \(q\ge5\) prime and \(d\in\{2,4,6,8,12\}\), divisibility at \(b,b+d\) would force \(q\mid d\), whose prime factors belong to \(\{2,3\}\). Thus every old external owner exits its same-donor diagonal on those shifts. Distinct-owner handoffs have their own cells. In a fixed mod-12 rail same-source hits are separated by a multiple of \(12q\). The four adjacent centered sites \(6i-1,6i+1,6i+5,6i+7\) are pairwise coprime, since their differences have prime factors only in \(\{2,3\}\) and the sites are coprime to 6. These exclusions hold to infinity for the stated shifts and rails. [Ordered direction and neighbor producers](../../Goldbach/Research/PairedContinuation/PythagoreanPentagonalAndCubicSpawningBridge.lean)

Clipped cofactor intervals and exact phases give owner capacities on a donor tile. On the same rail the bound for physical diameter \(D\) is \(1+\lfloor D/(12q)\rfloor\) assignments. For candidate sets \(S_p,S_q\), the number of distinct-site pairs is \(|S_p||S_q|-|S_p\cap S_q|\). A disjoint allocation has at most that pair capacity. The finite construction combines these inequalities with the raw bipartite debit on the same donor carrier.

### Pincer, terminating differences, and Lighthouse arithmetic

Insertion of an extra sorted radius in \([-M,M]\) weakly decreases each of the Burau, \(Q_M\), \(C_M\), and \(F_3\) chord energies. The same physical anchors belong to both lists. When the screened nonwitnesses of \(R\) lie in \(S\), \(R\subseteq S\cup W\) for witness set \(W\), and \(E(S)-E(R)\le E(S)-E(S\cup W)\). On a coarse gap of energy \(e_j\), the \(k_j+1\) vectors created by \(k_j\) insertions have the same total, so Cauchy bounds the energy drop by \(e_j k_j/(k_j+1)\). The increments decrease with \(k_j\). Repeatedly selecting the largest available increment gives the maximal capacity for a fixed total number of insertions. The smallest total reaching a certified positive deficit is a witness floor. [Energy and insertion lemmas](../../Goldbach/Research/PairedContinuation/PtolemyPythagorasEnergyPincerAndMomentFloor.lean) · [Anchored Burau consumer](../../Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean)

On fixed physical membership and order, intrinsic consecutive gap lengths are constant under affine radius translation, and \(Q_M\) has degree at most two. Affine endpoint motion gives degree at most four for the anchored version. Their third and fifth differences vanish. Positive Bernstein coefficients give positivity across the interval because the basis functions are nonnegative and sum to one. Each physical membership change supplies a new catalog and a new polynomial. [Terminating Newton identity](../../Goldbach/Research/PairedContinuation/PtolemyPythagorasEnergyPincerAndMomentFloor.lean)

For positive endpoints the harmonic identity is

\[
\frac1a+\frac1b=\frac{E}{ab}=\frac2H,\qquad E=a+b,\quad H=\frac{2ab}{a+b}.
\]

For a reduced rational of denominator \(d\), the mixed-radix remainder after factor product \(P_m\) vanishes exactly when \(d\mid P_m\). Euclidean division updates \(P_m u=N_m d+r_m\) with one digit and one remainder. Therefore primorial termination is equivalent to all exponents of \(d\) being at most one, and squarorial termination to all being at most two. Factorial termination is the maximum over prime powers of the least factorial index reaching their valuations.

On the odd bank with lower prime \(5\le a\le b\), the maximum exponent of the reduced denominator of \(E/(ab)\) equals the maximum prime exponent of \(b\). A prime factor \(p\ne a\) of \(b\) is coprime to \(a+b\), so its exponent survives. If \(v_a(b)=e\ge2\), then \(v_a(a+b)=1\), leaving exponent \(e\) in the denominator. For \(e=1\), this factor has remaining exponent at most one and any other prime factor of squarefree composite \(b\) survives. At the prime diagonal the fraction is \(2/a\). For two prime endpoints the factorial termination depth equals the larger endpoint. Cayley slopes and circle coordinates retain the exponents of their own reduced denominators. [Lighthouse probe](../research_euclidean_fractions/01_euclidean_fraction_signatures_probe.py) · [Cayley endpoint decoder](../../Goldbach/Research/PairedContinuation/DualCayleyEndpointDecoder.lean)

For odd prime \(q\) with \(q\nmid M\), \(q\mid M^2+r^2\) is equivalent to \((r/M)^2=-1\) in the residue field. There are two solutions for \(q\equiv1\pmod4\) and zero for \(q\equiv3\pmod4\). At a pole with \(q\nmid M\), the circle numerators \(M^2-r^2\) and \(2Mr\) are units, so the pole survives reduction. The audit records both legitimate prime-pair poles and arithmetic-mirror poles. Any catalog filter must preserve the legitimate witness sites. [Gaussian pole theorem](../../Goldbach/Research/PairedContinuation/PtolemyPythagorasEnergyPincerAndMomentFloor.lean)

## Verified finite domains

- **Gaps and first incidence.** Seven directed carriers at \(5\times10^5,2\times10^6,10^7,5\times10^7\). Exact stitched cap equality at all 28 carrier/scale pairs. Earlier-start exclusions use the recorded W30030 endpoint candidates and open physical interiors. [T1 prospective receipt](t1_prospective.json) · [T1 independent audit](t1_audit.json)
- **Strict Extremis.** Eight factorial/reset configurations from \(10!\) through \(12!\), 6,300 individual even targets, and every family in each configuration. Independent equality of the guarded functional, six OMC counts, and recorded floors. [T1 audit](t1_audit.json)
- **Stencil and handoff.** All maximal records through \(10^9\), four supplemental published gaps, 1,569 in-scope even shifts and 992 supplemental shifts. The exact size or size interval is recorded per pool. Turnover uses factorials \(8!\) through \(11!\) and all six binding family rows. [T2 prospective receipt](t2_prospective.json) · [T2 audit](t2_audit.json)
- **Geometry and fractions.** Eighteen Goldbach midpoints, three Legendre shells, each requested wheel and tile scale, 63 Newton traces, and 36,203 lower-prime-conditioned pairs. Independent checking covers the geometry floors and positive Bernstein lag cells. [T3 prospective receipt](t3_prospective.json) · [T3 audit](t3_audit.json)

The uniform renewal condition for a growing frame is a positive floor on each admissible family chart with its full clipped phase coverage. The batch gives exact arithmetic identities for forming these floors and the verified values on the specified scales.
