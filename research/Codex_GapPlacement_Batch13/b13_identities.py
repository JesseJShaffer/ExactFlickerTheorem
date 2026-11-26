from b13_common import D,store,Fraction
def identities(v):
    from b13_report import dec
    q=v['tr'];s=v['ss'];h=v['local'];a=v['index']
    md=r"""# Arithmetic identities · Codex Gap Placement Batch 13

## All admissible parameters

**1. Head placement and arithmetic period counts.** Order a head of size \(m>0\) inside a lattice of \(n\ge m\) physical indices. A block of \(h>0\) consecutive head indices spans at most \(n-m+h\) physical indices, inclusive. Indeed its physical hull contains precisely those \(h\) head elements and at most the \(n-m\) points outside the head. In a nonempty interval of \(L\) physical indices, a progression of period \(p\) occupies at most \(1+\lfloor(L-1)/p\rfloor\) indices. Subtract the first hit from the last to obtain this inequality. On the odd Legendre lattice the stride is coprime to every tail conductor, so each proper square-onset ray uses at most one residue modulo its prime. Restricting a ray at its square onset preserves the upper bound.

For a depth with \(b=2^d\) blocks set \(h_-=\lfloor m/b\rfloor\), \(h_+=\lceil m/b\rceil\). If the sum of tail-period upper bounds evaluated at \(L=n-m+h_+\) is strictly less than \(h_-\), every block contains a survivor. The adjacent-block gap is at most \(2h_+-1\) for \(b>1\), with left/right sentinels at \(-1,m\). For a single occupied block the gap is at most \(m\). For a global deletion allowance \(A\), the bound \(D\le1+\min(A,m)\) also holds because a gap of width \(D\) has \(D-1\) deleted interior coordinates. Zero-width blocks supply zero occupancy credit. Once the number of conductors in the first band reaches \(h_-\), every deeper level fails this *uniform period-sum* test, since each summand is at least one.

**2. Grouped budget, ordered partitions and normalized decay.** Let \(G_j\) be a set of indices hit by a guarded divisor ray, with repeats allowed across rays. For a group of small conductors, charge \(|\bigcup_j G_j|\); each residual ray may be charged by its cardinality. Two separately grouped conductor intervals may be charged by the sum of their union cardinalities. Each construction majorizes the total union, including hits that occur in both groups. An occupied block at the *end* of a conductor prefix remains occupied throughout every earlier stage. The endpoint gap obtained from those blocks bounds the sum \(d_L+d_R\) of distances on either side of a first deletion. The exact increase in squared-gap energy is \((d_L+d_R)^2-d_L^2-d_R^2=2d_Ld_R\). Moving one integer from the larger to the smaller summand gives the maximum at the balanced split, hence \(2d_Ld_R\le 2\lfloor D/2\rfloor\lceil D/2\rceil=C(D)\). A repeat contributes zero.

For an ordered partition of elementary bands into groups \(j\), let \(K_j=\min(m,\sum_{i\in j}K_i^{raw})\), and let \(D_j\) be the endpoint gap ceiling at the final band in that group. Then total spend is at most \(A=\sum_j K_j C(D_j)\). Minimizing this quantity over consecutive partitions preserves the inequality. The recurrence is \(P(0)=0\) and \(P(b)=\min_{a<b}[P(a)+K_{(a,b]}C(D_b)]\), by taking the last cut. For positive \(K=\sum_jK_j\) the exact decomposition is

\[
   R=\frac{A}{m(m+1)}
     =\frac{K}{m}\;\frac{\overline C}{m+1},
   \qquad \overline C=\frac{1}{K}\sum_j K_j C(D_j).
\]

For \(K=0\) the cap is zero. The full head has initial squared-gap energy \(m+1\) and empty-head energy \((m+1)^2\), so \(R<1\) is a sufficient survival condition. For positive ratios at consecutive decades, \(10^4 R_2^5<R_1^5\) is equivalent to decay stronger than \(10^{-4/5}\) on that step. For any growing family, bounds \(K/m\le c_1\), \(\overline C\le c_2(m+1)S^{-4/5}\) imply \(R\le c_1c_2 S^{-4/5}\). Those two inequalities are explicit hypotheses for transfer.

**3. Bilateral credit.** Let \(H\) be the head of a paired window and \(A,B\subseteq H\) the two tail-composite sets. Then \(W=|H|-|A|-|B|+|A\cap B|\). In the selected-clock population, assign the least selected conductor of each arm. The resulting ordered-pair classes are disjoint. Within each class remove the union of the chosen head wheel, subtract the counts of the remaining head-veto incidences, and clip the result at zero. Summing these class floors gives \(J_{small}\le|A\cap B|\). A disjoint head partition also gives \(J_{32}=\sum_i\max(0,|A_i|+|B_i|-|H_i|)\le|A\cap B|\). Their maximum remains a lower bound. Both arms retain prime self-headers via proper square onset.

**4. Cofactor residue moments and the source of concentration.** For an odd cofactor stratum of size \(a>0\), let \(G\) count its primes, \(C=a-G\), \(m_k\ge0\) its arithmetic hit multiplicities, \(N=\sum m_k\), and \(L=\sum m_k^2\). Centering the prime indicator and the multiplicity around their respective means gives the integer prime-hit floor

\[
 \max\left(0,\left\lceil\frac{GN-\lfloor\sqrt{GC(aL-N^2)}\rfloor}{a}\right\rceil\right).
\]

This follows from Cauchy–Schwarz and integrality of prime hits. Empty strata contribute zero. For a residue partition write \(Q_j=\sum_{k\,comp}m_k\), \(L_{C,j}=\sum_{k\,comp}m_k^2\) and \(u_j=N_j/a_j\). For \(Q=\sum Q_j>0\), weighted Cauchy–Schwarz gives

\[
 \widetilde\kappa_C=
 \frac{(\sum_{N_j>0} C_j u_j)(\sum_{N_j>0}L_{C,j}/u_j)}{Q^2}\ge1 .
\]

It follows by applying Cauchy–Schwarz over all composite positions with weights \(u_j\) and dropping zero-mass strata. A single stratum with \(C_+\) positive-hit composites satisfies the **exact sparsity factorization**

\[
 \kappa_C=\frac{C}{C_+}\frac{C_+L_C}{Q^2}.
\]

The second factor is at least one, with equality precisely for constant multiplicity on the active composite support. The ratio is reported as undefined for \(Q=0\). Prime-only peeling preserves \(C,C_+,Q,L_C\) on fixed physical endpoints. Any set of disjoint stratum lower bounds can be summed. Taking the maximum with an existing valid floor preserves the H1 lower bound \(T-A-B+P_{dense}+P_{sparse}\).

For the prospective prime cardinality in a reduced progression class, initialize counts for integers \(2\le n\le x\) coprime to the wheel. For the next conductor \(p\) coprime to the wheel and \(v\ge p^2\), remove from class \(p r\) the current count of class \(r\) through \(\lfloor v/p\rfloor\), less its count through \(p-1\). Each removed integer has unique least prime factor \(p\). Descending \(v\) uses the preceding sieve stage on the quotient. The quotient table is closed under nested integer division. Prime divisors of the wheel itself enter once as self-headers. Differencing endpoint counts gives \(G\) for each physical residue interval using aggregate arithmetic alone.

**5. Phase-resolved Goldbach veto.** Let the frozen upper points in a given owner band be \(x=pq\), \(z<p\le q\), both prime. For a small prime \(t\le z\), \(x\not\equiv0\pmod t\), directly by primality of the two factors. At target \(E\), a PA donor \(a=E-x\) on residue \(x\equiv E\pmod t\) can only be \(a=t\), contributing at most one point. When \(t\mid E\), the would-be veto class is already empty. For a product of distinct wheel primes \(M\), the count remaining after raw residue exclusions is exactly

\[
 g_M(E)=\sum_{d\mid M}\mu(d)\,\#\{x:x\equiv E\pmod d\}.
\]

Expand \(\prod_{t\mid M}(1-1_{t\mid E-x})\) to prove the identity. Alternatively, along each CRT prime coordinate apply the operator “sum all entries in this fiber, then subtract the current entry.” The operators on different coordinates commute. Retain earlier valid capacities by a minimum. When adjoining a prime potentially removes a donor-self hit, add an exception only if the raw eligible count decreases. This gives a sound upper bound even when several composite divisors veto the same donor.

Carry the fixed parent-cell donor lower bound \(F\), resonance cap \(r\), and owner eligibility deductions into each refined cell. If \(B\) bounds the baseline coefficient and \(V\) is the sorted-capacity chord bound rounded upward in units \(2^{-40}\), the safety lower bound is \(\max(0,1-B-r/F)^2/(BV)\) for \(F,B,V>0\). A refined wheel restricts the feasible per-owner loss set. Taking inherited minima keeps the capacity refinement monotone. The empirical numerator uses the same \(F,r,B\) on matched cells. On the cubic carrier, \((z+1)^3>A\) partitions every upper rough address into a prime or a unique ordered semiprime. Pairing only with a lower PA donor gives \(|F|=W+U\). LPF ownership and GPF ownership each allocate a composite once in their own chart. Raw ray multiplicity remains a separate quantity.

The six OMC cardinalities are \((n,L,U',A_{miss},CC,W)\), with \(A_{miss}=L-W\), \(CC=n-L-U'+W\). The additional signed sum is \(\chi_4=\sum_{a\,paired} (+1\text{ for }a\equiv1\bmod4,\ -1\text{ for }a\equiv3\bmod4)\). The two chiral counts are \((W+\chi_4)/2\) and \((W-\chi_4)/2\).
"""
    md+=f"""
## Verified finite domains

| Carrier | Domain | Arithmetic outcome |
| --- | --- | --- |
| Legendre occupancy | 24 shells at each scale 10⁴ through 10⁷, eight each at 10⁸ and 10⁹. Four γ values. | 112/112 shells clear at every sampled γ. Best worst-shell ratio at 10⁹ is {dec(min(v['adaptive'][-1]))}. Fixed depth 19 gives {dec(v['scale_curves'][10**9,19,40][0])}. |
| Period counts | The same 112 shells, every positive uniform dyadic block size or its first-conductor-count exclusion. | Worst symbolic ratio at 10⁹ is {dec(v['scale_curves'][10**9,0,0][0],2)}. Physical head occupancy remains the symbolic hypothesis. |
| Twin energy | 16 windows, four scales, two widths, two placements, five grouping cutoffs and two grouping schemes. | First strict-decay common grid point .46. At width exponent .60 the first is .42. |
| Bilateral H1 | 48 windows, eight β cutoffs and five wheels. | Standalone 48/48 from β=.41. With the maximum of the 32-block floor and the product floor, 48/48 from β=.38. |
| Terminal dense cofactors | 128 shells through 3×10⁸. | On 299,999,997, the binding old local κ has occupancy factor {saf(h['occupancy_factor'])} and active κ {saf(h['active_kappa'])}. Five residue layouts clear 2.5 on {sum(x<Fraction(5,2) for x in v['best_res'])}/128 shells when choosing the per-shell best. |
| Goldbach | 10!, 11!, 12! on 4,620, plus 10!, 11! on 60,060. | {a['full_slide_unique_lags']:,} distinct lags. Eight exact cubic fixtures. Every nonresonant group has positive aggregate capacity reduction. All full-slide safety minima remain below one. |

Families E00/E06 use W-+, E04/E10 use W--, and E02/E08 use W++. All six rails are evaluated individually in the phase-resolved summary. Each sharp comparison above uses the finite scale and parameter grid shown.

## G2.47 Lean transfer candidates

1. **Head-block hull and dimensionless spend factorization.** Prove the ordinal block hull bound and the phase-free period criterion, then the last-cut recurrence and the factorization of normalized spend. Instantiate the existing balanced-split and survival receivers. The strongest finite grouped result motivates a separate analytic premise on the head distribution in short physical blocks. [Batch 12 block occupancy](../../Goldbach/Research/PairedContinuation/Batch12BlockOccupancyAndGroupedVetoTransfers.lean)
2. **Active-support concentration factorization.** Restrict the composite second moment to its positive support, transfer the existing normalized-concentration lower bound and identify the equality case. Apply the existing disjoint-stratum H1 receiver with residue classes and disjoint ordinal subintervals. [Prime peeling and concentration](../../Goldbach/Research/PairedContinuation/Batch12PrimePeelingAndGrowingWaveTransfers.lean) · [Disjoint-stratum H1](../../Goldbach/Research/PairedContinuation/Batch11BilateralJSmallStrataAndCoupledVariance.lean)
3. **Lifted CRT veto with donor-self correction.** Prove the fiber-complement transform equals divisor inclusion–exclusion, add the single donor exception on an active new fiber, then apply the coupled sorted-capacity receiver per lifted lane. The existing rough-semiprime zero-class lemma supplies the resonance endpoint. [Rough-semiprime residue law](../../Goldbach/Research/PairedContinuation/Batch12PrimePeelingAndGrowingWaveTransfers.lean) · [Sorted-capacity receiver](../../Goldbach/Research/PairedContinuation/Batch11BilateralJSmallStrataAndCoupledVariance.lean)
4. **Twin two-level grouping.** Apply grouped occupancy twice to consecutive disjoint conductor intervals. Use the least-pair partition and maximum with the Fréchet floor. The cutoff values belong to the finite calibration above. [Grouped veto and twin receiver](../../Goldbach/Research/PairedContinuation/Batch12BlockOccupancyAndGroupedVetoTransfers.lean) · [Staged per-kill receiver](../../Goldbach/Research/PairedContinuation/V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean)

The all-admissible arguments are mathematical handoff statements. The deliverables for this batch are arithmetic scripts, certificates, independent audits and documentation.
"""
    store(D/'ARITHMETIC_IDENTITIES_Batch13.md',md.encode())
def saf(q):return str(q)
