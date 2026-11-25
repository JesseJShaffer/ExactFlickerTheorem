# Batch 11 arithmetic identities

## All admissible parameters

### First deletions and the exact Burau budget

Fix endpoints \(a<b\), an ordered integer set \(R\) strictly between them, and a finite deletion schedule. At the first deletion of an interior live point, the adjacent distances \(u,v\) coalesce. Quadratic energy and excess energy each increase by \(2uv\). An event at a previously deleted point increases both by zero. Every finite partition of the schedule into consecutive blocks satisfies
\[
\Delta X\le\sum_j k_j C_j,
\]
where \(k_j\) is its distinct first-deletion count and \(C_j\) bounds every realized first-deletion gain in block \(j\). A block can contain consecutive prime conductors. A duplicate cross-arm incidence contributes to the raw ledger and leaves \(k_j\) unchanged. The exact telescope gives the same completed spend for every deletion order with the same killed set. Index endpoints \(0,m+1\) and the full head \(1,\ldots,m\) start with \(X=0\). Complete collapse costs \(m(m+1)\), which is also the maximum possible spend. For \(m>0\), a strict bound below that budget guarantees a survivor. The weighted block sums in the finite receipts use the largest individual gain per block. [G2.44 operator and survival receiver](../../Goldbach/Research/PairedContinuation/V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean)

### Bilateral inputs and H1

For guarded head \(R\) and proper late-loss sets \(A,B\) on its two physical arms, \(W=|R|-|A|-|B|+|A\cap B|\). Assign an arm’s lost slot to its least prime once. Its greatest prime defines a separate partition. Raw hits count all proper square-onset divisor incidences. With \(z<p,q\le Q\), a square-onset hit on each arm is equivalent to that arm’s least divisor lying in \((z,Q]\) on the head. Their union over pairs, counted once per slot, yields a monotone lower bound \(J_{\rm small}(Q)\le |A\cap B|\). Restricting each arm to a verified dense or sparse mixed Regime-3 ray likewise gives a subset. Distinct pair categories may overlap and their union gives the lower bound. The two residues use \(x\equiv0\bmod p,\ x\equiv-2\bmod q\), with \(p^2\le x,\ q^2\le x+2\).

If \(|R|=m\), then the sharp lower bound from the two marginal counts alone is \(\max(0,|A|+|B|-m)\). Realize it by placing as much of \(B\) as possible in \(R\setminus A\). For a partition \(R=\bigsqcup R_j\), summing the sharp local marginal bounds gives a possibly stronger certificate. The exact covariance is \(|A\cap B|/m-|A||B|/m^2\) for \(m>0\). The receipt stores \(m\) times this covariance, along with the multiplicative ratio \(m|A\cap B|/(|A||B|)\) where defined. The unsigned OMC tuple is \((n,p_l,p_u,p_l-W,n-p_l-p_u+W,W)\). Chirality is the signed lower-arm \(\chi_4\) sum over the PA–PA set. Physical lower twin squares are excluded by the residue \(5\bmod6\), and the signed mod-30 square image \(\{3,21\}\) has no unit residue. [Bilateral H1 and signed receiver](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean)

### Geometric cofactor multiplicity and strata

For fixed odd cofactor \(k\), middle prime \(p\), shell \([\ell,h]\) and proper late prime \(q>c\), the feasible \(q\) interval for \(pqk\) is
\[
\left[\left\lceil\frac{\ell}{pk}\right\rceil,\ \min\!\left(pk,\left\lfloor\frac h{pk}\right\rfloor\right)\right].
\]
The dense case also imposes \(q\le \lfloor C/p\rfloor\). The sparse case imposes \(q\ge\lfloor C/p\rfloor+1\). This follows from \(q^2\le pqk\) and the product inequalities. Summing the number of conductors in these intervals over \(z<p\le c\) counts exactly the raw pair multiplicity. A cofactor beyond the maximum feasible \(k\) contributes zero.

Let \(m_k\) be raw multiplicity, \(Q\) total composite hits, and \(w(k)>0\) wherever the composite multiplicity is positive. Weighted Cauchy–Schwarz gives
\[
Q^2\le\left(\sum_{k\ {\rm comp}}w(k)\right)
      \left(\sum_{k\ {\rm comp}}\frac{m_k^2}{w(k)}\right).
\]
Coordinates with \(m_k=w(k)=0\) contribute zero. Dividing by \(Q^2>0\) gives the weighted concentration. With pointwise weight equal to multiplicity, both factors are \(Q\) and the ratio equals one. With the mean raw weight \(N_j/a_j\) on stratum \(j\), the factors are \(\sum_j (a_j-G_j)N_j/a_j\) and \(\sum_j L_{C,j}a_j/N_j\), with zero-hit strata omitted. This ratio retains within-stratum dispersion. Each stratum’s prime-hit floor follows by centering its multiplicity and prime indicator. If \(a>0\), \(G\) is prime population, \(N\) total hit count and \(L=\sum m_k^2\), the floor is
\[
\max\!\left(0,\left\lceil\frac{GN-\lfloor\sqrt{G(a-G)(aL-N^2)}\rfloor}{a}\right\rceil\right).
\]
Sum over the disjoint strata, or take the maximum of the split and unsplit floors for the band. Either bounds the same total prime-cofactor hits from below. [G2.42 variance receiver](../../Goldbach/Research/PairedContinuation/Batch9VarianceBurauAndFractionalSlideTransfers.lean)

### Sibling hits, two seams and the cubic carrier

For prime \(p>N\), the multiplier \(N!\) is invertible modulo \(p^e\). Hence distinct sibling indices separated by less than \(p^e\) cannot hit the same conductor at depth \(e\) for the same fixed offset. For a prior closed interval \([L,R]\) with inward excursions \(g_L,g_R\), the exact remaining open span is \(R-L-g_L-g_R\) when the endpoints are ordered. If sorted witnesses bracket that common clip and their maximum adjacent step is at most \(G\), then span \(>G\) forces an interior hit. A sufficient condition is \(g_L,g_R\le2G,\ R-L>5G\). Equality of clip span and \(G\) allows witnesses exactly at its endpoints.

When all upper addresses are \(< (z+1)^3\), every upper address greater than one and free of prime factors \(\le z\) has at most two prime factors with multiplicity. Restrict to lower PA donors. Their screened set \(F\) splits disjointly into PA–PA pairs and upper rough semiprimes, giving \(|F|=W+U\). In the ambient upper range \(M<b<E\), a rough semiprime of least prime \(p>z\) is \(pq\) with prime \(q\) in \([\max(p,\lfloor M/p\rfloor+1),\lfloor(E-1)/p\rfloor]\). These bands are disjoint, including \(p=q\). Subtract the distinct semiprimes claimed by a PA donor to get the ambient excess. [G2.44 v39 and cubic bridge](../../Goldbach/Research/PairedContinuation/V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean)

### Loss-budget coupling on the frozen upper slide

Fix a class of even targets and a contiguous shift block. An upper slot assigned to (p) can be hit only if its reflected donor survives the small wheel, or equals one of its exceptional primes (3,5,7). Thus an upper LPF residue histogram and at most three extra slots per owner bound (h_ple H_p). Let (f) bound the class donor count below and (d_p) be the number of frozen rough addresses below (p^2). The squared-onset eligible donor count obeys (n_pge max(h_p,f-d_p-1)) in each nonresonant owner. The subtraction of one allows the prime self-header.

Put (a=p-1) and (ell=max(0,f-d_p-1)). At fixed (h), the positive-excess variance bound is largest at (n=max(h,ell)). Its bound per unit hit is
[
 rac{[ah-max(h,ell)]_+^2}{fahmax(h,ell)}
]
for (h>0). It increases up to (h=ell) and then stays constant. For the positive branch with (h<ell), write the part depending on (h) as (a^2 h/ell-2a+ell/h). Its rational difference between (h_1le h_2) equals ((h_2-h_1)(a^2/ell-ell/(h_1h_2))ge0) when (ah_1geell). Use the value at (H_p) as an upper coefficient (c_p), rounded upwards if working in fixed point. The independent bound sums (H_p c_p). The coupled bound maximizes (sum h_p c_p) subject to (0le h_ple H_p) and (sum h_ple U_{max}), so it fills capacity in descending coefficient order. An exchange between any lower filled weight and an unfilled higher weight proves this order is optimal. Both bounds hold for every lag in their cell.

Writing the paired PA–semiprime count as one polynomial coefficient gives the exact (U(E)) without a sample. The frozen upper bank yields the equivalent cross-lag identity (sum_{Ein C} U(E)=sum_b sum_{Ein C}1_{
m PA}(E-b)), where the outer sum is over disjoint rough upper semiprimes. The latter identity also holds owner by owner. The maximum exact (U) in each cell supplies the common budget. A directed upper bound for (V_+), an upper bound for (B), and a positive lower bound for (g) give the corresponding lower bound for (g^2/(BV_+)).

### Full wave cosets and the exact alignment decision

For width \(W\ge2\) and \(k\ge1\), define the half-open tile \(I_k=[kW,(k+1)W)\). Its rough slots with respect to the prime divisors of \(W\) are exactly \(kW+r\) for offsets \(0\le r<W\) coprime to \(W\), of which there are \(\varphi(W)\). When every address in the tile exceeds the prime divisors of \(W\), each non-rough slot is composite. Emptiness then holds exactly when every rough slot has a proper prime divisor. Its required distinct LPF count is the cardinality of the image of the LPF assignment. GPF partitions the same set by another owner.

For consecutive primes \(p<q\), the first aligned tile wholly contained in their open gap would start at \(W(\lfloor p/W\rfloor+1)\). Such a tile exists precisely when \(\lfloor p/W\rfloor+2\le\lfloor q/W\rfloor\). The endpoint \(q\) may equal the tile’s excluded right boundary. This criterion gives the exact start-index interval. The same arithmetic applies to consecutive points of any ordered witness set when the two endpoints bracket the tile. If the observation begins or ends inside a witness gap, use the actual carrier endpoints and check the resulting boundary interval directly.

Under reflection \(b=E-a\), the entire integer tile maps to \([E-(k+1)W+1,E-kW+1)\). For even \(E,W\), the odd addresses here are exactly the odd addresses in \([E-(k+1)W,E-kW)\). The latter has zero phase exactly when \(W\mid E\). Tiling with nested widths \(W\mid W'\) partitions every admitted large tile into smaller aligned tiles. If every admitted small tile has a witness, every admitted large tile has a witness. This holds in both alignment charts with compatible clips. Each fixed-width prefix is monotone in its scale cap once a cover failure occurs. Together these facts justify two finite bisections, one along the divisibility chain and one in the scale cap.

For any fixed \(W\), choose distinct primes \(q_r>W\) indexed by its coprime offsets. Chinese remaindering solves \(k\equiv-rW^{-1}\pmod {q_r}\) simultaneously. Translating \(k\) by a sufficiently large multiple of \(\prod_r q_r\) makes every assigned divisor proper. These aligned tiles are empty arbitrarily far out. Taking \(E=3kW\) places both the empty tile and its reflected chart strictly inside \([H/4,3H/4]\) for sufficiently large \(k\) and bounded reset lag \(E-H\). Thus every fixed even \(W\) also has both-aligned obstructions in the repeating middle at arbitrarily large scales. A growing-width survival claim calls for an independent bound on witness gaps or on the guarded covering budget.

## Verified finite domains

- T1a covers 14 twin windows and 70 pinned or translated schedules. T1b covers 48 windows for bilateral credit and 16 windows for exact per-kill stage caps.
- T2a covers 128 Legendre shells, 1,840 bands and exact terminal strata in both banks. T2b covers 104 shells and five schedules per shell, with full ordinary sieve and mask replay and scalar all-phase maximum checks on the 24 smallest shells.
- T3 covers five anchor targets, three slide endpoints, three full-slide coupled variance bounds, all six Mod-12 rails at each of five seam stations and 30,240 sibling tests. T4 covers the complete single-arm aligned prefix and the bilateral grids, promotion clips and extended both-aligned prefixes listed in the report. The CSV provides their exact tested domains. [Numerical report](REPORT_Codex_GapPlacement_Batch11.md) · [Exact CSV](batch11_summary.csv)

## G2.45 Lean transfer candidates

1. **Aligned gap floor criterion and odd reflection.** Define the half-open coset tile and its exact reflection as Finsets. Prove the integer-division interval of contained tile indices and the odd half-open zero-phase rule. Add nested-width transfer and monotonicity of the fixed-width obstruction predicate under increasing scan cap.
2. **CRT full-wave obstruction and finite bisection.** Prove the coprime-offset LPF partition and the proper-divisor CRT construction. Use the zero-phase middle embedding to transfer a single-arm obstruction to a bilateral one. A finite first-obstruction certificate consists of a clear prefix and a one-tile witness.
3. **Constructive bilateral bounds and terminal strata.** Transfer monotone small-product intersection, the local marginal lower bound, and disjoint-stratum variance accumulation with exact endpoint clipping. The staged deletion maximum and weighted concentration identities plug into the existing per-kill and variance receivers using finite sums over natural numbers and rational arithmetic. The monotone per-hit coefficient and sorted residual-capacity bound transfer directly to coupled variance. [Current G2.44 receivers](../../Goldbach/Research/PairedContinuation/V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean)

