# Batch 9 arithmetic identities and domains

## All admissible parameters

The statements in this section use integer factorization, finite sums, finite sets and rational inequalities. Their quantifiers extend to arbitrarily large admissible parameters. Empirical signs, growth rates and positive minima are recorded in the finite-domain section.

### 1. Factorial cover, reflected carriers and PA custody

For \(N\ge5\), set \(A=N!\), \(\delta=(N-1)!\), \(m_0=N\), \(m_{j+1}=\min\{N(N+1),\lfloor3m_j/2\rfloor\}\), and \(H_j=\delta m_j\). Before saturation the multiplier strictly increases. Throughout, \(H_j\le H_{j+1}\) and \(2H_{j+1}\le3H_j\). The first endpoint is \(N!\), the last distinct endpoint is \((N+1)!\), and each \(E\in(N!,(N+1)!]\) belongs to exactly one increasing half-open rung. For \(N\ge5\), \((N+1)!<(N!)^2\). These properties give an all-scale cover under a fixed coset anchor. [Canonical fixed-anchor theorem](../../Goldbach/Research/PairedContinuation/CubicStrikeGPFPeelAndRungCover.lean)

For a finite physical lower window \(I\), let \(P\) be its prime lower addresses and \(Q\) its addresses with prime reflected complement. Write \(W=|P\cap Q|\). The six OMC cardinalities are \((|I|,|P|,|Q|,|P|-W,|I|-|P|-|Q|+W,W)\). The chiral value is the signed sum \(\sum_{a\in P\cap Q}\chi_4(a)\) with \(+1\) at \(1\bmod4\) and \(-1\) at \(3\bmod4\). Only PA–PA addresses contribute to \(W\). For physical \(E\), the project coupling is \(W{-}{+}\) on E00/E06, \(W{-}{-}\) on E04/E10 and \(W{+}{+}\) on E02/E08. Addresswise multiplicity \(m\) contributes \(m,\binom m2,\binom m3\) to raw \(U,P_2,P_3\). In each LPF map a composite address has one owner. In each GPF map it has one owner. Choosing either map counts the address once, including a prime square. The two owner views describe the same set.

### 2. Coupled CRT energy and exact conditional pair moments

For integer counts \(W_i=F_i-U_i\) with distinct-owner late losses \(U_i\), an integer center \(c\), and any nonempty finite cell, put \(C=\sum_i(W_i-c)^2\). Then \(W_i\ge c-\lfloor\sqrt C\rfloor\) for every \(i\). This follows by bounding each squared summand by \(C\). The strict test \(C<c^2\) yields a positive floor for \(c>0\). Expanding the square gives the signed late correction \(\sum_i(U_i^2-2F_iU_i+2cU_i)\) to \(\sum_i(F_i-c)^2\). For conditional early energies \(v_u\) on \(p\) classes, occupancy \(n_u\), and \(J=\sum n_u\), write \(M=(J/p)\sum v_u\), \(A=\sum(n_u-J/p)v_u\) and \(T=\sum_i(F_i-c)^2-\sum n_uv_u\). Then early energy equals \(M+A+T\) for either sign of \(T\). [Coupled rational receiver](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean)

Fix the locked phases modulo 3, 5 and 7 and a free phase \(u\bmod11\). Remove those four blocked donor residues, leaving \(m\) donors. For the remaining distinct primes \(q>11\), define \(D=\prod(q-1)\), \(P=\prod(q-2)\) and \(Q=\prod q\). Under uniform CRT phase counting, a single donor survives a fraction \(D/Q\). Two distinct donors separated by \(t\) survive a fraction
\[
  \frac{P}{Q}\prod_{q\mid t}\left(1+\frac1{q-2}\right)
  =\frac{P}{Q}\sum_{\substack{d\mid t\\d\mid Q}}\frac1{\prod_{q\mid d}(q-2)} .
\]
Each factor counts the \(q-1\) or \(q-2\) allowed residues directly. For \(H_d\) unordered donor pairs at separation divisible by \(d\), the exact centered conditional second moment is
\[
 v_u=c^2+(1-2c)mD/Q+(2P/Q)\sum_{d\mid Q}H_d/\prod_{q\mid d}(q-2).
\]
Here \(H_1=\binom m2\) and \(H_d=0\) for \(d\) greater than the physical span. Compressing a single residue lattice by a step coprime to \(Q\) preserves every divisibility test. GMP polynomial multiplication with radix \(2^{32}>m\) recovers each unweighted correlation coefficient exactly. The experiment uses outward \(2^{-56}\) arithmetic on the divisor sum for signs and candidate selection and fully reduced rational contractions for every candidate for the largest ratio. The separate \(2^{80}\) weighted convolution cross-checks the 11! cells.

### 3. All-exponent reciprocity, exact species and donor-conditioned energy

For \(x\ge2\) with prime factorization \(\prod p^{v_p}\), put \(D=\prod p^{v_p\bmod2}\), \(T=\prod p^{\lfloor v_p/2\rfloor}\), \(C=\gcd(D,T)\), \(R=D/C\) and \(S=T/C\). Then \(x=DT^2=RS^2C^3\) uniquely with this normalisation. PA means \(\Omega(x)=1\), K means \(T=1,\ \omega(D)\ge2\), and N means \(T>1\). Exactly one indicator equals one. The identities \(\rho_A=\omega(D)+\Omega(T)\), \(\rho_B=\omega(D)+[T>1]\) follow exponent by exponent. Multiplication by \(p^2\) increases \(\rho_A\) by one and \(\rho_B\) by \([T=1]\). If all prime divisors of \(x\) exceed \(z\), then \((z+1)^{\Omega(x)}\le x\). In particular \(x<(z+1)^k\) gives \(\Omega(x)<k\), with the threshold itself admitting equality. Cubic survivors have at most two prime factors counted with multiplicity. [Canonical all-exponent and PseudoSpecies laws](../../Goldbach/Research/PairedContinuation/AllKReciprocityNewtonSpeciesAndCollapsingOnset.lean) · [v30 normalization](../5UP_Newton_Shadow_v30/REPORT.md)

Let \(F>0\) denote the cardinality of the screened PA donor set at the current target. For each nonresonant late conductor \(p\), let \(n_p\) be the number of screened donors satisfying \(E-a\ge p^2\) and \(a\not\equiv0\bmod p\). A prime donor divisible by \(p\) is the single possible self-header \(a=p\). Write \(h_p=\ell_p+s_p+e_p\) for LPF-assigned strikes. Here \(\ell\) counts squarefree semiprimes, \(s\) counts every powered address, and \(e\) counts squarefree addresses whose cofactor after removing the LPF is composite. The cubic cutoff gives \(e_p=0\). Record the loss from \(p\mid E\) separately as \(U_{\rm res}\). Set
\[
 B=\sum_{p:n_p>0}\frac{n_p}{F(p-1)},\quad
 \Phi_p(h)=\frac{[(p-1)h-n_p]_+^2}{F\,n_p(p-1)},\quad
 V_+=\sum_p\Phi_p(h_p),\qquad g=1-U_{\rm res}/F-B .
\]
Counts with \(n_p=0\) contribute zero on the nonresonant donor domain. The three nonnegative increments are \(\Phi_p(\ell_p)\), \(\Phi_p(\ell_p+s_p)-\Phi_p(\ell_p)\) and \(\Phi_p(h_p)-\Phi_p(\ell_p+s_p)\). Their sum telescopes. The middle increment divided by total \(V_+\), after summing over \(p\), is the Newtonian share. The first and last increments together give the squarefree share. Cauchy–Schwarz with weights \(n_p/[F(p-1)]\) gives \(W/F\ge g-\sqrt{BV_+}\). For \(B,V_+,g>0\), the exact safety factor is \(g^2/(BV_+)\). A value strictly above one gives positive survival. For \(g>0\) and \(BV_+=0\), the bound is \(W/F\ge g\). The empty donor set has witness floor zero. The same algebra applies to either oriented twin donor set with the appropriate shifted prime self-header and the admissible nonzero residue classes. [Ordered valuation receiver](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean)

Let \(D_i\) now denote the *number of PA donors* on frame \(i\), and \(K_i,N_i\) their composite complement species counts. Then \(W_i=D_i-K_i-N_i\). At each prescribed step,
\[
 (\Delta W)^2=(\Delta D)(\Delta W)-(\Delta K)(\Delta W)-(\Delta N)(\Delta W).
\]
Summing gives \(E_\Delta\) with signed donor, squarefree and Newtonian contributions. The denominator \(E_\Delta=0\) gives zero component products and an undefined fractional share. Offsetting contributions allow signed shares outside \([0,1]\). This is the allocation used in the CSV. [v27 cell coordinates and Newton compilation](../5UP_Fractional_Cell_FTDM_v27/REPORT.md) · [Discrete energy receiver](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean)

### 4. Legendre guarded pair bank and cofactor concentration

The open integer shell \(s^2<x<(s+1)^2\) has \(2s\) physical addresses and \(s\) odd addresses. On the Batch 8 guarded H1 geometry \(B_{\max}<(z+1)^4\), the mixed pair uses \(z<p\le c<q\), \(q^2\le x\), \(x=pqk\), with \(p,q\) distinct primes. The onset forces \(k>1\). For the stronger ambient bound \((z+1)^3(c+1)>x\), Regime 4 has zero pair hits. In the middle range \(1<k\le z\), every \(k\) has a head prime divisor. For \(z<k<(z+1)^2\), head survival is exactly primality of \(k\). The dense/sparse split uses \(pq\le B_{\max}-B_{\min}+1\) and its strict complement. On the whole-shell H1 ambient the exact witness identity is \(T-A-B+P_{\rm dense}+P_{\rm sparse}=\pi(\mathrm{shell})\). If \(\pi(\mathrm{shell})>0\), dividing the residual by the prime count gives one. [Guarded H1 receivers and hypotheses](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean)

Take a finite band of \(a>0\) odd cofactors greater than one, \(G\) of them prime, with nonnegative integer multiplicities \(m_k\), including unhit addresses. Set \(N=\sum m_k,\ P=\sum_{\rm prime}m_k,\ Q=N-P,\ L=\sum m_k^2,\ L_C=\sum_{\rm comp}m_k^2\). Cauchy–Schwarz gives \(Q^2\le(a-G)L_C\le(a-G)L\). The exact integer prime-hit floors include \(N-\lfloor\sqrt{(a-G)L_C}\rfloor\) and \(N-\lfloor\sqrt{(a-G)L}\rfloor\), clipped at zero. Replacing \(G\) by a lower bound on its cardinality preserves the latter bound. For \(N>0\), \(\kappa_{\rm all}=aL/N^2\ge1\). For \(Q>0\), \(\kappa_{\rm comp}=(a-G)L_C/Q^2\ge1\). Equality means constant multiplicity on the respective population. Ratios with zero denominator remain undefined.

Apply Cauchy–Schwarz to the centered prime indicator and centered multiplicity on the whole band. Their scalar product is \(P-GN/a\). Thus
\[
 (aP-GN)^2\le G(a-G)(aL-N^2),\qquad
 P\ge\max\left(0,\left\lceil\frac{GN-\lfloor\sqrt{G(a-G)(aL-N^2)}\rfloor}{a}\right\rceil\right).
\]
The integer square root is valid because \(aP-GN\) is an integer. This covers \(G=0,G=a\) and \(N=0\). Clipping the attainable support within a dyadic band retains the full band's zero counts.

### 5. Bilateral twin inclusion–exclusion, deserts and squares

On the joint head-surviving carrier \(A_s\) for paired physical arms \(x=6j-1,x+2=6j+1\), write \(T^-,T^+\) for the respective numbers of composite arms and \(J=|\{x:\text{both arms composite}\}|\). Inclusion–exclusion gives \(W=|A_s|-T^--T^++J\). In each arm, the guarded H1 exposure \(A+B-P_{\rm dense}-P_{\rm sparse}\) bounds its distinct losses above. Substitution gives the bilateral H1 lower floor. Adding the disjoint double-composite count \(J\) raises that floor by exactly \(J\). On an ambient satisfying the canonical wide-band hypotheses, both single-arm slacks vanish and the corrected floor equals \(W\). On arbitrary clips the actual computed slack remains explicit. [Bilateral H1 theorem](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean)

An integer square is 0, 1, 3 or 4 mod 6, so the physical \(6j-1\) lane has zero square addresses. The physical \(6j+1\) lane admits squares. Separately, squares of units mod 30 are 1 or 19. Their signed #149 image \(2+u^2\bmod30\) is precisely \(\{3,21\}\), disjoint from the eight unit lanes. The lower-address twin desert on an inclusive clip \([a,b]\) is the largest number of consecutive integers containing no lower address of a twin wholly in that clip. Appending sentinels \(a-1,b+1\) to the sorted starts makes it the largest adjacent difference minus one, including an empty-start clip. Internal shell prime gaps instead use consecutive primes strictly inside the shell. These are different endpoint conventions.

## Verified finite domains

| Experiment | Exact physical domain and recorded quantity |
|---|---|
| Factorial bridge | N=10,11,12 from anchor through promotion. N=13 includes the anchor and three interior checkpoints. There are 28 clips, 70,560 target incidences and 5,880 stride-420 cells. Every sampled coupled margin is positive. The exact tail split is 1,295 negative and 4,585 positive. |
| Literal geometric controls | The exact rational checkpoints min((N+1)!, N!·(3/2)ⁱ) give 27 clips. Ten are shared with the integer recurrence and 17 supply 42,840 additional physical target incidences. The additional clips verify 863 negative and 2,707 positive tails and minimum margin 265. The first three literal 11! interior clips also carry all 630 weighted GMP cell contractions. |\n| All-cell CRT | 210 signed directions per clip. Each winning absolute-tail/main ratio is a reduced rational. The 11! anchor and first three interior clips also carry 840 weighted GMP cell contractions at scale 2⁸⁰. |
| Valuation | 42 full halves on seven scales, plus 84 endpoint rows for the Newton steps. Each of 11!,12!,13! has 2,520 evolving phase targets at offsets 2 through 5,040. Three cutoffs give 22,806 exact energy/share rows on the primary carriers. |
| Legendre | 24 shells around each of 10⁴,10⁵,10⁶,10⁷,10⁸ and eight around 3×10⁸. Both guarded banks are retained. Each observed shell residual ratio is one. The four former K=1616 overshoot bands each have a zero all-key variance floor and a positive exact prime-hit count. |
| Twins | Five common origins and five disjoint sweeps from 10⁶ through 10¹⁰, seven widths each. Nine consecutive-prime-square selections and twelve factorial whole/shadow/interior clips. On common origins 13/20 yields the first jointly passing tested pure-power width at the three largest scales. |

All figures refer to the exact carriers in the receipts. Uniform survival across unsampled factorial lags, a uniform upper bound on cofactor concentration, and an asymptotic twin crossover exponent are open analytic targets. All six Goldbach rails and the three centered couplings are tabulated in the report and unified CSV. [Research report](REPORT_Codex_GapPlacement_Batch9.md) · [Unified numerical ledger](batch9_summary.csv)
