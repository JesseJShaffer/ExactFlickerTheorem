# Batch 10 arithmetic identities

## All admissible parameters

The following statements hold for arbitrarily large admissible finite carriers. Their proofs use finite sums, integer factorization, integer square roots and rational inequalities.

### 1. Coalescence with fixed endpoints

Let \(b_0<\cdots<b_{r+1}\) be integer positions with both end anchors retained, and put \(d_i=b_{i+1}-b_i\), \(L=b_{r+1}-b_0\), \(D=\max d_i\), \(\mathcal E=\sum d_i^2\), \(X=\sum d_i(d_i-1)=\mathcal E-L\). Removing one interior point merges adjacent gaps \(u,v\). The total span stays \(L\), and both energies increase by \((u+v)^2-u^2-v^2=2uv>0\). An event on an already removed point changes both energies by zero. Summing along any finite schedule gives its exact total spend. A batch of deletions has the same net spend in every within-batch order because its initial and final live sets determine both energies. The maximum gap updates by taking the maximum of its former value and the newly merged gap.

For head size \(m\), give its slots indices \(0,\ldots,m-1\) and use sentinels \(-1,m\). Initial gaps are one, so \(X_0=0\). Complete collapse has \(D=m+1\), \(\mathcal E_{\max}=(m+1)^2\), \(X_{\max}=m(m+1)\). For \(m>0\), a survivor exists exactly when \(X<X_{\max}\). Indeed two or more positive gaps have sum of squares strictly smaller than the square of their sum. With \(m=0\) the single gap is one and the normalized excess ratio has zero denominator. On physical coordinates the complete-collapse ceiling is \(L^2\) and the initial energy is the energy of the actual head spacings. [Burau coalescence and quadratic energy](../../FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean)

An independent computation assigns each deleted slot its conductor stage and breaks simultaneous ties by increasing index. At deletion, its neighbors are the closest head points still live to its left and right. These are the nearest points with later deletion keys, including retained endpoints and survivors. Two monotone-stack scans find those neighbors. Summing \(2uv\) by conductor reconstructs the complete stage gains. The maximum of the merged spans through a stage and the initial maximum gives \(D\) after that stage. This calculation applies to translated clocks with a fixed recorded phase history as well.

### 2. Arm incidence, ownership, OMC and H2

On a joint head \(R\), let \(T^-,T^+\) be sets of slots with a proper late hit on the corresponding physical arm. Let \(S=T^-\cup T^+\), \(V=R\setminus S\) and \(J=|T^-\cap T^+|\). Inclusion–exclusion gives
\[
 |V|=|R|-|T^-|-|T^+|+J.
\]
If the raw event counts are \(M^-,M^+\), redundant union events total
\[
 (M^- -|T^-|)+(M^+ -|T^+|)+J .
\]
Each slot in the intersection contributes precisely one first incidence on its second struck arm. The same slot can also receive further raw events. The index energy is charged once when the union first removes it. LPF assigns each struck arm one least prime. GPF assigns each such arm one greatest prime, including a large residual cofactor after the square-onset rays. The two ownership maps separately partition the same arm incidences. For the single-arm construction set \(T^+=\varnothing\).

On any finite paired physical carrier of size \(n\), write \(p_l,p_u\) for the respective PA cardinalities and \(w\) for the PA–PA intersection. The ordered OMC tuple is \((n,p_l,p_u,p_l-w,n-p_l-p_u+w,w)\). Chirality is the signed sum of \(\chi_4\) on the lower PA–PA addresses. The twin arms are \(6k-1\) and \(6k+1\). Integer squares have residues \(0,1,3,4\bmod6\), giving zero square incidences on the lower arm. The signed image \(2+u^2\bmod30\) for the eight unit residues is \(\{3,21\}\), giving eight immune unit lanes. Actual physical upper square addresses and prime-square onsets are separate counts. The bilateral guarded H1 receiver adds \(J\) to its two corrected single-arm loss estimates. [Guarded H1, bilateral inclusion–exclusion and signed square immunity](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean)

On fixed common tile endpoints, a strict \(D_R<D_S\) gives a point of \(R\setminus S\) inside a largest open obstruction gap. Since \(D_R^2\le\mathcal E_R\), the stronger \(\mathcal E_R<D_S^2\) suffices. For \(S\subseteq R\), each obstruction gap merges a consecutive run of head gaps. With \(w=|R\setminus S|\), each run has at most \(w+1\) terms. Cauchy–Schwarz and summation give \(\mathcal E_S\le(w+1)\mathcal E_R\), hence \(w\ge\lceil\mathcal E_S/\mathcal E_R\rceil-1\) on a positive span. This realizes the Euclidean chord embedding \(\Phi(x)=(x,0,0)\). On head indices, \(D_R=1\) and \(D_S>1\) exactly when \(w>0\). Each dyadic child uses the same construction after restricting the physical sets and choosing its sentinels. [Anchored exclusion](../../Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean) · [H2 tile chord receiver](../../Goldbach/Research/PairedContinuation/TilePlacementBurauGateAndMomentFloor.lean)

A physical prime clock uses residue zero with proper onset \(p^2\). In the bilateral translated control one residue choice changes both arm equations at that conductor, while each onset and all earlier clocks remain fixed. Maximizing immediate first deletions yields the recorded greedy schedule. Chinese remaindering realizes any finite list of such congruence phases modulo the product of their distinct primes. The fixed physical onset guards are an additional part of this experiment.

### 3. Exact terminal cofactor and centered variance

In a shell \([\ell,h]=[s^2+1,(s+1)^2-1]\), the guarded mixed ray is \(x=pqk\) with conducting primes \(z<p\le c<q\), positive odd \(k\), and \(q^2\le x\). The ambient capacity is \(C=B_{\max}-B_{\min}+1\). Dense pairs satisfy \(pq\le C\) and sparse pairs satisfy \(pq>C\). Let \(P_{\min}\) be the least allowed conductor product with \(q^2\le h\). Then \(k\le\lfloor h/P_{\min}\rfloor\). For a specified \(p,k\), exact shell feasibility requires a conductor \(q\) in the following closed interval, also satisfying \(q>c\):
\[
 \lceil\ell/(pk)\rceil\le q\le\min(pk,\lfloor h/(pk)\rfloor).
\]
Intersect its upper end with \(\lfloor C/p\rfloor\) for the dense bank, or its lower end with \(\lfloor C/p\rfloor+1\) for the sparse bank. The equivalence follows by multiplying by positive \(pk\) and using \(q^2\le pqk\iff q\le pk\). The first feasible odd \(k\) in descending order is therefore the exact maximum. An empty bank has maximum zero by convention. The test uses only integer bounds and known conductors. Regime-3 credit uses the additional lower-cofactor primality condition from the H1 receiver.

In a Regime-3 dyadic odd population of size \(a\), let \(G\) be its number of primes, \(N,P,Q\) its total, prime and composite hits, \(L=\sum m_k^2\) and \(L_C=\sum_{\rm comp}m_k^2\). Replacing its exclusive upper endpoint by \(\min(2K,K_{\max}+1)\) preserves all four hit moments \(N,P,L,L_C\) and \(Q=N-P\). Indeed every removed coordinate has zero multiplicity. If \(a',G'\) are the remaining counts, then for defined ratios
\[
 \kappa'_{\rm all}/\kappa_{\rm all}=a'/a,\qquad
 \kappa'_{\rm comp}/\kappa_{\rm comp}=(a'-G')/(a-G).
\]
The prime indicator centered about \(G/a\) and multiplicity centered about \(N/a\) have scalar product \(P-GN/a\). Cauchy–Schwarz gives
\[
 (aP-GN)^2\le G(a-G)(aL-N^2).
\]
Integrality gives the exact integer lower floor \(\max(0,\lceil(GN-\lfloor\sqrt{G(a-G)(aL-N^2)}\rfloor)/a\rceil)\). Apply it independently with the full and clipped populations. A zero population has floor zero. Zero-hit concentration denominators are undefined. The Regime-3 floors add to \(T-A-B\) on the guarded shell carrier. [Sparse and dense receiver and multiplicity cap](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean)

### 4. Cubic zero-reset slide and ordered bounds

For \(A=N!\) with \(144\mid A\), put \(w=A/12\). For every even \(0\le t\le w\), reflection \(a\mapsto A+t-a\) maps the odd addresses in \([t,t+w]\) bijectively onto the same odd upper bank in \([11w,12w]\). Its largest physical upper address stays \(A-1\). Thus the square-onset source through \(\lfloor\sqrt A\rfloor\) stays fixed, and the cubic cutoff \(z=\lfloor\sqrt[3]A\rfloor\) gives each rough composite at most two factors with multiplicity. The factorial divisibility holds for every \(N\ge6\) by \(144\mid6!\). At \(N=5\), \(w=10\). [Factorial promotion, fractional cells and wave onset](../../Goldbach/Research/PairedContinuation/AllKReciprocityNewtonSpeciesAndCollapsingOnset.lean)

The coefficient of the donor-PA polynomial times the upper-PA polynomial is the PA–PA witness count at the reflected sum. Splitting the lower coefficients by residues \(1,3\bmod4\) gives both the count and its signed chirality. Replacing the upper polynomial by its cubic-rough late-loss indicator gives \(F-W\). In the physical odd chart, \(A+2j\) selects coefficient \(w/2-1+j\). Integer polynomial multiplication packed in radix \(2^{24}\) gives every coefficient exactly whenever the checked coefficient bound is smaller than the radix. The project family map is \(W{-}{+}\) for E00/E06, \(W{-}{-}\) for E04/E10 and \(W{+}{+}\) for E02/E08.

For screened PA donors \(F>0\), let \(n_p\) be their square-onset eligible count excluding the prime self-header and \(h_p\) their disjoint LPF losses at \(p\). Charge resonant losses separately as \(U_{\rm res}\). For positive \(n_p\) at nonresonant \(p\), set \(B=\sum n_p/[F(p-1)]\), \(V=\sum[(p-1)h_p-n_p]_+^2/[F n_p(p-1)]\), \(g=1-U_{\rm res}/F-B\). Weighted Cauchy–Schwarz gives \(W/F\ge g-\sqrt{BV}\). With \(g,B,V>0\), ordered safety is \(g^2/(BV)\).

A common full-slide lower bound uses \(f=\min F\), \(H_p\) the number of frozen upper addresses assigned to \(p\), \(d_p\) the count of rough upper addresses below \(p^2\), and \(u_p=\max(0,f-d_p-1)\). At each lag \(h_p\le H_p,\ n_p\ge u_p,\ n_p\ge h_p\) on a nonresonant class. If \(u_p\ge H_p>0\), its variance contribution is at most \([(p-1)H_p-u_p]_+^2/[f u_p(p-1)]\), by monotonicity in the hit and eligibility counts. If \(u_p<H_p\), it is at most \(H_p(p-2)^2/[f(p-1)]\) by \(n_p\ge h_p\). Zero-cap terms contribute zero. Sum these bounds to obtain \(V_{\rm hi}\). Put \(B_{\rm hi}=\sum1/(p-1)\). At most \(r\) distinct late primes divide the target when the product of the smallest \(r+1\) late primes exceeds the target cap. Each resonant hit uses the single possible donor \(a=p\). Hence \(g_{\rm lo}=1-r/f-B_{\rm hi}\) and, for \(g_{\rm lo}>0\), ordered safety is bounded below by \(g_{\rm lo}^2/(B_{\rm hi}V_{\rm hi})\) on the whole slide. The smallest exact sampled safety is an upper bound on the full minimum.

A separate one-pool evaluation groups all cubic late losses into \(u=(F-W)/F\). For \(0<\lambda<1\), define \(V_{\rm pool}=[u-\lambda]_+^2/\lambda\). The witness fraction satisfies \(W/F\ge1-\lambda-\sqrt{\lambda V_{\rm pool}}\). The pooled factor \((1-\lambda)^2/[u-\lambda]_+^2\) takes its minimum at the maximum \(u\), with infinite factor when the positive part vanishes. This is an exact arithmetic diagnostic using the total loss. The ordered variance retains conductor dispersion. [Existing one-sided and signed-energy receivers](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean)

## Verified finite domains

| Carrier | Verified result |
|---|---|
| Twins, T1a | 23 physical windows, comprising nine consecutive-prime-square selections, four factorial interiors and ten power windows. All 15 greedy control selections reach complete collapse. The 45 seeded controls have separately recorded exact outcomes. |
| Twins, T1b | 48 windows over two placements, four scales and six exponents. The joint ordered crossing with strict growth across \(10^8,10^9,10^{10}\) first occurs at \(65/100\) in both placements. The max-gap and energy gates pass on 48 and zero physical whole windows, respectively. |
| Legendre concentration | 128 shells, 1,840 Regime-3 shell/bank/band rows and 256 bank maxima. The largest measured clipped composite concentration is \(187/7\). The dense maximum at \(3\times10^8\) is \(47050381279/2667274722\). |
| Legendre Burau | 104 open shells through \(s\) near \(10^8\), with 31 tiles per shell. Whole-shell physical max-gap exclusion passes 104 times. The whole-shell stronger energy threshold passes zero times. |
| Goldbach | 21,772,803 even target incidences across three complete frozen-upper slides. Their minimum exact witness counts are 1,943, 16,061 and 146,682. The 10! ordered +12 minimum is exhaustive. Full-slide ordered bounds and exact sampled minima apply at 11! and 12! under the selected runtime budget. |

## Next Lean Transfer · G2.42

1. **Ordered deletion and bilateral collision.** Introduce a finite staged loss map on a fixed anchored carrier. Telescope its adjacent-gap gains, identify distinct first deaths with the obstruction union and prove the redundant-event decomposition with \(J_{\rm both}\). Specializing to one arm gives the Legendre statement. The sorted-neighbor formulation gives an alternate exact stage evaluation with the same endpoint data.
2. **Attained cofactor ceiling.** Formalize the integer interval test for \(q\) and its finite descending maximum. Transfer zero-support trimming to the two concentration ratios and the centered integer prime-hit floor. These lemmas use explicit finite sets and positive denominators.
3. **Conditional origin-pinned survival.** Transfer a strict upper bound on cumulative index coalescence below \(m(m+1)\) to a surviving slot and the relevant PA receiver. The open analytic producer is a bound for the physical pinned stages over a growing domain. A uniform clipped concentration bound and an asymptotic twin crossing exponent likewise require additional analytic inputs.

These transfers use natural numbers, integers and rationals with explicit coercions and integer square roots. The existing kernel sources provide the Burau, H2, H1 and fractional-window receivers. Batch 10 adds prospective arithmetic and independent finite verification. [Report and numerical verdicts](REPORT_Codex_GapPlacement_Batch10.md) · [Exact numerical ledger](batch10_summary.csv)
