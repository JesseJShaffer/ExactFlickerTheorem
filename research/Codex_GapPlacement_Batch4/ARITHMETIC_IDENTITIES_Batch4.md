# Batch 4 arithmetic identities and finite certificates

## All admissible parameters

### H6 proper-onset crossing and rough-dense decomposition

Let \(C\) be a finite odd lower carrier and \(F\subseteq C\) the known lower primes whose mirrors \(b=E-a\) pass the early screen. Let \(p_*\) be the first remaining conductor. Assume \(2\le b\le u\) and every prime factor of \(b\) is at least \(p_*\). For each remaining prime \(p_i\), define \(S_i=\{a\in F:p_i\mid b,\ p_i^2\le b\}\). Let \(m(a)=|\{i:a\in S_i\}|\), \(U=\sum_a m(a)\), \(P_j=\sum_a\binom{m(a)}j\), and \(W=|\{a:m(a)=0\}|\). The full square-root horizon makes this last set exactly the pure PA–PA witness channel on \(F\).

Double counting gives \(P_2=\sum_{i<j}|S_i\cap S_j|\). If \(m(a)\le R\), \(R\ge1\), then
\[
RW\ge R(|F|-U)+2P_2,\qquad W\ge |F|-U+P_2-P_3 .
\]
At \(m=0\) the pointwise expressions yield the witness. For \(m>0\), the pairwise numerator is \((m-1)(m-R)\le0\) and the depth-three expression is \(-\binom{m-1}{3}\le0\). The first expression has equality at \(m=1,R\). A valid cap follows from the product of the smallest available distinct primes because the product of all distinct strike primes divides \(b\). When early anchors are added, each discarded site has a nonpositive contribution and the multiplicities of all retained sites persist. A nonincreasing valid cap raises their pair credit. These observations give monotonicity of the pairwise bound under nested anchor removal. The pointwise ceilings preserve the bound. [H6 Lean crossing and dense decomposition](../../Goldbach/Research/PairedContinuation/BitmapShearCompulsoryCrossingCredit.lean#L400)

For a crossing of distinct \(p_i<p_j\), write \(b=p_i p_j t\). The proper guard \(b\ge p_j^2\) forces \(t>1\), and its least prime factor is at least \(p_*\). Hence \(p_i p_jp_*\le b\le u\). Put \(A_d=\sum_{i<j,\ p_i p_jp_*\le u}|S_i||S_j|\), let \(A\) be the same sum over all pairs, and write \(F_0=|F|>0\). Then
\[
\begin{aligned}
M_{\rm dense}&=R F_0(F_0-U)+2A_d,\\
C_{\rm dense}&=2(F_0P_2-A_d),&
C_{\rm sparse}&=2(A_d-A),\\
M_{\rm dense}+C_{\rm dense}
 &=F_0\big(R(F_0-U)+2P_2\big)\le RF_0W.
\end{aligned}
\]
The sparse observed intersections are zero. Their reference product sum cancels their covariance debit. The signed dense term retains whichever sign the exact clipped ray intersections give. The zero sparse argument uses a complete early screen and both proper square onsets. Prime-self coordinates receive their own guards. In a carrier with a possible earlier small prime factor, physical roughness must be established separately. [Rough-cofactor cutoff in H6](../../Goldbach/Research/PairedContinuation/BitmapShearCompulsoryCrossingCredit.lean#L732)

For \(z=\lfloor E^{1/(R+1)}\rfloor\) and \(b\le E\), true \(z\)-roughness bounds the number of prime factors of \(b\) with multiplicity by \(R\), since \((z+1)^{R+1}>E\). In the cubic case \(R=2\), every rough composite is \(pq\), where \(p,q>z\), \(p\le q\). Only the least factor has a guarded ray when \(p<q\), and the square \(p=q\) contributes one ray at its inclusive onset. Thus \(U=F_0-W\), \(P_2=P_3=0\), and the pairwise formula is exact. There are no rough-dense distinct pairs in this case, since \(p_*^3>E\). Consequently \(M_{\rm dense}=2F_0W\) and \(C_{\rm dense}=0\). For the Batch 4 half-carriers, every upper prime exceeds \(z\), so the screen preserves the entire witness count of that half-carrier.

In general \(2A=U^2-\sum_i |S_i|^2\). Hence the exact dense main is \(R F_0(F_0-U)+U^2-\sum_i|S_i|^2-2(A-A_d)\). The uncorrected quadratic at \(R=2\) equals \((U-F_0)^2+F_0^2\), and four times that quadratic at \(R=3\) equals \((2U-3F_0)^2+3F_0^2\). To transfer the resulting margin to the exact dense main, account for the two displayed debits. Mertens's reciprocal-prime estimate gives \(\sum_{E^{1/(R+1)}<p\le\sqrt E}1/p\to\log((R+1)/2)\) for fixed \(R\), by subtraction. A fixed lower cutoff instead gives a diverging reciprocal tail. The polynomial at this reciprocal-tail limit is the stated Mertens reference. A corresponding statement about actual \(U/F_0\), the pair-size corrections or the sign of \(C_{\rm dense}\) requires estimates on the screened physical donor distribution. [Mertens's original article](https://eudml.org/doc/148244)

### Physical OMC ledger and A.7 clipping

For lower and mirrored upper prime supports \(P_{\rm low},P_{\rm up}\subseteq W_{\rm win}\), set \(A_{\rm miss}=P_{\rm low}\setminus P_{\rm up}\), \(CC=W_{\rm win}\setminus(P_{\rm low}\cup P_{\rm up})\), and \(W=|P_{\rm low}\cap P_{\rm up}|\). Then \(|P_{\rm low}|=W+|A_{\rm miss}|\) and \(W=|P_{\rm low}|+|P_{\rm up}|-|W_{\rm win}|+|CC|\). The oriented chiral sum is \(2|\{a\in P_{\rm low}\cap P_{\rm up}:a\equiv1\bmod4\}|-W\). The unique LPF and GPF partitions each assign one owner per composite mirror. They retain separate fields from \(m(a)\) and its binomial moments.

For \(H\) even, width \(V\), and strict reset \(\Delta\), the fixed odd lower clip is \(2\Delta+1\le a\le V-\Delta-1\) when \(V>3\Delta\). For \(H+2\le E\le H+\Delta\), the endpoints give \(H-V+\Delta+3\le E-a\le H-\Delta-1\). This is the Batch 3 A.7 clip. For both Batch 4 widths at \(14!\) it fits inside \(I_{4434}\). The empty-carrier edge at \(10!\), \(\Delta=40{,}320\), follows from \(W_{\rm ext}=70{,}620<3\Delta\).

For centered unit endpoints, the admissible lower residue and coupling are determined by the physical target. An allowed lower residue \(r\) pairs with \(E-r\bmod12\). The mod-4 sign continues to use the lower endpoint.

| Target family | Centered coupling | Admissible lower residues mod 12 |
|---|---|---|
| E00 | W-+ | 1, 5, 7, 11 |
| E02 | W++ | 1, 7 |
| E04 | W-- | 5, 11 |
| E06 | W-+ | 1, 5, 7, 11 |
| E08 | W++ | 1, 7 |
| E10 | W-- | 5, 11 |

### H4b exact ratchet, carries and moments

The walk at \(E_0\) has offset zero at index zero. At \(n>0\) the offset is \(2n+e_{(n-1)\bmod3}\) for \(e=(0,2,-2)\). On the positive even positions it swaps the two positions after each \(2n\) with \((n-1)\bmod3=0\), and fixes that first position. Thus the walk permutes every complete six-unit block, including the leading zero. Its steps are \(+2,+4,-2\). A common prime divisor of two mirrored values on a step must divide the step difference, so every external \(q\ge5\) has zero persistence. [Jesse ratchet bijection in H4b](../../Goldbach/Research/PairedContinuation/SignedClippedGramPhaseReset.lean#L561)

At \(A_k=E_0+6k\), the unit lower source residues \(1,5,7,11\bmod12\) are all admissible. For \(A_k-2\) the source residues are \(5,11\), and for \(A_k+2\) they are \(1,7\). At an exact PA–PA pair \((a,b)\) the arithmetic \(E+t-(a+t)=b\) transfers the known upper survivor unchanged when \(a+t\) is a known lower prime in the anchored bank. Use \(t=-2\) from an anchor with \(a\equiv1\bmod6\), \(t=+2\) from an anchor with \(a\equiv5\bmod6\), and \(t=+4\) from \(A_k+2\) with \(a\equiv1\bmod6\). Endpoint membership has to hold at both targets. The lower translation is injective and yields a certified set of carried witnesses.

For a nonempty integer sequence on a physical phase cell, \(S=\sum x_i\), \(D=n\sum x_i^2-S^2\), and \(Q_4=\sum(nx_i-S)^4\). Its normalized population variance is \(D/(nS)\) when \(S>0\). It is strictly sub-Poisson exactly when \(D<nS\). Cauchy–Schwarz applied to the other \(n-1\) centered terms bounds each shortfall by \(\sqrt{(n-1)D}\). The individual fourth power is at most \(Q_4\), giving a shortfall at most \(Q_4^{1/4}\). The integer floors are
\[
\mathrm{LS2}=\left\lceil\frac{S-\lfloor\sqrt{(n-1)D}\rfloor}{n}\right\rceil,\qquad
\mathrm{M4}=\left\lceil\frac{S-\lfloor Q_4^{1/4}\rfloor}{n}\right\rceil.
\]
Singletons return their individual value. For a disjoint cover by phase children the common floor is the minimum of the certified floors. Mod-35 and Mod-385 inside each Mod-12 rail have strides 420 and 4,620. A trio sum is a separate three-target statistic. Its floor applies to the sum, while the individual target floors follow from their own phase cells. [H4b signed phase floor](../../Goldbach/Research/PairedContinuation/SignedClippedGramPhaseReset.lean#L531)

### H1/H5 Legendre count and GRH14 jumps

On a physical H1 wide band \(I_c=[(c-1)c^2+1,(c+1)^3-1]\), with \(z=\lfloor((c+1)^3-1)^{1/4}\rfloor\), define \(T_z\) by survival of proper strikes through \(z\). On \(T_z\) count distinct middle \(z<p\le c\) and high \(p>c\) guarded strikes as \(A,B\). The H1 pointwise expression \((1-A)(1-B)\) is the prime indicator on this carrier. Its expansion over any clip is
\[
\pi(J)=|T_z\cap J|-\sum_{b\in T_z\cap J}(A(b)+B(b))+\sum_{b\in T_z\cap J}A(b)B(b).
\]
Keeping only edges whose product is at most the clip or ambient width gives the corresponding prospective lower floor by omission of nonnegative guarded incidences. The floor uses observed guarded incidences generated arithmetically. For a raw unguarded full interval, a product at most the width guarantees a multiple. Odd phase, proper onset and the early wheel govern the retained incidences. [H1 exact guarded identity](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L273)

Let \(L_B=\operatorname{lcm}(1,\ldots,B)\), \(P_B=\prod_{p\le B}p\), and \(O_B=\prod_{p^{2j+1}\le B,\ j\ge1}p\). The \(p\)-valuation of \(L_B\) counts the integer powers \(p^k\le B\). Separating \(k=1\), even \(k\), and odd \(k\ge3\) gives \(L_B=P_B L_{\lfloor\sqrt B\rfloor}O_B\) and \(\log L_B=\psi(B)\). On each open shell \((s^2,(s+1)^2)\), the square-root factor is one in the endpoint ratio. The log jump consists of the prime contribution and one \(\log p\) per odd proper power. Powers equal to a chosen inclusive endpoint belong to that endpoint. An endpoint \(s^2\) can affect the square-root factor across shells. Inside an open shell that factor is constant. [GRH14 Lean source](../../RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean#L200)

### Cubic signed exchange and Burau local max gap

For \(z=\lfloor E^{1/3}\rfloor\), the bilateral rough core uses \(z<a\le E/2\), odd \(a\) and \(b=E-a\), with both arms \(z\)-rough. Both arms are prime or rough semiprime. Keep the four possibilities \(PP,PS,SP,SS\) separate. Then \(S_{\rm core}=PP+PS\) and \(U_{\rm core}=PS+SS\), so \(S_{\rm core}-U_{\rm core}=PP-SS\). For canonical self-headers \(s\) and \(u\), add the source-small lower prime to \(s\) when its mirror is rough, and to \(u\) when its mirror is a rough semiprime. Thus
\[
 S_z-U_z=PP-SS+s-u=PP_{\rm with\,self}-SS .
\]
Here \(s-u\) is the exact small-prime witness count. Squares of a prime are semiprimes in this classification. The core ratio uses \(PP>0\). The canonical margin is a lower bound on the pure full-half witness count. [R025/R027 first-pivot carrier](../../Goldbach/Research/PairedContinuation/FirstPivotGoldbachAndLegendreArchiveImport.lean#L67)

For Burau set \(M=E/2\) and \(B=\lfloor\sqrt M\rfloor\). The primitive physical radius is \(r=M-a\), \(1\le r\le M-3\), with odd \(a\). For a lower prime \(a\), \(\gcd(M,r)=1\) is equivalent to \(a\nmid M\). Every composite upper mirror surviving all proper divisors through \(B\) is a rough semiprime with both factors above \(B\), since \((B+1)^3>2M\). Thus such mirrors belong to the obstruction catalogue \(S\) for the primitive screened carrier \(R\). These assertions concern the physical carrier and keep the catalogue separate from the witness set. In every tile with endpoints \(\ell<h\), use the same inserted anchors \(\ell,h\) for both sets and put actual interior radii strictly between them. If the anchored \(S\) gap is wider than every anchored \(R\) gap, there is an \(R\) site inside that open gap of \(S\). It supplies a pure witness. The analogous energy sufficient condition uses \(\mathcal E_R<D_S^2\) on the specified anchored domain. The two strict tests include equality among their binding boundaries. [Burau anchored max-gap and energy theorems](../../Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean#L307)

## Verified finite domains

- **B4-T1** covers full strict A.7 frames at \(10!\)–\(14!\) for \(\Delta=5{,}040\) and at \(11!\)–\(13!\) for \(\Delta=40{,}320\). The \(14!\) wider frame uses 128 evenly spaced physical targets per Mod-12 rail, including its first and last target. Both \(14!\) runs use \(K=0,\ldots,14\). The growing-cutoff cases cover \(R=2,3,4,5\) on six rails at each of five scale points. The fixed-bank ratchet covers both reset widths \(40{,}320,120{,}960\) at \(10!\)–\(13!\). [T1 prospective receipt](b4_t1_prospective.json) · [T1 independent audit](b4_t1_audit.json)
- **B4-T2** covers 24 centered whole shells at each of the five square-root scales \(10^4,10^5,10^6,10^7,10^8\). The odd prime-power lists refer to those exact clips and the ambient threshold uses the ambient H1 width on the same tested clip. [T2 prospective receipt](b4_t2_prospective.json) · [T2 independent audit](b4_t2_audit.json)
- **B4-T3** covers six physical target residues at each of \(10^6,10!,10^7,11!,5\cdot10^7,10^8\). The common odd half includes its prime-3 header separately. The fixed Mod-35 moment sequences use 60 and 96 sites and include the common center target. The Burau tests cover all 2,310 and 30,030 radius tiles, with endpoint anchors and terminal clips retained, on each of the six rails at \(10^7,10^8\). [T3 prospective receipt](b4_t3_prospective.json) · [T3 independent audit](b4_t3_audit.json)
