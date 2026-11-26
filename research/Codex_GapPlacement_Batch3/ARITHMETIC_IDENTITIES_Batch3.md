# Batch 3 arithmetic identities and finite certificates

## All-scale proved identities

### H6 — Compulsory crossing credit on a guarded carrier

Let \(D\) be the known lower prime bank and \(F=F_K(E)\) its survivors after the proper square-onset screen through \(7\) and the first \(K\) tail conductors. For each remaining conductor \(p_i\) define
\[
S_i=\{a\in F:p_i\mid E-a,\ E-a\ge p_i^2\},\qquad
m(a)=\sum_i [a\in S_i].
\]
Then \(U=\sum_i|S_i|=\sum_a m(a)\), \(P_j=\sum_a\binom{m(a)}j\), and \(P_j=\sum_{i_1<\cdots<i_j}|S_{i_1}\cap\cdots\cap S_{i_j}|\) by counting each choice of \(j\) striking conductors once. With the full square-root conductor horizon and \(E-a\ge2\), \(W=|\{a\in F:m(a)=0\}|\) is the pure PA–PA count. Each legitimate proper divisor is accounted for by its unique ray and the sieve preserves the prime at its own coordinate \(p_i\).

In the ordered strike union, the first hitting ray at a site pays one strike and each later hitting ray can credit one. At a site removed by the first \(K\) rays of the carrier before anchor filtering, \(m_0(a)\ge1\) and exactly \(m_0(a)-1\) later strikes have that earlier anchor. Thus the ordered anchor credit adds \(m_0(a)-1\) to the original contribution \(1-m_0(a)\), leaving zero there. All other sites keep their original multiplicity. This proves the BS-1 equality with the prefiltered linear bound \( |F_K|-U_K\).

For any integer \(R\ge1\) with \(m(a)\le R\) everywhere,
\[
R W\ge R(|F|-U)+2P_2,\qquad W\ge |F|-U+P_2-P_3.
\]
For \(m>0\), the scaled pairwise contribution is \(R(1-m)+m(m-1)=(m-1)(m-R)\le0\). Its slack vanishes at \(m=1\) or \(m=R\). The depth-three contribution is \(-\binom{m-1}{3}\), with the binomial zero for \(1\le m\le3\). Both give the correct value at \(m=0\). The ceiling of the pairwise rational is a valid integer count bound. The product of the smallest \(r\) available distinct conductors gives a safe cap, since any \(r\) distinct strike primes divide \(E-a\). The empty carrier has all counts zero, and the covariance formula below uses \(|F|>0\).

As the anchor list grows, the retained sites keep their previous tail multiplicity, since each newly anchored strike removes its site. The raw pairwise contribution on any removed site is nonpositive at the old valid cap. A nonincreasing cap raises the coefficient of the pair credit on the retained sites. The certified pairwise rational and its ceiling are therefore nondecreasing with the anchor count for nested primorial caps. Depth three is also nondecreasing under the same removal because its contributions at the removed sites are nonpositive.

Write \(A_{ij}=|S_i||S_j|\) and \(C_{ij}=|S_i\cap S_j|\). The exact rational before the ceiling is
\[
|F|-U+\frac{2P_2}{R}
=\underbrace{|F|-U+\frac{2\sum_{i<j}A_{ij}}{R|F|}}_{\rm compulsory\ main}
+\underbrace{\frac{2}{R|F|}\sum_{i<j}(|F|C_{ij}-A_{ij})}_{\rm desynchronization}.
\]
Any partition of the pair index set splits both sums exactly. In particular, one partition uses \(p_i p_j\le W_{\rm clip}\) on the physical width. For the other partition let \(p_*\) be the first remaining conductor and \(u\) the physical upper cap. Assume every prime smaller than \(p_*\) has been removed from the upper values, as happens when their proper guards are active throughout the prefiltered carrier and those rays have been screened. A crossing with \(p_i<p_j\) has \(b=p_i p_j t\) and \(b\ge p_j^2\). Hence \(t>1\). Every prime divisor of \(t\) is at least \(p_*\), so \(p_i p_j\le b/p_*\le u/p_*\). The sparse rough-cofactor intersection sum is zero and its covariance is the negative of its nonnegative reference term. The dense term retains its independently measured sign. If an unscreened factor \(t<p_*\) is allowed, or the proper onset is dropped and \(b=p_i p_j\) is admitted, the zero sparse-intersection argument changes.

On the fixed odd physical carrier, write \(P_{\rm low}\) and \(P_{\rm up}\) for the two survivor sets, \(A_{\rm miss}=P_{\rm low}\setminus P_{\rm up}\), and \(CC=W_{\rm win}\setminus(P_{\rm low}\cup P_{\rm up})\). Then
\[
|P_{\rm low}|=W+|A_{\rm miss}|,\qquad W=|P_{\rm low}|+|P_{\rm up}|-|W_{\rm win}|+|CC|.
\]
The chiral term is \(2|\{a\in P_{\rm low}\cap P_{\rm up}:a\equiv1\bmod4\}|-W\). Every miss belongs to one least-prime owner and one greatest-prime owner. The LPF and GPF loads each sum to \(|A_{\rm miss}|\). The raw multiplicity and the pair and triple overlaps remain separate numerical objects.

### H4b — Box and signed Gram transfer

For an even anchor \(H\), even clip width \(V\), and \(V>3\Delta\), the Batch 2 strict A.7 lower interval is \([2\Delta+1,V-\Delta-1]\). With even \(E\in[H+2,H+\Delta]\) its upper mirrors lie in \([H-V+\Delta+3,H-\Delta-1]\). These bounds follow by subtraction at the extrema. In the \(v2\) clip, the lower interval is \(D<a\le(H+2)/2\) with \(D=(N-1)!\) and \(H=N!\). The mirrors satisfy \(a\le E-a<H\), including equality at the permitted midpoint.

On an H1 band or cubic shell, the complete proper guard with early survival \(R_z\), middle count \(A\), and high count \(B\) satisfies \(I=R_z(1-A)(1-B)\). For a physical phase cell \(E_j=E_0+sj\) of size \(n\), \(\sum_j W(E_j)=\sum_{a\in D}\sum_j I(E_j-a)\). The squared sum uses the donor pairs in the same clip. Equivalently the convolutions of the finite donor and guarded upper vectors produce the same coefficients, and the coefficient-box method groups these into the requested stride phases. [H1 exact band and shell](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L273)

For any integer sequence \(x_j\), put \(S=\sum x_j\), \(D=n\sum x_j^2-S^2\), and \(Q_4=\sum (nx_j-S)^4\). Since the centered terms sum to zero, Cauchy–Schwarz gives \((nx_j-S)^2\le(n-1)D\). A single term in the centered fourth sum also gives \(|nx_j-S|\le Q_4^{1/4}\). The resulting integer LS2 and M4 floors are
\[
\left\lceil (S-\sqrt{(n-1)D})/n\right\rceil,\qquad
\left\lceil (S-Q_4^{1/4})/n\right\rceil .
\]
Integer roots inside the ceilings preserve the floors. The singleton case returns its unique value. Each bound applies to arbitrary signed data, so it can act on the numerator \(R(|F|-U)+2P_2\) before dividing by \(R\) and taking the final ceiling. Taking minima over nonempty phase children yields a common floor. The exact native H1 sequence and the weaker compulsory-crossing sequence retain their own separate floors.

For two signed sequences \(x,y\) of equal size, \(D(x+y)=D(x)+D(y)+2(n\sum x_jy_j-\sum x_j\sum y_j)\). The clipped Gram test keeps the centered cross term. The box average of the desynchronization rational is \(|J|^{-1}\sum_{E\in J} 2(|F_E|P_2(E)-\sum A_{ij}(E))/(R|F_E|)\). Its denominators follow the actual phase sites. The box average of a rational and the average of its pointwise ceilings are distinct quantities linked by the ceiling of the rational at each target.

### H5 — Seam, first-incidence, and GRH14 identities

Given a finite ordered physical partition and a common rail, retain optional first and last prime positions in each block. A pair of successive positions in the full rail belongs to one block or joins the last position of one nonempty block to the first of the next nonempty block. An arbitrary run of empty clips carries the previous last position unchanged to that next nonempty block. A pair contributes once even if it spans several seam coordinates. The finite gap maximum is the maximum over the two lists, with zero as the convention for empty gap lists. Initial and terminal rail ticks enter the finite full-window occupancy cap.

If \(L,R\) are successive occupied rail ticks and a width \(w>0\) is specified in rail units, starts \(t\) with \(L\le t\le R-w\) have an empty open interval \((t,t+w)\) in that rail. The prefix preceding its first occupied tick follows the same rule with a virtual first rail start. Periodic wheel endpoint admissibility can be summed there by quotient and remainder. Guarded prime self-headers supply the small wheel primes. When both endpoints are guarded survivors, the pair is exactly one of the successive pairs. The first such pair is the first incidence for that width on the chosen prefix.

For an open square shell \((s^2,(s+1)^2)\), Euclidean division gives \(p N_p=2s+(s^2\bmod p)-(((s+1)^2-1)\bmod p)\). This is the period-\(p\) raw sawtooth numerator. The guarded strikes apply the square-onset and roughness restrictions separately. On a physical block of width \(W\), primes \(p,q\) with \(pq\le W\) have a raw full-integer period inside the block. Odd phase, proper onset and the early wheel can remove all such intersections. Summing only the actual guarded dense incidence gives a valid floor by omitting the nonnegative sparse incidence. The threshold may use the chosen clip length or the ambient H1 width while summing on the same clipped domain.

For \(L_B=\operatorname{lcm}(1,\ldots,B)\), the valuation of \(p\) counts \(p^j\le B\). The terms \(j=1\), even \(j\), and odd \(j\ge3\) respectively give \(P_B\), \(L_{\lfloor\sqrt B\rfloor}\), and \(O_B\). Thus \(L_B=P_BL_{\lfloor\sqrt B\rfloor}O_B\) and \(\log L_B=\psi(B)\). In an open shell the square-root factor is constant. The exact jump there is the product of the prime sites and one \(p\) per odd proper prime-power event. The equality boundaries \(p^j=B\) belong to the inclusive anchor. Square seams belong outside the open shell. [GRH14 factorization and open-shell jump](../../RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean#L200)

### #151b — Five schedules and harmonic depth

For a reduced fraction \(u/d\) with \(d>0\), write \(Pu=dQ+r\), \(0\le r<d\). For each positive integer radix \(x\), write \(xr=dt+r'\). Then \(P'=xP\), \(Q'=xQ+t\), \(0\le t<x\), and \(P'u=dQ'+r'\). A schedule terminates at exactly the first anchor divisible by \(d\). For the prime power schedules \(p_m\#,(p_m\#)^2,(p_m\#)^3\), the cap is respectively 1, 2, 3, and the largest prime in the denominator supplies the first terminal prime whenever the cap holds. The unit denominator terminates at the initial anchor. The factorial uses the least \(N\ge1\) with \(v_p(N!)\ge v_p(d)\) for every \(p\). The half-factorial uses the least \(N\ge3\) with \(v_p(N!)\ge v_p(d)+v_p(3!)\) on the support of \(d\). Its first four radices give \(4\cdot5\cdot6\cdot7=840\). [Canonical Euclidean signatures](../../Topologies/EuclideanFractionSignatures.lean)

Let \(a\ge3\) be an odd prime, \(b\ge a\) odd, \(b=a^e u\), \(a\nmid u\), and \(d=\operatorname{den}((a+b)/(ab))\). All primes \(q\ne a\) retain \(v_q(b)\) in \(d\). At \(a\) the reduced exponent is 1 for \(e=0\), 1 for \(e=1\) with \(a\nmid1+u\), 0 for \(e=1\) with \(a\mid1+u\), and \(e\) for \(e\ge2\). This follows by subtracting the lesser of the valuations of \(a+b\) and \(ab\). In the exceptional case \(u\ge a-1>1\) and the remaining support still carries the maximum exponent. In every case \(\max_q v_q(d)=\max_q v_q(b)\). In particular, the primorial terminates exactly for squarefree \(b\), the squarorial exactly for maximal exponent at most 2, and the cuborial exactly for maximal exponent at most 3. The odd prime diagonal has \(d=a\). The even diagonal \((2,2)\) gives \(d=1\). At \((5,45)\), the factor 5 cancels twice and \(d=9\).

For \(K=K_{\rm Factorial}\), \(K(d)=b\) if \(b\) is prime, including the odd prime diagonal. For distinct primes the upper factor has \(K(b)=b\), and the lower factor has depth at most \(b\). For odd composite \(b\), each prime power \(p^e\mid b\) has depth at most \(pe\). Its depth is below \(b\) since \(p<b\) if \(e=1\), and \(pe<p^e\) for odd \(p\) if \(e\ge2\). The possible extra denominator factor \(a<b\) has depth \(a\). Thus \(K(d)<b\) for every composite \(b\). The joint selector \(K(d)=b\) and primorial termination has exactly the same truth set. Primorial termination alone accepts squarefree composite values. The Half-Factorial depth has its own threshold. For \((a,b)=(5,9)\), the denominator 45 has factorial depth 6 and half-factorial depth 9.

### Deterministic stencil and exact minimum span

Fix an odd anchor \(P\), supplied even width \(g\), and quota \(k\) on each residue mod 210. Sort the backward bank by distance \(d=P-b\) and retain the first \(k\) representatives per residue. Restricting this ordered list to distance at most \(L\) gives the same selection as first clipping the original bank to \(L\), then selecting by quota. The bank is nested as \(L\) grows. At shift \(j=0,\ldots,g/2-1\), a kept donor witnesses \(E=P+3+2j\) exactly when \(a=3+2j+d\) survives proper divisor screening. Let \(d_j\) be the first witness distance for shift \(j\) within a reference span. When every \(d_j\) exists, the exact minimum common span on that ordered bank is \(\max_j d_j\). Over a finite catalogue the least common scale factor is \(\max_{\rm records}(\max_j d_j)/g\), provided each binding span lies within the selected reference domain. The real scale is tested with the inclusive integer clip \(\lfloor\alpha g\rfloor\). Chiral signs use the actual translated lower \(a\). The compulsory crossing inequality applies to the donor stencil with the small-arm strike multiplicities and an appropriate \(R\).

## Verified finite domains

- **T1** covers the strict A.7 clips at \(10!,11!,12!,13!\) for \(\Delta=5{,}040\), and at \(11!,12!,13!\) for \(\Delta=40{,}320\). At \(10!\), \(W_{\rm ext}=70{,}620<3\cdot40{,}320\) excludes that A.7 clip. The full \(10!\) \(v2\) clip covers all 105 Mod-210 phases and every even target in its stated domain, with exact Mod-12 and coupling margins. The larger H1 phase test uses \(\Delta=120{,}960\) at both \(12!\) and \(13!\). [T1 prospective receipt](b3_t1_prospective.json) · [T1 audit](b3_t1_audit.json)
- **T2** covers the seven carriers of \([3,5\times10^8]\) and a two-empty-clip seam fixture on R7 mod 12. The \(S=10^7\) H1 trial verifies 56 whole Legendre shells inside one ambient wide band with the two stated dense thresholds. Each prime-power list uses the exact physical shell endpoints. [T2 prospective receipt](b3_t2_prospective.json) · [T2 audit](b3_t2_audit.json)
- **T3** covers odd tuples \(a\) prime and \(a\le b\) with \(a+b\le40{,}000\) for the harmonic gcd and exception catalogue. The five-schedule mirror study evaluates the six pivots ending at \(10^3,10^4,10^5\), and it replays Batch 2's \(30{,}030\)-tile donor carriers. The stencil uses all 84 even-width PrimePages records in the current table through endpoint difference 1,854. Historical high-anchor lower-bank coordinates use the exact finite first-12-bases theorem after small guarded rays. The independent bracket audit uses segmented Eratosthenes strikes and certifies each remaining high-coordinate terminal site by compositeness witnesses or a checked Lucas certificate. [T3 prospective receipt](b3_t3_prospective.json) · [T3 audit](b3_t3_audit.json) · [PrimePages catalogue](https://t5k.org/notes/GapsTable.html) · [Sorenson and Webster, strong pseudoprimes to twelve bases](https://doi.org/10.1090/mcom/3134)
