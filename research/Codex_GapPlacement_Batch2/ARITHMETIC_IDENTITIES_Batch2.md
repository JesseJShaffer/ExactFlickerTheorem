# Batch 2 arithmetic identities and finite certificates

## All admissible parameters

These statements apply at arbitrary scale under their stated hypotheses. The right endpoints of numerical experiments appear separately below.

### H1 guarded incidence, Extremis reset carriers, and the OMC ledger

For a physical integer \(b\ge 2\), a proper \(p\)-strike has \(p\mid b\) and \(b\ge p^2\). Split those strikes into the early primes through \(z\), the middle primes \(z<p\le c\), and the high primes \(p>c\) through the square-root horizon. Write \(R_z\) for the indicator of survival through the early primes, \(A\) and \(B\) for the middle and high **distinct** strike counts. On H1's wide band with \(z=\lfloor B_{\max}^{1/4}\rfloor\), and on its open cubic shell specialization, the prime indicator is
\[
I(b)=R_z(b)(1-A(b))(1-B(b)).
\]
The expansion gives rough mass minus raw guarded strike mass plus guarded middle–high incidence mass. The fourth-root cutoff limits each rough integer to three prime factors with multiplicity. The wide-band geometry and proper square onsets give the H1 split needed for pointwise equality. The source keeps prime self-hits at \(b=p\), and the odd-carrier replay treats the prime 2 separately when present. [H1 Lean source](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L273)

For a clipped odd carrier \(C\), let \(L\) and \(U\) be the lower and mirrored upper survivor sets on that same carrier. Then \(A_{\rm miss}=L\setminus U\), \(CC=C\setminus(L\cup U)\), \(W=|L\cap U|\), and
\[
|L|=|A_{\rm miss}|+W,\qquad W=|L|+|U|-|C|+|CC|.
\]
Partitioning \(L\cap U\) by \(a\bmod4=1,3\) yields \(\sum_{a\in L\cap U}\chi_4(a)=2W_1-W\). The entries retain the orientation of the physical lower endpoint \(a\). The raw overlap count \(AB\) retains all distinct bipartite incidences. A composite's LPF owner is its least guarded strike, and its GPF is determined by its full factorization. Each owner partition assigns one owner per composite. Raw incidences retain their own multiplicity.

For an even anchor \(H\), even \(\Delta>0\), and even frame width \(V>3\Delta\), take \(2\Delta+1\le a\le V-\Delta-1\) and \(H+2\le E\le H+\Delta\). Subtraction gives
\[
H-V+\Delta+3\le E-a\le H-\Delta-1<H .
\]
This is the strict A.7 clipping used by the reset. The six physical target phases \(0,2,4,6,8,10\bmod12\) yield respectively \(W{-}{+},W{+}{+},W{-}{-},W{-}{+},W{+}{+},W{-}{-}\) on the centered unit rails.

### H1 box and Gram identity, and H4 signed transfer

For known lower donors \(D\), \(F=\{E_0+sj:0\le j<N\}\), and the H1 guard \(I\), write \(M_j=\sum_{a\in D}I(E_0+sj-a)\). Finite sum exchange gives
\[
S=\sum_{a\in D}\sum_{j<N}I(E_0+sj-a),\quad
Q=\sum_{a,a'\in D}\sum_{j<N}I(E_0+sj-a)I(E_0+sj-a'),\quad
D(M)=NQ-S^2 .
\]
For \(T(X)=\sum_{j<N}M_jX^j\), the central coefficients of \(T(X)\sum_{j<N}X^j\) and \(T(X)X^{N-1}T(X^{-1})\) are \(S\) and \(Q\). Ordinary polynomial multiplication of the two physically centered odd-arm carrier vectors encodes \(T\) after the phase selection and clip. Every coefficient of a nonnegative product is at most \(\min(L_1,L_2)\max(C_1)\max(C_2)\), where \(L_i\) are lengths and \(C_i\) are the coefficient lists. Choosing an integer-packing radix strictly above this value gives exact coefficients by carry-free multiplication.

For any decomposition \(M=\sum_d P_d+B\), set
\[
D(X,Y)=N\sum_jX_jY_j-\Big(\sum_jX_j\Big)\Big(\sum_jY_j\Big).
\]
Bilinearity gives \(D(M)=\sum_dD(P_d)+2\sum_{d<e}D(P_d,P_e)+D(B)+2D(\sum_dP_d,B)\). It applies after every phase restriction. The clipped remainder includes conductors outside the retained complete-class projection and incomplete guarded phases. Its signed covariance is retained exactly in Batch 2. Replacing its covariance by \(\lceil\sqrt{D(P)D(B)}\rceil\) gives a second, conservative upper bound by Cauchy–Schwarz.

For \(S_{\rm lo}\le S\) and \(V_{\rm hi}\ge D(M)\), every \(M_j\) satisfies
\[
M_j\ \ge\ \left\lceil\frac{S_{\rm lo}-\sqrt{(N-1)V_{\rm hi}}}{N}\right\rceil .
\]
Indeed the centered values sum to zero, so Cauchy–Schwarz applied to the other \(N-1\) entries bounds a single shortfall. The singleton case reduces to \(M_0=S\). The floor applies to nonempty phases. When counts are integral, replacing the square root by its integer floor before the outer ceiling gives the same result, since the adjustment is less than \(1/N\).

For integer-scaled \(P,B\), let \(x_j=NP_j-\sum P\), \(y_j=NB_j-\sum B\), and \(S=\sum(P+B)>0\) at the same scale. The exact centered fourth numerator is
\[
\sum_j(x_j+y_j)^4=\sum x_j^4+\sum y_j^4+4\sum x_j^3y_j+6\sum x_j^2y_j^2+4\sum x_jy_j^3 .
\]
A fourth numerator below \(S^4\) guarantees positivity at every index. H4's sufficient bound replaces it by \(8(\sum x_j^4+\sum y_j^4)\). For the second-moment transfer, the corresponding sufficient bound is \(2(N-1)(D(P)+D(B))<S^2\). Equalities need the appropriate non-strict floor calculation. The strict transfer tests use \(<\). A common positive denominator preserves the sign and both comparisons. [H4 Lean source](../../Goldbach/Research/PairedContinuation/ExtremisResetGuardedMomentTransfer.lean#L269)

For a nonempty donor bank and prime \(p\ge 5\), \(c_p(t)=p[p\mid t]-1\). If \(h_p(u)\) counts donor residues \(a\equiv u\bmod p\), the local upper exclusion factor normalized by \(1-1/p\) is exactly
\[
\frac{1-h_p(E\bmod p)/|D|}{1-1/p}
 =1-\frac{\sum_{a\in D}c_p(E-a)}{|D|(p-1)} .
\]
Uniform exposure on the nonzero residues yields \(1+c_p(E)/(p-1)^2\). Multiplying these factors through a finite conductor cutoff defines the lower-bank Ramanujan model used here. The local formula is exact for that histogram. Treating the product as a prediction of \(M\) is a separate finite experiment.

### Dense edge periods, shell jumps, and H5 stitching

On a full integer interval of width \(W\), distinct \(p,q\) have at least \(\lfloor W/(pq)\rfloor\) common hits by Euclidean division. To count proper odd hits in \([\ell,h]\), first clip to \(\max(\ell,p^2,q^2)\), take the first odd multiple of \(pq\) in the clip, then step by \(2pq\). The number of active odd hits is zero for an empty progression. Applying the early wheel to those odd hits gives the exact guarded mass. For example \(c=20\) gives \([7601,9260]\) and \(pq=11\cdot53=583\le1{,}660\). The hits \(8162,8745\) contribute zero guarded mass because the odd carrier discards \(8162\) and the rough wheel discards \(8745\). The lower bound on prime count follows by omitting the nonnegative sparse edge mass from the H1 expansion. With first subscript \(c\), the wide-band length is \(4c^2+3c\) exactly.

For \(S\ge1\) and integer \(p\ge2\), let \(A_p(S)\) count all integer \(p\)-multiples in the open square shell. Euclidean division gives
\[
pA_p(S)=2S+(S^2\bmod p)-(((S+1)^2-1)\bmod p).
\]
The residual has period dividing \(p\). For prime \(p\) its period sum is zero. Over \(S\bmod p\), shift \(S\) by one and subtract one from each square residue. Exactly one zero residue wraps by \(p\). Proper onset and the early wheel are applied separately in the H1 count.

For \(B\ge1\), the \(p\)-valuation of \(L_B=\operatorname{lcm}(1,\ldots,B)\) counts all exponents \(k\ge1\) with \(p^k\le B\). Partition into \(k=1\), even \(k\), and odd \(k\ge3\). This proves
\[
L_B=P_B L_{\lfloor\sqrt B\rfloor} O_B,\qquad \log L_B=\psi(B).
\]
Here \(P_B=\prod_{p\le B}p\) and \(O_B=\prod_{p^k\le B,\ k\ge3\ {\rm odd}}p\), counting each power separately. On every open shell \(S^2< n <(S+1)^2\), the square-root factor cancels. For an inclusive clip \([\ell,h]\) inside such a shell, the jump is the ratio at \(h,\ell-1\). It is the product of the guarded prime sites and odd proper prime-power factors in the clip. Taking its logarithm gives the corresponding exact difference of \(\psi\). Both square seams lie outside the open shell. [GRH14 Lean source](../../RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean#L200)

An ordered disjoint physical partition of a finite interval yields a stitched carrier after slicing every block on the same global rail. For each nonempty slice retain its first point, last point and internal maximum successive difference. A successive difference of the full carrier is internal to one slice or is the difference from the last point of one nonempty slice to the first point of the next nonempty slice. Adjacent empty slices carry the previous endpoint forward. A run of several seams crossed by one pair contributes one gap. This proves the finite maximum by taking the maximum over the local and crossing lists. Leading and trailing empty rail ticks are included separately for full-window occupancy. At any qualifying first-incidence search, an earlier wheel-eligible candidate is resolved by checking the guarded interior and both endpoints on the same rail.

### #151 mixed radix, reciprocal denominator, depth, and Gaussian poles

Let \(u/v\) be reduced with \(v>0\), and take any positive integral anchor \(P\). Euclidean division writes \(Pu=vQ+r\) with \(0\le r<v\). For integral radix \(x\ge1\) put \(xr=vd+r'\), so \(0\le d<x\). Substitution proves \(P'=xP\), \(Q'=xQ+d\), \(0\le r'<v\), and \(P'u=vQ'+r'\). Termination is exactly \(v\mid P\). This proves the bridge to the canonical Euclidean fraction view for every radix schedule below. [#150 Lean source](../../Topologies/EuclideanFractionSignatures.lean)

- Factorial \(P=N!\), \(N\ge1\), terminates at the least \(N\) satisfying all factorial valuations. For \(v=1\) the depth is \(1\) on this indexing.
- Primorial and Squarorial use successive prime and prime-square radices. Every exponent must fit the schedule's cap of \(1\) or \(2\) respectively, and the largest required prime gives the first terminal anchor. The empty denominator support terminates at the initial anchor \(1\).
- The half-factorial K-orial schedule \(P=N!/3!\), \(N\ge3\), subtracts \(v_p(3!)\) from the factorial capacity. Its depth is the least \(N\) with \(v_p(N!)\ge v_p(v)+v_p(3!)\) on the support of \(v\). The first four radices give \(4\cdot5\cdot6\cdot7=840\). Other initial products or finite K-orial windows use the same divisibility rule with their actual valuation budgets.

Let \(a\) be prime, \(b\ge a\), \(b=a^e u\) with \(a\nmid u\), and \(d=\operatorname{den}((a+b)/(ab))\). For \(q\ne a\), \(v_q(d)=v_q(b)\), because each \(q\mid b\) with \(q\ne a\) is coprime to \(a+b\). At \(a\) the exact exponent is
\[
v_a(d)=
\begin{cases}
1,&e=0,\\
1,&e=1,\ a\nmid 1+u,\\
0,&e=1,\ a\mid 1+u,\\
e,&e\ge2.
\end{cases}
\]
For \(e\ge2\), \(a+b=a(1+a^{e-1}u)\) has valuation exactly 1. For \(e=1\), the numerator valuation is \(1+v_a(1+u)\), capped at 2 by the denominator before reduction. For odd prime \(a\) and odd \(b\ge a\) the **maximum** prime exponent of \(d\) equals that of \(b\) in all four cases. The canceled \(e=1\) case still has \(u>1\), so its remaining support carries the maximum. At \((a,b)=(5,45)\) this yields \(d=9\), carrying exponent 2 at 3. The even diagonal \((2,2)\) gives \(d=1\) and maximum exponent 0, while the odd prime diagonal gives \(d=a\). The ordering excludes the empty upper support \(b=1\).

For this same odd domain set \(K(v)=\min\{N\ge1:v\mid N!\}\).
Then \(K(d)=\max\{a,K(b)\}\) if \(a\nmid b\), and \(K(d)\le K(b)\) if \(a\mid b\). In all cases
\[
K(d)=b\quad\Longleftrightarrow\quad b \text{ is prime}.
\]
For prime \(b>a\) the exponent law retains \(b\), and the odd diagonal retains \(a=b\). For odd composite \(b\), each prime power factor \(p^e\) has \(K(p^e)\le pe\). When \(e=1\) it is a proper factor, and when \(e\ge2\), \(pe<p^e\) for odd \(p\). Thus \(K(b)<b\). Also \(a<b\) since \(b\) is composite.

The tight upper-factor baseline for two distinct primes \(b=pq\), \(p<q\), is \(K(b)=q\), so \(K(b)/b=1/p\). This is at most \(1/5\) on the coupled unit arms and is \(1/3\) for \(b=21\). For \(b=q^2\) and \(b=q^3\), the respective baselines are \(2/\sqrt b\) and \(3/b^{2/3}\), from the factorial valuations for odd \(q\). At \(q=2\), the boundaries are \(K(4)=4\) and \(K(8)=4\). Reciprocal-denominator upper bounds take the maximum of the baseline and \(a/b\). The surviving lower factor yields \(K(d)/b=29/35,\ 101/121,\ 109/125\) for \((29,35),(101,121),(109,125)\), respectively. For \(a=5\), \(b=2023=7\cdot17^2\), \(K(d)=34>17=\operatorname{GPF}(b)\) from the upper prime power.

For \(M=(a+b)/2\), \(r=(b-a)/2\), the arithmetic mirror is \(M^2-r^2=ab\). For odd prime \(q\) dividing \(M^2+r^2\), it divides the mirror exactly when it divides both \(M,r\). This follows by adding and subtracting the two norms modulo \(q\). A primitive pole has \((r/M)^2=-1\bmod q\), hence \(q\equiv1\bmod4\). Common-coordinate poles are included by factoring \(\gcd(M,r)^2\). The harmonic depth criterion then classifies prime and composite mirrors for every pole on the stated odd lower-prime domain.

### Truncated owner capacity and deterministic replay

At a rough donor mirror use \(B=B_0+B_{\rm tail}\), with \(B_0\) through a chosen cutoff. Subtracting the tail changes the truncated expression by \(-(1-A)B_{\rm tail}\). A loss can occur only at \(A=B_0=0\), where H1 bounds \(B_{\rm tail}\) by 1. Therefore subtracting an upper bound on the number of such tail-hit mirrors gives a lower bound on witnesses. For each tail conductor \(q\), enumerate or count cofactors in \([\max(q,\lceil\ell/q\rceil),\lfloor h/q\rfloor]\). The odd progression count bounds cofactor capacity. Retaining the exact clipped lower-bank wheel and taking a union of reachable clean mirrors gives a sharper capacity. This raw union debit and the independent disjoint LPF assignment each have their own ledger.

For a fixture with odd lower endpoint \(P\) and even \(g\), select the first \(k\) known backward primes per residue class mod 210 within \([P-\min(P-3,2g),P]\), descending from \(P\). The rule uses only this backward bank and the supplied width. For each shift \(t=0,\ldots,g/2-1\), a chosen \(b\) supplies a witness exactly when \(a=3+2t+P-b\) survives its proper divisor screen. The coordinates satisfy \(a+b=P+3+2t\). Coverage is a finite property of the selected bank and shifts.

## Verified finite domains

- **B2-T1.** Strict A.7 reset frames at \(10!,11!,12!,13!\), all six target families and three centered couplings. Tested \(\Delta=120,720,5040\) at each anchor and \(40320\) at \(11!,12!\). The coefficient-box certificate uses the complete clipped H1 guard, phase residues and exact signed covariance. The \(10!\) clip has \(V=70{,}620<3\cdot40{,}320\). The \(13!\) replay uses the smaller specified widths and its full H1 clip. The prospective \(S_{\rm lo}\) and \(V_{\rm hi}\) equal the audited values on the recorded cells. [T1 prospective receipt](b2_t1_prospective.json) · [T1 audit](b2_t1_audit.json)
- **B2-T2.** Every wide band \(20\le c\le464\), cubic shells \(C=1,\ldots,200,300,464,1000\), five main Legendre windows plus the odd-power fixture at \(S=11\), through the \(S=10^6\) block and all seven physical carrier prefixes through \(10^8\). Counts use H1 and the independent audit uses a separate segmented full-integer sieve. [T2 prospective receipt](b2_t2_prospective.json) · [T2 audit](b2_t2_audit.json)
- **B2-T3.** Harmonic tuples \(a\) odd prime, \(a\le b\) odd and \(a+b\le40{,}000\). For depth and poles, the six pivots ending at each of \(10^3,10^4,10^5\) cover every even target phase, with \(5\le a\le M\) prime and \(b=2M-a\). Off-coupling mirrors with \(3\mid b\) have their own distributions. Four mixed-radix schedules were replayed on these denominators. Tiles of lengths \(2{,}310\) and \(30{,}030\) were checked at the first target in each factorial phase through \(12!\), with the six original \(10!\) T2C tiles also replayed. Stencil receipts separate Batch 1's 33 fixtures and the 53 catalogue records of even gap widths through \(P=2{,}614{,}941{,}710{,}599\). [T3 prospective receipt](b2_t3_prospective.json) · [T3 audit](b2_t3_audit.json) · [PrimePages catalogue](https://t5k.org/notes/GapsTable.html)
