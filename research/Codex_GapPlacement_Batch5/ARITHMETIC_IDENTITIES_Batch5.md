# Batch 5 arithmetic identities and finite certificates

## All admissible parameters

### Cubic exact debit and bare crossings

Let \(E\) be even, \(C\) an odd physical lower carrier of sites \(a\) with \(0<a<E\), and \(b=E-a\). Let \(F\) consist of the known prime \(a\) in \(C\) whose mirror \(b\ge2\) has no prime factor at most \(z=\lfloor E^{1/3}\rfloor\). On the Batch 5 carriers the upper prime is always greater than \(z\). The proper ray for \(p>z\) has \(p\mid b\) and \(p^2\le b\). Every composite surviving the early screen has exactly two prime factors \(p\le q\) with multiplicity, since \(b\le E<(z+1)^3\). At \(p<q\) only the \(p\)-ray has proper onset at \(b=pq\). At the inclusive onset \(b=p^2\), the same prime contributes one ray. Hence the guarded composite hits have multiplicity one. Their unique LPF and GPF are \(p,q\) and the guaranteed equalities are
\[
P_2=P_3=0,\qquad U=\sum_{z<p\le\sqrt E}|S_p|,\qquad W=|F|-U.
\]
Here \(W\) counts the survivors with both endpoints prime. The cubic identity holds on arbitrary such clips and also when \(F\) is empty. Ratios require \(|F|>0\).

Let \(p_*\) be the first available prime after the rough cutoff and \(L\le b\le u\). If distinct \(p_i,p_j\) divide a rough mirror and \(p_ip_jp_*>u\), then \(b=p_ip_j\). Indeed \(b=p_ip_jt\), and any \(t>1\) has a prime factor at least \(p_*\). There is at most one such \(a=E-p_ip_j\) in the carrier. The pair has no unguarded hit if the product is below \(L\) or above \(u\). A non-square hit is suppressed by the larger proper onset because \(p_j^2>p_ip_j\) when \(p_j>p_i\). In the cubic setting every unguarded pair in the common square-root horizon is sparse. The difference of the unguarded and guarded strike totals there equals the number of distinct bare hits. Extending the unguarded count to **all** prime factors gives \(2U-s\), where \(s\) is the number of screened squares. [Lean unguarded cap](../../Goldbach/Research/PairedContinuation/BitmapShearCompulsoryCrossingCredit.lean#L763)

For centered unit endpoints, the allowed source residues in the lower arm and the coupling are determined by \(E\bmod12\). The physical minor channel for a prime self-header, when included, is recorded in the exact carrier arithmetic.

| Target rail | Coupling | Allowed unit lower residues mod 12 |
|---|---|---|
| E00 | W-+ | 1, 5, 7, 11 |
| E02 | W++ | 1, 7 |
| E04 | W-- | 5, 11 |
| E06 | W-+ | 1, 5, 7, 11 |
| E08 | W++ | 1, 7 |
| E10 | W-- | 5, 11 |

The six-cardinality ledger uses the same physical odd carrier for both arms. Write \(P_{\rm low},P_{\rm up}\) for the two prime supports, \(A_{\rm miss}=P_{\rm low}\setminus P_{\rm up}\), and \(CC=C\setminus(P_{\rm low}\cup P_{\rm up})\). Then \(|P_{\rm low}|=W+|A_{\rm miss}|\) and \(W=|P_{\rm low}|+|P_{\rm up}|-|C|+|CC|\). The oriented Catalan sign is \(2|\{a\in P_{\rm low}\cap P_{\rm up}:a\equiv1\bmod4\}|-W\). Both LPF and GPF are separate unique owner maps. Raw multiplicities and their binomial moments count incidences.

### Discrete Abel and whole-interval envelopes

On the sorted guarded conductors \(p_1,\ldots,p_n\), write \(h_i=|S_{p_i}|\) and \(A_i=\sum_{j\le i}h_j\). Finite telescoping gives
\[
\sum_i h_iw_i=A_nw_n+\sum_{i<n}A_i(w_i-w_{i+1}).
\]
For nonnegative nonincreasing weights, a majorant on \(A_i\) gives a weighted upper bound. For constant weights all differences vanish. The specified \(w(p)=\log(E/z)/\log(E/p)\) increases on \(z<p<E\). The reciprocal decreases and is eligible for the upper-bound transfer. The signed Abel formula applies to both orientations. [Lean finite Abel and monotone transfer](../../Goldbach/Research/PairedContinuation/DiscreteAbelAndPincerCalculus.lean#L91)

For a nonnegative increasing \(\Phi(x)\) with \(\Phi(z)=0\), the ratio \(A(x)/(F_0\Phi(x))\) with \(F_0=|F|>0\) attains its positive supremum at a conductor jump. Between jumps \(A\) is constant. The same reduction locates the largest positive additive defect \(A(x)/F_0-\Phi(x)\). This gives an exact finite reduction over the entire real interval from \(z\) through \(\sqrt E\), including zero before the first jump. The two Batch 5 reference functions are
\[
\Phi_M(x)=\log\!\left(\frac{\log x}{\log z}\right),\qquad
\Phi_B(x)=\frac{\log\!\left(\frac{\log(E/z)}{\log(E/x)}\right)}{1+\log2}.
\]
The log comparisons use outward integer intervals. To enclose \(\log y\), scale \(y\) by powers of two into \([1,2]\), then sum the positive series for \(2\operatorname{atanh}((y-1)/(y+1))\) with directed integer rounding. The 36-term omitted tail is bounded by \(2(1/3)^{73}/(73(1-1/9))<2^{-96}\). Monotonicity encloses nested logs and quotients. This separates the exact witness ledger from its certified real benchmarks.

If \(p\mid E\), \(p\mid E-a\) implies \(p\mid a\), so a prime lower donor on that ray can only be \(a=p\). The dyadic ledger therefore keeps its actual resonant counts separate, and the supplementary discrete reference sums \(1/(p-1)\) over nonresonant conductors only. A uniform all-scale distribution bound on the latter channel is a separate target.

### Sliding cutoff and sieve-function comparison

For \(\alpha=m/n>0\) and \(z=\lfloor E^\alpha\rfloor\), use the integer equation \(z=\operatorname{iroot}_n(E^m)\). At \(R=\lceil1/\alpha\rceil-1\), \((z+1)^{R+1}>E\), so every rough mirror has at most \(R\) prime factors counted with multiplicity. Let \(m(a)\) count **distinct** proper strikes and \(P_j=\sum_a\binom{m(a)}j\). For \(m>0\),
\[
R(1-m)+2\binom m2=(m-1)(m-R)\le0 .
\]
At \(m=0\) this expression equals \(R\). Summing gives the BS-2 floor \(R W\ge R(F_0-U)+2P_2\) and its integer ceiling. Let \(A_d\) sum \(|S_i||S_j|\) over \(i<j\) with \(p_ip_jp_*\le u\). Guarded sparse crossings vanish, so
\[
M_d=RF_0(F_0-U)+2A_d,\qquad C_d=2(F_0P_2-A_d),\qquad
M_d+C_d=F_0[R(F_0-U)+2P_2].
\]
The identity supports an exact signed covariance test. Its right side is bounded by \(RF_0W\). At \(R=2\), the dense pair set is empty and \(C_d=0\). At other cutoffs a positivity assertion uses the actual clipped product and overlap terms. [H6 crossing identity](../../Goldbach/Research/PairedContinuation/BitmapShearCompulsoryCrossingCredit.lean#L815)

For dimension-one linear sieve normalization and \(1\le s\le3\), the upper function is \(F_{\rm JR}(s)=2e^\gamma/s\) and the lower function is zero up to \(s=2\), then \(f_{\rm JR}(s)=2e^\gamma\log(s-1)/s\). These are functions in a sieve estimate with distribution remainders. Batch 5 tests the main terms \(X V(z) f_{\rm JR}(s)\) and \(Y V(z) F_{\rm JR}(s)\), where \(X\) is the lower bank size, \(Y\) sums proper tail incidences before early screening, and \(V(z)=\prod_{2<p\le z,\ p\nmid E}(1-1/(p-1))\) is a reduced-residue density reference. Both compared bounds are checked on the measured finite carriers. A uniform estimate would require error control on the corresponding residue classes. The raw pre-screen comparator keeps resonant and self-header contributions in the exact source counts. [Jurkat and Richert](https://geodesic.mathdoc.fr/articles/10.4064/aa-11-2-217-240/) · [Iwaniec and Jiménez Urroz, linear-sieve normalization](https://journals.sns.it/index.php/annaliscienze/article/download/222/215/441)

For \(D=E^\beta\) the nominal level is \(s=\beta/\alpha\), and taking the integer cutoff gives \(s=\beta\log E/\log z\). At the nominal level \(f_{\rm JR}>0\) exactly when \(\alpha<\beta/2\) on these parameters. For a struck conductor \(p\), a level that spends a factor \(p\) on its residue has remaining ratio at least one precisely when \(p z\le D\). The exact threshold is \(\lfloor\lfloor E^\beta\rfloor/z\rfloor\). The receipt records all exact strikes and the raw pre-screen hits beyond that threshold. The alternative comparison charges the exact raw hit count there and keeps the nominal upper multiplier on the remainder. That comparison, too, retains the distribution requirements when taken outside the verified domain.

For the strict A.7 carrier on even \(H\), use \(2\Delta+1\le a\le V-\Delta-1\), \(V>3\Delta\), and \(H+2\le E\le H+\Delta\). Then
\[
H-V+\Delta+3\le E-a\le H-\Delta-1 .
\]
Every tested \(14!\) mirror is above its early square onset threshold for each of the three growing cutoffs. These clipped coordinates are separate from the T1 full-half carrier.

### H1 shell arithmetic and GRH14

On \(I_c=[(c-1)c^2+1,(c+1)^3-1]\), put \(z=\lfloor((c+1)^3-1)^{1/4}\rfloor\). Let \(T_z\) be early survivors and \(A,B\) the middle and high distinct proper-ray counts at a site \(b\in T_z\). H1 gives the pointwise prime indicator \((1-A)(1-B)\) on \(T_z\), with
\[
\pi(J)=|T_z\cap J|-\sum A-\sum B+P_{\rm dense}+P_{\rm sparse}.
\]
Edges are measured on the physical clip \(J\). A cutoff by either the full tested block width or the ambient band width gives a lower floor on \(J\) by retaining the corresponding exact observed guarded edges. [H1 Lean identity](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L273)

Write \(V=\prod_{p\le z}(1-1/p)\) including 2. The exact multiplicative references are \(M_T=|J| V\), \(M_A=M_T\sum_{z<p\le c}1/p\), \(M_B=M_T\sum_{c<q\le\sqrt{\max J}}1/q\), and \(M_{\rm dense}=M_T\sum_{pq\le W_{\rm amb}}1/(pq)\) over these two bands. The corresponding clip expression uses \(W_{\rm clip}\). Each signed discrepancy is the observed integer minus its exact rational expression. Integer floor and ceiling brackets carry the rational subtraction exactly. The code encloses finite reciprocal sums by rounding each \(2^{60}/p\) down and adding the number of terms for an upper bound. Prefix subtraction counts the candidate \(q\)'s on the correct side of each product cutoff. A second directed division encloses the pair terms with their \(p\) denominator. The receipts preserve the exact early product, support limits and order, integer outward bounds, and physical counts.

For a positive integer period \(pq\), the unguarded full-period contribution is \(\lfloor |J|/(pq)\rfloor\). Summing it on sorted bands can be done by counting thresholds \(k pq\le |J|\). Multiplication by the early wheel density is an exact rational reference for those complete periods. A partial period can contribute an actual guarded hit even when this full-period count vanishes. Its contribution depends on the physical quotient phase, odd carrier, square guard and early rough screen.

The valuation of \(p\) in \(L_B=\mathrm{lcm}(1,\ldots,B)\) counts \(p^k\le B\). Splitting the exponents into 1, positive even, and odd at least 3 gives \(L_B=P_B L_{\lfloor\sqrt B\rfloor}O_B\). The square-root factor cancels in the anchor ratio for each open square shell \(J=(s^2,(s+1)^2)\). An odd proper prime power adds one factor \(p\) in the exact anchor jump at its inclusive location. The prime factor component has the same independent shell mask. [GRH14 anchor decomposition](../../RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean#L200)

## Verified finite domains

- **B5-T1** uses all six Mod-12 rails at seven scale points through \(5\times10^8\). The 42 exact cubic targets and 35,334 conductor rows retain the guarded and unguarded values. The two envelopes cover all real prefixes up to the square-root horizon on each of these carriers. [Prospective receipt](b5_t1_prospective.json) · [Independent audit](b5_t1_audit.json)
- **B5-T2** uses the five requested exponent choices on twelve centers, with both nominal and integer-adjusted levels. The \(14!\) A.7 clip covers all 2,520 targets at \(\Delta=5,040\), and 32 evenly distributed targets per rail at \(\Delta=40,320\). There are 8,136 exact window bound rows and 36 direct independent window covariance checks. [Prospective receipt](b5_t2_prospective.json) · [Independent audit](b5_t2_audit.json)
- **B5-T3** uses 24 whole shells per matched center \(10^4,\ldots,10^8\) and the eight-shell \(3\cdot10^8\) spot check. The mask, moment floors, dense ratios, arithmetic discrepancies, and prime-power jumps belong to those exact clips. [Prospective receipt](b5_t3_prospective.json) · [Independent audit](b5_t3_audit.json)
