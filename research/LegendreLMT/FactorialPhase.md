# Factorial crests and same-source cancellation on a prescribed square shell

The later rational two-axis bound removes the two-large-factor sector. The reciprocal-prime estimate further reduces the signed sum to sources above \(N^{9/8}\). [Two-factor bound](TwoLargeSources.md) · [Remaining pointwise target](PointwiseTail.md)

Write \(L=N^2,\ U=N^2+2N,\ I_N=(L,U]\) and \(\vartheta(x)=\sum_{p\le x}\log p\). Natural logarithms measure the weights of exact factorial products. Every source and cofactor is assigned before summation. \(P,R,F,Q\) denote the prime, repeated-noncube, squarefree head-triprime and middle-quadruple counts on this shell. The required margin is \(M_N=P-R-2F-Q\). [Shell definitions and margin](ShellMargin.lean)

## The pointwise factorial identity

Take \(b_1=b_{30}=1,\ b_2=b_3=b_5=-1\), with all other coefficients zero. Set
\[
 w(j)=\sum_d b_d\lfloor j/d\rfloor,\quad a_j=w(j)-w(j-1),\qquad
 \mathcal K_N=\prod_d\left(\frac{\lfloor U/d\rfloor!}{\lfloor L/d\rfloor!}\right)^{b_d}.
\]
Each \(p^k\) in the factorials contributes \([w(\lfloor U/p^k\rfloor)-w(\lfloor L/p^k\rfloor)]\log p\). For \(N\ge2\) the first-power sources above \(U/6\) give exactly the prime weight on the shell. Define
\[
 H_N(j)=\vartheta(U/j)-\vartheta(L/j),\qquad
 E_N=\sum_{j\ge6}a_j H_N(j).
\]
Reordering finite physical pairs \((p,j)\) with \(L<pj\le U\) yields
\[
 \log\mathcal K_N=\vartheta(U)-\vartheta(L)+E_N+C_N,
\]
where \(C_N\) contains all \(k\ge2\) with their signs. This is an identity for the single specified shell.

For \(b=\lfloor\sqrt[3]U\rfloor\), \(|C_N|\le2b\log U\). Each \(p\le b\) contributes at most \(\lfloor\log_p U\rfloor\log p\). A contributing \(p>b\) has only its square in the powered sum. Its phase change gives a physical \(jp^2\in I_N\) with \(j=\lfloor U/p^2\rfloor\le b\). The kernel proves \(p=\lfloor\sqrt{\lfloor U/j\rfloor}\rfloor\), so each such \(j\) occurs at most once. The full source cutoff for recognizing composite shell rows is \(\lfloor\sqrt U\rfloor=N\). [Square-phase injection](ShellMargin.lean)

Let \(A=-\sum b_d\log(d)/d\). The elementary integral comparison for \(\log\lfloor t\rfloor!\) against \(t\log t-t\) has error at most \(1+\max(0,\log t)\) for \(t>0\). Since \(\sum b_d/d=0\), it gives \(\lvert\log\mathcal K_N-2AN\rvert\le10(1+\log U)\). Also
\[
 P=\left\lceil\frac{\vartheta(U)-\vartheta(L)}{\log U}\right\rceil .
\]
Indeed there are at most \(N\) odd prime slots, and for \(N\ge2\) their total loss from replacing \(\log p\) by \(\log U\) is at most \(N\log(1+2/N)<2<\log U\). In particular,
\[
 M_N>0\quad\Longleftrightarrow\quad
 E_N+C_N+(R+2F+Q)\log U<\log\mathcal K_N.
\]
A sufficient pointwise inequality for \(N\ge4\) is \(E_N+(2F+Q+4b)\log U+10(1+\log U)<2AN\). This places the signed earlier sources and the species charge on the same physical carrier. The finite replay checks the exact factorial ratio and both thresholds on either side of the prime count with integer products. [Physical replay](check_margin.py)

## What the eight positive and eight negative cofactor classes buy

The nonzero jumps alternate. For each source \(p\), restrict to \(j>J\) with \(L<jp\le U\). Their signed count equals
\[
 w(\lfloor U/p\rfloor)-
 w\!\left(\min\{\lfloor U/p\rfloor,\max(J,\lfloor L/p\rfloor)\}\right).
\]
The expression is in \(\{-1,0,1\}\), also on an empty clip. Thus for \(J\ge5\)
\[
 \left|\sum_{j>J}a_jH_N(j)\right|\le\vartheta(U/(J+1)).
\]
This proof is uniform in \(N,J\). For example \(J/N\to\infty\) makes this tail \(o(N)\) by the elementary linear upper bound for \(\vartheta\). The kernel proves the telescope, the per-source imbalance, and the corresponding finite sum inequality for arbitrary nonnegative integral weights. The same finite triangle inequality applies to real weights \(\log p\). [Lean cofactor lemmas](CofactorPhase.lean)

In the other order of summation, the first pair contributes \(H_N(7)-H_N(6)\). It takes both signs. At \(N=25\) the prime products in the two clips are \(11663\) and \(1\). At \(N=26\) they are \(113\) and \(1009091\). The first negative class alone therefore supplies no sign for the pair on a prescribed shell. [Replay of the two clips](receipt_margin.json)

## Matching the charged addresses

For \(N\ge25\), every prime in a charged \(F\) or \(Q\) product exceeds 5. For \(F\) the head cutoff is at least 5. For \(Q\) the capped case is empty, and otherwise its middle cutoff is at least 5. For each prime divisor \(p\) of the product \(x\), its cofactor \(x/p\) clears 2, 3 and 5 and exceeds 5. Its first-power signed jump is therefore \(+1\). Since \(x\) is squarefree, the total earlier weight on that row is precisely \(\log x\). The same reasoning applies to any fixed normalized divisor bank on \(W\) at rows coprime to \(W\), because only the entry \(b_1=1\) fires. Grouping the three sources by their sum and two centered Cardano invariants retains this sign. [Native cofactor jump](CofactorPhase.lean) · [Physical triple regrouping](check_margin.py)

**Matching theorem on every shell.** Let \(k!\le N<(k+1)!\). In the period-30 bank, all but \(O(N/(\sqrt{k}\log N))\) of the \(3F+4Q\) charged first-power incidences admit distinct negative incidences on the same shell with exactly the same prime source. The total weight of unpaired charged incidences is \(O(N/\sqrt{k})\). Distinctness here is for physical labels \((p,x)\). A physical address can legitimately carry more than one prime label.

To prove it, fix a prime \(p\). On its consecutive cofactor clip \(j\ge6\), the number of positive marks exceeds the number of negative marks by at most one. Order the charged marks and the negative marks by physical address and pair them in order until one list runs out. This leaves at most one unmatched charged mark for this \(p\). Each partner is on another address because every mark of a charged row has positive sign.

Take \(h=1+\lfloor\sqrt k\rfloor\) and put \(Y=\lfloor N/h\rfloor\). The factorial inequalities \((k/2)^{\lfloor k/2\rfloor}\le k!\le N<(k+1)^{k+1}\) give \(\log N\asymp k\log k\) and \(\log Y\asymp\log N\). Among \(p\le Y\) at most \(\pi(Y)=O(N/(h\log N))\) incidences are unmatched by the elementary factorial prime bound.

For a \(Q\) row the first three primes are at most \(\sqrt N\). Their product exceeds \((N+1)^{9/8}\), so the last prime is less than \((N+1)^{7/8}\). Eventually every prime on every \(Q\) row is at most \(Y\). For an \(F\) row write \(p<q<r\). If \(r>Y\), then
\[
 N<pq<(N+2)h,\qquad \sqrt N<p<q<(N+2)h/\sqrt N .
\]
For each fixed \((p,q)\), two distinct odd \(r\)'s would place the products at least \(2pq>2N\) apart. There is at most one such row in this shell. Keep the pair-product constraint to estimate the number of exceptional rows. With \(A_0=(N+2)h\), the smaller factor satisfies \(\sqrt N<p\le\sqrt{A_0}\), and \(q\le A_0/p\). The elementary prime upper bound gives at most \(O(A_0/(p\log N))\) choices of \(q\). Partial summation of the same upper bound gives
\[
\sum_{\sqrt N<p\le\sqrt{A_0}}\frac1p\ll \frac{1+\log h}{\log N}.
\]
Indeed the endpoint contributes \(O(1/\log N)\), and the integral is bounded by \(O(\int_{\sqrt N}^{\sqrt{A_0}}dt/(t\log N))\). The exceptional pair count is therefore \(O(Nh(1+\log h)/\log^2 N)\). As \(h^2(1+\log h)=O(\log N)\), this is \(O(N/(h\log N))\). Allowing three marks per exceptional row accounts for all remaining large sources. Each exception weighs at most \(\log U\). All estimates are independent of shell phase. [Lean odd-cofactor uniqueness and per-source bound](CofactorPhase.lean) · [Factorial prefix upper bound](BlockEstimate.md)

For example, at \(N=4000\) all \(3\cdot73+4\cdot2=227\) charged incidences have partners. The \(p=109\) mark at \(16{,}000{,}001\) pairs with the negative mark at \(16{,}000{,}110\). At \(N=48{,}925\), the same rule matches 1,986 out of 1,994 incidences. The receipts also replay \(N=394\), where one of 25 incidences is unmatched. [Exact matches](receipt_margin.json)

Delete the two marks in each matched pair and call the signed weight on **uncharged** remaining marks \(E_N^{\rm rest}\). Then \(E_N=E_N^{\rm rest}+\epsilon_N\) with \(0\le\epsilon_N=o(N)\) on every shell. This is an absolute error scale. A relative bound in terms of \(3F+4Q\) would require further information on their size.

The remaining test can be shortened again. For \(p\le Y\), the total signed weight before matching has absolute value at most \(\vartheta(Y)=O(N/h)\), since each source has signed count at most one in absolute value. Deleting matched pairs preserves that total. Removing the remaining unmatched charged marks costs another \(O(N/h)\). Write \(E_N^{>Y,\mathrm{rest}}\) for the uncharged residual with \(Y<p\le U/6\). Then \(E_N=E_N^{>Y,\mathrm{rest}}+O(N/\sqrt{k})\) uniformly in shell phase. Each of these larger source rows has at most \(2h\) cofactor slots, all at \(j<(N+2)h\). In particular,
\[
 \limsup_{N\to\infty}
 \frac{E_N^{>Y,\mathrm{rest}}+(2F_N+Q_N)\log U}{N}<2A
\]
would prove a strict margin eventually. This is a sufficient pointwise target together with the finite initial range. The cancellation pays the matched log weights once. The separate \(2F+Q\) debit still enters the margin. The finite replay encloses precisely this combined quantity by rational bounds on logarithms of integer products. [Large-source residuals in the receipt](receipt_margin.json)

There is a further exact species constraint on this last sum. Eventually \((Y+1)^3>U\), so there are at most two prime factors above \(Y\), counting multiplicity. If \(x=t p q\) has two, its remaining cofactor satisfies \(t<(1+2/N)h^2=O(k)\). Both \(p,q\) clear the fixed bank period. Thus \(\Delta w(tp)=\Delta w(tq)=\Delta w(t)\) as each bank divisor divides \(tp\) exactly when it divides \(t\). For \(p\ne q\) the raw first-power contribution of the two larger sources is \(\Delta w(t)\log(pq)\). For \(p=q\) it is \(\Delta w(t)\log p\). This describes the raw weight before deleting partners. The verifier records the exact distinct-pair and repeated-prime populations by \(t\) on the four larger measured shells. [Cofactor records](receipt_margin.json)

## Transfer to the 210 and 2310 factorial banks

Let \(V=\max w-\min w\), and let \(j_0\) be the first correction after cofactor 1. The same pointwise formulas hold with \(A_W\), \(j_0\), and the signed coefficients of that bank. The absolute powered error is at most \(2Vb\log U\) by the same square-slot injection. For \(J\ge j_0-1\) the omitted first-power tail is at most \(V\vartheta(U/(J+1))\). Both estimates follow because every clipped source telescope is a difference of two crest heights. [Bounded integer-crest lemma](CofactorPhase.lean)

For large enough \(N\), every \(F,Q\) source exceeds the largest prime divisor of the fixed bank period. Each charged mark still has weight \(+1\). Multiply the jumps by their common denominator \(D\) and split them into integral units. At any source there are at most \(DV\) excess positive units. The same-source matching above can therefore leave at most \(V\) normalized units per small prime, while the exceptional large-prime rows have the same uniform count as before. This proves the \(o(N)\) unpaired log-weight statement for both wider banks, with their own negative physical partners. For period 2310 the first signed term at 13 is positive. The construction uses the whole cofactor interval. [Wider crests and coefficients](WiderCrests.md)
