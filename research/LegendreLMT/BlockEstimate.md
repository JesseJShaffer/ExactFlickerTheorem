# A lower bound for the signed margin in every fixed-ratio block

The wider-crest continuation sharpens the shell-index ratio from 1.19 to 1.09. The argument below supplies its two species integrals and the original comparison bound. [Period-210 and period-2310 continuation](WiderCrests.md)

Let \(I_N=(N^2,N^2+2N]\), \(z=\lfloor\sqrt N\rfloor\), and take the Run 33 middle cutoff \(y\). Write \(P_N\) for the number of shell primes, \(R_N\) for the head-clear products \(p^2r\) with distinct prime factors, and \(F_N\) for the head-clear products of three distinct primes. The head clears all primes through \(z\). Write \(Q_N\) for the shell products of three distinct middle primes \(y<p_1<p_2<p_3\le z\) and one prime \(s>z\). Every such product has a unique ordered record.

The signed integer margin for the actual cofactor debit is

\[
M_N=T_N-D_{\mathrm{true},N}-Q_N=P_N-R_N-2F_N-Q_N.
\]

This follows from the kernel's species identity. The full square cutoff for composite recognition is \(N=\lfloor\sqrt{N^2+2N}\rfloor\). A head-clear product of four factors above \(z\) exceeds the shell. A head-clear semiprime has at most one factor at or below \(N\), since its product exceeds \(N^2\). For a triprime each factor is at most \(N\), since the other two have product at least \(N+1\). These facts give the weights \(0,1,2\) for a cube, a repeated noncube, and a squarefree triprime. [Lean species identity](../../Goldbach/Research/PairedContinuation/LegendreExactSpeciesAndOverlapCreditBridge.lean) · [Receiver](../../Goldbach/Research/PairedContinuation/SelbergLambdaSquaredAndReversePlacementBridge.lean)

## Block theorem

For fixed \(c>1\), put \(\lambda=c^2\), let \(X\) range through positive integers, and sum over \(X\le N<\lfloor cX\rfloor\). Set

\[
A=\tfrac12\log2+\tfrac13\log3+\tfrac15\log5-\tfrac1{30}\log30,\qquad B=6A/5.
\]

With \(I,J\) defined below and \(\eta=2I+J\), the following paper bound holds:

\[
\liminf_{X\to\infty}
\frac{\sum M_N}{\sum N/\log(N+1)}
\ \ge\ \frac{A\lambda-B-(B\lambda-A)\eta}{\lambda-1}.
\]

| Shell-index ratio \(c\) | Certified lower endpoint for the liminf |
|---:|---:|
| \(119/100\) | \(0.003506\) |
| \(6/5\) | \(0.034938\) |
| \(2\) | \(0.501904\) |

Every sufficiently large block of the first width contains a shell with \(M_N>0\). Every sufficiently large dyadic block contains a shell with \(M_N>0.501\,N/\log(N+1)\). These are quantified existence results inside each block. The bounds concern the **net** margin after the \(Q_N\) charge. The arithmetic estimates below apply to every block, irrespective of the factorial phase of its first shell. The numerical endpoints were rounded down using exact fractions. [Rational enclosure and finite replay](check_margin.py)

### Factorial prime bounds

Use \(b_1=b_{30}=1\), \(b_2=b_3=b_5=-1\). The integer weight \(w(t)=\sum_d b_d\lfloor t/d\rfloor\) has period 30 because \(\sum b_d/d=0\). Its values on a period are zero or one and \(w(1),\ldots,w(5)=1\). Write \(F(x)=\sum_d b_d\log(\lfloor x/d\rfloor!)\). Counting every prime-power pulse in each factorial gives \(F(x)=\sum_{p^j\le x}\log(p)\,w(\lfloor x/p^j\rfloor)\). Hence \(F(x)\le\psi(x)\le F(x)+\psi(x/6)\). Elementary integral bounds for the factorial give \(F(x)=Ax+O(\log(2x))\). Iteration yields

\[
Ax-O(\log(2x))\le\psi(x)\le Bx+O(\log^2(2x)).
\]

The contribution from powers \(j\ge2\) is \(o(x)\), for example by summing \(\sqrt{x}\log x\) over at most \(\log_2 x\) possible depths. Thus the same linear envelopes apply to \(\vartheta\). In any fixed-ratio interval \((v,\lambda v]\), the number of primes is at most \((B\lambda-A+o(1))v/\log v\) and at least \((A\lambda-B+o(1))v/\log v\) when the lower coefficient is positive. Both estimates are uniform for \(v\) above a growing lower threshold. The lower inequality for a nonpositive coefficient follows from nonnegativity.

### Prime and repeated-factor contributions

Put \(x=X^2\). The union of the shells ends at \(\lfloor cX\rfloor^2-1\), omitting intermediate squares. These squares contribute no primes. The endpoint rounding is \(O(X)\) physical slots, negligible beside \(x/\log x\). Thus the prime contribution in units \(x/\log x\) has liminf at least \(A\lambda-B\).

Choose \(b=\lfloor(N^2+2N)^{1/3}\rfloor\). For every \(N\ge4\) the repeated contribution is at most twice the number of primes in \((z,b]\), in particular at most \(2b\). For \(p^2r\), the smaller factor is in this interval. When \(p\) is smaller, \(p^2\ge N+1\), leaving space for at most one odd \(r\) in the quotient interval. When \(r\) is smaller, the only possible \(p\) equals \(\lfloor\sqrt{\lfloor (N^2+2N)/r\rfloor}\rfloor\). Indeed \(rp^2>N^2\) implies \(rp>N\), so \(r(p+1)^2>N^2+2N\). This gives \(\sum R_N=O(X^{5/3})=o(x/\log x)\). [Formal pointwise bound](ShellMargin.lean)

### Counting the two squarefree charges

Keep each physical product in its unique shell until summing the block. In the upper estimates, enlarge the allowed last prime to the entire earlier cofactor interval \((x/a,\lambda x/a]\), where \(a\) is the product of the selected smaller primes. Only the estimate of this last prime uses the factorial upper bound.

For \(F_N\), sort \(p<q<r\), write \(\alpha=\log p/\log x\), \(\beta=\log q/\log x\). Since \(p,q>\lfloor\sqrt N\rfloor\) and \(pq^2\le\lambda x\), the feasible polygon lies within \(O(1/\log x)\) of
\[
1/4\le\alpha\le\beta\le(1-\alpha)/2.
\]
Throughout the enlarged feasible region \(x/(pq)\) grows at least as a fixed positive power of \(x\). Applying the preceding interval upper bound to \(r\) gives
\[
\limsup \frac{\sum F_N}{x/\log x}\le(B\lambda-A) I,\qquad
I=\int_{1/4}^{1/3}\int_\alpha^{(1-\alpha)/2}
\frac{d\beta\,d\alpha}{\alpha\beta(1-\alpha-\beta)}
=\int_1^2\frac{\log u}{1+u}\,du .
\]
For the last equality first integrate in \(\beta\), then take \(u=1/\alpha-2\).

For \(Q_N\), use the three ordered middle factors and the last prime \(s\). The capped branch \(y=z\) contributes zero. Otherwise every middle factor exceeds \((N+1)^{3/8}\) and is at most \(\sqrt N\). In the normalization by \(x\) its exponent belongs to \([3/16,1/4+O(1/\log x)]\). Let \(C=[3/16,1/4]^3\). The same cofactor estimate and symmetry between the three distinct factors give
\[
\limsup \frac{\sum Q_N}{x/\log x}\le(B\lambda-A)J,\qquad
J=\frac16\int_C\frac{d\alpha\,d\beta\,d\gamma}
{\alpha\beta\gamma(1-\alpha-\beta-\gamma)} .
\]

To justify both integral bounds, the factorial valuation estimate of Run 33 gives \(\sum_{x^u<p\le x^v}1/p=\log(v/u)+O(1/(u\log x))\) for fixed \(0<u<v\). Apply it to each side of a fixed mesh rectangle and multiply the reciprocal sums. The continuous factor \(1/(1-\sum\alpha)\) is bounded on a fixed neighborhood of both domains. Upper rectangular covers followed by mesh refinement handle the shrinking boundary strips and the diagonals. Thus no short-interval prime asymptotic enters either integral. Finally \(\sum_{X\le N<\lfloor cX\rfloor}N/\log(N+1)\sim(\lambda-1)x/\log x\), giving the stated ratio. [Factorial reciprocal estimate](../Run33_LegendreTripleRemainderGoal_Lab/findings_r33_legendre_triple_remainder_goal.md)

### Exact numerical enclosures

With \(v=(u-1)/(u+1)\), \(I=\int_0^{1/3}2\operatorname{atanh}(v)/(1-v)\,dv\). Its degree-\(j\) integrand coefficient is twice the sum of the reciprocals of odd integers through \(j\), bounded by \(2j\). For \(J\), the secant bound \(1/(1-t)\le(64t-20)/7\) holds for \(9/16\le t\le3/4\). With \(h=\log(4/3)\) it gives \(J\le(12h^2-20h^3)/42\). The script encloses these series and the logarithms in \(A\) by rational remainders. In particular \(2I+J<0.306750\). Each decimal in the table uses the individual rational endpoints before display rounding.
