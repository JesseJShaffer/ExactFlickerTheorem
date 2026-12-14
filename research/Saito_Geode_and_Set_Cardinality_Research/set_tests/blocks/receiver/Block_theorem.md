# Block estimates for the direct prime receiver and the native species margin

## Normalization

Set \(x=X^2,\ \lambda=c^2,\ A=A_{30}\), and \(B(x,c)=(\psi(\lambda x)-\psi(x))/(Ax)\). We compute bounds \(L\le\liminf B\le\limsup B\le U\). Tables and JSON values for \(L,U\) and net margins are outward-rounded ticks of \(10^{-10}\). A fixed ratio spans order \(X\) square shells. Passing from \(\psi\) to \(\vartheta\) loses \(O(\sqrt x\log^2 x)=o(x)\); endpoint rounding loses \(O_c(X\log X)=o(x)\). Thus positive \(L\) implies order-\(X^2\) total log-prime mass, hence positive linear log-prime mass on at least one shell of every sufficiently large such block. These bounds have no effective initial block in this package.

For the native stronger target, define \(M_N=T_N-D_{\mathrm{true},N}-Q_N=P_N-R_N-2F_N-Q_N\). Here \(P_N\) counts primes, \(R_N\) counts fourth-root-head-clear repeated noncube triprimes, \(F_N\) counts fourth-root-head-clear squarefree triprimes, and \(Q_N\) counts the four-factor records with three distinct middle primes. Keep the domains and last-cofactor reciprocity of the native accounting. Then
\[
\liminf_{X\to\infty}\frac{\log x}{Ax}
\sum_{X\le N<\lfloor cX\rfloor} M_N\ge L-\eta U,\quad \eta=1227/4000.
\]
Consequently a positive net lower certificate supplies at least one strict native species surplus in every sufficiently large block. It does not imply a surplus in each shell.

The reduction follows from the project's ordered species comparison. Repeated factors contribute \(O(X^{5/3})=o(x/\log x)\). For the other charges, enlarge the last-prime window to \((x/a,\lambda x/a]\) after fixing the uniquely ordered smaller prime coordinates with product \(a\). The last-prime count is bounded using the same physical block upper bound \(U\), uniformly as \(x/a\) grows. Reciprocal prime mass over fixed logarithmic powers obeys \(\sum_{x^u<p\le x^v}1/p=\log(v/u)+O_{u,v}(1/\log x)\), an elementary Mertens estimate also supplied in the Run 33 factorial notes. To see the reciprocal input directly, expand \(\log(n!)=n\sum_{m\le n}\Lambda(m)/m+O(\psi(n))\), apply the elementary binary-crest bound \(\psi(n)=O(n)\) and Stirling, and remove the absolutely summable prime-power contribution. This gives \(\sum_{p\le n}(\log p)/p=\log n+O(1)\); partial summation gives the claimed reciprocal estimate. Riemann upper covers for the logarithmic reciprocal sums give the three-factor integral
\[
 I=\int_1^2\frac{\log u}{1+u}\,du
\]
on \(1/4\le\alpha\le\beta\le(1-\alpha)/2\), and the four-factor integral
\[
 J_4=\frac16\int_{[3/16,1/4]^3}
 \frac{d\alpha\,d\beta\,d\gamma}
 {\alpha\beta\gamma(1-\alpha-\beta-\gamma)}.
\]
The factor 2 multiplies \(I\), not \(J_4\). For \(h=\log(4/3)\), the secant upper bound for \(1/(1-t)\) on \([9/16,3/4]\) gives \(J_4\le(12h^2-20h^3)/42\). On substituting \(v=(u-1)/(u+1)\), \(I=\int_0^{1/3}2\operatorname{atanh}(v)/(1-v)\,dv\). Summation through degree 28 and a geometric upper tail prove \(2I+J_4\le0.306750\). The code recomputes the bound with directed rational endpoints. [Native species block proof](https://docs.google.com/document/d/18zyo0MxnsUN4mK7S9CZFLMs_moRVudcz/edit) · [Native penalty checker](https://drive.google.com/file/d/1nSoxxAainQY1GohebYhFNyPT58euofZP/view)

## The bank and two physical capacities

For \(23\#=223092870\), the native Schur variance problem fixes \(b_d=\mu(d)\) for squarefree divisors \(d<29\), imposes \(\sum b_d/d=0\), and minimizes \(\sum_{f>1}J_2(f)z_f^2/12\), where \(z_f=\sum_{f\mid d}b_d/d\). We solved the 17-dimensional positive-definite Schur system for 512 rational coefficients by integer Bareiss elimination and verified all pins, centering and the Schur equations. The denominator is 241869060084299022375; the first jump after 1 occurs at 29. The drift belongs to \([1.016759411977,1.016759411978]\). A C++ replay checks minimum and maximum over all 223092870 physical addresses using exact signed 128-bit integer addition and a checked absolute bound on all intermediates. The geometric endpoint capacities below apply to limiting nonnegative prime-power log mass, normalized by \(Ax\), in each ordered atom \((sx,tx]\).

The factorial-binomial capacity is \([s\log(t/s)+(t-s)\log(t/(t-s))]/A\) when \(0<t-s\le s\). Every prime power in that interval with modulus exceeding \(\lfloor tx\rfloor-\lfloor sx\rfloor\) contributes one valuation to the corresponding binomial coefficient. The floor discrepancy costs at most one endpoint. The first tail atom is bounded by its cumulative upper capacity.

A second unconditional capacity is \(2(t-s)/A\). It is also a consequence of the Montgomery–Vaughan Brun–Titchmarsh theorem. The following asymptotic proof suffices here without the prime number theorem or a quoted short-interval theorem. For an interval of length \(h=(t-s)x\), take squarefree \(d\le z\) and real weights \(\lambda_d\) with \(\lambda_1=1\). Every prime in the interval above \(z\) contributes 1 to the nonnegative sieve square. Summing this square bounds the prime count by
\[
 z+h\sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]}+
 O\!\left((\sum_d|\lambda_d|)^2\right).
\]
Set \(y_m=\sum_{m\mid d}\lambda_d/d\). The quadratic form is \(\sum_m\varphi(m)y_m^2\) and the normalization is \(\sum_m\mu(m)y_m=1\). Its minimum is \(1/G\), with \(G=\sum_{m\le z}\mu^2(m)/\varphi(m)\) and \(y_m=\mu(m)/(\varphi(m)G)\) on the squarefree support. Finite inversion gives \(|\lambda_d|\le d/\varphi(d)\le\tau(d)\). Grouping \(\sum_{n\le z}1/n\) by radical and extending the exponents within each group shows \(G\ge H_{\lfloor z\rfloor}\), since \(\sum_{\operatorname{rad}(n)=d}1/n=1/\varphi(d)\) for squarefree \(d\). Thus \(\sum|\lambda_d|\ll z\log(2z)\). With \(z=\sqrt h/\log^3 h\) the prime count is at most \((2+o(1))h/\log h\). Every counted prime contributes at most \(\log(tx)\), and all proper prime powers together give \(o(x)\). This proves the claimed normalized capacity for each fixed atom, including the first one. [Montgomery and Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

## How the certificate is obtained

Use the original factorial projection \(F_b(y)=\sum b_d\log(\lfloor y/d\rfloor!)=A_b y+O_b(\log y)\). Each physical prime-power mark has cofactor jump-primitive height \(w_b(\lfloor y/m\rfloor)\). Its residual height is \(r_b(j)=1-w_b(j)\) for \(j\ge1\), with \(r_b(0)=0\). A singleton prefix or paired endpoint difference has exact signed residual coefficient \(r_b(\lfloor\lambda x/m\rfloor)-r_a(\lfloor x/m\rfloor)\), plus calibration \((\lambda A_b-A_a)/A\). The grid contains the physical breakpoints \(1/j\) and \(\lambda/j\) through \(J+1\), keeps closed upper endpoints, and encloses the complete remaining unexpanded tail by the crest extrema. On fixed finitely many atoms all normalized cumulative masses admit a jointly convergent subsequence, and the capacity and prefix bounds hold on every such limit. No short-interval asymptotic on the square shell is used.

The canonical binary height gives the elementary starting prefix range \([1,6/5]\). Signed prefix projections from the canonical 30 bank and the 13#, 17#, 19#, 23# banks iteratively tighten the bounds using the same limit for all cells. Between 1 and \(\lambda\), each ordered bank pair then provides an interval for the block mass. Integer or rational dual prices certify both endpoints via Abel summation. Every reported projection in every iteration executes this verification. The Schur linear algebra, logarithmic intervals, and prime and net certificate signs use exact arithmetic. The larger-grid run uses an already certified 13,440-slot prior and five further single-bank iterations.
