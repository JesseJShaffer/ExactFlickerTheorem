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

At 6,720 slots, the 19# run excluding 23# entirely certifies a **net** margin at \(c=1.022\) of 11,554,762 ticks; at 1.021 its lower certificate is negative. Its plain result at 1.012 is 30,329,739 ticks. With 23# included at the same grid level, the corresponding demonstrated ratios reach 1.020 net and 1.010 prime. The best lower and upper endpoint pairs on those runs both use the same 23# bank at the two endpoints. The 17#/19# and other cross-pairs were also tested and are recorded. At 13,440 slots the 23# cap-two run certifies 1.009 plain (+5,584,597 ticks) and 1.018 net (+7,748,671). The factorial-binomial comparison, excluding the density-two capacity, certifies 1.015 plain (+11,306,072) and 1.029 net (+1,731,332) on the same grid. The stronger tested sieve capacity carries an independent elementary proof above.

## A genuine obstruction under arbitrary grid refinement

For exactly the five banks above, consider the relaxation that uses a continuous density cap 2/A and lower/upper linear bounds on all cumulative prefixes. At each stage it optimizes each factorial projection independently over admissible masses, intersects the bounds and repeats. For a paired interval it may choose any of the 25 ordered pairs separately for the lower and upper projections. This is strictly the independent-envelope inference; a model requiring the same artificial measure to satisfy every bank identity simultaneously adds new information.

There is an invariant interval \([1.0745,1.0960]\) inside every prefix enclosure obtainable by that inference. The proof is by the primal direction. Given these exact prefix bounds, construct a candidate continuous measure for each minimizing trial, and another for each maximizing trial, by filling 13,440-grid atoms with inward-rounded masses. Every atom has uniform density, so feasibility at both endpoints implies feasibility at every intermediate coordinate. A candidate obeys the exact density cap even before refining the grid. All lower and upper prefix checks are explicit in obstruction.py. To exhibit an upper bound on an actual infimum, charge the **upper** extreme of the projection to unsplit tail mass and round calibration upward. For a lower bound on a supremum use the lower extreme. These inequalities remain valid under arbitrarily fine grids. For every bank the constructed minimum-side value is at most 1.0745, and the maximum-side value is at least 1.0960. Hence the iteration can never tighten past this interior interval by these independent projections alone.

At \(c=1.007\) the largest certified upper value for any pair's continuum infimum is **−283,193 ticks**. Even allowing exact coordinates throughout the continuum cannot prove a strictly positive paired lower bound at this ratio with those prefix inputs. This outcome measures an information barrier for the stated inference and banks. The constructed measures need not be actual prime distributions. Other joint constraints, other banks and finer arithmetic can give different outcomes. The JSONs contain all ordered-pair checks. A negative value from an ordinary lower-bound search alone would not imply such a barrier.

## Finest run and separate trial using simultaneous identities

At \(J=53{,}760\) with the density-two capacity, the direct prime lower estimate is **+10,342,507** at \(c=1.009\). At \(c=1.017\) the prime lower and upper ticks are **177,164,903** and **567,202,897**, respectively. Subtracting the directed species debit gives **+3,175,414 net ticks**. The receipt contains the complete run-length-encoded price vectors for every tested final grid. The independent checker reconstructs the earlier 24 prefix refinements, the five fine-grid refinements, then reads and evaluates the stored final prices. The same finite grid gives a negative plain lower result at 1.008 and a negative net lower result at 1.016. Their truth remains undecided by those tests.

For the continuum obstruction, at \(c=1.014\) the fixed independent bank-pair envelope can supply lower estimates of at most 134,009,070 ticks and upper estimates no smaller than 478,089,377 ticks. The best net output permitted by this inference is therefore at most **−12,644,846 ticks**. The envelope barrier at plain 1.007 and net 1.014 requires the five certified banks, the stated linear prefix boxes, and the pointwise density-two capacity model. No inference about global optimality over all banks or mathematical methods follows.

A separate trial imposed scaled factorial identities at both endpoints and reciprocal dilations \(1/d\), fitted candidate multipliers by LP, and reevaluated the resulting signed witness at \(J=6720\) entirely with integer/rational interval arithmetic. The four sampled configurations did not improve the headline certificate. At 1.007 with the density-two physical capacities, the fitted lower witness gave zero. At 1.014 with the same cap, three nonzero lower multipliers and three nonzero upper multipliers gave prime bounds [96,967,521, 515,139,316] and a net lower bound of −61,051,465 ticks. At 1.012 using factorial-binomial capacities the fitted lower witness also gave zero. These finite failed fits do not establish an impossibility result for simultaneous identities, which fall outside the continuum obstruction proof.

## Replaying the evidence

From the replay directory, Python's standard library and a C++17 compiler reproduce the 23# bank and all principal bounds. The optional simultaneous-identity search uses NumPy/SciPy only to propose multipliers; its check mode does not import them.

~~~sh
python -B crest_schur.py --output crest23.json
python -B block_frontier.py --output ../r19.json --without-23 --ratios 1010,1012,1018,1019,1020,1021,1022,1029
python -B block_frontier.py --output ../r6720.json --ratios 1010,1012,1014,1020,1023,1025,1027,1029
python -B block_frontier.py --output ../r13440.json --slots 13440 --ratios 1007,1008,1009,1010,1017,1018,1019
python -B finer.py --prior ../r13440.json --output ../r53760.json
python -B check_final.py
python -B obstruction.py --output ../barrier.json --ratios 1006,1007,1008,1015,1016
python -B obstruction.py --output ../barrier_net.json --ratios 1012,1013,1014
python -B block_frontier.py --output ../r_binomial.json --cap binomial --ratios 1012,1014,1016,1020,1025,1028,1029,1030
python -B block_frontier.py --output ../r13440_binomial.json --slots 13440 --cap binomial --ratios 1012,1013,1014,1015,1028,1029
python -B multiscale.py check ../multiscale_bin_1012.json
python -B multiscale.py check ../multiscale_bt_1007.json
python -B multiscale.py check ../multiscale_bt_1014.json
~~~

[Original joint-prefix program](https://drive.google.com/file/d/1k8wL2Mw1p60vZOLnuJ8Mlwfs79xTuW9u/view) · [Crest and source conventions](https://docs.google.com/document/d/1chn9J7OfYuMUsyQLpVTrr08Je-WolhW0/edit) · [Strong-margin source proof](https://docs.google.com/document/d/18zyo0MxnsUN4mK7S9CZFLMs_moRVudcz/edit)
