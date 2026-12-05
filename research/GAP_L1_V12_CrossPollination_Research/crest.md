# The \(19\#\) crest and an independently reconstructed coupled block certificate

The \(19\#\) bank with \(J=6720\) yields
\[
\liminf_{x\to\infty}
\frac{\psi((509/500)^2x)-\psi(x)}{A_{30}\,x}
\ \ge\ \frac{8\,811\,280}{10^{10}}.
\]
Consequently every sufficiently large interval of shell indices \([X,\lfloor1.018X\rfloor)\) contains at least one shell with positive linear log-prime mass. This is a zero-PNT block result derived on paper with exact finite arithmetic. It leaves open the required statement for every individual shell. No new Lean replay accompanies the result.

## Project inputs and reconstruction

The accessible recent kernel supplies the objective \(\mathcal E=\operatorname{Var}(w)\), normalization \(b_1=1\), balancing \(\sum b_d/d=0\), and vanishing jump constraints up to the next prime outside the bank. The older verifier solves for the free divisors in the original Gram matrix. We independently solve a smaller diagonal Schur system. Every one of the 64 coefficient numerators and the common denominator reproduced the archived \(13\#\) receipt exactly. The named newer files JointPrefixEnvelope.lean and check_joint_prefix.py were absent from the listed recent kernel folder and targeted Drive searches. The coupled block calculation below uses explicitly derived factorial-binomial capacities and starts from the elementary \(30\)-bank enclosure. It does not require the later reported \(840\)-slot enclosure or its 268 duals. [Native variation definition](https://docs.google.com/document/d/1LlFXt6lW4PES8rkd9MXohCI0DnkT1IWJ/edit) · [Archived coefficients](https://drive.google.com/file/d/1KRhMvKpST5XWO_-lYdMRfsw8IkRV0rkt/view) · [Native block accounting](https://docs.google.com/document/d/1wKr4aIq6A_D5FIoSsdkc_9NSmTWveW9n/edit)

For \(f\mid W\), put \(x_d=b_d/d\), \(z_f=\sum_{f\mid d}x_d\), \(D_f=J_2(f)=\prod_{p\mid f}(p^2-1)\). Then \(z_1=0\) and \(12\mathcal E=\sum_{f>1}D_f z_f^2\). Let \(p_*\) be the first prime outside the bank. For divisors \(d<p_*\), pin \(x_d=\mu(d)/d\). This is equivalent to the normalized jumps vanishing for \(2\le j<p_*\), including nonsquarefree \(j\). Möbius inversion writes the pins as \(Cz=u\), with \(C_{df}=\mathbf1_{d\mid f}\mu(f/d)\) for \(f>1\). These constraints are independent since the pins specify independent \(x_d\) and \(x_W\) is free to enforce balance. The positive diagonal \(D\) gives the unique minimizer
\[
z=D^{-1}C^\top(CD^{-1}C^\top)^{-1}u.
\]
The script scales the system to integers, runs Bareiss elimination with exact division checks, and verifies the original equations. A second calculation walks every physical address in the period, adding the jump indexed by \(\gcd(j,W)\). It verifies the terminal height and equality of the physical centered variance to the rational Jordan sum. Directed logarithmic bounds use the Taylor series of \(\log((1+t)/(1-t))\) with its geometric remainder after rescaling to \(0\le t\le1/3\).

| Bank | Dimensions, divisors and Schur | First correction | Enclosure for \(A_W\) | Full physical height span |
|---|---:|---:|---|---|
| \(13\#=30030\) | 64, 11 | \(+1\) at 17 | \([1.039359442304,1.039359442305]\) | \(1029257206/233874641\) |
| \(17\#=510510\) | 128, 12 | \(+1\) at 19 | \([1.010088122089,1.010088122090]\) | \(31842162382916/6539271744005\) |
| \(19\#=9699690\) | 256, 15 | \(+1\) at 23 | \([1.023932581949,1.023932581950]\) | \(42146141855851692/7051355130294475\) |

The \(19\#\) physical variance is \(23629791432618934272/46527863159024500825\). Exact individual coefficient numerators, shared denominator, minimum, maximum, rational variance, and digest are in the crest receipt.

## The finite-cell lower and upper bounds

Let \(A=A_{30}\), where \(b_1=b_{30}=1,\ b_2=b_3=b_5=-1\) in the historical bank. For a fixed bank \(b\), use \(F_b(y)=\sum b_d\log(\lfloor y/d\rfloor!)=A_b y+O_b(\log(2y))\). Exact factorial valuations give \(F_b(y)=\sum_{m\le y}\Lambda(m)w_b(\lfloor y/m\rfloor)\). Define \(r_b(0)=0,\ r_b(j)=1-w_b(j)\) for \(j\ge1\). For \(H>0\),
\[
\frac{\psi(Hx)-F_b(Hx)}{Ax}
=\frac1{Ax}\sum_{m\ge1}\Lambda(m)r_b(\lfloor Hx/m\rfloor).
\]
Every positive mass has a single physical location \(m/x\). The signed coefficient for a difference of endpoints is \(r_b(\lfloor\lambda x/m\rfloor)-r_b(\lfloor x/m\rfloor)\).

The initial eventual-limit prefix bounds are \(1\le\liminf\psi(x)/(Ax)\le\limsup\psi(x)/(Ax)\le6/5\). In the historical \(30\)-bank the heights are 0 or 1 and are 1 at \(j=1,\ldots,5\). Thus \(F_{30}(x)\le\psi(x)\le F_{30}(x)+\psi(x/6)\). Iteration gives the upper bound, with a total \(O(\log^2(2x))\) error. This supplies both endpoints without the prime number theorem.

Suppose \(\ell\le\liminf\psi(y)/(Ay)\) and \(\limsup\psi(y)/(Ay)\le u\). For the prefix grid, take \(H=1\) and boundaries 0 and \(1/j\) for \(1\le j\le J+1\). For the paired grid at fixed \(\lambda=c^2\), take the sorted union of the prefix boundaries and \(\lambda/j\) for \(1\le j\le J+1\). The prefix at each endpoint \(v\) is \(\psi(vx)/(Ax)\). In any simultaneous subsequential limit its value belongs to \([\ell v,uv]\), since there are only finitely many endpoints at a fixed \(J\).

Use the cells \((s,t]\) between these consecutive boundaries. If \(\lfloor H/(m/x)\rfloor\le J\), its coefficient is exactly constant on the cell, read at the midpoint with the boundary convention at its right endpoint. If the quotient exceeds \(J\), use the true minimum and maximum of \(1-w_b\) over the full period. For example, where both quotients exceed \(J\), the paired difference lies between \(r_{\min}-r_{\max}\) and \(r_{\max}-r_{\min}\). For \(m/x>H\) the corresponding coefficient is exactly \(r_b(0)=0\). These rules bound the entire positive half-axis up to the top endpoint. They keep the small-\(m/x\) tail and both endpoint conventions.

Cell masses are nonnegative. If \(h=t-s\le s\), their limiting normalized upper capacity is
\[
 C(s,t)=\bigl[s\log(t/s)+h\log(t/h)\bigr]/A .
\]
Indeed put \(v=\lfloor tx\rfloor,\ u_0=\lfloor sx\rfloor,\ k=v-u_0\). Every prime power \(q=p^a\) in \((u_0,v]\) with \(q>k\) contributes a unit to \(\lfloor v/q\rfloor-\lfloor u_0/q\rfloor-\lfloor k/q\rfloor\) and hence \(\log p\) to \(\log\binom vk\). Pascal valuations on other prime powers are nonnegative. Since \(k\le u_0+1\) in the stated range, at most one endpoint weight \(O(\log x)\) can require separate treatment. Stirling's formula for the binomial coefficient yields the capacity displayed above. If \(s=0\) or \(h>s\), use the prefix upper bound and the previous prefix lower bound. The code can additionally reduce any cap to \(U_i-L_{i-1}\) because those cumulative inequalities apply simultaneously. All coordinate lower bounds are rounded down, upper bounds and capacities are rounded up, and all linear objectives are rounded outwards at \(10^{-10}\) resolution.

For fixed ordered cells, solve the linear optimization exactly. On each stage the minimum cost as a function of cumulative mass is convex piecewise linear. Adding a cell of capacity \(C\) and objective coefficient \(w\) inserts \(C\) units of slope \(w\) among the existing marginal slopes in increasing order. This follows by minimizing the sum of the old convex function and a linear function subject to the two masses summing to the specified total. Intersect the new domain with the next required prefix interval. Cropping from the lower edge adds the integral of the removed slopes to the cost at the new left endpoint. Cropping from the upper edge only reduces the feasible domain. The final minimum is the value at the left edge plus the integral of all remaining negative slopes. Apply this same construction to the negative upper coefficients for an upper bound. All integer-scaled slopes, capacities, costs and rational conversions are retained in the code.

For any subsequential limit compatible with the old bounds, the lower optimum plus \(A_b/A\) is a valid lower bound on the prefix at 1, and the upper optimum gives an upper bound. Intersect the resulting enclosures for four banks, with the previous enclosure, for 24 fixed iterations. Every iteration preserves the true liminf/limsup enclosure by this argument. There is no convergence assumption on the iteration. For each paired test, use these final certified prefix bounds in the paired grid and add \((\lambda-1)A_b/A\) to the signed optimum. This gives an unconditional lower bound on \(\liminf(\psi(\lambda x)-\psi(x))/(Ax)\).

## Ratio sweep and interpretation

| \(J\) | \(c\) | Paired lower bound, \(19\#\), in \(10^{-10}\) units of \(A x\) |
|---:|---:|---:|
| 840 | 1.021 | −15,963,930 |
| 840 | 1.022 | +2,811,998 |
| 3360 | 1.018 | −3,996,134 |
| 3360 | 1.019 | +15,115,878 |
| 6720 | 1.017 | −11,913,904 |
| 6720 | **1.018** | **+8,811,280** |

At \(J=6720\) the prefix enclosure is \([10617167730,11089731248]/10^{10}\). At \(c=1.018\) the bare prefix subtraction yields \(-86905518\) ticks. On 13,442 shared physical cells the paired lower bounds are \(-359869350,-89248624,-31423045,+8811280\) for the historical \(30\), \(13\#\), \(17\#\), and \(19\#\) banks respectively. A negative lower bound leaves positivity undecided at those settings. Each sweep receipt states its cutoff, grid size, all tested ratios, normalized prefix history, and per-bank lower bounds.

Take \(x=X^2\). Omitting prime powers of exponent at least 2 costs \(O(\sqrt{x}\log^2(2x))=o(x)\). Rounding the last shell index at \(\lfloor cX\rfloor\) changes at most \(O_c(X)\) integer positions, hence costs \(O_c(X\log X)=o(x)\). The fixed-\(c\) total prime log mass across the block therefore has a positive linear-in-\(x\) lower bound. As \(\sum_{X\le n<\lfloor cX\rfloor} n=((c^2-1)/2+o(1))x\), at least one of these shells has prime log mass at least a fixed positive multiple of \(n\). The single-shell factorial bridge transfers this to a corresponding order-\(n\) signed slack at one index of each block.

## Reproduction

The Schur and sweep scripts use Python's standard library. For the strongest row run these commands from the directory containing the scripts.

~~~sh
python crest_schur.py --output crest_schur_results.json
python coupled_crest_sweep.py --slots 6720 --ratios 1016,1017,1018,1019 --crests crest_schur_results.json --output coupled_crest_sweep_6720.json
~~~

The default sweep replays \(J=840\). The \(J=3360\) receipt uses ratios supplied as \(1010,1015,1017,1018,1019,1020\). These are asymptotic signed mass enclosures and finite exact arithmetic certificates. No explicit numerical start for the asymptotic interval assertion is claimed.
