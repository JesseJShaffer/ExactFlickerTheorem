# Pairwise proper-owner discrepancy on one shell

The same physical phase in all three moment terms makes a measurable difference. In the five specified shells, independently maximizing the three terms exceeds the target scale $2N$ for each of the three frozen banks. Maximizing their sum on one phase gives an upper bound below $0.314N$ in every case. The finite comparison uses the measured incidence counts. A bound on those shared incidences on unseen shells remains necessary.

## The reversed identity and its missing complete periods

Write $L=N^2, U=N^2+2N, T=N^\beta, f(j)=\log(U/j)$. Use $n$ for the late quotient and $j=m/n$ for its actual cofactor. For a composite $n>T$, put $b=P^-(n)$ and define
$$
 I(n)=\left[\max\left(2,\lfloor L/n\rfloor+1,\lfloor U/b^4\rfloor+1\right),\;\lfloor U/n\rfloor\right]\cap\mathbb Z.
$$
For a prime $n>T$ omit the $b^4$ cutoff. Empty intervals contribute zero. The fourth-root head clears a composite exactly when $b>\lfloor\lfloor U/j\rfloor^{1/4}\rfloor$, equivalently $j>U/b^4$. Once $n$ is fixed, each proper-square condition is $p^2\le n$, independent of $j$. The original clipping can therefore be retained when reversing the order. Let $A(n)=\sum_{j\in I(n)} a_j f(j)$. Then
$$
 \mathcal S_0=\sum_{T<n\le U/2} A(n),\qquad
 \mathcal S_1=\sum_p\sum_{n=pt,\ T<n\le U/2,\ p^2\le n}A(n),\qquad
 \mathcal S_2=\sum_{p<q}\sum_{n=pqt,\ T<n\le U/2,\ q^2\le n}A(n).
$$
Here $p,q$ are primes and the auxiliary $t$ is a positive integer. In a nonempty pair contribution $t$ is itself prime, with equality to one owner allowed. The fourth-root head permits at most three factors counted with multiplicity, and two distinct proper owners cannot occur on a product of two distinct primes. The desired expression is exactly $\mathcal S_0-\mathcal S_1+2\mathcal S_2/3-\sum_{j\ge2}a_j|J_j|$. The geometric length uses the real $T$.

For $a_j=\sum_{d\mid W,\ d\mid j} b_d$, define
$$
 P(x)=\sum_{j\le x}a_j=-\sum_{d\mid W} b_d\{x/d\},\qquad x\ge0,
$$
where the linear slope vanishes because $\sum b_d/d=0$. This is a periodic prefix. The mean jump across all residues of a period is zero. On a *fixed* residue class $a_j$ is constant and can be nonzero. The full-period cancellation must include the other classes. For nonempty $I(n)=[u,v]$, exact partial summation gives
$$
 A(n)=[P(v)-P(u-1)]f(v)
      +\sum_{i=u}^{v-1}[P(i)-P(u-1)]\log((i+1)/i).
$$
The first term is the endpoint prefix difference, including the moving-head boundary. The second is the exact logarithmic variation. Complete turns drop out of the unweighted prefix. The identity retains $f$. The surviving residues in both terms belong to one physical prefix function. For every $N$ with $N^{\beta-1}\ge2$, each $n>T$ gives $2N/n<1$. Thus each late physical fibre contains at most one $j$ and no full period. All five benchmark shells satisfy this hypothesis. The degeneracy is unconditional and applies equally to the growing schedule. Counting complete turns separately on each $p,q,t$ fibre supplies no cancellation at these scales.

## True reset classes and a sufficient variance bound

Let $H_i(r)$ be any one of the weighted incidence components aggregated at $j\equiv r\pmod W$, before multiplication by $a_j$. Define the common-phase translate $C_i(s)=\sum_r H_i(r)a_{r+s}$. The physical origin is $s=0$ and every component evaluated there uses the original register. Translation by $s$ is a controlled diagnostic on the *same* set of hits. It does not assert that other translates satisfy the original divisor-bank seed conditions or occur at other $N$. For the distributed reset with disjoint groups $g_i$, $K$ groups and period $W$,
$$
 \sum_r H(r)a_{r+s}=\varphi(W)\left[\operatorname{avg}_{(r+s,W)=1}H(r)
  -\frac1K\sum_i\operatorname{avg}_{(r+s,W)=g_i}H(r)\right].
$$
Indeed each unit class contributes weight $1$. The classes with gcd $g_i$ have $\varphi(W)/\varphi(g_i)$ registers of weight $-\varphi(g_i)/K$. This formula carries the Exact Flicker reset through the phase join.

In the first join, partition each single proper strike by its owner's class modulo 12 and each pair by its smaller owner's class modulo 12. The four unit classes cover every measured event. An additional bin ensures valid arithmetic for smaller endpoints whose heads still permit 2 or 3. The component objective is $-\mathcal S_{1,i}+2\mathcal S_{2,i}/3$. Taking a maximum over $s$ after summing the components enforces the common phase. For the canonical bank the certified envelope improvement runs from $0.008604N$ to $0.067121N$ across the five shells. For every min-jump and two-group row, all nonempty component maxima occur at a common register. Directed logarithm bounds certify an exact zero gain for that join. Separately maximizing the owner's components can still give compatible origins.

The larger change comes from joining the three components $\mathcal S_0-\sum a_j|J_j|, -\mathcal S_1, 2\mathcal S_2/3$ on that same $s$. Let $D(s)$ be their sum. Since $\sum_sD(s)=0$,
$$
 \max_s|D(s)|^2\le(W-1)\,W^{-1}\sum_s D(s)^2 .
$$
Indeed $D(s)=-\sum_{t\ne s}D(t)$ and Cauchy–Schwarz gives $D(s)^2\le(W-1)(\sum_t D(t)^2-D(s)^2)$. With $H(r)$ the full residual coefficient on register $r$, the variance also equals
$$
  W^{-1}\sum_{r,t}H(r)H(t)\sum_s a_{r+s}a_{t+s}.
$$
This is a sufficient all-phase criterion with explicit loss $W-1$. The residual covariances across the three moment terms must be retained. An analytic upper bound of $(2-\eta)^2N^2/(W-1)$ for this variance would be sufficient for the physical target. It is stronger than the requested one-phase result. Even this root-mean-square criterion clears $2N$ on all 15 measured rows. Its largest normalized upper endpoint is $1.561982$ at $N=10{,}000$ for the two-group bank. At $N=10^6$ its three normalized upper endpoints are $0.023979$, $0.021542$ and $0.208613$.

## Where a pair can contribute

Set $v=pq$. Every residual owner exceeds $\lfloor (\lfloor U/j\rfloor)^{1/4}\rfloor$. Thus $v>n^{1/2}>N^{\beta/2}$, and the complementary prime $t>n^{1/4}$ gives $v=n/t<n^{3/4}\le(U/2)^{3/4}\le N^{3/2}$ for $N\ge2$. Both extreme requested bands are empty. Also $v>N$ forces $j<U/N^{4/3}$. At fixed $v$, possible integer addresses $m/v=jt$ fill an interval of length $2N/v$. For $v>2N$ there is at most one such address. The loss of averaging here is genuine.

A fixed multiplicative collar already has a nontrivial unconditional counting bound. For constants $0<c<C$, the number of **pair marks**, including multiplicity over physical $m,j$, with $cN\le pq\le CN$ is $O_{\beta,c,C}(N/\log N)$. To see this, write $\alpha=\beta/4$. The two marked primes exceed $N^\alpha$. For each possible $v$ there are at most $1+2/c$ choices of $m$, then at most $O_\beta(1)$ choices of the complementary prime divisor $t>N^\alpha$ of $m/v$. Each fixes $j$. For the number of $v$, count ordered pairs from above by
$$
  \sum_{N^\alpha<p\le CN^{1-\alpha}}\pi(CN/p)
    \ll_{\alpha,C} \frac{N}{\log N}
                     \sum_{N^\alpha<p\le CN^{1-\alpha}}\frac1p
    \ll_{\alpha,C} \frac{N}{\log N}.
$$
The elementary bound $\pi(x)\ll x/\log x$ suffices. For completeness, primes in $(m,2m]$ divide $\binom{2m}m\le4^m$, so dyadic summation gives $\vartheta(x)\ll x$. Separating primes below $\sqrt{x}$ proves the displayed estimate for $\pi(x)$. Partial summation on the indicated polynomial range bounds the reciprocal sum by a constant depending on $\alpha,C$. Reinstating the logarithm leaves $O_{\beta,c,C}(N\max|a_j|)$, which does not provide the required strict coefficient.

## Exact finite receipts

The split below uses $\beta=9/8$, the pointwise fourth-root head and the entire shell in each case. Counts are unsigned physical incidences. $Q_{\rm sq}$ tags repeated triprimes once per $j,n$. A squarefree triprime produces three pair incidences. The near collar counts both sides of $N$ and overlaps the two middle bands.

| $N$ | $M_0$ | $M_1$ | $M_2$ | $Q_{\rm sq}$ | $\sqrt N<pq\le N$ | $N<pq\le N^{3/2}$ | $N/2\le pq\le2N$ | $pq>2N$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 23,589 | 15,109 | 3,742 | 178 | 1,811 | 1,931 | 1,071 | 1,422 |
| 48,925 | 118,180 | 77,312 | 20,120 | 497 | 9,960 | 10,160 | 4,812 | 7,847 |
| 100,000 | 243,388 | 160,699 | 42,551 | 758 | 21,266 | 21,285 | 9,262 | 16,756 |
| 250,000 | 613,723 | 408,375 | 109,808 | 1,391 | 55,313 | 54,495 | 21,821 | 43,882 |
| 1,000,000 | 2,476,396 | 1,659,909 | 453,609 | 3,201 | 228,362 | 225,247 | 80,975 | 185,696 |

The next table gives rigorous one-sided upper endpoints for the full common-phase maximum, divided by $N$. The JSON also encloses the independent envelope, physical value, common-phase minimum, and second-moment upper bound. For example at $N=10^6$ independent maxima give $2.573949,2.922361,12.457044$ as upper endpoints. Their corresponding lower endpoints also exceed 2. Yet the coupled maxima are below $0.038$ for all three. These values concern the pair expression before adding the small signed square correction.

| $N$ | Canonical 30 | Min-jump 30 | Two-group 210 |
|---:|---:|---:|---:|
| 10,000 | 0.106955 | 0.082152 | 0.313764 |
| 48,925 | 0.050605 | 0.042029 | 0.205922 |
| 100,000 | 0.020009 | 0.018673 | 0.146294 |
| 250,000 | 0.029351 | 0.028790 | 0.073509 |
| 1,000,000 | 0.011597 | 0.008381 | 0.037670 |

For the central two bands and the near collar, the response of the pair term alone can be much larger. The next table gives RMS over all $s\pmod W$ after division by $N$ at $N=10^6$. This is an exact finite phase-variance calculation on certified lower rational approximations to the logarithms. Displayed decimals are floored to six places. Every real-log error is bounded in the receipt. The RMS changes by at most the maximum per-phase logarithm error through the triangle inequality.

| Bank | $\sqrt N<v\le N$ | $N<v\le N^{3/2}$ | $N/2\le v\le2N$ | $v>2N$ | $v>N,\;j>W$ |
|---|---:|---:|---:|---:|---:|
| Canonical 30 | .004300 | .232034 | .007457 | .225351 | .013713 |
| Min-jump 30 | .003872 | .217338 | .006793 | .211058 | .011981 |
| Two-group 210 | .014628 | .540227 | .021872 | .525566 | .011769 |

The broader $v>N$ band has the larger RMS at all 15 fixed-bank test points. Its dominant response persists past $2N$, and omitting the first cofactor period sharply reduces it. This identifies the broad sparse-address region and its coupling to the first cofactor period in the observed data. It does not establish a limiting variance. The mean over translated phases vanishes **in every band**. No smooth main was subtracted using a conjectural prime density, and the phase-variance statistic is not a variance over shell indices.

The signed physical $\mathcal S_2$ is negative on all 15 tests. Thus replacing $+1$ by $+2/3$ in front of this *signed* pair mass **raises** the corresponding discrepancy on every example. The coefficient's proven benefit is the pointwise cancellation of squarefree triprimes. It does not itself force a signed saving. The fixed banks use $W=30,210$. At every reported $N<2^{500}$ even prime 2 cannot enter the requested growing schedule. There is no growing-schedule data point in the table.

## Exact conductor reduction for the distributed reset

Let $a(r)$ have the actual distributed reset weights on the squarefree period $W$. Use the unnormalized finite Fourier transform $\widehat a(h)=\sum_{r\bmod W} a(r)e^{-2\pi ihr/W}$. The value depends only on the conductor $d=W/\gcd(W,h)$. For the Ramanujan sum $c_u(h)=\sum_{(r,u)=1} e^{2\pi ihr/u}$ put $d_i=g_i/\gcd(g_i,h)$. The exact eigenvalue is
$$
 A_d=c_W(h)\left[1-\frac1K\sum_i\mu(d_i)\varphi(d_i)\right].
$$
To prove this, the unit classes contribute $c_W(h)$. The classes with $\gcd(r,W)=g_i$ contribute $-\varphi(g_i)c_{W/g_i}(h)/K$. The groups are coprime to their respective complements, hence $c_W(h)=c_{g_i}(h)c_{W/g_i}(h)$. For squarefree $g_i$, the elementary formula $c_{g_i}(h)=\mu(d_i)\varphi(g_i)/\varphi(d_i)$ never vanishes. Substitution gives the formula and shows precisely which conductors the reset removes. This applies to every squarefree distributed reset, including the growing schedule wherever it has an active head.

For the actual full residual $H_r$ before multiplying by the bank, define progression sums $B_{v,c}=\sum_{r\equiv c\bmod v} H_r$. Then the following formulas use real arithmetic alone:
$$
 E_d(H)=\sum_{v\mid d}v\,\mu(d/v)\sum_{c\bmod v} B_{v,c}^2,\qquad
 \frac1W\sum_sD(s)^2=\frac1{W^2}\sum_{d\mid W} A_d^2E_d(H),
$$
$$
 D(0)=\frac1W\sum_{d\mid W} A_d\sum_{r\bmod W} H_r c_d(r).
$$
The first formula gives the nonnegative sum $\sum_{\mathrm{cond}(h)=d}|\widehat H(h)|^2$, as one sees by expanding the square and writing $c_d(r-t)=\sum_{v\mid(d,r-t)}v\mu(d/v)$. Parseval gives the variance formula. Expanding the even periodic function $a$ gives the single-phase identity. In particular the sufficient variance inequality above only requires estimates for the surviving $E_d$ with their actual squared eigenvalues. The single-phase identity also retains signed cancellations between different conductors. Evaluating the energies from exact or enclosed progression sums can proceed without a trigonometric implementation.

At $N=10^6$ the frozen two-group $W=210$ has $(g_1,g_2)=(10,21)$. It annihilates conductors $1$ and $30$ identically. The five largest variance contributions for the full rationalized residual are as follows. Percentages are floored to two decimal places. The signed last column is truncated toward zero in millionths of $N$.

| Conductor | $A_d$ | Share of phase variance | Contribution to physical $D(0)/N$, millionths |
|---:|---:|---:|---:|
| 7 | −28 | 28.13% | +1,646 |
| 15 | 24 | 15.06% | +2,960 |
| 35 | 12 | 10.43% | −3,697 |
| 14 | 36 | 10.34% | +1,378 |
| 42 | 18 | 10.01% | +1,265 |

Conductor 210 contributes 4.99% of the variance and the largest positive single-phase term, about $0.004481N$. Thus even an exact list of variance shares does not determine the physical sign. The quantized complete single-phase value is $33943692578261/10^{16}$ after division by $N$, consistent with the directed real-log interval $[0.003394,0.003395]$. These mode shares describe this finite physical histogram. A uniform bound on the corresponding progression sums or their signed projections remains open.

Run the following command to reproduce the spectral receipt.

~~~sh
python3 -B reset_spectrum.py
~~~

It verifies the Ramanujan projection and common-phase variance against direct residue arithmetic on five bank/group configurations up through $W=2310$. It independently constructs the $N=10^6$ physical $H$ using the same rationalization as the pair receipt and records every conductor's exact variance and signed contribution.

## Scope and replay

A universal bound still needs either direct control of the shared signed sums or a sufficiently sharp bound on the common-register covariance. The isolated-address range and a possible bilinear estimate are candidate analytic difficulties. These tests neither prove a Type-II impossibility nor supply an all-shell $\eta$. They support keeping the three components coupled and testing the small-$j$, large-$pq$ contributions together with the head-clear term.

Run `python3 -B pair_shell.py` in this directory. The standard-library program derives all sieve primes from $\sqrt U$, divides the actual progression multiples in segments and sums distinct factor multisets of rank at most three. Every repeated prime is kept with its physical multiplicity. For four small shells, direct trial division on each $j$-window independently reproduces every address-count bin of the physical-divisor computation. At every benchmark and every $j$, the independent prime-divisor count and the recovered prime count agree in $3K=3M_0-3M_1+2M_2+Q_{\rm sq}$. The program uses only integer arithmetic, with certified logarithm and length enclosures. The finite algorithm still scales with the shell length. Its factorization serves as an independent finite validation.
