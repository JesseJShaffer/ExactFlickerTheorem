# The two witnesses and the solution
## Saito cloud research handoff · revised v3 · 5 December 2026

A three-way fit works as an exact finite construction. In this version the left Geode supplies a PrimeEX witness, the right Geode supplies a shifted kFlexp witness, and the third Geode supplies an independently checked solution prime. All three meet at a single factor incidence. This resolves a structural problem with asking a prime to have different least and greatest prime factors. The uniform lower bound for the mass of these simultaneous fits is open.

The revision also yields a narrower unconditional fixed-ratio block theorem, a shorter cofactor range for the twisted prime problem, and counterexamples to the proposed universal Goldbach row surplus. The new results comprise mathematical derivations and executable integer or outward-rational certificates. The staged Lean evidence concerns the pre-existing native definitions and receivers. No new Lean theorem is claimed here.

### What actually matches

Set $Y=D^2$ and $Z=D^8$. A left record contains an upper-clipped rough integer $n$, its exact sorted prime factorization and its PrimeEX coefficient $g(n)=r^{PX}(n)$. On this carrier $g(n)=2^{\omega(n)}$ when all its prime factors split and zero otherwise. The constructor preserves prime, semiprime, square, distinct triprime, repeated triprime and cube faces, with their different multiplicities. The right record retains the same $n$ and factor rails $a=\mathrm{LPF}(n), b=\mathrm{GPF}(n)$, the local K-orial marks, the shifted value $\chi(a^2-1)$ and the exact offset $\log(b/a)$. On positive addresses the reduced rational $b/a$ encodes the offset without numerical loss. Equal factorial-band indices can occur on different addresses.

For the tested off-diagonal rule the two witnesses must agree on $n$ and its rails, with $a<b$, $g(n)>0$ and $1+\chi(a^2-1)>0$. The third section identifies an independently validated prime $p$ in the target window with $\chi(p)=+1$ and $p\in\{a,b\}$. The criterion $p\in\{a,b\}$ is the explicit map from the composite witnesses to the solution. It is a choice of test. Other right-hand weights or other target solution equations require their own compatibility rule.

For example, at $D=7$ the address $3551=53\cdot67$ is rough, lies below $7^8$ and has PrimeEX coefficient 4. The shifted character at $53^2-1$ is $+1$. The FLog offset is $\log(67/53)>0$. Both 53 and 67 have independent split-prime certificates and occur on the address. The split prime 71 occurs elsewhere and cannot complete this fit. Requiring the *integer* $3551$ itself to be the solution prime would also reject it. In fact, every same-address prime has $a=b$, so an off-diagonal match to a prime at the identical integer is impossible.

A positive-mass test must project the surviving tuples to distinct solution primes. The same prime can have many composite witnesses. For $A$ the distinct accepted composites and $S_A$ the distinct primes certified at their endpoints, write $s=\sum_{Y<q\le Z}1/q$ over all primes. Assign one compatible $p$ to each $n$. Since $g(pm)\le2g(m)$ and $m$ has rank one or two,
\[
 \sum_{n\in A}\frac{g(n)}n\ \le\ (4s+4s^2)\sum_{p\in S_A}\frac1p
 \ \le\ (4s+4s^2)h .
\]
Elementary Mertens summation gives $s=\log4+o(1)$. This turns a uniform positive lower bound on the left into the required split-prime harmonic mass. Computing witnesses from known split primes verifies the matching rule but cannot establish that lower bound on unexamined conductors.

| Discriminant magnitude $D$ | Composite addresses with both witnesses | Accepted composite-to-prime incidences | Distinct solution primes |
|---:|---:|---:|---:|
| 163 | 49 | 98 | 10 |
| 427 | 43 | 86 | 8 |
| 907 | 99 | 198 | 10 |
| 1483 | 15 | 30 | 5 |
| 2683 | 20 | 40 | 5 |
| 5923 | 68 | 136 | 9 |
| 7, full rough window | 64,793 | 129,586 | 5,141 |

For the six named conductors we took 16 actual primes at four endpoint-derived thresholds per conductor and tested every rank-at-most-three product from that alphabet. The upper clip retained 560 addresses per conductor. Those six studies are exhaustive within their selected alphabets. At $D=7$ we tested all 799,488 rough addresses in $(49,5,764,801]$. The last row measures a projected harmonic mass enclosed between 0.51564768890 and 0.51564768896.

### What the asymmetric collar detects

Over a full register of odd lifts the square and shifted-square character sums are $\varphi(D)$ and $\mu(D)$. Restricting to units changes the shifted sum to zero. The map $x\mapsto-x$ preserves both square observations and interchanges split with inert units. Consequently the entire joint histogram of these observations is identical on the two sign classes. At $D=163$ each has 40 negative shifted values, one zero and 40 positive values. At $D=427$ each has 58 negative values, 64 zeros and 58 positives. For conductors divisible by 3 the shifted character is zero at every rough unit. The matched physical weights or an oriented face therefore have to supply the distinguishing information.

On every requested conductor, 2 is inert. For odd $x>1$, $8\mid x^2-1$, so $g(x^2-1)=0$. The right crystal can carry this shift as a label of the original rough address. It cannot send that shifted product directly back through the same rough PrimeEX gate. The full FLog of the neighboring pair $x-1,x+1$ has at most $2/(Y\log B)$ total reciprocal magnitude in base $B$ beyond $Y$. Separated LPF/GPF rails permit larger offsets. For the corresponding statistic $J=\sum_{n\in\mathcal C}(g(n)/n)\log(\mathrm{GPF}(n)/\mathrm{LPF}(n))/\log Y$, the rank bounds give $J\le4(h^2-H_2)+(4/3)(h^3-H_3)$, where $H_j$ is the sum of $p^{-j}$ over split target primes. A positive lower bound on $J$ would provide a second receiver.

The old 0.9546–0.9763 figures were lower bounds on a two-sector relative split/inert margin on $(D^2,2D^2]$. The original observable and binning reproduce the four historical entries and give 0.963376672 and 0.975392606 at 427 and 1483. Our asymmetric test uses a different pair of forms on the same-address matched species. At 907 the coarse margin is 0.9983607 and the FLog-resolved margin is 0.6666680. At 1483 one selected sector has positive right weight and zero left weight, giving zero margin despite the large original-form lower bound. In the Liouville desert the right crystal remains occupied and the primitive left crystal vanishes. All the new test margins in that model are zero.

The native cubic series solves $x=t+c x^3$ on its certified interior $27|c|t^2<4$. The dimensionless series variable is $u=ct^2$. The test has no established map from a matched arithmetic mass or spectral margin to this $u$. The cubic branch includes $u=0$ and $S(0)=1$, compatible with a vanishing left mass. An exclusion of the desert requires an arithmetic bound on a middle record that every valid solution must satisfy. The source audit identifies 13 retrieved native files with checksums and records which assertions are covered by the archived build.

### Pairwise GAP-L1 on individual shells

For a fixed late quotient $n>N^\beta$ the cofactor interval has length $2N/n$. Once $N^{\beta-1}\ge2$ it contains at most one integer. Reversing to the owner primes preserves exact phase and proper-square onsets, but no complete period remains on that individual fibre. The actionable cancellation is between different hits at the **same cofactor phase**. The fourth-root identity keeps $M_0-M_1+2M_2/3$ and the small repeated-triprime correction.

At $\beta=9/8$ we tested all five requested $N$ under three frozen banks. Independent phase maximization of the three components exceeded $2N$ in every case. Requiring a single shift for all components gave these certified normalized upper endpoints.

| $N$ | Canonical 30 | Min-jump 30 | Two-group 210 |
|---:|---:|---:|---:|
| 10,000 | 0.106955 | 0.082152 | 0.313764 |
| 48,925 | 0.050605 | 0.042029 | 0.205922 |
| 100,000 | 0.020009 | 0.018673 | 0.146294 |
| 250,000 | 0.029351 | 0.028790 | 0.073509 |
| 1,000,000 | 0.011597 | 0.008381 | 0.037670 |

Every proper pair satisfies $N^{\beta/2}<pq<(U/2)^{3/4}$, so the extreme requested bands are empty. At $N=10^6$ the two middle bands held 228,362 and 225,247 pair marks. The canonical phase RMS was $0.007457N$ on $N/2\le pq\le2N$ and $0.225351N$ beyond $2N$. The signed pair sum was negative in all 15 tests, so replacing its coefficient 1 by $2/3$ increased the signed expression in those tests. The benefit of $2/3$ is exact cancellation of a squarefree-triprime face. It has no automatic favorable sign on signed sums.

The residue-class covariance now also has an exact decomposition by Ramanujan conductor. For the two-group 210 reset the coefficients of conductors 1 and 30 vanish identically. On the complete rationalized $10^6$ histogram conductor 7 contributed 28.13% of translated variance, while conductor 210 supplied the largest positive term at the physical phase. These statistics separate two different targets for analytic bounds. All five test values are less than $2^{500}$, so none admits even prime 2 under $W\le N^{1/500}$. The finite data therefore validate frozen-bank arithmetic. The required all-shell, growing-reset margin remains open.

### The fixed-ratio block engine

A sparse squarefree factorial bank with largest head prime 49,999 and the original Möbius head pins gives an unconditional no-PNT result. If $w$ is its height,
\[
 e=\sum_{j\ge1}\frac{|1-w(j)|}{j(j+1)}\le0.001003253540218.
\]
These are the exact physical quotient lengths. A density-two bound from the elementary Selberg square gives $|\psi(x)/x-1|\le e+o(1)$. For $\lambda=c^2$, the direct bounds on the physical log mass divided by $x$ are $L=\lambda-1-(\lambda+1)e$ and $U=\lambda-1+(\lambda+1)e$. Applying the native full species debit gives $L-(1227/4000)U$.

* At $c=1.00101$ the direct lower bound exceeds 0.0000124854.
* At $c=1.00190$ the full native surplus lower bound exceeds 0.0000098629.
* At the second ratio every sufficiently large block has more than **5.9%** of its shells with prime log mass at least $N/2$. More than **0.064764%** have strictly positive full native surplus. These fractions concern separate properties. The bound uses the uniform per-shell upper estimate $(8+o(1))N$ for prime log mass.

This is a new admissible bank and a different error estimate from the previous 53# variance-minimizing Schur calculation. Uniform decay of the sufficient absolute norm for this sparse family is itself equivalent to PNT. That observation identifies the extra input required by this route. Neither an exact asymptotic floor nor an all-ratio zero-PNT theorem for the specified Schur/CRT engine has been established. Positive frequency in a fixed-ratio block also leaves the individual-shell Legendre problem open.

### The twisted late sum and parity test

For $B=\sum|b_d|=D^{o(1)}$, Burgess cancellation on the cofactor removes each of the three $j>\sqrt D$ bands at cost $O_\nu(BD^{-1/16+\nu}\log D)$. Splitting off the bounded two-primary factor of a fundamental conductor permits the cubefree Burgess bound on its odd part. For any fixed small $\kappa>0$, only $j\le D^{1/4+\kappa}$ is needed up to $o(1)$. This localizes the signed prime-window obligation. Two normalized banks meeting the same absolute projection error budget differ in their full $T_\chi$ by $o(1)$.

For the numerical Liouville litmus we used $a_j=1$ and $\epsilon=1/8$. The full-band enclosures separate $T_\chi$ from $T_\lambda$ on all six conductors. The smallest certified lower endpoint for $6-T_\chi/\log D$ exceeds **0.68902**, at 163. At 5923 the respective full-sum bounds are $T_\chi<38.11927$ and $T_\lambda>49.06833$. The six large windows use proved analytic enclosures and exact arithmetic on specified physical subwindows. The small $D=7$ check sums all 9,017,012 physical pairs. The theoretical Liouville comparison on the growing reset gives $T_\lambda=6\log D+o(1)$ using classical untwisted estimates. The zero-PNT restriction pertains to the block theorem.

The smooth/rough PrimeEX split gives a second actionable condition. An eventual uniform lower bound on $L(1,\chi)\prod_{p\le D^2}(1-\chi(p)/p)$ exceeding $8e^\gamma/31$ by a fixed margin would imply $h\gg1$. All six finite products are close to one. No eventual bound of the required strength has been proved.

### The Goldbach V13 rows

The twelve historical rows have 7,602 prime-cofactor incidences, 5,702 donors clearing 6 and 4,760 obstructions. The surplus is **942**. The fourth-root lower-leg totals are $M_0=1924,M_1=1137,M_2=230,Q_{\rm sq}=5$. At $M=1,000,000,007$ there are 188 survivors, and at $M=1,000,000,008$ there are 460. Every upper endpoint here is $\ell k$, a semiprime or a prime square. These are donor addresses usable in an ownership argument. The global PA–PA receiver still needs its strict composite-union margin. Combining the fixed-ratio prime estimate with the reciprocal clips proves $Q_{\rm sq}/|P|=O(M^{-1/8}\log M)$ on fixed-index natural successor rows without PNT.

Universal strict surplus on each eligible row is false. At $M=342$, $\ell=19$ is the first eligible owner, every prime cofactor clears 6, and all four are obstructed. More generally take $M=\ell(\ell-1)$ with $\ell\equiv4\pmod{15}$ prime, $\ell\ge19$. The only candidate for prime lower reflection has $k=2\ell-3$, divisible by 5. At arbitrary primitive owners there are also three-frame failures. Seven benchmark triples did have positive three-frame lower bounds, reaching 791 certified against an observed 848 in the largest example. All are finite statements on specified carriers.

### Verification and proof ledger

Extract the zip and run **`python -B verify_v3.py`**. The verifier checks the manifest and regenerates the shell, spectral, block, character, donor and three-Geode receipts. Python's standard library suffices. A C++ accelerator is optional for the larger quotient grid. The package includes both versions of the mission and a source-custody ledger. The two prior archives were rehashed against 161 manifest entries, including the nested set-test manifest.

| Proof target | Current status | Obligation that changes the conclusion |
|---|---|---|
| Three-way fit | Exact finite address join, independent solution check, and harmonic projection inequality | Lower-bound the mass surviving all three requirements uniformly |
| Individual-shell GAP-L1 | Exact support, reversals, spectral identities and 15 frozen-bank tests | Uniform signed physical-phase estimate under the growing reset |
| Block ladder | Positive direct and full-species fixed-ratio theorems and explicit positive shell frequencies | A uniform bound for the specified Schur/CRT family |
| Twisted split-prime bound | Reduction to short cofactors and finite separation on six conductors | Character-specific short-prime-window saving or a uniform truncated Euler-product bound |
| V13 Goldbach | Checked fourth-root and three-frame counts, with counterexamples to universal row positivity | A donor-to-PA–PA transfer on the global carrier with a strict width margin |

The track notes contain the stepwise derivations, all recorded assumptions, exact numbers and source links. The main external analytic inputs for the character track are the Burgess bound, Ramaré's Liouville harmonic bound and Rosser–Schoenfeld's prime harmonic estimates. Diamond and Erdős identify the PNT-equivalent input in the related asymptotic truncated Möbius method. The Geode series and arithmetic carrier have separate source records. [Burgess bounds](https://www.homepages.ucl.ac.uk/~ucahpet/Burgess.pdf) · [Ramaré](https://doi.org/10.4064/aa165-1-1) · [Rosser–Schoenfeld](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf) · [Diamond–Erdős](https://combinatorica.hu/~p_erdos/1981-11.pdf) · [Wildberger–Rubine](https://compasstech.com.au/gxwcatalan/hcgeode.pdf)
