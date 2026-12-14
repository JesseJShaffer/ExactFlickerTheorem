# V13 Goldbach upper bounds without a physical cell catalog

The twelve V12 rows admit a catalog-free calculation of their exact projected quota. A cube-root screen on each leg turns the large-factor part into a disjoint union of proper first-owner clocks. The total is \(6687+831-2482-276=4760\). An independent bound using only aggregate first and second moments of the reflected clock groups gives 4,767, 4,761 and 4,760 at block widths 30, 12 and 4. All counts retain the original physical interval and its floor endpoints.

## The two proper square onsets

Write \(E=2M\), take a prime row owner \(\ell>\sqrt{M-1}\), and define
\[
A=\max(\ell,\lfloor M/\ell\rfloor+1),\qquad U=\lfloor(E-3)/\ell\rfloor,\qquad x=E-\ell k.
\]
On the nonempty interval \(I=[A,U]\) one has \(3\le x\le M-1\). For the canonical V12 cutoff \(q_0\) equal to one more than the greatest prime at most \(\sqrt{M-1}\), the selected addresses are the prime \(k\in I\) for which \(x\) is composite and \((x,6)=1\). Its actual LPF is then in \([5,q_0)\). This uses the native projected membership equivalence on eligible rows. The projection does not reconstruct the full RSC or GPF of the lower endpoints.

Let \(y=\lfloor(M-1)^{1/3}\rfloor\), \(u=\lfloor U^{1/3}\rfloor\), and assume \(A>u,\ y,u\ge3\), as on all benchmark rows. On the carrier \((x,6)=1\), let \(H\) be the union of the head clocks \(p\mid x,\ p^2\le x\) for primes \(5\le p\le y\). Write \(H_p\) for the proper clock with \(y<p<q_0\).

**Exact intersection law.** Outside \(H\), an endpoint in any tail clock is \(y\)-rough. Indeed \(x\ge p^2>y^2\), so any small head divisor would have proper onset. Three prime factors exceeding \(y\), counting multiplicity, have product at least \((y+1)^3>M-1\). Thus an occupied tail address outside \(H\) has a genuine lower P-2 or prime square. Its only proper large clock is the smaller factor, including the diagonal once. Therefore \(H_p\cap H_t\subset H\) for distinct tail owners. For any nonnegative mass on the cleared carrier,
\[
\mu\!\left(H\cup\bigcup_{y<p<q_0}H_p\right)
=\mu(H)+\sum_{y<p<q_0}\bigl(\mu(H_p)-\mu(H\cap H_p)\bigr).
\]
Only head–tail intersections are needed, on any block size. Before contracting the head, the intersection of two distinct raw prime clocks is the \(\operatorname{lcm}(p,t)\) clock with upper clip \(\ell k\le E-\max(p^2,t^2)\). The verifier checks this identity for each adjacent prime pair and removes cross-group duplicates in first-owner order.

On the cofactor leg let \(K\) be the set of \(k\) clearing every prime at most \(u\). All prime cofactors are in \(K\) since \(A>u\). Each composite \(k\in K\) is \(rs\) with primes \(u<r\le s\), and its only proper clock \(r\mid k,\ r^2\le k\) belongs to \(r=\mathrm{LPF}(k)\). For any reflected eligibility \(P\),
\[
|P\cap\{k\ {\rm prime}\}|=|P\cap K|-\sum_{u<r\le\sqrt U}|P\cap K\cap\{r\mid k,\ r^2\le k\}|,
\]
where \(r\) runs over primes. Any partial sum of the disjoint debits gives a certified upper bound. Its excess counts the omitted eligible semiprimes and squares.

## Four integer counts from sparse congruences

Put \(W_t=\prod_{p\le t}p\). On \(3\le x\le M-1\) the indicator of a proper lower head hit with low-owner clearance equals
\[
B(x)=\mathbf1_{(x,6)=1}-\mathbf1_{(x,W_y)=1}
-\sum_{5\le p\le y,\ p\ {\rm prime}}\mathbf1_{x=p}.
\]
Subtracting the actual prime seed preserves proper onset at the bottom of the reciprocal rail. Outside this head, the selected large lower owner contributes
\[
T(x)=\mathbf1_{(x,W_y)=1}\sum_{y<p<q_0,\ p\ {\rm prime}}\mathbf1_{p\mid x,\;p^2\le x}.
\]
Thus \(B+T\) gives the exact lower selection. For each \(F=B,T\) first sum \(F(E-\ell k)\) over \(k\in[A,U]\) satisfying \((k,W_u)=1\). For each residual cofactor prime \(r\) subtract its evaluation on \(k=rs\) with
\[
\max(r,\lceil A/r\rceil)\le s\le\lfloor U/r\rfloor,\qquad(s,W_u)=1 .
\]
For the mixed tail term \(p\mid E-\ell r s\) requires \(\gcd(p,\ell r)\mid E\), and the physical upper clip is \(s\le\lfloor(E-p^2)/(\ell r)\rfloor\). This covers \(p=r\mid E\) without an invalid inverse. Each compatible clock is a single residue class with an exact floor-difference count. Head exclusions can be evaluated by small strike words or inclusion–exclusion on head residue classes. The bilateral verifier uses head words, individually clipped progressions, and an explicit seed subtraction. It never constructs the set of prime \(k\), the full reflected-composite mask, or an indexed species catalog.

| Twelve-row count | Small reflected owner | Unique large reflected owner | Total |
|---|---:|---:|---:|
| Upper cofactor clears its cube-root head | 6,687 | 831 | 7,518 |
| Upper cofactor is a residual P-2 or square | 2,482 | 276 | 2,758 |
| Upper cofactor is prime | **4,205** | **555** | **4,760** |

## Coarse blocks and restricted intersection information

On a block \(J\), let \(C_J\) bound projected eligible addresses after the chosen cofactor debits. Let \(Q_J\) be its cofactor prime count, supplied separately at the block endpoints by Legendre's partial-sieve recursion. Then \(\sum_J\min(C_J,Q_J)\) is a rational prefix-price certificate. Set the price to 1 when \(Q_J<C_J\), otherwise 0, and set the terminal price to zero. The verifier evaluates the cumulative Abel expression independently of the block minima. These bounds use no prime cofactor positions.

| Cofactor information | Cap only | Width 30 | Width 12 | Width 4 |
|---|---:|---:|---:|---:|
| Clear 2, 3, 5, 7 | 10,260 | 6,676 | 6,067 | 5,123 |
| Clear the cube-root head | 7,518 | 5,948 | 5,478 | 4,954 |
| Also debit residual \(r\le2u\) | 6,205 | 5,454 | 5,149 | 4,863 |
| Debit through \(r\le3u\), total cutoff | 5,456 | 5,114 | 4,945 | 4,811 |
| All proper residual debits | **4,760** | **4,760** | **4,760** | **4,760** |

A distinct two-moment certificate uses the one cube-head event and individual tail events. Their multiplicity \(m\) satisfies \(m\le3\) since three tail primes exceed \(M-1\) in product. Let \(S_1=\sum_i\mu(H_i)\) and \(S_2=\sum_{i<j}\mu(H_i\cap H_j)\) on the prime-cofactor carrier, including the head as one event. Then
\[
\left\lfloor S_1-\tfrac23 S_2\right\rfloor
=|\text{union}|+\left\lfloor\#\{k:m(k)=2\}/3\right\rfloor .
\]
This follows by evaluating \(m-(2/3)\binom m2\) at \(m=0,1,2,3\). Any four consecutive addresses contain at most two possible cofactors clearing 2 and 3, hence this certificate is exact there. The same property holds in six consecutive addresses. At widths 30, 12 and 4 the respective upper totals are **4,767, 4,761 and 4,760**. These inputs include aggregate clock intersections on the actual prime-cofactor carrier. They cost more to supply than the ordinary prime-prefix differences in the previous table.

An alternative fixed head through 29 followed by adjacent prime-clock pairs admits an a priori upper bound \(R\) on distinct occupied groups by multiplying the smallest primes in distinct groups. For odd \(j\),
\[
\mathbf1_{m>0}\le
\sum_{t=1}^j(-1)^{t+1}\binom mt-\frac{j+1}{R}\binom m{j+1}.
\]
For \(m\ge1\), the excess equals \(\binom{m-1}{j}(1-m/R)\). The rank bound is 4 on the six smaller rows and 5 on the other six. Flooring rowwise, order two gives 6,099, order four gives 4,797, and ordinary order five gives 4,760. Each moment contracts a sum of physical clock intersections. The evaluator uses parallel binary counters to avoid expansion of the raw subset lattice.

| \(M\) | \(\ell\) | Shared prime ceiling | Cube-head cap | \(3u\), width 30 | \(3u\), width 12 | \(3u\), width 4 | Fixed-head order four | Exact quota | Persistent at \(M+1\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 1,451 | 189 | 222 | 156 | 154 | 152 | 152 | 152 | 60 |
| 2,097,153 | 1,453 | 187 | 228 | 162 | 160 | 158 | 157 | 157 | 58 |
| 2,097,153 | 1,459 | 185 | 223 | 154 | 153 | 150 | 149 | 149 | 58 |
| 2,097,154 | 1,451 | 189 | 113 | 77 | 76 | 75 | 75 | 75 | 0 |
| 2,097,154 | 1,453 | 187 | 112 | 79 | 76 | 74 | 73 | 73 | 0 |
| 2,097,154 | 1,459 | 185 | 109 | 76 | 75 | 74 | 72 | 72 | 0 |
| 111,546,646 | 10,567 | 1,084 | 730 | 519 | 498 | 470 | 459 | 455 | 0 |
| 111,546,646 | 10,589 | 1,080 | 706 | 499 | 479 | 451 | 445 | 441 | 0 |
| 111,546,646 | 10,597 | 1,076 | 732 | 521 | 493 | 471 | 462 | 459 | 0 |
| 111,546,648 | 10,567 | 1,084 | 1,450 | 960 | 934 | 914 | 916 | 907 | 394 |
| 111,546,648 | 10,589 | 1,080 | 1,453 | 970 | 937 | 920 | 928 | 919 | 384 |
| 111,546,648 | 10,597 | 1,076 | 1,440 | 941 | 910 | 902 | 909 | 901 | 389 |

## Frame turnover and exact zero persistence

Fix primes \(\ell,k>3\) in their respective roles and take \(k\) in the common physical window for \(M\) and \(M+1\). For the odd endpoints \(x=2M-\ell k,\ x+2\), \((x,x+2)=1\). Neither an odd owner nor a nontrivial complementary factor persists. Distinct owners \(p,t\) can hit successively via \(\ell k\equiv2M\bmod p,\ \ell k\equiv2M+2\bmod t\), with both square onsets. The native semiprime identity \(ab-((a-1)(b-1)-1)=a+b\) locates that diagonal neighbor at gap \(a+b>2\) for factors \(a,b\ge2\). A two-unit transport along that diagonal is impossible.

Both endpoints can clear 3 only when \(x\equiv2\bmod3\), hence \(\ell k\equiv2M+1\bmod3\). If \(M\equiv1\bmod3\), this would require \(3\mid\ell k\). Therefore the entire obstruction sets are disjoint on the common window in this phase, independently of lower rank. Their combined cardinality is at most the shared prime-carrier count. On the other phases retained addresses must lie in the specified cofactor residue. Across three consecutive frames at most two endpoints per common prime address clear 3. For \(M=2{,}097{,}153,\ell=1451\), 60 retained addresses change lower owner, 92 release, and 15 enter, yielding 152 to 75. On all six starting rows with \(M\equiv1\bmod3\), the intersection is empty. This two-row law leaves the separate donor-supply problem open.

## Verification and scope

Run the following in this directory with standard Python 3. The optional V12 archive is read only after all rows, bounds and address hashes have been computed. In the archived replay all twelve hashes and counts agree. Omitting the flag changes only the comparison-status label. The bilateral evaluation reproduces all twelve quotas and the debit on every complementary cofactor axis.

~~~sh
python catalog_free.py --output goldbach_receipt.json
python bilateral_cube.py --output bilateral_receipt.json
python clock_moments.py --output moment_receipt.json
~~~

The symbolic results and finite certificates require no conjectural prime-density input. They replace factorization-defined key enumeration by two head sieves, proper tail strikes and clipped residue counts. The evaluation cost still grows with the physical window, the owner bases and the residual mixed intersections. The method determines projected occupancy; a uniform strict comparison with native donor supply remains open. These results have not been compiled in Lean.
