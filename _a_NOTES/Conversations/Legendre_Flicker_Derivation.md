# Legendre Flicker on the physical square shell

A derivation from the Exact Species Catalan coefficient and the cube-root survivor identity. The target is a prime strictly between consecutive squares. A marker records the two species that survive the head screen, and the exponent records the physical position. This lets one read an address, a cardinality, or a signed Catalan mass from the same construction.

## 1. Place the strikes

For an integer $N\ge2$ put $L=N^2$, $H=2N$, $U=L+H=(N+1)^2-1$, and $n=L+u$ with $1\le u\le H$. Define $z$ by $z^3\le U<(z+1)^3$. No floating-point root is involved. The first shell, $N=1$, contains $2$ and $3$ and can be handled directly.

On the physical offset axis each divisor $d$ has one strike phase,

$$
D_{N,d}(u)=[u\equiv\beta_N(d)\pmod d],\qquad
\beta_N(d)=(-N^2)\bmod d.
$$

For a fixed period the move to the next square is exact,

$$
\beta_{N+1}(d)\equiv\beta_N(d)-(2N+1)\pmod d.
$$

The step is $2N+1$ because the intervening square is excluded from both shells. The next shell has $2N+2$ offsets. Recompute the cube cutoff and the active source lists for that shell.

Use the parity seed $2$ and all Pven primes (odd primes) through $z$ to form the head. Define its surviving bit and the number of remaining source strikes by

$$
R_z(n)=\prod_{r\le z,\ r\text{ prime}}(1-[r\mid n]),\qquad
h_N(u)=\sum_{z<p\le N,\ p\text{ prime}} D_{N,p}(u).
$$

## 2. Why only two species survive

Any surviving composite has at least two prime factors with multiplicity. Three such factors would give $n\ge(z+1)^3>U$. It is therefore a product $pq$, with $p\le q$. If both were at most $N$, their product would be at most $N^2$. If both exceeded $N$, their product would be at least $(N+1)^2$. Hence every surviving composite satisfies

$$
z<p\le N<q,\qquad p=\operatorname{LPF}(n),\qquad q=\operatorname{GPF}(n).
$$

It is a pure P-2 address, with one remaining strike owner $p$. Prime squares (SQ-A) cannot occur in the open square shell. Every prime in the shell exceeds $N$ and has zero remaining strikes. Thus on $R_z=1$ the value $h_N$ equals one for P-2 and zero for P-A. Conditioning matters. For example, $105=3\cdot5\cdot7$ at $N=10$ has two remaining-source strikes and was already removed by the head.

## 3. Generate and read the two species

For any rational address weight $w(n)$, introduce a formal species marker $T$ and a physical-offset marker $X$. Define

$$
\mathcal L_N(X,T;w)
=\sum_{u=1}^{2N} R_z(L+u)\,w(L+u)X^u
       \bigl(1+(T-1)h_N(u)\bigr).
$$

On a surviving prime the last factor equals $1$. On a surviving semiprime it equals $T$. In particular,

| Readout | Meaning |
|---|---|
| $\mathcal L_N(X,0;1)$ | One monomial at each prime offset. |
| $[T]\mathcal L_N(X,T;1)$ | One monomial at each head-clear pure P-2 offset. |
| $\mathcal L_N(1,1;1)$ | Total head-clear cardinality. |
| $\mathcal L_N(1,0;c)$ | Exact signed Catalan mass of the prime addresses. |
| $\mathcal L_N(1,0;\chi_4 c)$ | Positive sum of $1/n^2$ over the prime addresses. It is positive precisely when the shell contains a prime. |

Here $c(n)=\chi_4(n)/n^2$, with sign $+1$ on $1\bmod 4$ and $-1$ on $3\bmod 4$. All head-clear addresses are odd. At an odd physical address $n=L+u$, multiplying $[X^u]\mathcal L_N(X,0;c)$ by $\chi_4(n)n^2$ recovers its prime membership bit exactly. On an owned address $c(pq)=c(p)c(q)$. An optional factor $[n\equiv a\pmod b]$ in $w$ restricts any readout to the specified physical rail.

## 4. Compute the owners using the same head

For each prime $z<p\le N$, the possible cofactors are the integers in

$$
\left(\left\lfloor L/p\right\rfloor,\left\lfloor U/p\right\rfloor\right].
$$

Every such $q$ satisfies $q>N$ and $q\le U/p<(z+1)^2$. Any composite $q$ in that interval has a prime divisor at most $z$. Screening with the same head therefore identifies exactly the admissible $q$. Deposit the term at its physical offset $pq-L$, with weight $w(pq)$. No target-address or large-cofactor primality oracle is needed.

For an implementation using only counts, let $Q_z(t)=\sum_{1\le m\le t} R_z(m)$, including the unit when $t\ge1$. The prime count is

$$
\boxed{\displaystyle
\pi(U)-\pi(L)=Q_z(U)-Q_z(L)
-\sum_{z<p\le N,\ p\text{ prime}}
  \left(Q_z(\lfloor U/p\rfloor)-Q_z(\lfloor L/p\rfloor)\right).}
$$

Expanding a quotient-head intersection into a raw physical period can produce $pd>2N$. The exact owner formula alone therefore does not establish a certificate from raw periods capped at $2N$. The following shell admits a shorter certificate.

## 5. Work the shell from 100 to 121

Here $N=10$, $U=120$, $z=4$. Clearing the $2$ and $3$ phases leaves $101,103,107,109,113,115,119$. The owner $5$ has quotient interval $21$ through $24$, with only $23$ head-clear. The owner $7$ has quotient interval $15$ through $17$, with only $17$ head-clear. Thus

$$
\mathcal L_{10}(X,T;1)
=X+X^3+X^7+X^9+X^{13}+T(X^{15}+X^{19}).
$$

The prime cardinality is five. On the very same offsets the native prime projection is

$$
\mathcal L_{10}(X,0;c)
=\frac X{101^2}-\frac{X^3}{103^2}-\frac{X^7}{107^2}
 +\frac{X^9}{109^2}+\frac{X^{13}}{113^2}.
$$

A shorter source-only calculation already certifies a positive surplus. Let $C_d=\lfloor120/d\rfloor-\lfloor100/d\rfloor$. The head count is $C_1-C_2-C_3+C_6=20-10-7+4=7$. Each owner can claim at most its odd strikes. For $5$ the cap is $C_5-C_{10}=4-2=2$, and for $7$ it is $C_7-C_{14}=3-1=2$. Therefore at least $7-2-2=3$ prime addresses survive, using physical periods no larger than $14$ and no target labels.

## 6. What remains to prove

Legendre's conjecture would follow if the head-clear supply exceeded the sum of the disjoint owner counts for every $N$. An admissible lower bound for the supply exceeding admissible upper bounds for those owners would suffice. The exact species identity makes that the remaining inequality. It provides a finite test for each shell and leaves the uniform inequality open.

## Source and check ledger

| Item | Status |
|---|---|
| Native Catalan coefficient and exact support | From ExactExtract.md. |
| Cube-frontier survivor identity, physical Flicker phases, disjoint owner projections | From IdeasConvoContinued.pdf. |
| Square-shell specialization | Derived here. The square endpoints force the head-clear P-2 owner and its cofactor onto opposite sides of $N$. |
| Finite reference check | For every $N=2,\ldots,256$, the companion matched an independent Eratosthenes prime-address set, a direct head-clear set, and prime owner factorizations. It also checked Catalan products and the square-to-square phase shift. |
| Native cross-check | The printed 5iBER classifier passed its self-tests. Using its default complete bank, its P-A addresses, head-clear P-2 factors, and signed Catalan coefficients agreed at $N=2,3,4,5,10,32,64,128,208,210,256$. At $N=128$, $43$ head-clear addresses split into $24$ primes and $19$ owned P-2 addresses. |
| Formal status | The displayed identities have elementary proofs above. No new Lean declaration was compiled for this derivation. |

[ExactExtract.md](https://docs.google.com/document/d/1POijEJ-y3WbdtGLzi-6-oz3WDIlxcW7p/edit?usp=drivesdk) · [IdeasConvoContinued.pdf, pp. 4, 9–12, 29–37](https://drive.google.com/file/d/15fSMVpO4uCZqvfeHeVLTUM5ZlctK-pQX/view?usp=drivesdk)

Run `python legendre_flicker.py 10` for the example or `python legendre_flicker.py --check` for the 255-shell replay. The script uses the Python standard library and exact integer and fraction arithmetic.
