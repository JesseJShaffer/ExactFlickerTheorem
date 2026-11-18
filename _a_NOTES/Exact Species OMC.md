
# Exact-Species OMC

5UP / MUR / 5iBER / FiberSpace — Arithmetic, modular geometry, topology, and formalization status

Exact-Species OMC combines the Exact Species classification of integers with the Omega-Modular-Complement construction. It assigns every source-complement pair an exact prime-exponent species, records the primes responsible for its modular divisibility, and places those species into the physical geometry of an even target.

It connects five mathematical structures:

1. Prime-factor geometry: the exact prime bases, exponents, LPF, GPF, and cofactor of each integer.
2. Species combinatorics: unique exponent partitions, species counts, first activation positions, and generating functions.
3. OMC complement fibers: the species and modular signature of \\(E-s\\) for each source \\(s\\).
4. MUR geometry: reflected endpoints, physical radii, products, Secants, and Shears.
5. Owner and capacity accounting: exact composite obstruction classes, overlaps, prime-power strikes, and source-to-physical placement.

The October 13 comprehensive Exact Species record, October 15–17 constructive partition work, October 17 PrimeEX integration, and October 23 fixed-GPF and Track A research provide the main mathematical foundation.

## 1. The fundamental Exact Species definition

Let

\\[ P_1=2\<P_2=3\<P_3=5<\cdots \\]

be the ascending sequence of primes.

Every integer \\(n\ge2\\) has a unique representation

\\[ \boxed{ n=\prod\_{i\ge1}P_i^{e_i(n)} } \\]

with finitely many positive exponents.

The full, prime-labelled signature is

\\[ \boxed{ \mathcal E(n)=\\{(P_i,e_i(n)):e_i(n)>0\\}. } \\]

This uniquely reconstructs the integer.

### 1.1 Exact species as an exponent partition

Arrange the positive exponents in descending order:

\\[ \boxed{ \lambda(n)=(a_1,a_2,\ldots,a_k), \qquad a_1\ge a_2\ge\cdots\ge a_k\ge1. } \\]

This is the Exact Species shape.

Equivalently, define an exponent histogram

\\[ \boxed{ h_a(n)=\\#\\{p\in\mathbb P:v_p(n)=a\\}. } \\]

The histogram records how many distinct primes appear at each exponent.

The resulting arithmetic invariants are

\\[ \boxed{ \omega(n)=\sum\_{a\ge1}h_a(n)=k, } \\]

\\[ \boxed{ \Omega(n)=\sum\_{a\ge1}a\\,h_a(n) =\sum\_{i=1}^{k}a_i. } \\]

The repeated-exponent excess is

\\[ \boxed{ \Delta\_{\mathrm{EX}}(n) =\Omega(n)-\omega(n) =\sum\_{a\ge1}(a-1)h_a(n). } \\]

These are exact identities for every integer \\(n\ge2\\).

### 1.2 Species shape versus labelled identity

For example,

\\[ 12=2^2\cdot3,\qquad 18=2\cdot3^2. \\]

Both have

\\[ \lambda=(2,1), \qquad \omega=2,\quad\Omega=3. \\]

Their labelled signatures are respectively

\\[ \mathcal E(12)=\\{(2,2),(3,1)\\}, \\]

\\[ \mathcal E(18)=\\{(2,1),(3,2)\\}. \\]

The species shape describes multiplicative structure. The labelled signature determines the actual integer and its modular placement.

This distinction is fundamental to Exact-Species OMC, because two integers of the same species can occupy different residue classes and have different LPF owners.

## 2. The eight canonical Exact Species families

The historical native classification uses eight disjoint named families covering all integers \\(n\ge2\\).

| Family                        | Exact exponent shape             | Example                       |
| ----------------------------- | -------------------------------- | ----------------------------- |
| Prime                         | \\((1)\\)                        | \\(7\\)                       |
| Mixed semiprime               | \\((1,1)\\)                      | \\(15=3\cdot5\\)              |
| Prime square                  | \\((2)\\)                        | \\(25=5^2\\)                  |
| Three-factor squarefree       | \\((1,1,1)\\)                    | \\(105=3\cdot5\cdot7\\)       |
| Three-factor squarelike       | \\((2,1)\\)                      | \\(45=3^2\cdot5\\)            |
| Prime cube                    | \\((3)\\)                        | \\(125=5^3\\)                 |
| Higher squarefree complex     | \\((1^k),\ k\ge4\\)              | \\(210=2\cdot3\cdot5\cdot7\\) |
| Higher repeated-prime complex | \\(\Omega\ge4,\ \Omega>\omega\\) | \\(144=2^4\cdot3^2\\)         |

The last two families collect infinitely many exponent shapes. Their full PrimeEX histograms refine them into individual Exact Species.

The integers 0 and 1 have separate foundational roles: 0 is the additive zero element, while 1 is the multiplicative unit with empty prime support.

### 2.1 The complete refinement hierarchy

The exact classification can be organized as

\\[ \boxed{ \begin{aligned} \text{Prime-labelled factorization} &\longrightarrow \text{Exponent shape }\lambda\\\ &\longrightarrow(\omega,\Omega)\\\ &\longrightarrow\text{Eight-way species}\\\ &\longrightarrow\text{Species population counts}. \end{aligned} } \\]

The finest coordinate recovers the number itself. Every coarser coordinate groups integers sharing a particular structural property.

For a specified shape \\(\lambda\\), define

\\[ \boxed{ \mathcal S\_\lambda =\\{n\ge2:\lambda(n)=\lambda\\}. } \\]

Unique factorization gives the disjoint partition

\\[ \boxed{ \\{2,3,4,\ldots\\} = \bigsqcup\_\lambda\mathcal S\_\lambda. } \\]

This exact partition holds over the entire positive integer domain above one.

### 2.2 Examples of deeper species

| Integer | Factorization                    | Shape \\(\lambda\\) | \\((\omega,\Omega)\\) |
| ------- | -------------------------------- | ------------------- | --------------------- |
| 81      | \\(3^4\\)                        | \\((4)\\)           | \\((1,4)\\)           |
| 135     | \\(3^3\cdot5\\)                  | \\((3,1)\\)         | \\((2,4)\\)           |
| 225     | \\(3^2\cdot5^2\\)                | \\((2,2)\\)         | \\((2,4)\\)           |
| 315     | \\(3^2\cdot5\cdot7\\)            | \\((2,1,1)\\)       | \\((3,4)\\)           |
| 675     | \\(3^3\cdot5^2\\)                | \\((3,2)\\)         | \\((2,5)\\)           |
| 2,310   | \\(2\cdot3\cdot5\cdot7\cdot11\\) | \\((1,1,1,1,1)\\)   | \\((5,5)\\)           |

Every finite exponent partition occurs as the species of infinitely many integers. This follows by assigning its exponents to arbitrarily large distinct prime bases.

Status: The classification, disjointness, and realizability statements are universal arithmetic consequences of unique prime factorization. The research records report corresponding native Lean species definitions, support/depth interfaces, and physical species partitions.

Source: [Exact Species Mathematical Definitions v2, October 17](https://drive.google.com/file/d/1Lm5KVEIRcz4M8B9oFgoEwfDXFqcb5n7S/view?utm_source=chatgpt.com).

## 3. Exact Species combinatorics — universal counts to infinity

One of the strongest results in the Exact Species research is that every exponent shape has an exact finite-prime-alphabet count.

Fix the first \\(n\\) primes

\\[ \mathcal P_n=\\{P_1,\ldots,P_n\\}. \\]

Let the desired species have histogram \\(h=(h_1,h_2,\ldots)\\), with

\\[ k=\sum\_{a\ge1}h_a\le n. \\]

Then the number of distinct integers formed from those prime bases with precisely that histogram is

\\[ \boxed{ A_n(h)= \frac{n!}{(n-k)!\prod\_{a\ge1}h_a!}. } \\]

The count is exact over the selected finite prime alphabet, with arbitrary positive exponents specified by the histogram and unrestricted product height.

### 3.1 Major species counting formulas

| Species                                                                  | Exact population among first \\(n\\) prime bases |
| ------------------------------------------------------------------------ | ------------------------------------------------ |
| Single prime power \\(p^a\\)                                             | \\(n\\)                                          |
| Two distinct primes \\(pq\\)                                             | \\(\binom n2\\)                                  |
| Three distinct primes \\(pqr\\)                                          | \\(\binom n3\\)                                  |
| \\(k\\) distinct primes                                                  | \\(\binom nk\\)                                  |
| One square and one distinct prime \\(p^2q\\)                             | \\(n(n-1)\\)                                     |
| \\(s\\) distinct prime squares                                           | \\(\binom ns\\)                                  |
| \\(s\\) squares and \\(k\\) distinct single-prime factors                | \\(\binom ns\binom{n-s}k\\)                      |
| \\(r\\) cubes, \\(s\\) squares, \\(k\\) single primes, on distinct bases | \\(\dfrac{n!}{(n-r-s-k)!\\,r!\\,s!\\,k!}\\)      |

More generally, fix

\\[ \omega(x)=k,\qquad\Omega(x)=t,\qquad1\le k\le t. \\]

Choose \\(k\\) distinct prime bases and distribute \\(t\\) prime-factor occurrences as positive exponents among them. The exact count is

\\[ \boxed{ A_n(k,t)= \binom nk\binom{t-1}{k-1}. } \\]

The first binomial coefficient chooses the sources; the second counts positive exponent compositions.

Status: Universal arithmetic, valid for all admissible positive \\(n,k,t\\).

### 3.2 Fixed-largest-prime-factor species

Now fix the greatest prime factor

\\[ g=P_j. \\]

For support size \\(k\\) and total depth \\(t\\),

\\[ \boxed{ A_g(k,t)= \binom{j-1}{k-1} \binom{t-1}{k-1}. } \\]

This counts distinct integer products with exact GPF \\(g\\), exact support \\(k\\), and total multiplicative depth \\(t\\).

Some useful cases are:

\\[ \begin{aligned} \text{Mixed semiprimes:}&\quad j-1,\\\ \text{Prime squares:}&\quad 1,\\\ \text{Squarefree three-factor:}&\quad\binom{j-1}{2},\\\ \text{Squarelike three-factor:}&\quad2(j-1),\\\ \text{Prime cubes:}&\quad1. \end{aligned} \\]

The total depth-\\(t\\) population having GPF \\(P_j\\) is

\\[ \boxed{ A(j,t)=\binom{j+t-2}{t-1}. } \\]

Its squarefree portion is

\\[ \boxed{ S(j,t)=\binom{j-1}{t-1}. } \\]

Its repeated-prime portion is

\\[ \boxed{ R(j,t)=A(j,t)-S(j,t). } \\]

For a particular exponent shape \\(\lambda\\) with \\(k\\) parts,

\\[ \boxed{ A_g(\lambda)= \binom{j-1}{k-1} \frac{k!}{\prod_a h_a!}. } \\]

These are infinite families of exact integer counts. They are also represented in the accepted source work around `TrackF_ES_SignatureChoiceRealization`.

### 3.3 Example: GPF 7

For \\(g=7=P_4\\), the depth-two shell is

\\[ \\{14,21,35,49\\}. \\]

The first three members are mixed semiprimes. The last is the prime square \\(7^2\\).

At depth three, the exact populations are:

- 3 squarefree three-factor integers.
- 6 squarelike three-factor integers.
- 1 prime cube, \\(7^3=343\\).

Their total is

\\[ \binom{4+3-2}{3-1}=\binom52=10. \\]

These fixed-GPF counts provide the global product population. Exact placement into an OMC or MUR target is obtained by applying the target's height, parity, complement, and residue constraints.

### 3.4 Exact LPF/GPF dual-owner counts

Fix prime indices \\(i\<j\\), and require

\\[ \operatorname{LPF}(x)=P_i, \qquad \operatorname{GPF}(x)=P_j. \\]

For support \\(k\ge2\\) and depth \\(t\ge k\\),

\\[ \boxed{ A\_{i,j}(k,t)= \binom{j-i-1}{k-2} \binom{t-1}{k-1}. } \\]

The first coefficient chooses the interior supported primes. The second allocates the positive exponents.

For \\(i=j\\), the corresponding population consists of prime powers \\(P_i^t\\), one at each positive depth.

This exact dual-boundary formula supplies the combinatorial basis for LPF/GPF species fibers and owner-cofactor capacity calculations.

## 4. First activation: exactly where each species begins

The minimum integer of a given Exact Species can be calculated directly.

Suppose

\\[ \lambda=(a_1,\ldots,a_k), \qquad a_1\ge\cdots\ge a_k. \\]

Then its first integer is

\\[ \boxed{ m(\lambda)=\prod\_{i=1}^kP_i^{a_i}. } \\]

This follows by assigning the largest exponent to the smallest prime, the next-largest exponent to the next prime, and so on.

### 4.1 General support-depth frontier

For any \\(t\ge k\ge1\\), the smallest integer satisfying

\\[ \Omega(n)=t,\qquad\omega(n)=k \\]

is

\\[ \boxed{ F(t,k)=2^{t-k}P_k^\\#. } \\]

Here

\\[ P_k^\\#=\prod\_{i=1}^kP_i \\]

is the \\(k\\)-th primorial.

For odd integers, letting \\(q_1=3,q_2=5,\ldots\\),

\\[ \boxed{ F\_{\mathrm{odd}}(t,k) = 3^{t-k}\prod\_{i=1}^kq_i. } \\]

These activation floors hold for all admissible \\(t,k\\), without an upper bound.

### 4.2 Principal activation table

| Species                                | First positive integer | First odd integer |
| -------------------------------------- | ---------------------- | ----------------- |
| Prime square \\((2)\\)                 | 4                      | 9                 |
| Prime cube \\((3)\\)                   | 8                      | 27                |
| Squarelike \\((2,1)\\)                 | 12                     | 45                |
| Squarefree three-factor \\((1,1,1)\\)  | 30                     | 105               |
| Two distinct squares \\((2,2)\\)       | 36                     | 225               |
| Square + two singles \\((2,1,1)\\)     | 60                     | 315               |
| Squarefree four-factor \\((1,1,1,1)\\) | 210                    | 1,155             |
| Squarefree five-factor                 | 2,310                  | 15,015            |

Thus every species has a minimum numerical frontier. The OMC complement envelope can be intersected with those frontiers to determine which species are arithmetically eligible at a given even target.

### 4.3 The LPF depth frontier

If

\\[ q=\operatorname{LPF}(n),\qquad\Omega(n)=t, \\]

then every prime factor of \\(n\\) is at least \\(q\\). Therefore

\\[ \boxed{n\ge q^t.} \\]

For a composite \\(n\\) with LPF \\(q\\), the condition

\\[ n\<q^3 \\]

forces

\\[ \boxed{n=qp,\quad p\text{ prime},\ p\ge q.} \\]

This is the universal cubic cutoff semiprime classification used in the species and U14 research.

For an upper complement bounded by \\(X=2M-3\\), an owner \\(q\\) can therefore have multiplicative depth at most

\\[ \boxed{ \Omega(c)\le\left\lfloor\log_q X\right\rfloor. } \\]

The analogous GPF lower bounds are

\\[ n\ge\operatorname{GPF}(n)\\,2^{\Omega(n)-1} \\]

and, for odd \\(n\\),

\\[ \boxed{ n\ge\operatorname{GPF}(n)\\,3^{\Omega(n)-1}. } \\]

Application: Species minima, LPF depth floors, and GPF magnitude floors together give exact eligibility tests before any particular residue or physical window is evaluated.

## 5. Exact-Species OMC: the complement fiber

Fix an even target

\\[ E=2M \\]

and a source prime \\(s\le M\\). Its complement is

\\[ \boxed{c_E(s)=E-s.} \\]

The full Exact-Species OMC coordinate can be represented as

\\[ \boxed{ \mathcal F_E^{\mathrm{ES}}(s)= \left( E,s,c_E(s), \mathcal E(c_E(s)), \lambda(c_E(s)), h(c_E(s)), \operatorname{LPF}(c_E(s)), \operatorname{GPF}(c_E(s)), O(c_E(s)) \right). } \\]

Here

\\[ \boxed{ O(c)=\\{p\text{ prime}:p^2\le c,\ p\mid c\\} } \\]

is the set of square-root-active composite obstruction primes.

The complete dependent space is

\\[ \boxed{ \mathcal X_E^{\mathrm{ES}} = \bigsqcup\_{s\in P_E} \\{(E,s)\\}\times\mathcal F_E^{\mathrm{ES}}(s). } \\]

This extends the original Omega-Signature OMC by retaining the complete exponent partition of every complement.

### 5.1 Species-resolved complement cells

For every shape \\(\lambda\\), define

\\[ \boxed{ B\_\lambda(E)= \\{s\in P_E:\lambda(E-s)=\lambda\\}. } \\]

These cells partition the source population:

\\[ \boxed{ P_E=\bigsqcup\_\lambda B\_\lambda(E). } \\]

The prime-complement cell is

\\[ \boxed{ G_E=B\_{(1)}(E). } \\]

The composite-complement cells are indexed by the remaining shapes.

Thus

\\[ \boxed{ |P_E|= |B\_{(1)}(E)| + \sum\_{\lambda:\\,|\lambda|\ge2}|B\_\lambda(E)|. } \\]

This is an exact conservation law for every even target and every consistently defined finite prime-source population.

### 5.2 Owner-refined species

For a prime \\(p\\), refine the species cell by its unique LPF owner:

\\[ \boxed{ B\_{p,\lambda}(E)= \\{s\in P_E: \lambda(E-s)=\lambda,\ \operatorname{LPF}(E-s)=p\\}. } \\]

Then for composite complements,

\\[ \boxed{ B\_\lambda(E) = \bigsqcup_p B\_{p,\lambda}(E). } \\]

The resulting cardinality identity is

\\[ \boxed{ |P_E|=G(E)+ \sum_p\sum\_{|\lambda|\ge2}|B\_{p,\lambda}(E)|. } \\]

The original first-owner histogram is recovered by summing over species:

\\[ \boxed{ H_p(E)=\sum\_{|\lambda|\ge2}|B\_{p,\lambda}(E)|. } \\]

This is a fundamental Exact-Species OMC relationship: the total composite obstruction budget is the sum of disjoint, fully classified owner-species populations.

## 6. Worked example: Exact Species OMC at \\(E=68\\)

Take

\\[ E=68,\qquad M=34. \\]

The strict lower prime sources are

\\[ 3,5,7,11,13,17,19,23,29,31. \\]

Their exact upper complements are:

| Source \\(s\\) | Complement \\(68-s\\) | Species         | LPF owner |
| -------------- | --------------------- | --------------- | --------- |
| 3              | \\(65=5\cdot13\\)     | \\((1,1)\\)     | 5         |
| 5              | \\(63=3^2\cdot7\\)    | \\((2,1)\\)     | 3         |
| 7              | 61                    | \\((1)\\) prime | —         |
| 11             | \\(57=3\cdot19\\)     | \\((1,1)\\)     | 3         |
| 13             | \\(55=5\cdot11\\)     | \\((1,1)\\)     | 5         |
| 17             | \\(51=3\cdot17\\)     | \\((1,1)\\)     | 3         |
| 19             | \\(49=7^2\\)          | \\((2)\\)       | 7         |
| 23             | \\(45=3^2\cdot5\\)    | \\((2,1)\\)     | 3         |
| 29             | \\(39=3\cdot13\\)     | \\((1,1)\\)     | 3         |
| 31             | 37                    | \\((1)\\) prime | —         |

The source-level species distribution is

\\[ \boxed{ K(68)= 2\_{\mathrm{prime}} +5\_{\mathrm{mixed\ semi}} +1\_{\mathrm{square}} +2\_{\mathrm{squarelike}} =10. } \\]

The owner histogram is

\\[ H_3(68)=5,\qquad H_5(68)=2,\qquad H_7(68)=1. \\]

Therefore

\\[ \boxed{ 10=2+5+2+1. } \\]

The two Goldbach pairs are

\\[ \boxed{ 68=7+61=31+37. } \\]

The full odd-endpoint MUR carrier contains 16 physical radii. The remaining six radii have composite lower endpoints. Hence its exact physical partition is

\\[ \boxed{ 16=2\_{\mathrm{prime\ pair}}+14\_{\mathrm{composite\ containing}}. } \\]

This example illustrates why Exact Species preserves both the prime-source partition and the full physical paired partition. The source-first representation has 10 candidates; the full paired representation has 16 candidates. Both have two prime-pair witnesses.

Source: [LIB-002 Exact Constructive Species Partition, October 16](https://drive.google.com/file/d/1WVibpRqChDXljjnEIucfYg_ScGlUoxcx/view?utm_source=chatgpt.com).

## 7. The modular rules of Exact-Species OMC

Each Exact Species is generated by specific prime-power divisibility conditions. Those conditions determine its modular Rays, residue classes, and placement across even targets.

### 7.1 The fundamental complement congruence

For any positive modulus \\(d\\),

\\[ \boxed{ d\mid(E-s)\iff s\equiv E\pmod d. } \\]

For a prime power \\(p^a\\),

\\[ \boxed{ p^a\mid(E-s)\iff s\equiv E\pmod{p^a}. } \\]

The exact exponent condition is

\\[ \boxed{ v_p(E-s)=a \iff \begin{cases} s\equiv E\pmod{p^a},\\\ s\not\equiv E\pmod{p^{a+1}}. \end{cases} } \\]

Thus each species has a modular definition using its constituent exponent conditions.

For example, the squarelike species

\\[ c=p^2q,\qquad p\ne q \\]

has the exact exponent requirements

\\[ v_p(c)=2,\qquad v_q(c)=1, \\]

with every other prime exponent zero.

Its source-complement modular conditions include

\\[ s\equiv E\pmod{p^2}, \qquad s\equiv E\pmod q, \\]

together with the exact-depth conditions modulo \\(p^3\\) and \\(q^2\\).

These rules apply to arbitrarily high powers and every finite exponent signature.

### 7.2 The two mirrored residue Rays

For the physical MUR pair

\\[ L=M-R,\qquad U=M+R, \\]

the prime-power strike conditions are

\\[ \boxed{ p^a\mid L\iff R\equiv M\pmod{p^a} } \\]

and

\\[ \boxed{ p^a\mid U\iff R\equiv-M\pmod{p^a}. } \\]

The two classes coincide when

\\[ p^a\mid2M. \\]

Writing \\(t=v_p(2M)\\), their raw modular strike-class count is

\\[ \boxed{ \nu\_{p,a}(2M)= \begin{cases} 1,&a\le t,\\\ 2,&a>t. \end{cases} } \\]

This is an exact connection between the even target's PrimeEX exponent depth and the collision structure of the mirrored Rays.

For distinct odd primes in a squarefree wheel

\\[ W=\prod\_{p\in S}p, \\]

the complete-period raw paired-survivor count is

\\[ \boxed{ \prod\_{p\in S}\bigl(p-\nu\_{p,1}(2M)\bigr). } \\]

The corresponding actual physical population is obtained by clipping to the legal radius interval and applying proper endpoint-divisor conditions.

### 7.3 Prime-power Waves and exact depth

Consider a fixed-source moving complement

\\[ U_j=U_0+2j. \\]

For odd prime \\(p\\),

\\[ \boxed{ p^a\mid U_j \iff j\equiv-U_0\\,2^{-1}\pmod{p^a}. } \\]

Thus the \\(p^a\\)-divisibility stripe occurs once per complete period of length \\(p^a\\).

Exact exponent depth \\(a\\) is obtained by retaining the \\(p^a\\)-divisible rows and excluding the corresponding \\(p^{a+1}\\)-divisible row. It is periodic with period \\(p^{a+1}\\).

More generally, for an affine ray

\\[ U_j=U_0+dj \\]

with \\(\gcd(d,p)=1\\),

\\[ \boxed{ j\equiv-U_0d^{-1}\pmod{p^a}. } \\]

For a finite family of prime-power conditions, the LCM of their moduli gives a common exact phase period.

These Wave rules are universal arithmetic identities and have source-level interfaces in the V70AC and subsequent PrimeEX/Track A work.

### 7.4 Complementary cofactor inversion

Suppose an upper composite has exact LPF decomposition

\\[ \boxed{ U=p^ac,\qquad a\ge1,\qquad p\nmid c. } \\]

When \\(c>1\\), canonical LPF ownership further gives

\\[ \operatorname{LPF}(c)>p. \\]

Since \\(L=2M-U\\), for a prime \\(q\ne p\\),

\\[ q\mid L \iff p^ac\equiv2M\pmod q. \\]

Invertibility of \\(p^a\\) modulo \\(q\\) yields

\\[ \boxed{ c\equiv2M(p^a)^{-1}\pmod q. } \\]

This is the Exact-Species cofactor-inversion rule.

For the resonant branch \\(q=p\\),

\\[ \boxed{ p\mid L\iff p\mid2M. } \\]

At any stage the cofactor is also constrained by its physical interval:

\\[ \boxed{ \left\lceil\frac M{p^a}\right\rceil \le c\le \left\lfloor\frac{2M-3}{p^a}\right\rfloor. } \\]

Additional parity, primality, exact-species, and owner guards select the actual placed subset.

### 7.5 CRT compatibility of endpoint species

Suppose a species imposes divisibility modulus \\(d_L\\) on the lower endpoint and \\(d_U\\) on the upper endpoint:

\\[ d_L\mid L,\qquad d_U\mid U. \\]

Since \\(U=E-L\\), the conditions become

\\[ L\equiv0\pmod{d_L}, \qquad L\equiv E\pmod{d_U}. \\]

The system is compatible precisely when

\\[ \boxed{ \gcd(d_L,d_U)\mid E. } \\]

A compatible system determines one residue class modulo

\\[ D=\operatorname{lcm}(d_L,d_U). \\]

If that residue class is \\(a\bmod D\\), the exact count inside an integer interval \\([A,B]\\) is

\\[ \boxed{ \left\lfloor\frac{B-a}{D}\right\rfloor - \left\lfloor\frac{A-1-a}{D}\right\rfloor. } \\]

For odd physical endpoints, parity is included as an additional residue constraint.

Exact valuation filters subsequently refine the resulting compatible class into its precise species population.

### 7.6 Square and cube species rules

Prime-square positions are

\\[ n=p^2. \\]

Their occurrence in an upper OMC complement has the exact condition

\\[ \boxed{ E-s=p^2 \iff s=E-p^2. } \\]

For each fixed prime \\(p\\) and target \\(E\\), this determines at most one source.

Prime cubes similarly satisfy

\\[ \boxed{s=E-p^3.} \\]

For products of distinct squares,

\\[ n=p_1^2\cdots p_k^2, \\]

the exact exponent species is \\((2^k)\\). Their residues follow by multiplying the corresponding prime-power coordinates.

The source-normalization rule matters for mixed square/cube products:

\\[ p^2p^3=p^5 \\]

has exponent shape \\((5)\\), whereas

\\[ p^2q^3,\qquad p\ne q \\]

has shape \\((3,2)\\).

This exact source distinction is preserved in the October 19 P/SQ/C combinatorics and the October 24 LPF/GPF ExactSignature work.

## 8. Exact-Species OMC as a topology

The mathematical data admit several complementary topological constructions. The historical Exact Species and Unit Procession research establishes the underlying arithmetic spaces; these topological formulations provide explicit ways to organize their relationships.

### 8.1 The prime-exponent lattice

Represent an integer by its finite-support exponent vector:

\\[ \boxed{ \mathbf e(n)=\bigl(v_2(n),v_3(n),v_5(n),\ldots\bigr). } \\]

Multiplication becomes coordinate addition:

\\[ \boxed{ \mathbf e(ab)=\mathbf e(a)+\mathbf e(b). } \\]

Divisibility becomes coordinatewise ordering:

\\[ \boxed{ a\mid b \iff \mathbf e(a)\le\mathbf e(b). } \\]

Thus the positive integers form a commutative multiplicative monoid represented by a lattice of finite-support nonnegative prime-exponent vectors.

This is the natural arithmetic base space of Exact Species.

### 8.2 Species strata

For each exponent partition \\(\lambda\\), define the stratum

\\[ \mathcal S\_\lambda=\\{n:\lambda(n)=\lambda\\}. \\]

The entire integer domain above one decomposes into these strata.

A finer, labelled stratification records the actual prime sources; a coarser stratification records \\((\omega,\Omega)\\), the eight named groups, or P/SQ/C Global Species labels.

Under the divisibility partial order, the exponent lattice supports an Alexandrov topology with upward-closed subsets as open sets.

For any prime power \\(p^a\\), the principal upward set is

\\[ \boxed{ \uparrow p^a=\\{n:p^a\mid n\\}. } \\]

Consequently the prime-power strike layers are topologically natural divisibility neighborhoods.

### 8.3 Prime-adic topology and Exact Species

At a prime \\(p\\), the \\(p\\)-adic metric measures the exponent depth of differences:

\\[ d_p(x,y)=p^{-v_p(x-y)} \\]

for distinct integers, extended by \\(d_p(x,x)=0\\).

For OMC,

\\[ v_p(E-s)\ge a \iff E\equiv s\pmod{p^a}. \\]

Thus an exact prime-power layer is a modular neighborhood of the target.

The exact-depth stratum

\\[ \\{s:v_p(E-s)=a\\} \\]

is the difference between the congruence neighborhoods at depths \\(a\\) and \\(a+1\\).

Finite intersections of these conditions give topological cells for specified finite prime-exponent patterns. CRT describes how the cells intersect across distinct prime moduli.

This supplies a direct topology for the species-specific residue filters used in Exact-Species OMC.

### 8.4 The dependent species-fiber space

The fixed-target OMC space can be projected onto its source-prime base:

\\[ \pi_E:\mathcal X_E^{\mathrm{ES}}\longrightarrow P_E. \\]

Each source fiber contains the actual complement's labelled exponent profile and derived coordinates.

A second projection maps every fiber to its species:

\\[ \boxed{ \sigma_E(E,s)=\lambda(E-s). } \\]

A third maps it to its canonical owner:

\\[ \boxed{ o_E(E,s)=\operatorname{LPF}(E-s) } \\]

for composite complements.

This gives a layered, set-theoretic fiber geometry in which species, owner, and modular phase are separate but compatible projections.

An explicit topology may be supplied through the finite base, divisibility order, or congruence-cylinder structure, depending on which mathematical operation is under study.

### 8.5 Factor rectangles and Unit Procession geometry

The Unit Procession gives each \\(n\ge2\\) a canonical factor pair

\\[ Y=\operatorname{LPF}(n), \qquad Z=\frac nY. \\]

Then

\\[ \boxed{YZ=n.} \\]

The corresponding rectangle has area \\(n\\) and perimeter

\\[ \boxed{W=2(Y+Z).} \\]

Adding Exact Species gives the coordinate

\\[ \boxed{ \bigl(n,Y,Z,\lambda(n),\omega(n),\Omega(n)\bigr). } \\]

Two integers can share the same geometric area or exponent shape only under the relevant coordinate conditions; each actual integer retains its unique labelled factor structure.

For MUR, the complementary rectangle has

\\[ L+U=E, \qquad LU=M^2-R^2. \\]

Here the perimeter is fixed:

\\[ 2(L+U)=2E, \\]

while area varies with radius.

Exact Species therefore supplies a multiplicative classification over this fixed-perimeter additive geometry.

### 8.6 A procession-level topology: ExactGapSignature

The October 24 research introduces a separate concept for gaps between selected species positions.

For a selected species population in an interval, order its members:

\\[ n_1\<n_2<\cdots\<n_k. \\]

Define

\\[ \boxed{ \operatorname{ExactGapSignature} =(n_2-n_1-1,\ldots,n_k-n\_{k-1}-1). } \\]

The entries count the physical integer positions strictly between consecutive selected members.

For a fixed GPF-11 odd semiprime chain,

\\[ 33,\ 55,\ 77,\ 121, \\]

the exact open-interior gaps are

\\[ \boxed{(21,21,43).} \\]

For a fixed prime base \\(p\\) and increasing permitted cofactor primes \\(q_i\\),

\\[ \boxed{ G_i=p(q\_{i+1}-q_i)-1. } \\]

The gap signature provides a procession-level placement coordinate, while each integer retains its own ExactSignature.

A connection to the Full Wave Generator follows from

\\[ n_i=j_iA+u_i,\qquad0\le u_i\<A, \\]

giving

\\[ \boxed{ G_i=(j\_{i+1}-j_i)A+(u\_{i+1}-u_i)-1. } \\]

This is an exact wave-coordinate identity for all selected consecutive positions.

Source: [October 24 LPF/GPF ExactSignature and ExactGapSignature v2](https://drive.google.com/file/d/1SBj4zRAcNMtoJlG0WkqFYpVOVSoM-xx6/view?utm_source=chatgpt.com).

## 9. The physical paired-species topology

For \\(E=2M\ge6\\), define the odd-endpoint physical radius population

\\[ \boxed{ \mathcal R_M= \\{R\in\mathbb N: 0\le R\le M-3,\  R\not\equiv M\pmod2\\}. } \\]

Its cardinality is

\\[ \boxed{ |\mathcal R_M|= \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

Every radius gives a unique ordered pair

\\[ L=M-R,\qquad U=M+R. \\]

Assign the pair its two exact species:

\\[ \boxed{ \Sigma_M(R)= \bigl(\lambda(L),\lambda(U)\bigr). } \\]

For shapes \\(\lambda,\mu\\), define

\\[ \boxed{ \mathcal R\_{\lambda,\mu}(M)= \\{R\in\mathcal R_M: \lambda(L)=\lambda,\  \lambda(U)=\mu\\}. } \\]

Then

\\[ \boxed{ \mathcal R_M= \bigsqcup\_{\lambda,\mu} \mathcal R\_{\lambda,\mu}(M). } \\]

This is an exact, disjoint physical partition for every \\(M\ge3\\).

### 9.1 The 64 canonical paired cells

The eight native named species produce

\\[ 8\times8=64 \\]

ordered physical endpoint-species classes.

The prime–prime cell is

\\[ \boxed{ \mathcal R\_{(1),(1)}(M). } \\]

Its cardinality is exactly the number of unordered Goldbach prime pairs, counting the diagonal once.

The same witness condition can be expressed through the product:

\\[ \boxed{ \Omega\bigl((M-R)(M+R)\bigr)=2. } \\]

Thus Exact Species and the Secant–Parabola product classifier identify the same witness population.

### 9.2 The cubic nine-cell reduction

The October 16 countercase research also records a useful three-type reduction on a properly prefix-cleared, aligned physical carrier.

Suppose the composite endpoint window is bounded by

\\[ X<(z+1)^3 \\]

and every prime factor of a cleared composite exceeds \\(z\\).

A cleared composite has multiplicative depth two. Its exact type is therefore either a prime square or a distinct-prime semiprime.

On this carrier the three endpoint types are:

- \\(P\\): prime;
- \\(Sq\\): prime square;
- \\(Mix\\): product of two distinct primes.

The 64 named possibilities reduce to a \\(3\times3\\) species table.

| Lower / Upper   | Prime       | Square       | Mixed semiprime |
| --------------- | ----------- | ------------ | --------------- |
| Prime           | \\(P/P\\)   | \\(P/Sq\\)   | \\(P/Mix\\)     |
| Square          | \\(Sq/P\\)  | \\(Sq/Sq\\)  | \\(Sq/Mix\\)    |
| Mixed semiprime | \\(Mix/P\\) | \\(Mix/Sq\\) | \\(Mix/Mix\\)   |

Let \\(N\\) be the size of this aligned carrier, \\(H\\) the upper-composite count, \\(B^\*\\) the lower-composite count, and \\(J\\) the population with both endpoints composite.

Then

\\[ \boxed{ G+H+B^\*=N+J } \\]

and therefore

\\[ \boxed{ G=N+J-H-B^\*. } \\]

The four doubly composite cells entering \\(J\\) are exactly

\\[ Sq/Sq,\quad Sq/Mix,\quad Mix/Sq,\quad Mix/Mix. \\]

The associated endpoint equations include

\\[ p^2+q^2=2M, \\]

\\[ p^2+qr=2M, \\]

\\[ pr+q^2=2M, \\]

\\[ pr+qs=2M, \\]

with the appropriate distinct-prime and physical orientation requirements.

This is an exact conditional reduction of the paired-species geometry under the stated prefix and cubic-band hypotheses.

Source: [PDF-C03 Exact Species Set Resolution, October 16](https://drive.google.com/file/d/1p7lmHaaEHsar9_yrd2J0iOS7a-MPrauR/view?utm_source=chatgpt.com).

## 10. Exact Species generating functions

The October 16 generating-function work provides a formal algebraic bridge between species populations and additive Goldbach coefficients.

### 10.1 The finite species polynomial

For the first \\(n\\) primes and exponent depths through \\(D\\), define

\\[ \boxed{ \mathscr P\_{n,D}(y_1,\ldots,y_D) = \left(1+\sum\_{a=1}^D y_a\right)^n. } \\]

The coefficient of a specified histogram is

\\[ \boxed{ [y_1^{h_1}\cdots y_D^{h_D}] \mathscr P\_{n,D} = \frac{n!}{(n-k)!\prod\_{a=1}^D h_a!}. } \\]

This is the exact species count from Section 3.

### 10.2 Numerical realization

For a finite height \\(H\\), introduce basis elements \\([m]\\) for \\(1\le m\le H\\), with height-truncated multiplication

\\[ [a]\star[b]= \begin{cases} [ab],&ab\le H,\\\ 0,&ab>H. \end{cases} \\]

Then the exact species generator is

\\[ \boxed{ \mathscr F_H(\mathbf y)= \mathop{\star}\_{p\le H,\ p\text{ prime}} \left( [1]+\sum\_{a:p^a\le H}y_a[p^a] \right). } \\]

Unique factorization gives

\\[ \boxed{ \mathscr F_H(\mathbf y) = \sum\_{m=1}^{H}[m]\mathbf y^{h(m)}. } \\]

Each integer is represented exactly once, at its own numerical value and histogram.

### 10.3 Height-specific species recursion

Let \\(C_n(H,h)\\) count integers at most \\(H\\), supported on the first \\(n\\) primes, with histogram \\(h\\).

Then

\\[ \boxed{ C_n(H,h) = C\_{n-1}(H,h) + \sum\_{\substack{a\ge1\\\h_a>0\\\P_n^a\le H}} C\_{n-1} \left( \left\lfloor\frac{H}{P_n^a}\right\rfloor, h-\mathbf e_a \right). } \\]

This is a universal finite-height recurrence.

The phase-refined version can also impose a residue class \\(r\bmod q\\), producing an exact recurrence for every positive modulus \\(q\\), including moduli sharing prime factors with the newly introduced source.

### 10.4 From multiplication to additive target counting

After exact integer realization, map the numerical basis element \\([m]\\) to the additive position monomial \\(z^m\\).

The resulting polynomial is

\\[ \mathscr A_H(z,\mathbf y) = \sum\_{m=1}^H z^m\mathbf y^{h(m)}. \\]

For a midpoint \\(M\\), use a lower polynomial and an upper polynomial with separate histogram markers:

\\[ \mathscr L_M(z,\mathbf y) = \sum\_{\substack{3\le L\le M\\\L\text{ odd}}} z^L\mathbf y^{h(L)} \\]

and

\\[ \mathscr U_M(z,\mathbf w) = \sum\_{\substack{M\le U\le2M-3\\\U\text{ odd}}} z^U\mathbf w^{h(U)}. \\]

Then

\\[ \boxed{ [z^{2M}\mathbf y^h\mathbf w^g] \mathscr L_M\mathscr U_M } \\]

is exactly the number of physical pairs of species \\(h,g\\) summing to \\(2M\\).

The prime–prime coefficient is

\\[ \boxed{ G(M)= [z^{2M}y_1w_1]\\, \mathscr L_M\mathscr U_M. } \\]

This is a precise bridge from multiplicative Exact Species to additive complementary pairing.

### 10.5 Euler's number and exponent combinatorics

The finite polynomial also has an exponential limiting form.

For fixed exponent-marker dimension \\(D\\),

\\[ \lim\_{n\to\infty} \left( 1+\frac{y_1+\cdots+y_D}{n} \right)^n = e^{y_1+\cdots+y_D}. \\]

The resulting coefficients are

\\[ \prod\_{a=1}^D\frac1{h_a!}. \\]

This explains the appearance of factorial denominators and Euler's number in the Exact Species combinatorics.

The finite polynomial counts source assignments; the height-truncated value algebra and additive coefficient extract actual physical integer populations.

Source: [LIB-003 Exact Species Generating Functions, October 16](https://drive.google.com/file/d/1sj3F_v-eMBVUXxq9_UWkMvxblPGBloFn/view?utm_source=chatgpt.com).

## 11. Primorials, factorials, and species activation

Exact Species interacts naturally with the factorial lighthouse and primorial anchors.

For the first \\(k\\) primes,

\\[ W_k=P_k^\\#=\prod\_{i=1}^kP_i. \\]

Then

\\[ \boxed{ \omega(W_k)=\Omega(W_k)=k. } \\]

At the next prime stage,

\\[ \boxed{ W\_{k+1}=P\_{k+1}W_k. } \\]

This adds exactly one new prime source to the primorial signature.

### 11.1 Factorial exponent depth

For \\(N!\\), each prime exponent is given by Legendre's formula:

\\[ \boxed{ v_p(N!)= \sum\_{a\ge1}\left\lfloor\frac N{p^a}\right\rfloor. } \\]

Therefore the complete factorial ExactSignature is determined by a finite family of explicit floor sums.

Across \\(N\to N+1\\),

\\[ \boxed{ v_p((N+1)!) = v_p(N!)+v_p(N+1). } \\]

This is an exact species transition formula at every factorial stage.

### 11.2 LCM anchors

Let

\\[ L_N=\operatorname{lcm}(1,2,\ldots,N). \\]

Its prime exponents satisfy

\\[ \boxed{ v_p(L_N)= \max\\{a:p^a\le N\\}. } \\]

Thus the LCM anchor activates one additional \\(p\\)-power level whenever \\(N\\) reaches a new prime power.

The anchor divisibility chain is

\\[ \boxed{ \prod\_{p\le N}p\mid L_N\mid N!. } \\]

These three anchors produce distinct exponent-depth signatures while maintaining their exact divisibility relationship.

### 11.3 The modular source translation

For an anchor \\(A\\) and signed offset \\(r\\), every modulus \\(d\mid A\\) satisfies

\\[ \boxed{ (A+r)\bmod d=r\bmod d. } \\]

Between anchors \\(A,B\\), both divisible by \\(d\\),

\\[ \boxed{ \left\lfloor\frac{B+r}{d}\right\rfloor- \left\lfloor\frac{A+r}{d}\right\rfloor = \frac{B-A}{d}. } \\]

Thus the modular phase remains aligned while the quotient coordinate records the exact Shear.

The corresponding Exact Species can be evaluated at each translated position using its full exponent signature.

## 12. Exact-Species OMC in the current owner and capacity architecture

The later Track A and Track BC work uses Exact Species in actual source, cofactor, and physical placement carriers.

### 12.1 First-owner conservation

Each composite endpoint \\(c\\) has one canonical least-prime-factor owner

\\[ p=\operatorname{LPF}(c). \\]

Write

\\[ c=p^a u,\qquad p\nmid u. \\]

Its complete species histogram satisfies

\\[ \boxed{ h(c)=h(u)+\mathbf e_a. } \\]

The increment records one supported prime having exponent \\(a\\).

This exact identity is the basis of the native residual-histogram bridge reviewed in the October 23 U3–U9 work.

The corresponding owner-species populations are disjoint after the first-owner partition, while raw modular strike sets can overlap on multiple divisor primes.

### 12.2 Species-matched cofactor strikes

For a composite upper endpoint

\\[ U=p^a c \\]

the cofactor \\(c\\) has an exact residual species histogram.

When evaluating whether the reflected lower endpoint \\(L=E-U\\) also belongs to a required species, its divisor conditions translate into the cofactor congruence

\\[ c\equiv E(p^a)^{-1}\pmod q \\]

for \\(q\ne p\\).

The resulting source-level population is classified by:

\\[ \boxed{ (\text{owner},\text{exponent depth}, \text{cofactor species},\text{phase},\text{physical placement}). } \\]

This combines the source combinatorics with the actual target's residue placement.

### 12.3 Exact strike and overlap conservation

For a prime \\(q\\) and positive integer \\(n\\), the discrete quotient pulse is

\\[ \boxed{ \left\lfloor\frac nq\right\rfloor- \left\lfloor\frac{n-1}{q}\right\rfloor = \mathbf1\_{q\mid n}. } \\]

The proper composite-owner pulse is

\\[ \boxed{ \mathbf1\_{q^2\le n\ \land\ q\mid n}. } \\]

A finite product of corresponding survivor indicators gives an exact finite-prefix survivor mask.

The reviewed source bridge supplies the following exact form of species histogram residual conservation:

\\[ \boxed{ H\_{p^ac}(j)=H_c(j)+\mathbf1\_{j=a} } \\]

under \\(p\nmid c\\).

It also records species-compatible overlap and first-owner mass balances, using matched source and phase hypotheses.

### 12.4 The U13/U14 square-band interface

In the more recent Track A source-budget work, a prime-square endpoint at a fixed target has a unique possible physical placement for each prime root.

For instance, an upper square \\(U=q^2\\) has

\\[ \boxed{ R=q^2-M. } \\]

The radius belongs to the physical carrier precisely under its ordinary interval and parity conditions.

With an active lower cutoff \\(z\\), the candidate prime-square roots occupy

\\[ \boxed{ q>z,\qquad M\le q^2\le2M-3. } \\]

This gives an exact square-root-defined candidate population for the upper square species.

The broader species hierarchy then contributes through semiprime cofactors, squarelike classes, mixed repeated factors, and the higher composite layers permitted by the current cubic and primorial horizons.

These are the natural arithmetic inputs to the native `TrackA_ExactSpeciesTargetCoefficients`, owner-cofactor residual bridges, and U14 square-band calculations.

## 13. Other Exact Species applications

### 13.1 LPF/GPF reversal symmetry

For a canonical factorization

\\[ n=p_1^{e_1}\cdots p_k^{e_k}, \qquad p_1<\cdots\<p_k, \\]

the LPF-ordered ExactSignature is

\\[ (p_1^{e_1},\ldots,p_k^{e_k}), \\]

and the GPF-ordered ExactSignature is

\\[ (p_k^{e_k},\ldots,p_1^{e_1}). \\]

They are exact reversals of the same labelled factorization.

This preserves the integer, its exponent shape, Omega depth, and Global Species, while providing complementary source traversal orders.

### 13.2 Alternate square/cube construction histories

The October 24 P/SQ/C work distinguishes a canonical integer's exponent signature from alternative permitted block-grouping histories.

For a single exponent \\(e\\), define its canonical square-block count \\(b(e)\\) and let \\(\mathsf p(r)\\) denote the integer partition function.

Under the documented construction grammar, the number of alternative histories of

\\[ n=\prod_p p^{e_p} \\]

is

\\[ \boxed{ m(n)=\prod\_{p\mid n}\mathsf p(b(e_p)). } \\]

The integer retains one canonical ExactSignature; the additional history multiplicity records permitted square-block groupings.

This is useful for reconciling source-generation incidences with uniquely classified integer populations.

### 13.3 Fibonacci Exact Species

The October 24 Fibonacci research applies ExactSignature classification to the sequence \\(F_n\\).

One universal divisibility rule is

\\[ a\mid b\Longrightarrow F_a\mid F_b. \\]

A particularly useful prime-2 valuation law is

\\[ \boxed{ v_2(F\_{6k})=3+v_2(k). } \\]

Thus the source-2 exponent is exactly three at Fibonacci indices

\\[ n_j=6+12j. \\]

For

\\[ a_j=F\_{6+12j}, \\]

the exact recurrence is

\\[ \boxed{ a\_{j+2}=322a\_{j+1}-a_j. } \\]

Its open-interior gaps

\\[ G_j=a\_{j+1}-a_j-1 \\]

satisfy

\\[ \boxed{ G\_{j+2}=322G\_{j+1}-G_j+320. } \\]

This gives an infinite source-local Exact Species gap identity using Fibonacci index valuations.

The checkpoint also reports complete factorizations through \\(F\_{100}\\) and 2,600,000 bounded valuation checks across its specified prime-source/index campaign.

### 13.4 Catalan constant and signed species partitions

For the classical Catalan constant

\\[ G=\sum\_{m=0}^\infty\frac{(-1)^m}{(2m+1)^2}, \\]

the terms can be grouped by the Exact Species of the odd denominator.

Because the series is absolutely convergent, grouping its positive-denominator terms by species gives an exact analytic decomposition

\\[ \boxed{ G= \sum\_\lambda \sum\_{\substack{n\ge1\text{ odd}\\\\\lambda(n)=\lambda}} \frac{\chi_4(n)}{n^2}, } \\]

where \\(\chi_4\\) is the usual real character modulo four, and the unit \\(n=1\\) is included through its empty species.

This is a direct application of the Exact Species partition to a signed Dirichlet series. The historical Catalan research also investigates alternate P/SQ/C construction histories and their signed contributions.

### 13.5 General arithmetic applications

The same machinery applies to divisor functions, smooth and rough number populations, multiplicative convolutions, perfect powers, prime-power congruence solutions, finite CRT cells, and fixed-gap prime patterns.

For instance, if the prime factorization is \\(n=\prod p^{e_p}\\), then

\\[ \boxed{\tau(n)=\prod_p(e_p+1)} \\]

and

\\[ \boxed{ \sum\_{d\mid n}d^s= \prod_p(1+p^s+\cdots+p^{se_p}). } \\]

These are universal formulas recovered immediately from the labelled ExactSignature.

## 14. Arithmetic verification and formalization status

The research distinguishes three relevant types of mathematical evidence: universal identities, accepted parameterized Lean results, and exhaustive bounded computations.

### Universal arithmetic — to infinity

The following families are established for all integers satisfying their stated conditions:

| Result                                                            | Mathematical domain                                           |
| ----------------------------------------------------------------- | ------------------------------------------------------------- |
| Unique labelled ExactSignature and eight-way named classification | Every integer \\(n\ge2\\)                                     |
| Complete histogram partition                                      | Every integer \\(n\ge2\\)                                     |
| Fixed-prime-alphabet species coefficients                         | All admissible finite prime alphabets and exponent histograms |
| Fixed LPF/GPF and support-depth counts                            | All admissible indices and depths                             |
| Minimal activation products                                       | Every finite exponent partition                               |
| LPF depth and cubic semiprime classification                      | Every integer satisfying the stated inequalities              |
| Height, interval, and residue recurrences                         | Every admissible finite numerical bound and modulus           |
| Exact prime-power complementary congruences                       | Every admissible target, prime, and exponent                  |
| Paired physical species partition                                 | Every even \\(E\ge6\\)                                        |
| Goldbach prime-pair coefficient identity                          | Every even \\(E\ge6\\)                                        |
| CRT compatibility and exact interval-placement floors             | Every admissible system of endpoint moduli                    |
| Primorial, factorial, and LCM exponent transitions                | All corresponding positive stages                             |
| First-owner conservation and finite inclusion-exclusion           | Every finite declared candidate population                    |

### Reported Lean implementations

The project records include accepted Exact Species stages ES1–ES12C, ESR1–ESR3, and later native species and physical-placement modules.

The October 23 fixed-GPF source review identifies declarations such as `signatureCarriers_card`, `mem_signatureCarriers_iff`, `boundedNativeFamily_eq_filter`, and `pairRadii_card_eq_lowerGpf_sum`, as well as source bridges between species populations and physical target coefficients.

That review also reports 12,274 of 12,274 independent arithmetic assertions passed, covering fixed-GPF species products with prime roots through 23 and every even target from 6 through 300.

### Exhaustive bounded arithmetic records

The October 13 comprehensive Exact Species reference records the following:

Complete integer species census

# 25,000

Every integer from 2 through 25,000

Complete even-target census

# 4,998

Every even target from 6 through 10,000

Physical odd-endpoint positions

# 6,247,500

Exhaustively classified in that target range

Prime–prime witness incidences

# 425,750

Recorded across the bounded census

The bounded Goldbach census establishes

\\[ \boxed{ G(E)\ge1 \quad\text{for every even }6\le E\le10{,}000. } \\]

Its recorded largest witness count is 329 at \\(E=9{,}240\\), and \\(G(10{,}000)=127\\).

The integer-species census reports 2,762 primes and 22,237 composites among the 24,999 integers from 2 through 25,000.

These bounded results coexist with the universal, parameterized species identities and the conditional capacity theorems in the Lean research.

Sources: [Exact Species Comprehensive Arithmetic Record, October 13](https://drive.google.com/file/d/1vgPJeF2E9c4s4eucWgVACwatmrtuMO9y/view?utm_source=chatgpt.com) and [October 23 Fixed-GPF Exact Species and Integer Placement Review](https://drive.google.com/file/d/1oaNzooMu_RakhnT_FotJQ4LZzgZWKsfF/view?utm_source=chatgpt.com).

## 15. The complete Exact-Species OMC mathematical relationship

The central structure can be summarized as

\\[ \boxed{ \begin{gathered} E=2M,\qquad c=E-s\\\\[3pt] c=\prod_p p^{e_p}\\\\[3pt] \Downarrow\\\\[3pt] \text{Labelled ExactSignature} \longrightarrow\lambda(c) \longrightarrow(\omega(c),\Omega(c))\\\\[3pt] \Downarrow\\\\[3pt] \text{LPF/GPF and exact cofactor ownership}\\\\[3pt] \Downarrow\\\\[3pt] p^a\mid c \iff s\equiv E\pmod{p^a}\\\\[3pt] \Downarrow\\\\[3pt] \text{CRT species phases and physical window}\\\\[3pt] \Downarrow\\\\[3pt] (L,U)=(M-R,M+R)\\\\[3pt] \Downarrow\\\\[3pt] \Sigma_M(R)=(\lambda(L),\lambda(U))\\\\[3pt] \Downarrow\\\\[3pt] C=LU=M^2-R^2. \end{gathered} } \\]

There are three particularly important conservation identities.

Exact species partition:

\\[ \boxed{ |\mathcal R_M| = \sum\_{\lambda,\mu} |\mathcal R\_{\lambda,\mu}(M)|. } \\]

Exact first-owner species partition:

\\[ \boxed{ K(E)=G(E)+ \sum_p\sum\_{|\lambda|\ge2}|B\_{p,\lambda}(E)|. } \\]

Exact witness product criterion:

\\[ \boxed{ \Omega(M^2-R^2)=2 \iff \operatorname{Prime}(M-R) \land \operatorname{Prime}(M+R). } \\]

Together, these identities connect every integer's species to its canonical owner, every owner's modular residues, and every physically admissible complementary pair.

The existing Track A, Track BC, ESR, and OMC source work provides the arithmetic machinery for species assignment, finite population counting, cofactor inversion, owner intersections, and target coefficients. The corresponding universal closure objective is a strictly positive physical prime–prime population at every eligible midpoint, expressed through an exact species-resolved owner and capacity inequality.

Exact-Species OMC is therefore an arithmetic classification and placement framework: it organizes the complete prime-factor structures of source complements into disjoint species, transports those species through modular congruences and physical MUR geometry, and supplies precise finite-set identities for their obstruction, overlap, and witness populations.

--------------




