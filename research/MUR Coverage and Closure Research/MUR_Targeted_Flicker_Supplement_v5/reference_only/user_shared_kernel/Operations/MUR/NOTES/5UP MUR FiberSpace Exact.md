# 5UP / MUR / FiberSpace — Exact Species, Composite Distribution, and Zero Fibers

These two mathematical structures are closely connected:

Exact Species describes the complete prime-factor architecture of an integer. Zero Fibers identify the modular divisibility events and exponent depths that generate that architecture.

Together, they provide an exact arithmetic system for classifying primes and composites, assigning LPF/GPF ownership, constructing species populations, analyzing complementary Goldbach pairs, and computing modular obstruction capacity.

The relationship is

\\[ \boxed{ \text{Zero Fibers} \longrightarrow \text{Prime-exponent profile} \longrightarrow \text{Exact Species} \longrightarrow \text{Physical owner and capacity geometry}. } \\]

The October research contains several complementary representations:

| Representation                    | What it records                                                                         | Primary application                            |
| --------------------------------- | --------------------------------------------------------------------------------------- | ---------------------------------------------- |
| Prime-labelled exponent signature | Each prime factor and its individual exponent                                           | Exact reconstruction, LPF/GPF, ownership       |
| Exact Species histogram           | How many primes occur at each exponent depth                                            | Composite classification and combinatorics     |
| Zero-Fiber signature              | Moduli or prime powers at which the remainder is zero                                   | Divisibility, factor support, valuation        |
| PrimeEX                           | Quotient, residual, second quotient/residual, certified exponent depth, magnitude depth | Kernel arithmetic and species certification    |
| Paired Species                    | The species of both complementary endpoints                                             | Goldbach/MUR obstruction partition             |
| Species Wave placement            | Where a species occupies an arithmetic Ray or modular phase                             | HPC counting, first-owner budgets, continuance |

I reviewed the project's October 13 SpeciesBounds final report, October 16 Constructive Species Partition and Generating Function ledgers, October 17 Exact Species definitions and PrimeEX source review, and the native Zero-Fiber \\(\omega/\Omega\\) handoff.

Throughout, I identify universal arithmetic identities, Lean source theorems and accepted integrations, finite-exact experimental results, and research extensions separately.

# Part I — Exact Species and Composite Distribution

## 1. The fundamental Exact Species definition

Every integer \\(n\ge2\\) has a unique prime factorization

\\[ \boxed{ n=\prod\_{i=1}^{k}p_i^{e_i}, \qquad p_1\<p_2<\cdots\<p_k,\quad e_i\ge1. } \\]

The most detailed canonical representation is the prime-labelled exponent signature:

\\[ \boxed{ \operatorname{ExactSignature}(n) = ((p_1,e_1),\ldots,(p_k,e_k)). } \\]

This representation identifies the integer exactly.

For example,

\\[ 360=2^3\cdot3^2\cdot5 \\]

has signature

\\[ \boxed{ ((2,3),(3,2),(5,1)). } \\]

The prime labels identify the factor rails. The exponents identify the depth of each rail.

### 1.1 Exact Species as an exponent histogram

For every positive exponent depth \\(a\\), define

\\[ \boxed{ h_a(n)=\\#\\{p\text{ prime}:v_p(n)=a\\}. } \\]

The complete Exact Species is

\\[ \boxed{ \operatorname{ES}(n) = (h_1(n),h_2(n),h_3(n),\ldots). } \\]

Equivalently, sort the positive exponents into descending order:

\\[ \boxed{ \lambda(n)=(a_1,\ldots,a_k), \qquad a_1\ge\cdots\ge a_k\ge1. } \\]

This is an integer partition of the total factor depth.

For \\(360\\),

\\[ \lambda(360)=(3,2,1) \\]

and

\\[ h_1=h_2=h_3=1. \\]

The labelled signature reconstructs 360. The histogram describes its multiplicative species.

For example,

\\[ 12=2^2\cdot3,\qquad18=2\cdot3^2 \\]

both have species

\\[ \boxed{(2,1)} \\]

while their prime-labelled signatures distinguish the two integers.

Universal theorem: Unique prime factorization assigns every integer \\(n\ge2\\) exactly one labelled signature and exactly one exponent-partition species.

The integer 1 is represented by the empty exponent signature. Zero is treated separately as the arithmetic zero element.

## 2. The native \\(\omega\\), \\(\Omega\\), and exponent-excess functions

Three functions summarize the exact factor structure.

The first counts distinct prime factors:

\\[ \boxed{ \omega(n)=\sum\_{a\ge1}h_a(n). } \\]

The second counts prime factors with multiplicity:

\\[ \boxed{ \Omega(n)=\sum\_{a\ge1}a\\,h_a(n). } \\]

The third measures repeated-exponent excess:

\\[ \boxed{ \Delta\_{\mathrm{EX}}(n)=\Omega(n)-\omega(n) =\sum\_{a\ge1}(a-1)h_a(n). } \\]

These are exact functions for all positive integers.

Worked factor-depth examples

| \\(n\\) | Factorization | \\(\omega\\) | \\(\Omega\\) | \\(\Delta\_{\rm EX}\\) |
| ------- | ------------- | ------------ | ------------ | ---------------------- |
| 7       | 7             | 1            | 1            | 0                      |
| 35      | 5 × 7         | 2            | 2            | 0                      |
| 49      | 7²            | 1            | 2            | 1                      |
| 72      | 2³ × 3²       | 2            | 5            | 3                      |
| 210     | 2 × 3 × 5 × 7 | 4            | 4            | 0                      |
| 360     | 2³ × 3² × 5   | 3            | 6            | 3                      |
| 504     | 2³ × 3² × 7   | 3            | 6            | 3                      |

These statistics have especially useful species rules:

\\[ \boxed{ n\text{ prime}\iff\omega(n)=\Omega(n)=1 } \\]

for \\(n\ge2\\).

\\[ \boxed{ n\text{ squarefree}\iff\omega(n)=\Omega(n) } \\]

for positive \\(n\\).

\\[ \boxed{ n\text{ semiprime}\iff\Omega(n)=2 } \\]

when semiprime includes both distinct products and prime squares.

And

\\[ \boxed{ n\text{ has a repeated prime factor} \iff\Delta\_{\rm EX}(n)>0. } \\]

The native kernel uses `omega5UP` for distinct prime support and `bigOmega5UP` for total exponent multiplicity. These are arithmetic functions, separate from Lean's proof tactic named `omega`.

The native Zero-Fiber interface includes equality bridges linking its prime-support and exponent-depth calculations with these native species counts.

## 3. The complete species hierarchy

For a fixed total depth \\(t=\Omega(n)\\), every Exact Species corresponds to an integer partition of \\(t\\).

All species through factor depth 5

| Depth \\(\Omega\\) | Exact exponent species                                      | Species count |
| ------------------ | ----------------------------------------------------------- | ------------- |
| 1                  | \\((1)\\)                                                   | 1             |
| 2                  | \\((2),(1,1)\\)                                             | 2             |
| 3                  | \\((3),(2,1),(1,1,1)\\)                                     | 3             |
| 4                  | \\((4),(3,1),(2,2),(2,1,1),(1,1,1,1)\\)                     | 5             |
| 5                  | \\((5),(4,1),(3,2),(3,1,1),(2,2,1),(2,1,1,1),(1,1,1,1,1)\\) | 7             |

The number of species at depth \\(t\\) is the classical integer-partition number \\(p(t)\\). Each integer occupies one species cell.

The project also retains an eight-group coarse classification and named refinements.

| Species family                 | Exact exponent shape                       | Example                |
| ------------------------------ | ------------------------------------------ | ---------------------- |
| Prime                          | \\((1)\\)                                  | 11                     |
| Distinct semiprime             | \\((1,1)\\)                                | \\(5\cdot7=35\\)       |
| Prime square                   | \\((2)\\)                                  | \\(7^2=49\\)           |
| Squarefree three-like          | \\((1,1,1)\\)                              | \\(2\cdot3\cdot5=30\\) |
| Squarelike three-factor        | \\((2,1)\\)                                | \\(2^2\cdot3=12\\)     |
| Prime cube                     | \\((3)\\)                                  | \\(3^3=27\\)           |
| Higher squarefree \\(k\\)-like | \\((1^k),\ k\ge4\\)                        | 210                    |
| Higher repeated-prime complex  | Any depth \\(\ge4\\) with repeated factors | 36, 72, 360            |

Further named species include combinations of distinct prime squares, squares with single primes, cubes with squares, and arbitrary higher-depth mixtures.

For instance,

\\[ 36=2^2\cdot3^2 \\]

belongs to species \\((2,2)\\), while

\\[ 72=2^3\cdot3^2 \\]

belongs to species \\((3,2)\\).

A perfect square has all positive prime exponents even:

\\[ \boxed{ n\text{ perfect square} \iff \forall p\mid n,\quad v_p(n)\equiv0\pmod2. } \\]

The project's term squarelike covers the broader repeated-prime population, characterized by \\(\Delta\_{\rm EX}>0\\).

This distinction allows perfect-square geometry and general squarelike composite depth to be studied separately.

## 4. Exact Species birth, activation, and factor-depth frontiers

One of the SpeciesBounds campaign's strongest results is that the first integer in every exact species can be calculated directly from its exponent pattern.

Let

\\[ \lambda=(a_1,\ldots,a_k),\qquad a_1\ge\cdots\ge a_k\ge1. \\]

Let the primes be

\\[ P_1=2,\quad P_2=3,\quad P_3=5,\ldots \\]

Then the smallest positive integer of that species is

\\[ \boxed{ m(\lambda)=\prod\_{i=1}^kP_i^{a_i}. } \\]

The larger exponents are assigned to the smaller prime bases.

This follows from the exchange inequality

\\[ p^a q^b\le p^b q^a \\]

whenever \\(p\<q\\) and \\(a\ge b\\).

Universal theorem: The formula gives the exact first appearance of every finite exponent-partition species.

For example:

| Species           | First integer | Factorization                    |
| ----------------- | ------------- | -------------------------------- |
| \\((2)\\)         | 4             | \\(2^2\\)                        |
| \\((1,1)\\)       | 6             | \\(2\cdot3\\)                    |
| \\((3)\\)         | 8             | \\(2^3\\)                        |
| \\((2,1)\\)       | 12            | \\(2^2\cdot3\\)                  |
| \\((1,1,1)\\)     | 30            | \\(2\cdot3\cdot5\\)              |
| \\((2,2)\\)       | 36            | \\(2^2\cdot3^2\\)                |
| \\((3,2)\\)       | 72            | \\(2^3\cdot3^2\\)                |
| \\((1,1,1,1)\\)   | 210           | \\(2\cdot3\cdot5\cdot7\\)        |
| \\((1,1,1,1,1)\\) | 2,310         | \\(2\cdot3\cdot5\cdot7\cdot11\\) |

### 4.1 Fixed \\(\omega\\) and \\(\Omega\\) birth

Suppose

\\[ \omega(n)=k,\qquad\Omega(n)=t,\qquad t\ge k\ge1. \\]

The smallest integer with that support and depth is

\\[ \boxed{ F(t,k)=2^{t-k}P_k^\\#. } \\]

For example, at total depth \\(t=3\\),

\\[ F(3,1)=8, \\]

\\[ F(3,2)=12, \\]

\\[ F(3,3)=30. \\]

For odd-only integers, replace the initial prime sequence \\(2,3,5,\ldots\\) with \\(3,5,7,\ldots\\). The corresponding first births are \\(27,45,105\\).

This gives exact height-exclusion rules. If the physical endpoint ceiling \\(H\\) satisfies

\\[ H\<m(\lambda), \\]

then that exact species has zero population below the ceiling.

Such threshold rules are important in HPC because they allow entire factorization classes to be eliminated from a bounded search by arithmetic comparison.

## 5. LPF and GPF species boundaries

Let \\(q=\operatorname{LPF}(n)\\).

If

\\[ \Omega(n)=t, \\]

then every one of its \\(t\\) prime factors is at least \\(q\\).

Therefore

\\[ \boxed{ n\ge q^t. } \\]

This is a universal theorem for all \\(n\ge2\\).

Its consequences include:

\\[ \boxed{ \operatorname{LPF}(n)=q,\quad n\<q^3,\quad n\text{ composite} \Longrightarrow \Omega(n)=2. } \\]

Thus a composite below the cubic threshold with least prime factor \\(q\\) has the form

\\[ \boxed{n=qp,\qquad p\text{ prime},\ p\ge q.} \\]

This is the semiprime-rail theorem used by the T4/T5 Flicker research.

### 5.1 Fixed-largest-prime semiprime theorem

Let \\(P_n\\) be the \\(n\\)-th prime.

The mixed semiprimes with greatest prime factor \\(P_n\\) are exactly

\\[ \boxed{ \\{P_1P_n,P_2P_n,\ldots,P\_{n-1}P_n\\}. } \\]

Their number is

\\[ \boxed{n-1.} \\]

Including the prime square \\(P_n^2\\), the full semiprime count with greatest prime factor \\(P_n\\) is

\\[ \boxed{n.} \\]

For \\(P_5=11\\), these are

\\[ 22,\quad33,\quad55,\quad77,\quad121. \\]

There are four mixed semiprimes and one prime square.

The theorem is universal over every prime index \\(n\\). It is useful for exact GPF-stage enumeration, cofactor ownership, and semiprime witness construction.

### 5.2 Prime-power activation

For a fixed LPF owner \\(q\\), the first composite is

\\[ \boxed{q^2.} \\]

The first possible total-depth-\\(t\\) composite owned by \\(q\\) occurs at

\\[ \boxed{q^t.} \\]

The corresponding species availability is determined by its precise exponent partition and the physical height limit.

This provides an exact hierarchy of square, cube, higher-power, and mixed-composite activation frontiers.

## 6. Exact combinatorial counts of species

Now fix a finite prime alphabet

\\[ \mathcal P_n=\\{P_1,\ldots,P_n\\}. \\]

Suppose a species has histogram \\(h\\), with

\\[ K=\sum\_{a\ge1}h_a \\]

distinct prime factors.

The exact number of ways to assign those exponents to the \\(n\\) labelled primes is

\\[ \boxed{ A_n(h)= \frac{n!}{(n-K)!\prod\_{a\ge1}h_a!}, \qquad K\le n. } \\]

This count allows every eligible numerical product generated by that finite prime alphabet, with unrestricted product height.

Some important specializations are:

| Species                                      | Exact count                    |
| -------------------------------------------- | ------------------------------ |
| Prime square at fixed depth 2                | \\(n\\)                        |
| Distinct semiprime                           | \\(\binom n2\\)                |
| Squarefree three-like                        | \\(\binom n3\\)                |
| Squarefree \\(k\\)-like                      | \\(\binom nk\\)                |
| Shape \\((2,1)\\)                            | \\(n(n-1)\\)                   |
| \\(s\\) distinct prime squares               | \\(\binom ns\\)                |
| \\(s\\) squares and \\(k\\) distinct singles | \\(\dfrac{n!}{s!k!(n-s-k)!}\\) |

For fixed distinct support \\(K=k\\) and total depth \\(\Omega=t\\), summing over all exponent compositions gives

\\[ \boxed{ A_n(k,t)= \binom nk\binom{t-1}{k-1}. } \\]

This is another universal combinatorial identity.

### 6.1 An example using five primes

Take the alphabet

\\[ \\{2,3,5,7,11\\}. \\]

There are

\\[ \binom52=10 \\]

distinct mixed semiprimes.

There are

\\[ 5(5-1)=20 \\]

species-\\((2,1)\\) products.

There are

\\[ \binom53=10 \\]

squarefree three-like products.

These cardinalities follow directly from labelled-prime assignments.

### 6.2 Height-bounded species counting

For real physical computation, the integer ceiling matters.

Define

\\[ \boxed{ C_n(H,h)= \\#\\{1\le x\le H: \operatorname{ES}(x)=h,\ \operatorname{PrimeSupport}(x)\subseteq\mathcal P_n\\}. } \\]

This has the exact recurrence

\\[ \boxed{ C_n(H,h)=C\_{n-1}(H,h) + \sum\_{\substack{a\ge1,\ h_a>0\\\P_n^a\le H}} C\_{n-1} \left( \left\lfloor\frac H{P_n^a}\right\rfloor, h-\mathbf e_a \right). } \\]

Here \\(\mathbf e_a\\) removes one prime assigned exponent \\(a\\).

The first term describes numbers that omit \\(P_n\\). Each summand describes numbers containing \\(P_n\\) with exact exponent \\(a\\), followed by a cofactor supported on the earlier primes.

The recurrence is a universal finite counting identity.

For an interval \\([L,H]\\), the count is

\\[ \boxed{ C_n(H,h)-C_n(L-1,h). } \\]

This supplies an exact dynamic-programming algorithm for species populations.

## 7. Species generating functions and Euler arithmetic

The October 16 generating-function work extends the combinatorial representation.

For a finite prime alphabet and bounded exponent depths, define

\\[ \boxed{ \mathscr P_n(y_1,\ldots,y_d) = (1+y_1+\cdots+y_d)^n. } \\]

The coefficient

\\[ [y_1^{h_1}\cdots y_d^{h_d}]\mathscr P_n \\]

is exactly

\\[ \boxed{ \frac{n!}{(n-K)!\prod\_{a=1}^d h_a!}. } \\]

This is the species-counting polynomial.

### 7.1 The actual integer-value generator

To generate numerical integers, the project uses a multiplicative value algebra.

Symbolically, let \\([m]\\) represent integer value \\(m\\), with

\\[ [a]\star[b]=[ab] \\]

within the selected height bound.

The generator is

\\[ \boxed{ \mathscr F_H(\mathbf y) = \mathop{\star}\_{p\le H,\ p\text{ prime}} \left( [1]+\sum\_{\substack{a\ge1\\\p^a\le H}} y_a[p^a] \right). } \\]

By unique factorization,

\\[ \boxed{ \mathscr F_H(\mathbf y) = \sum\_{m=1}^{H}[m]\mathbf y^{h(m)}. } \\]

Every integer appears with its correct labelled factorization and histogram.

The source's complete finite-height construction is exact.

### 7.2 Converting multiplicative species into additive pairs

After generating the integer values, apply the relabelling

\\[ [m]\longmapsto z^m. \\]

Now use ordinary polynomial multiplication to combine additive endpoint values.

This distinguishes two operations:

\\[ [a]\star[b]=[ab] \\]

for factor construction, and

\\[ z^az^b=z^{a+b} \\]

for complementary-pair construction.

This is particularly useful for Goldbach.

The coefficient of \\(z^{2M}\\) in an appropriate paired generator counts endpoint combinations summing to \\(2M\\).

When the endpoint species markers are retained, individual coefficients count exact species-pair populations.

### 7.3 Relation to Euler's number \\(e\\)

The multinomial species coefficients also have an exponential limit:

\\[ \boxed{ \lim\_{n\to\infty} \left(1+\frac{y_1+\cdots+y_d}{n}\right)^n = e^{y_1+\cdots+y_d}. } \\]

This explains the factorial denominators in normalized species counts.

A separate Euler product records actual prime-labelled multiplicative values. For \\(s>1\\),

\\[ \boxed{ \sum\_{m\ge1} \frac{\prod\_{a\ge1}y_a^{h_a(m)}}{m^s} = \prod\_{p\text{ prime}} \left( 1+\sum\_{a\ge1}\frac{y_a}{p^{as}} \right). } \\]

These two constructions serve complementary purposes: the exponential generating function describes exponent-shape combinatorics; the Euler product describes multiplicative integer values.

## 8. Species as exact Goldbach and MUR obstruction classes

For an even target

\\[ E=2M, \\]

the MUR radius representation is

\\[ \boxed{ L=M-R,\qquad U=M+R. } \\]

The complementary identities are

\\[ \boxed{L+U=2M} \\]

and

\\[ \boxed{LU=M^2-R^2.} \\]

For \\(M\ge3\\), the physical odd-endpoint carrier is

\\[ \mathcal R_M= \\{R:0\le R\le M-3,\ R\bmod2\ne M\bmod2\\}. \\]

Its cardinality is

\\[ \boxed{ |\mathcal R_M| = \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

Assign each physical radius the ordered pair

\\[ \boxed{ \Sigma_M(R)= \bigl(\operatorname{ES}(L),\operatorname{ES}(U)\bigr). } \\]

This gives an exact partition of the physical candidate set.

The Goldbach prime–prime cell is

\\[ \boxed{ \Sigma_M(R)=((1),(1)). } \\]

Equivalently, because \\(\Omega\\) is completely additive,

\\[ \boxed{ L,U\ge3 \quad\Longrightarrow\quad \bigl(L,U\text{ both prime}\bigr) \iff \Omega(LU)=2. } \\]

This is a universal theorem.

### 8.1 Exact coefficient counting

Let \\(\mathscr L_M(z,\mathbf y)\\) and \\(\mathscr U_M(z,\mathbf w)\\) represent the lower and upper endpoint species.

Then

\\[ \boxed{ C\_{h,g}(M)= [z^{2M}\mathbf y^h\mathbf w^g]\\, \mathscr L_M(z,\mathbf y) \mathscr U_M(z,\mathbf w) } \\]

counts exactly the physical pairs with lower species \\(h\\) and upper species \\(g\\).

Summing over the species pairs gives

\\[ \boxed{ \sum\_{h,g}C\_{h,g}(M)=|\mathcal R_M|. } \\]

The prime–prime coefficient is the Goldbach pair count.

This provides a rigorous combinatorial route from integer species classification to physical obstruction accounting.

### 8.2 Worked example: \\(E=68\\)

Take

\\[ M=34. \\]

The physical carrier has

\\[ \left\lfloor\frac{33}{2}\right\rfloor=16 \\]

radii.

Ten of these have a prime lower endpoint.

The upper endpoints of these ten candidates are classified as follows:

| Lower \\(L\\) | Upper \\(U\\) | Upper Exact Species                  |
| ------------- | ------------- | ------------------------------------ |
| 3             | 65            | \\((1,1)\\), distinct semiprime      |
| 5             | 63            | \\((2,1)\\), squarelike three-factor |
| 7             | 61            | \\((1)\\), prime                     |
| 11            | 57            | \\((1,1)\\), distinct semiprime      |
| 13            | 55            | \\((1,1)\\), distinct semiprime      |
| 17            | 51            | \\((1,1)\\), distinct semiprime      |
| 19            | 49            | \\((2)\\), prime square              |
| 23            | 45            | \\((2,1)\\), squarelike three-factor |
| 29            | 39            | \\((1,1)\\), distinct semiprime      |
| 31            | 37            | \\((1)\\), prime                     |

The exact partition is

\\[ \boxed{ 10=2+5+1+2. } \\]

There are two prime–prime witnesses, five distinct-semiprime upper endpoints, one prime-square upper endpoint, and two squarelike three-factor upper endpoints.

The two prime pairs are

\\[ \boxed{68=7+61=31+37.} \\]

The other six physical positions have composite lower endpoints.

Thus the full partition is

\\[ \boxed{16=2+14.} \\]

This example is an important demonstration of how Exact Species can explain the full obstruction population of one target, with every physical position counted exactly once.

## 9. Exact composite-distribution experiments

The October 13 SpeciesBounds campaign completed a deterministic integer/species census.

SpeciesBounds Stage A — every integer from 2 through 25,000

# 24,999

Integers classified

# 2,762

Primes

# 22,237

Composites

# 60,479

Proper prime-generator incidences

Every composite received a canonical LPF owner and its complete proper-prime generator support.

Stage B recorded 48 depth/support frontier classes, 105 exponent-profile frontiers, 253 owner/profile birth classes, and 70 owner/depth activations.

### 9.1 Species around factorial and primorial anchors

The campaign also examined signed neighborhoods around primorial, factorial, and LCM anchors.

One exact identity is

\\[ \boxed{ \gcd(A-R,A)=\gcd(A+R,A)=\gcd(R,A). } \\]

This holds for every positive anchor \\(A\\) and integer offset \\(R\\), with the usual absolute-value convention.

The identity tells us exactly which anchor-supported prime factors are shared by mirrored positions.

Stage C recorded 34,116 mirrored offset-pair GCD checks, all satisfying the identity.

It also measured 23,831 matching canonical species pairs and 10,596 matching exponent-profile pairs within its defined anchor neighborhoods.

These results distinguish retained modular support from the full factorization contributed by external primes.

### 9.2 Exact Wave/Shear transitions

Stage D compared adjacent anchors with the same signed offset and recorded 320,639 retained phase/Shear checks, along with newly activated prime-power conditions.

The key arithmetic is

\\[ m\mid A,\ m\mid B \quad\Longrightarrow\quad (A+R)\bmod m=(B+R)\bmod m. \\]

The quotient difference is

\\[ \boxed{ \left\lfloor\frac{B+R}{m}\right\rfloor - \left\lfloor\frac{A+R}{m}\right\rfloor =\frac{B-A}{m}. } \\]

Thus retained modular fibers preserve their residual while the quotient coordinate advances.

Species changes are tracked through the prime factors and exponent depths of the represented integers.

### 9.3 Exhaustive Goldbach shell classification

The same campaign enumerated every even target

\\[ 6\le E\le10,000. \\]

It recorded:

| Quantity                             | Exact finite count |
| ------------------------------------ | ------------------ |
| Even targets                         | 4,998              |
| Physical pair positions              | 6,247,500          |
| Prime–prime witness positions        | 425,750            |
| Composite-blocked positions          | 5,821,750          |
| Proper endpoint-generator incidences | 21,191,438         |
| Prime pairs at \\(E=10,000\\)        | 127                |

The finite witness theorem is

\\[ \boxed{ G(E)\ge1 \qquad (E=6,8,\ldots,10,000). } \\]

This is an exhaustive bounded result supported by the recorded classifications and independent prime-sieve comparison.

The campaign also recorded a signed source-continuance ledger:

\\[ \boxed{ 1+355,970+667-356,511=127. } \\]

This relates the initial prime-pair count at \\(E=6\\) to the final count at \\(E=10,000\\) through retained-source gains, new-source gains, and losses.

### 9.4 Composite-distribution scaling research

The later composite-square experiments introduced comparisons by parity of the total factor depth \\(\Omega\\).

The reported exploratory fitted slopes included approximately

\\[ \text{odd-}\Omega:\ -0.50136, \\]

\\[ \text{even-}\Omega:\ 0.000112. \\]

These are empirical finite-sample relationships. Their value for the species program is that they motivate separating composite populations by exact multiplicative depth and parity, then searching for deterministic species-specific discrepancy bounds.

The corresponding mathematical refinement is to split an obstruction population into disjoint species counts

\\[ \boxed{ D=\sum\_{\lambda}D\_{\lambda} } \\]

and investigate each \\(D\_\lambda\\) through its own LPF, GPF, exponent, and modular placement rules.

# Part II — Zero Fibers

## 10. What is a Zero Fiber?

A Zero Fiber is a modular fiber on which the remainder vanishes.

For a positive modulus \\(d\\), define

\\[ \boxed{ Z_d=\\{n\in\mathbb N:d\mid n\\}. } \\]

Equivalently,

\\[ \boxed{ n\in Z_d\iff n\bmod d=0. } \\]

Using quotient/remainder coordinates,

\\[ n=dQ+r, \\]

the Zero Fiber condition is

\\[ \boxed{r=0.} \\]

At a Zero Fiber,

\\[ \boxed{n=dQ.} \\]

Thus a zero residual identifies a divisor and its exact complementary cofactor.

This is the elementary arithmetic foundation of the Zero-Fiber architecture.

### 10.1 A Zero Fiber is also an arithmetic progression

The full Zero Fiber of \\(d\\) is

\\[ \boxed{ Z_d=\\{0,d,2d,3d,\ldots\\}. } \\]

Its period is \\(d\\).

For example, the Zero Fiber of 7 consists of

\\[ 0,7,14,21,28,35,42,\ldots \\]

Every position belongs to the same residual-zero class modulo 7.

The quotient distinguishes consecutive positions along that fiber.

### 10.2 Prime Zero Fibers

For prime \\(p\\),

\\[ \boxed{ Z_p=\\{n:p\mid n\\}. } \\]

For a positive integer \\(n\\), the set of prime-indexed zero fibers containing \\(n\\) is exactly its prime support:

\\[ \boxed{ \operatorname{PrimeSupport}(n) = \\{p:p\text{ prime},\ n\bmod p=0\\}. } \\]

The native Zero-Fiber theorem `zeroFiberPrimeSupport_eq` identifies this support with the installed prime-support representation.

### 10.3 Example: \\(n=72\\)

The prime factorization is

\\[ 72=2^3\cdot3^2. \\]

Its prime Zero Fibers are

\\[ \boxed{Z_2,\ Z_3.} \\]

At modulus 2,

\\[ \operatorname{QR}\_2(72)=(36,0). \\]

At modulus 3,

\\[ \operatorname{QR}\_3(72)=(24,0). \\]

At modulus 6,

\\[ \operatorname{QR}\_6(72)=(12,0). \\]

The quotient values expose the cofactors. The deeper exponent structure is recovered through the next layer: prime-power Zero Fibers.

## 11. Prime-power Zero Fibers and exact exponent depth

For a prime \\(p\\) and positive integer \\(a\\), define

\\[ \boxed{ Z\_{p^a} = \\{n:p^a\mid n\\}. } \\]

These fibers are nested:

\\[ \boxed{ Z_p\supseteq Z\_{p^2}\supseteq Z\_{p^3}\supseteq\cdots. } \\]

For a positive integer \\(n\\), the number of consecutive prime-power Zero Fibers containing \\(n\\), beginning at \\(p^1\\), is exactly \\(v_p(n)\\).

That gives the Zero-Fiber exponent-depth theorem:

\\[ \boxed{ v_p(n)=e \iff p^e\mid n\ \land\ p^{e+1}\nmid n. } \\]

The exact depth-\\(e\\) stratum is

\\[ \boxed{ Z\_{p^e}^{\mathrm{exact}} = Z\_{p^e}\setminus Z\_{p^{e+1}}. } \\]

For \\(e=0\\), this selects integers coprime to \\(p\\).

These are universal arithmetic identities for every positive integer \\(n\\).

### 11.1 Repeated quotient Zero-Fiber procession

Define

\\[ T_0=n,\qquad T\_{j+1}=\left\lfloor\frac{T_j}{p}\right\rfloor \\]

and

\\[ \rho_j=T_j\bmod p. \\]

If \\(v_p(n)=e\\), then

\\[ \boxed{ \rho_0=\rho_1=\cdots=\rho\_{e-1}=0, \qquad \rho_e\ne0. } \\]

This is the zero-prefix followed by a nonzero stop used in the PrimeEX depth certification.

For \\(72\\), the quotient procession at base 2 is:

| Depth \\(j\\) | Carrier \\(T_j\\) | Residual modulo 2 |
| ------------- | ----------------- | ----------------- |
| 0             | 72                | 0                 |
| 1             | 36                | 0                 |
| 2             | 18                | 0                 |
| 3             | 9                 | 1                 |

Therefore

\\[ \boxed{v_2(72)=3.} \\]

At base 3:

| Depth \\(j\\) | Carrier \\(T_j\\) | Residual modulo 3 |
| ------------- | ----------------- | ----------------- |
| 0             | 72                | 0                 |
| 1             | 24                | 0                 |
| 2             | 8                 | 2                 |

Therefore

\\[ \boxed{v_3(72)=2.} \\]

Combined, these depths recover the exact labelled signature

\\[ \boxed{ 72\longleftrightarrow((2,3),(3,2)). } \\]

Its species is \\((3,2)\\), its distinct support count is 2, and its multiplicity depth is 5.

### 11.2 Exact factor statistics from Zero Fibers

For every positive integer \\(n\\), define the indicator

\\[ \mathbf1\_{p^a\mid n} = \begin{cases} 1,&p^a\mid n,\\\ 0,&\text{otherwise}. \end{cases} \\]

Then the distinct-prime count is

\\[ \boxed{ \omega(n)=\sum\_{p\text{ prime}}\mathbf1\_{p\mid n}. } \\]

The total exponent count is

\\[ \boxed{ \Omega(n)= \sum\_{p\text{ prime}}\sum\_{a\ge1} \mathbf1\_{p^a\mid n}. } \\]

The exponent-excess count is

\\[ \boxed{ \Delta\_{\rm EX}(n)= \sum\_{p\text{ prime}}\sum\_{a\ge2} \mathbf1\_{p^a\mid n}. } \\]

The histogram at exact exponent depth \\(a\\) is

\\[ \boxed{ h_a(n)= \sum\_{p\text{ prime}} \left( \mathbf1\_{p^a\mid n} - \mathbf1\_{p^{a+1}\mid n} \right). } \\]

All sums are finite for a fixed positive integer.

These are particularly important results because they recover the complete Exact Species using only prime-power Zero-Fiber membership.

The native bridge records the identity

\\[ \boxed{ \operatorname{zeroFiberStats}(n) = (\operatorname{omega5UP}(n), \operatorname{bigOmega5UP}(n)). } \\]

The corresponding source theorem is `zeroFiberStats_eq_omega_bigOmega`.

The companion bridge `zeroFiberStats_eq_nativeSpeciesStats` connects Zero-Fiber depth sums with the installed species statistics.

## 12. PrimeEX: the six-field Zero-Fiber coordinate

The accepted PrimeEX extension adds depth information to the modular quotient/remainder coordinate.

Let \\(n\in\mathbb N\\) and let the selected base be \\(d\ge2\\).

First compute

\\[ \boxed{ Q=\left\lfloor\frac nd\right\rfloor,\qquad r=n\bmod d. } \\]

Then compute a second quotient/remainder level:

\\[ \boxed{ eQ=\left\lfloor\frac Qd\right\rfloor,\qquad er=Q\bmod d. } \\]

These four values satisfy

\\[ \boxed{ Q=d(eQ)+er } \\]

and

\\[ \boxed{ n=d^2(eQ)+d(er)+r. } \\]

The complete visible PrimeEX coordinate is

\\[ \boxed{ (Q,r,eQ,er,eDepth,eMax). } \\]

The six fields have distinct roles:

| Field    | Meaning                                                    |
| -------- | ---------------------------------------------------------- |
| \\(Q\\)  | First quotient                                             |
| \\(r\\)  | First residual                                             |
| \\(eQ\\) | Second quotient                                            |
| \\(er\\) | Second residual                                            |
| `eDepth` | Exact depth of divisibility by powers of the selected base |
| `eMax`   | Integer-logarithmic magnitude ceiling                      |

For positive \\(n\\),

\\[ \boxed{ eDepth(n,d)=\max\\{e:d^e\mid n\\}. } \\]

And

\\[ \boxed{ eMax(n,d)=\lfloor\log_d n\rfloor. } \\]

Thus

\\[ \boxed{ 0\le eDepth(n,d)\le eMax(n,d). } \\]

The name `eQ` denotes the second quotient. The certified exponent is `eDepth`.

### 12.1 Composite-base depth

PrimeEX works for composite bases as well.

If

\\[ d=\prod\_{p\mid d}p^{a_p}, \\]

then

\\[ \boxed{ eDepth(n,d) = \min\_{p\mid d} \left\lfloor\frac{v_p(n)}{a_p}\right\rfloor. } \\]

For example,

\\[ 360=2^3\cdot3^2\cdot5. \\]

At base 6,

\\[ 6=2\cdot3. \\]

Therefore

\\[ eDepth(360,6) = \min(3,2)=2. \\]

And because

\\[ 6^3=216\le360<1296=6^4, \\]

we have

\\[ eMax(360,6)=3. \\]

The complete six-field coordinate is

\\[ \boxed{ \operatorname{PrimeEX}(360,6) = (60,0,10,0,2,3). } \\]

### 12.2 Accepted PrimeEX examples

| Integer \\(n\\) | Base \\(d\\) | \\(Q\\) | \\(r\\) | \\(eQ\\) | \\(er\\) | `eDepth` | `eMax` |
| --------------- | ------------ | ------- | ------- | -------- | -------- | -------- | ------ |
| 72              | 2            | 36      | 0       | 18       | 0        | 3        | 6      |
| 180             | 3            | 60      | 0       | 20       | 0        | 2        | 4      |
| 243             | 3            | 81      | 0       | 27       | 0        | 5        | 5      |
| 36              | 6            | 6       | 0       | 1        | 0        | 2        | 2      |
| 360             | 6            | 60      | 0       | 10       | 0        | 2        | 3      |

For the input \\(n=0\\), PrimeEX retains the ordinary arithmetic quotient/remainder fields and returns absent optional certified-depth fields. The integer 1 has empty prime support and exponent depth zero at every base \\(d\ge2\\).

### 12.3 Formal Lean certification

The accepted PEX1–PEX8 chain contains the arithmetic reconstruction, quotient procession, exact-scale-depth certification, prime specialization, and Exact Species bridge.

Representative theorem interfaces include:

```
FiveUP.UnitModular.PrimeEX.eDepth_eq_some_iff_hasExactScaleDepth
FiveUP.UnitModular.PrimeEX.eDepth_eq_some_iff_pow_dvd
FiveUP.UnitModular.PrimeEX.eMax_eq_natLog
FiveUP.UnitModular.PrimeEX.es_native_exponent_eq_visibleDepth
```

The October 10 native API v0.4.7 acceptance exposed `primeex_six_fields` as its 32nd operation. Its receipt records 17 direct PrimeEX cases, 1,883 legacy regression checks, and 27 API axiom reports.

The formal depth theorem relates the output to exact power divisibility for every valid positive input and every selected base at least 2.

## 13. Zero Fibers under multiplication, division, and GCD

Zero-Fiber arithmetic becomes especially useful when factorization operations are expressed through exponent depths.

For positive integers \\(a,b\\),

\\[ \boxed{ v_p(ab)=v_p(a)+v_p(b). } \\]

For exact division \\(b\mid a\\),

\\[ \boxed{ v_p(a/b)=v_p(a)-v_p(b). } \\]

For GCD,

\\[ \boxed{ v_p(\gcd(a,b))= \min(v_p(a),v_p(b)). } \\]

For LCM,

\\[ \boxed{ v_p(\operatorname{lcm}(a,b))= \max(v_p(a),v_p(b)). } \\]

These are universal prime-valuation identities.

### 13.1 Multiplying species

For any positive \\(a,b\\),

\\[ \boxed{ \Omega(ab)=\Omega(a)+\Omega(b). } \\]

When \\(\gcd(a,b)=1\\),

\\[ \boxed{ \omega(ab)=\omega(a)+\omega(b). } \\]

The prime-labelled exponent map always combines by adding exponents at matching prime labels.

Consider

\\[ 12=2^2\cdot3 \\]

and

\\[ 18=2\cdot3^2. \\]

Their product is

\\[ 216=2^3\cdot3^3. \\]

The resulting species is

\\[ \boxed{(3,3).} \\]

The shared prime labels 2 and 3 cause the exponents to merge.

The full prime-labelled representation therefore supplies the exact multiplication operation, and the histogram is recovered afterward.

This is useful for constructing mixed species, products of squares, semiprime-power combinations, and higher composite species.

### 13.2 Zero-Fiber intersections

For positive moduli \\(a,b\\),

\\[ \boxed{ Z_a\cap Z_b=Z\_{\operatorname{lcm}(a,b)}. } \\]

When \\(\gcd(a,b)=1\\),

\\[ \boxed{ Z_a\cap Z_b=Z\_{ab}. } \\]

This follows directly from divisibility.

CRT gives the corresponding complete-period intersection counts, and inclusion–exclusion gives the exact union counts.

Thus Zero Fibers also provide an algebraic foundation for modular masks and owner-overlap calculations.

## 14. Exact Zero-Fiber population counts

The Zero-Fiber population below a numerical height \\(H\\) is

\\[ \boxed{ \\#\\{1\le n\le H:d\mid n\\} = \left\lfloor\frac Hd\right\rfloor. } \\]

For prime-power Zero Fibers,

\\[ \boxed{ |Z\_{p^a}\cap[1,H]| = \left\lfloor\frac H{p^a}\right\rfloor. } \\]

The exact exponent-depth-\\(a\\) population is

\\[ \boxed{ \\#\\{1\le n\le H:v_p(n)=a\\} = \left\lfloor\frac H{p^a}\right\rfloor - \left\lfloor\frac H{p^{a+1}}\right\rfloor. } \\]

For example, below 100:

\\[ \\#\\{n:4\mid n\\}=25, \\]

\\[ \\#\\{n:8\mid n\\}=12. \\]

Therefore exactly

\\[ 25-12=13 \\]

integers have \\(v_2(n)=2\\).

The same formula applies to every prime and exponent and every finite height.

These exact floor counts are natural candidates for source budgets, prime-power histograms, and finite owner-stage capacity calculations.

## 15. Zero-Fiber Rays, Wave periods, and factorial Lighthouses

A Zero Fiber also describes where a modular Ray intersects a divisibility condition.

Consider the general affine Ray

\\[ \boxed{ X_t=A+bt. } \\]

For modulus \\(m>0\\), the Zero-Fiber equation is

\\[ \boxed{ bt\equiv-A\pmod m. } \\]

Let

\\[ g=\gcd(b,m). \\]

The congruence has solutions precisely when

\\[ \boxed{g\mid A.} \\]

When compatible, the solutions form one class modulo \\(m/g\\), corresponding to \\(g\\) residue classes modulo \\(m\\).

This is the general affine Zero-Fiber placement theorem.

### 15.1 Coprime phase inversion

If \\(\gcd(b,m)=1\\), there is exactly one forbidden or zero phase:

\\[ \boxed{ t\equiv-Ab^{-1}\pmod m. } \\]

For an odd prime \\(p\\), the Ray

\\[ X_t=X_0+2t \\]

has the zero phase

\\[ \boxed{ t\equiv-X_0\\,2^{-1}\pmod p. } \\]

The same calculation at modulus \\(p^a\\) gives the prime-power Zero-Fiber stripe.

### 15.2 Exact depth and periodic stripes

For odd prime \\(p\\),

\\[ \boxed{ p^a\mid X_0+2t \iff t\equiv-X_0\\,2^{-1}\pmod{p^a}. } \\]

The exact-depth condition is

\\[ \boxed{ v_p(X_0+2t)=a \iff p^a\mid X_0+2t \ \land\ p^{a+1}\nmid X_0+2t. } \\]

Thus divisibility by \\(p^a\\) repeats every \\(p^a\\) steps, while exact depth \\(a\\) repeats every \\(p^{a+1}\\) steps.

These are universal arithmetic results.

They are especially useful for constructing prime-power occupancy masks rather than checking every physical integer separately.

### 15.3 Lighthouse Zero Fibers

At a factorial anchor

\\[ A=N!, \\]

every modulus \\(m\le N\\) satisfies

\\[ \boxed{A\bmod m=0.} \\]

At a primorial anchor

\\[ W=N^\\#, \\]

every included prime has zero residual.

For a Wave

\\[ X_j=jA+u, \\]

every modulus dividing \\(A\\) preserves the residual of \\(u\\):

\\[ \boxed{ X_j\bmod m=u\bmod m \qquad(m\mid A). } \\]

This is the fixed lower-modular structure of the Lighthouse.

For a general modulus \\(m\\), the segment-return period is

\\[ \boxed{ T_m(A)=\frac m{\gcd(m,A)}. } \\]

Consequently, Zero-Fiber patterns for a selected finite modulus family repeat after the LCM of their corresponding return periods.

This connects Zero Fibers directly to Rays, CRT wheels, Shear transport, and Flicker.

## 16. Reflected Zero Fibers in MUR and Goldbach geometry

Let

\\[ E=2M,\qquad L=M-R,\qquad U=M+R. \\]

At prime modulus \\(q\\),

\\[ q\mid L \iff R\equiv M\pmod q, \\]

and

\\[ q\mid U \iff R\equiv-M\pmod q. \\]

Thus the two endpoint Zero Fibers correspond to reflected radius classes:

\\[ \boxed{R\equiv\pm M\pmod q.} \\]

### 16.1 The simultaneous-zero rule

Both endpoints are divisible by an odd prime \\(q\\) precisely when

\\[ q\mid M-R \\]

and

\\[ q\mid M+R. \\]

Adding and subtracting gives

\\[ \boxed{ q\mid M\quad\land\quad q\mid R. } \\]

For a general positive modulus \\(d\\), simultaneous endpoint divisibility implies

\\[ \boxed{d\mid2M,\qquad d\mid2R.} \\]

The odd-prime specialization removes the factor 2 and gives the direct midpoint/radius condition.

This is the mathematical foundation of the reflected Zero-Fiber overlap calculation.

### 16.2 Zero-class collision and capacity

For odd prime \\(q\\), the two reflected forbidden residues coincide precisely when

\\[ \boxed{q\mid M.} \\]

Therefore the number of forbidden radius classes is

\\[ \boxed{ \nu_q(M)= \begin{cases} 1,&q\mid M,\\\ 2,&q\nmid M. \end{cases} } \\]

CRT then gives the exact complete-period count for a finite set of prime moduli:

\\[ \boxed{ C_Q(M)=\prod\_{q\in Q}(q-\nu_q(M)). } \\]

These are universal arithmetic identities.

The native paired Zero-Fiber theorem `pairedZero_iff` connects the corresponding source and complement phases. For a source endpoint \\(L\le E\\),

\\[ \boxed{ L\bmod q=E\bmod q \iff q\mid E-L. } \\]

This allows the second endpoint to be tested through the first endpoint's residual.

### 16.3 Proper obstruction and the terminal prime

A raw Zero Fiber records divisibility.

The proper endpoint-obstruction predicate adds the strict factor condition:

\\[ \boxed{ \operatorname{ProperStrike}(q,x) \iff q\text{ prime},\quad q\mid x,\quad q\<x. } \\]

For \\(x=q\\), the terminal zero identifies the prime endpoint itself.

For composite \\(x\\), a proper prime zero identifies an actual composite obstruction.

The LPF owner is the least prime satisfying the proper-obstruction predicate.

This distinction lets the computation preserve prime endpoint self-zeros while allocating composite endpoints to their canonical owners.

## 17. Exact Species cofactor placement from Zero Fibers

The October 16 Species Partition ledger gives an especially useful bridge.

Suppose

\\[ U=p^ac \\]

is the upper Goldbach endpoint, with \\(p,q\\) distinct primes.

The lower endpoint is

\\[ L=2M-p^ac. \\]

We want to know when \\(q\mid L\\).

Starting with

\\[ p^ac\equiv2M\pmod q, \\]

multiply by the inverse of \\(p^a\\) modulo \\(q\\).

This gives

\\[ \boxed{ q\mid L \iff c\equiv2M(p^a)^{-1}\pmod q. } \\]

For a proper lower obstruction, add \\(q\<L\\).

This theorem connects the upper endpoint's Exact Species and exponent depth to a precise forbidden cofactor phase for the lower endpoint.

It is useful for:

- Semiprime witness and secant/parabola constructions.
- Square and higher prime-power endpoint classifications.
- Correlated paired owner cells.
- C3b finite-prefix cofactor queries.
- Track A lower/upper species budgets.
- Owner-aware subtraction of overlapping strikes.

The important feature is that a factorization condition on one endpoint becomes a modular cofactor condition on the other.

## 18. The Exact Species / Zero-Fiber computation pipeline

The joint arithmetic can be organized into a reusable HPC pipeline.

Exact modular coordinate

\\(n=dQ+r\\)

Zero-Fiber / PrimeEX evaluation

Divisibility, prime support, exact base-power depth

Prime-labelled factorization

\\(((p_1,e_1),\ldots,(p_k,e_k))\\)

Exact Species and canonical owner

Histogram, \\(\omega,\Omega\\), LPF/GPF, cofactor

Physical paired carrier

Complementary endpoints, species-pair cells, proper obstruction masks

Exact cardinality and capacity

Finite-prefix counts, owner mass, species credits, survivor population

## 19. HPC and coding improvements

The mathematical relationships provide several practical computing opportunities.

Compact factorization records. Store the sorted prime/exponent pairs once. From this record, compute Exact Species, \\(\omega\\), \\(\Omega\\), LPF, GPF, square status, and prime-power depth.

Sparse zero-fiber storage. A positive integer has finitely many prime-supported zero fibers. Represent their prime labels and exponent depths rather than storing a full table of divisibility tests.

First-owner indexing. Assign each composite to its LPF and retain a separate incidence list when full divisor information is required.

Species-specific pruning. Apply \\(m(\lambda)\\), \\(q^t\\), and the exact physical height constraints before enumerating candidate values.

Prime-power phase masks. Use \\(p^a\\)-periodic stripes and their exact-depth refinements to count eligible positions by modular rank.

Generating-function computation. Compute species populations by height recurrence or multiplication of truncated prime-labelled factors, then use additive coefficient operations for paired endpoint counts.

Single-pass statistics. Compute prime support, \\(\omega\\), \\(\Omega\\), species and owner counts together, with theorem-backed equality to the canonical native representations.

Parallel segment processing. Classify finite physical intervals independently and merge disjoint species/owner counts through integer addition.

The current native arithmetic source includes interfaces such as:

```
MURHPC.NativeAPI.zeroFiberPrimeSupport_eq
MURHPC.NativeAPI.zeroFiberStats_eq_omega_bigOmega
MURHPC.NativeAPI.zeroFiberStats_eq_nativeSpeciesStats
MURHPC.NativeAPI.zeroFiberSpeciesOf_iff
MURHPC.NativeAPI.pairedZero_iff
MURHPC.NativeAPI.pairedPhaseClear_iff
```

The B58 source review identifies these existing theorem declarations. The later PrimeEX acceptance supplies the independently accepted six-field runtime service.

## 20. Mathematical status and additional theorem targets

| Result                                             | Exact scope                                        | Status                                  |
| -------------------------------------------------- | -------------------------------------------------- | --------------------------------------- |
| Unique prime-labelled factorization                | Every \\(n\ge2\\)                                  | Universal theorem                       |
| Exponent-partition species classification          | Every \\(n\ge2\\)                                  | Universal theorem                       |
| \\(\omega,\Omega,\Delta\_{\rm EX}\\) identities    | Every positive integer                             | Universal theorem                       |
| Exact species first birth                          | Every finite exponent partition                    | Universal theorem                       |
| Fixed support/depth minimum \\(2^{t-k}P_k^\\#\\)   | Every \\(t\ge k\ge1\\)                             | Universal theorem                       |
| Finite-alphabet species count                      | Every eligible histogram and alphabet              | Universal theorem                       |
| Height-bounded species recurrence                  | Every finite height and prime alphabet             | Universal theorem                       |
| Fixed-GPF semiprime count                          | Every prime index                                  | Universal theorem                       |
| Zero-Fiber divisibility                            | Every positive modulus                             | Universal theorem                       |
| Prime-power zero-prefix depth                      | Every positive integer and prime base              | Universal theorem                       |
| Composite-base PrimeEX depth                       | Every positive integer, base at least 2            | Universal theorem; PrimeEX accepted     |
| Reflected paired Zero Fibers                       | Every physical even-target pair                    | Universal theorem; native source bridge |
| Exact species cofactor phase                       | Distinct prime moduli and valid physical endpoints | Universal theorem                       |
| SpeciesBounds integer census                       | Every integer 2–25,000                             | Finite-exact                            |
| SpeciesBounds Goldbach shells                      | Every even 6–10,000                                | Finite-exact                            |
| Exact Species generating-function ledger           | Finite declared prime alphabets and heights        | Exact algebra; recorded finite checks   |
| Native Zero-Fiber \\(\omega/\Omega\\) bridges      | Installed arithmetic definitions                   | Source-theorem evidence                 |
| PrimeEX PEX1–PEX8                                  | Certified six-field coordinate                     | Lean-accepted                           |
| Universal species-resolved owner capacity          | Arbitrary relevant physical targets                | Active theorem target                   |
| Species-specific deterministic Flicker discrepancy | Arbitrary future owner-stage windows               | Research extension                      |

Three further development directions stand out.

A species-aware strict capacity theorem: partition the proper obstruction mass into exact species classes and derive a quantitative upper bound for their combined occupancy.

A Zero-Fiber overlap theorem: use prime-power fiber intersections, full source residues, and proper-owner ordering to count exact overlaps and credits without repeated physical enumeration.

A species-continuance theorem: describe how the finite species and owner populations change between consecutive midpoint, primorial, and factorial anchors, and establish sufficient conditions for uninterrupted witness survival.

## 21. Final mathematical synthesis

The most useful identity linking both subjects is

\\[ \boxed{ h_a(n)= \sum\_{p\text{ prime}} \left( \mathbf1\_{p^a\mid n} - \mathbf1\_{p^{a+1}\mid n} \right). } \\]

This says that every exact exponent species can be reconstructed from the nested prime-power Zero Fibers.

From it follow the native statistics

\\[ \boxed{ \omega(n)=\sum_a h_a(n), \qquad \Omega(n)=\sum_a a\\,h_a(n). } \\]

Those reconstruct the factor-depth properties used by the species and owner ledgers.

The labelled prime-exponent profile determines the actual integer, its least and greatest prime factors, its exact cofactors, and its full species.

MUR then maps those classifications onto complementary endpoints, while CRT, Rays, Shears, and finite-prefix queries calculate their physical positions and counts.

The principal achievement is a common arithmetic language for factorization, modular zero events, exponent depth, composite distribution, and physical obstruction capacity. Its universal identities hold for arbitrarily large integers under their stated hypotheses; its accepted Lean modules formalize important parts of the representation; and its finite research campaigns supply exact population and placement evidence.

### Primary project references

The most relevant source documents are:

- [Exact Species — Mathematical Definitions, v2](https://drive.google.com/file/d/1Lm5KVEIRcz4M8B9oFgoEwfDXFqcb5n7S/view?utm_source=chatgpt.com)
- [Exact Constructive Species Partition — LIB-002](https://drive.google.com/file/d/1WVibpRqChDXljjnEIucfYg_ScGlUoxcx/view?utm_source=chatgpt.com)
- [Exact Species Generating Functions — LIB-003](https://drive.google.com/file/d/1sj3F_v-eMBVUXxq9_UWkMvxblPGBloFn/view?utm_source=chatgpt.com)
- [SpeciesBounds Final Arithmetic Research Report](https://drive.google.com/file/d/1q490GSeWr3oeRrKFFA2_pY4Ue9Kwmgyj/view?utm_source=chatgpt.com)
- [Modular Signatures and PrimeEX — K02-001](https://drive.google.com/file/d/1H9QriggN8wJ6y6ND3CU0cLKuMKZxXW9x/view?utm_source=chatgpt.com)
- [PrimeEX PEX1–PEX8 and Native API v0.4.7 Accepted](https://drive.google.com/file/d/1sxkP6VRI95_075Au2UEv7qu9eOcbN9a7/view?utm_source=chatgpt.com)
- [Native Zero-Fiber ω/Ω, Cofactor Spectrum and Verification Handoff](https://drive.google.com/file/d/1fSOS-dDjUOn89mFduFU5nTZPo8AyxGDY/view?utm_source=chatgpt.com)
