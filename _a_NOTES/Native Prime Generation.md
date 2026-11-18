# Native Prime Generation and First Ownership in the 5UP Kernel

5UP–MUR–Space | FiberSpace | Native Prime Sources | Composite Ownership | Modular Processions | Exact Species | Goldbach

## 1. The central mathematical idea

Our native prime-generation architecture begins with the complete integer procession and divisibility, rather than taking a supplied list of primes as the starting point.

Every integer \\(m\ge2\\) is examined through its modular quotient and residual coordinates. Its first owner is the earliest integer modulus, beginning at 2, that divides it.

From this single construction, the kernel derives three fundamental results:

1. Every integer \\(m\ge2\\) has exactly one first owner, and that owner is prime.
2. A first-owner stage contains an integer precisely when its stage label is prime, provided the stage lies within the selected integer ceiling.
3. Processing all owner stages through a square-root cutoff, then retaining the surviving integers above that cutoff, generates exactly the complete prime set through the selected ceiling.

This gives the native generation identity:

\\[ \boxed{ \operatorname{DerivedGenerators}(N) = \operatorname{LowOwnerGenerators}(N) \cup \operatorname{HighPrimeSurvivors}(N) } \\]

and the kernel proves:

\\[ \boxed{ \operatorname{DerivedGenerators}(N) = \\{p:2\le p\le N,\ p\text{ prime}\\} } \\]

This is a universal Lean theorem for every natural ceiling \\(N\\). Each chosen ceiling produces a complete, exact, finite prime set. The theorem quantifies over every possible ceiling.

The underlying definitions use native 5UP first-owner relations, modular coordinates, finite stages, and survivor sets. `Nat.Prime` and `Nat.minFac` provide the proved compatibility with ordinary number-theoretic primality.

This architecture matters because the process that identifies the prime sources also partitions the composite integers by their earliest responsible divisor.

The result is a unified arithmetic framework:

\\[ \boxed{ \text{Integer Procession} \longrightarrow \text{First Ownership} \longrightarrow \begin{cases} \text{Prime Sources}\\\ \text{Composite Owner Fibers} \end{cases} } \\]

It gives us a common mathematical foundation for the Unit Procession, modular sieve, primorial wave generator, PrimeEX and the Goldbach obstruction ledgers.

## 2. The foundational 5UP Unit Procession

For each \\(m\ge2\\), let:

\\[ p=\operatorname{LPF}(m) \\]

where LPF is the least prime factor.

The original Unit Procession coordinates are:

\\[ \boxed{(X,Y,Z)=\left(m,p,\frac mp\right)} \\]

The native inverse convention uses:

\\[ \boxed{ Z\_{\mathrm{inv}}(m)=p,\qquad Y\_{\mathrm{inv}}(m)=\frac mp } \\]

These coordinates reconstruct the original integer:

\\[ \boxed{m=Z\_{\mathrm{inv}}(m)\\,Y\_{\mathrm{inv}}(m)} \\]

### The cofactor-one prime theorem

The kernel defines:

\\[ \operatorname{isUnit}\_{\mathrm{inv}}(m) \iff Y\_{\mathrm{inv}}(m)=1 \\]

Then it proves:

\\[ \boxed{ m\ge2 \implies \left( Y\_{\mathrm{inv}}(m)=1 \iff m\text{ is prime} \right) } \\]

For a prime \\(p\\):

\\[ p=p\cdot1 \\]

so its Unit cofactor is 1.

For a composite:

\\[ m=pq,\qquad p=\operatorname{LPF}(m),\quad q\ge2 \\]

so its Unit cofactor identifies its remaining factor structure.

This theorem is implemented as:

`UnitProgression.isUnit_inv_iff_prime`

and corresponds to the original topology theorem `unit_iff_prime`.

Scope: universal, established in Lean source for every integer \\(m\ge2\\).

The Unit Procession therefore provides a primality criterion directly in the 5UP coordinate system.

## 3. First ownership: the exact native definition

The native first-owner relation is defined in:

`FactorialFirstOwnerDefs.lean`

For an integer \\(m\\) and stage \\(d\\), write:

\\[ \boxed{ \operatorname{FirstOwner}(m,d) \iff d=\min\\{j\in\mathbb N:j\ge2,\ j\mid m\\} } \\]

For \\(m\ge2\\), the divisor set contains \\(m\\), so the minimum exists.

Equivalently, the source definition specifies:

\\[ \begin{aligned} &d\ge2,\\\ &d\mid m,\\\ &d\text{ is the least eligible divisor of }m. \end{aligned} \\]

The important design feature is that every integer stage \\(d\ge2\\) is part of the candidate progression.

The kernel derives the prime stages from which first-owner layers become populated.

### Example: the integer 45

Consider all stages beginning at 2.

| Stage \\(d\\) | Residual \\(45\bmod d\\) | First-owner result   |
| ------------- | ------------------------ | -------------------- |
| 2             | 1                        | Procession continues |
| 3             | 0                        | First owner = 3      |
| 4             | 1                        | Later stage          |
| 5             | 0                        | Additional divisor   |
| 9             | 0                        | Additional divisor   |
| 15            | 0                        | Additional divisor   |
| 45            | 0                        | Terminal self-zero   |

The first-owner assignment is:

\\[ \boxed{\operatorname{owner}(45)=3} \\]

Its full prime-exponent signature is:

\\[ 45=3^2\cdot5 \\]

Thus the first-owner relation gives the unique owner label 3, while PrimeEX retains the additional source 5 and the exponent depth of 3.

### Universal first-owner theorems

The source establishes:

\\[ \boxed{ \forall m\ge2,\quad \exists!d\ge2:\operatorname{FirstOwner}(m,d) } \\]

and:

\\[ \boxed{ \operatorname{FirstOwner}(m,d) \implies d=\operatorname{LPF}(m) } \\]

Therefore:

\\[ \boxed{ \operatorname{FirstOwner}(m,d) \implies d\text{ is prime} } \\]

The key Lean declarations are:

- `isFirstOwner_unique`
- `minFac_isFirstOwner`
- `firstOwner_eq_minFac`
- `exists_firstOwner`
- `firstOwner_prime`

Scope: universal, established in Lean source.

The source uses `Nat.minFac` as a witness and compatibility interface. The first-owner relation itself is formulated through divisibility and minimality.

Primary sources: [FactorialFirstOwnerDefs.lean](https://drive.google.com/file/d/1N71I-vaws5671kz5Afm6869uYmlnOg3b/view?utm_source=chatgpt.com) · [FactorialFirstOwnerExistence.lean](https://drive.google.com/file/d/19kV0SMjhQRW7nqqglnWOvr58ecuyLh2L/view?utm_source=chatgpt.com)

## 4. Prime stages emerge from the owner procession

For a finite ceiling \\(N\\), define the first-owner layer:

\\[ \boxed{ A_d(N)= \\{m:2\le m\le N,\ \operatorname{FirstOwner}(m,d)\\} } \\]

Every integer belongs to the layer indexed by its least prime factor.

For example, within \\(2\le m\le30\\):

| Owner stage | Members of its first-owner layer                       |
| ----------- | ------------------------------------------------------ |
| 2           | 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30 |
| 3           | 3, 9, 15, 21, 27                                       |
| 5           | 5, 25                                                  |
| 7           | 7                                                      |
| 11          | 11                                                     |
| 13          | 13                                                     |
| 17          | 17                                                     |
| 19          | 19                                                     |
| 23          | 23                                                     |
| 29          | 29                                                     |

The populated stage labels are precisely the primes through 30.

### The nonempty-stage theorem

For every \\(d\le N\\), the kernel proves:

\\[ \boxed{ A_d(N)\ne\varnothing \iff d\text{ is prime} } \\]

A prime \\(p\\) supplies its own stage member because:

\\[ \boxed{\operatorname{FirstOwner}(p,p)} \\]

Thus prime generation can be expressed as:

\\[ \boxed{ \operatorname{Primes}(N)= \\{d\le N:A_d(N)\ne\varnothing\\} } \\]

### Exact owner partition

For every finite ceiling \\(N\ge2\\):

\\[ \boxed{ \\{2,\ldots,N\\} = \bigsqcup\_{d=2}^{N}A_d(N) } \\]

where the union is disjoint.

Consequently:

\\[ \boxed{ \sum\_{d=2}^{N}|A_d(N)|=N-1 } \\]

Distinct owner layers have empty intersection:

\\[ \boxed{ d\ne e\implies A_d(N)\cap A_e(N)=\varnothing } \\]

These are universal statements about every finite integer ceiling.

The associated Lean theorems are:

- `prime_self_isFirstOwner`
- `firstOwnerLayer_nonempty_iff_prime`
- `firstOwnerLayer_disjoint`

This establishes the exact relationship between prime-source discovery and composite-owner partitioning.

Source: [FactorialOwnerStageCharacterization.lean](https://drive.google.com/file/d/1e9Wh5deL-l09T2NIajAmchmLbG9315L5/view?utm_source=chatgpt.com)

## 5. Square-root ownership and the complete native generator

The square-root boundary is the key to the efficient form of first-owner generation.

For a composite integer \\(m\ge4\\), its least prime factor \\(p\\) satisfies:

\\[ \boxed{p^2\le m} \\]

Therefore:

\\[ \boxed{ p\le\lfloor\sqrt m\rfloor } \\]

The kernel proves this in:

- `firstOwner_sq_le_self`
- `firstOwner_le_sqrt`
- `exists_firstOwner_le_sqrt`

For a finite ceiling \\(N\\), every composite \\(m\le N\\) therefore has a first owner within the stage range:

\\[ 2\le d\le\lfloor\sqrt N\rfloor \\]

### Extraction versus survival

Define:

\\[ \operatorname{Extracted}(N)= \\{m\in[2,N]: \operatorname{owner}(m)\le\lfloor\sqrt N\rfloor\\} \\]

and:

\\[ \operatorname{Survivors}(N)= [2,N]\setminus\operatorname{Extracted}(N) \\]

The exact survivor characterization proved by the kernel is:

\\[ \boxed{ \operatorname{Survivors}(N)= \\{p:\lfloor\sqrt N\rfloor\<p\le N,\ p\text{ prime}\\} } \\]

The low owner-stage generators are:

\\[ \boxed{ \operatorname{LowGenerators}(N)= \\{d:2\le d\le\lfloor\sqrt N\rfloor,\ A_d(N)\ne\varnothing\\} } \\]

Consequently:

\\[ \boxed{ \operatorname{Primes}(N) = \operatorname{LowGenerators}(N) \sqcup \operatorname{Survivors}(N) } \\]

The union is disjoint.

### Example: generation through \\(N=30\\)

The square-root cutoff is:

\\[ \lfloor\sqrt{30}\rfloor=5 \\]

Active low generator stages

At or below 5

2

3

5

High surviving generators

Above 5 through 30

7

11

13

17

19

23

29

Complete derived prime set

\\[ \\{2,3,5,7,11,13,17,19,23,29\\} \\]

The source theorems are:

- `composite_ownedThroughSqrt`
- `mem_ownerSurvivorSet_iff_prime_high`
- `extracted_disjoint_survivors`
- `extracted_union_survivors`
- `derivedGenerators_eq_standardPrimeSet`

This is a complete finite sieve construction for every \\(N\\).

### Exact primorial generation

The kernel also proves that the product of all derived generators equals the ordinary primorial product:

\\[ \boxed{ \prod\_{p\le N}p = \left(\prod\_{d\in\operatorname{LowGenerators}(N)}d\right) \left(\prod\_{p\in\operatorname{Survivors}(N)}p\right) } \\]

This connects the native first-owner process directly to factorial/primorial anchors and modular period construction.

Proof status: universal Lean source theorems, valid for every natural ceiling \\(N\\).

Sources: [FactorialDerivedGenerators.lean](https://drive.google.com/file/d/1QJhP1RY_1i5WbolziJR1BO1E7mIxpyyK/view?utm_source=chatgpt.com) · [FactorialSurvivorPrimes.lean](https://drive.google.com/file/d/16WFrCJ3Avus27iwWJDK5vq50mKAn8S-L/view?utm_source=chatgpt.com)

## 6. Prime-source self-ownership versus proper composite ownership

There are two related kinds of first-owner event.

For a prime \\(p\\), the first-owner relation assigns:

\\[ \boxed{\operatorname{owner}(p)=p} \\]

This is its terminal prime self-zero.

For a composite \\(m\\), with \\(p=\operatorname{LPF}(m)\\):

\\[ \boxed{p\<m,\qquad p^2\le m} \\]

This is its proper composite-owner event.

The distinction is essential in the modular sieve.

For example:

| Number | Modular zero     | Owner event                   |
| ------ | ---------------- | ----------------------------- |
| 3      | \\(3\bmod3=0\\)  | Prime source at its own stage |
| 9      | \\(9\bmod3=0\\)  | Proper composite owner 3      |
| 15     | \\(15\bmod3=0\\) | Proper composite owner 3      |
| 25     | \\(25\bmod5=0\\) | Proper composite owner 5      |
| 35     | \\(35\bmod5=0\\) | Proper composite owner 5      |

### Prime-square activation theorem

For each prime \\(p\\):

\\[ \boxed{ p^2=\min\\{m:p\<m,\ \operatorname{LPF}(m)=p\\} } \\]

Its proof is immediate from the ordering of prime factors. A proper composite with first owner \\(p\\) has the form:

\\[ m=pq,\qquad q\ge p \\]

Therefore \\(m\ge p^2\\), with equality at \\(m=p^2\\).

This gives the familiar square-start rule of a prime sieve, now interpreted as the first activation of a proper owner fiber.

Scope: universal arithmetic for every prime \\(p\\). The kernel's square-root first-owner theorems provide the corresponding certified bound.

This distinction also explains why the generator retains low primes from their self-owned stages while the composite sieve assigns their later multiples to proper owner fibers.

## 7. Full modular zero support and detection support

Our construction operates on two associated modular domains.

For an integer \\(m\ge2\\), define the Full Modular Zero Support:

\\[ \boxed{ F(m)=\\{d:2\le d\le m,\ m\bmod d=0\\} } \\]

and the square-root Detection Zero Support:

\\[ \boxed{ D(m)=\\{d:2\le d\le\lfloor\sqrt m\rfloor,\ m\bmod d=0\\} } \\]

The full support retains all divisor positions, including composite moduli and the terminal modulus \\(m\\).

The detection support identifies the proper factor structure necessary for primality testing.

For every \\(m\ge2\\):

\\[ \boxed{ D(m)=\varnothing\iff m\text{ is prime} } \\]

For a composite, the first detection zero gives:

\\[ \boxed{ \min D(m)=\operatorname{LPF}(m) } \\]

### Example: \\(m=72\\)

\\[ 72=2^3\cdot3^2 \\]

Its detection support is:

\\[ D(72)=\\{2,3,4,6,8\\} \\]

Its full support is:

\\[ F(72)=\\{2,3,4,6,8,9,12,18,24,36,72\\} \\]

The least detection zero is 2, which is the first owner.

The remaining zero positions retain additional modular and exponent information.

The native coordinate interface is:

\\[ \operatorname{modularCoordinate}(m,d)= \left(\left\lfloor\frac md\right\rfloor,m\bmod d\right) \\]

The kernel proves:

\\[ \boxed{ (m\bmod d=0)\iff d\mid m } \\]

These identities establish the connection between the Full Modular Signature, first ownership, and the Procession of Squares.

The accompanying `squareYV4` construction selects the greatest divisor within the square-root detection region, with the value 1 available for prime integers.

Proof status: universal Lean source theorems for every integer \\(m\ge2\\).

Sources: [FactorialModularZeroSupport.lean](https://drive.google.com/file/d/1RweLZLqdRlfW7rXO68UTxJOqJ9MT3ao8/view?utm_source=chatgpt.com) · [FactorialUnitCoordinateBridge.lean](https://drive.google.com/file/d/1AOAnRvsESRttSgcBLpGTobjYgjZ789Hn/view?utm_source=chatgpt.com)

## 8. Exact populations of composite-owner layers

The first-owner partition supports exact counting formulas.

For a prime \\(p\\), let:

\\[ W\_{\<p}=\prod\_{\substack{q\<p\\\q\text{ prime}}}q \\]

An integer belongs to the first-owner layer of \\(p\\) precisely when it has the form:

\\[ m=pk \\]

with:

\\[ \boxed{\gcd(k,W\_{\<p})=1} \\]

Therefore:

\\[ \boxed{ A_p(N)= \left\\{ pk: 1\le k\le\left\lfloor\frac Np\right\rfloor,\ \gcd(k,W\_{\<p})=1 \right\\} } \\]

This is an exact bijection between first-owned integers and eligible cofactors.

### Universal finite counting formula

By inclusion–exclusion over the earlier prime sources:

\\[ \boxed{ |A_p(N)| = \sum\_{D\subseteq\mathcal P\_{\<p}} (-1)^{|D|} \left\lfloor \frac{N}{p\prod\_{q\in D}q} \right\rfloor } \\]

where \\(\mathcal P\_{\<p}\\) is the set of primes below \\(p\\), and the empty product equals 1.

The formula applies to every prime \\(p\\) and finite ceiling \\(N\\).

Some immediate examples:

\\[ \boxed{|A_2(N)|=\left\lfloor\frac N2\right\rfloor} \\]

\\[ \boxed{ |A_3(N)| = \left\lfloor\frac N3\right\rfloor- \left\lfloor\frac N6\right\rfloor } \\]

For stage 5:

\\[ \boxed{ \begin{aligned} |A_5(N)|={}& \left\lfloor\frac N5\right\rfloor -\left\lfloor\frac N{10}\right\rfloor\\\ &-\left\lfloor\frac N{15}\right\rfloor +\left\lfloor\frac N{30}\right\rfloor \end{aligned}} \\]

The K01-001 review derives the equivalent exact residue-prefix formula from the LPF plane and CRT-compatible cofactor residues. The displayed inclusion–exclusion expression is another universal arithmetic form of that same count.

### Composite population per owner

The proper composite-owner layer at prime \\(p\\) is:

\\[ A_p^{\mathrm{comp}}(N)= \\{m\in A_p(N):p\<m\\} \\]

For \\(p\le N\\):

\\[ \boxed{|A_p^{\mathrm{comp}}(N)|=|A_p(N)|-1} \\]

The one additional member of the complete layer is the prime self-source \\(p\\).

Therefore, for \\(N\ge2\\):

\\[ \boxed{ N-1 = \pi(N)+ \sum\_{\substack{p\le N\\\p\text{ prime}}} |A_p^{\mathrm{comp}}(N)| } \\]

This is an exact partition of all integers from 2 through \\(N\\) into prime sources and composite-owner populations.

### Density of a fixed first-owner plane

For a fixed prime \\(p\\), the progression of integers with first owner \\(p\\) is periodic modulo:

\\[ pW\_{\<p} \\]

The exact proportion of one complete period owned by \\(p\\) is:

\\[ \boxed{ \delta_p= \frac1p \prod\_{\substack{q\<p\\\q\text{ prime}}} \left(1-\frac1q\right) } \\]

This is also the natural density of that periodic owner plane.

The `UnitProgression.inverseDensity` function uses precisely this arithmetic weight over its selected prime-generator set.

For the first three prime stages:

| First owner | Exact density |
| ----------- | ------------- |
| 2           | \\(1/2\\)     |
| 3           | \\(1/6\\)     |
| 5           | \\(1/15\\)    |

The finite telescoping identity is:

\\[ \boxed{ \sum\_{p\le B}\delta_p = 1-\prod\_{p\le B}\left(1-\frac1p\right) } \\]

This is the algebraic connection between stage-by-stage ownership and the fraction surviving the incorporated prime sieve.

Status: the floor plane bound and recursive telescope theorem are in Lean source. The exact residue-prefix and inclusion–exclusion representations are universal arithmetic identities documented for native integration.

Source: [K01-001: Core Coordinates, First Owners and Primorial Extraction](https://drive.google.com/file/d/1ZytjLBPoAv_5MoS62LzSwV6v_NiSa_NK/view?utm_source=chatgpt.com)

## 9. Primorial first ownership and exact periodic conservation

Once the native generator supplies the primes through a selected cutoff \\(B\\), construct the primorial:

\\[ W=B\\#=\prod\_{p\le B}p \\]

Each integer residue \\(r\in[0,W)\\) is classified by its gcd with the primorial.

Define the structural survivor residues:

\\[ \boxed{ U_W=\\{r:0\le r\<W,\ \gcd(W,r)=1\\} } \\]

For every other residue, the kernel assigns a raw first-dividing-prime owner:

\\[ \boxed{ \operatorname{RawOwner}\_W(r) = \operatorname{LPF}(\gcd(W,r)) } \\]

This is a complete, deterministic partition of the raw modular period.

### Exact owner conservation

Let:

\\[ F\_{W,p}= \\{r:0\le r\<W,\ \operatorname{RawOwner}\_W(r)=p\\} \\]

Then:

\\[ \boxed{ |U_W|+\sum\_{p\mid W}|F\_{W,p}|=W } \\]

The kernel proves:

\\[ \boxed{|U_W|=\varphi(W)} \\]

Therefore:

\\[ \boxed{ \varphi(W)+\sum\_{p\mid W}|F\_{W,p}|=W } \\]

The Lean theorem is:

`owner_population_conservation`

from `TrackA_PrimorialOwnerPopulation_v0_7_0.lean`.

### Example: \\(W=30\\)

The 30-position primorial period

0

1

2

3

4

5

6

7

8

9

10

11

12

13

14

15

16

17

18

19

20

21

22

23

24

25

26

27

28

29

Survivors: 8

Owner 2: 15

Owner 3: 5

Owner 5: 2

\\[ \boxed{8+15+5+2=30} \\]

The structural survivors are residues 1, 7, 11, 13, 17, 19, 23 and 29. Raw ownership is determined by divisibility within the primorial.

For a primorial containing \\(p\\), the raw owner population has the exact size:

\\[ \boxed{ |F\_{W,p}|= \frac Wp \prod\_{\substack{q\<p\\\q\mid W}} \left(1-\frac1q\right) } \\]

This is the complete-period counterpart of the first-owner density formula.

### Block transport theorem

The kernel also proves:

\\[ \boxed{ \gcd(W,jW+r)=\gcd(W,r) } \\]

Hence:

\\[ \boxed{ \operatorname{RawOwner}\_W(jW+r) = \operatorname{RawOwner}\_W(r) } \\]

This is exact for every block index \\(j\\).

The lower-prime mask and raw owner label repeat with period \\(W\\). Physical classification then uses the actual endpoint, the prime self-source rule, and the higher-prime owner frontier.

Proof status: universal Lean source theorems for arbitrary block indices and primorial parameters.

Sources: [Primorial Owner Population](https://drive.google.com/file/d/1FAngUG6ZlU_14WNBncKovz4gkfsCxEBb/view?utm_source=chatgpt.com) · [Primorial Block Transfer](https://drive.google.com/file/d/14BrEzQiV6GExVC3ZFSkDtJyXBRjOm45j/view?utm_source=chatgpt.com)

## 10. Arithmetic generation of the next prime

The project also has a second native generation mechanism: the arithmetic pulse generator.

This mechanism advances from a complete known prime prefix to the next prime by applying modular divisibility pulses.

Let \\(p\ge3\\) be prime, and suppose the source list contains all primes through \\(p\\).

Consider candidates:

\\[ p+d,\qquad 1\le d\<p \\]

For each known prime \\(r\le p\\), define the divisibility pulse:

\\[ \boxed{ B_r(p,d)= \left\lfloor\frac{p+d}{r}\right\rfloor- \left\lfloor\frac{p+d-1}{r}\right\rfloor } \\]

The pulse equals 1 precisely when \\(r\mid(p+d)\\).

Define the candidate survivor:

\\[ \boxed{ S_p(d)= \prod\_{\substack{r\le p\\\r\text{ prime}}} (1-B_r(p,d)) } \\]

For every prime \\(p\ge3\\) and \\(1\le d\<p\\):

\\[ \boxed{ S_p(d)=1\iff p+d\text{ is prime} } \\]

The proof uses the square-root divisor theorem. Every composite candidate in the interval \\((p,2p)\\) has a prime factor below \\(p\\), so a source pulse detects it.

Bertrand's postulate guarantees a prime in this interval.

### The first-survivor selector

Define:

\\[ J_p(d)=S_p(d)\prod\_{j=1}^{d-1}(1-S_p(j)) \\]

Exactly one \\(d\\) is selected: the offset of the first prime after \\(p\\).

Therefore:

\\[ \boxed{ P(n+1)= p+\sum\_{d=1}^{p-1}dJ_p(d) } \\]

An equivalent recurrence is:

\\[ \boxed{ P(n+1)= p+1+ \sum\_{k=1}^{p-1} \prod\_{d=1}^{k}(1-S_p(d)) } \\]

For \\(p=7\\), the candidates are 8 through 13.

The first survivor is 11, so:

\\[ P(n+1)=7+4=11 \\]

### Proof and implementation scope

The pulse equivalence and successor recurrence are universal arithmetic derivations for every prime \\(p\ge3\\) with its complete preceding-prime list. The mathematical handoff provides the corresponding Lean objectives `pulse_survivor_iff_prime` and `pulse_nextPrime_eq`.

The native first-owner generator already has a source theorem establishing its equality with the complete finite prime set. The pulse recurrence supplies an additional sequential construction, with its concrete successor-prime Lean bridges specified in the wave-generator development plan.

### Prime-square activation in the pulse generator

When a new prime \\(q=P(n+1)\\) is introduced, its first proper composite ownership occurs at:

\\[ \boxed{q^2} \\]

The same source \\(q\\) then owns integers \\(qk\\) whose cofactors \\(k\\) have prime factors at least \\(q\\).

For \\(q=7\\):

\\[ 49=7^2,\qquad77=7\cdot11,\qquad91=7\cdot13 \\]

These are all first-owned by 7.

The prime-square threshold joins the pulse generator to the native LPF owner progression.

Source: [5UP Wave Segment Generator — Mathematical Handoff](https://drive.google.com/file/d/1426DtO9aUiOieh4l92d5_bJtptqdyt57/view?utm_source=chatgpt.com)

## 11. Exponent fibers: exact prime-source depth within each owner

First ownership selects one horizontal owner label. PrimeEX and the Exponent Fiber modules preserve the vertical power information.

For integer \\(m>0\\) and base \\(b\ge2\\), define:

\\[ \boxed{ \operatorname{Stack}(m,b)= \\{e\ge1:b^e\mid m\\} } \\]

This is the vertical exponent stack.

For each exponent \\(e\\), define its dual horizontal layer:

\\[ \boxed{ \operatorname{Layer}(m,e)= \\{b\ge2:b^e\mid m\\} } \\]

The kernel proves the incidence equivalence:

\\[ \boxed{ e\in\operatorname{Stack}(m,b) \iff b\in\operatorname{Layer}(m,e) } \\]

within their declared finite domains.

The stacks have the nesting rule:

\\[ \boxed{ b^{e+1}\mid m\implies b^e\mid m } \\]

The source theorem is:

`exponentStack_downward`

### Combining owner and exponent

The native Owner Exponent Fiber attaches to each integer:

\\[ \boxed{(m,\operatorname{owner}(m),b,e)} \\]

with \\(b^e\mid m\\).

This produces two exact directions of information:

- Horizontal: each integer has one first owner.
- Vertical: each integer may have several exponent incidences across distinct bases and powers.

The kernel proves disjointness of distinct horizontal owner fibers while preserving vertical exponent nesting.

It also constructs the canonical embedding:

\\[ \boxed{ m\mapsto(m,(\operatorname{owner}(m),1)) } \\]

For every owner stage \\(d\\):

\\[ \boxed{ |A_d(N)|\le |\operatorname{OwnerExponentFiber}(N,d)| } \\]

and:

\\[ \boxed{ \operatorname{OwnerExponentFiber}(N,d)\ne\varnothing \iff d\text{ is prime} } \\]

for \\(d\le N\\).

These are universal Lean source theorems.

Their value is that a composite such as:

\\[ 72=2^3 3^2 \\]

has one horizontal owner, 2, while its prime-exponent profile retains both sources and their exact depth contributions.

This structure is central to handling multiple raw strikes while counting each composite once.

## 12. Exact semiprime sources and GPF ownership

The native owner system has particularly strong consequences for semiprimes.

Let:

\\[ m=pq,\qquad p\le q \\]

where \\(p,q\\) are prime.

Then:

\\[ \boxed{ \operatorname{LPF}(m)=p,\qquad \operatorname{GPF}(m)=q } \\]

The semiprime has one ordered factor representation under \\(p\le q\\).

### Fixed GPF semiprime population

Let \\(p_n\\) be the \\(n\\)-th prime.

The semiprimes with greatest prime factor \\(p_n\\) are:

\\[ p_1p_n,\ p_2p_n,\ldots,p_np_n \\]

Therefore:

\\[ \boxed{ \\#\\{\text{semiprimes with GPF }p_n\\}=n } \\]

This includes the prime square \\(p_n^2\\).

The formula is universal for every prime index \\(n\\).

### Fixed LPF semiprime population under a ceiling

For prime \\(p\\) and ceiling \\(H\\), the semiprimes first-owned by \\(p\\) are exactly:

\\[ pq,\qquad q\text{ prime},\quad p\le q,\quad pq\le H \\]

Thus:

\\[ \boxed{ \\#\\{\text{semiprimes}\le H\text{ with LPF }p\\} = \max\left( 0,\\, \pi\left(\left\lfloor\frac Hp\right\rfloor\right) -\pi(p-1) \right) } \\]

This is another universal finite-count identity.

### Exact square/mixed partition

The Track F ES12C3 source develops the bounded semiprime carrier:

\\[ \mathcal S(H,B)= \\{ab\le H:a,b\text{ prime},\ B\<a\le b\\} \\]

It proves the exact decomposition:

\\[ \boxed{ \mathcal S(H,B)= \mathcal S\_{\mathrm{square}}(H,B) \sqcup \mathcal S\_{\mathrm{mixed}}(H,B) } \\]

The square branch contains \\(a^2\\).

The mixed branch contains \\(ab\\), with \\(a\<b\\).

Its exact population is:

\\[ \boxed{ |\mathcal S(H,B)| = |\mathcal Q(H,B)| + \sum\_{a\in\mathcal Q(H,B)} \\#\\{b\text{ prime}:a\<b,\ ab\le H\\} } \\]

where:

\\[ \mathcal Q(H,B)= \\{a\text{ prime}:B\<a\le\lfloor\sqrt H\rfloor\\} \\]

Proof status: exact bounded-family theorems in the ES12C3 Lean source, parameterized over every finite ceiling \\(H\\) and cutoff \\(B\\).

Source: [S08 — Owner Transfer, Overlap Credit and Semiprime Populations](https://drive.google.com/file/d/1l2eNWpbDP61sM__n945KO1b1zdTkxuf1/view?utm_source=chatgpt.com)

## 13. Exact LPF–GPF–exponent pattern counting

The newer V72 BC02R and BC17 sources refine the earlier semiprime formula into a complete prime-support/exponent enumeration.

Let:

\\[ \ell=\operatorname{LPF}(m),\qquad g=\operatorname{GPF}(m) \\]

with distinct prime boundaries \\(\ell\<g\\).

Let:

\\[ k=\omega_5(m) \\]

be the number of distinct prime contributors, and:

\\[ t=\Omega_5(m) \\]

be the total exponent depth.

Define the number of interior primes:

\\[ I(\ell,g)=\\#\\{p\text{ prime}:\ell\<p\<g\\} \\]

The exact number of integers with these parameters is:

\\[ \boxed{ \binom{I(\ell,g)}{k-2} \binom{t-1}{k-1} } \\]

for prime \\(\ell\<g\\) and \\(2\le k\le t\\).

The first binomial chooses the interior prime sources. The second chooses a positive exponent composition totaling \\(t\\).

### Refined exponent-pattern count

Let \\(P\\) be a multiset of \\(k\\) positive exponent values summing to \\(t\\).

Then BC17 proves:

\\[ \boxed{ \\#\operatorname{JointPatternRows} = \binom{I(\ell,g)}{k-2} \frac{k!}{\prod_e m_e!} } \\]

where \\(m_e\\) is the multiplicity of exponent \\(e\\) in the chosen pattern.

For example, choose:

\\[ \ell=3,\quad g=11,\quad k=3,\quad t=5 \\]

The interior primes are 5 and 7, so there are two support choices.

The exponent pattern \\(\\{1,1,3\\}\\) has three distinct assignments across the chosen three primes.

Hence:

\\[ \boxed{ 2\cdot3=6 } \\]

exact integers possess this fixed LPF, GPF, distinct-support count, total depth and exponent multiset.

The source also supplies an exact physical-population upper bound when the actual placement map is injective into the joint-pattern carrier.

Proof status: universal parameterized Lean source theorems in `TrackBC_V72BC02RNativeOwnerPatternCounts.lean` and `TrackBC_V72BC17JointOwnerPatternCounts.lean`, present in the current V5 snapshot.

This is a substantive refinement: we can count arithmetic species by actual LPF/GPF source labels and exact exponent patterns before applying the physical Goldbach interval restrictions.

## 14. Modular rules for reflected prime-source and composite-owner pairs

For an even target:

\\[ E=2M,\qquad M\ge3 \\]

the physical odd-endpoint radius set is:

\\[ \mathcal R_M= \\{R:0\le R\le M-3,\ R\not\equiv M\pmod2\\} \\]

with:

\\[ L=M-R,\qquad U=M+R \\]

We choose the lower endpoint as the canonical source.

### Paired modular strike rule

For any prime \\(q\\):

\\[ \boxed{ q\mid L\iff R\equiv M\pmod q } \\]

\\[ \boxed{ q\mid U\iff R\equiv-M\pmod q } \\]

The two residue classes coincide precisely when \\(q\mid2M\\).

At prime-power depth \\(j\\):

\\[ \boxed{ q^j\mid L\iff R\equiv M\pmod{q^j} } \\]

\\[ \boxed{ q^j\mid U\iff R\equiv-M\pmod{q^j} } \\]

Their collision threshold is:

\\[ \boxed{q^j\mid E} \\]

PrimeEX determines this threshold through \\(v_q(E)\\).

### Proper composite-owner rule

A prime \\(q\\) is a proper composite obstruction to endpoint \\(x\\) when:

\\[ \boxed{q\mid x,\qquad q\<x} \\]

For a prime first owner of a composite endpoint, the stronger square-root relationship is:

\\[ \boxed{q^2\le x} \\]

The latter gives the exact active LPF-owner frontier.

Prime endpoint self-zeros remain available as valid prime sources.

### CRT safe-source count

For a finite primorial \\(W\\), define:

\\[ \nu_q(E)= \begin{cases} 1,&q\mid E,\\\ 2,&q\text{ divides a distinct pair of forbidden phases}. \end{cases} \\]

Equivalently, the second branch occurs when \\(q\\) is a prime factor of \\(W\\) coprime to \\(E\\).

The exact number of paired-safe residue classes through one complete period is:

\\[ \boxed{ \\#\operatorname{Safe}\_W(E) = \prod\_{q\mid W}(q-\nu_q(E)) } \\]

This is the finite CRT product, proved in the source `CRTFiniteProductCount.lean`.

For example, \\(E=100,\ W=30\\):

\\[ \boxed{ \\#\operatorname{Safe}\_{30}(100)=4 } \\]

with lower-coordinate residues:

\\[ \\{11,17,23,29\\} \\]

The physical source interval can then be clipped exactly by integer floor formulas.

### The prime-source target-divisor theorem

For primes \\(p,q,r\\), the recent source `TrackBC_PrimeSourceTargetSupport.lean` proves:

\\[ \boxed{ p\mid(p+qr) \iff p=q\ \lor\ p=r } \\]

This gives a precise target-divisibility restriction for a lower prime source \\(p\\) whose upper complement is a semiprime \\(qr\\).

It preserves the prime-source equality alternatives in the resonant case.

## 15. Prime ownership under WaveSet translation and Flicker

Once a primorial mask is established, its lower-prime raw owner phases repeat exactly across full periods.

Let:

\\[ A=N!,\qquad W=N\\#,\qquad A=\Gamma W \\]

A physical wave coordinate may be expressed as:

\\[ X=jA+a+tW \\]

where \\(a\\) is a reduced residue modulo \\(W\\).

For a higher prime \\(q>N\\), its strike phase satisfies:

\\[ \boxed{ t\equiv-j\Gamma-aW^{-1}\pmod q } \\]

This is the exact Wave/Flicker phase law.

For fixed relative slot \\(r\\):

\\[ \boxed{ j\equiv-rA^{-1}\pmod q } \\]

The raw higher-prime zero returns every \\(q\\) WaveSets.

PrimeEX then determines the depth of the realized higher-prime contribution and its species.

### Raw owner phase and species can be followed together

For example, consider:

\\[ 343=7^3 \\]

and:

\\[ 1183=7\cdot13^2 \\]

Both are first-owned by 7.

Their labelled exponent profiles are:

\\[ \mathcal E(343)=\\{(7,3)\\} \\]

\\[ \mathcal E(1183)=\\{(7,1),(13,2)\\} \\]

At factorial anchor \\(A=120\\), the two numbers occupy the same relative position modulo 120 after seven additional 120-length segments:

\\[ 343=2(120)+103 \\]

\\[ 1183=9(120)+103 \\]

The owner remains 7, while the realized Exact Species changes.

This illustrates the combined role of first-owner phase and PrimeEX depth in the full Wave Segment Generator.

### Exact next-prime wave expansion

When the primorial expands:

\\[ W\longrightarrow qW \\]

the reduced-residue polynomial satisfies:

\\[ \boxed{ \mathcal P\_{qW}(z) = \mathcal P_W(z) \sum\_{j=0}^{q-1}z^{jW} -\mathcal P_W(z^q) } \\]

Each old permitted residue has \\(q\\) translated copies; exactly one copy is struck by the newly incorporated prime.

For a paired two-endpoint pattern with distinct \\(q\\)-phases:

\\[ \boxed{\text{Survivor copies}=q-2} \\]

The general mirrored phase form is:

\\[ \boxed{\text{Survivor copies}=q-\nu_q(E)} \\]

These are exact finite modular transition counts over the complete new-prime orbit.

The polynomial recurrence, concrete successor-prime bridge, signed weighting and fully marked wave-species function are recorded as a staged integration sequence in the wave-generator handoff.

## 16. First-owner overlap accounting and the cubic frontier

When a composite integer has several prime factors, it may belong to several raw divisibility incidence sets. First ownership provides a disjoint allocation.

For a finite physical carrier \\(S\\), let:

\\[ Z_q=\\{x\in S:q\mid x,\ q\<x\\} \\]

The raw divisor-incidence total is:

\\[ \sum_q|Z_q| \\]

The distinct composite population is:

\\[ \left|\bigcup_qZ_q\right| \\]

The first-owner partition expresses that same distinct population as:

\\[ \boxed{ \left|\bigcup_q Z_q\right| = \sum_q \\#\\{x\in S:\operatorname{LPF}(x)=q\\} } \\]

when the owner alphabet reaches the square-root frontier for the chosen carrier.

### Cubic cutoff and two-factor structure

Suppose every prime factor of a positive integer \\(x\\) exceeds a cutoff \\(B\\), and:

\\[ x<(B+1)^3 \\]

Then:

\\[ \boxed{\Omega_5(x)\le2} \\]

Thus the admissible multiplicative species are a prime, a prime square, or a mixed semiprime.

For an all-composite subcarrier, the retained forms are:

\\[ q^2\qquad\text{or}\qquad qr,\quad q\<r \\]

with the smaller prime \\(q\\) providing LPF ownership.

This is the mathematical foundation of the kernel's cubic source/cofactor reduction.

### Exact second-order overlap

Within a carrier where each member has at most two distinct active tail-prime divisors, inclusion–exclusion gives:

\\[ \boxed{ \left|\bigcup_q Z_q\right| = \sum_q|Z_q| - \sum\_{q\<r}|Z_q\cap Z_r| } \\]

The V72 BC16 source contains `triple_free_union_pair_balance` and associated native second-order balance theorems.

This gives the precise overlap correction under the stated tail-factor bound.

The first-owner formulation and second-order incidence formulation provide two exact ways of accounting for the same distinct physical composite population.

## 17. The latest native prime-source/cofactor reduction

The V72 BC15 and BC16 sources connect the preceding owner machinery directly to Goldbach countercase analysis.

Fix \\(M\ge3\\) and a cubic cutoff \\(z\\) satisfying the native frontier condition.

Define:

\\[ S(M,z)= \\{R\in Q^\*(M,z):M-R\text{ is prime}\\} \\]

This is the shield-aligned prime-lower source carrier.

Let:

\\[ B(M,z)= \\{R\in S(M,z):M+R\text{ is composite}\\} \\]

be the corresponding source-obstruction carrier.

### Unique upper-composite cofactor source

Under the cubic frontier, each upper composite in this carrier has the form:

\\[ U=qk,\qquad q\le k \\]

with \\(q,k\\) prime and \\(q>z\\).

The physical source is:

\\[ \boxed{L=2M-qk} \\]

and its radius is:

\\[ \boxed{R=qk-M} \\]

The kernel proves that this cofactor-to-radius map is injective on the native slot domain.

It also partitions the cofactors into:

\\[ \operatorname{SquareCofactors}\_q=\\{k:q=k\\} \\]

and:

\\[ \operatorname{MixedCofactors}\_q=\\{k:q\<k\\} \\]

For every owner \\(q\\):

\\[ \boxed{ |\operatorname{SquareCofactors}\_q|\le1 } \\]

### Resonant source condition

If:

\\[ q\mid2M \\]

and the lower endpoint is prime, the source compatibility rule gives:

\\[ \boxed{q+qk=2M} \\]

The source therefore equals \\(q\\).

The BC15 source proves that each such resonant cofactor slot has at most one eligible cofactor.

### Exact Goldbach source balance

The central BC15 theorem is:

`witness_square_mixed_balance`

It proves:

\\[ \boxed{ \begin{aligned} |\operatorname{GoldbachSet}(M)| + \sum\_{q=z+1}^{2M}\bigl( &|\operatorname{SquareCofactors}\_{M,z,q}|\\\ +&|\operatorname{MixedCofactors}\_{M,z,q}| \bigr) = |S(M,z)| \end{aligned} } \\]

for \\(M\ge3\\) and the stated cubic frontier.

This is an exact universal Lean source theorem, quantified over arbitrary \\(M\\) and admissible cutoffs.

It classifies every prime-lower source as either a Goldbach witness or an upper-composite obstruction in the selected native carrier.

### Countercase saturation characterization

The same source establishes the exact equivalence:

\\[ \boxed{ M\text{ belongs to the midpoint countercase set} \iff \text{square/mixed cofactor mass}=|S(M,z)| } \\]

The canonical cutoff specialization is:

`canonical_countercase_iff_square_mixed_saturation`

This is an exact characterization for every \\(M\ge3\\).

The V72 BC16 source then transports this balance into the full native demand, owner reserve, corrected credit and frame-invariant calculations.

A particularly useful conditional result is:

\\[ \boxed{ \text{cofactor mass}+1\le|S(M,z)| \implies \text{a Goldbach witness exists at }M } \\]

The same source develops the all-target receiving theorem under a pointwise source-nonsaturation hypothesis on the remaining midpoint family.

This identifies the principal quantitative proof target in native first-owner language.

Sources: [V72 BC15 Prime Source Cofactor Reduction](https://drive.google.com/file/d/1Y82AKBHYbgh4ALKf4aDjjHufI3fdPqwU/view?utm_source=chatgpt.com) · [V72 BC16 Exact Source Carrier Exchange](https://drive.google.com/file/d/1r8HewGHFG7EIojeHfbbYIen5x08glkxy/view?utm_source=chatgpt.com)

## 18. Exact proof status and numerical bounds

Here is the consolidated evidence status for the native prime-generation and owner architecture.

| Result                                              | Mathematical domain                                                             | Evidence                                                        |
| --------------------------------------------------- | ------------------------------------------------------------------------------- | --------------------------------------------------------------- |
| Unit cofactor-one characterization of primes        | Every \\(m\ge2\\)                                                               | Universal Lean source theorem                                   |
| First-owner existence and uniqueness                | Every \\(m\ge2\\)                                                               | Universal Lean source theorems                                  |
| First-owner primality                               | Every realized owner                                                            | Universal Lean source theorem                                   |
| Prime self-ownership                                | Every prime                                                                     | Universal Lean source theorem                                   |
| Active first-owner stages characterize primes       | Every \\(d\le N\\)                                                              | Universal Lean source theorem                                   |
| Square-root bound for composite owners              | Every composite \\(m\ge4\\)                                                     | Universal Lean source theorem                                   |
| Exact high-survivor characterization                | Every finite ceiling \\(N\\)                                                    | Universal Lean source theorem                                   |
| Native derived generators equal complete prime set  | Every finite ceiling \\(N\\)                                                    | Universal Lean source theorem                                   |
| Low/high primorial product factorization            | Every finite ceiling \\(N\\)                                                    | Universal Lean source theorem                                   |
| Owner-layer inclusion–exclusion count               | Every prime owner and finite ceiling                                            | Universal arithmetic identity                                   |
| Complete-period raw owner conservation              | Every selected primorial                                                        | Universal Lean source theorem                                   |
| Primorial block gcd/owner transport                 | Every block index                                                               | Universal Lean source theorem                                   |
| Exponent-fiber nesting and owner disjointness       | Every admissible bounded fiber                                                  | Universal Lean source theorem                                   |
| Fixed LPF/GPF/count/depth population formula        | Every admissible \\(\ell,g,k,t\\)                                               | Universal Lean source theorem                                   |
| Fixed exponent-pattern source formula               | Every admissible exponent multiset                                              | Universal Lean source theorem                                   |
| Arithmetic next-prime pulse recurrence              | Every prime \\(p\ge3\\), complete source prefix                                 | Universal arithmetic derivation; concrete Lean bridge specified |
| Prime-square activation                             | Every prime                                                                     | Universal arithmetic theorem                                    |
| Exact paired CRT survivor product                   | Every finite primorial and even target                                          | Universal Lean source theorem                                   |
| Square/mixed semiprime carrier counts               | Every admissible finite ceiling/cutoff                                          | Universal Lean source theorems                                  |
| Cubic tail-factor cutoff                            | Every integer satisfying its hypotheses                                         | Universal arithmetic bound and kernel bridge                    |
| Prime-lower cofactor-to-radius injection            | Native physical slot domain                                                     | Universal Lean source theorem                                   |
| Goldbach witness + square/mixed obstruction balance | Every \\(M\ge3\\) and admissible cubic cutoff                                   | Universal Lean source theorem                                   |
| Countercase saturation equivalence                  | Every \\(M\ge3\\), canonical cutoff                                             | Universal Lean source theorem                                   |
| All-target Goldbach receiving theorem               | All even targets, under the displayed universal source-nonsaturation hypothesis | Conditional Lean source theorem                                 |

### Independent finite research verification

The reviewed research includes the following bounded audits.

- The October 23 S05 factorial/primorial/CRT review reports 394,747 passing arithmetic assertions.
- The October 23 S08 owner/overlap/semiprime review reports 29,685 passing assertions, including midpoint checks for \\(M=3,\ldots,500\\).
- The October 24 ExactSignature audit reports 100,000 unique integer signatures over integers 1 through 100,000, with zero reported verification errors.

These are finite computational certifications. The universal theorems listed above have their separate quantified mathematical domains and supplied Lean source proofs.

### Current source provenance

For this response, I directly inspected the current V5 first-owner and generator sources, plus the V72 BC15–BC17 native owner/cofactor sources.

The older K01, S01, S05 and S08 checkpoints supply the detailed source-audit records, bounded validations and theorem provenance. A current host acceptance receipt would be the corresponding compilation-level verification for the V5 snapshot.

## 19. How these results fit together

The complete structure can be summarized as follows.

All-integer modular procession

Every integer · Every selected modulus · Exact quotient/remainder

Unique first-owner relation

First zero · Least prime factor · Disjoint owner layers

Prime-source generation

Active stages + square-root survivors + pulse successor

Composite-owner structure

LPF/GPF · Semiprimes · Exponent fibers · Exact Species

Factorial / Primorial / CRT / Wave and Flicker

Exact phase and owner transport

MUR / OMC / Goldbach source-owner ledger

Reflected endpoints · Proper owner strikes · Cofactor populations · Survivor reserve

The most important distinction is between the prime-source alphabet and the composite-owner population.

The prime generator determines which prime labels exist within every chosen ceiling. First ownership assigns each composite to one of those labels. PrimeEX records all contributing primes and their exact powers. The modular wave system records where those structures occur. The mirrored MUR/OMC system determines how the source and owner structures interact in a fixed even-target frame.

The source-level universal theorems now provide:

\\[ \boxed{ \begin{gathered} \text{Exact native prime generation}\\\ +\ \text{Unique composite ownership}\\\ +\ \text{Exact source/exponent classification}\\\ +\ \text{Exact modular and physical counting} \end{gathered} } \\]

The corresponding universal Goldbach closure target is the positive source-survivor inequality:

\\[ \boxed{ \forall M\ge3,\qquad \operatorname{CofactorMass}(M,z_M)+1 \le |\operatorname{SourceRows}(M,z_M)| } \\]

for the canonical cubic cutoff \\(z_M\\), or an equivalent strict reserve in the full native envelope.

That is the exact point where native prime generation, first ownership, prime-source identities and composite-owner accounting converge into the final Goldbach proof program.
