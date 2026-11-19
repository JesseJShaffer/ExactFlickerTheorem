# **MUR — Comprehensive Mathematical and Kernel Review**

5UP-MUR-Space · October 28, 2026

## **1. What MUR is**

**MUR is the mass-summation, reflection, and comparison methodology operating over the shared number-line coordinate system of 5UP Space.**

Its central purpose is to represent integer populations through multiple mathematical processions, align those representations through their common cardinal coordinate \\(X=N\\), and calculate exact relationships among the resulting sets.

The research uses the name *Modular Unit Reflection* for the reflected prime-pair construction. Historical documents also use *Mirror-Union Reduction*. The project's later conceptual clarification establishes a particularly important distinction:

- **5UP** supplies the coordinate geometry and arithmetic representations of integers.
- **Union sets** bind different processions through their shared \\(X\\)-coordinate.
- **MUR** performs mass summation and comparison across those aligned sets.
- **Reflection** maps integer positions into complementary positions around an anchor or midpoint.
- **Modular processions** provide residue classes, quotient structure, periodicity, and arithmetic constraints.
- **Prime and composite ownership** organize the resulting populations into exact, countable categories.

MUR can therefore be applied to Goldbach partitions, prime gaps, semiprime populations, modular residues, prime-power activation, and other additive or multiplicative relationships.

The Goldbach application is especially direct:

\\[ \boxed{2M=(M-r)+(M+r)} \\]

A radius \\(r\\) identifies two reflected integers. The MUR calculation examines the simultaneous prime states of these integers and sums the surviving paired positions.

For a finite domain of candidate radii \\(\mathcal R(M)\\), the exact prime-pair count is

\\[ \boxed{ G(M)=\sum\_{r\in\mathcal R(M)} \mathbf1\_{\mathbb P}(M-r) \mathbf1\_{\mathbb P}(M+r) } \\]

where \\(\mathbf1\_{\mathbb P}(n)\\) is 1 precisely when \\(n\\) is prime.

This is an **exact arithmetic identity for every natural-number midpoint&#x20;**\\(M\\), with the radius domain chosen to count each intended pair once. It gives MUR a rigorous and universal arithmetic foundation.

## **2. Initial kernel findings**

The latest uploaded integrated kernel is `FiberSpace-Oct27_ES-RH-V5`. Its October 27–28 integration records identify the ES/RH bridge, native Goldbach interfaces, Track A, Track BC, and the experimental mathematical research as parts of the combined system.

The integration handoff records 117 installed compiled modules from the ESRH component and a transitive axiom audit reporting `sorryAx = 0`. The reported foundations are Lean's ordinary logical axioms, including `propext`, `choice`, and `Quot.sound`.

The mathematical review will distinguish the scopes of these formal results:

| Scope                         | Meaning                                                                     |
| ----------------------------- | --------------------------------------------------------------------------- |
| Universal arithmetic identity | Valid for every integer in its stated mathematical domain                   |
| Kernel-verified theorem       | Accepted Lean statement with its precise hypotheses                         |
| Certified finite result       | Exact computation or certificate within a specified range                   |
| Conditional universal theorem | Valid for every integer satisfying its stated conditions                    |
| Research construction         | Defined mathematical extension with a proposed proof or measurement program |

This distinction allows us to describe every achievement affirmatively while preserving its actual mathematical scope.

### **V5 build-state distinction**

The current V5 build logs add an important version-specific detail. The BC proof-completion build reaches **9,600 of 9,602 jobs** and records a type-mismatch in `TrackBC_V72RemainingMidpointPortfolioSupplier.lean`. The integrated ESRH build records additional elaboration goals in `TrackBC_V77UnconditionalCubicCofactorAndStrideBounds.lean`.

The accepted theorem chain and the newer V72/V77 completion targets therefore have distinct verification states. The V77 diagnostic also records `sorryAx` dependencies in affected declarations. I will preserve these distinctions when describing the exact universal theorem inventory.

## **3. The zero-fiber and owner-partition foundation**

The V5 kernel contains a substantial native MUR development under `TrackB/Zero_Fiber`. Its principal modules include `MURZeroFiberPhysicalSets`, `MURZeroFiberOwnerPartition`, `MURZeroFiberAnchorPhase`, `MURZeroFiberExactBonferroni`, and `MURZeroFiberOverlapCredit`.

These establish a particularly clear interpretation of MUR.

For an even target \\(E=2M\\), take a lower-prime source \\(p\le M\\) and form its reflected complement:

\\[ c=2M-p. \\]

For each active prime generator \\(q\\), the modular zero condition is

\\[ c\bmod q=0. \\]

Equivalently,

\\[ \boxed{p\equiv 2M\pmod q.} \\]

This is the **zero fiber** associated with generator \\(q\\). It identifies actual source positions whose reflected complements are divisible by \\(q\\).

The project then distinguishes three finite populations: lower-prime sources, blocked complements, and surviving prime complements. The exact partition is

\\[ \boxed{ |\text{lowerPrimeCandidates}(M)| = |\text{goldbachSet}(M)| + |\text{zeroFiberBlocked}(M)| } \\]

with the relevant source and endpoint conventions encoded in the Lean definitions.

The module `MURZeroFiberOwnerPartition` assigns every blocked complement to its unique least-prime-factor owner. This yields a pairwise-disjoint decomposition:

\\[ \text{zeroFiberBlocked}(M) = \bigsqcup_q\text{ownerZeroFiber}(M,q). \\]

Therefore the mass-summation equation becomes

\\[ \boxed{ G(M)= |\text{lowerPrimeCandidates}(M)| - \sum_q|\text{ownerZeroFiber}(M,q)|. } \\]

This is an exact first-owner accounting identity, applicable for every midpoint in the modules' stated domain.

The inspected source also contains:

| Native theorem                                         | Exact mathematical role                                                |
| ------------------------------------------------------ | ---------------------------------------------------------------------- |
| `zeroFiberSurvivors_eq_goldbachSet`                    | Identifies zero-fiber survivors with the native Goldbach set           |
| `blocked_existsUnique_active_owner`                    | Assigns each blocked source a unique active prime owner                |
| `ownerZeroFiber_pairwiseDisjoint`                      | Establishes disjoint ownership                                         |
| `lowerPrime_card_eq_goldbach_add_blocked`              | Proves the population conservation equation                            |
| `goldbachSet_eq_empty_iff_zeroFiber_cover`             | Characterizes the countercase through complete zero-fiber coverage     |
| `goldbach_nonempty_iff_zeroFiber_not_cover`            | Characterizes a surviving Goldbach witness through incomplete coverage |
| `goldbach_empty_iff_canonicalAnchor_every_source_hits` | Transfers the countercase condition into anchored modular coordinates  |

These are universal finite-set and arithmetic statements. Their significance is that MUR has an exact way to represent both a Goldbach witness and a complete obstruction, using the same integer coordinates and counting convention.

The associated overlap modules add exact multiplicity, inclusion–exclusion, and overlap-credit identities, with theorem-specific multiplicity and cutoff hypotheses.

## **4. Core modular rules of MUR**

The following rules are universal arithmetic identities. Their validity extends across the natural numbers under the stated conditions.

### **A. Quotient and residual reconstruction**

For any integer \\(n\ge0\\) and modulus \\(q\ge1\\),

\\[ \boxed{n=q\left\lfloor\frac nq\right\rfloor+(n\bmod q)} \\]

The modular procession introduces an important geometric distinction: its residual coordinate includes zero, whereas the positive factor-coordinate processions begin at one.

The zero condition is exact:

\\[ n\bmod q=0\iff q\mid n. \\]

This is the mathematical basis of the modular zero spine, zero fibers, CRT strike classes, and arbitrary-anchor phase reconstruction.

### **B. Mirrored residue reciprocity**

For \\(E=2M\\), \\(L=M-r\\), and \\(U=M+r\\),

\\[ \boxed{ L\bmod q=(M-r)\bmod q,\qquad U\bmod q=(M+r)\bmod q } \\]

The endpoint remainders conserve their sum:

\\[ (L\bmod q+U\bmod q)\bmod q=2M\bmod q. \\]

Their quotient values satisfy the exact carry identity

\\[ Q_E=Q_L+Q_U+ \left\lfloor\frac{R_L+R_U}{q}\right\rfloor. \\]

The carry belongs to \\(\\{0,1\\}\\). This relationship is central to the reciprocal quotient research in GBResearch and ESRH.

### **C. Paired prime-strike rules**

For an odd prime generator \\(q\\), the two reflected divisibility constraints are

\\[ q\mid(M-r)\iff r\equiv M\pmod q \\]

and

\\[ q\mid(M+r)\iff r\equiv-M\pmod q. \\]

The two strike classes merge exactly when \\(q\mid M\\).

Consequently, one complete period has:

| Midpoint condition | Forbidden residue classes | Raw admissible classes |
| ------------------ | ------------------------- | ---------------------- |
| \\(q\mid M\\)      | 1                         | \\(q-1\\)              |
| \\(q\nmid M\\)     | 2                         | \\(q-2\\)              |

These are exact counts for every odd prime \\(q\\). The native proper-strike model additionally preserves the prime-self case \\(n=q\\).

### **D. CRT composition**

For a finite prime generator alphabet \\(\mathcal P\\), let

\\[ W=\prod\_{q\in\mathcal P}q. \\]

The number of paired raw-admissible residue classes over one complete period is exactly

\\[ \boxed{ A_W(E)= \prod\_{q\in\mathcal P} \left(q-\nu_q(E)\right) } \\]

where \\(\nu_q(E)=1\\) when \\(q\mid E\\), and \\(2\\) otherwise.

For a physically clipped window, exact counting includes the number of complete periods plus the remaining partial-period occupancy.

The October 25 MathReviewQuestions work provides the shifted-origin formula and prime-self rescue construction:

\\[ \boxed{|A\_{E,z}|=|R\_{E,z}|+|X\_{E,z}|.} \\]

At the complete square-root screening horizon,

\\[ z=\left\lfloor\sqrt{E-3}\right\rfloor, \\]

the count equals the exact Goldbach representation cardinality for every even \\(E\ge6\\).

Source: [MathReviewQuestions — Exact Wave, CRT phase and rescue](https://drive.google.com/file/d/1DklztqzLKJ_PrPSr8Q_szYVD5R-mhSO2/view?utm_source=chatgpt.com).

## **5. The modular processions and proposed extensions**

MUR can use different processions together because each references the same integer \\(X=N\\).

| Procession or modular layer            | Main information                                   | Status                                           |
| -------------------------------------- | -------------------------------------------------- | ------------------------------------------------ |
| Unit Procession                        | LPF and complementary cofactor                     | Universal arithmetic; native Lean                |
| Inverse Procession                     | LPF-first prime-rough factorization                | Universal arithmetic; native Lean                |
| Procession of Squares                  | Divisor geometry and square frontiers              | Universal arithmetic; native Lean                |
| Greatest Unit / GPF                    | Greatest-prime owner and smooth-number populations | Native and computational                         |
| Full Modular Signature                 | Quotient and remainder over a modulus family       | Defined and investigated                         |
| Prime Modular Signature                | Prime-modulus phases and zero positions            | Native CRT research                              |
| PrimeEX                                | Prime source identity and exponent depth           | Native formalization                             |
| Modulo 6, 30, 210, 2310                | Prime-wheel residue classes                        | Exact CRT and finite analyses                    |
| Modulo 24, 240, 420                    | Refined parity, source-phase and benchmark classes | Selected kernel and experimental implementations |
| Zero-Fiber MUR                         | Reflected composite obstruction classes            | Native V5 theorem chain                          |
| OMC                                    | Complementary composite procession                 | Research and native interfaces                   |
| Wave / Shear / Flicker                 | Periodic survival and population transport         | Exact finite-set laws                            |
| Parabola / Secant                      | Product and radius geometry                        | Universal arithmetic identities                  |
| Fibonacci / Cassini / Lucas            | Recurrence and phase relationships                 | Experimental Lean modules                        |
| Quadratic residues / Legendre / Jacobi | Quadratic phase and character information          | Proposed additional procession interfaces        |
| Catalan character weights              | Signed modular-four population sums                | Exact arithmetic and analytic certificates       |

### **Arbitrary anchoring**

A particularly useful universal result is that MUR can employ any known integer anchor \\(A\\).

For a selected modulus \\(q\\),

\\[ A=qQ+R \\]

gives an exact phase, and a displacement \\(t\\) yields

\\[ (A+t)\bmod q=(R+t)\bmod q. \\]

Factorials and primorials are therefore convenient specialized anchors. Arbitrary integers with known quotient and remainder data are equally legitimate starting points.

The native `MURZeroFiberAnchorPhase` module implements this principle with `anchorQR_reconstruct`, `anchorPhase_zero_block`, `anchorPoint_survives_iff_prime_complement`, and the canonical-anchor Goldbach equivalence.

## **6. Additional arithmetic proven across unbounded domains**

Beyond the modular rules, the project has exact identities for geometry, prime ownership, exponent species, and signed transport.

| Mathematical result                                                                            | Precise domain                                |
| ---------------------------------------------------------------------------------------------- | --------------------------------------------- |
| \\(n=\operatorname{lpf}(n)\cdot(n/\operatorname{lpf}(n))\\)                                    | All \\(n\ge2\\)                               |
| Composite \\(n=p c\\), with \\(p=\operatorname{lpf}(n)\\), has \\(c\ge p\\) and \\(n\ge p^2\\) | All composite \\(n\\)                         |
| Unique LPF, GPF and prime-exponent reconstruction                                              | All positive integers                         |
| \\(L+U=2M\\), \\(LU=M^2-r^2\\)                                                                 | Every valid reflected endpoint pair           |
| \\(\Omega(LU)=\Omega(L)+\Omega(U)\\)                                                           | All positive endpoints                        |
| \\(\Omega(LU)=2\\) iff both endpoints are prime                                                | \\(L,U\ge2\\)                                 |
| Physical product/radius injection                                                              | All \\(M\ge3\\)                               |
| Exact first-owner disjoint partition                                                           | All midpoints in the native zero-fiber domain |
| Prime-pair cardinality equals survivor cardinality                                             | All \\(M\ge3\\)                               |
| Goldbach countercase iff complete source obstruction coverage                                  | All \\(M\ge3\\)                               |
| Exact finite Wave transport and signed population conservation                                 | Every lawful finite carrier and shift         |
| Prime-power activation and valuation identities                                                | Their stated prime/exponent domains           |
| Exact-gap telescope                                                                            | Every finite ordered integer population       |
| Catalan beta-series and Euler product                                                          | Their stated convergence domain               |

A further archived formal result is `localCorrectionProduct_ge_131_div_100`, establishing

\\[ \frac{131}{100}\le\operatorname{localCorrectionProduct}(k) \qquad(k\ge2). \\]

Its supplied proof uses the certified prime prefix through 127, a bounded tail product, and finite-product monotonicity. This is an all-\\(k\\) correction-product inequality in its original source formulation.

### **Exact Species**

The Catalan and Track F source classifications add an important universal factorization:

\\[ \boxed{N=RS^2C^3} \\]

obtained from the canonical exponent identity \\(e=a(e)+2b(e)+3c(e)\\) for each prime source.

The five local present-prime states are P, SQ_A, SQ_B, C_A, and SQ_C. They preserve prime-source labels through the complete exponent record. Their square/cube incidences and LPF–GPF assignments provide additional MUR mass-summation groupings.

See [CatalanConstant — Exact Species canonical crosswalk](https://drive.google.com/file/d/1m7EazDfJqzckLiTCCbRfaJCymxJhYZIJ/view?utm_source=chatgpt.com) and [Track F living theorem registry](https://drive.google.com/file/d/1SMzVYVEhHLIhkLTj1I0deoYzNcDlXzmA/view?utm_source=chatgpt.com).

## **7. Certified finite results**

The research folders also contain substantial exact, bounded arithmetic evidence.

| Research                       | Scope                                                                 | Recorded result                                                          |
| ------------------------------ | --------------------------------------------------------------------- | ------------------------------------------------------------------------ |
| GBResearch GSP-01              | All even \\(E=10{,}000\\) through \\(100{,}000\\)                     | 45,001 targets; pair counts from 92 to 2,168                             |
| GBResearch GB-02               | 116,070 selected midpoints across \\(5{,}000\le M\le20{,}000{,}000\\) | 8,778,191,231 total strict pair occurrences                              |
| GBResearch GB-03               | Same selected midpoints                                               | Modular-residue and complement accounting reconciled exactly             |
| ExactGap first-billion run     | 44,720 odd prime sources through 541,993                              | 999,961,560 unordered prime-pair placements                              |
| ExactGap complete coverage     | \\(3\le M\le541{,}417\\)                                              | Every corresponding even \\(6\le E\le1{,}082{,}834\\) represented        |
| ExactGap four radial zones     | Every \\(237\le M\le270{,}996\\)                                      | At least one valid pair in each of four radial zones                     |
| MathReviewQuestions G2.3       | 148 targets at four cutoffs                                           | 592 crosswalk rows; 11,840 independently reconciled numeric fields       |
| MathReview MR-PR-91            | B116 finite arithmetic audit                                          | 5,483,355 independent checks; zero discrepancies                         |
| BC26 source-reported benchmark | 195,317 selected remaining-domain midpoints through 255,255           | Strict catalog cardinality dominance verified for the reported instances |

The ExactGap interval includes the independent base case \\(4=2+2\\), giving a recorded complete even-number verification through 1,082,834.

The GB-02 and GB-03 counts describe a selected stratified population. GSP-01 and the stated ExactGap complete intervals represent exhaustive bounded sets.

Source material: [ExactGap — First-billion-pair evaluation](https://drive.google.com/file/d/10an48QMh7YlPlM8Wfh2ajsmczjS77qo2/view?utm_source=chatgpt.com) and [GBResearch — GB04 alignment and evidence](https://drive.google.com/file/d/1UvsIId6T0vFCDc52L106Wcg0qytjivbc/view?utm_source=chatgpt.com).

## **8. Catalan's constant and the signed modular research**

The Catalan programs extend MUR beyond ordinary integer cardinalities into **signed and weighted populations**.

For the modulo-four character \\(\chi_4\\), the paired \\(+2\\) position has exact weight

\\[ B(x)=\frac{\chi_4(x)}{x^2} +\frac{\chi_4(x+2)}{(x+2)^2} = \frac{4(x+1)\chi_4(x)}{x^2(x+2)^2} \\]

for positive odd \\(x\\).

CF08 supplies rigorous infinite-series enclosures, using exact rational prefix calculations and analytic tail bounds.

| Wheel | Exact projection coefficient | Certified infinite paired-sum ratio \\(F_W/G\\)  |
| ----- | ---------------------------- | ------------------------------------------------ |
| 30    | \\(2/5\\)                    | \\([-0.001645588516310,\\,-0.001645566556095]\\) |
| 210   | \\(2/7\\)                    | \\([-0.001617915697509,\\,-0.001617893739182]\\) |
| 2310  | \\(18/77\\)                  | \\([0.000944443905693,\\,0.000944465818091]\\)   |

These are rigorous infinite-sum results for the stated wheel parameters. They are separate mathematical observables from the unsigned Goldbach population \\(G(M)\\).

See [CF08 exact Catalan findings](https://drive.google.com/file/d/1W9XORHkPd4XAUfwbhwa31fgZW6FBIAd4/view?utm_source=chatgpt.com).

## **9. Current universal Goldbach closure interface**

The strongest V5 Track BC receiving theorem is particularly explicit.

`bc26_unbounded_ten_route_portfolio_closes_all_native_and_5upOmega` takes the hypothesis

\\[ \forall M\in\mathcal R,\quad \exists i,\ \operatorname{MasterTenRouteBelongs}(i,M) \\]

where \\(\mathcal R\\) is the native V72 remaining-midpoint class.

Under that hypothesis, it delivers the universal native Goldbach and countercase conclusions, including

\\[ \forall E\ge4,\quad 2\mid E \Longrightarrow \exists p,q\text{ prime},\ p+q=E \\]

together with the native \\(5upOmega(pq)=2\\) witness property.

The remaining-midpoint set is the class left after the native finite-prefix, prime-midpoint diagonal, and prime-\\((2M-3)\\) boundary branches have been handled. Its source characterization includes \\(M\ge129\\) with the specified composite conditions.

**The current mathematical supplying task is the universal certificate family.** There are several accepted receiving mechanisms: the direct strict owner deficit, the screened catalog margin, a local three-window bracket, a canonical strike-chain bound, or a square-onset prefix certificate.

For example, the direct counting route requires

\\[ \boxed{ \forall M\in\mathcal R,\quad \operatorname{blockedBudget}(M)+1 \le |\operatorname{primeCandidates}(M)|. } \\]

The exact conservation equation already available is

\\[ |\operatorname{goldbachSet}(M)| +\operatorname{blockedBudget}(M) = |\operatorname{primeCandidates}(M)|. \\]

The independent strict inequality supplies the positive witness count. The V72 supplier's argument-alignment repair and V77 first-owner bound are the current Lean completion tasks.

This makes the project's next theorem sharply defined: **construct a certified witness route for every remaining midpoint, uniformly over its unbounded domain**.

Source: [Track BC proof-completion handoff](https://drive.google.com/file/d/1mzWrCo87lRJzO6NL9sbrNdEzQFNRQiVh/view?utm_source=chatgpt.com).

---------------------


# **The Classes of MUR Arithmetic**

## **Mathematical definitions, operations, examples, and research applications**

MUR is best understood as a **family of related arithmetic operations over a common number-line coordinate system**. Each class examines a different property of integers, and MUR combines those properties through exact set operations, summation, reflection, and modular comparison.

The 5UP framework supplies the coordinate system. MUR performs the mass summation across the aligned integer populations.

The most general MUR operation can be written as

\\[ \boxed{\mathcal M_w(S)=\sum\_{n\in S}w(n)} \\]

where \\(S\\) is a selected population of integers and \\(w(n)\\) is a chosen weight.

For ordinary cardinality, \\(w(n)=1\\). For primes, \\(w(n)=\mathbf1\_{\mathbb P}(n)\\). For reflected prime pairs, the weight is the product of two prime indicators. For Catalan arithmetic, the weight can be a signed rational quantity.

This flexibility allows the same MUR framework to study prime counts, composite populations, modular residues, Goldbach pairs, exponent depth, exact gaps, and geometric relationships.

I would organize the research into **eight major families of MUR arithmetic**, comprising 28 individual classes. These classes are a mathematical taxonomy of the existing project, including formally implemented operations, established identities, and research extensions.

| **Family**     | **Arithmetic purpose**                                          |
| -------------- | --------------------------------------------------------------- |
| I. Foundation  | Number coordinates, processions and factor structures           |
| II. Reflection | Midpoints, complements, prime pairs and product geometry        |
| III. Modular   | Residues, CRT, anchors, wheels and periodic structure           |
| IV. Ownership  | Prime divisors, semiprimes, zero fibers and overlaps            |
| V. Population  | Exact counting, credits, deficits and anti-shield certificates  |
| VI. Dynamic    | Wave, shear, flicker, gaps and movement through the number line |
| VII. Weighted  | Exact Species, characters, Catalan sums and analytic arithmetic |
| VIII. Extended | Fractional, quadratic, Fibonacci and higher-dimensional methods |

For proof classification, I use **universal arithmetic**, **kernel theorem**, **bounded certification**, **conditional theorem**, and **research extension**. A universal arithmetic identity holds for every integer in its stated domain. A kernel theorem retains the hypotheses appearing in its Lean declaration.

# **Family I — Foundation and Coordinate Arithmetic**

These classes establish the arithmetic geometry from which the other MUR operations are derived.

## **Class 1. Cardinality and union-set arithmetic**

Foundation · Universal finite-set arithmetic

The first arithmetic class is the summation of populations sharing the same \\(X=N\\) coordinate.

Suppose two 5UP processions classify integers using different properties. They can be compared because each refers to the same physical integer.

For example, let

\\[ A=\\{n\le30:n\text{ is prime}\\} \\]

and

\\[ B=\\{n\le30:n\text{ is divisible by }5\\}. \\]

Their intersection is \\(A\cap B=\\{5\\}\\).

The basic MUR cardinality identity is

\\[ \boxed{|A\cup B|=|A|+|B|-|A\cap B|.} \\]

The same idea extends to many overlapping populations and arbitrary weights.

**Usage:** This is the foundation of multi-procession comparison, Exact Species counts, prime-owner overlap removal, composite strikes, and the signed inclusion–exclusion programs in Track B and BC.

## **Class 2. Unit Procession arithmetic**

Factor coordinates · Universal arithmetic · Native Lean

The standard Unit Procession is

\\[ \boxed{(X,Y,Z)=\left(n,\operatorname{LPF}(n), \frac{n}{\operatorname{LPF}(n)}\right).} \\]

Here \\(X\\) is the number, \\(Y\\) is its least prime factor, and \\(Z\\) is its complementary factor.

For example:

| Number \\(X\\) | LPF \\(Y\\) | Cofactor \\(Z\\) | Classification |
| -------------- | ----------- | ---------------- | -------------- |
| 13             | 13          | 1                | Prime          |
| 15             | 3           | 5                | Semiprime      |
| 25             | 5           | 5                | Prime square   |
| 27             | 3           | 9                | Prime power    |
| 30             | 2           | 15               | Composite      |

The exact reconstruction rule is

\\[ \boxed{X=YZ.} \\]

For every \\(n\ge2\\), the prime rail is characterized by \\(Z=1\\).

**Usage:** Prime/composite classification, factor geometry, square-frontier analysis, zero-fiber ownership, and the native 5UP interfaces.

## **Class 3. Inverse and Greatest Unit arithmetic**

Inverse factor coordinates · Universal arithmetic

The inverse chart reverses the LPF/cofactor orientation. The Greatest Unit Procession instead selects the greatest prime factor:

\\[ \operatorname{GPF}(n)=\max\\{p:p\mid n,\ p\text{ prime}\\}. \\]

These give complementary descriptions of the same integer.

For example,

\\[ 70=2\cdot5\cdot7 \\]

has LPF \\(2\\), GPF \\(7\\), and three distinct prime sources.

The two owner directions are important. LPF ownership places a composite at its earliest prime generator. GPF ownership identifies the largest prime stage required for its construction.

**Usage:** First-owner sieving, semiprime generation, prime-stage activation, high-prime tail counting, and exact LPF–GPF matrix ledgers.

## **Class 4. Square and floor arithmetic**

Square-frontier geometry · Universal arithmetic

The Procession of Squares uses divisors at or below the square-root frontier:

\\[ d\le\lfloor\sqrt n\rfloor. \\]

For composite \\(n\\), at least one proper factorization has a factor in the range \\(2\le d\le\sqrt n\\).

For a least prime factor \\(p\\),

\\[ \boxed{n\text{ composite}\Longrightarrow n\ge p^2.} \\]

This produces the square activation law: a prime generator \\(p\\) first becomes a proper composite owner at \\(p^2\\).

A related inverse-floor operation is

\\[ F_p(n)=\left\lfloor\frac np\right\rfloor, \\]

which counts the completed quotient steps along a factor ray.

**Usage:** Prime-square horizons, activation thresholds, cofactor roughness, clipped sieve windows, and the cubic-frontier analysis.

## **Class 5. Full Modular and five-dimensional coordinate arithmetic**

Quotient–residual coordinates · Universal arithmetic

For every positive modulus \\(F\\), define

\\[ W_F(n)=\left\lfloor\frac nF\right\rfloor, \qquad V_F(n)=n\bmod F. \\]

The exact reconstruction is

\\[ \boxed{n=F\\,W_F(n)+V_F(n).} \\]

The Full Modular Signature collects these coordinates over the chosen modulus family, historically \\(F=1,\ldots,n\\).

The Prime Modular Signature selects prime moduli.

The five-dimensional representation combines Unit and Modular coordinates:

\\[ \boxed{(X,Y,Z,W,V).} \\]

Each integer can therefore carry a factor identity and modular information simultaneously.

**Usage:** Full-signature gap patterns, CRT phase prediction, arbitrary anchoring, source reconstruction, and multi-dimensional 5UP visualization.

## **Class 6. PrimeEX and exponent-depth arithmetic**

Prime-indexed valuations · Universal arithmetic · Native formalization

PrimeEX enriches the modular signature with the exponent of each prime source.

For any prime \\(p\\),

\\[ v_p(n)=\max\\{k:p^k\mid n\\}. \\]

The complete integer satisfies

\\[ \boxed{n=\prod_p p^{v_p(n)}.} \\]

For example, 9 and 39 share residue 9 modulo 30, while

\\[ v_3(9)=2,\qquad v_3(39)=1. \\]

Their modular phase agrees, and their exponent-depth state distinguishes their factor structures.

**Usage:** Square/cube species, prime-power activation, Exact Species classification, source ownership, and higher-depth strike prediction.

# **Family II — Reflection and Complement Arithmetic**

These operations are central to the Goldbach application of MUR.

## **Class 7. Midpoint and radius arithmetic**

Mirrored integer geometry · Universal arithmetic · Native Lean

For a midpoint \\(M\\) and radius \\(r\\), define

\\[ L=M-r,\qquad U=M+r. \\]

Then

\\[ \boxed{L+U=2M,\qquad U-L=2r.} \\]

Every unordered pair of odd integers at least 3 summing to \\(2M\\) has a unique radius in the physical carrier

\\[ \mathcal R_M= \\{r:0\le r\le M-3,\quad r\bmod2\ne M\bmod2\\}. \\]

For \\(M=15\\), the radii of the prime pairs of 30 are

\\[ r=2,\ 4,\ 8, \\]

corresponding to

\\[ 13+17,\quad 11+19,\quad 7+23. \\]

The exact MUR witness count is

\\[ \boxed{ G(M)=\sum\_{r\in\mathcal R_M} \mathbf1\_{\mathbb P}(M-r) \mathbf1\_{\mathbb P}(M+r). } \\]

**Usage:** Goldbach witness radii, MUR reflection, shifted windows, prime-pair densities, and the native countercase definitions.

## **Class 8. Product, parabola and secant arithmetic**

Geometric product identities · Universal arithmetic

The reflected endpoints generate a second exact coordinate:

\\[ \boxed{C=LU=M^2-r^2.} \\]

For \\(M=15\\) and \\(r=4\\),

\\[ C=15^2-4^2=209=11\cdot19. \\]

Thus the same prime pair is represented additively by its sum and multiplicatively by its product.

The corresponding parabola is

\\[ F_E(x)=Ex-x^2. \\]

Its exact secant difference is

\\[ F_E(b)-F_E(a)=(b-a)(E-a-b). \\]

This connects the two endpoints, the midpoint, the product, and discrete slope.

**Usage:** Track A geometric carriers, parabola/secant tests, square-root horizons, product species, and physical witness extraction.

## **Class 9. Reciprocal quotient arithmetic**

Complementary modular reciprocity · Universal arithmetic

For a prime pair \\(p+q=E\\), with \\(p\<q\\),

\\[ E=q+p. \\]

Therefore

\\[ \left\lfloor\frac Eq\right\rfloor=1,\qquad E\bmod q=p. \\]

More generally, for reflected endpoints,

\\[ \boxed{\gcd(L,U)=\gcd(L,E)=\gcd(U,E).} \\]

The modular quotient-and-remainder addition law also carries exactly one possible carry:

\\[ Q_E=Q_L+Q_U+ \left\lfloor\frac{R_L+R_U}{d}\right\rfloor. \\]

**Usage:** GBResearch reciprocal identities, quotient-one species, complementary prime factor analysis, and the G4 arithmetic bridge.

## **Class 10. Zero-fiber reflection arithmetic**

Composite obstruction classes · Native V5 kernel

For a lower-prime source \\(p\le M\\), the reflected complement is \\(c=2M-p\\).

For a prime generator \\(q\\), define a zero fiber by

\\[ q\mid c. \\]

This is equivalent to

\\[ \boxed{p\equiv2M\pmod q.} \\]

At \\(E=30\\), \\(p=3\\) gives complement 27, with owner 3; \\(p=5\\) gives complement 25, with owner 5.

The exact source partition is

\\[ \boxed{ |\text{lowerPrimeCandidates}| = |\text{zeroFiberSurvivors}| + |\text{zeroFiberBlocked}|. } \\]

The native theorem identifies the survivor set with `goldbachSet`.

**Usage:** MUR zero-fiber sets, complementary composite sieves, owner assignment, and Perfect Anti-Shield research.

# **Family III — Modular and CRT Arithmetic**

These classes describe which integer positions are permitted by a selected system of modular generators.

## **Class 11. Paired divisibility and resonant arithmetic**

Modular reflection · Universal arithmetic

For the reflected endpoints \\(M-r\\) and \\(M+r\\), a prime \\(q\\) can divide either endpoint through two modular conditions:

\\[ r\equiv M\pmod q,\qquad r\equiv-M\pmod q. \\]

If \\(q\mid M\\), those two residue classes coincide.

If \\(q\nmid M\\), the classes are distinct for odd prime \\(q\\).

Therefore the number of locally permitted radius residues is

\\[ \boxed{ A_q(M)= \begin{cases} q-1 & q\mid M,\\\ q-2 & q\nmid M. \end{cases}} \\]

This is the arithmetic origin of **coalesced or resonant strikes** in the research.

For \\(M=15\\), prime generator \\(q=3\\) divides the midpoint. The two strike directions merge at radius \\(r\equiv0\pmod3\\), leaving two permitted classes.

**Usage:** Shield overlap, phase coalescence, modular density, and reduced obstruction counts.

## **Class 12. Chinese Remainder and wheel arithmetic**

Periodic population counting · Universal arithmetic

Several prime generators can be combined through the Chinese Remainder Theorem.

For wheel

\\[ W=\prod\_{q\in\mathcal P}q, \\]

the paired raw-admissible residue count is

\\[ \boxed{ A_W(M)=\prod\_{q\in\mathcal P}A_q(M). } \\]

For the wheel \\(W=30=2\cdot3\cdot5\\) and midpoint \\(M=15\\),

\\[ A\_{30}(15)=1\cdot2\cdot4=8. \\]

The exact full-period raw density is

\\[ \boxed{\delta_W(M)=\frac{A_W(M)}W.} \\]

For this example, the density is \\(8/30=4/15\\).

The project uses wheels including 6, 30, 210, and 2310, together with specialized moduli 24, 240, 330, and 420 in selected research and kernel modules.

**Usage:** Predicting modular occupancy, constructing phase catalogs, comparing midpoint species, and measuring shield coverage.

## **Class 13. Clipped interval and terminal-phase arithmetic**

Physical finite-window counting · Exact arithmetic

MUR frequently examines a portion of a modular period rather than the complete period.

Suppose an integer window begins at \\(a\\), has length \\(\ell\\), and uses period \\(W\\).

Write

\\[ \ell=QW+t,\qquad 0\le t\<W. \\]

Let \\(S\\) be the permitted residue set.

The exact population count is

\\[ \boxed{ N=Q|S|+ \\#\\{\rho\in S:(\rho-a)\bmod W\<t\\}. } \\]

The first term counts complete periods. The second counts the actual permitted residues in the remaining physical interval.

The terminal remainder depends on the window's starting phase.

**Usage:** Exact clipped CRT counts, prime-source prefixes, factorial-shell windows, finite radius populations, and endpoint-sensitive owner budgets.

This arithmetic is particularly important in Track A U13/U14 and the MathReview signed-phase work.

## **Class 14. Proper-prime screening and prime-self arithmetic**

Exact sieve membership · Universal arithmetic

Raw modular zero tests treat every multiple of \\(q\\) alike. The native prime sieve distinguishes the generator prime itself through the proper-strike rule.

For a cutoff \\(z\\),

\\[ \operatorname{Adm}\_z(n) \iff \forall q\le z\text{ prime},\ (q\nmid n\ \lor\ n=q). \\]

Thus \\(q\\) remains admitted as a prime source, while its larger multiples are composite strike positions.

MUR combines the raw CRT survivors with a finite prime-self rescue population:

\\[ \boxed{ A\_{E,z}=R\_{E,z}\sqcup X\_{E,z}. } \\]

At the complete square-root horizon

\\[ z=\lfloor\sqrt{E-3}\rfloor, \\]

the resulting count equals the actual unordered Goldbach prime-pair count for each even \\(E\ge6\\), using the standard lower odd endpoint carrier.

**Usage:** Exact source-prime treatment, complete finite sieves, boundary reconstruction, and Goldbach cardinality certificates.

## **Class 15. Anchor, factorial, primorial and coset arithmetic**

Arbitrary-anchor reconstruction · Universal arithmetic · Native Lean

Choose an anchor \\(A\\) and write a physical point as

\\[ x=kA+t. \\]

Modulo \\(q\\),

\\[ \boxed{ x\bmod q= \big(k(A\bmod q)+t\big)\bmod q. } \\]

For a factorial or primorial anchor divisible by \\(q\\), this simplifies to

\\[ x\bmod q=t\bmod q. \\]

For a general anchor, the residual \\(A\bmod q\\) supplies the phase correction.

For example, with \\(A=100\\), \\(q=7\\), \\(k=3\\), and \\(t=5\\),

\\[ x=305,\qquad x\bmod7=4. \\]

Using the anchor residual,

\\[ (3\cdot2+5)\bmod7=4. \\]

**Usage:** Arbitrary-number anchoring, primorial phase transfer, factorial shells, residue prediction, and localized MUR rays.

The V5 `MURZeroFiberAnchorPhase` module formalizes anchor reconstruction and links it to native zero-fiber membership.

# **Family IV — Prime Ownership and Overlap Arithmetic**

These classes handle composite populations and their multiplicities.

## **Class 16. First-owner arithmetic**

Unique factor ownership · Universal arithmetic · Native Lean

Every composite integer has a unique least-prime-factor owner:

\\[ \boxed{\operatorname{owner}(n)=\operatorname{LPF}(n).} \\]

For a reflected composite complement \\(c=2M-p\\), its owner is the least prime dividing \\(c\\).

The blocked candidate population can therefore be partitioned as

\\[ \boxed{ B(M)=\bigsqcup_q B_q(M). } \\]

The disjoint union gives

\\[ |B(M)|=\sum_q|B_q(M)|. \\]

This is the central contribution of `MURZeroFiberOwnerPartition`.

**Usage:** Exact obstruction accounting, removal of duplicate strike counts, owner-indexed summation, and the Track BC physical ledger.

## **Class 17. Semiprime and GPF-owner arithmetic**

Semiprime generation · Universal arithmetic · Bounded census

For a prime \\(P\\), consider the semiprimes

\\[ p_1P,\ p_2P,\ldots,P^2, \\]

where \\(p_1,\ldots,P\\) enumerate the primes through \\(P\\).

Their GPF is \\(P\\), and the number of these semiprimes is exactly

\\[ \boxed{\pi(P).} \\]

For \\(P=11\\), the owned semiprimes are

\\[ 22,\ 33,\ 55,\ 77,\ 121. \\]

There are five because \\(\pi(11)=5\\).

Every newly introduced GPF owner adds a known number of semiprime constructions.

**Usage:** Prime-stage population growth, semiprime owner audits, square onset, exact saturation testing, and the Track C owner hierarchy.

The project's first-billion-pair experiment recorded 999,961,560 semiprime-stage prime-pair placements through its stated finite prime alphabet.

## **Class 18. Inclusion–exclusion, Bonferroni and overlap arithmetic**

Overlap correction · Universal finite-set identities · Native Lean

When several generators strike the same physical position, a raw sum of strike counts measures incidence multiplicity.

For fibers \\(F_1,\ldots,F_k\\), exact union counting is

\\[ \boxed{ \left|\bigcup_iF_i\right| =T_1-T_2+T_3-T_4+\cdots } \\]

where \\(T_j\\) sums the cardinalities of all \\(j\\)-fold intersections.

An important special result appears in `MURZeroFiberExactBonferroni`.

For the tail-zero family under

\\[ 2M<(N+1)^3, \\]

each physical complement can belong to at most two distinct tail-prime zero fibers with generator greater than \\(N\\). Thus

\\[ \boxed{|\text{TailUnion}|=T_1-T_2.} \\]

The higher-order terms vanish for that family.

A related general fifth-order correction is

\\[ \Delta_5=\sum\_{\text{blocked }c} \binom{d(c)-1}{5}, \\]

where \\(d(c)\\) is its number of distinct active owners.

**Usage:** Exact shield overlap, finite Bonferroni bounds, first-/second-strike corrections, redundancy accounting, and positive-survivor estimates.

## **Class 19. Endpoint and Exact Species matrix arithmetic**

Factorization classes · Universal source arithmetic · Native research

MUR can classify each reflected endpoint by its Exact Species and then classify the pair by the ordered combination of species.

The project has an eight-endpoint-species framework, generating 64 ordered pair cells.

If \\(\sigma(L)\\) and \\(\sigma(U)\\) are the endpoint labels, define

\\[ N\_{\alpha,\beta}(M)= \\#\\{r\in\mathcal R_M: \sigma(M-r)=\alpha,\  \sigma(M+r)=\beta\\}. \\]

The exact total satisfies

\\[ \boxed{ |\mathcal R_M|=\sum\_{\alpha,\beta}N\_{\alpha,\beta}(M) } \\]

for a complete disjoint species partition.

The prime/prime cell counts the Goldbach witness population. The other cells separate different factorization types of the reflected endpoints.

**Usage:** Track F species conservation, endpoint population analysis, prime/composite pair classification, and factor-depth-specific obstruction bounds.

# **Family V — Population Balance, Capacity and Countercase Arithmetic**

These classes turn the preceding identities into exact relationships among candidate populations, composite occupations, and surviving witnesses.

## **Class 20. Capacity, credit and residual arithmetic**

Exact population conservation · Native Lean · Conditional bounds

Suppose \\(S\\) is a population of prime-source candidates and \\(B\\) is the subset whose reflected complements are composite.

Then

\\[ \boxed{|S|=G+|B|.} \\]

For an overlapping generator family, let \\(T_1\\) count all individual strike incidences and \\(T_2\\) count double intersections.

In the multiplicity-at-most-two regime,

\\[ T_1=|B|+T_2. \\]

Combining these gives

\\[ \boxed{G=|S|-T_1+T_2.} \\]

This is an important type of MUR compensation: a source struck by two generators contributes two incidences but occupies one physical position.

The V5 overlap-credit theorem formalizes this principle for the selected fresh-tail family.

**Usage:** Carrier credit floors, owner compensation, double-strike recovery, source surplus bounds, and the Track A/BC certificate mechanisms.

## **Class 21. OMC and Perfect Anti-Shield arithmetic**

Complementary obstruction representation · Native equivalences

The Omega-Modular-Complementary Procession (OMC) examines the composite population produced by reflection.

For an even target \\(2M\\), every lower-prime source \\(p\\) determines a complement

\\[ c=2M-p. \\]

The **Perfect Anti-Shield** represents a configuration in which every eligible source is covered by a composite-complement obstruction.

The native zero-fiber theorem gives the exact characterization

\\[ \boxed{ G(M)=0 \iff B(M)=S(M). } \\]

It also gives the positive-survivor characterization

\\[ \boxed{ G(M)>0\iff |B(M)|<|S(M)|. } \\]

**Usage:** Constructing the Goldbach countercase set, classifying hypothetical full-cover configurations, deriving obstruction inequalities, and connecting Track B to BC.

## **Class 22. Certificate and class-elimination arithmetic**

Universal conditional theorem interfaces · V5 BC18–BC26

The kernel contains several ways to obtain an actual prime-pair witness from arithmetic information.

One is a strict population inequality:

\\[ \boxed{ \operatorname{blockedBudget}(M)+1 \le|\operatorname{primeCandidates}(M)|. } \\]

Other certified routes use a prime-source prefix, a catalog gap, an adjacent-bracket estimate, or a bounded coalesced strike chain.

BC18 provides a five-way portfolio, with BC25–BC26 organizing additional class-specific routes.

For example, a local interval between catalog thresholds may be certified by an adjacent-gap inequality that places a screened candidate inside that interval.

The research objective is to assign a valid arithmetic certificate to every member of the native remaining-midpoint domain.

**Usage:** Translating MUR population arithmetic into formal witness theorems, covering residue/species classes, and connecting the all-midpoint theorem to the native Goldbach interfaces.

# **Family VI — Wave, Shear, Flicker and Gap Arithmetic**

This family studies how arithmetic populations change as the number line, midpoint, modulus, or prime-generator alphabet advances.

## **Class 23. Wave and Lighthouse arithmetic**

Periodic modular structure · Exact wheel identities

A modular wave is the periodic pattern of survivors and struck positions for a selected generator alphabet.

For a wheel \\(W\\), the pattern repeats with period \\(W\\).

When a new prime \\(q\\) is introduced, each previous wheel period generates \\(q\\) lifted copies. The new prime eliminates one member of each old \\(W\\)-coprime residue fiber.

For a coprime wheel indicator polynomial \\(P_W(x)\\), the exact lift is

\\[ \boxed{ P\_{qW}(x)= P_W(x)\sum\_{j=0}^{q-1}x^{jW}-P_W(x^q). } \\]

For \\(W=30\\) and \\(q=7\\), the 8 old coprime residues produce 56 lifted positions, with 8 eliminated, leaving 48 coprime residues modulo 210.

Lighthouse terminology is used in the research for tracking phase landmarks and changes in the modular wave as higher generators become active.

**Usage:** Prime-wheel generation, phase recurrence, primorial lifting, local modular density, and predicting new strike positions.

## **Class 24. Shear, Flicker and signed transport arithmetic**

Population movement · Universal finite-set accounting

A *shear* moves the physical coordinate frame while preserving a specified relationship among coordinates.

For instance, advancing an even target by \\(2W\\) changes

\\[ E'=E+2W,\qquad M'=M+W. \\]

For a retained radius \\(r\\), both endpoints advance by \\(W\\), preserving their residues modulo every prime dividing \\(W\\).

*Flicker* measures the changes in actual membership: retained survivors, retiring positions, newly admitted positions, and new entrants.

The signed population equation is

\\[ \boxed{ N\_{\rm new}+N\_{\rm losses} = N\_{\rm old}+N\_{\rm gains}+N\_{\rm entrants}. } \\]

For the fixed-cutoff paired sieve, the exact prime-self expiration version is

\\[ |A\_{E',z}|= |A\_{E,z}|-|\operatorname{Self}\_{E,z}| +|\operatorname{Entrants}\_{E,z}|. \\]

The associated product change at fixed radius is

\\[ \boxed{ C\_{E'}(r)-C_E(r)=WE+W^2. } \\]

**Usage:** ESR6 signed continuance, stage-to-stage witness accounting, source-retained transport, moving phase windows, and the study of prime-pair persistence.

## **Class 25. ExactGap, finite-difference and prime-pulse arithmetic**

Spacing and activation · Universal identities · Experimental modules

For an ordered sequence

\\[ n_1\<n_2<\cdots\<n_k, \\]

the project's ExactGap Signature uses interior gaps

\\[ g_i=n\_{i+1}-n_i-1. \\]

Their exact sum is

\\[ \boxed{ \sum\_{i=1}^{k-1}g_i =n_k-n_1-(k-1). } \\]

This is the discrete gap-conservation identity.

MUR applies it to actual primes, owner activations, modular survivors, and other selected physical populations.

A related second-difference operator measures local changes in gap structure:

\\[ \Delta^2f(n)=f(n+2)-2f(n+1)+f(n). \\]

Prime-pulse research uses generator activation, phase shifts, and square frontiers to describe the changes between wave segments.

**Usage:** Exact prime-gap distributions, owner-stage saturation, local witness spacing, coalescence bounds, and Flicker-rate analysis.

# **Family VII — Weighted and Analytic MUR Arithmetic**

Here MUR measures arithmetic mass using quantities beyond ordinary cardinality.

## **Class 26. Signed character, Catalan and Dirichlet arithmetic**

Weighted summation · Universal series identities · Certified analytic bounds

The Catalan research uses the character modulo four:

\\[ \chi_4(n)= \begin{cases} 1 & n\equiv1\pmod4,\\\ -1 & n\equiv3\pmod4,\\\ 0 & n\text{ even}. \end{cases} \\]

Catalan's constant is

\\[ \boxed{ G=\sum\_{n=1}^{\infty}\frac{\chi_4(n)}{n^2}. } \\]

For positive odd \\(x\\), the paired \\(+2\\) signed weight is

\\[ \boxed{ B(x)= \frac{4(x+1)\chi_4(x)} {x^2(x+2)^2}. } \\]

MUR can sum this weight across a specified arithmetic population, including CRT-admissible pairs or source-owner species.

The Catalan research also distinguishes canonical integer mass from construction-history multiplicity. With a specified history count \\(m(n)\\),

\\[ C\_{\rm paths}(S) = C(S)+ \sum\_{n\in S}(m(n)-1)\frac{\chi_4(n)}{n^2}. \\]

The CF08 program provides rigorous infinite-series bounds for specific wheels, including 30, 210, and 2310.

**Usage:** Signed modular cancellation, Euler-product decomposition, source-weighted sieve populations, square-frontier contributions, and Catalan-related analytic research.

# **Family VIII — Fractional, Recurrence and Higher-Dimensional Arithmetic**

This family combines specialized implemented constructions with extensions currently being researched.

## **Class 27. Fibonacci, Cassini and Lucas arithmetic**

Recurrence identities · Experimental Lean source

The experimental ESRH kernel includes Fibonacci/Cassini midpoint constructions and modular wave atlases.

The underlying Cassini identity is

\\[ \boxed{ F\_{n+1}F\_{n-1}-F_n^2=(-1)^n. } \\]

This provides exact relationships among adjacent Fibonacci values and their products.

The project uses such identities to examine complementary midpoint/radius coordinates, quotient locking, modular cycles, and prime-square-neighbor patterns.

`Step56_FibonacciCassiniRadiusLockAnd240WaveAtlas_v1` contains source-level theorems involving Fibonacci midpoint complements, Cassini quotient locks, a Lucas gap recurrence, and a modulo-240 atlas.

**Usage:** Arithmetic recurrence experiments, phase locking, special midpoint classes, and structured searches for additional modular identities.

## **Class 28. Fractional, angular and higher-dimensional arithmetic**

Mixed implemented geometry and research extensions

Several related extensions appear in the research.

### **Fractional-radius and Extremis arithmetic**

The midpoint radius can be evaluated near fractional positions

\\[ r\approx \alpha M, \qquad 0\le\alpha\le1. \\]

The project studies the central radius, Extremis positions, fraction landmarks such as \\(M/q\\), and four-zone or multi-window decompositions.

A radius near \\(M/q\\) corresponds to a lower endpoint near

\\[ M\left(1-\frac1q\right). \\]

These are exact coordinate relationships, while nearest-prime-pair distances are measured arithmetic observables.

### **Angular, TDM and Burau arithmetic**

The ESRH experimental modules investigate angular shear, TDM/Burau representations, source-event transport and selected 13-species classifications.

One general endpoint shear is

\\[ L'=L+s,\qquad U'=U+2k-s. \\]

Its exact product displacement is

\\[ \boxed{ L'U'-LU =2kL+s(U-L+2k)-s^2. } \\]

This connects geometric displacement to the original mirrored endpoints and supports source-aware transport.

### **Quadratic and p-adic extensions**

Additional proposed procession coordinates include quadratic-residue indicators, Legendre and Jacobi symbols, \\(p\\)-adic valuation depths, and distance-to-square functions.

For example, a quadratic-residue chart at odd prime \\(p\\) can be organized through the Legendre symbol

\\[ \left(\frac np\right)\in\\{-1,0,1\\}. \\]

These coordinates can supply additional residue/species classes for future MUR summation.

### **Abelian-surface and multi-dimensional geometry**

The project's parabola, secant-slope and Abelian-surface discussions motivate higher-dimensional projections of the arithmetic carrier.

The research direction is to retain the integer coordinates, modular phases, factor/exponent identities, and physical source placement while introducing additional geometric invariants.

**Usage:** Alternative geometric parametrizations, fractional witness windows, recurrence experiments, quadratic-residue correlations, and new cross-procession constructions.

## **How the arithmetic classes combine**

Consider \\(E=30\\), with midpoint \\(M=15\\). We can evaluate the same target through several MUR classes.

Example: Complete reflected-prime-source classification for 30

| **Lower source&#x20;**\\(p\\) | **Complement&#x20;**\\(30-p\\) | **Radius** | **MUR classification** |
| ----------------------------- | ------------------------------ | ---------- | ---------------------- |
| 3                             | 27                             | 12         | Blocked · LPF 3        |
| 5                             | 25                             | 10         | Blocked · LPF 5        |
| 7                             | 23                             | 8          | Prime pair             |
| 11                            | 19                             | 4          | Prime pair             |
| 13                            | 17                             | 2          | Prime pair             |

# **5**

Prime-source candidates

# **2**

Composite complements

# **3**

Goldbach pairs

The exact MUR conservation equation is \\(5=2+3\\). The two composite complements have distinct first owners, and the three surviving pairs are represented by radii \\(2,4,8\\).

At the product level, these three witnesses give

\\[ 13\cdot17=221,\qquad 11\cdot19=209,\qquad 7\cdot23=161, \\]

each satisfying \\(C=15^2-r^2\\).

The modular layer places those same radii into CRT classes; the ownership layer assigns the blocked complements to LPF fibers; the population layer counts the survivors; and the geometric layer gives the corresponding product coordinates.

That is the central strength of MUR: **several arithmetic representations can be combined while preserving one physical occurrence per integer or prime-pair position.**

## **Which classes are most useful for our research?**

| Research objective                           | Primary MUR classes    |
| -------------------------------------------- | ---------------------- |
| Exact prime and composite classification     | 2, 3, 4, 6             |
| Predict modular strike positions             | 5, 11, 12, 15          |
| Calculate exact Goldbach pair counts         | 7, 10, 13, 14          |
| Analyze composite obstruction overlap        | 16, 18, 20             |
| Measure semiprime generation and owner depth | 3, 6, 17, 19           |
| Study prime gaps and phase changes           | 23, 24, 25             |
| Examine fractional or geometric witnesses    | 8, 9, 27, 28           |
| Analyze signed weighted populations          | 19, 26                 |
| Construct an unbounded Goldbach certificate  | 10, 16, 18, 20, 21, 22 |

### **The fundamental MUR arithmetic chain**

The main Goldbach research can be represented as

\\[ \boxed{ \begin{aligned} &\text{5UP coordinates}\\\ &\downarrow\\\ &\text{Reflection and modular signatures}\\\ &\downarrow\\\ &\text{CRT and prime-self screening}\\\ &\downarrow\\\ &\text{Unique first-owner decomposition}\\\ &\downarrow\\\ &\text{Exact population and overlap summation}\\\ &\downarrow\\\ &\text{Survivor count or witness certificate}. \end{aligned} } \\]

The first five stages contain a substantial collection of universal arithmetic identities and native formal theorems. The V5 Track BC program connects their resulting population estimates to conditional all-midpoint Goldbach witness theorems.

**My suggested formal organization** is to retain the 28 arithmetic classes as a research taxonomy, with each class recording its input carrier, coordinate definitions, exact identities, Lean declarations, proved domain, bounded certificates, and connections to other classes. That would make the MUR arithmetic reusable across Track A, B, C, BC, F, and the separate experimental programs.

The supporting review is also available here: Comprehensive MUR mathematical and kernel review.
