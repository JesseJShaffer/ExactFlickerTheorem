# The 5UP–MUR Vertical Shield

Mathematical foundations, modular rules, exponent fibers, factorial/primorial anchors, proven identities, and research extensions

## 1. What the Vertical Shield represents

The Vertical Shield is the exponent-depth dimension of the 5UP modular structure. It records how deeply a number lies within the prime-power or base-power divisibility structure of a modular procession.

The original September 22 definition separates two complementary coordinates:

\\[ \boxed{ \begin{aligned} \text{Horizontal coordinate: }&N\bmod p,\\\ \text{Vertical coordinate: }&E_p(N)=v_p(N). \end{aligned} } \\]

The horizontal coordinate identifies the residue position. The vertical coordinate identifies the multiplicity of a prime factor.

For a positive integer \\(N\\) and prime \\(p\\),

\\[ v_p(N)=\max\\{e\ge0:p^e\mid N\\}. \\]

This creates a mathematical distinction between the location of a modular zero and the depth of that zero.

For example,

\\[ 72=2^3\cdot3^2. \\]

Both \\(72\bmod2\\) and \\(72\bmod3\\) equal zero, while the Vertical Shield records different depths:

\\[ \boxed{v_2(72)=3,\qquad v_3(72)=2.} \\]

The original research expands this beyond prime bases. For any whole-number base \\(b\ge2\\), the vertical depth is

\\[ \boxed{ D_b(N)=\max\\{e\ge0:b^e\mid N\\}. } \\]

Thus prime valuations form the prime-indexed portion of a more general base-power Vertical Shield.

### The central interpretation

The Vertical Shield gives 5UP three simultaneous descriptions of an integer:

- Its horizontal modular signature, through quotient and remainder.
- Its vertical exponent signature, through repeated prime or base factors.
- Its unit/owner signature, through the least prime factor, cofactor, and exact factorization species.

These three descriptions are connected by arithmetic identities valid for every positive integer in their stated domains.

The primary historical sources are the [September 22 Vertical Shield Research Update](https://drive.google.com/file/d/1VWuofYAccDSrJdqzCzbxrr7BWBewDqdq/view?utm_source=chatgpt.com) and the [Revised 5iBER Step 1 Definition Freeze](https://drive.google.com/file/d/1QL03GQSZJ-AZYxEMpCPW-RW_ZsMOTCCa/view?utm_source=chatgpt.com).

## 2. The geometric meaning: depth beneath a modular zero

Consider the number \\(72\\) at base \\(2\\).

Vertical quotient/residual procession of 72 at base 2

The first three residual levels are zero. The depth-three residual identifies the stopping level and the stripped core.

The sequence is

\\[ 72\to36\to18\to9. \\]

The first three numbers are divisible by 2. The last number, 9, is the core remaining after extracting the full factor \\(2^3\\).

Equivalently,

\\[ 72=2^3\cdot9. \\]

This is how the Vertical Shield gives a structural meaning to repeated modular zeros.

The same idea works for base 3:

\\[ 72\to24\to8, \\]

which gives depth 2 and core 8.

For base 6:

\\[ 72\to12\to2, \\]

which also gives depth 2, since \\(6^2=36\mid72\\).

The composite-base case has special significance. After stripping \\(6^2\\), the core is 2, which still shares prime factor 2 with base 6. The exact whole-base condition is that the core has reached its maximum removable base-power depth.

This distinction is incorporated into the October 17 exponent-fiber research.

## 3. The quotient tower: vertical depth derived from the original modular procession

The Vertical Shield has an exact construction using the primitive 5UP quotient and remainder coordinates.

Define

\\[ Q_b^{(0)}(N)=N \\]

and recursively

\\[ Q_b^{(j+1)}(N) = \left\lfloor\frac{Q_b^{(j)}(N)}b\right\rfloor. \\]

At every level, define the residual

\\[ R_b^{(j)}(N)=Q_b^{(j)}(N)\bmod b. \\]

The universal quotient identity is

\\[ \boxed{ Q_b^{(j)}(N)=\left\lfloor\frac{N}{b^j}\right\rfloor } \\]

for \\(b\ge2\\), \\(j\ge0\\), and \\(N\ge0\\).

Consequently,

\\[ \boxed{ R_b^{(j)}(N)= \left\lfloor\frac{N}{b^j}\right\rfloor\bmod b. } \\]

The quotient tower yields an exact depth criterion:

\\[ \boxed{ b^e\mid N \iff R_b^{(0)}(N)=R_b^{(1)}(N)=\cdots=R_b^{(e-1)}(N)=0. } \\]

For \\(N>0\\), exact depth \\(e\\) is characterized by those \\(e\\) consecutive zero levels together with a positive residual at level \\(e\\).

This gives a direct bridge from the horizontal modular signature to the vertical exponent field.

Proof status: The October 14 B05 source review identifies accepted Lean declarations `quotientIter_eq_div_pow` and `quotientResidual_eq_div_pow_mod`, together with the exact-scale-depth bridge. The October 17 K05 documentation supplies the corresponding exponent-stack relationships.

Sources: [Native5iBER B05: Exponent Fibers and Quotient Towers](https://drive.google.com/file/d/1i3j4DbpKrBTDdnVuHKiFarjCvP94ovI9/view?utm_source=chatgpt.com) and [K05 Exponent Fibers Research](https://drive.google.com/file/d/1KXgrCbicWeVkSPeN22GRZ66ybsgxqdFp/view?utm_source=chatgpt.com).

## 4. Fundamental modular and exponent laws

The following identities apply to arbitrary positive integers in their stated domains. They form the arithmetic foundation of the Vertical Shield.

| Law                | Exact identity                                             | Domain                     |
| ------------------ | ---------------------------------------------------------- | -------------------------- |
| Power visibility   | \\(p^j\mid N\iff v_p(N)\ge j\\)                            | Prime \\(p\\), \\(N>0\\)   |
| Modular visibility | \\(N\bmod p^j=0\iff v_p(N)\ge j\\)                         | Prime \\(p\\), \\(j\ge1\\) |
| Multiplication     | \\(v_p(AB)=v_p(A)+v_p(B)\\)                                | \\(A,B>0\\)                |
| Powers             | \\(v_p(A^k)=k\\,v_p(A)\\)                                  | \\(A>0,\ k\ge0\\)          |
| GCD                | \\(v_p(\gcd(A,B))=\min(v_p(A),v_p(B))\\)                   | \\(A,B>0\\)                |
| LCM                | \\(v_p(\operatorname{lcm}(A,B))=\max(v_p(A),v_p(B))\\)     | \\(A,B>0\\)                |
| Divisibility       | \\(A\mid B\iff v_p(A)\le v_p(B)\\) for every prime \\(p\\) | \\(A,B>0\\)                |
| Quotient           | \\(v_p(A/B)=v_p(A)-v_p(B)\\)                               | \\(B\mid A,\ A,B>0\\)      |

The multiplication law shows how vertical depth is conserved and redistributed:

\\[ \boxed{v_p(AB)=v_p(A)+v_p(B).} \\]

For example,

\\[ v_3(72)=2,\qquad v_3(45)=2, \\]

so

\\[ v_3(72\cdot45)=4. \\]

The GCD and LCM laws combine Vertical Shields by taking pointwise minima and maxima of their exponent profiles.

### Prime-power modular layers

For every prime \\(p\\), a number with exact depth \\(e\\) occupies zero residual at precisely the initial prime-power levels through \\(p^e\\).

For \\(N=72\\):

| Modulus  | \\(72\bmod p^j\\) | Vertical interpretation |
| -------- | ----------------- | ----------------------- |
| \\(2\\)  | 0                 | Depth at least 1        |
| \\(4\\)  | 0                 | Depth at least 2        |
| \\(8\\)  | 0                 | Depth at least 3        |
| \\(16\\) | 8                 | Exact 2-depth is 3      |
| \\(3\\)  | 0                 | Depth at least 1        |
| \\(9\\)  | 0                 | Depth at least 2        |
| \\(27\\) | 18                | Exact 3-depth is 2      |

In the full Modular Signature, each \\(p^j\\) is simply another modulus index. The Vertical Shield organizes those indices into exponent towers.

The native modular coordinate remains

\\[ C_d(N)=\left(\left\lfloor\frac Nd\right\rfloor,N\bmod d\right). \\]

Its quotient component provides the exact numerical carrier and its residual component provides the modular phase.

## 5. PrimeEX: the implemented six-field connection

The original PrimeEX system extends the quotient/residual coordinate into a repeated division state.

For base \\(b\ge2\\), its first four encoded values are

\\[ \begin{aligned} Q&=\lfloor N/b\rfloor,&r&=N\bmod b,\\\ eQ&=\lfloor Q/b\rfloor,&er&=Q\bmod b. \end{aligned} \\]

They satisfy

\\[ \boxed{N=b^2eQ+b\\,er+r.} \\]

The visible PrimeEX structure then adds two fields:

\\[ \boxed{(Q,r,eQ,er,eDepth,eMax).} \\]

These serve different roles:

| Field    | Meaning                                                                      |
| -------- | ---------------------------------------------------------------------------- |
| \\(Q\\)  | First quotient                                                               |
| \\(r\\)  | First residual                                                               |
| \\(eQ\\) | Second quotient                                                              |
| \\(er\\) | Second residual                                                              |
| `eDepth` | Certified exact base-power divisibility depth                                |
| `eMax`   | Maximum exponent permitted by numerical height, \\(\lfloor\log_b N\rfloor\\) |

The source-verified PEX8 theorem establishes, for \\(N>0\\), \\(b\ge2\\),

\\[ \boxed{ eDepth(N,b)=\operatorname{some}(e) \iff D_b(N)=e. } \\]

In the native prime-specialized system, the PrimeEX depth is identified with `nativeExponentValue` on supported primes.

The proof chain includes:

`PEX4_PrimeEXDepthBridge` → `PEX5_PrimeEXPrimeArithmetic` → `PEX6_PrimeEXSpeciesBridge` → `PEX8_PrimeEXDepthCertified`.

The principal Lean functions include `depthWalk_certifies`, `exactDepth_unique`, `es_native_exponent_primeDepth` and `es_native_exponent_eq_visibleDepth`.

This establishes an exact connection between the historical PrimeEX representation and the native 5UP exponent profile for every supported prime in the theorem domain.

Source: [K02-001 Modular Signatures and PrimeEX Proof Review](https://drive.google.com/file/d/1H9QriggN8wJ6y6ND3CU0cLKuMKZxXW9x/view?utm_source=chatgpt.com).

## 6. Whole-base Vertical Shield versus prime-factor depth

The project explicitly supports arbitrary bases \\(b\ge2\\), including composite bases.

If

\\[ b=\prod\_{p\mid b}p^{a_p}, \\]

then

\\[ \boxed{ D_b(N)=\min\_{p\mid b} \left\lfloor\frac{v_p(N)}{a_p}\right\rfloor. } \\]

This formula follows directly from unique prime factorization.

A power \\(b^e\\) divides \\(N\\) exactly when

\\[ e\\,a_p\le v_p(N) \\]

for every prime in the support of \\(b\\).

For example, with

\\[ 72=2^3\cdot3^2,\qquad b=6=2\cdot3, \\]

we get

\\[ D_6(72)=\min(3,2)=2. \\]

The maximal stripped core is

\\[ 72/6^2=2. \\]

At prime bases, maximal stripping leaves a core coprime to the chosen prime:

\\[ \boxed{ N=p^{v_p(N)}\operatorname{strip}\_p(N), \quad \gcd(p,\operatorname{strip}\_p(N))=1. } \\]

At composite bases, the corresponding exact condition is that the stripped core has base-power depth zero.

This provides two related geometric views:

- Prime-indexed fibers measure multiplicity of individual prime factors.
- Composite-base fibers measure synchronized multiplicities across the prime factors making up the base.

Both belong to the Vertical Shield architecture.

## 7. Exponent stacks, layers and exact incidence counting

The October 17 K05 research gives the Vertical Shield a finite-set realization.

Define the exponent stack at base \\(b\\):

\\[ S_N(b)=\\{e\in[1,N]:b^e\mid N\\}. \\]

Define its transposed exponent layer:

\\[ L_N(e)=\\{b\in[2,N]:b^e\mid N\\}. \\]

These have the exact membership duality

\\[ \boxed{e\in S_N(b)\iff b\in L_N(e)} \\]

within the specified finite bounds.

The stacks are downward closed. When the exact depth is \\(D_b(N)=e\\),

\\[ \boxed{S_N(b)=\\{1,\ldots,e\\},\qquad |S_N(b)|=e.} \\]

The source theorem is `exponentStack_eq_Icc_of_verticalShieldDepth`, with uniqueness supplied by `verticalShieldDepth_unique`.

### Complete vertical example at 72

Vertical incidence layers for \\(72=2^3 3^2\\)

| Layer     | Bases with \\(b^e\mid72\\)           | Count |
| --------- | ------------------------------------ | ----- |
| \\(e=1\\) | 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72 | 11    |
| \\(e=2\\) | 2, 3, 6                              | 3     |
| \\(e=3\\) | 2                                    | 1     |

Total base/exponent incidences:

\\[ \boxed{H(72)=11+3+1=15.} \\]

The universal incidence identity, derived arithmetically from the finite-set definitions, is

\\[ \boxed{ H(N)= \sum\_{b=2}^{N}D_b(N) = \sum\_{e=1}^{N}|L_N(e)|. } \\]

If \\(N=\prod\_{i=1}^r p_i^{a_i}>1\\), the exact exponent-layer count is

\\[ \boxed{ |L_N(e)|= \prod\_{i=1}^{r} \left(\left\lfloor\frac{a_i}{e}\right\rfloor+1\right)-1. } \\]

This formula counts all allowable composite and prime bases \\(b\ge2\\) whose \\(e\\)-th powers divide \\(N\\).

Specializations include:

\\[ |L_N(1)|=\tau(N)-1, \\]

\\[ H(N)=2^{\omega(N)}-1 \quad\text{for squarefree }N>1, \\]

and

\\[ H(p^a)=\sum\_{j=1}^{a}\left\lfloor\frac aj\right\rfloor. \\]

These identities apply to all positive integers in their stated domains. The K05 source review identifies Lean proofs for stack membership, layer duality, downward closure, exact depth uniqueness and initial-interval structure; the incidence sum and prime-factor product formulas are recorded as universal arithmetic consequences.

Source: [K05 Exponent Fibers — proof and arithmetic inventory](https://drive.google.com/file/d/1KXgrCbicWeVkSPeN22GRZ66ybsgxqdFp/view?utm_source=chatgpt.com).

## 8. Factorial reset anchors: the origin of the Vertical Shield

The September 22 research generalized the factorial anchor to an entire multiplicative family.

For \\(n\ge1\\), define the positive factorial reset class

\\[ \boxed{ \mathcal A_n=\\{A>0:n!\mid A\\}. } \\]

Every member has a representation

\\[ A=c\\,n!,\qquad c\ge1. \\]

For every modulus \\(d\\) satisfying \\(1\le d\le n\\),

\\[ \boxed{A\bmod d=0.} \\]

This statement is universal in \\(n,c,d\\) under the displayed hypotheses.

The striking feature is that the horizontal reset remains fixed while the Vertical Shield responds to the multiplier.

For every prime \\(p\\),

\\[ \boxed{ v_p(c\\,n!)=v_p(c)+v_p(n!). } \\]

The factorial valuation is given exactly by Legendre's formula:

\\[ \boxed{ v_p(n!)= \sum\_{j\ge1}\left\lfloor\frac n{p^j}\right\rfloor. } \\]

Only finitely many terms of this sum are positive for each finite \\(n\\).

### Example: the factorial family through 20

At prime 2,

\\[ v_2(20!)=10+5+2+1=18. \\]

One horizontal reset, several vertical depths

| Anchor  | Residual for every \\(d\le20\\) | \\(v_2(A)\\) |
| ------- | ------------------------------- | ------------ |
| 20!     | 0                               | 18           |
| 2 × 20! | 0                               | 19           |
| 4 × 20! | 0                               | 20           |
| 8 × 20! | 0                               | 21           |

0612182420!2×20!4×20!8×20!

Prime-power depth at base 2

The zero-residual pattern through the factorial cutoff is shared by every anchor in this family. Their vertical multiplicities encode the differences between members.

This is precisely why the revised 5iBER architecture retains both reset state and exponent state.

### Factorial divisibility theorem

The source-prepared Lean theorem `factorialReset_dvd_of_le` establishes the underlying implication:

\\[ \operatorname{FactorialReset}(A,n),\quad 1\le d\le n \Longrightarrow d\mid A. \\]

Its proof composes the standard factorial divisibility law with transitivity of divisibility.

The associated source also supplies `factorialReset_self` and `factorialReset_mul_left`.

The original September definition freeze records these as theorem targets; the later `CubicFrontierSignedPlacementAndVerticalShield.txt` contains the corresponding Lean proof bodies. The arithmetic statements hold for all inputs satisfying their guards.

Source: [Cubic Frontier, Factorial Reset, and Vertical Shield Lean Synthesis](https://drive.google.com/file/d/1xrRz0j-v6jaXWtRj1aPKhKAU30mN9yj2/view?utm_source=chatgpt.com).

## 9. Vertical Shield rules for reverse cosets and factorial brackets

The project uses forward and reverse representations of a target relative to a known anchor.

For a factorial reset \\(A\\), consider the reverse displacement

\\[ X=A-k,\qquad 0\le k\le A. \\]

For every active modulus \\(d\mid A\\),

\\[ \boxed{ (A-k)\bmod d=(-k)\bmod d, } \\]

where the right-hand side is the normalized modular representative.

Therefore,

\\[ \boxed{ d\mid(A-k)\iff d\mid k. } \\]

This is an exact divisor-support transfer law.

When \\(d=p^j\\), it becomes a vertical-depth rule:

\\[ \boxed{ p^j\mid A \Longrightarrow \bigl(p^j\mid A-k\iff p^j\mid k\bigr). } \\]

That says the reverse coset inherits the offset's complete prime-power zero pattern through every power level contained in the anchor.

### The exact local valuation rule

Let

\\[ \alpha=v_p(A),\qquad \beta=v_p(k), \\]

with \\(A,k>0\\).

If \\(\beta<\alpha\\), then

\\[ \boxed{v_p(A\pm k)=\beta} \\]

for positive results.

If \\(\alpha<\beta\\), then

\\[ \boxed{v_p(A\pm k)=\alpha.} \\]

When \\(\alpha=\beta\\), write

\\[ A=p^\alpha u,\qquad k=p^\alpha v. \\]

Then

\\[ \boxed{ v_p(A\pm k)=\alpha+v_p(u\pm v) } \\]

for positive results.

These are standard universal valuation laws, derived directly from factoring out the lower power of \\(p\\). They provide a more precise Vertical Shield model of forward and reverse movement than the first-order remainder alone.

For example,

\\[ A=24,\qquad k=8,\qquad p=2. \\]

Both inputs have 2-depth 3, and their reduced cores are 3 and 1.

Then

\\[ 24+8=32=2^5, \\]

while

\\[ 24-8=16=2^4. \\]

The source and offset have equal starting depth, while their addition and subtraction produce two different exact vertical depths.

This is a useful candidate for a native vertical carry/borrow refinement of the existing modular-signature operations.

### Two-sided factorial bracket

Suppose

\\[ L=n!,\qquad U=(n+1)!,\qquad L\<P\<U. \\]

Set

\\[ \Delta=P-L,\qquad R=U-P. \\]

The target has both exact representations:

\\[ P=L+\Delta=U-R. \\]

For a candidate prime \\(g\\),

\\[ P-g=L+(\Delta-g)=U-(R+g) \\]

as an integer identity.

At every modulus \\(d\mid L\\),

\\[ \boxed{ P-g\equiv\Delta-g\equiv-(R+g)\pmod d. } \\]

At every prime-power modulus dividing \\(L\\), the same equality holds, enabling depth-sensitive forward/reverse comparison.

These formulas connect Vertical Shield depth to the existing factorial bracket, 5iBER quotient coordinate and OMC reflection geometry.

## 10. Primorial anchors versus factorial anchors

A primorial anchor is

\\[ W=P^\\#=\prod\_{\substack{p\le P\\\p\text{ prime}}}p. \\]

Its supported primes each have exponent one:

\\[ \boxed{ v_p(W)=1\qquad(p\le P,\ p\text{ prime}). } \\]

A factorial anchor \\(n!\\) contains the corresponding prime powers with depths given by Legendre's formula.

That yields the following distinction.

| Anchor       | Horizontal zero pattern                    | Vertical prime-power structure              |
| ------------ | ------------------------------------------ | ------------------------------------------- |
| \\(P^\\#\\)  | Zero at every prime \\(p\le P\\)           | \\(v_p=1\\) for each included prime         |
| \\(n!\\)     | Zero at every integer modulus \\(d\le n\\) | \\(v_p=\sum\_{j\ge1}\lfloor n/p^j\rfloor\\) |
| \\(cP^\\#\\) | Same prime-zero pattern through \\(P\\)    | \\(v_p=1+v_p(c)\\) for included primes      |
| \\(cn!\\)    | Same full zero pattern through \\(n\\)     | \\(v_p=v_p(n!)+v_p(c)\\)                    |

For a primorial multiplied by \\(m\\),

\\[ \boxed{ v_p(mP^\\#)=1+v_p(m) } \\]

at each included prime.

For example, start with

\\[ 30=2\cdot3\cdot5. \\]

Then

\\[ v_2(30)=1,\quad v_2(60)=2,\quad v_2(120)=3. \\]

The three anchors preserve the prime-zero phase at 2, 3 and 5, while their powers of 2 occupy different depth classes.

The September research associates these depth patterns with singleton, prime-square and prime-cube species when the relevant factorization guards hold.

## 11. Exact modular-wave rules from vertical anchor depth

The Vertical Shield also determines the return period of a modular phase under repeated anchor translations.

For an arbitrary positive anchor \\(A\\), consider

\\[ N(k)=kA+\Delta. \\]

The horizontal modular law is

\\[ \boxed{ N(k)\bmod d=(k(A\bmod d)+\Delta)\bmod d. } \\]

Its exact return period as a function of \\(k\\) is

\\[ \boxed{ T_d(A)=\frac d{\gcd(A,d)}. } \\]

This is the general-anchor Lighthouse transport law from the ForReview research.

For prime-power modulus \\(d=p^j\\), let

\\[ \alpha=v_p(A). \\]

Then the period simplifies to

\\[ \boxed{ T\_{p^j}(A)=p^{\max(0,j-\alpha)}. } \\]

This is the vertical modular-wave period law.

It shows exactly how increasing the vertical depth of an anchor changes the period of higher-power modular phases.

### Example: \\(A=30\\), modulus 9

Since \\(v_3(30)=1\\),

\\[ T_9(30)=3^{2-1}=3. \\]

For \\(N(k)=30k+1\\),

\\[ N(k)\bmod9=(3k+1)\bmod9. \\]

Prime-power phase over successive anchor multiples

k=0

## 1

k=1

## 4

k=2

## 7

k=3

## 1

k=4

## 4

k=5

## 7

The remainder pattern \\(1,4,7\\) repeats every three anchor blocks.

Now scale the anchor to

\\[ A'=90. \\]

Its 3-depth is 2, so

\\[ T_9(90)=3^{\max(0,2-2)}=1. \\]

Every translated value \\(90k+1\\) has residue 1 modulo 9.

The higher vertical depth has compressed a three-phase wave into a fixed phase.

This is an exact arithmetic result for arbitrary prime powers and anchors. The general period appears in the ForReview research; the valuation form above follows by applying the universal GCD-exponent identity.

### Simultaneous return across several prime powers

For distinct primes \\(p_1,\ldots,p_r\\) and chosen power levels \\(j_i\\), the combined modular return period is

\\[ \boxed{ T(A)= \operatorname{lcm}\_{i} p_i^{\max(0,j_i-v\_{p_i}(A))}. } \\]

Because the constituent prime powers are pairwise coprime, the expression equals their product.

This provides an exact bridge between the Vertical Shield, CRT orbits, Lighthouse resets and higher-power Flicker phase patterns.

Source: [ForReview Deep-Dive Gap Analysis — General Anchor Lighthouse and Phase Fabric](https://drive.google.com/file/d/1GYP3ht6mZX26cXXoQec3v2-hv-R-f2xJ/view?utm_source=chatgpt.com).

## 12. Affine exponent orbits: the two-dimensional modular Shield

The October 14 B05 development also studies numbers of the form

\\[ \boxed{X(e)=MB^e+C.} \\]

Here the exponent \\(e\\) is a second independent coordinate that changes the modular phase.

The native classifier `affinePrimeRegime` separates three cases.

| Regime          | Arithmetic condition              | Modular behavior                                                  |
| --------------- | --------------------------------- | ----------------------------------------------------------------- |
| `baseLocked`    | \\(p\mid B\\)                     | For \\(e\ge1\\), \\(X(e)\equiv C\pmod p\\)                        |
| `coreLocked`    | \\(p\mid M,\ \gcd(p,B)=1\\)       | \\(X(e)\equiv C\pmod p\\) for every \\(e\ge0\\)                   |
| `exponentOrbit` | \\(p\\) prime, \\(\gcd(p,MB)=1\\) | Exponent phases follow the multiplicative order of \\(B\bmod p\\) |

For the exponent-orbit case, the native theorem `affineHitsResidue_iff_pow_eq` expresses a modular target condition exactly:

\\[ MB^e+C\equiv T\pmod p \\]

if and only if

\\[ \boxed{ B^e\equiv (T-C)M^{-1}\pmod p. } \\]

The inverse exists under the stated prime and coprimality hypotheses.

Define

\\[ d=\operatorname{ord}\_p(B), \\]

the multiplicative order of \\(B\\) modulo \\(p\\).

When a witnessed exponent \\(e_0\\) hits the target residue, the complete set of hitting exponents is

\\[ \boxed{ e\equiv e_0\pmod d. } \\]

This is a universal, exact orbit law.

### The two-dimensional phase fabric

The ForReview program extends the description by allowing \\(M\\) to vary as a horizontal coordinate and \\(e\\) as a vertical coordinate.

For prime \\(p\\) with \\(\gcd(B,p)=1\\):

\\[ \boxed{ \begin{aligned} \text{Horizontal period}&=p,\\\ \text{Vertical exponent period}&=\operatorname{ord}\_p(B). \end{aligned} } \\]

The combined phase tile has

\\[ \boxed{p\cdot\operatorname{ord}\_p(B)} \\]

coordinate positions.

This is a natural geometric extension of the Vertical Shield into a two-dimensional modular torus.

The underlying periodicity and orbit equations have accepted source theorem representations in B05. The phase-fabric/HPC tiling is a research representation that can use these established identities.

### Prime-power orbit extension

The analogous construction for an invertible base modulo \\(p^j\\) uses

\\[ \operatorname{ord}\_{p^j}(B). \\]

For \\(\gcd(B,p)=1\\),

\\[ B^{e+\operatorname{ord}\_{p^j}(B)} \equiv B^e\pmod{p^j}. \\]

The order divides \\(\varphi(p^j)\\).

This gives an exact mathematical extension of the affine phase system through the Vertical Shield's prime-power layers. The reviewed B05 API primarily exposes the prime-modulus orbit; a prime-power orbit interface is a suitable additional native development.

## 13. Square multipliers and exponent-parity preservation

One of the original research questions concerns square multipliers.

Let \\(A>0\\) and \\(c>0\\). For any prime \\(p\\),

\\[ v_p(c^2A)=v_p(A)+2v_p(c). \\]

Consequently,

\\[ \boxed{ v_p(c^2A)\bmod2=v_p(A)\bmod2. } \\]

This is a universal arithmetic identity.

The source-prepared Lean theorem `square_multiplier_valuation_parity` proves the corresponding modular equality:

```
(v + 2 * v_c) % 2 = v % 2
```

### Canonical squarefree core

For positive integer \\(N\\), define

\\[ s(N)= \prod\_{\substack{p\mid N\\\v_p(N)\text{ odd}}}p, \\]

and

\\[ t(N)= \prod\_{p\mid N}p^{\lfloor v_p(N)/2\rfloor}. \\]

Then

\\[ \boxed{N=s(N)t(N)^2.} \\]

The factor \\(s(N)\\) is squarefree, and the decomposition is unique.

Square scaling preserves this core:

\\[ \boxed{s(c^2N)=s(N).} \\]

This is a precise mathematical version of the proposed Vertical Shield parity invariant.

For example,

\\[ 72=2^3 3^2=2\cdot6^2. \\]

The squarefree core is 2. Multiplying 72 by any positive square preserves that same core.

### Exponent masks

A natural 5UP representation is the parity mask

\\[ \epsilon_p(N)=v_p(N)\bmod2. \\]

This records which primes occur to odd exponent.

The complete parity mask determines the squarefree core, while the full exponent profile determines both the core and the square factor.

The T32 research proposes using these masks alongside native \\(\omega\_{5UP}\\), \\(\Omega\_{5UP}\\), LPF/GPF, and multiplicative characters. For odd positive \\(N\\), the exact character identity

\\[ \chi_4(N)= (-1)^{\sum\_{p\equiv3\ (4)}v_p(N)} \\]

provides another exponent-parity observable.

The squarefree-core decomposition and character parity formula are universal arithmetic identities. Their use as new exact finite-owner Euler coefficients belongs to the T32 research and implementation program.

Source: [T32 Native Exact-Species and Exponent-Mask Handoff](https://drive.google.com/file/d/1lxlhSF96hWthlz7lAVCAjaTGsqmzDrJt/view?utm_source=chatgpt.com).

## 14. Connection to native \\(\omega\_{5UP}\\), \\(\Omega\_{5UP}\\), and Exact Species

The later Track F development provides a lossless prime-exponent representation.

For \\(N\ge2\\), write

\\[ N=\prod\_{p\in S(N)}p^{e_p(N)} \\]

where \\(S(N)\\) is its prime support and \\(e_p(N)=v_p(N)\\).

The native definitions are:

\\[ \omega\_{5UP}(N)=|S(N)|, \\]

\\[ \Omega\_{5UP}(N)=\sum\_{p\in S(N)}e_p(N), \\]

\\[ \xi\_{5UP}(N)=\sum\_{p\in S(N)}(e_p(N)-1). \\]

The source-proved identity is

\\[ \boxed{ \Omega\_{5UP}(N)= \omega\_{5UP}(N)+\xi\_{5UP}(N). } \\]

Thus the Vertical Shield decomposes total prime-factor depth into:

- one unit per distinct supported prime;
- additional exponent multiplicity at repeated primes.

For \\(72=2^3 3^2\\),

\\[ \omega\_{5UP}(72)=2,\qquad \Omega\_{5UP}(72)=5,\qquad \xi\_{5UP}(72)=3. \\]

These values describe a different aggregation from the whole-base incidence count \\(H(72)=15\\). Both are exact, with distinct counting domains.

### Exact Species classification

The source-proved `NamedArithmeticSpecies` structure partitions integers \\(N\ge2\\) into eight classes.

| Species                       | Exponent profile                           | \\((\omega,\Omega)\\)            |
| ----------------------------- | ------------------------------------------ | -------------------------------- |
| Prime                         | \\(p\\)                                    | \\((1,1)\\)                      |
| Mixed semiprime               | \\(pq\\), distinct primes                  | \\((2,2)\\)                      |
| Prime square                  | \\(p^2\\)                                  | \\((1,2)\\)                      |
| Three-factor squarefree       | \\(pqr\\)                                  | \\((3,3)\\)                      |
| Squarelike three              | \\(p^2q\\)                                 | \\((2,3)\\)                      |
| Prime cube                    | \\(p^3\\)                                  | \\((1,3)\\)                      |
| Higher squarefree complex     | At least four distinct primes, all depth 1 | \\(\Omega=\omega\ge4\\)          |
| Higher repeated-prime complex | Total depth at least 4, with repetition    | \\(\Omega\ge4,\ \omega<\Omega\\) |

The Lean theorem chain includes `namedSpecies_exists`, `namedSpecies_unique`, `namedSpecies_existsUnique`, `nativeExponentValue_exact`, `exponentExcess5UP_eq_zero_iff_squarefree`, and `bigOmega5UP_eq_omega5UP_add_exponentExcess5UP`.

These are universal classifications over their stated natural-number domains.

### Exact GPF signature realization

An additional universal counting theorem reconstructs all integers having a fixed greatest prime factor \\(p\\), distinct-prime count \\(k\\), and total exponent count \\(m\\).

Let \\(\pi(p)\\) count primes through \\(p\\). Then the number of such integers is

\\[ \boxed{ \binom{\pi(p)-1}{k-1} \binom{m-1}{k-1} } \\]

for prime \\(p\\) and \\(1\le k\le m\\), with the usual finite support constraints.

The first factor chooses the other supported primes. The second assigns their positive exponents.

This provides an exact arithmetic inventory for Vertical Shield species.

Source: [S06 Prime Support, PrimeEX, Omega and Exact Species Review](https://drive.google.com/file/d/1cdKwdw_RLQLe0RT7WqdaNDXTbK5lprlt/view?utm_source=chatgpt.com).

## 15. The Vertical Shield in the physical MUR Goldbach space

For an even target \\(E=2M\\), the reflected physical endpoints are

\\[ L=M-R,\qquad U=M+R, \\]

with

\\[ L+U=2M. \\]

The Vertical Shield applies separately to both endpoints:

\\[ \mathbf e_L(R)=\bigl(v_p(M-R)\bigr)\_p, \\]

\\[ \mathbf e_U(R)=\bigl(v_p(M+R)\bigr)\_p. \\]

Together they form a paired exponent profile.

### Exact paired modular rules

For any prime power \\(p^j\\),

\\[ \boxed{ p^j\mid(M-R) \iff R\equiv M\pmod{p^j}, } \\]

and

\\[ \boxed{ p^j\mid(M+R) \iff R\equiv-M\pmod{p^j}. } \\]

These are universal modular identities.

The two residue roots coincide exactly when

\\[ \boxed{p^j\mid2M.} \\]

This is an important Vertical Shield resonance condition: it identifies the target phases where one radius may carry simultaneous prime-power divisibility at both endpoints.

For odd \\(p\\), the condition becomes \\(p^j\mid M\\).

For the physical composite-owner ledger, each such incidence is also evaluated with the actual endpoint size and the proper-divisor condition. The prime-self endpoint retains its prime classification.

### First ownership and vertical multiplicity

Suppose \\(L\\) is composite and

\\[ p=\operatorname{LPF}(L). \\]

The horizontal owner is \\(p\\).

The Vertical Shield records

\\[ e=v_p(L). \\]

Thus a first-owner state can be augmented to

\\[ \boxed{(L,p,e).} \\]

The source-verified `OwnerExponentState` generalizes this to every admissible base/exponent incidence:

\\[ (m,d,b,e), \\]

where \\(d\\) is the unique first owner of \\(m\\) and \\(b^e\mid m\\).

The source proves that distinct first-owner labels give disjoint fibers. It also proves downward closure within each exponent stack and provides canonical embedding of each owner point into its enriched fiber.

The September 22 Lane B research further constructs a physical injection of new MUR-stage hits into the corresponding owner-exponent fiber:

\\[ \boxed{ |\operatorname{stageNewHitsOdd}(M,p)| \le |\operatorname{ownerExponentFiber}(2M,p)|. } \\]

The same research separates prior strikes into same-endpoint and cross-endpoint branches, retaining both first ownership and the exact exponent incidence.

Source: [Lane B Owner–Exponent MUR Lean Plan and Compiled Results](https://drive.google.com/file/d/161gWpa6I6kd-dNP6QBXpcenhTivko1DH/view?utm_source=chatgpt.com).

### Goldbach's exact exponent-depth criterion

For the physical product

\\[ C_M(R)=LU=M^2-R^2, \\]

the multiplicativity of the native prime-exponent sum gives

\\[ \boxed{ \Omega\_{5UP}(C_M(R)) = \Omega\_{5UP}(L)+\Omega\_{5UP}(U). } \\]

For \\(L,U\ge3\\), each endpoint has at least one prime factor counted with multiplicity.

Therefore,

\\[ \boxed{ \Omega\_{5UP}(M^2-R^2)=2 \iff L\text{ and }U\text{ are prime}. } \\]

This is an exact universal criterion for every admissible physical radius.

Define the exponent-depth excess above the prime-pair baseline:

\\[ \delta_M(R)= \Omega\_{5UP}(M^2-R^2)-2. \\]

Then

\\[ \boxed{ \delta_M(R)= (\Omega\_{5UP}(L)-1)+(\Omega\_{5UP}(U)-1). } \\]

The Goldbach radii are exactly those with

\\[ \boxed{\delta_M(R)=0.} \\]

This is a particularly direct mathematical connection between the Vertical Shield and Goldbach preservation.

A vertical depth of zero in this excess coordinate means both endpoints have the required prime factorization shape.

### Physical 64-species cells

The eight established active species for each endpoint produce \\(8\times8=64\\) ordered cells.

The native species theorems give a disjoint partition of the physical radius space into these cells.

One cell is prime/prime. The other 63 cells provide exact composite-occupation classes with different exponent configurations.

The Vertical Shield is therefore a natural coordinate for classifying the complete paired countercase structure, while the existing first-owner ledger supplies distinct physical obstruction accounting.

## 16. Cubic and square-root frontiers

The square-root frontier is the activation boundary for a first composite owner:

\\[ p^2\le N \\]

for a composite number with least prime factor \\(p\\).

The Vertical Shield extends this through higher factorization depths.

If every prime factor of \\(N\\) exceeds a cutoff \\(z\\), then

\\[ \Omega(N)\ge k \Longrightarrow N\ge(z+1)^k. \\]

Consequently,

\\[ \boxed{ N<(z+1)^3 \Longrightarrow \Omega(N)\le2 } \\]

under the stated prime-factor lower bound.

This is the cubic-frontier species reduction used in the V68 and Track F research.

It classifies the remaining number as prime or an ordered semiprime, including prime squares, according to its exact exponent profile.

More generally,

\\[ \boxed{ N<(z+1)^{k+1} \Longrightarrow \Omega(N)\le k } \\]

under the same roughness condition.

This is a universal arithmetic family of higher-depth cutoff bounds.

It gives a direct connection between the geometry of the physical number interval, the minimum allowed factor, and the maximum possible Vertical Shield complexity.

The native source files use these bounds in exact species, GPF/LPF and carrier-window analysis.

## 17. The historical modulo-1 field and the 5iBER interpretation

The September 22 definition freeze preserves the historical name modulo-1 field as a representation convention.

The mathematical modulo-1 coordinate is always

\\[ \boxed{N\bmod1=0.} \\]

The associated 5iBER storage position can hold exponent metadata under a separate typed relation:

\\[ R\_{\mathrm{vertical}}(N,b,e) \iff D_b(N)=e. \\]

The original research proposes names such as `verticalExponent`, `verticalShieldDepth`, and `exponentField`.

The complete typed state can therefore be expressed through the following related objects:

\\[ \begin{aligned} R\_{\rm reset}(A,n)&:\quad n!\mid A,\\\ R\_{\rm multiplier}(A,n,c)&:\quad A=cn!,\\\ R\_{\rm reverse}(A,k,x)&:\quad x=A-k,\\\ R\_{\rm coordinate}(N,d,q,r)&:\quad N=dq+r,\quad0\le r\<d,\\\ R\_{\rm vertical}(N,b,e)&:\quad D_b(N)=e,\\\ R\_{\rm strip}(N,b,s)&:\quad N=b^{D_b(N)}s. \end{aligned} \\]

This retains the exact 5UP modular coordinates and adds the Vertical Shield as a derived, explicitly typed mathematical dimension.

## 18. Verified scope: universal arithmetic, Lean proof records, and bounded results

The research records support the following separation of evidence.

| Research result                                                                             | Mathematical scope                                                 | Recorded evidence                                                        |
| ------------------------------------------------------------------------------------------- | ------------------------------------------------------------------ | ------------------------------------------------------------------------ |
| Prime valuation laws, Legendre factorial formula, square-multiplier parity, prime stripping | All positive integers with stated base/prime guards                | Universal arithmetic identities                                          |
| Factorial reset \\(A=cn!\\), complete reset through \\(n\\), reverse divisor support        | All \\(n,c,d,k\\) satisfying the reset and interval guards         | Universal arithmetic; source-prepared Lean proof bodies                  |
| Quotient tower and exact scale depth                                                        | All relevant natural inputs, with positive base/depth guards       | Source-verified Lean theorems                                            |
| Exponent stacks, layers, downward closure, unique depth                                     | All \\(N>0,b\ge2\\), with finite-set bounds                        | Source-verified Lean theorems                                            |
| PrimeEX `eDepth` and native exponent bridge                                                 | All \\(N>0,b\ge2\\); prime specialization on supported primes      | PEX6/PEX8 source-verified Lean theorems                                  |
| Native \\(\omega\_{5UP}\\), \\(\Omega\_{5UP}\\), exponent excess and factorization profile  | All \\(N\ge2\\), with 0/1 conventions separately defined           | Track F source-verified Lean theorems                                    |
| Eight species and paired 64-cell partition                                                  | All integers and physical midpoint domains satisfying their guards | Source-verified Lean theorems                                            |
| General-anchor and prime-power modular periods                                              | All positive moduli and anchors                                    | Universal arithmetic; general-anchor research derivation                 |
| Affine exponent orbits modulo primes                                                        | Prime moduli with specified unit and hit hypotheses                | B05 Lean source results                                                  |
| Cubic-frontier reduction                                                                    | Every integer satisfying cutoff and factorization guards           | Universal arithmetic; Track F source results                             |
| Squarefree-core parity, \\(\chi_4\\) masks and prime-power orbit generalization             | All positive inputs in the corresponding domains                   | Universal arithmetic with additional native research interfaces proposed |

### Finite verification records

The October 23 S06 review reports 377,633 successful assertions across the following bounded domains:

- Integer factorization and native species checks for \\(0\le N\le6000\\).
- PrimeEX cases for \\(1\le N\le600\\) and bases \\(2\le b\le18\\).
- Signature realization tests with primes through 19.
- Physical Goldbach-pair and exponent-product checks for \\(3\le M\le350\\).

The K05 review also records the complete exponent profile of \\(72\\), the first-owner fiber inventory through 12, and exact incidence totals of 15 for 72 and 28 for the enriched owner domain through 12.

The universal source theorems apply across their full quantified domains. The bounded tests provide an independent arithmetic cross-check of their finite instances.

### Further native integration targets

The research records identify several worthwhile continuations:

1. A canonical `VerticalShieldState` adapter unifying PrimeEX depth, `VerticalShieldDepth`, `nativeExponentValue`, and stripped cores.
2. A prime-power CRT phase interface derived from anchor valuation and the exact return-period law.
3. A typed higher-power source/target collision ledger on physically clipped MUR intervals.
4. Exponent-mask and squarefree-core species algebra, including the T32 proposed finite Euler-owner arithmetic.
5. A first-owner/exponent capacity estimate that transforms the extra vertical state information into an independently certified bound on distinct physical composite obstructions.

Each target has precise mathematical inputs from the existing development.

## 19. The overall meaning of the Vertical Shield

The Vertical Shield can be viewed as a hierarchy of increasingly informative modular states.

Level 1 — Horizontal modular state

\\(N\bmod p\\), quotient and phase

Level 2 — Prime-power visibility

\\(N\bmod p^j\\), zero support by depth

Level 3 — Exact Vertical Shield

\\(v_p(N)\\), \\(D_b(N)\\), quotient-tower depth

Level 4 — Ownership and Exact Species

LPF, GPF, PrimeEX, \\(\omega\_{5UP}\\), \\(\Omega\_{5UP}\\)

Level 5 — Physical MUR pair classification

Two endpoint profiles, owner incidence and capacity

The main mathematical insight is that two anchors or integers can occupy the same horizontal modular phase while possessing different Vertical Shields.

A concrete example is

\\[ 9\equiv39\pmod{30}, \\]

while

\\[ v_3(9)=2,\qquad v_3(39)=1. \\]

The PrimeEX and anchor-capped depth records explicitly recognize this distinction.

Likewise, multiplying a factorial or primorial anchor changes the prime-power structure according to exact valuation laws while preserving the original zero phases at the appropriate lower moduli.

For Goldbach, the Vertical Shield gives a complete factorization-depth classification of both endpoints, with the prime-pair condition characterized exactly by

\\[ \boxed{ \Omega\_{5UP}(M-R)= \Omega\_{5UP}(M+R)=1. } \\]

Or, in a single product:

\\[ \boxed{ \Omega\_{5UP}(M^2-R^2)=2. } \\]

That is a universal arithmetic identity for the physical MUR pair domain.

The remaining mathematical development can use this exact depth classification together with first-owner disjointness, prime-power CRT phases, and physical interval bounds to establish independent survivor-capacity certificates.

The Vertical Shield is therefore both an exact arithmetic invariant and a structured source of additional information for the existing 5UP–MUR proof machinery. It connects modular zero locations, higher-power depth, factorial and primorial resets, species classification, and mirrored Goldbach endpoints through a common mathematical framework.
