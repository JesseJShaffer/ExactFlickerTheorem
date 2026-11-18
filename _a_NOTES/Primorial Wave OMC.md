# Primorial / Wave OMC

5UP · MUR · 5iBER / FiberSpace — Complete arithmetic, modular geometry, topology, and applications

Primorial / Wave OMC organizes the Omega-Modular-Complement construction into repeating modular blocks. A primorial defines the complete residue grid for a finite set of prime generators. Waves repeat that grid at successive integer positions. New prime moduli introduce additional divisibility phases, and OMC assigns the actual composite complements to their canonical least-prime-factor owners.

The important feature is the separation of three mathematical structures:

- The primorial Prefix: the finite, exactly countable modular pattern established by a selected prime-generator set.
- The Wave: the quotient-indexed repetition of that pattern across actual integer positions.
- The OMC realization: the exact source and complement classification at each position, including proper obstructions, prime-power depth, and first ownership.

The construction connects the Full Modular Signature, factorial Lighthouse, CRT, MUR paired Rays, quotient Shears, Flicker Geometry, Exact Species, and signed owner-capacity ledgers.

The following account uses universal arithmetic for identities valid at every admissible integer scale, Lean-source verified for declarations identified in the reviewed project source, bounded verified for specified completed computations, and research-stage for additional constructions and theorem targets.

## 1. The primorial foundation

Write the increasing prime sequence as

\\[ P_1=2,\quad P_2=3,\quad P_3=5,\quad P_4=7,\ldots \\]

The \\(n\\)-th primorial is

\\[ \boxed{ W_n=P_n^\\#=\prod\_{i=1}^{n}P_i. } \\]

Its first values are:

| Prime cutoff | Primorial | Factorization                           | Euler totient |
| ------------ | --------- | --------------------------------------- | ------------- |
| 2            | 2         | \\(2\\)                                 | 1             |
| 3            | 6         | \\(2\cdot3\\)                           | 2             |
| 5            | 30        | \\(2\cdot3\cdot5\\)                     | 8             |
| 7            | 210       | \\(2\cdot3\cdot5\cdot7\\)               | 48            |
| 11           | 2,310     | \\(2\cdot3\cdot5\cdot7\cdot11\\)        | 480           |
| 13           | 30,030    | \\(2\cdot3\cdot5\cdot7\cdot11\cdot13\\) | 5,760         |
| 17           | 510,510   | First seven primes                      | 92,160        |
| 19           | 9,699,690 | First eight primes                      | 1,658,880     |

The fundamental recurrence is

\\[ \boxed{ W\_{n+1}=P\_{n+1}W_n. } \\]

Every additional prime multiplies the length of the complete residue period by that prime.

### 1.1 Prime-zero anchor

For every generator prime \\(p\le P_n\\),

\\[ \boxed{W_n\equiv0\pmod p.} \\]

Thus a primorial is a simultaneous zero-residue anchor for all its constituent prime moduli.

For any integer offset \\(a\\),

\\[ \boxed{ (jW_n+a)\bmod p=a\bmod p } \\]

for every integer \\(j\\).

This is the fundamental phase-preservation law of the primorial Wave.

It applies to every prime \\(p\mid W_n\\), every integer \\(j\\), and every integer offset \\(a\\).

### 1.2 The complete one-sided residue grid

Define the unit residues of \\(W\\) as

\\[ \boxed{ \mathcal U_W= \\{a:0\le a\<W,\ \gcd(a,W)=1\\}. } \\]

The remaining residue classes are

\\[ \mathcal B_W= \\{a:0\le a\<W,\ \gcd(a,W)>1\\}. \\]

They form an exact partition:

\\[ \boxed{ \\{0,\ldots,W-1\\} =\mathcal U_W\sqcup\mathcal B_W. } \\]

Their cardinalities are

\\[ \boxed{ |\mathcal U_W|=\varphi(W) =\prod\_{p\mid W}(p-1) } \\]

and

\\[ \boxed{ |\mathcal B_W|=W-\varphi(W). } \\]

At every primorial extension,

\\[ \boxed{ \varphi(W\_{n+1}) =(P\_{n+1}-1)\varphi(W_n). } \\]

These are universal finite-product identities, valid for arbitrarily large prime cutoffs.

### 1.3 The recursive construction of the grid

Suppose \\(W'=qW\\), where \\(q\\) is the next prime.

Every old residue \\(a\bmod W\\) has exactly \\(q\\) lifts:

\\[ a,\quad a+W,\quad a+2W,\ldots,a+(q-1)W. \\]

For a unit residue \\(a\\), exactly one of these lifts is divisible by \\(q\\).

The other \\(q-1\\) lifts remain coprime to \\(W'\\).

This gives the exact recursion

\\[ \boxed{ |\mathcal U\_{W'}|=(q-1)|\mathcal U_W|. } \\]

It is also the elementary origin of the new-prime Wave interference rule.

## 2. The factorial Lighthouse and its relationship to the primorial

The research uses two complementary anchors.

Factorial Lighthouse:

\\[ A_N=N!. \\]

Primorial prime-generator anchor:

\\[ W_N=\prod\_{\substack{p\le N\\\p\text{ prime}}}p. \\]

Their exact divisibility relationship is

\\[ \boxed{ W_N\mid\operatorname{lcm}(1,\ldots,N)\mid N!. } \\]

The factorial provides simultaneous zero phase for every integer modulus \\(d\le N\\):

\\[ \boxed{ N!\equiv0\pmod d,\qquad1\le d\le N. } \\]

The primorial supplies simultaneous zero phase for the corresponding prime-generator alphabet and all divisors of its squarefree product.

### 2.1 The factorial-to-primorial decomposition

Define

\\[ \boxed{ \Gamma_N=\frac{N!}{W_N}. } \\]

Then

\\[ \boxed{ N!=\Gamma_NW_N. } \\]

For \\(N=5\\),

\\[ 5!=120,\qquad W_5=30,\qquad\Gamma_5=4. \\]

The full factorial block \\([0,120)\\) contains four complete primorial blocks of length 30:

Factorial Lighthouse: \\(5!=120\\)

Wave 0

0–29

Wave 1

30–59

Wave 2

60–89

Wave 3

90–119

Each length-30 block carries the same residue grid modulo \\(2,3,5\\). Higher prime moduli select additional phases within and between these blocks.

A position inside a factorial Wave can be written uniquely as

\\[ \boxed{ X=jN!+tW_N+a, } \\]

with

\\[ 0\le a\<W_N,\qquad0\le t<\Gamma_N. \\]

The coordinates have distinct roles:

- \\(j\\): factorial-Wave index;
- \\(t\\): primorial sub-block index within the factorial Wave;
- \\(a\\): canonical primorial residue.

This decomposition is universally exact for every nonnegative integer \\(X\\) and every positive factorial stage.

### 2.2 Quotient and residue effects

For any modulus \\(d\mid N!\\),

\\[ \boxed{ (jN!+a)\bmod d=a\bmod d. } \\]

The quotient satisfies

\\[ \boxed{ \left\lfloor\frac{jN!+a}{d}\right\rfloor = j\frac{N!}{d} +\left\lfloor\frac ad\right\rfloor. } \\]

Thus the residue phase repeats while the quotient records the precise Wave displacement.

This is the connection between Lighthouse alignment and the 5UP Shear coordinate.

## 3. The Full Modular Signature and Wave structure

For any positive modulus \\(d\\), define

\\[ Q_d(X)=\left\lfloor\frac Xd\right\rfloor, \qquad r_d(X)=X\bmod d. \\]

Then

\\[ \boxed{ X=dQ_d(X)+r_d(X), \qquad0\le r_d(X)\<d. } \\]

The complete modular coordinate is

\\[ \boxed{ C_d(X)=\bigl(Q_d(X),r_d(X)\bigr). } \\]

The Full Modular Signature consists of this coordinate over the declared modulus index range.

A primorial Wave is a structured family

\\[ \boxed{ X_j=jW+a } \\]

with fixed residue \\(a\\).

For \\(d\mid W\\),

\\[ r_d(X_j)=a\bmod d, \\]

and

\\[ \boxed{ Q_d(X\_{j+1})-Q_d(X_j)=\frac Wd. } \\]

This is an exact, indefinitely repeatable quotient/residual law.

### 3.1 Shear as quotient transport

For a general displacement \\(h\\), the normalized modular coordinate transforms by

\\[ \boxed{ \begin{aligned} Q_d(X+h) &=Q_d(X)+ \left\lfloor\frac{r_d(X)+h}{d}\right\rfloor,\\\ r_d(X+h) &=(r_d(X)+h)\bmod d. \end{aligned} } \\]

The formulas use integer floors for signed displacements within the chosen integer domain.

For \\(h=W\\) and \\(d\mid W\\), the residue is fixed and the quotient increases by \\(W/d\\).

This is a canonical example of phase-preserving Shear.

### 3.2 Modular forward distance

The original OMC geometry also uses the distance to the next zero phase:

\\[ \boxed{ \delta_d(X)=(d-r_d(X))\bmod d. } \\]

Then

\\[ \boxed{ \delta_d(X)=0\iff d\mid X. } \\]

The quotient/remainder and quotient/forward-distance presentations encode the same modular phase.

At a zero phase,

\\[ X=Qd. \\]

The \\(Q=1\\) position identifies the modulus's self-coordinate; higher quotient values identify later multiples.

The distinction is useful when translating raw divisor-zero events into proper composite obstruction events.

## 4. The central Primorial / Wave OMC construction

Fix an even target

\\[ E=2M \\]

and a primorial frame \\(W\\).

For a lower-endpoint coordinate

\\[ L=jW+a,\qquad0\le a\<W, \\]

define its complement

\\[ \boxed{ U=E-jW-a. } \\]

Their sum is always

\\[ \boxed{L+U=E.} \\]

The primorial Wave carries both endpoints' residues.

For every prime \\(p\mid W\\),

\\[ L\equiv a\pmod p \\]

and

\\[ U\equiv E-a\pmod p. \\]

Therefore the modular state of the pair over the entire Prefix generator alphabet is determined by the two residues

\\[ \boxed{(a,E-a)\pmod W.} \\]

### 4.1 The paired acceptable Prefix Coset

Define

\\[ \boxed{ \mathcal A_W(E)= \left\\{ a\in\\{0,\ldots,W-1\\}: \gcd(a,W)=1,\ \gcd(E-a,W)=1 \right\\}. } \\]

This is the complete raw paired-acceptable residue set for the chosen primorial generator family.

At a prime \\(p\mid W\\), the two forbidden classes are

\\[ a\equiv0\pmod p \\]

and

\\[ a\equiv E\pmod p. \\]

They coincide precisely when \\(p\mid E\\).

Define

\\[ \boxed{ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} } \\]

The number of allowed residues modulo \\(p\\) is therefore \\(p-\nu_p(E)\\).

CRT gives the central paired Primorial / Wave theorem:

\\[ \boxed{ |\mathcal A_W(E)| = \prod\_{p\mid W}\bigl(p-\nu_p(E)\bigr). } \\]

Status: Universal arithmetic for every even target \\(E\\) and every squarefree primorial frame \\(W\\).

The reviewed Lean lineage includes `CRTFiniteProductCount`, `PrimeGeneratorCRT`, `CRTCanonicalBlock`, and `CRTOffsetSemantics`.

### 4.2 The mirrored radius version

In MUR, write

\\[ L=M-R,\qquad U=M+R. \\]

The two forbidden classes are

\\[ \boxed{ R\equiv M\pmod p,\qquad R\equiv-M\pmod p. } \\]

The reflection \\(L=M-R\\) converts the lower-endpoint residues \\(\\{0,E\\}\\) into the radius residues \\(\\{M,-M\\}\\).

Both descriptions have the same local collision count \\(\nu_p(E)\\) and the same CRT cardinality.

This is the exact connection between Primorial / Wave OMC and Goldbach Shears.

## 5. The new-prime Wave interference theorem

Suppose a primorial frame \\(W\\) has already incorporated a finite set of prime generators.

Let \\(q\\) be a new prime with

\\[ \gcd(q,W)=1. \\]

Choose an old paired-acceptable residue \\(a\in\mathcal A_W(E)\\).

Its absolute Wave positions are

\\[ L_j=jW+a,\qquad U_j=E-jW-a. \\]

The new prime \\(q\\) creates two possible divisibility events:

\\[ q\mid L_j, \qquad q\mid U_j. \\]

Since \\(W\\) is invertible modulo \\(q\\), both can be solved exactly.

### 5.1 Lower and upper strike phases

For the lower endpoint,

\\[ q\mid jW+a \\]

precisely when

\\[ \boxed{ j\equiv-aW^{-1}\pmod q. } \\]

For the upper endpoint,

\\[ q\mid E-jW-a \\]

precisely when

\\[ \boxed{ j\equiv(E-a)W^{-1}\pmod q. } \\]

Define

\\[ \boxed{ \alpha_q(a)=-aW^{-1}\pmod q, \qquad \beta_q(a)=(E-a)W^{-1}\pmod q. } \\]

Their phase separation is

\\[ \boxed{ \beta_q(a)-\alpha_q(a) \equiv EW^{-1}\pmod q. } \\]

This separation is independent of the selected old residue \\(a\\).

It depends on the even target \\(E\\), the previous frame \\(W\\), and the new prime \\(q\\).

### 5.2 Exact phase-collision rule

The phases coincide when

\\[ q\mid E. \\]

Therefore the number of new-prime strike phases is

\\[ \nu_q(E)= \begin{cases} 1,&q\mid E,\\\ 2,&q\nmid E. \end{cases} \\]

In one complete quotient orbit \\(j=0,\ldots,q-1\\), the number of surviving lifts is

\\[ \boxed{ q-\nu_q(E). } \\]

Hence

\\[ \boxed{ |\mathcal A\_{qW}(E)| = |\mathcal A_W(E)|\bigl(q-\nu_q(E)\bigr). } \\]

This identity follows from the exact \\(q\\)-to-one lifting of old residue classes and CRT.

Status: Universal arithmetic, for every admissible \\(E,W,q\\).

### 5.3 The 5-cycle and 7-cycle rules

This gives the precise modular relationship behind the previously discussed successive-prime interference.

Start with

\\[ W=6=2\cdot3. \\]

For a fixed old residue \\(a\\), adding modulus 5 produces a complete phase orbit of five successive Wave indices.

Each endpoint-divisibility phase occurs once in that five-index orbit. For the paired filter:

\\[ \boxed{ 5-\nu_5(E)= \begin{cases} 4,&5\mid E,\\\ 3,&5\nmid E. \end{cases} } \\]

Adding modulus 7 gives

\\[ \boxed{ 7-\nu_7(E)= \begin{cases} 6,&7\mid E,\\\ 5,&7\nmid E. \end{cases} } \\]

Thus an individual endpoint's 7-strike on a fixed 6-Wave channel recurs every seventh Wave index, while the paired channel has one or two 7-strike phases within that period.

The entire pattern then combines into the longer primorial frame through CRT.

### 5.4 The nested wheel sequence

Prime-generator expansion

1. Mod 6: primes 2 and 3. Odd candidates lie in the classes \\(6k\pm1\\).
2. Mod 30: adds prime 5. Each old residue has five lifts and a new 5-phase elimination schedule.
3. Mod 210: adds prime 7. Each previous residue has seven lifts and the corresponding 7-phase schedule.
4. Mod 2,310: adds prime 11. The complete paired survivor population is multiplied by \\(11-\nu\_{11}(E)\\).

Each stage retains the complete earlier prime-modular pattern and refines it by the next prime's residue classes.

The sequence continues through arbitrarily large prime cutoffs.

## 6. Worked example: \\(E=100\\), primorial frame \\(W=30\\)

Let

\\[ E=100,\qquad M=50, \\]

and choose

\\[ W=30=2\cdot3\cdot5. \\]

The paired raw-acceptable residue classes modulo 30 are

\\[ \boxed{ \mathcal A\_{30}(100)=\\{11,17,23,29\\}. } \\]

The CRT count confirms this:

\\[ \begin{aligned} |\mathcal A\_{30}(100)| &=(2-1)(3-2)(5-1)\\\ &=1\cdot1\cdot4\\\ &=4. \end{aligned} \\]

### 6.1 Physical Wave 0

The first complete residue block is \\([0,30)\\).

It contributes the lower coordinates

\\[ 11,\ 17,\ 23,\ 29. \\]

Their reflected upper endpoints are

\\[ 89,\ 83,\ 77,\ 71. \\]

### 6.2 Physical Wave 1

The next block is \\([30,60)\\).

Its raw repeated lower coordinates are

\\[ 41,\ 47,\ 53,\ 59. \\]

The physical lower-half boundary is \\(L\le50\\), so the retained positions are

\\[ 41,\ 47. \\]

The corresponding upper endpoints are

\\[ 59,\ 53. \\]

Thus the raw physically placed Prefix set is

\\[ \boxed{ \\{11,17,23,29,41,47\\}. } \\]

### 6.3 The prime-self correction

The prime endpoint \\(L=3\\) belongs to the legal physical carrier.

Its divisibility by 3 is its terminal prime-self coordinate. Its upper complement is 97, which is prime.

Therefore the proper Prefix construction includes the rescued coordinate 3, giving

\\[ \boxed{ \\{3,11,17,23,29,41,47\\}. } \\]

This is the exact proper Prefix population for the selected prime stages 2, 3, and 5.

### 6.4 Higher-prime Flicker

Now add \\(q=7\\).

The raw Prefix coordinate \\(L=23\\) has complement

\\[ 100-23=77=7\cdot11. \\]

Its upper endpoint is struck by the new prime 7.

The other six displayed positions give the Goldbach pairs

\\[ \boxed{ \begin{aligned} 100&=3+97\\\ &=11+89\\\ &=17+83\\\ &=29+71\\\ &=41+59\\\ &=47+53. \end{aligned} } \\]

All six are prime–prime pairs. Their witness status is determined by complete endpoint factorization and agrees with the staged OMC analysis.

### 6.5 The quotient-orbit calculation at \\(a=11\\)

The inverse of 30 modulo 7 is 4, because

\\[ 30\equiv2\pmod7,\qquad2\cdot4\equiv1\pmod7. \\]

Thus

\\[ \alpha_7(11)\equiv-11\cdot4\equiv5\pmod7, \\]

\\[ \beta_7(11)\equiv(100-11)\cdot4\equiv6\pmod7. \\]

The two 7-strike phases are \\(j=5\\) and \\(j=6\\).

Therefore the \\(a=11\\) residue channel has five 7-clear lifts in its complete seven-index orbit.

The physical lower-half window samples the much shorter set \\(j=0,1\\), corresponding to \\(L=11,41\\).

This illustrates the distinction between a complete modular orbit count and the exact physical window count.

## 7. Exact physical clipping of primorial Waves

The complete CRT period gives a universal count, while a physical MUR target uses a specific interval.

For a residue \\(a\in[0,W)\\), define

\\[ L_j=jW+a. \\]

Inside a finite inclusive interval \\([L_0,L_1]\\), the number of integer placements is

\\[ \boxed{ F_W(L_0,L_1;a)= \left\lfloor\frac{L_1-a}{W}\right\rfloor - \left\lfloor\frac{L_0-1-a}{W}\right\rfloor. } \\]

For the canonical Goldbach lower half,

\\[ L_0=3,\qquad L_1=M, \\]

with odd endpoint parity.

Consequently the raw paired-acceptable physical population is obtained from

\\[ \boxed{ \sum\_{a\in\mathcal A_W(E)} F_W(3,M;a) } \\]

when the primorial includes the parity modulus 2.

The proper physical population also includes the qualifying prime-self rescue set.

### 7.1 Complete blocks plus remainder

Suppose a physical interval contains \\(b\\) complete primorial blocks and one final partial block.

Then its raw Prefix count has the exact form

\\[ \boxed{ N\_{\mathrm{raw}} = b\\,|\mathcal A_W(E)|+N\_{\mathrm{remainder}}. } \\]

The remainder depends on the interval's starting phase and length.

After the prime-self corrections,

\\[ \boxed{ N\_{\mathrm{proper}} = N\_{\mathrm{raw}}+N\_{\mathrm{rescue}}. } \\]

These relations are represented in the reviewed native `TrackA_ExactPlacedPrefix_v0_2_1` source.

The corresponding formulas use exact integer floors and finite-set cardinalities, so they remain valid for arbitrarily large numerical windows.

### 7.2 Period independence

Suppose two valid periods \\(W_1,W_2\\) are both multiples of every processed prime stage.

The exact placed Prefix population obtained with either period is the same finite physical set.

The reviewed theorem `exactPlacedCount_anchor_independent` formalizes this period-independence relationship under the native stage, window, and divisibility hypotheses.

This means a larger primorial or factorial frame can be used as a computational coordinate system while retaining the exact smaller-stage physical population.

## 8. Prime-power Waves and Exact Species

The primorial is squarefree, so its generator phases begin with first-power divisibility.

PrimeEX and Exact Species extend the same Wave geometry to higher prime powers.

For positive integer \\(X\\),

\\[ \boxed{ v_p(X)=a } \\]

records the exact exponent depth of prime \\(p\\).

For a moving Wave coordinate

\\[ X_j=jW+a_0 \\]

and prime \\(q\\) with \\(\gcd(q,W)=1\\),

\\[ \boxed{ q^k\mid X_j \iff j\equiv-a_0W^{-1}\pmod{q^k}. } \\]

The inverse here is taken modulo \\(q^k\\).

The exact-depth condition is

\\[ \boxed{ v_q(X_j)=k \iff q^k\mid X_j \ \land\ q^{k+1}\nmid X_j. } \\]

### 8.1 Prime-power phase hierarchy

For every prime \\(q\\), the zero-phase sets form a nested hierarchy:

\\[ \mathcal Z\_{q^{k+1}}\subseteq\mathcal Z\_{q^k}, \\]

where

\\[ \mathcal Z\_{q^k}=\\{X:q^k\mid X\\}. \\]

The exact-depth-\\(k\\) layer consists of the positions divisible by \\(q^k\\) whose valuation is precisely \\(k\\).

A fixed \\(q^k\\)-divisibility stripe repeats every \\(q^k\\) quotient indices when \\(W\\) is coprime to \\(q\\). Exact depth \\(k\\) is periodic with period \\(q^{k+1}\\).

### 8.2 General anchor modulus

For arbitrary positive \\(W,m\\), consider

\\[ Wj+a_0\equiv0\pmod m. \\]

Let

\\[ g=\gcd(W,m). \\]

The congruence has solutions precisely when

\\[ g\mid a_0. \\]

When compatible, division by \\(g\\) gives one quotient-index residue class modulo

\\[ \boxed{\frac mg.} \\]

This generalizes the new-prime Flicker law to composite moduli and prime powers sharing factors with the anchor.

It also provides the exact arithmetic rule needed to handle factorial anchors, where many small prime powers divide the frame.

### 8.3 Species-resolved Wave populations

Let \\(\lambda\\) be an exact exponent species.

For block \\(j\\), define

\\[ \boxed{ S\_{j,\lambda} = \\{a:0\le a\<W,\ \lambda(jW+a)=\lambda\\}. } \\]

Then

\\[ \boxed{ \\{jW,\ldots,(j+1)W-1\\} = \bigsqcup\_\lambda \\{jW+a:a\in S\_{j,\lambda}\\}, } \\]

with the separate unit and zero conventions where applicable.

This is an exact partition of each block by actual integer species.

The raw primorial residue mask repeats across blocks. The labelled Exact Species can change because higher primes and higher prime-power depths vary with the absolute integer.

This is the mathematical basis of the `PrimorialSpeciesFibers` and `PrimorialSpeciesWindows` work.

## 9. OMC first ownership across successive Waves

The raw primorial and higher-prime strike masks describe divisibility. OMC adds unique ownership of each actual composite.

For a composite integer \\(X\\), define

\\[ \boxed{\operatorname{owner}(X)=\operatorname{LPF}(X).} \\]

Its first owner \\(q\\) satisfies

\\[ \boxed{q^2\le X.} \\]

This square-root condition supplies the exact first-owner activation frontier.

### 9.1 Owner populations inside a Wave

Fix a factorial Wave width \\(A=N!\\) and a recurring Prefix-allowed relative-coordinate set \\(\mathcal U\\).

At Wave \\(j\\), define the actual integer positions

\\[ X\_{j,a}=jA+a,\qquad a\in\mathcal U. \\]

Let

\\[ D_q(j)= \\#\\{a\in\mathcal U: X\_{j,a}\text{ composite}, \operatorname{LPF}(X\_{j,a})=q\\}. \\]

The total first-owned composite population is

\\[ \boxed{ D_j=\sum_qD_q(j). } \\]

Under a complete divisor horizon, the surviving prime population is

\\[ \boxed{ M_j=|\mathcal U|-D_j. } \\]

The count \\(|\mathcal U|\\) is fixed across complete factorial Waves because the lower Prefix mask repeats.

The first-owner counts vary with the actual integer positions.

### 9.2 The signed OMC Flicker identity

Compare Wave \\(j\\) and Wave \\(j+h\\).

Define the net owner change

\\[ \boxed{ T\_{j,h}=D\_{j+h}-D_j. } \\]

Then

\\[ \boxed{ M\_{j+h}=M_j-T\_{j,h}. } \\]

Equivalently,

\\[ \boxed{ M\_{j+h}+D\_{j+h}=M_j+D_j=|\mathcal U|. } \\]

This is exact first-owner conservation across complete repeated Prefix frames.

The positivity condition at the later Wave is

\\[ \boxed{ T\_{j,h}\<M_j \iff M\_{j+h}>0. } \\]

This particular equation counts the declared one-sided population. The paired MUR version uses both endpoint conditions and the same underlying finite-set accounting.

### 9.3 Raw strikes, first ownership, and signed overlap

At a fixed coordinate \\(X\\), several primes may divide the integer.

For example,

\\[ X=3\cdot7\cdot11. \\]

Its raw prime-divisor incidence set is

\\[ \\{3,7,11\\}. \\]

Its canonical owner is

\\[ \operatorname{LPF}(X)=3. \\]

The first-owner ledger counts this composite once. The remaining prime incidences become overlap information.

If \\(B_q\\) denotes the raw proper strike set for prime \\(q\\), the first-owner stage set is

\\[ \boxed{ F_q=B_q\setminus\bigcup\_{p\<q}B_p. } \\]

The disjoint union satisfies

\\[ \boxed{ \bigcup_qB_q=\bigsqcup_qF_q. } \\]

Thus

\\[ \boxed{ \left|\bigcup_qB_q\right|=\sum_q|F_q|. } \\]

This identity is valid over any finite, consistently defined physical candidate population.

The Exact Species of each blocked coordinate gives a finer label identifying semiprimes, prime squares, squarelike composites, cubes, and higher multiplicative species.

## 10. Raw Flicker, same-owner return, and the square frontier

The October 3 Wave reference distinguishes a periodic raw prime phase from the actual first-owner state.

### 10.1 Higher-prime return period

Let \\(A=N!\\) and \\(q>N\\) be prime.

Since \\(\gcd(A,q)=1\\),

\\[ q\mid jA+a \\]

holds at one quotient-index class modulo \\(q\\):

\\[ \boxed{ j\equiv-aA^{-1}\pmod q. } \\]

If the same relative coordinate is struck by \\(q\\) at Wave indices \\(j\\) and \\(j+h\\), then

\\[ q\mid hA. \\]

Therefore

\\[ \boxed{q\mid h.} \\]

The raw \\(q\\)-phase has exact period \\(q\\) across these factorial Wave indices.

At a return, the actual coordinate can also have a smaller prime contributor. The first-owner state is obtained by selecting the least active proper prime divisor.

### 10.2 Square-frontier activation

A prime \\(q\\) first becomes eligible to own a composite at

\\[ \boxed{X=q^2.} \\]

In a Wave interval

\\[ [jA,(j+1)A), \\]

a composite owner must satisfy

\\[ \boxed{q^2<(j+1)A.} \\]

Hence primes newly reaching their square frontier between neighboring Waves lie in the range

\\[ \boxed{ jA\<q^2\le(j+1)A. } \\]

The corresponding real square-root interval is

\\[ \boxed{ \sqrt{jA}\<q\le\sqrt{(j+1)A}. } \\]

Its width is

\\[ \boxed{ \sqrt{(j+1)A}-\sqrt{jA} = \frac{\sqrt A}{\sqrt{j+1}+\sqrt j}. } \\]

This width decreases with the Wave index \\(j\\).

The formula is an exact universal geometric identity, and the actual activated-owner count is obtained by counting primes in the corresponding interval.

### 10.3 Net drift and physical turnover

Let \\(S_j\\) be a finite set of surviving relative coordinates in Wave \\(j\\).

Define

\\[ L_j=|S_j\setminus S\_{j+1}| \\]

and

\\[ G_j=|S\_{j+1}\setminus S_j|. \\]

Then

\\[ \boxed{ |S\_{j+1}|+L_j=|S_j|+G_j. } \\]

The net change is

\\[ \boxed{ |S\_{j+1}|-|S_j|=G_j-L_j. } \\]

The total coordinate turnover is

\\[ \boxed{ |S_j\triangle S\_{j+1}|=G_j+L_j. } \\]

These give two independent quantitative measures of Flicker: net population change and the number of relative coordinates changing status.

Both are useful for the signed owner ledgers and physical continuance research.

Source: [Modular Wave, Shears, Rays, and Flicker Reference — October 3](https://drive.google.com/file/d/1bkiizM7mbGum4QKQ9L2_IhzE-OTSyg2y/view?utm_source=chatgpt.com).

## 11. Primorial / Wave OMC as a topology

The modular construction admits several precise mathematical topologies. They provide complementary ways of describing residue neighborhoods, Wave transport, and increasing prime-generator resolution.

### 11.1 The finite additive CRT space

For primorial \\(W\\), define

\\[ \boxed{ G_W=\mathbb Z/W\mathbb Z. } \\]

CRT supplies an additive-group isomorphism

\\[ \boxed{ G_W\cong \prod\_{p\mid W}\mathbb Z/p\mathbb Z. } \\]

Every position has a modular signature

\\[ \bigl(X\bmod p\bigr)\_{p\mid W}. \\]

Each prime coordinate contributes its own local residue state.

The paired OMC filter is the product of local conditions

\\[ a_p\in (\mathbb Z/p\mathbb Z)\setminus\\{0,E\bmod p\\}. \\]

Thus

\\[ \boxed{ \mathcal A_W(E) \cong \prod\_{p\mid W} \left((\mathbb Z/p\mathbb Z)\setminus\\{0,E\bmod p\\}\right). } \\]

This gives the CRT product formula directly.

### 11.2 Coset geometry

For a modulus \\(d\\), the integers satisfying

\\[ X\equiv a\pmod d \\]

form the additive congruence coset

\\[ \boxed{ a+d\mathbb Z. } \\]

A primorial paired-acceptable pattern is a finite union of these cosets modulo \\(W\\).

Each acceptable residue \\(a\\) generates the infinite arithmetic Ray

\\[ \boxed{ a+W\mathbb Z. } \\]

The physical Goldbach window intersects these Rays with a finite lower-half interval.

This is an exact set-theoretic and topological interpretation of the Wave construction.

### 11.3 The primorial tower

Every primorial extension

\\[ W\_{n+1}=P\_{n+1}W_n \\]

has a natural reduction map

\\[ \boxed{ \pi\_{n+1,n}: \mathbb Z/W\_{n+1}\mathbb Z \longrightarrow \mathbb Z/W_n\mathbb Z. } \\]

Each old residue has \\(P\_{n+1}\\) lifts.

For a paired-acceptable old residue, exactly

\\[ P\_{n+1}-\nu\_{P\_{n+1}}(E) \\]

of these lifts remain paired-acceptable at the next prime stage.

Therefore the full Primorial / Wave OMC system has an exact finite-stage refinement structure:

\\[ \boxed{ \mathcal A\_{W\_{n+1}}(E) \longrightarrow \mathcal A\_{W_n}(E). } \\]

Every fiber of this reduction has the same cardinality

\\[ P\_{n+1}-\nu\_{P\_{n+1}}(E). \\]

This is a useful topology for studying repeated subdivision, modular refinement, and exact loss of residue classes.

### 11.4 The profinite limit

The compatible tower of residue rings has an inverse-limit interpretation.

The classical profinite integers are

\\[ \widehat{\mathbb Z} = \varprojlim\_{m\ge1}\mathbb Z/m\mathbb Z. \\]

The primorial tower provides a squarefree-modulus subsystem. Its limit can be identified with

\\[ \boxed{ \prod\_{p\in\mathbb P}\mathbb Z/p\mathbb Z. } \\]

This space records one residue coordinate at every prime.

The full profinite integer space additionally records compatible residues at all prime-power levels.

The primorial paired filters define finite-cylinder conditions, and those cylinders form clopen sets in their corresponding profinite spaces.

The Omega and PrimeEX extensions refine these cylinders by incorporating higher prime powers.

### 11.5 Reflection as a topological involution

For fixed \\(E\\), define

\\[ \rho_E(a)=E-a. \\]

Then

\\[ \boxed{ \rho_E(\rho_E(a))=a. } \\]

This is an affine involution of the additive residue space.

It exchanges lower and upper complementary coordinates and preserves paired acceptability:

\\[ \boxed{ a\in\mathcal A_W(E) \iff E-a\in\mathcal A_W(E). } \\]

The map gives a precise topological representation of MUR's complementary reflection symmetry.

On the physical lower half, the endpoints are oriented by \\(L\le U\\); the underlying full modular frame retains the reflection symmetry.

### 11.6 A fibered Wave topology

A convenient full Wave state is

\\[ \boxed{ (j,a,\mathbf r,\mathbf Q,\mathcal E(X),O(X)), } \\]

where

\\[ X=jW+a. \\]

Its components are:

- Wave index \\(j\\);
- primorial residue \\(a\\);
- selected modular residue vector \\(\mathbf r\\);
- corresponding quotient vector \\(\mathbf Q\\);
- Exact Species exponent profile \\(\mathcal E(X)\\);
- active obstruction-owner set \\(O(X)\\).

Projection onto \\(a\\) gives the repeating Prefix class.

Projection onto \\(j\\) gives the Wave position.

Projection onto \\(\mathcal E(X)\\) gives the actual multiplicative species.

Projection onto \\(O(X)\\) gives the proper obstruction structure.

A topology can be placed on this dependent state through congruence cylinders and the finite-stage prime-power refinement maps.

This is a mathematically explicit extension of the project's 5iBER indexed-bundle interpretation.

## 12. The OMC prime-source ledger inside the Primorial Wave

The original Omega-Modular-Complement research uses a source-prime population rather than the entire physical paired population.

Fix

\\[ E=2M \\]

and define strict lower prime sources

\\[ \boxed{ P_E=\\{s\text{ odd prime}:3\le s\<M\\}. } \\]

The upper complement is

\\[ c=E-s. \\]

Let

\\[ K(E)=|P_E|. \\]

Let \\(G(E)\\) count source primes with prime complements.

For each prime owner \\(q\\), define

\\[ \boxed{ H_q(E)= \\#\\{s\in P_E: E-s\text{ composite},\ \operatorname{LPF}(E-s)=q\\}. } \\]

Then

\\[ \boxed{ K(E)=G(E)+\sum_qH_q(E). } \\]

At owner cutoff \\(t\\),

\\[ \boxed{ R_t(E)=G(E)+\sum\_{q>t}H_q(E). } \\]

At the complete square-root horizon,

\\[ \boxed{R_t(E)=G(E)} \\]

whenever \\(t\\) contains every possible composite complement owner in the population.

The midpoint diagonal is added once when \\(M\\) is prime.

### 12.1 Primorial owner refinement

Let the processed prime set be

\\[ \mathcal P_W=\\{p:p\mid W\\}. \\]

The source-prime complements can be separated into:

1. Prime complements.
2. Composite complements with LPF in \\(\mathcal P_W\\).
3. Composite complements with LPF beyond the primorial cutoff.

Their exact disjoint cardinality identity is

\\[ \boxed{ K(E) = G(E)+ \sum\_{q\mid W}H_q(E)+ \sum\_{\substack{q\text{ prime}\\\q\nmid W}}H_q(E). } \\]

For a primorial, the final sum ranges over owner primes greater than the cutoff prime.

This organizes the original OMC first-owner ledger by primorial stage.

### 12.2 Physical paired ownership

The complete physical radius universe is

\\[ \mathcal R_M= \\{R:0\le R\le M-3,\ R\not\equiv M\pmod2\\}. \\]

A prime stage \\(q\\) gives proper lower and upper obstruction sets

\\[ \mathcal B_q^L = \\{R:q\mid L_R,\ q\<L_R\\}, \\]

\\[ \mathcal B_q^U = \\{R:q\mid U_R,\ q\<U_R\\}. \\]

The actual paired obstruction stage is

\\[ \boxed{ \mathcal B_q= \mathcal B_q^L\cup\mathcal B_q^U. } \\]

Assigning the first active stage to each blocked physical radius yields disjoint physical loss populations.

This gives the exact paired first-owner balance

\\[ \boxed{ |\mathcal R_M| = |\mathcal G_M| + \sum_q|\mathcal F_q^{\mathrm{phys}}|, } \\]

where \\(\mathcal G_M\\) is the prime–prime witness-radius population and \\(\mathcal F_q^{\mathrm{phys}}\\) is the disjoint first physical obstruction set at stage \\(q\\).

The paired stage examines both endpoints; the OMC source stage examines the complement of an already selected prime source. The two are connected by restricting the physical carrier to its prime-lower subset.

## 13. Primorial Waves, TDM/PDM, and exact discrete phase counts

The October 25 TDM/PDM research supplies a complementary computational representation of the same arithmetic geometry.

For an even target \\(E\ge6\\), index the lower odd endpoints by

\\[ \boxed{ x_t=2t+1, \qquad 1\le t\le K(E)=\left\lfloor\frac{E-2}{4}\right\rfloor. } \\]

Their complements are

\\[ y_t=E-x_t. \\]

For odd prime \\(q\\), lower and upper divisibility occur at two slot phases.

The lower phase is

\\[ \boxed{ c_q^+\equiv-2^{-1}\pmod q. } \\]

The upper phase is

\\[ \boxed{ c_q^-(E)\equiv(E-1)2^{-1}\pmod q. } \\]

Their difference is

\\[ \boxed{ c_q^-(E)-c_q^+ \equiv M\pmod q. } \\]

Therefore the phase classes coincide when \\(q\mid E\\).

### 13.1 Exact truncated phase occupancy

Write

\\[ K=bq+r,\qquad0\le r\<q. \\]

Represent the phase class by \\(c\in\\{1,\ldots,q\\}\\), with \\(c=q\\) corresponding to zero residue.

The exact number of indices in that phase is

\\[ \boxed{ H(K,q,c)= \left\lfloor\frac Kq\right\rfloor + \mathbf1\_{c\le r}. } \\]

The indicator is the finite-window remainder correction, called the pulse-stuffing bit in the TDM research.

This formula retains the exact one-position surplus created when the physical interval ends partway through a modular cycle.

The full per-prime raw occupancy is obtained by adding the two phase counts when they are distinct, or taking their common single-phase count when they coincide.

### 13.2 Weighted cyclic Shear operator

The October 25 work also defines an exact linear encoding of modular phase transport.

For modulus \\(m\\), let \\(e_r\\) denote the basis vector at residue \\(r\\). Define

\\[ \boxed{ T_m(z)e_r = z^{\lfloor(r+1)/m\rfloor} e\_{(r+1)\bmod m}. } \\]

Then

\\[ \boxed{ T_m(z)^h e_r= z^{\lfloor(r+h)/m\rfloor} e\_{(r+h)\bmod m}. } \\]

In particular,

\\[ \boxed{T_m(z)^m=zI.} \\]

The exponent of \\(z\\) records the exact quotient carry.

This is a research-stage computational representation of the established quotient/residue Shear law, designed for sparse phase transport and modular-channel evaluation.

Source: .

## 14. Primorial / Wave OMC and prime-anchor continuance

The October 23 prime-anchor research supplies a related continuance formulation.

Let

\\[ p\<q \\]

be consecutive odd primes, and write

\\[ M=p+t,\qquad0\le t\<q-p. \\]

The associated even targets are

\\[ E_t=2(p+t). \\]

Throughout this interval, the eligible lower prime-source alphabet is the fixed set

\\[ \boxed{ \mathcal P_p= \\{a\text{ odd prime}:3\le a\le p\\}. } \\]

The moving complement is

\\[ \boxed{ b_t(a)=2(p+t)-a. } \\]

Thus the lower prime labels remain fixed while the upper modular phases advance.

### 14.1 The moving modular survivor set

For an interior midpoint, \\(0\<t\<q-p\\), define

\\[ \boxed{ C_p(t)= \left\\{ a\in\mathcal P_p: a\not\equiv2(p+t)\pmod r \ \text{for every odd prime }r\le p \right\\}. } \\]

The reviewed arithmetic establishes

\\[ \boxed{ G(2(p+t))=|C_p(t)| } \\]

for interior midpoints.

The key bound is that the upper complement lies between \\(p\\) and \\(p^2\\), so its complete composite-divisor test lies within the prime-generator alphabet up to \\(p\\).

At \\(t=0\\), the prime diagonal \\(p+p\\) supplies the anchor witness and is included through its prime-self correction.

This is an exact source-to-physical modular equivalence for every interval between consecutive odd prime anchors.

### 14.2 The forced witness-radius floor

For an interior midpoint \\(M=p+t\\), every prime lower endpoint satisfies \\(a\le p\\).

Its radius is

\\[ R=M-a. \\]

Therefore every Goldbach witness radius satisfies

\\[ \boxed{ R\ge t. } \\]

When a least witness radius is defined,

\\[ \boxed{ K\_{\min}(2(p+t))\ge t. } \\]

Equality occurs when the lower prime \\(p\\) itself pairs with the prime complement \\(p+2t\\).

This is a universal conditional placement law.

### 14.3 ESR6 source-preserving transport

The exact source-preserving transport is

\\[ \boxed{ (M,R)\mapsto(M+1,R+1). } \\]

It keeps the lower endpoint fixed:

\\[ (M+1)-(R+1)=M-R, \\]

and advances the upper endpoint by two:

\\[ (M+1)+(R+1)=M+R+2. \\]

Within consecutive-prime intervals, the prime-source alphabet remains fixed.

The signed witness ledger therefore has the form

\\[ \boxed{ G(E+2)+\mathrm{Loss}\_E = G(E)+\mathrm{Gain}\_E } \\]

on interior transitions, with the appropriate endpoint entrant at the next prime anchor.

This gives a direct relationship between moving OMC modular phases and ESR6 signed physical turnover.

The quantified continuance objective is

\\[ \boxed{ |C_p(t)|\ge1 \quad \text{for every consecutive-prime interval and every admissible }t. } \\]

The anchor case \\(t=0\\) is supplied by \\(p+p\\). The research-stage strict-capacity task is to establish the positive survivor count throughout the interior of every interval.

Source: [Prime Anchor Continuance and ESR6 Turnover, October 23](https://drive.google.com/file/d/11yHs2PTH1x1uIgh-VUJodZeVy9qsoOockZPxVWSe9qA/view?utm_source=chatgpt.com).

## 15. Other mathematical applications

### 15.1 Twin-prime and fixed-gap Waves

For fixed even gap \\(h\\), study

\\[ X,\qquad X+h. \\]

At prime modulus \\(p\\), the forbidden residues are

\\[ X\equiv0,\qquad X\equiv-h\pmod p. \\]

They coincide when \\(p\mid h\\).

The complete paired acceptable count modulo primorial \\(W\\) is therefore

\\[ \boxed{ \prod\_{p\mid W} \left(p-\nu_p(h)\right), } \\]

where

\\[ \nu_p(h)= \begin{cases} 1,&p\mid h,\\\ 2,&p\nmid h. \end{cases} \\]

For twin-prime spacing \\(h=2\\), this gives the corresponding exact finite-wheel count.

The higher-prime quotient-orbit and physical clipping formulas extend with the fixed target sum \\(E\\) replaced by the fixed difference \\(h\\).

### 15.2 Higher prime tuples

For offsets \\(h_1,\ldots,h_k\\), the tuple

\\[ X+h_1,\ldots,X+h_k \\]

has, at modulus \\(p\\), a certain number \\(\nu_p\\) of distinct forbidden residue classes.

For squarefree primorial \\(W\\), the complete-wheel acceptable tuple population is

\\[ \boxed{ \prod\_{p\mid W}(p-\nu_p). } \\]

This is a universal CRT identity for any fixed finite offset pattern.

### 15.3 Fibonacci modular Waves

For every fixed positive modulus \\(W\\), Fibonacci numbers satisfy a periodic modular recurrence because the ordered state

\\[ (F_n\bmod W,F\_{n+1}\bmod W) \\]

ranges over a finite state space and advances by an invertible recurrence.

Thus Fibonacci residues have a periodic Wave structure modulo every primorial.

The project’s Fibonacci Exact Species research adds prime-specific valuation laws, such as

\\[ \boxed{ v_2(F\_{6k})=3+v_2(k). } \\]

Together, modular Fibonacci periodicity and Exact Species valuation rules give a way to study prime-power activation in selected recurrence subsequences.

### 15.4 Fourier analysis of primorial cells

Every finite primorial residue mask can be represented by a function on

\\[ \mathbb Z/W\mathbb Z. \\]

Let

\\[ f_E(a)=\mathbf1\_{a\in\mathcal A_W(E)}. \\]

Its finite Fourier coefficients are

\\[ \boxed{ \widehat f_E(k)= \sum\_{a=0}^{W-1} f_E(a)e^{-2\pi ika/W}. } \\]

The zero-frequency coefficient is

\\[ \boxed{ \widehat f_E(0)=|\mathcal A_W(E)|. } \\]

Fourier inversion reconstructs the exact paired modular mask from the finite coefficient family.

This supplies an additional mathematical route for studying phase correlations, overlap patterns, and interval-placement sums.

### 15.5 Exact Species and square/cube Wave frontiers

For a fixed physical upper bound \\(X\\), the bound

\\[ p^k\le X \\]

determines the active numerical range for prime-power species of depth \\(k\\).

In a moving Wave interval, the threshold at \\(p^k\\) marks the first eligibility of the corresponding pure power.

For a composite with LPF \\(p\\),

\\[ \boxed{ p^{\Omega(n)}\le n. } \\]

These two formulas create exact species-dependent Wave horizons.

They can be combined with the first-owner square frontier, primorial stage, and CRT phase to classify eligible composite obstruction types before calculating their actual positions.

### 15.6 Exact signed capacity

On a physical population \\(S\\), let \\(B_q\\) be the proper prime-obstruction sets.

Then the prime–prime population satisfies

\\[ \boxed{ |\mathcal G| = |S|-\left|\bigcup_qB_q\right|. } \\]

Equivalently, using disjoint first owners,

\\[ \boxed{ |\mathcal G|+\sum_q|F_q|=|S|. } \\]

The Primorial / Wave structure supplies the raw CRT stage populations, exact complete-block counts, and clipped residual placements.

Exact Species and the LPF ledger supply actual occupied composite classes.

ESR6 supplies the signed transport between targets.

These components are the arithmetic inputs for a target-specific strict-capacity inequality or an anchor-continuance theorem.

## 16. Arithmetic status and verification record

The reviewed records distinguish infinite arithmetic identities from finite computations and conditional receiving theorems.

| Mathematical result                        | Status                                                         | Domain                                                |
| ------------------------------------------ | -------------------------------------------------------------- | ----------------------------------------------------- |
| Primorial recurrence and zero residues     | Universal arithmetic                                           | Every prime stage                                     |
| Totient population and new-prime lift      | Universal arithmetic                                           | Every squarefree primorial                            |
| Factorial-to-primorial block decomposition | Universal arithmetic                                           | Every positive factorial stage                        |
| Full quotient/residual Shear               | Universal arithmetic                                           | Every legal modulus and translation                   |
| Paired CRT product \\(\prod(p-\nu_p(E))\\) | Universal arithmetic; Lean-source verified                     | Every target and squarefree generator frame           |
| New-prime quotient orbit \\(q-\nu_q(E)\\)  | Universal arithmetic                                           | Every complete new-prime orbit                        |
| Exact clipped placement floor counts       | Universal arithmetic; Lean-source verified                     | Every legal finite interval                           |
| Proper prime-self rescue and placed Prefix | Lean-source verified                                           | Native processed-stage and physical-window hypotheses |
| Prime-power phase and exact-depth laws     | Universal arithmetic                                           | Every compatible prime-power modulus                  |
| LPF first-owner conservation               | Universal arithmetic; Lean-source verified                     | Every complete finite owner inventory                 |
| Signed Wave turnover                       | Universal finite-set identity                                  | Every pair of declared finite Wave populations        |
| Prime-anchor moving-mask equivalence       | Universal arithmetic                                           | Consecutive odd prime-anchor intervals                |
| Profinite and quotient-space topology      | Mathematical construction                                      | All compatible primorial stages                       |
| TDM/PDM and weighted transport encoding    | Arithmetic identities plus research-stage computational design | Declared modular and operator domains                 |

### 16.1 October 23 OMC / Wave verification

The S05 source-independent smoke campaign recorded:

Primorial / Wave / physical Prefix checks passed

# 11,015 / 11,015

Frames 6, 30, and 210; newly added primes 5, 7, and 11; even targets from 6 through 300.

The checks included complete CRT cardinalities, next-prime lifts, exact proper-rescue partitions, clipped-block placement, and whole-window reconstruction.

The separate S03 Full Modular / Ordered Coset campaign recorded

\\[ \boxed{266{,}436/266{,}436} \\]

passed assertions across its declared QR, complement-borrow, CRT, owner, and physically clipped test domains.

The earlier OMC owner census recorded 1,056 exactly evaluated targets, with maximum target \\(E=358{,}718\\), using its complete owner inventory.

### 16.2 Native Lean source interfaces

The October 23 reviews identify source-level implementations of:

- `CRTFiniteProductCount` and `PrimeGeneratorCRT` for complete CRT products;
- `CRTCanonicalBlock` and `CRTOffsetSemantics` for canonical residue realization;
- `PrimorialBlockTransfer` for repeated-block invariance;
- `FlickerPhysicalBridge` for Wave-to-MUR transport;
- `TrackA_ExactPlacedPrefix_v0_2_1` for clipped, corrected physical Prefix counts;
- `PrimorialSpeciesFibers` and `PrimorialSpeciesWindows` for actual species populations;
- the restricted physical frame and owner mass balances.

These reviewed source theorems are parameterized by their declared arithmetic and window hypotheses. The recorded host compilation and acceptance history belongs to the associated kernel checkpoints.

Sources: [S05 — OMC, Lighthouse, Primorial Prefix Cosets, and Physical Wave Lifts](https://drive.google.com/file/d/1_i4LXXeYTol2WoywGgH-sml7zWe6ecgx/view?utm_source=chatgpt.com) and [S03 — Full Modular OMC, Ordered Cosets, and Physical Transport](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com).

## 17. Complete mathematical synthesis

The entire Primorial / Wave OMC construction can be represented by the following sequence:

\\[ \boxed{ \begin{gathered} W_n=\prod\_{i=1}^{n}P_i\\\\[4pt] \Downarrow\\\\[4pt] \mathbb Z/W_n\mathbb Z \cong \prod\_{p\mid W_n}\mathbb Z/p\mathbb Z\\\\[4pt] \Downarrow\\\\[4pt] \mathcal A\_{W_n}(E) = \\{a:\gcd(a,W_n)=\gcd(E-a,W_n)=1\\}\\\\[4pt] \Downarrow\\\\[4pt] |\mathcal A\_{W_n}(E)| =\prod\_{p\mid W_n}(p-\nu_p(E))\\\\[4pt] \Downarrow\\\\[4pt] L=jW_n+a,\qquad U=E-L\\\\[4pt] \Downarrow\\\\[4pt] \alpha_q=-aW_n^{-1},\quad \beta_q=(E-a)W_n^{-1}\pmod q\\\\[4pt] \Downarrow\\\\[4pt] \text{Physical clipping and proper prime-self correction}\\\\[4pt] \Downarrow\\\\[4pt] \text{PrimeEX / Exact Species / LPF first ownership}\\\\[4pt] \Downarrow\\\\[4pt] L=M-R,\quad U=M+R,\quad LU=M^2-R^2\\\\[4pt] \Downarrow\\\\[4pt] \text{Exact owner capacity and signed witness transport}. \end{gathered} } \\]

Three identities summarize the structure.

The complete modular period:

\\[ \boxed{ |\mathcal A_W(E)| =\prod\_{p\mid W}(p-\nu_p(E)). } \\]

The next-prime Wave refinement:

\\[ \boxed{ |\mathcal A\_{qW}(E)| = (q-\nu_q(E))|\mathcal A_W(E)|. } \\]

The actual physical first-owner balance:

\\[ \boxed{ |\mathcal G_M|+\sum_q|\mathcal F_q^{\mathrm{phys}}| = |\mathcal R_M|. } \\]

The first two are universal CRT and periodicity theorems. The third is universal finite-set conservation after exact physical placement and canonical first ownership.

The essential research connection is that the primorial grid provides exact modular capacity, the Wave locates that capacity in integer space, and OMC determines its actual prime and composite realization.

The existing arithmetic and Lean work supplies the residue, quotient, CRT, clipping, species, and first-owner identities. The universal positive-survivor and uninterrupted anchor-continuance objectives can be expressed directly in these same physical coordinates, with their strict inequalities as the quantified theorem targets.
