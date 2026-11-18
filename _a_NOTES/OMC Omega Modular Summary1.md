# OMC — Omega-Modular-Complement

## 5UP / MUR / 5iBER: Mathematical structure, variations, topology, modular laws, and proof status

OMC stands for Omega-Modular-Complement. It is the 5UP framework for representing complementary integer pairs through their complete modular signatures, prime-factor structure, obstruction ownership, quotient geometry, and placement within an even target.

The historical research presents OMC both as a specialized prime-source complement procession and as an indexed fiber-space topology. Its subsequent development connects it to Ordered Cosets, primorial Waves, Rays, Shears, MUR, exact species, and the physical owner-capacity machinery.

The central construction begins with an even integer

\\[ E=2M \\]

and a complementary pair

\\[ \boxed{L+U=E.} \\]

The midpoint form is

\\[ \boxed{L=M-R,\qquad U=M+R.} \\]

OMC attaches modular and multiplicative information to these coordinates, allowing us to study how prime divisors obstruct a complement, how ownership changes, and how the same arithmetic structure appears in multiple coordinate systems.

The most important structural feature is that OMC keeps quotient information, modular phase, prime-factor multiplicity, complement symmetry, and physical position together.

### The principal OMC formulations

| Formulation          | Principal object                                | Purpose                                           |
| -------------------- | ----------------------------------------------- | ------------------------------------------------- |
| Original OMC         | Source prime and complementary integer          | Identify prime and composite complements          |
| Omega-signature OMC  | Prime-factor counts and powers                  | Classify multiplicative structure                 |
| Full Modular OMC     | Quotient, remainder, modular distance           | Preserve exact integer geometry                   |
| FiberSpace OMC       | Indexed source/complement fibers                | Relate multiple arithmetic processions            |
| Ordered Coset OMC    | Residue classes and first-owner fibers          | Organize modular obstruction and overlap          |
| Primorial / Wave OMC | Complete modular blocks and physical placements | Transport modular patterns across intervals       |
| MUR-coupled OMC      | Reflected midpoint endpoints                    | Analyze paired obstructions                       |
| Exact-Species OMC    | LPF, GPF, cofactor, exponent profile            | Classify composite complements and owner horizons |

These are closely related representations of a common arithmetic structure. Their precise domains and counting conventions are identified below.

## 1. The original Omega-Modular-Complement construction

Fix an even target \\(E=2M\\). Choose a source prime \\(s\\), generally from the lower half of the target, and define its complement:

\\[ \boxed{c_E(s)=E-s.} \\]

The historical canonical source convention includes

\\[ P_E^{\le}=\\{s\in\mathbb P:2\le s\le M\\}. \\]

The September 22 strict, off-diagonal formulation uses

\\[ \boxed{P_E=\\{s\in\mathbb P:3\le s\<M\\}.} \\]

The strict version isolates odd-prime source pairs and accounts for the midpoint diagonal separately.

### 1.1 The complement-owner set

For a complement \\(c\ge2\\), define

\\[ \boxed{ O(c)= \\{q\in\mathbb P:q^2\le c,\ q\mid c\\}. } \\]

This is the set of prime divisors within the complement's square-root range.

Its arithmetic classification is exact:

\\[ \boxed{O(c)=\varnothing\iff c\text{ is prime}.} \\]

For a composite complement, its least prime factor satisfies

\\[ \operatorname{LPF}(c)\le\sqrt c. \\]

Therefore the least prime factor always supplies an eligible obstruction owner.

### 1.2 The central modular law

The complement satisfies

\\[ c=E-s. \\]

For every positive modulus \\(q\\),

\\[ q\mid(E-s) \iff E\equiv s\pmod q. \\]

Thus

\\[ \boxed{ q\mid c_E(s) \iff s\bmod q=E\bmod q. } \\]

This is the fundamental OMC source-complement residue collision law.

It is valid for every integer target and source for which the complement is defined, and every positive modulus. Prime-modulus specialization supplies the owner interpretation.

### 1.3 First-owner classification

Every composite complement has a unique least prime factor. Define

\\[ \operatorname{owner}\_E(s)=\operatorname{LPF}(E-s) \\]

for composite complements.

The corresponding first-owner population is

\\[ H_q(E)= \\#\\{s\in P_E: E-s\text{ composite}, \operatorname{LPF}(E-s)=q\\}. \\]

Because the least prime factor is unique, these owner populations form disjoint classes.

Let

\\[ K(E)=|P_E| \\]

and

\\[ G(E)=\\#\\{s\in P_E:E-s\text{ prime}\\}. \\]

Then the exact conservation identity is

\\[ \boxed{ K(E)=G(E)+\sum_q H_q(E). } \\]

At an intermediate owner cutoff \\(t\\), define the remaining population

\\[ R_t(E)=K(E)-\sum\_{q\le t}H_q(E). \\]

Then

\\[ \boxed{ R_t(E)=G(E)+\sum\_{q>t}H_q(E). } \\]

These are universal arithmetic identities, valid for every even target with the stated finite source convention.

At a cutoff reaching all possible least prime factors, the remaining population equals the prime-complement population exactly.

### 1.4 Diagonal symmetry

The strict source range \\(s\<M\\) handles off-diagonal Goldbach pairs. The midpoint \\(M\\) supplies a separate diagonal indicator:

\\[ D(E)= \begin{cases} 1,&M\text{ prime},\\\ 0,&M\text{ composite or below the prime range}. \end{cases} \\]

The unoriented witness count is

\\[ \boxed{ W(E)=G(E)+D(E) =K(E)-\sum_q H_q(E)+D(E). } \\]

This creates a direct connection between OMC ownership accounting and the number of Goldbach representations.

The September 21 research architecture and September 22 OMC checkpoint establish the historical definitions and counting conventions. Sources: [5iBER / OMC Research Architecture](https://drive.google.com/file/d/1hc-nQZgZWIImKHmq_qrd18DUaxjJ8fEz/view?utm_source=chatgpt.com) and [MUR–OMC Research Checkpoint](https://drive.google.com/file/d/1tVZOUZxDqHY6eYaRCwNOTQIF6QGVa5Zb/view?utm_source=chatgpt.com).

## 2. OMC as a fiber-space topology

The original September 16 OMC construction is particularly important because it defines OMC as a dependent family of mathematical spaces, rather than a collection of numerical tests.

### 2.1 The fundamental fiber

The natural base coordinate is

\\[ \boxed{(E,s)} \\]

where \\(E\\) identifies the even target and \\(s\\) identifies an individual source prime.

Each source determines a complement

\\[ c=E-s. \\]

Attach the following information to that complement:

\\[ \mathcal F_E(s)= \left( c,\Sigma(c),\omega(c),\Omega(c), O(c),\operatorname{LPF}(c), \operatorname{GPF}(c) \right). \\]

Here \\(\Sigma\\) records modular states, \\(\omega\\) counts distinct prime factors, \\(\Omega\\) counts prime factors with multiplicity, and \\(O(c)\\) is the certified square-root owner set.

The complete indexed OMC construction is then represented by a dependent sum:

\\[ \boxed{ \mathcal X_E= \bigsqcup\_{s\in P_E} \\{s\\}\times\mathcal F_E(s). } \\]

This preserves the identity of every source, its complement, and all associated modular coordinates.

### 2.2 The hierarchical structure

Even-target base

\\(E=2M\\)

Indexed source fibers

\\((E,s),\quad s\in P_E\\)

Complementary states

\\(c=E-s\\)

Modular fibers

Quotients, residuals, phase, carries

Multiplicative fibers

LPF, GPF, valuations, exact species

Owner and obstruction topology

\\(O_E(s),\ H_q(E),\ \text{CRT cells}\\)

The fibers can be related in several different ways.

Target adjacency changes \\(E\\) through the even progression. Source adjacency moves between consecutive source primes. Modular adjacency follows the next phase or next zero-multiple. Owner adjacency follows the entry of successive prime obstructions. Wave adjacency translates a coordinate by a primorial period.

These relationships provide several geometrical descriptions of the same indexed arithmetic system.

### 2.3 An explicit topology from owner sets

A useful further mathematical construction is to order obstruction states by inclusion.

For an OMC source fiber, take its owner set \\(O_E(s)\\). Define

\\[ \mathcal F_1\preceq\mathcal F_2 \iff O(\mathcal F_1)\subseteq O(\mathcal F_2). \\]

This defines a preorder on fibers. Fibers with identical owner sets become equivalent, and the equivalence classes form a partially ordered set.

An Alexandrov topology can be placed on that poset by taking upward-closed collections as open sets.

The order then represents increasing obstruction information. A fiber with an empty owner set occupies the minimal obstruction stratum; a fiber with several owners lies in a richer intersection stratum.

This is an additional mathematically defined topological realization of OMC. The original OMC dependent-sum construction supplies the underlying indexed objects, while the order relation supplies a precise topological organization.

It also provides a direct way to study maximal owner-cover configurations and how their incidence patterns change between targets.

Source: [Original September 16 Omega-Modular-Complement methodology](https://drive.google.com/file/d/1GoqDeLCOQ01oitVaG9a4FKGtJPkDpSGE/view?utm_source=chatgpt.com).

## 3. Full Modular OMC: quotient, remainder, and defect geometry

This version connects OMC directly to the Full Modular Signature and the original 5UP modular lattice.

For every \\(N\ge0\\) and positive modulus \\(d\\), write

\\[ N=dQ_d(N)+r_d(N) \\]

where

\\[ Q_d(N)=\left\lfloor\frac Nd\right\rfloor, \qquad r_d(N)=N\bmod d. \\]

The full modular coordinate is

\\[ \boxed{C_d(N)=(Q_d(N),r_d(N)).} \\]

### 3.1 The original modular-distance variation

The historical OMC geometry introduced another representation:

\\[ \boxed{ \delta_d(N)=(d-r_d(N))\bmod d. } \\]

The corresponding coordinate is

\\[ \boxed{ \widetilde C_d(N)=(Q_d(N),\delta_d(N)). } \\]

Here \\(\delta_d(N)\\) is the forward distance to the next zero-modular position.

Both representations preserve exact divisibility:

\\[ \boxed{ r_d(N)=0\iff\delta_d(N)=0. } \\]

For a positive residual,

\\[ \delta_d(N)=d-r_d(N). \\]

Consequently, ordinary remainder and forward modular distance are complementary phase coordinates.

### 3.2 Example: the modular state of 35

Full modular coordinates of \\(N=35\\)

| Modulus | Quotient | Remainder | Forward distance |
| ------- | -------- | --------- | ---------------- |
| 2       | 17       | 1         | 1                |
| 3       | 11       | 2         | 1                |
| 5       | 7        | 0         | 0                |
| 7       | 5        | 0         | 0                |
| 11      | 3        | 2         | 9                |
| 13      | 2        | 9         | 4                |

At moduli 5 and 7, the zero states expose the two prime factors of 35. The quotient coordinates simultaneously expose its complementary factors.

### 3.3 Exact reconstruction and rebase

For a known modulus, the quotient and remainder reconstruct the integer:

\\[ \boxed{N=dQ+r.} \\]

Therefore a complete coordinate at modulus \\(d\\) can be transported to every other positive modulus \\(m\\):

\\[ C_d(N)\longrightarrow C_m(N). \\]

This is the basis of the native `qrDecode_qrEncode`, `qrEncode_injective`, and modular rebase results described in the October 23 source audit.

The construction is valid for arbitrarily large natural numbers.

### 3.4 Quotient bands

Fix \\(N\\). For a positive quotient \\(q\\), define

\\[ B_q(N)=\left\\{ d:\left\lfloor\frac Nd\right\rfloor=q \right\\}. \\]

The exact interval is

\\[ \boxed{ \left\lfloor\frac N{q+1}\right\rfloor \<d\le \left\lfloor\frac Nq\right\rfloor. } \\]

Its cardinality is

\\[ \boxed{ |B_q(N)|= \left\lfloor\frac Nq\right\rfloor- \left\lfloor\frac N{q+1}\right\rfloor. } \\]

These quotient bands provide the ordered horizontal strata of the OMC modular lattice.

In particular, the quotient-one band satisfies

\\[ \frac N2\<d\le N. \\]

This creates a distinguished self-coordinate at \\(d=N\\), where \\(Q=1\\) and the remainder is zero.

### 3.5 Reciprocal quotient rails

A further universal identity relates small and large modular coordinates.

Suppose

\\[ d^2\le N,\qquad N=dQ+r,\qquad 0\le r\<d. \\]

Then

\\[ \boxed{ C_d(N)=(Q,r),\qquad C_Q(N)=(d,r). } \\]

The shared remainder connects the two quotient rails.

For \\(N=35\\),

\\[ C_5(35)=(7,0), \qquad C_7(35)=(5,0). \\]

For a general \\(N\\), reciprocal rails also exist at positive remainders.

This is useful for the OMC topology because it associates lower divisor-space coordinates with upper quotient-space coordinates while preserving phase.

Source: [S03 Full Modular OMC and Ordered Cosets, October 23](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com).

## 4. OMC Rays, zero fibers, and factorial Lighthouse geometry

The modular lattice naturally produces Rays.

### 4.1 Zero-modular Rays

A zero-modular state satisfies

\\[ r_d(N)=0. \\]

Equivalently,

\\[ N=Qd. \\]

For a fixed quotient \\(Q=k\\), the zero positions lie along

\\[ \boxed{N=kd.} \\]

Zero-ray geometry in the \\((d,N)\\) plane

Schematic zero-ray geometry; axes are schematic. Each ray is the exact integer equation \\(N=Qd\\).

The ray \\(Q=1\\) is the self-modulus ray. The higher rays \\(Q=2,3,\ldots\\) are multiple rays.

When \\(d\\) is selected as \\(\operatorname{LPF}(N)\\), prime integers appear with \\(Q=1\\); composites appear with \\(Q\ge2\\).

### 4.2 The factorial Lighthouse

For

\\[ A=n!, \\]

every positive integer modulus \\(d\le n\\) divides \\(A\\).

Thus

\\[ \boxed{A\bmod d=0\qquad(1\le d\le n).} \\]

The factorial supplies a simultaneous zero-phase anchor across the complete lower-modulus family.

If an OMC modular diagonal is parameterized by

\\[ x=A+(m-p), \\]

then

\\[ x\bmod m=(A-p)\bmod m. \\]

At factorial moduli \\(m\le n\\),

\\[ \boxed{x\bmod m=(-p)\bmod m.} \\]

For \\(p\<m\le n\\), the remainder is \\(m-p\\), and the forward modular distance is \\(p\\).

This is the exact arithmetic behind the historical vertical fiber stack and diagonal Shear.

### 4.3 The primorial Lighthouse

For a prime \\(P_n\\), write

\\[ W=P_n\\#=\prod\_{q\le P_n,\ q\text{ prime}}q. \\]

Then

\\[ \boxed{W\bmod q=0\qquad(q\le P_n,\ q\text{ prime}).} \\]

The primorial gives the prime-modulus zero-phase anchor.

The factorial coordinates cover all lower integer moduli; the primorial coordinates cover the prime generators. Prime-power multiplicities remain represented in the full signature.

These two Lighthouse constructions are valid for every positive factorial index and every primorial index.

Source: [Original Geometry of Modular Signatures and OMC Fiber Space](https://drive.google.com/file/d/1vaPKhDL43LWLj9cjttQVEOS6o8qBI0-6/view?utm_source=chatgpt.com).

## 5. Reflected OMC and the complete modular rules for complementary pairs

For \\(E=L+U\\), let

\\[ L=dA+r,\qquad E=dQ+s \\]

with canonical remainders \\(0\le r,s\<d\\).

The upper complement \\(U=E-L\\) has the following quotient and remainder.

\\[ \boxed{ C_d(U)= \begin{cases} (Q-A,s-r),&r\le s,\\\ (Q-A-1,s+d-r),&r>s. \end{cases} } \\]

This is the exact OMC complement-borrow law.

It captures both the residual reflection and the quotient carry.

### 5.1 Complementary modular reciprocity

For any positive modulus \\(d\\),

\\[ \boxed{ L\bmod d+U\bmod d \equiv E\bmod d\pmod d. } \\]

In midpoint coordinates,

\\[ L=M-R,\qquad U=M+R, \\]

the modular phases become

\\[ \boxed{ L\equiv M-R,\qquad U\equiv M+R\pmod d. } \\]

The two endpoints are therefore complementary modular reflections around \\(M\\).

### 5.2 The paired zero rule

For a prime \\(p\\),

\\[ p\mid L\iff R\equiv M\pmod p \\]

and

\\[ p\mid U\iff R\equiv-M\pmod p. \\]

The raw paired obstruction classes are exactly

\\[ \boxed{R\equiv\pm M\pmod p.} \\]

They coincide when

\\[ p\mid 2M=E. \\]

Thus the number of distinct raw forbidden classes is

\\[ \boxed{ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} } \\]

For odd primes, \\(p\mid E\\) is equivalent to \\(p\mid M\\).

This is the OMC one-ray/two-ray collision rule.

### 5.3 Prime-power refinement

The same relationship extends to every prime power \\(p^j\\):

\\[ \boxed{ p^j\mid L\iff R\equiv M\pmod{p^j} } \\]

and

\\[ \boxed{ p^j\mid U\iff R\equiv-M\pmod{p^j}. } \\]

Let \\(v_p(E)\\) be the exponent of \\(p\\) in \\(E\\). The two residue classes coincide at depths

\\[ j\le v_p(E). \\]

Their exact distinct-class count is

\\[ \boxed{ \nu\_{p,j}(E)= \begin{cases} 1,&j\le v_p(E),\\\ 2,&j>v_p(E). \end{cases} } \\]

For example, \\(E=100\\) has \\(v_5(E)=2\\). The two mirrored classes coincide modulo 5 and 25, then separate modulo 125.

### 5.4 Common-divisor law

Because \\(U=E-L\\),

\\[ \boxed{ \gcd(L,U)=\gcd(L,E)=\gcd(U,E). } \\]

Therefore a prime divides both endpoints precisely when it divides the target and one endpoint.

This is especially useful for identifying midpoint collisions, common owners, and the coprime-radius subspace.

## 6. Ordered Coset OMC and CRT topology

The Ordered Coset development provides one of the most useful algebraic representations of OMC.

For a squarefree primorial \\(W\\), define

\\[ G_W=\mathbb Z/W\mathbb Z \\]

under addition.

Each prime modulus \\(p\mid W\\) has a projection

\\[ \pi_p:G_W\to\mathbb Z/p\mathbb Z \\]

and kernel

\\[ \operatorname{Ker}\_p=\ker\pi_p. \\]

The two paired obstruction classes are affine cosets:

\\[ \boxed{ \mathcal B_p(M)= (M+\operatorname{Ker}\_p) \cup (-M+\operatorname{Ker}\_p). } \\]

This is the additive-coset version of the mirrored OMC zero rule.

### 6.1 The complete paired CRT product

In lower-endpoint coordinates, the two forbidden classes modulo \\(p\\) are

\\[ L\equiv0,\qquad L\equiv E\pmod p. \\]

Define the raw paired-acceptable residues

\\[ \mathcal A_W(E)= \\{0\le a\<W:\gcd(a,W)=\gcd(E-a,W)=1\\}. \\]

CRT gives the exact cardinality

\\[ \boxed{ |\mathcal A_W(E)|= \prod\_{p\mid W}(p-\nu_p(E)). } \\]

This holds for every even target and every squarefree product of prime moduli.

The count has an exact algebraic derivation and appears in the documented Lean source sequence `CRTFiniteProductCount`, `PrimeGeneratorCRT`, and `CRTCanonicalBlock`.

### 6.2 Example: \\(E=100\\), \\(W=30\\)

Take

\\[ W=2\cdot3\cdot5=30. \\]

Since 2 and 5 divide 100, while 3 does, the local allowed counts are respectively

\\[ 2-1=1,\qquad 3-2=1,\qquad 5-1=4. \\]

Hence

\\[ \boxed{|\mathcal A\_{30}(100)|=4.} \\]

The complete raw surviving residues are

\\[ \boxed{\\{11,17,23,29\\}.} \\]

In the physical lower-half interval \\(3\le L\le50\\), the raw surviving positions are

\\[ \\{11,17,23,29,41,47\\}. \\]

The prime-self position \\(L=3\\) is restored by the proper-source correction, giving seven proper prefix survivors at this stage.

### 6.3 Intersections of obstruction cosets

For a finite set of primes \\(J\\), and a sign choice \\(\epsilon(p)\in\\{-1,+1\\}\\), define

\\[ \mathcal C\_{J,\epsilon}(M)= \\{R:R\equiv\epsilon(p)M\pmod p,\ \forall p\in J\\}. \\]

For distinct prime moduli, CRT identifies this set with an affine coset of

\\[ \operatorname{Ker}\_J= \bigcap\_{p\in J}\operatorname{Ker}\_p. \\]

Inside a complete \\(W\\)-period its cardinality is

\\[ \boxed{ |\mathcal C\_{J,\epsilon}|= \frac{W}{\prod\_{p\in J}p}. } \\]

This turns multi-prime owner overlaps into exactly countable modular cells.

The intersection structure is useful for Bonferroni accounting, first-owner classification, anti-shield coverage, and exact physical capacity.

Source: [S03 source-verified Ordered Cosets and CRT review](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com).

## 7. OMC Waves, Shears, Flicker, and absolute placement

Write a lower endpoint in primorial coordinates:

\\[ \boxed{L=jW+a,\qquad 0\le a\<W.} \\]

Here \\(a\\) is the residue phase, \\(j\\) the Wave index, and \\(W\\) the primorial period.

Its complement is

\\[ U=E-jW-a. \\]

For every prime \\(p\mid W\\),

\\[ L\bmod p=a\bmod p \\]

and

\\[ U\bmod p=(E-a)\bmod p. \\]

Thus the prefix modular pattern repeats exactly under translation by \\(W\\).

### 7.1 Fixed-target Wave Shear

At fixed \\(E\\),

\\[ (L,U)\mapsto(L+W,U-W). \\]

In midpoint coordinates,

\\[ R\mapsto R-W. \\]

The sum remains \\(E\\), while the endpoints and product move.

### 7.2 Higher-prime Flicker

Now introduce a prime \\(q\\) with \\(q\nmid W\\).

Because \\(W\\) is invertible modulo \\(q\\), the two forbidden Wave indices are

\\[ \boxed{\alpha_q(a)\equiv-aW^{-1}\pmod q} \\]

and

\\[ \boxed{\beta_q(a)\equiv(E-a)W^{-1}\pmod q}. \\]

These coincide exactly when \\(q\mid E\\).

Over a complete orbit of \\(q\\) Wave indices, the number of \\(q\\)-clear indices is therefore

\\[ \boxed{q-\nu_q(E).} \\]

This is a universal CRT lift identity.

It describes the periodic higher-prime Flicker that appears when a new owner modulus is introduced beyond the current primorial anchor.

### 7.3 Physical clipping

The actual Goldbach lower-half carrier uses

\\[ 3\le jW+a\le M \\]

with the odd-endpoint condition.

A complete CRT period can be counted algebraically; the actual physical interval is counted by intersecting those classes with its endpoints.

For an inclusive interval \\([u,v]\\), the number of placements of one residue \\(a\\) is

\\[ \boxed{ F_W(u,v;a)= \left\lfloor\frac{v-a}{W}\right\rfloor- \left\lfloor\frac{u-1-a}{W}\right\rfloor. } \\]

The floors are ordinary mathematical integer floors.

The total raw placement count is the sum over allowed residues, followed by the exact proper-prime endpoint correction.

This is the basis of the installed `TrackA_ExactPlacedPrefix` relationship between complete blocks, clipped remainder, and actual physical rows.

### 7.4 OMC as a moving topology

There are several distinct motions:

| Motion                         | Coordinate rule             | Preserved structure                  |
| ------------------------------ | --------------------------- | ------------------------------------ |
| Complete Wave translation      | \\(L\mapsto L+W\\)          | Prime-prefix residues modulo \\(W\\) |
| Fixed-\\(E\\) reflection Shear | \\((L,U)\mapsto(L+W,U-W)\\) | Endpoint sum                         |
| Source-preserving target Shear | \\((M,R)\mapsto(M+k,R+k)\\) | Lower endpoint \\(L\\)               |
| New-prime Flicker              | \\(j\mapsto j+1\pmod q\\)   | Exact higher-prime phase evolution   |
| Modulus rebase                 | \\(C_d(N)\mapsto C_m(N)\\)  | Underlying integer \\(N\\)           |

This supplies a dynamic representation of OMC across both fixed-target and changing-target processions.

Source: [S05 OMC Full Modular Signature, Primorial Prefix, and Waves](https://drive.google.com/file/d/1_i4LXXeYTol2WoywGgH-sml7zWe6ecgx/view?utm_source=chatgpt.com).

## 8. Omega OMC, PrimeEX, and Exact Species

The Omega component of OMC becomes more informative when attached to the full factorization.

For \\(c\ge2\\), write

\\[ c=\prod_p p^{e_p}. \\]

Then

\\[ \boxed{\omega(c)=\\#\\{p:e_p>0\\}} \\]

and

\\[ \boxed{\Omega(c)=\sum_p e_p.} \\]

The two coordinates distinguish distinct prime-support count from factor multiplicity.

### 8.1 Three related depths

| Coordinate      | Definition                       | Interpretation                 |
| --------------- | -------------------------------- | ------------------------------ |
| \\(\omega(c)\\) | Number of distinct prime factors | Support width                  |
| \\(\Omega(c)\\) | Sum of factor exponents          | Total multiplicative depth     |
| \\(d_E(s)\\)    | \\(\|O_E(s)\|\\)                 | Square-root-active owner depth |

For example,

\\[ 315=3^2\cdot5\cdot7 \\]

has

\\[ \omega(315)=3,\quad \Omega(315)=4,\quad |O(315)|=3. \\]

A semiprime \\(77=7\cdot11\\) has two distinct prime factors and one square-root-active owner, namely 7.

### 8.2 The six-field PrimeEX variation

The October 17–18 PrimeEX research describes

\\[ \operatorname{PrimeEX}(N,p)= (Q,r,eQ,er,eDepth,eMax), \\]

where

\\[ Q=\lfloor N/p\rfloor,\quad r=N\bmod p, \\]

\\[ eQ=\lfloor Q/p\rfloor,\quad er=Q\bmod p. \\]

The first four coordinates yield

\\[ \boxed{N=p^2eQ+p\\,er+r.} \\]

For prime \\(p\\), the power-depth coordinate is

\\[ eDepth(N,p)=v_p(N). \\]

This lets OMC retain both the modular phase and the complete prime-exponent information.

### 8.3 Complementary valuation law

For positive integers \\(L,U\\) with \\(E=L+U\\), let

\\[ a=v_p(L),\quad b=v_p(U),\quad t=v_p(E). \\]

Then

\\[ \boxed{a\ne b\Longrightarrow t=\min(a,b)} \\]

and

\\[ \boxed{a=b\Longrightarrow t\ge a.} \\]

This constrains the possible exponent depths of both complementary endpoints through the target's prime-exponent signature.

### 8.4 Cofactor modular inversion

Suppose a lower endpoint has the form

\\[ L=p^a c. \\]

For a prime \\(q\ne p\\), \\(p^a\\) has an inverse modulo \\(q\\).

Then

\\[ q\mid(E-L) \\]

is equivalent to

\\[ \boxed{ c\equiv E(p^a)^{-1}\pmod q. } \\]

This is an exact modular-placement rule for an upper-complement strike at an owner \\(q\\).

It is especially useful when \\(p^a\\) is the known lower-owner contribution and \\(c\\) is the remaining cofactor.

The corresponding square, cube, semiprime, and mixed-species strata can be built by restricting the PrimeEX exponent vector.

Source: [PrimeEX, Exact Species, Reciprocity, and OMC Bridges](https://drive.google.com/file/d/1WKvNnk3pj5QbpK5zGZa5PgigTupbJuIw/view?utm_source=chatgpt.com).

## 9. First ownership, redundant owners, and Bonferroni OMC

OMC has two complementary accounting methods.

Raw incidence counting records every obstruction prime attached to a complement. First-owner counting assigns each composite complement to its unique least prime factor.

For the strict prime-source population, first ownership gives the disjoint partition established in Section 1.

### 9.1 Inclusion-exclusion by active-owner depth

Let \\(U(E)\\) be the number of source fibers covered by at least one certified obstruction, and let \\(d(s)\\) be the number of active obstruction owners of source \\(s\\).

The fifth-order Bonferroni approximation \\(T_5(E)\\) satisfies

\\[ \boxed{ T_5(E)-U(E) = \sum\_{\substack{s\in P_E\\\d(s)\ge1}} \binom{d(s)-1}{5}. } \\]

The corresponding fourth-order expression satisfies

\\[ \boxed{ T_4(E)=U(E)- \sum\_{\substack{s\in P_E\\\d(s)\ge1}} \binom{d(s)-1}{4}. } \\]

Therefore

\\[ \boxed{T_4(E)\le U(E)\le T_5(E).} \\]

These are exact finite-set identities and inequalities for arbitrarily many obstruction sets.

### 9.2 Historical six-owner variation

The September bounded six-owner audit used the fact that the product of the seven smallest distinct odd primes is

\\[ 3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19 =4{,}849{,}845. \\]

Therefore an odd complement below that value has at most six distinct prime factors.

In this bounded regime, the fifth-order residual simplifies to a count of six-active-owner fibers:

\\[ \boxed{T_5(E)-U(E)=\\#\\{s:d(s)=6\\}.} \\]

At greater depths the general binomial weighting continues:

\\[ \binom{6}{5}=6,\qquad \binom{7}{5}=21. \\]

The universal formula accommodates all larger owner depths.

### 9.3 Physical paired ownership

The full physical candidate universe consists of parity-valid offsets \\(R\\), with proper composite obstructions allowed on either endpoint.

At stage \\(p\\), let \\(B_p\\) be the proper obstruction layer. Then the genuinely new losses satisfy

\\[ \boxed{ N_p= \left| B_p\setminus\bigcup\_{q\<p}B_q \right|. } \\]

The cumulative union obeys

\\[ \boxed{ U\_{\le p}=U\_{\<p}+N_p. } \\]

Combining physical first ownership with fourth- and fifth-order Bonferroni gives

\\[ \boxed{ N_p+T\_{4,\<p}\le T\_{5,\le p}. } \\]

This is the natural bridge from OMC overlap accounting into the FiberSpace physical stage ledger.

The OMC prime-source ledger specializes to physical rows with a prime lower endpoint. The physical paired ledger additionally tracks composite lower endpoints, both endpoint strikes, and diagonal handling.

## 10. OMC, MUR, Secant–Parabola, and the Pincer variations

For the reflected endpoints

\\[ L=M-R,\qquad U=M+R, \\]

define their product

\\[ C=LU. \\]

Then

\\[ \boxed{C=M^2-R^2.} \\]

This is the MUR product parabola.

If

\\[ H=L^2+U^2, \\]

then

\\[ H=2(M^2+R^2) \\]

and

\\[ \boxed{E^2=H+2C.} \\]

These are universal algebraic identities.

### 10.1 Prime-divisor resonance

For an odd prime \\(q\\),

\\[ q\mid C\iff H\equiv E^2\pmod q. \\]

Thus a prime-divisor strike on the product is equivalent to a modular resonance of the hypotenuse-square coordinate.

### 10.2 The OMC Pincer

The October 24–27 research introduces two product coordinates:

\\[ U(C)=\operatorname{LPF}(C) \\]

and

\\[ V(C)=\max\\{d:d\mid C,\ d^2\le C\\}. \\]

For \\(1\<L\<U\\), \\(C=LU\\), the unrestricted arithmetic classification is

\\[ \boxed{ U(C)=L\ \land\ V(C)=L \iff \operatorname{Prime}(L)\land \bigl(\operatorname{Prime}(U)\lor U=L^2\bigr). } \\]

The second branch has

\\[ (L,U)=(p,p^2),\qquad C=p^3. \\]

It is the exact cube-exception family.

Under the additional guard \\(L\nmid U\\), the Pincer equivalence simplifies to simultaneous primality of both endpoints.

### 10.3 The modulo-420 cube-exception classifier

The cube family has target

\\[ E=p(p+1). \\]

The October 24 modular classification yields:

| Modulus | Even residue classes | Cube-family envelope | Other classes |
| ------- | -------------------- | -------------------- | ------------- |
| 210     | 105                  | 24                   | 81            |
| 420     | 210                  | 48                   | 162           |

These are universal residue exclusions for the specified cube-exception family.

The October 24 finite audit examined all 419 even targets from 4 through 840, recording 6,093 Pincer locks: 6,084 distinct-prime pairs and nine cube-family cases. A separate 340,628-factor-pair audit reported zero classification mismatches.

The October 27 integration also connects these Pincer events to angular windows, quotient bands, Prefix/Flicker positions, signed crossing schedules, and exact species labels.

Sources: [October 24 MCE–Pincer and OMC Cube Exception](https://drive.google.com/file/d/1u7vQr6gRSZt1Af2Q3SntI9RbS4lWoUGS/view?utm_source=chatgpt.com) and [October 27 Secant–Parabola, Angular Selector, OMC Pincer Integration](https://drive.google.com/file/d/1x2EVC5_lIhk3KP7gjqpSXrpciwASRM-H/view?utm_source=chatgpt.com).

## 11. Other OMC modular rules and applications

Several additional modular relationships extend naturally from the established OMC framework.

### 11.1 The 6-wheel and later-prime interference

Every prime greater than 3 lies in

\\[ p\equiv\pm1\pmod6. \\]

For an even target, the paired raw survivor classes modulo 6 have cardinality

\\[ \boxed{ |\mathcal A_6(E)|= \begin{cases} 2,&3\mid E,\\\ 1,&3\nmid E. \end{cases} } \\]

Adding the prime 5 refines the grid to modulus 30; adding 7 refines it to 210.

When a new prime \\(q\\) is introduced into a wheel \\(W\\) with \\(\gcd(W,q)=1\\), its obstruction phases cycle through \\(q\\) quotient indices. In particular, a prime-7 interference pattern traverses seven successive 6-wheel blocks.

This is the exact modular basis of the historical 6± and higher-prime interference discussion.

### 11.2 Generalized shifts and twin-prime applications

The OMC additive-coset method can also be applied to fixed shifts

\\[ n,\quad n+h. \\]

At modulus \\(p\\), the two raw forbidden classes are

\\[ n\equiv0,\qquad n\equiv-h\pmod p. \\]

They coincide exactly when \\(p\mid h\\).

For a finite squarefree wheel \\(W\\), the number of paired raw-acceptable residues is therefore

\\[ \boxed{ \prod\_{p\mid W} \bigl(p-|\\{0,-h\\}\bmod p|\bigr). } \\]

Taking \\(h=2\\) gives the twin-prime modular-pair setting.

The same construction extends to finitely many shifts \\(h_1,\ldots,h_k\\), replacing the local two-class obstruction with the set of distinct residues \\(\\{-h_i\\}\\).

These are exact CRT identities available for further 5UP formalization.

### 11.3 The 19UP rational-anchor connection

The September 21 research architecture also connects OMC's one-ray/two-ray collision to prime-denominator Partition anchors.

For an odd prime \\(q\\) and \\(1\le k\le(q-1)/2\\), define

\\[ A^-=\left\lfloor\frac{(q-2k)M}{q}\right\rfloor, \qquad A^+=\left\lfloor\frac{(q+2k)M}{q}\right\rfloor. \\]

Then

\\[ \boxed{ 2M-(A^-+A^+)= \begin{cases} 0,&q\mid M,\\\ 1,&q\nmid M. \end{cases} } \\]

For odd \\(q\\), this equals

\\[ \boxed{\nu_q(E)-1.} \\]

Thus OMC reflection collision and rational-anchor floor defect describe the same modular divisibility distinction.

This is an exact arithmetic relationship and a natural proposed bridge between 19UP Partition geometry and OMC.

### 11.4 Other useful extensions

The affine OMC engine uses source coordinates

\\[ s=\lambda B^e+C. \\]

Its local modular phase is

\\[ s\bmod p=(\lambda B^e+C)\bmod p. \\]

When \\(p\mid B\\), the phase simplifies to \\(C\\) for positive \\(e\\). When \\(p\nmid B\\), the powers of \\(B\\) follow a finite multiplicative orbit modulo \\(p\\).

The complement collision becomes

\\[ \lambda B^e+C\equiv E\pmod p. \\]

These identities support exact base-lock, coefficient-lock, exponent-orbit, and complement-owner phase classifications.

They also provide a natural computational route for selecting and accelerating OMC source scans while retaining explicit source-coverage certificates.

## 12. OMC's different research and implementation versions

The documents show a progressive development rather than one monolithic implementation.

| Period / version         | Main development                                                                                | Evidence level                                                       |
| ------------------------ | ----------------------------------------------------------------------------------------------- | -------------------------------------------------------------------- |
| September 16             | Original Omega-Modular-Complement dependent set-of-sets, saturated owner coverage               | Universal definitions and arithmetic                                 |
| September 17–18          | Owner margin, six-owner residual, active-owner audits, primorial-lift discrepancy               | Universal ledger identities and bounded computational investigations |
| September 21             | 5iBER architecture v3, affine additive cosets, CRT intersections, reflection orbits             | Exact algebraic layer and formalization plan                         |
| September 22             | Strict source-owner census, hard-case comparisons, dual-universe reconciliation                 | Finite census and unique-first-owner identities                      |
| 5iBER V4 / V4.1 / V4.1.3 | Affine source scanning, owner-spectrum kernels, physical paired lane, modular sidecars          | Engine results and documented design revisions                       |
| October 17–18            | PrimeEX, exact species, exponent-depth and complementary valuation bridges                      | Universal arithmetic and staged Lean proposals                       |
| October 23 S03/S05       | Full QR OMC, ordered cosets, physical clipped Waves, installed CRT/prefix source reconciliation | Source-verified Lean theorem lineage and finite arithmetic audits    |
| October 24               | OMC Pincer, cube-exception classification, modulo 210/420 filters                               | Arithmetic derivations, experimental Lean artifacts, bounded tests   |
| October 27               | Secant–Parabola and Angular Selector OMC integration                                            | Existing source register, connecting derivations, proposed adapters  |

A particularly important distinction in the 5iBER V4.1.3 design is the separation of three computational universes: the full physical paired-candidate universe, the strict OMC prime-source universe, and the affine representation used to select and process source coordinates.

The design keeps their coverage, owner stages, and stage residuals separately typed, with exact bridge objects between corresponding rows.

Source: [5iBER V4.1.3 OMC Integrated Architecture Pseudocode](https://drive.google.com/file/d/1O4Ycl3HlP0RQlT3wvfyp3oD_C3dy3XvF/view?utm_source=chatgpt.com).

## 13. What is proven, and over which domains?

The research evidence separates naturally into universal arithmetic identities, source-verified Lean results, and bounded computations.

### Universal arithmetic identities

These apply across their stated natural-number, prime, or finite-modulus domains:

| Result                                                        | Domain                                           |
| ------------------------------------------------------------- | ------------------------------------------------ |
| Complement collision \\(q\mid E-s\iff s\equiv E\pmod q\\)     | Every positive modulus                           |
| Prime-complement criterion \\(O(c)=\varnothing\iff c\\) prime | Every integer \\(c\ge2\\)                        |
| Unique least-prime owner                                      | Every composite integer                          |
| OMC first-owner partition \\(K=G+\sum H_q\\)                  | Every finite valid source set                    |
| Complete QR reconstruction and rebase                         | Every natural integer, positive modulus          |
| Modular distance/zero equivalence                             | Every positive modulus                           |
| Quotient-band cardinality                                     | Every valid natural-number band                  |
| Reciprocal quotient rails                                     | \\(d^2\le N\\)                                   |
| Complement quotient-borrow formula                            | Every \\(0\le L\le E\\), positive modulus        |
| Mirrored paired residue rules                                 | Every even target, positive modulus              |
| Prime-power collision threshold                               | Every prime and positive exponent                |
| Paired CRT product                                            | Every finite distinct-prime set                  |
| Higher-prime Wave orbit count                                 | Every complete \\(q\\)-orbit with \\(q\nmid W\\) |
| Bonferroni owner-depth identities                             | Every finite owner incidence family              |
| MUR product and hypotenuse identities                         | Every corresponding integer pair                 |
| Pincer cube classification                                    | Every integer pair \\(1\<L\<U\\)                 |
| Cube-family residue exclusions                                | Every target in the stated congruence classes    |

### Documented Lean source results

The October 23 source audits identify native theorem implementations for QR encoding, reconstruction, carries, cross-modulus operations, quotient bands, first-owner partitions, canonical CRT counts, offset semantics, primorial block transfer, source-rescued proper-prefix counts, and physical clipped placement.

The OMC-associated proof chain includes declarations such as `qrDecode_qrEncode`, `qrEncode_injective`, `primeGeneratorCanonicalBlock_card_eq`, `exactPlacedCount_eq_placedReserve`, and `exactPlacedCount_anchor_independent`.

The October 24 experimental Pincer record reports compiled artifacts for `OMCPincerBridge`, `SemiprimePincer`, and `SemiprimePincerWeak`. The October 27 integration additionally names `semiprime_pincer_or_cube` in its source register.

These are source-report statuses from the inspected checkpoints. A fresh build and axiom audit of the newest installed kernel would be the next way to establish its complete present-day formal status.

### Bounded arithmetic results

# 1,056

Even targets in the September OMC complete-owner census

Maximum target \\(E=358{,}718\\)

# 11,015 / 11,015

October 23 independent modular/prefix arithmetic assertions

Periods 6, 30, 210; even targets through 300

# 419

Even targets in the October 24 Pincer audit

Every even \\(E\\) from 4 through 840

# 340,628

Additional Pincer factor-pair checks

Zero reported classification mismatches

The September complete-owner census used owner cutoff 601, which exceeds the square-root threshold for every evaluated complement. Its final \\(R\_{601}=G\\) equality was checked across the evaluated targets.

## 14. OMC's role in the present 5UP closure architecture

OMC's most valuable contribution is the ability to connect several representations of an obstruction while preserving the actual integer and its physical placement.

The common sequence is

\\[ \boxed{ (E,s)\to c=E-s \to\Sigma(c) \to O(c) \to\operatorname{LPF}(c) } \\]

and, after mapping the source into midpoint coordinates,

\\[ \boxed{ (E,L)\to R=M-L \to (L,U) \to C=LU=M^2-R^2. } \\]

The physical first-owner process uses the exact stage identity

\\[ \boxed{ \Delta_p=pN_p-\nu_p C\_{p^-}. } \\]

FiberSpace then supplies the exact telescope expressing the surviving Goldbach population in terms of the physical ideal mass and signed discrepancy:

\\[ \boxed{ |\operatorname{goldbachSet}(M)|=A(M)-D(M). } \\]

The associated existence condition is

\\[ \boxed{D(M)\<A(M).} \\]

OMC provides several possible inputs to this comparison: exact owner unions, source-side complements, CRT phase intersections, prime-power depth restrictions, complete-block counts, Wave placement counts, physical endpoint corrections, and species-specific owner budgets.

The remaining theorem-facing development is the uniform comparison of exact physical obstruction capacity with available physical candidates, including the incomplete primorial remainder and the later owner-stage transitions. The project also has a corresponding forward-continuance research direction, in which Wave and owner transitions are tracked between successive prime anchors.

The central mathematical picture is that OMC can represent a candidate in all of these forms simultaneously:

\\[ \boxed{ \begin{gathered} \text{Integer and complement}\\\ \updownarrow\\\ \text{Complete modular signature}\\\ \updownarrow\\\ \text{Prime-power and exact-species profile}\\\ \updownarrow\\\ \text{Affine CRT/owner intersection}\\\ \updownarrow\\\ \text{Physical midpoint placement}\\\ \updownarrow\\\ \text{MUR product and capacity ledger}. \end{gathered} } \\]

That is OMC's unifying role in 5UP: it is a framework for transporting exact arithmetic identities between a number, its complement, its modular phases, its factorization, its owner geometry, and its placement in a physical additive pair.

The September construction establishes the dependent-fiber viewpoint; the October source audits establish substantial native modular and placement machinery; and the later Pincer/PrimeEX integrations extend the same representation into exact species and geometric certification. Together they form a coherent mathematical basis for both the existing proof architecture and further OMC topology development.


---------------------


