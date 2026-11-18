# OMC — Omega-Modular-Complement

## Comprehensive mathematical reference: definitions, versions, topology, modular laws, established identities, proofs, applications, and research extensions

5UP–MUR–Space | Research synthesis | October 29, 2026

OMC is one of the central mathematical constructions in the 5UP research program. It brings together the Unit Procession, Modular Procession, Complementary Procession, prime-factor exponent signatures, and obstruction ownership into a common arithmetic framework.

Its most important feature is that OMC can represent an entire family of complementary integers, including their modular relationships, factorization structure, prime-power depths, and geometric relationships, simultaneously.

OMC serves several purposes:

- An exact modular representation of complementary arithmetic.
- A dependent set-of-sets and arithmetic topology.
- A way to represent the complete obstruction state associated with Goldbach counterexamples.
- A geometric system of prime, composite, semiprime, and prime-power incidence.
- A mechanism for calculating overlapping obstruction counts and unique first-owner counts.
- A framework for primorial, factorial, arbitrary-anchor, CRT, and phase-transfer analysis.
- A foundation for computational research, finite certification, formal verification, and applications involving modular dynamics.

The explanation below combines the project's September 16 formal mathematical outline, the September 21 5iBER architecture, the September 22 OMC research checkpoint, and later October work on modular waves, PrimeEX, ordered cosets, reciprocal coordinates, and geometric pincer constructions.

I distinguish four mathematical evidence categories throughout:

| Classification               | Meaning                                                                                                       |
| ---------------------------- | ------------------------------------------------------------------------------------------------------------- |
| Universal arithmetic theorem | An identity or theorem valid for every integer satisfying its stated hypotheses.                              |
| Formalized theorem           | An arithmetic result represented in Lean, with compilation evidence where recorded.                           |
| Bounded certification        | An exact result for an explicitly specified finite domain or collection of evaluated integers.                |
| Research extension           | A mathematically defined construction, generalization, or theorem target available for further investigation. |

These classifications describe the scope of each result, rather than assigning value to any particular research approach.

## 1. The fundamental mathematical idea

OMC originally stands for Omega-Modular-Complement, also described in the research as the Omega-Modular-Complementary Procession.

The name identifies three cooperating structures.

### Ω

Omega

Factorization information

Counts prime factors, tracks distinct prime owners, and measures prime-power exponent depth.

Modular

Quotient–remainder information

Records the modular position of integers, including zero lines, residue phases, CRT intersections, and periodic patterns.

Complement

Additive relationships

Links two integers whose sum is fixed, including Goldbach pairs, midpoint reflections, and generalized complementary systems.

The essential relationship is

\\[ \boxed{a+b=E} \\]

where \\(E\\) is the chosen target and \\(a,b\\) are its complementary integers.

When \\(E=2M\\), we can write

\\[ \boxed{a=M-r,\qquad b=M+r} \\]

where \\(r\\) is the reflection radius.

This immediately gives

\\[ a+b=2M,\qquad b-a=2r. \\]

The OMC construction attaches modular and factorization information to each complement. In the Goldbach specialization, it uses prime source candidates and examines the corresponding complementary integers.

The same additive geometry applies to arbitrary complementary integer pairs.

### The design principle

A useful way to understand OMC is as an exact representation of both the arithmetic objects and the relationships between them.

A complement can have:

1. A position on the number line.
2. A reflected partner.
3. A least and greatest prime factor.
4. A full modular signature.
5. A prime-modulus signature.
6. A prime-power exponent signature.
7. A collection of composite obstruction owners.
8. A unique first obstruction owner, when composite.
9. An associated geometric shape in the Unit or Squares Procession.
10. A position within a larger primorial or factorial phase system.

OMC preserves these as related mathematical data.

This is why the dependent, higher-dimensional formulation is important to the project.

## 2. The original OMC construction

The initial conceptual proposal used three generalized coordinates:

\\[ X=E,\qquad Y=\text{Prime Modular Signature},\qquad Z=\text{Omega Complementary Signature}. \\]

Here \\(Y\\) and \\(Z\\) are structured collections of values rather than necessarily scalar coordinates.

The September 16 formalization refined this into an indexed family.

For a fixed even target \\(E\ge4\\), define the canonical source-prime set

\\[ \boxed{ \mathcal P_E= \\{p\in\mathbb P:2\le p\le E/2\\} } \\]

where \\(\mathbb P\\) denotes the prime numbers.

For each source prime \\(p\\), define its complement:

\\[ \boxed{c_E(p)=E-p.} \\]

The canonical restriction \\(p\le E/2\\) represents each unordered Goldbach partition once.

The individual OMC layer is identified by \\((E,p)\\), allowing multiple complement fibers to share the same target.

### The full complement fiber

For each \\(p\in\mathcal P_E\\), define

\\[ \boxed{ F_E(p)= \left\\{ \left( q, \left\lfloor\frac{c_E(p)}q\right\rfloor, c_E(p)\bmod q, \nu_q(c_E(p)) \right): q\in\mathbb P,\ q\le c_E(p) \right\\}. } \\]

Here:

- \\(q\\) is the prime modulus.
- \\(\lfloor c/q\rfloor\\) is the quotient.
- \\(c\bmod q\\) is the remainder.
- \\(\nu_q(c)\\) is the exponent of \\(q\\) in the prime factorization of \\(c\\).

The complete OMC object can be represented as

\\[ \boxed{ \operatorname{OMC}(E) = \\{L_E(p):p\in\mathcal P_E\\} } \\]

with

\\[ L_E(p)= \bigl( E,p,c_E(p),U(p),S_E(p), F_E(p),\Omega(c_E(p)),O_E(p) \bigr). \\]

Its dependent-set representation is

\\[ \boxed{ \mathcal X_E= \bigsqcup\_{p\in\mathcal P_E} \bigl(\\{p\\}\times F_E(p)\bigr). } \\]

The disjoint-union symbol preserves the identity of each source-prime layer.

Mathematical classification: Universal exact construction.

The source document is the [Omega-Modular-Complement Mathematical Outline — September 16, 2026](https://docs.google.com/document/d/1rDGJe5NQqrLt09Qzw2FFn-oYR7ylvzxP/edit?utm_source=chatgpt.com).

## 3. The fundamental OMC obstruction theorem

For \\(c=E-p\ge2\\), define the prime obstruction-owner set

\\[ \boxed{ O_E(p)= \\{q\in\mathbb P:q^2\le E-p,\ q\mid(E-p)\\}. } \\]

The central arithmetic theorem is

\\[ \boxed{ O_E(p)=\varnothing \iff E-p\text{ is prime}. } \\]

Equivalently,

\\[ \boxed{ O_E(p)\ne\varnothing \iff E-p\text{ is composite}. } \\]

Proof. Every composite integer \\(c\ge4\\) has a prime divisor \\(q\le\sqrt c\\), obtained by taking a prime factor of its smaller nontrivial divisor. A prime integer \\(c\\) has divisors \\(1\\) and \\(c\\), with \\(c>\sqrt c\\). The equivalences follow.

Scope: Every \\(E,p\\) for which \\(E-p\ge2\\).

This yields an exact way to describe a saturated Goldbach obstruction.

For each prime modulus \\(q\\), define

\\[ A_q(E)= \\{p\in\mathcal P_E: q^2\le E-p,\quad p\equiv E\pmod q\\}. \\]

The total covered set is

\\[ A(E)=\bigcup\_{q\in\mathbb P} A_q(E). \\]

The number of Goldbach partitions represented by the canonical source-prime set is therefore exactly

\\[ \boxed{ G(E)=|\mathcal P_E|-|A(E)|. } \\]

The Perfect Anti-Shield, or fully saturated obstruction condition, takes the form

\\[ \boxed{A(E)=\mathcal P_E.} \\]

Thus the project's countercase set has the precise representation

\\[ \boxed{ \mathcal C\_{\rm OMC} = \\{E\in2\mathbb N:E\ge4,\ A(E)=\mathcal P_E\\}. } \\]

The two possible universal resolution conditions are:

\\[ \boxed{\mathcal C\_{\rm OMC}=\varnothing} \\]

for universal Goldbach coverage, or

\\[ \boxed{E\in\mathcal C\_{\rm OMC}} \\]

for an explicitly certified counterexample.

This formulation is arithmetically exact for every even \\(E\ge4\\). The universal emptiness condition is the project's theorem objective, while the dependent construction, obstruction certificates, and set equivalences are established mathematical identities.

## 4. OMC versions and variations

The historical records contain several related OMC constructions. The distinction between them is principally the indexing system, the information retained, and the arithmetic population being evaluated.

| Version or variation              | Mathematical representation                                                | Principal use                                              |
| --------------------------------- | -------------------------------------------------------------------------- | ---------------------------------------------------------- |
| Original Omega-Modular-Complement | \\(X=E\\), \\(Y=\\) modular signature, \\(Z=\\) Omega-complement signature | Higher-dimensional conceptual construction                 |
| Canonical prime-source OMC        | Fibers indexed by \\((E,p)\\), \\(2\le p\le E/2\\)                         | Goldbach partitions, with unordered pairs represented once |
| Strict-half OMC                   | Odd primes \\(3\le p\<M\\), plus diagonal \\(D(E)\\)                       | Owner margins, finite audits, countercase ledgers          |
| Full Modular OMC                  | Quotient and remainder for every declared integer modulus                  | Complete zero-ray geometry, factor relationships           |
| Prime Modular OMC                 | Quotient, remainder, and depth at prime moduli                             | Prime owners, CRT, sieve stages                            |
| Complementary-defect OMC          | \\((\lfloor n/d\rfloor,D_d(n))\\)                                          | Distance-to-zero, modular shears, geometric defects        |
| PrimeEX OMC                       | Six-field quotient, remainder, and exponent-depth signature                | Squares, cubes, higher powers, exact species               |
| First-owner OMC                   | Composite complement classified by its unique LPF                          | Disjoint ownership and mass summation                      |
| Full-owner OMC                    | All eligible obstruction primes retained for a complement                  | Overlaps, intersections, Bonferroni bounds                 |
| Reflected OMC                     | \\(M-r,M+r\\), with paired modular signatures                              | Two-sided Goldbach geometry and MUR                        |
| Primorial/CRT OMC                 | Residue fibers modulo a prime product \\(W\\)                              | Complete periods, cosets, phase transport                  |
| Factorial/Lighthouse OMC          | Full modular signature relative to \\(n!\\)                                | Simultaneous zero alignment across integer moduli          |
| Arbitrary-anchor OMC              | Signatures referenced to any integer \\(A\\)                               | General phase comparison and geometric translation         |
| Clipped physical OMC              | CRT/Wave placements restricted to actual candidate intervals               | Exact placement, first ownership, prime-self corrections   |
| 5iBER OMC                         | Typed, related fibers across multiple processions                          | Cross-track arithmetic transport and formal integration    |
| OMC Pincer                        | Complement ownership plus LPF and near-square divisor of endpoint product  | Prime-pair certification and species classification        |

These variations are compatible through their common underlying integer and modular identities. Several have source-level Lean implementations; others are mathematical representations or proposed typed adapters.

### 4.1 Canonical versus strict-half OMC

Let \\(E=2M\\).

The canonical construction uses

\\[ \mathcal P_E=\\{p\text{ prime}:p\le M\\}. \\]

This includes the diagonal candidate \\(p=M\\) whenever \\(M\\) is prime.

The strict research convention uses

\\[ \mathcal P_E^{<} =\\{p\text{ odd prime}:3\le p\<M\\}. \\]

Define

\\[ K(E)=|\mathcal P_E^{<}|, \\]

\\[ G(E)= |\\{p\in\mathcal P_E^{<}:E-p\text{ prime}\\}|, \\]

and

\\[ D(E)= \begin{cases} 1,&M\text{ is prime},\\\ 0,&M\text{ is composite}. \end{cases} \\]

For \\(E\ge10\\), the exact number of unordered Goldbach partitions is

\\[ \boxed{W(E)=G(E)+D(E).} \\]

The small even targets have their direct representations:

\\[ 4=2+2,\quad6=3+3,\quad8=3+5. \\]

The strict-half convention was used extensively in the OMC audits because it supplies a clean separation between off-diagonal prime-source fibers and the diagonal.

### 4.2 Full obstruction owners versus active owners

For a composite complement \\(c\\), the full prime-factor owner set is

\\[ \operatorname{Supp}(c)= \\{q\in\mathbb P:q\mid c\\}. \\]

The active square-root obstruction set is

\\[ O(c)=\\{q\in\operatorname{Supp}(c):q^2\le c\\}. \\]

The first-owner coordinate is

\\[ \boxed{\lambda(c)=\operatorname{lpf}(c).} \\]

For example,

\\[ 249=3\cdot83. \\]

Its full prime support is \\(\\{3,83\\}\\), while its active square-root obstruction set is \\(\\{3\\}\\), and its first owner is \\(3\\).

All three descriptions provide useful information:

- Full support identifies every contributing prime.
- Active owners identify the composite certificates within the square-root horizon.
- First ownership assigns each composite to exactly one disjoint counting class.

These are separate data projections of the same integer.

## 5. The complementary-defect OMC: zero-distance topology

The October 23 Track F source review recovered a second historical OMC coordinate, originating in The Geometry of Modular Signatures & the OMC Fiber Space.

Start from Euclidean division:

\\[ n=dQ+r,\qquad0\le r\<d. \\]

Define the complementary remainder, or distance to the next zero,

\\[ \boxed{ D_d(n)=(d-r)\bmod d=(-n)\bmod d. } \\]

The corresponding OMC coordinate is

\\[ \boxed{ \widetilde C_d(n)= \left( \left\lfloor\frac nd\right\rfloor, D_d(n) \right). } \\]

The remainder and complementary distance satisfy

\\[ \boxed{(r+D_d(n))\bmod d=0.} \\]

Also,

\\[ \boxed{D_d(n)=0\iff d\mid n.} \\]

For a fixed modulus \\(d\\), the ordinary remainder records the number of steps since the preceding multiple. The complementary distance records the number of forward steps to the next multiple, using zero at an existing multiple.

Example: the modulo-5 wave

11

r = 1

### 4

D

12

r = 2

### 3

D

13

r = 3

### 2

D

14

r = 4

### 1

D

15

r = 0

### 0

D

The complementary distance descends from 4 to 0 as the procession approaches the next multiple of 5.

This produces the modular sawtooth or shark's-teeth geometry described in the early 5UP discussions.

### 5.1 Zero rays

For a fixed modulus \\(d\\), the zero-ray positions are exactly

\\[ \boxed{n=kd,\qquad k\in\mathbb N.} \\]

For any \\(n\ge2\\), the terminal self-coordinate at \\(d=n\\) is

\\[ \left(\left\lfloor\frac nn\right\rfloor,n\bmod n\right)=(1,0). \\]

A prime has its first zero among modulus indices \\(d\ge2\\) at its self-coordinate. A composite has a proper zero at its least prime factor.

Consequently,

\\[ \boxed{ n\text{ prime} \iff \forall d,\quad 2\le d\le\lfloor\sqrt n\rfloor \Longrightarrow n\bmod d>0. } \\]

This is a universal primality theorem expressed as modular geometry.

### 5.2 Diagonal shear

For an integer anchor \\(A\\), starting modulus \\(p\\), and moving modulus \\(m\\), consider

\\[ x=A+(m-p). \\]

Then

\\[ \boxed{x\bmod m=(A-p)\bmod m.} \\]

At a factorial anchor \\(A=N!\\), every modulus \\(m\le N\\) divides \\(A\\), giving

\\[ \boxed{x\bmod m=(-p)\bmod m.} \\]

For \\(p\<m\le N\\),

\\[ x\bmod m=m-p,\qquad D_m(x)=p. \\]

Thus an entire family of diagonal modular positions shares a constant complementary distance \\(p\\).

This is an exact arithmetic explanation for the project's historical vertical fiber stacks, diagonal shears, and lighthouse-relative modular geometry.

## 6. The complete modular rule system

The following rules apply to OMC's full-modular, prime-modular, complementary, PrimeEX, and CRT variations.

### 6.1 Euclidean reconstruction

For every \\(n\ge0\\) and \\(d\ge1\\),

\\[ \boxed{ n=d\left\lfloor\frac nd\right\rfloor+(n\bmod d), \quad0\le n\bmod d\<d. } \\]

A complete quotient–remainder coordinate at a known modulus determines the integer exactly.

This is the foundation for rebasing an OMC state from modulus \\(d\\) to modulus \\(m\\): reconstruct \\(n\\), then take its quotient and remainder at \\(m\\).

### 6.2 Complementary addition and carry

For \\(a+b=E\\), write

\\[ a=dQ_a+r_a,\qquad b=dQ_b+r_b. \\]

Define

\\[ \kappa=\left\lfloor\frac{r_a+r_b}{d}\right\rfloor \in\\{0,1\\}. \\]

Then

\\[ \boxed{ Q_E=Q_a+Q_b+\kappa } \\]

and

\\[ \boxed{ r_E=(r_a+r_b)\bmod d. } \\]

The remainder sum and carry together preserve the complete modular position.

### 6.3 Complementary subtraction and borrow

Write

\\[ E=dQ+s,\qquad a=dA+r,\qquad 0\le a\le E. \\]

For \\(b=E-a\\),

\\[ \boxed{ (Q_b,r_b)= \begin{cases} (Q-A,s-r),&r\le s,\\\ (Q-A-1,s+d-r),&r>s. \end{cases} } \\]

This is the exact quotient–remainder complement formula.

It is particularly useful for reconstructing the upper endpoint's modular position directly from the target and source coordinates.

### 6.4 Modular multiplication

For the same decompositions of \\(a,b\\),

\\[ \boxed{r\_{ab}=(r_ar_b)\bmod d} \\]

and

\\[ \boxed{ Q\_{ab} =dQ_aQ_b+Q_ar_b+Q_br_a+ \left\lfloor\frac{r_ar_b}{d}\right\rfloor. } \\]

This connects the complementary additive system to the multiplicative geometry of Unit, Inverse, and Squares Processions.

### 6.5 Complementary residue reflection

For every modulus \\(d\ge1\\),

\\[ \boxed{ (a\bmod d)+(b\bmod d)\equiv E\pmod d. } \\]

Equivalently,

\\[ \boxed{b\bmod d=(E-a)\bmod d.} \\]

For \\(E=2M\\), \\(a=M-r\\), \\(b=M+r\\),

\\[ \boxed{ a\equiv M-r\pmod d,\quad b\equiv M+r\pmod d. } \\]

When \\(d\mid E\\),

\\[ \boxed{b\equiv-a\pmod d.} \\]

This is the OMC mirror symmetry. It applies to prime and composite moduli alike and to every complementary integer pair.

### 6.6 Divisibility and collision

For a source \\(a\\),

\\[ \boxed{ d\mid(E-a)\iff a\equiv E\pmod d. } \\]

This turns a complement factorization event into a collision of two modular phases.

For Goldbach source prime \\(p\\) and prime obstruction \\(q\\),

\\[ \boxed{ q\in O_E(p) \iff q^2\le E-p \ \land\  p\equiv E\pmod q. } \\]

### 6.7 Midpoint pair strikes

For \\(E=2M\\) and \\(a=M-r,b=M+r\\),

\\[ \boxed{ q\mid a\iff r\equiv M\pmod q, } \\]

\\[ \boxed{ q\mid b\iff r\equiv-M\pmod q. } \\]

The two local obstruction classes therefore form the reflected pair

\\[ \boxed{\\{M,-M\\}\pmod q.} \\]

For an odd prime \\(q\\), their distinct-class count is

\\[ \boxed{ \nu_q(E)= \begin{cases} 1,&q\mid E,\\\ 2,&q\nmid E. \end{cases} } \\]

For \\(q=2\\) and even \\(E\\), the class count is \\(1\\).

The project refers to the one-class case as shield alignment or coalescence, and the two-class case as the anti-shield local phase.

### 6.8 Prime-power collision hierarchy

For \\(j\ge1\\),

\\[ q^j\mid(M-r)\iff r\equiv M\pmod{q^j}, \\]

\\[ q^j\mid(M+r)\iff r\equiv-M\pmod{q^j}. \\]

Their two residue classes coincide precisely when

\\[ \boxed{q^j\mid E.} \\]

Hence

\\[ \boxed{ \nu\_{q,j}(E)= \begin{cases} 1,&j\le v_q(E),\\\ 2,&j>v_q(E). \end{cases} } \\]

Scope: Every prime \\(q\\), every \\(j\ge1\\), and every even target \\(E\\).

This provides a universal exact law for the depth at which previously coincident mirrored modular phases separate.

### 6.9 Odd-source forward shadows

For odd source prime \\(p\\), odd obstruction prime \\(q\\), and even \\(E\\),

\\[ q\mid(E-p) \iff \boxed{E\equiv p+q\pmod{2q}.} \\]

Indeed, \\(E-p\\) is odd, so a quotient \\((E-p)/q\\), when integral, is odd.

The associated prime-power forward shadows are

\\[ E\equiv p\pmod{q^j}, \\]

with the exact exponent

\\[ \boxed{ v_q(E-p)= \max\\{j\ge0:E\equiv p\pmod{q^j}\\}. } \\]

These represent the successive square, cube, and higher-power incidences of the same source-complement relationship.

### 6.10 Shared divisibility between complements

For \\(a+b=E\\),

\\[ \boxed{ \gcd(a,b)=\gcd(a,E)=\gcd(b,E). } \\]

Therefore an obstruction prime divides both endpoints precisely when it divides one endpoint and the target.

For a prime source \\(p\\), if \\(q\mid E\\) and \\(q\mid(E-p)\\), then \\(q\mid p\\), giving

\\[ \boxed{q=p.} \\]

This identifies the special target-divisor/source-owner coalescence configuration exactly.

## 7. PrimeEX and higher-dimensional exponent OMC

The extended PrimeEX form retains more information than ordinary quotient–remainder coordinates.

For \\(n\ge1\\) and modulus \\(d\ge2\\), its six-field representation is

\\[ \boxed{ \operatorname{PrimeEX}(n,d) = (Q,r,eQ,er,eDepth,eMax). } \\]

With

\\[ Q=\lfloor n/d\rfloor,\quad r=n\bmod d, \\]

\\[ eQ=\lfloor Q/d\rfloor,\quad er=Q\bmod d, \\]

the exact reconstruction is

\\[ \boxed{n=d^2eQ+d\\,er+r.} \\]

The remaining fields describe divisibility depth and maximal scale:

\\[ eDepth(n,d)=\max\\{j:d^j\mid n\\}, \\]

\\[ eMax(n,d)=\lfloor\log_d n\rfloor. \\]

The project's native PrimeEX representation applies explicit domain and optional-value conventions to its depth fields.

### Prime-factor profile

For \\(n\ge2\\), define

\\[ \mathcal E_n= \\{(p,v_p(n)):p\text{ prime},\ v_p(n)>0\\}. \\]

Then

\\[ \boxed{\Omega(n)=\sum_p v_p(n)} \\]

and

\\[ \boxed{\omega(n)=|\mathcal E_n|.} \\]

Likewise,

\\[ \operatorname{LPF}(n) =\min\operatorname{Supp}(n), \\]

\\[ \operatorname{GPF}(n) =\max\operatorname{Supp}(n). \\]

These are universal factorization identities.

For example,

\\[ 504=2^3\cdot3^2\cdot7, \\]

so

\\[ \mathcal E\_{504}=\\{(2,3),(3,2),(7,1)\\}, \\]

\\[ \Omega(504)=6,\quad\omega(504)=3, \\]

\\[ \operatorname{LPF}(504)=2,\quad \operatorname{GPF}(504)=7. \\]

### Composite-modulus depth

If

\\[ d=\prod\_{p\mid d}p^{f_p}, \\]

then

\\[ \boxed{ eDepth(n,d)= \min\_{p\mid d} \left\lfloor\frac{v_p(n)}{f_p}\right\rfloor. } \\]

This holds for \\(n\ge1,d\ge2\\).

It provides a direct arithmetic bridge between prime-indexed exponent fibers and full modular signatures at composite moduli.

### Complementary valuation rule

For positive \\(a,b\\) with \\(a+b=E\\), write

\\[ u=v_q(a),\qquad v=v_q(b). \\]

Then

\\[ \boxed{ u\ne v\Longrightarrow v_q(E)=\min(u,v) } \\]

and

\\[ \boxed{ u=v\Longrightarrow v_q(E)\ge u. } \\]

This imposes a universal arithmetic relationship between the two endpoint exponent profiles and the target exponent profile.

### Second-level complementary carries

Using the PrimeEX fields of \\(a,b,E=a+b\\), define

\\[ \kappa_0= \left\lfloor\frac{r_a+r_b}{d}\right\rfloor, \\]

\\[ \kappa_1= \left\lfloor\frac{er_a+er_b+\kappa_0}{d}\right\rfloor. \\]

Then

\\[ \boxed{ eQ_E=eQ_a+eQ_b+\kappa_1, } \\]

\\[ \boxed{ er_E=(er_a+er_b+\kappa_0)\bmod d. } \\]

This gives an exact two-level carry mechanism for OMC, including the full quotient transport required by higher-dimensional signatures.

Source: [PrimeEX, Exact Species, Quotient Reciprocity and OMC Bridge Integration — October 18](https://drive.google.com/file/d/1WKvNnk3pj5QbpK5zGZa5PgigTupbJuIw/view?utm_source=chatgpt.com).

## 8. OMC as a topology

The OMC construction supports several complementary mathematical interpretations of the term topology.

The project's original usage emphasizes geometric structure, coordinate incidence, zero lines, reflection, and the relationships between processions. The September 16 formalization also supplies a precise dependent-set structure. The later 5iBER and ordered-coset work adds an algebraic setting in which a literal topological-space construction can be defined.

### 8.1 Dependent-fiber topology

The natural base is the set of source-prime layers:

\\[ \mathcal P_E. \\]

Over each source \\(p\\), attach the fiber \\(F_E(p)\\). The total space is

\\[ \mathcal X_E= \bigsqcup\_{p\in\mathcal P_E}\\{p\\}\times F_E(p), \\]

with projection

\\[ \pi_E:\mathcal X_E\to\mathcal P_E, \qquad \pi_E(p,f)=p. \\]

Each fiber has its own quotient, remainder, and factorization information.

For a fixed finite \\(E\\), the discrete topology on the base and individual fibers produces a well-defined finite topological space. The resulting projection is continuous.

A broader topology can also be defined on families of targets, with transition rules connecting related fibers.

Status: The dependent-set construction is established. The explicit topological-space structure is a mathematically available formalization.

### 8.2 The incidence topology: owners, shadows, and voids

For a target \\(E\\), define the incidence relation

\\[ I_E(p,q)= \begin{cases} 1,&q\in O_E(p),\\\ 0,&q\in O_E(p)\text{ is false}. \end{cases} \\]

Its rows correspond to source-prime layers, and its columns correspond to prime obstruction owners.

OMC obstruction incidence for \\(E=30\\)

| Source \\(p\\) | Complement | Owner 3 | Owner 5 | State      |
| -------------- | ---------- | ------- | ------- | ---------- |
| 2              | 28         | ·       | ·       | Owned by 2 |
| 3              | 27         |         | ·       | Composite  |
| 5              | 25         | ·       |         | Composite  |
| 7              | 23         | ·       | ·       | Prime      |
| 11             | 19         | ·       | ·       | Prime      |
| 13             | 17         | ·       | ·       | Prime      |

The prime-source fiber for \\(p=2\\) has complement \\(28=2^2\cdot7\\), with first owner 2. The three uncovered prime-complement rows give \\(30=7+23=11+19=13+17\\).

The same structure can be interpreted as a bipartite incidence graph or a hypergraph:

- Source vertices represent candidate complements.
- Owner vertices represent prime divisors.
- Incidence edges represent valid obstruction certificates.
- A fully covered candidate population is the saturated state.
- Uncovered candidate vertices are prime-complement witnesses.

For a candidate \\(p\\), the owner multiplicity is

\\[ d_E(p)=|O_E(p)|. \\]

Its degree controls overlap multiplicity, while its unique LPF identifies first ownership.

This is a precise connection between OMC, graph theory, set covering, and sieve combinatorics.

### 8.3 Modular circles, cylinders, and zero spines

For each modulus \\(d\\), the residue coordinate takes values in

\\[ \mathbb Z/d\mathbb Z. \\]

As the integer position advances, the residue moves cyclically:

\\[ r\longmapsto r+1\pmod d. \\]

When lifted to quotient–remainder space, the system traces the familiar repeating sawtooth.

The positions where \\(r=0\\) form the modular zero spine. The Unit Procession begins its multiplicative coordinates at positive factor values, while modular coordinates contain the genuine zero remainder.

The combined 5UP representation therefore places a periodic zero-line system beside a factorization system, joined by their common integer \\(X\\) coordinate.

The project's original visual model places the Unit Procession above the modular procession, giving the latter the appearance of a geometric shadow beneath the number line.

### 8.4 CRT cosets and reflection orbits

Let \\(S\\) be a finite collection of distinct primes and

\\[ W=\prod\_{q\in S}q. \\]

Consider the additive group

\\[ G_W=\mathbb Z/W\mathbb Z. \\]

For \\(q\mid W\\), let

\\[ \pi_q:G_W\to\mathbb Z/q\mathbb Z \\]

be the residue projection and define

\\[ K_q=\ker(\pi_q). \\]

A residue condition \\(r\equiv a\pmod q\\) is an affine coset \\(a+K_q\\).

For the OMC midpoint pair, the raw obstruction at \\(q\\) is

\\[ \boxed{ \mathcal A_q(M) =(M+K_q)\cup(-M+K_q). } \\]

The reflection operation

\\[ \sigma(r)=-r \\]

generates an order-two group action. Its local orbit at \\(M\\) is \\(\\{M,-M\\}\\).

The orbit cardinality is exactly the OMC local obstruction class count \\(\nu_q(E)\\).

For simultaneous conditions at several primes, CRT identifies the corresponding intersection as an affine coset of the intersection of their kernels.

For \\(J\subseteq S\\), a fixed consistent residue assignment gives a cell of size

\\[ \boxed{ \left|\bigcap\_{q\in J}K_q\right| =\frac{W}{\prod\_{q\in J}q}. } \\]

These are exact finite-group results.

### 8.5 A profinite OMC extension

A further mathematically natural construction uses compatible residue coordinates over successively larger moduli.

The inverse-limit space

\\[ \boxed{ \widehat{\mathbb Z} = \varprojlim_m\mathbb Z/m\mathbb Z } \\]

is the ring of profinite integers.

Its cylinder sets are determined by finitely many modular conditions. A condition such as

\\[ x\equiv a\pmod m \\]

defines a clopen set in the profinite topology.

An OMC obstruction shadow is such a modular cylinder, together with the relevant physical prime-source and square-root constraints.

This offers a formal setting for:

- Infinite compatible modular signatures.
- Primorial refinement.
- Nested prime-power conditions.
- Reflection and translation.
- Limits of increasing CRT systems.
- The study of modular coverage across different scales.

Status: This profinite formulation is a proposed mathematical extension using standard established topology. The finite OMC fibers, CRT systems, and prime-power valuations supply its natural coordinate data.

The useful structural distinction is between modular compatibility and the physical placement of actual integer candidates. OMC's quotient, absolute-position, and owner data retain both.

## 9. Primorial, factorial, and arbitrary-anchor OMC

OMC can be anchored at any integer. A factorial or primorial is a particularly useful anchor because it synchronizes chosen modular zero coordinates.

### 9.1 Primorial anchoring

For primes through \\(p_k\\), define

\\[ W_k=p_1p_2\cdots p_k. \\]

Every included prime divides \\(W_k\\), so

\\[ \boxed{W_k\bmod p_i=0\quad(i\le k).} \\]

Therefore, for any integer \\(h\\),

\\[ \boxed{(W_k+h)\bmod p_i=h\bmod p_i.} \\]

The same holds for any multiple of \\(W_k\\).

A raw residue pattern at these prime moduli repeats exactly every \\(W_k\\).

The familiar wheel examples are:

| Wheel                            | Period | Coprime residue count |
| -------------------------------- | ------ | --------------------- |
| \\(2\cdot3\\)                    | 6      | 2                     |
| \\(2\cdot3\cdot5\\)              | 30     | 8                     |
| \\(2\cdot3\cdot5\cdot7\\)        | 210    | 48                    |
| \\(2\cdot3\cdot5\cdot7\cdot11\\) | 2310   | 480                   |

The complete one-sided count is

\\[ \boxed{\varphi(W)=\prod\_{q\mid W}(q-1).} \\]

### 9.2 Factorial anchoring

For \\(A=N!\\),

\\[ \boxed{A\bmod d=0\quad(1\le d\le N).} \\]

Hence

\\[ \boxed{(A+h)\bmod d=h\bmod d.} \\]

This synchronizes prime, composite, and prime-power moduli within the declared range.

The distinction matters to PrimeEX: a primorial carries each included prime once, whereas factorial valuations retain additional exponent depth.

For prime \\(q\le N\\),

\\[ \boxed{ v_q(N!)=\sum\_{j\ge1} \left\lfloor\frac N{q^j}\right\rfloor. } \\]

This supplies the complete prime-power zero hierarchy of the factorial lighthouse.

### 9.3 Arbitrary anchors

For any integer anchor \\(A\\), let

\\[ A=dQ_A+r_A. \\]

Then for any integer displacement \\(h\\),

\\[ \boxed{ (A+h)\bmod d=(r_A+h)\bmod d. } \\]

Every OMC phase can therefore be transferred to an arbitrary anchor by retaining its initial residue vector.

The project has also studied factorial brackets and primorial cosets to describe a target relative to nearby known anchor multiples.

The primary arithmetic object remains the target's own full modular signature. The anchor supplies a coordinate reference.

### 9.4 Quotient reciprocity

A further exact symmetry applies at the square-root boundary.

Let \\(d>0\\), \\(d^2\le n\\), and

\\[ n=dQ+r,\qquad0\le r\<d. \\]

Then \\(Q\ge d\\), so the same equality is also a valid quotient–remainder decomposition with the divisor and quotient exchanged:

\\[ \boxed{ C_d(n)=(Q,r),\qquad C_Q(n)=(d,r). } \\]

For example,

\\[ 30=4\cdot7+2=7\cdot4+2. \\]

The quotient-reciprocal coordinates share the remainder \\(2\\).

At zero remainder, this specializes to factor-pair symmetry. At positive remainder, it is a broader Euclidean reciprocity relation.

### 9.5 Quotient bands

For fixed \\(n\\) and quotient \\(Q\ge1\\), define

\\[ B_Q(n)= \left\\{ d: \left\lfloor\frac nd\right\rfloor=Q \right\\}. \\]

Exactly,

\\[ \boxed{ B_Q(n)= \left\\{ d: \left\lfloor\frac n{Q+1}\right\rfloor \<d\le \left\lfloor\frac nQ\right\rfloor \right\\}. } \\]

Thus

\\[ \boxed{ |B_Q(n)| = \left\lfloor\frac nQ\right\rfloor - \left\lfloor\frac n{Q+1}\right\rfloor. } \\]

This supplies an all-integer rule for the changing geometric width of the modular quotient bands.

## 10. Complete CRT counting and Wave/Flicker transport

Let \\(W\\) be a squarefree product of selected prime generators.

For a target \\(E\\), define the complete raw paired residue set

\\[ \mathcal A_W(E)= \left\\{ 0\le a\<W: \gcd(a,W)=1,\quad \gcd(E-a,W)=1 \right\\}. \\]

At each prime \\(q\mid W\\), the forbidden residues are \\(0\\) and \\(E\bmod q\\), with \\(\nu_q(E)\\) distinct positions.

By the Chinese Remainder Theorem,

\\[ \boxed{ |\mathcal A_W(E)| = \prod\_{q\mid W}(q-\nu_q(E)). } \\]

This is a universal exact finite-period theorem, for every squarefree wheel and target.

Its corresponding full-period density is

\\[ \boxed{ \delta_W(E) = \prod\_{q\mid W} \left(1-\frac{\nu_q(E)}q\right). } \\]

### Example: \\(E=100\\), wheel \\(W=30\\)

The raw acceptable residue classes are

\\[ \boxed{\\{11,17,23,29\\}\pmod{30}.} \\]

Within the actual lower endpoint interval \\(3\le a\le50\\), the raw placements are

\\[ \\{11,17,23,29,41,47\\}. \\]

The prime source \\(a=3\\) enters through the proper-endpoint or prime-self rescue rule, since a prime's self-divisibility is a terminal zero coordinate.

This illustrates the relationship between a complete modular period and its actual physical placements.

### 10.1 Wave coordinates

Write an absolute lower endpoint as

\\[ \boxed{a=jW+s,\qquad 0\le s\<W.} \\]

Here \\(j\\) is the period quotient and \\(s\\) the position within the wheel.

For every \\(q\mid W\\),

\\[ a\bmod q=s\bmod q. \\]

Thus raw wheel membership repeats across complete periods.

The actual paired product is

\\[ \boxed{ a(E-a)=M^2-r^2, \qquad r=M-a. } \\]

This connects the OMC period coordinate directly to the physical MUR radius and the project's parabolic product geometry.

### 10.2 Higher-prime Flicker

Introduce a new prime \\(q\\) with \\(q\nmid W\\).

For a fixed previous residue \\(s\\), the two forbidden quotient positions are

\\[ \boxed{ j\equiv-sW^{-1}\pmod q } \\]

and

\\[ \boxed{ j\equiv(E-s)W^{-1}\pmod q. } \\]

They coincide precisely when \\(q\mid E\\).

Therefore, among a complete \\(q\\)-position quotient orbit, the exact raw surviving placement count is

\\[ \boxed{q-\nu_q(E).} \\]

This is the mathematical basis for the project's Wave/Flicker treatment of newly introduced prime generators.

### 10.3 Physical window clipping

For an inclusive interval \\([a,b]\\), the number of placements of a residue \\(s\\) in the progression \\(jW+s\\), with \\(j\ge0\\), is obtained by counting its actual integer positions.

Where the interval is nonempty and \\(a\ge0\\), this can be written using mathematical integer floors as

\\[ \boxed{ F_W(a,b;s)= \left\lfloor\frac{b-s}{W}\right\rfloor - \left\lfloor\frac{a-1-s}{W}\right\rfloor. } \\]

Summing the appropriate residue classes, and incorporating the proper prime-self correction, gives the physically placed population.

This supports the exact decomposition

\\[ \boxed{ \text{placed count} = \text{complete-block count} +\text{terminal remainder count} +\text{proper-source correction}. } \\]

The source-reviewed Lean modules include `CRTFiniteProductCount`, `CRTCanonicalBlock`, `CRTOffsetSemantics`, `TrackA_ExactPlacedPrefix`, `TrackA_PrimorialBlockTransfer`, and `TrackA_FlickerPhysicalBridge`.

They provide several formal components of this transport, including raw CRT counting, actual placements, frame transfer, and proper-owner corrections.

Source: [S05 — OMC, Full Modular Signature, Lighthouse, Primorial Prefix Cosets and Physical Wave Lifts](https://drive.google.com/file/d/1_i4LXXeYTol2WoywGgH-sml7zWe6ecgx/view?utm_source=chatgpt.com).

## 11. OMC first ownership, overlap removal, and MUR mass summation

This is one of the most important established arithmetic developments.

OMC retains both the full obstruction incidence and the uniquely assigned first owner.

For the strict-half source-prime universe, let

\\[ H_q(E)= \\#\left\\{ p\in\mathcal P_E^{<}: E-p\text{ composite},\ \operatorname{lpf}(E-p)=q \right\\}. \\]

Every composite complement has a unique least prime factor.

Consequently the owner populations are pairwise disjoint, and

\\[ \boxed{ K(E)=G(E)+\sum_qH_q(E). } \\]

This is exact for every admissible even target \\(E\\).

At a prime cutoff \\(t\\), define the remaining population

\\[ R_t(E)=K(E)-\sum\_{q\le t}H_q(E). \\]

Then

\\[ \boxed{ R_t(E)=G(E)+\sum\_{q>t}H_q(E). } \\]

The formula gives a conservation law:

- \\(G(E)\\) is the prime-complement population.
- \\(H_q(E)\\) is the new composite population acquired by owner \\(q\\).
- The remaining higher-owner sum records the composite tail beyond the current cutoff.

For the complete square-root horizon, the higher-owner sum is zero, giving

\\[ \boxed{R\_{\rm complete}(E)=G(E).} \\]

### 11.1 Full overlapping owner incidences

Define

\\[ d_E(p)=|O_E(p)|. \\]

A composite complement may have multiple eligible prime owners.

The raw incidence count is

\\[ I(E)=\sum\_{p\in\mathcal P_E^{<}}d_E(p). \\]

Let \\(U(E)\\) be the number of obstructed source-prime layers.

Then

\\[ \boxed{ I(E)-U(E) = \sum\_{\substack{p\in\mathcal P_E^{<}\\\d_E(p)\ge1}} (d_E(p)-1). } \\]

This is an exact excess-incidence identity.

The project's full-owner research can retain the overlap data while the LPF ledger counts each composite once.

### 11.2 Bonferroni and inclusion–exclusion identities

For a candidate with \\(d\ge1\\) distinct owners, define its truncated inclusion–exclusion weight

\\[ t_k(d)= \sum\_{j=1}^{k}(-1)^{j+1}\binom dj. \\]

The binomial identity gives

\\[ \boxed{ t_k(d) = 1+(-1)^{k+1}\binom{d-1}{k}. } \\]

For the summed union quantities,

\\[ \boxed{ T_4 = U-\sum\_{\rm covered}\binom{d-1}{4} \le U, } \\]

\\[ \boxed{ T_5 = U+\sum\_{\rm covered}\binom{d-1}{5} \ge U. } \\]

In particular,

\\[ \boxed{ T_5-U = \sum\_{\rm covered}\binom{d-1}{5}. } \\]

Scope: Exact for every finite obstruction system with owner multiplicity \\(d\\), including arbitrary depths.

A bounded simplification from the September 18 owner research is especially useful.

For the project's strict odd-prime complement population with even \\(E\le358{,}746\\), every composite complement has at most six distinct odd prime factors. The product of the seven smallest odd primes is

\\[ 3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19 =4{,}849{,}845. \\]

Consequently the fifth-order correction simplifies to

\\[ \boxed{ T_5(E)-U(E) = \\#\\{\text{strict composite layers with six active owners}\\} } \\]

through the stated target bound.

For arbitrary owner depth, the full binomial-weighted formula continues to apply. A depth-seven layer contributes \\(\binom65=6\\), and a depth-eight layer contributes \\(\binom75=21\\).

This supplies both a bounded simplification and an all-depth exact identity.

### 11.3 Physical two-endpoint ownership

The broader MUR carrier includes actual physical pairs, with either endpoint eligible for composite ownership.

For each stage \\(q\\), let \\(B_q(M)\\) be its set of properly obstructed physical radii.

Write

\\[ \mathcal U\_{\<q}=\bigcup\_{p\<q}B_p(M), \qquad \mathcal U\_{\le q}=\bigcup\_{p\le q}B_p(M). \\]

The number of newly obstructed radii is

\\[ \boxed{ N_q= |B_q(M)\setminus\mathcal U\_{\<q}| = |\mathcal U\_{\le q}|-|\mathcal U\_{\<q}|. } \\]

Equivalently,

\\[ \boxed{ |\mathcal U\_{\le q}| = |\mathcal U\_{\<q}|+N_q. } \\]

This is a universal finite-set identity.

The strict prime-source OMC population and the full physical MUR population are connected by source-selection and placement maps. Their individual count identities retain their respective domains.

Source: [5UP / 5iBER Architecture v3 — FiberSpace, MUR, OMC and Affine-Coset / CRT Structure](https://drive.google.com/file/d/1hc-nQZgZWIImKHmq_qrd18DUaxjJ8fEz/view?utm_source=chatgpt.com).

## 12. OMC with the Procession of Squares, Exact Species, and the Pincer

A more recent development connects OMC to the geometry of the two complementary endpoints themselves.

Let

\\[ E=2M,\qquad a=M-r,\qquad b=M+r. \\]

Define the product

\\[ N=ab. \\]

Then

\\[ \boxed{N=M^2-r^2.} \\]

This is the parabola used throughout the 5UP physical-carrier research.

The associated squared hypotenuse is

\\[ H=a^2+b^2=2(M^2+r^2). \\]

Together they satisfy

\\[ \boxed{E^2=H+2N.} \\]

These identities hold for every admissible integer pair.

### 12.1 The OMC Pincer

Define the least-prime-factor coordinate

\\[ U(N)=\operatorname{LPF}(N) \\]

and the greatest divisor at or below the square root

\\[ V(N)= \max\\{d:d\mid N,\ d^2\le N\\}. \\]

For \\(1\<a\<b\\), the project's unrestricted pincer theorem is

\\[ \boxed{ U(ab)=a\ \land\ V(ab)=a \iff \operatorname{Prime}(a) \ \land\ \bigl(\operatorname{Prime}(b)\lor b=a^2\bigr). } \\]

This is the exact classification recorded in the October 24–27 pincer development and identified in the Lean source as `semiprime_pincer_or_cube`.

Under the additional hypothesis \\(a\nmid b\\), it specializes to

\\[ \boxed{ U(ab)=a\land V(ab)=a \iff \operatorname{Prime}(a)\land\operatorname{Prime}(b). } \\]

The special additional family is

\\[ (a,b)=(p,p^2), \\]

with

\\[ N=p^3,\qquad E=p(p+1). \\]

The October 24 MCE research classified this cube family modulo 420 and 210.

Its possible even target residues occupy 48 of the 210 even residue classes modulo 420. Consequently, the other 162 even classes modulo 420 arithmetically exclude that cube-pincer configuration.

Modulo 210, the corresponding class counts are 24 and 81 among the 105 even residue classes.

These statements give universal modular exclusions for the specifically defined cube family.

### 12.2 Exact Species

OMC also interfaces with the native Exact Species classification.

For

\\[ n=\prod_p p^{e_p}, \\]

the canonical exponent allocation in the October 17 research provides

\\[ \boxed{n=RS^2C^3,} \\]

where the factors are constructed from the prime-specific singleton, square, and cube contributions.

This permits an OMC obstruction to retain several simultaneous descriptions:

- The physical endpoint and its modular position.
- Its LPF and GPF.
- Its unique first owner.
- Every prime in its full support.
- Its exponent depth at each prime.
- Its canonical Exact Species.
- Its corresponding factor-pair geometry.

For instance, a rough upper semiprime \\(b=pq\\) can be labeled by its two prime contributors, while the paired product \\(N=a\\,pq\\) has its own Exact Species representation.

The two products belong to distinct levels of the calculation: \\(b\\) is one complementary endpoint; \\(N\\) is the product of both endpoints.

### 12.3 Secant and angular extensions

The October 27 integration checkpoint connects the same radius to angular and secant geometry:

\\[ \tan\theta=\frac{M-r}{M+r}, \qquad \tan\phi=\frac rM. \\]

The relationship is

\\[ \boxed{ \tan\theta= \frac{1-\tan\phi}{1+\tan\phi}. } \\]

For ordered radii \\(r_1\<r_2\\), let \\(d=r_2-r_1\\). Then the exact product displacement is

\\[ \boxed{ N(r_1)-N(r_2)=d(r_1+r_2). } \\]

The corresponding squared-hypotenuse displacement is

\\[ \boxed{ H(r_2)-H(r_1)=2d(r_1+r_2). } \\]

These equations allow OMC modular and owner events to be transported into precise physical gap, product, angular, and quotient-band coordinates.

Source: [Track A Secant–Parabola, Angular Selector and OMC Pincer Integration — October 27](https://drive.google.com/file/d/1x2EVC5_lIhk3KP7gjqpSXrpciwASRM-H/view?utm_source=chatgpt.com).

## 13. Other mathematical and computational applications

The OMC architecture can be applied beyond the original Goldbach countercase formulation.

| Application                        | OMC mechanism                                                     | Mathematical status                                                                                |
| ---------------------------------- | ----------------------------------------------------------------- | -------------------------------------------------------------------------------------------------- |
| Goldbach representations           | Prime-source complement fibers and exact owner coverage           | Exact formulation; universal coverage is the principal theorem objective                           |
| Goldbach countercase               | Fully saturated owner incidence set                               | Exact necessary-and-sufficient countercase condition                                               |
| Twin-prime and fixed-gap systems   | Simultaneous modular conditions on \\(n,n+h\\)                    | Universal congruence framework; particular infinitude questions are independent theorem objectives |
| Generalized additive partitions    | Multiple complementary endpoints with fixed total                 | Exact additive identities; dependent multi-fiber construction                                      |
| Prime and composite classification | Proper zero rays and LPF/PrimeEX profiles                         | Universal primality and factorization theorems                                                     |
| Semiprime ownership                | LPF, GPF, cofactor and Exact Species                              | Universal classification identities                                                                |
| Prime-power analysis               | \\(q^j\\) divisibility and exponent-depth fibers                  | Universal valuation identities                                                                     |
| Modular wave dynamics              | CRT period, quotient orbit, higher-prime Flicker                  | Universal complete-orbit counting                                                                  |
| Local density calculation          | Exact finite wheel population and clipped placement               | Exact finite counting                                                                              |
| Topological set covering           | Obstruction incidence graph and owner hypergraph                  | Exact finite combinatorics                                                                         |
| Profinite modular geometry         | Inverse limits and clopen residue cylinders                       | Standard mathematical topology; OMC application is a research extension                            |
| High-performance computing         | Bitpacked residue masks, distributed fibers, cached owner ledgers | Implemented experimental methods and proposed scaling workflows                                    |
| Formal theorem verification        | Native PrimeEX, modular signatures, owner/species and MUR bridges | Multiple Lean source components and acceptance records                                             |

### 13.1 Greatest-prime-factor owner analysis

Another applicable all-integer identity comes from semiprimes.

Let \\(p_n\\) denote the \\(n\\)-th prime. The semiprimes whose greatest prime factor is exactly \\(p_n\\) are

\\[ p_1p_n,\ p_2p_n,\ \ldots,\ p_np_n. \\]

They are distinct, so

\\[ \boxed{ \\#\\{\text{semiprimes with GPF }p_n\\}=n } \\]

when the population is taken over all semiprimes with that greatest prime factor.

This gives a universal exact semiprime-owner population, including the square \\(p_n^2\\).

It can be compared with OMC's LPF first-owner distribution and the exact semiprime species ledger.

### 13.2 General multi-complement OMC

A natural extension replaces two complements by \\(k\\) endpoints:

\\[ a_1+\cdots+a_k=E. \\]

For each endpoint, retain a modular and exponent signature, with a common target constraint

\\[ \boxed{ \sum\_{i=1}^k(a_i\bmod q)\equiv E\pmod q. } \\]

The resulting dependent family is a higher-arity OMC construction.

Applications include three-prime additive problems, constrained additive partitions, multi-pattern sieves, and generalized complement incidence hypergraphs.

### 13.3 General CRT compatibility

A useful extension of the squarefree-prime CRT formulation allows arbitrary positive moduli \\(m_i\\), including composite moduli and prime powers.

The congruence system

\\[ x\equiv a_i\pmod{m_i} \\]

has a solution exactly when

\\[ \boxed{ a_i\equiv a_j\pmod{\gcd(m_i,m_j)} \quad\text{for every pair }i,j. } \\]

A compatible system has a solution class modulo

\\[ \operatorname{lcm}(m_1,\ldots,m_k). \\]

This is the generalized Chinese Remainder Theorem. It supplies a universal compatibility rule for the proposed composite-modulus and prime-power OMC extensions.

### 13.4 OMC as a reusable computational database

The full OMC fiber can be expensive to generate repeatedly. The project's Python/HPC research has explored persistent storage of quotient, remainder, prime-factor, and obstruction data.

A reusable row could retain

\\[ (E,p,c,q,Q,r,v_q(c),\operatorname{LPF}(c), \operatorname{GPF}(c),\Omega(c),\omega(c)). \\]

Additional labels can identify source/candidate orientation, exact species, anchor phase, period quotient, radius, and first-owner stage.

This permits separate analyses of owner depth, CRT intersections, hard-case signatures, prime-density patterns, and phase-transfer behavior using the same underlying arithmetic dataset.

## 14. Established arithmetic results and bounded evidence

The following is the requested scope register.

### 14.1 Universal theorems and identities — valid to infinity

Each statement in this table is valid for every integer satisfying its stated domain assumptions.

| Theorem or identity           | Universal domain                                 | Mathematical result                                         |
| ----------------------------- | ------------------------------------------------ | ----------------------------------------------------------- |
| Euclidean division            | \\(n\ge0,d\ge1\\)                                | \\(n=dQ+r,\ 0\le r\<d\\)                                    |
| Complementary sum             | \\(a+b=E\\)                                      | \\(b=E-a\\)                                                 |
| Complementary reflection      | All positive moduli                              | \\(b\equiv E-a\pmod d\\)                                    |
| Complement divisibility       | \\(d\ge1\\)                                      | \\(d\mid(E-a)\iff E\equiv a\pmod d\\)                       |
| Modular carry/borrow          | Valid integer endpoints and modulus              | Exact reconstructed quotient/remainder of sum or complement |
| Modular multiplication        | Valid quotient/remainder inputs                  | Exact product quotient and residue                          |
| Complementary zero distance   | \\(d\ge1\\)                                      | \\(D_d(n)=(-n)\bmod d\\)                                    |
| Prime obstruction certificate | Complement \\(c\ge2\\)                           | \\(O(c)=\varnothing\iff c\\) prime                          |
| LPF first ownership           | Composite \\(c\\)                                | Unique least prime divisor and disjoint owner class         |
| OMC owner conservation        | Every admissible even \\(E\\)                    | \\(K=G+\sum_qH_q\\)                                         |
| Cutoff remainder identity     | Every \\(E,t\\)                                  | \\(R_t=G+\sum\_{q>t}H_q\\)                                  |
| Saturation equivalence        | Every even \\(E\ge4\\)                           | \\(E\in\mathcal C\_{\rm OMC}\iff A(E)=\mathcal P_E\\)       |
| CRT paired residue count      | Every finite squarefree prime wheel              | \\(\prod\_{q\mid W}(q-\nu_q(E))\\)                          |
| Midpoint mirror collisions    | Every \\(E=2M\\) and prime modulus               | \\(r\equiv\pm M\pmod q\\)                                   |
| Prime-power collision depth   | Every prime \\(q,j\ge1\\)                        | Coalescence iff \\(q^j\mid E\\)                             |
| Factorization depth           | \\(n\ge1,d\ge2\\)                                | Prime valuation formula for \\(eDepth(n,d)\\)               |
| Omega factor counts           | \\(n\ge2\\)                                      | \\(\Omega=\sum v_p,\ \omega=\\#\operatorname{Supp}\\)       |
| Quotient reciprocity          | \\(d>0,d^2\le n\\)                               | Reciprocal quotient and modulus share remainder             |
| Quotient-band count           | \\(n,Q\ge1\\)                                    | Exact floor difference                                      |
| Bonferroni correction         | Every finite owner system                        | \\(t_k(d)=1+(-1)^{k+1}\binom{d-1}{k}\\)                     |
| Factorial reset               | \\(d\le N\\)                                     | \\(N!\equiv0\pmod d\\)                                      |
| Primorial reset               | Prime \\(q\mid W\\)                              | \\(W\equiv0\pmod q\\)                                       |
| Arbitrary anchor translation  | Every integer anchor and positive modulus        | Shifted residual equals shifted anchor phase                |
| Secant–parabola               | Admissible integer \\(M,r\\)                     | \\((M-r)(M+r)=M^2-r^2\\)                                    |
| OMC Pincer classification     | \\(1\<a\<b\\)                                    | LPF/PoS lock iff prime-pair or cube family                  |
| Exact species reconstruction  | Positive integers, canonical exponent allocation | \\(n=RS^2C^3\\)                                             |

These constitute a substantial body of universal arithmetic.

The distinction in scope is straightforward: the structural identities have universal quantifiers; the Goldbach closure objective asks for a further universal inequality or structural exclusion across the complete physical candidate population.

### 14.2 Reported formal Lean development

The October 23 source-review records identify original Lean theorem declarations supporting:

- Quotient–remainder encoding, reconstruction, and rebase.
- Complementary modular arithmetic, carry and borrow.
- Modular owner and cofactor matching.
- CRT residue product counts and canonical period blocks.
- Primorial block transport.
- Physical Wave/Flicker coordinates.
- Exact placed-prefix counts and proper-source correction.
- First-owner and species partitions on defined physical frames.

The October 27 pincer checkpoint identifies the guarded and unrestricted pincer theorem declarations, together with the OMC prime-obstruction equivalence.

These are source-inspected formal results, with build and artifact evidence recorded in their respective project checkpoints. The next unified verification operation is to audit the selected receiving kernel and its imported theorem interfaces, retaining its native functions and hypotheses.

### 14.3 Explicit bounded calculations and audits

The records reviewed provide the following finite evidence.

| Research record                           | Exact scope or output                                                                                      | Result                                                                                      |
| ----------------------------------------- | ---------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------- |
| S03 independent modular audit, October 23 | \\(266{,}436\\) assertions covering QR, complement, CRT, lift and owner tests in documented finite domains | 266,436 passed                                                                              |
| S05 independent arithmetic smoke audit    | Wheels 6, 30, 210; specified next-prime lifts; even \\(E=6,8,\ldots,300\\)                                 | 11,015 of 11,015 passed                                                                     |
| OMC complete first-owner census           | 1,056 distinct even targets; maximum \\(E=358{,}718\\)                                                     | Complete owner accounting at cutoff \\(q\le601\\)                                           |
| OMC CRT candidate comparison              | 308 selected candidates, four controls each                                                                | 1,232 comparison rows                                                                       |
| Historical hard-case ranking              | 179,367 eligible observed targets                                                                          | 1,000 hardest targets retained for ranking                                                  |
| Historical owner fingerprint              | \\(E=345{,}502\\)                                                                                          | 29,441 raw owner incidences, 14,144 obstructed source layers, 15,297 overlapping incidences |
| Fifth-order active-owner simplification   | Strict OMC even \\(E\le358{,}746\\)                                                                        | Correction equals the count of six-active-owner layers                                      |
| Primorial phase-transfer guide            | Reported completion scope: 93 targets, six primorial ±1 pairs                                              | Zero reported mirror mismatches                                                             |
| MCE 420/210 pilot                         | 419 even targets \\(E=4,6,\ldots,840\\)                                                                    | Explicit finite prime-pair witnesses                                                        |
| October 27 angular/OMC examples           | \\(E=420\\) and \\(E=840\\)                                                                                | Nine and fourteen certified screened prime-pair radii, respectively                         |

The September 22 complete-owner census deserves emphasis. For its 1,056 evaluated targets, the chosen owner cutoff of 601 exceeds the square-root horizon of every complement. Consequently, the final remaining population equals the exact strict prime-complement count for each evaluated target.

The original source also distinguishes its observed-data universe from an exhaustive contiguous scan. This preserves the precise scope of the 179,367-target ranking and the later CRT comparisons.

For further details, see [OMC Research Checkpoint — September 22, 2026](https://drive.google.com/file/d/1tVZOUZxDqHY6eYaRCwNOTQIF6QGVa5Zb/view?utm_source=chatgpt.com).

## 15. Further OMC rules and theorem-development opportunities

The project has already established exact mathematical expressions for several extensions whose strongest cross-track use can be developed further.

| Research direction                    | Mathematical object or target                                      | Intended connection                     |
| ------------------------------------- | ------------------------------------------------------------------ | --------------------------------------- |
| Universal non-saturation              | \\(D(E)+K(E)-U(E)\ge1\\) for every even \\(E\ge10\\)               | Strong Goldbach closure                 |
| Saturated configuration certification | An \\(E\\) with \\(A(E)=\mathcal P_E\\) and complete owners        | Counterexample certification            |
| Owner/coset compatibility             | Simultaneous \\(E-p=qz\\) equations across all source primes       | Structural countercase analysis         |
| Signed stage discrepancy              | \\(\Delta_j=Q_jS_j-LA_j\\) and exact recurrence                    | Prime-stage capacity and clipping       |
| Higher-order Bonferroni               | Weighted \\(\binom{d-1}{k}\\) correction for arbitrary owner depth | Overlap accounting                      |
| Arbitrary-anchor phase transfer       | \\((A+h)\bmod q\\) with complete quotient data                     | Lighthouse, Wave and Flicker            |
| Composite-modulus CRT                 | gcd-compatible residue cells with lcm period                       | Full Modular Signature                  |
| PrimeEX complementary carries         | First- and second-quotient carries plus valuation restrictions     | Exact exponent and species transport    |
| Profinite OMC topology                | Compatible residue cylinders and dependent fibers                  | Infinite modular refinement             |
| OMC/physical MUR adapter              | Source-prime complement fibers mapped to placed two-endpoint radii | Unified theorem consumer                |
| Pincer and species integration        | Prime-pair lock, cube family, square thresholds                    | Exact geometric candidate certification |
| Window-selection theorem              | A physical interval with a certified surviving candidate           | Alternative Goldbach closure route      |

### 15.1 The owner-map approach

One particularly interesting structural direction from the earlier Anti-Shield research is the hypothetical saturated-owner map.

If \\(E\\) is saturated in the strict source-prime convention, every source \\(p\\) has a composite complement. Assign

\\[ \boxed{ T_E(p)=\operatorname{lpf}(E-p). } \\]

Then

\\[ E-p=T_E(p)\\,z_p, \qquad z_p\ge T_E(p). \\]

For even \\(E\ge10\\), the first owner is an odd prime, and the square-root bound places it within the strict source-prime universe.

This supplies a finite directed map

\\[ T_E:\mathcal P_E^{<}\to\mathcal P_E^{<} \\]

under the saturation hypothesis.

Such a map has a cycle. The arithmetic research can then examine additional constraints arising from the common target \\(E\\), distinct source primes, quotient ordering, exponent depth, and CRT compatibility.

The historical \\(E=68\\) example records

\\[ T\_{68}(3)=5,\qquad T\_{68}(5)=3. \\]

This confirms that owner cycles can arise as ordinary local configurations and provides a concrete test case for stronger cycle-and-cofactor conditions.

### 15.2 The exact signed-discrepancy recurrence

For completeness, the September 18 phase-transfer work defines raw surviving physical counts \\(S_j\\), wheel products \\(Q_j\\), and full-period allowed products \\(A_j\\).

With physical length \\(L\\), define

\\[ \Delta_j=Q_jS_j-LA_j. \\]

Let the newly introduced prime at stage \\(j\\) be \\(q_j\\), and put

\\[ \operatorname{removed}\_j=S\_{j-1}-S_j. \\]

Then the exact recurrence is

\\[ \boxed{ \Delta_j = (q_j-\nu\_{q_j}(E))\Delta\_{j-1} + Q\_{j-1} \left[ \nu\_{q_j}(E)S\_{j-1} -q_j\operatorname{removed}\_j \right]. } \\]

Scope: Every finite stage sequence satisfying the displayed definitions and stage relations.

This is an established algebraic recurrence. The research extension is to derive an effective all-target bound from its stage terms, physical remainder, and owner/species information.

The corresponding full physical witness condition can be expressed as a strict positive survivor margin, using either the OMC union \\(D+K-U\\) or an equivalent correctly bridged physical MUR count.

## 16. Overall mathematical assessment

OMC has developed into a family of closely connected arithmetic constructions, rather than one fixed coordinate formula.

Its strongest established components are the following:

First, the dependent-fiber representation is exact. Each target and source prime identifies an individual complement, and that complement determines its modular, prime-power, and obstruction-owner structure.

Second, OMC provides an exact arithmetic countercase definition. A saturated OMC system is a complete cover of the canonical source-prime set. This gives a precise universal proposition to investigate and an exact certification condition for any constructed counterexample.

Third, the project has universal complement and reflection laws. Quotient/remainder carry and borrow, prime-power collision depth, reciprocal quotient coordinates, and CRT phase intersections are determined arithmetically for all integers in their specified domains.

Fourth, unique first ownership gives an exact disjoint population decomposition. The fundamental conservation equation

\\[ \boxed{K(E)=G(E)+\sum_qH_q(E)} \\]

holds for every admissible target, and the complete owner stage isolates the exact prime-complement population.

Fifth, the higher-dimensional geometry retains additional structure. PrimeEX exponent depth, Exact Species, factorial/primorial synchronization, zero-distance coordinates, Wave/Flicker motion, and the OMC Pincer offer multiple compatible views of the same underlying arithmetic.

The central universal research objective can be stated compactly as

\\[ \boxed{ \forall E\in2\mathbb N,\ E\ge4,\quad |\mathcal P_E|-|A(E)|\ge1. } \\]

An equivalent strict-half formulation for \\(E\ge10\\) is

\\[ \boxed{ D(E)+K(E)-U(E)\ge1. } \\]

These place the Goldbach question directly inside the OMC set and owner framework, with the universal definitions, modular identities, exact first-owner accounting, finite audits, and formalized arithmetic available as theorem dependencies.

The broadest interpretation of OMC is therefore:

> OMC is an indexed arithmetic topology that represents complementary integers through their complete modular positions, factorization depths, reflection relationships, and obstruction incidences. Its source-prime specialization expresses Goldbach countercases as fully saturated modular-owner configurations, while its full-modular and physical variants provide exact tools for investigating those configurations at arbitrary scales.

The most relevant primary project references are the [Original OMC Methodology Conversation](https://drive.google.com/file/d/1GWZrOBMeMj5cQ2SsRPkGONBeP5fZKNU1/view?utm_source=chatgpt.com), [S03 Full Modular OMC and Ordered Cosets Review](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com), and the [5iBER Mathematical Architecture](https://drive.google.com/file/d/1hc-nQZgZWIImKHmq_qrd18DUaxjJ8fEz/view?utm_source=chatgpt.com). Together with the PrimeEX and pincer handoffs cited above, these provide the principal source trail for the formulations and results presented here.


----------------------

# Window-Selection Theorem and the OMC–Physical MUR Adapter

## Mathematical foundations, universal identities, topology, modular rules, implementation, and applications

5UP–MUR–Space | Research synthesis | October 29, 2026

The Window-Selection Theorem and the OMC–Physical MUR Adapter are closely related parts of the 5UP research architecture.

The Window-Selection Theorem concerns how to select a finite portion of the Goldbach candidate space and certify that the selected portion contains at least one prime pair. Its mathematics includes finite-set cardinalities, modular incidence, first-owner overlap, window translation, exact boundary corrections, and weighted averaging over multiple placements.

The OMC–Physical MUR Adapter connects modular complement and ownership information to the actual midpoint/radius coordinates used by the MUR engine. It provides exact correspondences between modular zero conditions, proper composite obstructions, disjoint first-owner classes, overlap corrections, and the physical signed-discrepancy ledger.

Their joint objective can be expressed as

\\[ \boxed{ \text{Exact modular information} \longrightarrow \text{Physical candidate positions} \longrightarrow \text{Certified surviving windows}. } \\]

The project records establish universal finite-set and modular identities for this construction. They also identify the additional quantitative window-selection theorem sought for an all-target Goldbach conclusion.

I found three particularly important sources: the original 5UP Director Assignments, which states the window theorem's mathematical contract; the October 17 K07-002 UnitModular/Physical MUR Integration, which examines the actual Lean adapter and overlap bridges; and the September 15 Step 7 Movable Windows plan, which records the finite testing methodology.

# Part I — Window-selection theorem

## 1. The physical candidate space

Let the even target be

\\[ E=2M,\qquad M\ge3. \\]

Every canonical unordered Goldbach pair has the form

\\[ \boxed{ L=M-R,\qquad U=M+R, } \\]

with

\\[ L+U=2M. \\]

Here \\(R\\) is the physical midpoint offset, and \\(L\le U\\).

For the main odd-prime physical carrier, define

\\[ \boxed{ \mathcal R_M= \left\\{ R\in\mathbb N: R\le M-3,\quad R\bmod2\ne M\bmod2 \right\\}. } \\]

The corresponding lower endpoints are precisely the odd integers from \\(3\\) through \\(M\\).

Its exact cardinality is

\\[ \boxed{ A(M)=|\mathcal R_M| =\left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

When \\(M\\) is odd, \\(R=0\\) is included, representing the equal-endpoint candidate \\((M,M)\\).

The boundary target \\(E=4\\) has the explicit pair \\(2+2\\). The main odd-prime physical formulation covers \\(E\ge6\\).

### Source and radius are equivalent coordinate descriptions

Define the lower source

\\[ s=M-R. \\]

Then

\\[ \boxed{R=M-s,\qquad U=E-s.} \\]

Thus every physical radius corresponds to exactly one canonical lower-source coordinate.

This is an arithmetic bijection between the physical radius carrier \\(\mathcal R_M\\) and its lower-source carrier

\\[ \boxed{ \mathcal S_M= \\{s:3\le s\le M,\ s\text{ odd}\\}. } \\]

The bijection is the first fundamental ingredient of the OMC–MUR integration.

Proof scope: Universal, for every \\(M\ge3\\).

## 2. The exact window-incidence identity

Let \\(S\\) be any finite subset of \\(\mathcal R_M\\).

For each physical radius \\(R\\), let \\(m_M(R)\\) be the number of distinct prime stages that properly obstruct at least one endpoint.

A prime \\(p\\) properly obstructs \\(R\\) when

\\[ \boxed{ (p\mid M-R\ \land\ p\<M-R) \quad\lor\quad (p\mid M+R\ \land\ p\<M+R). } \\]

A prime striking both endpoints counts once in \\(m_M(R)\\), matching the project's paired-obstruction union.

For each window \\(S\\), define four quantities:

\\[ \boxed{ K(S)=|S| } \\]

\\[ \boxed{ I(S)=\sum\_{R\in S}m_M(R) } \\]

\\[ \boxed{ P(S)=\sum\_{R\in S}\max(m_M(R)-1,0) } \\]

\\[ \boxed{ G(S)= \\#\\{R\in S:m_M(R)=0\\}. } \\]

Their interpretations are:

| Quantity   | Meaning                                           |
| ---------- | ------------------------------------------------- |
| \\(K(S)\\) | Number of legal physical candidates in the window |
| \\(I(S)\\) | Raw proper-prime incidence mass                   |
| \\(P(S)\\) | Repeated-owner overlap credit                     |
| \\(G(S)\\) | Goldbach witnesses in the window                  |

The project's central window identity is

\\[ \boxed{ K(S)+P(S)=I(S)+G(S). } \\]

Equivalently,

\\[ \boxed{ G(S)=K(S)-I(S)+P(S). } \\]

### Universal proof

For every nonnegative integer \\(m\\),

\\[ 1+\max(m-1,0) = m+\mathbf1\_{\\{m=0\\}}. \\]

Apply this identity to \\(m=m_M(R)\\), then sum over all \\(R\in S\\).

The resulting equality is exact for every finite legal window.

The project also states this as

\\[ \boxed{ G(S)>0 \iff I(S)\<K(S)+P(S). } \\]

Since every zero-incidence candidate has two prime endpoints under the complete proper-factor inventory, this is an exact physical Goldbach witness criterion.

Status: Universal arithmetic theorem.

This identity is explicitly the mathematical contract in the project's 5UP Director Assignments. It applies equally to midpoint windows, extremis windows, translated windows, unions of windows, and arbitrary finite subsets of the legal physical carrier.

## 3. The conditional window-selection theorem

Suppose we can derive an upper bound \\(U(M,S)\\) on raw incidence and a lower bound \\(L(M,S)\\) on prior-overlap credit:

\\[ \boxed{ I(S)\le U(M,S), } \\]

\\[ \boxed{ L(M,S)\le P(S). } \\]

Then the universal window identity gives

\\[ G(S) = K(S)-I(S)+P(S) \ge K(S)-U(M,S)+L(M,S). \\]

Consequently, the following implication is a theorem:

\\[ \boxed{ U(M,S)\<K(S)+L(M,S) \quad\Longrightarrow\quad G(S)\ge1. } \\]

This is the central certified-window selection criterion.

### Why the bound orientation matters

Raw incidence represents obstruction cost, so the useful bound is an upper bound.

Prior overlap represents repeated counting of the same obstructed physical position, so the useful bound is a lower bound.

The two bounds work together:

\\[ \boxed{ \text{certified surviving capacity} = \text{candidate mass} - \text{incidence ceiling} + \text{overlap floor}. } \\]

This is one of the most important mathematical design choices in the 5UP window program.

### The universal selection objective

Let \\(\mathcal A_M\\) be a prescribed family of admissible windows.

The desired all-target quantitative theorem takes the form

\\[ \boxed{ \forall M\ge M_0,\  \exists S\in\mathcal A_M: U(M,S)\<K(S)+L(M,S). } \\]

Combined with the certified-window criterion, it yields

\\[ \boxed{ \forall M\ge M_0,\  \exists R\in\mathcal R_M: \operatorname{Prime}(M-R) \land \operatorname{Prime}(M+R). } \\]

The recorded research status places this last, uniform quantitative selection inequality among the active theorem-development objectives. The exact window identities, conditional implication, and finite audits form its established foundation.

## 4. Sliding windows and exact boundary transport

There are two useful descriptions of a window: a physical interval of integer coordinates and a consecutive interval of legal candidate rows.

For the physical lower-source coordinate \\(s\\), a half-open integer window is

\\[ \boxed{ W\_{a,L}(M)= \\{s\in\mathcal S_M:a\le s\<a+L\\}. } \\]

Its radius image is

\\[ \boxed{ \\{M-s:s\in W\_{a,L}(M)\\}. } \\]

A length-\\(L\\) integer interval can contain different numbers of odd candidates depending on its parity and physical clipping. Consequently, the candidate cardinal \\(K(W\_{a,L})\\) is counted from the actual legal rows.

### 4.1 Canonical row indexing

Let

\\[ n=\left\lfloor\frac{M-1}{2}\right\rfloor. \\]

Index the physical lower candidates in increasing order:

\\[ \boxed{ s_j=3+2j,\qquad 0\le j\<n. } \\]

The corresponding radius is

\\[ \boxed{R_j=M-3-2j.} \\]

This gives an exact index system containing \\(n\\) consecutive canonical positions.

A window of \\(\ell\\) consecutive canonical rows is

\\[ \boxed{ \mathcal W\_{a,\ell} = \\{s_a,\ldots,s\_{a+\ell-1}\\}, \quad 0\le a\le n-\ell. } \\]

For \\(1\le\ell\le n\\), its candidate count is exactly

\\[ \boxed{K(\mathcal W\_{a,\ell})=\ell.} \\]

Its lower-source span has integer width \\(2\ell-1\\).

This is the natural distinction between the project's 151-candidate historical windows and a window containing 151 consecutive integers.

### 4.2 Exact sliding recurrence

Let \\(F(j)\\) be any arithmetic statistic attached to canonical candidate row \\(j\\). Define its length-\\(\ell\\) window sum

\\[ F\_{a,\ell}=\sum\_{j=a}^{a+\ell-1}F(j). \\]

For adjacent admissible starts,

\\[ \boxed{ F\_{a+1,\ell}+F(a) = F\_{a,\ell}+F(a+\ell). } \\]

Proof: The two windows share their \\(\ell-1\\) interior rows. One outgoing row is exchanged for one incoming row.

Apply this to the local obstruction multiplicity \\(m_j\\), the overlap excess \\(p_j=\max(m_j-1,0)\\), and witness indicator \\(g_j=\mathbf1\_{\\{m_j=0\\}}\\):

\\[ \boxed{ I\_{a+1,\ell}+m_a = I\_{a,\ell}+m\_{a+\ell} } \\]

\\[ \boxed{ P\_{a+1,\ell}+p_a = P\_{a,\ell}+p\_{a+\ell} } \\]

\\[ \boxed{ G\_{a+1,\ell}+g_a = G\_{a,\ell}+g\_{a+\ell}. } \\]

These are exact for every admissible window, at every target size.

They give a computational advantage: once the first window has been counted, each translation requires only the outgoing and incoming row statistics.

### 4.3 Fixed target versus changing target

For a fixed target \\(E=2M\\), moving a source window upward by two preserves the sum of the endpoints:

\\[ \boxed{ (s,E-s)\mapsto(s+2,E-s-2). } \\]

In radius coordinates,

\\[ \boxed{R\mapsto R-2.} \\]

For movement between targets \\(E\mapsto E+2h\\), the complementary map depends on the chosen source-retention rule.

If the lower source is retained,

\\[ (s,E-s)\mapsto(s,E+2h-s). \\]

If the upper source is retained,

\\[ (s,E-s)\mapsto(s+2h,E-s). \\]

These are distinct transports. Both follow from elementary arithmetic and can be represented by separate Lean adapters.

## 5. The weighted window-coverage theorem

This is the key result for selecting among all possible placements.

Fix a finite ordered carrier of \\(n\\) legal candidate rows, indexed

\\[ 0,1,\ldots,n-1. \\]

Choose a fixed window width

\\[ 1\le\ell\le n. \\]

Every permissible starting index is

\\[ a\in\\{0,1,\ldots,n-\ell\\}. \\]

There are exactly

\\[ \boxed{n-\ell+1} \\]

possible windows.

### 5.1 How many windows contain a given position?

A row \\(j\\) belongs to the window starting at \\(a\\) exactly when

\\[ a\le j\<a+\ell. \\]

The admissible starts therefore satisfy

\\[ \max(0,j-\ell+1) \le a\le \min(j,n-\ell). \\]

The exact window-coverage multiplicity is

\\[ \boxed{ w\_\ell(j)= \min(j,n-\ell) - \max(0,j-\ell+1)+1. } \\]

For every row,

\\[ \boxed{1\le w\_\ell(j)\le\ell.} \\]

The function has a rise–plateau–fall shape (with a shortened plateau for wide windows).

### 5.2 Visual example

Take seven legal positions and windows of three consecutive positions.

Exact sliding-window coverage multiplicity

Row

0

1

2

3

4

5

6

W0

W1

W2

W3

W4

Weight

1

2

3

3

3

2

1

Every position appears in at least one window. Interior positions can occur in three windows, while endpoint positions occur in one.

The total coverage weight is

\\[ \boxed{ \sum\_{j=0}^{n-1}w\_\ell(j) = \ell(n-\ell+1). } \\]

Proof: Count the incidence pairs \\((j,a)\\) in two ways. Each of the \\(n-\ell+1\\) windows contains exactly \\(\ell\\) rows.

### 5.3 Weighted sum of witness counts

Let \\(g_j\\) be the prime-pair indicator at physical row \\(j\\).

Then

\\[ G(\mathcal W\_{a,\ell}) = \sum\_{j=a}^{a+\ell-1}g_j. \\]

Summing over all permissible placements gives

\\[ \boxed{ \sum\_{a=0}^{n-\ell} G(\mathcal W\_{a,\ell}) = \sum\_{j=0}^{n-1}w\_\ell(j)g_j. } \\]

This is the exact window-coverage identity.

Its universal consequences include:

\\[ \boxed{ G(\mathcal S_M) \le \sum_a G(\mathcal W\_{a,\ell}) \le \ell\\,G(\mathcal S_M). } \\]

Since every row has positive coverage weight, the following equivalence also holds:

\\[ \boxed{ G(\mathcal S_M)>0 \iff \exists a:\ G(\mathcal W\_{a,\ell})>0. } \\]

This is a universal finite combinatorial theorem for any admissible \\(n,\ell\\).

The project's quantitative window-selection problem is to produce a positive lower bound on the weighted sum from independently established modular and owner information.

### 5.4 The exact integer-coordinate version in the living theorem registry

The R011 registry uses integer starts

\\[ 2\le a\le M+1-L \\]

and half-open windows \\([a,a+L)\\).

For a retained physical lower-source position \\(x\\), the exact number of those windows containing \\(x\\) is

\\[ \boxed{ w_L(x) = \max\left( 0,\ \min(x,M+1-L) - \max(2,x+1-L) +1 \right). } \\]

For \\(x\\) in the admissible retained source domain,

\\[ 1\le w_L(x)\le L. \\]

This is the integer-grid version of the same double-counting theorem.

The project identifies a corresponding native `KernelReview H3` sliding-start coverage interface and an `H2` weighted first-owner overlap interface. The R011 record supplies the arithmetic connection from these interfaces to the physical residual owner ledger.

## 6. Matched-overlap window certificates

The R011 research developed a refinement of the raw incidence criterion, using disjoint pairwise owner-intersection credits.

Let \\(V\\) be the selected physical carrier after a chosen preliminary stage, and let \\(A_i\subseteq V\\) be the later proper-owner strike sets.

For a local window \\(W\subseteq V\\), write

\\[ k(x)=\\#\\{i:x\in A_i\\}. \\]

Choose a matching \\(\mathcal M\\) of owner labels, so each selected pair of labels is disjoint from every other pair at the label level.

Let

\\[ c\_{\mathcal M}(x) = \\#\\{(i,j)\in\mathcal M:x\in A_i\cap A_j\\}. \\]

The R011 local certificate is

\\[ \boxed{ B_W(\mathcal M) = |W| - \sum_i|A_i\cap W| + \sum\_{(i,j)\in\mathcal M}|A_i\cap A_j\cap W|. } \\]

The project proves arithmetically that

\\[ \boxed{ B_W(\mathcal M) = G(W) - \sum\_{\substack{x\in W\\\k(x)\ge1}} \bigl(k(x)-1-c\_{\mathcal M}(x)\bigr). } \\]

Because the matching uses each owner label at most once,

\\[ c\_{\mathcal M}(x)\le\left\lfloor\frac{k(x)}2\right\rfloor \le k(x)-1 \qquad(k(x)\ge1). \\]

Therefore

\\[ \boxed{B_W(\mathcal M)\le G(W).} \\]

The certificate is a rigorous lower bound on the actual witness count.

A positive certificate gives

\\[ \boxed{ B_W(\mathcal M)\ge1 \implies G(W)\ge1. } \\]

### 6.1 Weighted matching theorem

For a fixed matching \\(\mathcal M\\), summing the local certificates over all windows gives

\\[ \boxed{ \sum_a B\_{\mathcal W_a}(\mathcal M) = \sum_x w(x) \bigl(1-k(x)+c\_{\mathcal M}(x)\bigr). } \\]

This follows by interchanging two finite sums.

If \\(\mathcal M_a^\ast\\) is chosen to maximize the certificate within each window,

\\[ \boxed{ \sum_a B\_{\mathcal W_a}(\mathcal M_a^\ast) \ge \sum_a B\_{\mathcal W_a}(\mathcal M) } \\]

for every common fixed matching \\(\mathcal M\\).

Hence an independently established positive lower bound on either side produces a selected successful window.

### 6.2 Interpretation

This is an exact finite weighted-incidence mechanism.

The original \\(K-I+P\\) formula uses the full repeated-owner credit \\(P\\). The matched certificate uses a computable portion of that credit, selected through pairwise intersections.

The research extension is to add higher-order owner credits, signed intersection corrections, and species-sensitive matching while retaining a certified lower bound.

### 6.3 Evidence and finite testing

The R011 research record reports:

Primary audit configurations

# 2,040

Primary window checks

# 97,736

Independent reconstructed windows

# 800

Configurations with local positive gains

# 248

The primary audit also recorded 3,593 windows gaining a positive local certificate relative to the baseline comparison.

A particularly informative regression uses \\(E=30\\), with the project parameters \\(b=0\\), \\(c_l=c_u=0\\), \\(L=3\\), and window \\([13,15]\\). The recorded optimized matching lower bound is zero, while the window contains the actual prime pair \\(13+17=30\\). This identifies a useful research target for refined higher-order overlap credit.

Source: [Living Goldbach Theorem Registry R011 — Window Weights and Matching Certificates](https://drive.google.com/file/d/1rWNFwWYJhozYytyu4Nvm1X0VW-u3pT4P/view?utm_source=chatgpt.com).

# Part II — The OMC–Physical MUR Adapter

## 7. Why the adapter is central to the 5UP framework

The original OMC prime-source representation begins with a selected prime \\(s\\) and studies its complement

\\[ c=E-s. \\]

The physical MUR construction begins with every legal midpoint radius \\(R\\) and studies both endpoints

\\[ M-R,\qquad M+R. \\]

The adapter connects these coordinate descriptions and their exact counting systems.

There are two complementary bridge levels:

Prime-source OMC to physical MUR: A prime source \\(s\le M\\) is mapped to the physical row \\(R=M-s\\); composite ownership is then examined on \\(E-s\\).

Full UnitModular to physical MUR: Every legal physical row is retained, and the complete paired obstruction, including either endpoint and all proper owner stages, is represented through modular coordinates.

The second is the source-reviewed `UnitModularMURAdapter.lean` developed in the project.

## 8. Exact prime-source OMC to physical-radius mapping

Fix \\(E=2M\\) with \\(M\ge3\\).

Let the strict lower prime-source set be

\\[ \boxed{ P_E^{<}= \\{s:3\le s\<M,\ s\text{ prime}\\}. } \\]

For \\(s\in P_E^{<}\\), define

\\[ \boxed{ \Psi_E(s)=M-s. } \\]

Then

\\[ M-\Psi_E(s)=s \\]

and

\\[ M+\Psi_E(s)=E-s. \\]

Thus

\\[ \boxed{ (s,E-s) = (M-\Psi_E(s),M+\Psi_E(s)). } \\]

The map is injective and has a direct inverse on its image.

### 8.1 Physical placement is preserved exactly

Every prime-source OMC row has an actual physical location. Its complement is exactly the upper endpoint of the corresponding MUR radius.

A prime-source window \\([a,b]\\) maps to the reflected radius interval

\\[ \boxed{ M-b\le R\le M-a. } \\]

The map reverses the order of positions while preserving the number of retained source rows.

### 8.2 Complement owner correspondence

For a prime \\(q\\), define the proper complement obstruction by

\\[ q\mid(E-s),\qquad q\<E-s. \\]

Then

\\[ \boxed{ q\mid(E-s) \iff q\mid(M+\Psi_E(s)). } \\]

Consequently, the OMC upper-complement proper obstruction set is precisely the upper-endpoint proper obstruction set restricted to the prime-source image.

For a composite upper endpoint \\(c=E-s\\),

\\[ \boxed{ \operatorname{lpf}(c) = \min\\{q\text{ prime}:q\mid c\\}. } \\]

Its first-owner prime satisfies

\\[ q^2\le c. \\]

Thus the OMC first-owner label is retained exactly under the mapping.

### 8.3 Strict OMC count and physical Goldbach count

Define

\\[ K(E)=|P_E^{<}| \\]

and

\\[ U(E)= \\#\\{s\in P_E^{<}:E-s\text{ composite}\\}. \\]

Let

\\[ D(E)= \begin{cases} 1,&M\text{ prime},\\\ 0,&M\text{ composite}. \end{cases} \\]

The number of unordered Goldbach representations is

\\[ \boxed{ G(E)=D(E)+K(E)-U(E). } \\]

The term \\(D(E)\\) accounts for the midpoint diagonal \\((M,M)\\).

The physical MUR count gives the same quantity:

\\[ \boxed{ G(E) = \\#\\{R\in\mathcal R_M: M-R,\ M+R\text{ prime}\\}. } \\]

Therefore the source-count and physical-radius descriptions are exactly equivalent:

\\[ \boxed{ D(E)+K(E)-U(E) = |\mathcal R_M|-|\mathcal B_M|. } \\]

Here \\(\mathcal B_M\\) is the set of blocked physical radii.

Proof scope: Universal for every even \\(E\ge6\\), with \\(4=2+2\\) as the explicit boundary case.

This is the basic OMC-to-MUR counting adapter.

## 9. Full UnitModular paired-obstruction adapter

The K07-002 source inspection provides the detailed native Lean construction.

The relevant module imports the project's existing physical parity-reduced midpoint carrier, actual `PairedObstructs` interface, factorial first-owner generators, and physical discrepancy definitions.

For an active prime stage \\(p\\), the modular predicate is

\\[ \boxed{ \operatorname{Proper}(M,p,R) \iff \begin{cases} p\mid(M-R)\ \land\ p\<M-R,\\\ \text{or}\\\ p\mid(M+R)\ \land\ p\<M+R. \end{cases} } \\]

It is implemented through the zero remainder in the native modular coordinate.

A prime stage is supplied through the active native stage inventory.

The recorded theorem is

\\[ \boxed{ \operatorname{modularOddStages}(M) = \operatorname{oddPrimeGenerators}(M). } \\]

This is a source-level formal identity for every \\(M\\).

The project specifically derives the active stage list from factorial first-owner generators, preserving the established stage ordering.

### 9.1 The six exact physical set correspondences

The adapter establishes equality between the modular constructions and their physical counterparts.

| Modular definition                 | Physical MUR meaning              |
| ---------------------------------- | --------------------------------- |
| `modularBeforeOdd M p`             | Survivors entering stage \\(p\\)  |
| `modularRawHitsOdd M p`            | Raw divisibility hits at \\(p\\)  |
| `modularStrictHitsOdd M p`         | Proper composite obstruction hits |
| `modularNewHitsOdd M p`            | Newly blocked physical radii      |
| `modularPriorHitsOdd M p`          | Proper hits previously blocked    |
| `modularEndpointCorrectionOdd M p` | Raw terminal-endpoint corrections |

The before-set and raw-set correspondences are stated for every \\(M,p\\). The strict, new, prior, and correction correspondences carry the active-stage premise.

These exact equalities are important because all subsequent counts operate over the same physical radius population.

## 10. First-owner decomposition

For an active prime stage \\(p\\), let

\\[ \mathcal H_p = \\{R\in\mathcal R_M: \operatorname{Proper}(M,p,R)\\}. \\]

This is the current proper-hit set.

Define the before-set

\\[ \boxed{ \mathcal B_p= \\{R\in\mathcal R_M: \forall q\<p\text{ active},\ \operatorname{Proper}(M,q,R)\text{ is false}\\}. } \\]

Now define

\\[ \boxed{ \mathcal N_p=\mathcal B_p\cap\mathcal H_p } \\]

and

\\[ \boxed{ \mathcal O_p=\mathcal H_p\setminus\mathcal B_p. } \\]

Here:

- \\(\mathcal N_p\\) consists of new first-owner hits.
- \\(\mathcal O_p\\) consists of later proper hits on already blocked rows.

They form a disjoint partition

\\[ \boxed{ \mathcal H_p = \mathcal N_p\ \dot\cup\ \mathcal O_p. } \\]

### 10.1 Universal least-owner theorem

Every blocked physical radius has a unique least active proper-prime stage.

Therefore

\\[ \boxed{ \mathcal B_M = \mathop{\dot\bigcup}\_{p\in\mathcal P_M} \mathcal N_p } \\]

where \\(\mathcal P_M\\) is the active stage inventory.

Taking cardinalities,

\\[ \boxed{ |\mathcal B_M| = \sum\_{p\in\mathcal P_M}|\mathcal N_p|. } \\]

Proof: For each blocked radius, choose the least active proper divisor stage. The row belongs to that stage's before-set and its proper-hit set. Distinct least stages give disjoint ownership sets.

The K07-002 source uses Lean's `Nat.find` well-ordering construction to carry out this argument and proves pairwise disjointness of the `modularNewHitsOdd` sets.

Scope: Universal finite-set theorem, for every physical target and active stage list satisfying the project's stated definitions.

### 10.2 Exact survivor recurrence

For successive active stages \\(p\\) and \\(p'\\),

\\[ \boxed{ \mathcal B\_{p'}= \mathcal B_p\setminus\mathcal H_p. } \\]

Hence

\\[ \boxed{ |\mathcal B\_{p'}| = |\mathcal B_p|-|\mathcal N_p|. } \\]

This is the physical first-owner accounting recurrence.

The stage transition subtracts each newly obstructed physical radius exactly once.

## 11. Raw hits, proper hits, prior overlap, and endpoint corrections

The raw modular-hit set is

\\[ \boxed{ \mathcal R_p^{\mathrm{raw}} = \\{R\in\mathcal R_M: p\mid(M-R)\ \lor\ p\mid(M+R)\\}. } \\]

Define the endpoint-correction set

\\[ \boxed{ \mathcal C_p= \mathcal R_p^{\mathrm{raw}}\setminus\mathcal H_p. } \\]

This retains raw zero states associated with a prime endpoint equal to the stage modulus, when the stage has no proper obstruction on either endpoint.

For active \\(p\\), the local partition is

\\[ \boxed{ \mathcal R_p^{\mathrm{raw}} = \mathcal N_p\ \dot\cup\ \mathcal O_p\ \dot\cup\ \mathcal C_p. } \\]

Taking cardinalities,

\\[ \boxed{ |\mathcal R_p^{\mathrm{raw}}| = |\mathcal N_p| + |\mathcal O_p| + |\mathcal C_p|. } \\]

This is the exact three-part modular-to-physical incidence ledger.

Summing over the active stage inventory gives

\\[ \boxed{ \sum_p|\mathcal R_p^{\mathrm{raw}}| = |\mathcal B_M| + \sum_p|\mathcal O_p| + \sum_p|\mathcal C_p|. } \\]

The three terms on the right are respectively unique blocked positions, repeated proper incidence, and terminal-endpoint corrections.

### 11.1 Same-endpoint versus cross-endpoint prior overlap

The K07-002 review also examines the V8.2 owner-overlap bridge.

Every prior hit is assigned to one of two canonical classes.

A same-endpoint prior hit occurs when the current modulus \\(p\\) is a proper divisor of an endpoint already first-owned by an earlier prime \\(q\<p\\).

A cross-endpoint prior hit occurs when the current modulus is the first owner of its selected endpoint, while an earlier prime already owns the opposite endpoint.

The source's canonical endpoint and tie-breaking functions determine this classification exactly.

The two sets form a disjoint partition:

\\[ \boxed{ \mathcal O_p= \mathcal O_p^{\rm same} \ \dot\cup\ \mathcal O_p^{\rm cross}. } \\]

Consequently,

\\[ \boxed{ |\mathcal R_p^{\mathrm{raw}}| = |\mathcal N_p| + |\mathcal O_p^{\rm same}| + |\mathcal O_p^{\rm cross}| + |\mathcal C_p|. } \\]

Globally,

\\[ \boxed{ T\_{\rm raw} = |\mathcal B_M| + T\_{\rm same} + T\_{\rm cross} + T\_{\rm endpoint}. } \\]

This is the four-part exact OMC–Physical MUR ledger.

It provides a direct link from prime-factor geometry to the distinct kinds of repeated incidence the MUR engine needs for exact physical counting.

### 11.2 The prime-square rule

Suppose \\(N\\) is composite and \\(p=\operatorname{lpf}(N)\\).

Then

\\[ \boxed{p^2\le N.} \\]

For later proper prime divisors, the condition is

\\[ \boxed{p\mid N,\qquad p\<N.} \\]

This distinction is central to the adapter.

The first-owner square threshold identifies the canonical least factor. The proper-divisor predicate also records later prime factors that generate same-endpoint overlap.

For example, \\(15=3\cdot5\\) is first-owned by 3, while stage 5 records a later proper hit on the same endpoint.

The two concepts are represented by separate exact sets.

## 12. Worked example: \\(E=34\\)

Take

\\[ E=34,\qquad M=17. \\]

The physical carrier contains eight canonical odd-source candidates.

The stage inventory includes the odd prime stages 3 and 5.

The source review records the following complete stage counts:

| Stage | Before | Raw | New | Same prior | Cross prior | Endpoint correction | After |
| ----- | ------ | --- | --- | ---------- | ----------- | ------------------- | ----- |
| 3     | 8      | 5   | 4   | 0          | 0           | 1                   | 4     |
| 5     | 4      | 3   | 0   | 1          | 1           | 1                   | 4     |

Thus

\\[ T\_{\rm raw}=8, \qquad |\mathcal B_M|=4, \\]

\\[ T\_{\rm same}=1,\quad T\_{\rm cross}=1,\quad T\_{\rm endpoint}=2. \\]

The four-term identity reads

\\[ \boxed{8=4+1+1+2.} \\]

The survivor count is

\\[ \boxed{G(34)=8-4=4.} \\]

The four prime pairs are

\\[ \boxed{ 3+31,\quad 5+29,\quad 11+23,\quad 17+17. } \\]

The corresponding radius set is

\\[ \boxed{\\{14,12,6,0\\}.} \\]

The pair \\(17+17\\) is the diagonal case.

At stage 5, the row \\((15,19)\\) supplies the same-endpoint prior mechanism because 15 is first-owned by 3 and also divisible by 5.

The row \\((9,25)\\) supplies the cross-endpoint mechanism because 9 is first-owned by 3 and 25 by 5.

This example demonstrates the exact agreement between OMC-style owner analysis and physical MUR pair accounting.

## 13. Worked example: \\(E=60\\)

Take

\\[ E=60,\qquad M=30. \\]

There are

\\[ A(30)=14 \\]

canonical physical candidates.

The recorded stage ledger is

| Stage | Before | Raw | New | Same prior | Cross prior | Endpoint correction | After |
| ----- | ------ | --- | --- | ---------- | ----------- | ------------------- | ----- |
| 3     | 14     | 5   | 5   | 0          | 0           | 0                   | 9     |
| 5     | 9      | 3   | 2   | 1          | 0           | 0                   | 7     |
| 7     | 7      | 4   | 1   | 2          | 0           | 1                   | 6     |

The global totals are

\\[ T\_{\rm raw}=12, \qquad |\mathcal B_M|=8, \\]

\\[ T\_{\rm same}=3,\quad T\_{\rm cross}=0,\quad T\_{\rm endpoint}=1. \\]

Therefore

\\[ \boxed{12=8+3+0+1.} \\]

The physical survivor count is

\\[ \boxed{G(60)=14-8=6.} \\]

Its six unordered prime pairs are

\\[ \boxed{ 7+53,\quad 13+47,\quad 17+43,\quad 19+41,\quad 23+37,\quad 29+31. } \\]

The stage-7 endpoint correction retains the prime endpoint 7 in the pair \\(7+53\\).

Source: [K07-002 — UnitModular / Physical MUR Integration and Prior Overlap, October 17](https://drive.google.com/file/d/1W_ivLQg1goMro_-mYOvGxOe7Yzzhznae/view?utm_source=chatgpt.com).

## 14. The signed-discrepancy integration theorem

The native UnitModular adapter also transports the physical signed-discrepancy calculation.

Let

\\[ S_p(M)=|\mathcal B_p| \\]

be the number of physical candidates entering stage \\(p\\), and let

\\[ N_p(M)=|\mathcal N_p| \\]

be the number newly obstructed at that stage.

The local signed quantity used in the FiberSpace framework is

\\[ \boxed{ \Delta_p(M)=pN_p(M)-\nu_p(2M)S_p(M), } \\]

where the odd-prime local paired-ray count is

\\[ \nu_p(2M)= \begin{cases} 1,&p\mid2M,\\\ 2,&p\nmid2M. \end{cases} \\]

The native physical telescope uses the stage counts to form `physicalSignedDiscrepancy`.

The K07 adapter proves the equality

\\[ \boxed{ D\_{\rm modular}(M) = D\_{\rm physical}(M). } \\]

It also transports the established Goldbach cardinality equation:

\\[ \boxed{ G(M)=I\_{\rm physical}(M)-D\_{\rm modular}(M), \qquad M\ge3, } \\]

where the subtraction is evaluated in the real-valued signed ledger.

Therefore,

\\[ \boxed{ G(M)>0 \iff D\_{\rm modular}(M)\<I\_{\rm physical}(M). } \\]

The native theorem names inspected in the October 17 record include:

`modularPhysicalSignedDiscrepancy_eq_existing`, `modularPhysical_goldbach_card_eq_ideal_sub_discrepancy`, `modularPhysical_goldbach_pos_iff`, and `integration_physical_contract`.

Scope: Universally quantified Lean source theorems for all applicable \\(M\\), with the Goldbach statements carrying \\(M\ge3\\). The October 17 review inspected the supplied proof bodies and imported interfaces in the V70 kernel snapshot.

This makes the adapter particularly useful: a window-selected physical carrier can be analyzed through native modular arithmetic and then related to the already-defined physical mass and discrepancy, with carrier identity and stage ownership preserved.

# Part III — Modular rules that connect window selection to OMC

## 15. CRT window placement and prime-wave rules

Fix an even target \\(E\\), a finite set of distinct prime stages \\(P\\), and its primorial-type wheel

\\[ W=\prod\_{p\in P}p. \\]

At each prime \\(p\\), the raw forbidden lower-source residues are

\\[ \boxed{s\equiv0\pmod p} \\]

and

\\[ \boxed{s\equiv E\pmod p.} \\]

These correspond respectively to source-side and complement-side divisibility.

The number of distinct forbidden residues is

\\[ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} \\]

The exact number of paired-safe raw residue classes modulo \\(W\\) is

\\[ \boxed{ A_W(E)=\prod\_{p\in P}(p-\nu_p(E)). } \\]

This is a universal finite-CRT theorem.

### 15.1 Exact placement in a physical window

Let \\(C_W(E)\subseteq\\{0,\ldots,W-1\\}\\) be the paired-safe residue classes.

For an actual physical integer interval \\([a,b]\\), the number of raw paired-safe positions is

\\[ \boxed{ V_W(E;[a,b]) = \sum\_{r\in C_W(E)} \left[ \left\lfloor\frac{b-r}{W}\right\rfloor - \left\lfloor\frac{a-1-r}{W}\right\rfloor \right]. } \\]

All floors here are mathematical integer floors.

This formula retains the window's exact starting residue and clipped endpoints.

Write the interval length as

\\[ L=b-a+1=qW+t,\qquad0\le t\<W. \\]

Then

\\[ \boxed{ V_W(E;[a,b])=qA_W(E)+e, \quad0\le e\le A_W(E). } \\]

Consequently,

\\[ \boxed{ A_W(E)\left\lfloor\frac LW\right\rfloor \le V_W(E;[a,b]) \le A_W(E)\left\lceil\frac LW\right\rceil. } \\]

This is a universal physical-window CRT bound.

The starting phase determines the exact remainder contribution \\(e\\).

### 15.2 Higher-prime window movement

Write a source position as

\\[ s=jW+r,\qquad0\le r\<W. \\]

For a new prime \\(q\nmid W\\), the source-side zero condition is

\\[ q\mid(jW+r), \\]

equivalent to

\\[ \boxed{ j\equiv-rW^{-1}\pmod q. } \\]

The complementary-side zero condition is

\\[ q\mid(E-jW-r), \\]

equivalent to

\\[ \boxed{ j\equiv(E-r)W^{-1}\pmod q. } \\]

The complete \\(q\\)-step orbit contains exactly

\\[ \boxed{q-\nu_q(E)} \\]

raw paired-safe indices.

A selected physical window clips that orbit to the actual allowed \\(j\\) interval.

This is the exact modular mechanism behind moving-window interference, primorial phase transfer, and higher-prime Flicker.

### 15.3 The exact source/complement borrow rule

For modulus \\(d\\), write

\\[ E=dQ+s,\qquad L=dA+r, \qquad 0\le s,r\<d. \\]

The modular signature of the physical complement \\(U=E-L\\) is

\\[ \boxed{ (Q_d(U),r_d(U)) = \begin{cases} (Q-A,s-r),&r\le s,\\\ (Q-A-1,s+d-r),&r>s. \end{cases} } \\]

This is the established QR complement-borrow identity.

Converting its remainder into the complementary-defect coordinate gives the corresponding OMC distance-to-zero representation.

It provides exact quotient and phase transport when a window shifts across a quotient boundary.

## 16. Prefix, tail, and first-owner window decomposition

For a selected window \\(S\\), choose a legal prime-stage cutoff \\(z\\).

Let

\\[ V_z(S)= \\{R\in S: R\text{ survives all proper prime stages through }z\\}. \\]

Let \\(T_z(S)\\) be the subset of these positions receiving a later proper obstruction.

Then the exact survivor identity is

\\[ \boxed{ G(S)=|V_z(S)|-|T_z(S)|. } \\]

A sufficient window certificate is therefore

\\[ \boxed{ |V_z(S)|\ge L_z(S),\qquad |T_z(S)|\le U_z(S), } \\]

together with

\\[ \boxed{ L_z(S)>U_z(S). } \\]

This gives a second formulation of the window-selection theorem:

\\[ \boxed{ \exists S\in\mathcal A_M: L_z(S)-U_z(S)\ge1 \quad\Longrightarrow\quad G(M)\ge1. } \\]

The distinction between this prefix/tail formulation and the earlier raw-incidence/overlap formulation is primarily the stage at which the candidate population is measured.

The project has exact arithmetic mechanisms for both formulations, including native first-owner recurrence, physical prefix placement, and proper source-self corrections.

### 16.1 Higher-order overlap identities

For a physical row with \\(k\ge1\\) distinct proper owner incidences,

\\[ k-1 = \binom{k}{2} - \binom{k}{3} + \binom{k}{4} -\cdots+ (-1)^k\binom{k}{k}. \\]

Therefore its full overlap credit can be written as a signed sum of higher-order collision multiplicities.

Summing over a window gives

\\[ \boxed{ P(S)= \sum\_{j\ge2}(-1)^j \sum\_{R\in S}\binom{m_M(R)}j. } \\]

The sum terminates at the largest active multiplicity.

This is the exact algebra behind inclusion–exclusion, Bonferroni correction, and the higher-order owner intersections considered in the project's later window research.

A window selector can use independently bounded portions of these sums to create increasingly sharp overlap floors.

### 16.2 Second-moment physical reserve

The October 24 R16A research develops a related bound for physically clipped prefix-safe positions.

Let \\(k(x)\\) count later-prime strike labels and define

\\[ T_1=\sum_x k(x), \qquad S_2=\sum_x\binom{k(x)}2. \\]

Suppose a universal owner-depth cap

\\[ k(x)\le K\_\ast \\]

holds throughout the selected carrier, with \\(K\_\ast>0\\).

The repeated-hit excess is

\\[ R\_{\rm overlap} = \sum\_{k(x)\ge1}(k(x)-1). \\]

For every \\(2\le k\le K\_\ast\\),

\\[ \binom{k}{2} \le \frac{K\_\ast}{2}(k-1). \\]

Summation gives

\\[ \boxed{ R\_{\rm overlap} \ge \left\lceil\frac{2S_2}{K\_\ast}\right\rceil. } \\]

This is a universal conditional arithmetic theorem that supplies a lower bound on overlap from a second moment and an independently justified depth cap.

It can be applied to clipped-window populations while retaining their exact stage and carrier definitions.

Source: [R16A — Physical Short-Window Overlap Budget, October 24](https://docs.google.com/document/d/1ddjPv-c3iToxaklQHMZzxNIxnMMlPO73eKuCjs5NvZg/edit?utm_source=chatgpt.com).

# Part IV — Topological interpretations

## 17. Sliding-window topology

The physical candidate rows form an ordered finite space

\\[ \mathcal S_M=\\{s_0,\ldots,s\_{n-1}\\}. \\]

Join consecutive canonical candidates by edges:

\\[ s_j\longleftrightarrow s\_{j+1}. \\]

This gives a finite path graph.

Every consecutive-row window is a connected subpath of that graph.

The family of all admissible windows may therefore be treated as a system of connected geometric patches over the physical candidate line.

The associated incidence relation is

\\[ \boxed{ j\sim W \iff s_j\in W. } \\]

The weighted window theorem is exactly a counting theorem for this incidence relation.

### 17.1 Window intersection complex

The windows also define a nerve: a collection of windows forms a simplex when they share at least one physical row.

For consecutive intervals on a line, pairwise intersection implies a common intersection for any finite family.

This is the interval Helly property.

It provides a geometric way to organize overlapping windows and their shared candidate coordinates.

Universal mathematics: The finite interval intersection and coverage theorems are established combinatorial facts.

Proposed application: Use the nerve and its incidence matrices to organize window coverage, reuse local owner calculations, and identify minimal collections of windows covering the full physical carrier.

## 18. The physical obstruction filtration

As active prime stages increase, the surviving physical carrier forms a nested sequence:

\\[ \boxed{ \mathcal S\_{p_1} \supseteq \mathcal S\_{p_2} \supseteq \cdots \supseteq \mathcal G_M. } \\]

The newly removed physical rows at stage \\(p\\) are exactly \\(\mathcal N_p\\).

This gives an arithmetic filtration of the finite physical space.

Its cardinality changes are

\\[ \boxed{ |\mathcal S\_{p'}| = |\mathcal S_p|-|\mathcal N_p|. } \\]

Each stage can be decorated with additional data: source-side or complement-side ownership, LPF/GPF, valuation depth, Exact Species, and modulus phase.

This is a natural topological interpretation of the first-owner MUR construction.

Proposed application: Study connected runs of survivors as prime stages activate, measure the splitting of candidate components, and relate changing component geometry to Lighthouse/Flicker transitions.

## 19. CRT phase space and topological windows

For a finite prime family \\(P\\), the complete modular phase space is

\\[ \boxed{ \prod\_{p\in P}\mathbb Z/p\mathbb Z. } \\]

CRT identifies it with the cyclic space modulo \\(W=\prod p\\).

Each absolute physical window intersects a collection of coset representatives of this cyclic space.

A translated window shifts its phase origin; the finite residue labels are transported by addition.

For a new prime \\(q\nmid W\\), the combined phase space expands to the product with \\(\mathbb Z/q\mathbb Z\\).

This provides an exact mathematical correspondence among:

- Sliding physical intervals.
- Finite modular residue cycles.
- Quotient/WaveSet indices.
- Paired zero-divisor classes.
- Higher-prime strike schedules.

The inverse limit over growing prime-power modulus families supplies the associated profinite topology.

A useful future representation is therefore a physical interval bundle over a modular phase space, with the owner/species ledger attached to each physical fiber.

It offers a coherent setting for connecting the project's Full Modular Signature, OMC defect geometry, MUR, and FiberSpace stage filtration.

# Part V — Finite research results and theorem status

## 20. Historical movable-window experiments

The September 15 Step 7 plan records the following initial finite cohort.

Selected targets

# 630

Score-selected successes

# 412

Successful alternative missed by score

# 136

The remaining 82 targets had all five originally tested windows empty.

Each target had five original windows containing 151 canonical candidates. The window-selection score used prime stages through 997.

The subsequent Step 7 plan specified five anchor fractions:

\\[ \frac1{100},\quad \frac1{10},\quad \frac14,\quad \frac13,\quad \frac12. \\]

For the 82 all-five-empty targets, it proposed five enlarged panels per target, giving

\\[ \boxed{82\cdot5=410\text{ panels}.} \\]

Each panel contained 2,567 candidate positions. The number of contiguous 151-candidate subwindows within such a panel is

\\[ \boxed{ 2567-151+1=2417. } \\]

For any candidate witness contained in the panel, at least one such subwindow contains it.

The plan also prescribed independent primality checks and distinct measurements for window movement versus anchor-centered expansion.

These are exact finite geometry and experimental-design counts. The 630-target classification is a recorded completed baseline; the 410-panel moving-window operation is the subsequent research plan.

Source: [Step 7 — Residual Obstructions and Movable Windows, September 15](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view?utm_source=chatgpt.com).

## 21. Universal theorem, finite-audit, and implementation register

| Mathematical result                            | Scope                                                  | Evidence                              |
| ---------------------------------------------- | ------------------------------------------------------ | ------------------------------------- |
| Physical source/radius bijection               | Every \\(M\ge3\\)                                      | Universal arithmetic                  |
| Prime-source OMC embedding                     | Every even \\(E\ge6\\)                                 | Universal arithmetic                  |
| \\(G=D+K-U\\) count                            | Every even \\(E\ge6\\)                                 | Universal arithmetic                  |
| \\(K+P=I+G\\)                                  | Every finite legal physical window                     | Universal finite-set theorem          |
| Positive certificate \\(U\<K+L\\)              | Every window satisfying stated bounds                  | Universal conditional theorem         |
| Sliding boundary recurrence                    | Every legal consecutive-row window                     | Universal arithmetic                  |
| Window-coverage weight formula                 | Every \\(1\le\ell\le n\\)                              | Universal combinatorics               |
| Weighted window-sum identity                   | Every finite carrier/window family                     | Universal combinatorics               |
| Matched-overlap lower certificate              | Every legal disjoint label matching                    | Universal finite-set inequality       |
| Exact CRT wheel count                          | Every finite distinct-prime family                     | Universal arithmetic                  |
| Exact clipped residue placement                | Every finite physical interval                         | Universal arithmetic                  |
| New-prime quotient clock                       | Every \\(q\nmid W\\)                                   | Universal modular arithmetic          |
| First-owner disjoint partition                 | Every physical target and active inventory             | Lean source theorem inspected         |
| Raw/new/prior/endpoint partition               | Every active stage                                     | Lean source theorem inspected         |
| Same/cross prior-owner partition               | Every active stage                                     | Lean source theorem inspected         |
| Modular/physical discrepancy equality          | Every \\(M\\) in the source's domain                   | Lean source theorem inspected         |
| Goldbach positivity/discrepancy equivalence    | Every \\(M\ge3\\)                                      | Lean source theorem inspected         |
| R011 local matching audit                      | 97,736 window checks                                   | Recorded finite verification          |
| R011 independent reconstruction                | 800 windows                                            | Recorded finite verification          |
| Universal all-target positive window selection | Every sufficiently large \\(M\\) under proposed policy | Active quantitative theorem objective |

The K07-002 review inspected three complete Lean files, 658 source lines, 49 declarations, including 36 theorem declarations and 13 definitions. It recorded the supplied proof bodies and native source interfaces, with source integrity checked.

The current living theorem registry, R027, retains the historical R011 window-selection objective while adding later universal signed arithmetic and bounded certificate refinements. Its October 29 record reports 761 theorem entries and 160 source records. The window theorem's quantitative all-target selection remains an explicitly registered development target.

Reference: [Living Goldbach Theorem Registry R027 — October 29, 2026](https://drive.google.com/file/d/1Kz_AooH3ir-r1D8E1YeqjQFrMYOa8Vtu/view?utm_source=chatgpt.com).

## 22. The synthesis for the 5UP proof architecture

The two constructions fit together through an exact sequence:

Full modular and OMC data

QR, complementary defect, prime exponent, LPF/GPF, CRT phase

Exact OMC–MUR physical adapter

Source \\(s\\) ↔ radius \\(R\\), proper endpoint strikes, first-owner classes

Finite physical window

Legal candidate rows, raw incidence, overlap, endpoint correction

Certified window-selection inequality

\\(K(S)-U(M,S)+L(M,S)>0\\)

A positive physical Goldbach witness count

\\(G(S)\ge1\\)

The arithmetically established universal foundation consists of the physical coordinate bijections, exact owner partitions, full signed incidence conservation, all finite window sliding and coverage identities, CRT/quotient-phase rules, and the certified positive-window implications.

The central quantitative research goal is to construct, for every midpoint above a finite base, an admissible window and an independently justified lower bound on its surviving capacity. One possible formulation is

\\[ \boxed{ \forall M\ge M_0,\ \exists S\in\mathcal A_M: K(S)-U(M,S)+L(M,S)\ge1. } \\]

A second formulation uses weighted window averaging:

\\[ \boxed{ \sum\_{S\in\mathcal A_M}B(S)\ge1. } \\]

Either statement, supplied with a valid independently established certificate \\(B(S)\le G(S)\\), connects directly through the existing Window-Selection Theorem and OMC–Physical MUR Adapter to a positive Goldbach count.

This is the mathematical division of responsibility: OMC provides exact modular and factor-owner information; the physical MUR adapter preserves its placement and incidence; window selection converts a rigorous local capacity margin into an actual prime-pair witness.

------------------
