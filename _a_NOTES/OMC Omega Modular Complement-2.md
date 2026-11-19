# **OMC — Omega-Modular-Complement**

## **Comprehensive mathematical reference: definitions, versions, topology, modular laws, established identities, proofs, applications, and research extensions**

**5UP–MUR–Space | Research synthesis | October 29, 2026**

OMC is one of the central mathematical constructions in the 5UP research program. It brings together the Unit Procession, Modular Procession, Complementary Procession, prime-factor exponent signatures, and obstruction ownership into a common arithmetic framework.

Its most important feature is that **OMC can represent an entire family of complementary integers, including their modular relationships, factorization structure, prime-power depths, and geometric relationships, simultaneously.**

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

| Classification                   | Meaning                                                                                                       |
| -------------------------------- | ------------------------------------------------------------------------------------------------------------- |
| **Universal arithmetic theorem** | An identity or theorem valid for every integer satisfying its stated hypotheses.                              |
| **Formalized theorem**           | An arithmetic result represented in Lean, with compilation evidence where recorded.                           |
| **Bounded certification**        | An exact result for an explicitly specified finite domain or collection of evaluated integers.                |
| **Research extension**           | A mathematically defined construction, generalization, or theorem target available for further investigation. |

These classifications describe the scope of each result, rather than assigning value to any particular research approach.

## **1. The fundamental mathematical idea**

OMC originally stands for **Omega-Modular-Complement**, also described in the research as the **Omega-Modular-Complementary Procession**.

The name identifies three cooperating structures.

### **Ω**

Omega

**Factorization information**

Counts prime factors, tracks distinct prime owners, and measures prime-power exponent depth.

Modular

**Quotient–remainder information**

Records the modular position of integers, including zero lines, residue phases, CRT intersections, and periodic patterns.

Complement

**Additive relationships**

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

### **The design principle**

A useful way to understand OMC is as an exact representation of **both the arithmetic objects and the relationships between them**.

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

## **2. The original OMC construction**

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

### **The full complement fiber**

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

**Mathematical classification: Universal exact construction.**

The source document is the [Omega-Modular-Complement Mathematical Outline — September 16, 2026](https://docs.google.com/document/d/1rDGJe5NQqrLt09Qzw2FFn-oYR7ylvzxP/edit?utm_source=chatgpt.com).

## **3. The fundamental OMC obstruction theorem**

For \\(c=E-p\ge2\\), define the prime obstruction-owner set

\\[ \boxed{ O_E(p)= \\{q\in\mathbb P:q^2\le E-p,\ q\mid(E-p)\\}. } \\]

The central arithmetic theorem is

\\[ \boxed{ O_E(p)=\varnothing \iff E-p\text{ is prime}. } \\]

Equivalently,

\\[ \boxed{ O_E(p)\ne\varnothing \iff E-p\text{ is composite}. } \\]

**Proof.** Every composite integer \\(c\ge4\\) has a prime divisor \\(q\le\sqrt c\\), obtained by taking a prime factor of its smaller nontrivial divisor. A prime integer \\(c\\) has divisors \\(1\\) and \\(c\\), with \\(c>\sqrt c\\). The equivalences follow.

**Scope:** Every \\(E,p\\) for which \\(E-p\ge2\\).

This yields an exact way to describe a saturated Goldbach obstruction.

For each prime modulus \\(q\\), define

\\[ A_q(E)= \\{p\in\mathcal P_E: q^2\le E-p,\quad p\equiv E\pmod q\\}. \\]

The total covered set is

\\[ A(E)=\bigcup\_{q\in\mathbb P} A_q(E). \\]

The number of Goldbach partitions represented by the canonical source-prime set is therefore exactly

\\[ \boxed{ G(E)=|\mathcal P_E|-|A(E)|. } \\]

The **Perfect Anti-Shield**, or fully saturated obstruction condition, takes the form

\\[ \boxed{A(E)=\mathcal P_E.} \\]

Thus the project's countercase set has the precise representation

\\[ \boxed{ \mathcal C\_{\rm OMC} = \\{E\in2\mathbb N:E\ge4,\ A(E)=\mathcal P_E\\}. } \\]

The two possible universal resolution conditions are:

\\[ \boxed{\mathcal C\_{\rm OMC}=\varnothing} \\]

for universal Goldbach coverage, or

\\[ \boxed{E\in\mathcal C\_{\rm OMC}} \\]

for an explicitly certified counterexample.

This formulation is arithmetically exact for every even \\(E\ge4\\). The universal emptiness condition is the project's theorem objective, while the dependent construction, obstruction certificates, and set equivalences are established mathematical identities.

## **4. OMC versions and variations**

The historical records contain several related OMC constructions. The distinction between them is principally the **indexing system**, the **information retained**, and the **arithmetic population being evaluated**.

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

### **4.1 Canonical versus strict-half OMC**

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

### **4.2 Full obstruction owners versus active owners**

For a composite complement \\(c\\), the *full prime-factor owner set* is

\\[ \operatorname{Supp}(c)= \\{q\in\mathbb P:q\mid c\\}. \\]

The *active square-root obstruction set* is

\\[ O(c)=\\{q\in\operatorname{Supp}(c):q^2\le c\\}. \\]

The *first-owner coordinate* is

\\[ \boxed{\lambda(c)=\operatorname{lpf}(c).} \\]

For example,

\\[ 249=3\cdot83. \\]

Its full prime support is \\(\\{3,83\\}\\), while its active square-root obstruction set is \\(\\{3\\}\\), and its first owner is \\(3\\).

All three descriptions provide useful information:

- Full support identifies every contributing prime.
- Active owners identify the composite certificates within the square-root horizon.
- First ownership assigns each composite to exactly one disjoint counting class.

These are separate data projections of the same integer.

## **5. The complementary-defect OMC: zero-distance topology**

The October 23 Track F source review recovered a second historical OMC coordinate, originating in *The Geometry of Modular Signatures & the OMC Fiber Space*.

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

### **4**

D

12

r = 2

### **3**

D

13

r = 3

### **2**

D

14

r = 4

### **1**

D

15

r = 0

### **0**

D

The complementary distance descends from 4 to 0 as the procession approaches the next multiple of 5.

This produces the modular sawtooth or **shark's-teeth** geometry described in the early 5UP discussions.

### **5.1 Zero rays**

For a fixed modulus \\(d\\), the zero-ray positions are exactly

\\[ \boxed{n=kd,\qquad k\in\mathbb N.} \\]

For any \\(n\ge2\\), the terminal self-coordinate at \\(d=n\\) is

\\[ \left(\left\lfloor\frac nn\right\rfloor,n\bmod n\right)=(1,0). \\]

A prime has its first zero among modulus indices \\(d\ge2\\) at its self-coordinate. A composite has a proper zero at its least prime factor.

Consequently,

\\[ \boxed{ n\text{ prime} \iff \forall d,\quad 2\le d\le\lfloor\sqrt n\rfloor \Longrightarrow n\bmod d>0. } \\]

This is a universal primality theorem expressed as modular geometry.

### **5.2 Diagonal shear**

For an integer anchor \\(A\\), starting modulus \\(p\\), and moving modulus \\(m\\), consider

\\[ x=A+(m-p). \\]

Then

\\[ \boxed{x\bmod m=(A-p)\bmod m.} \\]

At a factorial anchor \\(A=N!\\), every modulus \\(m\le N\\) divides \\(A\\), giving

\\[ \boxed{x\bmod m=(-p)\bmod m.} \\]

For \\(p\<m\le N\\),

\\[ x\bmod m=m-p,\qquad D_m(x)=p. \\]

Thus an entire family of diagonal modular positions shares a constant complementary distance \\(p\\).

This is an exact arithmetic explanation for the project's historical **vertical fiber stacks**, diagonal shears, and lighthouse-relative modular geometry.

## **6. The complete modular rule system**

The following rules apply to OMC's full-modular, prime-modular, complementary, PrimeEX, and CRT variations.

### **6.1 Euclidean reconstruction**

For every \\(n\ge0\\) and \\(d\ge1\\),

\\[ \boxed{ n=d\left\lfloor\frac nd\right\rfloor+(n\bmod d), \quad0\le n\bmod d\<d. } \\]

A complete quotient–remainder coordinate at a known modulus determines the integer exactly.

This is the foundation for rebasing an OMC state from modulus \\(d\\) to modulus \\(m\\): reconstruct \\(n\\), then take its quotient and remainder at \\(m\\).

### **6.2 Complementary addition and carry**

For \\(a+b=E\\), write

\\[ a=dQ_a+r_a,\qquad b=dQ_b+r_b. \\]

Define

\\[ \kappa=\left\lfloor\frac{r_a+r_b}{d}\right\rfloor \in\\{0,1\\}. \\]

Then

\\[ \boxed{ Q_E=Q_a+Q_b+\kappa } \\]

and

\\[ \boxed{ r_E=(r_a+r_b)\bmod d. } \\]

The remainder sum and carry together preserve the complete modular position.

### **6.3 Complementary subtraction and borrow**

Write

\\[ E=dQ+s,\qquad a=dA+r,\qquad 0\le a\le E. \\]

For \\(b=E-a\\),

\\[ \boxed{ (Q_b,r_b)= \begin{cases} (Q-A,s-r),&r\le s,\\\ (Q-A-1,s+d-r),&r>s. \end{cases} } \\]

This is the exact quotient–remainder complement formula.

It is particularly useful for reconstructing the upper endpoint's modular position directly from the target and source coordinates.

### **6.4 Modular multiplication**

For the same decompositions of \\(a,b\\),

\\[ \boxed{r\_{ab}=(r_ar_b)\bmod d} \\]

and

\\[ \boxed{ Q\_{ab} =dQ_aQ_b+Q_ar_b+Q_br_a+ \left\lfloor\frac{r_ar_b}{d}\right\rfloor. } \\]

This connects the complementary additive system to the multiplicative geometry of Unit, Inverse, and Squares Processions.

### **6.5 Complementary residue reflection**

For every modulus \\(d\ge1\\),

\\[ \boxed{ (a\bmod d)+(b\bmod d)\equiv E\pmod d. } \\]

Equivalently,

\\[ \boxed{b\bmod d=(E-a)\bmod d.} \\]

For \\(E=2M\\), \\(a=M-r\\), \\(b=M+r\\),

\\[ \boxed{ a\equiv M-r\pmod d,\quad b\equiv M+r\pmod d. } \\]

When \\(d\mid E\\),

\\[ \boxed{b\equiv-a\pmod d.} \\]

This is the OMC mirror symmetry. It applies to prime and composite moduli alike and to every complementary integer pair.

### **6.6 Divisibility and collision**

For a source \\(a\\),

\\[ \boxed{ d\mid(E-a)\iff a\equiv E\pmod d. } \\]

This turns a complement factorization event into a collision of two modular phases.

For Goldbach source prime \\(p\\) and prime obstruction \\(q\\),

\\[ \boxed{ q\in O_E(p) \iff q^2\le E-p \ \land\  p\equiv E\pmod q. } \\]

### **6.7 Midpoint pair strikes**

For \\(E=2M\\) and \\(a=M-r,b=M+r\\),

\\[ \boxed{ q\mid a\iff r\equiv M\pmod q, } \\]

\\[ \boxed{ q\mid b\iff r\equiv-M\pmod q. } \\]

The two local obstruction classes therefore form the reflected pair

\\[ \boxed{\\{M,-M\\}\pmod q.} \\]

For an odd prime \\(q\\), their distinct-class count is

\\[ \boxed{ \nu_q(E)= \begin{cases} 1,&q\mid E,\\\ 2,&q\nmid E. \end{cases} } \\]

For \\(q=2\\) and even \\(E\\), the class count is \\(1\\).

The project refers to the one-class case as **shield alignment** or coalescence, and the two-class case as the **anti-shield local phase**.

### **6.8 Prime-power collision hierarchy**

For \\(j\ge1\\),

\\[ q^j\mid(M-r)\iff r\equiv M\pmod{q^j}, \\]

\\[ q^j\mid(M+r)\iff r\equiv-M\pmod{q^j}. \\]

Their two residue classes coincide precisely when

\\[ \boxed{q^j\mid E.} \\]

Hence

\\[ \boxed{ \nu\_{q,j}(E)= \begin{cases} 1,&j\le v_q(E),\\\ 2,&j>v_q(E). \end{cases} } \\]

**Scope:** Every prime \\(q\\), every \\(j\ge1\\), and every even target \\(E\\).

This provides a universal exact law for the depth at which previously coincident mirrored modular phases separate.

### **6.9 Odd-source forward shadows**

For odd source prime \\(p\\), odd obstruction prime \\(q\\), and even \\(E\\),

\\[ q\mid(E-p) \iff \boxed{E\equiv p+q\pmod{2q}.} \\]

Indeed, \\(E-p\\) is odd, so a quotient \\((E-p)/q\\), when integral, is odd.

The associated prime-power forward shadows are

\\[ E\equiv p\pmod{q^j}, \\]

with the exact exponent

\\[ \boxed{ v_q(E-p)= \max\\{j\ge0:E\equiv p\pmod{q^j}\\}. } \\]

These represent the successive square, cube, and higher-power incidences of the same source-complement relationship.

### **6.10 Shared divisibility between complements**

For \\(a+b=E\\),

\\[ \boxed{ \gcd(a,b)=\gcd(a,E)=\gcd(b,E). } \\]

Therefore an obstruction prime divides both endpoints precisely when it divides one endpoint and the target.

For a prime source \\(p\\), if \\(q\mid E\\) and \\(q\mid(E-p)\\), then \\(q\mid p\\), giving

\\[ \boxed{q=p.} \\]

This identifies the special target-divisor/source-owner coalescence configuration exactly.

## **7. PrimeEX and higher-dimensional exponent OMC**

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

### **Prime-factor profile**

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

### **Composite-modulus depth**

If

\\[ d=\prod\_{p\mid d}p^{f_p}, \\]

then

\\[ \boxed{ eDepth(n,d)= \min\_{p\mid d} \left\lfloor\frac{v_p(n)}{f_p}\right\rfloor. } \\]

This holds for \\(n\ge1,d\ge2\\).

It provides a direct arithmetic bridge between prime-indexed exponent fibers and full modular signatures at composite moduli.

### **Complementary valuation rule**

For positive \\(a,b\\) with \\(a+b=E\\), write

\\[ u=v_q(a),\qquad v=v_q(b). \\]

Then

\\[ \boxed{ u\ne v\Longrightarrow v_q(E)=\min(u,v) } \\]

and

\\[ \boxed{ u=v\Longrightarrow v_q(E)\ge u. } \\]

This imposes a universal arithmetic relationship between the two endpoint exponent profiles and the target exponent profile.

### **Second-level complementary carries**

Using the PrimeEX fields of \\(a,b,E=a+b\\), define

\\[ \kappa_0= \left\lfloor\frac{r_a+r_b}{d}\right\rfloor, \\]

\\[ \kappa_1= \left\lfloor\frac{er_a+er_b+\kappa_0}{d}\right\rfloor. \\]

Then

\\[ \boxed{ eQ_E=eQ_a+eQ_b+\kappa_1, } \\]

\\[ \boxed{ er_E=(er_a+er_b+\kappa_0)\bmod d. } \\]

This gives an exact two-level carry mechanism for OMC, including the full quotient transport required by higher-dimensional signatures.

**Source:** [PrimeEX, Exact Species, Quotient Reciprocity and OMC Bridge Integration — October 18](https://drive.google.com/file/d/1WKvNnk3pj5QbpK5zGZa5PgigTupbJuIw/view?utm_source=chatgpt.com).

## **8. OMC as a topology**

The OMC construction supports several complementary mathematical interpretations of the term *topology*.

The project's original usage emphasizes geometric structure, coordinate incidence, zero lines, reflection, and the relationships between processions. The September 16 formalization also supplies a precise dependent-set structure. The later 5iBER and ordered-coset work adds an algebraic setting in which a literal topological-space construction can be defined.

### **8.1 Dependent-fiber topology**

The natural base is the set of source-prime layers:

\\[ \mathcal P_E. \\]

Over each source \\(p\\), attach the fiber \\(F_E(p)\\). The total space is

\\[ \mathcal X_E= \bigsqcup\_{p\in\mathcal P_E}\\{p\\}\times F_E(p), \\]

with projection

\\[ \pi_E:\mathcal X_E\to\mathcal P_E, \qquad \pi_E(p,f)=p. \\]

Each fiber has its own quotient, remainder, and factorization information.

For a fixed finite \\(E\\), the discrete topology on the base and individual fibers produces a well-defined finite topological space. The resulting projection is continuous.

A broader topology can also be defined on families of targets, with transition rules connecting related fibers.

**Status:** The dependent-set construction is established. The explicit topological-space structure is a mathematically available formalization.

### **8.2 The incidence topology: owners, shadows, and voids**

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

### **8.3 Modular circles, cylinders, and zero spines**

For each modulus \\(d\\), the residue coordinate takes values in

\\[ \mathbb Z/d\mathbb Z. \\]

As the integer position advances, the residue moves cyclically:

\\[ r\longmapsto r+1\pmod d. \\]

When lifted to quotient–remainder space, the system traces the familiar repeating sawtooth.

The positions where \\(r=0\\) form the modular zero spine. The Unit Procession begins its multiplicative coordinates at positive factor values, while modular coordinates contain the genuine zero remainder.

The combined 5UP representation therefore places a periodic zero-line system beside a factorization system, joined by their common integer \\(X\\) coordinate.

The project's original visual model places the Unit Procession above the modular procession, giving the latter the appearance of a geometric shadow beneath the number line.

### **8.4 CRT cosets and reflection orbits**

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

### **8.5 A profinite OMC extension**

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

**Status:** This profinite formulation is a proposed mathematical extension using standard established topology. The finite OMC fibers, CRT systems, and prime-power valuations supply its natural coordinate data.

The useful structural distinction is between **modular compatibility** and **the physical placement of actual integer candidates**. OMC's quotient, absolute-position, and owner data retain both.

## **9. Primorial, factorial, and arbitrary-anchor OMC**

OMC can be anchored at any integer. A factorial or primorial is a particularly useful anchor because it synchronizes chosen modular zero coordinates.

### **9.1 Primorial anchoring**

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

### **9.2 Factorial anchoring**

For \\(A=N!\\),

\\[ \boxed{A\bmod d=0\quad(1\le d\le N).} \\]

Hence

\\[ \boxed{(A+h)\bmod d=h\bmod d.} \\]

This synchronizes prime, composite, and prime-power moduli within the declared range.

The distinction matters to PrimeEX: a primorial carries each included prime once, whereas factorial valuations retain additional exponent depth.

For prime \\(q\le N\\),

\\[ \boxed{ v_q(N!)=\sum\_{j\ge1} \left\lfloor\frac N{q^j}\right\rfloor. } \\]

This supplies the complete prime-power zero hierarchy of the factorial lighthouse.

### **9.3 Arbitrary anchors**

For any integer anchor \\(A\\), let

\\[ A=dQ_A+r_A. \\]

Then for any integer displacement \\(h\\),

\\[ \boxed{ (A+h)\bmod d=(r_A+h)\bmod d. } \\]

Every OMC phase can therefore be transferred to an arbitrary anchor by retaining its initial residue vector.

The project has also studied factorial brackets and primorial cosets to describe a target relative to nearby known anchor multiples.

The primary arithmetic object remains the target's own full modular signature. The anchor supplies a coordinate reference.

### **9.4 Quotient reciprocity**

A further exact symmetry applies at the square-root boundary.

Let \\(d>0\\), \\(d^2\le n\\), and

\\[ n=dQ+r,\qquad0\le r\<d. \\]

Then \\(Q\ge d\\), so the same equality is also a valid quotient–remainder decomposition with the divisor and quotient exchanged:

\\[ \boxed{ C_d(n)=(Q,r),\qquad C_Q(n)=(d,r). } \\]

For example,

\\[ 30=4\cdot7+2=7\cdot4+2. \\]

The quotient-reciprocal coordinates share the remainder \\(2\\).

At zero remainder, this specializes to factor-pair symmetry. At positive remainder, it is a broader Euclidean reciprocity relation.

### **9.5 Quotient bands**

For fixed \\(n\\) and quotient \\(Q\ge1\\), define

\\[ B_Q(n)= \left\\{ d: \left\lfloor\frac nd\right\rfloor=Q \right\\}. \\]

Exactly,

\\[ \boxed{ B_Q(n)= \left\\{ d: \left\lfloor\frac n{Q+1}\right\rfloor \<d\le \left\lfloor\frac nQ\right\rfloor \right\\}. } \\]

Thus

\\[ \boxed{ |B_Q(n)| = \left\lfloor\frac nQ\right\rfloor - \left\lfloor\frac n{Q+1}\right\rfloor. } \\]

This supplies an all-integer rule for the changing geometric width of the modular quotient bands.

## **10. Complete CRT counting and Wave/Flicker transport**

Let \\(W\\) be a squarefree product of selected prime generators.

For a target \\(E\\), define the complete raw paired residue set

\\[ \mathcal A_W(E)= \left\\{ 0\le a\<W: \gcd(a,W)=1,\quad \gcd(E-a,W)=1 \right\\}. \\]

At each prime \\(q\mid W\\), the forbidden residues are \\(0\\) and \\(E\bmod q\\), with \\(\nu_q(E)\\) distinct positions.

By the Chinese Remainder Theorem,

\\[ \boxed{ |\mathcal A_W(E)| = \prod\_{q\mid W}(q-\nu_q(E)). } \\]

**This is a universal exact finite-period theorem**, for every squarefree wheel and target.

Its corresponding full-period density is

\\[ \boxed{ \delta_W(E) = \prod\_{q\mid W} \left(1-\frac{\nu_q(E)}q\right). } \\]

### **Example:&#x20;**\\(E=100\\)**, wheel&#x20;**\\(W=30\\)

The raw acceptable residue classes are

\\[ \boxed{\\{11,17,23,29\\}\pmod{30}.} \\]

Within the actual lower endpoint interval \\(3\le a\le50\\), the raw placements are

\\[ \\{11,17,23,29,41,47\\}. \\]

The prime source \\(a=3\\) enters through the proper-endpoint or *prime-self rescue* rule, since a prime's self-divisibility is a terminal zero coordinate.

This illustrates the relationship between a complete modular period and its actual physical placements.

### **10.1 Wave coordinates**

Write an absolute lower endpoint as

\\[ \boxed{a=jW+s,\qquad 0\le s\<W.} \\]

Here \\(j\\) is the period quotient and \\(s\\) the position within the wheel.

For every \\(q\mid W\\),

\\[ a\bmod q=s\bmod q. \\]

Thus raw wheel membership repeats across complete periods.

The actual paired product is

\\[ \boxed{ a(E-a)=M^2-r^2, \qquad r=M-a. } \\]

This connects the OMC period coordinate directly to the physical MUR radius and the project's parabolic product geometry.

### **10.2 Higher-prime Flicker**

Introduce a new prime \\(q\\) with \\(q\nmid W\\).

For a fixed previous residue \\(s\\), the two forbidden quotient positions are

\\[ \boxed{ j\equiv-sW^{-1}\pmod q } \\]

and

\\[ \boxed{ j\equiv(E-s)W^{-1}\pmod q. } \\]

They coincide precisely when \\(q\mid E\\).

Therefore, among a complete \\(q\\)-position quotient orbit, the exact raw surviving placement count is

\\[ \boxed{q-\nu_q(E).} \\]

This is the mathematical basis for the project's Wave/Flicker treatment of newly introduced prime generators.

### **10.3 Physical window clipping**

For an inclusive interval \\([a,b]\\), the number of placements of a residue \\(s\\) in the progression \\(jW+s\\), with \\(j\ge0\\), is obtained by counting its actual integer positions.

Where the interval is nonempty and \\(a\ge0\\), this can be written using mathematical integer floors as

\\[ \boxed{ F_W(a,b;s)= \left\lfloor\frac{b-s}{W}\right\rfloor - \left\lfloor\frac{a-1-s}{W}\right\rfloor. } \\]

Summing the appropriate residue classes, and incorporating the proper prime-self correction, gives the physically placed population.

This supports the exact decomposition

\\[ \boxed{ \text{placed count} = \text{complete-block count} +\text{terminal remainder count} +\text{proper-source correction}. } \\]

The source-reviewed Lean modules include `CRTFiniteProductCount`, `CRTCanonicalBlock`, `CRTOffsetSemantics`, `TrackA_ExactPlacedPrefix`, `TrackA_PrimorialBlockTransfer`, and `TrackA_FlickerPhysicalBridge`.

They provide several formal components of this transport, including raw CRT counting, actual placements, frame transfer, and proper-owner corrections.

**Source:** [S05 — OMC, Full Modular Signature, Lighthouse, Primorial Prefix Cosets and Physical Wave Lifts](https://drive.google.com/file/d/1_i4LXXeYTol2WoywGgH-sml7zWe6ecgx/view?utm_source=chatgpt.com).

## **11. OMC first ownership, overlap removal, and MUR mass summation**

This is one of the most important established arithmetic developments.

OMC retains both the *full obstruction incidence* and the *uniquely assigned first owner*.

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

### **11.1 Full overlapping owner incidences**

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

### **11.2 Bonferroni and inclusion–exclusion identities**

For a candidate with \\(d\ge1\\) distinct owners, define its truncated inclusion–exclusion weight

\\[ t_k(d)= \sum\_{j=1}^{k}(-1)^{j+1}\binom dj. \\]

The binomial identity gives

\\[ \boxed{ t_k(d) = 1+(-1)^{k+1}\binom{d-1}{k}. } \\]

For the summed union quantities,

\\[ \boxed{ T_4 = U-\sum\_{\rm covered}\binom{d-1}{4} \le U, } \\]

\\[ \boxed{ T_5 = U+\sum\_{\rm covered}\binom{d-1}{5} \ge U. } \\]

In particular,

\\[ \boxed{ T_5-U = \sum\_{\rm covered}\binom{d-1}{5}. } \\]

**Scope:** Exact for every finite obstruction system with owner multiplicity \\(d\\), including arbitrary depths.

A bounded simplification from the September 18 owner research is especially useful.

For the project's strict odd-prime complement population with even \\(E\le358{,}746\\), every composite complement has at most six distinct odd prime factors. The product of the seven smallest odd primes is

\\[ 3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19 =4{,}849{,}845. \\]

Consequently the fifth-order correction simplifies to

\\[ \boxed{ T_5(E)-U(E) = \\#\\{\text{strict composite layers with six active owners}\\} } \\]

through the stated target bound.

For arbitrary owner depth, the full binomial-weighted formula continues to apply. A depth-seven layer contributes \\(\binom65=6\\), and a depth-eight layer contributes \\(\binom75=21\\).

This supplies both a bounded simplification and an all-depth exact identity.

### **11.3 Physical two-endpoint ownership**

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

**Source:** [5UP / 5iBER Architecture v3 — FiberSpace, MUR, OMC and Affine-Coset / CRT Structure](https://drive.google.com/file/d/1hc-nQZgZWIImKHmq_qrd18DUaxjJ8fEz/view?utm_source=chatgpt.com).

## **12. OMC with the Procession of Squares, Exact Species, and the Pincer**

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

### **12.1 The OMC Pincer**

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

Its possible even target residues occupy 48 of the 210 even residue classes modulo 420. Consequently, the other **162 even classes modulo 420** arithmetically exclude that cube-pincer configuration.

Modulo 210, the corresponding class counts are 24 and 81 among the 105 even residue classes.

These statements give universal modular exclusions for the specifically defined cube family.

### **12.2 Exact Species**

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

### **12.3 Secant and angular extensions**

The October 27 integration checkpoint connects the same radius to angular and secant geometry:

\\[ \tan\theta=\frac{M-r}{M+r}, \qquad \tan\phi=\frac rM. \\]

The relationship is

\\[ \boxed{ \tan\theta= \frac{1-\tan\phi}{1+\tan\phi}. } \\]

For ordered radii \\(r_1\<r_2\\), let \\(d=r_2-r_1\\). Then the exact product displacement is

\\[ \boxed{ N(r_1)-N(r_2)=d(r_1+r_2). } \\]

The corresponding squared-hypotenuse displacement is

\\[ \boxed{ H(r_2)-H(r_1)=2d(r_1+r_2). } \\]

These equations allow OMC modular and owner events to be transported into precise physical gap, product, angular, and quotient-band coordinates.

**Source:** [Track A Secant–Parabola, Angular Selector and OMC Pincer Integration — October 27](https://drive.google.com/file/d/1x2EVC5_lIhk3KP7gjqpSXrpciwASRM-H/view?utm_source=chatgpt.com).

## **13. Other mathematical and computational applications**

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

### **13.1 Greatest-prime-factor owner analysis**

Another applicable all-integer identity comes from semiprimes.

Let \\(p_n\\) denote the \\(n\\)-th prime. The semiprimes whose greatest prime factor is exactly \\(p_n\\) are

\\[ p_1p_n,\ p_2p_n,\ \ldots,\ p_np_n. \\]

They are distinct, so

\\[ \boxed{ \\#\\{\text{semiprimes with GPF }p_n\\}=n } \\]

when the population is taken over all semiprimes with that greatest prime factor.

This gives a universal exact semiprime-owner population, including the square \\(p_n^2\\).

It can be compared with OMC's LPF first-owner distribution and the exact semiprime species ledger.

### **13.2 General multi-complement OMC**

A natural extension replaces two complements by \\(k\\) endpoints:

\\[ a_1+\cdots+a_k=E. \\]

For each endpoint, retain a modular and exponent signature, with a common target constraint

\\[ \boxed{ \sum\_{i=1}^k(a_i\bmod q)\equiv E\pmod q. } \\]

The resulting dependent family is a higher-arity OMC construction.

Applications include three-prime additive problems, constrained additive partitions, multi-pattern sieves, and generalized complement incidence hypergraphs.

### **13.3 General CRT compatibility**

A useful extension of the squarefree-prime CRT formulation allows arbitrary positive moduli \\(m_i\\), including composite moduli and prime powers.

The congruence system

\\[ x\equiv a_i\pmod{m_i} \\]

has a solution exactly when

\\[ \boxed{ a_i\equiv a_j\pmod{\gcd(m_i,m_j)} \quad\text{for every pair }i,j. } \\]

A compatible system has a solution class modulo

\\[ \operatorname{lcm}(m_1,\ldots,m_k). \\]

This is the generalized Chinese Remainder Theorem. It supplies a universal compatibility rule for the proposed composite-modulus and prime-power OMC extensions.

### **13.4 OMC as a reusable computational database**

The full OMC fiber can be expensive to generate repeatedly. The project's Python/HPC research has explored persistent storage of quotient, remainder, prime-factor, and obstruction data.

A reusable row could retain

\\[ (E,p,c,q,Q,r,v_q(c),\operatorname{LPF}(c), \operatorname{GPF}(c),\Omega(c),\omega(c)). \\]

Additional labels can identify source/candidate orientation, exact species, anchor phase, period quotient, radius, and first-owner stage.

This permits separate analyses of owner depth, CRT intersections, hard-case signatures, prime-density patterns, and phase-transfer behavior using the same underlying arithmetic dataset.

## **14. Established arithmetic results and bounded evidence**

The following is the requested scope register.

### **14.1 Universal theorems and identities — valid to infinity**

Each statement in this table is valid for **every integer satisfying its stated domain assumptions**.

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

The distinction in scope is straightforward: **the structural identities have universal quantifiers; the Goldbach closure objective asks for a further universal inequality or structural exclusion across the complete physical candidate population.**

### **14.2 Reported formal Lean development**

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

These are **source-inspected formal results**, with build and artifact evidence recorded in their respective project checkpoints. The next unified verification operation is to audit the selected receiving kernel and its imported theorem interfaces, retaining its native functions and hypotheses.

### **14.3 Explicit bounded calculations and audits**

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

## **15. Further OMC rules and theorem-development opportunities**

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

### **15.1 The owner-map approach**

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

### **15.2 The exact signed-discrepancy recurrence**

For completeness, the September 18 phase-transfer work defines raw surviving physical counts \\(S_j\\), wheel products \\(Q_j\\), and full-period allowed products \\(A_j\\).

With physical length \\(L\\), define

\\[ \Delta_j=Q_jS_j-LA_j. \\]

Let the newly introduced prime at stage \\(j\\) be \\(q_j\\), and put

\\[ \operatorname{removed}\_j=S\_{j-1}-S_j. \\]

Then the exact recurrence is

\\[ \boxed{ \Delta_j = (q_j-\nu\_{q_j}(E))\Delta\_{j-1} + Q\_{j-1} \left[ \nu\_{q_j}(E)S\_{j-1} -q_j\operatorname{removed}\_j \right]. } \\]

**Scope:** Every finite stage sequence satisfying the displayed definitions and stage relations.

This is an established algebraic recurrence. The research extension is to derive an effective all-target bound from its stage terms, physical remainder, and owner/species information.

The corresponding full physical witness condition can be expressed as a strict positive survivor margin, using either the OMC union \\(D+K-U\\) or an equivalent correctly bridged physical MUR count.

## **16. Overall mathematical assessment**

OMC has developed into a family of closely connected arithmetic constructions, rather than one fixed coordinate formula.

Its strongest established components are the following:

**First, the dependent-fiber representation is exact.** Each target and source prime identifies an individual complement, and that complement determines its modular, prime-power, and obstruction-owner structure.

**Second, OMC provides an exact arithmetic countercase definition.** A saturated OMC system is a complete cover of the canonical source-prime set. This gives a precise universal proposition to investigate and an exact certification condition for any constructed counterexample.

**Third, the project has universal complement and reflection laws.** Quotient/remainder carry and borrow, prime-power collision depth, reciprocal quotient coordinates, and CRT phase intersections are determined arithmetically for all integers in their specified domains.

**Fourth, unique first ownership gives an exact disjoint population decomposition.** The fundamental conservation equation

\\[ \boxed{K(E)=G(E)+\sum_qH_q(E)} \\]

holds for every admissible target, and the complete owner stage isolates the exact prime-complement population.

**Fifth, the higher-dimensional geometry retains additional structure.** PrimeEX exponent depth, Exact Species, factorial/primorial synchronization, zero-distance coordinates, Wave/Flicker motion, and the OMC Pincer offer multiple compatible views of the same underlying arithmetic.

The central universal research objective can be stated compactly as

\\[ \boxed{ \forall E\in2\mathbb N,\ E\ge4,\quad |\mathcal P_E|-|A(E)|\ge1. } \\]

An equivalent strict-half formulation for \\(E\ge10\\) is

\\[ \boxed{ D(E)+K(E)-U(E)\ge1. } \\]

These place the Goldbach question directly inside the OMC set and owner framework, with the universal definitions, modular identities, exact first-owner accounting, finite audits, and formalized arithmetic available as theorem dependencies.

The broadest interpretation of OMC is therefore:

> **OMC is an indexed arithmetic topology that represents complementary integers through their complete modular positions, factorization depths, reflection relationships, and obstruction incidences. Its source-prime specialization expresses Goldbach countercases as fully saturated modular-owner configurations, while its full-modular and physical variants provide exact tools for investigating those configurations at arbitrary scales.**

The most relevant primary project references are the [Original OMC Methodology Conversation](https://drive.google.com/file/d/1GWZrOBMeMj5cQ2SsRPkGONBeP5fZKNU1/view?utm_source=chatgpt.com), [S03 Full Modular OMC and Ordered Cosets Review](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com), and the [5iBER Mathematical Architecture](https://drive.google.com/file/d/1hc-nQZgZWIImKHmq_qrd18DUaxjJ8fEz/view?utm_source=chatgpt.com). Together with the PrimeEX and pincer handoffs cited above, these provide the principal source trail for the formulations and results presented here.




-------------------

# **Complementary-Defect OMC**

## **Mathematical foundations, modular arithmetic, geometric topology, reflection defects, universal theorems, and research applications**

**5UP–MUR–Space | Comprehensive technical reference | October 29, 2026**

The **Complementary-Defect OMC** is the version of the OMC Fiber Space that represents an integer by its quotient and its exact forward distance to the next modular zero.

Its central coordinate is

\\[ \boxed{ \operatorname{OMCDefect}\_m(N) = \left( \left\lfloor\frac Nm\right\rfloor, (-N)\bmod m \right), \qquad m\ge1. } \\]

It provides a way to examine the number line through the geometry of its modular gaps, approaching zero lines, quotient bands, diagonal shears, reciprocal factor coordinates, and reflected positions.

The construction originates in the project's document *The Geometry of Modular Signatures & The OMC Fiber Space*, which specifically develops:

1. Full Modular Signatures in \\((Q,d)\\) coordinates.
2. A \\(10\times10\\) modular-defect lattice.
3. Radiating zero rays and constant-\\(Z\\) planes.
4. Geometric wedges between quotient rays.
5. MUR fractional anchors and one-cell lattice defects.
6. The connection between modular voids, prime-factor structure, and physical signed discrepancy.&#x20;

   the_geometry_of_modular_signatures_the_omc_fiber_space.md



The later S03 and S05 research records recover the construction within the modern Full Modular Signature, Lighthouse, CRT, Wave/Flicker, and FiberSpace architecture.

I will distinguish three forms of mathematical evidence: **universal arithmetic identities** valid for all admissible integers; **verified finite results** with explicit computational ranges; and **defined research extensions** whose additional theorems and interfaces can be developed.

## **1. The defining arithmetic**

Let \\(N\ge0\\) and \\(m\ge1\\) be integers. Write the ordinary Euclidean division as

\\[ N=mQ+r \\]

where

\\[ Q=\left\lfloor\frac Nm\right\rfloor, \qquad 0\le r\<m. \\]

The Complementary-Defect Procession replaces the remainder \\(r\\) with the complementary distance

\\[ \boxed{d_m(N)=(m-r)\bmod m.} \\]

Equivalently,

\\[ \boxed{d_m(N)=(-N)\bmod m.} \\]

The two associated coordinate systems are

\\[ \operatorname{Modular}(N,m)=(Q,r) \\]

and

\\[ \operatorname{Defect}(N,m)=(Q,d_m(N)). \\]

The quotient \\(Q\\) identifies the current modular band. The defect \\(d_m(N)\\) identifies the smallest nonnegative forward displacement that reaches a multiple of \\(m\\).

### **The fundamental zero-distance theorem**

For every \\(N\ge0,m\ge1\\),

\\[ \boxed{ d_m(N)= \min\\{h\in\mathbb N:m\mid N+h\\}. } \\]

**Proof.** Write \\(N=mQ+r\\). When \\(r=0\\), the current position is a multiple of \\(m\\), giving distance zero. When \\(1\le r\<m\\), adding \\(m-r\\) produces \\(m(Q+1)\\), the next multiple. Its distance lies between 1 and \\(m-1\\), giving the minimum.

This theorem is valid for every admissible integer, with an unlimited numerical range.

### **The reconstruction theorem**

Let

\\[ d=d_m(N),\qquad \varepsilon= \begin{cases} 0,&d=0,\\\ 1,&d>0. \end{cases} \\]

Then

\\[ \boxed{ N=m(Q+\varepsilon)-d. } \\]

Equivalently,

\\[ \boxed{ N= \begin{cases} mQ,&d=0,\\\ m(Q+1)-d,&1\le d\<m. \end{cases} } \\]

This makes the defect coordinate a complete arithmetic representation when the modulus \\(m\\) is retained.

For a fixed known modulus, the pair \\((Q,d)\\) determines \\(N\\) uniquely.

**Classification: Universal theorem, proved directly from Euclidean division.**

## **2. How a modular defect behaves**

Consider modulus \\(m=5\\).

The modulo-5 defect cycle

11

r = 1

# **4**

Defect

12

r = 2

# **3**

Defect

13

r = 3

# **2**

Defect

14

r = 4

# **1**

Defect

15

r = 0

# **0**

Defect

The integer advances from 11 through 15 while its complementary distance descends from 4 to 0. The zero at 15 is a modular collision.

The defect is a countdown to the next zero position.

The sequence is periodic. For modulus 5, its forward values are

\\[ 4,3,2,1,0,4,3,2,1,0,\ldots \\]

when starting at \\(N=1\\).

The ordinary remainder progresses in the opposite direction:

\\[ 1,2,3,4,0,1,2,3,4,0,\ldots \\]

These two perspectives describe the same modular cycle.

### **The modular complement identity**

For every \\(N,m\\),

\\[ \boxed{ \bigl((N\bmod m)+d_m(N)\bigr)\bmod m=0. } \\]

For a positive remainder,

\\[ \boxed{ (N\bmod m)+d_m(N)=m. } \\]

At a zero remainder, both coordinates equal zero.

The relation is exact for all integers in the stated domain.

## **3. The original&#x20;**\\(10\times10\\)**&#x20;defect lattice**

The original research mapped integer positions \\(N=1,\ldots,10\\) against moduli \\(m=1,\ldots,10\\), recording the ordered pair \\((Q,d)\\) in each cell.

Here is a representative portion of that lattice, preserving the original coordinate convention.

| \\(N\\) | \\(m=2\\) | \\(m=3\\) | \\(m=4\\) | \\(m=5\\) | \\(m=6\\) |
| ------- | --------- | --------- | --------- | --------- | --------- |
| 5       | (2,1)     | (1,1)     | (1,3)     | (1,0)     | (0,1)     |
| 6       | (3,0)     | (2,0)     | (1,2)     | (1,4)     | (1,0)     |
| 7       | (3,1)     | (2,2)     | (1,1)     | (1,3)     | (1,5)     |
| 8       | (4,0)     | (2,1)     | (2,0)     | (1,2)     | (1,4)     |
| 9       | (4,1)     | (3,0)     | (2,3)     | (1,1)     | (1,3)     |
| 10      | (5,0)     | (3,2)     | (2,2)     | (2,0)     | (1,2)     |

The lattice contains several simultaneous geometric structures.

**The diagonal&#x20;**\\(N=m\\)**.** Every diagonal coordinate has

\\[ \boxed{(Q,d)=(1,0).} \\]

This is the terminal self-zero line.

**The multiple rays.** Every point satisfying \\(N=km\\) has

\\[ \boxed{(Q,d)=(k,0).} \\]

These are exact modular zero rays.

**The complementary-defect field.** Between the zero rays, the \\(d\\) coordinate measures the remaining distance before the next modular collision.

**The quotient bands.** The \\(Q\\) coordinate partitions the entire lattice into regions of equal quotient value.

The original geometric interpretation treats these simultaneous structures as rays, planes, and wedge-shaped voids within the 5UP coordinate space.&#x20;

the_geometry_of_modular_signatures_the_omc_fiber_space.md



## **4. The geometry of radiating zero rays and quotient planes**

In the original OMC lattice, the integer \\(N\\) and modulus \\(m\\) form the two geometric coordinates. The quotient and defect are fields attached to that position.

For a zero-defect cell,

\\[ d_m(N)=0, \\]

we have

\\[ \boxed{N=Qm.} \\]

For each fixed positive integer \\(Q=k\\), this defines a straight ray

\\[ \boxed{N=km.} \\]

The first rays are:

| Ray       | Equation   | Arithmetic interpretation |
| --------- | ---------- | ------------------------- |
| \\(Q=1\\) | \\(N=m\\)  | Terminal self-zero        |
| \\(Q=2\\) | \\(N=2m\\) | Second multiple           |
| \\(Q=3\\) | \\(N=3m\\) | Third multiple            |
| \\(Q=4\\) | \\(N=4m\\) | Fourth multiple           |
| \\(Q=k\\) | \\(N=km\\) | General multiple          |

Radiating modular zero rays

Schematic of the equations \\(N=km\\), plotted as modulus versus integer position. Each colored ray consists of zero-defect states with a fixed quotient.

### **4.1 Connection to Unit Procession**

The Unit Procession selects the least prime factor of \\(N\\):

\\[ U(N)=\left(N,\operatorname{lpf}(N), \frac{N}{\operatorname{lpf}(N)}\right). \\]

Its \\(Z\\)-coordinate is

\\[ Z(N)=\frac{N}{\operatorname{lpf}(N)}. \\]

At the selected modular coordinate \\(m=\operatorname{lpf}(N)\\),

\\[ \boxed{Q=Z(N).} \\]

Therefore

\\[ \boxed{ Z(N)=1 \iff N\text{ is prime},\qquad N\ge2. } \\]

For a composite number, the Unit-selected quotient is an integer at least 2.

The full modular lattice contains the self-zero ray \\(Q=1\\) for every positive integer, while the **Unit-selected first-zero coordinate** identifies primality through the least-factor rule.

### **4.2 Constant-defect rays**

The geometry extends to positive defect values.

Fix a quotient \\(Q=k\\) and defect \\(d>0\\). Reconstruction gives

\\[ \boxed{ N=(k+1)m-d,\qquad 1\le d\<m. } \\]

For each fixed \\(k,d\\), this is an affine line in the \\((m,N)\\) lattice.

Hence the complementary-defect space has two related families of rays:

\\[ \begin{aligned} \text{Zero rays:}&\quad N=km,\\\ \text{Positive-defect rays:}&\quad N=(k+1)m-d. \end{aligned} \\]

The first family identifies exact multiples. The second identifies positions lying a fixed number of cells before the next multiple.

**Classification: Universal arithmetic identities.** The affine-ray interpretation is the geometric extension of the original zero-ray construction.

## **5. Quotient bands and expanding wedges**

For fixed modulus \\(m\\), quotient \\(Q=k\\) occurs exactly when

\\[ \boxed{km\le N<(k+1)m.} \\]

For fixed \\(N\\), the modulus band in which \\(Q=k\ge1\\) is

\\[ \boxed{ \frac{N}{k+1}\<m\le\frac Nk. } \\]

The complete set of integer modulus positions in the band has cardinality

\\[ \boxed{ B_k(N)= \left\lfloor\frac Nk\right\rfloor - \left\lfloor\frac N{k+1}\right\rfloor. } \\]

This is a universal theorem, with a direct proof from the quotient inequalities.

### **5.1 The first wedge:&#x20;**\\(Q=1\\)

The quotient-one region satisfies

\\[ m\le N<2m. \\]

It is bounded by the two rays

\\[ N=m,\qquad N=2m. \\]

For positive defect within that region,

\\[ N=2m-d. \\]

Thus the defect directly measures the gap between the current point and the upper boundary \\(N=2m\\).

The geometric wedge expands as the modulus increases because the vertical separation between its two boundary rays is \\(m\\).

The higher quotient bands behave similarly, with boundaries \\(N=km\\) and \\(N=(k+1)m\\).

### **5.2 Square-root reciprocal meeting surface**

A particularly important relationship arises when

\\[ m^2\le N. \\]

Write

\\[ N=mQ+r,\qquad0\le r\<m. \\]

Then \\(Q\ge m\\), and the reciprocal modulus \\(Q\\) gives

\\[ \boxed{ N=Qm+r. } \\]

Therefore the ordinary modular coordinates exchange quotient and modulus while retaining the remainder:

\\[ \boxed{ \operatorname{QR}\_m(N)=(Q,r), \qquad \operatorname{QR}\_Q(N)=(m,r). } \\]

For positive remainder \\(r\\), the corresponding defects are

\\[ d_m(N)=m-r,\qquad d_Q(N)=Q-r. \\]

Subtracting,

\\[ \boxed{ d_Q(N)-d_m(N)=Q-m. } \\]

For zero remainder, both defects are zero.

This gives a **new explicit defect-reciprocity identity derived from the established quotient-reciprocity theorem**.

Example:

\\[ 30=4\cdot7+2=7\cdot4+2. \\]

The ordinary remainders agree, while the complementary defects are

\\[ d_4(30)=2,\qquad d_7(30)=5. \\]

Their difference equals

\\[ 5-2=7-4=3. \\]

At a zero-remainder factor pair \\(N=mQ\\), quotient reciprocity becomes exact divisor-pair reflection. The fixed point \\(m=Q\\) occurs for a square \\(N=m^2\\).

This provides a mathematical connection between the OMC defect lattice, the Unit Procession, GPF/cofactor geometry, and the Procession of Squares.

## **6. Complete modular arithmetic of the defect coordinate**

The following rules are directly derivable from

\\[ \boxed{d_m(N)=(-N)\bmod m.} \\]

They apply universally for every positive modulus, subject to the integer domains stated.

### **6.1 Translation and forward motion**

For integers \\(N,t\\),

\\[ \boxed{ d_m(N+t)=(d_m(N)-t)\bmod m. } \\]

In particular,

\\[ \boxed{ d_m(N+1)=(d_m(N)-1)\bmod m. } \\]

Every unit step advances the defect countdown by one modular position.

At a zero state, the next unit step begins the next cycle with defect \\(m-1\\).

The period of the defect sequence in \\(N\\) is exactly \\(m\\) for \\(m\ge1\\).

### **6.2 Backward motion**

For integers \\(N,t\\),

\\[ \boxed{ d_m(N-t)=(d_m(N)+t)\bmod m. } \\]

This reverses the direction of movement through the modular defect cycle.

### **6.3 Addition**

For any integers \\(a,b\\),

\\[ \boxed{ d_m(a+b) = (d_m(a)+d_m(b))\bmod m. } \\]

**Proof.** Since \\(d_m(x)\equiv-x\pmod m\\),

\\[ d_m(a)+d_m(b)\equiv-a-b\pmod m. \\]

Taking the canonical representative produces the identity.

Thus, as a residue-valued function, complementary defect is an additive homomorphism into \\(\mathbb Z/m\mathbb Z\\).

### **6.4 Subtraction and complementary reflection**

For any integers \\(a,b\\),

\\[ \boxed{ d_m(a-b) = (d_m(a)-d_m(b))\bmod m. } \\]

For \\(a+b=E\\),

\\[ \boxed{ d_m(b) = (d_m(E)-d_m(a))\bmod m. } \\]

This is the OMC complementary-defect reflection law.

At a target \\(E\\) divisible by \\(m\\),

\\[ \boxed{ d_m(b)=(-d_m(a))\bmod m. } \\]

The two defect phases are then modular negatives of one another.

### **6.5 Multiplication**

For integers \\(a,b\\),

\\[ \boxed{ d_m(ab) = (-d_m(a)d_m(b))\bmod m. } \\]

**Proof.** The defect residues represent \\(-a\\) and \\(-b\\). Their product represents \\(ab\\), and the outer modular negation gives the defect of \\(ab\\).

This supplies an exact connection between additive defect geometry and multiplicative factorization.

### **6.6 Modular divisibility**

\\[ \boxed{ d_m(N)=0 \iff m\mid N. } \\]

More generally, for \\(0\le h\<m\\),

\\[ \boxed{ d_m(N)=h \iff N\equiv-h\pmod m. } \\]

Equivalently,

\\[ \boxed{ d_m(N)=h \iff m\mid(N+h). } \\]

The admissible range \\(0\le h\<m\\) makes \\(h\\) the unique forward defect coordinate.

### **6.7 Zero-line intersections**

For two moduli \\(m,n\\),

\\[ d_m(N)=0,\qquad d_n(N)=0 \\]

exactly when

\\[ \boxed{ \operatorname{lcm}(m,n)\mid N. } \\]

The first simultaneous zero anchor at or above zero is the corresponding least common multiple.

The same theorem applies to any finite family of moduli:

\\[ \boxed{ \forall m\in S,\ d_m(N)=0 \iff \operatorname{lcm}(S)\mid N. } \\]

This is the underlying synchronization theorem for the Full Modular Lighthouse.

### **6.8 Arbitrary defect intersections and CRT**

Suppose we require prescribed defect values

\\[ d\_{m_i}(N)=h_i \\]

for moduli \\(m_1,\ldots,m_s\\).

This is equivalent to the system

\\[ N\equiv-h_i\pmod{m_i}. \\]

The generalized Chinese Remainder Theorem gives the exact compatibility condition

\\[ \boxed{ h_i\equiv h_j \pmod{\gcd(m_i,m_j)} \quad\text{for every }i,j. } \\]

Every compatible system determines a residue class modulo

\\[ \boxed{ L=\operatorname{lcm}(m_1,\ldots,m_s). } \\]

Therefore, for a compatible finite system, the complete intersection has exact period \\(L\\), with one corresponding residue class modulo \\(L\\).

**Classification: Universal CRT theorem, expressed in complementary-defect coordinates.**

### **6.9 Prime-power zero depth**

For prime \\(p\\) and integer \\(N\ge1\\),

\\[ \boxed{ d\_{p^j}(N)=0 \iff p^j\mid N. } \\]

Consequently,

\\[ \boxed{ v_p(N) = \max\\{j\ge0:d\_{p^j}(N)=0\\}. } \\]

This is an exact expression of the prime exponent using a nested hierarchy of defect-zero fibers.

The full signature can therefore recover prime-power depth directly from its zero states.

### **6.10 Prime detection using defects**

For \\(N\ge2\\),

\\[ \boxed{ N\text{ prime} \iff d_p(N)>0 \quad \text{for every prime }p\le\sqrt N. } \\]

The first zero in the modulus scan \\(m=2,\ldots,N\\) occurs at

\\[ \boxed{ m=\operatorname{lpf}(N). } \\]

For prime \\(N\\), this first zero is the terminal self-coordinate.

For composite \\(N\\), it occurs at a proper prime factor within the square-root horizon.

These theorems hold for every integer \\(N\ge2\\).

### **6.11 Defect profiles and period averages**

For any modulus \\(m\\), the defect values over a complete residue period are a permutation of

\\[ \\{0,1,\ldots,m-1\\}. \\]

Hence

\\[ \boxed{ \sum\_{N=0}^{m-1}d_m(N) = \frac{m(m-1)}2 } \\]

and the exact mean is

\\[ \boxed{ \frac1m\sum\_{N=0}^{m-1}d_m(N) = \frac{m-1}{2}. } \\]

Likewise, every prescribed defect \\(h\in\\{0,\ldots,m-1\\}\\) occurs exactly once per complete period.

For a full period of length \\(L\\) divisible by \\(m\\), each defect occurs exactly \\(L/m\\) times.

These are universal finite-period counting theorems, valid for arbitrary sizes of \\(m\\) and \\(L\\).

## **7. The one-cell reflection defect and rational anchors**

This is an especially important development because it connects the original defect geometry to the project's later rational-anchor and 19UP research.

The archived research develops fractional positions

\\[ \frac{k}{p} \quad\text{and}\quad \frac{p-k}{p}, \\]

where \\(p\\) is prime and \\(1\le k\<p\\).

For integer \\(N\\), define the first rational anchor

\\[ \boxed{ A\_{k,p}(N)= \left\lfloor\frac{kN}{p}\right\rfloor. } \\]

Its fractional counterpart is

\\[ \boxed{ B\_{k,p}(N)= \left\lfloor\frac{(p-k)N}{p}\right\rfloor. } \\]

These fractions sum to one:

\\[ \frac{k}{p}+\frac{p-k}{p}=1. \\]

The integer anchor coordinates satisfy an exact lattice correction.

### **7.1 Universal one-cell reflection theorem**

For every \\(N\ge0\\), modulus \\(m\ge2\\), and integer \\(1\le k\<m\\), define

\\[ r=(kN)\bmod m. \\]

Then

\\[ \boxed{ \left\lfloor\frac{kN}{m}\right\rfloor+ \left\lfloor\frac{(m-k)N}{m}\right\rfloor = N-\varepsilon } \\]

where

\\[ \boxed{ \varepsilon= \begin{cases} 0,&r=0,\\\ 1,&1\le r\<m. \end{cases} } \\]

Consequently,

\\[ \boxed{ N-\left\lfloor\frac{kN}{m}\right\rfloor = \left\lfloor\frac{(m-k)N}{m}\right\rfloor +\varepsilon. } \\]

The correction \\(\varepsilon\\) is the **one-cell reflection defect**.

**Proof.** Write

\\[ \frac{kN}{m}=A+\frac rm. \\]

Then

\\[ \frac{(m-k)N}{m} = N-A-\frac rm. \\]

When \\(r=0\\), the two floor values sum to \\(N\\). When \\(r>0\\), the second floor is \\(N-A-1\\), giving a sum of \\(N-1\\).

This completes the proof for all admissible integers.

### **7.2 Exact connection to the Complementary-Defect Procession**

The one-cell correction can be recovered directly from the modular defect coordinate.

For \\(0\le r\<m\\),

\\[ d_m(kN)= \begin{cases} 0,&r=0,\\\ m-r,&r>0. \end{cases} \\]

Therefore,

\\[ \boxed{ \varepsilon = \frac{r+d_m(kN)}{m}. } \\]

The numerator is exactly \\(0\\) or \\(m\\).

This connects the two meanings of *defect* in the project's research:

- \\(d_m(kN)\\) measures the forward distance to the next modular zero.
- \\(\varepsilon\\) measures the integer correction between complementary fractional floor anchors.

**Both are exact projections of the same quotient–remainder state.**

### **7.3 Prime-denominator specialization**

When \\(m=p\\) is prime and \\(1\le k\<p\\),

\\[ p\mid kN\iff p\mid N. \\]

Thus

\\[ \boxed{ \varepsilon= \begin{cases} 0,&p\mid N,\\\ 1,&p\nmid N. \end{cases} } \\]

For every prime \\(p\\), this identity holds for all \\(N\\) and every admissible \\(k\\).

This is the exact form of the historical 1-cell rational-mirror theorem recovered from the September research.&#x20;

Quick Ways To Make Money(1).pdf



### **7.4 Worked example:&#x20;**\\(N=37\\)**, denominator 5**

The complete prime-denominator reflection fan

| \\(k\\) | \\(kN/5\\) floor | Mirror floor | Sum | Defect \\(d_5(kN)\\) |
| ------- | ---------------- | ------------ | --- | -------------------- |
| 1       | 7                | 29           | 36  | 3                    |
| 2       | 14               | 22           | 36  | 1                    |
| 3       | 22               | 14           | 36  | 4                    |
| 4       | 29               | 7            | 36  | 2                    |

Every mirror pair has floor sum 36. The exact target is 37, giving a one-cell correction for each fractional pair. The defects themselves permute 1, 2, 3, 4.

The lower-half reflection pairs are

\\[ \frac15\longleftrightarrow\frac45, \qquad \frac25\longleftrightarrow\frac35. \\]

For denominator 7, the lower-half mirror fan is

\\[ \frac17\leftrightarrow\frac67,\quad \frac27\leftrightarrow\frac57,\quad \frac37\leftrightarrow\frac47. \\]

### **7.5 Complete phase-permutation theorem**

Let \\(p\\) be prime with \\(p\nmid N\\).

Multiplication by \\(N\\) permutes the nonzero residues modulo \\(p\\). Hence

\\[ \boxed{ \\{kN\bmod p:1\le k\<p\\} = \\{1,2,\ldots,p-1\\}. } \\]

Applying the complementary-defect transformation preserves the permutation:

\\[ \boxed{ \\{d_p(kN):1\le k\<p\\} = \\{1,2,\ldots,p-1\\}. } \\]

Consequently,

\\[ \boxed{ \sum\_{k=1}^{p-1}d_p(kN) = \frac{p(p-1)}2. } \\]

When \\(p\mid N\\), every such defect equals zero.

**Classification: Universal exact arithmetic.**

### **7.6 A further complete-fan floor identity**

For prime \\(p\\), the fractional anchor sum also admits an exact formula:

\\[ \boxed{ \sum\_{k=1}^{p-1} \left\lfloor\frac{kN}{p}\right\rfloor = \begin{cases} \dfrac{(p-1)N}{2},&p\mid N,\\\\[2mm] \dfrac{(p-1)(N-1)}2,&p\nmid N. \end{cases} } \\]

This follows from the residue-permutation theorem, or by summing the mirrored floor pairs.

It is a useful exact identity for developing **prime-fraction average discrepancy** calculations.

### **7.7 The second-order phase: modulo&#x20;**\\(p^2\\)

Write

\\[ N=pt+r,\qquad0\le r\<p. \\]

Then

\\[ \boxed{ A\_{k,p}(N) = kt+\left\lfloor\frac{kr}{p}\right\rfloor. } \\]

The fractional remainder \\(kN\bmod p\\) depends on \\(N\bmod p\\).

The residue of the integer anchor \\(A\_{k,p}(N)\bmod p\\) also depends on \\(t\bmod p\\), which is determined by \\(N\bmod p^2\\).

This produces two related phase levels:

\\[ \boxed{ \text{fractional phase: }N\bmod p } \\]

\\[ \boxed{ \text{integer anchor phase: }N\bmod p^2. } \\]

The research extension is to retain both in the OMC defect fiber. Doing so supports the study of square-depth effects, fractional anchor movement, and the first moment at which a modular collision changes an actual physical candidate.

## **8. Lighthouse anchors and vertical-fiber topology**

The September 30 research developed an interpretation in which modular fibers are stacked vertically and then sheared diagonally.

In this view, each modulus \\(m\\) is a separate fiber, and an integer anchor supplies a corresponding value at every fiber.

### **8.1 Arbitrary anchor phase**

For an arbitrary integer \\(A\\),

\\[ \boxed{ d_m(A+h)=(d_m(A)-h)\bmod m. } \\]

This gives the complete defect field around the anchor using its initial modular signature.

### **8.2 Factorial lighthouse**

Let

\\[ A=n!. \\]

For every \\(m\le n\\),

\\[ m\mid A. \\]

Hence

\\[ \boxed{ d_m(A+h)=(-h)\bmod m. } \\]

All the lower modulus fibers therefore begin from a synchronized zero state at \\(A\\).

The factorial serves as a common geometric origin for the complete lower-modulus defect system.

### **8.3 Primorial zero spine**

For

\\[ W=\prod\_{p\le n}p, \\]

every included prime modulus divides \\(W\\). Thus

\\[ \boxed{ d_p(W+h)=(-h)\bmod p \qquad(p\le n,\ p\text{ prime}). } \\]

The primorial supplies the corresponding synchronized spine for the prime-indexed fibers.

Prime-power and composite-modulus phases can be retained alongside this prime spine.

### **8.4 The original diagonal-stack shear**

Fix an anchor \\(A\\) and an initial modulus \\(p\\). At a moving modulus \\(m\\), set

\\[ \boxed{ X_m=A+(m-p). } \\]

The ordinary remainder satisfies

\\[ X_m\bmod m=(A-p)\bmod m. \\]

Its complementary defect is therefore

\\[ \boxed{ d_m(X_m)=(p-A)\bmod m. } \\]

When \\(m\mid A\\), this simplifies to

\\[ \boxed{ d_m(X_m)=p\bmod m. } \\]

For \\(m>p\\),

\\[ \boxed{ d_m(X_m)=p. } \\]

Thus the diagonal shear generates a **constant-defect trace** through all zero-aligned modulus fibers above \\(p\\).

This is an all-integer identity.

### **Example: factorial anchor&#x20;**\\(5!=120\\)

Choose starting modulus \\(p=2\\).

| Moving modulus \\(m\\) | Position \\(X_m=120+m-2\\) | Quotient \\(Q\\) | Defect \\(d_m(X_m)\\) |
| ---------------------- | -------------------------- | ---------------- | --------------------- |
| 3                      | 121                        | 40               | 2                     |
| 4                      | 122                        | 30               | 2                     |
| 5                      | 123                        | 24               | 2                     |
| 6                      | 124                        | 20               | 2                     |

The quotient changes with the modulus. The defect remains exactly 2.

The same phenomenon occurs at any factorial or arbitrary anchor satisfying the relevant zero-alignment conditions.

### **8.5 General quotient-governed diagonal shear**

For an ordinary coordinate

\\[ X=Qm+r, \\]

apply the diagonal motion

\\[ (X,m)\longmapsto(X+1,m+1). \\]

The identity becomes

\\[ \boxed{ X+1=Q(m+1)+r-(Q-1). } \\]

Whenever the new point remains in quotient band \\(Q\\), its new remainder is

\\[ \boxed{r'=r-(Q-1).} \\]

The quotient thus determines the rate of residual shear.

The corresponding new defect can be calculated exactly:

\\[ \boxed{ d\_{m+1}(X+1) = (m+Q-r)\bmod(m+1). } \\]

For the retained quotient band, this gives the defect-side form of the project's diagonal shear.

The full calculation can also be expressed as a quotient-band transition whenever the diagonal crosses into another band.

**Source:** [Full Modular Lighthouse, Primorial Prime-Zero Spine and Diagonal Shear — September 30, 2026](https://drive.google.com/file/d/1kVvmwfoD2hs_WDLidKsKpC85uGDEbBBP/view?utm_source=chatgpt.com).

## **9. Complementary-Defect OMC in Goldbach reflection**

The defect representation can be attached directly to the complementary endpoints

\\[ E=2M,\qquad L=M-R,\qquad U=M+R. \\]

For a modulus \\(m\\),

\\[ \boxed{ d_m(L)=(-M+R)\bmod m, } \\]

\\[ \boxed{ d_m(U)=(-M-R)\bmod m. } \\]

The two endpoint defect phases satisfy

\\[ \boxed{ d_m(L)+d_m(U)\equiv-E\pmod m. } \\]

### **9.1 Simultaneous zero conditions**

The lower endpoint is divisible by \\(m\\) exactly when

\\[ \boxed{R\equiv M\pmod m.} \\]

The upper endpoint is divisible by \\(m\\) exactly when

\\[ \boxed{R\equiv-M\pmod m.} \\]

For prime modulus \\(p\\), the two forbidden raw residue classes coincide when

\\[ \boxed{p\mid E.} \\]

For odd \\(p\\), the number of distinct raw classes is

\\[ \boxed{ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} } \\]

For \\(p=2\\) and even \\(E\\), it is one class.

### **9.2 Complementary phase collision**

A useful arithmetic measure of simultaneous endpoint zero alignment is

\\[ \boxed{ C_m(E,R)= \mathbf1\_{\\{d_m(M-R)=0\\}} + \mathbf1\_{\\{d_m(M+R)=0\\}}. } \\]

This takes values 0, 1, or 2.

The case \\(C_m=2\\) occurs exactly when the modulus divides both endpoints. Then it divides their sum \\(E\\), and

\\[ \gcd(L,U)=\gcd(L,E)=\gcd(U,E) \\]

provides the corresponding gcd relationship.

This collision count is a direct, universally defined defect statistic.

For prime composite-obstruction analysis, the project's proper-owner filter additionally retains the square-root condition

\\[ p^2\le L \quad\text{or}\quad p^2\le U \\]

on the applicable endpoint.

### **9.3 Complete paired CRT count**

For a squarefree wheel \\(W\\), define the raw paired residue survivors by requiring positive defects at both endpoints for every prime dividing \\(W\\).

Their complete-period count is

\\[ \boxed{ A_W(E)= \prod\_{p\mid W}(p-\nu_p(E)). } \\]

This is the established CRT paired-residue theorem expressed in complementary-defect coordinates.

It applies to every squarefree wheel and every even target.

### **9.4 Connection to the prime-source OMC ledger**

For a source prime \\(s\\), the complement is

\\[ c=E-s. \\]

Its composite obstruction-owner set can be written entirely in defect coordinates:

\\[ \boxed{ O_E(s)= \\{p\text{ prime}:p^2\le E-s,\ d_p(E-s)=0\\}. } \\]

Hence

\\[ \boxed{ O_E(s)=\varnothing \iff E-s\text{ is prime}. } \\]

The Complementary-Defect Procession and the prime-source OMC ledger therefore meet through the same exact modular zero condition.

One represents the distance to the next zero. The other selects certified zero collisions as factorization owners.

The resulting construction carries both the approach to an obstruction and its realized arithmetic ownership.

## **10. Complementary-Defect OMC as a mathematical topology**

The historical OMC construction supplies a geometric lattice. The later Full Modular Signature and 5iBER research supplies an indexed coordinate framework. These allow several precise topological realizations.

### **10.1 The integer–modulus lattice**

Define the base lattice

\\[ \boxed{ \mathcal L= \\{(N,m):N\in\mathbb N,\ m\in\mathbb N\_{>0}\\}. } \\]

Attach the data

\\[ \boxed{ \Phi(N,m)= \bigl(N,m,Q_m(N),r_m(N),d_m(N)\bigr). } \\]

The original geometric rays, quotient bands, and defect fields are projections of this object.

A natural graph structure places edges between neighboring integer or modulus coordinates:

\\[ (N,m)\leftrightarrow(N+1,m), \\]

\\[ (N,m)\leftrightarrow(N,m+1), \\]

and, for diagonal-shear analysis,

\\[ (N,m)\leftrightarrow(N+1,m+1). \\]

The resulting graph can be given its geometric realization as a one-dimensional CW complex. Filling selected elementary lattice cells extends it to a two-dimensional cell complex.

This supplies a literal topological model of the OMC lattice.

The zero set is

\\[ \boxed{ \mathcal Z= \\{(N,m)\in\mathcal L:d_m(N)=0\\}. } \\]

Its \\(Q=k\\) portion is exactly the integer ray \\(N=km\\).

The positive-defect cells form the regions between these rays.

This topology is useful for studying adjacency, connected components of selected regions, paths to zero states, and the combinatorics of intersecting modular structures.

**Status:** Exact topological construction from the established arithmetic lattice; proposed as an explicit formal OMC type.

### **10.2 Congruence topology generated by defect fibers**

For modulus \\(m\\) and defect value \\(h\\), define

\\[ \boxed{ \mathcal U\_{m,h} = \\{N\in\mathbb Z:d_m(N)=h\\}. } \\]

Since

\\[ d_m(N)=h \iff N\equiv-h\pmod m, \\]

we have

\\[ \boxed{ \mathcal U\_{m,h} = -h+m\mathbb Z. } \\]

Thus every defect fiber is a congruence class.

The family of all such congruence classes generates the congruence, or profinite, topology on the integers.

In this topology, each \\(\mathcal U\_{m,h}\\) is both open and closed.

Finite intersections are governed exactly by the generalized Chinese Remainder Theorem.

In particular,

\\[ \mathcal U\_{m,0}=m\mathbb Z \\]

is the modular zero fiber.

This gives Complementary-Defect OMC a natural interpretation in established topological algebra.

### **10.3 Finite cyclic fiber products**

For a finite collection \\(S\\) of moduli, construct the residue state space

\\[ \boxed{ \mathcal T_S= \prod\_{m\in S}\mathbb Z/m\mathbb Z. } \\]

The defect-signature map is

\\[ \boxed{ \Delta_S(N)= \bigl(d_m(N)\bigr)\_{m\in S}. } \\]

For a pairwise-coprime collection, CRT identifies this space with the single cyclic residue system modulo

\\[ W=\prod\_{m\in S}m. \\]

Each defect vector corresponds to exactly one residue class modulo \\(W\\).

For moduli having common factors, the compatible vectors are characterized by the pairwise gcd congruence rules.

This formulation is especially useful for the project's CRT masks, modular phase signatures, and primorial owner systems.

### **10.4 Profinite OMC**

Take the inverse limit of all residue rings:

\\[ \boxed{ \widehat{\mathbb Z} = \varprojlim_m\mathbb Z/m\mathbb Z. } \\]

Its points are coherent systems of modular residues.

The map

\\[ N\mapsto \bigl((-N)\bmod m\bigr)\_m \\]

extends to the additive negation operation on profinite integers.

This is a continuous bijective group automorphism, with itself as inverse.

At each finite modulus, it is precisely the complementary-defect transformation.

Therefore the defect process has a natural infinite compatible-coordinate interpretation:

\\[ \boxed{ \Delta:\widehat{\mathbb Z}\to\widehat{\mathbb Z}, \qquad \Delta(x)=-x. } \\]

**Status:** Established standard profinite topology combined with the OMC defect-coordinate identity. The corresponding native 5UP implementation is an available mathematical extension.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://mathworld.wolfram.com\&sz=32)

mathworld.wolfram.com+1



### **10.5 Prime-power and&#x20;**\\(p\\)**-adic topology**

For a fixed prime \\(p\\), the compatible sequence

\\[ d_p(N),\ d\_{p^2}(N),\ d\_{p^3}(N),\ldots \\]

can be interpreted through the \\(p\\)-adic integers

\\[ \mathbb Z_p= \varprojlim_j\mathbb Z/p^j\mathbb Z. \\]

The associated \\(p\\)-adic metric is determined by

\\[ \boxed{ \operatorname{dist}\_p(a,b) = p^{-v_p(a-b)} } \\]

for distinct \\(a,b\\), with distance zero for equal points.

The defect relation gives

\\[ \boxed{ d\_{p^j}(a)=d\_{p^j}(b) \iff a\equiv b\pmod{p^j}. } \\]

Consequently,

\\[ \boxed{ v_p(a-b)\ge j \iff d\_{p^j}(a)=d\_{p^j}(b). } \\]

This connects OMC phase agreement directly to \\(p\\)-adic proximity.

In particular, nested zero-defect fibers satisfy

\\[ \boxed{ \mathcal U\_{p^{j+1},0} \subseteq \mathcal U\_{p^j,0}. } \\]

The depth of the zero-fiber hierarchy is the prime exponent.

This is an exact mathematical bridge to the native PrimeEX exponent-depth system. The \\(p\\)-adic interpretation follows the standard inverse-limit and valuation structure.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://encyclopediaofmath.org\&sz=32)

Encyclopedia of Mathematics+1



### **10.6 Obstruction-incidence topology**

A further construction uses a finite physical interval \\(I\\) together with prime-modulus zero sets

\\[ \boxed{ Z_p(I)=\\{N\in I:d_p(N)=0\\}. } \\]

These are the modular shadows of prime \\(p\\) within the interval.

The family

\\[ \\{Z_p(I):p\in S\\} \\]

defines a finite incidence system.

One can construct its intersection graph or nerve, where a collection of prime labels forms a simplex when their associated zero sets have a common physical point.

Its intersections are determined arithmetically by CRT and interval clipping.

This connects OMC to:

- Finite topological complexes.
- Hypergraph incidence.
- Overlap multiplicity.
- First-owner partitioning.
- Inclusion–exclusion and Bonferroni sums.
- Actual physical modular placement.

**Status:** Exact construction from finite zero sets. The study of its graph invariants, connectivity, and topological relationships to physical survivor counts is a proposed research direction.

## **11. Exact counting, density, and mass-summation applications**

The defect coordinate gives especially clean formulas for finite-period counting and physical interval discrepancies.

### **11.1 Exact count of a defect value**

Fix \\(m\ge1\\) and \\(0\le h\<m\\).

In any interval of \\(L\\) consecutive integers, the defect condition

\\[ d_m(N)=h \\]

occurs either

\\[ \left\lfloor\frac Lm\right\rfloor \\]

or

\\[ \left\lceil\frac Lm\right\rceil \\]

times.

To see this, write

\\[ L=qm+t,\qquad0\le t\<m. \\]

There are \\(q\\) complete periods and one final partial period of \\(t\\) positions. Each complete period contributes exactly one occurrence of the specified defect value. The final period contributes zero or one additional occurrence.

The count is therefore

\\[ \boxed{ C\_{m,h}(I)=q+\epsilon\_{m,h}(I), \qquad \epsilon\_{m,h}(I)\in\\{0,1\\}. } \\]

Hence the local count obeys

\\[ \boxed{ \left| C\_{m,h}(I)-\frac Lm \right|<1 } \\]

for \\(m\ge2\\), with equality zero when \\(m\mid L\\).

**Classification: Universal one-residue physical discrepancy theorem.**

This is another exact form of a one-cell boundary effect.

### **11.2 Full-period defect moments**

Over the complete modulus-\\(m\\) cycle, the defects are \\(0,\ldots,m-1\\).

The first moment is

\\[ \boxed{ \sum\_{N=0}^{m-1}d_m(N) =\frac{m(m-1)}2. } \\]

The second moment is

\\[ \boxed{ \sum\_{N=0}^{m-1}d_m(N)^2 =\frac{m(m-1)(2m-1)}6. } \\]

The mean and variance are therefore

\\[ \boxed{ \mu_m=\frac{m-1}{2}, \qquad \sigma_m^2=\frac{m^2-1}{12}. } \\]

These are all-integer universal identities with elementary finite-sum proofs.

They provide possible exact summary statistics for OMC defect waves.

### **11.3 Generating functions**

Define a polynomial recording the defect values over one period:

\\[ G_m(z)= \sum\_{N=0}^{m-1}z^{d_m(N)}. \\]

Because each defect value occurs once,

\\[ \boxed{ G_m(z)=1+z+\cdots+z^{m-1}. } \\]

Equivalently, for \\(z\ne1\\),

\\[ \boxed{ G_m(z)=\frac{1-z^m}{1-z}. } \\]

For pairwise-coprime moduli \\(m_1,\ldots,m_s\\), the complete joint generating polynomial is

\\[ \boxed{ G(z_1,\ldots,z_s) = \prod\_{i=1}^s (1+z_i+\cdots+z_i^{m_i-1}). } \\]

The product follows from CRT: every joint defect assignment occurs once per complete period.

This provides an exact algebraic counting tool for multidimensional defect signatures.

### **11.4 Zero-density and overlap**

For a prime \\(p\\), its zero set occupies exactly one of \\(p\\) residue classes, giving complete-period density

\\[ \boxed{\frac1p.} \\]

For distinct primes \\(p,q\\), simultaneous zero alignment occupies one class modulo \\(pq\\), giving density

\\[ \boxed{\frac1{pq}.} \\]

The fraction of integers satisfying both positive-defect conditions over a complete \\(pq\\) block is

\\[ \boxed{ \left(1-\frac1p\right) \left(1-\frac1q\right). } \\]

For a finite distinct-prime set \\(S\\), the complete coprime-period density is

\\[ \boxed{ \prod\_{p\in S}\left(1-\frac1p\right). } \\]

These are exact finite-CRT density theorems.

For complementary endpoint pairs, the corresponding local factor is

\\[ \boxed{ 1-\frac{\nu_p(E)}p, } \\]

with the same complete-period product law.

### **11.5 Owner and overlap accounting**

For a finite physical population \\(I\\), define its number of zero collisions against a selected prime set \\(S\\):

\\[ \boxed{ c_S(N)= \sum\_{p\in S} \mathbf1\_{\\{d_p(N)=0\\}}. } \\]

Then the total raw incidence mass is

\\[ \boxed{ I\_{\rm raw}= \sum\_{N\in I}c_S(N). } \\]

The unique covered population is

\\[ \boxed{ U= \\#\\{N\in I:c_S(N)\ge1\\}. } \\]

Therefore,

\\[ \boxed{ I\_{\rm raw}-U = \sum\_{\substack{N\in I\\\c_S(N)\ge1}} (c_S(N)-1). } \\]

This is an exact overlap-conservation identity for any finite interval and selected prime family.

Selecting the least prime with zero defect assigns each covered integer to one disjoint first-owner class.

The project uses the resulting first-owner ledger to track exact new obstruction mass through prime stages.

## **12. Modular waves and Flicker in defect coordinates**

The October modular-wave research connects fixed lower-prime patterns with the changing phases generated by higher primes.

Let \\(W\\) be a primorial or another selected common period, and write an absolute position as

\\[ \boxed{N=jW+s,\qquad0\le s\<W.} \\]

### **12.1 Lower-prime repetition**

For every modulus \\(m\mid W\\),

\\[ \boxed{ d_m(jW+s)=d_m(s). } \\]

Thus the lower-modulus defect signature repeats exactly from one complete WaveSet to another.

This is a universal periodicity theorem.

### **12.2 Higher-prime defect motion**

Let \\(q\\) be prime with \\(q\nmid W\\).

Then

\\[ \boxed{ d_q(jW+s)=(-jW-s)\bmod q. } \\]

As \\(j\\) increases by one, the defect changes by

\\[ \boxed{ d_q((j+1)W+s) = (d_q(jW+s)-W)\bmod q. } \\]

Since \\(W\\) is invertible modulo \\(q\\), the sequence visits every defect value exactly once in a complete \\(q\\)-WaveSet orbit.

Its unique zero occurs when

\\[ \boxed{ j\equiv-sW^{-1}\pmod q. } \\]

This is the exact modular Flicker clock.

For the reflected upper endpoint \\(E-(jW+s)\\), the zero condition is

\\[ \boxed{ j\equiv(E-s)W^{-1}\pmod q. } \\]

The two zero phases coincide exactly when \\(q\mid E\\).

Consequently, over one complete quotient orbit, the number of raw placements with positive defects at both endpoints is

\\[ \boxed{q-\nu_q(E).} \\]

### **12.3 Signed defect transport**

The same system can track changes in the actual population of retained physical candidates.

For a finite stage with \\(S\\) current candidates, \\(N_q\\) newly obstructed physical positions, and \\(\nu_q(E)\\) local raw obstruction classes, the project's signed integer discrepancy takes the form

\\[ \boxed{ \Delta_q=qN_q-\nu_q(E)S. } \\]

Here \\(S\\) is the population entering the stage.

This expresses the difference between actual new first-owner loss and the complete-period proportional benchmark, in integer-scaled units.

The broader physical telescope combines stage discrepancies into the project's ideal-mass and signed-discrepancy functions.

The theorem target is the strict physical inequality

\\[ \boxed{D(M)\<A(M).} \\]

In the recorded FiberSpace framework, that inequality is equivalent, through the established physical telescope identities, to a positive Goldbach witness population.

The Complementary-Defect Procession can contribute exact zero-position, quotient-band, intersection, one-cell boundary, and clipped-period information to that calculation.

**Source:** [5UP Modular Wave, Shears, Rays, Lighthouse and Flicker Reference — October 3](https://drive.google.com/file/d/1bkiizM7mbGum4QKQ9L2_IhzE-OTSyg2y/view?utm_source=chatgpt.com).

## **13. Additional applications and mathematical extensions**

The defect-coordinate system supports applications at several levels: elementary arithmetic, modular dynamics, analytic number theory, computational sieving, topology, and the project's physical Goldbach machinery.

### **13.1 Exact factorization and semiprime geometry**

For any \\(N\ge2\\), scanning modulus values in ascending order identifies the first zero defect at

\\[ \boxed{m=\operatorname{lpf}(N).} \\]

At this modulus,

\\[ \operatorname{Defect}(N,m)= \left(\frac Nm,0\right). \\]

If \\(N=pq\\) is semiprime with primes \\(p\le q\\), the corresponding reciprocal coordinates are

\\[ \boxed{ \operatorname{Defect}(pq,p)=(q,0), } \\]

\\[ \boxed{ \operatorname{Defect}(pq,q)=(p,0). } \\]

The square case \\(p=q\\) is the reciprocal fixed point.

This connects the defect topology to the Unit Procession, Greatest Prime Factor, Inverse Floor, and Procession of Squares.

The result holds for every semiprime.

### **13.2 Defect correlations and modular dynamics**

For a fixed modulus \\(m\\) and displacement \\(t\\),

\\[ d_m(N+t)=(d_m(N)-t)\bmod m. \\]

Therefore the two conditions

\\[ d_m(N)=h,\qquad d_m(N+t)=k \\]

are compatible precisely when

\\[ \boxed{k\equiv h-t\pmod m.} \\]

In a complete period, a compatible specified phase pair occurs exactly once.

For two coprime moduli \\(m,n\\), every joint defect assignment occurs exactly once in a complete \\(mn\\) period.

This supplies exact finite-period correlation laws for modular waves.

A possible application is the study of higher-prime Flicker correlations between adjacent or separated WaveSets.

### **13.3 Coherent prime-power lifting**

The defect tower has a useful projection law.

When \\(a\mid b\\),

\\[ \boxed{ d_b(N)\bmod a=d_a(N). } \\]

For prime powers,

\\[ \boxed{ d\_{p^{j+1}}(N)\bmod p^j=d\_{p^j}(N). } \\]

**Proof.** Both defect values represent \\(-N\\) modulo their respective moduli. Reduction from the larger modulus to the smaller preserves the same residue.

This is a universal exact identity.

It provides a direct bridge between the Complementary-Defect Procession, compatible inverse-limit coordinates, and PrimeEX exponent-depth transitions.

### **13.4 Finite Fourier representation**

The defect-zero and defect-phase indicators can also be expressed using finite Fourier analysis.

Let

\\[ \zeta_m=e^{2\pi i/m}. \\]

For \\(0\le h\<m\\),

\\[ \boxed{ \mathbf1\_{\\{d_m(N)=h\\}} = \frac1m \sum\_{j=0}^{m-1} \zeta_m^{j(N+h)}. } \\]

This follows from the standard orthogonality of roots of unity.

The special zero-defect case is

\\[ \boxed{ \mathbf1\_{\\{m\mid N\\}} = \frac1m \sum\_{j=0}^{m-1}\zeta_m^{jN}. } \\]

**Classification: Universal finite Fourier identity.**

The proposed OMC application is to transform exact defect incidence and complementary phase correlations into exponential sums.

This provides a natural mathematical interface to the project's circle-method and modular harmonic research.

### **13.5 Fixed-gap and prime-tuple systems**

For an arbitrary fixed integer gap \\(g\\), consider

\\[ N,\qquad N+g. \\]

The defect relationship is

\\[ \boxed{ d_m(N+g)=(d_m(N)-g)\bmod m. } \\]

Thus the two local zero conditions correspond to

\\[ N\equiv0\pmod m, \qquad N\equiv-g\pmod m. \\]

Their distinct-class count can be determined exactly at each prime modulus.

This supplies the local modular geometry for fixed-gap prime pairs, including twin-prime configurations with \\(g=2\\), and generalized prime tuples.

### **13.6 More general additive systems**

For integers satisfying

\\[ a_1+\cdots+a_k=E, \\]

the defect coordinates obey

\\[ \boxed{ \sum\_{i=1}^k d_m(a_i) \equiv d_m(E)\pmod m. } \\]

This provides an exact modular constraint for multi-complement OMC configurations.

Its applications include three-prime additive problems, higher-arity reflection systems, and modular hypergraphs with several endpoint conditions.

### **13.7 Discrete event scheduling and computational sieves**

A zero-defect event for modulus \\(m\\) occurs at every multiple of \\(m\\).

Given an integer position \\(N\\), the next event lies at

\\[ \boxed{N+d_m(N).} \\]

This gives an exact event-scheduling rule.

A sieve can maintain a next-zero position for each active prime and advance that position by its modulus after each strike.

For a collection of prime moduli, such event schedules can be processed using ordered event queues, segmented windows, or residue bitmaps.

This is a natural application to the project's HPC work, particularly when exploring large integer windows while retaining exact owner and exponent labels.

### **13.8 Continuous outward sweeps over discrete cells**

The rational-anchor research proposed surveying increasing physical distances around a chosen fractional anchor.

For a target \\(E\\) and an anchor fraction \\(k/p\\), define

\\[ A\_{k,p}(E)= \left\lfloor\frac{kE}{p}\right\rfloor. \\]

A shell at distance range \\([r_0,r_1]\\) consists of source positions \\(s\\) satisfying

\\[ r_0\le |s-A\_{k,p}(E)|\le r_1. \\]

Within each shell, the system can compute:

- Exact modular defect vectors.
- Prime-source and complementary-prime status.
- First-owner and full-owner incidence.
- Prime-power depth and Exact Species.
- Shell-wise survivor counts.
- Overlap and signed discrepancy.
- The position of the first successful complementary pair.

For targets with an available prime pair, the first-hit radius is

\\[ \boxed{ R\_{k/p}(E)= \min\_{\substack{s+t=E\\\s,t\text{ prime}}} \left| s-\left\lfloor\frac{kE}{p}\right\rfloor \right|. } \\]

An extended-natural value \\(+\infty\\) can be assigned to the fully saturated countercase state, giving a complete definition over all even targets.

This proposed formulation joins the defect lattice, rational-mirror correction, 19UP Partition, and MUR sliding-window methods.

## **14. Proof and verification register**

The following table separates the mathematical scope of the established identities from the available implementation and audit evidence.

### **14.1 Universal arithmetic — established for arbitrarily large integers**

Every item below is a universal theorem under its displayed domain assumptions.

| Result                                    | Scope                              | Basis                          |
| ----------------------------------------- | ---------------------------------- | ------------------------------ |
| Forward defect definition                 | All integers \\(N\\), \\(m\ge1\\)  | Euclidean division             |
| Minimum forward zero distance             | All \\(N\ge0,m\ge1\\)              | Division algorithm             |
| Defect reconstruction                     | All \\(N\ge0,m\ge1\\)              | Quotient/defect identity       |
| Zero-ray equation \\(N=km\\)              | All positive integer \\(k,m\\)     | Divisibility                   |
| Constant-positive-defect affine rays      | \\(1\le d\<m\\)                    | Reconstruction                 |
| Quotient-band boundaries and counts       | All \\(N\ge0,k\ge1\\)              | Floor inequalities             |
| Unit-step defect recurrence               | All integers, \\(m\ge1\\)          | Modular translation            |
| General addition/subtraction              | All integers, \\(m\ge1\\)          | Residue algebra                |
| Defect multiplication                     | All integers, \\(m\ge1\\)          | Residue algebra                |
| Complementary reflection                  | All integer pairs \\(a+b=E\\)      | Additive congruence            |
| Zero-line intersection                    | Every finite modulus family        | LCM and CRT                    |
| Prescribed defect compatibility           | Every finite modulus family        | Generalized CRT                |
| Prime detection from zero fibers          | \\(N\ge2\\)                        | Smallest-prime-divisor theorem |
| First-zero LPF identity                   | \\(N\ge2\\)                        | Divisibility                   |
| Prime-power zero-depth identity           | \\(N\ge1\\), prime \\(p\\)         | Valuations                     |
| Quotient reciprocity                      | \\(m^2\le N\\)                     | Euclidean division             |
| Reciprocal defect displacement            | \\(m^2\le N\\), positive remainder | Quotient reciprocity           |
| Factorial/primorial defect reset          | All valid anchor levels            | Divisibility                   |
| Arbitrary-anchor phase translation        | Every integer anchor               | Modular arithmetic             |
| Diagonal constant-defect shear            | Aligned anchor, \\(m>p\\)          | Modular shear identity         |
| One-cell rational-mirror identity         | All \\(N\ge0,m\ge2,1\le k\<m\\)    | Floor arithmetic               |
| Prime-denominator permutation             | Prime \\(p\nmid N\\)               | Finite-field multiplication    |
| Complete prime-fraction sum               | All primes \\(p\\), valid \\(N\\)  | Residue permutation            |
| Full-period defect mean and variance      | Every modulus \\(m\\)              | Finite sums                    |
| Defect generating polynomial              | Every modulus \\(m\\)              | Complete residue permutation   |
| Physical single-residue discrepancy bound | Every consecutive finite interval  | Period + remainder             |
| Wave/Flicker modular clock                | \\(q\nmid W\\)                     | Modular inversion              |
| Paired CRT local count                    | Every squarefree wheel             | CRT                            |
| Prime-power compatibility tower           | \\(p^j\mid p^{j+1}\\)              | Residue projection             |
| Finite Fourier defect indicator           | Every modulus \\(m\\)              | Roots-of-unity orthogonality   |

These results provide a universal arithmetic foundation for Complementary-Defect OMC, including several newly explicit connections derived in this synthesis.

### **14.2 Formal Lean source and implementation status**

The October 23 S03 source review inspected the original Lean arithmetic chain, including:

| Existing source family                        | Mathematical content                                       | Evidence classification |
| --------------------------------------------- | ---------------------------------------------------------- | ----------------------- |
| `ModularSignatureDirectArithmetic_v3`         | Canonical QR encoding, decoding, arithmetic and uniqueness | Lean source inspected   |
| `ModularSignatureKernelOperations`            | Signature conversion and coordinate operations             | Lean source inspected   |
| `ModularSignatureCrossFieldArithmetic_v2`     | Rebase and arithmetic across differing moduli              | Lean source inspected   |
| `FullModularQuotientBands`                    | Quotient bands and exact cardinalities                     | Lean source inspected   |
| `UnitModularSignatureComplementBridge`        | Complement relationships and modular signatures            | Lean source inspected   |
| `UnitModularComplementaryDivisibility`        | Endpoint divisibility, owner and cofactor bridges          | Lean source inspected   |
| `CRTFiniteProductCount` / `CRTCanonicalBlock` | Exact CRT product counting                                 | Lean source inspected   |
| `CRTOffsetSemantics`                          | Physical paired residue conditions                         | Lean source inspected   |
| `TrackA_PrimorialBlockTransfer`               | Periodic block invariance                                  | Lean source inspected   |
| `TrackA_ExactPlacedPrefix`                    | Actual clipped placement and proper corrections            | Lean source inspected   |

The October 23 report recorded the historical Complementary-Defect \\((Q,d)\\) representation as a derived coordinate of the native full \\((Q,r)\\) system.

An explicit native Lean interface for the defect coordinate can therefore reuse the existing arithmetic kernel through

\\[ \boxed{ d_m(N)=(m-(N\bmod m))\bmod m. } \\]

The proposed theorem interfaces include `defect_zero_iff_dvd`, `defect_shift`, `defect_complement`, `defect_qr_reconstruct`, `defect_reciprocity`, `defect_diagonal_shear`, and `rational_mirror_one_cell`.

These names are proposed interfaces; the source-inspected modules above provide the existing foundations for integration.

### **14.3 Bounded computational verification**

S03 independent arithmetic audit

October 23, 2026

Passed

# **266,436 / 266,436**

The audit covered QR signatures for \\(N=0,\ldots,400\\) and moduli \\(1,\ldots,60\\); complement borrow and residue collisions for even \\(E=6,\ldots,200\\) at eight selected moduli; CRT frames through \\(\\{2,3,5,7\\}\\) for even \\(E\le240\\); bounded higher-prime lifts, physical placements, and strict OMC owner ledgers for \\(M=3,\ldots,250\\).

S05 independent arithmetic smoke audit

October 23, 2026

Passed

# **11,015 / 11,015**

The audit covered wheels \\(6,30,210\\), new-prime quotient lifts using \\(5,7,11\\), and even targets \\(E=6,8,\ldots,300\\). It checked complete CRT counts, proper prime-self rescue, clipped blocks, and agreement of placed survivors with the physical half-window.

These are the recorded results of the project's independent bounded audits. The complete arithmetic statements in sections 1–13 have the universal mathematical domains given there.

**Project references:** [S03 Full Modular OMC and Ordered Cosets](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com) and [S05 OMC, Lighthouse, Primorial Prefix and Wave Lifts](https://drive.google.com/file/d/1_i4LXXeYTol2WoywGgH-sml7zWe6ecgx/view?utm_source=chatgpt.com).

## **15. Research integration with the modern 5UP kernel**

The mathematical connections suggest a native, additive integration path for Complementary-Defect OMC.

The receiving system can retain the project's existing quotient, remainder, PrimeEX, exponent, and physical-owner data while introducing the defect as an additional derived field.

A complete candidate cell could be represented as

\\[ \boxed{ \mathcal D(E,R,m)= \bigl( E,M,R,L,U,m, Q_m(L),d_m(L), Q_m(U),d_m(U), \text{owner},\text{species} \bigr). } \\]

Each field has a clear arithmetic responsibility:

- \\(E,M,R,L,U\\): physical complementary geometry.
- \\(m\\): modulus and prime-stage index.
- \\(Q_m(L),Q_m(U)\\): quotient/shear positions.
- \\(d_m(L),d_m(U)\\): forward zero distances and mirrored phases.
- Owner: LPF first ownership and complete active owner incidence.
- Species: native exponent-depth and Exact Species information.

The defect coordinates can then be connected to five main theorem-consumer areas.

| Consumer | Input from Complementary-Defect OMC                        | Research operation                             |
| -------- | ---------------------------------------------------------- | ---------------------------------------------- |
| Track A  | Quotient bands, zero rays, factor reciprocity              | Exact source/window geometry                   |
| Track B  | Factorial, primorial, arbitrary-anchor defect phases       | Anchor and reflected Anti-Shield analysis      |
| Track C  | First zero, LPF, cofactor and exponent depth               | Proper composite ownership                     |
| Track BC | Paired defect collisions and one-cell correction           | Exact overlap and physical capacity            |
| Track F  | Signed phase changes, placed waves, species and gap events | Physical telescope and discrepancy integration |

The proposed full integration theorem is a typed equivalence between the native QR signature and the complementary-defect signature at every modulus, followed by exact transport into the physical MUR endpoint population.

A further theorem-development objective is to express the physical first-owner counts through the defect-collision fields and use their precise placement and overlap corrections in the existing signed budget.

## **16. Final synthesis**

The Complementary-Defect OMC has three mathematically distinct but tightly connected meanings.

**1. Distance-to-zero geometry.** The coordinate

\\[ \boxed{d_m(N)=(-N)\bmod m} \\]

is the exact distance to the next modular zero, revealing quotient bands, affine rays, synchronized lighthouses, reciprocal factors, and diagonal shears.

**2. Rational-mirror discrepancy.** The one-cell quantity

\\[ \boxed{ \varepsilon\_{k,m}(N) = N- \left\lfloor\frac{kN}{m}\right\rfloor - \left\lfloor\frac{(m-k)N}{m}\right\rfloor } \\]

takes values zero or one and is determined exactly by the modular defect of \\(kN\\).

**3. Modular topology and physical incidence.** Compatible defect fibers form CRT residue systems, finite incidence complexes, and natural profinite and \\(p\\)-adic structures. Their zero states can be transported into physical complement ownership, Wave/Flicker dynamics, and exact MUR counting.

Together, these give the fundamental relationship

\\[ \boxed{ \text{Quotient–Remainder} \longleftrightarrow \text{Complementary Defect} \longleftrightarrow \text{Zero Geometry} \longleftrightarrow \text{Arithmetic Ownership}. } \\]

**The established universal arithmetic includes** forward-defect reconstruction, shift and reflection identities, quotient-band and reciprocal laws, complete CRT synchronization, prime-power depth, rational one-cell reflection, full-period counting, and their exact finite-set incidence consequences.

**The active research extensions include** a dedicated native Lean defect API, multiscale fractional-anchor averaging, topological incidence invariants, exact clipped-wave defect transport, and an all-target physical capacity inequality.

The original OMC geometry document places its main research goal at the intersection of these structures: use the precise modular void geometry and its correction terms to control physical signed discrepancy. That objective connects directly to the modern FiberSpace condition

\\[ \boxed{D(M)\<A(M),} \\]

with the associated positive physical Goldbach witness count.

The Complementary-Defect OMC thus supplies a mathematically exact geometric language for modular positions **between** factor collisions, complementing the project's owner-based description of the collisions themselves.


-----------------

# **Window-Selection Theorem and the OMC–Physical MUR Adapter**

## **Mathematical foundations, universal identities, topology, modular rules, implementation, and applications**

**5UP–MUR–Space | Research synthesis | October 29, 2026**

The Window-Selection Theorem and the OMC–Physical MUR Adapter are closely related parts of the 5UP research architecture.

The **Window-Selection Theorem** concerns how to select a finite portion of the Goldbach candidate space and certify that the selected portion contains at least one prime pair. Its mathematics includes finite-set cardinalities, modular incidence, first-owner overlap, window translation, exact boundary corrections, and weighted averaging over multiple placements.

The **OMC–Physical MUR Adapter** connects modular complement and ownership information to the actual midpoint/radius coordinates used by the MUR engine. It provides exact correspondences between modular zero conditions, proper composite obstructions, disjoint first-owner classes, overlap corrections, and the physical signed-discrepancy ledger.

Their joint objective can be expressed as

\\[ \boxed{ \text{Exact modular information} \longrightarrow \text{Physical candidate positions} \longrightarrow \text{Certified surviving windows}. } \\]

The project records establish universal finite-set and modular identities for this construction. They also identify the additional quantitative window-selection theorem sought for an all-target Goldbach conclusion.

I found three particularly important sources: the original *5UP Director Assignments*, which states the window theorem's mathematical contract; the October 17 *K07-002 UnitModular/Physical MUR Integration*, which examines the actual Lean adapter and overlap bridges; and the September 15 *Step 7 Movable Windows* plan, which records the finite testing methodology.

# **Part I — Window-selection theorem**

## **1. The physical candidate space**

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

### **Source and radius are equivalent coordinate descriptions**

Define the lower source

\\[ s=M-R. \\]

Then

\\[ \boxed{R=M-s,\qquad U=E-s.} \\]

Thus every physical radius corresponds to exactly one canonical lower-source coordinate.

This is an arithmetic bijection between the physical radius carrier \\(\mathcal R_M\\) and its lower-source carrier

\\[ \boxed{ \mathcal S_M= \\{s:3\le s\le M,\ s\text{ odd}\\}. } \\]

The bijection is the first fundamental ingredient of the OMC–MUR integration.

**Proof scope:** Universal, for every \\(M\ge3\\).

## **2. The exact window-incidence identity**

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

### **Universal proof**

For every nonnegative integer \\(m\\),

\\[ 1+\max(m-1,0) = m+\mathbf1\_{\\{m=0\\}}. \\]

Apply this identity to \\(m=m_M(R)\\), then sum over all \\(R\in S\\).

The resulting equality is exact for every finite legal window.

The project also states this as

\\[ \boxed{ G(S)>0 \iff I(S)\<K(S)+P(S). } \\]

Since every zero-incidence candidate has two prime endpoints under the complete proper-factor inventory, this is an exact physical Goldbach witness criterion.

**Status: Universal arithmetic theorem.**

This identity is explicitly the mathematical contract in the project's *5UP Director Assignments*. It applies equally to midpoint windows, extremis windows, translated windows, unions of windows, and arbitrary finite subsets of the legal physical carrier.

## **3. The conditional window-selection theorem**

Suppose we can derive an upper bound \\(U(M,S)\\) on raw incidence and a lower bound \\(L(M,S)\\) on prior-overlap credit:

\\[ \boxed{ I(S)\le U(M,S), } \\]

\\[ \boxed{ L(M,S)\le P(S). } \\]

Then the universal window identity gives

\\[ G(S) = K(S)-I(S)+P(S) \ge K(S)-U(M,S)+L(M,S). \\]

Consequently, the following implication is a theorem:

\\[ \boxed{ U(M,S)\<K(S)+L(M,S) \quad\Longrightarrow\quad G(S)\ge1. } \\]

This is the central **certified-window selection criterion**.

### **Why the bound orientation matters**

Raw incidence represents obstruction cost, so the useful bound is an upper bound.

Prior overlap represents repeated counting of the same obstructed physical position, so the useful bound is a lower bound.

The two bounds work together:

\\[ \boxed{ \text{certified surviving capacity} = \text{candidate mass} - \text{incidence ceiling} + \text{overlap floor}. } \\]

This is one of the most important mathematical design choices in the 5UP window program.

### **The universal selection objective**

Let \\(\mathcal A_M\\) be a prescribed family of admissible windows.

The desired all-target quantitative theorem takes the form

\\[ \boxed{ \forall M\ge M_0,\  \exists S\in\mathcal A_M: U(M,S)\<K(S)+L(M,S). } \\]

Combined with the certified-window criterion, it yields

\\[ \boxed{ \forall M\ge M_0,\  \exists R\in\mathcal R_M: \operatorname{Prime}(M-R) \land \operatorname{Prime}(M+R). } \\]

The recorded research status places this last, uniform quantitative selection inequality among the active theorem-development objectives. The exact window identities, conditional implication, and finite audits form its established foundation.

## **4. Sliding windows and exact boundary transport**

There are two useful descriptions of a window: a physical interval of integer coordinates and a consecutive interval of legal candidate rows.

For the physical lower-source coordinate \\(s\\), a half-open integer window is

\\[ \boxed{ W\_{a,L}(M)= \\{s\in\mathcal S_M:a\le s\<a+L\\}. } \\]

Its radius image is

\\[ \boxed{ \\{M-s:s\in W\_{a,L}(M)\\}. } \\]

A length-\\(L\\) integer interval can contain different numbers of odd candidates depending on its parity and physical clipping. Consequently, the candidate cardinal \\(K(W\_{a,L})\\) is counted from the actual legal rows.

### **4.1 Canonical row indexing**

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

This is the natural distinction between the project's **151-candidate** historical windows and a window containing 151 consecutive integers.

### **4.2 Exact sliding recurrence**

Let \\(F(j)\\) be any arithmetic statistic attached to canonical candidate row \\(j\\). Define its length-\\(\ell\\) window sum

\\[ F\_{a,\ell}=\sum\_{j=a}^{a+\ell-1}F(j). \\]

For adjacent admissible starts,

\\[ \boxed{ F\_{a+1,\ell}+F(a) = F\_{a,\ell}+F(a+\ell). } \\]

**Proof:** The two windows share their \\(\ell-1\\) interior rows. One outgoing row is exchanged for one incoming row.

Apply this to the local obstruction multiplicity \\(m_j\\), the overlap excess \\(p_j=\max(m_j-1,0)\\), and witness indicator \\(g_j=\mathbf1\_{\\{m_j=0\\}}\\):

\\[ \boxed{ I\_{a+1,\ell}+m_a = I\_{a,\ell}+m\_{a+\ell} } \\]

\\[ \boxed{ P\_{a+1,\ell}+p_a = P\_{a,\ell}+p\_{a+\ell} } \\]

\\[ \boxed{ G\_{a+1,\ell}+g_a = G\_{a,\ell}+g\_{a+\ell}. } \\]

These are exact for every admissible window, at every target size.

They give a computational advantage: once the first window has been counted, each translation requires only the outgoing and incoming row statistics.

### **4.3 Fixed target versus changing target**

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

## **5. The weighted window-coverage theorem**

This is the key result for selecting among *all* possible placements.

Fix a finite ordered carrier of \\(n\\) legal candidate rows, indexed

\\[ 0,1,\ldots,n-1. \\]

Choose a fixed window width

\\[ 1\le\ell\le n. \\]

Every permissible starting index is

\\[ a\in\\{0,1,\ldots,n-\ell\\}. \\]

There are exactly

\\[ \boxed{n-\ell+1} \\]

possible windows.

### **5.1 How many windows contain a given position?**

A row \\(j\\) belongs to the window starting at \\(a\\) exactly when

\\[ a\le j\<a+\ell. \\]

The admissible starts therefore satisfy

\\[ \max(0,j-\ell+1) \le a\le \min(j,n-\ell). \\]

The exact window-coverage multiplicity is

\\[ \boxed{ w\_\ell(j)= \min(j,n-\ell) - \max(0,j-\ell+1)+1. } \\]

For every row,

\\[ \boxed{1\le w\_\ell(j)\le\ell.} \\]

The function has a rise–plateau–fall shape (with a shortened plateau for wide windows).

### **5.2 Visual example**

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

**Proof:** Count the incidence pairs \\((j,a)\\) in two ways. Each of the \\(n-\ell+1\\) windows contains exactly \\(\ell\\) rows.

### **5.3 Weighted sum of witness counts**

Let \\(g_j\\) be the prime-pair indicator at physical row \\(j\\).

Then

\\[ G(\mathcal W\_{a,\ell}) = \sum\_{j=a}^{a+\ell-1}g_j. \\]

Summing over all permissible placements gives

\\[ \boxed{ \sum\_{a=0}^{n-\ell} G(\mathcal W\_{a,\ell}) = \sum\_{j=0}^{n-1}w\_\ell(j)g_j. } \\]

This is the exact **window-coverage identity**.

Its universal consequences include:

\\[ \boxed{ G(\mathcal S_M) \le \sum_a G(\mathcal W\_{a,\ell}) \le \ell\\,G(\mathcal S_M). } \\]

Since every row has positive coverage weight, the following equivalence also holds:

\\[ \boxed{ G(\mathcal S_M)>0 \iff \exists a:\ G(\mathcal W\_{a,\ell})>0. } \\]

This is a universal finite combinatorial theorem for any admissible \\(n,\ell\\).

The project's quantitative window-selection problem is to produce a positive lower bound on the weighted sum from independently established modular and owner information.

### **5.4 The exact integer-coordinate version in the living theorem registry**

The R011 registry uses integer starts

\\[ 2\le a\le M+1-L \\]

and half-open windows \\([a,a+L)\\).

For a retained physical lower-source position \\(x\\), the exact number of those windows containing \\(x\\) is

\\[ \boxed{ w_L(x) = \max\left( 0,\ \min(x,M+1-L) - \max(2,x+1-L) +1 \right). } \\]

For \\(x\\) in the admissible retained source domain,

\\[ 1\le w_L(x)\le L. \\]

This is the integer-grid version of the same double-counting theorem.

The project identifies a corresponding native `KernelReview H3` sliding-start coverage interface and an `H2` weighted first-owner overlap interface. The R011 record supplies the arithmetic connection from these interfaces to the physical residual owner ledger.

## **6. Matched-overlap window certificates**

The R011 research developed a refinement of the raw incidence criterion, using **disjoint pairwise owner-intersection credits**.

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

### **6.1 Weighted matching theorem**

For a fixed matching \\(\mathcal M\\), summing the local certificates over all windows gives

\\[ \boxed{ \sum_a B\_{\mathcal W_a}(\mathcal M) = \sum_x w(x) \bigl(1-k(x)+c\_{\mathcal M}(x)\bigr). } \\]

This follows by interchanging two finite sums.

If \\(\mathcal M_a^\ast\\) is chosen to maximize the certificate within each window,

\\[ \boxed{ \sum_a B\_{\mathcal W_a}(\mathcal M_a^\ast) \ge \sum_a B\_{\mathcal W_a}(\mathcal M) } \\]

for every common fixed matching \\(\mathcal M\\).

Hence an independently established positive lower bound on either side produces a selected successful window.

### **6.2 Interpretation**

This is an exact finite weighted-incidence mechanism.

The original \\(K-I+P\\) formula uses the full repeated-owner credit \\(P\\). The matched certificate uses a computable portion of that credit, selected through pairwise intersections.

The research extension is to add higher-order owner credits, signed intersection corrections, and species-sensitive matching while retaining a certified lower bound.

### **6.3 Evidence and finite testing**

The R011 research record reports:

Primary audit configurations

# **2,040**

Primary window checks

# **97,736**

Independent reconstructed windows

# **800**

Configurations with local positive gains

# **248**

The primary audit also recorded **3,593 windows** gaining a positive local certificate relative to the baseline comparison.

A particularly informative regression uses \\(E=30\\), with the project parameters \\(b=0\\), \\(c_l=c_u=0\\), \\(L=3\\), and window \\([13,15]\\). The recorded optimized matching lower bound is zero, while the window contains the actual prime pair \\(13+17=30\\). This identifies a useful research target for refined higher-order overlap credit.

**Source:** [Living Goldbach Theorem Registry R011 — Window Weights and Matching Certificates](https://drive.google.com/file/d/1rWNFwWYJhozYytyu4Nvm1X0VW-u3pT4P/view?utm_source=chatgpt.com).

# **Part II — The OMC–Physical MUR Adapter**

## **7. Why the adapter is central to the 5UP framework**

The original OMC prime-source representation begins with a selected prime \\(s\\) and studies its complement

\\[ c=E-s. \\]

The physical MUR construction begins with every legal midpoint radius \\(R\\) and studies both endpoints

\\[ M-R,\qquad M+R. \\]

The adapter connects these coordinate descriptions and their exact counting systems.

There are two complementary bridge levels:

**Prime-source OMC to physical MUR:** A prime source \\(s\le M\\) is mapped to the physical row \\(R=M-s\\); composite ownership is then examined on \\(E-s\\).

**Full UnitModular to physical MUR:** Every legal physical row is retained, and the complete paired obstruction, including either endpoint and all proper owner stages, is represented through modular coordinates.

The second is the source-reviewed `UnitModularMURAdapter.lean` developed in the project.

## **8. Exact prime-source OMC to physical-radius mapping**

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

### **8.1 Physical placement is preserved exactly**

Every prime-source OMC row has an actual physical location. Its complement is exactly the upper endpoint of the corresponding MUR radius.

A prime-source window \\([a,b]\\) maps to the reflected radius interval

\\[ \boxed{ M-b\le R\le M-a. } \\]

The map reverses the order of positions while preserving the number of retained source rows.

### **8.2 Complement owner correspondence**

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

### **8.3 Strict OMC count and physical Goldbach count**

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

**Proof scope:** Universal for every even \\(E\ge6\\), with \\(4=2+2\\) as the explicit boundary case.

This is the basic OMC-to-MUR counting adapter.

## **9. Full UnitModular paired-obstruction adapter**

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

### **9.1 The six exact physical set correspondences**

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

## **10. First-owner decomposition**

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

### **10.1 Universal least-owner theorem**

Every blocked physical radius has a unique least active proper-prime stage.

Therefore

\\[ \boxed{ \mathcal B_M = \mathop{\dot\bigcup}\_{p\in\mathcal P_M} \mathcal N_p } \\]

where \\(\mathcal P_M\\) is the active stage inventory.

Taking cardinalities,

\\[ \boxed{ |\mathcal B_M| = \sum\_{p\in\mathcal P_M}|\mathcal N_p|. } \\]

**Proof:** For each blocked radius, choose the least active proper divisor stage. The row belongs to that stage's before-set and its proper-hit set. Distinct least stages give disjoint ownership sets.

The K07-002 source uses Lean's `Nat.find` well-ordering construction to carry out this argument and proves pairwise disjointness of the `modularNewHitsOdd` sets.

**Scope:** Universal finite-set theorem, for every physical target and active stage list satisfying the project's stated definitions.

### **10.2 Exact survivor recurrence**

For successive active stages \\(p\\) and \\(p'\\),

\\[ \boxed{ \mathcal B\_{p'}= \mathcal B_p\setminus\mathcal H_p. } \\]

Hence

\\[ \boxed{ |\mathcal B\_{p'}| = |\mathcal B_p|-|\mathcal N_p|. } \\]

This is the physical first-owner accounting recurrence.

The stage transition subtracts each newly obstructed physical radius exactly once.

## **11. Raw hits, proper hits, prior overlap, and endpoint corrections**

The raw modular-hit set is

\\[ \boxed{ \mathcal R_p^{\mathrm{raw}} = \\{R\in\mathcal R_M: p\mid(M-R)\ \lor\ p\mid(M+R)\\}. } \\]

Define the endpoint-correction set

\\[ \boxed{ \mathcal C_p= \mathcal R_p^{\mathrm{raw}}\setminus\mathcal H_p. } \\]

This retains raw zero states associated with a prime endpoint equal to the stage modulus, when the stage has no proper obstruction on either endpoint.

For active \\(p\\), the local partition is

\\[ \boxed{ \mathcal R_p^{\mathrm{raw}} = \mathcal N_p\ \dot\cup\ \mathcal O_p\ \dot\cup\ \mathcal C_p. } \\]

Taking cardinalities,

\\[ \boxed{ |\mathcal R_p^{\mathrm{raw}}| = |\mathcal N_p| + |\mathcal O_p| + |\mathcal C_p|. } \\]

This is the exact **three-part modular-to-physical incidence ledger**.

Summing over the active stage inventory gives

\\[ \boxed{ \sum_p|\mathcal R_p^{\mathrm{raw}}| = |\mathcal B_M| + \sum_p|\mathcal O_p| + \sum_p|\mathcal C_p|. } \\]

The three terms on the right are respectively unique blocked positions, repeated proper incidence, and terminal-endpoint corrections.

### **11.1 Same-endpoint versus cross-endpoint prior overlap**

The K07-002 review also examines the V8.2 owner-overlap bridge.

Every prior hit is assigned to one of two canonical classes.

A **same-endpoint prior hit** occurs when the current modulus \\(p\\) is a proper divisor of an endpoint already first-owned by an earlier prime \\(q\<p\\).

A **cross-endpoint prior hit** occurs when the current modulus is the first owner of its selected endpoint, while an earlier prime already owns the opposite endpoint.

The source's canonical endpoint and tie-breaking functions determine this classification exactly.

The two sets form a disjoint partition:

\\[ \boxed{ \mathcal O_p= \mathcal O_p^{\rm same} \ \dot\cup\ \mathcal O_p^{\rm cross}. } \\]

Consequently,

\\[ \boxed{ |\mathcal R_p^{\mathrm{raw}}| = |\mathcal N_p| + |\mathcal O_p^{\rm same}| + |\mathcal O_p^{\rm cross}| + |\mathcal C_p|. } \\]

Globally,

\\[ \boxed{ T\_{\rm raw} = |\mathcal B_M| + T\_{\rm same} + T\_{\rm cross} + T\_{\rm endpoint}. } \\]

This is the **four-part exact OMC–Physical MUR ledger**.

It provides a direct link from prime-factor geometry to the distinct kinds of repeated incidence the MUR engine needs for exact physical counting.

### **11.2 The prime-square rule**

Suppose \\(N\\) is composite and \\(p=\operatorname{lpf}(N)\\).

Then

\\[ \boxed{p^2\le N.} \\]

For later proper prime divisors, the condition is

\\[ \boxed{p\mid N,\qquad p\<N.} \\]

This distinction is central to the adapter.

The first-owner square threshold identifies the canonical least factor. The proper-divisor predicate also records later prime factors that generate same-endpoint overlap.

For example, \\(15=3\cdot5\\) is first-owned by 3, while stage 5 records a later proper hit on the same endpoint.

The two concepts are represented by separate exact sets.

## **12. Worked example:&#x20;**\\(E=34\\)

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

## **13. Worked example:&#x20;**\\(E=60\\)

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

**Source:** [K07-002 — UnitModular / Physical MUR Integration and Prior Overlap, October 17](https://drive.google.com/file/d/1W_ivLQg1goMro_-mYOvGxOe7Yzzhznae/view?utm_source=chatgpt.com).

## **14. The signed-discrepancy integration theorem**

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

**Scope:** Universally quantified Lean source theorems for all applicable \\(M\\), with the Goldbach statements carrying \\(M\ge3\\). The October 17 review inspected the supplied proof bodies and imported interfaces in the V70 kernel snapshot.

This makes the adapter particularly useful: a window-selected physical carrier can be analyzed through native modular arithmetic and then related to the already-defined physical mass and discrepancy, with carrier identity and stage ownership preserved.

# **Part III — Modular rules that connect window selection to OMC**

## **15. CRT window placement and prime-wave rules**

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

### **15.1 Exact placement in a physical window**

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

This is a **universal physical-window CRT bound**.

The starting phase determines the exact remainder contribution \\(e\\).

### **15.2 Higher-prime window movement**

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

### **15.3 The exact source/complement borrow rule**

For modulus \\(d\\), write

\\[ E=dQ+s,\qquad L=dA+r, \qquad 0\le s,r\<d. \\]

The modular signature of the physical complement \\(U=E-L\\) is

\\[ \boxed{ (Q_d(U),r_d(U)) = \begin{cases} (Q-A,s-r),&r\le s,\\\ (Q-A-1,s+d-r),&r>s. \end{cases} } \\]

This is the established QR complement-borrow identity.

Converting its remainder into the complementary-defect coordinate gives the corresponding OMC distance-to-zero representation.

It provides exact quotient and phase transport when a window shifts across a quotient boundary.

## **16. Prefix, tail, and first-owner window decomposition**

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

### **16.1 Higher-order overlap identities**

For a physical row with \\(k\ge1\\) distinct proper owner incidences,

\\[ k-1 = \binom{k}{2} - \binom{k}{3} + \binom{k}{4} -\cdots+ (-1)^k\binom{k}{k}. \\]

Therefore its full overlap credit can be written as a signed sum of higher-order collision multiplicities.

Summing over a window gives

\\[ \boxed{ P(S)= \sum\_{j\ge2}(-1)^j \sum\_{R\in S}\binom{m_M(R)}j. } \\]

The sum terminates at the largest active multiplicity.

This is the exact algebra behind inclusion–exclusion, Bonferroni correction, and the higher-order owner intersections considered in the project's later window research.

A window selector can use independently bounded portions of these sums to create increasingly sharp overlap floors.

### **16.2 Second-moment physical reserve**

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

**Source:** [R16A — Physical Short-Window Overlap Budget, October 24](https://docs.google.com/document/d/1ddjPv-c3iToxaklQHMZzxNIxnMMlPO73eKuCjs5NvZg/edit?utm_source=chatgpt.com).

# **Part IV — Topological interpretations**

## **17. Sliding-window topology**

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

### **17.1 Window intersection complex**

The windows also define a nerve: a collection of windows forms a simplex when they share at least one physical row.

For consecutive intervals on a line, pairwise intersection implies a common intersection for any finite family.

This is the interval Helly property.

It provides a geometric way to organize overlapping windows and their shared candidate coordinates.

**Universal mathematics:** The finite interval intersection and coverage theorems are established combinatorial facts.

**Proposed application:** Use the nerve and its incidence matrices to organize window coverage, reuse local owner calculations, and identify minimal collections of windows covering the full physical carrier.

## **18. The physical obstruction filtration**

As active prime stages increase, the surviving physical carrier forms a nested sequence:

\\[ \boxed{ \mathcal S\_{p_1} \supseteq \mathcal S\_{p_2} \supseteq \cdots \supseteq \mathcal G_M. } \\]

The newly removed physical rows at stage \\(p\\) are exactly \\(\mathcal N_p\\).

This gives an arithmetic filtration of the finite physical space.

Its cardinality changes are

\\[ \boxed{ |\mathcal S\_{p'}| = |\mathcal S_p|-|\mathcal N_p|. } \\]

Each stage can be decorated with additional data: source-side or complement-side ownership, LPF/GPF, valuation depth, Exact Species, and modulus phase.

This is a natural topological interpretation of the first-owner MUR construction.

**Proposed application:** Study connected runs of survivors as prime stages activate, measure the splitting of candidate components, and relate changing component geometry to Lighthouse/Flicker transitions.

## **19. CRT phase space and topological windows**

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

A useful future representation is therefore a **physical interval bundle over a modular phase space**, with the owner/species ledger attached to each physical fiber.

It offers a coherent setting for connecting the project's Full Modular Signature, OMC defect geometry, MUR, and FiberSpace stage filtration.

# **Part V — Finite research results and theorem status**

## **20. Historical movable-window experiments**

The September 15 Step 7 plan records the following initial finite cohort.

Selected targets

# **630**

Score-selected successes

# **412**

Successful alternative missed by score

# **136**

The remaining **82 targets** had all five originally tested windows empty.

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

**Source:** [Step 7 — Residual Obstructions and Movable Windows, September 15](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view?utm_source=chatgpt.com).

## **21. Universal theorem, finite-audit, and implementation register**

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

The K07-002 review inspected **three complete Lean files, 658 source lines, 49 declarations, including 36 theorem declarations and 13 definitions**. It recorded the supplied proof bodies and native source interfaces, with source integrity checked.

The current living theorem registry, R027, retains the historical R011 window-selection objective while adding later universal signed arithmetic and bounded certificate refinements. Its October 29 record reports 761 theorem entries and 160 source records. The window theorem's quantitative all-target selection remains an explicitly registered development target.

**Reference:** [Living Goldbach Theorem Registry R027 — October 29, 2026](https://drive.google.com/file/d/1Kz_AooH3ir-r1D8E1YeqjQFrMYOa8Vtu/view?utm_source=chatgpt.com).

## **22. The synthesis for the 5UP proof architecture**

The two constructions fit together through an exact sequence:

**Full modular and OMC data**

QR, complementary defect, prime exponent, LPF/GPF, CRT phase

**Exact OMC–MUR physical adapter**

Source \\(s\\) ↔ radius \\(R\\), proper endpoint strikes, first-owner classes

**Finite physical window**

Legal candidate rows, raw incidence, overlap, endpoint correction

**Certified window-selection inequality**

\\(K(S)-U(M,S)+L(M,S)>0\\)

**A positive physical Goldbach witness count**

\\(G(S)\ge1\\)

The **arithmetically established universal foundation** consists of the physical coordinate bijections, exact owner partitions, full signed incidence conservation, all finite window sliding and coverage identities, CRT/quotient-phase rules, and the certified positive-window implications.

The **central quantitative research goal** is to construct, for every midpoint above a finite base, an admissible window and an independently justified lower bound on its surviving capacity. One possible formulation is

\\[ \boxed{ \forall M\ge M_0,\ \exists S\in\mathcal A_M: K(S)-U(M,S)+L(M,S)\ge1. } \\]

A second formulation uses weighted window averaging:

\\[ \boxed{ \sum\_{S\in\mathcal A_M}B(S)\ge1. } \\]

Either statement, supplied with a valid independently established certificate \\(B(S)\le G(S)\\), connects directly through the existing Window-Selection Theorem and OMC–Physical MUR Adapter to a positive Goldbach count.

This is the mathematical division of responsibility: **OMC provides exact modular and factor-owner information; the physical MUR adapter preserves its placement and incidence; window selection converts a rigorous local capacity margin into an actual prime-pair witness.**

------------------

# **Window-Selection Theorem and OMC–Physical MUR Adapters**

### **Complete mathematical reference — 5UP–MUR–Space**

The project's Window-Selection Theorem and OMC–Physical MUR adapters connect three mathematical structures:

1. **OMC:** Modular complement signatures, exact composite ownership, first-owner classifications, and prime-source relationships.
2. **Physical MUR:** Actual integer positions, midpoint/radius coordinates, proper endpoint obstructions, disjoint ownership, and signed mass accounting.
3. **Window selection:** Exact finite intervals or candidate subsets, their modular obstruction counts, overlap credits, and sufficient conditions for finding a prime pair.

The central mathematical relationship is

\\[ \boxed{ \text{Goldbach witnesses in a window} = \text{physical candidate count} - \text{raw proper obstruction incidence} + \text{prior-overlap credit}. } \\]

This is an exact identity for every legal finite window, at arbitrarily large integer targets.

The accompanying window-selection criterion states that **an independently certified positive value of this lower bound guarantees at least one Goldbach pair in the selected window**.

The OMC–Physical MUR adapters provide the arithmetic mappings needed to express the same physical population through native modular, first-owner, and signed-discrepancy coordinates.

I reviewed the project's original Window-Selection research assignment, the K07-002 Lean source review, the R011 theorem registry, the Step 7 movable-window methodology, the R16A short-window budget, and the latest retrieved R027 living theorem registry.

## **1. Three distinct theorem layers**

| Layer                    | Main mathematical object                                                        | Established scope                                       |
| ------------------------ | ------------------------------------------------------------------------------- | ------------------------------------------------------- |
| Window arithmetic        | \\(K+P=I+G\\), sliding recurrence, coverage weights                             | Universal finite-set theorems                           |
| OMC–Physical MUR adapter | Source/radius correspondence and native owner partitions                        | Universal identities and inspected Lean source theorems |
| Uniform window selection | A positive independently bounded window for each sufficiently large even target | Active quantitative theorem-development objective       |

These layers fit together while preserving the difference between a mathematical identity, a conditional existence theorem, and an independent quantitative estimate.

# **Part I. The physical Goldbach space**

## **2. Midpoint and radius coordinates**

Let

\\[ E=2M,\qquad M\ge3. \\]

For every permitted radius \\(R\\), define the complementary endpoints

\\[ \boxed{ L_R=M-R,\qquad U_R=M+R. } \\]

They satisfy

\\[ \boxed{L_R+U_R=2M.} \\]

The native odd-endpoint physical carrier is

\\[ \boxed{ \mathcal U_M = \\{R\in\mathbb N: R\le M-3,\ R\bmod2\ne M\bmod2\\}. } \\]

Its cardinality is

\\[ \boxed{ |\mathcal U_M| = \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

Each radius corresponds to one lower odd candidate \\(L_R\\) between 3 and \\(M\\).

The corresponding lower-source set is

\\[ \mathcal S_M = \\{s:3\le s\le M,\ s\text{ odd}\\}. \\]

The mapping

\\[ \boxed{ s=M-R,\qquad R=M-s } \\]

is an exact bijection between these two carriers.

For a Goldbach witness, both endpoints are prime:

\\[ \operatorname{Prime}(L_R) \land \operatorname{Prime}(U_R). \\]

The number of unordered odd-prime Goldbach pairs is therefore

\\[ \boxed{ G(M)= \\#\\{R\in\mathcal U_M: \operatorname{Prime}(M-R) \land \operatorname{Prime}(M+R)\\}. } \\]

The diagonal case \\(R=0\\) represents \\(M+M\\), contributing a witness when \\(M\\) is prime.

The target \\(E=4\\) is represented separately by \\(2+2\\).

**Universal theorem:** For every \\(M\ge3\\), the physical radius witness set is in bijection with the canonical unordered odd-prime Goldbach representations of \\(2M\\).

# **Part II. The Window-Selection Theorem**

## **3. Exact physical incidence counting**

Choose any finite window or candidate subset

\\[ S\subseteq\mathcal U_M. \\]

For each \\(R\in S\\), let \\(m_M(R)\\) be the number of distinct active proper-prime obstruction stages striking either endpoint.

At a prime stage \\(p\\), the proper paired obstruction condition is

\\[ \boxed{ \begin{aligned} \operatorname{Proper}(M,p,R) \iff{}& \bigl(p\mid(M-R)\land p\<M-R\bigr)\\\ &\lor \bigl(p\mid(M+R)\land p\<M+R\bigr). \end{aligned} } \\]

A prime that properly divides both endpoints contributes one stage label to the paired obstruction count.

With a complete certification inventory of odd primes through \\(\lfloor\sqrt{2M}\rfloor\\), the condition

\\[ m_M(R)=0 \\]

is equivalent to both endpoints being prime.

Define the four exact window statistics:

\\[ \boxed{K(S)=|S|} \\]

\\[ \boxed{I(S)=\sum\_{R\in S}m_M(R)} \\]

\\[ \boxed{ P(S)=\sum\_{R\in S}\max(m_M(R)-1,0) } \\]

\\[ \boxed{ G(S)=\\#\\{R\in S:m_M(R)=0\\}. } \\]

Here:

- \\(K\\) is the number of actual eligible physical positions.
- \\(I\\) is total raw proper-stage incidence.
- \\(P\\) is repeated-incidence or prior-owner credit.
- \\(G\\) is the actual surviving prime-pair count.

## **4. Universal window identity**

The fundamental 5UP Window Identity

\\[ \boxed{K(S)+P(S)=I(S)+G(S)} \\]

\\[ \boxed{G(S)=K(S)-I(S)+P(S)} \\]

### **Proof**

For each candidate, write \\(k=m_M(R)\\). The following integer identity holds for every \\(k\ge0\\):

\\[ \boxed{ 1+\max(k-1,0) = k+\mathbf1\_{\\{k=0\\}}. } \\]

For \\(k=0\\), both sides equal 1.

For \\(k\ge1\\), both sides equal \\(k\\).

Summing over the selected window gives

\\[ \sum\_{R\in S}1+ \sum\_{R\in S}\max(m_M(R)-1,0) = \sum\_{R\in S}m_M(R) + \sum\_{R\in S}\mathbf1\_{\\{m_M(R)=0\\}}. \\]

Thus

\\[ K(S)+P(S)=I(S)+G(S). \\]

**Proof scope:** Every finite legal candidate subset, for every \\(M\ge3\\), regardless of the size or geometric placement of the window.

### **Immediate existence equivalence**

Because \\(G(S)\\) is a nonnegative integer,

\\[ \boxed{ G(S)>0 \iff I(S)\<K(S)+P(S). } \\]

This is the exact mathematical basis of the window-selection program.

## **5. The certified window-selection criterion**

Suppose a research method provides independently established bounds

\\[ I(S)\le U(M,S) \\]

and

\\[ L(M,S)\le P(S). \\]

The window identity gives

\\[ G(S) \ge K(S)-U(M,S)+L(M,S). \\]

Consequently,

\\[ \boxed{ U(M,S)\<K(S)+L(M,S) \ \Longrightarrow\ G(S)\ge1. } \\]

This is a universal conditional theorem.

The orientations are important: the useful estimate for raw obstruction incidence is an **upper bound**, while the useful estimate for overlap credit is a **lower bound**.

The two can be combined into a certified survival margin

\\[ \boxed{ \mathcal C(M,S) = K(S)-U(M,S)+L(M,S). } \\]

Whenever

\\[ \boxed{\mathcal C(M,S)\ge1,} \\]

the selected physical window contains a prime pair.

## **6. The quantified all-target window theorem**

Let \\(\mathcal A_M\\) be a predetermined family of allowable windows.

The all-target mathematical objective is

\\[ \boxed{ \forall M\ge M_0,\  \exists S\in\mathcal A_M: \mathcal C(M,S)\ge1. } \\]

Combining this with the previous theorem yields

\\[ \boxed{ \forall M\ge M_0,\quad G(M)\ge1. } \\]

A finite verification of the remaining targets below \\(2M_0\\), together with \\(4=2+2\\), gives the corresponding full-domain conclusion.

The retrieved R011 and R027 theorem registers retain this uniform positive-margin statement as an **active independent quantitative objective**. Its mathematical inputs are the established window identities, CRT placement formulas, and owner/overlap bounds.

## **7. Window translation and exact boundary rules**

There are two useful window coordinates: physical lower-source integers and indices of consecutive admissible odd candidates.

Let

\\[ n=\left\lfloor\frac{M-1}{2}\right\rfloor. \\]

The canonical lower-source enumeration is

\\[ s_j=3+2j,\qquad 0\le j\<n. \\]

The corresponding radius is

\\[ R_j=M-3-2j. \\]

A window containing \\(\ell\\) consecutive canonical candidates is

\\[ \boxed{ W\_{a,\ell}=\\{s_a,\ldots,s\_{a+\ell-1}\\}, \qquad0\le a\le n-\ell. } \\]

Its candidate cardinality is exactly \\(\ell\\).

### **Universal sliding-window recurrence**

Let \\(f(j)\\) be any statistic attached to physical candidate \\(j\\). Then

\\[ \boxed{ \sum\_{j=a+1}^{a+\ell}f(j)+f(a) = \sum\_{j=a}^{a+\ell-1}f(j)+f(a+\ell). } \\]

Apply this to the obstruction multiplicity \\(m_j\\), overlap credit \\(p_j=\max(m_j-1,0)\\), and witness indicator \\(g_j=\mathbf1\_{\\{m_j=0\\}}\\):

\\[ \boxed{I\_{a+1,\ell}+m_a=I\_{a,\ell}+m\_{a+\ell}} \\]

\\[ \boxed{P\_{a+1,\ell}+p_a=P\_{a,\ell}+p\_{a+\ell}} \\]

\\[ \boxed{G\_{a+1,\ell}+g_a=G\_{a,\ell}+g\_{a+\ell}.} \\]

**Proof scope:** Every legal window translation, at any integer scale.

These are exact boundary-exchange laws. They allow a completed physical incidence ledger to be shifted efficiently from one window placement to the next.

The source-intact Track A modules include `LPFSlidingCorrectionReindex`, `LPFSlidingCoverageCancellation`, `LPFSlidingCoverageCreditLedger`, `LPFSlidingSignedReindex`, and `LPFSlidingWindow`.

The October 15 B32/B34 source reviews examined these implementations, including their native theorems on window reindexing, corrected overlap mass, signed budgets, and conditional witness extraction.

## **8. The exact window-coverage theorem**

An especially useful identity concerns the number of windows containing each candidate.

For an ordered carrier of \\(n\\) positions and fixed width \\(\ell\\), there are

\\[ \boxed{n-\ell+1} \\]

admissible starts.

A position \\(j\\) belongs to the window beginning at \\(a\\) precisely when

\\[ a\le j\<a+\ell. \\]

The number of starts whose windows contain position \\(j\\) is therefore

\\[ \boxed{ w\_\ell(j) = \min(j,n-\ell) - \max(0,j-\ell+1)+1. } \\]

For \\(0\le j\<n\\),

\\[ \boxed{1\le w\_\ell(j)\le\ell.} \\]

Consider seven candidates and windows of three candidates each.

Five movable windows across seven positions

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

Each candidate is covered by between one and three windows. The weights sum to 15, equal to five windows times three positions per window.

Summing all coverage multiplicities,

\\[ \boxed{ \sum\_{j=0}^{n-1}w\_\ell(j) = \ell(n-\ell+1). } \\]

For an arbitrary statistic \\(f(j)\\), finite sum interchange gives

\\[ \boxed{ \sum\_{a=0}^{n-\ell} \sum\_{j=a}^{a+\ell-1}f(j) = \sum\_{j=0}^{n-1}w\_\ell(j)f(j). } \\]

Apply this to the Goldbach witness indicator:

\\[ \boxed{ \sum_a G(W\_{a,\ell}) = \sum_j w\_\ell(j)\mathbf1\_{\\{m_j=0\\}}. } \\]

Because every candidate has positive coverage weight, the following universal equivalence holds:

\\[ \boxed{ G(\mathcal U_M)>0 \iff \exists a:\ G(W\_{a,\ell})>0 } \\]

for every legal width \\(1\le\ell\le n\\).

This is the **exact window-selection covering theorem**.

The project's quantitative work aims to establish positivity of a window certificate using arithmetic information about the candidate population, rather than selecting windows by a precomputed witness.

### **8.1 Physical integer-interval version**

The R011 research uses integer-coordinate windows

\\[ [a,a+L),\qquad 2\le a\le M+1-L. \\]

For a retained source position \\(x\\), its exact start multiplicity is

\\[ \boxed{ w_L(x)= \max\left( 0,\ \min(x,M+1-L) - \max(2,x+1-L)+1 \right). } \\]

This version is useful when actual integer residues, interval clipping, and CRT start phases are central.

The ordered-candidate version is useful when a fixed window must contain an exact number of admissible odd source positions.

Both are universal finite interval theorems. The R011 handoff identifies the native `slidingStartCoverageMultiplicity_eq` route as the implementation bridge.

## **9. Matchings, overlap credit, and stronger window certificates**

The R011 research also developed a more selective certificate using a disjoint matching of owner labels.

For a retained physical candidate \\(x\\), let

\\[ k(x)=\\#\\{i:x\in A_i\\} \\]

be the number of later proper owner labels that strike it.

Choose a matching \\(\mathcal M\\) of owner-label pairs. Each owner label is used in at most one matching pair.

Define

\\[ c\_{\mathcal M}(x) = \\#\\{(i,j)\in\mathcal M:x\in A_i\cap A_j\\}. \\]

The matched-overlap certificate on a window \\(W\\) is

\\[ \boxed{ B_W(\mathcal M) = |W| - \sum_i|A_i\cap W| + \sum\_{(i,j)\in\mathcal M} |A_i\cap A_j\cap W|. } \\]

The source-derived exact deficit identity is

\\[ \boxed{ G(W)-B_W(\mathcal M) = \sum\_{\substack{x\in W\\\k(x)\ge1}} \bigl(k(x)-1-c\_{\mathcal M}(x)\bigr). } \\]

For a valid matching,

\\[ 2c\_{\mathcal M}(x)\le k(x). \\]

For \\(k(x)\ge1\\), this gives

\\[ c\_{\mathcal M}(x)\le k(x)-1. \\]

Thus

\\[ \boxed{B_W(\mathcal M)\le G(W).} \\]

A positive matched certificate is therefore sufficient:

\\[ \boxed{ B_W(\mathcal M)\ge1 \implies G(W)\ge1. } \\]

The exact weighted sum for a fixed matching is

\\[ \boxed{ \sum_a B\_{W_a}(\mathcal M) = \sum_xw_L(x) \bigl(1-k(x)+c\_{\mathcal M}(x)\bigr). } \\]

If each window receives its own maximizing matching \\(\mathcal M_a^\ast\\), then

\\[ \boxed{ \sum_aB\_{W_a}(\mathcal M_a^\ast) \ge \sum_aB\_{W_a}(\mathcal M) } \\]

for every common fixed matching.

This connects **window selection, graph matching, owner overlap, and finite weighted covering** in one arithmetic framework.

The R011 records classify these identities as universal finite-set mathematics. They also retain a staged native Lean adapter development path for the specific residual-carrier matching interface.

# **Part III. The two OMC–Physical MUR adapters**

## **10. Adapter A — Prime-source OMC to physical MUR**

The original Omega-Modular-Complement construction fixes one endpoint as prime and studies its complement.

For \\(E=2M\\), define the strict lower prime-source set

\\[ \boxed{ P_E^{<} = \\{s:3\le s\<M,\ \operatorname{Prime}(s)\\}. } \\]

Its complement map is

\\[ \boxed{c_E(s)=E-s.} \\]

Now define the corresponding physical radius

\\[ \boxed{\Psi_E(s)=M-s.} \\]

Then

\\[ M-\Psi_E(s)=s \\]

and

\\[ M+\Psi_E(s)=E-s. \\]

Therefore

\\[ \boxed{ (s,E-s) = (M-\Psi_E(s),M+\Psi_E(s)). } \\]

This is an exact injective coordinate transformation onto the physical rows whose lower endpoint is prime.

### **10.1 Complement owner transport**

The original OMC proper-owner condition is

\\[ q\mid(E-s),\qquad q\<E-s. \\]

Under the physical mapping,

\\[ \boxed{ q\mid(E-s) \iff q\mid(M+\Psi_E(s)). } \\]

Thus the OMC composite-complement owner is exactly the corresponding physical **upper-endpoint owner**.

If the complement is composite, its first-owner label is

\\[ \boxed{ q=\operatorname{lpf}(E-s). } \\]

It obeys

\\[ q^2\le E-s. \\]

The first-owner information transfers to the physical radius together with the exact cofactor

\\[ \boxed{z=\frac{E-s}{q}.} \\]

This is a universal arithmetic correspondence.

### **10.2 Equality of source and physical witness counts**

Let

\\[ K(E)=|P_E^{<}|, \\]

and let

\\[ U(E)= \\#\\{s\in P_E^{<}:E-s\text{ composite}\\}. \\]

Define the diagonal contribution

\\[ D(E)=\mathbf1\_{\\{\operatorname{Prime}(M)\\}}. \\]

The number of canonical unordered Goldbach representations satisfies

\\[ \boxed{ G(E)=D(E)+K(E)-U(E). } \\]

By the physical radius bijection,

\\[ \boxed{ G(E) = \\#\\{R\in\mathcal U_M: \operatorname{Prime}(M-R) \land \operatorname{Prime}(M+R)\\}. } \\]

Thus

\\[ \boxed{ D(E)+K(E)-U(E) = |\mathcal U_M|-|\mathcal B_M|. } \\]

This is the exact prime-source OMC / physical MUR count adapter.

**Scope:** Every even \\(E\ge6\\), with the diagonal included as a separate explicit term.

### **10.3 The distinction between carrier types**

The project uses several mathematically different populations.

| Carrier                 | What is retained                                                           |
| ----------------------- | -------------------------------------------------------------------------- |
| Strict prime-source OMC | Lower endpoint already certified prime                                     |
| Full physical MUR       | All parity-valid lower/upper endpoint pairs                                |
| Raw paired CRT carrier  | Integer positions surviving selected modular residues                      |
| Proper screened carrier | Actual positions with prime-self corrections and proper-stage rules        |
| HPC carrier             | Indexed physical rows, endpoint policies, and clipped progression segments |

These populations can be related by exact inclusions, restrictions, maps, and counting identities.

This distinction matters when transferring a density or owner budget: its cardinality must remain attached to the population on which it was derived.

## **11. Adapter B — Full UnitModular to physical MUR**

The October 17 K07-002 checkpoint examined three native source files:

`UnitModularMURAdapter.lean`, `UnitModularFiberSpaceIntegration.lean`, and `UnitModularV82OwnerOverlapBridge.lean`.

The report records 49 declarations across 658 source lines, comprising 36 theorem declarations and 13 definitions. Their source proof bodies were inspected, and their imported theorem interfaces were identified.

The central active stage identity is

\\[ \boxed{ \operatorname{modularOddStages}(M) = \operatorname{oddPrimeGenerators}(M). } \\]

The source constructs the modular stage inventory through the existing factorial first-owner generator mechanism.

At a prime stage \\(p\\), define the raw paired hit set

\\[ \boxed{ \mathcal R_p= \\{R\in\mathcal U_M: p\mid(M-R)\lor p\mid(M+R)\\}. } \\]

Define its proper-hit subset

\\[ \boxed{ H_p= \\{R\in\mathcal U_M: \operatorname{Proper}(M,p,R)\\}. } \\]

The before-stage survivor set is

\\[ \boxed{ B_p= \left\\{ R\in\mathcal U_M: \text{every earlier active stage leaves }R\text{ available} \right\\}. } \\]

Partition the proper hits into

\\[ \boxed{N_p=B_p\cap H_p} \\]

and

\\[ \boxed{O_p=H_p\setminus B_p.} \\]

The endpoint-correction set is

\\[ \boxed{C_p=\mathcal R_p\setminus H_p.} \\]

The exact local partition is

\\[ \boxed{ \mathcal R_p=N_p\ \dot\cup\ O_p\ \dot\cup\ C_p. } \\]

Therefore

\\[ \boxed{ |\mathcal R_p| = |N_p|+|O_p|+|C_p|. } \\]

The source proves equality of these modular sets with the corresponding existing physical MUR interfaces.

### **11.1 Exact native set equalities**

| Native modular construction    | Physical MUR counterpart     |
| ------------------------------ | ---------------------------- |
| `modularBeforeOdd`             | `survivorsBeforeOdd`         |
| `modularRawHitsOdd`            | `stageRawHitsOdd`            |
| `modularStrictHitsOdd`         | `stageStrictHitsOdd`         |
| `modularNewHitsOdd`            | `stageNewHitsOdd`            |
| `modularPriorHitsOdd`          | `stagePriorHitsOdd`          |
| `modularEndpointCorrectionOdd` | `stageEndpointCorrectionOdd` |

The before-stage and raw-hit correspondences are stated for every modulus input.

The strict/new/prior/endpoint correspondences carry membership in the active stage inventory.

The new-hit cardinality theorem gives

\\[ \boxed{ |N_p| = \operatorname{physicalNewHitsOdd}(M,p). } \\]

The before-stage equality gives

\\[ \boxed{ |B_p| = \operatorname{physicalSBeforeOdd}(M,p). } \\]

These are source-inspected universally quantified Lean theorem statements.

## **12. The least-owner partition theorem**

Let \\(\mathcal B_M\\) be the full blocked physical-radius population.

The native adapter proves

\\[ \boxed{ \mathcal B_M = \mathop{\dot\bigcup}\_{p\in\mathcal P_M}N_p, } \\]

where \\(\mathcal P_M\\) is the active prime-stage inventory.

The proof uses the least active proper-prime obstruction stage of each blocked radius.

Distinct first-owner stages are disjoint. Consequently,

\\[ \boxed{ |\mathcal B_M| = \sum\_{p\in\mathcal P_M}|N_p|. } \\]

The before-stage survivor recurrence is

\\[ \boxed{ |B\_{\operatorname{next}(p)}| = |B_p|-|N_p|. } \\]

This is the native physical counterpart of the OMC least-prime-factor ownership principle.

The theorem operates on complete physical radius rows, including both endpoints.

## **13. The four-part overlap ledger**

The adapter further partitions prior proper hits into two canonical classes.

A **same-endpoint prior hit** arises when the current prime \\(p\\) divides an endpoint previously first-owned by a smaller prime.

A **cross-endpoint prior hit** arises when the current prime owns its canonical endpoint and an earlier prime owns the opposite endpoint.

The native source defines these through `canonicalObstructionEndpoint`, `oppositeObstructionEndpoint`, and `Nat.minFac`.

Write

\\[ O_p=O_p^{\mathrm{same}} \ \dot\cup\ O_p^{\mathrm{cross}}. \\]

Then

\\[ \boxed{ |\mathcal R_p| = |N_p| + |O_p^{\mathrm{same}}| + |O_p^{\mathrm{cross}}| + |C_p|. } \\]

Summing over all active stages,

\\[ \boxed{ T\_{\mathrm{raw}} = |\mathcal B_M| + T\_{\mathrm{same}} + T\_{\mathrm{cross}} + T\_{\mathrm{endpoint}}. } \\]

This is the exact **raw-incidence conservation theorem**.

It explicitly separates four arithmetic mechanisms: newly blocked radius, repeated strike on the same endpoint, cross-endpoint prior collision, and terminal-prime boundary correction.

### **Connection to the Window Identity**

Since

\\[ G(M)+|\mathcal B_M|=|\mathcal U_M|, \\]

we obtain

\\[ \boxed{ G(M)+T\_{\mathrm{raw}} = |\mathcal U_M| + T\_{\mathrm{same}} + T\_{\mathrm{cross}} + T\_{\mathrm{endpoint}}. } \\]

This is the full-target version of the window identity, with the separate modular endpoint correction retained.

It holds for all applicable physical targets.

# **Part IV. HPC, zero-fiber, and physical row adapters**

## **14. Adapter C — OMC to MUR-HPC indexed rows**

The project also contains an HPC-oriented bridge, reviewed in the October 17 K07-001 checkpoint.

This is a third important perspective on the OMC–MUR integration.

It introduces an explicit row index \\(j\\), allowing physical candidate positions to be counted by modular progressions.

Let

\\[ n=\left\lfloor\frac{M-1}{2}\right\rfloor \\]

and

\\[ f=(M+1)\bmod2. \\]

The native radius enumeration is

\\[ \boxed{ R_j=f+2j,\qquad0\le j\<n. } \\]

Thus

\\[ L_j=M-f-2j, \\]

\\[ U_j=M+f+2j. \\]

The HPC row index \\(j\\), physical radius \\(R_j\\), and lower-source coordinate \\(L_j\\) are linked by exact arithmetic.

### **14.1 Row-order reflection**

The increasing lower-source index \\(t\\), defined by

\\[ L=3+2t, \\]

is related to the native increasing-radius index \\(j\\) by

\\[ \boxed{t=n-1-j.} \\]

Consequently, a half-open row window

\\[ j\in[a,a+\ell) \\]

maps exactly to the reversed lower-source row window

\\[ \boxed{ t\in[n-a-\ell,n-a). } \\]

The interval reflection preserves cardinality, window inclusion, intersection sizes, and all pointwise arithmetic information attached to the same physical pair.

This is a universal coordinate theorem.

### **14.2 Exact row-residue obstruction formulas**

Let \\(p\\) be an odd prime and define the inverse of 2 modulo \\(p\\) by

\\[ u_p=\frac{p+1}{2}, \qquad 2u_p\equiv1\pmod p. \\]

The lower endpoint satisfies \\(p\mid L_j\\) exactly when

\\[ 2j\equiv M-f\pmod p. \\]

Therefore,

\\[ \boxed{ j\equiv\lambda_p=(M-f)u_p\pmod p. } \\]

The upper endpoint satisfies \\(p\mid U_j\\) exactly when

\\[ 2j\equiv-(M+f)\pmod p. \\]

Therefore,

\\[ \boxed{ j\equiv\mu_p=-(M+f)u_p\pmod p. } \\]

These are the exact HPC row-ray formulas.

The two phase classes coincide precisely when

\\[ \boxed{p\mid2M.} \\]

For odd \\(p\\), this is equivalent to \\(p\mid M\\).

### **14.3 Exact clipped progression counts**

For \\(p>0\\), define

\\[ Q(h;p,r)= \left\lfloor\frac hp\right\rfloor + \mathbf1\_{\\{r\<h\bmod p\\}} \\]

for \\(0\le r\<p\\) and \\(h\ge0\\).

Then the number of row indices in a half-open segment \\([a,b)\\) having residue \\(r\\) is

\\[ \boxed{ \\#\\{j\in[a,b):j\bmod p=r\\} = Q(b;p,r)-Q(a;p,r). } \\]

This is universal finite arithmetic.

When the two hit phases are distinct, their counts add. When they coincide, the single residue class is counted once.

The source also distinguishes raw, proper, and square-qualified physical hits:

\\[ \begin{aligned} \text{Raw:}\quad& j\equiv\lambda_p\text{ or }\mu_p\pmod p,\\\ \text{Proper:}\quad& p\mid L_j,\ p\<L_j\quad\text{or}\quad p\mid U_j,\ p\<U_j,\\\ \text{Square-qualified:}\quad& p\mid L_j,\ p^2\le L_j\quad\text{or}\quad p\mid U_j,\ p^2\le U_j. \end{aligned} \\]

For a first-owner prime of a composite endpoint, the square-qualified condition is automatic. For an arbitrary later proper divisor, the proper predicate retains its own endpoint inequality.

The K07-001 review distinguishes two implementation stages: the `MURHPCZeroFiberBridge` file provides existing aliases and supplied source theorem bodies, while `MURHPCOMCBridge` includes definitions and commented target interfaces for additional OMC/HPC connections.

**Source:** [K07-001 — Modular, OMC, MUR-HPC and Zero-Fiber Bridges](https://drive.google.com/file/d/1qvoA4e9bzCZat1RRFJLzIlToYmszQ72T/view?utm_source=chatgpt.com).

# **Part V. Signed discrepancy and modular transport**

## **15. The exact OMC–Physical MUR discrepancy bridge**

The native physical telescope uses the incoming candidate count and new first-owner losses at each odd-prime stage.

Let

\\[ S_p(M)=|B_p|, \qquad N_p(M)=|N_p|. \\]

For odd prime \\(p\\), define the local paired residue-class count

\\[ \nu_p(2M)= \begin{cases} 1,&p\mid2M,\\\ 2,&p\nmid2M. \end{cases} \\]

The integer-scaled stage discrepancy is

\\[ \boxed{ \Delta_p(M) = pN_p(M)-\nu_p(2M)S_p(M). } \\]

The source-reviewed adapter proves equality between its modular incoming/new counts and the existing physical incoming/new counts.

Therefore the same stage discrepancy is obtained through either coordinate system.

At the cumulative level, the inspected Lean theorem states

\\[ \boxed{ D\_{\mathrm{modular}}(M) = D\_{\mathrm{physical}}(M). } \\]

The imported FiberSpace telescope yields

\\[ \boxed{ G(M) = A\_{\mathrm{physical}}(M) - D\_{\mathrm{modular}}(M), \qquad M\ge3, } \\]

using the real-valued signed quantities of the native interface.

Consequently,

\\[ \boxed{ G(M)>0 \iff D\_{\mathrm{modular}}(M) < A\_{\mathrm{physical}}(M). } \\]

This is a universally quantified conditional equivalence established in the inspected native source chain.

It connects the window-selection objective to the existing physical signed-discrepancy architecture.

## **16. Modular rules associated with both adapters**

The following identities are universal and can be used to build additional window or owner interfaces.

| Rule                          | Exact identity or condition          | Application                         |
| ----------------------------- | ------------------------------------ | ----------------------------------- |
| Complement                    | \\(U=E-L\\)                          | OMC source ↔ MUR endpoint           |
| Radius                        | \\(R=M-L\\)                          | Physical placement                  |
| Lower strike                  | \\(R\equiv M\pmod p\\)               | First obstruction ray               |
| Upper strike                  | \\(R\equiv-M\pmod p\\)               | Reflected obstruction ray           |
| Ray collision                 | \\(p\mid E\\)                        | One versus two local strike classes |
| Prime-square activation       | \\(p^2\le N\\) for LPF owner \\(p\\) | First-owner boundary                |
| Proper hit                    | \\(p\mid N,\ p\<N\\)                 | Composite obstruction               |
| Source/cofactor               | \\(N=pz\\)                           | Quotient/owner transport            |
| Quotient reflection           | \\(N=pz=z p\\)                       | Reciprocal factor geometry          |
| CRT block                     | \\(\prod\_{p\mid W}(p-\nu_p(E))\\)   | Complete paired-safe residues       |
| Lower source Wave             | \\(L=jW+r\\)                         | Exact periodic placement            |
| Higher-prime source phase     | \\(j\equiv-rW^{-1}\pmod q\\)         | Flicker clock                       |
| Higher-prime complement phase | \\(j\equiv(E-r)W^{-1}\pmod q\\)      | Reflected Flicker                   |
| Defect                        | \\(d_p(N)=(-N)\bmod p\\)             | Distance to zero collision          |
| Prime-power depth             | \\(d\_{p^k}(N)=0\iff p^k\mid N\\)    | Native exponent profile             |
| Window translation            | Outgoing/incoming row exchange       | Exact sliding recurrence            |
| Window reflection             | \\(s\leftrightarrow R=M-s\\)         | Source/radius adapter               |

### **16.1 Defect-coordinate extension**

The complementary-defect OMC from our preceding discussion adds

\\[ \boxed{d_p(N)=(-N)\bmod p.} \\]

At a physical pair,

\\[ \boxed{ d_p(M-R)=(R-M)\bmod p } \\]

and

\\[ \boxed{ d_p(M+R)=(-M-R)\bmod p. } \\]

The zero-defect states give the same lower and upper obstruction rays as the native QR construction.

This permits a future adapter to retain both the **location of an obstruction** and the **forward modular distance to its next occurrence**.

### **16.2 Arbitrary-anchor transport**

For any integer anchor \\(A\\) and displacement \\(h\\),

\\[ \boxed{ d_p(A+h)=(d_p(A)-h)\bmod p. } \\]

For a factorial or primorial zero-aligned modulus,

\\[ p\mid A, \\]

so

\\[ \boxed{ d_p(A+h)=(-h)\bmod p. } \\]

These formulas can be used to translate an OMC window through a Lighthouse anchor while preserving exact modular phases.

### **16.3 Prime-power collision refinement**

At modulus \\(p^k\\), the two raw Goldbach residue classes coincide exactly when

\\[ \boxed{p^k\mid E.} \\]

This gives a hierarchy of collision levels indexed by the native exponent \\(v_p(E)\\).

It is a natural additional input for PrimeEX, modular exponent-depth, species activation, and p-adic window analysis.

# **Part VI. Topology and geometry**

## **17. Windows as a finite path topology**

Order the legal candidate rows:

\\[ s_0\<s_1<\cdots\<s\_{n-1}. \\]

Join consecutive rows to form a finite path graph.

A consecutive window is a connected subpath.

This gives a direct geometric interpretation of the window-selection theorem: the goal is to certify that a connected physical region contains a surviving arithmetic site.

The source-to-radius reflection

\\[ s\mapsto M-s \\]

reverses the path orientation and preserves adjacency.

Thus the source and radius window graphs are isomorphic.

### **17.1 Exact connected-component count**

At a given prime cutoff, let \\(h_j\in\\{0,1\\}\\) indicate whether physical row \\(j\\) survives.

With \\(h\_{-1}=0\\), the number of connected survivor runs in the path is

\\[ \boxed{ \beta_0 = \sum\_{j=0}^{n-1} h_j(1-h\_{j-1}). } \\]

This is an exact universal finite-graph identity.

It measures how the surviving physical set is distributed into separate windows or runs, complementing the cardinality statistic

\\[ \sum_j h_j. \\]

**Potential application:** Study survivor fragmentation as prime owners activate, and relate the changing connected components to modular gap structure and Flicker.

## **18. The owner-incidence complex**

The family of proper-hit sets

\\[ \\{H_p:p\in\mathcal P_M\\} \\]

defines a finite hypergraph on the physical radius carrier.

Each physical radius is incident to every prime stage that properly obstructs it.

The multiplicity

\\[ m_M(R) \\]

is its hypergraph incidence degree.

The first-owner decomposition chooses the least incident stage for every blocked vertex.

The overlap credit

\\[ P(S)= \sum\_{R\in S}\max(m_M(R)-1,0) \\]

is the total incidence excess beyond one owner per blocked vertex.

A nerve complex can be formed by declaring a collection of prime-stage labels to span a simplex when their proper-hit sets have a common physical radius.

The higher simplex counts are the higher-order intersection terms of inclusion–exclusion.

For a given radius with \\(k\\) owner labels,

\\[ \boxed{ k-1= \binom{k}{2} - \binom{k}{3} + \binom{k}{4} -\cdots+ (-1)^k\binom{k}{k}. } \\]

Therefore,

\\[ \boxed{ P(S)= \sum\_{j\ge2}(-1)^j \sum\_{R\in S}\binom{m_M(R)}j. } \\]

This gives a direct mathematical connection between the topological incidence complex and the exact OMC–MUR overlap ledger.

## **19. The CRT phase topology**

For a finite prime family \\(P\\), the phase space is

\\[ \prod\_{p\in P}\mathbb Z/p\mathbb Z. \\]

CRT identifies this with the residue ring modulo

\\[ W=\prod\_{p\in P}p. \\]

A physical window selects actual integer representatives from these residue classes.

Its exact placement count combines complete periods and a terminal partial period.

The same construction extends to prime powers, compatible inverse systems, and the profinite integers

\\[ \widehat{\mathbb Z} = \varprojlim_m\mathbb Z/m\mathbb Z. \\]

This provides a natural topology for the full modular phase information.

The physical window then acts as a finite interval cut through that modular phase space.

**Proposed application:** Treat the candidate window as a physical fiber over a modular residue state, with owner, species, quotient, exponent, and defect data attached to each point.

# **Part VII. Exact short-window bounds and research findings**

## **20. The independent CRT physical-window floor**

The October 24 R16A research derives a physically placed prefix count.

For a selected cutoff \\(z\\), define

\\[ W_z=\prod\_{\substack{p\le z\\\p\text{ prime}}}p \\]

and

\\[ A_z(E)=\prod\_{p\mid W_z}(p-\nu_p(E)). \\]

Let a physical integer interval have length \\(L\\). Its raw paired-safe residue count \\(V_z\\) satisfies

\\[ \boxed{ A_z(E)\left\lfloor\frac L{W_z}\right\rfloor \le |V_z| \le A_z(E)\left\lceil\frac L{W_z}\right\rceil. } \\]

The exact count can be written

\\[ \boxed{ |V_z| = A_z(E)\left\lfloor\frac L{W_z}\right\rfloor+e_z, \qquad0\le e_z\le A_z(E). } \\]

This is universal finite CRT arithmetic.

The terminal remainder \\(e_z\\) records the particular physical phase and placement.

## **21. Per-cell later-prime capacity**

For a retained prefix residue \\(r\bmod W_z\\), write its actual physical positions as

\\[ x=r+tW_z. \\]

At a later prime \\(q>z\\), the two forbidden index phases are

\\[ \boxed{ t\equiv-rW_z^{-1}\pmod q } \\]

and

\\[ \boxed{ t\equiv(E-r)W_z^{-1}\pmod q. } \\]

There are \\(\nu_q(E)\\) distinct forbidden classes.

If the cell contains \\(N_r\\) consecutive quotient positions, its number of \\(q\\)-struck positions is bounded by

\\[ \boxed{ \nu_q(E)\left\lceil\frac{N_r}{q}\right\rceil. } \\]

For a selected later-prime collection \\(Q\\), the resulting union-bound reserve is

\\[ \boxed{ b_0(M,z) = \sum\_{r\text{ allowed}} \max\left( 0,\ N_r- \sum\_{q\in Q} \nu_q(E)\left\lceil\frac{N_r}{q}\right\rceil \right). } \\]

The derived arithmetic relation is

\\[ \boxed{b_0(M,z)\le H_n,} \\]

where \\(H_n\\) is the actual surviving population in the R16A high integer prefix carrier.

This supplies an independently calculated window lower bound from the CRT cell lengths and later-prime phases.

## **22. Exact second-moment overlap credit**

For the same physical carrier, define

\\[ k(x)=\\#\\{\text{later prime stages striking }x\\}, \\]

\\[ T_1=\sum_xk(x) \\]

and

\\[ S_2=\sum_x\binom{k(x)}2. \\]

The exact repeated-hit excess is

\\[ R\_{\rm overlap} = \sum\_{k(x)\ge1}(k(x)-1). \\]

When the independent owner-depth cap \\(k(x)\le K\_\ast\\) holds, the project derives

\\[ \boxed{ R\_{\rm overlap} \ge \left\lceil\frac{2S_2}{K\_\ast}\right\rceil } \\]

for \\(K\_\ast>0\\).

It follows from

\\[ \binom{k}{2} \le \frac{K\_\ast}{2}(k-1). \\]

The R16A record then obtains a physical lower-bound expression

\\[ \boxed{ d_2(M,z) = L_n+|V_z|-T_1+ \left\lceil\frac{2S_2}{K\_\ast}\right\rceil \le D_n. } \\]

A strict independent comparison between this reserve and the corresponding capped demand supplies a sufficient certificate.

### **R16A bounded verification**

The source reports six fixed inherited \\((M,z)\\) fixtures. Independent calculations included:

- 152,319 one-prime clipped CRT root counts.
- 761,619 assertion checks.
- 36 owner-depth and second-moment comparisons.

For the displayed fixtures, the second-moment certificate exceeded the competing demand at \\(M=271\\), \\(z=5\\).

The other five fixtures identified the additional higher-order overlap credit required for the same quantitative test. The source also reports stronger positive finite margins from previously developed fifth-order CRT floors.

This is useful because it identifies where the Window-Selection Theorem can benefit from richer overlap information.

**Source:** [R16A — Physical Short-Window Prefix and Overlap-Credit Budget](https://docs.google.com/document/d/1ddjPv-c3iToxaklQHMZzxNIxnMMlPO73eKuCjs5NvZg/edit?utm_source=chatgpt.com).

# **Part VIII. Verification status and research applications**

## **23. What is mathematically established for arbitrarily large inputs?**

| Theorem or identity                         | Universal domain                          | Evidence                         |
| ------------------------------------------- | ----------------------------------------- | -------------------------------- |
| Source/radius bijection                     | Every \\(M\ge3\\)                         | Elementary arithmetic            |
| Canonical physical candidate count          | Every \\(M\ge3\\)                         | Elementary arithmetic            |
| OMC prime-source/physical witness count     | Every even \\(E\ge6\\)                    | Elementary finite-set bijection  |
| \\(K+P=I+G\\)                               | Every legal finite physical window        | Sitewise integer proof           |
| Positive window certificate                 | Every window satisfying its bounds        | Conditional arithmetic theorem   |
| Sliding boundary exchange                   | Every admissible adjacent placement       | Finite-sum identity              |
| Window coverage weight                      | Every \\(1\le\ell\le n\\)                 | Interval counting                |
| Weighted window sum                         | Every finite ordered carrier              | Double counting                  |
| Matched-overlap deficit                     | Every valid finite owner-label matching   | Finite-set inequality            |
| CRT paired-safe class count                 | Every finite squarefree wheel             | Chinese Remainder Theorem        |
| Exact physical residue placement            | Every integer interval                    | Euclidean division               |
| Higher-prime quotient clock                 | Every \\(q\nmid W\\)                      | Modular inversion                |
| Paired proper-hit partition                 | Every active stage                        | Inspected native Lean source     |
| Disjoint first-owner union                  | Every physical target/stage inventory     | Inspected native Lean source     |
| Same/cross prior-owner partition            | Every active stage                        | Inspected native Lean source     |
| Modular/physical signed equality            | All \\(M\\) in source theorem domain      | Inspected native Lean source     |
| Goldbach positivity/discrepancy equivalence | \\(M\ge3\\)                               | Inspected native Lean source     |
| CRT short-window occupancy floor            | Every finite paired-wheel interval        | Universal arithmetic             |
| Second-moment overlap reserve               | Every finite carrier with valid depth cap | Universal conditional inequality |

The recorded native source theorem statements are universally quantified. The newer R011 matched-window adapter remains a separately staged integration interface, with exact finite arithmetic and independently checked test data.

## **24. Bounded research results**

Original Step 6 targets

# **630**

412 score-selected successes, 136 alternate-window successes, 82 five-window empty cases

R011 primary configurations

# **2,040**

97,736 window-certificate checks

R011 independent windows

# **800**

Independent reconstruction and comparison

R16A clipped CRT assertions

# **761,619**

Six inherited test fixtures

The September Step 7 plan also specifies 410 enlarged panels, each containing 2,567 canonical candidates, with 2,417 possible placements of a 151-candidate window in a complete panel. These are exact finite design dimensions.

The October 29 R027 living theorem registry reports additional signed source/cofactor lower-bound refinements, including 216 primary even targets and 431 cutoffs. Those refinements belong to the later signed source/cofactor carrier and offer potential quantitative inputs to future window-selection adapters.

**Source:** [Living Goldbach Theorem Registry R027 — October 29](https://drive.google.com/file/d/1Kz_AooH3ir-r1D8E1YeqjQFrMYOa8Vtu/view?utm_source=chatgpt.com).

## **25. Additional applications**

The combined theorem system supports several research directions.

**Adaptive window algorithms:** Sliding updates allow local incidence, owner, and witness statistics to be updated through incoming/outgoing rows. Exact CRT bounds can then rank windows before complete prime certification.

**Native PrimeEX and species integration:** Owner labels, factor exponents, prime powers, squares, cubes, and cofactor classifications can be retained on individual physical rows, supporting species-sensitive bounds.

**Flicker/Lighthouse phase transport:** Factorial and primorial anchors supply synchronized lower modulus phases. Higher-prime phase clocks determine how raw strikes move between WaveSets.

**Hypergraph and topological obstruction analysis:** First-owner stages give a canonical partition, while overlapping owner fibers define incidence complexes whose higher-order intersections encode overlap credit.

**Interval and radius optimization:** Window width, movement distance, and target growth can be measured independently. This supports midpoint, extremis, rational-anchor, and full sliding-window comparisons.

**Higher-order Bonferroni and signed budgets:** Exact pairwise, triple, fifth-order, and higher intersection information can refine local capacity certificates.

**Formal Lean integration:** The established module families give reusable native interfaces for physical candidate construction, owner partitions, modular residue arithmetic, window coverage, and signed-discrepancy transport.

## **26. The resulting theorem-development path**

The full connection can be summarized as

\\[ \boxed{ \text{OMC modular signatures and owners} \longrightarrow \text{physical MUR rows} \longrightarrow \text{exact window incidence} \longrightarrow \text{independent positive capacity bound} \longrightarrow \text{Goldbach witness}. } \\]

The key exact identities are

\\[ \boxed{ G(S)=K(S)-I(S)+P(S) } \\]

and

\\[ \boxed{ G(M)= A\_{\rm physical}(M)-D\_{\rm modular}(M). } \\]

The first is the local window counting identity. The second is the global physical signed-discrepancy identity transported through the native modular adapter.

A quantitatively sufficient all-target window-selection statement is

\\[ \boxed{ \forall M\ge M_0,\ \exists S\in\mathcal A_M: K(S)-U(M,S)+L(M,S)\ge1. } \\]

An alternative uses weighted matching or signed overlap certificates:

\\[ \boxed{ \forall M\ge M_0,\ \sum\_{S\in\mathcal A_M}B(S)\ge1, \qquad B(S)\le G(S). } \\]

Both are precise mathematical routes into the existing native proof architecture.

The research foundation already includes exact physical coordinates, complete source/radius reflection, CRT phases, clipped interval counts, unique first ownership, same/cross overlap classification, endpoint corrections, sliding-window weights, and signed discrepancy equivalence.

The remaining quantitative development is focused on proving a positive window margin uniformly from these arithmetic structures, with finite base cases handled by explicit certification.

### **Primary project records**

[5UP Director Assignments — Window-Selection Mathematical Contract](https://drive.google.com/file/d/10Ko1sWyKOQTVNAD-HoYWS2reyukTLjzt/view?utm_source=chatgpt.com)[K07-002 — UnitModular/Physical MUR Integration and Overlap](https://drive.google.com/file/d/1W_ivLQg1goMro_-mYOvGxOe7Yzzhznae/view?utm_source=chatgpt.com)[K07-001 — OMC, MUR-HPC and Zero-Fiber Bridges](https://drive.google.com/file/d/1qvoA4e9bzCZat1RRFJLzIlToYmszQ72T/view?utm_source=chatgpt.com)[R011 Lean Handoff — Native Window Weights and Matched Credit](https://drive.google.com/file/d/1xeAizLprT-m6OOc1CHhwm1YZOCvOMEV1/view?utm_source=chatgpt.com)[B32 — Native Sliding Windows, Coverage and CRT](https://drive.google.com/file/d/1Rt0-GgVtVKmFJcbLxQTAAarBo0K-C7cI/view?utm_source=chatgpt.com)[B34 — Native Signed Windows and Owner-Overlap Budgets](https://drive.google.com/file/d/1OWOzJOprmuVwU0wDiVkzzr8cuvgiemOj/view?utm_source=chatgpt.com)
--------------------
# **Composite-Modulus CRT, Higher-Order Bonferroni, and Owner/Coset Compatibility**

5UP–MUR–Space · Mathematical and computational research synthesis · October 29, 2026

These three subjects fit together as a single mathematical framework for the 5UP, MUR, OMC, FiberSpace, and Exact Species research.

**Composite-modulus CRT** determines the compatibility, repetition, and exact placement of simultaneous modular conditions, including prime powers and moduli sharing factors.

**Higher-order Bonferroni** determines how many distinct physical candidates are covered by overlapping obstruction sets. It supplies exact corrections, certified upper and lower bounds, and multiplicity-sensitive capacity estimates.

**Owner/coset compatibility** connects modular residue classes to the actual least-prime-factor owners, exponent profiles, endpoint species, and physical locations represented by those classes.

Together, they describe the following arithmetic sequence:

**Full modular / prime-power signatures**

Quotients, residues, complementary defects, exponent depth

**Generalized CRT compatibility**

Compatible congruence systems become exact affine cosets

**Physical owner/coset cells**

Source and complement positions, first owners, species, square activation

**Higher-order overlap accounting**

Exact intersection sums, first-owner corrections, physical union cardinality

**Certified physical survivor count**

\\(G=K-I+P\\)

The research records contain formally stated universal arithmetic identities, inspected native Lean proofs, bounded numerical audits, and further exact mathematical constructions suitable for native implementation.

I have used the original September 21 5iBER affine-coset architecture, the V67 native Bonferroni source audit, the October 19 CRT/owner and higher-order research, the October 24 six-owner CRT reconstruction, and the later theorem registry to distinguish their respective scopes.

# **Part I — Composite-modulus Chinese Remainder Theory**

## **1. The basic modular coordinate**

For an integer \\(N\\) and positive modulus \\(m\\), define

\\[ Q_m(N)=\left\lfloor\frac Nm\right\rfloor, \qquad r_m(N)=N-mQ_m(N). \\]

Then

\\[ \boxed{N=mQ_m(N)+r_m(N),\qquad 0\le r_m(N)\<m.} \\]

The complementary-defect OMC coordinate is

\\[ \boxed{d_m(N)=(-N)\bmod m.} \\]

It represents the forward modular distance from the current integer to the next zero of modulus \\(m\\).

For a physical Goldbach pair,

\\[ E=2M,\qquad L=M-R,\qquad U=M+R, \\]

the paired zero-remainder conditions are

\\[ m\mid L \iff R\equiv M\pmod m, \\]

and

\\[ m\mid U \iff R\equiv-M\pmod m. \\]

Therefore the raw paired modular obstruction is

\\[ \boxed{ R\equiv M\pmod m \quad\lor\quad R\equiv-M\pmod m. } \\]

This identity holds for every positive integer modulus, including prime powers and arbitrary composite integers.

## **2. Standard CRT for coprime moduli**

For positive coprime integers \\(m,n\\), consider

\\[ x\equiv a\pmod m, \qquad x\equiv b\pmod n. \\]

The Chinese Remainder Theorem supplies exactly one residue class modulo \\(mn\\).

Equivalently,

\\[ \boxed{ \mathbb Z/(mn)\mathbb Z \cong \mathbb Z/m\mathbb Z \times \mathbb Z/n\mathbb Z. } \\]

For a finite family of pairwise coprime moduli \\(m_i\\), the same construction gives

\\[ \boxed{ \mathbb Z/\Bigl(\prod_i m_i\Bigr)\mathbb Z \cong \prod_i\mathbb Z/m_i\mathbb Z. } \\]

**Proof scope:** Universal for every finite pairwise-coprime family.

The existing project module `LPFCRTCosetIntersections.lean` formalizes the two-modulus paired-ray specialization under coprimality. Its source theorem `pairedRaySideIntersection_iff_modEq_crt` connects side-labelled physical hits to a unique CRT class. The subsequent theorems connect that class back to physical midpoint obstruction sets. [K09-008 — Physical Sieve and CRT Ledger Source Review](https://drive.google.com/file/d/1G2qe5E4Sgp1082FcJYW4SmERiV2VkQpo/view?utm_source=chatgpt.com)

## **3. Generalized CRT for composite moduli sharing factors**

The more general case is

\\[ x\equiv a\pmod m, \qquad x\equiv b\pmod n \\]

for arbitrary positive \\(m,n\\).

Write

\\[ g=\gcd(m,n). \\]

The exact compatibility theorem is

\\[ \boxed{ \exists x: \begin{cases} x\equiv a\pmod m,\\\ x\equiv b\pmod n \end{cases} \iff a\equiv b\pmod g. } \\]

Whenever this condition holds, all solutions form exactly one residue class modulo

\\[ \boxed{ \operatorname{lcm}(m,n)=\frac{mn}{g}. } \\]

### **Proof**

Write

\\[ m=gm',\qquad n=gn', \qquad\gcd(m',n')=1. \\]

Any common solution satisfies

\\[ x=a+mt=b+nu \\]

for integers \\(t,u\\). Thus

\\[ a-b=nu-mt, \\]

and \\(g\mid(a-b)\\).

Conversely, suppose

\\[ b-a=gc. \\]

Then

\\[ mt\equiv b-a\pmod n \\]

reduces to

\\[ m't\equiv c\pmod{n'}. \\]

Since \\(m'\\) is invertible modulo \\(n'\\),

\\[ \boxed{ t\equiv c(m')^{-1}\pmod{n'}. } \\]

Substitution into \\(x=a+mt\\) constructs the solution. Its period is \\(mn'=mn/g\\).

This is a universal arithmetic theorem for all positive moduli.

### **Worked example**

Consider

\\[ x\equiv5\pmod{12}, \qquad x\equiv11\pmod{18}. \\]

Here

\\[ g=\gcd(12,18)=6, \qquad 11-5=6. \\]

The compatibility condition holds.

The solutions are

\\[ \boxed{x\equiv29\pmod{36}.} \\]

Indeed,

\\[ 29\bmod12=5, \qquad 29\bmod18=11. \\]

Now consider the proposed pair

\\[ x\equiv5\pmod{12}, \qquad x\equiv10\pmod{18}. \\]

The residue difference is 5, while the common modulus factor is 6. This congruence pair is classified as **incompatible**, with an empty intersection.

The compatible/incompatible distinction is essential to the composite-modulus CRT layer.

## **4. Multiple composite moduli**

For positive moduli \\(m_1,\ldots,m_k\\), the system

\\[ x\equiv a_i\pmod{m_i} \qquad(1\le i\le k) \\]

has a solution precisely when

\\[ \boxed{ a_i\equiv a_j \pmod{\gcd(m_i,m_j)} \quad\text{for every }i,j. } \\]

When compatible, the solution is unique modulo

\\[ \boxed{ L=\operatorname{lcm}(m_1,\ldots,m_k). } \\]

This is the universal generalized CRT theorem.

A full modular signature can therefore be represented as a compatible family of residue projections across many moduli, including composite moduli.

For the native 5UP architecture, this gives a direct mathematical interface between the Full Modular Procession and CRT coset compatibility.

## **5. Composite-modulus paired-ray collision**

For any positive modulus \\(m\\), the paired Goldbach residue classes are

\\[ M\bmod m,\qquad -M\bmod m. \\]

They coincide exactly when

\\[ M\equiv-M\pmod m. \\]

Therefore,

\\[ \boxed{ M\equiv-M\pmod m \iff m\mid2M=E. } \\]

For \\(m\ge2\\), define

\\[ \boxed{ \nu_m(E)= \begin{cases} 1,&m\mid E,\\\ 2,&m\nmid E. \end{cases} } \\]

This counts the distinct raw paired zero-residue classes modulo \\(m\\).

For a prime modulus \\(p\\), this recovers the native MUR local-ray count.

For a composite modulus, it records the corresponding composite zero-fiber geometry.

**Universal scope:** Every positive integer \\(M\\) and every modulus \\(m\ge2\\).

An important distinction is that composite-modulus divisibility and prime-stage first ownership describe different arithmetic predicates. The former supplies a modular event; the latter supplies a canonical prime owner for that event.

## **6. Prime-power CRT and exponent depth**

Consider the prime-power modulus

\\[ m=p^e. \\]

The condition

\\[ p^e\mid N \\]

is equivalent to

\\[ \boxed{v_p(N)\ge e} \\]

for positive \\(N\\).

Therefore the modular zero fiber

\\[ N\equiv0\pmod{p^e} \\]

detects a particular depth in the native PrimeEX exponent profile.

The complementary defect satisfies

\\[ \boxed{ d\_{p^e}(N)=0 \iff v_p(N)\ge e. } \\]

For Goldbach endpoints,

\\[ \boxed{ p^e\mid L \iff R\equiv M\pmod{p^e} } \\]

and

\\[ \boxed{ p^e\mid U \iff R\equiv-M\pmod{p^e}. } \\]

Their residue rays merge precisely when

\\[ \boxed{p^e\mid E.} \\]

These are universal arithmetic identities.

### **6.1 Two distinct prime-power screening choices**

There are two mathematically useful prime-power filters.

**Prime-power zero avoidance** excludes the two residues \\(0,E\pmod{p^e}\\).

For a complete block modulo \\(p^e\\), its allowed count is

\\[ \boxed{ p^e-\nu\_{p^e}(E). } \\]

**Prime-divisor avoidance** excludes every residue divisible by \\(p\\), as well as every residue whose complement is divisible by \\(p\\).

Its complete-block allowed count modulo \\(p^e\\) is

\\[ \boxed{ p^{e-1}\bigl(p-\nu_p(E)\bigr). } \\]

The first is an exponent-depth filter. The second is a prime-support filter lifted to a higher modulus.

This distinction is especially important for preserving native `PrimeEX`, `omega5UP`, and `bigOmega5UP` data.

### **6.2 Coprime prime-power product**

Let

\\[ W=\prod\_{p\in P}p^{e_p} \\]

with distinct primes \\(p\\).

For simultaneous prime-power zero avoidance, CRT gives the exact complete-block count

\\[ \boxed{ A_W^{\rm power}(E) = \prod\_{p\in P} \bigl(p^{e_p}-\nu\_{p^{e_p}}(E)\bigr). } \\]

For prime-divisor avoidance lifted to the same wheel,

\\[ \boxed{ A_W^{\rm support}(E) = \prod\_{p\in P} p^{e_p-1}\bigl(p-\nu_p(E)\bigr). } \\]

Both are universal product formulas.

The distinction identifies the natural division of responsibility between full modular signatures and first-owner prime sieves.

## **7. Composite CRT intersections of Goldbach rays**

The generalized CRT theorem has a particularly useful paired-ray specialization.

Let \\(m,n\ge2\\), and choose signs

\\[ \epsilon,\eta\in\\{-1,+1\\}. \\]

Consider

\\[ R\equiv\epsilon M\pmod m, \qquad R\equiv\eta M\pmod n. \\]

Write \\(g=\gcd(m,n)\\).

The generalized compatibility condition becomes

\\[ \boxed{ g\mid(\epsilon-\eta)M. } \\]

For equal signs, this condition holds automatically.

For opposite signs, the compatibility condition becomes

\\[ \boxed{g\mid2M=E.} \\]

This is a useful universal **paired-ray compatibility theorem**.

It says that two same-side divisibility rays always have a common CRT phase, while a cross-side phase combination is governed by divisibility of the Goldbach target by the shared modulus factor.

### **7.1 Exact branch count**

Each compatible sign assignment determines one residue class modulo

\\[ L=\operatorname{lcm}(m,n). \\]

The combined raw paired intersection is the union of those classes.

When sign assignments generate the same class, that class receives one unique residue label.

This gives a finite algorithm:

1. Generate the four possible lower/upper sign assignments.
2. Test each assignment using the gcd compatibility theorem.
3. Solve each compatible congruence system modulo \\(L\\).
4. Deduplicate coincident residue classes.
5. Count their actual occurrences inside the physical interval.

The current native `LPFCRTCosetIntersections.lean` source proves the coprime two-modulus version. The generalized noncoprime formulation above is the natural composite-modulus extension.

### **7.2 Example with shared factors**

Take

\\[ m=6,\quad n=10,\quad M=17. \\]

Then

\\[ g=2,\qquad L=30,\qquad E=34. \\]

The four paired sign choices give

| Sign modulo 6 | Sign modulo 10 | CRT solution modulo 30 |
| ------------- | -------------- | ---------------------- |
| \\(+M\\)      | \\(+M\\)       | 17                     |
| \\(+M\\)      | \\(-M\\)       | 23                     |
| \\(-M\\)      | \\(+M\\)       | 7                      |
| \\(-M\\)      | \\(-M\\)       | 13                     |

Thus the complete raw intersection is represented by

\\[ \boxed{\\{7,13,17,23\\}\pmod{30}.} \\]

For an actual Goldbach physical carrier, these residues are intersected with the allowed radius range and parity constraints.

The example illustrates how shared factors and sign compatibility determine the number of distinct intersection classes.

## **8. Exact clipped physical interval counting**

Suppose CRT supplies a compatible residue class

\\[ x\equiv r\pmod L,\qquad 0\le r\<L. \\]

Its integer points are

\\[ x=r+kL,\qquad k\in\mathbb Z. \\]

In an inclusive physical interval \\([A,B]\\), the index bounds are

\\[ k\_{\min}= \left\lceil\frac{A-r}{L}\right\rceil, \qquad k\_{\max}= \left\lfloor\frac{B-r}{L}\right\rfloor. \\]

Therefore the exact number of physically placed points is

\\[ \boxed{ N\_{A,B}(r;L) = \max\left( 0,\ \left\lfloor\frac{B-r}{L}\right\rfloor - \left\lceil\frac{A-r}{L}\right\rceil+1 \right). } \\]

This is universal arithmetic for every \\(L>0\\).

It directly connects composite-modulus CRT with the physical MUR and window-selection constructions.

A complete CRT cycle and the clipped physical interval are two complementary pieces of the same calculation.

For any finite set \\(C\\) of distinct permitted residue classes modulo \\(L\\),

\\[ \boxed{ \\#\\{x\in[A,B]:x\bmod L\in C\\} = \sum\_{r\in C}N\_{A,B}(r;L). } \\]

The periodic density is \\(|C|/L\\), and the exact physical count retains the specific starting phase.

# **Part II — Higher-order Bonferroni and Exact Overlap**

## **9. The central problem: repeated modular ownership**

Suppose a physical candidate set \\(S\\) is tested against a finite family of obstruction events

\\[ A_1,A_2,\ldots,A_h\subseteq S. \\]

The blocked population is

\\[ \boxed{ B=\bigcup\_{i=1}^h A_i. } \\]

An individual candidate may belong to several of the \\(A_i\\).

Define its distinct obstruction multiplicity

\\[ \boxed{ k(x)=\\#\\{i:x\in A_i\\}. } \\]

This counts distinct owner labels. When the labels are prime stages, a repeated prime-power factor contributes one prime-stage label, while its exponent remains separately available in PrimeEX.

The first incidence moment is

\\[ \boxed{ S_1=\sum_i|A_i| = \sum\_{x\in S}k(x). } \\]

Its relationship to the blocked union is

\\[ \boxed{ S_1 = |B| + \sum\_{\substack{x\in S\\\k(x)\ge1}}(k(x)-1). } \\]

Thus raw incidence equals distinct blocked sites plus the repeated-owner excess.

This is the basic finite arithmetic identity underlying the project's Bonferroni and first-owner systems.

## **10. General inclusion–exclusion**

For \\(j\ge1\\), define the \\(j\\)-th intersection sum

\\[ \boxed{ S_j= \sum\_{\substack{J\subseteq\\{1,\ldots,h\\}\\\\|J|=j}} \left|\bigcap\_{i\in J}A_i\right|. } \\]

A candidate with \\(k(x)\\) active labels contributes

\\[ \boxed{\binom{k(x)}j} \\]

to \\(S_j\\).

Consequently,

\\[ \boxed{ S_j=\sum\_{x\in S}\binom{k(x)}j. } \\]

The full inclusion–exclusion theorem is

\\[ \boxed{ |B| = S_1-S_2+S_3-S_4+\cdots+ (-1)^{h+1}S_h. } \\]

This is exact for every finite set family, with any amount of overlap.

For positive weights \\(w(x)\\), the same identity holds using

\\[ w(A)=\sum\_{x\in A}w(x). \\]

That weighted form is important for the project's Catalan character channels and physical signed-budget refinements.

## **11. Higher-order Bonferroni truncation**

Define the order-\\(r\\) truncation

\\[ \boxed{ T_r=S_1-S_2+\cdots+(-1)^{r+1}S_r. } \\]

A blocked candidate with \\(k\ge1\\) labels contributes

\\[ \sum\_{j=1}^{r}(-1)^{j+1}\binom kj. \\]

The exact binomial identity is

\\[ \boxed{ \sum\_{j=1}^{r}(-1)^{j+1}\binom kj = 1+(-1)^{r+1}\binom{k-1}{r}. } \\]

Therefore:

- Odd-order truncations are upper bounds for the union.
- Even-order truncations are lower bounds for the union.
- The difference is an exact nonnegative sum of binomial multiplicity defects.

The first five truncations are

\\[ T_1=S_1, \\]

\\[ T_2=S_1-S_2, \\]

\\[ T_3=S_1-S_2+S_3, \\]

\\[ T_4=S_1-S_2+S_3-S_4, \\]

\\[ T_5=S_1-S_2+S_3-S_4+S_5. \\]

They satisfy

\\[ \boxed{ T_2\le|B|\le T_1, } \\]

\\[ \boxed{ T_4\le|B|\le T_3, } \\]

and

\\[ \boxed{ T_4\le|B|\le T_5. } \\]

### **11.1 Exact fourth- and fifth-order defects**

The exact difference at fourth order is

\\[ \boxed{ |B|-T_4 = \sum\_{\substack{x\in S\\\k(x)\ge1}} \binom{k(x)-1}{4}. } \\]

At fifth order,

\\[ \boxed{ T_5-|B| = \sum\_{\substack{x\in S\\\k(x)\ge1}} \binom{k(x)-1}{5}. } \\]

The fourth-order residual becomes active at multiplicity five.

The fifth-order excess becomes active at multiplicity six.

The formulas are universal, with the convention that \\(\binom ab=0\\) when \\(b>a\\).

### **11.2 Multiplicity contribution table**

For illustration, consider one blocked candidate having \\(k\\) distinct obstruction labels.

| Multiplicity \\(k\\) | Actual union contribution | \\(T_3\\) contribution | \\(T_4\\) contribution | \\(T_5\\) contribution |
| -------------------- | ------------------------- | ---------------------- | ---------------------- | ---------------------- |
| 1                    | 1                         | 1                      | 1                      | 1                      |
| 2                    | 1                         | 1                      | 1                      | 1                      |
| 3                    | 1                         | 1                      | 1                      | 1                      |
| 4                    | 1                         | 2                      | 1                      | 1                      |
| 5                    | 1                         | 5                      | 0                      | 1                      |
| 6                    | 1                         | 11                     | −4                     | 2                      |
| 7                    | 1                         | 22                     | −14                    | 7                      |

The negative contributions of an even-order truncation are part of its signed lower-bound structure. The physical union itself remains an ordinary nonnegative cardinality.

## **12. Exact multiplicity-defect correction**

The Track C V50/V51 source material develops a fifth-order corrected base-demand construction.

For the base composite-exclusion union \\(B\_{\rm base}\\), let \\(h(x)\\) count its distinct active prime labels.

The source-reviewed identity is

\\[ \boxed{ \operatorname{BonferroniFiveUpper} = |B\_{\rm base}| + \sum\_{x\in B\_{\rm base}} \binom{h(x)-1}{5}. } \\]

Call the excess term

\\[ \boxed{ D_5= \sum\_{x\in B\_{\rm base}} \binom{h(x)-1}{5}. } \\]

Then

\\[ \boxed{ |B\_{\rm base}|=T_5-D_5. } \\]

An independently established partial defect lower bound

\\[ 0\le\delta\le D_5 \\]

gives a certified upper bound

\\[ \boxed{ |B\_{\rm base}|\le T_5-\delta. } \\]

This supplies a sharper base-exclusion ceiling and hence a larger certified lower bound on the available prime-source population.

The source review also combines this corrected ceiling with the first-moment ceiling by taking their minimum.

The relevant V67 modules include `TrackC_BaseMultiplicityDefect.lean`, `TrackC_BaseDefectLowerCertificates.lean`, and `TrackC_BaseSourceDemandFloor.lean`. The B48 review inspected eight source files containing 111 named declarations: 80 theorems, 29 definitions, and two structures. [Native5iBERChain B48 — Multiplicity Defect and Corrected Demand](https://drive.google.com/file/d/1yngBFaLRe6u7dU_uV1vl4g6nXoydc7af/view?utm_source=chatgpt.com)

## **13. Cubic cutoff: an exact two-term Bonferroni regime**

One of the project's strongest structural simplifications appears in the V67 Track B zero-fiber source.

Let the even target be

\\[ E=2M,\qquad M\ge3, \\]

and let \\(N\\) be a chosen prime cutoff.

Consider distinct tail prime stages satisfying

\\[ q>N. \\]

The strict cubic condition is

\\[ \boxed{ 2M<(N+1)^3. } \\]

Suppose three distinct tail primes \\(q_1,q_2,q_3>N\\) all divide the same upper complement \\(E-s\\).

Since each prime is at least \\(N+1\\),

\\[ q_1q_2q_3\ge(N+1)^3. \\]

Because all three distinct primes divide \\(E-s\\),

\\[ q_1q_2q_3\mid(E-s). \\]

As the complement lies below \\(2M\\), its size is bounded by \\(2M\\).

The cubic cutoff therefore forces the tail owner multiplicity to satisfy

\\[ \boxed{k\_{\rm tail}(s)\le2.} \\]

**Universal arithmetic scope:** Every \\(M\ge3\\) and cutoff \\(N\\) satisfying the displayed cubic inequality, for the specified one-complement tail prime-source carrier.

All triple and higher tail intersections consequently vanish:

\\[ \boxed{S_j^{\rm tail}=0,\qquad j\ge3.} \\]

Thus the full tail union reduces exactly to

\\[ \boxed{ |B\_{\rm tail}|=S_1^{\rm tail}-S_2^{\rm tail}. } \\]

This is an exact finite identity for the entire stated parameter domain.

The V67 source review identifies the corresponding native theorems in `MURZeroFiberDepthFour.lean` and `MURZeroFiberExactBonferroni.lean`.

The same source chain also retains the separate overlap between the base and tail unions, giving the exact conservation equation

\\[ \boxed{ |P\_{\rm source}|+|B\_{\rm base}\cap B\_{\rm tail}| = G(M)+|B\_{\rm base}|+|B\_{\rm tail}|. } \\]

Under the cubic condition, the tail term can be replaced by its exact first-minus-second moment expression.

**Source:** [B38 — Track B Exact Zero-Fiber Bonferroni, Owner and Phase Theorems](https://drive.google.com/file/d/1LuaQI-Z_3OASGpUg4ldAluNlhLHlRpjL/view?utm_source=chatgpt.com).

## **14. Third-order Bonferroni and the four-prime frontier**

The October 19 G0.5 research develops another exact multiplicity frontier.

Let \\(z\\) be a processed upper-prime cutoff, and let

\\[ a\<b\<c\<d \\]

be the first four primes greater than \\(z\\).

Consider an upper endpoint

\\[ U=E-x,\qquad 3\le x\le M. \\]

If four distinct later owner primes strike \\(U\\), their product divides \\(U\\). Therefore,

\\[ U\ge abcd. \\]

Since

\\[ U\le E-3, \\]

the condition

\\[ \boxed{E-3\<abcd} \\]

forces

\\[ \boxed{k(U)\le3.} \\]

The third-order Bonferroni union formula then becomes exact:

\\[ \boxed{ |B|=S_1-S_2+S_3. } \\]

This is a universal arithmetic theorem within the stated frontier.

The accompanying G0.5 construction uses actual square-activated upper-prime events, physical clipping, and proper lower/upper screening. It also supports positive weights.

### **Bounded verification example**

At

\\[ E=542,\quad z=3, \\]

in the specified negative \\(\chi_4\\) sign channel, the research records

\\[ S_1=29,\qquad S_2=6,\qquad S_3=1. \\]

Therefore,

\\[ \boxed{T_3=29-6+1=24.} \\]

The optimized activated forest comparison gives 25 for the same obstruction population, while the independently checked actual obstruction count is 24.

Thus the third-order calculation provides a one-unit improvement in that finite fixture.

The G0.5 primary audit also reports 9,552 unit-weight configurations inside the applicable four-prime-product frontier and 90 strict improvements over the selected forest ceiling.

The G0.6 follow-up constructs the corresponding intersections directly from CRT phases and physical clipping rather than from a factorized endpoint bitmap.

Research records: [ADV01 G0.5 — Depth-3 Bonferroni Research](https://drive.google.com/file/d/1X00b2Biw7-GpbHiXTwHVJ630vqJyTDXo/view?utm_source=chatgpt.com) and [ADV01 G0.6 — Exact CRT Phase Counts](https://drive.google.com/file/d/1bb7a--CVPpYm697dVLmLAhX7uYOfxvYf/view?utm_source=chatgpt.com).

# **Part III — Owner/Coset Compatibility**

## **15. The owner is an arithmetic classification; the coset is a modular classification**

The 5UP framework uses these two descriptions of an integer simultaneously.

For a positive composite integer \\(N\\), its canonical least-prime-factor owner is

\\[ \boxed{ \operatorname{Owner}(N)=\operatorname{lpf}(N). } \\]

Its cofactor is

\\[ \boxed{ Z(N)=\frac{N}{\operatorname{lpf}(N)}. } \\]

The native Unit Procession coordinate is

\\[ (N,\operatorname{lpf}(N),Z(N)). \\]

For a modulus \\(m\\), its modular coordinate is

\\[ \boxed{ (Q_m(N),r_m(N)). } \\]

An owner/coset compatibility theorem connects these two descriptions.

The first-owner label identifies *which prime controls the composite's canonical factorization*. The coset identifies *which periodic residue class contains the composite*.

The combined object retains both:

\\[ \boxed{ \bigl(N,\operatorname{Owner}(N),Z(N),N\bmod m\bigr). } \\]

For prime powers and Exact Species, it can also retain the complete prime exponent signature.

## **16. Exact compatibility of a first owner and a coset**

Let \\(p\\) be prime and \\(N\\) composite.

The condition

\\[ \operatorname{lpf}(N)=p \\]

is equivalent to

\\[ \boxed{ p\mid N \quad\land\quad \forall q\<p,\  (q\text{ prime}\Longrightarrow q\nmid N). } \\]

For composite \\(N\\), this entails

\\[ \boxed{p^2\le N.} \\]

Now suppose we also require

\\[ N\equiv a\pmod m. \\]

The owner condition requires

\\[ N\equiv0\pmod p. \\]

By generalized CRT, the two congruences are compatible precisely when

\\[ \boxed{ \gcd(p,m)\mid a. } \\]

For prime \\(p\\), this separates into two cases:

- If \\(p\mid m\\), compatibility requires \\(a\equiv0\pmod p\\).
- If \\(\gcd(p,m)=1\\), every residue \\(a\bmod m\\) has a compatible combined CRT class.

The remaining first-owner requirement excludes the smaller-prime divisor classes, and the physical restriction \\(N\ge p^2\\) completes the composite-owner interpretation.

This is a universal owner/coset compatibility theorem, derived directly from least-prime-factor uniqueness and generalized CRT.

### **16.1 Exact first-owner wheel classes**

Define the primorial through prime \\(p\\):

\\[ P_p=\prod\_{\substack{q\le p\\\q\text{ prime}}}q. \\]

The periodic arithmetic conditions for first ownership at \\(p\\) are

\\[ N\equiv0\pmod p \\]

and

\\[ N\not\equiv0\pmod q \qquad\text{for every prime }q\<p. \\]

CRT gives exactly

\\[ \boxed{ \prod\_{\substack{q\<p\\\q\text{ prime}}}(q-1) } \\]

compatible residue classes modulo \\(P_p\\).

Each class contains integers whose least prime divisor is \\(p\\), once its values are at least \\(p^2\\).

The physical first-owner population in an interval is obtained by clipping these classes to the actual numeric interval and retaining the specified proper-divisor conditions.

This is a universal arithmetic formula.

### **Example: first owner 3**

The primorial through 3 is

\\[ P_3=2\cdot3=6. \\]

First ownership at 3 requires divisibility by 3 and odd parity. Thus

\\[ \boxed{N\equiv3\pmod6.} \\]

The values begin

\\[ 3,9,15,21,27,33,\ldots \\]

The value 3 is the prime self-stage. The later values are composite and have LPF 3.

The periodic coset describes the exact divisibility pattern. The square threshold identifies the start of composite first ownership.

## **17. Paired endpoint-owner compatibility**

For Goldbach,

\\[ L+U=E. \\]

Suppose the lower endpoint is divisible by \\(p\\) and the upper endpoint is divisible by \\(q\\).

Then

\\[ L\equiv0\pmod p, \\]

and

\\[ L\equiv E\pmod q. \\]

By generalized CRT, these conditions are compatible exactly when

\\[ \boxed{ \gcd(p,q)\mid E. } \\]

For distinct primes \\(p,q\\), the gcd equals 1, and there is one compatible residue class modulo \\(pq\\).

For \\(p=q\\), compatibility requires

\\[ \boxed{p\mid E.} \\]

This is the precise arithmetic relationship behind **same-prime resonance across both endpoints**.

### **17.1 Greatest-common-divisor reflection law**

For \\(L+U=E\\),

\\[ \boxed{ \gcd(L,U) = \gcd(L,E) = \gcd(U,E). } \\]

Therefore a prime dividing both endpoints must divide \\(E\\).

Conversely, when a prime divides \\(E\\) and one endpoint, it divides the other endpoint as well.

This is universal arithmetic.

It explains why a shared resonant owner is determined by the prime support of the target.

## **18. Split-endpoint ownership**

The October 24 R13A research develops an exact six-owner compatibility construction.

Let the physical candidate be

\\[ a,\qquad b=E-a, \\]

and let \\(Q\\) be a finite later-prime owner alphabet.

Define the two endpoint strike sets:

\\[ A(a)=\\{q\in Q:q\mid a\\}, \\]

\\[ B(a)=\\{q\in Q:q\mid b\\}. \\]

The distinct paired owner set is

\\[ \boxed{ K(a)=A(a)\cup B(a). } \\]

Partition it into

\\[ \boxed{ L(a)=A(a)\setminus B(a) } \\]

\\[ \boxed{ R(a)=B(a)\setminus A(a) } \\]

and

\\[ \boxed{ C(a)=A(a)\cap B(a). } \\]

These are respectively lower-only, upper-only, and shared-resonant prime labels.

They form a disjoint partition:

\\[ \boxed{ K(a)=L(a)\ \dot\cup\ R(a)\ \dot\cup\ C(a). } \\]

The resonance theorem gives

\\[ \boxed{ C(a)=\\{q\in K(a):q\mid E\\}. } \\]

A shared prime label is counted once in the paired owner multiplicity

\\[ \boxed{ k(a)=|K(a)|. } \\]

This is universal finite-set and divisibility arithmetic.

### **18.1 Six-owner signature**

Let \\(T\subseteq K(a)\\) contain six distinct owner primes.

Its endpoint signature consists of three quantities:

\\[ i=|T\cap L(a)|, \\]

\\[ j=|T\cap R(a)|, \\]

\\[ d=|T\cap C(a)|. \\]

Then

\\[ \boxed{i+j+d=6.} \\]

A strict prime-lower-source OMC case has all six selected owner labels on the upper complement.

A full physical MUR case can distribute the six labels between both endpoints and a shared-resonant component.

Thus the signature provides an exact typed interface between prime-source OMC and paired physical MUR.

## **19. Exact signed CRT for split endpoint owners**

Choose a six-prime owner set \\(T\\) and an allocation of its prime labels to the lower or upper endpoints.

Let \\(L_T\\) be the lower-only labels, \\(R_T\\) the upper-only labels, and \\(C_T\\) the shared labels.

Define

\\[ \boxed{ u=\prod\_{q\in L_T\cup C_T}q } \\]

and

\\[ \boxed{ v=\prod\_{q\in R_T\cup C_T}q. } \\]

The corresponding endpoint conditions are

\\[ \boxed{a\equiv0\pmod u} \\]

and

\\[ \boxed{a\equiv E\pmod v.} \\]

The arithmetic compatibility condition is

\\[ \boxed{\gcd(u,v)\mid E.} \\]

For the canonical endpoint allocation, this follows from the shared-resonant definition.

Let

\\[ P(T)=\prod\_{q\in T}q \\]

and

\\[ R_E(T)=\prod\_{q\in C_T}q. \\]

Then the exact factor identities are

\\[ \boxed{ \gcd(u,v)=R_E(T) } \\]

\\[ \boxed{ \operatorname{lcm}(u,v)=P(T) } \\]

and

\\[ \boxed{ uv=P(T)R_E(T). } \\]

The compatible CRT system determines exactly one residue class modulo \\(P(T)\\).

Its physical occupancy can then be counted by the clipped interval formulas from Part I, with any preceding prime screens applied to the same rows.

### **19.1 Example: six split owners at&#x20;**\\(M=65{,}536\\)

The R13A audit records the physical pair

\\[ a=9301=71\cdot131, \\]

\\[ b=121771=13\cdot17\cdot19\cdot29. \\]

Their sum is

\\[ \boxed{a+b=131072=2\cdot65536.} \\]

There are two lower-only and four upper-only owner labels:

\\[ \boxed{(i,j,d)=(2,4,0).} \\]

The corresponding CRT conditions are

\\[ a\equiv0\pmod{9301}, \\]

\\[ a\equiv131072\pmod{121771}. \\]

The displayed value \\(a=9301\\) satisfies both congruences.

Its six-prime intersection class repeats modulo

\\[ \boxed{ 9301\cdot121771. } \\]

Physical clipping then selects the actual compatible representatives in the candidate interval.

### **19.2 Bounded six-owner results**

The R13A research reports:

| Midpoint \\(M\\) | Six-owner incidence \\(S_6\\) | Observed signatures              |
| ---------------- | ----------------------------- | -------------------------------- |
| 271              | 0                             | —                                |
| 4,096            | 0                             | —                                |
| 10,000           | 0                             | —                                |
| 65,536           | 11                            | One \\(2/4/0\\); ten \\(3/3/0\\) |
| 67,184           | 0                             | —                                |
| 262,144          | 57                            | Fifty-seven \\(3/3/0\\)          |

The independent signed-CRT audit reports **1,118 distinct fixture-specific six-prime sets**, **62,536 signed CRT root-class evaluations**, and **4,477 programmed predicate checks**.

These are finite validations of the split-endpoint owner/coset construction.

**Source:** [R13A — Typed Split-Endpoint Six-Owner CRT Reconstruction](https://docs.google.com/document/d/1pguS1XLbYc9Y61dDQB-zk6BrsFPf49Jn3baqiRZNfHc/edit?utm_source=chatgpt.com).

## **20. Compatibility with Exact Species and PrimeEX**

Let a composite endpoint have prime factorization

\\[ N=\prod_p p^{e_p}. \\]

Define native distinct-prime support

\\[ \omega\_{\rm 5UP}(N) = \\#\\{p:e_p>0\\} \\]

and exponent multiplicity

\\[ \Omega\_{\rm 5UP}(N) = \sum_p e_p. \\]

The exact species data may also distinguish prime squares, mixed semiprimes, higher powers, cubes, and ordered-factor profiles.

Owner/coset compatibility can retain all these fields.

For a first-owner prime \\(p\\), write

\\[ \boxed{N=p^e c,\qquad e=v_p(N)\ge1,\quad p\nmid c.} \\]

The first-owner restriction additionally requires every prime divisor of \\(c\\) to exceed \\(p\\).

Thus the species cell can be described by

\\[ \boxed{ (\text{owner }p,\ \text{exponent }e,\ \text{cofactor }c,\ \text{coset }r\bmod m). } \\]

For two endpoints \\(L,U\\), one can form a paired species profile

\\[ \boxed{ (\operatorname{LPF}(L),v\_{\operatorname{LPF}(L)}(L), \operatorname{LPF}(U),v\_{\operatorname{LPF}(U)}(U), L\bmod m,U\bmod m). } \\]

This is an exact mathematical data construction.

The project's owner/species compatibility work further distinguishes **coefficientwise intersection** of compatible species profiles from convolution of independent factor counts.

A coefficientwise, or Hadamard, product represents simultaneous satisfaction of matching indexed conditions. Convolution represents addition of indices or composition of independently indexed factors.

Their mathematical roles are different, and the native adapter should preserve the intended coefficient index.

### **20.1 Square and cubic activation**

Suppose a prime \\(p\\) is the LPF of a composite endpoint \\(N\\). Then

\\[ \boxed{p^2\le N.} \\]

If a cofactor has a selected cubic frontier, inequalities of the form

\\[ N<(z+1)^3 \\]

can restrict how many distinct prime factors greater than \\(z\\) are compatible with that endpoint.

The resulting owner-depth bounds connect directly to higher-order Bonferroni truncation.

In particular, once a certified maximum multiplicity \\(K\_\ast\\) is known, every intersection sum of order greater than \\(K\_\ast\\) is exactly zero:

\\[ \boxed{ S_j=0,\qquad j>K\_\ast. } \\]

The complete inclusion–exclusion calculation then terminates at that structural depth.

This is one of the clearest links among Exact Species, owner/coset compatibility, and Bonferroni.

# **Part IV — Topology of CRT, Owners, and Bonferroni Intersections**

## **21. Additive cosets as the natural modular geometry**

The September 21 5iBER architecture identifies additive affine cosets as the primary representation of physical modular obstructions.

Let

\\[ P=\prod\_{p\in S}p \\]

for a finite distinct-prime set \\(S\\), and define the additive group

\\[ G_P=\mathbb Z/P\mathbb Z. \\]

For each \\(p\mid P\\), let

\\[ \pi_p:G_P\longrightarrow\mathbb Z/p\mathbb Z \\]

be reduction modulo \\(p\\), and define

\\[ K_p=\ker(\pi_p). \\]

A congruence class modulo \\(p\\) is an affine coset of \\(K_p\\).

The two Goldbach obstruction rays become

\\[ \boxed{ \mathcal A_p(M) = (M+K_p)\cup(-M+K_p). } \\]

Their equality condition is

\\[ \boxed{ M+K_p=-M+K_p \iff p\mid2M. } \\]

This is a group-theoretic interpretation of the native one-or-two-ray count.

### **21.1 Intersection of owner cosets**

For a selected stage set \\(J\\) and sign assignment

\\[ \epsilon:J\to\\{-1,+1\\}, \\]

define

\\[ \boxed{ \mathcal C\_{J,\epsilon}(M) = \bigcap\_{p\in J}(\epsilon(p)M+K_p). } \\]

For pairwise coprime prime stages, CRT makes this one affine coset of the subgroup

\\[ K_J=\bigcap\_{p\in J}K_p. \\]

Its size within the complete \\(P\\)-cycle is

\\[ \boxed{ |K_J|=\frac{P}{\prod\_{p\in J}p}. } \\]

For composite or overlapping moduli, generalized CRT classifies the same intersection as either one coset modulo the least common multiple or the empty set.

The collection of these cells is the natural algebraic space for native owner/coset compatibility.

**Source:** [5UP / 5iBER Architecture v3 — First Ownership, Affine Cosets and CRT](https://drive.google.com/file/d/1ry4MIjLtyz7Lgg5osRUoHl4GbDwq3CPX/view?utm_source=chatgpt.com).

## **22. Congruence and profinite topology**

For a positive modulus \\(m\\), the congruence class

\\[ a+m\mathbb Z \\]

is a basic open set in the congruence topology on the integers.

It is also closed: its complement is a finite union of other residue classes modulo \\(m\\).

Thus congruence classes are **clopen**.

The full system of finite residue projections leads to the profinite completion

\\[ \boxed{ \widehat{\mathbb Z} = \varprojlim_m\mathbb Z/m\mathbb Z. } \\]

Generalized CRT compatibility is exactly the consistency requirement for a tuple of finite modular observations to describe one compatible residue state.

### **22.1 Prime-adic owner fibers**

For a prime \\(p\\), the prime-power neighborhoods

\\[ a+p^e\mathbb Z \\]

form increasingly fine \\(p\\)-adic neighborhoods.

The exact valuation shell

\\[ \boxed{ v_p(N)=e } \\]

is represented by

\\[ N\in p^e\mathbb Z_p\setminus p^{e+1}\mathbb Z_p. \\]

For positive integers, the LPF owner restriction combines a \\(p\\)-divisibility condition with finitely many exclusions of smaller-prime divisors.

This gives a finite modular description of the first-owner phase.

The physical inequality

\\[ p^2\le N \\]

then selects its composite part in the ordinary ordered integers.

This suggests a useful **local–global fiber construction**:

\\[ \boxed{ \text{modular owner coset} \ \cap\ \text{physical integer interval}. } \\]

It separates periodic arithmetic compatibility from physical size and placement.

## **23. Hypergraph and simplicial topology of overlaps**

Let the physical candidate set be \\(S\\), and let \\(A_p\\) denote the set of positions struck by prime stage \\(p\\).

Form an incidence hypergraph whose vertices are physical candidate positions and whose labelled hyperedges are the obstruction sets \\(A_p\\).

At position \\(x\\), its incidence degree is

\\[ k(x)=\\#\\{p:x\in A_p\\}. \\]

The Bonferroni intersection moments are exactly the counts of labelled sets of prime owners incident at the same site:

\\[ \boxed{ S_j=\sum\_{x\in S}\binom{k(x)}j. } \\]

The nerve of the obstruction family records which prime-label subsets have a common physical site.

A \\(j\\)-fold intersection corresponds to a simplex with \\(j\\) owner labels.

Hence higher-order Bonferroni is naturally related to the alternating face counts of this incidence complex.

The mathematical applications include studying which owner intersections are permitted, which are eliminated by square/cubic cutoffs, and how compatibility changes under physical window movement.

### **23.1 First-owner filtration**

As the prime cutoff advances, define the survivor sets

\\[ S_z= S\setminus \bigcup\_{\substack{p\le z\\\p\text{ active}}}A_p. \\]

These form a nested filtration:

\\[ \boxed{ S\_{z_1}\supseteq S\_{z_2} \qquad(z_1\le z_2). } \\]

The difference between successive survivor sets is the new first-owner slice.

This is the topological interpretation of the native first-owner progression.

A proposed computational extension is to record connected survivor runs, component merges or losses, and the associated prime-stage activation events.

It may connect with Lighthouse/Flicker studies of modular gaps and wave transitions.

# **Part V — Additional universal modular rules**

The following table combines native project identities with further elementary mathematical extensions.

| Rule                    | Universal arithmetic statement                                                     | Use                      |
| ----------------------- | ---------------------------------------------------------------------------------- | ------------------------ |
| Generalized CRT         | \\(x\equiv a_i\pmod{m_i}\\) compatible iff \\(a_i\equiv a_j\pmod{\gcd(m_i,m_j)}\\) | Composite moduli         |
| Combined period         | \\(L=\operatorname{lcm}(m_i)\\)                                                    | Exact periodicity        |
| Linear congruence       | \\(Ax\equiv b\pmod m\\) solvable iff \\(\gcd(A,m)\mid b\\)                         | Noninvertible wave steps |
| Prime-power valuation   | \\(p^e\mid N\iff v_p(N)\ge e\\)                                                    | PrimeEX depth            |
| Exact valuation         | \\(v_p(N)=e\iff p^e\mid N,\ p^{e+1}\nmid N\\)                                      | Species layer            |
| Complement              | \\(U=E-L\\)                                                                        | OMC reflection           |
| Paired residue          | \\(R\equiv\pm M\pmod m\\)                                                          | MUR obstruction rays     |
| Ray collision           | \\(m\mid E\\)                                                                      | Resonance                |
| Shared endpoint divisor | \\(q\mid L,\ q\mid U\implies q\mid E\\)                                            | Shared owner             |
| Owner/coset             | \\(p\mid N,\ N\equiv a\pmod m\\) compatible iff \\(\gcd(p,m)\mid a\\)              | LPF/coset bridge         |
| First-owner support     | \\(p\mid N\\), all primes \\(q\<p\\) divide-free                                   | Unique LPF owner         |
| First-owner square      | \\(p^2\le N\\) for composite \\(N\\) with LPF \\(p\\)                              | Physical activation      |
| Distinct multiplicity   | \\(k(x)=\|\\{p:p\text{ hits }x\\}\|\\)                                             | Bonferroni               |
| Higher intersection     | \\(S_j=\sum_x\binom{k(x)}j\\)                                                      | Exact overlap            |
| Bonferroni defect       | \\(T_r-\|B\|=(-1)^{r+1}\sum\_{x\in B}\binom{k(x)-1}{r}\\)                          | Certified bounds         |
| First-owner partition   | \\(\|\bigcup_pA_p\|=\sum_p\|F_p\|\\) with disjoint least-stage \\(F_p\\)           | Exact physical union     |
| Physical clip           | \\(N\_{A,B}(r;L)\\) from floor/ceiling differences                                 | Actual placement         |
| Arbitrary anchor        | \\(d_m(A+h)=(d_m(A)-h)\bmod m\\)                                                   | Lighthouse phases        |
| Higher-prime wave       | \\(j\equiv-rW^{-1}\pmod q\\) when \\(\gcd(W,q)=1\\)                                | Flicker                  |
| Higher-prime complement | \\(j\equiv(E-r)W^{-1}\pmod q\\)                                                    | Reflected Flicker        |

The linear congruence rule is particularly useful when moving beyond squarefree primorial wheels.

For the wave

\\[ N_j=A+jW, \\]

the condition

\\[ N_j\equiv c\pmod m \\]

becomes

\\[ jW\equiv c-A\pmod m. \\]

Its solvability criterion is

\\[ \boxed{ \gcd(W,m)\mid(c-A). } \\]

When compatible, the index \\(j\\) occupies one class modulo

\\[ \boxed{ \frac m{\gcd(W,m)}. } \\]

This gives a universal composite-modulus Flicker clock, extending the usual inverse-of-\\(W\\) formula to shared-factor cases.

For higher prime powers it also describes the successive activation of additional exponent depth.

# **Part VI — Applications to the 5UP proof and computational programs**

## **24. Exact union accounting without repeated ownership**

For a finite physical carrier \\(S\\), let \\(A_p\\) be proper prime-stage obstruction sets, ordered by stage.

Define

\\[ \boxed{ F_p= A_p\setminus \bigcup\_{q\<p}A_q. } \\]

The first-owner sets are pairwise disjoint and satisfy

\\[ \boxed{ \bigcup_pA_p = \mathop{\dot\bigcup}\_p F_p. } \\]

Therefore

\\[ \boxed{ \left|\bigcup_pA_p\right| = \sum_p|F_p|. } \\]

This exact identity is the primary bridge between higher-order intersection counting and native first-owner accounting.

Bonferroni describes the repeated incidence geometrically. First ownership converts its union into a disjoint partition.

A useful combined approach is to calculate CRT intersections to bound the incremental first-owner count and preserve the native owner identities for exact final counting.

## **25. Owner-refined Bonferroni stage bounds**

Let

\\[ U\_{\<p} = \left| \bigcup\_{q\<p}A_q \right|, \qquad U\_{\le p} = \left| \bigcup\_{q\le p}A_q \right|. \\]

The new first-owner count is

\\[ \boxed{ N_p=U\_{\le p}-U\_{\<p}. } \\]

The fourth- and fifth-order Bonferroni bounds give

\\[ T\_{4,\<p}\le U\_{\<p}, \\]

and

\\[ U\_{\le p}\le T\_{5,\le p}. \\]

Combining them,

\\[ \boxed{ N_p+T\_{4,\<p}\le T\_{5,\le p}. } \\]

This is a universal conditional arithmetic inequality on the same finite physical set family.

It supplies the stage bound

\\[ \boxed{ N_p\le T\_{5,\le p}-T\_{4,\<p}. } \\]

For the signed stage discrepancy

\\[ \Delta_p=pN_p-\nu_p C\_{p^-}, \\]

the resulting estimate is

\\[ \boxed{ \Delta_p \le p\bigl(T\_{5,\le p}-T\_{4,\<p}\bigr) -\nu_p C\_{p^-}. } \\]

This is one of the explicitly proposed connections in the September 21 5iBER affine-coset architecture.

It provides a clear receiving interface for higher-order CRT intersection counts.

## **26. Physical Goldbach window certificates**

Let \\(K(S)\\) be the cardinality of a legal physical candidate window, \\(I(S)\\) its raw proper-stage incidence, and \\(P(S)\\) its repeated-owner excess.

The exact window identity is

\\[ \boxed{ G(S)=K(S)-I(S)+P(S). } \\]

Higher-order Bonferroni provides estimates for \\(I-P\\), while owner/coset CRT supplies exact or bounded intersection counts on the same window.

An independently established upper bound \\(U\_{\rm blocked}(S)\\) on the distinct blocked population yields

\\[ \boxed{ G(S)\ge K(S)-U\_{\rm blocked}(S). } \\]

Therefore

\\[ \boxed{ U\_{\rm blocked}(S)\<K(S) \quad\Longrightarrow\quad G(S)\ge1. } \\]

For odd-order Bonferroni, one possible choice is \\(U\_{\rm blocked}(S)=T\_{2r+1}(S)\\).

A sharper version can subtract independently certified multiplicity defects or combine the result with an owner-based upper bound.

This integrates the three subjects directly into the Window-Selection Theorem.

## **27. Other applications**

**Flicker and Lighthouse:** Composite-modulus CRT predicts exact wave phases across repeated anchors, including noncoprime phase transitions. Prime-power refinements reveal additional exponent-depth activation.

**Exact Species:** A compatible CRT cell can retain ordered endpoint owners, cofactor profiles, valuations, and square/cubic activation rules.

**HPC:** Each compatible residue class gives a concrete arithmetic progression whose occurrences can be clipped to indexed physical rows, with exact cardinality.

**Catalan sign channels:** Positive weighted Bonferroni formulas apply to separately typed \\(\chi_4\\) channels. The October 19 G0.6 research constructs exact phase progressions modulo \\(4Q_T\\) for selected owner tuples.

**Twin-prime and fixed-gap problems:** The complement relation \\(U=E-L\\) can be replaced with a fixed-gap relation between two integer positions. CRT compatibility and higher-order overlap retain their general set-theoretic formulas.

**Algorithmic acceleration:** Owner/coset cells permit compression of repeated modulus tests. Small CRT periods can be counted once, and physical clipping can be evaluated through direct floor differences.

**Formal verification:** Generalized CRT, native owner predicates, first-owner disjointification, and Bonferroni truncation can be connected through explicit typed theorem interfaces.

# **Part VII — Precisely established scope and development status**

## **28. Universal mathematics versus bounded source evidence**

| Result                                        | Mathematical domain                                        | Evidence classification                           |
| --------------------------------------------- | ---------------------------------------------------------- | ------------------------------------------------- |
| Generalized CRT compatibility                 | Arbitrary positive integer moduli                          | Universal elementary theorem                      |
| CRT least-common-multiple period              | Every compatible finite congruence family                  | Universal elementary theorem                      |
| Composite paired-ray collision                | Every modulus \\(m\ge2\\), every \\(M\\)                   | Universal elementary theorem                      |
| Prime-power depth and defect zeros            | All positive integers and prime powers                     | Universal elementary theorem                      |
| General prime-power product counts            | Finite coprime prime-power wheel                           | Universal CRT theorem                             |
| Exact clipped CRT progression count           | Every finite integer interval                              | Universal arithmetic theorem                      |
| Owner/coset gcd compatibility                 | Every prime owner and positive modulus                     | Universal arithmetic theorem                      |
| Paired endpoint-owner compatibility           | Every even target and modulus pair                         | Universal generalized CRT theorem                 |
| First-owner disjoint union                    | Every finite ordered obstruction family                    | Universal set theorem; native source available    |
| Full inclusion–exclusion                      | Every finite family of sets                                | Universal combinatorial theorem                   |
| Higher-order Bonferroni bounds                | Every finite family; positive weights allowed              | Universal combinatorial theorem                   |
| Exact fourth/fifth multiplicity defects       | Every finite obstruction family                            | Universal binomial theorem                        |
| Tail \\(T_1-T_2\\) under cubic cutoff         | \\(M\ge3,\ 2M<(N+1)^3\\), source-tail carrier              | Inspected native Lean theorem                     |
| Exact third-order cap at four-prime frontier  | \\(E-3\<abcd\\), specified upper-owner carrier             | Universal arithmetic; bounded independent audit   |
| Owner/coset additive-kernel representation    | Finite residue groups and selected stage families          | Universal group/CRT mathematics                   |
| Native two-stage paired-ray CRT               | Coprime positive moduli and stated physical guards         | Inspected Lean source theorem                     |
| Six-owner endpoint allocation and signed CRT  | Finite distinct owner tuples and compatible physical cells | Universal derived arithmetic; bounded audit       |
| Uniform positive Goldbach capacity inequality | All midpoints in a prescribed all-target policy            | Active quantitative theorem-development objective |

The earlier source handoffs certify specific historical snapshots. For example, B38 authenticated nine V67 files containing 180 declarations, and B48 authenticated eight V67 files containing 111 declarations. Their audit labels refer to inspected source theorem bodies and existing imported interfaces.

The newer composite noncoprime paired-ray adapter, full prime-power species integration, and cross-track higher-order CRT certificates are mathematical development interfaces to be reconciled with the current native declarations.

## **29. Further implementation targets**

The most useful next native theorem interfaces are:

1\. **Generalized composite-modulus CRT:** A typed gcd compatibility theorem returning the unique class modulo the least common multiple, including physical clipping.

2\. **Native owner/coset compatibility:** Exact equality between least-owner membership, the corresponding prime-support CRT mask, and physical square/endpoint guards.

3\. **Higher-order intersection counts:** Exact CRT calculations for the native same-carrier intersection sums \\(S_j\\), carrying the source, endpoint, resonance, and species predicates.

4\. **Multiplicity-defect certificates:** Native proof of the full pointwise identity \\(T_r-|B|\\), followed by independent lower bounds on the appropriate binomial defect.

5\. **Owner-refined physical stage bound:** Transfer \\(N_p+T\_{4,\<p}\le T\_{5,\le p}\\) to the actual native physical new-hit count.

6\. **Window-selection receiver:** Use these bounds to certify at least one physical window with a positive surviving count.

Each of these can be developed while retaining the established native 5UP prime support, PrimeEX exponents, first-owner conventions, and signed physical accounting.

A minor arithmetic correction to the multiplicity table above: for \\(k=7\\), the third-order contribution is

\\[ T_3(7)=7-\binom72+\binom73=21. \\]

The fourth- and fifth-order entries for that row remain \\(-14\\) and \\(7\\), respectively.

## **30. Mathematical synthesis**

The three requested subjects describe successive parts of one exact arithmetic mechanism.

\\[ \boxed{ \begin{aligned} &\text{Composite CRT}\\\ &\quad\Downarrow\\\ &\text{Compatible modular cells}\\\ &\quad\Downarrow\\\ &\text{Physical owner/species placement}\\\ &\quad\Downarrow\\\ &\text{Higher-order intersection arithmetic}\\\ &\quad\Downarrow\\\ &\text{Corrected distinct obstruction capacity}. \end{aligned} } \\]

Their central identities can be assembled as

\\[ \boxed{ \text{compatible CRT system} \iff a_i\equiv a_j\pmod{\gcd(m_i,m_j)} } \\]

\\[ \boxed{ S_j=\sum_x\binom{k(x)}j } \\]

\\[ \boxed{ |B|=\sum\_{j\ge1}(-1)^{j+1}S_j } \\]

and

\\[ \boxed{ G(S)=|S|-|B|. } \\]

The **universally proved arithmetic** supplies exact compatibility, periodicity, intersection accounting, and distinct ownership for every finite input in the stated domains.

The project's central quantitative task is to turn this structure into an independently established physical obstruction ceiling that is strictly smaller than the available candidate mass for every sufficiently large even target.

That connects composite-modulus CRT, higher-order Bonferroni, and owner/coset compatibility directly to the existing 5UP Goldbach closure architecture.

### **Primary project references**

[5UP–5iBER Research Architecture v3 — First Ownership and Cosets](https://drive.google.com/file/d/1ry4MIjLtyz7Lgg5osRUoHl4GbDwq3CPX/view?utm_source=chatgpt.com)[K09-008 — Native Physical Sieve and CRT Ledgers](https://drive.google.com/file/d/1G2qe5E4Sgp1082FcJYW4SmERiV2VkQpo/view?utm_source=chatgpt.com)[B38 — Exact Zero-Fiber Bonferroni and Owner Theorems](https://drive.google.com/file/d/1LuaQI-Z_3OASGpUg4ldAluNlhLHlRpjL/view?utm_source=chatgpt.com)[B48 — Fifth-Order Multiplicity-Defect Source Audit](https://drive.google.com/file/d/1yngBFaLRe6u7dU_uV1vl4g6nXoydc7af/view?utm_source=chatgpt.com)[ADV01 G0.5 — Third-Order Bonferroni Frontier](https://drive.google.com/file/d/1X00b2Biw7-GpbHiXTwHVJ630vqJyTDXo/view?utm_source=chatgpt.com)[R13A — Typed Six-Owner Split-Endpoint CRT](https://docs.google.com/document/d/1pguS1XLbYc9Y61dDQB-zk6BrsFPf49Jn3baqiRZNfHc/edit?utm_source=chatgpt.com)


