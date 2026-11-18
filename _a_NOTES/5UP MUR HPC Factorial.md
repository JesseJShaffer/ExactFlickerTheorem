# 5UP / MUR / FiberSpace — Factorial Anchors, Primorials, Rays, and Lighthouse Computation

## 1. The complete mathematical framework

Factorial anchors, primorial anchors, Rays, and Lighthouses form one of the foundational arithmetic structures in 5UP/FiberSpace.

Their central purpose is to represent the modular behavior of infinitely many integers using exact anchor states, quotient/remainder coordinates, periodic phase rules, and arithmetic transformations.

Four concepts work together:

| Concept              | Mathematical role                                                                            | Computational application                                                     |
| -------------------- | -------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------- |
| Factorial Lighthouse | Synchronizes every modulus through a chosen lower bound                                      | Full modular phase reset and coordinate compression                           |
| Primorial anchor     | Synchronizes the selected prime-modulus fibers                                               | Prime-support sieving, CRT wheels, and Prefix filtering                       |
| Ray                  | Describes a coherent arithmetic family with a preserved quotient, residue, or phase relation | Generate, locate, and count modular states                                    |
| Shear                | Transforms modular coordinates and exposes quotient/residue relationships                    | Coordinate transport, inverse phases, complementary pairs, and owner geometry |

The complete structure can be written as

\\[ \boxed{ \text{Modular Signature} + \text{Anchor} + \text{Ray} + \text{Shear} = \text{Exact Modular Wave Geometry}. } \\]

The same geometry supports the later Flicker, first-owner, Exact Species, MUR, and Track C capacity work.

I will use these status terms throughout: universal arithmetic theorem for identities valid over their stated infinite domains; Lean-accepted for formally compiled and audited interfaces; finite-exact for validated bounded computations; and research extension for proposed additional mathematical or computational development.

The explanations below incorporate the project's consolidated Lighthouses, Rays, and Shears reference, the Full Modular Lighthouse/Diagonal Shear research, the Next-Prime Cycle work, and the accepted C4/native API checkpoints.

## 2. The foundational arithmetic state: Full Modular Signature

### 2.1 Every integer has a quotient/remainder state

Let \\(X\in\mathbb Z\\) and \\(m\\) be a positive integer modulus.

Euclidean division gives

\\[ \boxed{X=Q_m(X)m+r_m(X)} \\]

where

\\[ Q_m(X)=\left\lfloor\frac Xm\right\rfloor, \qquad 0\le r_m(X)\<m. \\]

Define

\\[ \boxed{ \operatorname{QR}\_m(X) = \left( \left\lfloor\frac Xm\right\rfloor,\\, X\bmod m \right). } \\]

This is the primitive arithmetic cell used throughout the framework.

For example, consider \\(X=38\\).

| Modulus \\(m\\) | Quotient \\(Q_m\\) | Residual \\(r_m\\) | Reconstruction   |
| --------------- | ------------------ | ------------------ | ---------------- |
| 2               | 19                 | 0                  | \\(19(2)+0=38\\) |
| 3               | 12                 | 2                  | \\(12(3)+2=38\\) |
| 4               | 9                  | 2                  | \\(9(4)+2=38\\)  |
| 5               | 7                  | 3                  | \\(7(5)+3=38\\)  |
| 6               | 6                  | 2                  | \\(6(6)+2=38\\)  |
| 7               | 5                  | 3                  | \\(5(7)+3=38\\)  |

The Full Modular Signature records these pairs for every modulus in the selected domain:

\\[ \boxed{ \operatorname{FMS}(X) = \\{\operatorname{QR}\_m(X)\\}\_{m\in\mathcal M}. } \\]

The Prime Modular Signature is the prime-indexed restriction:

\\[ \boxed{ \operatorname{PMS}(X) = \\{\operatorname{QR}\_p(X):p\text{ prime}\\}. } \\]

The quotient tracks the integer's position within a modular block. The residual tracks its location or phase inside that block.

### 2.2 A complete cell determines the entire signature

From any fully labeled QR cell,

\\[ X=mQ+r. \\]

Once \\(X\\) is reconstructed, every other modular cell follows by exact division:

\\[ \boxed{ \operatorname{QR}\_d(X) = \left( \left\lfloor\frac{mQ+r}{d}\right\rfloor,\\, (mQ+r)\bmod d \right). } \\]

Universal arithmetic theorem: One complete labeled QR cell determines its integer and hence every modulus coordinate of that integer.

This explains why the Full Modular Signature is useful for compression and alternate geometric views. The same integer can be recovered from different compatible coordinate representations.

### 2.3 The universal zero anchor

The mathematical zero state is

\\[ \boxed{0\bmod m=0} \\]

for every positive modulus \\(m\\).

Thus zero is the Universal Zero Anchor.

Any physical integer \\(A\\) can also be treated as a coordinate origin using anchor-relative residuals:

\\[ \boxed{ \rho_A(X;m)=(X-A)\bmod m. } \\]

At the anchor,

\\[ \boxed{\rho_A(A;m)=0} \\]

for every modulus.

This separates absolute modular residuals from relative modular coordinates.

For example, a diagram can position its visual origin at integer 1 through \\(\rho_1(X;m)\\), while ordinary residuals continue to use \\(X\bmod m\\).

Universal scope: All positive moduli, all integer anchors, and all integer displacements.

## 3. What exactly is a Lighthouse?

A Lighthouse is an anchor at which a selected collection of modular fibers simultaneously has zero residual.

For a family of moduli \\(\mathcal M\\), define

\\[ \boxed{ \operatorname{Lighthouse}(A,\mathcal M) \iff \forall m\in\mathcal M,\quad m\mid A. } \\]

Equivalently,

\\[ \boxed{ A\bmod m=0 \qquad(m\in\mathcal M). } \\]

The important mathematical idea is synchronization.

Every selected modulus has its own procession, and the Lighthouse identifies a common point where all these processions reach zero phase.

### 3.1 Factorial Lighthouse theorem

Let

\\[ A=N!. \\]

For every integer \\(m\\) satisfying

\\[ 1\le m\le N, \\]

we have

\\[ m\mid N!. \\]

Therefore,

\\[ \boxed{ N!\bmod m=0 \qquad(1\le m\le N). } \\]

This gives a complete zero-phase synchronization of every lower Full Modular Signature fiber.

For example,

\\[ 5!=120. \\]

Its residuals through modulus 5 are

\\[ 120\bmod2=0,\quad 120\bmod3=0,\quad 120\bmod4=0,\quad 120\bmod5=0. \\]

The Full Modular Signature at that anchor contains the synchronized zero states

\\[ (2,0),(3,0),(4,0),(5,0) \\]

when displaying modulus and residual.

This is the Factorial Lighthouse Effect.

Visual interpretation: lower modulus fibers around \\(5!=120\\)

All four displayed modulus fibers have zero residual at 120. Moving horizontally exposes each fiber's periodic progression.

### 3.2 The minimal full-modular reset

A particularly important refinement is that the smallest positive integer synchronizing every modulus through \\(N\\) is

\\[ \boxed{ L_N=\operatorname{lcm}(1,2,\ldots,N). } \\]

It satisfies

\\[ L_N\mid N!. \\]

So the framework has two useful full-modular anchor choices:

\\[ \boxed{\text{Minimal full reset}=L_N} \\]

and

\\[ \boxed{\text{Convenient factorial reset}=N!.} \\]

The LCM is useful when the computational objective is the smallest possible period. The factorial is useful when the objective also involves nested multiplication, factorial segments, exponent depths, and prime-support transitions.

Both are valid Lighthouses for the lower full-modulus family.

### 3.3 The primorial anchor

Define the primorial through \\(N\\) by

\\[ \boxed{ W_N=N^\\#= \prod\_{\substack{p\le N\\\p\text{ prime}}}p. } \\]

For every prime \\(p\le N\\),

\\[ \boxed{W_N\bmod p=0.} \\]

This creates the Prime-Zero Spine.

For example,

\\[ 5^\\#=2\cdot3\cdot5=30. \\]

We have

\\[ 30\bmod2=0,\quad 30\bmod3=0,\quad 30\bmod5=0. \\]

Meanwhile,

\\[ 30\bmod4=2. \\]

The modulus-4 fiber retains its ordinary arithmetic position within the Full Modular Signature.

This leads to the canonical distinction:

\\[ \boxed{ \begin{aligned} N^\\#&:\text{ synchronized prime-modulus fibers},\\\ N!&:\text{ synchronized full-modulus fibers through }N. \end{aligned} } \\]

Universal theorem scope: Every integer \\(N\ge2\\), with every modulus or prime satisfying the indicated bound.

The anchor distinction and signature distinction are independent. A factorial and a primorial both have Full Modular Signatures and Prime Modular Signatures.

## 4. Factorial–primorial decomposition: the exact HPC coordinate system

The next important identity connects the two anchors.

Let

\\[ A_N=N!, \qquad W_N=N^\\#. \\]

Every prime factor of \\(N!\\) appears in \\(W_N\\). Therefore \\(W_N\mid A_N\\).

Define the smooth-depth multiplier

\\[ \boxed{ \Gamma_N=\frac{A_N}{W_N}. } \\]

The factorial can then be decomposed as

\\[ \boxed{ N!=\Gamma_NW_N. } \\]

### 4.1 Prime-power meaning of \\(\Gamma_N\\)

Legendre's formula gives the exponent of a prime \\(p\\) in a factorial:

\\[ \boxed{ v_p(N!) = \sum\_{j\ge1} \left\lfloor\frac{N}{p^j}\right\rfloor. } \\]

Because the primorial contains each included prime once,

\\[ \boxed{ \Gamma_N = \prod\_{p\le N} p^{v_p(N!)-1}. } \\]

Thus the primorial describes the distinct-prime support, while \\(\Gamma_N\\) describes its additional multiplicity.

Both are exact arithmetic components of the factorial.

### 4.2 Numerical examples

| \\(N\\) | Factorial \\(A_N\\) | Primorial \\(W_N\\) | Smooth depth \\(\Gamma_N\\) | Minimal full reset \\(L_N\\) |
| ------- | ------------------- | ------------------- | --------------------------- | ---------------------------- |
| 5       | 120                 | 30                  | 4                           | 60                           |
| 6       | 720                 | 30                  | 24                          | 60                           |
| 7       | 5,040               | 210                 | 24                          | 420                          |
| 8       | 40,320              | 210                 | 192                         | 840                          |
| 10      | 3,628,800           | 210                 | 17,280                      | 2,520                        |
| 11      | 39,916,800          | 2,310               | 17,280                      | 27,720                       |

An important theorem follows from the transition \\(N\mapsto N+1\\):

\\[ \boxed{ \Gamma\_{N+1}= \begin{cases} \Gamma_N,&N+1\text{ prime},\\\ (N+1)\Gamma_N,&N+1\text{ composite}. \end{cases} } \\]

This identity holds for every \\(N\ge2\\).

When the next integer is prime, the new factorial factor enters the primorial support. When it is composite, the new factor increases the smooth depth.

This is useful for predicting when the Wave changes its modular support and when it increases only its number of copies.

### 4.3 The full factorial Prefix

Every position \\(u\\) inside the factorial interval

\\[ 0\le u\<A_N \\]

has a unique decomposition

\\[ \boxed{ u=cW_N+a, } \\]

where

\\[ 0\le c<\Gamma_N, \qquad 0\le a\<W_N. \\]

For prime-compatible positions, impose

\\[ \gcd(a,W_N)=1. \\]

The resulting Prefix-safe set is

\\[ \boxed{ \mathcal P_N= \\{cW_N+a: 0\le c<\Gamma_N,\  0\le a\<W_N,\  \gcd(a,W_N)=1\\}. } \\]

Its exact cardinality is

\\[ \boxed{ |\mathcal P_N| = \Gamma_N\varphi(W_N). } \\]

For \\(N=5\\),

\\[ A=120,\quad W=30,\quad\Gamma=4,\quad\varphi(30)=8. \\]

Therefore

\\[ \boxed{|\mathcal P_5|=32.} \\]

For \\(N=7\\),

\\[ A=5040,\quad W=210,\quad\Gamma=24,\quad\varphi(210)=48, \\]

giving

\\[ \boxed{|\mathcal P_7|=1152.} \\]

These are exact finite-set counting identities for every \\(N\\).

### 4.4 Prefix candidates and the actual Prefix-prime bitmap

The computational system can retain two separate layers.

The Prefix candidate set is determined by coprimality with \\(W_N\\).

The actual Prefix-prime bitmap records those positions that are genuinely prime in \\([0,A_N)\\).

For example, at \\(N=7\\), the 1,152 Prefix-safe positions contain 671 primes strictly greater than 7.

The actual prime positions are useful as historical occupancy slots in the Flicker experiments. The full candidate set is useful as the reusable structural support.

Both can be stored using the same full-slot coordinate \\((c,a)\\).

## 5. Modular Wave segments and Lighthouse persistence

Define the factorial Wave segments by

\\[ \boxed{ \mathcal W\_{N,j} = [jA_N,(j+1)A_N) } \\]

for a nonnegative segment index \\(j\\).

A fixed Prefix position \\(u\\) appears in segment \\(j\\) at

\\[ \boxed{ x_j(u)=jA_N+u. } \\]

Substituting the factorial decomposition gives

\\[ \boxed{ x_j(u)=(j\Gamma_N+c)W_N+a. } \\]

This is the coordinate used in C4 Wave and Shear arithmetic.

### 5.1 The permanent lower-prime phase

For every prime \\(p\le N\\),

\\[ p\mid A_N. \\]

Therefore

\\[ \boxed{ x_j(u)\bmod p=u\bmod p=a\bmod p. } \\]

The lower-prime modular state remains constant across every factorial Wave segment.

This is a universal infinite periodicity theorem.

The corresponding Prime PrefixFilter is identical in every segment.

### 5.2 Higher-prime phases

For a prime \\(q>N\\), we have

\\[ \gcd(q,A_N)=1. \\]

Thus

\\[ x_j(u)\bmod q = (jA_N+u)\bmod q \\]

advances by \\(A_N\\) whenever \\(j\\) increases by one.

The higher-prime modular state moves around its residue cycle.

This gives the exact relationship

\\[ \boxed{ \text{Fixed lower-prime phase} + \text{moving external-prime phases} = \text{Wave modular state}. } \\]

The Flicker process measures changes in the realized candidate or owner state caused by those moving phases.

### 5.3 General Wave phase-period theorem

There is a broader rule covering every positive modulus \\(m\\), including composite moduli and prime powers.

For the sequence

\\[ x_j=jA+u, \\]

its residual modulo \\(m\\) has period

\\[ \boxed{ T_m(A)=\frac{m}{\gcd(m,A)}. } \\]

Indeed,

\\[ x\_{j+h}\equiv x_j\pmod m \iff m\mid hA. \\]

The least positive such \\(h\\) is \\(m/\gcd(m,A)\\).

This is a universal theorem.

Its special cases are:

\\[ \boxed{ \begin{aligned} m\mid A&\Rightarrow T_m(A)=1,\\\ \gcd(m,A)=1&\Rightarrow T_m(A)=m. \end{aligned} } \\]

This rule is especially useful for composite-modulus Rays and higher-power fibers.

## 6. Rays: the canonical arithmetic families

In the consolidated 5UP terminology, there are three principal Ray families: quotient-angle Rays, translation/CRT Rays, and derived exponential Rays.

They operate on related coordinates while preserving different arithmetic information.

### 6.1 Quotient-angle Rays

Begin with the QR identity

\\[ X=Qm+r. \\]

Hold \\(Q\\) and \\(r\\) fixed while changing the modulus \\(m\\), with the residual remaining canonical.

This gives a straight-line family

\\[ \boxed{ X(m)=Qm+r. } \\]

In the modulus–integer plane, the slope is

\\[ \boxed{ \frac{\Delta X}{\Delta m}=Q. } \\]

Therefore the quotient \\(Q\\) is a geometric slope.

For example,

\\[ X=2m+1. \\]

The family contains

\\[ 7,\ 9,\ 11,\ 13,\ 15,\ldots \\]

at moduli \\(3,4,5,6,7,\ldots\\).

Every point has QR coordinates

\\[ (Q,r)=(2,1). \\]

The integers vary, while the quotient-angle state remains fixed.

Universal theorem: For all valid moduli on a fixed canonical QR ray, the quotient and residual remain constant, and the integer changes by \\(Q\\) per unit increase in modulus.

### 6.2 Quotient wedges

The quotient formula

\\[ Q=\left\lfloor\frac Xm\right\rfloor \\]

is equivalent to

\\[ \boxed{ Qm\le X<(Q+1)m. } \\]

For each fixed quotient \\(Q\\), this defines a wedge in the modular lattice.

Within the wedge are the parallel Rays

\\[ X=Qm+r. \\]

The zero-residual backbone is

\\[ \boxed{X=Qm.} \\]

This geometrically organizes all integer division states.

### 6.3 Translation/CRT Rays

A translation Ray has the form

\\[ \boxed{ X_k=kP+a. } \\]

For every modulus \\(m\mid P\\),

\\[ \boxed{ X_k\equiv a\pmod m. } \\]

This family preserves a selected phase state as \\(k\\) varies.

For example,

\\[ X_k=30k+7. \\]

Every member satisfies

\\[ X_k\equiv1\pmod2, \\]

\\[ X_k\equiv1\pmod3, \\]

\\[ X_k\equiv2\pmod5. \\]

The corresponding complete-period residue family is exactly determined by the base value \\(a=7\\).

This is the foundation of CRT wheels, primorial Rays, and modular candidate generation.

### 6.4 Paired-safe primorial Rays

For an even target \\(E=2M\\), choose a residue \\(a\\) satisfying

\\[ a\not\equiv0\pmod p, \qquad a\not\equiv E\pmod p \\]

for every selected prime \\(p\le N\\).

Define

\\[ \boxed{ X_k=kW_N+a. } \\]

Then both endpoint residues remain safe relative to the selected primes:

\\[ X_k\not\equiv0\pmod p, \\]

\\[ E-X_k\not\equiv0\pmod p. \\]

This follows immediately from \\(W_N\equiv0\pmod p\\).

CRT gives the exact local existence and periodic count of these classes. Each eligible class gives an infinite arithmetic progression, while the physical Goldbach interval selects the appropriate finite segment.

This distinction connects infinite modular Rays to finite physical candidate spaces.

## 7. The exact next-prime Ray rule

Let \\(p\\) be the first prime strictly greater than \\(N\\).

For a fixed full Prefix position \\(u\\),

\\[ x_j(u)=jN!+u. \\]

Because \\(p\\) is coprime to \\(N!\\), an inverse exists:

\\[ (N!)^{-1}\pmod p. \\]

The strike condition is

\\[ p\mid jN!+u. \\]

Multiplying by the inverse gives

\\[ \boxed{ j\equiv-u(N!)^{-1}\pmod p. } \\]

Thus every full Prefix slot has exactly one raw strike phase per \\(p\\)-segment cycle.

### 7.1 Infinite return theorem

For every integer \\(j\\),

\\[ \boxed{ p\mid x_j(u) \iff p\mid x\_{j+p}(u). } \\]

The return period is exactly \\(p\\).

This holds for every first external prime and every full Prefix slot.

### 7.2 First-owner interpretation

Suppose \\(u\\) is Prefix-safe and the external prime \\(p\\) properly divides \\(x_j(u)\\).

Every prime at most \\(N\\) has already been excluded by Prefix safety.

By definition of the next prime, \\(p\\) is the least remaining eligible prime.

Therefore

\\[ \boxed{ \operatorname{LPF}(x_j(u))=p. } \\]

For this first external stage, the proper strike is also the first-owner strike.

At higher external stages, the owner condition incorporates the complete lower-prime exclusion inventory.

### 7.3 The \\(10!\rightarrow11!\\) transition

This is a particularly clean example.

\\[ 10!=3,628,800, \qquad 10^\\#=210, \qquad \Gamma\_{10}=17,280. \\]

The next prime is 11, and

\\[ \boxed{11\cdot10!=11!.} \\]

At that transition,

\\[ W\_{11}=11W\_{10}=2310, \\]

while

\\[ \boxed{\Gamma\_{11}=\Gamma\_{10}=17,280.} \\]

The external 11-phase becomes part of the permanent primorial support, while the smooth-depth multiplier remains unchanged.

This is a universal structural relationship for a prime transition \\(N\mapsto N+1\\), illustrated here by the October next-prime cycle experiments.

## 8. Multi-prime Ray returns

Let the consecutive external primes be

\\[ p_1\<p_2<\cdots\<p_k. \\]

Define

\\[ \boxed{ H_k=\prod\_{i=1}^k p_i. } \\]

For every \\(i\le k\\),

\\[ p_i\mid H_k. \\]

Therefore all selected raw prime-strike patterns return under

\\[ \boxed{j\mapsto j+H_k.} \\]

For example, using the primes 11, 13, and 17,

\\[ H_3=11\cdot13\cdot17=2431. \\]

The complete three-prime residual state returns after 2,431 factorial segments.

Universal status: Exact for every finite collection of external primes and every integral segment index.

The first-owner return theorem uses the additional properness and all-smaller-prime conditions. In the finite experiments, those conditions were handled explicitly by the owner-mask and physical-window layers.

The October multi-prime audit verified the phase-return behavior at bounded configurations, including the \\(N=10\\) controls.

## 9. Shears: moving between modular geometries

Shears connect the quotient-angle interpretation with divisor geometry and additive complementary geometry.

### 9.1 Difference Shear

Consider

\\[ \boxed{X-m=C.} \\]

For each modulus \\(m\\),

\\[ X=m+C. \\]

The QR state is

\\[ \boxed{ \operatorname{QR}\_m(m+C) = \left( 1+\left\lfloor\frac Cm\right\rfloor,\\, C\bmod m \right). } \\]

The residual is zero precisely when

\\[ \boxed{m\mid C.} \\]

Thus the Difference Shear exposes the divisor structure of the invariant \\(C\\).

For composite \\(C\\), the first proper prime zero occurs at

\\[ \boxed{m=\operatorname{LPF}(C).} \\]

At a zero cell,

\\[ Q-1=\frac Cm, \\]

so the quotient also records the complementary factor.

This is the arithmetic core of the Diagonal Zero Trace interpretation.

### 9.2 Local QR Shear law

Suppose the current cell is

\\[ X=Qm+r. \\]

Move along the diagonal by

\\[ (X,m)\mapsto(X+1,m+1). \\]

Within the same quotient band \\(Q\\), the next residual is

\\[ \boxed{ r'=r-(Q-1). } \\]

Therefore

\\[ \boxed{\Delta r=-(Q-1).} \\]

At \\(Q=1\\), the residual stays constant. At \\(Q=2\\), it decreases by one per diagonal step. At \\(Q=3\\), it decreases by two.

The quotient controls the local Shear velocity, while the residual records the changing phase.

### 9.3 Sum Shear

For a fixed even target \\(E\\), define

\\[ \boxed{X+m=E.} \\]

This is the additive-complement Shear.

It gives the relationship

\\[ m=E-X. \\]

For a Goldbach pair,

\\[ E=P_1+P_2, \\]

each prime determines the other through this constant-sum geometry.

This connects the modular lattice directly to MUR and midpoint/radius arithmetic.

### 9.4 Factorial-reflected diagonal invariant

Let

\\[ A=N! \\]

and choose a starting modulus \\(p\\).

The Difference Shear through \\((A,p)\\) is

\\[ X=A+(m-p). \\]

Its invariant is

\\[ X-m=A-p. \\]

Within the Lighthouse band \\(p\le m\le N\\),

\\[ A\bmod m=0. \\]

Thus

\\[ r_m=(-p)\bmod m. \\]

For \\(p\le m\le N\\),

\\[ \boxed{r_m=m-p.} \\]

Equivalently,

\\[ \boxed{m-r_m=p.} \\]

This is the Factorial Lighthouse reflected-residual invariant.

For a concrete example, choose \\(A=120\\) and \\(p=3\\).

| Modulus \\(m\\) | Shear integer \\(X=120+(m-3)\\) | Residual \\(X\bmod m\\) |
| --------------- | ------------------------------- | ----------------------- |
| 3               | 120                             | 0                       |
| 4               | 121                             | 1                       |
| 5               | 122                             | 2                       |

The source label \\(p=3\\) is recovered from

\\[ m-r_m=3 \\]

at every position.

Universal theorem: This holds for every factorial anchor \\(N!\\), every integer source modulus \\(p\\), and every \\(m\\) in the indicated Lighthouse band.

## 10. Goldbach Rays and Shears

For

\\[ E=2M \\]

and radius \\(R\\), define the complementary endpoints

\\[ P_1=M+R,\qquad P_2=M-R. \\]

Their modular residuals satisfy

\\[ \boxed{ P_1\bmod q\equiv M+R\pmod q, } \\]

\\[ \boxed{ P_2\bmod q\equiv M-R\pmod q. } \\]

Therefore

\\[ \boxed{ (P_1\bmod q)+(P_2\bmod q) \equiv E\pmod q. } \\]

This complementary reciprocity holds for every prime modulus, every even target, and every integer radius.

### 10.1 Reflected prime-zero classes

For a prime \\(q\\),

\\[ q\mid P_1 \iff R\equiv-M\pmod q, \\]

and

\\[ q\mid P_2 \iff R\equiv M\pmod q. \\]

Thus the two endpoint strike classes are

\\[ \boxed{R\equiv\pm M\pmod q.} \\]

For odd \\(q\\), their combined cardinality is

\\[ \boxed{ \nu_q(E)= \begin{cases} 1,&q\mid M,\\\ 2,&q\nmid M. \end{cases} } \\]

This is the exact distinction between collapsed and distinct reflected prime shadows.

### 10.2 CRT Goldbach capacity

For a finite prime support through \\(D\\), let

\\[ W_D=\prod\_{q\le D}q. \\]

Define the residue-safe set

\\[ S_D(M) = \\{R\bmod W_D: R\not\equiv\pm M\pmod q \text{ for all }q\le D\\}. \\]

CRT gives

\\[ \boxed{ |S_D(M)| = \prod\_{q\le D}(q-\nu_q(E)). } \\]

Its exact complete-period density is

\\[ \boxed{ \delta_D(E) = \prod\_{q\le D} \left(1-\frac{\nu_q(E)}q\right). } \\]

These formulas are valid for every even target and every finite prime support.

They provide the source of the modular-mask and first-owner capacity calculations.

### 10.3 The special quotient-\\(1\\) Goldbach Ray

If the larger endpoint satisfies

\\[ P_1>\frac E2, \\]

then

\\[ E=P_1+P_2 \\]

has quotient/remainder representation

\\[ \boxed{ \operatorname{QR}\_{P_1}(E)=(1,P_2). } \\]

For example,

\\[ 30=17+13. \\]

Using modulus 17,

\\[ \boxed{\operatorname{QR}\_{17}(30)=(1,13).} \\]

The complementary endpoint appears directly as the residual.

This provides an exact arithmetic correspondence between the \\(Q=1\\) quotient-angle band and additive prime-pair geometry.

## 11. Reflected MUR Wave transport

The factorial Lighthouse also has a direct reflected-pair interpretation.

Let \\(A=N!\\), let \\(E\\) be fixed, and define

\\[ L_j(r)=jA+r, \\]

\\[ U_j(r)=E-jA-r. \\]

Their sum is constant:

\\[ \boxed{L_j(r)+U_j(r)=E.} \\]

For any modulus \\(m\mid A\\),

\\[ L_j(r)\bmod m=r\bmod m, \\]

\\[ U_j(r)\bmod m=(E-r)\bmod m. \\]

The quotient coordinates satisfy

\\[ \boxed{ Q_m(L_j) = Q_m(r)+j\frac Am, } \\]

\\[ \boxed{ Q_m(U_j) = Q_m(E-r)-j\frac Am. } \\]

Thus an inward reflected Wave step increases the left quotient and decreases the right quotient by the same amount.

The lower modular residuals stay fixed.

External primes \\(q\nmid A\\) contribute the changing higher-prime phases.

This produces an exact relationship between Lighthouse synchronization, MUR reflection, opposing quotient Shears, and higher-prime Flicker.

## 12. C4 SignedQR and Shear computation

The C4 Lean checkpoint gives a formal interface for these operations.

The signed Wave value is

\\[ \boxed{ X=(j\Gamma+t)W+a. } \\]

Its modular coordinate is

\\[ \operatorname{QR}\_q(X). \\]

For coprime \\(q,W\\), take a Bézout certificate

\\[ Wu+qv=1. \\]

Let

\\[ B=j\Gamma W+a. \\]

The inverse residual phase is

\\[ \boxed{ t_0=(u(\rho-B))\bmod q. } \\]

Every member of the same residual fiber has

\\[ \boxed{t=t_0+kq.} \\]

The quotient advances by

\\[ \boxed{Q=Q_0+kW,} \\]

where

\\[ Q_0= -v(\rho-B) -W\left\lfloor\frac{u(\rho-B)}q\right\rfloor. \\]

C4 also supplies exact segment transport:

\\[ \boxed{ (j,t)\mapsto(j+h,t-h\Gamma). } \\]

This preserves the represented physical integer.

The corresponding accepted Lean interfaces include `MURHPCSignatureArithmetic.SignedQR`, `MURHPCPairedOwnerCoordinates.ShearWave`, and `MURHPCSignatureArithmetic.ShearBridge`.

The October 6 C4 Fix2 acceptance completed 19 stages and 2,970 Shear checks, alongside the existing owner and finite-query audits.

## 13. Prime-square activation and the Future Layer

A Lighthouse Prefix describes all the small-prime divisibility conditions included in its support.

For an integer \\(X>1\\), define the lower-prime-safe condition

\\[ V_N(X) \iff \gcd(X,N^\\#)=1. \\]

Every composite satisfying \\(V_N(X)\\) has

\\[ \boxed{\operatorname{LPF}(X)>N.} \\]

Since every composite has a prime factor at most \\(\sqrt X\\), the remaining prime obstructions lie in

\\[ \boxed{ N\<q\le\sqrt X. } \\]

This is the Future Layer.

If a lower-prime-safe integer additionally satisfies

\\[ \boxed{X<(N+1)^2,} \\]

then it is prime, provided \\(X>1\\).

The complete square-root frontier therefore supplies an exact primality-certification rule.

### 13.1 First LPF-owner activation

For a prime \\(p\\), the first composite whose least prime factor is \\(p\\) is

\\[ \boxed{p^2.} \\]

The proof is immediate from ordered factorization. Every earlier product \\(pk\\) with \\(2\le k\<p\\) has a smaller prime divisor from \\(k\\).

At \\(p^2\\), the least prime factor is \\(p\\).

This explains why owner stages are naturally activated at prime squares.

The GPF semiprime viewpoint has a different threshold: the first semiprime with greatest prime factor \\(p\\) is \\(2p\\).

Thus the two exact activation rules are

\\[ \boxed{ \begin{aligned} \text{GPF semiprime rail begins at}&\ 2p,\\\ \text{unique LPF composite ownership begins at}&\ p^2. \end{aligned} } \\]

This distinction is important for the HPC owner ledger and the Track C source-capacity calculations.

### 13.2 Delayed activation inside a Lighthouse

Suppose \\(A\\) is a factorial anchor and a new prime \\(p\\) lies in

\\[ A\<p<2A. \\]

Its next positive raw multiple is \\(2p\\), which lies above \\(2A\\).

Its first uniquely LPF-owned composite appears at \\(p^2\\), farther out.

This yields a useful exact delay structure between prime appearance, raw multiples, and unique-owner activation.

The research application is to bound owner arrivals across successive Lighthouse segments.

## 14. The 6±, 5, and 7 modular rules

The modular Rays also recover the familiar prime candidate classes.

Every prime \\(p>3\\) satisfies

\\[ \boxed{p\equiv\pm1\pmod6.} \\]

Write a surviving 2/3-filtered progression as

\\[ X_k=6k+a,\qquad a\in\\{1,5\\}. \\]

For modulus 7,

\\[ 6k+a\equiv0\pmod7 \\]

is equivalent to

\\[ \boxed{k\equiv a\pmod7,} \\]

because \\(6\equiv-1\pmod7\\).

Thus the 7-strike returns every seventh 6-cycle.

For modulus 5,

\\[ 6k+a\equiv k+a\pmod5, \\]

so

\\[ \boxed{k\equiv-a\pmod5.} \\]

The joint 5/7 pattern has period

\\[ \boxed{35} \\]

in the \\(k\\)-coordinate.

These are universal exact modular rules.

They give a direct path from small-prime pair rules \\((2,3)\\), \\((3,5)\\), and \\((5,7)\\) to larger CRT wheels.

## 15. Exponential Rays and vertical factor-depth fibers

The project also has a derived exponential Ray family.

Let

\\[ X_e=MB^e+C. \\]

Modulo \\(m\\),

\\[ x_e=X_e\bmod m. \\]

The recurrence is

\\[ \boxed{ x\_{e+1} \equiv Bx_e+(1-B)C\pmod m. } \\]

After translating by the affine center,

\\[ y_e=x_e-C, \\]

we obtain

\\[ \boxed{y\_{e+1}\equiv By_e\pmod m.} \\]

Thus the exponential Ray is an exact modular orbit.

### 15.1 Multiplicative-order periodicity

Assume \\(p\\) is prime and \\(p\nmid BM\\).

The obstruction equation

\\[ p\mid MB^e+C \\]

becomes

\\[ B^e\equiv-CM^{-1}\pmod p. \\]

Whenever the target belongs to the subgroup generated by \\(B\\), the exponent solutions form a residue class:

\\[ \boxed{ e\equiv e_0 \pmod{\operatorname{ord}\_p(B)}. } \\]

This provides a periodic Ray on the exponent axis.

### 15.2 Exponent depth from the QR tower

For a base \\(B\ge2\\), repeated quotient division satisfies

\\[ \boxed{ Q_B^j(N)= \left\lfloor\frac{N}{B^j}\right\rfloor. } \\]

If

\\[ N=MB^e \\]

with \\(B\nmid M\\), the first \\(e\\) base-\\(B\\) residuals are zero.

Therefore

\\[ \boxed{ e=\max\\{k:B^k\mid N\\}. } \\]

For a composite base

\\[ B=\prod_p p^{a_p}, \\]

the depth can also be recovered through

\\[ \boxed{ e= \min\_{p\mid B} \left\lfloor\frac{v_p(N)}{a_p}\right\rfloor. } \\]

This connects horizontal power-modulus zero fibers with vertical recursive quotient depth.

The arithmetic identities are universal. Their integration into specialized exponential-Ray capacity and compression engines is an active research extension.

### 15.3 Fibonacci and other modular recurrence Rays

A further application is to modular linear recurrences.

For the Fibonacci recurrence,

\\[ F\_{n+2}=F\_{n+1}+F_n, \\]

the pair state

\\[ (F_n,F\_{n+1})\bmod m \\]

evolves in a finite modular state space.

Its transition is invertible, giving an exact periodic sequence for each positive modulus. The resulting period is the Pisano period.

This provides a possible research connection between Fibonacci modular cycles, Ray-return clocks, CRT phase intersections, and exponent-fiber periodicity.

The recurrence-period theorem is universal; its incorporation into the 5UP Ray counting and owner-capacity interfaces is a proposed extension.

## 16. Exact computational applications

The Lighthouse/Ray architecture is particularly valuable for high-performance arithmetic because the mathematical coordinates directly define compact algorithms.

### 16.1 Arithmetic address reconstruction

Represent a physical number through

\\[ \boxed{ X=(j\Gamma+c)W+a. } \\]

A record can store its anchor or period identifier and the small coordinate tuple \\((j,c,a)\\).

Reconstruction uses exact integer multiplication and addition.

### 16.2 Modular-mask reuse

For each modulus \\(m\\), store its phase period

\\[ T_m(A)=\frac{m}{\gcd(A,m)}. \\]

A repeated query can use the stored period and starting phase to determine the residue at any segment index.

This is useful for periodic sieve tables, owner masks, and phase lookup.

### 16.3 Exact finite-prefix cardinality

For a mask of period \\(P\\), let \\(C(P)\\) be the full-period count.

For an interval length \\(n=hP+r\\),

\\[ \boxed{ C(n)=hC(P)+C\_{\rm remainder}(r), } \\]

with the starting phase included in the remainder count.

This converts long repeated interval counting into period arithmetic and a finite prefix lookup.

The accepted C3b `FiniteOwnerPrefix` infrastructure implements the relevant indexed finite-counting approach.

### 16.4 Segment-preserving and physical-moving transforms

The system uses two related transformations with different purposes.

C4 coordinate reparameterization is

\\[ \boxed{ (j,t)\mapsto(j+h,t-h\Gamma). } \\]

It preserves the physical integer.

Physical Wave translation is

\\[ \boxed{ j\mapsto j+h } \\]

while the full slot \\(u\\) is held fixed. It changes the physical integer by \\(hA\\).

The first is useful for canonicalization and coordinate equivalence. The second is useful for Flicker, Ray return, and physical owner progression.

### 16.5 Exact Species and LPF/GPF classification

Zero residual identifies divisibility:

\\[ X\bmod q=0\iff q\mid X. \\]

At a proper zero, the quotient supplies the cofactor.

This supports first-owner identification, semiprime classification, exact prime-power detection, and factor-depth calculations.

For a semiprime \\(X=qr\\), the two corresponding zero-fiber states are

\\[ \boxed{ \operatorname{QR}\_q(X)=(r,0), \qquad \operatorname{QR}\_r(X)=(q,0). } \\]

The two factor coordinates are reflected around the square-root transition.

### 16.6 Compact proof certificates

A Ray or Lighthouse result can be represented by an arithmetic certificate recording the anchor, modulus, residue, period, and relevant Bézout or CRT data.

Its verification is exact integer arithmetic.

This is a natural fit for the 5iBER storage and Lean proof-integration architecture.

## 17. Formal status and remaining development targets

| Mathematical rule                             | Scope                                                                   | Status                                      |
| --------------------------------------------- | ----------------------------------------------------------------------- | ------------------------------------------- |
| \\(X=Qm+r\\) and canonical QR uniqueness      | All integers, positive modulus                                          | Universal; C4 Lean-accepted                 |
| Full Modular Signature reconstruction         | Every complete QR cell                                                  | Universal arithmetic identity               |
| Universal Zero Anchor                         | Every positive modulus                                                  | Universal                                   |
| Factorial Lighthouse \\(m\mid N!\\)           | Every \\(1\le m\le N\\)                                                 | Universal                                   |
| Minimal full reset \\(L_N\\)                  | Every \\(N\ge2\\)                                                       | Universal                                   |
| Primorial prime-zero spine                    | Every included prime                                                    | Universal                                   |
| \\(N!=\Gamma_NW_N\\)                          | Every \\(N\ge2\\)                                                       | Universal                                   |
| Smooth-depth transition rule                  | Every \\(N\ge2\\)                                                       | Universal                                   |
| Full Prefix cardinality                       | Every factorial Prefix                                                  | Universal finite-set identity               |
| General Wave period \\(m/\gcd(m,A)\\)         | Every positive modulus                                                  | Universal                                   |
| Quotient-angle Ray                            | Every valid canonical QR family                                         | Universal                                   |
| Translation/CRT Ray                           | Every common-period translation                                         | Universal                                   |
| Difference and Sum Shears                     | Every valid integer coordinate                                          | Universal                                   |
| Factorial reflected residual \\(m-r_m=p\\)    | \\(p\le m\le N\\)                                                       | Universal                                   |
| Next-prime raw phase and return               | Every full Prefix slot, every eligible segment                          | Universal                                   |
| Multi-prime raw return                        | Every finite external-prime support                                     | Universal                                   |
| Proper first-owner return                     | Complete eligible lower-prime inventory, properness and physical bounds | Exact conditioned structure; bounded audits |
| Goldbach reflected classes \\(R\equiv\pm M\\) | Every even target, every prime                                          | Universal                                   |
| CRT Goldbach-safe residue count               | Every finite prime support                                              | Universal                                   |
| First LPF composite at \\(p^2\\)              | Every prime \\(p\\)                                                     | Universal                                   |
| Signed Shear inverse phase and quotient fiber | Bézout-compatible integer coordinates                                   | C4 Lean-accepted                            |
| Exponential modular recurrence                | Every valid base/modulus                                                | Universal                                   |
| Exponent obstruction periodicity              | Multiplicative-order subgroup conditions                                | Universal                                   |
| Lighthouse owner-capacity continuance         | Arbitrary successive physical windows                                   | Active theorem target                       |
| Exponential-Ray capacity compression          | Finite owner/factor populations                                         | Proposed formal extension                   |

The next research targets are especially concrete.

A Lighthouse persistence theorem would quantify owner activation across consecutive Wave segments. A Ray-survival capacity theorem would convert the finite CRT-safe classes into a sufficient strict survivor count after all relevant owner stages. A reflected MUR Shear bound would exploit the opposing quotient movements of the complementary endpoints. An exponential-Ray compression theorem could reuse multiplicative-order phases to count some obstruction families with shorter periodic descriptions.

These extensions fit the current exact counting, Shear, PrefixMask, and first-owner infrastructure.

## 18. Unified interpretation

The full theory can be condensed into the following sequence:

\\[ \boxed{ \text{Universal Zero Anchor} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Factorial / Primorial Lighthouse} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Full-slot coordinates }(j,c,a) } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Quotient, Translation, and Exponential Rays} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Difference, Sum, and MUR Shears} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{CRT masks, zero fibers, and owner stages} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Exact finite-prefix capacity and Flicker} } \\]

The central achievement is that these are all different arithmetic views of a shared modular state.

The factorial supplies a full lower-modulus reset. The primorial supplies the compact prime-support period. Rays express preserved modular relationships. Shears transform the coordinate view. C3b and C4 provide accepted interfaces for exact finite queries and signed coordinate arithmetic.

Together, they provide a strong arithmetic foundation for computing and proving exact modular population identities over arbitrary integer ranges, with the next proof objective being a strict owner-capacity bound that persists through the complete moving Future Layer.

The two most directly relevant project references are the [Lighthouses, Rays, and Shears consolidated research reference](https://drive.google.com/file/d/1wCuitHP3QuCSDQe7HtyX-LZeSbhkN9T6/view?utm_source=chatgpt.com) and the [Next-Prime Cycle and Multi-Prime Return research update](https://drive.google.com/file/d/1WhaeKml6sTFAqisu3OTeK-WJyT44LEAF/view?utm_source=chatgpt.com).
