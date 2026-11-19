The 5UP Native Prime Generator: What It Does and Why It Matters
Our Native Prime Generator is one of the foundational components of the 5UP-MUR research program. Its significance goes beyond identifying prime numbers.

The central idea is that we can construct and recognize primes from the arithmetic structure of the number line itself, while preserving the information about how composites are formed and eliminated.

That gives us something more useful for Goldbach research than a simple list of primes: a structured representation of prime formation, composite ownership, modular interference, and factorization.

I've located the FiberSpace-Oct27_ES-RH-V5 kernel on Google Drive and examined its UnitProgression, FactorialDerivedGenerators, and PrimeEX sources, along with our Wave Segment Generator handoff.

There are three closely connected mechanisms worth distinguishing:
1. Arithmetic prime generation: producing the next prime using divisibility pulses and the first surviving offset.
2. Native first-owner generation: constructing the primes within a finite interval through composite ownership and square-root survival.
3. PrimeEX: retaining the quotient, remainder, and exponent information associated with primes and their factors.
Together, these let us treat primes as part of a mathematical procession rather than merely as numbers that pass a primality test.
1. The underlying principle: primes emerge from composite structure
Recall our original 5UP Unit Procession:
\[
(X,Y,Z)=\left(N,\operatorname{LPF}(N),\frac{N}{\operatorname{LPF}(N)}\right)
\]

A prime has coordinates \((p,p,1)\). A composite has a nontrivial factorization, so its cofactor is greater than one.
Examples in the Unit Procession
Prime 7

7 × 1 — a line


Composite 15

3 × 5 — a rectangle



Each dot represents one unit. The factor dimensions reveal the distinction between prime and composite structure.
The important relationship is:
\[
\boxed{N\ge2:\quad N\text{ is prime}\iff Z(N)=1}
\]

This equivalence is formalized in UnitProgression.lean as isUnit_inv_iff_prime.

It gives our kernel a rigorous connection between the geometric representation and standard mathematical primality.

But our research takes the idea further: instead of testing every number independently, we study how the existing primes generate the composite structure around the next prime.
2. How the native arithmetic prime generator works
The arithmetic generator in our Wave Segment research uses an exact divisibility pulse.

Suppose we know all primes through \(p\), and want to find the next one.

For each candidate \(m=p+d\), define:
\[
B_r(m)=\left\lfloor\frac{m}{r}\right\rfloor-
\left\lfloor\frac{m-1}{r}\right\rfloor
\]

This pulse is 1 precisely when \(r\) divides \(m\), and 0 otherwise.

We combine the pulses from all known primes \(r\le p\):
\[
\boxed{S_p(d)=\prod_{r\le p,\ r\text{ prime}}(1-B_r(p+d))}
\]

If any existing prime divides the candidate, the product becomes zero. If none does, the product remains one.

For \(p\ge3\) and \(1\le d<p\), this detects primality exactly. The square-root divisor theorem establishes that any composite candidate in this interval must have a prime divisor among our known primes.
Example: generating the prime after 7

Known prime generators: 2, 3, 5, 7
Candidate	Divisibility pulse	Survival
8	2	Eliminated
9	3	Eliminated
10	2, 5	Eliminated
11	None	Prime

First surviving candidate = 11

The generator uses a first-survivor selector \(J_p(d)\), which equals one at the first surviving offset and zero elsewhere. This gives:
\[
\boxed{p_{\text{next}}=p+\sum_{d=1}^{p-1}dJ_p(d)}
\]

The mathematical handoff proves the required arithmetic identities and identifies the Lean bridge needed to connect this construction to the actual successor-prime function.

Source: 5UP Wave Segment Generator — Mathematical Handoff.
3. What the kernel has formalized natively
The current V5 snapshot contains a complementary, particularly important construction in FactorialDerivedGenerators.lean.

Instead of starting with a list filtered by Nat.Prime, it starts with first ownership.

A number \(m\) belongs to the first-owner layer of \(d\) when \(d\ge2\) divides \(m\), and no smaller integer at least 2 divides \(m\).

This produces unique, disjoint owner layers.

The derived generator set is:
\[
G(n)=L(n)\cup H(n)
\]

where \(L(n)\) consists of nonempty first-owner stages up to \(\sqrt n\), and \(H(n)\) consists of surviving integers above the square-root boundary.

The kernel source contains the theorem:
theorem derivedGenerators_eq_standardPrimeSet (n : ℕ) :
    derivedGenerators n = standardPrimeSet n


That is a major structural result: the native ownership-and-survival construction yields exactly the finite set of primes through \(n\).

The source also proves equality of their products, preserving primorial arithmetic.

Source: FactorialDerivedGenerators.lean

This is why preserving native definitions matters. The constructed set is mathematically equivalent to a conventional prime set, but its derivation records the owner stages and survivor geometry that our further research uses.
4. Why PrimeEX makes the generator more powerful
A conventional primality result tells us whether 72 is prime. PrimeEX tells us considerably more about 72.
\[
72=2^3\cdot3^2
\]

Its native prime support is \(S(72)=\{2,3\}\). Its exponent profile records \((2,3)\) and \((3,2)\).

That gives:
\[
\omega_5(72)=2,\qquad \Omega_5(72)=5
\]

and exponent excess:
\[
\xi_5(72)=\Omega_5(72)-\omega_5(72)=3
\]

These values are different kinds of information: how many distinct prime generators participate, how much total multiplicative depth they create, and how much repeated-prime structure is present.

In the V5 PrimeEX source, PEX8_PrimeEXDepthCertified.lean establishes exact recursive depth:
\[
\operatorname{eDepth}(N,p)=e
\iff
p^e\mid N\ \land\ p^{e+1}\nmid N
\]

for the supported positive-number domain, with the executable return represented as some e.

This is how we connect the native modular quotient tower to the native exponent ledger, using nativePrimeSupport and nativeExponentValue.

Source: PEX8_PrimeEXDepthCertified.lean.
5. How it is being used toward Goldbach
Native prime generation and first ownership

Exact prime-source and composite-owner structure


PrimeEX and Exact Species

Prime support, exponent depth, semiprimes, squares and higher composites


Primorial and factorial wave segments

CRT phases, repeating modular strikes and first-owner transitions


MUR and Goldbach countercase analysis

Exact mirrored endpoint intersections, occupancy, exclusion and survivor counts


For an even target \(2M\), we examine reflected endpoints:
\[
P_1=M-R,\qquad P_2=M+R
\]

The goal is to establish a radius \(R\) at which both endpoints survive as primes.

The native generator contributes the exact prime structure. PrimeEX identifies composite species and their exponent owners. The modular procession supplies periodic obstructions, and MUR mass-sums the relevant sets to determine the surviving population.

Our Track A, B, C, BC, and F developments apply these structures to different parts of the counting and obstruction problem.

One additional benefit is that primorial wave transitions can be constructed through replication and strikes. For example, advancing from the wheel modulo 30 to modulo 210 gives 56 replicated positions, eight newly struck positions, and 48 survivors. These are coprime candidates; subsequent owner and square-root conditions determine which are actually prime.
6. The distinction I want to preserve
The source review shows two levels of completion. The V5 kernel contains the formal first-owner generator equality and the PrimeEX exponent-depth bridge. The arithmetic next-prime pulse and the full Wave Segment Generator are described in the research handoff, which explicitly identifies further Lean connection obligations.

We should preserve both mechanisms, rather than reducing all prime-related operations to Nat.Prime. The standard predicate remains useful as a certified equivalence target; the native construction retains our mathematical associations.

------------------------------

# **PrimeEX — Complete Mathematical and Modular Analysis**

5UP–MUR–Space | Native Lean Kernel | PrimeEX PEX1–PEX8 | Exact Species | 5iBER | OMC

## **1. What PrimeEX actually is**

**PrimeEX is our extended modular-signature system that records the arithmetic structure of an integer at a selected modulus, including its quotient, residual phase, repeated quotient structure, exact power-divisibility depth, and exponent-height boundary.**

Its central purpose within 5UP is to preserve the arithmetic information needed to reconstruct an integer, identify its prime contributors, classify its multiplicative species, and track those structures through modular processions and Goldbach reflections.

There are three levels of representation:

| Representation                | Mathematical content                                                                                    |
| ----------------------------- | ------------------------------------------------------------------------------------------------------- |
| Full Modular Signature (FMS)  | Quotient and remainder at every selected integer modulus                                                |
| Prime Modular Signature (PMS) | Quotient and remainder restricted to prime moduli                                                       |
| PrimeEX                       | Extended quotient/residual coordinates, exponent depth, and height information at each selected modulus |

PrimeEX applies to any integer modulus \\(x\ge2\\). Its prime-indexed projection supplies the exact valuations associated with prime factorization.

The original 5UP architecture remains central:

\\[ \boxed{\text{PrimeEX}\longrightarrow\text{Prime support and exponents}\longrightarrow\text{Exact Species}} \\]

LPF ownership, GPF boundaries, factorial/primorial anchors, OMC, and the mirrored Goldbach coordinates are connected arithmetic views of this information.

### **Source and evidence classifications**

I have reviewed the PEX1–PEX8 source files in the `FiberSpace-Oct27_ES-RH-V5` snapshot, the Track F native exponent source, and the project's dedicated PrimeEX mathematical handoffs.

Throughout this explanation, I use four classifications.

| Classification                      | Meaning                                                                                                       |
| ----------------------------------- | ------------------------------------------------------------------------------------------------------------- |
| **Lean source theorem — universal** | A theorem with a supplied Lean proof, quantified over all inputs satisfying its hypotheses                    |
| **Arithmetic identity — universal** | A mathematical equality or equivalence established by a general argument for all admissible inputs            |
| **Finite certified result**         | A calculation, exact census, or computational verification over its stated finite domain                      |
| **Proposed integration**            | An established arithmetic relationship or research construction with a planned Lean connection or application |

The distinction lets us identify both the mathematical results established to infinity and the specific source interfaces already available in the kernel.

The primary source inventory is the [K02-001 Modular Signatures and PrimeEX source review](https://drive.google.com/file/d/1H9QriggN8wJ6y6ND3CU0cLKuMKZxXW9x/view?utm_source=chatgpt.com). It audits 11 Lean files, including PEX1–PEX8, and records 91 named theorem declarations and 22 proved examples. The newer V5 snapshot retains the corresponding PEX source modules.

## **2. The six PrimeEX fields**

For a natural number \\(N\\), and a modulus \\(x\ge2\\), define:

\\[ \boxed{\operatorname{PrimeEX}(N,x)=(Q,r,eQ,er,eDepth,eMax)} \\]

The fields are:

| Field        | Exact definition             | Mathematical interpretation     |
| ------------ | ---------------------------- | ------------------------------- |
| \\(Q\\)      | \\(\lfloor N/x\rfloor\\)     | First quotient                  |
| \\(r\\)      | \\(N\bmod x\\)               | First residual or modular phase |
| \\(eQ\\)     | \\(\lfloor Q/x\rfloor\\)     | Second quotient                 |
| \\(er\\)     | \\(Q\bmod x\\)               | Second residual                 |
| \\(eDepth\\) | \\(\max\\{e:x^e\mid N\\}\\)  | Exact power-divisibility depth  |
| \\(eMax\\)   | \\(\lfloor\log_x N\rfloor\\) | Integer height ceiling          |

The depth and height fields are defined for \\(N>0,\ x\ge2\\). The Lean API uses `Option ℕ`: valid results return `some e`, while the designated zero-input and bases 0 and 1 return `none`.

Two important distinctions:

`eQ`**&#x20;is the second quotient.** The exact exponent is `eDepth`.

`eDepth`**&#x20;and&#x20;**`eMax`**&#x20;describe different properties.** Depth counts exact repeated divisibility; height measures the largest power of the base within the integer's magnitude.

### **Worked example:&#x20;**\\(N=360\\)

\\[ 360=2^3\cdot3^2\cdot5 \\]

PrimeEX rows for selected moduli

| x | Q   | r | eQ | er | Depth | Max |
| - | --- | - | -- | -- | ----- | --- |
| 2 | 180 | 0 | 90 | 0  | 3     | 8   |
| 3 | 120 | 0 | 40 | 0  | 2     | 5   |
| 4 | 90  | 0 | 22 | 2  | 1     | 4   |
| 5 | 72  | 0 | 14 | 2  | 1     | 3   |
| 6 | 60  | 0 | 10 | 0  | 2     | 3   |
| 7 | 51  | 3 | 7  | 2  | 0     | 3   |

All values are exact integer calculations. The Depth and Max columns show the numerical values contained in the valid `some` results.

Look especially at \\(x=6\\):

\\[ 360=6^2\cdot10,\qquad 360=6^3+144 \\]

Therefore:

\\[ eDepth(360,6)=2,\qquad eMax(360,6)=3 \\]

PrimeEX tells us that 360 contains two complete factors of 6, while its magnitude reaches the \\(6^3\\) scale.

At prime modulus 2:

\\[ eDepth(360,2)=3 \\]

At prime modulus 3:

\\[ eDepth(360,3)=2 \\]

These prime-indexed values reconstruct the exact exponent profile of 360.

## **3. The first fundamental theorem: PrimeEX reconstructs the integer exactly**

Start with Euclidean division:

\\[ N=xQ+r \\]

Then divide the first quotient again:

\\[ Q=xeQ+er \\]

Substituting gives:

\\[ \boxed{N=x^2eQ+x\\,er+r} \\]

This is the principal PEX2 reconstruction theorem.

For example, with \\(N=360,\ x=4\\):

\\[ 360=4^2(22)+4(2)+0=352+8 \\]

The four original fields are sufficient to reconstruct the complete integer.

The theorem holds for every natural \\(N\\) and every natural modulus under Lean's total division conventions. The canonical residual bounds hold for positive moduli.

### **Lean source theorems**

`PEX2_PrimeEXAlgebra.lean` contains:

- `decode_encode`
- `reconstruct`
- `encode_injective`
- `residual_bounds`
- `quotient_reconstruct`

These establish exact reconstruction, injectivity and canonical residual behavior.

**Scope: universal arithmetic, established in Lean source.**

This is important because PrimeEX can be transported among modulus systems while retaining the original integer's identity.

## **4. The second fundamental theorem: repeated zero residuals identify exact powers**

PrimeEX extends beyond two quotient levels by using the native recursive quotient procession.

Define:

\\[ T_0=N,\qquad T\_{j+1}=\left\lfloor\frac{T_j}{x}\right\rfloor \\]

and residuals:

\\[ \rho_j=T_j\bmod x \\]

The first two levels are precisely:

\\[ T_1=Q,\quad \rho_0=r,\quad T_2=eQ,\quad \rho_1=er \\]

A zero residual at the first level means:

\\[ \boxed{r=0\iff x\mid N} \\]

Two consecutive zero residuals mean:

\\[ \boxed{r=0\land er=0\iff x^2\mid N} \\]

For arbitrary depth \\(e\\), the certified exact frontier is:

\\[ \boxed{ eDepth(N,x)=e \iff \begin{cases} N\bmod x^e=0,\\\ N\bmod x^{e+1}>0 \end{cases}} \\]

Here the displayed \\(e\\) is the numerical value inside `some e`.

This identity means the quotient procession contains exactly \\(e\\) initial zero residuals, followed by a positive stopping residual.

### **Example: 72 at modulus 2**

Repeated quotient procession

## **72**

Start

## **36**

Zero

## **18**

Zero

## **9**

Stop

\\[ 72\div2=36,\quad36\div2=18,\quad18\div2=9 \\]

Three zero residual levels give \\(eDepth(72,2)=3\\). The stopping carrier 9 has residual 1 modulo 2.

### **Certified Lean result**

`PEX8_PrimeEXDepthCertified.lean` proves the executable `depthWalk` calculation agrees exactly with `FiveUP.HasExactScaleDepth`.

Its principal theorem is:

`eDepth_eq_some_iff_pow_dvd`

The theorem applies to every positive integer \\(N\\), for every base \\(x\ge2\\), including composite bases.

`PEX5_PrimeEXPrimeArithmetic.lean` additionally establishes uniqueness of prime-indexed exact depth and certifies pure prime powers.

**Scope: universal arithmetic, established in Lean source for all positive integers and admissible bases.**

This is the foundation for our native PrimeEX exponent analysis.

## **5. The third fundamental theorem: exponent depth and height are exact integer quantities**

For \\(N>0\\) and \\(x\ge2\\), PrimeEX has two related measurements.

The first is the exact divisibility depth:

\\[ d_x(N)=eDepth(N,x) \\]

The second is the integer logarithmic height:

\\[ h_x(N)=eMax(N,x) \\]

They satisfy:

\\[ \boxed{x^{d_x(N)}\le N} \\]

and:

\\[ \boxed{x^{h_x(N)}\le N\<x^{h_x(N)+1}} \\]

Therefore:

\\[ \boxed{0\le d_x(N)\le h_x(N)} \\]

### **What this means geometrically**

The depth is the number of complete \\(x\\)-factor layers within the number.

The height is the number of \\(x\\)-scale magnitude layers required to reach the number.

For \\(N=360,\ x=2\\):

\\[ d_2(360)=3,\qquad h_2(360)=8 \\]

The exact exponent information says \\(2^3\\) divides 360. The height information says:

\\[ 2^8\le360<2^9 \\]

We can therefore use `eMax` as a finite search ceiling when processing quotient towers or exponent strata.

**Proof status:** `PEX8.eMax_eq_natLog` and `BoundedDepthESR2.height_power_bracket` establish the integer-log identities in Lean source. The depth-height comparison follows from the exact power certificate and the logarithmic bracket for all admissible inputs.

### **Composite-base depth: a general PrimeEX identity**

Suppose:

\\[ x=\prod\_{p\mid x}p^{a_p}, \qquad N=\prod_p p^{e_p} \\]

For positive \\(N\\) and \\(x\ge2\\):

\\[ \boxed{ d_x(N)=\min\_{p\mid x} \left\lfloor\frac{e_p}{a_p}\right\rfloor } \\]

This is important because it connects PrimeEX rows at composite moduli to the prime-indexed exponent profile.

For \\(360=2^3 3^2 5\\), take \\(x=6=2\cdot3\\):

\\[ d_6(360)=\min(3,2)=2 \\]

For \\(x=12=2^2\cdot3\\):

\\[ d\_{12}(360)=\min\left(\left\lfloor\frac32\right\rfloor,2\right)=1 \\]

The proof follows directly from the condition \\(x^j\mid N\\), which is equivalent to \\(ja_p\le e_p\\) for every prime dividing \\(x\\).

**Scope:** universal arithmetic identity. PEX8 already certifies composite-base exact depth. The explicit minimum-of-valuations formula is recorded as an additional PrimeEX-to-factorization bridge in the October 18 research handoff.

## **6. PrimeEX and the complete prime-exponent signature**

This is the connection that makes PrimeEX particularly valuable for our Exact Species and owner accounting.

For every integer \\(N\ge2\\), define its prime support:

\\[ \boxed{ S(N)=\\{p:p\text{ prime},\ p\mid N\\} } \\]

For each supported prime, define its exact depth:

\\[ e_p(N)=eDepth(N,p) \\]

The complete labelled exponent signature is:

\\[ \boxed{ \mathcal E(N)=\\{(p,e_p(N)):p\in S(N)\\} } \\]

The kernel implements the corresponding interfaces as:

- `nativePrimeSupport`
- `NativeExponentAt`
- `nativeExponentValue`
- `exponentProfile5UP`

The implementation uses `Nat.Prime` to certify membership in prime support and `padicValNat` as the concrete exponent extractor. The native `FiveUP.HasExactScaleDepth` theorem establishes the exact quotient-residual meaning of that exponent.

The PEX6 and PEX8 bridges prove the agreement between these representations.

### **Prime factorization reconstruction**

For every \\(N\ge2\\):

\\[ \boxed{ N=\prod\_{p\in S(N)}p^{e_p(N)} } \\]

This reconstructs the integer from its labelled prime contributors.

For example:

\\[ 504=2^3\cdot3^2\cdot7 \\]

so:

\\[ \mathcal E(504)=\\{(2,3),(3,2),(7,1)\\} \\]

We can now derive every major factor-support measurement directly from this signature.

### **Native Omega identities**

The distinct-prime count is:

\\[ \boxed{\omega_5(N)=|S(N)|} \\]

The multiplicity-counted prime-factor total is:

\\[ \boxed{\Omega_5(N)=\sum\_{p\in S(N)}e_p(N)} \\]

The repeated-prime exponent excess is:

\\[ \boxed{\xi_5(N)=\sum\_{p\in S(N)}(e_p(N)-1)} \\]

Their exact relationship is:

\\[ \boxed{\Omega_5(N)=\omega_5(N)+\xi_5(N)} \\]

For 504:

\\[ \omega_5(504)=3,\quad \Omega_5(504)=6,\quad \xi_5(504)=3 \\]

The kernel has established the equivalences:

\\[ \begin{aligned} \xi_5(N)=0 &\iff N\text{ is squarefree},\\\ \xi_5(N)>0 &\iff N\text{ contains a repeated prime factor},\\\ \Omega_5(N)=1 &\iff N\text{ is prime}\qquad(N\ge2). \end{aligned} \\]

These are universal, exact arithmetic properties.

They are represented in `TrackF_ES12A_OwnerDepthCompatibility.lean` and connected to PEX6. The complete factorization is covered by `MinimumBounds.profile_product_eq_carrier`.

Sources: [Native support and exponent source](https://drive.google.com/file/d/17At4zKl-ldIxeKcIS1IrdLrvgk5lwmVn/view?utm_source=chatgpt.com) · [Minimum product and profile source](https://drive.google.com/file/d/1FGkRAzlxODceBqdE_FtYdy1sy8REW1bh/view?utm_source=chatgpt.com)

## **7. Exact Species: what PrimeEX lets us classify**

The kernel's Track F arithmetic classification uses eight active species for integers \\(N\ge2\\).

| Species                       | PrimeEX exponent shape                    | Example                |
| ----------------------------- | ----------------------------------------- | ---------------------- |
| Prime                         | \\((1)\\)                                 | \\(7\\)                |
| Mixed semiprime               | \\((1,1)\\) at distinct primes            | \\(15=3\cdot5\\)       |
| Prime square                  | \\((2)\\)                                 | \\(9=3^2\\)            |
| Three-factor squarefree       | \\((1,1,1)\\)                             | \\(30=2\cdot3\cdot5\\) |
| Square-like three-factor      | \\((2,1)\\)                               | \\(45=3^2\cdot5\\)     |
| Prime cube                    | \\((3)\\)                                 | \\(27=3^3\\)           |
| Higher squarefree complex     | Four or more distinct primes, all depth 1 | \\(210\\)              |
| Higher repeated-prime complex | Total depth at least 4, with repetition   | \\(36=2^2\cdot3^2\\)   |

The source includes a separate `belowTwo` state for 0 and 1.

The theorems `namedSpecies_existsUnique`, `namedSpecies_exists`, and `namedSpecies_unique` establish a unique classification for every natural number.

This classification is particularly useful because a composite may have several prime contributors while retaining one canonical arithmetic species.

### **Square and cube exponent decomposition**

Our October 17 PrimeEX research records an additional structural interpretation.

Every integer exponent \\(e\ge2\\) has a canonical square/cube decomposition under the chosen branch convention:

\\[ \boxed{ e= \begin{cases} 2a,&e\text{ even},\\\ 2a+3,&e\text{ odd},\ e\ge3. \end{cases}} \\]

Exponent 1 is the singleton-prime branch.

This gives a canonical decomposition, prime by prime, into singleton, square and cube components.

Define:

\\[ R=\prod\_{e_p=1}p \\]

\\[ S=\prod\_{\substack{e_p\ge2\\\e_p\text{ even}}}p^{e_p/2} \prod\_{\substack{e_p\ge3\\\e_p\text{ odd}}}p^{(e_p-3)/2} \\]

\\[ C=\prod\_{\substack{e_p\ge3\\\e_p\text{ odd}}}p \\]

Then:

\\[ \boxed{N=RS^2C^3} \\]

This identity holds for every positive integer, with uniqueness determined by the stated branch rules.

### **The square-root bridge**

Set:

\\[ U=SC,\qquad D=RC \\]

We obtain:

\\[ \boxed{N=U^2D} \\]

where \\(D\\) is squarefree.

We can also reconstruct the original components:

\\[ \boxed{ C=\gcd(U,D),\quad R=D/C,\quad S=U/C } \\]

For 504:

\\[ R=7,\quad S=3,\quad C=2 \\]

so:

\\[ 504=7\cdot3^2\cdot2^3=6^2\cdot14 \\]

This gives the canonical factor-pair placement:

\\[ 504=6\cdot84 \\]

It creates a direct connection between PrimeEX exponent depth and the Procession of Squares.

**Status:** the square/cube normal form and its reversible reconstruction are universal arithmetic identities. The dedicated October 17 handoff records Lean integration of the R–S–C bridge as a proposed source addition.

Source: [Signature-First PrimeEX, Exact Species, Ownership and OMC Handoff](https://drive.google.com/file/d/10un0uS9F2rbVA4rHXtWIdPO_tVzocWmJ/view?utm_source=chatgpt.com)

## **8. Full modular arithmetic rules associated with PrimeEX**

PrimeEX is built upon our full quotient/remainder coordinate. The October 17 K02-001 source review establishes that this coordinate supports exact arithmetic across and between modulus systems.

Let:

\\[ C_x(N)=(Q,r),\qquad N=xQ+r \\]

### **Addition and quotient carry**

For two integer coordinates:

\\[ A=xQ_A+r_A,\qquad B=xQ_B+r_B \\]

define the carry:

\\[ \kappa=\left\lfloor\frac{r_A+r_B}{x}\right\rfloor \\]

Then:

\\[ \boxed{ C_x(A+B)= \left( Q_A+Q_B+\kappa,\ (r_A+r_B)\bmod x \right) } \\]

For canonical residuals, \\(\kappa\in\\{0,1\\}\\).

The quotient carries the integer crossing, while the remainder supplies the resulting phase.

### **Multiplication**

Expanding both complete coordinates:

\\[ AB=(xQ_A+r_A)(xQ_B+r_B) \\]

gives:

\\[ \boxed{ \begin{aligned} Q\_{AB}={}&xQ_AQ_B+Q_Ar_B+Q_Br_A\\\ &+\left\lfloor\frac{r_Ar_B}{x}\right\rfloor,\\\ r\_{AB}={}&(r_Ar_B)\bmod x. \end{aligned} } \\]

This is an exact multiplication rule, including the quotient contributions that ordinary residue multiplication compresses.

### **Powers**

If:

\\[ N=xQ+r \\]

then the square coordinate is:

\\[ \boxed{ C_x(N^2)= \left( xQ^2+2Qr+\left\lfloor\frac{r^2}{x}\right\rfloor,\ r^2\bmod x \right) } \\]

The cube follows similarly:

\\[ \boxed{ C_x(N^3)= \left( x^2Q^3+3xQ^2r+3Qr^2+ \left\lfloor\frac{r^3}{x}\right\rfloor,\ r^3\bmod x \right) } \\]

The source also provides a general power operation for natural exponents.

### **Rebasing from one modulus to another**

Because the complete coordinate reconstructs \\(N\\), we can transfer it to any modulus \\(y\\):

\\[ \boxed{ \operatorname{Rebase}\_{x\to y}(Q,r) =C_y(xQ+r) } \\]

This is the fundamental cross-modulus identity.

Consequently, a single exact complete coordinate, together with its modulus, determines the entire Full Modular Signature of its integer.

The source also establishes cross-modulus addition, cross-modulus multiplication, and normalized quotient-first rebasing.

### **Complement and borrow**

For an ordered complement \\(B\le A\\), both encoded at modulus \\(x\\), the kernel's `SubBorrow` operation constructs:

\\[ \boxed{C_x(A-B)} \\]

The borrow is determined by the two remainders.

That connects naturally to the Goldbach complement operation \\(E-a\\).

**Proof status:** these are universal Lean source theorems in the Modular Signature arithmetic modules audited by K02-001. Their applications extend PrimeEX through exact arithmetic transport.

Source: [K02-001, Sections 3–7 and source appendix](https://drive.google.com/file/d/1H9QriggN8wJ6y6ND3CU0cLKuMKZxXW9x/view?utm_source=chatgpt.com)

## **9. Quotient reciprocity, LPF, GPF and square-root reflection**

PrimeEX connects the modular quotient geometry with our two prime-factor ownership perspectives.

For \\(N\ge2\\), define:

\\[ p=\operatorname{LPF}(N),\qquad g=\operatorname{GPF}(N) \\]

Then every prime contributor \\(q\in S(N)\\) satisfies:

\\[ \boxed{p\le q\le g} \\]

The LPF view gives the first composite owner. The GPF view gives the upper boundary of the prime contributors.

### **General quotient reciprocity**

Take any integer \\(d>0\\) with:

\\[ d^2\le N \\]

Define:

\\[ Q=\left\lfloor\frac Nd\right\rfloor,\qquad r=N\bmod d \\]

Then:

\\[ \boxed{ \left\lfloor\frac NQ\right\rfloor=d, \qquad N\bmod Q=r } \\]

The two quotient coordinates retain the same residual.

For example:

\\[ 30=4\cdot7+2=7\cdot4+2 \\]

This identity applies across the lower square-root branch, including coordinates with positive remainders.

At zero remainder, it becomes exact factor-pair reciprocity:

\\[ N=dQ,\qquad d\le\sqrt N\le Q \\]

For a semiprime \\(N=pq\\), where \\(p\le q\\), the PrimeEX first quotient at modulus \\(p\\) is precisely \\(q\\). At modulus \\(q\\), the first quotient is \\(p\\).

### **LPF persistence through exponent depth**

Let:

\\[ N=p^e m,\qquad p=\operatorname{LPF}(N) \\]

where \\(e=eDepth(N,p)\\).

Repeated quotient extraction yields:

\\[ N\longrightarrow N/p\longrightarrow N/p^2 \longrightarrow\cdots\longrightarrow m \\]

The first \\(e\\) quotient divisions retain LPF \\(p\\). The next quotient either equals 1 or has a least prime factor greater than \\(p\\).

Thus:

\\[ \boxed{\text{Initial LPF ownership duration}=eDepth(N,\operatorname{LPF}(N))} \\]

This is a universal arithmetic identity, recorded as bridge B03 in the October 18 PrimeEX integration handoff.

### **First ownership and counting overlaps**

PrimeEX can record several prime-factor contributions for a single composite.

For instance:

\\[ 36=2^2 3^2 \\]

Its signature contains two depth-2 prime contributions, while its canonical first owner is 2.

This distinction allows our counting architecture to separate:

\\[ \boxed{\text{Prime-factor incidences}} \\]

from:

\\[ \boxed{\text{Distinct composite integers}} \\]

Each composite is assigned to its unique LPF-owner cell; the complete exponent profile remains attached to that integer.

The refinement by both LPF and GPF gives an even more detailed partition.

The Track F source proves that, for fixed GPF \\(p\\), distinct-prime count \\(k\\), and total factor depth \\(m\\), the exact number of possible integers is:

\\[ \boxed{ \binom{\pi(p)-1}{k-1} \binom{m-1}{k-1} } \\]

under \\(p\\) prime and \\(1\le k\le m\\).

This is an exact universal combinatorial classification, with height-constrained populations obtained through the corresponding bounded carrier filter.

Sources: [PrimeEX, Species, Reciprocity and OMC Bridges](https://drive.google.com/file/d/1WKvNnk3pj5QbpK5zGZa5PgigTupbJuIw/view?utm_source=chatgpt.com) · [Exact Signature Choice Realization](https://drive.google.com/file/d/15lllR2jTLNr5qjB2UeWTrSSSvDrPwvGo/view?utm_source=chatgpt.com)

## **10. PrimeEX within the factorial and primorial modular rules**

This is where the additional power-depth information becomes particularly significant.

### **Factorial anchors — complete lower-modulus synchronization**

For:

\\[ A=n! \\]

every integer modulus \\(x\\) with \\(2\le x\le n\\) divides \\(A\\).

Therefore:

\\[ \boxed{A\bmod x=0\qquad(2\le x\le n)} \\]

This is the 5UP Factorial Lighthouse.

The full modular signature at the anchor has synchronized zero residuals across its included lower moduli.

### **Primorial anchors — the prime-zero spine**

For:

\\[ W=n\\#=\prod\_{\substack{p\le n\\\p\text{ prime}}}p \\]

we have:

\\[ \boxed{W\bmod p=0\qquad(p\le n,\ p\text{ prime})} \\]

The prime-indexed modular fibers share this zero phase. The Full Modular Signature retains the composite-modulus fibers as well.

The primorial is the exact minimal positive period for simultaneous zero phase at the selected distinct prime moduli.

### **PrimeEX adds exponent visibility**

A factorial and a primorial have different exponent profiles.

For \\(n=5\\):

\\[ 5!=120=2^3\cdot3\cdot5 \\]

\\[ 5\\#=30=2\cdot3\cdot5 \\]

Their prime-support sets agree:

\\[ S(120)=S(30)=\\{2,3,5\\} \\]

Their depth profiles differ:

\\[ \mathcal E(120)=\\{(2,3),(3,1),(5,1)\\} \\]

\\[ \mathcal E(30)=\\{(2,1),(3,1),(5,1)\\} \\]

PrimeEX preserves this distinction even though both anchors have zero residual at their selected prime moduli.

For a factorial anchor, the exponent at prime \\(p\\) is determined by Legendre's formula:

\\[ \boxed{ v_p(n!)=\sum\_{j\ge1}\left\lfloor\frac{n}{p^j}\right\rfloor } \\]

Only finitely many summands contribute for any given \\(n\\). This is an exact arithmetic identity for all positive integers.

### **The anchor-capped depth theorem**

The kernel also defines:

\\[ \boxed{ \operatorname{visibleDepth}(N,p,B) = \min(v_p(N),v_p(B)) } \\]

Here \\(B\\) is the anchor.

For positive \\(N,B\\), prime \\(p\\), and \\(a\ge0\\):

\\[ \boxed{ a\le\operatorname{visibleDepth}(N,p,B) \iff p^a\mid N\ \land\ p^a\mid B } \\]

This expresses exactly how much prime-power depth is visible through a chosen anchor.

The source includes an instructive example:

\\[ 9\equiv39\pmod{30} \\]

Yet:

\\[ v_3(9)=2,\qquad v_3(39)=1 \\]

Both integers occupy the same residue modulo 30. Their PrimeEX exponent profiles distinguish them.

With a modulus containing \\(3^2\\), the depth-two residual is directly distinguishable.

More generally, whenever \\(p^a\mid B\\):

\\[ \boxed{ (N\bmod B)\bmod p^a=N\bmod p^a } \\]

This is the exact anchor-residue preservation law.

**Proof status:** `TrackF_EX_BoundedDepthCoordinates.lean` contains the native depth-cap theorem, anchor-power preservation, exact exponent frontier and integer-height brackets, applying for all inputs satisfying their hypotheses.

Source: [TrackF_EX_BoundedDepthCoordinates.lean](https://drive.google.com/file/d/1HrpJI4hEgyc9-GuOIxeDL3ZSoTYaY5oj/view?utm_source=chatgpt.com)

## **11. PrimeEX, WaveSets, shears, and higher-prime flicker**

The modular geometry adds position and transport to the exponent profile.

Let:

\\[ A=n!,\quad W=n\\#,\quad \Gamma=A/W \\]

Represent a physical integer as:

\\[ \boxed{X=jA+a+tW} \\]

where \\(a\\) is a reduced residue modulo \\(W\\), and \\(t\\) selects a copy inside the factorial period.

### **Modular translation**

At fixed modulus \\(x\\), a translation \\(h\\) acts on the quotient/remainder coordinate as:

\\[ \boxed{ (Q,r)\mapsto \left( Q+\left\lfloor\frac{r+h}{x}\right\rfloor,\ (r+h)\bmod x \right) } \\]

with the physical translated integer in the natural-number domain.

This is the exact signed Shear transport rule. It includes the quotient carry.

For a translation by an exact multiple \\(tx\\):

\\[ \boxed{C_x(N+tx)=(Q+t,r)} \\]

The phase remains fixed while the quotient records progression.

### **Diagonal shear**

Our modular-wave reference also studies simultaneous movement:

\\[ (X,x)\mapsto(X+1,x+1) \\]

Within a fixed quotient band \\(Q\\), the raw residual transforms as:

\\[ \boxed{r'=r-(Q-1)} \\]

Canonical division handles crossings between quotient bands.

This is the quotient-governed geometric shear law.

### **Higher-prime phase clocks**

For a prime \\(q\\) outside the lower primorial, the zero-phase condition is:

\\[ q\mid jA+a+tW \\]

Since \\(q\\) is coprime to \\(W\\), modular inversion gives:

\\[ \boxed{ t\equiv-j\Gamma-aW^{-1}\pmod q } \\]

Equivalently, at a fixed relative slot \\(r\\):

\\[ \boxed{ j\equiv-rA^{-1}\pmod q } \\]

The strike phase repeats after \\(q\\) factorial WaveSets.

This is the exact higher-prime Flicker clock.

PrimeEX can attach the exponent-depth information to these events, distinguishing a first prime strike from repeated prime-power divisibility.

### **Prime-power phase refinement**

If a wave translation is a multiple of \\(p^a\\), the residuals modulo \\(p,p^2,\ldots,p^a\\) are preserved.

Thus:

\\[ \boxed{ N'=N+t\\,p^a \quad\Longrightarrow\quad N'\bmod p^j=N\bmod p^j \quad(1\le j\le a) } \\]

This follows from modular arithmetic for every prime \\(p\\) and every admissible translation.

It gives a useful research interface: transport the PrimeEX depth layers together with the modular phase rather than recalculating each layer independently.

Source: [Modular Wave, Shears, Rays, Lighthouse Anchors and Flicker Geometry](https://drive.google.com/file/d/1gDZMUlQmLdOPSlfYFnVlFE3CFfI1YvTQ/view?utm_source=chatgpt.com)

## **12. Primorial wave generation and PrimeEX**

The wave-generator research connects the next prime \\(q\\) with expansion of the primorial prefix.

Let:

\\[ W=\prod\_{p\le n}p,\qquad q=P(n+1) \\]

and let \\(\mathcal P_W(z)\\) be the generating polynomial of the reduced residue positions modulo \\(W\\).

The exact replication-and-strike identity is:

\\[ \boxed{ \mathcal P\_{qW}(z) = \mathcal P_W(z)\sum\_{j=0}^{q-1}z^{jW} - \mathcal P_W(z^q) } \\]

Each original admissible residue produces \\(q\\) translated copies. Exactly one copy is divisible by the new prime \\(q\\).

For the expansion \\(30\to210\\), this gives:

\\[ 56\text{ replicated positions} - 8\text{ struck positions} = 48\text{ survivors} \\]

Those are exact reduced-residue counts.

For a two-endpoint pattern separated by 2, the new odd-prime channel strikes two distinct phases, giving:

\\[ \boxed{ \text{Surviving copies}=(q-2) \text{ per prior admissible pair} } \\]

This is the exact finite modular-wave transition for a new odd prime coprime to the previous period.

Our generator research additionally introduces a one-hot successor-prime selector, physical placement for pure prime powers, and optional Catalan-weighted wave transitions:

\\[ w_G(N)=\frac{\chi_4(N)}{N^2} \\]

For the struck copy under multiplication by an odd prime \\(q\\), the weight factors as:

\\[ \boxed{w_G(qb)=\frac{\chi_4(q)}{q^2}w_G(b)} \\]

This provides a signed generating-function interface, while PrimeEX supplies the exact exponent and species annotation.

**Status:** the arithmetic recurrences hold generally under their coprimality and prime-source hypotheses. The generic Lean wave identities and finite examples are present in the reviewed research. The concrete successor-prime, strike-reindexing, and fully marked physical-wave connections are specified in the [Wave Segment Generator mathematical handoff](https://drive.google.com/file/d/1426DtO9aUiOieh4l92d5_bJtptqdyt57/view?utm_source=chatgpt.com).

## **13. Goldbach reflections: the PrimeEX–OMC connection**

This is one of the most useful consequences for our current Tracks B, BC and F.

Let:

\\[ E=2M \\]

and choose reflected endpoints:

\\[ L=M-R,\qquad U=M+R \\]

Then:

\\[ L+U=E \\]

We can attach a complete PrimeEX profile to both endpoints.

### **First-level mirrored residue rule**

For a modulus \\(x\\):

\\[ r_x(L)+r_x(U)\equiv E\pmod x \\]

Therefore:

\\[ \boxed{ r_x(U)=(E-r_x(L))\bmod x } \\]

The complete QR coordinates obey the same carry-aware addition rule established earlier.

### **Second-level complementary carry**

Write:

\\[ L=xQ_L+r_L,\qquad U=xQ_U+r_U \\]

Define:

\\[ \kappa_0=\left\lfloor\frac{r_L+r_U}{x}\right\rfloor \\]

Then:

\\[ \boxed{ Q_E=Q_L+Q_U+\kappa_0 } \\]

At the second quotient level:

\\[ \kappa_1= \left\lfloor\frac{er_L+er_U+\kappa_0}{x}\right\rfloor \\]

and:

\\[ \boxed{ \begin{aligned} eQ_E&=eQ_L+eQ_U+\kappa_1,\\\ er_E&=(er_L+er_U+\kappa_0)\bmod x. \end{aligned} } \\]

These are the exact complementary PrimeEX carry identities B04.

They allow us to reconcile the two endpoint records against their fixed even target.

### **Mirrored prime-power strikes**

For any prime power \\(p^j\\):

\\[ \boxed{ p^j\mid L\iff R\equiv M\pmod{p^j} } \\]

\\[ \boxed{ p^j\mid U\iff R\equiv -M\pmod{p^j} } \\]

The two mirrored residue classes coincide precisely when:

\\[ \boxed{p^j\mid E} \\]

Let \\(t=v_p(E)\\). The number of distinct prime-power obstruction classes is:

\\[ \boxed{ b\_{p,j}(E)= \begin{cases} 1,&j\le t,\\\ 2,&j>t. \end{cases} } \\]

This is the **prime-power resonance threshold**.

For example, with \\(E=100\\), \\(p=5\\):

\\[ v_5(100)=2 \\]

The two mirrored classes coincide modulo 5 and modulo 25. They separate modulo 125.

This transition is exact, and it is determined by the PrimeEX depth of the even target.

### **Prime-depth correlation between the endpoints**

Another general identity comes from the valuation of a sum.

Let:

\\[ u=v_p(L),\qquad v=v_p(U),\qquad t=v_p(E) \\]

Then:

\\[ \boxed{ u\ne v\implies t=\min(u,v) } \\]

and:

\\[ \boxed{ u=v\implies t\ge u } \\]

This gives an arithmetic constraint linking the two endpoint exponent profiles and the target exponent profile.

**Status:** B04, B05 and B06 are universally derived arithmetic identities in the October 18 PrimeEX/OMC bridge. Dedicated Lean adapters for their joint use in the physical owner and countercase ledgers are identified in that handoff as integration work.

### **Exact CRT population of paired-safe residues**

For a finite primorial \\(W\\), let \\(\nu_p(E)\\) denote the number of distinct forbidden radius classes modulo prime \\(p\\):

\\[ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} \\]

Then the Chinese Remainder Theorem gives the number of paired-safe residue classes modulo \\(W\\):

\\[ \boxed{ \\#\mathrm{Safe}\_W(E)= \prod\_{p\mid W}(p-\nu_p(E)) } \\]

This exact expression preserves the collision of mirrored phases at primes dividing the target. It is valid for every positive even target and every selected finite primorial.

For physical composite ownership, the additional square-root and proper-divisor conditions identify the active obstructions.

## **14. PrimeEX and the Exact Species Goldbach characterization**

For \\(M\ge3\\), use the physical radius set:

\\[ \mathcal R_M= \\{R:0\le R\le M-3,\ R\not\equiv M\pmod2\\} \\]

Each radius gives odd endpoints at least 3.

Define the paired product:

\\[ C_M(R)=(M-R)(M+R)=M^2-R^2 \\]

By unique prime factorization:

\\[ \boxed{ \Omega_5(C_M(R)) = \Omega_5(M-R)+\Omega_5(M+R) } \\]

Both endpoints are prime precisely when their total factor depth is one.

Therefore:

\\[ \boxed{ R\text{ is a Goldbach witness} \iff \Omega_5(C_M(R))=2 } \\]

This is an exact universal arithmetic equivalence for the stated radius domain.

It connects the additive Goldbach problem directly to PrimeEX multiplicative depth.

### **Exact obstruction accounting**

Define the depth excess:

\\[ d_M(R)=\Omega_5(C_M(R))-2 \\]

Then:

\\[ \boxed{ |\mathcal R_M|-|\mathrm{GoldbachSet}(M)| = \sum\_{R\in\mathcal R_M}\min(1,d_M(R)) } \\]

The right side counts physical radii containing a composite endpoint.

In Track F, the eight arithmetic species on each endpoint create \\(8\times8=64\\) ordered species labels. The source establishes an exact disjoint partition of the physical radius domain into these species cells.

The prime/prime cell is the Goldbach witness cell. The remaining 63 labels classify the other endpoint-species combinations.

This gives our kernel a complete species-based description of the countercase population at every finite target \\(M\\).

## **15. Universal bounds derived from PrimeEX**

The exponent representation also gives useful height restrictions.

For every \\(N\ge2\\):

\\[ \boxed{2^{\Omega_5(N)}\le N} \\]

For odd \\(N\ge3\\):

\\[ \boxed{3^{\Omega_5(N)}\le N} \\]

Therefore, if \\(N\le H\\):

\\[ \boxed{ \Omega_5(N)\le\left\lfloor\log_2H\right\rfloor } \\]

For an odd integer the corresponding base-3 bound applies.

### **Cubic cutoff**

Suppose every prime factor of \\(N\\) exceeds a selected cutoff \\(B\\), and:

\\[ N<(B+1)^3 \\]

Then:

\\[ \boxed{\Omega_5(N)\le2} \\]

The retained possibilities are a prime, a mixed semiprime, or a prime square.

The proof is immediate from the multiplicative factor floor: three prime factors counted with multiplicity would produce a carrier at least \\((B+1)^3\\).

This bound holds universally for every integer satisfying the stated assumptions. It supplies a rigorous mechanism for reducing certain carrier populations to semiprime and prime-square species.

The Track F minimum-product, exponent-depth and activation modules formalize these height and species restrictions.

## **16. Further associated PrimeEX research**

The project records several useful extensions.

### **ExactSignature and LPF/GPF ordering**

The October 24 research establishes a canonical prime-exponent map ordered by increasing prime.

Reversing that map gives the GPF-first view:

\\[ \boxed{ \operatorname{GPFSignature}(N) = \operatorname{reverse}(\operatorname{LPFSignature}(N)) } \\]

Both views preserve the labelled prime contributions and reconstruct the same integer.

The corresponding `ExactGapSignature` is a separate procession-level measurement. It records spacings between selected integers after applying species, owner and domain filters.

### **Alternate construction histories**

Different combinations of square and cube operations can produce the same exponent.

For example:

\\[ 6=2+2+2=3+3 \\]

The project distinguishes the canonical exponent signature from the multiplicity of allowed construction histories.

The reported audit of integers 1 through 100,000 found 100,000 unique signatures and 8,036 additional permitted construction histories under the selected grammar, with zero reported verification errors.

**Scope:** finite computational result through 100,000; the unique prime-exponent factorization is universal.

### **TDM and modular transport operators**

The October 25 research also introduces a sparse weighted phase operator for modular wave transport:

\\[ T_m(z)e_r = z^{\lfloor(r+1)/m\rfloor} e\_{(r+1)\bmod m} \\]

It satisfies:

\\[ \boxed{T_m(z)^m=zI} \\]

This represents the exact quotient carry accumulated during one complete modular cycle.

Its proposed computational use is to advance cached modular phases efficiently while preserving complete quotient and residual information.

The operator identities are general algebraic constructions. Their integration with PrimeEX and the production wave engine is documented as a proposed engineering and Lean-development extension.

Sources: [LPF/GPF ExactSignature and Gap Research](https://drive.google.com/file/d/1SBj4zRAcNMtoJlG0WkqFYpVOVSoM-xx6/view?utm_source=chatgpt.com) · [TDM, Prefix, Wave, Shear and Exact Signature Research](https://drive.google.com/file/d/1G3BcRJ5fWi874X-4YOU1z5e4NYacto-_/view?utm_source=chatgpt.com)

## **17. Consolidated proof and implementation status**

The following table distinguishes the mathematical domain from the existing source and research status.

| Result                                            | Scope                                              | Status                                                        |
| ------------------------------------------------- | -------------------------------------------------- | ------------------------------------------------------------- |
| Quotient/remainder reconstruction                 | All natural inputs under Lean division conventions | **Lean source theorem**                                       |
| Four-field PrimeEX reconstruction and injectivity | All natural inputs                                 | **Lean source theorem**                                       |
| Canonical residual bounds                         | Positive modulus                                   | **Lean source theorem**                                       |
| Quotient-iteration and zero-prefix bridge         | All admissible inputs                              | **Lean source theorem**                                       |
| Exact base-power depth                            | \\(N>0,\ x\ge2\\)                                  | **Lean source theorem**                                       |
| Prime-depth uniqueness and pure prime powers      | Supported primes and admissible exponents          | **Lean source theorem**                                       |
| `eDepth` executable correctness                   | \\(N>0,\ x\ge2\\)                                  | **Lean source theorem**                                       |
| Integer-logarithm height                          | \\(N>0,\ x\ge2\\)                                  | **Lean source theorem**                                       |
| PrimeEX–native exponent agreement                 | Supported prime contributors                       | **Lean source theorem**                                       |
| Full factorization from native exponent profile   | Every \\(N\ge2\\)                                  | **Lean source theorem**                                       |
| Omega and exponent-excess identities              | Native factorization domain                        | **Lean source theorem**                                       |
| Exact eight-species classification                | Every \\(N\ge2\\)                                  | **Lean source theorem**                                       |
| GPF support-choice cardinality                    | All admissible \\(p,k,m\\)                         | **Lean source theorem**                                       |
| Anchor-capped depth and residual visibility       | Positive carriers and prime powers                 | **Lean source theorem**                                       |
| Square/cube R–S–C normal form                     | All positive integers                              | **Universal arithmetic identity; dedicated bridge specified** |
| Composite-base minimum-of-valuations formula      | \\(N>0,\ x\ge2\\)                                  | **Universal arithmetic identity; bridge specified**           |
| Complementary two-level carries                   | All admissible paired coordinates                  | **Universal arithmetic identity; bridge specified**           |
| Mirrored prime-power collision threshold          | Every even target and prime power                  | **Universal arithmetic identity; bridge specified**           |
| Finite primorial CRT survivor classes             | Every finite primorial and even target             | **Universal arithmetic identity**                             |
| Physical Goldbach depth characterization          | Every \\(M\ge3\\)                                  | **Universal arithmetic equivalence**                          |
| Cubic source cutoff                               | Every carrier satisfying the cutoff hypotheses     | **Universal arithmetic bound; related kernel modules**        |
| Full next-prime and marked-wave integration       | Complete prime-prefix inputs                       | **Mathematical handoff and Lean integration program**         |

The distinction between these categories is about the form of evidence and the named integration interface. Every universal arithmetic entry applies throughout its stated infinite domain; the finite validations retain their explicit numerical ceilings.

## **18. Why PrimeEX matters for completing our research**

PrimeEX gives us a single coherent information path:

**Integer&#x20;**\\(N\\)**&#x20;and modulus&#x20;**\\(x\\)

**Exact six-field PrimeEX coordinate**

Quotients · Residues · Depth · Height

**Prime support and labelled exponent profile**

LPF · GPF · Omega · Exact Species

**Modular and physical transport**

Primorial · Factorial · Shear · Flicker · CRT

**MUR / OMC Goldbach countercase accounting**

Mirrored prime-power phases · Disjoint owners · Survivor counts

The most consequential achievement is that we can represent each positive integer through exact, uniquely labelled multiplicative data, transport its modular coordinates arithmetically, and connect the resulting exponent depths directly to Goldbach's reflected endpoint population.

For every \\(M\ge3\\), the Goldbach problem is expressible in our native notation as finding a physical radius \\(R\\) satisfying:

\\[ \boxed{ \Omega_5\bigl(M^2-R^2\bigr)=2 } \\]

The next mathematical closure objective is a universal positive lower bound for the number of such radii, using our exact species, owner, CRT, prime-power collision and physical transport ledgers.

**PrimeEX matters because it preserves the prime source, exponent depth, modular phase and quotient location throughout that entire argument.** These are precisely the associations our native kernel architecture was designed to retain.

--------
# **Native Prime Generation and First Ownership in the 5UP Kernel**

5UP–MUR–Space | FiberSpace | Native Prime Sources | Composite Ownership | Modular Processions | Exact Species | Goldbach

## **1. The central mathematical idea**

Our native prime-generation architecture begins with **the complete integer procession and divisibility**, rather than taking a supplied list of primes as the starting point.

Every integer \\(m\ge2\\) is examined through its modular quotient and residual coordinates. Its **first owner** is the earliest integer modulus, beginning at 2, that divides it.

From this single construction, the kernel derives three fundamental results:

1. Every integer \\(m\ge2\\) has exactly one first owner, and that owner is prime.
2. A first-owner stage contains an integer precisely when its stage label is prime, provided the stage lies within the selected integer ceiling.
3. Processing all owner stages through a square-root cutoff, then retaining the surviving integers above that cutoff, generates exactly the complete prime set through the selected ceiling.

This gives the native generation identity:

\\[ \boxed{ \operatorname{DerivedGenerators}(N) = \operatorname{LowOwnerGenerators}(N) \cup \operatorname{HighPrimeSurvivors}(N) } \\]

and the kernel proves:

\\[ \boxed{ \operatorname{DerivedGenerators}(N) = \\{p:2\le p\le N,\ p\text{ prime}\\} } \\]

**This is a universal Lean theorem for every natural ceiling&#x20;**\\(N\\)**.** Each chosen ceiling produces a complete, exact, finite prime set. The theorem quantifies over every possible ceiling.

The underlying definitions use native 5UP first-owner relations, modular coordinates, finite stages, and survivor sets. `Nat.Prime` and `Nat.minFac` provide the proved compatibility with ordinary number-theoretic primality.

This architecture matters because the process that identifies the prime sources also partitions the composite integers by their earliest responsible divisor.

The result is a unified arithmetic framework:

\\[ \boxed{ \text{Integer Procession} \longrightarrow \text{First Ownership} \longrightarrow \begin{cases} \text{Prime Sources}\\\ \text{Composite Owner Fibers} \end{cases} } \\]

It gives us a common mathematical foundation for the Unit Procession, modular sieve, primorial wave generator, PrimeEX and the Goldbach obstruction ledgers.

## **2. The foundational 5UP Unit Procession**

For each \\(m\ge2\\), let:

\\[ p=\operatorname{LPF}(m) \\]

where LPF is the least prime factor.

The original Unit Procession coordinates are:

\\[ \boxed{(X,Y,Z)=\left(m,p,\frac mp\right)} \\]

The native inverse convention uses:

\\[ \boxed{ Z\_{\mathrm{inv}}(m)=p,\qquad Y\_{\mathrm{inv}}(m)=\frac mp } \\]

These coordinates reconstruct the original integer:

\\[ \boxed{m=Z\_{\mathrm{inv}}(m)\\,Y\_{\mathrm{inv}}(m)} \\]

### **The cofactor-one prime theorem**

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

**Scope: universal, established in Lean source for every integer&#x20;**\\(m\ge2\\)**.**

The Unit Procession therefore provides a primality criterion directly in the 5UP coordinate system.

## **3. First ownership: the exact native definition**

The native first-owner relation is defined in:

`FactorialFirstOwnerDefs.lean`

For an integer \\(m\\) and stage \\(d\\), write:

\\[ \boxed{ \operatorname{FirstOwner}(m,d) \iff d=\min\\{j\in\mathbb N:j\ge2,\ j\mid m\\} } \\]

For \\(m\ge2\\), the divisor set contains \\(m\\), so the minimum exists.

Equivalently, the source definition specifies:

\\[ \begin{aligned} &d\ge2,\\\ &d\mid m,\\\ &d\text{ is the least eligible divisor of }m. \end{aligned} \\]

The important design feature is that **every integer stage&#x20;**\\(d\ge2\\)**&#x20;is part of the candidate progression**.

The kernel derives the prime stages from which first-owner layers become populated.

### **Example: the integer 45**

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

### **Universal first-owner theorems**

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

**Scope: universal, established in Lean source.**

The source uses `Nat.minFac` as a witness and compatibility interface. The first-owner relation itself is formulated through divisibility and minimality.

Primary sources: [FactorialFirstOwnerDefs.lean](https://drive.google.com/file/d/1N71I-vaws5671kz5Afm6869uYmlnOg3b/view?utm_source=chatgpt.com) · [FactorialFirstOwnerExistence.lean](https://drive.google.com/file/d/19kV0SMjhQRW7nqqglnWOvr58ecuyLh2L/view?utm_source=chatgpt.com)

## **4. Prime stages emerge from the owner procession**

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

### **The nonempty-stage theorem**

For every \\(d\le N\\), the kernel proves:

\\[ \boxed{ A_d(N)\ne\varnothing \iff d\text{ is prime} } \\]

A prime \\(p\\) supplies its own stage member because:

\\[ \boxed{\operatorname{FirstOwner}(p,p)} \\]

Thus prime generation can be expressed as:

\\[ \boxed{ \operatorname{Primes}(N)= \\{d\le N:A_d(N)\ne\varnothing\\} } \\]

### **Exact owner partition**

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

## **5. Square-root ownership and the complete native generator**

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

### **Extraction versus survival**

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

### **Example: generation through&#x20;**\\(N=30\\)

The square-root cutoff is:

\\[ \lfloor\sqrt{30}\rfloor=5 \\]

**Active low generator stages**

At or below 5

2

3

5

**High surviving generators**

Above 5 through 30

7

11

13

17

19

23

29

**Complete derived prime set**

\\[ \\{2,3,5,7,11,13,17,19,23,29\\} \\]

The source theorems are:

- `composite_ownedThroughSqrt`
- `mem_ownerSurvivorSet_iff_prime_high`
- `extracted_disjoint_survivors`
- `extracted_union_survivors`
- `derivedGenerators_eq_standardPrimeSet`

This is a complete finite sieve construction for every \\(N\\).

### **Exact primorial generation**

The kernel also proves that the product of all derived generators equals the ordinary primorial product:

\\[ \boxed{ \prod\_{p\le N}p = \left(\prod\_{d\in\operatorname{LowGenerators}(N)}d\right) \left(\prod\_{p\in\operatorname{Survivors}(N)}p\right) } \\]

This connects the native first-owner process directly to factorial/primorial anchors and modular period construction.

**Proof status:** universal Lean source theorems, valid for every natural ceiling \\(N\\).

Sources: [FactorialDerivedGenerators.lean](https://drive.google.com/file/d/1QJhP1RY_1i5WbolziJR1BO1E7mIxpyyK/view?utm_source=chatgpt.com) · [FactorialSurvivorPrimes.lean](https://drive.google.com/file/d/16WFrCJ3Avus27iwWJDK5vq50mKAn8S-L/view?utm_source=chatgpt.com)

## **6. Prime-source self-ownership versus proper composite ownership**

There are two related kinds of first-owner event.

For a prime \\(p\\), the first-owner relation assigns:

\\[ \boxed{\operatorname{owner}(p)=p} \\]

This is its **terminal prime self-zero**.

For a composite \\(m\\), with \\(p=\operatorname{LPF}(m)\\):

\\[ \boxed{p\<m,\qquad p^2\le m} \\]

This is its **proper composite-owner event**.

The distinction is essential in the modular sieve.

For example:

| Number | Modular zero     | Owner event                   |
| ------ | ---------------- | ----------------------------- |
| 3      | \\(3\bmod3=0\\)  | Prime source at its own stage |
| 9      | \\(9\bmod3=0\\)  | Proper composite owner 3      |
| 15     | \\(15\bmod3=0\\) | Proper composite owner 3      |
| 25     | \\(25\bmod5=0\\) | Proper composite owner 5      |
| 35     | \\(35\bmod5=0\\) | Proper composite owner 5      |

### **Prime-square activation theorem**

For each prime \\(p\\):

\\[ \boxed{ p^2=\min\\{m:p\<m,\ \operatorname{LPF}(m)=p\\} } \\]

Its proof is immediate from the ordering of prime factors. A proper composite with first owner \\(p\\) has the form:

\\[ m=pq,\qquad q\ge p \\]

Therefore \\(m\ge p^2\\), with equality at \\(m=p^2\\).

This gives the familiar square-start rule of a prime sieve, now interpreted as the first activation of a proper owner fiber.

**Scope: universal arithmetic for every prime&#x20;**\\(p\\)**.** The kernel's square-root first-owner theorems provide the corresponding certified bound.

This distinction also explains why the generator retains low primes from their self-owned stages while the composite sieve assigns their later multiples to proper owner fibers.

## **7. Full modular zero support and detection support**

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

### **Example:&#x20;**\\(m=72\\)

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

**Proof status:** universal Lean source theorems for every integer \\(m\ge2\\).

Sources: [FactorialModularZeroSupport.lean](https://drive.google.com/file/d/1RweLZLqdRlfW7rXO68UTxJOqJ9MT3ao8/view?utm_source=chatgpt.com) · [FactorialUnitCoordinateBridge.lean](https://drive.google.com/file/d/1AOAnRvsESRttSgcBLpGTobjYgjZ789Hn/view?utm_source=chatgpt.com)

## **8. Exact populations of composite-owner layers**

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

### **Universal finite counting formula**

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

### **Composite population per owner**

The proper composite-owner layer at prime \\(p\\) is:

\\[ A_p^{\mathrm{comp}}(N)= \\{m\in A_p(N):p\<m\\} \\]

For \\(p\le N\\):

\\[ \boxed{|A_p^{\mathrm{comp}}(N)|=|A_p(N)|-1} \\]

The one additional member of the complete layer is the prime self-source \\(p\\).

Therefore, for \\(N\ge2\\):

\\[ \boxed{ N-1 = \pi(N)+ \sum\_{\substack{p\le N\\\p\text{ prime}}} |A_p^{\mathrm{comp}}(N)| } \\]

This is an exact partition of all integers from 2 through \\(N\\) into prime sources and composite-owner populations.

### **Density of a fixed first-owner plane**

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

**Status:** the floor plane bound and recursive telescope theorem are in Lean source. The exact residue-prefix and inclusion–exclusion representations are universal arithmetic identities documented for native integration.

Source: [K01-001: Core Coordinates, First Owners and Primorial Extraction](https://drive.google.com/file/d/1ZytjLBPoAv_5MoS62LzSwV6v_NiSa_NK/view?utm_source=chatgpt.com)

## **9. Primorial first ownership and exact periodic conservation**

Once the native generator supplies the primes through a selected cutoff \\(B\\), construct the primorial:

\\[ W=B\\#=\prod\_{p\le B}p \\]

Each integer residue \\(r\in[0,W)\\) is classified by its gcd with the primorial.

Define the structural survivor residues:

\\[ \boxed{ U_W=\\{r:0\le r\<W,\ \gcd(W,r)=1\\} } \\]

For every other residue, the kernel assigns a raw first-dividing-prime owner:

\\[ \boxed{ \operatorname{RawOwner}\_W(r) = \operatorname{LPF}(\gcd(W,r)) } \\]

This is a complete, deterministic partition of the raw modular period.

### **Exact owner conservation**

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

### **Example:&#x20;**\\(W=30\\)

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

### **Block transport theorem**

The kernel also proves:

\\[ \boxed{ \gcd(W,jW+r)=\gcd(W,r) } \\]

Hence:

\\[ \boxed{ \operatorname{RawOwner}\_W(jW+r) = \operatorname{RawOwner}\_W(r) } \\]

This is exact for every block index \\(j\\).

The lower-prime mask and raw owner label repeat with period \\(W\\). Physical classification then uses the actual endpoint, the prime self-source rule, and the higher-prime owner frontier.

**Proof status:** universal Lean source theorems for arbitrary block indices and primorial parameters.

Sources: [Primorial Owner Population](https://drive.google.com/file/d/1FAngUG6ZlU_14WNBncKovz4gkfsCxEBb/view?utm_source=chatgpt.com) · [Primorial Block Transfer](https://drive.google.com/file/d/14BrEzQiV6GExVC3ZFSkDtJyXBRjOm45j/view?utm_source=chatgpt.com)

## **10. Arithmetic generation of the next prime**

The project also has a second native generation mechanism: **the arithmetic pulse generator**.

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

### **The first-survivor selector**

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

### **Proof and implementation scope**

The pulse equivalence and successor recurrence are **universal arithmetic derivations** for every prime \\(p\ge3\\) with its complete preceding-prime list. The mathematical handoff provides the corresponding Lean objectives `pulse_survivor_iff_prime` and `pulse_nextPrime_eq`.

The native first-owner generator already has a source theorem establishing its equality with the complete finite prime set. The pulse recurrence supplies an additional sequential construction, with its concrete successor-prime Lean bridges specified in the wave-generator development plan.

### **Prime-square activation in the pulse generator**

When a new prime \\(q=P(n+1)\\) is introduced, its first proper composite ownership occurs at:

\\[ \boxed{q^2} \\]

The same source \\(q\\) then owns integers \\(qk\\) whose cofactors \\(k\\) have prime factors at least \\(q\\).

For \\(q=7\\):

\\[ 49=7^2,\qquad77=7\cdot11,\qquad91=7\cdot13 \\]

These are all first-owned by 7.

The prime-square threshold joins the pulse generator to the native LPF owner progression.

Source: [5UP Wave Segment Generator — Mathematical Handoff](https://drive.google.com/file/d/1426DtO9aUiOieh4l92d5_bJtptqdyt57/view?utm_source=chatgpt.com)

## **11. Exponent fibers: exact prime-source depth within each owner**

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

### **Combining owner and exponent**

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

## **12. Exact semiprime sources and GPF ownership**

The native owner system has particularly strong consequences for semiprimes.

Let:

\\[ m=pq,\qquad p\le q \\]

where \\(p,q\\) are prime.

Then:

\\[ \boxed{ \operatorname{LPF}(m)=p,\qquad \operatorname{GPF}(m)=q } \\]

The semiprime has one ordered factor representation under \\(p\le q\\).

### **Fixed GPF semiprime population**

Let \\(p_n\\) be the \\(n\\)-th prime.

The semiprimes with greatest prime factor \\(p_n\\) are:

\\[ p_1p_n,\ p_2p_n,\ldots,p_np_n \\]

Therefore:

\\[ \boxed{ \\#\\{\text{semiprimes with GPF }p_n\\}=n } \\]

This includes the prime square \\(p_n^2\\).

The formula is universal for every prime index \\(n\\).

### **Fixed LPF semiprime population under a ceiling**

For prime \\(p\\) and ceiling \\(H\\), the semiprimes first-owned by \\(p\\) are exactly:

\\[ pq,\qquad q\text{ prime},\quad p\le q,\quad pq\le H \\]

Thus:

\\[ \boxed{ \\#\\{\text{semiprimes}\le H\text{ with LPF }p\\} = \max\left( 0,\\, \pi\left(\left\lfloor\frac Hp\right\rfloor\right) -\pi(p-1) \right) } \\]

This is another universal finite-count identity.

### **Exact square/mixed partition**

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

**Proof status:** exact bounded-family theorems in the ES12C3 Lean source, parameterized over every finite ceiling \\(H\\) and cutoff \\(B\\).

Source: [S08 — Owner Transfer, Overlap Credit and Semiprime Populations](https://drive.google.com/file/d/1l2eNWpbDP61sM__n945KO1b1zdTkxuf1/view?utm_source=chatgpt.com)

## **13. Exact LPF–GPF–exponent pattern counting**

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

### **Refined exponent-pattern count**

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

**Proof status:** universal parameterized Lean source theorems in `TrackBC_V72BC02RNativeOwnerPatternCounts.lean` and `TrackBC_V72BC17JointOwnerPatternCounts.lean`, present in the current V5 snapshot.

This is a substantive refinement: **we can count arithmetic species by actual LPF/GPF source labels and exact exponent patterns before applying the physical Goldbach interval restrictions.**

## **14. Modular rules for reflected prime-source and composite-owner pairs**

For an even target:

\\[ E=2M,\qquad M\ge3 \\]

the physical odd-endpoint radius set is:

\\[ \mathcal R_M= \\{R:0\le R\le M-3,\ R\not\equiv M\pmod2\\} \\]

with:

\\[ L=M-R,\qquad U=M+R \\]

We choose the lower endpoint as the canonical source.

### **Paired modular strike rule**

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

### **Proper composite-owner rule**

A prime \\(q\\) is a proper composite obstruction to endpoint \\(x\\) when:

\\[ \boxed{q\mid x,\qquad q\<x} \\]

For a prime first owner of a composite endpoint, the stronger square-root relationship is:

\\[ \boxed{q^2\le x} \\]

The latter gives the exact active LPF-owner frontier.

Prime endpoint self-zeros remain available as valid prime sources.

### **CRT safe-source count**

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

### **The prime-source target-divisor theorem**

For primes \\(p,q,r\\), the recent source `TrackBC_PrimeSourceTargetSupport.lean` proves:

\\[ \boxed{ p\mid(p+qr) \iff p=q\ \lor\ p=r } \\]

This gives a precise target-divisibility restriction for a lower prime source \\(p\\) whose upper complement is a semiprime \\(qr\\).

It preserves the prime-source equality alternatives in the resonant case.

## **15. Prime ownership under WaveSet translation and Flicker**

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

### **Raw owner phase and species can be followed together**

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

### **Exact next-prime wave expansion**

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

## **16. First-owner overlap accounting and the cubic frontier**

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

### **Cubic cutoff and two-factor structure**

Suppose every prime factor of a positive integer \\(x\\) exceeds a cutoff \\(B\\), and:

\\[ x<(B+1)^3 \\]

Then:

\\[ \boxed{\Omega_5(x)\le2} \\]

Thus the admissible multiplicative species are a prime, a prime square, or a mixed semiprime.

For an all-composite subcarrier, the retained forms are:

\\[ q^2\qquad\text{or}\qquad qr,\quad q\<r \\]

with the smaller prime \\(q\\) providing LPF ownership.

This is the mathematical foundation of the kernel's cubic source/cofactor reduction.

### **Exact second-order overlap**

Within a carrier where each member has at most two distinct active tail-prime divisors, inclusion–exclusion gives:

\\[ \boxed{ \left|\bigcup_q Z_q\right| = \sum_q|Z_q| - \sum\_{q\<r}|Z_q\cap Z_r| } \\]

The V72 BC16 source contains `triple_free_union_pair_balance` and associated native second-order balance theorems.

This gives the precise overlap correction under the stated tail-factor bound.

The first-owner formulation and second-order incidence formulation provide two exact ways of accounting for the same distinct physical composite population.

## **17. The latest native prime-source/cofactor reduction**

The V72 BC15 and BC16 sources connect the preceding owner machinery directly to Goldbach countercase analysis.

Fix \\(M\ge3\\) and a cubic cutoff \\(z\\) satisfying the native frontier condition.

Define:

\\[ S(M,z)= \\{R\in Q^\*(M,z):M-R\text{ is prime}\\} \\]

This is the shield-aligned prime-lower source carrier.

Let:

\\[ B(M,z)= \\{R\in S(M,z):M+R\text{ is composite}\\} \\]

be the corresponding source-obstruction carrier.

### **Unique upper-composite cofactor source**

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

### **Resonant source condition**

If:

\\[ q\mid2M \\]

and the lower endpoint is prime, the source compatibility rule gives:

\\[ \boxed{q+qk=2M} \\]

The source therefore equals \\(q\\).

The BC15 source proves that each such resonant cofactor slot has at most one eligible cofactor.

### **Exact Goldbach source balance**

The central BC15 theorem is:

`witness_square_mixed_balance`

It proves:

\\[ \boxed{ \begin{aligned} |\operatorname{GoldbachSet}(M)| + \sum\_{q=z+1}^{2M}\bigl( &|\operatorname{SquareCofactors}\_{M,z,q}|\\\ +&|\operatorname{MixedCofactors}\_{M,z,q}| \bigr) = |S(M,z)| \end{aligned} } \\]

for \\(M\ge3\\) and the stated cubic frontier.

This is an **exact universal Lean source theorem**, quantified over arbitrary \\(M\\) and admissible cutoffs.

It classifies every prime-lower source as either a Goldbach witness or an upper-composite obstruction in the selected native carrier.

### **Countercase saturation characterization**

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

## **18. Exact proof status and numerical bounds**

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

### **Independent finite research verification**

The reviewed research includes the following bounded audits.

- The October 23 S05 factorial/primorial/CRT review reports **394,747 passing arithmetic assertions**.
- The October 23 S08 owner/overlap/semiprime review reports **29,685 passing assertions**, including midpoint checks for \\(M=3,\ldots,500\\).
- The October 24 ExactSignature audit reports **100,000 unique integer signatures** over integers 1 through 100,000, with zero reported verification errors.

These are finite computational certifications. The universal theorems listed above have their separate quantified mathematical domains and supplied Lean source proofs.

### **Current source provenance**

For this response, I directly inspected the current V5 first-owner and generator sources, plus the V72 BC15–BC17 native owner/cofactor sources.

The older K01, S01, S05 and S08 checkpoints supply the detailed source-audit records, bounded validations and theorem provenance. A current host acceptance receipt would be the corresponding compilation-level verification for the V5 snapshot.

## **19. How these results fit together**

The complete structure can be summarized as follows.

**All-integer modular procession**

Every integer · Every selected modulus · Exact quotient/remainder

**Unique first-owner relation**

First zero · Least prime factor · Disjoint owner layers

**Prime-source generation**

Active stages + square-root survivors + pulse successor

**Composite-owner structure**

LPF/GPF · Semiprimes · Exponent fibers · Exact Species

**Factorial / Primorial / CRT / Wave and Flicker**

Exact phase and owner transport

**MUR / OMC / Goldbach source-owner ledger**

Reflected endpoints · Proper owner strikes · Cofactor populations · Survivor reserve

The most important distinction is between the **prime-source alphabet** and the **composite-owner population**.

The prime generator determines which prime labels exist within every chosen ceiling. First ownership assigns each composite to one of those labels. PrimeEX records all contributing primes and their exact powers. The modular wave system records where those structures occur. The mirrored MUR/OMC system determines how the source and owner structures interact in a fixed even-target frame.

The source-level universal theorems now provide:

\\[ \boxed{ \begin{gathered} \text{Exact native prime generation}\\\ +\ \text{Unique composite ownership}\\\ +\ \text{Exact source/exponent classification}\\\ +\ \text{Exact modular and physical counting} \end{gathered} } \\]

The corresponding universal Goldbach closure target is the positive source-survivor inequality:

\\[ \boxed{ \forall M\ge3,\qquad \operatorname{CofactorMass}(M,z_M)+1 \le |\operatorname{SourceRows}(M,z_M)| } \\]

for the canonical cubic cutoff \\(z_M\\), or an equivalent strict reserve in the full native envelope.

That is the exact point where native prime generation, first ownership, prime-source identities and composite-owner accounting converge into the final Goldbach proof program.

-------------------


# **PrimeEX Complementary Carries and Signed Stage Discrepancy**

### **Mathematical reference for the 5UP–MUR–OMC–FiberSpace research**

These two subjects describe different but complementary parts of the project's arithmetic.

**PrimeEX complementary carries** connect the complete prime-factor/exponent structure of an integer to its reflected complement, while retaining quotient, remainder, borrowing, carrying, and physical endpoint placement.

**Signed stage discrepancy** measures how the actual physical population changes at each prime stage relative to the ideal paired-residue survival rate. Its signed contributions combine through an exact telescoping identity.

Together, they provide a framework for tracking both **where a composite obstruction occurs** and **how its contribution changes the number of surviving physical candidates**.

The project's source material contains two specific kinds of complementary carry that should be distinguished:

- **Modular quotient/residual carries:** exact Euclidean carry and borrow during reflection \\(L+U=E\\). These are supported by the native modular and physical QR theorem chains.
- **PrimeEX exponent-depth transport:** exact divisibility and exponent information attached to the two endpoints, their cofactors, and their modular residues.

The combined PrimeEX–carry construction is a useful integration of these established structures. I will distinguish its universally valid arithmetic from the additional native cross-interface theorems proposed for integration.

## **1. The central arithmetic relationship**

Let

\\[ E=2M,\qquad M\ge3, \\]

and consider a physical candidate radius \\(R\\) with endpoints

\\[ L=M-R,\qquad U=M+R. \\]

Their fundamental conservation equation is

\\[ \boxed{L+U=2M.} \\]

For any positive modulus \\(d\\), the full modular signatures of \\(L\\) and \\(U\\) include their quotients and residues:

\\[ L=dQ_L+r_L, \qquad U=dQ_U+r_U. \\]

These coordinates satisfy the universal relationship

\\[ \boxed{ d(Q_L+Q_U)+(r_L+r_U)=E. } \\]

PrimeEX adds the prime-support and exponent information

\\[ \operatorname{PrimeEX}(L) = \\{(p,v_p(L)):p\mid L\\}, \\]

\\[ \operatorname{PrimeEX}(U) = \\{(p,v_p(U)):p\mid U\\}. \\]

Signed stage discrepancy then aggregates the effects of proper prime obstructions across this same physical carrier.

The central signed survival formula is

\\[ \boxed{ G(M)=I\_{\mathrm{physical}}(M)-D\_{\mathrm{physical}}(M), } \\]

where \\(G(M)\\) is the exact number of canonical Goldbach witnesses, \\(I\_{\mathrm{physical}}\\) is the native ideal paired-sieve mass, and \\(D\_{\mathrm{physical}}\\) is the cumulative signed correction.

The October 17 K07-002 source review records the corresponding native theorem

\\[ \boxed{ D\_{\mathrm{modular}}(M) = D\_{\mathrm{physical}}(M). } \\]

These equations connect modular coordinates, first-owner populations, and physical Goldbach cardinality. The latter equality and the Goldbach-cardinality identity are stated in the inspected native Lean source for their indicated domains.

# **Part I — PrimeEX complementary carries**

## **2. Native PrimeEX coordinates**

For any positive integer \\(N\\), unique prime factorization gives

\\[ \boxed{ N=\prod\_{p\in\operatorname{supp}(N)}p^{e_p(N)}. } \\]

Here

\\[ e_p(N)=v_p(N) \\]

is the native prime exponent.

The native distinct-support and total-depth statistics are

\\[ \boxed{ \omega\_{\rm5UP}(N)=|\operatorname{supp}(N)| } \\]

and

\\[ \boxed{ \Omega\_{\rm5UP}(N)=\sum_pe_p(N). } \\]

For a composite number, the Unit Procession also retains

\\[ \boxed{ \operatorname{LPF}(N)=\min\operatorname{supp}(N) } \\]

and

\\[ \boxed{ Z(N)=\frac{N}{\operatorname{LPF}(N)}. } \\]

The PrimeEX representation preserves a distinction between prime support and exponent multiplicity. A number such as \\(45=3^2\cdot5\\) has

\\[ \omega\_{\rm5UP}(45)=2,\qquad \Omega\_{\rm5UP}(45)=3. \\]

Its first owner is 3, while its PrimeEX profile retains both the 3-depth of 2 and the 5-depth of 1.

**Universal theorem:** For every integer \\(N\ge2\\), the prime-support/exponent representation uniquely reconstructs \\(N\\).

The project's K08-008 source review also documents exact native realization, signature-minimum, support reconstruction, GPF, and exponent-depth results.

## **3. The basic complementary quotient–remainder theorem**

Let

\\[ E=dQ+s, \qquad L=dA+r, \\]

where

\\[ d>0,\qquad0\le r,s\<d,\qquad0\le L\le E. \\]

Set

\\[ U=E-L. \\]

Then

\\[ U=d(Q-A)+(s-r). \\]

There are two exact cases.

### **Case A — Complement without borrowing**

When \\(r\le s\\),

\\[ \boxed{ U=d(Q-A)+(s-r). } \\]

Therefore,

\\[ \boxed{ Q_U=Q-A,\qquad r_U=s-r. } \\]

### **Case B — Complement with borrowing**

When \\(r>s\\),

\\[ U=d(Q-A-1)+(s+d-r). \\]

Therefore,

\\[ \boxed{ Q_U=Q-A-1,\qquad r_U=s+d-r. } \\]

Combining the cases,

\\[ \boxed{ (Q_U,r_U)= \begin{cases} (Q-A,\ s-r),&r\le s,\\\ (Q-A-1,\ s+d-r),&r>s. \end{cases} } \\]

This is the exact OMC complementary-borrow formula recorded in the project's S03 mathematical/source review as equation S03.7.

It is valid for every integer scale satisfying the displayed domain.

### **Proof**

Euclidean division requires

\\[ 0\le r_U\<d. \\]

When \\(r\le s\\), the difference \\(s-r\\) already lies in this interval.

When \\(r>s\\), adding \\(d\\) yields

\\[ 0\<s+d-r\<d. \\]

The quotient decreases by one to preserve the original integer \\(U\\).

The two branches follow by Euclidean uniqueness.

## **4. Complementary carry and borrow in midpoint coordinates**

The preceding theorem becomes especially informative when both endpoints are expressed relative to the midpoint.

Write

\\[ M=dq+s,\qquad R=dt+r, \\]

with

\\[ 0\le s,r\<d. \\]

Define the lower-side borrow indicator

\\[ \boxed{ b_d(M,R)=\mathbf1\_{\\{r>s\\}}. } \\]

Define the upper-side carry indicator

\\[ \boxed{ c_d(M,R)= \left\lfloor\frac{s+r}{d}\right\rfloor = \mathbf1\_{\\{s+r\ge d\\}}. } \\]

The exact lower endpoint coordinates are

\\[ \boxed{ Q_L=q-t-b_d, } \\]

\\[ \boxed{ r_L=s-r+d\\,b_d. } \\]

The exact upper endpoint coordinates are

\\[ \boxed{ Q_U=q+t+c_d, } \\]

\\[ \boxed{ r_U=s+r-d\\,c_d. } \\]

Adding their quotient coordinates gives

\\[ \boxed{ Q_L+Q_U=2q+c_d-b_d. } \\]

Adding their remainders gives

\\[ \boxed{ r_L+r_U=2s+d(b_d-c_d). } \\]

Thus

\\[ \begin{aligned} d(Q_L+Q_U)+r_L+r_U &=d(2q+c_d-b_d)+2s+d(b_d-c_d)\\\ &=2dq+2s\\\ &=2M. \end{aligned} \\]

The borrow and carry terms cancel exactly in the reconstructed integer sum.

This gives a useful **complementary carry conservation identity**:

\\[ \boxed{ d(c_d-b_d)+(r_L+r_U-2s)=0. } \\]

It holds for every positive modulus and every legal midpoint/radius pair.

### **Interpretation**

The lower and upper endpoint modular processes are coupled through the same midpoint residue \\(s=M\bmod d\\).

A change in the lower quotient caused by borrowing is reflected in the sum of endpoint residues.

A change in the upper quotient caused by carrying is compensated by the corresponding reduction of its remainder.

The exact pair contains all of this information even when its reduced residue signature has only one or two coordinates.

## **5. Worked carry example**

Let

\\[ M=30,\qquad R=9,\qquad d=7. \\]

Then

\\[ L=21,\qquad U=39, \qquad L+U=60. \\]

The midpoint and radius coordinates are

\\[ 30=7\cdot4+2, \\]

\\[ 9=7\cdot1+2. \\]

Thus

\\[ q=4,\ s=2,\ t=1,\ r=2. \\]

The lower borrow is zero because \\(r=s\\).

The upper carry is zero because \\(s+r=4<7\\).

Therefore

\\[ Q_L=4-1=3,\quad r_L=0, \\]

\\[ Q_U=4+1=5,\quad r_U=4. \\]

We recover

\\[ 21=7\cdot3+0, \\]

\\[ 39=7\cdot5+4. \\]

Now change the physical radius to \\(R=11\\), retaining \\(M=30,d=7\\).

Then

\\[ R=7\cdot1+4, \\]

so \\(r=4>s=2\\), giving a lower borrow of 1.

Also \\(s+r=6<7\\), giving an upper carry of 0.

Therefore

\\[ L=19=7\cdot2+5, \\]

\\[ U=41=7\cdot5+6. \\]

The complementary relation remains

\\[ \boxed{19+41=60.} \\]

The quotient sum changes from 8 to 7, while the residue sum changes from 4 to 11. Together they preserve the target exactly.

## **6. PrimeEX exponent visibility through modular anchors**

The complementary QR representation reconstructs the absolute endpoint integer. PrimeEX supplies its prime-factor exponent profile.

For prime \\(p\\), define

\\[ e_N(p)=v_p(N). \\]

For any integer \\(a\ge0\\),

\\[ \boxed{ p^a\mid N \iff N\bmod p^a=0. } \\]

For positive \\(N\\), the exact exponent frontier is

\\[ \boxed{ e_N(p)=a \iff p^a\mid N\ \land\ p^{a+1}\nmid N. } \\]

Equivalently,

\\[ \boxed{ e_N(p)=a \iff N\bmod p^a=0\ \land\ N\bmod p^{a+1}\ne0. } \\]

These are universal prime-power arithmetic identities.

### **6.1 The anchor visibility theorem**

Let \\(B\\) be a positive anchor and suppose

\\[ p^a\mid B. \\]

Then

\\[ \boxed{ (N\bmod B)\bmod p^a=N\bmod p^a. } \\]

Hence

\\[ \boxed{ p^a\mid N \iff (N\bmod B)\bmod p^a=0. } \\]

The K08-008 source review documents this theorem in `TrackF_EX_BoundedDepthCoordinates.lean`, together with its native exponent-frontier theorems.

For a prime \\(p\\) and positive carrier and anchor, the visible depth is

\\[ \boxed{ d_B(N,p)=\min(e_N(p),e_B(p)). } \\]

The source theorem states

\\[ \boxed{ a\le d_B(N,p) \iff p^a\mid N\ \land\ p^a\mid B. } \\]

When

\\[ d_B(N,p)\<e_B(p), \\]

the visible depth equals the actual native exponent:

\\[ \boxed{d_B(N,p)=e_N(p).} \\]

When the visible depth reaches the anchor's exponent depth, it certifies

\\[ \boxed{e_N(p)\ge e_B(p).} \\]

This is the exact interpretation of an anchor's exponent-depth visibility.

### **6.2 Example: the primorial depth boundary**

Consider

\\[ N_1=9,\qquad N_2=39. \\]

Both have the same remainder modulo 30:

\\[ 9\bmod30=39\bmod30=9. \\]

Their native 3-exponents differ:

\\[ v_3(9)=2,\qquad v_3(39)=1. \\]

The anchor \\(B=30\\) contains one factor of 3:

\\[ v_3(30)=1. \\]

Consequently,

\\[ d\_{30}(9,3)=d\_{30}(39,3)=1. \\]

Using the deeper anchor \\(B=90\\),

\\[ v_3(90)=2. \\]

Then

\\[ d\_{90}(9,3)=2, \\]

\\[ d\_{90}(39,3)=1. \\]

The anchor now distinguishes the two exponent depths.

The complete quotient/remainder pairs also distinguish the original integers:

\\[ 9=30\cdot0+9, \\]

\\[ 39=30\cdot1+9. \\]

This example is explicitly preserved in K08-008.

**Application:** An arbitrary anchor can retain all native exponent information through the complete QR coordinate, while the residue alone provides prime-power visibility up to the anchor's corresponding exponent depth.

## **7. PrimeEX complementary valuation rules**

There is an additional precise mathematical relationship between the PrimeEX profiles of the target and its complementary endpoints.

For positive endpoints

\\[ L+U=E, \\]

fix a prime \\(p\\).

Define

\\[ a=v_p(E),\qquad b=v_p(L),\qquad c=v_p(U). \\]

Since

\\[ U=E-L, \\]

the \\(p\\)-adic valuation satisfies

\\[ \boxed{ v_p(U)\ge\min(v_p(E),v_p(L)). } \\]

Furthermore, whenever

\\[ v_p(E)\ne v_p(L), \\]

the valuation is exactly the smaller of the two:

\\[ \boxed{ v_p(U)=\min(v_p(E),v_p(L)). } \\]

The symmetric statements hold on exchanging \\(L\\) and \\(U\\).

### **Proof of the equality rule**

Suppose

\\[ v_p(E)=a\<b=v_p(L). \\]

Write

\\[ E=p^ae,\qquad L=p^b\ell, \\]

where \\(p\nmid e\\) and \\(p\nmid\ell\\).

Then

\\[ U=p^a(e-p^{b-a}\ell). \\]

The expression in parentheses is coprime to \\(p\\), because the first term is a unit modulo \\(p\\) and the second is divisible by \\(p\\).

Thus

\\[ v_p(U)=a. \\]

The other ordering is symmetric.

### **7.1 Equal-depth complementary cancellation**

If

\\[ v_p(E)=v_p(L)=a, \\]

write

\\[ E=p^ae,\qquad L=p^a\ell \\]

with \\(p\nmid e\ell\\).

Then

\\[ \boxed{ v_p(U)=a+v_p(e-\ell). } \\]

The difference of the unit parts determines how much additional exponent depth appears in the complement.

This can be viewed as a **prime-exponent complementary carry**: cancellation at one \\(p\\)-adic digit can promote the complementary endpoint into a deeper prime-power zero fiber.

It is a universal arithmetic consequence of unique prime factorization and the valuation laws.

### **Example: complementary 3-depth**

Take

\\[ E=60,\qquad L=15,\qquad U=45. \\]

Then

\\[ v_3(E)=1,\qquad v_3(L)=1, \\]

while

\\[ v_3(U)=2. \\]

Indeed,

\\[ 60=3\cdot20, \\]

\\[ 15=3\cdot5, \\]

and

\\[ 45=3(20-5)=3\cdot15=3^2\cdot5. \\]

The unit-part subtraction supplies an additional factor of 3.

For comparison, the pair

\\[ 21+39=60 \\]

has

\\[ v_3(21)=1,\qquad v_3(39)=1. \\]

Both pairs satisfy the same target divisibility condition, and their complementary unit residues give different exponent-depth outcomes.

This provides an exact explanation for additional prime-power depth along resonant endpoint pairs.

## **8. Prime-power resonance and complementary carries**

The two Goldbach endpoints satisfy

\\[ L+U=E. \\]

For every prime power \\(p^a\\),

\\[ \boxed{ p^a\mid L\ \land\ p^a\mid U \iff p^a\mid L\ \land\ p^a\mid E. } \\]

Equivalently, shared \\(p^a\\)-divisibility occurs precisely when

\\[ L\equiv0\pmod{p^a} \\]

and

\\[ E\equiv0\pmod{p^a}. \\]

This extends the paired-ray collision law from prime stages to arbitrary prime-power depth.

The native prime-stage resonance count is

\\[ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} \\]

The deeper prime-power counterpart is

\\[ \boxed{ \nu\_{p^a}(E)= \begin{cases} 1,&p^a\mid E,\\\ 2,&p^a\nmid E. \end{cases} } \\]

The higher-depth sequence

\\[ \nu_p(E),\nu\_{p^2}(E),\nu\_{p^3}(E),\ldots \\]

therefore records precisely where the paired reflected residue classes remain merged and where they separate.

For positive \\(E\\), the transition is determined by its native exponent \\(v_p(E)\\).

### **Application to Exact Species**

A shared prime stage may contribute one distinct obstruction label to the paired MUR incidence ledger while carrying different exponent depths on the lower and upper endpoints.

Thus the complete state can retain

\\[ \boxed{ \bigl( p,\ v_p(E),\ v_p(L),\ v_p(U),\ b\_{p^a}(M,R),\ c\_{p^a}(M,R) \bigr). } \\]

This is a proposed enriched PrimeEX carry state built from exact arithmetic coordinates.

It preserves the distinction between a single paired prime-stage strike and the multiplicity of that prime in either endpoint.

## **9. Quotient carries, exponent depth, and native physical species**

The native K08-008 and S03 source reviews identify several closely related theorem families:

| Native theorem family                                             | Mathematical role                             | Evidence                              |
| ----------------------------------------------------------------- | --------------------------------------------- | ------------------------------------- |
| `quotient_residual_exact`                                         | Complete quotient/remainder reconstruction    | Inspected Lean theorem                |
| `exact_power_frontier_iff_residues`                               | Exact prime-power depth test                  | Inspected Lean theorem                |
| `anchor_residue_preserves_power`                                  | Certified anchor visibility                   | Inspected Lean theorem                |
| `visibleDepth_at_least_iff`                                       | Minimum of carrier and anchor exponent depths | Inspected Lean theorem                |
| `signature_complement_noBorrow` / `signature_complement_borrow`   | Exact complementary QR transfer               | Inspected source chain                |
| `radiusQRState_quotient_carry`                                    | Physical radius QR carry relation             | Registered native source declaration  |
| `radiusQRState_upper_noBorrow` / `radiusQRState_upper_withBorrow` | Complementary endpoint QR cases               | Registered native source declarations |
| `ownerPhaseCell` and `speciesPhaseCell` theorems                  | Phase-resolved owner/species partitions       | Registered native source declarations |

The physical carry and PrimeEX depth structures can be joined by a typed state retaining both endpoint integers, their QR coordinates, and their native factorization profiles.

The combined state is especially useful when two physical candidates share a modular phase but have different absolute factor species.

For example,

\\[ 31\equiv91\pmod{30}, \\]

while 31 is prime and

\\[ 91=7\cdot13 \\]

is a mixed semiprime.

This is why a source-to-species transport should retain the complete integer and its native factorization in addition to the residue.

**Sources:** [K08-008 — Native PrimeEX, Bounded Depth, and Signed Physical Transport](https://drive.google.com/file/d/1BmCr1Pm9uzDGwMZbdy9TNm6ZTWZJqloY/view?utm_source=chatgpt.com) and [S03 — Full Modular OMC, Ordered Cosets and Complementary Borrow](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com).

# **Part II — Signed stage discrepancy**

## **10. The physical prime-stage population**

For the canonical odd physical carrier at midpoint \\(M\ge3\\), define

\\[ \boxed{ \mathcal U_M = \\{R:0\le R\le M-3,\ R\bmod2\ne M\bmod2\\}. } \\]

Its cardinality is

\\[ \boxed{ A(M)= \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

The associated endpoints are

\\[ L_R=M-R,\qquad U_R=M+R. \\]

Let the active odd prime-stage inventory be

\\[ \boxed{ \mathcal P_M = \\{p:p\text{ odd prime},\ p\le\lfloor\sqrt{2M}\rfloor\\}. } \\]

Every composite odd endpoint in the physical carrier has a proper prime factor in this inventory.

At stage \\(p\\), define the proper obstruction set

\\[ \boxed{ H_p= \\{R\in\mathcal U_M: (p\mid L_R\land p\<L_R) \lor (p\mid U_R\land p\<U_R) \\}. } \\]

Let \\(B_p\\) be the physical candidates surviving all earlier active stages.

The newly obstructed positions are

\\[ \boxed{ N_p=B_p\cap H_p. } \\]

Write

\\[ S_p=|B_p|, \qquad n_p=|N_p|. \\]

The exact physical stage recurrence is

\\[ \boxed{ S\_{\operatorname{next}(p)} = S_p-n_p. } \\]

These quantities count distinct physical radii.

## **11. The paired ideal residue rate**

At an odd prime stage \\(p\\), the lower and upper raw divisibility rays are

\\[ R\equiv M\pmod p, \\]

\\[ R\equiv-M\pmod p. \\]

The rays coincide when

\\[ p\mid2M. \\]

Their number of distinct residue classes is

\\[ \boxed{ \nu_p(2M)= \begin{cases} 1,&p\mid2M,\\\ 2,&p\nmid2M. \end{cases} } \\]

The complete-period paired survival fraction is

\\[ \boxed{ f_p(M)=\frac{p-\nu_p(2M)}p =1-\frac{\nu_p(2M)}p. } \\]

For instance:

- A stage \\(p=3\\) dividing \\(2M\\) has ideal fraction \\(2/3\\).
- A stage \\(p=3\\) coprime to \\(2M\\) has ideal fraction \\(1/3\\).
- A stage \\(p=7\\) with two distinct rays has ideal fraction \\(5/7\\).

These fractions are exact CRT complete-period proportions. Signed discrepancy records the relationship between those fractions and the actual physical population at its real placement.

## **12. Definition of signed stage discrepancy**

The project's integer-scaled local discrepancy is

\\[ \boxed{ \Delta_p(M) = p\\,n_p-\nu_p(2M)S_p. } \\]

This is the difference between the actual number of newly blocked physical candidates, multiplied by \\(p\\), and the corresponding ideal residue incidence amount.

Equivalently,

\\[ \boxed{ \frac{\Delta_p(M)}p = n_p-\frac{\nu_p(2M)}pS_p. } \\]

This expression retains its arithmetic sign.

- When \\(\Delta_p>0\\), the actual new-hit count exceeds the ideal stage amount.
- When \\(\Delta_p=0\\), the actual new-hit count equals that amount.
- When \\(\Delta_p<0\\), the physical stage preserves more candidates than the ideal rate predicts.

For an all-target physical certificate, both favorable and unfavorable discrepancies enter the same signed telescope.

### **12.1 Exact stage identity**

By the survivor recurrence,

\\[ S\_{\mathrm{after}}=S_p-n_p. \\]

Substitute

\\[ n_p=\frac{\nu_p S_p+\Delta_p}{p}. \\]

Then

\\[ \begin{aligned} S\_{\mathrm{after}} &=S_p-\frac{\nu_pS_p+\Delta_p}{p}\\\ &=\frac{p-\nu_p}{p}S_p-\frac{\Delta_p}{p}. \end{aligned} \\]

Thus

\\[ \boxed{ S\_{\mathrm{after}} = f_pS_p-\frac{\Delta_p}{p}. } \\]

This is the fundamental signed stage-discrepancy identity.

**Universal scope:** Every finite physical candidate population and active prime stage for which \\(S_p,n_p\\) represent the exact before-set and newly blocked set.

It is a finite-set conservation identity expressed in real or rational arithmetic.

## **13. The complete signed telescope**

Order the active odd prime stages:

\\[ p_1\<p_2<\cdots\<p_t. \\]

Let

\\[ f_i=\frac{p_i-\nu\_{p_i}(2M)}{p_i} \\]

and

\\[ \Delta_i=p_i n_i-\nu\_{p_i}(2M)S_i. \\]

At each stage,

\\[ S\_{i+1}=f_iS_i-\frac{\Delta_i}{p_i}. \\]

Repeated substitution yields

\\[ \boxed{ S\_{t+1} = S_1\prod\_{i=1}^{t}f_i - \sum\_{i=1}^{t} \frac{\Delta_i}{p_i} \prod\_{j=i+1}^{t}f_j. } \\]

The original population is

\\[ S_1=A(M). \\]

The final physical survivor population is the actual Goldbach witness set.

Define the ideal physical mass

\\[ \boxed{ I\_{\rm physical}(M) = A(M)\prod\_{p\in\mathcal P_M}f_p(M). } \\]

Define the cumulative signed discrepancy

\\[ \boxed{ D\_{\rm physical}(M) = \sum\_{p\in\mathcal P_M} \frac{\Delta_p(M)}p \prod\_{\substack{q\in\mathcal P_M\\\q>p}}f_q(M). } \\]

Then

\\[ \boxed{ G(M)= I\_{\rm physical}(M) - D\_{\rm physical}(M). } \\]

This is the exact finite-stage telescoping identity for every \\(M\ge3\\).

### **13.1 Why the later-stage weights occur**

A discrepancy introduced at stage \\(p\\) affects the number entering every subsequent stage.

Its contribution therefore carries the multiplicative survival factors of the later stages.

The weight attached to \\(\Delta_p\\) is

\\[ \boxed{ w_p(M)= \frac1p \prod\_{\substack{q\in\mathcal P_M\\\q>p}}f_q(M). } \\]

For odd prime stages, these weights are positive.

Thus

\\[ \boxed{ D\_{\rm physical}(M) = \sum\_{p\in\mathcal P_M}w_p(M)\Delta_p(M). } \\]

The overall discrepancy is a signed weighted sum, rather than an unsigned total of individual stage errors.

## **14. Exact Goldbach positivity criterion**

The native identity gives

\\[ G(M)=I\_{\rm physical}(M)-D\_{\rm physical}(M). \\]

Because \\(G(M)\\) is a nonnegative integer, the following equivalence holds:

\\[ \boxed{ G(M)>0 \iff D\_{\rm physical}(M)\<I\_{\rm physical}(M). } \\]

The countercase equality is

\\[ \boxed{ G(M)=0 \iff D\_{\rm physical}(M)=I\_{\rm physical}(M). } \\]

These are exact universal equivalences for every \\(M\ge3\\).

The K07-002 native modular adapter proves

\\[ \boxed{ D\_{\rm modular}(M)=D\_{\rm physical}(M). } \\]

Consequently,

\\[ \boxed{ G(M)>0 \iff D\_{\rm modular}(M)\<I\_{\rm physical}(M). } \\]

This is the signed stage-discrepancy closure interface already present in the source-inspected native theorem chain.

A universally certified strict discrepancy inequality for all \\(M\ge M_0\\), together with a finite base, would supply the corresponding all-even Goldbach theorem.

## **15. Worked example — target&#x20;**\\(E=34\\)

Take

\\[ M=17,\qquad E=34. \\]

The physical carrier has

\\[ A(17)=\left\lfloor\frac{16}{2}\right\rfloor=8 \\]

candidate radii.

The active odd stages are 3 and 5.

The K07-002 ledger gives

| Stage     | Before \\(S_p\\) | Raw hits | New hits \\(n_p\\) | Prior hits | Endpoint correction | After |
| --------- | ---------------- | -------- | ------------------ | ---------- | ------------------- | ----- |
| \\(p=3\\) | 8                | 5        | 4                  | 0          | 1                   | 4     |
| \\(p=5\\) | 4                | 3        | 0                  | 2          | 1                   | 4     |

Since neither 3 nor 5 divides 34,

\\[ \nu_3=\nu_5=2. \\]

At stage 3,

\\[ \Delta_3=3(4)-2(8)=-4. \\]

At stage 5,

\\[ \Delta_5=5(0)-2(4)=-8. \\]

The ideal physical mass is

\\[ \begin{aligned} I\_{\rm physical}(17) &=8\left(\frac{3-2}{3}\right) \left(\frac{5-2}{5}\right)\\\ &=\frac85. \end{aligned} \\]

The cumulative discrepancy is

\\[ \begin{aligned} D\_{\rm physical}(17) &=\frac{-4}{3}\frac35+\frac{-8}{5}\\\ &=-\frac{12}{5}. \end{aligned} \\]

The final survivor count is

\\[ \boxed{ G(17)=\frac85-\left(-\frac{12}{5}\right)=4. } \\]

The actual pairs are

\\[ \boxed{ (3,31),\ (5,29),\ (11,23),\ (17,17). } \\]

This displays how favorable stage discrepancies accumulate to a larger physical survivor count than the ideal complete-period mass.

## **16. Worked example — target&#x20;**\\(E=60\\)

Now take

\\[ M=30,\qquad E=60. \\]

The physical carrier has 14 positions.

The active odd prime stages are 3, 5, and 7.

The K07-002 ledger gives:

| Stage | Before | New | \\(\nu_p(60)\\) | Signed discrepancy \\(\Delta_p\\) | After |
| ----- | ------ | --- | --------------- | --------------------------------- | ----- |
| 3     | 14     | 5   | 1               | \\(15-14=1\\)                     | 9     |
| 5     | 9      | 2   | 1               | \\(10-9=1\\)                      | 7     |
| 7     | 7      | 1   | 2               | \\(7-14=-7\\)                     | 6     |

The ideal mass is

\\[ \begin{aligned} I\_{\rm physical}(30) &=14\cdot\frac23\cdot\frac45\cdot\frac57\\\ &=\frac{16}{3}. \end{aligned} \\]

The signed correction is

\\[ \begin{aligned} D\_{\rm physical}(30) &= \frac13\frac45\frac57 + \frac15\frac57 - \frac77\\\ &=\frac4{21}+\frac17-1\\\ &=-\frac23. \end{aligned} \\]

Therefore,

\\[ \boxed{ G(30)=\frac{16}{3}-\left(-\frac23\right)=6. } \\]

The actual pairs are

\\[ \boxed{ (7,53),\ (13,47),\ (17,43),\ (19,41),\ (23,37),\ (29,31). } \\]

This example contains positive stage discrepancies at 3 and 5 and a larger negative discrepancy at 7.

The final survivor count follows from their exact weighted combination.

## **17. Raw incidence, prior overlap, and signed discrepancy**

The native physical ledger distinguishes raw modular hits from proper new-owner hits.

At stage \\(p\\), let

\\[ R_p^{\rm raw} \\]

be the raw divisibility-hit set.

Its exact partition is

\\[ \boxed{ R_p^{\rm raw} = N_p\ \dot\cup\ O_p\ \dot\cup\ C_p, } \\]

where \\(O_p\\) represents prior proper hits and \\(C_p\\) represents endpoint-equality correction.

The raw hit count is

\\[ h_p=|N_p|+|O_p|+|C_p|. \\]

Define the raw signed error

\\[ \boxed{ \varepsilon_p^{\rm raw} = ph_p-\nu_pS_p. } \\]

Substitution into the stage discrepancy gives

\\[ \begin{aligned} \Delta_p &=p|N_p|-\nu_pS_p\\\ &=\varepsilon_p^{\rm raw} -p|O_p|-p|C_p|. \end{aligned} \\]

Hence the exact identity is

\\[ \boxed{ \Delta_p+p|O_p|+p|C_p| = \varepsilon_p^{\rm raw}. } \\]

This shows how the native proper-stage discrepancy is obtained from the raw modular phase error by including the prior-overlap and endpoint-correction accounting.

The K07-002 adapter further decomposes prior hits:

\\[ O_p=O_p^{\rm same}\ \dot\cup\ O_p^{\rm cross}. \\]

Therefore,

\\[ \boxed{ \Delta_p + p|O_p^{\rm same}| + p|O_p^{\rm cross}| + p|C_p| = \varepsilon_p^{\rm raw}. } \\]

This is an exact connection among signed discrepancy, owner classifications, and modular ray incidence.

At \\(E=60,p=7\\), the raw ledger gives four raw hits, one new hit, two prior hits, and one endpoint correction.

The raw signed error is

\\[ \varepsilon_7^{\rm raw} =7(4)-2(7)=14. \\]

The correction total is

\\[ 7(2+1)=21. \\]

Thus

\\[ \boxed{\Delta_7=14-21=-7.} \\]

This is a concrete example of the owner-overlap corrections changing the sign of the local stage discrepancy.

# **Part III — Signed modular phases and exact averaging**

## **18. Complete-orbit phase cancellation**

The signed stage discrepancy has a useful relationship to CRT translation phases.

Fix a finite population \\(S\\) of integer offsets and an odd prime \\(p\\).

For each translation phase \\(a\bmod p\\), let

\\[ H_p(a)= \\#\\{R\in S: R+a\equiv M\text{ or }-M\pmod p\\}. \\]

Write \\(\nu_p\\) for the number of distinct forbidden classes.

Every fixed offset \\(R\\) encounters exactly \\(\nu_p\\) forbidden classes as \\(a\\) runs through a complete residue cycle modulo \\(p\\).

Therefore, by double counting,

\\[ \boxed{ \sum\_{a=0}^{p-1}H_p(a)=\nu_p|S|. } \\]

Define the translated raw phase error

\\[ \boxed{ \varepsilon_p(a) = pH_p(a)-\nu_p|S|. } \\]

Summing over the complete phase orbit gives

\\[ \begin{aligned} \sum\_{a=0}^{p-1}\varepsilon_p(a) &= p\sum\_{a=0}^{p-1}H_p(a) -p\nu_p|S|\\\ &=0. \end{aligned} \\]

Thus,

\\[ \boxed{ \sum\_{a=0}^{p-1}\varepsilon_p(a)=0. } \\]

This is an exact universal finite-translation identity for a fixed population and complete modulus orbit.

### **18.1 CRT period replication**

Let \\(P\\) be a positive period divisible by \\(p\\), and suppose the translated error function is \\(p\\)-periodic.

Then

\\[ \boxed{ \sum\_{a=0}^{P-1}\varepsilon_p(a) = \frac Pp \sum\_{a=0}^{p-1}\varepsilon_p(a) =0. } \\]

For the full prime-stage family, take

\\[ P=\prod\_{p\in\mathcal P_M}p. \\]

Because the stage weights \\(w_p\\) are independent of the anchor phase, their weighted raw errors also have zero complete-period sum:

\\[ \boxed{ \sum\_{a=0}^{P-1} \sum\_{p\in\mathcal P_M}w_p\varepsilon_p(a)=0. } \\]

This is the basis of the CRT phase-cancellation route in the project's K09-001 source review.

## **19. Raw-average to signed-average transport**

Suppose the translated stage data satisfy the exact partition

\\[ H_p(a)=N_p(a)+O_p(a), \\]

where \\(O_p(a)\\) includes the complete correction appropriate to the chosen translated raw and strict predicates.

Then

\\[ \Delta_p(a) = \varepsilon_p(a)-pO_p(a). \\]

Because \\(O_p(a)\ge0\\),

\\[ \boxed{ \Delta_p(a)\le\varepsilon_p(a). } \\]

Multiplying by the nonnegative signed-discrepancy stage weights and summing gives

\\[ \boxed{ D(a)\le E\_{\rm raw}(a). } \\]

The complete CRT orbit average consequently satisfies

\\[ \boxed{ \frac1P\sum\_{a=0}^{P-1}D(a)\le0. } \\]

This is a universal conditional mathematical theorem: the stated fixed-population, hit-partition, period-replication, and weight hypotheses determine the conclusion.

### **19.1 Finite averaging extraction**

For a nonempty finite family \\(A\\) and real-valued function \\(D\\),

\\[ \boxed{ \frac1{|A|}\sum\_{a\in A}D(a)\<T \quad\Longrightarrow\quad \exists a\in A:\ D(a)\<T. } \\]

The proof is the standard finite average inequality: at least one term is at most the average.

The K09-001 extraction theorem specializes this principle to a positive ideal survival threshold and a corresponding physical-target bridge.

The precise receiving premise is an inequality connecting each translated telescope to the actual Goldbach cardinality at the target. This bridge is the mathematical condition that turns a selected favorable CRT translation phase into a physically realized witness.

The project's K09-009 review preserves the same distinction between fixed-target physical first-owner stages and translated phase functions.

This provides a clear development direction: **combine phase cancellation with an exact translated-owner/physical-placement bridge, retaining every endpoint and owner guard.**

**Sources:** [K09-001 — CRT Phase Counts and Signed Cancellation](https://drive.google.com/file/d/1o4slnZ27IlNh-DlVi-uxhiQtUOFoqoE1/view?utm_source=chatgpt.com) and [K09-009 — Physical Ownership and Conditional CRT Bridges](https://drive.google.com/file/d/1Dja0bYz7z5dh0hNVg3qP1iQpriMBRfUu/view?utm_source=chatgpt.com).

# **Part IV — Signed target advancement and complementary carrying**

## **20. Two distinct physical movements**

There are two important ways to move a Goldbach candidate.

### **20.1 Fixed-target physical Wave movement**

Keep \\(E=2M\\) fixed and advance the lower endpoint by an admissible displacement \\(h\\):

\\[ L'=L+h,\qquad U'=U-h. \\]

The radius changes according to

\\[ R'=R-h. \\]

The endpoint product is

\\[ C=LU=M^2-R^2. \\]

Its exact change is

\\[ \begin{aligned} C' &=(L+h)(U-h)\\\ &=LU+h(U-L)-h^2. \end{aligned} \\]

Therefore,

\\[ \boxed{ C'-C=h(U-L)-h^2. } \\]

If \\(h=W\\) is a primorial or other modular period, this identity describes the exact product change across corresponding physical Wave positions.

It holds for every legal shifted pair.

### **20.2 Advancing the target while retaining the lower source**

Now increase the midpoint from \\(M\\) to \\(M+k\\).

Transport the radius by

\\[ \boxed{ R\longmapsto R+k. } \\]

Then

\\[ L'=M+k-(R+k)=M-R=L, \\]

so the lower endpoint is preserved.

The upper endpoint becomes

\\[ U'=M+k+(R+k)=U+2k. \\]

Thus

\\[ \boxed{ L'=L,\qquad U'=U+2k. } \\]

The endpoint product changes by

\\[ \boxed{ C'=C+2kL. } \\]

This is the exact physical shear used by ESR6.

Its mathematical distinction from fixed-target Wave motion is important: one moves within a single Goldbach target; the other moves between different even targets while retaining the same lower source.

## **21. Signed witness gain, loss, and entrant identity**

Let

\\[ W(M)=|\operatorname{witnessRadii}(M)|. \\]

Transport the old witness population by \\(R\mapsto R+k\\).

At the new midpoint, define:

- \\(L(M,k)\\): transported old witnesses lost from the new witness population.
- \\(G(M,k)\\): newly gained witnesses among carried positions.
- \\(I(M,k)\\): witnesses contributed by new entrant positions.

The native signed finite-set balance is

\\[ \boxed{ W(M+k)+L(M,k) = W(M)+G(M,k)+I(M,k). } \\]

This is a universal finite-set identity for every \\(M\ge3\\) and \\(k\ge0\\), with the source's exact physical carrier definitions.

It is implemented in `TrackF_ES_SignedPhysicalContinuance.lean` through the `population_signed_balance` and `witness_signed_balance` theorem chain.

### **21.1 One-step target advancement**

For \\(k=1\\), a new lower-source position enters the physical carrier exactly when \\(M+1\\) is an odd eligible midpoint.

The new candidate is the diagonal

\\[ (M+1,M+1). \\]

It contributes a witness exactly when \\(M+1\\) is prime.

Therefore the derived one-step identity is

\\[ \boxed{ I(M,1)=\mathbf1\_{\\{\operatorname{Prime}(M+1)\\}}. } \\]

The signed balance becomes

\\[ \boxed{ W(M+1)+L(M,1) = W(M)+G(M,1) +\mathbf1\_{\\{\operatorname{Prime}(M+1)\\}}. } \\]

This is the exact one-step source-retaining continuation formula.

For example, the transition from \\(M=5\\) to \\(M=6\\) has

\\[ W(5)=2,\qquad W(6)=1. \\]

The signed balance records one lost witness, zero gained carried witnesses, and zero entrant witnesses.

The formula describes both increases and decreases in the witness population using the same finite-set arithmetic.

## **22. Signed capacity reserve with a physical overcount correction**

The October 23 S14 continuation introduces another signed quantity associated with ESR6 and the refined physical capacity construction.

Let

\\[ D_6(M) \\]

be the native C6 source demand.

Let

\\[ T(M) \\]

be the true fresh-tail population.

Let

\\[ C\_{\rm wheel}(M) \\]

be an independently computed physical clipped-wheel capacity ceiling.

Define the nonnegative capacity overcount

\\[ \boxed{ \sigma(M)=C\_{\rm wheel}(M)-T(M). } \\]

Define the signed reserve

\\[ \boxed{ Z(M)=D_6(M)-C\_{\rm wheel}(M). } \\]

The native demand partition gives

\\[ D_6(M)=W(M)+T(M). \\]

Consequently,

\\[ \boxed{ Z(M)=W(M)-\sigma(M) } \\]

and

\\[ \boxed{ W(M)=Z(M)+\sigma(M). } \\]

Substitute this identity at \\(M\\) and \\(M+1\\) into the ESR6 one-step signed witness balance.

The resulting equation is

\\[ \boxed{ \begin{aligned} &Z(M+1)+L(M,1)+\sigma(M+1)\\\ &\qquad= Z(M)+G(M,1) +\mathbf1\_{\\{\operatorname{Prime}(M+1)\\}} +\sigma(M). \end{aligned} } \\]

This is an exact signed reserve-transport identity under the stated native demand and capacity partitions.

The formula retains the physical overcount at both targets, making the change in the independent capacity ceiling explicit.

### **22.1 Positivity receiver**

A sufficient condition is

\\[ \boxed{ \begin{aligned} L(M,1)+\sigma(M+1) < &\ Z(M)+G(M,1)\\\ &+\mathbf1\_{\\{\operatorname{Prime}(M+1)\\}} +\sigma(M). \end{aligned} } \\]

It implies

\\[ Z(M+1)>0 \\]

and hence

\\[ W(M+1)>0. \\]

The S14 research preserves this as a conditional quantitative continuation route and supplies an uncompiled proposed Lean handoff for the combined reserve identity.

### **22.2 Bounded validation**

The S14 checkpoint reports independent finite testing over the stated midpoint ranges:

Signed transport assertions

# **187,839**

Midpoints \\(M=3,\ldots,5000\\), selected step sizes

Signed reserve assertions

# **29,987**

Independently reconstructed capacity and slack through \\(M=3000\\)

All 217,826 reported assertions passed.

For one-step witness-count changes, the recorded finite distribution is 2,617 increases, 2,300 decreases, and 81 equal-count transitions.

This is bounded computational confirmation of the identities and transition classifications.

**Source:** [S14 — ESR6, V72, Flicker and Signed Reserve Continuation](https://drive.google.com/file/d/1LGXIdRIJapAFJd_QSLHHf_uYJNdBSvRw/view?utm_source=chatgpt.com).

# **Part V — Topology and modular geometry**

## **23. Complementary carries as an additive cocycle**

The ordinary carry operation has a natural algebraic interpretation.

For nonnegative residues \\(a,b\<d\\), define

\\[ \boxed{ c_d(a,b)=\left\lfloor\frac{a+b}{d}\right\rfloor. } \\]

Then

\\[ a+b=(a+b)\bmod d+d\\,c_d(a,b). \\]

For three residues \\(a,b,c\\), associativity of integer addition gives

\\[ \boxed{ \begin{aligned} &c_d(a,b)+c_d((a+b)\bmod d,c)\\\ &\quad= c_d(b,c)+c_d(a,(b+c)\bmod d). \end{aligned} } \\]

This is the **carry cocycle identity**.

It expresses the fact that the total carry across three modular additions is independent of the order of association.

### **Mathematical significance**

The quotient map

\\[ \mathbb Z\longrightarrow\mathbb Z/d\mathbb Z \\]

forgets the integer quotient while retaining the residue.

Choosing canonical residue representatives introduces the carry function.

The carry cocycle records exactly how the chosen representatives combine under integer addition.

In the complementary MUR geometry, the lower borrow and upper carry are two related manifestations of this structure.

This identity is universal arithmetic and provides a natural proposed algebraic interface for the 5iBER carry layer.

## **24. A p-adic topology for PrimeEX depth**

For each prime \\(p\\), the modular neighborhoods

\\[ a+p^k\mathbb Z \\]

become finer as \\(k\\) increases.

Their completion gives the \\(p\\)-adic integers \\(\mathbb Z_p\\).

The sets

\\[ \boxed{ \\{N:v_p(N)\ge k\\} } \\]

are the prime-power zero neighborhoods.

The exact valuation shell

\\[ \boxed{ \\{N:v_p(N)=k\\} } \\]

is

\\[ p^k\mathbb Z_p\setminus p^{k+1}\mathbb Z_p. \\]

These shells encode the exponent-depth levels represented by PrimeEX.

The complementary relation

\\[ U=E-L \\]

acts as a continuous affine transformation in the \\(p\\)-adic topology.

It maps the modular state of \\(L\\) to the corresponding state of \\(U\\) by

\\[ \boxed{ U\bmod p^k=(E-L)\bmod p^k. } \\]

The deeper the prime-power modulus, the finer the information available about complementary factorization depth.

### **Proposed application**

Define a PrimeEX complementary depth fiber over each physical candidate:

\\[ \boxed{ \mathcal F\_{E,L} = \bigl(v_p(L),v_p(E-L)\bigr)\_{p\in P}. } \\]

As the cutoff set \\(P\\) or prime-power depth increases, these fibers form increasingly refined descriptions of the same physical candidate.

Such a construction could support exact prime-power activation, owner-depth transitions, and Flicker/Lighthouse phase analysis.

## **25. The physical path topology and signed survivor filtration**

At a fixed midpoint, arrange the legal physical radii in order:

\\[ R_0\<R_1<\cdots\<R\_{n-1}. \\]

Join adjacent radii to form a finite path graph.

For each prime-stage cutoff \\(z\\), let \\(S_z\\) be the positions surviving all active primes through \\(z\\).

Then

\\[ \boxed{ S\_{z_1}\supseteq S\_{z_2} \qquad(z_1\le z_2). } \\]

The first-owner slice at stage \\(p\\) is the set removed from this filtration at \\(p\\).

Its cardinality is \\(n_p\\).

The signed stage discrepancy compares this actual removal with the CRT fraction \\(\nu_p/p\\) of the before-stage population.

Thus the physical filtration carries two mathematical quantities at each stage:

\\[ \boxed{ \text{actual survivor count }S_p } \\]

and

\\[ \boxed{ \text{ideal-normalized correction }\Delta_p. } \\]

The exact telescope records their evolution through the ordered stage sequence.

A proposed topological application is to study the connected components of \\(S_z\\), the changing lengths of surviving runs, and how their locations correlate with signed stage discrepancies.

This would combine the project's Exact Species and Flicker research with physical gap geometry.

## **26. Signed discrepancy as a telescoping path quantity**

The stage recurrence can be written as

\\[ S\_{i+1}=f_iS_i-\frac{\Delta_i}{p_i}. \\]

Define the remaining ideal survival product

\\[ F_i=\prod\_{j=i}^{t}f_j, \qquad F\_{t+1}=1. \\]

Multiply the recurrence by \\(F\_{i+1}\\):

\\[ F\_{i+1}S\_{i+1} = F_iS_i - \frac{\Delta_i}{p_i}F\_{i+1}. \\]

Rearranging,

\\[ \boxed{ F_iS_i-F\_{i+1}S\_{i+1} = \frac{\Delta_i}{p_i}F\_{i+1}. } \\]

This is an exact difference of a stage-dependent potential

\\[ \Phi_i=F_iS_i. \\]

Summing across the complete stage path gives

\\[ \boxed{ \Phi_1-\Phi\_{t+1} = \sum_i\frac{\Delta_i}{p_i}F\_{i+1}. } \\]

Since

\\[ \Phi_1=I\_{\rm physical}(M) \\]

and

\\[ \Phi\_{t+1}=G(M), \\]

the cumulative signed discrepancy is exactly the total potential change along the stage path.

This is a useful discrete-calculus interpretation.

In the language of graph cochains, the edge contribution is a discrete difference of the vertex potential \\(\Phi_i\\). The sum telescopes to the boundary difference between the initial and final stages.

The identity is universal for every finite ordered stage system satisfying the recurrence.

# **Part VI — Additional modular rules and extensions**

## **27. PrimeEX complement and shear rules**

The following relations are particularly useful when developing further native adapters.

| Rule                      | Exact arithmetic identity                                     | Application                 |
| ------------------------- | ------------------------------------------------------------- | --------------------------- |
| Complement reflection     | \\(U=E-L\\)                                                   | OMC–MUR mapping             |
| Midpoint coordinates      | \\(L=M-R,\ U=M+R\\)                                           | Physical placement          |
| QR complement             | \\((Q_U,r_U)\\) from the borrow split                         | Complete modular state      |
| Carry conservation        | \\(Q_L+Q_U=2q+c_d-b_d\\)                                      | Quotient correction         |
| Residue conservation      | \\(r_L+r_U=2s+d(b_d-c_d)\\)                                   | Modular complement balance  |
| Prime-power depth         | \\(p^a\mid N\iff N\bmod p^a=0\\)                              | PrimeEX                     |
| Visible anchor depth      | \\(\min(v_p(N),v_p(B))\\)                                     | Factorial/primorial anchors |
| Complement valuation      | \\(v_p(E-L)\ge\min(v_p(E),v_p(L))\\)                          | Exponent transport          |
| Unequal valuation         | \\(v_p(E-L)=\min(v_p(E),v_p(L))\\) when the valuations differ | Exact depth                 |
| Shared endpoint support   | \\(p\mid L,\ p\mid U\iff p\mid L,\ p\mid E\\)                 | Resonance                   |
| Prime-power ray collision | \\(p^a\mid E\\)                                               | Higher-depth MUR            |
| Source-retaining shear    | \\(L'=L,\ U'=U+2k\\)                                          | ESR6                        |
| Product shear             | \\(C'=C+2kL\\)                                                | Parabola/secant             |
| Fixed-target Wave         | \\(L'=L+h,\ U'=U-h\\)                                         | Lighthouse                  |
| Fixed-target product      | \\(C'-C=h(U-L)-h^2\\)                                         | Product geometry            |
| Stage discrepancy         | \\(\Delta_p=pn_p-\nu_pS_p\\)                                  | Signed survival             |
| Stage recurrence          | \\(S\_{\rm after}=f_pS_p-\Delta_p/p\\)                        | Exact telescope             |
| Raw correction            | \\(\Delta_p=\varepsilon_p^{\rm raw}-p(\|O_p\|+\|C_p\|)\\)     | Owner overlap               |
| Final witness count       | \\(G=I\_{\rm physical}-D\_{\rm physical}\\)                   | Goldbach receiver           |

All these identities are universally valid under their displayed integer, prime, carrier, and stage hypotheses.

## **28. Proposed prime-power Flicker formulas**

Consider target advancement at fixed lower source:

\\[ U_k=U+2k. \\]

For a prime power \\(p^a\\), its zero phase is

\\[ \boxed{ p^a\mid U+2k \iff 2k\equiv-U\pmod{p^a}. } \\]

When \\(p\\) is odd, 2 is invertible modulo \\(p^a\\). Therefore,

\\[ \boxed{ k\equiv-U\cdot2^{-1}\pmod{p^a}. } \\]

This is an exact arithmetic progression of target increments at which the advanced upper endpoint acquires at least \\(a\\) factors of \\(p\\).

For \\(p=2\\), the general linear-congruence rule uses

\\[ \gcd(2,2^a)\mid U. \\]

These equations extend the ordinary prime-stage Flicker phase to the full native exponent-depth signature.

A proposed implementation could record the first increment \\(k\\) reaching each prime-power depth and the spacing between successive depth transitions.

## **29. Owner-specific signed discrepancy bounds**

At a physical candidate, let

\\[ \operatorname{ProperSupp}(L) \\]

and

\\[ \operatorname{ProperSupp}(U) \\]

be the sets of active prime stages properly obstructing the respective endpoints.

Then the paired obstruction multiplicity is

\\[ \boxed{ m(R) = |\operatorname{ProperSupp}(L)\cup \operatorname{ProperSupp}(U)|. } \\]

By finite-set inclusion–exclusion,

\\[ \boxed{ m(R) = |\operatorname{ProperSupp}(L)| + |\operatorname{ProperSupp}(U)| - |\operatorname{ProperSupp}(L)\cap \operatorname{ProperSupp}(U)|. } \\]

Every common proper prime divisor divides \\(E\\).

The last term therefore has a direct connection to target resonance and native PrimeEX support.

For a composite endpoint \\(N\\),

\\[ \operatorname{LPF}(N)^2\le N, \\]

so the least-owner stage is always inside the physical square-root certification horizon.

For higher-order species, the native exponent profile supplies independent bounds on the number of possible distinct prime owners.

For example, if the native total exponent depth is \\(d\\), then

\\[ \boxed{ \omega\_{\rm5UP}(N)\le\Omega\_{\rm5UP}(N)=d. } \\]

This supplies owner-depth bounds for finite Bonferroni corrections and physical incidence estimates.

### **Research extension**

A species-sensitive stage discrepancy envelope can be defined using independent upper bounds \\(U_p\\) for \\(n_p\\):

\\[ \boxed{ n_p\le U_p \quad\Longrightarrow\quad \Delta_p\le pU_p-\nu_pS_p. } \\]

When the before-stage count \\(S_p\\) is replaced by an independent lower bound \\(L_p\\), one obtains

\\[ \boxed{ \Delta_p\le pU_p-\nu_pL_p. } \\]

These upper bounds can be inserted into the cumulative signed telescope with its positive stage weights.

This is the direct route from PrimeEX species minima and owner/coset restrictions to certified signed physical survival.

# **Part VII — Verification status**

## **30. Universal arithmetic and native source evidence**

| Theorem or construction                    | Scope                                                | Evidence                                                  |
| ------------------------------------------ | ---------------------------------------------------- | --------------------------------------------------------- |
| Full Euclidean QR reconstruction           | Every natural integer and positive modulus           | Universal arithmetic; inspected Lean source               |
| Complementary quotient borrow              | Every \\(0\le L\le E\\), \\(d>0\\)                   | Universal arithmetic; inspected Lean source               |
| Paired midpoint carry conservation         | Every legal physical pair and modulus                | Universal derived arithmetic                              |
| Prime-power zero/exponent frontier         | Every positive carrier, prime, exponent level        | Universal arithmetic; inspected Lean source               |
| Anchor visibility depth                    | Positive anchor/carrier and stated prime hypotheses  | Inspected Lean source                                     |
| PrimeEX support/exponent reconstruction    | Every \\(N\ge2\\)                                    | Inspected Lean source                                     |
| Complementary \\(p\\)-adic valuation rules | Positive complementary endpoints                     | Universal arithmetic                                      |
| First-owner physical stage recurrence      | Every active stage                                   | Inspected Lean source                                     |
| Signed stage discrepancy recurrence        | Every exact before/new stage population              | Universal arithmetic; native source interface             |
| Weighted signed telescope                  | Every finite ordered active stage inventory          | Universal arithmetic; inspected native source             |
| Modular/physical discrepancy equality      | All source-specified target inputs                   | Inspected Lean theorem                                    |
| Goldbach cardinality/discrepancy identity  | Every \\(M\ge3\\)                                    | Inspected Lean theorem                                    |
| Complete CRT raw-phase cancellation        | Fixed finite population, full compatible phase orbit | Inspected Lean source                                     |
| Signed phase averaging extraction          | Exact hit identity, periodicity, target bridge       | Conditional Lean theorem                                  |
| ESR6 signed witness transport              | \\(M\ge3,\ k\ge0\\) with physical carrier hypotheses | Inspected Lean theorem                                    |
| ESR6 signed species transport              | Source-specified finite predicates and populations   | Inspected Lean theorem                                    |
| S14 signed slack-adjusted reserve          | Exact demand/capacity partitions                     | Universal derived arithmetic; proposed native integration |
| Prime-power Flicker                        | Prime-power congruence and compatible target advance | Universal arithmetic; proposed specialized adapter        |
| Carry cocycle and p-adic fiber topology    | Positive moduli and compatible modular states        | Universal mathematics; proposed 5iBER topology            |

The inspected K07-002 source checkpoint contains 36 theorem declarations across its selected three files. K08-008 reviews 137 theorem proofs across four source files, including PrimeEX realization, bounded depth, QR arithmetic, and signed population transport.

The S05 source audit reports **394,747 passing arithmetic assertions** over its stated finite factorial, CRT, physical-wave, and prime-power test domains.

The S14 source audit reports **217,826 passing assertions** for signed witness and reserve transport over its stated ranges.

The R027 living registry, dated October 29, additionally records a signed squarefree high-divisor correction grouped by least active pivot. Its finite results include 216 primary even targets and 431 cutoffs. That signed-tail construction is a further compatible source/cofactor accounting channel, with its own original physical carrier and distinct counting definitions.

## **31. The all-target mathematical objective**

For the signed stage-discrepancy route, the receiving theorem is

\\[ \boxed{ D\_{\rm physical}(M)\<I\_{\rm physical}(M) \Longrightarrow G(M)>0. } \\]

For the source-retaining target-advance route, the receiving theorem is a sufficiently strong positive gain-versus-loss reserve along the sequence of midpoints.

For the PrimeEX carry route, the next useful mathematical development is a bound that connects:

\\[ \boxed{ \text{PrimeEX owner and depth restrictions} + \text{exact complementary QR carries} + \text{CRT physical placement} } \\]

to

\\[ \boxed{ \text{certified upper bounds on new owner losses}. } \\]

These bounds can then enter the native signed telescope or the ESR6 signed continuation identity.

The all-target strict signed-discrepancy comparison and the all-target sufficient gain/loss reserve remain **active independent quantitative theorem objectives** in the retrieved research records.

The currently established universal identities give the exact arithmetic framework in which those objectives can be expressed and formally verified.

## **32. Final synthesis**

The two subjects fit together through the same physical endpoint population.

PrimeEX supplies the exact factorization depth:

\\[ \boxed{ N=\prod_pp^{v_p(N)}. } \\]

Complementary QR carries supply the exact reflected integer coordinates:

\\[ \boxed{ L+U=2M. } \\]

Prime-power resonance supplies the exact modular overlap condition:

\\[ \boxed{ p^a\mid L,\ p^a\mid U \iff p^a\mid L,\ p^a\mid2M. } \\]

First ownership supplies the exact distinct composite-loss population:

\\[ \boxed{ S\_{\rm after}=S\_{\rm before}-n_p. } \\]

Signed stage discrepancy supplies its ideal-normalized correction:

\\[ \boxed{ \Delta_p=pn_p-\nu_pS_p. } \\]

The complete weighted telescope gives

\\[ \boxed{ G(M)=I\_{\rm physical}(M)-D\_{\rm physical}(M). } \\]

Finally, signed physical continuation links neighboring even targets:

\\[ \boxed{ W(M+k)+L(M,k) = W(M)+G(M,k)+I(M,k). } \\]

These are the essential established arithmetic connections among **PrimeEX, OMC complementary carries, MUR paired ownership, signed stage discrepancy, FiberSpace, and ESR6**.

### **Primary source records**

[S03 — Full Modular/OMC Complement, Borrow and Ordered Cosets](https://drive.google.com/file/d/1zCsh3WJeltSe2ueBt__bD2EqeQ-bZdKJ/view?utm_source=chatgpt.com)[K08-008 — Native PrimeEX, Exact Depth Coordinates and Signed Continuance](https://drive.google.com/file/d/1BmCr1Pm9uzDGwMZbdy9TNm6ZTWZJqloY/view?utm_source=chatgpt.com)[K07-002 — UnitModular/Physical MUR Signed-Discrepancy Integration](https://drive.google.com/file/d/1W_ivLQg1goMro_-mYOvGxOe7Yzzhznae/view?utm_source=chatgpt.com)[K09-001 — CRT Phase Cancellation and Signed Averaging](https://drive.google.com/file/d/1o4slnZ27IlNh-DlVi-uxhiQtUOFoqoE1/view?utm_source=chatgpt.com)[Native TrackF_ES_SignedPhysicalContinuance.lean](https://drive.google.com/file/d/1rwD-byt-uvghlrvKHzCtLu3EK479fHUJ/view?utm_source=chatgpt.com)[S14 — Signed Reserve, ESR6, V72 and Flicker](https://drive.google.com/file/d/1LGXIdRIJapAFJd_QSLHHf_uYJNdBSvRw/view?utm_source=chatgpt.com)[Living Goldbach Theorem Registry R027 — October 29, 2026](https://drive.google.com/file/d/1Kz_AooH3ir-r1D8E1YeqjQFrMYOa8Vtu/view?utm_source=chatgpt.com)
