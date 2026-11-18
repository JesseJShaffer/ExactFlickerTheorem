# PrimeEX — Complete Mathematical and Modular Analysis

5UP–MUR–Space | Native Lean Kernel | PrimeEX PEX1–PEX8 | Exact Species | 5iBER | OMC

## 1. What PrimeEX actually is

PrimeEX is our extended modular-signature system that records the arithmetic structure of an integer at a selected modulus, including its quotient, residual phase, repeated quotient structure, exact power-divisibility depth, and exponent-height boundary.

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

### Source and evidence classifications

I have reviewed the PEX1–PEX8 source files in the `FiberSpace-Oct27_ES-RH-V5` snapshot, the Track F native exponent source, and the project's dedicated PrimeEX mathematical handoffs.

Throughout this explanation, I use four classifications.

| Classification                  | Meaning                                                                                                       |
| ------------------------------- | ------------------------------------------------------------------------------------------------------------- |
| Lean source theorem — universal | A theorem with a supplied Lean proof, quantified over all inputs satisfying its hypotheses                    |
| Arithmetic identity — universal | A mathematical equality or equivalence established by a general argument for all admissible inputs            |
| Finite certified result         | A calculation, exact census, or computational verification over its stated finite domain                      |
| Proposed integration            | An established arithmetic relationship or research construction with a planned Lean connection or application |

The distinction lets us identify both the mathematical results established to infinity and the specific source interfaces already available in the kernel.

The primary source inventory is the [K02-001 Modular Signatures and PrimeEX source review](https://drive.google.com/file/d/1H9QriggN8wJ6y6ND3CU0cLKuMKZxXW9x/view?utm_source=chatgpt.com). It audits 11 Lean files, including PEX1–PEX8, and records 91 named theorem declarations and 22 proved examples. The newer V5 snapshot retains the corresponding PEX source modules.

## 2. The six PrimeEX fields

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

`eQ` is the second quotient. The exact exponent is `eDepth`.

`eDepth` and `eMax` describe different properties. Depth counts exact repeated divisibility; height measures the largest power of the base within the integer's magnitude.

### Worked example: \\(N=360\\)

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

## 3. The first fundamental theorem: PrimeEX reconstructs the integer exactly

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

### Lean source theorems

`PEX2_PrimeEXAlgebra.lean` contains:

- `decode_encode`
- `reconstruct`
- `encode_injective`
- `residual_bounds`
- `quotient_reconstruct`

These establish exact reconstruction, injectivity and canonical residual behavior.

Scope: universal arithmetic, established in Lean source.

This is important because PrimeEX can be transported among modulus systems while retaining the original integer's identity.

## 4. The second fundamental theorem: repeated zero residuals identify exact powers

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

### Example: 72 at modulus 2

Repeated quotient procession

## 72

Start

## 36

Zero

## 18

Zero

## 9

Stop

\\[ 72\div2=36,\quad36\div2=18,\quad18\div2=9 \\]

Three zero residual levels give \\(eDepth(72,2)=3\\). The stopping carrier 9 has residual 1 modulo 2.

### Certified Lean result

`PEX8_PrimeEXDepthCertified.lean` proves the executable `depthWalk` calculation agrees exactly with `FiveUP.HasExactScaleDepth`.

Its principal theorem is:

`eDepth_eq_some_iff_pow_dvd`

The theorem applies to every positive integer \\(N\\), for every base \\(x\ge2\\), including composite bases.

`PEX5_PrimeEXPrimeArithmetic.lean` additionally establishes uniqueness of prime-indexed exact depth and certifies pure prime powers.

Scope: universal arithmetic, established in Lean source for all positive integers and admissible bases.

This is the foundation for our native PrimeEX exponent analysis.

## 5. The third fundamental theorem: exponent depth and height are exact integer quantities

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

### What this means geometrically

The depth is the number of complete \\(x\\)-factor layers within the number.

The height is the number of \\(x\\)-scale magnitude layers required to reach the number.

For \\(N=360,\ x=2\\):

\\[ d_2(360)=3,\qquad h_2(360)=8 \\]

The exact exponent information says \\(2^3\\) divides 360. The height information says:

\\[ 2^8\le360<2^9 \\]

We can therefore use `eMax` as a finite search ceiling when processing quotient towers or exponent strata.

Proof status: `PEX8.eMax_eq_natLog` and `BoundedDepthESR2.height_power_bracket` establish the integer-log identities in Lean source. The depth-height comparison follows from the exact power certificate and the logarithmic bracket for all admissible inputs.

### Composite-base depth: a general PrimeEX identity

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

Scope: universal arithmetic identity. PEX8 already certifies composite-base exact depth. The explicit minimum-of-valuations formula is recorded as an additional PrimeEX-to-factorization bridge in the October 18 research handoff.

## 6. PrimeEX and the complete prime-exponent signature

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

### Prime factorization reconstruction

For every \\(N\ge2\\):

\\[ \boxed{ N=\prod\_{p\in S(N)}p^{e_p(N)} } \\]

This reconstructs the integer from its labelled prime contributors.

For example:

\\[ 504=2^3\cdot3^2\cdot7 \\]

so:

\\[ \mathcal E(504)=\\{(2,3),(3,2),(7,1)\\} \\]

We can now derive every major factor-support measurement directly from this signature.

### Native Omega identities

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

## 7. Exact Species: what PrimeEX lets us classify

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

### Square and cube exponent decomposition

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

### The square-root bridge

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

Status: the square/cube normal form and its reversible reconstruction are universal arithmetic identities. The dedicated October 17 handoff records Lean integration of the R–S–C bridge as a proposed source addition.

Source: [Signature-First PrimeEX, Exact Species, Ownership and OMC Handoff](https://drive.google.com/file/d/10un0uS9F2rbVA4rHXtWIdPO_tVzocWmJ/view?utm_source=chatgpt.com)

## 8. Full modular arithmetic rules associated with PrimeEX

PrimeEX is built upon our full quotient/remainder coordinate. The October 17 K02-001 source review establishes that this coordinate supports exact arithmetic across and between modulus systems.

Let:

\\[ C_x(N)=(Q,r),\qquad N=xQ+r \\]

### Addition and quotient carry

For two integer coordinates:

\\[ A=xQ_A+r_A,\qquad B=xQ_B+r_B \\]

define the carry:

\\[ \kappa=\left\lfloor\frac{r_A+r_B}{x}\right\rfloor \\]

Then:

\\[ \boxed{ C_x(A+B)= \left( Q_A+Q_B+\kappa,\ (r_A+r_B)\bmod x \right) } \\]

For canonical residuals, \\(\kappa\in\\{0,1\\}\\).

The quotient carries the integer crossing, while the remainder supplies the resulting phase.

### Multiplication

Expanding both complete coordinates:

\\[ AB=(xQ_A+r_A)(xQ_B+r_B) \\]

gives:

\\[ \boxed{ \begin{aligned} Q\_{AB}={}&xQ_AQ_B+Q_Ar_B+Q_Br_A\\\ &+\left\lfloor\frac{r_Ar_B}{x}\right\rfloor,\\\ r\_{AB}={}&(r_Ar_B)\bmod x. \end{aligned} } \\]

This is an exact multiplication rule, including the quotient contributions that ordinary residue multiplication compresses.

### Powers

If:

\\[ N=xQ+r \\]

then the square coordinate is:

\\[ \boxed{ C_x(N^2)= \left( xQ^2+2Qr+\left\lfloor\frac{r^2}{x}\right\rfloor,\ r^2\bmod x \right) } \\]

The cube follows similarly:

\\[ \boxed{ C_x(N^3)= \left( x^2Q^3+3xQ^2r+3Qr^2+ \left\lfloor\frac{r^3}{x}\right\rfloor,\ r^3\bmod x \right) } \\]

The source also provides a general power operation for natural exponents.

### Rebasing from one modulus to another

Because the complete coordinate reconstructs \\(N\\), we can transfer it to any modulus \\(y\\):

\\[ \boxed{ \operatorname{Rebase}\_{x\to y}(Q,r) =C_y(xQ+r) } \\]

This is the fundamental cross-modulus identity.

Consequently, a single exact complete coordinate, together with its modulus, determines the entire Full Modular Signature of its integer.

The source also establishes cross-modulus addition, cross-modulus multiplication, and normalized quotient-first rebasing.

### Complement and borrow

For an ordered complement \\(B\le A\\), both encoded at modulus \\(x\\), the kernel's `SubBorrow` operation constructs:

\\[ \boxed{C_x(A-B)} \\]

The borrow is determined by the two remainders.

That connects naturally to the Goldbach complement operation \\(E-a\\).

Proof status: these are universal Lean source theorems in the Modular Signature arithmetic modules audited by K02-001. Their applications extend PrimeEX through exact arithmetic transport.

Source: [K02-001, Sections 3–7 and source appendix](https://drive.google.com/file/d/1H9QriggN8wJ6y6ND3CU0cLKuMKZxXW9x/view?utm_source=chatgpt.com)

## 9. Quotient reciprocity, LPF, GPF and square-root reflection

PrimeEX connects the modular quotient geometry with our two prime-factor ownership perspectives.

For \\(N\ge2\\), define:

\\[ p=\operatorname{LPF}(N),\qquad g=\operatorname{GPF}(N) \\]

Then every prime contributor \\(q\in S(N)\\) satisfies:

\\[ \boxed{p\le q\le g} \\]

The LPF view gives the first composite owner. The GPF view gives the upper boundary of the prime contributors.

### General quotient reciprocity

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

### LPF persistence through exponent depth

Let:

\\[ N=p^e m,\qquad p=\operatorname{LPF}(N) \\]

where \\(e=eDepth(N,p)\\).

Repeated quotient extraction yields:

\\[ N\longrightarrow N/p\longrightarrow N/p^2 \longrightarrow\cdots\longrightarrow m \\]

The first \\(e\\) quotient divisions retain LPF \\(p\\). The next quotient either equals 1 or has a least prime factor greater than \\(p\\).

Thus:

\\[ \boxed{\text{Initial LPF ownership duration}=eDepth(N,\operatorname{LPF}(N))} \\]

This is a universal arithmetic identity, recorded as bridge B03 in the October 18 PrimeEX integration handoff.

### First ownership and counting overlaps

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

## 10. PrimeEX within the factorial and primorial modular rules

This is where the additional power-depth information becomes particularly significant.

### Factorial anchors — complete lower-modulus synchronization

For:

\\[ A=n! \\]

every integer modulus \\(x\\) with \\(2\le x\le n\\) divides \\(A\\).

Therefore:

\\[ \boxed{A\bmod x=0\qquad(2\le x\le n)} \\]

This is the 5UP Factorial Lighthouse.

The full modular signature at the anchor has synchronized zero residuals across its included lower moduli.

### Primorial anchors — the prime-zero spine

For:

\\[ W=n\\#=\prod\_{\substack{p\le n\\\p\text{ prime}}}p \\]

we have:

\\[ \boxed{W\bmod p=0\qquad(p\le n,\ p\text{ prime})} \\]

The prime-indexed modular fibers share this zero phase. The Full Modular Signature retains the composite-modulus fibers as well.

The primorial is the exact minimal positive period for simultaneous zero phase at the selected distinct prime moduli.

### PrimeEX adds exponent visibility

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

### The anchor-capped depth theorem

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

Proof status: `TrackF_EX_BoundedDepthCoordinates.lean` contains the native depth-cap theorem, anchor-power preservation, exact exponent frontier and integer-height brackets, applying for all inputs satisfying their hypotheses.

Source: [TrackF_EX_BoundedDepthCoordinates.lean](https://drive.google.com/file/d/1HrpJI4hEgyc9-GuOIxeDL3ZSoTYaY5oj/view?utm_source=chatgpt.com)

## 11. PrimeEX, WaveSets, shears, and higher-prime flicker

The modular geometry adds position and transport to the exponent profile.

Let:

\\[ A=n!,\quad W=n\\#,\quad \Gamma=A/W \\]

Represent a physical integer as:

\\[ \boxed{X=jA+a+tW} \\]

where \\(a\\) is a reduced residue modulo \\(W\\), and \\(t\\) selects a copy inside the factorial period.

### Modular translation

At fixed modulus \\(x\\), a translation \\(h\\) acts on the quotient/remainder coordinate as:

\\[ \boxed{ (Q,r)\mapsto \left( Q+\left\lfloor\frac{r+h}{x}\right\rfloor,\ (r+h)\bmod x \right) } \\]

with the physical translated integer in the natural-number domain.

This is the exact signed Shear transport rule. It includes the quotient carry.

For a translation by an exact multiple \\(tx\\):

\\[ \boxed{C_x(N+tx)=(Q+t,r)} \\]

The phase remains fixed while the quotient records progression.

### Diagonal shear

Our modular-wave reference also studies simultaneous movement:

\\[ (X,x)\mapsto(X+1,x+1) \\]

Within a fixed quotient band \\(Q\\), the raw residual transforms as:

\\[ \boxed{r'=r-(Q-1)} \\]

Canonical division handles crossings between quotient bands.

This is the quotient-governed geometric shear law.

### Higher-prime phase clocks

For a prime \\(q\\) outside the lower primorial, the zero-phase condition is:

\\[ q\mid jA+a+tW \\]

Since \\(q\\) is coprime to \\(W\\), modular inversion gives:

\\[ \boxed{ t\equiv-j\Gamma-aW^{-1}\pmod q } \\]

Equivalently, at a fixed relative slot \\(r\\):

\\[ \boxed{ j\equiv-rA^{-1}\pmod q } \\]

The strike phase repeats after \\(q\\) factorial WaveSets.

This is the exact higher-prime Flicker clock.

PrimeEX can attach the exponent-depth information to these events, distinguishing a first prime strike from repeated prime-power divisibility.

### Prime-power phase refinement

If a wave translation is a multiple of \\(p^a\\), the residuals modulo \\(p,p^2,\ldots,p^a\\) are preserved.

Thus:

\\[ \boxed{ N'=N+t\\,p^a \quad\Longrightarrow\quad N'\bmod p^j=N\bmod p^j \quad(1\le j\le a) } \\]

This follows from modular arithmetic for every prime \\(p\\) and every admissible translation.

It gives a useful research interface: transport the PrimeEX depth layers together with the modular phase rather than recalculating each layer independently.

Source: [Modular Wave, Shears, Rays, Lighthouse Anchors and Flicker Geometry](https://drive.google.com/file/d/1gDZMUlQmLdOPSlfYFnVlFE3CFfI1YvTQ/view?utm_source=chatgpt.com)

## 12. Primorial wave generation and PrimeEX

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

Status: the arithmetic recurrences hold generally under their coprimality and prime-source hypotheses. The generic Lean wave identities and finite examples are present in the reviewed research. The concrete successor-prime, strike-reindexing, and fully marked physical-wave connections are specified in the [Wave Segment Generator mathematical handoff](https://drive.google.com/file/d/1426DtO9aUiOieh4l92d5_bJtptqdyt57/view?utm_source=chatgpt.com).

## 13. Goldbach reflections: the PrimeEX–OMC connection

This is one of the most useful consequences for our current Tracks B, BC and F.

Let:

\\[ E=2M \\]

and choose reflected endpoints:

\\[ L=M-R,\qquad U=M+R \\]

Then:

\\[ L+U=E \\]

We can attach a complete PrimeEX profile to both endpoints.

### First-level mirrored residue rule

For a modulus \\(x\\):

\\[ r_x(L)+r_x(U)\equiv E\pmod x \\]

Therefore:

\\[ \boxed{ r_x(U)=(E-r_x(L))\bmod x } \\]

The complete QR coordinates obey the same carry-aware addition rule established earlier.

### Second-level complementary carry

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

### Mirrored prime-power strikes

For any prime power \\(p^j\\):

\\[ \boxed{ p^j\mid L\iff R\equiv M\pmod{p^j} } \\]

\\[ \boxed{ p^j\mid U\iff R\equiv -M\pmod{p^j} } \\]

The two mirrored residue classes coincide precisely when:

\\[ \boxed{p^j\mid E} \\]

Let \\(t=v_p(E)\\). The number of distinct prime-power obstruction classes is:

\\[ \boxed{ b\_{p,j}(E)= \begin{cases} 1,&j\le t,\\\ 2,&j>t. \end{cases} } \\]

This is the prime-power resonance threshold.

For example, with \\(E=100\\), \\(p=5\\):

\\[ v_5(100)=2 \\]

The two mirrored classes coincide modulo 5 and modulo 25. They separate modulo 125.

This transition is exact, and it is determined by the PrimeEX depth of the even target.

### Prime-depth correlation between the endpoints

Another general identity comes from the valuation of a sum.

Let:

\\[ u=v_p(L),\qquad v=v_p(U),\qquad t=v_p(E) \\]

Then:

\\[ \boxed{ u\ne v\implies t=\min(u,v) } \\]

and:

\\[ \boxed{ u=v\implies t\ge u } \\]

This gives an arithmetic constraint linking the two endpoint exponent profiles and the target exponent profile.

Status: B04, B05 and B06 are universally derived arithmetic identities in the October 18 PrimeEX/OMC bridge. Dedicated Lean adapters for their joint use in the physical owner and countercase ledgers are identified in that handoff as integration work.

### Exact CRT population of paired-safe residues

For a finite primorial \\(W\\), let \\(\nu_p(E)\\) denote the number of distinct forbidden radius classes modulo prime \\(p\\):

\\[ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} \\]

Then the Chinese Remainder Theorem gives the number of paired-safe residue classes modulo \\(W\\):

\\[ \boxed{ \\#\mathrm{Safe}\_W(E)= \prod\_{p\mid W}(p-\nu_p(E)) } \\]

This exact expression preserves the collision of mirrored phases at primes dividing the target. It is valid for every positive even target and every selected finite primorial.

For physical composite ownership, the additional square-root and proper-divisor conditions identify the active obstructions.

## 14. PrimeEX and the Exact Species Goldbach characterization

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

### Exact obstruction accounting

Define the depth excess:

\\[ d_M(R)=\Omega_5(C_M(R))-2 \\]

Then:

\\[ \boxed{ |\mathcal R_M|-|\mathrm{GoldbachSet}(M)| = \sum\_{R\in\mathcal R_M}\min(1,d_M(R)) } \\]

The right side counts physical radii containing a composite endpoint.

In Track F, the eight arithmetic species on each endpoint create \\(8\times8=64\\) ordered species labels. The source establishes an exact disjoint partition of the physical radius domain into these species cells.

The prime/prime cell is the Goldbach witness cell. The remaining 63 labels classify the other endpoint-species combinations.

This gives our kernel a complete species-based description of the countercase population at every finite target \\(M\\).

## 15. Universal bounds derived from PrimeEX

The exponent representation also gives useful height restrictions.

For every \\(N\ge2\\):

\\[ \boxed{2^{\Omega_5(N)}\le N} \\]

For odd \\(N\ge3\\):

\\[ \boxed{3^{\Omega_5(N)}\le N} \\]

Therefore, if \\(N\le H\\):

\\[ \boxed{ \Omega_5(N)\le\left\lfloor\log_2H\right\rfloor } \\]

For an odd integer the corresponding base-3 bound applies.

### Cubic cutoff

Suppose every prime factor of \\(N\\) exceeds a selected cutoff \\(B\\), and:

\\[ N<(B+1)^3 \\]

Then:

\\[ \boxed{\Omega_5(N)\le2} \\]

The retained possibilities are a prime, a mixed semiprime, or a prime square.

The proof is immediate from the multiplicative factor floor: three prime factors counted with multiplicity would produce a carrier at least \\((B+1)^3\\).

This bound holds universally for every integer satisfying the stated assumptions. It supplies a rigorous mechanism for reducing certain carrier populations to semiprime and prime-square species.

The Track F minimum-product, exponent-depth and activation modules formalize these height and species restrictions.

## 16. Further associated PrimeEX research

The project records several useful extensions.

### ExactSignature and LPF/GPF ordering

The October 24 research establishes a canonical prime-exponent map ordered by increasing prime.

Reversing that map gives the GPF-first view:

\\[ \boxed{ \operatorname{GPFSignature}(N) = \operatorname{reverse}(\operatorname{LPFSignature}(N)) } \\]

Both views preserve the labelled prime contributions and reconstruct the same integer.

The corresponding `ExactGapSignature` is a separate procession-level measurement. It records spacings between selected integers after applying species, owner and domain filters.

### Alternate construction histories

Different combinations of square and cube operations can produce the same exponent.

For example:

\\[ 6=2+2+2=3+3 \\]

The project distinguishes the canonical exponent signature from the multiplicity of allowed construction histories.

The reported audit of integers 1 through 100,000 found 100,000 unique signatures and 8,036 additional permitted construction histories under the selected grammar, with zero reported verification errors.

Scope: finite computational result through 100,000; the unique prime-exponent factorization is universal.

### TDM and modular transport operators

The October 25 research also introduces a sparse weighted phase operator for modular wave transport:

\\[ T_m(z)e_r = z^{\lfloor(r+1)/m\rfloor} e\_{(r+1)\bmod m} \\]

It satisfies:

\\[ \boxed{T_m(z)^m=zI} \\]

This represents the exact quotient carry accumulated during one complete modular cycle.

Its proposed computational use is to advance cached modular phases efficiently while preserving complete quotient and residual information.

The operator identities are general algebraic constructions. Their integration with PrimeEX and the production wave engine is documented as a proposed engineering and Lean-development extension.

Sources: [LPF/GPF ExactSignature and Gap Research](https://drive.google.com/file/d/1SBj4zRAcNMtoJlG0WkqFYpVOVSoM-xx6/view?utm_source=chatgpt.com) · [TDM, Prefix, Wave, Shear and Exact Signature Research](https://drive.google.com/file/d/1G3BcRJ5fWi874X-4YOU1z5e4NYacto-_/view?utm_source=chatgpt.com)

## 17. Consolidated proof and implementation status

The following table distinguishes the mathematical domain from the existing source and research status.

| Result                                            | Scope                                              | Status                                                    |
| ------------------------------------------------- | -------------------------------------------------- | --------------------------------------------------------- |
| Quotient/remainder reconstruction                 | All natural inputs under Lean division conventions | Lean source theorem                                       |
| Four-field PrimeEX reconstruction and injectivity | All natural inputs                                 | Lean source theorem                                       |
| Canonical residual bounds                         | Positive modulus                                   | Lean source theorem                                       |
| Quotient-iteration and zero-prefix bridge         | All admissible inputs                              | Lean source theorem                                       |
| Exact base-power depth                            | \\(N>0,\ x\ge2\\)                                  | Lean source theorem                                       |
| Prime-depth uniqueness and pure prime powers      | Supported primes and admissible exponents          | Lean source theorem                                       |
| `eDepth` executable correctness                   | \\(N>0,\ x\ge2\\)                                  | Lean source theorem                                       |
| Integer-logarithm height                          | \\(N>0,\ x\ge2\\)                                  | Lean source theorem                                       |
| PrimeEX–native exponent agreement                 | Supported prime contributors                       | Lean source theorem                                       |
| Full factorization from native exponent profile   | Every \\(N\ge2\\)                                  | Lean source theorem                                       |
| Omega and exponent-excess identities              | Native factorization domain                        | Lean source theorem                                       |
| Exact eight-species classification                | Every \\(N\ge2\\)                                  | Lean source theorem                                       |
| GPF support-choice cardinality                    | All admissible \\(p,k,m\\)                         | Lean source theorem                                       |
| Anchor-capped depth and residual visibility       | Positive carriers and prime powers                 | Lean source theorem                                       |
| Square/cube R–S–C normal form                     | All positive integers                              | Universal arithmetic identity; dedicated bridge specified |
| Composite-base minimum-of-valuations formula      | \\(N>0,\ x\ge2\\)                                  | Universal arithmetic identity; bridge specified           |
| Complementary two-level carries                   | All admissible paired coordinates                  | Universal arithmetic identity; bridge specified           |
| Mirrored prime-power collision threshold          | Every even target and prime power                  | Universal arithmetic identity; bridge specified           |
| Finite primorial CRT survivor classes             | Every finite primorial and even target             | Universal arithmetic identity                             |
| Physical Goldbach depth characterization          | Every \\(M\ge3\\)                                  | Universal arithmetic equivalence                          |
| Cubic source cutoff                               | Every carrier satisfying the cutoff hypotheses     | Universal arithmetic bound; related kernel modules        |
| Full next-prime and marked-wave integration       | Complete prime-prefix inputs                       | Mathematical handoff and Lean integration program         |

The distinction between these categories is about the form of evidence and the named integration interface. Every universal arithmetic entry applies throughout its stated infinite domain; the finite validations retain their explicit numerical ceilings.

## 18. Why PrimeEX matters for completing our research

PrimeEX gives us a single coherent information path:

Integer \\(N\\) and modulus \\(x\\)

Exact six-field PrimeEX coordinate

Quotients · Residues · Depth · Height

Prime support and labelled exponent profile

LPF · GPF · Omega · Exact Species

Modular and physical transport

Primorial · Factorial · Shear · Flicker · CRT

MUR / OMC Goldbach countercase accounting

Mirrored prime-power phases · Disjoint owners · Survivor counts

The most consequential achievement is that we can represent each positive integer through exact, uniquely labelled multiplicative data, transport its modular coordinates arithmetically, and connect the resulting exponent depths directly to Goldbach's reflected endpoint population.

For every \\(M\ge3\\), the Goldbach problem is expressible in our native notation as finding a physical radius \\(R\\) satisfying:

\\[ \boxed{ \Omega_5\bigl(M^2-R^2\bigr)=2 } \\]

The next mathematical closure objective is a universal positive lower bound for the number of such radii, using our exact species, owner, CRT, prime-power collision and physical transport ledgers.

PrimeEX matters because it preserves the prime source, exponent depth, modular phase and quotient location throughout that entire argument. These are precisely the associations our native kernel architecture was designed to retain.
