# 5UP Wave Segment Generator — Mathematical Handoff

Purpose: Supply the mathematical definitions, derivations, and theorem obligations needed to connect the four uploaded Lean modules into the Wave Segment Generator we discussed.

The three requested bridges are:

1. Arithmetic Prime Generator → actual \\(P(n+1)\\).
2. Next-prime strike phase → primorial PrefixFilter, including Catalan-weighted reindexing.
3. Physical Wave Segment → complete LPF ownership and canonical Exact Species.

The goal is to reuse the existing declarations and retain the established 5UP conventions for PrefixSets, WaveSets, Full Modular Signature, Prime Modular Signature, and Exact Species.

## Bridge 1 — Arithmetic pulses to the actual next prime

### 1.1 Prime-source assumptions

Let \\(p=P(n)\\), with \\(p\ge3\\), and let

\\[ \mathcal L_p=(2,3,5,\ldots,p) \\]

be the complete, strictly increasing list of primes through \\(p\\).

For every integer offset

\\[ 1\le d\<p, \\]

define \\(m_d=p+d\\).

The arithmetic pulse in `ArithmeticPulsePrimeSquareGenerator.lean` is

\\[ \boxed{ B_r(p,d)= \left\lfloor\frac{p+d}{r}\right\rfloor- \left\lfloor\frac{p+d-1}{r}\right\rfloor. } \\]

For every prime \\(r\in\mathcal L_p\\),

\\[ B_r(p,d)= \begin{cases} 1,&r\mid m_d,\\\ 0,&r\nmid m_d. \end{cases} \\]

Define the survivor product

\\[ \boxed{ S_p(d)=\prod\_{r\in\mathcal L_p}(1-B_r(p,d)). } \\]

### Theorem 1A — Exact primality equivalence

For every \\(p\ge3\\) prime and \\(1\le d\<p\\),

\\[ \boxed{ S_p(d)=1\iff\operatorname{Prime}(p+d). } \\]

Proof.

We have

\\[ p\<m_d<2p. \\]

If \\(m_d\\) is composite, it has a prime divisor \\(r\\) satisfying

\\[ r\le\sqrt{m_d}<\sqrt{2p}\<p, \\]

where the final strict inequality follows from \\(p>2\\).

Thus \\(r\\) belongs to the complete preceding-prime list \\(\mathcal L_p\\), and its pulse equals 1. Hence \\(S_p(d)=0\\).

Conversely, if \\(m_d\\) is prime, it exceeds every prime in \\(\mathcal L_p\\); none divides it. Every pulse equals zero, so \\(S_p(d)=1\\).

This completes the equivalence.

### 1.2 First-survivor existence and uniqueness

By Bertrand's postulate, there exists a prime strictly between \\(p\\) and \\(2p\\).

Consequently,

\\[ \exists\\,d\in\\{1,\ldots,p-1\\}:S_p(d)=1. \\]

Define

\\[ \boxed{ d\_\*=\min\\{d:1\le d\<p,\ S_p(d)=1\\}. } \\]

Then

\\[ S_p(d\_\*)=1,\qquad S_p(j)=0\quad(1\le j\<d\_\*). \\]

Define the first-survivor selector

\\[ \boxed{ J_p(d)=S_p(d)\prod\_{j=1}^{d-1}(1-S_p(j)). } \\]

### Theorem 1B — One-hot selector

\\[ \boxed{ J_p(d)= \begin{cases} 1,&d=d\_\*,\\\ 0,&d\ne d\_\*. \end{cases} } \\]

Therefore,

\\[ \boxed{ \sum\_{d=1}^{p-1}J_p(d)=1 } \\]

and

\\[ \boxed{ P(n+1)=p+\sum\_{d=1}^{p-1}dJ_p(d)=p+d\_\*. } \\]

This is the connection between the existing abstract theorem `pulse_selector_lifts_any_observable` and the actual successor-prime operation.

### Theorem 1C — Equality with the original Python recurrence

The original arithmetic generator computes

\\[ p\_{\mathrm{next}} = p+1+ \sum\_{k=1}^{p-1} \prod\_{d=1}^{k}(1-S_p(d)). \\]

Since \\(d\_\*\\) is the first survivor,

\\[ \prod\_{d=1}^{k}(1-S_p(d)) = \begin{cases} 1,&k\<d\_\*,\\\ 0,&k\ge d\_\*. \end{cases} \\]

Hence

\\[ 1+\sum\_{k=1}^{p-1} \prod\_{d=1}^{k}(1-S_p(d)) =1+(d\_\*-1)=d\_\*. \\]

Thus

\\[ \boxed{ \operatorname{nextPrimeNat}(\mathcal L_p,p) =P(n+1). } \\]

This also gives the equality

\\[ \boxed{ 1+\sum\_{k=1}^{p-1}\prod\_{d=1}^{k}(1-S_p(d)) = \sum\_{d=1}^{p-1}dJ_p(d). } \\]

Both expressions calculate the same exact prime gap.

### Theorem 1D — Every pure-prime-exponent generator

Let \\(e\ge1\\). Define

\\[ \boxed{ Q\_{p,e}(x)= \sum\_{d=1}^{p-1} J_p(d)x^{(p+d)^e}. } \\]

By Theorem 1B,

\\[ \boxed{ Q\_{p,e}(x)=x^{P(n+1)^e}. } \\]

With Catalan weighting,

\\[ \boxed{ Q\_{p,e}^{G}(x)= \sum\_{d=1}^{p-1} J_p(d) \frac{\chi_4(p+d)^e}{(p+d)^{2e}} x^{(p+d)^e} } \\]

and hence

\\[ \boxed{ Q\_{p,e}^{G}(x)= \frac{\chi_4(P(n+1))^e}{P(n+1)^{2e}} x^{P(n+1)^e}. } \\]

The generated exponent determines the canonical species:

| Exponent         | Canonical local species       |
| ---------------- | ----------------------------- |
| 1                | P-A                           |
| 2                | SQ-A                          |
| 3                | C-A                           |
| Even \\(e\ge4\\) | SQ-B, depth \\(e/2\\)         |
| 5                | SQ-A/C-A                      |
| Odd \\(e\ge7\\)  | SQ-B/C-A, depth \\((e-3)/2\\) |

Lean completion requirement: Prove Theorems 1A–1C for an actual complete `Nat.Prime` list, then instantiate the existing universal selector-lifting theorem. The finite worked examples are useful regression cases; the universal prime-list theorem supplies the general bridge.

## Bridge 2 — From the next-prime strike phase to the exact primorial PrefixFilter

This bridge completes the identification between the existing abstract strike-copy theorem and the concrete recurrence

\\[ \boxed{ \mathcal P\_{qW}(x)= \mathcal P_W(x)\sum\_{j=0}^{q-1}x^{jW} -\mathcal P_W(x^q). } \\]

### 2.1 Primorial definitions

Let

\\[ W=P(n)\\#=\prod\_{i=1}^{n}P(i), \qquad q=P(n+1). \\]

Then \\(q\\) is prime and

\\[ \gcd(q,W)=1. \\]

Define the canonical reduced-residue set

\\[ \boxed{ U_W=\\{a\in\mathbb N:1\le a\<W,\ \gcd(a,W)=1\\}. } \\]

Its generating polynomial is

\\[ \boxed{ \mathcal P_W(x)=\sum\_{a\in U_W}x^a. } \\]

The new period is \\(W'=qW\\).

### Theorem 2A — Unique struck copy

For every \\(a\in U_W\\), there is exactly one integer \\(j_q(a)\\) such that

\\[ 0\le j_q(a)\<q \\]

and

\\[ q\mid a+j_q(a)W. \\]

Its exact phase is

\\[ \boxed{ j_q(a)=(-aW^{-1})\bmod q. } \\]

Proof.

Since \\(\gcd(W,q)=1\\), the modular inverse \\(W^{-1}\pmod q\\) exists.

The divisibility equation is equivalent to

\\[ a+jW\equiv0\pmod q, \\]

hence

\\[ j\equiv-aW^{-1}\pmod q. \\]

Exactly one representative lies in \\(\\{0,\ldots,q-1\\}\\).

This establishes the concrete strike phase needed by `prefix_wave_strike_phase_decomposition`.

### Theorem 2B — The struck-copy permutation

For each \\(a\in U_W\\), define

\\[ \boxed{ b_q(a)=\frac{a+j_q(a)W}{q}. } \\]

Then

\\[ \boxed{ b_q:U_W\longrightarrow U_W } \\]

is a bijection.

Proof.

Because \\(a+j_q(a)W\\) is divisible by \\(q\\), the quotient is an integer.

Also,

\\[ 1\le a+j_q(a)W\<qW, \\]

so

\\[ 1\le b_q(a)\<W. \\]

Since \\(a\\) is coprime to \\(W\\),

\\[ \gcd(a+j_q(a)W,W)=1. \\]

Furthermore, \\(q\\) is coprime to \\(W\\). Dividing by \\(q\\) therefore preserves coprimality with \\(W\\), giving

\\[ \gcd(b_q(a),W)=1. \\]

Finally,

\\[ qb_q(a)\equiv a\pmod W. \\]

Multiplication by \\(q\\) is invertible modulo \\(W\\). Thus the inverse map on \\(U_W\\) is

\\[ a\equiv qb\pmod W. \\]

This proves bijectivity.

### Theorem 2C — Exact strike-set identity

The preceding bijection gives

\\[ \boxed{ \\{a+j_q(a)W:a\in U_W\\} = \\{qb:b\in U_W\\}. } \\]

Therefore their generating polynomials agree:

\\[ \boxed{ \sum\_{a\in U_W}x^{a+j_q(a)W} = \sum\_{b\in U_W}x^{qb} = \mathcal P_W(x^q). } \\]

This is the central missing reindexing theorem.

### Theorem 2D — Concrete primorial recurrence

Every new reduced residue modulo \\(qW\\) has a unique representation

\\[ m=a+jW, \\]

where

\\[ a\in U_W,\qquad 0\le j\<q, \\]

and where \\(j\ne j_q(a)\\).

It follows that

\\[ \begin{aligned} \mathcal P\_{qW}(x) &=\sum\_{a\in U_W} \sum\_{\substack{0\le j\<q\\\j\ne j_q(a)}} x^{a+jW}\\\ &=\mathcal P_W(x)\sum\_{j=0}^{q-1}x^{jW} -\sum\_{a\in U_W}x^{a+j_q(a)W}. \end{aligned} \\]

Applying Theorem 2C,

\\[ \boxed{ \mathcal P\_{qW}(x)= \mathcal P_W(x)\frac{1-x^{qW}}{1-x^W} -\mathcal P_W(x^q). } \\]

The quotient is interpreted as the finite geometric polynomial \\(\sum\_{j=0}^{q-1}x^{jW}\\), including at \\(x=1\\).

Evaluating at \\(x=1\\) yields

\\[ \boxed{ \varphi(qW)=(q-1)\varphi(W). } \\]

### 2.2 The Catalan-weighted reindexing theorem

Define

\\[ \chi_4(m)= \begin{cases} 0,&m\text{ even},\\\ 1,&m\equiv1\pmod4,\\\ -1,&m\equiv3\pmod4. \end{cases} \\]

For a positive integer \\(m\\), let

\\[ w_G(m)=\frac{\chi_4(m)}{m^2}. \\]

Define the weighted prefix polynomial

\\[ \boxed{ \mathcal C_W(x)=\sum\_{a\in U_W}w_G(a)x^a. } \\]

### Theorem 2E — Weighted strike polynomial

\\[ \boxed{ \sum\_{a\in U_W} w_G(a+j_q(a)W)x^{a+j_q(a)W} = \frac{\chi_4(q)}{q^2}\mathcal C_W(x^q). } \\]

Proof.

Reindex the left side using Theorem 2B:

\\[ \sum\_{b\in U_W}w_G(qb)x^{qb}. \\]

Because \\(\chi_4\\) is multiplicative,

\\[ w_G(qb) = \frac{\chi_4(qb)}{q^2b^2} = \frac{\chi_4(q)}{q^2}w_G(b). \\]

Consequently,

\\[ \sum\_{b\in U_W}w_G(qb)x^{qb} = \frac{\chi_4(q)}{q^2} \sum\_{b\in U_W}w_G(b)x^{qb}. \\]

The result follows.

This establishes the Catalan strike-weight identity for the actual primorial population, rather than assuming a pointwise relationship between the original residue \\(a\\) and its reindexed cofactor.

### Theorem 2F — Complete signed prefix-wave transition

The weighted transition is

\\[ \boxed{ \begin{aligned} \mathcal C\_{qW}(x) ={}& \sum\_{a\in U_W}\sum\_{j=0}^{q-1} \frac{\chi_4(a+jW)}{(a+jW)^2} x^{a+jW}\\\ &-\frac{\chi_4(q)}{q^2}\mathcal C_W(x^q). \end{aligned} } \\]

Because \\(W=P(n)\\#\\) contains exactly one factor of 2,

\\[ W\equiv2\pmod4. \\]

Hence

\\[ \chi_4(a+jW)=(-1)^j\chi_4(a). \\]

We obtain the explicit alternating-wave form

\\[ \boxed{ \begin{aligned} \mathcal C\_{qW}(x) ={}& \sum\_{a\in U_W}\chi_4(a) \sum\_{j=0}^{q-1} \frac{(-1)^j x^{a+jW}}{(a+jW)^2}\\\ &-\frac{\chi_4(q)}{q^2}\mathcal C_W(x^q). \end{aligned} } \\]

At \\(x=1\\), this gives the finite Catalan prefix-contribution recurrence discussed previously.

### 2.3 Boundary convention: modular strike versus composite ownership

The reduced-residue transition excludes all multiples of \\(q\\), including the prime \\(q\\) itself.

In physical composite accounting, \\(q\\) is a prime-source self-zero. Its status is distinguished from the proper composite strikes \\(m>q\\).

Accordingly, the structural prefix polynomial and the physical owner mask should remain separate objects. This preserves the project's existing prime-source exception convention.

### Lean dependency sequence for Bridge 2

| Mathematical result                         | Connects to existing Lean declaration    |
| ------------------------------------------- | ---------------------------------------- |
| Modular inverse gives unique \\(j_q(a)\\)   | `prefix_wave_strike_phase_decomposition` |
| \\(a\mapsto b_q(a)\\) permutes \\(U_W\\)    | Concrete strike-polynomial reindexing    |
| Strike sum equals \\(\mathcal P_W(x^q)\\)   | `prefix_wave_polynomial_recurrence`      |
| Catalan weight factors through \\(qb\\)     | `catalan_signed_prefix_wave_transition`  |
| \\(W\equiv2\pmod4\\) gives alternating sign | `chi4_primorial_shift_alternation`       |

The developer can establish the residue-set bijection before deriving its polynomial and weighted corollaries.

## Bridge 3 — Physical Wave Segment to LPF ownership and Exact Species

This bridge joins the first two constructions to the physical integer population in each factorial Wave Segment.

The required result is a unique partition into prime survivors and first-owner composites, with every resulting integer carrying exactly one canonical Exact Species signature.

### 3.1 Factorial and primorial coordinates

Retain

\\[ \boxed{ A=p!,\qquad W=p\\#,\qquad\Gamma=A/W,\qquad q=P(n+1). } \\]

Define the full factorial Prefix population

\\[ \boxed{ U_A=\\{u:0\le u\<A,\ \gcd(u,W)=1\\}. } \\]

Every \\(u\in U_A\\) has a unique representation

\\[ \boxed{ u=cW+a, \quad 0\le c<\Gamma,\quad a\in U_W. } \\]

Its generating polynomial is

\\[ \boxed{ \mathcal U_A(z)= \mathcal P_W(z)\sum\_{c=0}^{\Gamma-1}z^{cW}. } \\]

For a physical Wave Segment \\(X\ge1\\),

\\[ \boxed{ m_X(u)=XA+u. } \\]

Since \\(W\mid A\\),

\\[ m_X(u)\equiv u\pmod W. \\]

Thus

\\[ \boxed{\gcd(m_X(u),W)=1.} \\]

Every lower prime \\(r\le p\\) is excluded as a divisor of every such physical candidate.

### Theorem 3A — Exact next-prime phase and first ownership

Because \\(q>p\\),

\\[ \gcd(A,q)=1. \\]

Define

\\[ \boxed{ \rho_q(u)=(-uA^{-1})\bmod q. } \\]

Then, for every \\(X\ge0\\),

\\[ \boxed{ q\mid m_X(u) \iff X\equiv\rho_q(u)\pmod q. } \\]

Consequently,

\\[ \boxed{ B_q(m\_{X+q}(u))=B_q(m_X(u)). } \\]

Now suppose \\(m_X(u)>q\\) and \\(q\mid m_X(u)\\).

Since the lower primes are excluded and \\(q\\) is the first prime greater than \\(p\\), no prime smaller than \\(q\\) divides \\(m_X(u)\\).

Therefore,

\\[ \boxed{ \operatorname{LPF}(m_X(u))=q. } \\]

Because \\(m_X(u)>q\\), this is a proper composite obstruction.

This establishes the exact \\(P(n+1)\\) first-owner rule, beyond its periodicity alone.

### Theorem 3B — Complete cycle reconstructs the expanded PrefixFilter

Recall that

\\[ qA=\Gamma(qW). \\]

Consider the \\(q\\) old Wave Segments \\(X=0,\ldots,q-1\\).

Their surviving positions after the new \\(q\\)-filter satisfy

\\[ \boxed{ \begin{aligned} &\sum\_{X=0}^{q-1} \sum\_{\substack{u\in U_A\\\q\nmid(XA+u)}} z^{XA+u}\\\ &\qquad = \mathcal P\_{qW}(z) \sum\_{c=0}^{\Gamma-1}z^{cqW}. \end{aligned} } \\]

Proof.

The left side enumerates exactly the integers \\(m\\) in \\(0\le m\<qA\\) satisfying

\\[ \gcd(m,W)=1,\qquad q\nmid m. \\]

Equivalently,

\\[ \gcd(m,qW)=1. \\]

Since \\(qA=\Gamma qW\\), these integers are exactly the \\(\Gamma\\) copies of the reduced-residue population modulo \\(qW\\) appearing on the right.

This connects the full-slot Wave Segment representation to the primorial prefix recurrence in Bridge 2.

The aligned anchor is

\\[ A^\star=qA=\Gamma(qW). \\]

If \\(q=p+1\\), then \\(A^\star=q!\\). If there are composite integers strictly between \\(p\\) and \\(q\\), those factors enter the canonical new factorial \\(q!\\) separately.

### 3.2 Exact active-prime frontier

For each physical candidate \\(m=m_X(u)\\), define

\\[ \boxed{ \mathcal A(m)= \\{r:r\text{ prime},\ q\le r,\ r^2\le m\\}. } \\]

This is the active higher-prime owner alphabet.

The per-integer square-root condition matters: a new prime \\(r\\) begins acting as a possible proper first owner at \\(r^2\\).

Define its divisor pulse as

\\[ B_r(m)= \left\lfloor\frac mr\right\rfloor- \left\lfloor\frac{m-1}{r}\right\rfloor. \\]

For \\(m\ge1\\), this is the indicator of \\(r\mid m\\).

Now define the complete higher-prime survivor product

\\[ \boxed{ R_X(u)= \prod\_{r\in\mathcal A(m_X(u))} (1-B_r(m_X(u))). } \\]

### Theorem 3C — Complete primality equivalence

For every \\(X\ge1\\), \\(u\in U_A\\), and \\(m=m_X(u)\ge2\\),

\\[ \boxed{ R_X(u)=1\iff\operatorname{Prime}(m). } \\]

Proof.

The PrefixFilter excludes all prime divisors \\(r\le p\\).

If \\(m\\) is composite, it has a prime divisor \\(r\le\sqrt m\\). This divisor must be at least \\(q\\), so \\(r\in\mathcal A(m)\\). Its pulse is 1, causing the product to vanish.

Conversely, if \\(m\\) is prime, every \\(r\le\sqrt m\\) is a proper smaller prime and cannot divide \\(m\\). All factors equal 1.

For an entire finite segment, a sufficient prime-generation horizon is

\\[ \boxed{ H_X=\left\lfloor\sqrt{(X+1)A-1}\right\rfloor. } \\]

Generate all primes through \\(H_X\\) using the recurrence established in Bridge 1, then apply each pulse subject to \\(r^2\le m\\).

This supplies the complete active owner alphabet for that segment.

### 3.3 Unique LPF-owner indicators

For each active prime \\(r\\), define

\\[ \boxed{ O\_{r,X}(u)= B_r(m_X(u)) \prod\_{\substack{ q\le s\<r\\\s\text{ prime} }} (1-B_s(m_X(u))), \quad r^2\le m_X(u). } \\]

For other \\(r\\), define \\(O\_{r,X}(u)=0\\).

The product excludes all preceding prime sources. Therefore \\(O\_{r,X}(u)=1\\) exactly when \\(r\\) is the least prime factor of the physical composite.

### Theorem 3D — Exact first-owner partition

For each Prefix-safe physical integer \\(m_X(u)\ge2\\),

\\[ \boxed{ R_X(u)+ \sum\_{r\in\mathcal A(m_X(u))}O\_{r,X}(u)=1. } \\]

Furthermore, for distinct primes \\(r\ne s\\),

\\[ \boxed{ O\_{r,X}(u)O\_{s,X}(u)=0. } \\]

Proof.

Order the active primes increasingly as \\(r_1<\cdots\<r_k\\). The elementary telescoping identity

\\[ 1-\prod\_{i=1}^k(1-b_i) = \sum\_{i=1}^k b_i\prod\_{j\<i}(1-b_j) \\]

holds for arbitrary scalar \\(b_i\\).

Substitute \\(b_i=B\_{r_i}(m)\\).

Because each pulse is zero or one, the right side selects the first active prime divisor, when one exists. Every later owner term then contains a zero factor.

This establishes unique LPF ownership.

Summing over a Wave Segment gives

\\[ \boxed{ \sum\_{u\in U_A}R_X(u) + \sum\_{r}\sum\_{u\in U_A}O\_{r,X}(u) = |U_A|. } \\]

The first term counts primes and the second counts composites. For positive Wave Segments, the integer 1 is outside the physical domain.

### 3.4 Canonical Exact Species factorization

For any integer \\(m>1\\), let its distinct prime sources be

\\[ r_1\<r_2<\cdots\<r_k \\]

with unique positive exponents

\\[ m=\prod\_{i=1}^{k}r_i^{e_i}. \\]

For each exponent, define its canonical triple

\\[ \boxed{ (a_i,b_i,c_i)= \begin{cases} (1,0,0),&e_i=1,\\\\[2pt] (0,e_i/2,0),&e_i\ge2\text{ even},\\\\[2pt] (0,(e_i-3)/2,1),&e_i\ge3\text{ odd}. \end{cases} } \\]

Then

\\[ e_i=a_i+2b_i+3c_i. \\]

Define

\\[ R=\prod_i r_i^{a_i},\qquad S=\prod_i r_i^{b_i},\qquad C=\prod_i r_i^{c_i}. \\]

We obtain

\\[ \boxed{m=RS^2C^3.} \\]

### Theorem 3E — Unique canonical species signature

The ordered prime factorization of \\(m\\) determines the sequence

\\[ \boxed{ \operatorname{Spec}(m)= ((r_1,\tau(e_1)),\ldots,(r_k,\tau(e_k))) } \\]

uniquely, where \\(\tau(e)\\) is the local Exact Species table in Bridge 1.

This gives:

\\[ \boxed{ \operatorname{LPF}(m)=r_1,\qquad \operatorname{GPF}(m)=r_k. } \\]

The normalized triple \\((a_i,b_i,c_i)\\) is unique at every prime source.

For instance,

\\[ 7^2\cdot7^3=7^5 \\]

is one same-source SQ-A/C-A contribution. It is stored once, under source 7 with exponent 5.

If two terms have different source primes, the indices distinguish them.

The naming convention is source-based, with the local exponent determining the species. Historical multiplication paths do not create additional integer contributions.

### Theorem 3F — The fully marked physical Wave Segment function

Introduce a marker \\(v\_{r,\tau(e)}\\) for each actual prime source \\(r\\) and canonical local exponent species.

Define

\\[ \boxed{ M(m;\mathbf v)= \prod\_{r^e\parallel m}v\_{r,\tau(e)}. } \\]

Here \\(r^e\parallel m\\) means \\(v_r(m)=e\\).

Let \\(w(m)\\) be a chosen arithmetic weight. Two relevant choices are

\\[ w(m)=1 \\]

for ordinary species counting, and

\\[ w(m)=\frac{\chi_4(m)}{m^2} \\]

for signed Catalan contributions.

Define the prime-species polynomial

\\[ \boxed{ \mathcal G_X^{\mathrm{prime}}(z;\mathbf v) = \sum\_{u\in U_A} R_X(u)\\,w(m_X(u))\\,M(m_X(u);\mathbf v)\\,z^u. } \\]

For any owner prime \\(r\\), define

\\[ \boxed{ \mathcal G\_{X,r}^{\mathrm{owner}}(z;\mathbf v) = \sum\_{u\in U_A} O\_{r,X}(u)\\,w(m_X(u))\\,M(m_X(u);\mathbf v)\\,z^u. } \\]

Then the complete segment polynomial has the exact partition

\\[ \boxed{ \mathcal G_X(z;\mathbf v) = \mathcal G_X^{\mathrm{prime}}(z;\mathbf v) + \sum_r\mathcal G\_{X,r}^{\mathrm{owner}}(z;\mathbf v), } \\]

where

\\[ \boxed{ \mathcal G_X(z;\mathbf v)= \sum\_{u\in U_A} w(m_X(u))M(m_X(u);\mathbf v)z^u. } \\]

The segment-indexed generating function is

\\[ \boxed{ \mathscr G_A(y,z;\mathbf v) = \sum\_{X=1}^{\infty}y^X\mathcal G_X(z;\mathbf v). } \\]

This is the combined construction.

Its variables retain distinct information:

| Component            | What it records                                                |
| -------------------- | -------------------------------------------------------------- |
| \\(y^X\\)            | Physical Wave Segment                                          |
| \\(z^u\\)            | Complete Prefix slot                                           |
| \\(v\_{r,\tau(e)}\\) | Actual prime source and exponent species                       |
| \\(R_X(u)\\)         | Certified prime survivor                                       |
| \\(O\_{r,X}(u)\\)    | Unique LPF owner                                               |
| \\(w(m)\\)           | Count, Catalan weight, or another chosen arithmetic observable |

The physical integer is recovered exactly from \\(m=XA+u\\).

Coefficient extraction can identify a particular species, an LPF owner, a GPF stage, or a complete combination of those attributes.

### Theorem 3G — Pure prime powers are placed without ambiguity

For every generated prime \\(r\ge q\\) and exponent \\(e\ge1\\), let

\\[ X\_{r,e}=\left\lfloor\frac{r^e}{A}\right\rfloor, \qquad u\_{r,e}=r^e\bmod A. \\]

Then

\\[ \boxed{ r^e=X\_{r,e}A+u\_{r,e}. } \\]

When \\(\gcd(r,W)=1\\),

\\[ u\_{r,e}\in U_A. \\]

Its complete species signature is the single-source record

\\[ \boxed{ \operatorname{Spec}(r^e)=((r,\tau(e))). } \\]

Thus the pure-prime-exponent generator from Bridge 1 has a unique physical Wave placement and a unique canonical species record.

For the next prime \\(q\\), the same physical slot after \\(kq\\) additional Wave Segments contains

\\[ \boxed{ m\_{X\_{q,e}+kq}(u\_{q,e}) =q^e+kqA =q(q^{e-1}+kA). } \\]

Its \\(q\\)-divisibility phase is preserved. Its higher prime factors and canonical species are determined from the new cofactor.

As a concrete example using \\(A=120\\) and \\(q=7\\):

\\[ 343=2A+103=7^3, \\]

whereas seven segments later,

\\[ 1183=9A+103=7\cdot13^2. \\]

Both are LPF-owned by 7, but their species differ:

\\[ 343:\ C\text{-}A_7, \\]

\\[ 1183:\ P_7/SQ\text{-}A\_{13}. \\]

This is the precise distinction between periodic first-owner phase and changing realized Exact Species.

## Consolidated developer theorem sequence

These are the recommended integration targets, in dependency order. The suggested names below describe the mathematical objectives; they are not assertions that these declarations already exist.

| Order | Suggested theorem                          | Main mathematical result                                                | Existing module                                                            |
| ----- | ------------------------------------------ | ----------------------------------------------------------------------- | -------------------------------------------------------------------------- |
| 1     | `pulse_survivor_iff_prime`                 | \\(S_p(d)=1\iff\operatorname{Prime}(p+d)\\)                             | `ArithmeticPulsePrimeSquareGenerator`                                      |
| 2     | `pulse_nextPrime_eq`                       | Arithmetic recurrence equals \\(P(n+1)\\)                               | Same                                                                       |
| 3     | `pulse_pureExponent_eq`                    | Every exponent generator emits \\(q^e\\)                                | Same                                                                       |
| 4     | `primorial_unique_strike_phase`            | Unique \\(j_q(a)\\) by modular inverse                                  | `PrefixWaveAndSegmentGenerator`                                            |
| 5     | `primorial_strike_cofactor_bijective`      | \\(a\mapsto(a+j_q(a)W)/q\\) permutes \\(U_W\\)                          | Same                                                                       |
| 6     | `primorial_concrete_polynomial_recurrence` | \\(\mathcal P\_{qW}=\mathcal P_W\sum x^{jW}-\mathcal P_W(x^q)\\)        | Same                                                                       |
| 7     | `primorial_catalan_weighted_reindex`       | Exact \\(\chi_4(q)/q^2\\) strike factor                                 | Same                                                                       |
| 8     | `factorial_nextPrime_phase_unique`         | Unique \\(X\bmod q\\) and proper LPF ownership                          | `PrefixWaveAndSegmentGenerator`, `ModularLighthouseAndPhaseCapacityBridge` |
| 9     | `wave_cycle_eq_expanded_prefix`            | \\(q\\) old Wave Segments reconstruct \\(\Gamma\\) new primorial blocks | Same                                                                       |
| 10    | `physical_survivor_iff_prime`              | Square-root-complete pulse product certifies primality                  | `PrefixWaveAndSegmentGenerator`                                            |
| 11    | `physical_first_owner_partition`           | Unique LPF owner for each composite                                     | Same                                                                       |
| 12    | `physical_species_signature_unique`        | Unique ordered exponent normalization                                   | `ExactSpeciesGlobalFactorization` and existing native species definitions  |
| 13    | `wave_segment_species_partition`           | Complete marked prime/owner/species generating function                 | Cross-module integration                                                   |

The existing generic ring identities can be reused. The key development is instantiating their hypotheses with the concrete prime lists, reduced-residue sets, phases, and source-exponent data.

## Final combined identity

All three bridges feed into the same physical generator:

\\[ \boxed{ \begin{aligned} \mathscr G_A(y,z;\mathbf v) ={}&\sum\_{X\ge1}y^X \sum\_{\substack{0\le u\<A\\\\\gcd(u,W)=1}} z^u\\,w(XA+u)\\\ &\qquad\cdot \prod\_{r^e\parallel(XA+u)}v\_{r,\tau(e)}. \end{aligned} } \\]

Its construction is supplied by the pulse-based prime sequence, the primorial PrefixFilter, and the \\(P(n+1)\\) phase law. Its exact prime/composite and LPF-owner decomposition follows from the complete square-root sieve and first-owner telescope.

This is the mathematical handoff for the three requested connections. It retains the original arithmetic Prime Generator, reuses the existing Prefix Wave identities, provides the concrete residue-bijection and Catalan-weight proofs, and establishes a unique Exact Species interpretation for every physical Wave Segment.
