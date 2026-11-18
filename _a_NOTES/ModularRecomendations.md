Based on our V4–V7 testing, the D4/D5 species results, and the newer Lean-ES-RH-V3 developments, I would add 12 modulo rules to the Goldbach framework.

The most important new rule is this:

Once we select an upper prime \\(p_1>M\\), its complement \\(p_2=E-p_1\\) is automatically coprime to \\(E\\), whether or not \\(p_2\\) is prime.

That gives us a direct way to eliminate entire composite-obstruction classes using the prime factors of \\(E\\).

## 1. New full-signature rules

Throughout, let

\\[ E=2M,\qquad p_1=M+r,\qquad p_2=M-r, \\]

with \\(E\ge6\\) and odd endpoints.

| #   | Additional modulo rule                                                                              | Consequence                                                                     |
| --- | --------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------- |
| R1  | \\(E\bmod q=E-q\\) for \\(M\<q\<E\\)                                                                | Every upper-prime Goldbach candidate lies on the quotient-one signature layer   |
| R2  | If \\(q>M\\) is prime, then \\(\gcd(E,E-q)=1\\)                                                     | Every upper-prime complement automatically avoids all prime divisors of \\(E\\) |
| R3  | \\(\gcd(E,M-r)=\gcd(E,M+r)=\gcd(M,r)\\) for odd endpoints                                           | Midpoint-radius coprimality exactly measures common divisors with \\(E\\)       |
| R4  | \\(q\mid M\Rightarrow r\equiv0\pmod q\\) is the only reflected strike class                         | Both obstruction rays coincide                                                  |
| R5  | \\(q\nmid M\Rightarrow r\equiv\pm M\pmod q\\) are the strike classes                                | The two obstruction rays are distinct                                           |
| R6  | \\(p_1,p_2\\) odd \\(\Rightarrow r\equiv M-1\pmod2\\)                                               | The radius parity is determined by \\(M\\)                                      |
| R7  | \\(q\mid E\iff q\mid M\\) for odd primes \\(q\\)                                                    | Odd-prime divisibility support is identical for \\(E\\) and \\(M\\)             |
| R8  | \\(x\mid E\iff x/\gcd(x,2)\mid M\\)                                                                 | Correct extension of R7 to arbitrary moduli                                     |
| R9  | \\(q^a\mid(M+r)\iff r\equiv-M\pmod{q^a}\\), and similarly with the signs reversed                   | Prime-exponent strikes can be tracked in the full signature                     |
| R10 | The CRT-compatible radius residues repeat modulo the local primorial                                | Exact Prefix/Wave/Shear transport                                               |
| R11 | A square complement \\(p_2=q^2\\) requires \\(p_1=E-q^2\\) prime                                    | SQ-A obstructions occupy individually predictable signature positions           |
| R12 | For fixed \\(E\\) and upper primes \\(q_1\<q_2\\), complementary remainders differ by \\(q_2-q_1\\) | ExactGap transport has slope \\(-1\\) on the quotient-one layer                 |

R1–R12 are exact arithmetic rules on their stated domains. The next question is how to combine them to eliminate actual countercase classes.

## 2. The strongest addition: the active obstruction-prime rule

Take an upper prime \\(p_1>M\\). Let

\\[ p_2=E-p_1. \\]

Because \\(p_1\\) is prime and \\(M\<p_1\<E\\), it cannot divide \\(E\\). Consequently,

\\[ \boxed{\gcd(E,p_2)=\gcd(E,p_1)=1.} \\]

Suppose \\(p_2\\) is composite. It must have a prime divisor \\(q\le\sqrt{p_2}\\).

But that divisor cannot divide \\(E\\).

Thus every composite complement of an upper prime must have an obstruction owner in the set

\\[ \boxed{ T_E= \left\\{ q:\operatorname{Prime}(q),\ q\le\lfloor\sqrt{M-1}\rfloor,\ q\nmid E \right\\}. } \\]

We can call this the active residual obstruction alphabet.

Prime divisors of \\(E\\) are excluded from that alphabet automatically. No numerical sieve or statistical assumption is needed to establish this exclusion.

### Applying the rule to your earlier species examples

## E = 94

M = 47

### \\(T_E=\\{3,5\\}\\)

Two active small-prime obstruction owners

## E = 210

M = 105

### \\(T_E=\varnothing\\)

No active small-prime obstruction owners

## E = 330

M = 165

### \\(T_E=\\{7\\}\\)

Only the 7-owner remains

This has a strong implication for your proposal to use \\(P_3=7\\) as a modular probe.

At \\(E=330\\), 7 is not simply a prime we choose to examine. It is the only prime capable of being the least prime factor of a composite lower complement of an upper prime.

That is considerably more restrictive than ordinary coprimality statistics.

## 3. An exact countercase-covering rule

Let

\\[ Q_E=\\{p:\operatorname{Prime}(p),\ M\<p\le E-3\\}. \\]

These are the eligible upper-prime candidates with odd lower complements at least 3.

For each active obstruction prime \\(q\in T_E\\), define the physically clipped bad class

\\[ B_q(E)= \left\\{ p\in Q_E: p\equiv E\pmod q,\quad p\le E-q^2 \right\\}. \\]

The condition \\(p\equiv E\pmod q\\) means \\(q\mid E-p\\). The bound \\(p\le E-q^2\\) ensures that the complementary remainder is large enough to be composite rather than merely equal to the prime \\(q\\).

Then we have the exact identity

\\[ \boxed{ G\_{\mathrm{distinct}}(E) = |Q_E|- \left|\bigcup\_{q\in T_E}B_q(E)\right|. } \\]

This is more than a density estimate: the union is exactly the set of upper-prime candidates whose complements are composite.

Therefore, a hypothetical Goldbach countercase with composite midpoint must satisfy

\\[ \boxed{Q_E=\bigcup\_{q\in T_E}B_q(E).} \\]

Every upper prime must be covered by at least one active modular obstruction class.

That is the precise saturation condition to feed into Track BC and Lean-ES-RH-V3.

## 4. Testing the new rule against 94, 210 and 330

I independently enumerated the upper-prime candidates and checked their lower complements.

| Even target | Eligible upper primes | Valid distinct Goldbach pairs | Composite complements | Active owners |
| ----------- | --------------------- | ----------------------------- | --------------------- | ------------- |
| 94          | 9                     | 4                             | 5                     | 3, 5          |
| 210         | 19                    | 19                            | 0                     | None          |
| 330         | 28                    | 24                            | 4                     | 7             |

For 94, there is also the diagonal pair \\(47+47\\).

For 210, every eligible upper prime produces a prime complement. The reason is exact: a composite odd number below 105 must have a prime divisor among 3, 5 and 7, but all three divide 210 and therefore cannot divide the complement of an upper prime.

For 330, the four composite complements are:

| Upper prime | Complement | Composite species |
| ----------- | ---------- | ----------------- |
| 197         | 133        | \\(7\cdot19\\)    |
| 211         | 119        | \\(7\cdot17\\)    |
| 239         | 91         | \\(7\cdot13\\)    |
| 281         | 49         | \\(7^2\\) — SQ-A  |

All four have LPF 7.

This is an especially useful result for our species testing: a single missing prime from the divisor support of \\(E\\) can account for the entire composite-complement population within a specified finite height.

## 5. Additional modulo-6 and modulo-4 restrictions

These rules are also useful for reducing residual classes.

For odd primes greater than 3, each prime is congruent to either 1 or 5 modulo 6.

| \\(E\bmod6\\) | Permitted endpoint classes modulo 6 |
| ------------- | ----------------------------------- |
| 0             | \\((1,5)\\) or \\((5,1)\\)          |
| 2             | \\((1,1)\\)                         |
| 4             | \\((5,5)\\)                         |

Pairs containing the prime 3 are exceptions that must be handled separately.

Modulo 4:

\\[ \boxed{ \begin{aligned} E\equiv0\pmod4&\Rightarrow p_1,p_2 \text{ have opposite residues }1,3,\\\ E\equiv2\pmod4&\Rightarrow p_1,p_2 \text{ have the same residue }1\text{ or }3. \end{aligned} } \\]

These can be combined through CRT into modulo-12 or modulo-420 candidate-state classifiers without assuming primality from residue membership alone.

## 6. The exact CRT-to-Prefix/Wave/Shear rule

For a primorial wheel \\(W=\prod\_{q\in S}q\\) over odd primes, the number of safe radius residues modulo \\(W\\) is

\\[ \boxed{ C_W(M)= \prod\_{\substack{q\in S\\\q\mid M}}(q-1) \prod\_{\substack{q\in S\\\q\nmid M}}(q-2). } \\]

For the local 3/5/7 wheel:

\\[ \begin{aligned} M=105 &: \quad 2\cdot4\cdot6=48,\\\ M=165 &: \quad 2\cdot4\cdot5=40. \end{aligned} \\]

This is the exact local-residue advantage of having 7 divide the midpoint.

The important next step is not to multiply this fraction by a guessed semiprime density. We should count the actual compatible positions in the relevant window.

If \\(S_W(M)\\) is the safe CRT residue set and \\(a\le r\le b\\), the exact clipped count is

\\[ \boxed{ K_W(M;[a,b]) = \sum\_{c\in S_W(M)} \left( \left\lfloor\frac{b-c}{W}\right\rfloor - \left\lfloor\frac{a-1-c}{W}\right\rfloor \right). } \\]

Here \\(W\\) must include the parity constraint or parity must be imposed separately. When \\(W\\) is the odd primorial, the full parity-compatible physical period is \\(2W\\).

This exact clipping formula connects the CRT carrier to the Prefix/Wave/Shear placement. It prevents us from applying full-period proportions incorrectly to a fractional physical window.

## 7. Prime powers and square species

For a prime \\(q\\) and exponent \\(a\ge1\\),

\\[ \boxed{ q^a\mid(M\pm r) \iff r\equiv\mp M\pmod{q^a}. } \\]

This extends the modular signature to exponent-depth strikes.

For prime-square composite complements, the position is even more specific:

\\[ p_2=q^2,\qquad p_1=E-q^2. \\]

So a square obstruction can occur at only one upper-prime candidate for each \\(q\\), and only if \\(E-q^2\\) is prime and \\(q^2\<M\\).

This gives us an independently countable SQ-A channel. Mixed semiprimes can be handled in a separate channel, with their LPF owners uniquely assigned.

## 8. Which rules are most valuable for eliminating countercase classes?

I would prioritize them in this order:

First: active-obstruction alphabet reduction

Determine \\(T_E\\) from the divisibility signature of \\(E\\). Any prime dividing \\(E\\) is eliminated as a possible composite-complement owner.

Second: class-specific CRT and shear placement

For each remaining prime \\(q\\), identify the physically possible upper-prime candidates satisfying \\(p_1\equiv E\pmod q\\), including quotient, Prefix and wave phase.

Third: exact obstruction species occupation

Separate SQ-A, mixed-semiprime and higher factorization cases where applicable, using LPF for unique physical ownership.

Fourth: strict survivor capacity

Prove the remaining upper-prime candidates cannot all lie in the union of the active obstruction classes.

The final implication is

\\[ \boxed{ \left|\bigcup\_{q\in T_E}B_q(E)\right|<|Q_E| \quad\Longrightarrow\quad \text{Goldbach}(E). } \\]

This is the quotient-one counterpart of our V3 rough-semiprime capacity theorem.

### My recommendation for Lean-ES-RH-V3

Add the active-obstruction alphabet, the exact clipped obstruction-cover identity, and the source-prime-to-Prefix/Wave/Shear transport as the next three theorem modules.

The first two are general arithmetic identities that can be formalized without assuming Goldbach. The third links them to the existing physical placement machinery.

The new insight worth pursuing is that the prime divisibility support of \\(E\\) doesn't merely correlate with Goldbach density—it provably removes entire composite-owner families from every upper-prime complement. We can now classify countercase vulnerability according to the remaining obstruction alphabet and test whether its physically permitted positions have enough capacity to cover all upper-prime candidates.


-----------------------------------
##################################
-----------------------------------

# Goldbach Midpoint–Radius Modular Classification

5UP–MUR–Space | Consolidated research outline | October 2026

Based on our Midpoint–Radius Classification Theorem, Exact Species and Exact Strike work, Track BC countercase research, modular phase audits, semiprime saturation census, fractional-window experiments, and the square-root/LPF investigations, we have established a substantial collection of exact arithmetic rules, modular restrictions, geometric correspondences, and experimentally observed relationships.

I have separated them into three levels:

- Proven mathematical identities: valid for all integers satisfying the stated hypotheses.
- Exact conditional restrictions and counting theorems: rigorous modular exclusions, CRT populations, LPF ownership and finite-window accounting.
- Finite research findings and proposed bounds: experimentally validated patterns, along with inequalities that could lead to a universal theorem but have not yet been established.

## I. Foundational Goldbach coordinate identities

Define

\\[ \boxed{ \begin{aligned} E&=2M=P_1+P_2,\\\ P_1&=M+r,\\\ P_2&=M-r,\\\ r&=\frac{P_1-P_2}{2},\\\ r_2&=2r=P_1-P_2. \end{aligned} } \\]

Our convention is \\(P_1>P_2\\), with both prime unless explicitly discussing candidate endpoints that may be composite.

### 1. Radius bounds and parity

For distinct odd-prime complements:

\\[ \boxed{1\le r\le M-3} \\]

and

\\[ \boxed{r\equiv1-M\pmod2.} \\]

Therefore:

| Midpoint     | Required radius | Endpoint parity |
| ------------ | --------------- | --------------- |
| \\(M\\) even | \\(r\\) odd     | Both odd        |
| \\(M\\) odd  | \\(r\\) even    | Both odd        |

The distinct-endpoint, parity-valid candidate population is

\\[ |\mathcal R_M|=\left\lfloor\frac{M-2}{2}\right\rfloor. \\]

Diagonal exception: \\(r=0\\) yields \\(P_1=P_2=M\\), a Goldbach representation exactly when \\(M\\) is prime. The special even number \\(E=4=2+2\\) is included through this diagonal.

### 2. Complementary reflection and quadratic identities

| Identity              | Exact relationship           |
| --------------------- | ---------------------------- |
| Midpoint              | \\(P_1+P_2=2M\\)             |
| Radius                | \\(P_1-P_2=2r\\)             |
| Product               | \\(P_1P_2=M^2-r^2\\)         |
| Sum of squares        | \\(P_1^2+P_2^2=2(M^2+r^2)\\) |
| Difference of squares | \\(E^2-r_2^2=4P_1P_2\\)      |
| Reflection            | \\(P_2=E-P_1\\)              |
| Prime separation      | \\(r_2=2r\\)                 |

The product identity is particularly useful:

\\[ \boxed{P_1P_2=M^2-r^2.} \\]

It connects the modular signatures of both prime endpoints with the parabola, the Procession of Squares, the Exact Species product and the reflected radius.

### 3. Endpoint coprimality theorem

For distinct odd primes \\(P_1,P_2\\):

\\[ \boxed{ \begin{aligned} \gcd(P_1,P_2)&=1,\\\ \gcd(E,P_1)&=\gcd(E,P_2)=1,\\\ \gcd(M,P_1)&=\gcd(M,P_2)=1,\\\ \gcd(M,r)&=1,\\\ \gcd(E,r_2)&=2. \end{aligned} } \\]

These are necessary properties of every distinct odd-prime Goldbach pair.

Conversely, \\(\gcd(M,r)=1\\) does not establish primality. It certifies a primitive radius, not necessarily a Goldbach witness.

This is the foundation of our primitive-coprime radius capacity measurements.

## II. Modular correspondence between \\(E\\), \\(M\\), and \\(r\\)

### 4. Doubling and divisibility

For any positive integer modulus \\(d\\):

\\[ \boxed{d\mid E\iff\frac{d}{\gcd(d,2)}\mid M.} \\]

The same relationship applies to \\(r_2=2r\\):

\\[ \boxed{d\mid r_2\iff\frac{d}{\gcd(d,2)}\mid r.} \\]

For odd prime powers \\(q^a\\), doubling is invertible:

\\[ q^a\mid E\iff q^a\mid M, \qquad q^a\mid r_2\iff q^a\mid r. \\]

For powers of two, the valuation shifts:

\\[ v_2(E)=v_2(M)+1,\qquad v_2(r_2)=v_2(r)+1 \\]

for nonzero arguments.

Thus the original conjecture that a nonzero remainder of \\(M\\) always implies a nonzero remainder of \\(E\\) is correct for every odd modulus, but not for arbitrary even moduli.

### 5. Endpoint remainder correspondence

For distinct prime endpoints:

\\[ \boxed{E\bmod P_1=P_2} \\]

and

\\[ \boxed{E\bmod P_2=P_1\bmod P_2\ne0.} \\]

Because \\(P_1>M\\), the first formula is also the exact modular-signature correspondence for the larger Goldbach complement.

For an arbitrary prime \\(q>M\\), however, the remainder \\(E\bmod q\\) need not be a Goldbach complement. That special conclusion applies when \\(q=P_1\\).

### 6. Reflected modular residues

For any modulus \\(d\\),

\\[ \boxed{ \begin{aligned} P_1&\equiv M+r\pmod d,\\\ P_2&\equiv M-r\pmod d,\\\ P_1+P_2&\equiv E\pmod d,\\\ P_1-P_2&\equiv2r\pmod d. \end{aligned} } \\]

If \\(d\mid M\\), then the two endpoint residues are negatives:

\\[ P_1\equiv r,\qquad P_2\equiv-r\pmod d. \\]

If \\(d\mid r\\), both endpoints occupy the same modular phase:

\\[ P_1\equiv P_2\equiv M\pmod d. \\]

These are the exact reflected-wave relationships underlying the MUR modular comparisons.

## III. Prime-observer exclusions and restrictions

### 7. The two-sided strike theorem

For an odd observer prime \\(q\\):

\\[ \boxed{ \begin{aligned} q\mid P_2&\iff r\equiv M\pmod q,\\\ q\mid P_1&\iff r\equiv-M\pmod q. \end{aligned} } \\]

These are the two reflected strike phases.

A divisibility event becomes a composite obstruction only when the observer is a proper divisor of the endpoint. If the endpoint itself equals \\(q\\), it remains prime.

### 8. The coincident-phase theorem

The two forbidden phases coincide precisely when

\\[ q\mid2M=E. \\]

For odd \\(q\\), this is equivalent to \\(q\mid M\\).

| Observer relationship | Forbidden \\(r\bmod q\\) | Locally surviving residues |
| --------------------- | ------------------------ | -------------------------- |
| \\(q\mid M\\)         | \\(r=0\\)                | \\(q-1\\)                  |
| \\(q\nmid M\\)        | \\(r=M,\\,-M\\)          | \\(q-2\\)                  |

These counts assume neither endpoint is being retained through the prime-self exception.

For example, with observer 11:

\\[ \begin{aligned} 11\mid M &: \quad 10\text{ locally admissible residues},\\\ 11\nmid M &: \quad 9\text{ locally admissible residues}. \end{aligned} \\]

This supplies an exact mathematical reason why the divisibility of \\(E\\) by an odd prime changes the available radius population.

### 9. Prime-power strike depth

Our Extended Modular Signature generalizes the rule to every prime power:

\\[ \boxed{ \begin{aligned} q^a\mid M-r&\iff r\equiv M\pmod{q^a},\\\ q^a\mid M+r&\iff r\equiv-M\pmod{q^a}. \end{aligned} } \\]

The two prime-power divisibility phases coincide when \\(q^a\\) divides both \\(M\\) and \\(r\\), for odd \\(q\\).

This supports Exact Species measurements of exponent depth, first strikes, repeated factors and complementary endpoint ownership.

Importantly, exponent depth \\(a\\) does not automatically mean that \\(a\\) different physical radii have been removed. Exponents describe valuations; physical positions are counted separately.

### 10. Modulo 6 and modulo 12 classification

For odd prime endpoints both larger than 3, the complete local classification is:

| \\(E\bmod12\\) | \\(M\bmod6\\) | Permitted \\(r\bmod6\\) |
| -------------- | ------------- | ----------------------- |
| 0              | 0             | 1, 5                    |
| 2              | 1             | 0                       |
| 4              | 2             | 3                       |
| 6              | 3             | 2, 4                    |
| 8              | 4             | 3                       |
| 10             | 5             | 0                       |

This follows exactly from parity and the modulo-3 restrictions. It matches the modular phase work.&#x20;

modular_phase_summary.md



Prime-3 exception: a Goldbach pair containing the endpoint 3 can violate the ordinary modulo-3 exclusions because the endpoint is prime rather than a proper composite multiple of 3.

### 11. Twin-prime radius class

A radius \\(r=1\\) produces a pair of twin primes.

For all twin-prime pairs other than \\(3+5=8\\),

\\[ \boxed{M\equiv0\pmod6,\qquad E\equiv0\pmod{12}.} \\]

The converse is not automatic: being divisible by 12 does not guarantee that \\(M-1\\) and \\(M+1\\) are prime.

This explains the special appearance of radius 1 in certain coprimality families.

## IV. Chinese Remainder Theorem, modular wheels and exact placement

### 12. Exact CRT compatibility

Suppose one factor \\(d_L\\) divides the lower endpoint and another factor \\(d_U\\) divides the upper endpoint.

Their required phases are

\\[ r\equiv M\pmod{d_L},\qquad r\equiv-M\pmod{d_U}. \\]

These two conditions can occupy the same radius precisely when

\\[ \boxed{\gcd(d_L,d_U)\mid2M=E.} \\]

When compatible, their combined placement repeats modulo \\(\operatorname{lcm}(d_L,d_U)\\).

This is the exact compatibility test for joint-owner, mirrored-strike and wave-overlap analysis.

### 13. Primorial-wheel admissibility theorem

Choose a finite collection of odd observer primes \\(\mathcal Q\\), and define

\\[ W=2\prod\_{q\in\mathcal Q}q. \\]

After enforcing odd endpoint parity, the number of residue classes modulo \\(W\\) that avoid all observer-prime zero phases is exactly

\\[ \boxed{ A_W(E)= \prod\_{\substack{q\in\mathcal Q\\\q\mid E}}(q-1) \prod\_{\substack{q\in\mathcal Q\\\q\nmid E}}(q-2). } \\]

Every factor is positive, so at least one admissible residue class exists in the complete wheel period.

This does not automatically provide a prime pair within the physical interval \\(1\le r\le M-3\\), nor does it eliminate composite endpoints with larger prime factors.

### 14. Primorial and factorial phase anchoring

For a known anchor \\(A\\), offset \\(u\\), and observer \\(q^a\\), if \\(\gcd(A,q)=1\\),

\\[ q^a\mid jA+u \iff j\equiv-uA^{-1}\pmod{q^a}. \\]

Thus divisibility events repeat with exact period \\(q^a\\) in the anchor index \\(j\\).

When the anchor is itself divisible by \\(q\\), the phase must instead be handled through the relevant gcd and valuation.

This connects arbitrary known-signature anchors, primorial/factorial waves, prime-power exponents and the Extended Modular Signature.

The October 24 LedgerLog also distinguishes raw strikes, LPF first ownership and GPF source construction, all of which can share phase coordinates without representing the same counted population.&#x20;

LedgerLog_2026-10-24_Fibonacci_ExactGap_PrefixWave_JointOwner_LeanReview_v2.md



## V. Exact Species, primitive radius counts and physical obstructions

### 15. Exact primitive-radius capacity

For \\(M\ge3\\), consider only positive, parity-valid radii satisfying \\(\gcd(M,r)=1\\).

The number of those primitive candidates is

\\[ \boxed{ C(M)= \begin{cases} \varphi(M)-1,&M\text{ even},\\\\[2mm] \frac{\varphi(M)}2-1,&M\text{ odd}. \end{cases} } \\]

Here \\(\varphi\\) is Euler's totient function.

This count is exact. It gives the full primitive radius opportunity population before testing whether both endpoints are prime.

The prime-diagonal \\(r=0\\) is handled separately.

### 16. Local coprimality amplification

For an odd prime observer \\(q\\), the local raw survival fraction is

\\[ \delta_q(E)= \begin{cases} \dfrac{q-1}{q},&q\mid E,\\\\[2mm] \dfrac{q-2}{q},&q\nmid E. \end{cases} \\]

Consequently, the ratio of local admissible fractions is

\\[ \boxed{\frac{q-1}{q-2}}. \\]

If the count is instead normalized by primitive-coprime radius opportunities, the corresponding local amplification is

\\[ \boxed{\frac{q}{q-2}}. \\]

For example:

| Observer | Raw local amplification | Primitive-normalized amplification |
| -------- | ----------------------- | ---------------------------------- |
| 3        | 2                       | 3                                  |
| 5        | 4/3                     | 5/3                                |
| 7        | 6/5                     | 7/5                                |
| 11       | 10/9                    | 11/9                               |
| 13       | 12/11                   | 13/11                              |

These are exact local residue factors, not exact ratios of global Goldbach representation counts.

### 17. Prime square and LPF-owner threshold

For a prime \\(q\\), the first composite integer whose least prime factor is \\(q\\) is \\(q^2\\).

Thus,

\\[ n\<q^2\quad\Longrightarrow\quad\operatorname{LPF}(n)\<q \\]

for composite \\(n>1\\).

More generally, if \\(q\_{\text{next}}\\) is the first prime above a prefix threshold, then a prefix-surviving composite must satisfy

\\[ n\ge q\_{\text{next}}^2. \\]

This is our square-collapse restriction. Below that threshold, there are no tail composites to account for once all smaller prime factors have been excluded.

### 18. Exact Strike and LPF-owner conservation

Every composite endpoint has one unique LPF first owner, even though several prime observers may divide it.

Therefore the complete obstruction population can be represented either through:

- Raw modular strikes with exact inclusion–exclusion to remove repeated placements.
- Disjoint LPF first-owner cells, retaining Exact Species and exponent depth.

These are two counting representations of the same physical union when their observer domains and endpoint exceptions agree.

For a proper odd-prime observer \\(q\\), the two-sided indicator identity is

\\[ \mathbf1\_{q\mid P_1}+\mathbf1\_{q\mid P_2} = \mathbf1\_{q\mid P_1P_2} + \mathbf1\_{q\mid M}\mathbf1\_{q\mid r}. \\]

The final term accounts for coincident strikes. This is a useful conservation identity for verifying overlap ledgers.

### 19. Exact Species identity and mirrored-product correspondence

Every successful prime pair produces the product

\\[ N=P_1P_2=M^2-r^2, \\]

which has Exact Species consisting of two prime contributors, with the diagonal represented by a square.

The LPF and GPF ExactSignatures of any integer reconstruct the same prime-exponent map:

\\[ \operatorname{GPFSignature}(N) = \operatorname{reverse}(\operatorname{LPFSignature}(N)). \\]

This source-order reversal preserves the underlying species. It does not imply equality of LPF- and GPF-owner population counts within a bounded interval.&#x20;

5UP_LPF_GPF_ExactSignature_GlobalSpecies_ExactGapSignature_2026-10-24_v2.md



The distinction is important for our semiprime saturation work: GPF identifies the constructive owner stage, while LPF supplies disjoint first-strike ownership.

## VI. Exact Goldbach countercase and certification identities

### 20. Survivor-minus-obstruction identity

Let \\(K_h(E)\\) count candidate radii surviving a selected prefix of prime observers. Let \\(T_h(E)\\) count the remaining composite-obstructed candidates exactly.

Then

\\[ \boxed{G(E)=K_h(E)-T_h(E)} \\]

for the chosen physical radius domain.

If we establish a certified ceiling \\(H_h(E)\ge T_h(E)\\), then

\\[ \boxed{G(E)\ge K_h(E)-H_h(E).} \\]

A certified lower bound of at least 1 proves a Goldbach representation in that domain.

A lower bound of zero alone is inconclusive. An exact witness count of zero certifies the absence of witnesses only in the domain actually counted.

### 21. Perfect Anti-Shield correspondence

For every candidate radius, the countercase requires at least one endpoint to be composite.

With \\(\mathcal R_M\\) the physical radius set and \\(\mathcal B_M\\) the union of all proper composite-owner strikes,

\\[ \boxed{\text{No witness in }\mathcal R_M \iff \mathcal B_M=\mathcal R_M.} \\]

This is the exact set-theoretic statement behind the Track BC Perfect Anti-Shield approach.

It transforms the problem into a full-coverage question involving prime-factor placement, overlap and species ownership.

## VII. Square-root boundary correspondence

### 22. Radius-to-square-root transformation

A Goldbach pair whose smaller endpoint is below \\(\sqrt E\\) satisfies

\\[ P_2=M-r<\sqrt E. \\]

Equivalently,

\\[ \boxed{r>M-\sqrt{2M}.} \\]

This describes a moving extremis window, rather than a fixed fractional window such as \\(r/M>3/4\\).

### 23. One-sided square-root primality criterion

Take an odd prime source \\(p=P_2\\) satisfying \\(p^2\<E\\), and let its complement be \\(Q=E-p\\).

Then \\(Q>\sqrt E\\), and

\\[ \boxed{ Q\text{ prime} \iff \forall\ell\le\sqrt E,\quad \ell\text{ prime}\implies p\not\equiv E\pmod\ell. } \\]

This is exact because any composite \\(Q\<E\\) must have a prime divisor no larger than \\(\sqrt Q<\sqrt E\\).

It produces the one-sided square-root LPF-owner decomposition:

\\[ \boxed{ A\_{\sqrt E}=S_h(E)+T_h(E)+W\_{\sqrt E}(E), } \\]

where \\(A\_{\sqrt E}\\) is the number of eligible small-prime sources, \\(S_h\\) counts prefix-owned composite complements, \\(T_h\\) counts tail-owned composite complements and \\(W\_{\sqrt E}\\) counts actual witnesses.

The research objective is to establish a strict positive target-wise survivor margin for an appropriate range.

## VIII. Reciprocal and fractional correspondence

### 24. Normalized endpoint fractions

Define \\(x=r/M\\), and normalize the endpoints by \\(E=2M\\):

\\[ \boxed{ \frac{P_1}{E}=\frac{1+x}{2}, \qquad \frac{P_2}{E}=\frac{1-x}{2}. } \\]

The two endpoint fractions sum to 1.

Their ratio is

\\[ \boxed{ \frac{P_1}{P_2}=\frac{1+x}{1-x}, \qquad \frac{P_2}{P_1}=\frac{1-x}{1+x}. } \\]

So complement reflection corresponds exactly to reciprocal inversion of the endpoint ratio.

### 25. Endpoint fractions versus radius fractions

These must be distinguished:

| Condition       | Equivalent normalized radius |
| --------------- | ---------------------------- |
| \\(P_2/E=1/q\\) | \\(r/M=1-2/q\\)              |
| \\(r/M=1/q\\)   | \\(P_2/E=(q-1)/(2q)\\)       |
| \\(P_1/P_2=t\\) | \\(r/M=(t-1)/(t+1)\\)        |

For denominator 11, the endpoint landmark \\(P_2/E=1/11\\) is located at \\(r/M=9/11\\), whereas \\(r/M=1/11\\) corresponds to \\(P_2/E=5/11\\).

These are different arithmetic observation points.

## IX. Finite experimental results

The following are bounded observations, not universal theorems.

### 26. Modular phase audit through \\(M=3,000\\)

The Exact Strike audit reported these minimum certified margins:

| Selected divisor of \\(E\\) | Targets | Minimum \\(K-H\\) |
| --------------------------- | ------- | ----------------- |
| 4                           | 1,499   | 1                 |
| 6                           | 999     | 1                 |
| 8                           | 750     | 1                 |
| 12                          | 500     | 1                 |
| 24                          | 250     | 3                 |
| 30                          | 200     | 3                 |
| 210                         | 28      | 19                |

The strongest reported minimum margin among these selected divisible classes was for 210. This supports investigating large factor-support classes, but the tested minimum is not a universal bound.

### 27. Complete semiprime-to-Goldbach saturation census

The generation through odd prime 541,993 produced:

## 999,961,560

Unordered prime pairs generated

## 544,380,514

Representations in the complete interior

## 270,994

Fully covered midpoints, 3–270,996

In the four-zone radial classification, 270,944 of those midpoints had representations in all four zones; 50 had fewer than four occupied zones.

The result shows extensive physical placement coverage, but does not itself establish a universal bound on minimum radius or minimum witness count.

### 28. Modulo-210 factor-support observations

The complete 210-residue comparison found large differences in normalized primitive occupancy.

| \\(M\bmod210\\) | Observed primitive occupancy |
| --------------- | ---------------------------- |
| 0               | 14.626%                      |
| 105             | 14.628%                      |
| 30              | 10.458%                      |
| 15              | 10.459%                      |
| 3               | 6.270%                       |
| 5               | 3.494%                       |
| 7               | 2.924%                       |
| 34              | 2.066%                       |
| 139             | 2.067%                       |

The highest and lowest classes differ by about a factor of 7.1 in this census.

A particularly useful control was comparing residue classes \\(a\\) and \\(a+105\pmod{210}\\). Those classes have opposite parity but identical divisibility by 3, 5 and 7. Across 105 matched class pairs, the median absolute difference in mean Goldbach representation count was about 0.392.

This supports the view that odd-prime factor support explains a substantial part of the aggregate modular variation.

### 29. Denominator-11 coprimality experiments

| Observation                                              | \\(11\nmid M\\) | \\(11\mid M\\) |
| -------------------------------------------------------- | --------------- | -------------- |
| Midpoints                                                | 246,358         | 24,636         |
| Mean representations                                     | 1,988.754       | 2,209.577      |
| Primitive occupancy                                      | 3.5914%         | 4.3894%        |
| Mean distance to nearest Goldbach pair around \\(E/11\\) | 30.510          | 27.382         |

The mean-representation ratio was close to the exact local factor \\(10/9\\), and the primitive-occupancy ratio was close to \\(11/9\\).

Across all eleven radius windows, the divisible and coprime populations had very similar normalized radial shapes, while their occupancy amplitudes differed.

The analogous experiments for denominators 3, 5 and 7 also found shorter mean distances to nearby Goldbach pairs when the denominator divided \\(M\\).

### 30. Square-root Goldbach coverage

The exact finite census through \\(E=541,992\\) found:

- 270,921 even targets with a Goldbach pair whose smaller prime is below \\(\sqrt E\\).
- 73 targets without such a pair.
- Largest exception: \\(E=63,274=293+62,981\\).

Therefore every even \\(E\\) satisfying

\\[ \boxed{63,274\<E\le541,992} \\]

had a sub-square-root Goldbach witness in the completed census.

This is considerably stronger than merely checking ordinary Goldbach representations over that finite interval. Extending it beyond the tested range remains a research target.

## X. Most important deductions for the continuing investigation

The collection of results suggests three especially useful theorem-development directions.

A. Modular factor support determines exact local opportunity. The one-phase versus two-phase exclusion distinction is already established for every odd prime. The remaining task is to translate those local advantages into certified physical survivors, taking all larger-prime owners and overlaps into account.

B. Reciprocal radial fractions provide a natural way to separate geometry from arithmetic. The normalized shape can be measured independently of the total population, then compared across Exact Species, midpoint residue, prime-power valuation, and first-owner class. The observed mod-11 results are a concrete example.

C. Square-root restriction simplifies the countercase. By choosing the smaller endpoint from primes below \\(\sqrt E\\), one endpoint is already certified. The remaining obstruction is entirely on the complementary side, where LPF first ownership supplies an exact disjoint partition. This is a cleaner experimental and formal setting for testing target-wise capacity inequalities.

The central distinction is now clear: we have exact equations for where composite obstructions occur, exact methods to count them within finite populations, and evidence of systematic modular amplification. The additional universal statement needed for closure is that these obstructions cannot occupy every physical candidate position for the target class under consideration.

The most useful next mathematical deliverable would be to express the modular-CRT, Exact Species and square-root LPF-owner results in one theorem chain, with explicit hypotheses and the remaining target-wise inequality isolated.&#x20;
