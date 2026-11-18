# 5UP–MUR Research Review: Factorial, Primorial, and Arbitrary Anchors

Research synthesis · October 28, 2026 · 5UP-MUR-Space

## Executive findings

The research supports a central conclusion:

The Factorial Anchor, Primorial Anchor, and Arbitrary Anchor are three implementations of the same underlying quotient–remainder and modular-phase system.

They differ primarily in the amount of divisibility information built into the anchor, the periods they naturally expose, and how efficiently they support Exact Species, CRT, MUR, and mirrored Goldbach counting.

In particular:

1. Factorial anchors provide broad zero-phase support, including composite moduli and prime-power depth.
2. Primorial anchors provide the smallest complete period for a selected set of prime divisibility masks.
3. Arbitrary anchors allow the same arithmetic to operate at any known integer by carrying its actual modular phase.

These are compatible constructions rather than competing mathematical foundations.

A particularly important result in the September 25 and October 23 research is that a zero-phase anchor is a special case of an arbitrary anchor. Consequently, we do not need to move a number to a factorial or primorial to calculate its modular signature.

### Comparison

| Property                   | Factorial                             | Primorial                                        | Arbitrary                                   |
| -------------------------- | ------------------------------------- | ------------------------------------------------ | ------------------------------------------- |
| Anchor                     | \\(n!\\)                              | \\(p_k^\\#\\)                                    | Any known integer \\(A\\)                   |
| Zero phase                 | Every divisor of \\(n!\\)             | Every included prime and its squarefree divisors | Divisors of \\(A\\)                         |
| Prime-power depth          | Built in through factorial valuations | Requires separate layers                         | Determined by \\(A\\)'s valuations          |
| Natural wheel              | Derived primorial                     | Native primorial                                 | Chosen modulus                              |
| CRT calculations           | Exact                                 | Exact                                            | Exact with phase shifts                     |
| Periodic residue transport | Yes                                   | Yes                                              | Yes                                         |
| Physical window placement  | Exact                                 | Exact                                            | Exact                                       |
| Best application           | Full signature and depth              | Prime-sieve and paired CRT                       | Moving windows and target-specific analysis |

Sources: [Track F S05 — Factorial/Primorial Lighthouse](https://drive.google.com/file/d/19RkoeJ5yNryakReWXbml3hlzstcmaUaN/view?utm_source=chatgpt.com) · [S1Math strongest equations](https://drive.google.com/file/d/1vc815qkHTjWc5AFeS7iA-re-Z77K7_-Q/view?utm_source=chatgpt.com)

## 1. Factorial Anchor

The broad divisibility reset

The factorial anchor is

\\[ A=n!=\prod\_{j=1}^{n}j. \\]

For every positive \\(d\le n\\),

\\[ d\mid n!. \\]

Therefore, for an offset \\(t\\),

\\[ \boxed{(n!+t)\bmod d=t\bmod d.} \\]

This is the fundamental factorial reset identity in the project.

### What makes it valuable

Unlike the primorial, the factorial contains repeated prime factors.

For instance,

\\[ 7!=5040=2^4\cdot3^2\cdot5\cdot7. \\]

Consequently, 7! is simultaneously a zero-phase anchor for moduli 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, and many others.

The precise exponent depth is

\\[ \boxed{v_p(n!)=\sum\_{j\ge1}\left\lfloor\frac{n}{p^j}\right\rfloor.} \\]

This provides the direct connection to the project's PrimeEX and Exact Species machinery.

### Factorial and primorial decomposition

Let

\\[ W_n=\prod\_{\substack{p\le n\\\p\text{ prime}}}p. \\]

Then

\\[ \boxed{n!=\Gamma_n W_n,} \\]

where \\(\Gamma_n\\) is an integer incorporating the remaining composite factors.

Every factorial wave can therefore be decomposed into primorial copies:

\\[ \boxed{N=j\\,n!+cW_n+r} \\]

with

\\[ 0\le c<\Gamma_n,\qquad 0\le r\<W_n. \\]

This is recorded as S1ML-EQ-152, the factorial replication and full Prefix coordinate identity.

The value of this decomposition is that it gives us the complete modular coordinate within a factorial block without discarding the smaller primorial structure.

### A second advantage: new-prime phase rotation

Suppose \\(q\\) is the next prime greater than \\(n\\).

Because \\(q\nmid n!\\), translating by \\(n!\\) changes the residue modulo \\(q\\), even though every included smaller-prime residue is preserved.

For positions

\\[ x_j=j\\,n!+u, \\]

the new prime strikes precisely when

\\[ j\equiv-u(n!)^{-1}\pmod q. \\]

Thus the factorial provides an exact separation between:

- Previously established small-prime masks, which remain fixed.
- The newly introduced prime \\(q\\), whose phase rotates.
- Absolute factorization and species labels, which must be evaluated at their actual integer positions.

This is the mechanism represented by S1ML-EQ-157, the factorial full-slot strike clock.

Research significance: The factorial anchor is particularly useful when studying how the next prime modifies an existing sieve, including prime-power activation, source ownership, and the changes in composite populations.

## 2. Primorial Anchor

The minimal prime-divisibility wheel

For the first \\(k\\) primes,

\\[ \boxed{W_k=p_k^\\#=\prod\_{i=1}^{k}p_i.} \\]

Examples:

| Prime cutoff | Primorial | Admissible single-number residues |
| ------------ | --------- | --------------------------------- |
| 3            | 6         | 2                                 |
| 5            | 30        | 8                                 |
| 7            | 210       | 48                                |
| 11           | 2,310     | 480                               |
| 13           | 30,030    | 5,760                             |

The final column is Euler's totient \\(\varphi(W_k)\\).

The defining property is

\\[ p\mid W_k \implies (W_k+t)\bmod p=t\bmod p. \\]

Because the included primes are pairwise coprime, their simultaneous divisibility pattern repeats every \\(W_k\\).

### The exact ownership population

The Track F S05 research identifies the disjoint raw-owner conservation equation:

\\[ \boxed{\varphi(W)+\sum\_{p\mid W}|F_p(W)|=W.} \\]

Here \\(F_p(W)\\) denotes the residue population assigned to prime \\(p\\) as its first divisibility owner.

This is useful because each obstructed residue is assigned to exactly one owner, avoiding duplicate counting in the owner ledger.

The raw ownership is periodic. The actual absolute integer may have different GPF, exponent profile, or species when translated to a new block.

For example,

\\[ 31\equiv91\pmod{30}, \\]

but 31 is prime while 91 is composite.

### Primorials and paired Goldbach residues

This is one of the strongest exact results in the material reviewed.

Let the even target be \\(E=2M\\). We seek candidate endpoints

\\[ x,\quad E-x. \\]

For a prime \\(p\\), neither endpoint may be divisible by \\(p\\), apart from the explicitly handled prime-self exceptions.

The forbidden residues for \\(x\\) are

\\[ x\equiv0\pmod p \\]

and

\\[ x\equiv E\pmod p. \\]

The two exclusions coincide when \\(p\mid E\\).

Thus the number of forbidden residue classes is

\\[ \nu_p(E)= \begin{cases} 1,&p\mid E,\\\ 2,&p\nmid E. \end{cases} \\]

CRT then gives the exact complete-wheel count:

\\[ \boxed{ |A_W(E)|=\prod\_{p\mid W}(p-\nu_p(E)). } \\]

This is a finite combinatorial identity, valid for every even target and every specified squarefree prime wheel.

Example: \\(E=100,\ W=30\\)

For the prime generators 2, 3, and 5, the allowed lower-endpoint residues are

### 11

### 17

### 23

### 29

So the wheel has exactly four paired-admissible residue classes out of 30. These are modular candidates; physical primality is certified separately.

### Introducing the next prime

Suppose \\(W'=qW\\), with \\(q\\) the next prime.

For a single-number coprimality mask, each old admissible residue has \\(q\\) lifts, of which \\(q-1\\) survive.

For a paired Goldbach mask, the number surviving is

\\[ q-\nu_q(E). \\]

This produces an exact stage-by-stage recurrence for the modular candidate population.

### Square-frontier importance

Let \\(q\\) be the first prime not included in the wheel.

Every integer satisfying

\\[ 1\<x\<q^2,\qquad \gcd(x,W)=1 \\]

is prime, provided the wheel contains all preceding primes.

The first possible composite survivor is \\(q^2\\).

This connects directly with the Procession of Squares and the existing square-activation lemmas.

Research significance: The primorial is the natural choice for exact prime-mask density, CRT residue populations, LPF owner decomposition, and localized Goldbach candidate counting.

Source: [Track A S05 — Primorial Prefix Waves and Physical Lifts](https://drive.google.com/file/d/1_i4LXXeYTol2WoywGgH-sml7zWe6ecgx/view?utm_source=chatgpt.com)

## 3. Arbitrary Anchor

Any known integer as the modular reference point

This is the generalization that your September research developed.

Choose any known integer \\(A\\) and positive modulus \\(B\\).

Write

\\[ \boxed{A=QB+r,\qquad 0\le r\<B.} \\]

Then at displacement \\(t\\),

\\[ \boxed{(A+t)\bmod B=(r+t)\bmod B} \\]

and

\\[ \boxed{ \left\lfloor\frac{A+t}{B}\right\rfloor =Q+\left\lfloor\frac{r+t}{B}\right\rfloor. } \\]

These are exact identities.

When \\(r=0\\), the arbitrary anchor becomes a zero-phase anchor.

When \\(r\ne0\\), the same periodic structure remains, but its initial phase has shifted.

### Worked example from our earlier anchoring discussion

Take

\\[ N=3,480,932,485. \\]

The factorial bracket gives

\\[ 12!=479,001,600 \\]

and

\\[ \boxed{ N=7(12!)+127,921,285. } \\]

The ninth primorial is

\\[ P_9^\\#=223,092,870 \\]

and produces

\\[ \boxed{ N=15P_9^\\#+134,539,435. } \\]

Both describe exactly the same integer.

Two independent modular bracket views of the same integer

Highlighted portions represent the remainders within the respective brackets. Both positions refer to N = 3,480,932,485.

At this same number, the modular phases include

\\[ N\bmod30=25,\qquad N\bmod210=205. \\]

Therefore the complete local mod-30 and mod-210 wave is known without first moving \\(N\\) to a zero.

### Why this matters for 5UP

An arbitrary anchor allows us to work at the actual Goldbach midpoint or another physical reference point.

For \\(E=2M\\), consider

\\[ L=M-R,\qquad U=M+R. \\]

For every modulus \\(p\\),

\\[ \boxed{ L\bmod p=(M-R)\bmod p } \\]

and

\\[ \boxed{ U\bmod p=(M+R)\bmod p. } \\]

The two forbidden radius phases are \\(R\equiv\pm M\pmod p\\).

They can be calculated directly from the chosen midpoint. No factorial boundary or primorial multiple has to be present.

The arbitrary-anchor framework also permits an affine stride \\(d\\). Its phase period modulo \\(p\\) is

\\[ \frac{p}{\gcd(d,p)}, \\]

with the appropriate compatibility condition for whether a divisibility phase can occur.

Research significance: Arbitrary anchoring is the most flexible choice for sliding windows, MUR reflections, phase-sensitive counts, and the physical placement of first-owner obstructions.

Source: [Arbitrary-Anchor / Bracket Lean Path](https://drive.google.com/file/d/1rdJL1ofMmV1Weuhw4Rixisyp9mCRt-wY/view?utm_source=chatgpt.com)

## 4. The deeper relationship: anchors form a hierarchy

The September 25 Nested Anchor–Counter–Exponent Phase System establishes that factorial and primorial anchors can act as hierarchical counters.

Suppose

\\[ B'=kB \\]

and

\\[ N=qB+r,\quad 0\le r\<B. \\]

Writing \\(q=kQ+s\\) gives

\\[ \boxed{N=QB'+(sB+r).} \\]

Thus a lower-level quotient and remainder determine the higher-level coordinate exactly.

For primorials, \\(k\\) is the next prime; for consecutive factorials, \\(k=n+1\\).

This gives a convenient approach to large numbers: retain a relatively small working modulus, track its quotient counter, and recover higher modular phases as needed.

The same source explores the generative exponent form

\\[ X=CB^e+D. \\]

If \\(p\mid B\\), its residue modulo \\(p\\) is fixed by \\(D\\) for \\(e\ge1\\). If \\(p\nmid B\\), the exponent phase follows the multiplicative order of \\(B\\) modulo \\(p\\).

This creates a bridge between anchor arithmetic and PrimeEX-style phase analysis, while keeping a generative exponent distinct from a prime valuation.

Source: [Nested Anchor–Counter–Exponent Phase System](https://drive.google.com/file/d/1vFewbVXc4KE_EbLLXdtbnY8qa8irusgp/view?utm_source=chatgpt.com)

## 5. What the later research adds

The named folders contain several important refinements to the original anchor idea.

| Research stream                                           | Relevant finding                                                                                                 | Implication                                                 |
| --------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------- |
| S1Math-Living-Ledger / S1MathReview                       | Canonical equations F03/F04 separate anchor identities from exact physical wave placement                        | Use one consistent mathematical interface                   |
| MathReview / MathReviewQuestions                          | Complete-period counts, clipped terminal phases and prime-self rescue must remain distinct                       | Keep exact physical correction terms                        |
| TrackA-U14-Research                                       | Full modular signatures and primorial Prefix Cosets transport into first-owner physical rows                     | Connect anchors to native Track A populations               |
| TrackF-Research / TrackF_Recon                            | Exact complete-block paired CRT populations and all-start partial-window bounds                                  | Reuse established finite counting theorems                  |
| TrackBC_Recon                                             | Factorial-anchor and arbitrary-anchor reflected phases, nested power rays and complete predecessor-owner screens | Preserve absolute LPF ownership                             |
| GBResearch / GoldbachSpeciesResearch                      | Complementary residue reciprocity and Exact Species conditioning                                                 | Calculate phases by actual midpoint species                 |
| ExactGapSaturationTesting                                 | Complete mod-210 midpoint classes and matched parity pairs                                                       | Test anchor-phase effects without discarding factor support |
| CatalanResearch / CatalanConstant / Catalan-Exact-Testing | Signed-character phases and weighted sums may have larger periods than their prime wheel                         | Distinguish modular, signed and weighted structures         |
| ChatGPT_Research_Results                                  | Prime-power phase atlas retains observer depth and physical radius occupancy separately                          | Supports exponent-aware anchors                             |

A particularly useful Catalan result is that a primorial wheel \\(W\equiv2\pmod4\\) reverses the mod-4 character sign when shifted by \\(W\\). Its unweighted signed mask can therefore require period \\(2W\\). Factorial shifts \\(n!\\) for \\(n\ge4\\) preserve that character because \\(4\mid n!\\).

This is a concrete example of why the primorial is the period of a selected divisibility mask, not automatically the period of every derived function.

The Catalan records also distinguish finite periodic masks from nonperiodic inverse-square weights and quotient-fiber periods such as least-common-multiple periods involving \\(n(n+1)\\).

Relevant source: [Catalan Primorial and Factorial Shift Handoff](https://drive.google.com/file/d/1BdzbgdnRZVBr5Zm5dOMwY7T4Km8kOJVI/view?utm_source=chatgpt.com)

## 6. How I would use the three anchors together

The research points toward a shared anchor engine rather than three separate counting theories.

Arbitrary physical anchor \\(A\\)

Actual integer, midpoint, target and window location

Factorial layer

Zero support, quotient/carry and prime-power depth

Primorial layer

CRT wheel, allowed residues and owner populations

5UP / MUR physical comparison

Mirrored endpoints, exact clipping, species, first-owner corrections and mass summation

Goldbach / Anti-Shield certificate

Physical prime-pair survivor count or independently established capacity bound

The crucial principle is that changing anchors changes the coordinate system and phase origin, not the underlying physical integer population.

This means exact counts should agree after correctly transporting the interval boundaries and retaining the same prime-generator set, proper-divisibility rules, first-owner assignments, and prime-self exceptions.

The resulting framework could support a universal Lean interface while keeping the native 5UP functions and PrimeEX associations intact.

## 7. A separate anchor from Track A: consecutive-prime anchors

There is a fourth usage of the term anchor worth distinguishing.

The October 23 Track A research studies consecutive odd primes \\(p\<q\\) and uses the prime diagonal \\(p+p=2p\\) as the starting witness for an entire interval of even targets.

Writing \\(M=p+t\\), \\(0\le t\<q-p\\), the method investigates whether witnesses carried from the prime sources at or below \\(p\\) cover every interior target before \\(2q\\).

This is a coverage anchor, rather than a modular zero-phase anchor.

The paper derives exact carrier and modular detector identities, but the independent mathematical target is positivity throughout every prime-to-prime interval. It is an interesting alternative use of the established modular machinery.

Source: [Track A Prime-Anchor Continuance](https://docs.google.com/document/d/11yHs2PTH1x1uIgh-VUJodZeVy9qsoOockZPxVWSe9qA/edit?utm_source=chatgpt.com)

## 8. Mathematical status and conclusion

The reviewed sources establish the following separation:

| Result                                                    | Status in reviewed research                             |
| --------------------------------------------------------- | ------------------------------------------------------- |
| Factorial zero-phase divisibility                         | Exact universal arithmetic                              |
| Primorial CRT periodicity and complete-wheel counts       | Exact universal arithmetic                              |
| Arbitrary-anchor quotient, remainder and phase transport  | Exact universal arithmetic                              |
| Hierarchical factorial/primorial counters                 | Exact universal arithmetic                              |
| Reflected paired-residue phases                           | Exact universal arithmetic                              |
| Exact finite clipped-wave and owner accounting            | Established identities with stated source/kernel scopes |
| Modular candidate density as actual prime-pair density    | Requires physical primality and ownership conditions    |
| Uniform positive Goldbach survivor count for every target | The quantitative closure target                         |

The strongest practical finding is this:

We can anchor anywhere, calculate the modular state exactly, recover the appropriate factorial and primorial layers, and transport the resulting population into the native 5UP/MUR geometry.

Factorials are most useful when zero-support depth and large structured resets matter. Primorials are most useful when a compact exact period for the prime masks matters. Arbitrary anchors are most useful when the actual physical position, rather than an artificial reset point, should drive the calculation.


### Review scope

I located and inspected representative mathematical handoffs, ledgers, source indexes, and research findings across the named folders, including both `MathReview` directories. These are large repositories, so this was a focused anchor review rather than an exhaustive file-by-file audit of every archive and repeated acceptance artifact. I could not verify a distinct folder with the exact name `GeminiMathReview`; the related search results were not a confirmed substitute.

No research originals or kernel files were modified.

------------------------------------------------------------


# 5UP Research: How the Factorial/Primorial Lighthouse Splits the Number Line

The research supports both parts of your idea, with an important distinction between raw prime multiples, GPF-owned semiprimes, and new LPF-owned obstructions.

The Prefix does account for more than 50% of the positions eliminated by the initial sieve when the incorporated primes include 2 and 3. The later Wave Segments carry predictable patterns governed by the next-prime rule, modular phase clocks, and prime-square activation.

Your proposed Wave 1 → Wave 3 and Wave 2 → Wave 5 relationships are also mathematically real for primes in the upper halves of those segments, under multiplication by 2. The research tells us exactly how to extend that observation.

I traced this through the original September 30 Lighthouse discussion, the October 1 Future Layer checkpoint, the October 2 PrefixSet and Wave geometry work, the October 6 consolidated references, the Wave Segment Generator, and the October 23 Track F reconciliation.

## 1. The original number-line division

The canonical Lighthouse construction chooses

\\[ A=n!,\qquad W=\prod\_{\substack{p\le n\\\p\text{ prime}}}p. \\]

The factorial is the full lower-modulus zero-phase Lighthouse. The primorial is its prime-zero spine.

The natural physical decomposition is

\\[ \boxed{N=jA+u,\quad 0\le u\<A.} \\]

For the first interval, \\(j=0\\); successive values of \\(j\\) produce the Wave Segments.

Number line divided at factorial anchors

The Prefix is \\([0,A)\\). Wave \\(j\\) is \\([jA,(j+1)A)\\), for \\(j\ge1\\). Each segment has the same structural lower-prime mask, but different higher-prime phases.

Since \\(W\mid A\\),

\\[ \boxed{\gcd(jA+u,W)=\gcd(u,W).} \\]

Therefore the Prefix's admissible residue tracks are transmitted unchanged into every later Wave Segment.

In the project's terminology, this is the fixed PrefixFilter skeleton. Higher primes produce the moving Flicker field, while the actual prime and composite bitmap changes from segment to segment.

The complete factorial segment can itself be split into \\(\Gamma=A/W\\) primorial copies:

\\[ u=cW+r,\qquad 0\le c<\Gamma,\quad 0\le r\<W. \\]

This is the basis of the native Wave/Prefix decomposition and S1ML-EQ-152.

Sources: [Lighthouses, Rays, and Shears](https://drive.google.com/file/d/1Jq14_bgMliNUrOajeikzgcTOB1hOtCUN/view?utm_source=chatgpt.com) and [Prefix Set, Wave Segments, and Flicker](https://drive.google.com/file/d/1LQQuj8c1KHqmfz91UgV5OFPcLiFCGXGj/view?utm_source=chatgpt.com).

## 2. The Prefix and the greater-than-50% observation

This depends on what we count.

If we count integer positions eliminated by the incorporated primes, then your observation has a particularly simple exact explanation.

Every factorial \\(n!\\) with \\(n\ge3\\) is divisible by 6. In every aligned factorial segment, the primes 2 and 3 alone exclude

\\[ \frac12+\frac13-\frac16=\frac23 \\]

of all integer positions.

That is exactly 66⅔% of the complete integer slots, before any other prime is applied.

Additional included primes eliminate more.

For the example \\(A=5!=120\\), \\(W=30\\):

Total slots

# 120

Prefix-obstructed

# 88

Prefix-safe

# 32

73.33% excluded by 2, 3, 5

26.67% remain

In Wave 1, \\([120,240)\\), independent integer enumeration gives:

\\[ 120=88+10+22. \\]

That means 88 positions are eliminated by the Prefix primes, 10 additional positions are composites with larger LPFs, and 22 are prime.

Thus the Prefix accounts for

\\[ \frac{88}{98}\approx89.80\\% \\]

of all composite positions in this particular Wave Segment.

However, if you meant the number of distinct obstructing primes, rather than the positions they obstruct, a universal majority rule is different. For \\(6!=720\\), the first Wave extends to 1440. There are 12 primes at most \\(\lfloor\sqrt{1439}\rfloor=37\\), but only 3 (2, 3, 5) are in the factorial's prime cutoff.

So the supported majority principle is one about excluded positions and obstruction mass, not a universal majority of distinct prime generators.

Also, for odd-only MUR and paired Goldbach frames, the denominator changes because parity is already built into the carrier. Their majority statements must be calculated on that physical carrier rather than on all integers.

## 3. The next-prime \\(P(n+1)\\) rule

This is the precise periodic decay mechanism developed in the Wave Segment Generator.

Let \\(q=P(n+1)\\) be the first prime beyond the included cutoff, with \\(A=n!\\).

For a Prefix-safe position \\(u\\),

\\[ N_j(u)=jA+u. \\]

Since \\(q\nmid A\\), \\(A\\) has an inverse modulo \\(q\\). Therefore

\\[ \boxed{ q\mid N_j(u) \iff j\equiv-uA^{-1}\pmod q. } \\]

This gives every Prefix-safe track exactly one \\(q\\)-strike in a complete cycle of \\(q\\) Wave Segments.

It follows that

\\[ \boxed{B_q(N\_{j+q}(u))=B_q(N_j(u)),} \\]

where \\(B_q\\) is the raw divisibility pulse.

For the one-number mask, one out of every \\(q\\) replicated copies is struck. Thus the new-stage relative loss is

\\[ \boxed{\frac1q.} \\]

For paired Goldbach/MUR screening, the relative complete-cycle loss is

\\[ \boxed{\frac{\nu_q(E)}q}, \\]

where \\(\nu_q(E)=1\\) if \\(q\mid E\\) and \\(2\\) otherwise.

These are exact complete-period refinement factors.

| New prime \\(q\\) | Single-number loss | Paired loss if \\(q\nmid E\\) |
| ----------------- | ------------------ | ----------------------------- |
| 7                 | 14.29%             | 28.57%                        |
| 11                | 9.09%              | 18.18%                        |
| 13                | 7.69%              | 15.38%                        |
| 17                | 5.88%              | 11.76%                        |
| 19                | 5.26%              | 10.53%                        |

This gives a rigorous sense in which the incremental relative effect of each new prime stage decreases. It is not a claim that the total number of primes or composites within consecutive physical waves decreases monotonically.

The Track F S05 paper also provides exact upper and lower remainder bounds for incomplete \\(q\\)-cycles, preserving their starting phase.

Source: [Wave Segment Generator Mathematical Handoff](https://drive.google.com/file/d/11LytIvIcaZiKd8O5txnPUWL5of9F0zCP/view?utm_source=chatgpt.com).

## 4. Testing your Wave 1 → 3 and Wave 2 → 5 pattern

This is where the multiplication geometry becomes interesting.

Suppose a prime \\(p\\) is physically located in Wave Segment \\(j\\), so

\\[ p=jA+u,\qquad 0\le u\<A. \\]

Its first doubled multiple is

\\[ 2p=2jA+2u. \\]

Therefore its destination segment is

\\[ \boxed{ \operatorname{wave}(2p) =2j+\left\lfloor\frac{2u}{A}\right\rfloor. } \\]

This splits each source segment into two halves.

| Source position    | Doubled multiple lands in |
| ------------------ | ------------------------- |
| Wave 1, lower half | Wave 2                    |
| Wave 1, upper half | Wave 3                    |
| Wave 2, lower half | Wave 4                    |
| Wave 2, upper half | Wave 5                    |

So the 1→3 and 2→5 paths you suggested are exactly the upper-half doubling paths.

For \\(A=120\\), the wave-boundary examples are:

\\[ 181\in[120,240),\qquad 2(181)=362\in[360,480), \\]

and

\\[ 307\in[240,360),\qquad 2(307)=614\in[600,720). \\]

Both 181 and 307 are prime.

This is an exact arithmetic mapping, and it generalizes to any positive multiplier \\(m\\):

\\[ \boxed{ \operatorname{wave}(mp) =mj+\left\lfloor\frac{mu}{A}\right\rfloor. } \\]

It generates multiple destination lanes depending on where the source prime lies within its wave.

### An essential ownership distinction

These doubling paths are already recognized by the project's GPF semiprime-owner research:

\\[ 2p \\]

is the first semiprime in the GPF-owned family of \\(p\\).

But it is not a new LPF obstruction, because

\\[ \operatorname{LPF}(2p)=2. \\]

Since the Prefix already contains the prime 2, the doubled position was already excluded from the Prefix-safe candidate set.

The first composite uniquely owned by \\(p\\) under LPF is instead

\\[ \boxed{p^2.} \\]

For the previous examples, \\(181^2=32761\\) lies in Wave 273, and \\(307^2=94249\\) lies in Wave 785.

The October 1 Future Layer research explicitly makes this separation: GPF semiprime ownership begins at \\(2p\\), while new LPF ownership begins at \\(p^2\\).

Source: [Lighthouse Wave Segment and Future Layer](https://drive.google.com/file/d/1JdHmp1nolhVKpf-Kp86YdPwurne2p40-/view?utm_source=chatgpt.com).

## 5. What actually changes across successive waves

For \\(A=120\\) and \\(W=30\\), I independently enumerated the first seven positive waves.

Each wave contains 120 integers, of which the original PrefixFilter admits 32.

| Wave | Actual primes | Additional composite Prefix-safe positions | Raw strikes by 7 |
| ---- | ------------- | ------------------------------------------ | ---------------- |
| 1    | 22            | 10                                         | 4                |
| 2    | 20            | 12                                         | 5                |
| 3    | 20            | 12                                         | 4                |
| 4    | 17            | 15                                         | 5                |
| 5    | 19            | 13                                         | 4                |
| 6    | 18            | 14                                         | 5                |
| 7    | 16            | 16                                         | 5                |

Prime occupancy and the next-prime strike clock

Counts per 120-integer wave; the q=7 series counts raw strikes within the 32 Prefix-safe slots.

Actual primes7-strikes

061218241234567

The next-prime strike pattern is periodic but not monotonically decreasing. The prime occupancy is also nonmonotonic.

There is a small historical audit issue worth recording: one archived `PrefixWaveAndSegmentGenerator_old` source comment and theorem reports 21 primes and 11 rejected slots for Wave 1. Direct exact enumeration gives 22 primes and 10 rejected slots. That older example should be reconciled before its count is reused as a certified fixture.

## 6. Three different clocks operate simultaneously

This is the most useful unified interpretation of the evidence.

| Mechanism                    | Clock or destination       | What it represents                                         |
| ---------------------------- | -------------------------- | ---------------------------------------------------------- |
| Multiplicative Wave geometry | \\(\lfloor mp/A\rfloor\\)  | Raw multiples and GPF semiprime placements across segments |
| Next-prime modular phase     | \\(j\bmod q\\)             | Periodic raw strikes on existing Prefix tracks             |
| LPF square activation        | \\(\lfloor p^2/A\rfloor\\) | First unique composite-owner activation for prime \\(p\\)  |

These operate together, but describe different aspects of the number line.

There are also two distinct meanings of a "new prime": the next prime \\(q\\) beyond the sieve cutoff, which may already occur in the Prefix interval, and a prime \\(p\\) physically born in a later Wave Segment. For \\(A=120\\), \\(q=7\\) has its square 49 inside the Prefix, so its LPF obstruction is already active in Wave 1. A prime such as 181, physically born in Wave 1, activates its unique LPF obstruction much later.

## 7. The observed Wave decay and Flicker research

The October 6 consolidated Flicker reference includes a larger \\(N=11\\) finite experiment. That study found:

- Newly realized frontier loss fell from 93,026 in Segment 1 to 951 in Segment 100.
- The frontier fraction fell from approximately 1.534% to 0.0147% of the relevant obstructed population.
- Between Segments 1 and 2, owner states changed at more than 7.7 million coordinates, yet the net obstruction-count change was only 63,394.

The lesson is that large internal ownership turnover can coexist with small net population changes.

The research therefore distinguishes a static Prefix candidate population \\(Q_A\\), a changing owner obstruction mass \\(D_j\\), and the actual survivor population \\(M_j\\):

\\[ \boxed{M_j=Q_A-D_j.} \\]

With a fixed carrier, the exact transfer is

\\[ \boxed{ M\_{j+h}=M_j-I\_{j,h}+J\_{j,h}, } \\]

where \\(I\\) counts newly obstructed positions and \\(J\\) counts positions returning to survival.

This is the right framework for examining decay, because raw strike incidence alone can double-count positions already owned by smaller primes.

The same reference documents same-owner return tests. A raw \\(q\\)-phase returns after a Wave shift \\(h\\) when \\(q\mid h\\). For the \\(N=11\\) source configuration, the prime 13 has a particularly clean first-owner return because it is the smallest external owner and cannot be displaced by a smaller external owner on the Prefix-safe track.

That gives a practical way to distinguish periodic Flicker from actual LPF-owner recurrence.

## 8. Consequences for the Goldbach Anti-Shield

The Lighthouse/Prefix framework gives a strong decomposition of the problem.

With \\(E=2M\\) and

\\[ L=M-R,\qquad U=M+R, \\]

the Prefix prime wheel determines which radius classes are structurally admissible.

The higher-prime Future Layer must then explain which candidates are genuinely composite, with prime-self and physical clipping handled exactly.

For a given prime stage \\(q\\), the two mirrored exclusion phases are

\\[ R\equiv M\pmod q,\qquad R\equiv-M\pmod q. \\]

They coincide if \\(q\mid E\\). Consequently, the exact complete-wheel paired survivor count is

\\[ \boxed{ |A_W(E)|=\prod\_{p\mid W}(p-\nu_p(E)). } \\]

This is the direct connection between the Lighthouse split and the MUR Goldbach carrier.

The remaining quantitative question is whether the physical first-owner obstructions can saturate the admitted candidates. The established modular rules tell us where those obstructions can occur; the Track A/BC/F capacity methods are intended to bound how many distinct candidates they can remove.

### The research conclusion

Your proposal contains three closely related insights, and the records support them at different levels:

First, the Prefix can eliminate a majority of the full integer positions before the external-prime sieve begins. This is exact and particularly strong for factorial/primorial wheels containing 2 and 3.

Second, the next-prime \\(P(n+1)\\) rule imposes an exact periodic strike clock, with relative complete-cycle impact \\(1/q\\) for one-number sieves and \\(\nu_q(E)/q\\) for paired sieves.

Third, the 1→3 and 2→5 geometry is a valid raw-multiple/GPF relationship. The new LPF-owner contribution from those primes starts at their squares, and its delay is a much stronger structural feature.

The most promising combined object to analyze next is therefore a Wave-indexed first-owner transition matrix that retains the source segment, multiplicative destination, next-prime phase, square-activation segment, existing Prefix obstruction, and exact owner changes.

That would let us test whether the observed decay and delayed activation can yield a deterministic upper bound on the total new physical obstruction mass—using the native 5UP geometry rather than replacing it with a generic density estimate.

No research originals or kernel files were changed.
-------------------------
# 5UP–MUR Research: Second Review of the Lighthouse, Prefix, and Wave Architecture

I completed a second, more targeted review of the research collections, including both folders named MathReview and additional nested CatalanResearch material.

The most important finding is that the research already contains several complementary mathematical descriptions of the same phenomenon:

1. The Factorial/Primorial Lighthouse creates a fixed lower-prime obstruction structure.
2. The next-prime rule creates periodic strikes across successive Wave Segments.
3. Prime-square activation determines when a new prime becomes a distinct LPF obstruction.
4. Signed Flicker and first-owner transition equations measure how obstruction populations change between segments.

The second review uncovered several references that materially strengthen this combined interpretation, especially the six-wave next-prime supercycle, the native first-owner transition matrix, and the square-activation transport laws.

## 1. Research coverage

Folder-level inventories were checked, followed by targeted examination of relevant mathematical documents and reconciliation reports. This was not a line-by-line audit of every source file or ZIP archive.

| Research collection       | Findings relevant to the Lighthouse                                                                              |
| ------------------------- | ---------------------------------------------------------------------------------------------------------------- |
| MathReviewQuestions       | Phase-charge bounds, frozen primorial phases, first-owner veto corrections, signed Wave cancellation             |
| S1Math-Living-Ledger      | Canonical anchor equations, next-prime phase clocks, exact physical Wave transport, signed owner transitions     |
| MathReview (both folders) | Physical prime-residue caps, CRT certificates, overlap credits, carrier registries                               |
| S1MathReview              | Reconciliation of 118 research reports; exact formulas versus independent universal quantitative bounds          |
| CatalanResearch           | Six-wave periodicity, primorial owner phases, quotient-wave transfers, signed character cancellation             |
| CatalanConstant           | Physical Wave 30/210/2310 experiments, phase-conditioned source placement, signed mass accounting                |
| GBResearch                | Goldbach complementary residue reciprocity and the distinction between modular phases and prime-pair populations |
| GeminiMathReview          | Exact folder name remains unlocated in the accessible Drive folder index                                         |
| TrackA-U14-Research       | Temporal CRT clock, owner-switch matrix, Prefix-forced owner stars and square onset                              |
| TrackF_Recon              | Cross-track equation lineage, signed Wave and physical owner reconciliation                                      |
| TrackF-Research           | Factorial/Primorial Lighthouse S05, clipped phases S09, signed Flicker reserve S14                               |
| TrackBC_Recon             | ExactGap anchor placement, native LPF first ownership, prime-power offsets and reflected transport               |
| GoldbachSpeciesResearch   | Comparison of three different Wave/phase movements and their respective carriers                                 |
| ChatGPT_Research_Results  | Prime-power observer phase atlas and exponent-dependent returns                                                  |
| ExactGapSaturationTesting | Mod-6 and mod-210 physical carrier occupancy and fractional-window tests                                         |
| Catalan-Exact-Testing     | Signed two-block Wave geometry and first-owner-weighted inclusion–exclusion                                      |

The original files were left unchanged.

## 2. New finding: the six-wave supercycle

New reference recovered

The nested CatalanRefocus material contains an October 20 report titled CR-RAT-10 — Prime-3 Coefficient / P(n+1) Six-Wave Audit Handoff.

It studies a primorial \\(W=P_n^\\#\\), a new prime \\(q=P(n+1)\\), and a Prefix position \\(t\\).

Consider the physical progression

\\[ x_j=jW+t. \\]

The next-prime strike condition is

\\[ q\mid x_j \iff j\equiv-tW^{-1}\pmod q. \\]

The research then combines this with a second clock arising from modulo-4 character and modulo-9 exponent behavior.

For waves separated by three primorial periods,

\\[ y=x+3W, \\]

the report derives

\\[ x\equiv y\pmod9, \qquad \chi_4(y)=-\chi_4(x). \\]

Consequently, the combined modular state returns after

\\[ \boxed{\operatorname{lcm}(6,q)=6q} \\]

Wave Segments for the specified prime stages.

Six-wave pairing in the CatalanRefocus construction

Waves \\(6b+r\\) pair with \\(6b+r+3\\), for \\(r=0,1,2\\). These are primorial-period wave indices, rather than necessarily whole-factorial segment indices.

This is an important addition to the earlier discussion because it establishes another predictable relationship between nonadjacent waves.

The report distinguishes its \\(6q\\) raw modular supercycle from an actual prime-bitmap return.

It also explicitly connects the primorial construction to the full factorial-slot clock \\(jA+u\\), retaining the distinct roles of \\(W\\) and \\(A=n!\\).

Source: [CR-RAT-10 Six-Wave Audit Handoff](https://drive.google.com/file/d/1UVw4fuBykBsB86A0SwgbQigKLA_R9jE1/view?utm_source=chatgpt.com)

## 3. New finding: the research already defines a first-owner transition matrix

The TrackA-U14 research contains POST-S10-09 — Temporal CRT Transition Matrix.

This is especially relevant to your suggested Wave 1→3 and Wave 2→5 interactions.

For a fixed prime-source carrier, the study partitions the source population by its old and new state:

\\[ T\_{\alpha,\beta} = \\{a:\operatorname{state}\_t(a)=\alpha,\ \operatorname{state}\_{t+1}(a)=\beta\\}. \\]

Here a state can be \\(P\\) for prime or a specific least-prime owner.

For a transition between adjacent even targets, the exact populations satisfy

\\[ \boxed{c\_{\mathrm{next}}+L=c\_{\mathrm{old}}+G,} \\]

where \\(L\\) counts witness losses and \\(G\\) counts replacement gains.

The research further establishes that a fixed odd prime cannot divide both odd complements separated by 2. Consequently, the same odd first-owner cannot persist at that same source position across an adjacent target step.

This does not mean that the same owner cannot return across later Wave Segments. It means that the relevant return clock depends on the transformation being applied.

The study gives concrete examples:

| Even-target transition | Witnesses before | Witnesses after | Losses | Gains |
| ---------------------- | ---------------- | --------------- | ------ | ----- |
| 28 → 30                | 2                | 3               | 1      | 2     |
| 68 → 70                | 2                | 5               | 2      | 5     |
| 2012 → 2014            | 27               | 35              | 27     | 35    |

In the final example, none of the old carried witnesses survived, yet 35 replacement witnesses appeared.

This is relevant to the wave-decay hypothesis: a stable or increasing survivor population can conceal substantial internal turnover.

Sources: [Track A Temporal CRT Transition Matrix](https://docs.google.com/document/d/1KQmbGUN3Ju2HUTsFRzHjdoYJUWBHId313FfPAMYEhCE/edit?utm_source=chatgpt.com) and [S1 R01-02 Signed Transport Reconciliation](https://drive.google.com/file/d/1eFyrJ7GP1FHLhxo-OMAkxo86M4Sttp-V/view?utm_source=chatgpt.com).

## 4. Stronger distinction: the Prefix majority and later-wave decay

After checking the additional evidence, the majority claim can be formulated more precisely.

For the primorial sieve \\(W\\), the proportion of integer slots eliminated by its prime support is

\\[ 1-\frac{\varphi(W)}W. \\]

Wheel 30

## 73.33%

positions excluded

Wheel 210

## 77.14%

positions excluded

Wheel 2310

## 79.22%

positions excluded

Thus, on the complete unfiltered integer carrier, the Prefix's incorporated primes remove a clear majority of positions.

The S1, Track BC, and MathReview materials additionally support an exact first-owner partition, which prevents later primes from receiving duplicate credit for positions that smaller primes have already obstructed.

However, the number of distinct obstructing primes and the number of positions obstructed by those primes are different quantities. The reviewed references establish the latter majority for the full integer wheel; they do not establish a universal greater-than-50% share of distinct prime generators or a majority on every conditioned Goldbach carrier.

For later waves, three different effects should be kept separate:

| Effect                   | Governing rule                       | Interpretation                                              |
| ------------------------ | ------------------------------------ | ----------------------------------------------------------- |
| Raw next-prime loss      | \\(1/q\\) per complete \\(q\\)-cycle | Decreasing incremental relative sieve loss as \\(q\\) grows |
| Wave transfer            | \\(q\mid jA+u\\)                     | Repeating modular strike positions                          |
| Actual new LPF ownership | \\(q^2\le jA+u\\)                    | Proper square activation, excluding prior smaller owners    |

The October 24 S1 reconciliation is particularly explicit about this. Its R01-02-M13 distinguishes divisibility persistence, proper-prime exceptions, and the precise instant a square threshold is crossed.

This is a stronger foundation for measuring wave decay than using raw composite multiples alone.

## 5. Additional connection: signed Wave cancellation

MathReviewQuestions and the Catalan research contain an independent line of investigation using alternating signs.

For an even primorial \\(W\\), we have

\\[ W\equiv2\pmod4. \\]

For odd \\(x\\), therefore,

\\[ \boxed{\chi_4(x+W)=-\chi_4(x).} \\]

The structural PrefixMask repeats after \\(W\\), whereas the signed character repeats after \\(2W\\).

The relevant documents then combine this alternation with decreasing inverse-square weights and exact first-owner exclusions.

This yields potentially much smaller signed contributions than summing the absolute weights of all raw strikes.

The distinction matters:

- Structural sieve decay counts admissible positions.
- First-owner decay counts newly obstructed positions after overlap removal.
- Signed Catalan decay counts algebraic contributions with both signs.

The signed cancellation estimates are exact under their stated domains, but they cannot be substituted for a positive integer obstruction count without an appropriate bridge.

Sources: [MathReviewQuestions G2.1](https://drive.google.com/file/d/1RQ42yH_DVC_cpYR2h4wi5p4eJBI_DBVh/view?utm_source=chatgpt.com), [CatalanResearch T16](https://drive.google.com/file/d/150HZZM5QcU8rhD-2O-CAr0HXeEXyHnmD/view?utm_source=chatgpt.com), and [Catalan Exact CF07 Contract](https://drive.google.com/file/d/1TInWA5ynhOFnvDhGmK5U0ZzoRPDScyPs/view?utm_source=chatgpt.com).

## 6. Another useful correction: not every Wave uses the same period

CatalanResearch T20 distinguishes the period of the primorial root-support mask from the period of quotient-floor contributions.

For the finite quotient-root set \\(\mathcal A\\), a valid period for the floor discrepancy is

\\[ \boxed{D\_{\mathcal A}=\operatorname{lcm}\_{n\in\mathcal A}n(n+1).} \\]

This can be much larger than the associated primorial.

The source gives a concrete example with root support \\(\\{21,105\\}\\):

\\[ P=105,\qquad D\_{\mathcal A}=122430. \\]

That matters because the project uses several related but different periodic structures:

- Divisibility and CRT residue periods.
- Full factorial resets.
- Quotient/floor periods.
- Signed character periods.
- Physical first-owner and Exact Species transitions.

A shared lower-prime anchor does not automatically give all of them the same period.

Source: [CatalanResearch T20 — Finite Primorial Quotient Phase](https://drive.google.com/file/d/1z9eR7k_CvkHHTGXgO-ci6kjj5GF_GtIE/view?utm_source=chatgpt.com).

## 7. Verification discrepancy found in an archived example

The second review also reinforces a specific numerical discrepancy in an older Wave Segment Generator source.

For

\\[ A=5!=120,\quad W=30,\quad X=1, \\]

the PrefixFilter admits 32 integers in \\([120,240)\\).

Independent exact enumeration gives:

\\[ \boxed{22\text{ primes}+10\text{ composite survivors}=32.} \\]

An archived `PrefixWaveAndSegmentGenerator_old.txt` source states 21 primes and 11 rejected slots for the corresponding example.

That old fixture should be reconciled with the current source and installed kernel before being treated as accepted regression evidence. This does not by itself identify an error in the current kernel; the discrepancy was found in the archived source text.

## 8. Best references to carry forward

These are the highest-value sources I would use for the next mathematical development step.

| Priority | Research document                                                                                                                          | Why it matters                                                          |
| -------- | ------------------------------------------------------------------------------------------------------------------------------------------ | ----------------------------------------------------------------------- |
| 1        | [S1 Strongest Equations v2](https://drive.google.com/file/d/1vc815qkHTjWc5AFeS7iA-re-Z77K7_-Q/view?utm_source=chatgpt.com)                 | Canonical Anchor, Prefix and Wave identities                            |
| 2        | [Track F S05 Lighthouse Analysis](https://drive.google.com/file/d/19RkoeJ5yNryakReWXbml3hlzstcmaUaN/view?utm_source=chatgpt.com)           | Physical clipping, paired CRT and first-owner conservation              |
| 3        | [CR-RAT-10 Six-Wave Audit](https://drive.google.com/file/d/1UVw4fuBykBsB86A0SwgbQigKLA_R9jE1/view?utm_source=chatgpt.com)                  | New \\(6q\\) modular supercycle                                         |
| 4        | [Track A Temporal CRT Matrix](https://docs.google.com/document/d/1KQmbGUN3Ju2HUTsFRzHjdoYJUWBHId313FfPAMYEhCE/edit?utm_source=chatgpt.com) | Exact first-owner transition and population gains/losses                |
| 5        | [S1 Signed Transport R01-02](https://drive.google.com/file/d/1eFyrJ7GP1FHLhxo-OMAkxo86M4Sttp-V/view?utm_source=chatgpt.com)                | Square activation, clipped orbits, signed species transport             |
| 6        | [Track BC Anchor/Owner Placement](https://drive.google.com/file/d/1bwCmICoWxFZCuBrGOxoJPfk7bKcpg9e3/view?utm_source=chatgpt.com)           | Native exact first ownership and factorial power-ray conditions         |
| 7        | [GoldbachSpecies Phase Reconciliation](https://drive.google.com/file/d/1EYqV0263wByeW_a9PBnNfqQnklbiCyF9/view?utm_source=chatgpt.com)      | Distinguishes target changes from Wave changes and within-target slides |
| 8        | [CatalanResearch T30](https://drive.google.com/file/d/1Wlz3if5OhASboChcTySVJnci4RF_qQ1a/view?utm_source=chatgpt.com)                       | Native quotient/shear/wave transport                                    |
| 9        | [PrefixSet, Wave Segments, Flicker](https://drive.google.com/file/d/1LQQuj8c1KHqmfz91UgV5OFPcLiFCGXGj/view?utm_source=chatgpt.com)         | Original physical Flicker and owner-return experiments                  |
| 10       | [S1MathReview Whole-Corpus Reconciliation](https://drive.google.com/file/d/1VbClEopDhISAgGW_cUP7CuS2jstbWJD4/view?utm_source=chatgpt.com)  | Formal dependency boundaries and quantitative closure priorities        |

## 9. Recommended mathematical consolidation

The research now suggests a fairly specific integrated object:

\\[ \boxed{ \text{Lighthouse Prefix} \longrightarrow \text{Wave Phase} \longrightarrow \text{First Owner} \longrightarrow \text{Signed Transfer} \longrightarrow \text{Survivor Margin}. } \\]

For each actual physical Wave Segment \\(j\\), retain a fixed structural carrier \\(C_j\\) and its canonical first-owner composite set \\(D_j\\). Then

\\[ S_j=|C_j|-|D_j|. \\]

Across a chosen transition \\(j\to k\\), count real physical entries and exits separately from newly obstructed and restored positions. On a fixed aligned carrier, this simplifies to

\\[ \boxed{S_k-S_j=J\_{j,k}-I\_{j,k}.} \\]

The multiplicative map \\(p\mapsto mp\\), the next-prime \\(q\\)-clock, and the square threshold then determine different coordinates and constraints on the same transition ledger.

This is the most useful new conclusion from the second review: the project already has most of the required component mathematics, distributed across several tracks. The next substantive step is not to invent another anchoring scheme, but to combine these existing native rules into one exact, phase-sensitive, first-owner transition model and determine what quantitative bound it yields on the physical Goldbach carrier.

The exact `GeminiMathReview` folder remains unverified; the other named collections were located and their relevant research branches inspected.
-------

# Signed Transfer in the 5UP–MUR Framework

Signed transfer is the mathematical mechanism your research uses to describe how a population of Goldbach witnesses, surviving Prefix positions, or first-owner obstructions changes when the underlying number-line geometry moves.

Its central principle is that every transition has two directions: positions can be lost, and other positions can be gained. A new Wave Segment can contain many new obstructions while simultaneously restoring previously obstructed positions.

The research contains three closely related uses of signed transfer:

1. ESR6 / L3–L4 physical transfer: actual Goldbach witnesses gained or lost when the even target advances.
2. Prefix–Wave / Flicker transfer: changes in structural candidates, LPF-owner obstructions, and surviving positions across Wave Segments.
3. Signed Catalan transfer: alternating positive and negative arithmetic weights along primorial progressions.

The first two involve signed changes in integer populations. The third involves genuinely positive and negative numerical weights. They can be connected, but they are not interchangeable.

## 1. The central Goldbach signed-transfer equation

The Track F S14 reconciliation identifies the following exact relation, sourced from the native physical-continuance development:

\\[ \boxed{ W(M+k)+L(M,k) = W(M)+G(M,k)+I(M,k) } \\]

Here \\(E=2M\\), \\(k\ge0\\), and:

| Symbol       | Meaning                                                            |
| ------------ | ------------------------------------------------------------------ |
| \\(W(M)\\)   | Number of distinct physical Goldbach witnesses at midpoint \\(M\\) |
| \\(L(M,k)\\) | Old witnesses lost during the advance                              |
| \\(G(M,k)\\) | Previously non-witness carried positions becoming witnesses        |
| \\(I(M,k)\\) | Witnesses entering from newly available physical positions         |

Equivalently,

\\[ \boxed{ W(M+k)-W(M)=G(M,k)+I(M,k)-L(M,k). } \\]

This is an exact finite-set conservation law, not a statistical approximation.

The right-hand side tells us why the witness population changes. Its three contributions are independently identifiable physical sets.

The key consequence is that a witness need not survive a transition for the next target to retain a positive witness population. Replacement gains and newly entering witnesses can compensate for losses.

Primary reconciliation: [Track F S14 — ESR6 Signed Continuance and Reserve](https://drive.google.com/file/d/1LGXIdRIJapAFJd_QSLHHf_uYJNdBSvRw/view?utm_source=chatgpt.com).

## 2. The physical geometry: what actually moves?

The signed-transfer law begins with the native MUR coordinates:

\\[ E=2M,\qquad L=M-R,\qquad U=M+R. \\]

Here \\(R\\) is the radius, \\(L\\) the lower endpoint, and \\(U\\) the reflected upper endpoint.

A physical Goldbach witness satisfies

\\[ L+U=2M,\qquad \operatorname{Prime}(L),\qquad \operatorname{Prime}(U). \\]

The product coordinate is

\\[ C=LU=M^2-R^2. \\]

To advance the even target by \\(2k\\), the ESR6 transport is

\\[ \boxed{M\mapsto M+k,\qquad R\mapsto R+k.} \\]

Substituting gives

\\[ \begin{aligned} L'&=(M+k)-(R+k)=L,\\\ U'&=(M+k)+(R+k)=U+2k,\\\ C'&=L(U+2k)=C+2kL. \end{aligned} \\]

ESR6 retained-source transport

The lower source remains fixed; the upper endpoint advances by \\(2k\\). The new radius increases by \\(k\\), while the product changes by \\(2kL\\).

This is an essential geometric property: the transfer does not randomly relocate both primes. It retains one source and advances the other.

Therefore a carried witness can be lost only because its advanced upper endpoint ceases to be prime, while a carried non-witness can become a witness if the advanced upper endpoint becomes prime.

### Prime-source perspective

Let \\(p=L\\) be an actual lower prime source. For each target, define

\\[ b_M(p)=2M-p. \\]

Then the prime-pair indicator is

\\[ w_M(p)=\mathbf 1\_{\operatorname{Prime}(2M-p)}. \\]

The exact one-step difference on a retained source is

\\[ \boxed{ w\_{M+1}(p)-w_M(p) = \mathbf 1\_{\operatorname{Prime}(2M+2-p)} -\mathbf 1\_{\operatorname{Prime}(2M-p)}. } \\]

Its value is \\(+1\\), \\(0\\), or \\(-1\\). Summing these signed differences over the retained sources produces the gain-minus-loss part of ESR6. The entrant term accounts for the enlarged source domain.

This is the most direct arithmetic interpretation of signed witness transfer.

## 3. Derivation from actual finite sets

The original Lean module `TrackF_ES_SignedPhysicalContinuance.lean` constructs signed transfer without a probability model.

Let \\(A\\) be an old population and \\(B\\) a new population. Transport old members by

\\[ T_k(A)=\\{R+k:R\in A\\}. \\]

The new physical carrier is partitioned into the carried region and the entrant region.

The source defines:

\\[ \begin{aligned} B_c&=B\cap\operatorname{carriedRadii}(M,k),\\\ B_e&=B\cap\operatorname{entrantRadii}(M,k),\\\ D&=T_k(A)\setminus B_c,\\\ H&=B_c\setminus T_k(A). \end{aligned} \\]

Here \\(D\\) is the loss set, \\(H\\) the gain set, and \\(B_e\\) the entrant set.

Because transport is injective,

\\[ |T_k(A)|=|A|. \\]

The carried and entrant parts of \\(B\\) are disjoint. Applying ordinary finite-set exchange gives

\\[ \boxed{|B|+|D|=|A|+|H|+|B_e|.} \\]

Four states of a retained candidate

Witness → Witness

Retained witness. No change to the count.

Witness → Blocked

A witness loss, contributing \\(+1\\) to \\(L\\).

Blocked → Witness

A replacement gain, contributing \\(+1\\) to \\(G\\).

Blocked → Blocked

No net witness change; the responsible owner may change.

The original Lean declarations include `transportedPopulation`, `populationLoss`, `populationGain`, `population_signed_balance`, `witness_signed_balance`, and `species_signed_balance`.

For a single advance \\(k=1\\), the source reconciliation derives a particularly compact entrant rule:

\\[ \boxed{I(M,1)=\mathbf1\_{\operatorname{Prime}(M+1)}.} \\]

The only possible new lower endpoint is \\(p=M+1\\), creating the diagonal pair \\(p+p\\). It contributes a witness exactly when \\(p\\) is prime.

Thus

\\[ \boxed{ W(M+1)+L(M,1) = W(M)+G(M,1)+\mathbf1\_{\operatorname{Prime}(M+1)}. } \\]

## 4. A concrete Goldbach example: 28 → 30

For \\(E=28\\), the two unordered odd prime-pair witnesses are

\\[ 28=5+23=11+17. \\]

Advancing the target to \\(E=30\\), retaining each old lower prime, gives:

| Lower source | At 28          | At 30          | Transition |
| ------------ | -------------- | -------------- | ---------- |
| 5            | 5+23, witness  | 5+25, blocked  | Loss       |
| 7            | 7+21, blocked  | 7+23, witness  | Gain       |
| 11           | 11+17, witness | 11+19, witness | Retained   |
| 13           | 13+15, blocked | 13+17, witness | Gain       |

Therefore

\\[ W(14)=2,\quad L=1,\quad G=2,\quad I=0, \\]

and the signed equation gives

\\[ \boxed{W(15)+1=2+2,\qquad W(15)=3.} \\]

Notice that a genuine witness is lost, but two others are gained.

### A more revealing example: 68 → 70

The old target has two witnesses:

\\[ 68=7+61=31+37. \\]

Neither remains a witness when the upper endpoint advances by 2:

\\[ 7+63,\qquad31+39. \\]

Yet \\(70\\) has five replacement witnesses:

\\[ 70=3+67=11+59=17+53=23+47=29+41. \\]

Here the transition is

\\[ W(34)=2,\quad L=2,\quad G=5,\quad I=0, \\]

so

\\[ W(35)=2+5-2=5. \\]

The TrackA-U14 temporal matrix reports the same phenomenon for 2012 → 2014: all 27 carried witnesses are lost, 35 replacement witnesses are gained, and the new population is 35.

Signed transfer therefore captures replacement behavior that a persistence-only argument would miss entirely.

## 5. The first-owner transition matrix

The TrackA-U14 research goes one level deeper.

Instead of recording only whether a lower source has a prime complement, it records the actual LPF-owner state of every composite complement.

Let

\\[ \operatorname{state}\_t(p)= \begin{cases} P,&b_t(p)\text{ is prime},\\\ \operatorname{LPF}(b_t(p)),&b_t(p)\text{ is composite}. \end{cases} \\]

The state \\(P\\) means prime, not a particular prime-owner label.

For each pair of states \\(\alpha,\beta\\), define

\\[ \boxed{ T\_{\alpha,\beta}(t) = \\#\\{p:\operatorname{state}\_t(p)=\alpha,\ \operatorname{state}\_{t+1}(p)=\beta\\}. } \\]

This is a complete owner transition matrix.

| Transition type            | Interpretation                                    | Witness balance |
| -------------------------- | ------------------------------------------------- | --------------- |
| \\(P\to P\\)               | Witness retained                                  | 0               |
| \\(P\to q\\)               | Prime complement becomes composite, owner \\(q\\) | −1              |
| \\(q\to P\\)               | Composite complement becomes prime                | +1              |
| \\(q\to r\\), \\(q\ne r\\) | Composite remains composite but changes owner     | 0               |

The matrix retains more information than the scalar witness balance. In particular, a composite-to-composite transition can be mathematically active even though its witness contribution is zero.

Within an interval between consecutive prime-source anchors where the lower source set is unchanged, Track A derives

\\[ \boxed{T\_{q,q}(t)=0} \\]

for an odd prime \\(q\\) under a one-step target advance. The old and new upper complements differ by 2, so the same odd prime cannot divide both.

This is a strong structural constraint on the owner matrix.

For longer advances, the raw same-prime return is possible when the change in the upper endpoint is divisible by \\(q\\).

The native matrix has exact row and column conservation, and it permits tracking all LPF/GPF and Exact Species labels as separate classifications.

Source: [Track A — Temporal CRT Transition Matrix](https://docs.google.com/document/d/1KQmbGUN3Ju2HUTsFRzHjdoYJUWBHId313FfPAMYEhCE/edit?utm_source=chatgpt.com).

## 6. Signed transfer across Lighthouse Wave Segments

Now connect this to your Factorial/Primorial Anchor.

Let

\\[ A=n!,\qquad W=n^\\#, \\]

where the primorial contains the primes up to the same cutoff \\(n\\).

A physical one-sided Wave Segment is

\\[ \mathcal W_j=[jA,(j+1)A). \\]

Its Prefix-safe offsets are

\\[ \mathcal C_A=\\{u:0\le u\<A,\ \gcd(u,W)=1\\}. \\]

The same structural offsets occur in each full Wave, because

\\[ \gcd(jA+u,W)=\gcd(u,W). \\]

Let \\(D_j\subseteq\mathcal C_A\\) be the positions that are composite in Wave \\(j\\), classified by their actual first owners. Let \\(S_j\\) be its prime-survivor count.

Then

\\[ \boxed{S_j=|\mathcal C_A|-|D_j|.} \\]

For waves \\(j\\) and \\(j+h\\), define

\\[ \begin{aligned} I\_{j,h}&=|D\_{j+h}\setminus D_j|,\\\ J\_{j,h}&=|D_j\setminus D\_{j+h}|. \end{aligned} \\]

These sets compare the same relative offsets in two waves.

Here:

- \\(I\_{j,h}\\) counts newly obstructed candidate offsets.
- \\(J\_{j,h}\\) counts candidate offsets returning from composite to prime.

Consequently,

\\[ |D\_{j+h}|-|D_j|=I\_{j,h}-J\_{j,h}, \\]

and

\\[ \boxed{ S\_{j+h}=S_j-I\_{j,h}+J\_{j,h}. } \\]

This is the exact one-sided Wave signed-transfer law.

For a more general paired or physically clipped carrier, the source also requires structural candidate changes:

\\[ \boxed{ S'=S+\Delta C-I+J. } \\]

Here \\(\Delta C\\) is the signed change in the admitted candidate population, with entries and exits counted under the correct physical alignment. In that more general setting, the obstruction changes must use the corresponding complete, correctly aligned candidate domains.

### Why this matters for the Prefix majority

The Prefix excludes all positions hit by its incorporated primes. Those exclusions repeat at their respective modular periods.

A later higher-prime hit only matters to new obstruction mass if the coordinate was not already obstructed by a smaller prime.

And when a previously obstructed coordinate becomes prime in a later wave, the signed equation credits that recovery.

This prevents the common overcounting problem of accumulating raw prime strikes without subtracting overlap and recovered capacity.

Source: [PrefixSet, Wave Segments, and Flicker — Consolidated Reference](https://drive.google.com/file/d/1LQQuj8c1KHqmfz91UgV5OFPcLiFCGXGj/view?utm_source=chatgpt.com).

## 7. What the actual Wave data shows

The project's \\(N=11\\) Flicker experiment used a fixed Prefix-safe population

\\[ |\mathcal C_A|=8,294,400. \\]

Its source reports the following actual first-owner counts and prime survivors:

| Wave | Composite owners | Prime survivors |
| ---- | ---------------- | --------------- |
| 1    | 6,063,099        | 2,231,301       |
| 2    | 6,126,493        | 2,167,907       |
| 5    | 6,215,871        | 2,078,529       |
| 10   | 6,283,794        | 2,010,606       |
| 50   | 6,430,658        | 1,863,742       |
| 100  | 6,489,474        | 1,804,926       |

For Wave 1 → Wave 2, the research recorded the following decomposition:

Observed Wave 1 → Wave 2 changes

Prime → Composite

## 1,662,013

Newly blocked positions

Composite → Prime

## 1,598,619

Recovered positions

Composite → Different owner

## 4,464,480

Ownership turnover

Net added obstructions

## 63,394

Loss minus recovery

The exact signed equation is

\\[ 1,662,013-1,598,619=63,394. \\]

That explains the survivor change:

\\[ 2,231,301-63,394=2,167,907. \\]

The underlying owner state changed at 7,725,112 coordinates, more than 93% of the Prefix-safe population. Yet the net survivor difference was less than 1% of that population.

This is one of the strongest empirical reasons to retain both signs in your Wave/Flicker analysis.

It also demonstrates why a bound on the number of newly appearing obstructions alone may be much weaker than a bound on their net effect after recovery.

## 8. Where the next-prime \\(P(n+1)\\) rule enters

Suppose \\(q=P(n+1)\\) is the next prime beyond the current primorial support and \\(u\\) is a fixed Prefix-safe offset.

For factorial Wave Segments,

\\[ N_j(u)=jA+u. \\]

The exact raw strike clock is

\\[ \boxed{ q\mid N_j(u) \iff j\equiv-uA^{-1}\pmod q. } \\]

Thus the \\(q\\)-strike returns after \\(q\\) whole factorial Wave Segments.

For a reflected Goldbach pair, the two endpoint strike phases can differ. In a fixed-\\(E\\) primorial progression

\\[ L_j=jW+r,\qquad U_j=E-jW-r, \\]

the forbidden \\(q\\)-phases are

\\[ \begin{aligned} j&\equiv-rW^{-1}\pmod q,\\\ j&\equiv(E-r)W^{-1}\pmod q. \end{aligned} \\]

Their difference is \\(EW^{-1}\pmod q\\). They coincide exactly when \\(q\mid E\\).

This gives the familiar paired sieve factor

\\[ \boxed{ 1-\frac{\nu_q(E)}q,\qquad \nu_q(E)= \begin{cases} 1,&q\mid E,\\\ 2,&q\nmid E. \end{cases} } \\]

For one complete phase cycle, this describes the exact relative raw loss from imposing prime \\(q\\) on the existing structural carrier.

To turn the raw clock into the physical signed owner-transfer law, three additional filters apply:

1. The relevant position must lie inside the actual physical interval.
2. A proper composite hit must satisfy its prime-square or source-specific activation condition.
3. Any smaller prime owner must be excluded before assigning unique LPF ownership to \\(q\\).

The Track BC reconciliation gives a useful concrete warning: with \\(A=120\\), the number \\(539=7^2\cdot11\\) is divisible by 11 but has LPF 7. An 11-hit is not an 11-owned first obstruction.

The next-prime rule supplies the periodic where. The first-owner and square-frontier rules supply the physically valid who and when.

## 9. Square activation and signed transfer

The S1 reconciliation separates two predicates for prime \\(q\\):

\\[ D_q(n): q\mid n\ \land\ q\<n \\]

for proper divisibility, and

\\[ A_q(n):q\mid n\ \land\ q^2\le n \\]

for square-activated incidence.

For an aligned upper-endpoint advance with \\(q\mid2k\\), raw \\(q\\)-divisibility is preserved.

However, square activation can turn on during the transfer:

\\[ \boxed{ q\mid n,\qquad n\<q^2\le n+2k. } \\]

This is a new activated incidence even though the modular phase itself did not change.

The source also keeps the prime-self case \\(n=q\\) separate, since a prime dividing itself should not be counted as a composite obstruction.

For the Wave research, this means there are two different mechanisms by which an owner ledger changes:

- Phase movement: a prime starts or stops dividing an aligned coordinate.
- Activation movement: a prime already divides that coordinate, but the physically relevant threshold is crossed.

Both affect the exact owner transition ledger. They should be recorded separately so that a previously known modular strike is not mistaken for newly created obstruction capacity.

## 10. Signed transfer of the entire Prefix/Owner/Witness partition

The older `SignedTargetAdvanceV042` development contains another exact conservation identity:

\\[ \boxed{ \begin{aligned} &\text{PrefixGain} +\text{OwnerLoss} +\text{WitnessLoss}\\\ &\qquad= \text{PrefixLoss} +\text{OwnerGain} +\text{WitnessGain}. \end{aligned} } \\]

This is the natural three-population form.

On a common physical frame, the admitted Prefix set is partitioned into its first-owner composite positions and its prime-pair witness positions:

\\[ P=D\ \dot\cup\ G. \\]

Therefore

\\[ |P|=|D|+|G|. \\]

Taking a signed difference between the old and new states gives

\\[ \Delta P=\Delta D+\Delta G. \\]

The displayed gain/loss equation is simply that identity with each signed difference split into its positive and negative parts.

It is especially useful when the lower-prime cutoff or Prefix carrier changes. Those changes can alter the structural population, not merely the owner labels.

The S1 reconciliation specifies that the older target-advance proof uses its own row-index convention. The ESR6 retained-source shear must first be translated into that row frame before comparing their gain and loss sets. For the original radius indexing, S1 gives the exact shift

\\[ \Delta = \left\lfloor\frac{M+k-1}{2}\right\rfloor - \left\lfloor\frac{M-1}{2}\right\rfloor. \\]

This preserves the historical theorem while connecting it to the newer native physical transport.

## 11. Signed Catalan transfer: a different kind of sign

The Catalan work introduces numerical signed mass rather than merely signed cardinality differences.

For an even primorial \\(W\\),

\\[ W\equiv2\pmod4. \\]

On odd rows,

\\[ \boxed{\chi_4(x+W)=-\chi_4(x).} \\]

Thus, as a fixed-\\(E\\) primorial progression advances, its modulo-4 character alternates, even while the incorporated lower-prime residues stay constant.

The MathReviewQuestions G2.1 study writes a signed contribution in the form

\\[ \sum\_{j=0}^{N-1}(-1)^j m_jh_j, \\]

where \\(m_j\in\\{0,1\\}\\) is the row-selection mask and \\(h_j\\) is a positive, nonincreasing physical weight derived from the mirrored endpoints.

Set

\\[ A_t=\sum\_{j=0}^{t}(-1)^jm_j, \qquad D=\max_t|A_t|. \\]

Exact summation by parts gives

\\[ \sum\_{j=0}^{N-1}(-1)^jm_jh_j = A\_{N-1}h\_{N-1} + \sum\_{j=0}^{N-2}A_j(h_j-h\_{j+1}). \\]

Consequently,

\\[ \boxed{ \left|\sum\_{j=0}^{N-1}(-1)^jm_jh_j\right| \le Dh_0. } \\]

For the raw processed Prefix mask on one frozen phase, the mask is constant and \\(D\le1\\). That produces a strong alternating bound.

For moving first-owner masks, \\(D\\) must be independently bounded. Arbitrary owner changes can interrupt the simple alternating pattern.

This research connects signed character cancellation to native first-owner CRT shells, but the signed numerical mass is not itself a count of Goldbach witnesses.

Sources: [MathReviewQuestions G2.1](https://drive.google.com/file/d/1RQ42yH_DVC_cpYR2h4wi5p4eJBI_DBVh/view?utm_source=chatgpt.com) and [CatalanResearch T16](https://drive.google.com/file/d/150HZZM5QcU8rhD-2O-CAr0HXeEXyHnmD/view?utm_source=chatgpt.com).

## 12. The signed reserve and the Goldbach closure mechanism

The strongest proof-facing development appears in Track F S14.

The paper defines a clipped-wheel source demand \\(D_6\\), a true fresh-tail obstruction count \\(T\\), and a certified wheel-cap estimate \\(C\_{\mathrm{wheel}}\\).

Its overcount is

\\[ \sigma\_{13}=C\_{\mathrm{wheel}}-T\ge0. \\]

The signed integer reserve is

\\[ \boxed{ Z\_{13}=D_6-C\_{\mathrm{wheel}}. } \\]

The source partitions imply

\\[ D_6=W+T, \qquad C\_{\mathrm{wheel}}=T+\sigma\_{13}. \\]

Therefore

\\[ \boxed{W=Z\_{13}+\sigma\_{13}.} \\]

Substituting this into the one-step ESR6 witness identity gives

\\[ \boxed{ \begin{aligned} &Z\_{13}(M+1)+L(M,1)+\sigma\_{13}(M+1)\\\ &\quad= Z\_{13}(M)+G(M,1) +\mathbf1\_{\operatorname{Prime}(M+1)} +\sigma\_{13}(M). \end{aligned} } \\]

The equation explicitly transfers the signed reserve and its changing overcount, including when the chosen cutoff changes.

A sufficient condition for a strictly positive next reserve is

\\[ \boxed{ L(M,1)+\sigma\_{13}(M+1) < Z\_{13}(M)+G(M,1) +\mathbf1\_{\operatorname{Prime}(M+1)} +\sigma\_{13}(M). } \\]

If this inequality is independently established, then \\(Z\_{13}(M+1)>0\\), and therefore \\(W(M+1)>0\\).

The important distinction is that the identity is already exact; the work needed for universal positivity is a certified upper bound on the loss and reserve-error terms together with an independently justified lower bound on gains.

### Cumulative signed transfer

Starting at \\(M=3\\), where \\(6=3+3\\) gives \\(W(3)=1\\), the native physical-continuance results yield

\\[ \boxed{ W(3+t)+\sum\_{i=0}^{t-1}L(3+i,1) = 1+\sum\_{i=0}^{t-1} \left( G(3+i,1)+\mathbf1\_{\operatorname{Prime}(4+i)} \right). } \\]

This accumulates all earlier gains and losses rather than requiring every individual transition to be positive.

To ensure every target in the progression has a witness, a sufficient independent certificate is that the cumulative loss through every prefix remains strictly below the initial witness plus cumulative gains and entrants.

This is the source-backed route identified by Track F as FG07 — signed ESR6 reserve.

It is also where the Lighthouse and Flicker research may contribute most directly: a deterministic bound on net owner obstruction transfer could become a bound on witness loss or a positive reserve certificate.

## 13. Applying this to your Wave 1→3 and Wave 2→5 proposal

Your earlier multiplication observation fits into this architecture, but it acts on a different coordinate map from ESR6.

For a prime born at

\\[ p=jA+u, \\]

the doubled multiple appears at

\\[ 2p=2jA+2u, \\]

so its destination Wave is

\\[ \boxed{\operatorname{wave}(2p)=2j+\left\lfloor\frac{2u}{A}\right\rfloor.} \\]

This gives Wave 1→3 and Wave 2→5 for upper-half source primes.

That is a raw multiplicative/GPF semiprime path. Since 2 is already in the Prefix, these doubled multiples are not newly created LPF obstruction capacity.

To combine this geometry with signed transfer, a useful native ledger would keep the following fields:

| Field                       | Purpose                                                                                |
| --------------------------- | -------------------------------------------------------------------------------------- |
| `sourcePrime`               | Original prime source \\(p\\)                                                          |
| `sourceWave`                | Birth Wave index                                                                       |
| `destinationWave`           | Wave of \\(mp\\), including doubling routes                                            |
| `phasePrime`                | Prime whose divisibility phase is being tested                                         |
| `phaseIndex`                | Exact next-prime CRT clock                                                             |
| `squareActivation`          | Whether the proper owner threshold has been crossed                                    |
| `oldOwner` / `newOwner`     | Actual LPF state at both physical coordinates                                          |
| `speciesOld` / `speciesNew` | Native PrimeEX exponent/species transition                                             |
| `signedDelta`               | Witness or survivor change \\(+1,0,-1\\)                                               |
| `credit`                    | Whether the change is a first-owner event, a recovery, or an already excluded position |

This is a proposed integration of existing source concepts, rather than an already established new theorem.

It would allow the research to test whether the delayed square activation and changing CRT phases yield a certified bound on the net new first-owner obstruction mass, rather than on the much larger raw strike population.

## 14. What is established, and what is needed next?

| Mathematical component                             | Current evidence from the reviewed research                     |
| -------------------------------------------------- | --------------------------------------------------------------- |
| ESR6 witness gain/loss/entrant conservation        | Original Lean theorem                                           |
| Physical lower-source retention and product shear  | Original Lean theorems                                          |
| One-step diagonal entrant criterion                | Derived S14 arithmetic result                                   |
| Fixed Prefix Wave survivor balance                 | Exact identity                                                  |
| Complete first-owner transition matrix             | Exact finite partition and Track A arithmetic                   |
| Next-prime modular phase return                    | Exact CRT/divisibility theorem                                  |
| Square activation and smaller-owner exclusion      | Exact arithmetic, with native integration interfaces            |
| Catalan antiperiodicity and signed rational bounds | Exact under specified masks and weights                         |
| Slack-adjusted reserve transport                   | Derived S14 arithmetic identity; separate proposed Lean handoff |
| Universal positive signed-transfer reserve         | Requires independent all-target quantitative certificates       |

For implementation continuity, I also inspected the original ESR6 Lean source. Its native finite-set declarations are present, and some proof steps use Lean's `omega` arithmetic tactic. A native-Omega replacement can be scoped to those arithmetic proof steps while preserving the existing theorem interfaces and native 5UP population objects.


