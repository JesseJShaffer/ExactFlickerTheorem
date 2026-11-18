# The \\(P(n+1)\\) Rule — Versions in the 5UP–MUR Research

I found substantially more than one formulation. The research uses the next-prime rule for prime generation, primorial expansion, factorial Lighthouse cycles, LPF first ownership, paired-prime sieving, Wave interference, and exponent/Exact Species transitions.

The important distinction is that these are not all competing formulas. Some are different mathematical operations built from the same next prime; others are equivalent representations of one operation.

## Notation used throughout

Your records use two indexing conventions:

\\[ \boxed{P(n+1)=\text{the prime immediately after }P(n)} \\]

where \\(P(n)\\) is the \\(n\\)-th prime, and

\\[ \boxed{P\_{\mathrm{next}}(N)=\min\\{q:q>N,\ q\text{ prime}\\}} \\]

where \\(N\\) is an integer factorial cutoff.

For example, \\(P(5)=11\\), so \\(P(6)=13\\). But if the factorial cutoff is \\(N=10\\), then \\(P\_{\mathrm{next}}(10)=11\\).

Both forms appear in your research. I'll write \\(q\\) for the next prime, \\(W\\) for the current primorial, and \\(A\\) for the factorial anchor.

## 1. Overview of the versions

| Version | Research name or formulation               | Primary purpose                                                |
| ------- | ------------------------------------------ | -------------------------------------------------------------- |
| 1       | Arithmetic Pulse / Prime Generator         | Calculate \\(P(n+1)\\) directly                                |
| 2       | First-Survivor Selector                    | Identify the unique next-prime offset                          |
| 3       | Prime-Gap Sum/Product Recurrence           | Compute the prime gap using zero-run products                  |
| 4       | Primorial Unique-Struck-Copy Rule          | Locate the new prime's single strike among \\(q\\) copies      |
| 5       | Primorial Prefix Polynomial Recurrence     | Construct the next primorial's admissible population           |
| 6       | Factorial Full-Slot Wave Rule              | Track strikes across physical \\(N!\\) Wave Segments           |
| 7       | Next-Prime First-Owner Rule                | Identify when a raw strike is an exact LPF obstruction         |
| 8       | First-Return / Lighthouse Rule             | Determine the expanded zero-phase anchor                       |
| 9       | Multi-Prime Return Hierarchy               | Synchronize several external-prime phases                      |
| 10      | Paired / Twin / Goldbach Next-Prime Rule   | Account for two reflected endpoint strike classes              |
| 11      | Positive-Wave Survivor Generating Function | Encode the full sequence of next-prime strike masks            |
| 12      | Square-Root / Exact Species Rule           | Identify complete active owners and prime-power placement      |
| 13      | Catalan-Weighted Primorial Recurrence      | Transport signed character weights through primorial expansion |
| 14      | Six-Wave / Joint Modular Supercycle        | Combine next-prime, modulo-4, and modulo-9 clocks              |
| 15      | Residual Flicker / Density-Decay Version   | Study surviving occupancy after removing next-prime ownership  |
| 16      | Cubic-Cutoff Next-Prime Criterion          | Bound exponent depth of properly screened composites           |

The first fourteen include exact mathematical constructions under their stated hypotheses. Version 15 contains both exact transfer identities and finite observations about decay. Version 16 is a separate theorem criterion for a screened physical interval.

The principal sources are the [5UP Wave Segment Generator](https://drive.google.com/file/d/11LytIvIcaZiKd8O5txnPUWL5of9F0zCP/view?utm_source=chatgpt.com), [October 7 Next-Prime Cycle Research Update](https://drive.google.com/file/d/1JtrdNvlW3-qq96z0au57utJpiQBHzDJp/view?utm_source=chatgpt.com), and [S1Math Strongest Equations v2](https://drive.google.com/file/d/1vc815qkHTjWc5AFeS7iA-re-Z77K7_-Q/view?utm_source=chatgpt.com).

## 2. Versions 1–3: generating \\(P(n+1)\\)

These three formulations come from Bridge 1 — Arithmetic Pulses to the Actual Next Prime in the Wave Segment Generator. They calculate the prime itself rather than its behavior in a Wave Segment.

### Version 1 — Arithmetic Pulse Rule

Start with the prime \\(p=P(n)\\), where \\(p\ge3\\). For each candidate offset \\(1\le d\<p\\), define the divisibility pulse

\\[ B_r(p,d)= \left\lfloor\frac{p+d}{r}\right\rfloor- \left\lfloor\frac{p+d-1}{r}\right\rfloor. \\]

This equals 1 precisely when \\(r\mid(p+d)\\).

Using all primes through \\(p\\), the survivor product is

\\[ \boxed{ S_p(d)=\prod\_{\substack{r\le p\\\r\text{ prime}}} (1-B_r(p,d)). } \\]

The source establishes the equivalence

\\[ \boxed{S_p(d)=1\iff p+d\text{ is prime}.} \\]

The interval restriction \\(p\<p+d<2p\\) guarantees that every composite candidate has a prime factor in the existing generator list.

Purpose: Determine the next prime using native floor-divisibility pulses.

### Version 2 — First-Survivor / One-Hot Selector

Instead of just deciding whether a candidate is prime, this version selects the first prime after \\(p\\).

Define

\\[ \boxed{ J_p(d)=S_p(d)\prod\_{h=1}^{d-1}(1-S_p(h)). } \\]

Then exactly one offset has \\(J_p(d)=1\\), namely the smallest surviving offset \\(d\_\*\\).

The next prime is

\\[ \boxed{ P(n+1)=p+\sum\_{d=1}^{p-1}dJ_p(d). } \\]

Purpose: Provide a unique selector that can feed the project's prime generator, source indexes, and Exact Species generating functions.

### Version 3 — Prime-Gap Sum/Product Rule

The source also retains an earlier Python recurrence:

\\[ \boxed{ P(n+1)=p+1+ \sum\_{k=1}^{p-1} \prod\_{d=1}^{k}(1-S_p(d)). } \\]

Each product remains 1 as long as the candidate progression has encountered no prime; it becomes 0 once the first prime is found.

The formula therefore counts the composite offsets before the next prime.

This and Version 2 are mathematically equivalent. Their difference is computational structure: one is a first-survivor selector, the other counts the initial run of non-survivors.

For example, beginning with \\(p=7\\), the candidates 8, 9, and 10 fail the survivor test, while 11 survives. Both versions return \\(P(n+1)=11\\).

Sources: Wave Segment Generator, Theorems 1A–1C; S1ML-EQ-153 and EQ-154.

## 3. Versions 4–5: expanding the primorial

Here \\(W=P(n)^\\#\\) is the primorial through \\(P(n)\\), and \\(q=P(n+1)\\).

### Version 4 — Unique-Struck-Copy Rule

For a reduced residue \\(a\\) modulo \\(W\\), consider the \\(q\\) positions

\\[ a,\ a+W,\ a+2W,\ \ldots,\ a+(q-1)W. \\]

There is exactly one position divisible by the new prime \\(q\\).

Its copy index is

\\[ \boxed{ j_q(a)=(-aW^{-1})\bmod q. } \\]

The struck integer is

\\[ a+j_q(a)W. \\]

The Wave Segment Generator additionally proves that the quotient

\\[ \boxed{ b_q(a)=\frac{a+j_q(a)W}{q} } \\]

permutes the old reduced-residue set.

This is the source's struck-copy permutation, which allows the removed population to be represented in the original residue coordinates.

For \\(W=30\\), \\(q=7\\), and \\(a=1\\),

\\[ j_7(1)=3,\qquad 1+3(30)=91=7\cdot13. \\]

Exactly one of the seven copies is removed.

### Version 5 — Primorial Prefix Polynomial Recurrence

Define the polynomial of all reduced residues modulo \\(W\\):

\\[ \mathcal P_W(x)= \sum\_{\substack{1\le a\<W\\\\\gcd(a,W)=1}}x^a. \\]

When the next prime \\(q\\) is incorporated, the expanded Prefix polynomial is

\\[ \boxed{ \mathcal P\_{qW}(x) = \mathcal P_W(x)\sum\_{j=0}^{q-1}x^{jW} - \mathcal P_W(x^q). } \\]

The first term creates all \\(q\\) translated copies. The second subtracts exactly the positions struck by \\(q\\).

Evaluating at \\(x=1\\) gives

\\[ \boxed{\varphi(qW)=(q-1)\varphi(W).} \\]

Thus Versions 4 and 5 describe the same sieve transition in two different representations: individual strike coordinates and whole-population generating functions.

This is recorded as S1ML-EQ-148/149 and OEIS research entries F0215/F0216.

## 4. Versions 6–8: factorial Lighthouse and physical ownership

These are the versions most directly related to your original Wave Segment research.

Write

\\[ A=N!,\quad W=N^\\#,\quad \Gamma=A/W. \\]

A full factorial Prefix slot has the form

\\[ u=cW+a,\qquad 0\le c<\Gamma, \\]

where \\(a\\) is coprime to \\(W\\).

The distinction between \\(u\\) and \\(a\\) is important: the factorial contains \\(\Gamma\\) different copies of the reduced primorial population.

### Version 6 — Full-Slot Wave Strike Rule

At physical Wave index \\(X\\),

\\[ m_X(u)=XA+u. \\]

For \\(q=P\_{\mathrm{next}}(N)\\),

\\[ \boxed{ q\mid(XA+u) \iff X\equiv-uA^{-1}\pmod q. } \\]

Thus every full Prefix-safe slot has exactly one \\(q\\)-strike phase per \\(q\\)-segment cycle.

Example: \\(A=120,\ W=30,\ q=7,\ u=1\\)

X0

1

X1

121

X2

241

X3

361

X4

481

X5

601

X6

721

The first seven positions are 1, 121, 241, 361, 481, 601, and 721. Only 721 is struck by 7. The same strike recurs at Wave 13, Wave 20, and so forth.

### Version 7 — Exact First-Owner Rule

The next-prime strike has a stronger property than a strike by an arbitrary later prime.

For a Prefix-safe \\(u\\), if

\\[ q\mid(XA+u),\qquad XA+u>q, \\]

then

\\[ \boxed{\operatorname{LPF}(XA+u)=q.} \\]

All primes below \\(q\\) were already excluded by the Prefix, and no intervening prime exists between its cutoff and \\(q\\).

This means the first external prime creates a particularly clean first-owner fiber.

The source retains the prime-self exception at \\(XA+u=q\\), and the complete square-frontier machinery for subsequent prime owners.

### Version 8 — First-Return / Expanded Lighthouse Rule

The \\(q\\)-strike mask returns under

\\[ \boxed{X\longmapsto X+q.} \\]

The corresponding extended anchor is

\\[ \boxed{A^\*=qA=qN!.} \\]

It is a zero-phase anchor for the original primes and the newly incorporated \\(q\\).

The Wave Segment Generator proves that the \\(q\\) old factorial waves, after deleting the new \\(q\\)-strikes, reconstruct the expanded primorial Prefix:

\\[ \boxed{ \sum\_{X=0}^{q-1}x^{XA} \sum\_{\substack{u\text{ Prefix-safe}\\\q\nmid XA+u}}x^u = \mathcal P\_{qW}(x) \sum\_{c=0}^{\Gamma-1}x^{cqW}. } \\]

For the especially useful case \\(N=10\\), \\(q=11\\),

\\[ \boxed{11\cdot10!=11!.} \\]

This is why the research used that stage as the principal next-prime return control.

For general \\(N\\), \\(qN!\\) need not equal \\(q!\\); the latter includes any composite factors between \\(N\\) and \\(q\\).

Sources: [Next-Prime Cycle Audit Specification](https://drive.google.com/file/d/1zSbAO6uC0qvNQqfOXl_y0yz-0w_RWpGg/view?utm_source=chatgpt.com) and Wave Segment Generator, Theorems 3A–3B.

## 5. Version 9 — Multi-Prime Return Hierarchy

The October 7 research extended the single-prime cycle to multiple external primes.

Let the first external primes beyond cutoff \\(N\\) be

\\[ q_1\<q_2<\cdots\<q_m. \\]

Define

\\[ \boxed{H_m=\prod\_{i=1}^{m}q_i.} \\]

Then shifting the Wave index by \\(H_m\\) returns the raw divisibility phase of every included prime:

\\[ \boxed{ \mathcal H\_{q_i}(X+H_m)=\mathcal H\_{q_i}(X), \quad i\le m. } \\]

For the \\(N=10\\) anchor:

| External prime layers            | Wave-index return distance |
| -------------------------------- | -------------------------- |
| \\(q_1=11\\)                     | 11                         |
| \\(q_1q_2=11\cdot13\\)           | 143                        |
| \\(q_1q_2q_3=11\cdot13\cdot17\\) | 2,431                      |

This is the Multi-Prime Return Hierarchy.

The research distinguishes raw return, proper-obstruction return, and first-owner return. The first external prime has automatic LPF ownership on proper Prefix-safe hits; additional external primes require earlier-owner exclusions.

The proposed residual ledger is

\\[ \boxed{ R_m(X)=|\mathcal A\_{N,X}^{+2}|-B\_{\le q_m}(X). } \\]

Here \\(B\_{\le q_m}\\) counts the disjoint first-owner obstructions from the incorporated external primes. The residual still includes genuine twin-prime pairs and any composites owned by larger primes.

This is the extension of \\(P(n+1)\\) from one returning phase to a hierarchy of progressively incorporated obstruction layers.

Source: [Next-Prime and Multi-Prime Return Research, §§17–20](https://drive.google.com/file/d/1JtrdNvlW3-qq96z0au57utJpiQBHzDJp/view?utm_source=chatgpt.com).

## 6. Version 10 — Paired \\(P(n+1)\\) Rule for Goldbach and Twin Primes

The one-sided rule tests one integer. The paired rule tests both reflected endpoints.

For a fixed even Goldbach target \\(E\\), put

\\[ L_j=L_0+jW,\qquad U_j=E-L_j. \\]

Let \\(q\\) be the next prime not already in the wheel.

The two strike phases are

\\[ \boxed{ j_L\equiv-L_0W^{-1}\pmod q, } \\]

\\[ \boxed{ j_U\equiv(E-L_0)W^{-1}\pmod q. } \\]

Their difference is

\\[ \boxed{j_U-j_L\equiv EW^{-1}\pmod q.} \\]

Therefore they coincide precisely when \\(q\mid E\\).

This produces the paired obstruction-class count

\\[ \nu_q(E)= \begin{cases} 1,&q\mid E,\\\ 2,&q\nmid E. \end{cases} \\]

The fraction of one complete \\(q\\)-cycle surviving the new raw paired screen is

\\[ \boxed{1-\frac{\nu_q(E)}q.} \\]

This is a materially different rule from the single-number factor \\(1-1/q\\), because Goldbach geometry introduces two coupled residue exclusions.

For twin-prime positions \\(x,x+2\\), an odd new prime \\(q\\) excludes two distinct residue classes, so the corresponding raw paired factor is

\\[ \boxed{1-\frac2q.} \\]

The S1 reconciliation further extends the Goldbach formulation to an advanced target \\(E+2k\\), with its two phases merging precisely when \\(q\mid E+2k\\).

These are exact complete-period CRT relations. Physically clipped intervals use the corresponding floor counts, and prime-self endpoint corrections remain separate.

Source: [S1 R01-02, Theorem M09 — Next-Prime Quotient Phases and Clipped Orbits](https://drive.google.com/file/d/1eFyrJ7GP1FHLhxo-OMAkxo86M4Sttp-V/view?utm_source=chatgpt.com).

## 7. Version 11 — Positive-Wave Survivor Generating Function

S1ML-EQ-158 records the whole \\(q\\)-filtered positive-Wave sequence in a bivariate generating function.

Let

\\[ U_A(x)=\sum\_{\substack{0\le u\<A\\\\\gcd(u,W)=1}}x^u. \\]

Define the next-prime strike phase

\\[ \rho_q(u)=(-uA^{-1})\bmod q, \\]

and choose \\(\rho_q^+(u)\in\\{1,\ldots,q\\}\\), representing residue zero by \\(q\\).

Then

\\[ \boxed{ \mathcal W\_{A,q}(x,y) = \frac{y}{1-y}U_A(x) - \sum\_{\substack{0\le u\<A\\\\\gcd(u,W)=1}} \frac{x^uy^{\rho_q^+(u)}}{1-y^q}. } \\]

The coefficient

\\[ [y^j]\mathcal W\_{A,q}(x,y) \\]

is the Prefix-safe polynomial for positive Wave \\(j\\) after removing the new \\(q\\)-strike positions.

This version is particularly useful for extracting wave-indexed masks, phase-conditioned counts, and generating-function recurrences.

It describes the sieve through \\(q\\). Complete primality requires the remaining active external prime factors to be considered.

## 8. Version 12 — Square-Root, Higher-Power, and Exact Species Rules

This is where \\(P(n+1)\\) becomes the first member of a complete external-prime generator hierarchy.

### 12A. Square-root activation

For an external prime \\(q\\), the first possible composite owned by \\(q\\) is \\(q^2\\). The source's active-prime condition is

\\[ \boxed{q^2\le m.} \\]

At an arbitrary physical Wave candidate \\(m=XA+u\\), the complete active external-prime set is

\\[ \boxed{ \mathcal A(m)=\\{r:r\text{ prime},\ r>N,\ r^2\le m\\}. } \\]

The physical prime-survivor indicator is the product of its non-strike indicators. Its first vanishing factor identifies the LPF owner.

### 12B. Higher prime-power phase clocks

S1ML-EQ-163 generalizes the rule from \\(q\\) to \\(q^e\\):

\\[ \boxed{ q^e\mid(XA+u) \iff X\equiv-uA^{-1}\pmod{q^e}. } \\]

The exact valuation \\(v_q(XA+u)=e\\) occurs when this congruence holds at depth \\(e\\) but fails at depth \\(e+1\\).

This is the Exponent-Depth Version.

It determines when a prime source appears with a particular exponent, which is needed for the native PrimeEX/Exact Species states.

### 12C. Pure prime-power Wave placement

The research also records

\\[ \boxed{ X\_{q,e}=\left\lfloor\frac{q^e}{A}\right\rfloor, \qquad u\_{q,e}=q^e\bmod A. } \\]

Thus

\\[ q^e=X\_{q,e}A+u\_{q,e}. \\]

An instructive example from the Wave Segment Generator uses \\(A=120\\), \\(q=7\\):

\\[ 343=2(120)+103=7^3, \\]

while seven waves later,

\\[ 1183=9(120)+103=7\cdot13^2. \\]

Both have LPF 7, and their raw 7-phase is the same. Their Exact Species differ.

This shows why phase return, LPF ownership, and exponent/species return are separate events.

Source: Wave Segment Generator, Theorems 3C–3G; S1ML-EQ-157, EQ-160, EQ-161, and EQ-163.

## 9. Version 13 — Catalan-Weighted \\(P(n+1)\\) Recurrence

The Catalan version adds the character

\\[ \chi_4(a)= \begin{cases} 0,&a\text{ even},\\\ 1,&a\equiv1\pmod4,\\\ -1,&a\equiv3\pmod4, \end{cases} \\]

with weight \\(w_G(a)=\chi_4(a)/a^2\\).

For the old Prefix population,

\\[ \mathcal C_W(x) = \sum\_{a\in U_W}\frac{\chi_4(a)}{a^2}x^a. \\]

When incorporating the next prime \\(q\\), the weighted struck-copy identity is

\\[ \boxed{ \sum\_{a\in U_W} \frac{\chi_4(a+j_q(a)W)} {(a+j_q(a)W)^2} x^{a+j_q(a)W} = \frac{\chi_4(q)}{q^2}\mathcal C_W(x^q). } \\]

Consequently, the new signed Prefix mass is obtained by summing the \\(q\\) translated copies and subtracting the weighted strike population.

For an even primorial \\(W\equiv2\pmod4\\),

\\[ \chi_4(a+jW)=(-1)^j\chi_4(a). \\]

This version therefore combines the next-prime rule with alternating character signs and inverse-square weighting.

It appears as S1ML-EQ-150 and as Theorems 2E–2F of the Wave Segment Generator.

## 10. Version 14 — Six-Wave and Generalized Joint-Modulus Return

This is the separate formulation recovered from CatalanRefocus.

For a primorial containing 2 and 3, the research combines the next-prime \\(q\\)-phase with modulo-4 and modulo-9 state.

The simultaneous return distance is

\\[ \boxed{T=6q} \\]

in primorial Wave units.

But the wider S1 ledger also contains a generalized rule:

\\[ \boxed{ T(A;q)= \operatorname{lcm} \left( \frac4{\gcd(4,A)}, \frac9{\gcd(9,A)}, q \right), \qquad q\nmid A. } \\]

This is S1ML-EQ-164. It shows that the six-wave formulation is a specialization of a more general modular return law.

| Anchor \\(A\\)                               | Joint return period |
| -------------------------------------------- | ------------------- |
| Primorial containing 2 and 3, with \\(q>3\\) | \\(6q\\)            |
| \\(5!=120\\), \\(q=7\\)                      | \\(3q=21\\)         |
| \\(7!=5040\\), \\(q=11\\)                    | \\(q=11\\)          |

This distinction is important when comparing primorial-sized Wave Segments with full factorial Wave Segments.

Sources: [CR-RAT-10 Six-Wave Audit](https://drive.google.com/file/d/1UVw4fuBykBsB86A0SwgbQigKLA_R9jE1/view?utm_source=chatgpt.com) and [S1ML-EQ-164 — Joint Finite-Modulus Wave Return](https://drive.google.com/file/d/1vc815qkHTjWc5AFeS7iA-re-Z77K7_-Q/view?utm_source=chatgpt.com).

## 11. Version 15 — Residual Flicker and Wave-Decay Rule

The October 7 Next-Prime Cycle research studied what remains when the first external-prime owner mask is returned to the same phase.

For aligned waves \\(X\\) and \\(X+q\\), the raw \\(q\\)-strike mask is identical.

After removing that known common layer, the remaining differences arise from higher-prime obstruction and the changing physical square-root frontier.

This is the residual Flicker version of the next-prime rule.

The source's \\(N=10,\ q=11\\) finite audit found:

| Measured quantity                    | Earlier cycle | Later cycle | Reported contraction |
| ------------------------------------ | ------------- | ----------- | -------------------- |
| Normalized prime residual difference | 0.01676805    | 0.00662407  | 60.5%                |
| Normalized twin residual difference  | 0.00837086    | 0.00293526  | 64.9%                |

The same report also recorded approximately 81.3% lower mean absolute adjacent prime-fill drift and 75.1% lower twin-fill drift after the first next-prime return.

These are finite experimental findings, not a universal monotonic decay law.

The exact mathematical part is the phase return and owner-layer separation. The quantitative research question is whether the remaining higher-owner mass admits a deterministic decreasing bound.

This is the version most closely related to your idea that later Wave Segments exhibit structured changes in obstruction density.

## 12. Version 16 — Cubic-Cutoff Next-Prime Criterion

A different branch of the research uses the next prime to bound how many prime factors a properly screened composite can have.

Let \\(z\\) be a processed prime cutoff and

\\[ q=P\_{\mathrm{next}}(z). \\]

Any composite surviving proper screening by primes through \\(z\\) has all its prime factors at least \\(q\\).

Consequently, an integer with at least three prime factors counted with multiplicity satisfies

\\[ n\ge q^3. \\]

The S1 strongest-equations ledger records the physical interval criterion

\\[ \boxed{ q^3>E-3 } \\]

for all properly \\(z\\)-screened odd composites in \\([3,E-3]\\) to have

\\[ \boxed{\Omega(n)\le2.} \\]

Within that full specified interval, the source also gives the converse by using \\(q^3\\) when it lies inside the interval.

This is the Prime-Successor Cubic Cutoff, referenced again in the latest OEIS research registry as F0238.

It connects the next-prime rule to composite species depth: after proper screening, the remaining composites are restricted to semiprime-like factor depth when the cubic condition applies.

It is directly relevant to the Track C/BC cofactor and Exact Species counting framework.

Source: [5UP OEIS Cumulative Registry v20](https://drive.google.com/file/d/15cMU34wp2IDIiknrTbXkrINPEsLkMHNFClJNh9sCGos/view?utm_source=chatgpt.com), entry F0238, and S1 Strongest Equations v2.

## 13. How the versions fit together

The research branches share one prime-successor operation but measure different objects: prime values, residues, full physical positions, ownership, or weighted population changes.

## 14. Source register for the \\(P(n+1)\\) versions

| Source                                                                                                                                    | Relevant versions                                       |
| ----------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------- |
| [5UP Wave Segment Generator — Bridges 1–3](https://drive.google.com/file/d/11LytIvIcaZiKd8O5txnPUWL5of9F0zCP/view?utm_source=chatgpt.com) | 1–8, 12–13                                              |
| [Next-Prime Cycle Audit V3 Specification](https://drive.google.com/file/d/1zSbAO6uC0qvNQqfOXl_y0yz-0w_RWpGg/view?utm_source=chatgpt.com)  | 6–8, 15                                                 |
| [October 7 Multi-Prime Return Update](https://drive.google.com/file/d/1JtrdNvlW3-qq96z0au57utJpiQBHzDJp/view?utm_source=chatgpt.com)      | 6–10, 15                                                |
| [S1ML Strongest Equations v2](https://drive.google.com/file/d/1vc815qkHTjWc5AFeS7iA-re-Z77K7_-Q/view?utm_source=chatgpt.com)              | 1–16, especially EQ-148–164                             |
| [S1 R01-02 Native Signed Transport](https://drive.google.com/file/d/1eFyrJ7GP1FHLhxo-OMAkxo86M4Sttp-V/view?utm_source=chatgpt.com)        | 7, 10, 12                                               |
| [CatalanRefocus Six-Wave Audit](https://drive.google.com/file/d/1UVw4fuBykBsB86A0SwgbQigKLA_R9jE1/view?utm_source=chatgpt.com)            | 12–14                                                   |
| [OEIS Registry v20, October 28](https://drive.google.com/file/d/15cMU34wp2IDIiknrTbXkrINPEsLkMHNFClJNh9sCGos/view?utm_source=chatgpt.com) | Reconciled formula entries and the cubic-cutoff version |

My recommended canonical arrangement for the project is to retain all sixteen formulations, organized into five mathematical families: Prime Generation (1–3), Primorial Expansion (4–5), Physical Lighthouse and Owner Dynamics (6–12), Signed/Catalan Phase Transfer (13–14), and Quantitative/Cutoff Applications (15–16).

The especially important connection for the current Goldbach work is:

\\[ \boxed{ \begin{gathered} P(n+1)\text{ determines the next external obstruction prime}\\\ \Downarrow\\\ \text{Its Wave phase and first ownership are exact}\\\ \Downarrow\\\ \text{Its contribution can be removed from the residual ledger}\\\ \Downarrow\\\ \text{Higher-prime, square-frontier, and signed-transfer effects remain}. \end{gathered} } \\]

This preserves the original research distinctions while showing how the versions form a single mathematical progression.

--------------------------------------------------------

--------------------------------------------------------
# 5UP — All identified versions of the \\(P\_{n+1}\\) rule

I went back through the relevant MathReview, Prefix/Wave, Track A, Track F, Track BC, Exact Species, ExactGap, Catalan, and current ESRH sources, including the original October 7 Next-Prime Cycle research and the October 18 Catalan \\(P\_{n+1}\\) handoff.

There are several distinct versions of the rule, rather than one theorem with different names. Some describe how a new prime enters the modular generator. Others describe its first-owner behavior, physical composite placement, Goldbach-radius restrictions, or the movement of gaps and witness populations.

The most important primary sources are:

- [Next-Prime Cycle and Multi-Prime Return — October 7](https://drive.google.com/file/d/1JtrdNvlW3-qq96z0au57utJpiQBHzDJp/view?utm_source=chatgpt.com)
- [Catalan \\(P\_{n+1}\\) Primorial/Factorial Shift — October 18](https://drive.google.com/file/d/1BdzbgdnRZVBr5Zm5dOMwY7T4Km8kOJVI/view?utm_source=chatgpt.com)
- [Track A Four Principles — October 27](https://drive.google.com/file/d/1nhT9CYnxcylKrqS17X6x_Tu-oNjAq0BL/view?utm_source=chatgpt.com)
- [ExactGap Saturation — Species and Owner Theorems](https://drive.google.com/file/d/11jl0LNxVd4fjzxDfa5wNtZDzrWLtZZzW5bmXGOrWQu0/view?utm_source=chatgpt.com)

I also inspected the actual Lean source for `PrefixWaveRecurrence`, `PrefixWaveAndSegmentGenerator`, `Step22_InfinitePrimorialBurauContinuance`, `Step24_PrimorialTransportFlickerPhaseBridge`, `Step33_RadiusWaveCayleyESR6Integration`, and `Step35_PrimePulsePrefixWaveFlickerAndPositiveSignature` in `FiberSpace-Oct27_ES-RH-V3`.

## First, distinguish the three meanings of \\(P\_{n+1}\\)

Let

\\[ P_1=2,\quad P_2=3,\quad P_3=5,\ldots \\]

be the ordered primes, with

\\[ p=P_n,\qquad q=P\_{n+1}. \\]

Define the indexed primorial

\\[ W_n=P_n^\\#=\prod\_{i=1}^{n}P_i. \\]

Then

\\[ \boxed{W\_{n+1}=qW_n.} \\]

In the historical sources, \\(P\_{n+1}\\) occurs in three related settings:

| Setting                           | Meaning                                                                                             |
| --------------------------------- | --------------------------------------------------------------------------------------------------- |
| Prime generator                   | The next prime \\(q\\) becomes active in the sieve                                                  |
| Primorial transition              | The old Prefix modulus \\(W_n\\) becomes \\(qW_n\\)                                                 |
| Goldbach source/owner progression | The new prime \\(q\\) generates additional complementary pairs, semiprime species, and owner stages |

Some sources instead use a factorial cutoff \\(N!\\), with \\(q\\) defined as the smallest prime exceeding \\(N\\). The same next-prime arithmetic applies, but \\(N\\) can be composite and the factorial period differs from the primorial period.

## Version 1 — The original next-prime discovery rule

Prime Modular Signature / September 11 specification

This is the rule that constructs the next prime from the surviving positions after a known prime \\(p\\).

For \\(1\le d\<p\\), let

\\[ S_p(d)= \begin{cases} 1,&p+d\text{ survives the complete earlier-prime sieve},\\\ 0,&\text{otherwise}. \end{cases} \\]

The source establishes, using the square-root divisor criterion, that survival in this interval is equivalent to primality.

Define

\\[ g(p)=\min\\{d:S_p(d)=1\\}. \\]

Then

\\[ \boxed{P\_{n+1}=P_n+g(P_n).} \\]

The source also provides the exact finite expression

\\[ \boxed{ g(p)=1+\sum\_{k=1}^{p-1}\prod\_{j=1}^{k}(1-S_p(j)). } \\]

Bertrand's theorem guarantees the presence of the next prime inside the stated search interval.

Purpose: Generate the next prime from its modular obstruction signature. This is the discovery version of the rule.

Source: [Prime Signature Specification v0.2](https://drive.google.com/file/d/1AW5SXvZtrnKmHPVdE3gJ-xPxVoMqfTCh/view?utm_source=chatgpt.com).

## Version 2 — The exact Primorial Prefix recurrence

PrefixWaveRecurrence.lean

Let the old admissible Prefix residues be

\\[ U_W=\\{a:0\le a\<W,\ \gcd(a,W)=1\\}. \\]

When \\(q=P\_{n+1}\\) enters, replicate the old Prefix \\(q\\) times:

\\[ \\{a+jW:a\in U_W,\ 0\le j\<q\\}. \\]

For each \\(a\\), precisely one lift is divisible by \\(q\\):

\\[ \boxed{j\equiv-aW^{-1}\pmod q.} \\]

The new Prefix is obtained by retaining the remaining lifts.

At the generating-polynomial level, the installed source states

\\[ \boxed{ \mathcal P\_{qW}(X) = \mathcal P_W(X) \left(\sum\_{j=0}^{q-1}X^{jW}\right) -\mathcal Z\_{W,q}(X). } \\]

Here \\(\mathcal Z\_{W,q}\\) records the exact newly struck positions.

The cardinality consequence is

\\[ \boxed{|U\_{qW}|=(q-1)|U_W|.} \\]

This is the ordinary one-sided next-prime population rule.

Purpose: Construct the new modular Prefix exactly from the previous stage, including which copied residues are removed.

The current Lean source contains `prefix_wave_next_prime_recurrence` and the supporting replicated-prefix and exact-strike lemmas.

## Version 3 — The factorial Wave \\(P\_{n+1}\\) clock

October 7 Next-Prime Cycle / PrefixWaveAndSegmentGenerator

This is the original next-highest-prime rule from the Track C research.

Let

\\[ A=N!,\qquad W=\prod\_{\substack{\ell\le N\\\\\ell\text{ prime}}}\ell, \qquad \Gamma=A/W. \\]

Preserve the complete factorial Prefix slot

\\[ u=cW+a,\qquad 0\le c<\Gamma,\quad \gcd(a,W)=1. \\]

Wave segment \\(X\\) places this slot at

\\[ x_X(u)=XA+u. \\]

For the first prime \\(q>N\\),

\\[ \boxed{ q\mid(XA+u) \iff X\equiv-uA^{-1}\pmod q. } \\]

Hence every full Prefix slot has one exact \\(q\\)-strike phase per \\(q\\) factorial Wave segments.

The recurrence is

\\[ \boxed{ q\mid(XA+u) \iff q\mid((X+kq)A+u) } \\]

for every \\(k\ge0\\).

This has been verified at the level of general modular arithmetic and in the historical Next-Prime Cycle audit.

The old Prefix coordinates remain unchanged throughout, while the new prime periodically interferes with them.

Important detail: The correct slot is \\(u=cW+a\\), retaining all factorial copies. Replacing it with just \\(a\bmod W\\) loses the timing of the actual segment procession.

## Version 4 — The next-prime first-owner rule

Step35 / factorial_nextPrime_first_owner

This is one of the strongest versions because it connects the raw modular wave to actual LPF ownership.

Suppose the old Prefix is complete through prime \\(p=P_n\\), and \\(q=P\_{n+1}\\).

For any \\(x>1\\) satisfying

\\[ \gcd(x,W_n)=1, \\]

we have

\\[ \boxed{q\mid x\implies\operatorname{minFac}(x)=q.} \\]

When \\(x>q\\), it follows that \\(x\\) is composite and its first owner is \\(q\\).

Thus:

\\[ \boxed{ \text{Proper next-prime strike} = \text{actual LPF-}q\text{ ownership} } \\]

on the old Prefix-safe population.

The reason is that every smaller prime has already been excluded by the Prefix, and no prime lies between \\(p\\) and \\(q\\).

This makes the first external prime special. For higher prime generators, raw divisibility can overlap earlier active first owners.

Lean status: The current Step35 source contains a direct proof body for `factorial_nextPrime_first_owner`.

Prime-self handling is separate: \\(x=q\\) is prime and is retained as a physical endpoint.

## Version 5 — The \\(P\_{n+1}^2\\) primality-certification rule

Step35 / next_prime_sq_window_coprime_iff_prime

This is the square-frontier version.

For

\\[ p\<x\<q^2, \\]

the source proves

\\[ \boxed{ \gcd(x,W_n)=1 \iff x\text{ is prime}. } \\]

Every composite integer below \\(q^2\\) has a prime divisor smaller than \\(q\\), and all such primes already belong to the old Prefix.

Therefore the first composite surviving the old one-sided Prefix is

\\[ \boxed{q^2.} \\]

For example, with

\\[ W_n=30,\qquad p=5,\qquad q=7, \\]

the old Prefix certifies numbers such as 31, 37, 41 and 43 as prime, while the new composite frontier occurs at

\\[ 49=7^2. \\]

This rule connects next-prime activation directly to the first-owner square onset.

The full source theorem is `next_prime_sq_window_coprime_iff_prime`.

## Version 6 — The two-sided Goldbach \\(P\_{n+1}\\) rule

Step17, Step22, Step24, GBResearch and Track BC

Now apply the next prime \\(q=P\_{n+1}\\) to the complementary endpoints

\\[ P_1=M+r,\qquad P_2=M-r. \\]

The strike conditions are

\\[ \boxed{ r\equiv-M\pmod q \quad\text{or}\quad r\equiv M\pmod q. } \\]

Across the \\(q\\) lifts of one previously admissible radius class, there are two cases.

| Midpoint phase | Number of excluded radius residues | Number of raw surviving residues |
| -------------- | ---------------------------------- | -------------------------------- |
| \\(q\mid M\\)  | 1                                  | \\(q-1\\)                        |
| \\(q\nmid M\\) | 2                                  | \\(q-2\\)                        |

The exact condition for the two strike phases to coincide is

\\[ \boxed{q\mid2M.} \\]

For odd \\(q\\), this is equivalent to \\(q\mid M\\).

This is the in-phase versus out-of-phase version of the next-prime rule.

It differs from the ordinary one-sided \\(q-1\\) recurrence because the Goldbach geometry has two reflected endpoints.

The historical Step22 source expresses the stage population as

\\[ \boxed{S\_{n+1}=(q-\omega_q)S_n} \\]

for a complete replicated raw carrier, where

\\[ \omega_q= \begin{cases} 1,&q\mid M,\\\ 2,&q\nmid M. \end{cases} \\]

Its `high_primorial_pn1_corrected_continuance` theorem uses the corresponding arithmetic multiplier and an explicit segment-budget premise.

Physical Goldbach screening additionally retains prime-self endpoints. The formula above is an exact full-period raw class count; clipped physical witness counts use the native correction and ownership machinery.

## Version 7 — The Catalan signed \\(P\_{n+1}\\) rule

Catalan_PnPlus1_Primorial_Factorial_Shifts_Exact_Handoff

This version is developed for consecutive \\(+2\\) pairs, rather than fixed-even Goldbach complements.

Define

\\[ I_W(x)= [\gcd(x,W)=1]\\,[\gcd(x+2,W)=1]. \\]

For the next odd prime \\(q\\),

\\[ \boxed{ I\_{qW}(x) = I_W(x)\bigl(1-[q\mid x]-[q\mid x+2]\bigr). } \\]

The two new exclusions are distinct, so one complete next-prime cycle gives

\\[ \boxed{ \sum\_{j=0}^{q-1}I\_{qW}(x+jW) =(q-2)I_W(x). } \\]

Now introduce the mod-4 character \\(\chi_4\\).

For indexed primorials beginning with 30,

\\[ W\equiv2\pmod4, \\]

which yields

\\[ \boxed{ \chi_4(x+jW)=(-1)^j\chi_4(x) } \\]

for odd \\(x\\).

If the excluded phase indices are \\(a,b\bmod q\\), the exact alternating sum is

\\[ \boxed{ \sum\_{j=0}^{q-1}(-1)^jI\_{qW}(x+jW) = 1-(-1)^a-(-1)^b } \\]

when \\(I_W(x)=1\\).

The value lies in

\\[ \\{-1,1,3\\}. \\]

The ordinary new paired wheel has period \\(qW\\), while the combined mod-4 signed pattern has full period \\(2qW\\).

This is a distinct \\(P\_{n+1}\\) rule because it tracks signed phase behavior, rather than only surviving positions.

The physical inverse-square Catalan weights change under translation; the source retains that correction explicitly.

## Version 8 — The factorial-shift and Lighthouse rule

October 7 Next-Prime Cycle / October 18 Catalan handoff

Let

\\[ p=P_n,\qquad q=P\_{n+1}. \\]

For any factorial index \\(m\\) satisfying

\\[ p\le m\<q, \\]

we have

\\[ W_n\mid m!, \qquad q\nmid m!. \\]

Therefore a shift by \\(m!\\) preserves every old Prefix modulus but rotates the next-prime phase.

Once \\(m\ge q\\),

\\[ qW_n\mid m!, \\]

and the next-prime phase becomes fixed under that factorial shift.

The exact transition is:

\\[ \boxed{ \begin{aligned} p\le m\<q &: \text{old Prefix fixed, new }q\text{-phase rotates},\\\ m\ge q &: \text{old and new Prefix phases fixed}. \end{aligned}} \\]

The October 7 source also identifies

\\[ \boxed{qN!} \\]

as an expanded zero-phase Lighthouse anchor for all primes through \\(q\\).

In the special case \\(N=10,q=11\\),

\\[ 11\cdot10!=11!, \\]

so the first full next-prime phase return coincides exactly with the following factorial anchor.

The historical audit recorded zero next-prime owner-mask mismatches for this control.

This version distinguishes the periodicity of the modular wave from the placement of factorial and primorial reset anchors.

## Version 9 — The next-prime Flicker-root and transported-radius rule

Step24_PrimorialTransportFlickerPhaseBridge

This is particularly relevant to our recent research on \\(r\\), Cayley geometry and signed gap placement.

Let

\\[ M_t=M_0+tW_n,\qquad q=P\_{n+1}. \\]

Keep a fixed physical radius \\(r\\). Then

\\[ L_t=M_t-r,\qquad U_t=M_t+r. \\]

Because \\(W_n\\) has an inverse modulo \\(q\\), the two temporal strike roots are

\\[ \boxed{ \begin{aligned} t\_-(r)&\equiv(r-M_0)W_n^{-1}\pmod q,\\\ t\_+(r)&\equiv(-r-M_0)W_n^{-1}\pmod q. \end{aligned}} \\]

The document and Lean source also prove the exact displacement law.

If the radius advances by \\(\Delta r\\), then

\\[ \boxed{ \begin{aligned} t\_-(r+\Delta r)-t\_-(r) &\equiv+\Delta r\\,W_n^{-1}\pmod q,\\\ t\_+(r+\Delta r)-t\_+(r) &\equiv-\Delta r\\,W_n^{-1}\pmod q. \end{aligned}} \\]

The strike roots move in opposing directions.

Their sum remains fixed:

\\[ \boxed{ t\_-(r)+t\_+(r) \equiv-2M_0W_n^{-1}\pmod q. } \\]

The same source contains `primorial_transport_unique_strike_per_pn1_cycle`, showing that a fixed endpoint has at most one strike phase in each complete \\(q\\)-segment cycle under the coprimality and physical-domain hypotheses.

It also contains `primorial_transport_infinite_cycle_invariance`, proving identical \\(q\\)-strike phases at \\(t\\) and \\(t+kq\\) for every \\(k\ge0\\).

This version connects modular signatures, radius changes, Flicker timing and Exact Gap Signature transformations.

## Version 10 — The \\(P\_{n+1}\\) prime-power and Exact Species rule

PrefixWaveAndSegmentGenerator / Exact Species sources

When the new prime \\(q=P\_{n+1}\\) becomes active, it generates a family of prime powers:

\\[ q,\ q^2,\ q^3,\ q^4,\ldots \\]

For each exponent \\(e\\),

\\[ q^e=X_eA+u_e, \\]

where

\\[ X_e=\left\lfloor\frac{q^e}{A}\right\rfloor, \qquad u_e=q^e\bmod A. \\]

This gives exact placement in the factorial Wave.

Under a segment displacement of \\(kq\\),

\\[ \boxed{ q^e+kqA = q\bigl(q^{e-1}+kA\bigr). } \\]

The raw \\(q\\)-divisibility phase therefore recurs at those shifted positions, with the cofactor evolving explicitly.

More generally, the source theorem `periodic_slot_species_cofactor_shift` establishes

\\[ \boxed{qe+kqA=q(e+kA).} \\]

The new prime has several different arithmetic roles:

| Number form                                 | Relationship to \\(q\\)                                                |
| ------------------------------------------- | ---------------------------------------------------------------------- |
| \\(q\\)                                     | Prime-self generator                                                   |
| \\(q^2\\)                                   | First proper \\(q\\)-owned composite                                   |
| \\(q^3,q^4,\ldots\\)                        | Prime-power species and exponent-depth progression                     |
| \\(qa\\), \\(a\<q\\) prime                  | GPF \\(q\\), LPF \\(a\\)                                               |
| \\(qa\\), all prime factors of \\(a\ge q\\) | Potential LPF \\(q\\) owner, with actual species determined by \\(a\\) |

This distinction matters for our proof because the generation of species with largest factor \\(q\\) and creation of new LPF-\\(q\\) obstruction cells are different events.

## Version 11 — The fixed-largest-prime semiprime rule

Exact Species / GPF ordering

This is another historical prime-index rule worth retaining.

Suppose \\(q=P\_{n+1}\\) is the new largest available prime.

The mixed semiprimes with largest prime factor \\(q\\) and a strictly smaller LPF are exactly

\\[ \boxed{ P_1q,\ P_2q,\ldots,P_nq. } \\]

Their number is

\\[ \boxed{n.} \\]

Adding the prime square \\(q^2\\) gives \\(n+1\\) semiprime species with GPF \\(q\\), counting the square separately.

This is an exact combinatorial identity at every prime stage.

It provides the new generator's semiprime creation count.

For LPF ownership, the mixed products retain their smaller first owners, while \\(q^2\\) introduces the new \\(q\\)-owner square frontier.

This reconciles the semiprime-generation rule with the next-prime first-owner rule.

## Version 12 — The new-prime Goldbach midpoint-activation rule

ExactGapSaturationTesting / October 24 mathematical foundations

Here the next prime generates new possible Goldbach representations and changes which midpoint positions have been covered.

The source uses the odd primes

\\[ Q_1=3,\quad Q_2=5,\ldots,Q_j. \\]

When \\(Q\_{j+1}\\) is introduced, its midpoint-generation wave is

\\[ \boxed{ B\_{j+1} = \left\\{ \frac{Q\_{j+1}+Q_i}{2}:1\le i\le j+1 \right\\}. } \\]

Consequently,

\\[ \boxed{|B\_{j+1}|=j+1.} \\]

Let \\(C_j\\) be the cumulative set of midpoints covered by the first \\(j\\) odd-prime sources.

Define

\\[ A\_{j+1}=|B\_{j+1}\setminus C_j| \\]

and

\\[ O\_{j+1}=|B\_{j+1}\cap C_j|. \\]

Then

\\[ \boxed{A\_{j+1}+O\_{j+1}=j+1.} \\]

And the cumulative coverage satisfies

\\[ \boxed{|C\_{j+1}|=|C_j|+A\_{j+1}.} \\]

The overlap count records multiple Goldbach representations at already-covered midpoints, while the activation count records newly covered midpoint values.

The same research provides the exact coverage-deficit transition

\\[ \boxed{ D\_{j+1}-D_j = (Q\_{j+1}-Q_j)-(j+1)+O\_{j+1}, } \\]

under its indexed saturation-deficit convention.

This version is especially important for your historical \\(K\_{\min}\\), \\(K\_{\max}\\), Extremis and continuance research.

It describes what the next prime contributes to the coverage of even-number targets, rather than only which composite integers it creates.

## Version 13 — The consecutive-prime-anchor continuance rule

Track A POST-S10-05 / ESR6

Let \\(p=P_n\\), \\(q=P\_{n+1}\\), and take a midpoint

\\[ M=p+t,\qquad 0\<t\<q-p. \\]

Since there is no prime strictly between \\(p\\) and \\(q\\), every lower-prime source \\(a\le M\\) satisfies

\\[ a\le p. \\]

Therefore every actual Goldbach radius satisfies

\\[ r=M-a\ge M-p=t. \\]

This gives the exact conditional radius floor

\\[ \boxed{ K\_{\min}(2(p+t))\ge t } \\]

whenever the witness-radius set is populated.

Equality occurs precisely when \\(p+2t\\) is prime.

There is also a signed-continuance version.

During the transitions between consecutive prime anchors, the lower-prime source alphabet remains fixed. ESR6's source-retaining transport yields

\\[ \boxed{ c\_{M+1}+L_M=c_M+G_M } \\]

for the interior transitions, with zero new lower-source entrants.

At the transition into the next prime midpoint \\(M=q\\), the diagonal witness \\(q+q\\) enters:

\\[ \boxed{ c_q+L\_{q-1} = c\_{q-1}+G\_{q-1}+1. } \\]

Here \\(L_M\\) and \\(G_M\\) are the exact native ESR6 witness losses and gains.

This rule gives an arithmetic description of how the witness population changes between successive prime anchors, including the newly introduced diagonal at the next anchor.

Source: [Consecutive Prime-Anchor Coverage and ESR6 Turnover](https://drive.google.com/file/d/11yHs2PTH1x1uIgh-VUJodZeVy9qsoOockZPxVWSe9qA/view?utm_source=chatgpt.com).

## Version 14 — The \\(P\_{n+1}\\) Burau and signed gap-coalescence rule

Step22_InfinitePrimorialBurauContinuance / Step24

This is the geometric-gap version.

Let the existing primorial stage have cyclic gap list

\\[ d_1,d_2,\ldots,d_s, \qquad \sum_i d_i=W_n. \\]

Before the next-prime strikes, replicate the list \\(q=P\_{n+1}\\) times.

The resulting span is

\\[ \boxed{qW_n=W\_{n+1}.} \\]

The new prime's strikes delete selected positions and merge their neighboring gaps.

For one local gap merger,

\\[ d_a,d_b\longmapsto d_a+d_b. \\]

The total distance is conserved:

\\[ \boxed{ d_a+d_b=\text{original total span}. } \\]

But the quadratic gap energy changes by

\\[ \boxed{ (d_a+d_b)^2-d_a^2-d_b^2 =2d_ad_b. } \\]

The current Step22 source proves the general coalescence-schedule span and energy identities.

Step24 additionally handles cyclic wrap-around boundary coalescence.

This is a separate \\(P\_{n+1}\\) rule because it explains how adding a prime changes the exact spacing between surviving modular positions.

The mathematical gap/energy identities are formalized for supplied strike schedules. Applying them to a physical Goldbach carrier requires the schedule to be derived from actual modular strikes and first-owner membership.

That physical schedule is the connection to our signed gap-placement research.

## Version 15 — The higher-prime return and residual-owner rule

October 7 Multi-Prime Return research

The historical next-prime-cycle work found that once the complete \\(q=P\_{n+1}\\) owner mask has been separated, the residual difference between two same-phase Wave segments is attributable to higher prime layers and the changing square frontier.

For two segment indices

\\[ X,\qquad X+q, \\]

the \\(q\\)-strike mask is identical.

However, a higher prime \\(\ell>q\\) generally has its own return clock.

For a fixed full Prefix slot, its phase repeats after \\(\ell\\) segment steps, provided \\(\ell\\) is coprime to the factorial anchor.

Simultaneous recurrence of several distinct prime phases is governed by their least common multiple:

\\[ \boxed{ T=\operatorname{lcm}(q_1,\ldots,q_k). } \\]

For distinct prime generators this is their product.

The historical multi-prime return research therefore separates:

\\[ \boxed{ \text{Next-prime return} + \text{higher-prime return hierarchy} + \text{square-frontier activations}. } \\]

The October 7 audit reported substantial finite reductions in normalized residual prime and twin-pair drift after aligning and subtracting the next-prime layer.

Those are finite observations. The exact recurrence of individual modular owner masks is arithmetically valid for every cycle.

## Version 16 — The adaptive first-unshielded-prime rule

Track A POST-S10-03

This is a closely related rule, with a different definition of the active next prime.

For a fixed even target \\(E=2M\\), define

\\[ \boxed{ q_E=\min\\{q:q\text{ prime},\ q\nmid E\\}. } \\]

This is the least prime absent from the target's prime-divisor support.

For an actual upper prime candidate \\(g>M\\), its lower complement is

\\[ x=2M-g. \\]

The Track A source derives that if \\(x\\) is composite, then

\\[ \boxed{\operatorname{LPF}(x)\ge q_E.} \\]

Consequently, when

\\[ \boxed{x\<q_E^2,} \\]

the lower complement is prime.

This is an exact target-specific shield-frontier rule.

It differs from the fixed \\(P\_{n+1}\\) rule: \\(q_E\\) depends on the target \\(E\\), while \\(P\_{n+1}\\) depends on the selected prime-generator stage.

The two coincide in cases where the target is divisible by every prime through \\(P_n\\), and the first missing prime is \\(P\_{n+1}\\).

Source: [First Missing Prime, Exact Shield Frontier and Physical Tail](https://drive.google.com/file/d/1SL-IUG9mZeSMJQtgon5VCxu8fFcXG2eZGOmJoQTGk30/view?utm_source=chatgpt.com).

## Version 17 — The Fibonacci-indexed \\(P\_{n+1}\\) phase rule

New derived crosswalk from the indexed Fibonacci research

This final version is a synthesis of the existing next-prime and Fibonacci arithmetic, rather than a separately named historical theorem.

Let \\(q=P\_{n+1}\\), and independently let \\(k\\) be a Fibonacci index:

\\[ M=F_k. \\]

The two reflected \\(q\\)-strike phases coincide exactly when

\\[ q\mid M. \\]

Using rank of apparition \\(z(q)\\),

\\[ \boxed{ q\mid F_k \iff z(q)\mid k. } \\]

Therefore,

\\[ \boxed{ \omega_q(F_k)= \begin{cases} 1,&z(q)\mid k,\\\ 2,&z(q)\nmid k. \end{cases}} \\]

This gives an exact index-controlled choice between the \\(q-1\\) and \\(q-2\\) raw radius rules.

There is also a temporal version.

From midpoint \\(F_k\\) to \\(F\_{k+1}\\), a retained lower source's upper endpoint advances by

\\[ 2F\_{k-1}. \\]

Thus the same odd prime \\(q\\) can strike that source at both times only when

\\[ \boxed{z(q)\mid k-1.} \\]

This creates two related index clocks:

- \\(z(q)\mid k\\): midpoint in-phase locking.
- \\(z(q)\mid k-1\\): same-prime temporal strike persistence.

Because consecutive Fibonacci values are coprime, the two activation conditions are mutually exclusive for a given prime \\(q\\).

This appears particularly useful for connecting the historical next-prime Flicker rules to ESR6 signed turnover.

## Consolidated comparison

The rules have distinct purposes.

| Version                 | Mathematical object                 | Main result                                                      |
| ----------------------- | ----------------------------------- | ---------------------------------------------------------------- |
| 1. Prime discovery      | Prime Signature                     | First permitted offset gives \\(P\_{n+1}\\)                      |
| 2. Prefix recurrence    | Modular generator                   | Replicate \\(q\\) copies; remove one per old state               |
| 3. Factorial clock      | Wave segment                        | One strike phase in each \\(q\\)-cycle                           |
| 4. First ownership      | LPF                                 | Proper next-prime strike has owner \\(q\\)                       |
| 5. Square frontier      | Prime certification                 | Old Prefix is complete below \\(q^2\\)                           |
| 6. Mirrored Goldbach    | Radius \\(r\\)                      | \\(q-1\\) or \\(q-2\\) permitted raw phases                      |
| 7. Catalan sign         | Mod-4 character                     | Alternating phase and \\(2qW\\) signed period                    |
| 8. Lighthouse           | Factorial/primorial                 | Phase rotation followed by phase lock                            |
| 9. Flicker root         | Transported radius                  | Opposing modular-inverse strike roots                            |
| 10. Prime powers        | Exact Species                       | \\(q^e\\) placement and cofactor evolution                       |
| 11. GPF semiprimes      | Factor construction                 | \\(n\\) mixed semiprimes plus square \\(q^2\\)                   |
| 12. Midpoint saturation | Goldbach coverage                   | \\(A\_{j+1}+O\_{j+1}=j+1\\)                                      |
| 13. Prime anchors       | \\(K\_{\min}\\), ESR6               | Radius floor, signed gains/losses and new diagonal               |
| 14. Burau gaps          | Gap procession                      | Exact span and coalescence-energy conservation                   |
| 15. Multi-prime return  | Higher-owner phases                 | Simultaneous phase-return hierarchy                              |
| 16. Adaptive shield     | Target-specific first missing prime | Prime-complement certification below \\(q_E^2\\)                 |
| 17. Fibonacci-indexed   | Index-phase coupling                | \\(z(q)\mid k\\) or \\(z(q)\mid k-1\\) determines distinct locks |

## What has been formally established?

The source evidence separates into three categories.

Exact arithmetic and source-level Lean declarations: The Prefix recurrence, periodic divisibility, first-owner theorem, square-window theorem, Flicker-root identities, cyclic phase invariance, gap coalescence identities, and several finite-set population recurrences have direct Lean source implementations. Their statements and proof bodies were inspected in the current kernel; I have not performed a fresh compilation of the complete snapshot in this review.

Historical finite audits: The October 7 Next-Prime Cycle checks, Catalan CF07/CF08 measurements, finite midpoint saturation tests, and selected continuation experiments provide independent bounded checkpoints.

Remaining quantitative research: Turning the stage recurrences into a target-uniform strict Goldbach survivor bound requires actual physical clipping, all active first-owner strikes, prime-self restoration, and a positive placement margin. In particular, Step22's conditional survivor-budget theorem receives the strict segment inequality as a hypothesis.

## Which versions matter most for our present proof?

I would combine five of the existing structures:

\\[ \boxed{ \begin{gathered} \text{V2: Exact Prefix recurrence}\\\ \downarrow\\\ \text{V6: Two-sided }P\_{n+1}\text{ radius phases}\\\ \downarrow\\\ \text{V4 + V5: First ownership and square onset}\\\ \downarrow\\\ \text{V9 + V14: Flicker-root transport and gap coalescence}\\\ \downarrow\\\ \text{V13: ESR6 signed witness turnover}. \end{gathered}} \\]

Then use V17, the Fibonacci index, to supply additional restrictions on the phase and temporal-owner intersections.

The crucial relationship is that the new prime \\(P\_{n+1}\\) determines an exact modular strike schedule, the first-owner machinery determines which of those strikes are actual physical obstructions, and the gap/ESR6 machinery determines their effects on the candidate and witness populations.

The most promising integration is a unified \\(P\_{n+1}\\) stage certificate carrying five fields: full Prefix slot, next-prime strike phase, proper LPF owner, resulting Exact Gap transition, and signed witness turnover. That would let the developer connect these historical versions to one common arithmetic event without losing their distinctions.

This review was read-only. No Lean or research files were changed.

