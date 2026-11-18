# 5UP Exact Species — How We Resolved Alternate Histories

We resolved Alternate Histories by separating three things that had originally been mixed together:

1. Source identity: subscripts identify which actual prime contributes each factor.
2. LPF ordering: determines the order in which we traverse and classify the integer populations.
3. GPF ownership: determines which prime stage owns the completed integer for combinatorial counting.

The most important decision was that each integer receives one canonical Exact Species identity, even when several valid multiplication histories produce it.

We preserved those alternate histories as a separate mathematical quantity rather than counting them as additional integers.

This is the convention recorded in our Canonical Exact Species, Contributor Combinatorics, and Ordering research.

## 1. The original Alternate History problem

Consider

\\[ 7^7. \\]

We could construct this integer in multiple ways:

\\[ 7^7=7^4\cdot7^3 \\]

or

\\[ 7^7=7^2\cdot7^2\cdot7^3. \\]

Both are valid constructions.

Originally, when square, cube, and higher-composite contributors were enumerated independently, these histories could appear as separate contributions.

Our resolution was to first combine all exponents belonging to the same prime:

\\[ \boxed{7^{2+2+3}=7^7.} \\]

The canonical result is one local Exact Species:

\\[ \boxed{SQ\text{-}B/C\text{-}A[2].} \\]

The two constructions are retained in the historical derivation count.

## 2. Subscripts eliminated source ambiguity

We introduced subscripts to identify the actual prime source associated with every contribution.

For an integer

\\[ N=p_1^{e_1}p_2^{e_2}\cdots p_k^{e_k}, \qquad p_1\<p_2<\cdots\<p_k, \\]

the local subscripts \\(1,\ldots,k\\) identify the distinct prime sources in ascending order.

For example, take source \\(1=7\\) and source \\(2=11\\).

| Indexed construction | Arithmetic result     | Meaning                        |
| -------------------- | --------------------- | ------------------------------ |
| \\(SQ_1/C_1\\)       | \\(7^2\cdot7^3=7^5\\) | Same prime source              |
| \\(SQ_1/C_2\\)       | \\(7^2\cdot11^3\\)    | Different prime sources        |
| \\(SQ_1/SQ_1/C_1\\)  | \\(7^7\\)             | Three contributors, one source |
| \\(SQ_1/SQ_2/C_1\\)  | \\(7^5\cdot11^2\\)    | Cube joins source 1            |
| \\(SQ_1/SQ_2/C_2\\)  | \\(7^2\cdot11^5\\)    | Cube joins source 2            |

This resolved the ambiguity in our original `AA`, `AB`, and related naming conventions.

- `AA` records a same-source relationship.
- `AB` records a different-source relationship.
- The numeric subscripts identify exactly which contributors share sources.

One indexing distinction: local subscripts in a species expression refer to the sorted sources of that integer. \\(P(n)\\), on the other hand, is the global prime-sequence index. For example, 7 is \\(P(4)\\), but it may be source 1 in an integer whose only prime sources are 7 and 11.

The source map makes both representations unambiguous.

## 3. LPF ordering gave us one calculation traversal

Your original ordering decision was to start with the smallest prime sources:

\\[ \boxed{2,\ 3,\ 5,\ 7,\ 11,\ 13,\ldots} \\]

That is the LPF-first calculation order.

For each integer,

\\[ \boxed{ \operatorname{LPF}(N)=\min\\{p:p\mid N\\}. } \\]

For instance,

\\[ N=3^4\cdot7^7\cdot11 \\]

belongs to the LPF-3 cohort.

In an LPF-ordered calculation, we encounter its first source at 3, then its next source at 7, and finally its largest source at 11.

This makes the calculation order deterministic.

For any two integers \\(a,b>1\\),

\\[ \boxed{ \operatorname{LPF}(ab) =\min(\operatorname{LPF}(a),\operatorname{LPF}(b)). } \\]

Consequently, adding another prime-source contributor cannot create an ambiguity about the least prime factor of the finished product.

In the physical 5UP Wave, LPF has an additional role: for a composite integer, it identifies the unique first proper prime obstruction.

## 4. GPF ownership gave us one combinatorial stage

The separate combinatorial decision was that the completed product belongs to its greatest prime factor.

\\[ \boxed{ \operatorname{GPF}(N)=\max\\{p:p\mid N\\}. } \\]

For

\\[ N=3^4\cdot7^7\cdot11, \\]

we have

\\[ \operatorname{LPF}(N)=3,\qquad \operatorname{GPF}(N)=11. \\]

The integer is traversed in the LPF-3 population, but its combinatorial construction belongs to the GPF-11 stage.

Why does this matter?

When counting the GPF-11 population, only primes at most 11 are eligible:

\\[ \\{2,3,5,7,11\\}. \\]

For odd Catalan contributors, the available alphabet is

\\[ \\{3,5,7,11\\}. \\]

Every construction involving a greatest prime of 11 is counted at that stage. When the next prime, 13, is introduced, only constructions whose greatest prime is 13 enter the new stage.

Thus the GPF stages form a disjoint partition:

\\[ \boxed{ \mathbb N\_{>1} =\bigsqcup\_{\substack{g\\\g\text{ prime}}} \\{N:\operatorname{GPF}(N)=g\\}. } \\]

The GPF-11 shell includes arbitrarily large powers of 11 and products of smaller eligible primes, so GPF ownership is a prime-source boundary rather than a fixed numerical-size boundary.

This is what you meant by GPF ownership allowing the combinatorics to be calculated from \\(P(n)\\) downward, while LPF ordering projects forward through the integers.

## 5. Normalize the exponents before counting

For every prime source \\(p\\), let

\\[ e=v_p(N). \\]

Our canonical rule assigns exactly one local exponent classification:

\\[ \boxed{ (a,b,c)= \begin{cases} (1,0,0),&e=1,\\\ (0,e/2,0),&e\ge2\text{ even},\\\ (0,(e-3)/2,1),&e\ge3\text{ odd}. \end{cases} } \\]

Therefore,

\\[ \boxed{e=a+2b+3c.} \\]

This reconstructs the familiar

\\[ \boxed{N=RS^2C^3} \\]

using the normalized source contributions.

The uniqueness follows from the Fundamental Theorem of Arithmetic: every prime has one exponent, and every exponent belongs to one of these cases.

So if a source appears in five independently generated factors, we add their exponents before assigning its final Exact Species.

## 6. We retained Alternate History counts separately

Our later D5/D6 research added a second ledger measuring derivation multiplicity.

Under the agreed unordered square-block grouping grammar, let \\(\operatorname{part}(k)\\) denote the integer partition function.

For an exponent \\(e\\), define the number of square blocks:

\\[ b(e)= \begin{cases} 0,&e=0\text{ or }1,\\\ e/2,&e\ge2\text{ even},\\\ (e-3)/2,&e\ge3\text{ odd}. \end{cases} \\]

The local historical multiplicity is

\\[ \boxed{ h_p(e)=\operatorname{part}(b(e)). } \\]

Examples:

| Prime exponent | Canonical species | Histories |
| -------------- | ----------------- | --------- |
| \\(p^2\\)      | SQ-A              | 1         |
| \\(p^3\\)      | C-A               | 1         |
| \\(p^4\\)      | SQ-B[2]           | 2         |
| \\(p^5\\)      | SQ-A/C-A          | 1         |
| \\(p^6\\)      | SQ-B[3]           | 3         |
| \\(p^7\\)      | SQ-B/C-A[2]       | 2         |

For an integer with multiple prime sources, the histories multiply:

\\[ \boxed{ H(N)=\prod\_{p\mid N}h_p(v_p(N)). } \\]

For example,

\\[ N=3^4\cdot7^7\cdot11 \\]

has

\\[ H(N)=2\cdot2\cdot1=4. \\]

So our records contain:

Canonical integers

# 1

Construction histories

# 4

Surplus histories

# 3

In general,

\\[ \boxed{\text{Surplus}(N)=H(N)-1.} \\]

Our LPF-ordered telescoping also allocates that surplus by source:

\\[ \boxed{ H(N)-1= \sum\_{i=1}^{k} (h_i-1)\prod\_{j\<i}h_j, \quad p_1<\cdots\<p_k. } \\]

In this example, the source at 3 contributes one surplus history, the source at 7 contributes two, and source 11 contributes zero.

This gives a reproducible attribution of alternate-history surplus without changing which GPF stage owns the integer.

## 7. How the combined ownership eliminates duplicate counting

The complete canonical key can be defined as

\\[ \boxed{ \mathcal K(N)= \left( \operatorname{GPF}(N), \operatorname{LPF}(N), ((p_1,e_1),\ldots,(p_k,e_k)) \right). } \\]

The Exact Species names are then derived from the exponent vector.

For the running example:

| Field                             | Canonical value             |
| --------------------------------- | --------------------------- |
| Integer                           | \\(3^4\cdot7^7\cdot11\\)    |
| LPF calculation cohort            | 3                           |
| GPF combinatorial owner           | 11                          |
| Ordered sources                   | \\(3,7,11\\)                |
| Exponent vector                   | \\((4,7,1)\\)               |
| Exact Species                     | SQ-B[2] / SQ-B/C-A[2] / P-A |
| Historical multiplicity           | 4                           |
| Canonical population contribution | 1                           |

The GPF shell is counted once. The LPF traversal locates that integer once inside the shell. The ordered exponent map specifies its Exact Species once.

For Catalan's constant, that integer contributes exactly

\\[ \boxed{ \frac{\chi_4(N)}{N^2} } \\]

to the canonical series, independently of its four construction histories.

A separate history-weighted series could use \\(H(N)\chi_4(N)/N^2\\), but that would be explicitly labeled as a different arithmetic observable.

## The central result

We resolved Alternate Histories through canonicalization rather than discarding their information:

\\[ \boxed{ \begin{gathered} \text{Source-indexed contributors}\\\ \downarrow\\\ \text{Combine exponents sharing a prime}\\\ \downarrow\\\ \text{Order distinct prime sources by LPF}\\\ \downarrow\\\ \text{Assign one canonical Exact Species}\\\ \downarrow\\\ \text{Assign the completed product to its GPF stage}\\\ \downarrow\\\ \text{Record alternate histories separately} \end{gathered} } \\]

This was particularly important for the Wave Segment Generator because a prime's obstruction phase may repeat while the higher-exponent and mixed-species composition of the physical integers changes.

The invariant we preserve is:

\\[ \boxed{ \text{One integer} \\;\longleftrightarrow\\; \text{One ordered prime-exponent signature} \\;\longleftrightarrow\\; \text{One LPF/GPF owner pair}. } \\]

That is the mathematical basis for combining our prime arithmetic generator, Exact Species generating functions, and physical Prefix/Wave construction without duplicate species contributions.

The relevant distinction for the developer is that canonical population count, construction-history multiplicity, and physical first-owner strike count are three separate quantities. Each has its own exact definition, and the generating function should preserve all three.
