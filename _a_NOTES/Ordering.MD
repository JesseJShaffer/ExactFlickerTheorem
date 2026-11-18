We can establish a canonical ordering, source-subscript convention, and Exact Species naming system that gives every positive integer exactly one species representation, with no alternate construction histories counted as additional contributions.

This follows the ordering principles already established in our Catalan research:

- LPF: forward placement and traversal along the number line.
- GPF: combinatorial ownership and prime-source construction stage.
- Subscripts: identify actual prime sources; equal subscripts mean the same prime.
- Canonical normalization: all exponents belonging to the same prime are combined before assigning a species name.

## 1. Canonical ordering of prime sources

For any positive integer \\(N>1\\), write its unique prime factorization as

\\[ \boxed{ N=p_1^{e_1}p_2^{e_2}\cdots p_k^{e_k}, \qquad p_1\<p_2<\cdots\<p_k. } \\]

The source indices \\(1,\ldots,k\\) refer to these actual primes in ascending order.

Consequently,

\\[ \boxed{\operatorname{LPF}(N)=p_1,\qquad \operatorname{GPF}(N)=p_k.} \\]

For example,

\\[ N=3\cdot5^2\cdot7^5\cdot11^3 \\]

has the source map

\\[ 1\mapsto3,\quad2\mapsto5,\quad3\mapsto7,\quad4\mapsto11. \\]

For the Catalan series we use odd sources, beginning with 3. The full 5UP integer classification can also include prime 2.

Counting convention: Assign each integer to its GPF stage. Within a GPF stage, identify its LPF cohort. Write its contributing sources in ascending prime order. This separates combinatorial ownership from forward number-line placement.

## 2. Exact local species names

For each source prime \\(p_i\\), the exponent \\(e_i\\) determines its canonical species.

| Exponent               | Canonical name          | Indexed notation                     |
| ---------------------- | ----------------------- | ------------------------------------ |
| \\(e_i=1\\)            | P-A                     | \\(P_i\\)                            |
| \\(e_i=2\\)            | SQ-A                    | \\(SQ\text{-}A_i\\)                  |
| \\(e_i=3\\)            | C-A                     | \\(C\text{-}A_i\\)                   |
| \\(e_i=2b,\ b\ge2\\)   | SQ-B, depth \\(b\\)     | \\(SQ\text{-}B_i[b]\\)               |
| \\(e_i=5\\)            | SQ-A/C-A, shared source | \\((SQ\text{-}A/C\text{-}A)\_i\\)    |
| \\(e_i=2b+3,\ b\ge2\\) | SQ-B/C-A, depth \\(b\\) | \\((SQ\text{-}B/C\text{-}A)\_i[b]\\) |

The square-block depth \\(b\\) is retained as part of the name. This distinguishes \\(p^4\\), \\(p^6\\), \\(p^8\\), etc., without introducing additional species families.

An absent prime has exponent zero and contributes the local identity \\(1\\). The global multiplicative identity \\(N=1\\) is represented by the empty source list.

## 3. Subscript rules: same source versus distinct sources

The subscript is a source identifier, rather than a separate multiplication counter.

Example: source map \\(1\mapsto7,\ 2\mapsto11\\)

Same source

\\[ SQ_1/C_1 \\]

\\[ 7^2\cdot7^3=7^5 \\]

Normalize to one SQ-A/C-A source at exponent 5.

Different sources

\\[ SQ_1/C_2 \\]

\\[ 7^2\cdot11^3 \\]

Retain two distinct source species.

The existing historical shorthand can remain as a relational annotation:

- `SQ/C-AA`: square and cube share the same actual prime source.
- `SQ/C-AB`: square and cube use different prime sources.

The actual indexed source map is authoritative. These relational A/B suffixes are separate from the local species names SQ-A, SQ-B, and C-A.

## 4. Elimination of alternate construction histories

The normalization rule is:

\\[ \boxed{ \text{Group every contribution by its actual prime source, sum its exponents, then classify once.} } \\]

For example, all of the following constructions produce \\(7^7\\):

\\[ 7^4\cdot7^3,\qquad 7^2\cdot7^2\cdot7^3,\qquad 7^7. \\]

They all receive one canonical species identity:

\\[ \boxed{(SQ\text{-}B/C\text{-}A)\_1[2],\qquad p_1=7.} \\]

Similarly, \\(p\cdot p^2=p^3\\) is classified as C-A, and \\(p^3\cdot p^3=p^6\\) is classified as SQ-B with depth 3.

Thus the canonical construction never counts one integer multiple times because of the way its factors were grouped.

Historical construction multiplicities may be stored in a separate research ledger, but they do not change the canonical integer contribution.

## 5. Canonical reconstruction

For each exponent \\(e_i\\), assign exactly one triple \\((a_i,b_i,c_i)\\):

\\[ (a_i,b_i,c_i)= \begin{cases} (1,0,0),&e_i=1,\\\ (0,e_i/2,0),&e_i\ge2\text{ even},\\\ (0,(e_i-3)/2,1),&e_i\ge3\text{ odd}. \end{cases} \\]

Then

\\[ e_i=a_i+2b_i+3c_i. \\]

Set

\\[ R=\prod_i p_i^{a_i},\qquad S=\prod_i p_i^{b_i},\qquad C=\prod_i p_i^{c_i}. \\]

This gives

\\[ \boxed{N=RS^2C^3.} \\]

The prime factorization determines every \\((a_i,b_i,c_i)\\) uniquely under these rules. Both \\(R\\) and \\(C\\) are squarefree, and \\(R\\) is coprime to \\(SC\\); \\(S\\) and \\(C\\) may share a prime when that source contains a square backbone and cube correction.

## 6. A unique species signature for every integer

Define

\\[ \boxed{ \operatorname{Spec}(N) = \bigl((p_1,\tau(e_1),b_1,c_1),\ldots, (p_k,\tau(e_k),b_k,c_k)\bigr), } \\]

where \\(\tau(e_i)\\) is the local canonical species name.

For example:

\\[ N=3\cdot5^2\cdot7^5\cdot11^3 \\]

has the canonical indexed representation

\\[ \boxed{ P_1/SQ\text{-}A_2/(SQ\text{-}A/C\text{-}A)\_3/C\text{-}A_4. } \\]

Its source map and exponents are retained, so there is only one integer corresponding to the complete signature.

P-B is then the aggregate name for signatures containing at least two P-A sources and no other source families. Semiprimes are similarly an aggregate population: \\(pq\\) with \\(p\<q\\) belongs to the P/P class, while \\(p^2\\) belongs to SQ-A.

## 7. Apply the convention to the Catalan power series

Define the canonical local-species marker \\(u\_{\tau(e)}\\). Then the complete marked integer-indexed power series is

\\[ \boxed{ \mathcal F(x;\mathbf u)= \sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N \prod\_{i=1}^{k(N)}u\_{\tau(e_i)}. } \\]

The empty product for \\(N=1\\) equals 1.

Every integer contributes exactly one term because its sorted prime-exponent signature is unique.

For the corresponding Dirichlet generating function, replace \\(x^N/N^2\\) with \\(1/N^s\\):

\\[ \boxed{ \mathcal D(s;\mathbf u)= \prod\_{p>2} \left( 1+\sum\_{e\ge1} u\_{\tau(e)} \frac{\chi_4(p)^e}{p^{es}} \right). } \\]

These are two views of the same canonical species system. They keep the underlying integers and exponent identities exact, while allowing coefficients to be extracted by source family, depth, LPF, or GPF.

Setting every marker to 1 gives

\\[ \mathcal F(1;\mathbf1)=\mathcal D(2;\mathbf1) =\boxed{G}. \\]

### Final canonical convention

Prime sources are sorted by value, subscripts identify those sources, equal-source exponents are normalized before naming, and GPF owns the combinatorial count while LPF determines the forward placement.

This gives one canonical signature and one Catalan contribution per odd positive integer, for every exponent depth and every combination of Exact Species.
