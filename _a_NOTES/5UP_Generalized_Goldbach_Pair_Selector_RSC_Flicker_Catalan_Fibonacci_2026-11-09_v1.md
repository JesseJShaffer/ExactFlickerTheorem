# 5UP — Generalized Goldbach Pair Formula: Exact Selection and Quantified Existence

Date: 2026-11-09. Version: 1.0.

Inputs reviewed: the attached `Exact Flicker Conversation.md`, `For E 2 246.txt`, and `5UP_Catalan_Weights_Exact_Pseudo_Species_and_Gaps_2026-11-09_v1.md`, together with the Fibonacci gear equations derived in the current conversation.

**Established scope of this derivation:** for every even E>=4, the equations below give an exact finite selector for every unordered Goldbach pair, a first-pair extraction rule with an explicit success flag, and equivalent ordinary, species, and Catalan-weighted coefficients. The all-even existence assertion is the further quantified theorem N(E)>=1 for every even E>=4. A proof of that inequality from the target-specific placement bounds would make the first-pair rule a total Goldbach construction on this domain. The E=2246 calculation below evaluates the selector completely and proves existence at that target.

## 1. One full-domain physical carrier

Let E=2M>=4 and use

\[
\mathcal A_E=\{a\in\mathbb Z:2\le a\le M\},\qquad b=E-a.
\]

Both endpoints are at least two. Each unordered prime pair has exactly one representative with a<=b, including a=b when M is prime. For E>=6 all represented prime pairs have odd endpoints, so the same prime-pair count is obtained on

\[
\mathcal A_E^{\mathrm{odd}}=\{a:3\le a\le M,\ a\text{ odd}\}.
\]

The target E=4 is represented by (2,2) on the full carrier. This construction uses every M>=2.

## 2. Exact RSC prime projection

For any n>=2 use the actual canonical factorization

\[
n=R(n)S(n)^2C(n)^3,\qquad
\Omega(n)=k(n)+2B(n)+3\ell(n).
\]

Define

\[
\boxed{\Pi(n)=[\Omega(n)=1]
=[(k,j,\ell,s;B)(n)=(1,0,0,0;0)].}
\]

This is exactly the prime indicator. Proof: the unique factorization of n>=2 has at least one prime factor counted with multiplicity; its total multiplicity is one precisely when n itself is prime. The unit is outside this carrier.

For a in A_E put

\[
\boxed{D_E(a)=\Omega(a)+\Omega(E-a),\qquad
J_E(a)=[D_E(a)=2]=\Pi(a)\Pi(E-a).}
\]

The equality follows because both endpoint multiplicities are positive integers. Thus the generalized exact pair set is

\[
\boxed{\operatorname{GP}(E)=\{(a,E-a):a\in\mathcal A_E,\ J_E(a)=1\}.}
\]

Expanded entirely in indexed RSC coordinates,

\[
\boxed{J_E(a)=
\left[k(a)+k(E-a)+2\bigl(B(a)+B(E-a)\bigr)
+3\bigl(\ell(a)+\ell(E-a)\bigr)=2\right].}
\]

Pseudo-rank projections can organize these same source rows; the full indexed prime state above selects the prime endpoints within them.

## 3. Finite Flicker/pulse realization

Let Q=floor(sqrt(E-2)), with prime sources q<=Q supplied by the existing arithmetic prime generator. Define the integer divisibility pulse

\[
B_q(n)=\left\lfloor\frac n q\right\rfloor
-\left\lfloor\frac{n-1}q\right\rfloor=[q\mid n].
\]

For 2<=n<=E-2,

\[
\boxed{\Pi(n)=\prod_{\substack{q\le Q\\q\text{ prime}}}
\left(1-[q^2\le n]B_q(n)\right).}
\]

The factor q^2<=n retains the exact square-onset condition and the prime-self endpoint. Every composite n has a least prime factor q<=sqrt(n), which makes one factor zero. Every prime n has all factors one. The finite complete source horizon Q therefore proves the equality with the RSC prime projection.

Consequently,

\[
\boxed{J_E(a)=\prod_{\substack{q\le Q\\q\text{ prime}}}
\left(1-[q^2\le a]B_q(a)\right)
\left(1-[q^2\le E-a]B_q(E-a)\right).}
\]

This is a finite arithmetic formula at every admitted target. The exact-exponent pulses V_(q,e)=D_(q,e)-D_(q,e+1) and the RSC registers in the Flicker attachment evaluate the same underlying source signatures. Orthogonal depth bands reconstruct the pulses by the attachment's exact reconstruction identity.

## 4. Generalized deterministic first-pair extraction

Order the lower endpoints a=2,...,M and define

\[
\boxed{W_E(a)=J_E(a)\prod_{b=2}^{a-1}(1-J_E(b)).}
\]

At most one W_E(a) equals one. It equals one at the smallest lower endpoint of a represented prime pair. Define the success flag

\[
\boxed{S(E)=1-\prod_{a=2}^M(1-J_E(a))
=\sum_{a=2}^M W_E(a).}
\]

The arithmetic output coordinates are

\[
\boxed{p(E)=\sum_{a=2}^M aW_E(a),\qquad
q(E)=\sum_{a=2}^M(E-a)W_E(a).}
\]

They satisfy, for every even E>=4,

\[
\boxed{p(E)+q(E)=E\,S(E).}
\]

When S(E)=1 the output is the selected Goldbach pair. When S(E)=0 the two arithmetic outputs are zero. This explicit flag makes the pair-extraction formula and its domain of success fully specified.

The unconditional all-even existence theorem sought by the project is exactly

\[
\boxed{\forall E\ge4,\quad E\equiv0\pmod2\Longrightarrow S(E)=1.}
\]

The selection and reconstruction identities above hold at every target independently of this additional quantified positivity assertion.

## 5. Ordinary and species generating-function coefficients

The native depth polynomial is

\[
\mathcal Z_E(t)=\sum_{a=2}^M t^{D_E(a)},\qquad
\boxed{N(E)=[t^2]\mathcal Z_E(t)=\sum_{a=2}^M J_E(a).}
\]

Every monomial retains the exact combined endpoint depth. The indexed species generating function refines this polynomial with the individual RSC coordinates and actual source identities.

For the physical prime-position polynomial

\[
P_E(x)=\sum_{n=2}^{E-2}\Pi(n)x^n,
\]

the ordered and unordered counts satisfy

\[
\boxed{N(E)=\frac{[x^E]P_E(x)^2+\Pi(M)}2.}
\]

Distinct pairs contribute twice to the ordered coefficient; the diagonal contributes once. The Pi(M) correction produces one copy of every unordered pair.

The exact equivalent existence conditions are N(E)>=1, S(E)=1, and positivity of the corresponding prime-pair coefficient. The all-even proof requires this positive coefficient at every target.

## 6. Exact species upper-count binding

For E>=6, let L_E={a in A_E^odd:Pi(a)=1}. For each of the twelve composite global species tau, define the actual reflected cell

\[
\mathcal B_\tau(E)=\{a\in L_E:\operatorname{Species}(E-a)=\tau\}.
\]

The source-prime rows partition into prime complements and these disjoint composite-species cells. Hence

\[
\boxed{N(E)=|L_E|-\sum_{\tau\ \mathrm{composite}}|\mathcal B_\tau(E)|.}
\]

Any proved upper quotas U_tau(E) for these same clipped cells therefore give

\[
N(E)\ge |L_E|-\sum_\tau U_\tau(E).
\]

In particular the target-specific sufficient bound is sum U_tau(E)<=|L_E|-1. The physical source list, reflected-product restrictions, square onsets, actual species, and matched rejection credits remain attached to the cells used by such a bound.

This equation identifies precisely how the per-species upper bounds enter the pair count. The present derivation establishes the identity and the implication for any supplied valid quotas.

## 7. Catalan-weighted equivalent

For E=2M>=6, define the positive unordered pair mass

\[
\boxed{K(E)=\sum_{a\in\mathcal A_E^{\mathrm{odd}}}
\frac{J_E(a)}{a^2(E-a)^2}.}
\]

All summands are nonnegative, and K(E)>0 exactly when N(E)>0. Since a and E-a are odd,

\[
c(a)c(E-a)=\frac{(-1)^{M-1}}{a^2(E-a)^2}.
\]

For the signed prime-position polynomial

\[
C_{P,E}(x)=\sum_{\substack{3\le n\le E-3\\n\text{ odd}}}\Pi(n)c(n)x^n,
\]

one obtains

\[
\boxed{K(E)=\frac12\left(
(-1)^{M-1}[x^E]C_{P,E}(x)^2+\frac{\Pi(M)}{M^4}
\right).}
\]

Here Pi(M)/M^4 is zero when M is composite or even. The base E=4 is the direct pair (2,2). The weighted coefficient retains the same target-specific existence condition as the unweighted selector.

The global Catalan species totals in the attached weight record are the complete signed species sums. The coefficient above is their physical prime-position projection at the particular additive target E.

## 8. Fibonacci gear coordinates covering every midpoint

For every integer M>=2 there is a unique n>=3 with

\[
F_n\le M<F_{n+1}.
\]

Write

\[
\boxed{M=F_n+\delta,\qquad 0\le\delta<F_{n-1}.}
\]

For every retained lower endpoint a, the reflected value is exactly

\[
\boxed{E-a=2F_n-a+2\delta.}
\]

This covers every even target by a Fibonacci gear state and its actual integer offset. Its Flicker phase and quotient are updated by the known carry equations with increment 2delta. The pair selector becomes

\[
\boxed{J_{n,\delta}(a)=\Pi(a)\Pi(2F_n+2\delta-a).}
\]

On a three-step gear jump at the same retained offset and lower source, the reflected value advances by 4F_(n+1). Its source channels follow the persistence and conditional Lucas-escape equations in the previous companion. The complete destination prime selector evaluates the full destination source signature.

The all-target existence theorem in these coordinates is N(2F_n+2delta)>=1 for every admitted n,delta. The coordinate-cover identity and the local transport equations are established separately from that positivity assertion.

## 9. Complete evaluation at E=2246

M=1123 is prime. Therefore the diagonal pair (1123,1123) already proves existence at this target. The smallest lower-endpoint pair is (3,2243). Direct complete evaluation gives 33 unordered pairs, including that diagonal, and 32 off-diagonal pairs.

The Fibonacci coordinates are F_16=987, F_17=1597, delta=136, so M=987+136 and E-a=2F_16-a+272.

The 33 pairs are:

| Lower prime | Upper prime |
|---:|---:|
| 3 | 2243 |
| 7 | 2239 |
| 43 | 2203 |
| 67 | 2179 |
| 103 | 2143 |
| 109 | 2137 |
| 157 | 2089 |
| 163 | 2083 |
| 193 | 2053 |
| 229 | 2017 |
| 313 | 1933 |
| 367 | 1879 |
| 373 | 1873 |
| 379 | 1867 |
| 457 | 1789 |
| 463 | 1783 |
| 487 | 1759 |
| 499 | 1747 |
| 523 | 1723 |
| 547 | 1699 |
| 577 | 1669 |
| 619 | 1627 |
| 757 | 1489 |
| 787 | 1459 |
| 823 | 1423 |
| 919 | 1327 |
| 967 | 1279 |
| 997 | 1249 |
| 1009 | 1237 |
| 1033 | 1213 |
| 1093 | 1153 |
| 1117 | 1129 |
| 1123 | 1123 |

On the odd carrier 3<=a<=1123 there are 561 candidate rows. The aligned endpoint ledger is

| Lower / upper type | Rows |
|---|---:|
| Prime / prime | 33 |
| Prime / composite | 154 |
| Composite / prime | 114 |
| Composite / composite | 260 |
| Total | 561 |

Thus lower prime count=187, lower composite count=374, reflected upper prime count=147, and reflected upper composite count=414. The overlap identity is

\[
\boxed{N(2246)=561-374-414+260=33.}
\]

The 154 prime-source rows having composite upper endpoints split as follows:

| Reflected composite species | Rows |
|---|---:|
| P-B / pure P-k, k>=2 | 103 |
| P/SQ | 37 |
| P/C | 9 |
| SQ-A | 3 |
| Shared SQ-B/C-A | 1 |
| SQ/SQ | 1 |
| Total | 154 |

The species identity gives N=187-154=33. On the full integer lower carrier, the additional prime source a=2 has composite complement 2244, so the same equality is 188-155=33.

The Catalan positive mass satisfies K(2246)>=1/1123^4>0 from the diagonal alone. The first pair also contributes exactly 1/(9*2243^2)=1/45279441.

## 10. Alignment with the attached 561-row counts

The E=2246 attachment contains two 561-row selections:

1. Odd lower endpoints 1<=a<1123, including the unit row and excluding the diagonal.
2. Odd lower endpoints 3<=a<=1123, including the diagonal and starting at 3.

The second is the odd carrier used for the pair formula here. Its reflected upper endpoints run from 1123 through 2243. The attachment's disjoint upper-half census instead runs from 1125 through 2245. Passing to the reflected upper list removes the composite 2245 and includes the prime midpoint 1123, yielding 414 upper composites and 147 upper primes.

The attachment's full-range unique-integer count 789 composites+333 primes=1122 counts each integer from 3 through 2245 once. The pair-incidence ledger on the second carrier counts the prime midpoint as both endpoints of its one diagonal pair and uses the endpoint interval through 2243. These selections now have explicit endpoint rules.

## 11. Proof and verification record

The source attachments were read in full. The prime projection, exact pair criterion, deterministic selector, coefficient identities, species partition, Catalan equivalence, and Fibonacci offset cover above have direct mathematical proofs from the displayed definitions.

Independent finite verification compared the RSC depth selector, the finite proper-pulse product, and direct trial-division primality on every lower row at the even targets 4 through 500, and at 2246: 250 targets and 32,247 candidate rows. First-selection telescoping and p+q=E*S were checked on all those targets. The E=2246 pair list and its four endpoint cells were also independently enumerated. Finite verification validates the formulas on these ranges; the full-domain exact identities have the algebraic proofs above.

The further all-even nonemptiness theorem is the quantified statement in Sections 4-5. Establishing a valid positive target coefficient at every admitted Fibonacci offset, or an upper-count comparison on its actual reflected species cells sufficient for that coefficient, completes the totality proof for the pair extraction rule.
