# Batch 103 — Uniform CRT Physical-Prefix Capacity and Constructive Adaptive Cutoff

**Project:** 5UP-MUR-Space, Goldbach V69 capacity/Tracks BC–F. **Date:** 2026-10-16. **Status:** Exact universal structural lemmas plus independently checked finite experiments; **no universal Goldbach proof/disproof**. Original source files remain read-only.

## Project mission and scope

The primary objective is to settle the strong/binary Goldbach conjecture for **all even E>=4**, by either an unconditional proof or a verified counterexample, or an unconditional high-range theorem plus a rigorous finite-complement verification. 5UP geometry (Unit/Squares/Inverse/Modular and mirror/coset processions), MUR mass summing, least/greatest prime-factor owner assignment, CRT, primorial phase transfer, V69 capacity and Lean Tracks A/B/C/BC/F are the project framework. Batch 103 narrows to **BC/F compensated CRT capacity** and cannot be treated as the complete project. Twin-prime and prime-gap research are supporting or secondary objectives.

Evidence requirements: exact arithmetic and proof when claimed; finite data clearly labeled finite; independent implementations/cross-checks; 50 numbered research findings and Lean-facing handoff; resource-budgeted reproducible scripts; no alterations to existing source objects; new files in versioned ProjectReview batches. Baseline E=4=2+2 requires a separate final-case theorem.

## Scope of the physical mathematical carrier

Fix even E>=6, z=ceil(E^(1/3)), H=floor(sqrt(E-3)), Q={q prime:z<q<=H}. The half-carrier is A_E={a odd : z<a<=E/2}, with b=E-a odd. S_c for 0<=c<=z consists of pairs whose endpoints avoid all prime divisors p<=c. Distinct proper tail prime hits are q|d, q<d and q in Q. Each endpoint tail depth is <=2; joint depth h<=4.

For the complete small-sieved carrier, T=|S_z|, I_j=sum choose(h,j), L2=T-I1+I2, and G is the number of **prime/prime pairs within this carrier**. Set C_c=F3_c-F4_c=N3(S_c)+3N4(S_c). The universal exact identities are

G=L2-C_z; C_c>=C_z; G>=L2-C_c.

The carrier excludes representations with the smaller prime <=z; thus G>0 implies Goldbach, but G=0 does not itself disprove Goldbach. A final universal Goldbach proof must handle these excluded representations and E=4 explicitly.

## Principal theorem 1 — isolated off-diagonal fourth-order collisions

Every h=4 pair has two distinct proper tail primes on each endpoint and therefore has the **unique** representation

  a=mqr, b=nst, a+b=E,
  z<q<r<=H, z<s<t<=H, 1<=m,n<z, m,n odd, z<a<=E/2.

Put A=qr, B=st and g=gcd(A,B). Then g|E is necessary. Divide by g and, for A!=B, invert A/g modulo B/g:

  m ≡ (E/g)*(A/g)^(-1)   (mod B/g).

Because A,B are products of two **distinct primes greater than z**, and A!=B, they share at most one prime. Consequently B/g is either a tail prime >z or a product of two such primes >z^2. Thus B/g>z and 1<=m<z leaves **at most one m for each ordered pair (A,B)**. Once m is fixed, n=(E-mA)/B is uniquely determined; retain it only when it is positive, integral, odd, below z, and physically placed with both endpoints passing small-prime filters.

This gives an exact CRT collision test without enumerating known Goldbach witnesses. If the products share one prime, that shared prime must divide E. If they are disjoint, gcd=1 and the phase modulus is B>z^2.

## Principal theorem 2 — the exceptional equal-anchor resonance is rank one

For A=B, the equation is A(m+n)=E. A necessary condition is A|E; putting K=E/A, we have **K<z** because A=qr>z^2 and E<=z^3. Moreover E is even and A is odd, so K is even. Ignoring extra small-filter restrictions, the physical odd solutions m<=n, m+n=K are exactly ceil(K/4). Filtering and properness can only decrease this number.

There is **at most one** qualifying A=qr with q,r in Q and A|E: E cannot contain three distinct prime factors exceeding z. This is not a claim that there is at most one equal-anchor *candidate*: the single eligible family can contain multiple (m,n) solutions. Diagonal solutions m=n=K/2 are counted once in physical F4, while contributing two oriented endpoint incidences to F3.

## Principal theorem 3 — universal orientation-wise CRT-prefix upper bound

For each pair q<r in Q and each physical orientation (double-tail endpoint as lower or upper), form the actual **short-prefix** set M(q,r,orientation,c) of odd multipliers 1<=m<z whose candidate endpoints are physically placed and survive the small-prime cutoff. Count the proper resonant tail incidences

  R=Σ_{m in M} Σ_{s in {q,r}} 1_{s|E and s<E-mqr}.

Each external s in Q\{q,r} can hit at most one m in this prefix by the exact root congruence m ≡ E(qr)^(-1) (mod s), because m<z<s. Meanwhile the opposite endpoint has at most two tail hits, so the total external hit count is at most min(|Q|-2, 2|M|-R). Therefore, with orientations counted separately even at the diagonal,

  F3_c <= U3(E,c) := Σ_{q<r,orientation} min(2|M|, R+|Q|-2).

This is a **genuine uniform upper bound valid for all E**, not an asymptotic or averaging heuristic. It requires counting allowed short-prefix multipliers and proper shared-prime divisibility, but does not need known Goldbach pairs or exact external-tail/fourth-order incidence. Since C_c=F3_c-F4_c<=F3_c<=U3, the independent sufficient certificate is

  L2(E)>U3(E,c)  =>  G(E)>0.

It is strictly more conservative than L2>C_c because it discards favorable fourth-order compensation and bounds external roots individually. **No all-target cutoff theorem for U3 is claimed.**

## Independent numerical audits

The newly implemented Python CRT-root engine counts F3 by external modular inverse roots and shared-prime resonance; a separate direct opposite-endpoint divisibility loop checks each root count. For E<=100000, an independently written two-anchor gcd/congruence solver computes F4. The third independent scalar trial-sieve checks the relevant small targets. Baseline reconciliation uses the archived Batch 102 direct datasets; this is stated distinctly from implementation-level independent checking.

| Audit channel | Verified result |
|---|---:|
| CRT-root/anchor audit rows | 25 |
| Exact paired-anchor F4 rows | 20 |
| Independent scalar trial-oracle fields | 64 |
| Held-out targets (preregistered fixed RNG seed) | 30 |
| Held-out target-cutoff rows | 300 |
| Held-out physical candidate-pair visits | 287,053,623 |
| New fixed-cutoff-5 failures | 10 |
| Adaptive-cutoff-rule passes | 30 / 30 |
| Total automated cross-audit assertions/checks | 1,554 |
| Unexpected ledger discrepancies | 0 |

The held-out direct scan was generated with the *previously verified Batch 102 C++ direct algorithm*, not a fresh independent algorithm. Physical scan runtime 25.42 seconds; peak RSS reported about 338 MiB in the run environment. These measurements are not hardware guarantees, and the assertion count is not 1,554 Lean proofs.

### Stricter prefix-envelope examples

| E | L2 | c | F3_c | F4_c | C_c | U3 | L2-U3 | Outcome |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 100,000 | 913 | 11 | 164 | 11 | 153 | 1,038 | -125 | Not certified by U3 |
| 100,000 | 913 | 13 | 141 | 9 | 132 | 902 | +11 | Certified by U3 |
| 1,000,000 | 6,328 | 23 | 1,367 | 91 | 1,276 | 6,778 | -450 | Not certified by U3 |
| 1,000,000 | 6,328 | 31 | 1,208 | 75 | 1,133 | 5,966 | +362 | Certified by U3 |

The first **tested** successful U3 cutoff is c=13 for E=100000 (c=11 failed), and c=31 for E=1000000 (c=23 failed). This table does not establish minimality over every possible integer c without exhaustive intermediate checking.

### Experimentally constructive (but not proved universal) cutoff

For z>=2 define the target-only test rule c(E)=min(z, nextPrime(ceil(log z))). It makes no reference to a Goldbach witness or to a searched successful cutoff. The rule was motivated by earlier data and then applied to 30 new deterministic held-out even targets with no overlap against the 27 Batch 102 source targets. All 30 have L2>C_c; in the same sample, 10 fail fixed c=5. Cutoff choices were 5 once and 7 twenty-nine times. This is **finite evidence** and not proof that the logarithmic rule succeeds for every E.

## What Batch 103 closes and what remains

Universal mathematics established: off-diagonal paired-anchor CRT uniqueness, target resonance necessary condition, rank-one equal-anchor family, exact count of odd equal-anchor pairs before filtering, exact third-order oriented root semantics, and a rigorous U3 upper envelope. Tested results: 25 new root/count rows, 20 paired-anchor congruence rows, 30 held-out targets/300 cutoffs, and finite U3 certificate examples.

Unresolved: prove a physically placed external-root upper bound **substantially tighter** than min(|Q|-2,2|M|-R), or prove a positive fourth-order correction floor, and combine it with a provable lower bound on L2 at a specifically defined c(E). The final target is L2(E)>U(E,c(E)) for all sufficiently large even E, plus a rigorously verified finite complement; mere existence of a successful cutoff remains equivalent to a restricted Goldbach statement and is not a proof.

## 50 numbered findings — mathematical / finite / falsified / provenance / handoff

#### PR-103-001 · P — Verified predecessor
Batch 102 mathematical report, Lean handoff, and ZIP source have been retained as immutable input snapshots.

#### PR-103-002 · P — Baseline chain
The mathematical closure route is the Batch 101 compensated identity, supplemented by Batch 102 multiplier-anchor physical-prefix placement.

#### PR-103-003 · P — Independent implementation distinction
The 30 held-out physical sweeps reuse the prior C++ direct scanner on new inputs; the separate Python CRT and trial-sieve oracles give implementation-level cross-checks on smaller targets.

#### PR-103-004 · M — Carrier conventions
For even E>=6, z=ceil(cuberoot(E)), H=floor(sqrt(E-3)), A_E={odd a:z<a<=E/2}, b=E-a, and S_c removes p<=c divisibility at either endpoint.

#### PR-103-005 · M — Proper tail hits
Q={q prime:z<q<=H}; an event q|d requires q<d and counts each distinct prime once.

#### PR-103-006 · M — Endpoint tail-depth bound
Each physical endpoint d<E has at most two distinct tail prime factors; three would yield d>z^3>=E.

#### PR-103-007 · M — Unique double-tail factors
For every double-tail endpoint d, the ordered tail pair q<r and the multiplier m=d/(qr) are unique.

#### PR-103-008 · M — Small multiplier prefix
The multiplier of any double-tail endpoint satisfies 1<=m<z, since qr>z^2 and d<E<=z^3.

#### PR-103-009 · M — Physical parity
Because q,r>z>=2 are odd, any d=mqr on the odd/odd carrier has m odd.

#### PR-103-010 · M — Compensated exact capacity
For every c<=z, C_c=F3_c-F4_c=N3(S_c)+3N4(S_c).

#### PR-103-011 · M — Goldbach carrier identity
For the fully small-sieved carrier G=L2-C_z; the partial cutoff gives G>=L2-C_c.

#### PR-103-012 · M — High-order double-tail structure
An h=3 candidate has endpoint depths (2,1) or (1,2); an h=4 candidate has depths (2,2).

#### PR-103-013 · M — Fourth-order Diophantine equation
Every h=4 pair gives E=m(qr)+n(st) with m,n odd and 1<=m,n<z.

#### PR-103-014 · M — Uniqueness of factor-pair assignment
Each h=4 carrier pair determines unique ordered tail-prime products A=qr and B=st; diagonal a=b remains one physical pair.

#### PR-103-015 · M — GCD divisibility obstruction
The equation mA+nB=E requires g=gcd(A,B) to divide E.

#### PR-103-016 · M — Reduced coprime coefficients
Writing A=gA1 and B=gB1 gives gcd(A1,B1)=1 and mA1+nB1=E/g.

#### PR-103-017 · M — Off-diagonal CRT phase
If A!=B, then m=(E/g)*(A1)^(-1) modulo B1, where the inverse exists modulo B1.

#### PR-103-018 · M — Off-diagonal modulus floor
For distinct products A=qr and B=st, B/g>z: the products share at most one prime and every tail prime exceeds z.

#### PR-103-019 · M — Unique off-diagonal multiplier
Because 1<=m<z<B/g, each ordered distinct product pair A,B has at most one multiplier m satisfying the equation.

#### PR-103-020 · M — Unique paired coefficient
After m is chosen, n=(E-mA)/B is unique; positivity, integrality, oddness and physical placement are checked exactly.

#### PR-103-021 · M — Disjoint-anchor branch
If A and B share no prime, g=1 and m is determined modulo the whole product B>z^2.

#### PR-103-022 · M — One-shared-prime branch
If distinct products A,B share one prime s, g=s>z and s|E is necessary; then B/g is the other tail prime.

#### PR-103-023 · M — Equal-anchor resonance
When A=B, the fourth-order equation reduces to m+n=E/A and exists only if A divides E.

#### PR-103-024 · M — At most two resonant tail primes
E has at most two distinct prime divisors greater than z, since the product of three exceeds z^3>=E.

#### PR-103-025 · M — Unique exceptional anchor family
Consequently at most one unordered double-tail prime pair A=qr in Q can divide E; equal-anchor resonance is confined to at most one family.

#### PR-103-026 · M — Resonant K prefix
If A=qr divides E, K=E/A is a positive even integer below z on the odd/odd carrier.

#### PR-103-027 · M — Resonant capacity bound
For A=B and K=E/A, the number of odd ordered m<=n with m+n=K is ceil(K/4), before additional physical or small-sieve filters.

#### PR-103-028 · M — Diagonal handling
A diagonal mA=nB=E/2 is counted once in F4, while the oriented F3 ledger counts both endpoint orientations.

#### PR-103-029 · M — Independent fourth-order enumeration
The CRT pair algorithm counts F4 by ordered physical endpoints A,B; it does not require a Goldbach prime-pair witness enumeration.

#### PR-103-030 · M — Small-prime phase
For p<=c<=z, both endpoints survive p precisely when m!=0 and m!=E*(qr)^(-1) modulo p.

#### PR-103-031 · M — One-root external event
For external s in Q excluding q,r, s|(E-mqr) specifies a unique m modulo s, giving at most one physical m<z per anchor family.

#### PR-103-032 · M — Shared-prime resonance event
When s=q or r, s|(E-mqr) iff s|E; properness s<E-mqr remains mandatory.

#### PR-103-033 · M — Oriented third moment
F3_c equals the sum of opposite-endpoint tail depths across oriented physical double-tail anchors, with diagonal orientation doubled.

#### PR-103-034 · M — Root upper envelope
For an anchor product and physical orientation with M allowed multipliers and R proper resonant hits, external hits are at most min(|Q|-2,2|M|-R).

#### PR-103-035 · M — Uniform third-moment bound
Define U3 as the sum of min(2|M|,R+|Q|-2) over all anchored orientation families; then F3_c<=U3 for all E and c.

#### PR-103-036 · M — Independent sufficient inequality
Because F4_c>=0, C_c<=F3_c<=U3, hence L2(E)>U3(E,c) implies G(E)>0 for the carrier.

#### PR-103-037 · F — CRT and direct oracle concurrence
The 25 anchor-prefix CRT rows pass external-root versus independent direct tail-hit equality; no mismatches were observed.

#### PR-103-038 · F — Separate fourth-order solver
On 20 rows at E<=100000, the reduced Diophantine congruence solver reproduces F4 exactly, including E=154 and E=182 resonance.

#### PR-103-039 · F — Independent scalar regressions
A separate scalar trial-sieve verifies 64 evaluated fields in the applicable smaller-target rows.

#### PR-103-040 · F — 100000 prefix ceiling
For E=100000, L2=913, U3 at c=11 is 1038 (insufficient), while U3 at c=13 is 902 (strict margin +11).

#### PR-103-041 · F — 1000000 prefix ceiling
For E=1000000, L2=6328, U3 at c=23 is 6778 (insufficient), while U3 at c=31 is 5966 (strict margin +362).

#### PR-103-042 · F — Held-out design
Thirty distinct even targets, sampled with fixed Random(10320261016) and excluding inherited Batch 102 targets, were specified before the physical enumeration.

#### PR-103-043 · F — Held-out physical audit
The direct C++ scanner processed 287053623 half-carrier positions across 30 targets and 300 cutoff rows; ledger checks passed.

#### PR-103-044 · X — Fixed cutoff five fails
Ten of the 30 newly held-out targets have nonpositive compensated margin at fixed cutoff five; this does not imply any Goldbach counterexample.

#### PR-103-045 · F — Deterministic candidate cutoff
The experiment c(E)=min(z,nextPrime(ceil(log z))) uses E alone, not G or a searched witness; it passes all 30 held-out targets.

#### PR-103-046 · X — Coarse uniform bound cannot close at tested early cuts
The general U3 is too conservative at c=11 for 100000 and at c=23 for 1000000; positivity of L2-C_c alone does not make L2-U3 positive.

#### PR-103-047 · H — Lean paired-anchor lemma
Stage an off-diagonal CRT uniqueness theorem for A!=B, with explicit gcd and m<z proof, before proposing any global sum.

#### PR-103-048 · H — Lean resonance lemma
Stage at-most-one equal-anchor class and the ceil(K/4) bound, keeping the diagonal once in F4.

#### PR-103-049 · H — Lean root envelope and source alignment
Stage the oriented small-sieve family, proper shared-prime R, and proof F3<=U3; map symbols to existing V69/Track BC–F definitions.

#### PR-103-050 · H — Next mathematical barrier
Derive a substantially tighter placement-sensitive upper bound on external roots, or a certified lower bound for fourth-order compensation, and prove L2>U for a constructed cutoff and all sufficiently large even E with finite complement.

**Classification:** M = exact mathematical statement with proof in this report or Batch 101–102; F = finite audit; X = negative result/limitation; H = implementation/proof obligation; P = custody/provenance.
