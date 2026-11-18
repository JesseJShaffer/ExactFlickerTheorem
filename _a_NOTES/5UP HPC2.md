# 5UP / MUR / FiberSpace — Comprehensive Review of HPC Advancements

Scope: Mathematical architecture, exact arithmetic, algorithms, data structures, computational efficiency, Lean 4 verification, high-performance computing, modular geometry, applications, and future development.

The central HPC advancement in 5UP is a change in how arithmetic problems are represented and computed:

Instead of repeatedly examining individual integers, the system represents entire families of integers through coordinates, periodic modular rules, finite sets, and uniquely assigned ownership.

This creates a reusable computational framework for number theory, especially Goldbach and Twin Prime research, while also providing techniques applicable to exact sieving, modular database queries, symbolic computation, parallel processing, and compressed arithmetic representations.

The overall architecture is:

5UP — Exact integer and modular geometry

Unit Procession · Full Modular Signature · Rays · Factorial and primorial anchors

MUR — Complementary physical coordinates

Midpoint · Radius · Paired endpoints · Cofactor families

HPC arithmetic engine

Affine parameterization · CRT masks · LPF ownership · Shears · Exact finite-prefix queries

Efficient computation

Sparse owner storage · Segmented execution · Periodic rank indexes · Mergeable summaries

Lean-verified and research applications

Exact cardinality · Obstruction budgets · Species classification · Flicker capacity · Goldbach/Twin Prime closure

For mathematical clarity, I distinguish five statuses throughout this review:

| Status                        | Meaning                                                                                 |
| ----------------------------- | --------------------------------------------------------------------------------------- |
| Universal arithmetic identity | An exact identity valid for all integers or all inputs satisfying its stated hypotheses |
| Kernel-accepted               | A theorem or interface with an accepted Lean compilation and audit record               |
| Finite-exact                  | Exhaustively or deterministically checked over an explicitly stated finite domain       |
| Empirical law                 | A measured relationship supported by reproducible numerical experiments                 |
| Research extension            | A proposed theorem, implementation, or additional application                           |

These statuses make it possible to promote established results while retaining a precise development path for newer discoveries.

## 1. The underlying mathematical improvement

### 1.1 Replacing integer enumeration with arithmetic families

Suppose an even target is

\\[ E=2M. \\]

Its complementary endpoints can be represented as

\\[ L=M-R,\qquad U=M+R. \\]

The fundamental identities are

\\[ \boxed{L+U=E} \\]

and

\\[ \boxed{LU=M^2-R^2}. \\]

These hold for every integer \\(M,R\\).

The computational significance is that the pair is represented by one independent coordinate, \\(R\\), with \\(M\\) fixed.

For an odd-prime Goldbach search, the physical radius space can be written

\\[ \Phi_M= \\{R:0\le R\le M-3,\ R\not\equiv M\pmod2\\}. \\]

For \\(M\ge3\\), its cardinality is exactly

\\[ \boxed{|\Phi_M|=\left\lfloor\frac{M-1}{2}\right\rfloor}. \\]

Thus a search over two prime variables becomes an indexed finite set of radii.

The next improvement is to characterize which radii are eliminated by each prime, and then to assign each eliminated radius a unique first obstruction owner.

### 1.2 Modular obstructions become residue-class operations

For an odd prime \\(q\\),

\\[ q\mid M-R \iff R\equiv M\pmod q, \\]

and

\\[ q\mid M+R \iff R\equiv -M\pmod q. \\]

Therefore the two possible endpoint strikes occupy at most two residue classes modulo \\(q\\).

The forbidden residue set is

\\[ F_q(M)=\\{M\bmod q,\\,-M\bmod q\\}. \\]

Its exact cardinality is

\\[ \boxed{ |F_q(M)|= \begin{cases} 1,&q\mid 2M,\\\ 2,&q\nmid 2M. \end{cases}} \\]

For odd \\(q\\), the first condition is equivalent to \\(q\mid M\\).

This is the mathematical foundation of the HPC modular-mask approach.

A computational stage can work with two residue classes and their finite intersections rather than testing every radius separately.

The distinction between a raw modular strike and a proper first-owner removal is then handled by the ownership layer.

## 2. Paired-owner coordinates: a major reduction in computation

One of the most consequential HPC advances was replacing arbitrary paired-factor searches with an exact affine parameter.

Suppose the two endpoints are represented as

\\[ L=qa,\qquad U=sb, \\]

where \\(q,s\\) are distinct prime factors and

\\[ qa+sb=E. \\]

For distinct primes, \\(\gcd(q,s)=1\\), so the extended Euclidean algorithm supplies a Bézout certificate.

Given one integer solution \\((a_0,b_0)\\), every integer solution is

\\[ \boxed{ a(t)=a_0+st,\qquad b(t)=b_0-qt,\qquad t\in\mathbb Z. } \\]

Consequently,

\\[ L(t)=qa_0+qst, \\]

\\[ U(t)=sb_0-qst. \\]

The entire family advances along one signed integer coordinate. The complementary sum remains exactly \\(E\\).

### Example: \\(E=30\\)

Choose \\(q=3\\), \\(s=5\\), and the solution

\\[ 3(-10)+5(12)=30. \\]

Then

\\[ a(t)=-10+5t,\qquad b(t)=12-3t. \\]

At \\(t=3\\),

\\[ a=5,\quad b=3, \\]

giving

\\[ L=15,\qquad U=15. \\]

For each family, the physical orientation condition \\(L\le U\\), positive cofactor conditions, parity conditions, and proper-owner conditions become constraints on the same integer parameter \\(t\\).

Computing improvement: one family descriptor replaces a collection of independently generated paired rows.

### 2.1 Equal-owner families

When \\(q=s\\), the equation becomes

\\[ q(a+b)=E. \\]

For a valid base solution,

\\[ a(t)=a_0+t,\qquad b(t)=b_0-t. \\]

This gives unit cofactor steps, while the distinct-owner case has steps \\(s\\) and \\(q\\).

The HPC implementation retains separate equal-owner and distinct-owner branches. This preserves prime squares, diagonal cases, endpoint boundaries, and the correct cardinalities.

### 2.2 From divisibility to unique first ownership

For a finite physical candidate set \\(S\\), define the first proper obstruction owner of a blocked candidate \\(x\\) by the least eligible prime that properly divides an endpoint.

Write

\\[ O_p=\\{x\in S:\operatorname{owner}(x)=p\\}. \\]

The owner sets form a disjoint family:

\\[ O_p\cap O_q=\varnothing\qquad(p\ne q). \\]

If \\(G\\) denotes the surviving set, then

\\[ \boxed{ S=G\sqcup\bigsqcup_p O_p } \\]

and therefore

\\[ \boxed{ |S|=|G|+\sum_p|O_p|. } \\]

This exact set-theoretic partition is one of the strongest reusable results in the HPC architecture.

Coding consequences:

- Each removed candidate receives one canonical owner label.
- A first-owner count can be summed without overlap corrections.
- Worker-local results can be merged according to deterministic owner priority.
- Raw strike information can be maintained separately when full incidence or multiplicity is required.
- A candidate's minimum owner becomes a compact, reusable certificate for its obstruction classification.

The last distinction matters especially in the implementation: an all-incidence count, an endpoint LPF classification, and a pair's first proper obstruction serve different computational queries.

## 3. CRT, periodic masks, wheels, and finite-prefix indexing

### 3.1 The CRT product rule

Let

\\[ W=\prod\_{q\in Q}q \\]

for a finite set \\(Q\\) of distinct primes, and let \\(F_q\\) contain the forbidden residues modulo \\(q\\).

For each \\(q\\), let

\\[ f_q=|F_q|. \\]

The Chinese Remainder Theorem gives an exact product count for the admissible states across a complete period:

\\[ \boxed{ A_W=\prod\_{q\in Q}(q-f_q). } \\]

The period density is

\\[ \boxed{ \rho_W=\frac{A_W}{W} =\prod\_{q\in Q}\left(1-\frac{f_q}{q}\right). } \\]

Status: universal arithmetic identity, under the stated finite squarefree CRT hypotheses.

For an arbitrary finite interval, write its length as

\\[ n=hW+r,\qquad 0\le r\<W. \\]

Then its exact admissible count takes the form

\\[ \boxed{ C(n)=hA_W+C\_{\text{prefix}}(r), } \\]

with the appropriate starting phase incorporated into the prefix count.

This is the foundation of the PrefixMask index: store or calculate a period's count and prefix ranks, then answer bounded-window questions using quotients, remainders, and endpoint corrections.

### 3.2 What the wheel improves

The project has tested three important squarefree wheel periods:

# 210

2 × 3 × 5 × 7

Small wheel

# 2,310

Through 11

Intermediate wheel

# 30,030

Through 13

Larger wheel

The larger wheel captures more periodic exclusions in the reusable base mask. Remaining smaller-prime exclusions are then evaluated against a reduced candidate population.

### 3.3 Exact million-target experiment

For \\(E=1,000,000\\), the full paired-owner V3 audit recorded:

Physical pair rows

# 249,999

Owner stages

# 167

Nonempty owner-pair families

# 5,472

Owner-pair family mismatches

# 0

Exact endpoint-species partition

045,00090,000135,000180,000PPPSSPSS

PP = prime/prime; PS and SP = mixed prime/composite orientations; SS = composite/composite. Every row belongs to exactly one class.

The three wheels reconstructed the same 176,904 SS states with zero mismatches against the reference and oracle across all 5,472 nonempty owner-pair families.

Their workload measurements were:

| Wheel  | Base candidates | Residual checks |
| ------ | --------------- | --------------- |
| 210    | 231,449         | 2,573,541       |
| 2,310  | 216,275         | 2,430,647       |
| 30,030 | 205,909         | 2,310,167       |

0650,0001,300,0001,950,0002,600,0002102,31030,030

The 30,030 wheel reduced the measured residual-check workload by approximately 10.2% relative to the 210 wheel while preserving the final exact count. The experiment also illustrates the implementation tradeoff: a larger precomputed wheel uses a larger periodic table.

This is a finite-exact result, directly useful for the design of the query engine.&#x20;

E1000000_v3_full.json



### 3.4 Prefix-count APIs

The accepted C3b layer supplies exact interfaces such as:

```
MURHPC.FiniteOwnerPrefix.prefixCount
MURHPC.FiniteOwnerPrefix.query
MURHPC.FiniteOwnerPrefix.segmentCount

MURHPC.PairedOwnerQueries.ownerBuildWithin
MURHPC.PairedOwnerQueries.sameOwnerBuildWithin
```

These support signed parameters, clipped windows, segmented counts, distinct/equal-owner geometry, and bounded materialization.

A query can obtain an exact count or membership result through an index rather than constructing a complete physical row array.

For one established periodic bitmap, a cumulative-rank query consists of quotient/remainder arithmetic and a bounded number of prefix lookups. More complex owner masks retain their additional finite exclusion rules.

## 4. Signed quotient/remainder and C4 Shear coordinates

The C4 enhancement provides a common coordinate system for modular arithmetic, Wave transport, and owner-family computations.

For positive integer \\(q\\), define

\\[ \operatorname{QR}\_q(X) = \left( \left\lfloor\frac Xq\right\rfloor, X\bmod q \right). \\]

Writing the result as \\((Q,\rho)\\),

\\[ \boxed{X=qQ+\rho,\qquad 0\le\rho\<q.} \\]

The canonical representation is unique.

This applies to positive and negative integers because the implementation uses signed integer division and canonical Euclidean residues.

### 4.1 Why signed arithmetic matters

Consider

\\[ X=-17,\qquad q=5. \\]

Its canonical coordinates are

\\[ Q=-4,\qquad \rho=3, \\]

because

\\[ -17=5(-4)+3. \\]

Signed coordinates allow negative affine parameters, residual corrections, reverse transport, and integer-valued ledgers to be handled without introducing a separate arithmetic convention.

### 4.2 Canonical carry normalization

Suppose an intermediate calculation produces a quotient/residual pair \\((Q,\rho)\\) whose residual is outside the canonical range.

Normalization is

\\[ \boxed{ (Q,\rho)\mapsto \left( Q+\left\lfloor\frac{\rho}{q}\right\rfloor, \rho\bmod q \right). } \\]

Its decoded integer remains

\\[ qQ+\rho. \\]

This gives exact quotient/remainder addition, carry propagation, and coordinate rebasing.

Status: C4 accepted in Lean, together with reconstruction, canonical uniqueness, normalization, shifted quotient behavior, addition, and zero-fiber reconstruction.

### 4.3 The Wave/Shear coordinate

Let

\\[ \boxed{ X=(j\Gamma+t)W+a. } \\]

Here:

- \\(W\\) is a base modular period;
- \\(\Gamma\\) is a number of base periods per anchor segment;
- \\(j\\) is the segment index;
- \\(t\\) is a signed within-segment coordinate;
- \\(a\\) is a base residue.

The C4 system computes \\(\operatorname{QR}\_q(X)\\).

There are two particularly useful exact transformations.

Ray movement:

\\[ t\mapsto t+kq. \\]

This gives

\\[ X\mapsto X+kqW, \\]

hence

\\[ \boxed{Q\mapsto Q+kW,\qquad \rho\mapsto\rho.} \\]

Segment Shear:

\\[ \boxed{(j,t)\mapsto(j+h,t-h\Gamma).} \\]

Indeed,

\\[ (j+h)\Gamma+t-h\Gamma=j\Gamma+t. \\]

So the full represented integer \\(X\\) is preserved.

These are universal signed-integer identities for the indicated coordinate domains. Their corresponding C4 declarations passed the accepted Lean audit.

### 4.4 Inverse phase from Bézout

For \\(\gcd(W,q)=1\\), choose \\(u,v\\) satisfying

\\[ Wu+qv=1. \\]

Set

\\[ B=j\Gamma W+a. \\]

To find a parameter \\(t\\) for which

\\[ B+tW\equiv\rho\pmod q, \\]

the inverse phase is

\\[ \boxed{t_0=(u(\rho-B))\bmod q.} \\]

Every solution lies in the exact fiber

\\[ \boxed{t=t_0+kq,\qquad k\in\mathbb Z.} \\]

The corresponding quotient is

\\[ \boxed{ Q_0=-v(\rho-B) -W\left\lfloor\frac{u(\rho-B)}q\right\rfloor. } \\]

Therefore the complete coordinate fiber is

\\[ \boxed{(Q,\rho)=(Q_0+kW,\rho).} \\]

This gives several computational advantages: one modular inverse is reusable across a complete family, fibers can be generated by progression, and a residual lookup can locate its permitted parameter classes.

### 4.5 C4 acceptance record

C4 Fix2 — accepted Lean checkpoint

# 417

Canonical Lean sources

# 19/19

Acceptance stages

# 1,686

Combined axiom reports

# 8,775

Independent response rechecks

Includes 2,970 Shear, 2,426 query, 3,060 owner, and 319 public API response checks. The guarded Python client also passed.

C4 used Lean 4.35.0-rc3, six CPU cores, a 12 GB aggregate memory limit, and a four-hour acceptance deadline. The observed peak in the reconciled receipt was approximately 7.42 GB. The accepted audit foundations were `propext`, `Classical.choice`/`choice`, and `Quot.sound`.

These counts describe this particular accepted HPC checkpoint. Later FiberSpace and Track A/B/C/BC/F work continues on separate kernel generations and integration tracks.&#x20;

FiberSpace_Combined_Organization_Acceptance_2026-10-06.json



## 5. Factorial anchors, primorials, Rays, and Lighthouse computation

The next major architectural advance is the use of large arithmetic anchors whose modular structure can be calculated once and reused.

Let

\\[ A=N!,\qquad W=P_N^\\#=\prod\_{p\le N}p,\qquad \Gamma=\frac AW. \\]

Thus

\\[ \boxed{A=\Gamma W} \\]

and \\(\Gamma\\) is composed entirely of primes at most \\(N\\).

### 5.1 Factorial Lighthouse theorem

For every integer \\(d\\) satisfying \\(1\le d\le N\\),

\\[ \boxed{N!\equiv0\pmod d.} \\]

This is a universal arithmetic theorem.

It supplies a full modular reset across every lower modulus fiber.

By contrast, the primorial provides guaranteed zero phase on each prime modulus \\(p\le N\\):

\\[ \boxed{P_N^\\#\equiv0\pmod p.} \\]

The Full Modular Signature retains all its modulus fibers under either anchor. The Prime Modular Signature is its prime-indexed projection.

This distinction is useful computationally because factorials synchronize all lower divisibility channels, while primorials synchronize the prime channels with a smaller anchor.

### 5.2 Full-slot arithmetic addressing

An integer inside the factorial Prefix can be represented by

\\[ \boxed{u=cW+a,\qquad0\le u\<A.} \\]

At Wave segment \\(X\\), the corresponding physical integer is

\\[ \boxed{x_X(u)=XA+u.} \\]

This separates:

- the anchor \\(A\\);
- the wheel period \\(W\\);
- the factorial copy \\(c\\);
- the residue \\(a\\);
- the physical segment \\(X\\).

The pair \\((c,a)\\) provides an exact integer address within the Prefix.

For computation, these coordinates allow reconstruction of the physical integer through multiplication and addition.

### 5.3 Deterministic Ray periodicity

Let \\(q>N\\) be prime. Since \\(q\\) is coprime to \\(A=N!\\),

\\[ q\mid XA+u \iff X\equiv-uA^{-1}\pmod q. \\]

Thus each fixed Prefix slot has one forbidden segment phase modulo \\(q\\).

Consequently,

\\[ \boxed{ q\mid x_X(u) \iff q\mid x\_{X+q}(u). } \\]

This is an exact infinite periodicity statement for every eligible \\(X\\).

For several external primes \\(q_1,\ldots,q_k\\), the simultaneous period is

\\[ \boxed{H_k=\prod\_{i=1}^{k}q_i} \\]

when these are distinct primes.

Their selected raw divisibility patterns return after \\(H_k\\) factorial segments.

For example, using the first three external primes above 10:

\\[ 11\cdot13\cdot17=2431. \\]

Their combined residue pattern repeats every 2,431 factorial segments.

### 5.4 The 6±, 5, and 7 rules

For odd primes exceeding 3,

\\[ p\equiv\pm1\pmod6. \\]

This is a universal residue classification.

For a fixed starting residue \\(a\\), consider the progression

\\[ x_k=6k+a. \\]

Modulo 7,

\\[ x_k\equiv6k+a\pmod7. \\]

Because 6 is invertible modulo 7, its residues cycle through all seven classes as \\(k\\) traverses seven consecutive values.

Therefore the modulus-7 strike returns every seventh 6-cycle.

Similarly, modulus 5 has a five-cycle, and joint 5/7 behavior has period 35 in the \\(k\\)-coordinate.

This extends to the modular-pair families \\((2,3),(3,5),(5,7)\\), with CRT giving their joint phase structure.

These rules can be built directly into periodic-mask tables. They are also natural inputs for future small-wheel optimization and phase-interference analysis.

## 6. Flicker: dynamic arithmetic-state computation

Flicker adds a temporal or segment-indexed dimension to the fixed modular Prefix.

For a chosen collection of admissible Prefix slots \\(U\\), define \\(S_X\subseteq U\\) as the slots surviving the selected obstruction tests in segment \\(X\\).

The adjacent-Wave Flicker is

\\[ \boxed{ F_X=|S_X\triangle S\_{X+1}|. } \\]

Write

\\[ L_X=|S_X\setminus S\_{X+1}|, \\]

\\[ R_X=|S\_{X+1}\setminus S_X|. \\]

Then the exact turnover identity is

\\[ \boxed{F_X=L_X+R_X.} \\]

The net cardinality drift is

\\[ \boxed{|S\_{X+1}|-|S_X|=R_X-L_X.} \\]

These identities apply to every pair of finite sets.

Three useful Flicker measurements are maintained separately:

1. Candidate Flicker: movement of survivors under a selected modular sieve.
2. First-owner Flicker: movement of the uniquely owned obstruction classes.
3. Prime-occupancy Flicker: movement of actual prime positions after complete divisibility certification.

### 6.1 Exact resonance for paired positions

Consider two positions separated by an anchor multiple:

\\[ n,\qquad n+XA. \\]

For an external prime \\(q>N\\), their forbidden residue classes coincide precisely when

\\[ q\mid X. \\]

Therefore the number of permissible residues modulo \\(q\\) is

\\[ \boxed{ a_q(X)= \begin{cases} q-1,&q\mid X,\\\ q-2,&q\nmid X. \end{cases} } \\]

The resulting resonance multiplier is

\\[ \boxed{ R_N(X)= \prod\_{\substack{q\mid X\\\q>N}} \frac{q-1}{q-2}. } \\]

This is an exact local CRT relationship.

The same local count applies to reverse complementary pairs

\\[ n,\qquad XA-n. \\]

It gives an arithmetic explanation of synchronized direct and reverse Wave behavior.

For a prime pair at fixed separation 2, the corresponding local normalized factor is

\\[ \frac{q(q-2)}{(q-1)^2} = 1-\frac1{(q-1)^2}, \\]

for odd \\(q\\). This connects the same residue geometry with the twin-prime singular series.

### 6.2 Observed depth-stabilization law

The support/depth experiments investigated anchors

\\[ A=\Gamma P^\\#, \\]

where \\(\Gamma\\) is \\(P\\)-smooth.

The central empirical relationship is

\\[ \boxed{ \sigma_P(\Gamma)\approx \frac{C_P}{\sqrt{\Gamma}}. } \\]

Across tested fixed-support ladders, the fitted depth exponents were approximately:

| Support    | Direct exponent | Reverse exponent |
| ---------- | --------------- | ---------------- |
| \\(P=7\\)  | −0.4883         | −0.4886          |
| \\(P=11\\) | −0.4919         | −0.4971          |
| \\(P=13\\) | −0.4855         | −0.4950          |

These measurements show closely related direct/reverse behavior and approximately inverse-square-root decay.

The separate support ladder also showed stabilization as the admissible-slot population increased. For example, the direct fitted residual standard deviation decreased from approximately \\(0.08114\\) at support 7 to \\(0.000511\\) at support 19.

The mixed-composition block test compared different \\(P\\)-smooth factorizations of \\(\Gamma\\). Across six support/orientation groups, its composition-to-block-noise ratios averaged approximately \\(0.352\\), with the largest approximately \\(0.491\\).

Empirical conclusion: the tested leading-order depth behavior was strongly associated with total smooth depth \\(\Gamma\\), with the observed composition variation smaller than ordinary multiplier-block variation.

This provides a useful model for choosing block depths and investigating periodic arithmetic discrepancy.

## 7. Deterministic exclusion discrepancy: converting empirical Flicker into arithmetic

The next step moves from variance measurements to exact finite-set bounds.

Let \\(Q\\) be a finite set of distinct external primes, each with \\(f_q\\) forbidden residue classes.

Define the allowed integer prefix

\\[ \mathcal A_Q(n) = \\{0\le k\<n:\ k\bmod q\notin F_q \text{ for every }q\in Q\\}. \\]

Its full-period density is

\\[ \rho_Q=\prod\_{q\in Q}\frac{q-f_q}{q}. \\]

An inclusion–exclusion expansion, combined with CRT counting of finite arithmetic progressions, gives the universal bound

\\[ \boxed{ \left| |\mathcal A_Q(n)|-n\rho_Q \right| < \prod\_{q\in Q}(1+f_q)-1. } \\]

This is an exact arithmetic theorem candidate with a direct finite-set proof by indicator expansion and CRT. Its constituent counting identities are universally valid.

A sufficient positivity criterion is

\\[ \boxed{ n\rho_Q> \prod\_{q\in Q}(1+f_q)-1. } \\]

### 7.1 What the capacity experiment found

The Periodic Exclusion Capacity Audit tested external-prime sets of sizes 1 through 5, several support/depth combinations, direct and reverse orientations, and multipliers \\(X=1,\ldots,100\\).

At depth \\(\Gamma=128\\), the raw inclusion–exclusion bound sometimes leaves the positivity criterion unresolved at the fourth and fifth external-prime stages, while the exact tested survivor counts remain positive.

At \\(\Gamma=512\\), the sufficient positivity criterion was satisfied across the tested configurations through all five stages.

This identifies two complementary mathematical routes:

Large-depth route: establish positivity from the universal finite-prefix bound.

Sharp-remainder route: use the exact PrefixMask index to obtain tighter phase-specific discrepancy estimates.

For integer-only computation, define

\\[ L=\prod\_{q\in Q}q,\qquad D=\prod\_{q\in Q}(q-f_q). \\]

Then the exact discrepancy numerator is

\\[ \boxed{ \mathcal D(n)=L|\mathcal A_Q(n)|-Dn. } \\]

All of these quantities are integers.

This allows exact comparisons across very large periods while keeping the proof-relevant arithmetic in \\(\mathbb Z\\).

## 8. Signed stage recurrence and Twin-Flicker T5

The Twin-Flicker work gives a more local approach to cumulative discrepancy.

For a stage indexed by prime \\(\ell\\), let:

- \\(C\_{\rm before}\\) be the prior admissible count;
- \\(M\_\ell\\) be the exact removed population;
- \\(J\_\ell\\) be the signed local stage correction.

The accepted T5 arithmetic includes

\\[ \boxed{ J\_\ell=C\_{\rm before}-(\ell-1)M\_\ell } \\]

and the cumulative recurrence

\\[ \boxed{ \mathcal E\_{\rm new} = (\ell-2)\mathcal E\_{\rm old} +B\_{\rm old}J\_\ell. } \\]

The T5 recurrence uses its particular nonzero-cofactor population and normalization.

A general form can be derived as follows. Suppose a stage has denominator \\(d\\), allowed-class count \\(a\\), previous period \\(L\\), previous numerator \\(D\\), and candidate count \\(C\\).

Set

\\[ E=LC-Dn. \\]

After removing \\(M\\) candidates,

\\[ L'=dL,\quad D'=aD,\quad C'=C-M. \\]

Therefore

\\[ \boxed{ E'=aE+LJ, \qquad J=(d-a)C-dM. } \\]

This universal integer identity includes both ordinary CRT sieve stages and the T5 conditional-cofactor specialization.

### Computing applications

The recurrence supports incremental updates.

Instead of reconstructing the full discrepancy from the beginning whenever a prime stage is added, the engine can maintain the previous state and update it using the exact local removal count.

It also supports signed ledgers, reversible stage diagnostics, independent verification of local counts, and attribution of positive or negative discrepancy to individual owner stages.

The principal research task is now to identify the exact finite first-owner population counted by \\(M\_\ell\\), connect that population to the C3b query interface, and derive a sufficient strict capacity margin.

## 9. Exact Species and composite-distribution improvements

HPC gains another dimension when composites are classified by factorization shape.

For

\\[ n=\prod\_{i=1}^r p_i^{e_i}, \\]

define

\\[ \omega(n)=r, \qquad \Omega(n)=\sum\_{i=1}^r e_i. \\]

The exponent profile

\\[ (e_1,\ldots,e_r) \\]

determines the Exact Species shape.

Examples:

| Integer | Prime factorization       | \\(\omega\\) | \\(\Omega\\) | Species                   |
| ------- | ------------------------- | ------------ | ------------ | ------------------------- |
| 35      | \\(5\cdot7\\)             | 2            | 2            | Distinct semiprime        |
| 49      | \\(7^2\\)                 | 1            | 2            | Prime square              |
| 72      | \\(2^3\cdot3^2\\)         | 2            | 5            | Mixed prime-power species |
| 210     | \\(2\cdot3\cdot5\cdot7\\) | 4            | 4            | Squarefree 4-like         |

### 9.1 Universal semiprime GPF theorem

Let \\(P_n\\) be the \\(n\\)-th prime.

The semiprimes with largest prime factor \\(P_n\\) and strictly smaller least prime factor are exactly

\\[ \boxed{ P_1P_n,\ P_2P_n,\ldots,P\_{n-1}P_n. } \\]

There are exactly \\(n-1\\) such semiprimes.

Including the square \\(P_n^2\\) gives \\(n\\) semiprimes having largest prime factor \\(P_n\\).

This is a universal arithmetic classification, directly useful for owner-stage storage, factor enumeration, and bounded semiprime capacity calculations.

### 9.2 Cube-cutoff classification

Suppose every prime factor of \\(n>1\\) exceeds \\(y\\), and

\\[ n<(y+1)^3. \\]

Then

\\[ \boxed{\Omega(n)\le2.} \\]

Indeed, three prime factors counted with multiplicity would give a product of at least \\((y+1)^3\\).

Thus the candidate is prime or semiprime.

For a complementary pair whose two endpoints satisfy this condition, the product

\\[ C_R=(M-R)(M+R) \\]

has

\\[ \boxed{\Omega(C_R)=\Omega(M-R)+\Omega(M+R).} \\]

This gives the depth classes:

\\[ PP\mapsto2,\qquad PS/SP\mapsto3,\qquad SS\mapsto4. \\]

It provides a precise, finite factor-depth ceiling for the corresponding pre-sieved physical domain.

### 9.3 Composite-distribution observations

The square-composite classification experiments also produced an interesting parity split in fitted behavior:

\\[ \text{odd-}\Omega\text{ slope}\approx-0.50136, \\]

\\[ \text{even-}\Omega\text{ slope}\approx0.000112. \\]

These are empirical measurements over the tested composite-square sample.

They suggest that effective obstruction accounting may improve when composite populations are split into disjoint depth, square, semiprime, and mixed-species classes.

The associated computational improvement is straightforward: an owner count can be accompanied by a species label, allowing exact species-specific aggregation rather than a single undifferentiated composite counter.

## 10. Zero Fibers, PrimeEX, and the improved native API

The Zero-Fiber interpretation connects modular remainders to factor information.

For positive modulus \\(q\\),

\\[ \boxed{n\bmod q=0\iff q\mid n.} \\]

The quotient at such a zero is the exact cofactor:

\\[ n=qQ. \\]

The project uses this to connect modular signatures, factor support, LPF/GPF ownership, arithmetic species, and prime-power exponent information.

### 10.1 PrimeEX

The newer PrimeEX work uses a six-component interface of the form

\\[ \boxed{ \operatorname{PrimeEX}(N,x) =(Q,r,eQ,er,eDepth,eMax). } \\]

It extends quotient/remainder information with exponent-depth coordinates and their certified interpretation.

This allows modular position and vertical factor depth to be treated together.

### 10.2 API progression

The HPC API developed in stages:

| Interface                                | Accepted capability                                                    |
| ---------------------------------------- | ---------------------------------------------------------------------- |
| Python client 0.1.1 / Lean service 0.1.0 | Eight paired-factor arithmetic operations                              |
| C2b/C3b                                  | Direct Lean owner masks and exact finite-prefix owner queries          |
| C4 Fix2                                  | SignedQR, inverse Shear, zero fibers, and natural-signature bridges    |
| Native API 0.4.6                         | 31 operations covering Wave, source, species, and Track C calculations |
| Native API 0.4.7                         | 32 operations, adding certified six-field PrimeEX                      |

I checked the accepted v0.4.7 receipt. It records PASS, 445 compiled artifacts, 27 axiom reports, 1,883 legacy live checks, 17 PrimeEX live checks, and seven successful review stages.

The host limits were six CPUs, 12 GB aggregate RSS, and four hours. The installed client version is 0.4.7, with the accepted Lean service version retained at 0.4.6.

### 10.3 Computing operations available

The native interface covers several useful operation groups.

| Group           | Examples                                         | Application                  |
| --------------- | ------------------------------------------------ | ---------------------------- |
| Arithmetic      | Bézout, affine bounds, signed/natural QR         | Exact coordinate calculation |
| Paired geometry | Family, point, page, parameter index             | Bounded physical enumeration |
| Wave and Shear  | Coordinate, ray, transport, inverse phase, fiber | Modular address translation  |
| Finite masks    | Prefix Wave mask, window counts                  | Rapid finite modular queries |
| Factorization   | Arithmetic signature, PrimeEX, semiprime witness | Composite classification     |
| Track C         | Stage cost, capacity summary, owner spectrum     | Exact obstruction accounting |
| Source windows  | Page, summary, cached count                      | Segmented physical searches  |

A particularly useful computing feature is that public source-window summaries can calculate exact results for one bounded interval. Larger tasks can aggregate many such intervals through a deterministic scan.

The API also separates full detailed results from compact summary/count endpoints, allowing the caller to request the smallest output appropriate to its task.

## 11. Segmented processing, sparse storage, and parallelism

These changes are central to the project's high-performance computing design.

### 11.1 Odd-only physical indexing

Once parity has been incorporated into the physical candidate definition, the storage domain contains approximately half as many candidate positions as an equivalent full-integer representation.

For a fixed even target, the index can map directly into the admissible radius space.

This reduces candidate-state storage and eliminates repeated parity handling within the inner sieve loop.

### 11.2 Sparse owner buffers

A full-incidence representation may retain many prime hits per candidate.

An owner-only representation can retain a single canonical first-owner value.

For a candidate index \\(i\\), conceptual storage is

\\[ \operatorname{owner}[i] = \min\\{p:p\text{ is an eligible proper obstruction at }i\\}. \\]

Using an empty sentinel as the greatest element, merging owner values by minimum gives an associative, commutative, and idempotent operation.

These algebraic properties support deterministic parallel merging.

A separate incidence/depth channel can retain richer information when it is needed.

### 11.3 Segment-local processing

Partition the candidate index domain into disjoint segments:

\\[ S=\bigsqcup\_{j=1}^k S_j. \\]

For a counting function \\(f\\),

\\[ \boxed{ \sum\_{x\in S}f(x) = \sum\_{j=1}^k\sum\_{x\in S_j}f(x). } \\]

For disjoint counting sets,

\\[ \boxed{|S|=\sum_j|S_j|.} \\]

These are universal finite-set identities.

They support independently processed blocks and worker-local summaries.

A summary may contain

\\[ (\text{rows},\text{survivors},\text{owner counts},\text{depth counts}), \\]

with componentwise addition used for merging.

This yields deterministic totals for any segment-processing order, provided the partition and underlying predicates remain fixed.

### 11.4 Streaming and memory limits

The architecture distinguishes three classes of data:

- Persistent structure: modular periods, phase rules, code and verified indexes.
- Temporary execution state: active segment, worker buffers, and bounded output pages.
- Retained results: exact counts, sparse ownership, provenance, and certificates.

A full-domain calculation can therefore process one segment at a time and preserve only its necessary summary.

The accepted host runs use CPU-affinity and process-group memory monitoring. Earlier bounded runs used smaller memory limits; the later combined C4 and native API acceptance gates used the authorized 12 GB process-tree cap.

The Python clients also verify source fingerprints, dependencies, installation receipts, protocol fields, and exact integer serialization.

This is important for mathematical reproducibility: a numerical result can be tied to the precise compiled source and runtime interface that produced it.

## 12. 5iBER/FiberSpace topology and advanced computing applications

The computational geometry can also be viewed as a discrete fiber structure.

For a modulus \\(m\\), the quotient/remainder state of \\(x\\) lies in

\\[ \mathbb Z\times(\mathbb Z/m\mathbb Z). \\]

Each modulus contributes a fiber of possible residual states.

A Full Modular Signature is a family of such fibers over a collection of moduli.

CRT supplies a product-coordinate equivalence over pairwise coprime moduli, while Rays and Shears provide transformations between positions in this discrete arithmetic geometry.

A useful mathematical interpretation is a discrete fiber bundle or indexed family of finite residue spaces.

The related inverse-system construction over compatible moduli leads naturally to the profinite integers

\\[ \widehat{\mathbb Z} = \varprojlim_m\mathbb Z/m\mathbb Z. \\]

This is a broader topological application of the same modular compatibility principles. It supplies a research framework for understanding global modular states as coherent collections of finite local states.

### 12.1 Vertical exponent fibers

For a prime \\(q\\) and a base \\(b\\) coprime to \\(q\\), consider

\\[ b^t\bmod q. \\]

Its phase period divides \\(q-1\\), and its least positive period is the multiplicative order

\\[ d=\operatorname{ord}\_q(b). \\]

If \\(b^{t_0}\equiv r\pmod q\\), all solutions lie in

\\[ \boxed{t\equiv t_0\pmod d.} \\]

For multiple coprime modular conditions, compatible exponent phases can be combined through generalized CRT.

For a prime \\(p\mid b\\), valuations provide another exact rule:

\\[ \boxed{v_p(b^t)=t\\,v_p(b)} \\]

for positive \\(b,t\\).

These rules support exponent-fiber classification into periodic states and valuation-activated zero states.

Applications: prime-power analysis, repeated multiplication, modular exponent searches, Exact Species enumeration, and compressed descriptions of exponential residue orbits.

## 13. Exact Wave-native storage and compression

The 5iBER computing roadmap extends the modular engine into storage design.

The proposed Exact Wave-Native Disk Format uses the same arithmetic structure as the mathematical kernel:

\\[ \boxed{ \text{Anchor} + \text{Coordinate} + \text{Periodic mask} + \text{Sparse exceptions}. } \\]

A block can be reconstructed from a shared anchor and a compact set of parameters instead of retaining each arithmetic position independently.

Potential record fields include:

| Component            | Function                                                    |
| -------------------- | ----------------------------------------------------------- |
| Anchor ID            | Identifies the factorial/primorial or other reference frame |
| \\(j,\Gamma,W,a,t\\) | Reconstructs an exact physical location                     |
| Mask ID              | Selects a reusable periodic residue pattern                 |
| Owner code           | Records a canonical first-owner classification              |
| Exception stream     | Records deviations from the selected reusable structure     |
| Version/checksum     | Supports exact decoding and integrity verification          |

The intended coding identity is

\\[ \boxed{ \text{Decoded data} = \text{Predicted structure} + \text{Exact correction}. } \\]

For integer streams, the correction can use integer subtraction, XOR in a fixed-width representation, or an explicitly defined residual codec.

The storage research also includes selective structural prediction, small-symbol coding, dependency graphs, sparse exception gaps, and separate storage-optimized and runtime-optimized encodings.

A useful complete cost model is

\\[ \boxed{ C= B\_{\text{payload}} +B\_{\text{metadata}} +B\_{\text{owner}} +B\_{\text{predictor}} +B\_{\text{exceptions}}. } \\]

This means an encoding is evaluated together with its reconstruction metadata and runtime requirements.

Status: this is an advanced application and development roadmap. The exact arithmetic addressing, QR/Shear identities, and owner-mask foundations are reusable from accepted work; the full Wave-native storage format has its own implementation and benchmark milestones.

Applications extend to repetitive scientific integer data, mathematical lookup tables, exact modular tensors, arithmetic databases, and lossless model-state or simulation-state storage.

## 14. A full computational example: target \\(E=1,000,000\\)

The million-target result demonstrates how the different pieces interact.

Stage 1 — Physical domain. For \\(M=500,000\\), construct the 249,999 admissible physical radii.

Stage 2 — Paired affine families. Group composite/composite states by their relevant least-prime owners and solve their paired equations in the signed parameter coordinate.

Stage 3 — Wheel masking. Apply the chosen squarefree period and retain admissible parameter residues.

Stage 4 — Smaller-prime exclusion. Evaluate the remaining exact first-owner residue conditions on the reduced candidate set.

Stage 5 — Exact owner reconstruction. Compare each generated family with the physical reference.

Stage 6 — Summary. Aggregate owner-pair results and the PP/PS/SP/SS species counts.

The V3 experiment found 5,472 nonempty SS owner-pair families, all matched exactly across three wheels, giving 176,904 SS rows.

The independent prime-pair count was 5,402, completing the exact physical partition.

The useful result is broader than this particular target: the test validates a reusable correspondence between finite physical geometry and bounded affine modular families over a substantial domain.

## 15. Goldbach, Twin Prime, and Track C applications

The proof-facing applications now operate on the same arithmetic engine.

### 15.1 Goldbach finite-set closure

For an even target \\(2M\\), let \\(\mathcal G_M\\) be the physical radii whose endpoints are both prime.

The exact owner partition gives

\\[ \boxed{ |\mathcal G_M|+\sum_p N_p = \left\lfloor\frac{M-1}{2}\right\rfloor, } \\]

where \\(N_p\\) counts the candidates first removed at the proper obstruction stage \\(p\\).

A sufficient global capacity inequality has the form

\\[ \boxed{ \sum_p N_p < \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

It immediately yields

\\[ |\mathcal G_M|>0. \\]

For the later Track C carrier formulation, the strict source-budget targets include inequalities of the form

\\[ \boxed{ \text{upper obstruction capacity} + \text{lower obstruction capacity} +1 \le \text{candidate floor} + \text{owner credit}. } \\]

The exact definitions depend on the Track A/C/BC adapter being used.

The research task is to derive a strict inequality from independently controlled structural quantities: owner counts, overlap credits, boundary adjustments, species floors, and signed phase discrepancies.

The recent October research ledgers also contain refinements of the proper two-endpoint strike geometry. For an odd prime \\(q\\), simultaneous proper endpoint strikes satisfy the guarded condition

\\[ \boxed{ q\mid\gcd(M,R) \quad\text{and}\quad q\<M-R. } \\]

This gives a direct arithmetic test for overlap in the physical paired domain.

### 15.2 Twin Prime return and higher-owner accounting

A finite modular wheel produces infinitely many structurally admissible pair starts.

For any positive modulus \\(W\\) and any bound \\(H\\), choose a sufficiently large \\(k\\) and set

\\[ x=kW-1. \\]

Then

\\[ \boxed{ \gcd(x(x+2),W)=1, \qquad x>H. } \\]

This is a universal infinite arithmetic construction of pair positions admissible under the selected finite modular support.

For the actual Twin Prime population, the HPC research separates owner-free candidates from remaining higher-owner composite blocks.

The V3 multi-prime return experiment at \\(N=10,X=1\\) reported:

| Prime stages | Owner-free pair positions | Actual twins | Remaining higher-owner blocks |
| ------------ | ------------------------- | ------------ | ----------------------------- |
| 11           | 212,074                   | 19,929       | 192,145                       |
| 11, 13       | 179,447                   | 19,929       | 159,518                       |
| 11, 13, 17   | 158,337                   | 19,929       | 138,408                       |

Every row satisfies

\\[ \boxed{ \text{owner-free} = \text{actual twins} + \text{remaining higher-owner blocks}. } \\]

The successive owner stages give exact nested refinements of the finite survivor population.

The continuation problem is now framed as controlling higher-owner changes, including new square-frontier activations as physical Wave segments increase.

## 16. Current scope of the mathematical results

The following table separates the universal statements from the finite validations and active quantitative objectives.

| Result                                     | Mathematical scope                                           | Status                                                   |
| ------------------------------------------ | ------------------------------------------------------------ | -------------------------------------------------------- |
| QR reconstruction and canonical uniqueness | All signed integers with positive modulus for canonicality   | Universal, C4 Lean-accepted                              |
| Affine paired-family parameterization      | All integer solutions under the stated gcd hypotheses        | Universal, C1/C2a accepted                               |
| Ray and Shear coordinate identities        | All valid integer parameters                                 | Universal, C4 accepted                                   |
| CRT modular-mask product                   | Every finite squarefree prime support                        | Universal arithmetic theorem                             |
| Finite-prefix period/remainder count       | Every valid bounded interval and period                      | Exact identity; accepted PrefixMask infrastructure       |
| First-owner partition                      | Every finite properly classified candidate set               | Universal finite-set identity, owner-layer formalization |
| Fixed-GPF semiprime count                  | Every prime index \\(n\\)                                    | Universal arithmetic theorem                             |
| Factorial/primorial Lighthouse reset       | Every stated modulus within the anchor support               | Universal arithmetic theorem                             |
| Cube-cutoff factor-depth bound             | Every integer under the stated roughness and size conditions | Universal arithmetic theorem                             |
| External-prime phase return                | Every eligible segment index                                 | Universal arithmetic identity                            |
| Paired-owner V3, \\(E=10^6\\)              | 249,999 radii, 5,472 owner-pair families, three wheels       | Finite-exact, zero mismatches                            |
| C4 acceptance                              | Six additive modules, 19 stages, 8,775 response rechecks     | Kernel-accepted                                          |
| Native API 0.4.7                           | 32 operations, PrimeEX certification, 17 new live cases      | Host-accepted                                            |
| Smooth-depth Flicker                       | Tested supports, depths, orientations, multiplier windows    | Empirical inverse-square-root law                        |
| Periodic-exclusion capacity audit          | Tested finite \\(Q,\Gamma,X\\) configurations                | Finite-exact; universal IE bound available               |
| T5 signed recurrence                       | Integer stage normalization and finite-population identities | Compiled arithmetic identities                           |
| Global strict Goldbach capacity            | All required physical targets                                | Active universal theorem target                          |
| Twin Prime continuance                     | Arbitrarily distant physical pair windows                    | Active universal theorem target                          |
| Exact Wave-native storage                  | Arithmetic block address/mask/exception format               | Application and implementation roadmap                   |

The October 29 research work further extends the finite obstruction audits, including the B062/R03-O ledger with more than 621,000 reported exact checks, midpoint-range replays and special boundary fixtures. These later records are additional finite research evidence alongside the accepted kernel theorem and API checkpoints.

## 17. Most valuable remaining HPC development opportunities

The advances fit together into a particularly clear next-generation engine.

Unified exact computation pipeline

1. Arithmetic addressing: construct the target, anchor, Wave coordinate, physical radius, or cofactor parameter.
2. Periodic preprocessing: select a wheel, build CRT masks, and precompute reusable phase/rank information.
3. Exact candidate refinement: apply proper endpoint guards, first-owner masks, square-frontier activation, and species restrictions.
4. Bounded query execution: use clipped finite-prefix queries and sparse owner retrieval, with segmented execution for larger workloads.
5. Signed accounting: compute owner credits, removal counts, phase turnover, discrepancy, and residual capacity.
6. Verification and persistence: reconcile the result with independent arithmetic checks, source fingerprints, Lean theorem interfaces, and versioned certificates.

The strongest next improvements are the following.

First, a sharper deterministic discrepancy engine. Use the accepted finite-prefix index together with T5's stagewise signed recurrence. The objective is an arithmetic bound that is strong on both long smooth-depth intervals and short phase-sensitive windows.

Second, species-aware first-owner storage. Attach Exact Species information to canonical owner classifications. This permits separately counted semiprime, square, prime-power, mixed, and higher-composite populations.

Third, proof-backed parallel summaries. Preserve exact segment partitions, merge owner summaries through associative operations, and retain independent verification of row, radius, and cofactor cardinalities.

Fourth, unified physical and modular query APIs. Promote selected C2b/C3b/C4 direct Lean interfaces into versioned native operations, including proper first-owner occupancy, signed Flicker updates, and capacity certificates.

Fifth, Wave-native persistent data. Store reusable anchors and modular structure once, with sparse exceptions and verified decoding. This gives the arithmetic model a practical route into compressed scientific computation and persistent HPC datasets.

## Overall conclusion

The deepest HPC improvement in 5UP is the transition from enumerating integers to computing with exact arithmetic structures.

The framework has developed several mutually reinforcing technologies:

\\[ \boxed{ \begin{gathered} \text{Physical integer topology}\\\ +\ \text{Affine paired-owner coordinates}\\\ +\ \text{CRT periodic masks}\\\ +\ \text{Signed QR and Shears}\\\ +\ \text{Exact finite-prefix queries}\\\ +\ \text{Sparse first-owner accounting}\\\ +\ \text{Flicker discrepancy recurrences} \end{gathered} } \\]

These provide universal arithmetic identities, accepted Lean modules, substantial finite-exact validations, and a concrete high-performance computing architecture.

The mathematical route forward is especially focused: turn exact owner-stage counting and signed modular discrepancy into independently bounded obstruction capacity, then use the resulting strict margin in the existing Goldbach and Twin Prime closure framework.

The computing route is similarly focused: reuse arithmetic coordinates, modular periods, rank indexes, sparse owner codes, and exact certificates to perform more computation through structural queries and less through repeated physical enumeration.

Together, those are the principal HPC advancements: a unified arithmetic representation, a verified query architecture, an efficient finite execution model, and a reusable mathematical basis for both proof development and other exact-computing applications.&#x20;
