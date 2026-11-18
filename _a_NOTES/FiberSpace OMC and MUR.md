# FiberSpace OMC and MUR-Coupled OMC

5UP · Mirrored Unit Reduction · 5iBER / FiberSpace — Mathematical architecture, arithmetic identities, topology, and proof interfaces

## 1. The central mathematical distinction

The two constructions describe the same complementary arithmetic from different levels of organization.

FiberSpace OMC attaches a structured collection of arithmetic information to every prime-source/complement pair. Its coordinates include modular quotients, residues, prime-power valuations, Omega depth, Exact Species, and obstruction owners.

MUR-coupled OMC places those fibers into the actual mirrored geometry of an even target. It identifies the finite physical candidate space, records proper obstructions on both endpoints, assigns each blocked candidate to its first obstruction stage, and carries the resulting populations into the signed FiberSpace telescope.

The relationship is

\\[ \boxed{ \begin{aligned} \text{FiberSpace OMC} &:\ \text{dependent arithmetic fibers},\\\ \text{MUR} &:\ \text{physical complementary geometry},\\\ \text{MUR-coupled OMC} &:\ \text{fibers placed into physical owner ledgers}. \end{aligned} } \\]

The September 16 OMC definition, September 21 5iBER architecture, September 23 horizontal/vertical sweep, and later native physical-owner integrations describe successive levels of this construction.

Throughout this explanation, I distinguish:

- Universal arithmetic: identities valid for all integers satisfying their stated hypotheses.
- Lean-source verified: theorem declarations and proof bodies identified in the reviewed project sources.
- Bounded verification: exact checks across a declared finite domain.
- Research-stage integration: additional topology, capacity constructions, or quantified theorem targets.

## 2. The original OMC FiberSpace definition

Fix an even target

\\[ E=2M,\qquad E\ge4. \\]

Under the original canonical unordered Goldbach-source convention, define

\\[ \boxed{ P_E=\\{s\in\mathbb P:2\le s\le M\\}. } \\]

For every source prime \\(s\\), the complement is

\\[ \boxed{c_E(s)=E-s.} \\]

The fundamental FiberSpace identity is therefore the pair

\\[ \boxed{(E,s).} \\]

Both coordinates matter: \\(E\\) determines the target, while \\(s\\) identifies the particular source/complement fiber.

### 2.1 The modular-valuation fiber

For each complement \\(c=c_E(s)\\), define its prime-modular signature

\\[ \boxed{ \Sigma(c)= \left\\{ \left( q, \left\lfloor\frac cq\right\rfloor, c\bmod q, v_q(c) \right): q\le c,\ q\text{ prime} \right\\}. } \\]

Each entry contains four pieces of arithmetic information.

| Coordinate               | Mathematical meaning       |
| ------------------------ | -------------------------- |
| \\(q\\)                  | Prime modulus or generator |
| \\(\lfloor c/q\rfloor\\) | Quotient position          |
| \\(c\bmod q\\)           | Modular phase              |
| \\(v_q(c)\\)             | Exact prime-power depth    |

The quotient and remainder satisfy

\\[ \boxed{ c=q\left\lfloor\frac cq\right\rfloor+(c\bmod q). } \\]

The valuation satisfies

\\[ \boxed{ v_q(c)=a \iff q^a\mid c,\quad q^{a+1}\nmid c. } \\]

These formulas are universally exact.

### 2.2 The Omega coordinate

If

\\[ c=\prod_q q^{a_q}, \\]

then

\\[ \boxed{ \Omega(c)=\sum_q a_q } \\]

and

\\[ \boxed{ \omega(c)=\\#\\{q:a_q>0\\}. } \\]

For \\(c\ge2\\),

\\[ \boxed{ \Omega(c)=1\iff c\text{ is prime}, } \\]

\\[ \boxed{ \Omega(c)\ge2\iff c\text{ is composite}. } \\]

The Omega coordinate gives the total multiplicative depth. The exponent vector identifies the full multiplicative structure.

For example,

\\[ 45=3^2\cdot5,\qquad \Omega(45)=3,\quad\omega(45)=2. \\]

Its exact species is the exponent shape \\((2,1)\\), and its least prime factor is 3.

### 2.3 The proper obstruction fiber

Define

\\[ \boxed{ O_E(s)= \\{q\in\mathbb P: q^2\le c_E(s),\ q\mid c_E(s)\\}. } \\]

This is the set of prime generators that certify the complement as composite.

For \\(c_E(s)\ge2\\),

\\[ \boxed{ O_E(s)=\varnothing \iff c_E(s)\text{ is prime}. } \\]

The first owner of a composite complement is

\\[ \boxed{ o_E(s)=\operatorname{LPF}(c_E(s)). } \\]

For every composite complement,

\\[ o_E(s)\in O_E(s). \\]

The owner label is unique, while the full obstruction set retains every distinct proper prime-divisor stage.

### 2.4 The complete fiber object

One convenient normalized formulation is

\\[ \boxed{ \mathcal F(E,s)= \left( s,\ c_E(s),\ \Sigma(c_E(s)),\ \omega(c_E(s)),\ \Omega(c_E(s)),\ \lambda(c_E(s)),\ O_E(s),\ o_E(s) \right), } \\]

where \\(\lambda(c)\\) is the Exact Species exponent shape and the owner field is assigned on the composite subpopulation.

The full OMC FiberSpace is the indexed collection

\\[ \boxed{ \mathfrak F\_{\mathrm{OMC}} = \bigsqcup\_{\substack{E\ge4\\\E\text{ even}}} \bigsqcup\_{s\in P_E} \\{(E,s)\\}\times\mathcal F(E,s). } \\]

In dependent type theory, this is naturally represented by a dependent sum, or Sigma-type.

The arithmetic fiber over one \\((E,s)\\) contains all the selected data associated with that particular complement.

This is the foundational OMC conception recorded in the September 16 methodology and the 5UP Processions/FiberSpace architecture.

Sources: [Original Omega-Modular-Complement Methodology — September 16](https://drive.google.com/file/d/1GoqDeLCOQ01oitVaG9a4FKGtJPkDpSGE/view?utm_source=chatgpt.com) and [5UP Processions and OMC Fiber Space Architecture](https://drive.google.com/file/d/1lODpKTa9PEPjugRF_REB2JQ90F1xOswV/view?utm_source=chatgpt.com).

## 3. The seven procession layers carried by FiberSpace

The original 5UP architecture supplies seven related mathematical processions.

| Procession | Canonical coordinates                                   | Role in FiberSpace OMC                         |
| ---------- | ------------------------------------------------------- | ---------------------------------------------- |
| Unit       | \\((n,\operatorname{LPF}(n),n/\operatorname{LPF}(n))\\) | Prime identification and first-owner structure |
| Squares    | \\((n,d\_\*(n),n/d\_\*(n))\\)                           | Divisor geometry around \\(\sqrt n\\)          |
| Inverse    | \\((n,n/\operatorname{LPF}(n),\operatorname{LPF}(n))\\) | Cofactor and inverse-owner geometry            |
| Modular    | \\((n,Q_d(n),r_d(n))\\)                                 | Exact quotient/residue signatures              |
| Complement | \\((R,M-R,M+R)\\)                                       | Mirrored even-target geometry                  |
| Totient    | \\((n,\varphi(n))\\)                                    | Complete-period coprime populations            |
| Omega      | \\((n,\omega(n),\Omega(n))\\)                           | Factorization depth and Exact Species          |

These processions are linked because they use the same underlying integer or its exact complementary endpoints.

### 3.1 Prime rail and inverse rail

For \\(n\ge2\\), write

\\[ p=\operatorname{LPF}(n),\qquad z=n/p. \\]

Then

\\[ \boxed{n=pz.} \\]

The prime rail is characterized by

\\[ \boxed{ z=1\iff n\text{ is prime}. } \\]

The composite rail has \\(z\ge p\\), because its least prime factor satisfies \\(p^2\le n\\).

This is an exact infinite arithmetic classification.

### 3.2 Square and cofactor geometry

Let

\\[ d\_\*(n)=\max\\{d:d\mid n,\ d\le\sqrt n\\}. \\]

Then

\\[ \boxed{ n=d\_\*(n)\\,\frac{n}{d\_\*(n)}. } \\]

The associated square-shape ratio is

\\[ \boxed{ S_R(n)=\frac{d\_\*(n)^2}{n}. } \\]

Perfect squares have a divisor pair on the diagonal at \\(d\_\*(n)=\sqrt n\\).

The same square-root frontier determines which prime moduli can certify a composite complement.

### 3.3 Modular and complement geometry

For every modulus \\(d>0\\),

\\[ \boxed{ n=dQ_d(n)+r_d(n). } \\]

For every MUR pair,

\\[ \boxed{ L=M-R,\quad U=M+R,\quad L+U=2M. } \\]

Thus the arithmetic information at a single MUR radius can be stored as a dependent pair of endpoint processions:

\\[ \boxed{ \bigl( \operatorname{Proc}(L), \operatorname{Proc}(U) \bigr). } \\]

This is the natural bridge into MUR-coupled FiberSpace.

## 4. Coupling the OMC fibers to the MUR physical space

The original OMC indexes its arithmetic by source primes. MUR begins with the complete set of physically admissible odd complementary pairs.

For \\(M\ge3\\), define

\\[ \boxed{ \mathcal R_M= \\{R\in\mathbb N: 0\le R\le M-3,\ R\bmod2\ne M\bmod2\\}. } \\]

The endpoint maps are

\\[ \boxed{ L_R=M-R,\qquad U_R=M+R. } \\]

They satisfy

\\[ \boxed{ 3\le L_R\le M\le U_R\le2M-3 } \\]

and

\\[ \boxed{L_R+U_R=2M.} \\]

Both endpoints are odd.

The cardinality is

\\[ \boxed{ |\mathcal R_M|= \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

This is an exact universal arithmetic identity.

### 4.1 The full physical fiber

At every physical radius \\(R\\), attach the two endpoint signatures:

\\[ \boxed{ \mathcal F_M^{\mathrm{phys}}(R)= \left( L_R,U_R,\ \Sigma(L_R),\Sigma(U_R),\ \mathcal E(L_R),\mathcal E(U_R),\ O(L_R),O(U_R) \right). } \\]

Here \\(\mathcal E(n)\\) denotes the full prime-exponent vector.

The physically coupled FiberSpace is

\\[ \boxed{ \mathfrak F_M^{\mathrm{MUR}} = \bigsqcup\_{R\in\mathcal R_M} \\{R\\}\times\mathcal F_M^{\mathrm{phys}}(R). } \\]

This construction records every actual pair once, with both arithmetic fibers attached.

### 4.2 The exact OMC-to-MUR bridge

Define the prime-lower physical subset

\\[ \boxed{ \mathcal P_M^{L}= \\{R\in\mathcal R_M: \operatorname{Prime}(M-R)\\}. } \\]

For each such \\(R\\), put

\\[ s=M-R. \\]

Then

\\[ \boxed{ E-s=M+R=U_R. } \\]

Therefore

\\[ \boxed{ \begin{aligned} \text{OMC source}&=L_R,\\\ \text{OMC complement}&=U_R. \end{aligned} } \\]

This is an exact identification of the OMC prime-source fibers with the restriction of the full MUR physical fibers to prime lower endpoints.

For the strict off-diagonal convention, use \\(R>0\\). The prime midpoint diagonal \\(R=0\\) is retained as its own physical case.

### 4.3 The four multiplicative regimes

Each physical pair belongs to exactly one of four endpoint classes:

| Class | Lower endpoint | Upper endpoint |
| ----- | -------------- | -------------- |
| PP    | Prime          | Prime          |
| PC    | Prime          | Composite      |
| CP    | Composite      | Prime          |
| CC    | Composite      | Composite      |

Thus

\\[ \boxed{ \mathcal R_M= \mathcal R_M^{PP} \sqcup\mathcal R_M^{PC} \sqcup\mathcal R_M^{CP} \sqcup\mathcal R_M^{CC}. } \\]

The original OMC prime-source population covers the PP and PC classes, with its declared diagonal convention.

The full MUR-coupled OMC retains all four classes.

This distinction matters in the capacity accounting: a source-prime ledger counts composite upper complements of prime lower endpoints, while the physical ledger counts every distinct candidate pair obstructed on either endpoint.

### 4.4 The owner correspondence theorem

Suppose \\(R\in\mathcal R_M^{PC}\\). Its lower endpoint is prime and its upper endpoint is composite.

Then the lower endpoint has an empty proper obstruction set, while the upper endpoint has a unique least prime factor.

Therefore

\\[ \boxed{ \operatorname{FirstPhysicalOwner}(M,R) = \operatorname{LPF}(U_R) = o_E(L_R). } \\]

The equality is universally valid on this PC subpopulation when physical ownership is defined as the least active prime properly obstructing either endpoint.

This provides a precise mathematical bridge from source OMC first ownership to physical MUR first ownership.

For CP and CC, the physical owner is determined by the proper obstruction stages of both endpoints.

## 5. MUR's complete proper-obstruction geometry

For an odd prime \\(q\\), define the proper obstruction predicate

\\[ \boxed{ B_q(M,R)\iff \bigl(q\mid L_R\land q\<L_R\bigr) \ \lor\ \bigl(q\mid U_R\land q\<U_R\bigr). } \\]

The inequalities preserve the prime-self convention.

### 5.1 The mirrored modular strike rules

For every prime \\(q\\),

\\[ \boxed{ q\mid L_R\iff R\equiv M\pmod q, } \\]

\\[ \boxed{ q\mid U_R\iff R\equiv-M\pmod q. } \\]

Thus each prime defines two reflected modular rays on the physical radius axis.

They coincide when

\\[ \boxed{q\mid2M.} \\]

For odd \\(q\\), this is equivalent to \\(q\mid M\\).

Define the local ray multiplicity

\\[ \boxed{ \nu_q(M)= \begin{cases} 1,&q\mid2M,\\\ 2,&q\nmid2M. \end{cases} } \\]

This multiplicity is exact for every prime stage.

### 5.2 Simultaneous divisibility and resonance

If \\(q\mid L_R\\) and \\(q\mid U_R\\), then

\\[ q\mid L_R+U_R=2M. \\]

Conversely, if \\(q\mid2M\\) and \\(q\mid L_R\\), then \\(q\mid U_R\\).

Therefore

\\[ \boxed{ q\mid L_R\ \land\ q\mid U_R \iff q\mid2M\ \land\ q\mid L_R. } \\]

At a resonant radius, the raw divisibility information can contain both endpoint strikes.

The project’s proper-support incidence key is

\\[ \boxed{(R,q).} \\]

This counts one distinct radius/prime-stage incidence, while a separate endpoint-tagged representation can preserve both lower and upper strike events.

### 5.3 Complete owner horizon

The maximum physical endpoint is \\(2M-3\\).

Every composite endpoint has a prime factor at most its square root.

Consequently the prime stages

\\[ \boxed{ q\le\left\lfloor\sqrt{2M-3}\right\rfloor } \\]

are sufficient for full physical composite certification.

The native kernel's stage inventory through \\(\lfloor\sqrt{2M}\rfloor\\) is another complete horizon and is compatible with the physical endpoint bound.

Under a complete proper-owner horizon,

\\[ \boxed{ R\text{ survives every obstruction stage} \iff \operatorname{Prime}(L_R)\land \operatorname{Prime}(U_R). } \\]

This equivalence is valid for every \\(M\ge3\\).

### 5.4 The parity reduction

The initial Goldbach offset universe in the reviewed kernel is

\\[ W_M=\\{0,\ldots,M-2\\}. \\]

Its cardinality is \\(M-1\\).

After applying the exact proper stage-2 obstruction rule, the surviving set is

\\[ \boxed{ \operatorname{stageTwoSurvivors}(M)=\mathcal R_M. } \\]

The cardinalities are

\\[ \boxed{ |\mathcal R_M|=\left\lfloor\frac{M-1}{2}\right\rfloor, } \\]

\\[ \boxed{ |W_M\setminus\mathcal R_M| =\left\lfloor\frac M2\right\rfloor. } \\]

These are reviewed Lean-source theorems in `LPFStageTwoParityReduction`.

## 6. First physical ownership and exact capacity conservation

Let \\(\mathcal P_M^{\mathrm{odd}}\\) be the odd active prime stages.

For a stage \\(p\\), define its proper-hit set

\\[ \boxed{ B_p(M)=\\{R\in\mathcal R_M:B_p(M,R)\\}. } \\]

The cumulative obstruction union before stage \\(p\\) is

\\[ \boxed{ \mathcal U\_{\<p} = \bigcup\_{\substack{q\<p\\\q\text{ active}}}B_q(M). } \\]

The union through stage \\(p\\) is

\\[ \boxed{ \mathcal U\_{\le p} = \bigcup\_{\substack{q\le p\\\q\text{ active}}}B_q(M). } \\]

The stage-\\(p\\) first-owner set is

\\[ \boxed{ F_p(M)=B_p(M)\setminus\mathcal U\_{\<p}. } \\]

Its cardinality is the actual new loss

\\[ \boxed{N_p(M)=|F_p(M)|.} \\]

### 6.1 The exact stage partition

The new-owner set is disjoint from the previous union:

\\[ \mathcal U\_{\<p}\cap F_p(M)=\varnothing. \\]

At an active stage,

\\[ \boxed{ \mathcal U\_{\le p} = \mathcal U\_{\<p}\sqcup F_p(M). } \\]

Therefore

\\[ \boxed{ |\mathcal U\_{\le p}| = |\mathcal U\_{\<p}|+N_p(M). } \\]

This is the physical first-owner conservation theorem.

`PairedFirstOwnerBridge` and `LPFPhysicalOwnerUnion` provide the reviewed native source relationships.

### 6.2 Pairwise disjoint first-owner layers

If \\(p\\) and \\(q\\) are distinct active stages, then

\\[ \boxed{ F_p(M)\cap F_q(M)=\varnothing. } \\]

Every finally blocked radius belongs to exactly one such set, determined by its earliest proper prime obstruction.

Consequently

\\[ \boxed{ \mathcal B_M = \bigsqcup_pF_p(M), } \\]

where \\(\mathcal B_M\\) is the final blocked physical set.

Taking cardinalities gives

\\[ \boxed{ |\mathcal B_M|=\sum_pN_p(M). } \\]

### 6.3 The physical witness conservation identity

Let

\\[ \mathcal G_M= \\{R\in\mathcal R_M: \operatorname{Prime}(L_R) \land\operatorname{Prime}(U_R)\\}. \\]

Because the physical candidate population is partitioned into surviving and blocked radii,

\\[ \boxed{ |\mathcal G_M|+\sum_pN_p(M) = \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

Status: Universal finite-set arithmetic, with the relevant stage and owner equivalences reviewed in Lean source.

This equation is the basic numerical conservation law of MUR-coupled OMC.

## 7. Raw strikes, prior overlaps, and endpoint correction

FiberSpace retains more arithmetic detail than the final first-owner population alone.

At prime stage \\(p\\), define the raw divisibility set

\\[ D_p= \\{R:p\mid L_R\text{ or }p\mid U_R\\} \\]

on a specified common physical or full-offset carrier.

Let \\(H_p\\) be the proper-hit set.

Then the raw stage population has three disjoint classes:

\\[ \boxed{ D_p=N_p\sqcup O_p\sqcup C_p, } \\]

where:

- \\(N_p\\) is the first-owner/new-hit population;
- \\(O_p\\) is the proper-hit population already obstructed at an earlier stage;
- \\(C_p\\) is the raw-hit population cleared by the proper endpoint rule.

Their exact cardinality identity is

\\[ \boxed{ |D_p|=|N_p|+|O_p|+|C_p|. } \\]

This is an accepted source-level UnitModular/MUR ledger identity.

### 7.1 Same-endpoint and cross-endpoint prior overlap

The later owner-classification work refines \\(O_p\\) into two disjoint groups.

Same-endpoint prior: the current prime \\(p\\) divides an endpoint whose LPF is already smaller than \\(p\\).

Cross-endpoint prior: the current prime \\(p\\) first-owns one endpoint while a smaller prime owns the opposite endpoint.

Write these as

\\[ O_p^{\mathrm{same}},\qquad O_p^{\mathrm{cross}}. \\]

Then

\\[ \boxed{ O_p= O_p^{\mathrm{same}} \sqcup O_p^{\mathrm{cross}}. } \\]

The complete four-channel identity becomes

\\[ \boxed{ |D_p|= |N_p| + |O_p^{\mathrm{same}}| + |O_p^{\mathrm{cross}}| + |C_p|. } \\]

Summed over all active stages,

\\[ \boxed{ \begin{aligned} \sum_p|D_p| ={}&|\mathcal B_M|\\\ &+\sum_p|O_p^{\mathrm{same}}|\\\ &+\sum_p|O_p^{\mathrm{cross}}|\\\ &+\sum_p|C_p|. \end{aligned} } \\]

This is the full raw-to-first-owner conservation structure.

It identifies precisely where the extra raw divisibility incidences belong.

### 7.2 Endpoint equality

An endpoint equal to \\(p\\) contributes the prime's terminal zero coordinate.

For example,

\\[ p\mid p \\]

is true, while the proper obstruction predicate also requires

\\[ p\<p, \\]

which is false.

If the opposite endpoint is a larger proper multiple of \\(p\\), the pair still enters the proper-hit population through that opposite endpoint.

Thus the correction set uses the complete paired proper-hit test.

### 7.3 Distinct stage multiplicity and incidence excess

For a physical candidate \\(R\\), let

\\[ \boxed{ m(R)= \\#\\{p:B_p(M,R)\\}. } \\]

Then

\\[ \boxed{ \sum_p|B_p(M)| = \sum\_{R\in\mathcal B_M}m(R). } \\]

Also,

\\[ \boxed{ \sum_p|B_p(M)| = |\mathcal B_M| + \sum\_{R\in\mathcal B_M}(m(R)-1). } \\]

The final sum is the exact redundant-incidence excess.

In the V58/V59 source terminology,

\\[ \boxed{ |\text{proper incidence}| = |\text{covered radii}|+ |\text{redundancy excess}|. } \\]

This connects MUR-coupled OMC to the Anti-Shield and exact strike-conservation ledgers.

Source: [K07-002 — UnitModular / Physical MUR Integration and Prior Overlap](https://drive.google.com/file/d/1W_ivLQg1goMro_-mYOvGxOe7Yzzhznae/view?utm_source=chatgpt.com).

## 8. The exact FiberSpace signed telescope

This is the principal bridge from physical first-owner accounting into the FiberSpace proof architecture.

Let \\(C\_{p^-}(M)\\) be the number of physical survivors immediately before odd prime stage \\(p\\), and let

\\[ N_p(M) \\]

be the number newly obstructed at that stage.

The exact finite-set recurrence is

\\[ \boxed{ C_p(M)+N_p(M)=C\_{p^-}(M). } \\]

### 8.1 The local continuous comparison

The raw paired-modular fraction at stage \\(p\\) is

\\[ \boxed{ \alpha_p(M)=\frac{\nu_p(M)}p. } \\]

The corresponding local survival factor is

\\[ \boxed{ \beta_p(M)=1-\frac{\nu_p(M)}p. } \\]

The continuous comparison for the number newly struck is

\\[ \frac{\nu_p(M)}p C\_{p^-}(M). \\]

Define the integer stage discrepancy

\\[ \boxed{ \Delta_p(M)= pN_p(M)-\nu_p(M)C\_{p^-}(M). } \\]

Its normalized form is

\\[ \boxed{ \mathcal D_p(M)= N_p(M)-\frac{\nu_p(M)}p C\_{p^-}(M) = \frac{\Delta_p(M)}p. } \\]

These are exact definitions using the actual physical new-hit population.

The sign of \\(\mathcal D_p\\) records whether the actual new loss is above or below its local modular comparison quantity.

### 8.2 The exact stage recurrence

From the definitions,

\\[ N_p= \frac{\nu_p}{p}C\_{p^-}+\frac{\Delta_p}{p}. \\]

Substitute into

\\[ C_p=C\_{p^-}-N_p. \\]

This gives

\\[ \boxed{ C_p= \left(1-\frac{\nu_p}{p}\right)C\_{p^-} -\frac{\Delta_p}{p}. } \\]

Every term has an exact physical or modular definition.

### 8.3 The telescoping identity

Let \\(\mathcal P_M^{\mathrm{odd}}\\) be the ordered active odd-prime stage set.

Define the initial physical capacity

\\[ \boxed{ C_0(M)=\left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

The ideal comparison mass is

\\[ \boxed{ A(M)= C_0(M) \prod\_{p\in\mathcal P_M^{\mathrm{odd}}} \left(1-\frac{\nu_p(M)}p\right). } \\]

For stage \\(p\\), define the later-stage survival weight

\\[ \boxed{ w_p(M)= \frac1p \prod\_{\substack{q\in\mathcal P_M^{\mathrm{odd}}\\\q>p}} \left(1-\frac{\nu_q(M)}q\right). } \\]

Iterating the exact stage recurrence gives

\\[ \boxed{ G(M)= A(M)-\sum\_{p\in\mathcal P_M^{\mathrm{odd}}} w_p(M)\Delta_p(M), } \\]

where

\\[ G(M)=|\mathcal G_M|. \\]

Define the physical signed discrepancy

\\[ \boxed{ D(M)= \sum_p w_p(M)\Delta_p(M). } \\]

Then

\\[ \boxed{ G(M)=A(M)-D(M). } \\]

This is the central FiberSpace physical-telescope identity.

### 8.4 The exact positivity criterion

Because \\(G(M)\\) is a nonnegative integer,

\\[ \boxed{ G(M)>0 \iff D(M)\<A(M). } \\]

Likewise,

\\[ \boxed{ G(M)=0 \iff D(M)=A(M). } \\]

These equivalences hold for every \\(M\ge3\\) using the complete physical stage inventory.

The reviewed native chain includes `LPFOddStageSurvivors`, `LPFOddStageDiscrepancy`, `LPFExactTelescope`, `LPFPhysicalDiscrepancy`, `ExactTelescopingBridge`, and the FiberSpace terminal interfaces.

This is the exact point where the modular OMC structure becomes an analytic capacity comparison.

The physical owner sets determine each \\(N_p\\). The modular geometry determines each \\(\nu_p\\). The finite product and weights convert their signed differences into the final Goldbach witness count.

### 8.5 The raw-to-physical discrepancy bridge

The historical raw residue count and the actual physical capacity use slightly different parity-normalizations.

Let

\\[ \Pi_M=\prod\_{p\in\mathcal P_M^{\mathrm{odd}}} \left(1-\frac{\nu_p(M)}p\right). \\]

The physical ideal mass is

\\[ A\_{\mathrm{phys}}= \left\lfloor\frac{M-1}{2}\right\rfloor\Pi_M. \\]

The alternative raw mass is

\\[ A\_{\mathrm{raw}}=\frac{M-1}{2}\Pi_M. \\]

Their exact difference is

\\[ \boxed{ \mathcal R_M= A\_{\mathrm{raw}}-A\_{\mathrm{phys}} = \frac{(M-1)\bmod2}{2}\Pi_M. } \\]

Let \\(\delta\_{\mathrm{raw}}\\) denote raw survivor count minus raw ideal mass, and let \\(J_M\\) be the globally rescued final prime-pair positions.

The reviewed rebasing theorem is

\\[ \boxed{ D\_{\mathrm{phys}} = -\delta\_{\mathrm{raw}} -|J_M| -\mathcal R_M. } \\]

This formula gives an exact translation between the raw OMC discrepancy convention and the physical FiberSpace convention.

Source: [K09-009 — Physical Ownership, Parity Reduction, and Closure Bridges](https://drive.google.com/file/d/1Dja0bYz7z5dh0hNVg3qP1iQpriMBRfUu/view?utm_source=chatgpt.com).

## 9. The September horizontal Omega-MUR sweep

The September 23 research introduces a second way of organizing FiberSpace OMC: a horizontal modular base with dependent vertical exponent fibers.

Let \\(J\\) be a finite set of distinct odd primes.

For each \\(p\in J\\), the local obstruction residues are

\\[ \\{M,-M\\}\pmod p. \\]

The number of distinct local values is

\\[ \nu_p(M)= \begin{cases} 1,&p\mid M,\\\ 2,&p\nmid M. \end{cases} \\]

### 9.1 Collision-normalized horizontal states

Define

\\[ \boxed{ \Omega_H(M,J) = \prod\_{p\in J}\\{M,-M\\}\subseteq \prod\_{p\in J}\mathbb Z/p\mathbb Z. } \\]

The product takes the distinct residue values at each prime.

Its cardinality is

\\[ \boxed{ |\Omega_H(M,J)|= \prod\_{p\in J}\nu_p(M). } \\]

This is a universal finite-product identity.

### 9.2 Physical parity as an additional coordinate

The physical radius must satisfy

\\[ R\bmod2\ne M\bmod2. \\]

Let \\(c_2(M)\\) be the opposite parity residue.

For each horizontal state \\(h=(\tau_p)\_{p\in J}\\), form the CRT system

\\[ \boxed{ R\equiv c_2(M)\pmod2, } \\]

\\[ \boxed{ R\equiv\tau_p\pmod p \qquad(p\in J). } \\]

Because the moduli are pairwise coprime, there is exactly one CRT residue class modulo

\\[ \boxed{ Q_J=2\prod\_{p\in J}p. } \\]

Thus every distinct horizontal state specifies one arithmetic progression of physical-radius candidates.

The actual finite intersection is obtained by restricting those classes to

\\[ \boxed{0\le R\le M-3.} \\]

### 9.3 Exact interval counting

For each canonical CRT residue \\(a_h\in[0,Q_J)\\), the number of physical radii in that class is

\\[ \boxed{ n_h(M)= \left\lfloor\frac{M-3-a_h}{Q_J}\right\rfloor - \left\lfloor\frac{-1-a_h}{Q_J}\right\rfloor. } \\]

Summing over distinct horizontal states gives the complete raw simultaneous-obstruction population inside the parity-valid radius interval.

Proper owner conditions then select the corresponding actual physical obstruction set.

This retains the exact residue placement at every stage.

## 10. The vertical exponential OMC fibers

The horizontal system classifies modular radius states.

The vertical system classifies their possible realization through affine exponential processions.

Consider an affine representation

\\[ \boxed{ R=AB^e+C, } \\]

with integer core \\(A\\), base \\(B\ge2\\), exponent \\(e\\), and residual shift \\(C\\).

Fix a prime \\(p\\) and a horizontal residue target

\\[ \tau_p\in\\{M,-M\\}\pmod p. \\]

The vertical condition is

\\[ \boxed{ AB^e+C\equiv\tau_p\pmod p. } \\]

The September 23 checkpoint separates this into three regimes.

### 10.1 Base-locked regime

If \\(p\mid B\\), then for \\(e\ge1\\),

\\[ AB^e+C\equiv C\pmod p. \\]

The resulting exponent fiber is either the entire declared exponent domain or the empty set, according to whether

\\[ C\equiv\tau_p\pmod p. \\]

### 10.2 Core-locked regime

If

\\[ p\nmid B,\qquad p\mid A, \\]

then

\\[ AB^e+C\equiv C\pmod p. \\]

Again the exponent constraint has a fixed residue condition.

### 10.3 Exponent-orbit regime

If

\\[ p\nmid AB, \\]

then \\(A\\) and \\(B\\) are invertible modulo \\(p\\).

The target equation becomes

\\[ \boxed{ B^e\equiv(\tau_p-C)A^{-1}\pmod p. } \\]

Suppose the right side lies in the cyclic subgroup generated by \\(B\\), and \\(e_p\\) is one solution.

Let

\\[ d_p=\operatorname{ord}\_p(B). \\]

Then the complete exponent solution family is

\\[ \boxed{ e\equiv e_p\pmod{d_p}. } \\]

This is a universal multiplicative-order theorem under the displayed prime and invertibility conditions.

### 10.4 Generalized CRT for exponent fibers

Across several prime coordinates, periodic exponent conditions take the form

\\[ e\equiv e_p\pmod{d_p}. \\]

These periods can share factors.

The exact compatibility condition is

\\[ \boxed{ e_p\equiv e_q \pmod{\gcd(d_p,d_q)} } \\]

for every pair of active congruences.

When compatible, their common solution is one residue class modulo

\\[ \boxed{ \operatorname{lcm}\_{p\in J}d_p. } \\]

Accordingly, the vertical fiber over a selected horizontal state has one of three exact forms:

\\[ \boxed{ \text{empty},\qquad \text{unrestricted},\qquad \text{periodic}. } \\]

The classifications are conditional on the chosen affine representation, the exponent domain, and the modular compatibility tests.

### 10.5 The dependent-sum architecture

Let \\(V(h)\\) be the vertical exponent solution set associated with horizontal state \\(h\\).

The combined sweep is

\\[ \boxed{ \mathfrak S\_{M,J} = \bigsqcup\_{h\in\Omega_H(M,J)} \\{h\\}\times V(h). } \\]

In dependent-type notation,

\\[ \boxed{ \mathfrak S\_{M,J} = \sum\_{h:\Omega_H(M,J)}V(h). } \\]

The defining feature is that the vertical solution set depends on the horizontal modular state.

The September 23 checkpoint identifies this as the natural 5iBER integration of horizontal OMC obstruction geometry with exponential fibers.

Status: the local modular and multiplicative-order identities are universal arithmetic; the specific physical coverage adapter for the selected affine parametrization is an explicit research-stage theorem interface.

Source: [FiberSpace Omega-MUR Horizontal × Vertical Sweep — September 23](https://drive.google.com/file/d/1jXN890AHYRi3cPv3hcsmpfmO9egm51tA/view?utm_source=chatgpt.com).

## 11. The exact whole-base exponent fibers

The later FiberSpace kernel also contains a complementary exponent-fiber construction based directly on divisibility.

For \\(n>0\\) and \\(b\ge2\\), define

\\[ \boxed{ S_n(b)=\\{e\ge1:b^e\mid n\\}. } \\]

For a given exponent \\(e\ge1\\), define

\\[ \boxed{ L_n(e)=\\{b\ge2:b^e\mid n\\}. } \\]

With the native finite bounds, these are `exponentStack` and `exponentLayer`.

### 11.1 Exact vertical stack depth

Let

\\[ D_b(n)=\max\\{e\ge0:b^e\mid n\\}. \\]

Then

\\[ \boxed{ S_n(b)=\\{1,\ldots,D_b(n)\\}. } \\]

Therefore

\\[ \boxed{ |S_n(b)|=D_b(n). } \\]

This is universal arithmetic.

### 11.2 The base/exponent incidence count

Define

\\[ \boxed{ H(n)= \\#\\{(b,e):b\ge2,\ e\ge1,\ b^e\mid n\\}. } \\]

Counting first by base and then by exponent gives

\\[ \boxed{ H(n)= \sum\_{b=2}^{n}D_b(n) = \sum\_{e\ge1}|L_n(e)|. } \\]

Suppose

\\[ n=\prod\_{i=1}^{r}p_i^{a_i}. \\]

Then

\\[ \boxed{ |L_n(e)| = \prod\_{i=1}^{r} \left(\left\lfloor\frac{a_i}{e}\right\rfloor+1\right)-1. } \\]

Consequently

\\[ \boxed{ H(n)= \sum\_{e=1}^{\max_i a_i} \left[ \prod\_{i=1}^{r} \left(\left\lfloor\frac{a_i}{e}\right\rfloor+1\right)-1 \right]. } \\]

This formula applies to every integer \\(n\ge2\\).

### 11.3 Example: 72

For

\\[ 72=2^3\cdot3^2, \\]

we have

\\[ \Omega(72)=5,\qquad\omega(72)=2. \\]

Its exponent layers have sizes

\\[ |L\_{72}(1)|=11, \quad |L\_{72}(2)|=3, \quad |L\_{72}(3)|=1. \\]

Therefore

\\[ \boxed{H(72)=11+3+1=15.} \\]

This illustrates the distinct quantities carried by an OMC fiber:

\\[ \boxed{ \omega(72)=2,\quad \Omega(72)=5,\quad H(72)=15. } \\]

Each measures a different aspect of multiplicative structure.

### 11.4 Owner-exponent fibers

For an integer cutoff \\(N\\) and first-owner prime \\(p\\), define

\\[ \boxed{ F_p(N)= \\{(n,b,e): 2\le n\le N,\ \operatorname{LPF}(n)=p,\ b^e\mid n,\ b\ge2,\ e\ge1\\}. } \\]

Every integer owned by \\(p\\) has a canonical representative

\\[ \boxed{ n\longmapsto(n,p,1). } \\]

The projection

\\[ (n,b,e)\longmapsto n \\]

maps the owner-exponent fiber onto the first-owner integer layer.

Its exact cardinality is

\\[ \boxed{ |F_p(N)| = \sum\_{\substack{2\le n\le N\\\\\operatorname{LPF}(n)=p}} H(n). } \\]

Thus

\\[ \boxed{ \\#\\{n\le N:\operatorname{LPF}(n)=p\\} \le |F_p(N)|. } \\]

The reviewed modules `ExponentFiber`, `ExponentFiberInitialInterval`, `OwnerExponentFiber`, and `OwnerExponentFiberIncidence` formalize the corresponding definitions, depth results, and owner-fiber injections.

These enriched states provide finite capacities for owner/species counting and for the physical new-hit injection interfaces.

Source: [K05-001 — Exponent Fibers and Owner-Exponent Incidence](https://drive.google.com/file/d/1KXgrCbicWeVkSPeN22GRZ66ybsgxqdFp/view?utm_source=chatgpt.com).

## 12. Primorial and Ordered Coset integration

The horizontal FiberSpace construction can be specialized to primorial frames.

Let

\\[ \boxed{ W_n=P_n^\\#=\prod\_{i=1}^{n}P_i. } \\]

At every constituent prime,

\\[ W_n\equiv0\pmod p. \\]

For an even target \\(E\\), define the paired-acceptable residue set

\\[ \boxed{ \mathcal A\_{W_n}(E) = \\{a\in[0,W_n): \gcd(a,W_n)=\gcd(E-a,W_n)=1\\}. } \\]

Its exact complete-period count is

\\[ \boxed{ |\mathcal A\_{W_n}(E)| = \prod\_{p\mid W_n} (p-\nu_p(E)). } \\]

The absolute Wave coordinate is

\\[ \boxed{ L=jW_n+a,\qquad U=E-jW_n-a. } \\]

For each new prime \\(q\nmid W_n\\), the divisibility phases are

\\[ \boxed{ j\equiv-aW_n^{-1}\pmod q } \\]

and

\\[ \boxed{ j\equiv(E-a)W_n^{-1}\pmod q. } \\]

A complete \\(q\\)-index orbit contains exactly

\\[ \boxed{q-\nu_q(E)} \\]

raw paired-clear lifts.

The physical FiberSpace then applies the actual interval, parity, proper-owner, and species restrictions.

### 12.1 Horizontal CRT and vertical species

This gives two distinct types of refinement.

Horizontal refinement: Add another prime modulus and divide the existing residue classes into smaller CRT cells.

Vertical refinement: Attach higher prime-power valuations, exact exponent stacks, and species coordinates to the integers realized in those cells.

The complete state can therefore be written

\\[ \boxed{ (j,a,\mathbf r,\mathbf Q, \mathcal E(L),\mathcal E(U), O(L),O(U)). } \\]

Its projections recover the Prime Modular Signature, Full Modular Signature, Wave coordinates, Exact Species, and paired first-owner information.

### 12.2 Factorial Lighthouse integration

For

\\[ A=N!,\qquad W=\prod\_{\substack{p\le N\\\p\text{ prime}}}p, \\]

write

\\[ \boxed{A=\Gamma W.} \\]

Every factorial Wave decomposes into \\(\Gamma\\) primorial blocks.

A position has coordinates

\\[ \boxed{ X=jA+tW+a, \quad 0\le t<\Gamma,\quad0\le a\<W. } \\]

The lower prime-generator phases are preserved by both shifts \\(W\\) and \\(A\\).

Higher-prime phases evolve through the associated quotient-index congruences.

This allows the same OMC fiber to be studied in either a primorial or a factorial coordinate system.

## 13. A complete worked MUR-coupled OMC example: \\(E=62\\)

Take

\\[ E=62,\qquad M=31. \\]

The physical radius space is

\\[ \boxed{ \mathcal R\_{31}=\\{0,2,4,\ldots,28\\}. } \\]

Its cardinality is

\\[ \boxed{|\mathcal R\_{31}|=15.} \\]

The complete active odd-prime horizon is

\\[ \boxed{\\{3,5,7\\}.} \\]

### 13.1 The exact physical first-owner progression

The reviewed FiberSpace K09-009 source records:

| Stage | Before-stage survivors | Newly blocked | After-stage survivors |
| ----- | ---------------------- | ------------- | --------------------- |
| 3     | 15                     | 9             | 6                     |
| 5     | 6                      | 2             | 4                     |
| 7     | 4                      | 1             | 3                     |

Thus

\\[ \boxed{ 15=9+2+1+3. } \\]

The final surviving radii are

\\[ \boxed{ \\{0,12,28\\}. } \\]

They produce the Goldbach pairs

\\[ \boxed{ \begin{aligned} 62&=31+31,\\\ 62&=19+43,\\\ 62&=3+59. \end{aligned} } \\]

So

\\[ \boxed{G(31)=3.} \\]

### 13.2 The strict prime-source OMC population

The strict lower source-prime set is

\\[ \boxed{ P\_{62}^{<}= \\{3,5,7,11,13,17,19,23,29\\}. } \\]

Its nine source/complement fibers are:

| Source \\(s\\) | Complement \\(62-s\\) | Exact factorization | OMC first owner |
| -------------- | --------------------- | ------------------- | --------------- |
| 3              | 59                    | Prime               | Prime survivor  |
| 5              | 57                    | \\(3\cdot19\\)      | 3               |
| 7              | 55                    | \\(5\cdot11\\)      | 5               |
| 11             | 51                    | \\(3\cdot17\\)      | 3               |
| 13             | 49                    | \\(7^2\\)           | 7               |
| 17             | 45                    | \\(3^2\cdot5\\)     | 3               |
| 19             | 43                    | Prime               | Prime survivor  |
| 23             | 39                    | \\(3\cdot13\\)      | 3               |
| 29             | 33                    | \\(3\cdot11\\)      | 3               |

The exact owner spectrum is

\\[ \boxed{ H_3(62)=5,\qquad H_5(62)=1,\qquad H_7(62)=1. } \\]

The strict off-diagonal prime-complement count is

\\[ G\_{\mathrm{strict}}(62)=2. \\]

Therefore

\\[ \boxed{ 9=2+5+1+1. } \\]

The prime midpoint 31 supplies the diagonal contribution, giving

\\[ \boxed{ G\_{\mathrm{total}}(62)=2+1=3. } \\]

### 13.3 Example of a complete OMC fiber

Choose source prime

\\[ s=17. \\]

Its complement is

\\[ c=62-17=45=3^2\cdot5. \\]

The FiberSpace coordinates include

\\[ \boxed{ \omega(45)=2,\qquad\Omega(45)=3, } \\]

\\[ \boxed{\lambda(45)=(2,1).} \\]

At modulus 3,

\\[ 45=3\cdot15+0,\qquad v_3(45)=2. \\]

At modulus 5,

\\[ 45=5\cdot9+0,\qquad v_5(45)=1. \\]

The proper obstruction-owner set is

\\[ \boxed{O\_{62}(17)=\\{3,5\\}.} \\]

Its canonical complement owner is

\\[ \boxed{o\_{62}(17)=3.} \\]

The physical MUR radius is

\\[ R=31-17=14. \\]

The corresponding endpoints are

\\[ L=17,\qquad U=45. \\]

Their product is

\\[ \boxed{ LU=765=31^2-14^2. } \\]

The exact physical first owner is 3, agreeing with the source OMC complement owner.

The raw stage-5 strike remains recorded as a later overlap incidence.

This one example displays the Unit, Modular, Complement, Omega, Exact Species, LPF-owner, and MUR product coordinates together.

### 13.4 Full raw incidence accounting

The same reviewed target has the following full-offset ledger:

| Stage | Raw divisor hits | Proper hits | First-owned | Prior overlaps | Endpoint corrections |
| ----- | ---------------- | ----------- | ----------- | -------------- | -------------------- |
| 2     | 15               | 15          | 15          | 0              | 0                    |
| 3     | 20               | 19          | 9           | 10             | 1                    |
| 5     | 12               | 11          | 2           | 9              | 1                    |
| 7     | 8                | 7           | 1           | 6              | 1                    |
| Total | 55               | 52          | 27          | 25             | 3                    |

This yields

\\[ \boxed{55=27+25+3.} \\]

The original full offset carrier has 30 positions. Twenty-seven are finally blocked and three are Goldbach witnesses:

\\[ \boxed{30=27+3.} \\]

After the exact stage-2 reduction, the physical odd carrier has 15 positions, giving

\\[ \boxed{15=12+3.} \\]

These are two compatible counts on their explicitly defined carriers.

## 14. FiberSpace OMC as a mathematical topology

The original architecture describes OMC as a dependent set-of-sets. Several precise topologies can be placed on that structure.

### 14.1 The dependent-sum topology

Let the base consist of legal source coordinates

\\[ B=\\{(E,s):E\text{ even},\ s\in P_E\\}. \\]

The total OMC space is

\\[ \boxed{ \mathfrak F= \bigsqcup\_{b\in B}\mathcal F_b. } \\]

The projection is

\\[ \boxed{ \pi:\mathfrak F\to B, \qquad \pi(b,x)=b. } \\]

The fiber over \\(b\\) is

\\[ \boxed{\pi^{-1}(b)=\mathcal F_b.} \\]

At each finite research cutoff, the base and fibers can be given finite discrete topologies.

For the full integer-indexed construction, a disjoint-union topology is available.

This supplies a mathematically defined topological realization of the OMC dependent type.

The term fiber bundle can be specialized further when a particular topology and compatible local-triviality structure are supplied.

### 14.2 Modular-cylinder topology

For a modulus \\(d\\) and residue \\(a\\), define the congruence cylinder

\\[ \boxed{ C(d,a)=\\{n:n\equiv a\pmod d\\}. } \\]

These cylinders form the standard congruence-neighborhood basis associated with the profinite topology on integers.

The OMC modular signature is naturally compatible with this topology.

For a fixed source prime \\(s\\), the complement condition

\\[ q\mid(E-s) \\]

defines the target congruence class

\\[ \boxed{ E\equiv s\pmod q. } \\]

For higher exponent depth,

\\[ \boxed{ q^a\mid(E-s) \iff E\equiv s\pmod{q^a}. } \\]

These are nested modular neighborhoods of the source coordinate.

### 14.3 Prime-adic valuation topology

The complete prime-power modular structure embeds into

\\[ \boxed{ \widehat{\mathbb Z} \cong \prod\_{p\in\mathbb P}\mathbb Z_p. } \\]

For each prime \\(p\\), the valuation layers satisfy

\\[ \\{n:v_p(n)\ge a+1\\} \subseteq \\{n:v_p(n)\ge a\\}. \\]

These are nested \\(p\\)-adic congruence conditions.

The Exact Species vector is a multiplicative label attached to the integer represented in the profinite coordinate system.

This provides a precise topology for analyzing prime-power depth and the alignment of modular zero fibers.

### 14.4 The first-owner filtration

For a fixed physical midpoint, define the cumulative covered sets

\\[ \mathcal U\_{\le p} = \bigcup\_{q\le p}B_q(M). \\]

These form a nested filtration:

\\[ \boxed{ \mathcal U\_{\le p_1} \subseteq \mathcal U\_{\le p_2} \subseteq\cdots } \\]

as the stage cutoff increases.

Their successive differences are exactly the first-owner sets:

\\[ \boxed{ \mathcal U\_{\le p}\setminus\mathcal U\_{\<p} =F_p(M). } \\]

The surviving sets form the reverse filtration:

\\[ S\_{p_1}\supseteq S\_{p_2}\supseteq\cdots. \\]

This is a natural filtered-space structure for physical obstruction growth.

The filtration carries exact cardinality increments and produces the finite telescope.

### 14.5 The obstruction-intersection nerve

For a family of physical obstruction sets \\(\\{B_p(M)\\}\\), form a simplicial complex whose vertices are prime stages.

A finite stage subset \\(J\\) is a simplex when

\\[ \boxed{ \bigcap\_{p\in J}B_p(M)\ne\varnothing. } \\]

Edges correspond to simultaneous two-prime obstructions; higher simplices correspond to higher multiplicity.

This is the nerve of the obstruction family.

The intersection cardinality sums

\\[ I_k= \sum\_{\substack{J\\\\|J|=k}} \left|\bigcap\_{p\in J}B_p(M)\right| \\]

retain more information than the simplicial incidence pattern alone.

Together, the nerve and its weighted intersections give a topological/combinatorial representation of the physical overlap ledger.

### 14.6 The species-stratified physical space

Each MUR radius has an endpoint-species pair

\\[ \boxed{ (\lambda(L_R),\lambda(U_R)). } \\]

These labels partition the physical space into species strata.

Using the project's eight principal native species groups gives an \\(8\times8\\) paired classification with 64 labelled cells.

The refined PrimeEX exponent profiles further subdivide those cells.

Each stratum can be intersected with the first-owner sets, the primorial CRT cells, and a selected physical radius interval.

This is a precise mathematical basis for a stratified FiberSpace, with finite arithmetic strata indexed by actual endpoint factorization.

## 15. MUR-coupled OMC and the Secant–Parabola topology

The MUR product coordinate is

\\[ \boxed{ C(R)=L_RU_R=M^2-R^2. } \\]

For every physical radius,

\\[ \boxed{ 6M-9\le C(R)\le M^2. } \\]

The lower endpoint \\(L=3\\) gives the extremal product

\\[ 3(2M-3)=6M-9. \\]

The diagonal \\(R=0\\) gives \\(C=M^2\\) when it belongs to the physical parity carrier.

### 15.1 Product/radius bijection

The map

\\[ \boxed{ R\mapsto M^2-R^2 } \\]

is injective on the nonnegative physical radius space.

Its inverse is

\\[ \boxed{ R=\sqrt{M^2-C} } \\]

for product values belonging to the physical image.

The reviewed L4 Secant/Inverse Placement source gives the exact admission conditions through the integer square root, physical radius bound, and parity.

Thus the physical FiberSpace can be represented either by radius coordinates or by its paired-product image.

### 15.2 Prime-pair criterion

For physical endpoints \\(L,U\ge3\\),

\\[ \boxed{ \Omega(LU)=\Omega(L)+\Omega(U). } \\]

Therefore

\\[ \boxed{ \Omega(LU)=2 \iff L\text{ and }U\text{ are both prime}. } \\]

This is an exact multiplicative reformulation of the prime–prime witness condition.

It connects MUR geometry to Exact Species through the product \\(M^2-R^2\\).

### 15.3 Source-preserving target transport

For \\(k\ge0\\), define

\\[ \boxed{ (M,R)\mapsto(M+k,R+k). } \\]

Then

\\[ \boxed{ L'=M+k-(R+k)=L } \\]

and

\\[ \boxed{ U'=M+k+R+k=U+2k. } \\]

The product changes by

\\[ \boxed{ C'=C+2kL. } \\]

The invariant parabola relation remains

\\[ \boxed{ C'+(R+k)^2=(M+k)^2. } \\]

The lower prime-source fiber stays fixed, while the upper complement fiber advances through an exact even translation.

For modulus \\(q\\), if \\(q\mid2k\\), then

\\[ \boxed{U'\equiv U\pmod q.} \\]

This is an exact alignment rule for the moving OMC complement phase.

It supplies the arithmetic foundation for ESR6 source-preserving transport and prime-anchor continuance.

## 16. Further applications

### Fixed-gap prime pairs

Replace the complementary relation \\(L+U=E\\) with a fixed-gap relation \\(U=L+h\\).

The same prime-owner, exponent-fiber, and CRT machinery applies, with local forbidden classes \\(0\\) and \\(-h\pmod p\\).

For squarefree primorial \\(W\\), the raw complete-period count is

\\[ \boxed{ \prod\_{p\mid W}(p-\nu_p(h)), } \\]

where \\(\nu_p(h)=1\\) when \\(p\mid h\\), and 2 otherwise.

This gives the finite-modular analogue for twin primes and general fixed even gaps.

### Exact Species combinatorics

For fixed greatest prime factor \\(P_n\\), distinct-prime support \\(k\\), and total exponent depth \\(t\\), the finite exponent-shape population is governed by the distribution of positive exponents among selected prime generators.

One exact labelled count is

\\[ \boxed{ \binom{n-1}{k-1}\binom{t-1}{k-1}, } \\]

for integers whose greatest prime factor is \\(P_n\\), whose \\(\omega\\) equals \\(k\\), and whose \\(\Omega\\) equals \\(t\\).

FiberSpace can attach the resulting exact species labels to owner and physical-placement strata.

### Signed overlap and Anti-Shield coverage

The physical stage union is

\\[ \mathcal B_M=\bigcup_pB_p(M). \\]

The all-blocked condition is

\\[ \boxed{\mathcal B_M=\mathcal R_M.} \\]

The equivalent witness condition is

\\[ \boxed{G(M)=0.} \\]

The equivalent signed FiberSpace condition is

\\[ \boxed{D(M)=A(M).} \\]

The equivalent full owner-capacity condition is

\\[ \boxed{\sum_pN_p(M)=|\mathcal R_M|.} \\]

These identities give several exact descriptions of the same countercase saturation state.

They permit the research to approach the saturation condition through geometry, first-owner capacity, signed discrepancy, or modular intersections.

### CRT averaging and conditional closure

The native `FiberSpaceMasterTheorem`, `FiberSpaceTerminal`, and translated-invariant source interfaces also develop CRT averaging.

Their arithmetic core uses complete modular periods to prove cancellation of properly defined mean-zero phase errors.

A typical exact local error is

\\[ \boxed{ \mathcal E(a,p)=pH(a,p)-\nu_pS(a,p). } \\]

Under a complete local translation orbit,

\\[ \boxed{ \sum\_{a=0}^{p-1}\mathcal E(a,p)=0. } \\]

Periodic replication then transports that cancellation to a complete CRT period.

The source theorems combine these identities with their explicit physical bridge and comparison hypotheses to derive positive Goldbach witness cardinality.

This is a separate conditional closure route from the direct first-owner strict-capacity comparison, sharing the same underlying modular and physical geometry.

## 17. Verified arithmetic, Lean proofs, and bounded results

| Result                                              | Status                                                  | Mathematical domain                        |
| --------------------------------------------------- | ------------------------------------------------------- | ------------------------------------------ |
| OMC dependent source/complement fibers              | Exact set/type construction                             | All even targets and legal prime sources   |
| Quotient/remainder and modular valuation identities | Universal arithmetic                                    | All positive moduli and integer inputs     |
| Prime/composite characterization by \\(\Omega\\)    | Universal arithmetic                                    | All integers at least 2                    |
| Proper obstruction set and LPF ownership            | Universal arithmetic                                    | All composite complements                  |
| MUR endpoint and radius bijection                   | Universal arithmetic; Lean-source verified              | Every \\(M\ge3\\)                          |
| Stage-2 parity reduction                            | Lean-source verified                                    | Every \\(M\ge3\\)                          |
| Mirrored modular obstruction classes                | Universal arithmetic; Lean-source verified              | Every prime stage                          |
| First physical owner and disjoint union             | Universal finite-set arithmetic; Lean-source verified   | Every complete finite active-stage carrier |
| Raw/new/prior/endpoint partition                    | Lean-source verified                                    | Native stage and carrier hypotheses        |
| Same/cross-endpoint prior refinement                | Lean-source verified                                    | Native owner-selection hypotheses          |
| Signed FiberSpace telescope                         | Lean-source verified                                    | Complete active physical stage inventory   |
| \\(G(M)>0\iff D(M)\<A(M)\\)                         | Universal conditional equivalence; Lean-source verified | Every \\(M\ge3\\)                          |
| Horizontal CRT state cardinality                    | Universal arithmetic                                    | All finite distinct odd-prime sets         |
| Vertical multiplicative-order congruences           | Universal arithmetic                                    | All compatible affine regimes              |
| Generalized vertical CRT                            | Universal arithmetic                                    | Compatible exponent congruence families    |
| Exact whole-base exponent stacks                    | Universal arithmetic; Lean-source verified              | Every positive integer and base at least 2 |
| Owner-exponent projection and injection             | Lean-source verified                                    | Defined finite owner domains               |
| Secant–Parabola placement                           | Universal arithmetic; Lean-source verified              | Physical endpoint/product image            |
| Horizontal-to-vertical canonical physical coverage  | Research-stage adapter                                  | Declared affine parametrizations           |
| Target-uniform strict physical capacity             | Active proof objective                                  | All eligible even targets                  |

### 17.1 Compilation and formal source record

The September 23 FiberSpace horizontal/vertical checkpoint records a successful full build with 9,375 jobs, together with an accepted focused build of the affine intersection module.

The October 17–19 source reviews identify accepted implementations of the physical first-owner, UnitModular/MUR integration, exponent-fiber, signed-discrepancy, and Secant/placement machinery.

The later Track A, Track BC, and ESRH integration work uses these modules within the expanding FiberSpace kernel.

### 17.2 Bounded OMC owner census

The September 22 OMC checkpoint records a finite owner-spectrum census over 1,056 exactly evaluated even targets, with maximum target

\\[ \boxed{E=358{,}718.} \\]

The owner cutoff through 601 covers the complete possible composite-complement LPF horizon in that recorded domain.

Consequently the remaining owner-filtered strict source count equals the exact prime-complement count at the completed stage for every evaluated target.

### 17.3 Bounded MUR/FiberSpace reconstruction

The October 23 S03 independently checked 266,436 of 266,436 arithmetic assertions over its declared quotient/remainder, reflected-complement, CRT, clipped-Wave, and source-owner domains.

The S05 primorial/physical-placement review separately checked 11,015 of 11,015 assertions over its declared finite frames and targets.

These results support the exact modular and physical translations used across the constructions.

## 18. The complete mathematical relationship

The entire system can be organized as

\\[ \boxed{ \begin{gathered} \text{Integer }n \longrightarrow \text{Unit, Modular, Square, Omega Processions}\\\\[4pt] \Downarrow\\\\[4pt] (E,s) \longrightarrow c_E(s)=E-s\\\\[4pt] \Downarrow\\\\[4pt] \Sigma(c),\ v_p(c),\ \Omega(c),\ \lambda(c),\ O_E(s)\\\\[4pt] \Downarrow\\\\[4pt] \text{OMC dependent source fibers}\\\\[4pt] \Downarrow\\\\[4pt] L=M-R,\quad U=M+R\\\\[4pt] \Downarrow\\\\[4pt] \text{MUR paired physical fibers}\\\\[4pt] \Downarrow\\\\[4pt] R\equiv\pm M\pmod p\\\\[4pt] \Downarrow\\\\[4pt] \text{Horizontal CRT cells and vertical exponent fibers}\\\\[4pt] \Downarrow\\\\[4pt] \text{Proper stage sets and canonical first ownership}\\\\[4pt] \Downarrow\\\\[4pt] \mathcal R_M = \mathcal G_M\sqcup\bigsqcup_pF_p(M)\\\\[4pt] \Downarrow\\\\[4pt] G(M)=A(M)-D(M). \end{gathered} } \\]

The essential conclusions are these:

FiberSpace OMC is an exact indexed arithmetic structure over source primes and complements, retaining modular phase, quotient position, exponent depth, Exact Species, and obstruction-owner data.

MUR-coupled OMC identifies how those arithmetic fibers occupy the actual mirrored physical candidate space, and how their proper obstruction incidences become disjoint first-owner losses.

The FiberSpace telescope transforms those physical losses into an exact weighted comparison between ideal modular capacity and actual witness count.

The universal arithmetic identities, accepted first-owner and telescope theorems, bounded owner-spectrum checks, and current physical-placement modules together provide the mathematical interfaces for the strict-capacity and continuance research. The principal quantified closure target is the positive physical surplus

\\[ \boxed{ A(M)-D(M)>0 } \\]

for every eligible midpoint, or an equivalent strict physical owner-capacity inequality under the native kernel's stated hypotheses.

The central structural theme is exact arithmetic information preserved across dependent fibers, reflected physical pairs, modular phases, and first-owner conservation.
