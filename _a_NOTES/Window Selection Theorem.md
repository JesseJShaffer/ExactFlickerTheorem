# Window-Selection Theorem and OMC–Physical MUR Adapters

### Complete mathematical reference — 5UP–MUR–Space

The project's Window-Selection Theorem and OMC–Physical MUR adapters connect three mathematical structures:

1. OMC: Modular complement signatures, exact composite ownership, first-owner classifications, and prime-source relationships.
2. Physical MUR: Actual integer positions, midpoint/radius coordinates, proper endpoint obstructions, disjoint ownership, and signed mass accounting.
3. Window selection: Exact finite intervals or candidate subsets, their modular obstruction counts, overlap credits, and sufficient conditions for finding a prime pair.

The central mathematical relationship is

\\[ \boxed{ \text{Goldbach witnesses in a window} = \text{physical candidate count} - \text{raw proper obstruction incidence} + \text{prior-overlap credit}. } \\]

This is an exact identity for every legal finite window, at arbitrarily large integer targets.

The accompanying window-selection criterion states that an independently certified positive value of this lower bound guarantees at least one Goldbach pair in the selected window.

The OMC–Physical MUR adapters provide the arithmetic mappings needed to express the same physical population through native modular, first-owner, and signed-discrepancy coordinates.

I reviewed the project's original Window-Selection research assignment, the K07-002 Lean source review, the R011 theorem registry, the Step 7 movable-window methodology, the R16A short-window budget, and the latest retrieved R027 living theorem registry.

## 1. Three distinct theorem layers

| Layer                    | Main mathematical object                                                        | Established scope                                       |
| ------------------------ | ------------------------------------------------------------------------------- | ------------------------------------------------------- |
| Window arithmetic        | \\(K+P=I+G\\), sliding recurrence, coverage weights                             | Universal finite-set theorems                           |
| OMC–Physical MUR adapter | Source/radius correspondence and native owner partitions                        | Universal identities and inspected Lean source theorems |
| Uniform window selection | A positive independently bounded window for each sufficiently large even target | Active quantitative theorem-development objective       |

These layers fit together while preserving the difference between a mathematical identity, a conditional existence theorem, and an independent quantitative estimate.

# Part I. The physical Goldbach space

## 2. Midpoint and radius coordinates

Let

\\[ E=2M,\qquad M\ge3. \\]

For every permitted radius \\(R\\), define the complementary endpoints

\\[ \boxed{ L_R=M-R,\qquad U_R=M+R. } \\]

They satisfy

\\[ \boxed{L_R+U_R=2M.} \\]

The native odd-endpoint physical carrier is

\\[ \boxed{ \mathcal U_M = \\{R\in\mathbb N: R\le M-3,\ R\bmod2\ne M\bmod2\\}. } \\]

Its cardinality is

\\[ \boxed{ |\mathcal U_M| = \left\lfloor\frac{M-1}{2}\right\rfloor. } \\]

Each radius corresponds to one lower odd candidate \\(L_R\\) between 3 and \\(M\\).

The corresponding lower-source set is

\\[ \mathcal S_M = \\{s:3\le s\le M,\ s\text{ odd}\\}. \\]

The mapping

\\[ \boxed{ s=M-R,\qquad R=M-s } \\]

is an exact bijection between these two carriers.

For a Goldbach witness, both endpoints are prime:

\\[ \operatorname{Prime}(L_R) \land \operatorname{Prime}(U_R). \\]

The number of unordered odd-prime Goldbach pairs is therefore

\\[ \boxed{ G(M)= \\#\\{R\in\mathcal U_M: \operatorname{Prime}(M-R) \land \operatorname{Prime}(M+R)\\}. } \\]

The diagonal case \\(R=0\\) represents \\(M+M\\), contributing a witness when \\(M\\) is prime.

The target \\(E=4\\) is represented separately by \\(2+2\\).

Universal theorem: For every \\(M\ge3\\), the physical radius witness set is in bijection with the canonical unordered odd-prime Goldbach representations of \\(2M\\).

# Part II. The Window-Selection Theorem

## 3. Exact physical incidence counting

Choose any finite window or candidate subset

\\[ S\subseteq\mathcal U_M. \\]

For each \\(R\in S\\), let \\(m_M(R)\\) be the number of distinct active proper-prime obstruction stages striking either endpoint.

At a prime stage \\(p\\), the proper paired obstruction condition is

\\[ \boxed{ \begin{aligned} \operatorname{Proper}(M,p,R) \iff{}& \bigl(p\mid(M-R)\land p\<M-R\bigr)\\\ &\lor \bigl(p\mid(M+R)\land p\<M+R\bigr). \end{aligned} } \\]

A prime that properly divides both endpoints contributes one stage label to the paired obstruction count.

With a complete certification inventory of odd primes through \\(\lfloor\sqrt{2M}\rfloor\\), the condition

\\[ m_M(R)=0 \\]

is equivalent to both endpoints being prime.

Define the four exact window statistics:

\\[ \boxed{K(S)=|S|} \\]

\\[ \boxed{I(S)=\sum\_{R\in S}m_M(R)} \\]

\\[ \boxed{ P(S)=\sum\_{R\in S}\max(m_M(R)-1,0) } \\]

\\[ \boxed{ G(S)=\\#\\{R\in S:m_M(R)=0\\}. } \\]

Here:

- \\(K\\) is the number of actual eligible physical positions.
- \\(I\\) is total raw proper-stage incidence.
- \\(P\\) is repeated-incidence or prior-owner credit.
- \\(G\\) is the actual surviving prime-pair count.

## 4. Universal window identity

The fundamental 5UP Window Identity

\\[ \boxed{K(S)+P(S)=I(S)+G(S)} \\]

\\[ \boxed{G(S)=K(S)-I(S)+P(S)} \\]

### Proof

For each candidate, write \\(k=m_M(R)\\). The following integer identity holds for every \\(k\ge0\\):

\\[ \boxed{ 1+\max(k-1,0) = k+\mathbf1\_{\\{k=0\\}}. } \\]

For \\(k=0\\), both sides equal 1.

For \\(k\ge1\\), both sides equal \\(k\\).

Summing over the selected window gives

\\[ \sum\_{R\in S}1+ \sum\_{R\in S}\max(m_M(R)-1,0) = \sum\_{R\in S}m_M(R) + \sum\_{R\in S}\mathbf1\_{\\{m_M(R)=0\\}}. \\]

Thus

\\[ K(S)+P(S)=I(S)+G(S). \\]

Proof scope: Every finite legal candidate subset, for every \\(M\ge3\\), regardless of the size or geometric placement of the window.

### Immediate existence equivalence

Because \\(G(S)\\) is a nonnegative integer,

\\[ \boxed{ G(S)>0 \iff I(S)\<K(S)+P(S). } \\]

This is the exact mathematical basis of the window-selection program.

## 5. The certified window-selection criterion

Suppose a research method provides independently established bounds

\\[ I(S)\le U(M,S) \\]

and

\\[ L(M,S)\le P(S). \\]

The window identity gives

\\[ G(S) \ge K(S)-U(M,S)+L(M,S). \\]

Consequently,

\\[ \boxed{ U(M,S)\<K(S)+L(M,S) \ \Longrightarrow\ G(S)\ge1. } \\]

This is a universal conditional theorem.

The orientations are important: the useful estimate for raw obstruction incidence is an upper bound, while the useful estimate for overlap credit is a lower bound.

The two can be combined into a certified survival margin

\\[ \boxed{ \mathcal C(M,S) = K(S)-U(M,S)+L(M,S). } \\]

Whenever

\\[ \boxed{\mathcal C(M,S)\ge1,} \\]

the selected physical window contains a prime pair.

## 6. The quantified all-target window theorem

Let \\(\mathcal A_M\\) be a predetermined family of allowable windows.

The all-target mathematical objective is

\\[ \boxed{ \forall M\ge M_0,\  \exists S\in\mathcal A_M: \mathcal C(M,S)\ge1. } \\]

Combining this with the previous theorem yields

\\[ \boxed{ \forall M\ge M_0,\quad G(M)\ge1. } \\]

A finite verification of the remaining targets below \\(2M_0\\), together with \\(4=2+2\\), gives the corresponding full-domain conclusion.

The retrieved R011 and R027 theorem registers retain this uniform positive-margin statement as an active independent quantitative objective. Its mathematical inputs are the established window identities, CRT placement formulas, and owner/overlap bounds.

## 7. Window translation and exact boundary rules

There are two useful window coordinates: physical lower-source integers and indices of consecutive admissible odd candidates.

Let

\\[ n=\left\lfloor\frac{M-1}{2}\right\rfloor. \\]

The canonical lower-source enumeration is

\\[ s_j=3+2j,\qquad 0\le j\<n. \\]

The corresponding radius is

\\[ R_j=M-3-2j. \\]

A window containing \\(\ell\\) consecutive canonical candidates is

\\[ \boxed{ W\_{a,\ell}=\\{s_a,\ldots,s\_{a+\ell-1}\\}, \qquad0\le a\le n-\ell. } \\]

Its candidate cardinality is exactly \\(\ell\\).

### Universal sliding-window recurrence

Let \\(f(j)\\) be any statistic attached to physical candidate \\(j\\). Then

\\[ \boxed{ \sum\_{j=a+1}^{a+\ell}f(j)+f(a) = \sum\_{j=a}^{a+\ell-1}f(j)+f(a+\ell). } \\]

Apply this to the obstruction multiplicity \\(m_j\\), overlap credit \\(p_j=\max(m_j-1,0)\\), and witness indicator \\(g_j=\mathbf1\_{\\{m_j=0\\}}\\):

\\[ \boxed{I\_{a+1,\ell}+m_a=I\_{a,\ell}+m\_{a+\ell}} \\]

\\[ \boxed{P\_{a+1,\ell}+p_a=P\_{a,\ell}+p\_{a+\ell}} \\]

\\[ \boxed{G\_{a+1,\ell}+g_a=G\_{a,\ell}+g\_{a+\ell}.} \\]

Proof scope: Every legal window translation, at any integer scale.

These are exact boundary-exchange laws. They allow a completed physical incidence ledger to be shifted efficiently from one window placement to the next.

The source-intact Track A modules include `LPFSlidingCorrectionReindex`, `LPFSlidingCoverageCancellation`, `LPFSlidingCoverageCreditLedger`, `LPFSlidingSignedReindex`, and `LPFSlidingWindow`.

The October 15 B32/B34 source reviews examined these implementations, including their native theorems on window reindexing, corrected overlap mass, signed budgets, and conditional witness extraction.

## 8. The exact window-coverage theorem

An especially useful identity concerns the number of windows containing each candidate.

For an ordered carrier of \\(n\\) positions and fixed width \\(\ell\\), there are

\\[ \boxed{n-\ell+1} \\]

admissible starts.

A position \\(j\\) belongs to the window beginning at \\(a\\) precisely when

\\[ a\le j\<a+\ell. \\]

The number of starts whose windows contain position \\(j\\) is therefore

\\[ \boxed{ w\_\ell(j) = \min(j,n-\ell) - \max(0,j-\ell+1)+1. } \\]

For \\(0\le j\<n\\),

\\[ \boxed{1\le w\_\ell(j)\le\ell.} \\]

Consider seven candidates and windows of three candidates each.

Five movable windows across seven positions

Row

0

1

2

3

4

5

6

W0

W1

W2

W3

W4

Weight

1

2

3

3

3

2

1

Each candidate is covered by between one and three windows. The weights sum to 15, equal to five windows times three positions per window.

Summing all coverage multiplicities,

\\[ \boxed{ \sum\_{j=0}^{n-1}w\_\ell(j) = \ell(n-\ell+1). } \\]

For an arbitrary statistic \\(f(j)\\), finite sum interchange gives

\\[ \boxed{ \sum\_{a=0}^{n-\ell} \sum\_{j=a}^{a+\ell-1}f(j) = \sum\_{j=0}^{n-1}w\_\ell(j)f(j). } \\]

Apply this to the Goldbach witness indicator:

\\[ \boxed{ \sum_a G(W\_{a,\ell}) = \sum_j w\_\ell(j)\mathbf1\_{\\{m_j=0\\}}. } \\]

Because every candidate has positive coverage weight, the following universal equivalence holds:

\\[ \boxed{ G(\mathcal U_M)>0 \iff \exists a:\ G(W\_{a,\ell})>0 } \\]

for every legal width \\(1\le\ell\le n\\).

This is the exact window-selection covering theorem.

The project's quantitative work aims to establish positivity of a window certificate using arithmetic information about the candidate population, rather than selecting windows by a precomputed witness.

### 8.1 Physical integer-interval version

The R011 research uses integer-coordinate windows

\\[ [a,a+L),\qquad 2\le a\le M+1-L. \\]

For a retained source position \\(x\\), its exact start multiplicity is

\\[ \boxed{ w_L(x)= \max\left( 0,\ \min(x,M+1-L) - \max(2,x+1-L)+1 \right). } \\]

This version is useful when actual integer residues, interval clipping, and CRT start phases are central.

The ordered-candidate version is useful when a fixed window must contain an exact number of admissible odd source positions.

Both are universal finite interval theorems. The R011 handoff identifies the native `slidingStartCoverageMultiplicity_eq` route as the implementation bridge.

## 9. Matchings, overlap credit, and stronger window certificates

The R011 research also developed a more selective certificate using a disjoint matching of owner labels.

For a retained physical candidate \\(x\\), let

\\[ k(x)=\\#\\{i:x\in A_i\\} \\]

be the number of later proper owner labels that strike it.

Choose a matching \\(\mathcal M\\) of owner-label pairs. Each owner label is used in at most one matching pair.

Define

\\[ c\_{\mathcal M}(x) = \\#\\{(i,j)\in\mathcal M:x\in A_i\cap A_j\\}. \\]

The matched-overlap certificate on a window \\(W\\) is

\\[ \boxed{ B_W(\mathcal M) = |W| - \sum_i|A_i\cap W| + \sum\_{(i,j)\in\mathcal M} |A_i\cap A_j\cap W|. } \\]

The source-derived exact deficit identity is

\\[ \boxed{ G(W)-B_W(\mathcal M) = \sum\_{\substack{x\in W\\\k(x)\ge1}} \bigl(k(x)-1-c\_{\mathcal M}(x)\bigr). } \\]

For a valid matching,

\\[ 2c\_{\mathcal M}(x)\le k(x). \\]

For \\(k(x)\ge1\\), this gives

\\[ c\_{\mathcal M}(x)\le k(x)-1. \\]

Thus

\\[ \boxed{B_W(\mathcal M)\le G(W).} \\]

A positive matched certificate is therefore sufficient:

\\[ \boxed{ B_W(\mathcal M)\ge1 \implies G(W)\ge1. } \\]

The exact weighted sum for a fixed matching is

\\[ \boxed{ \sum_a B\_{W_a}(\mathcal M) = \sum_xw_L(x) \bigl(1-k(x)+c\_{\mathcal M}(x)\bigr). } \\]

If each window receives its own maximizing matching \\(\mathcal M_a^\ast\\), then

\\[ \boxed{ \sum_aB\_{W_a}(\mathcal M_a^\ast) \ge \sum_aB\_{W_a}(\mathcal M) } \\]

for every common fixed matching.

This connects window selection, graph matching, owner overlap, and finite weighted covering in one arithmetic framework.

The R011 records classify these identities as universal finite-set mathematics. They also retain a staged native Lean adapter development path for the specific residual-carrier matching interface.

# Part III. The two OMC–Physical MUR adapters

## 10. Adapter A — Prime-source OMC to physical MUR

The original Omega-Modular-Complement construction fixes one endpoint as prime and studies its complement.

For \\(E=2M\\), define the strict lower prime-source set

\\[ \boxed{ P_E^{<} = \\{s:3\le s\<M,\ \operatorname{Prime}(s)\\}. } \\]

Its complement map is

\\[ \boxed{c_E(s)=E-s.} \\]

Now define the corresponding physical radius

\\[ \boxed{\Psi_E(s)=M-s.} \\]

Then

\\[ M-\Psi_E(s)=s \\]

and

\\[ M+\Psi_E(s)=E-s. \\]

Therefore

\\[ \boxed{ (s,E-s) = (M-\Psi_E(s),M+\Psi_E(s)). } \\]

This is an exact injective coordinate transformation onto the physical rows whose lower endpoint is prime.

### 10.1 Complement owner transport

The original OMC proper-owner condition is

\\[ q\mid(E-s),\qquad q\<E-s. \\]

Under the physical mapping,

\\[ \boxed{ q\mid(E-s) \iff q\mid(M+\Psi_E(s)). } \\]

Thus the OMC composite-complement owner is exactly the corresponding physical upper-endpoint owner.

If the complement is composite, its first-owner label is

\\[ \boxed{ q=\operatorname{lpf}(E-s). } \\]

It obeys

\\[ q^2\le E-s. \\]

The first-owner information transfers to the physical radius together with the exact cofactor

\\[ \boxed{z=\frac{E-s}{q}.} \\]

This is a universal arithmetic correspondence.

### 10.2 Equality of source and physical witness counts

Let

\\[ K(E)=|P_E^{<}|, \\]

and let

\\[ U(E)= \\#\\{s\in P_E^{<}:E-s\text{ composite}\\}. \\]

Define the diagonal contribution

\\[ D(E)=\mathbf1\_{\\{\operatorname{Prime}(M)\\}}. \\]

The number of canonical unordered Goldbach representations satisfies

\\[ \boxed{ G(E)=D(E)+K(E)-U(E). } \\]

By the physical radius bijection,

\\[ \boxed{ G(E) = \\#\\{R\in\mathcal U_M: \operatorname{Prime}(M-R) \land \operatorname{Prime}(M+R)\\}. } \\]

Thus

\\[ \boxed{ D(E)+K(E)-U(E) = |\mathcal U_M|-|\mathcal B_M|. } \\]

This is the exact prime-source OMC / physical MUR count adapter.

Scope: Every even \\(E\ge6\\), with the diagonal included as a separate explicit term.

### 10.3 The distinction between carrier types

The project uses several mathematically different populations.

| Carrier                 | What is retained                                                           |
| ----------------------- | -------------------------------------------------------------------------- |
| Strict prime-source OMC | Lower endpoint already certified prime                                     |
| Full physical MUR       | All parity-valid lower/upper endpoint pairs                                |
| Raw paired CRT carrier  | Integer positions surviving selected modular residues                      |
| Proper screened carrier | Actual positions with prime-self corrections and proper-stage rules        |
| HPC carrier             | Indexed physical rows, endpoint policies, and clipped progression segments |

These populations can be related by exact inclusions, restrictions, maps, and counting identities.

This distinction matters when transferring a density or owner budget: its cardinality must remain attached to the population on which it was derived.

## 11. Adapter B — Full UnitModular to physical MUR

The October 17 K07-002 checkpoint examined three native source files:

`UnitModularMURAdapter.lean`, `UnitModularFiberSpaceIntegration.lean`, and `UnitModularV82OwnerOverlapBridge.lean`.

The report records 49 declarations across 658 source lines, comprising 36 theorem declarations and 13 definitions. Their source proof bodies were inspected, and their imported theorem interfaces were identified.

The central active stage identity is

\\[ \boxed{ \operatorname{modularOddStages}(M) = \operatorname{oddPrimeGenerators}(M). } \\]

The source constructs the modular stage inventory through the existing factorial first-owner generator mechanism.

At a prime stage \\(p\\), define the raw paired hit set

\\[ \boxed{ \mathcal R_p= \\{R\in\mathcal U_M: p\mid(M-R)\lor p\mid(M+R)\\}. } \\]

Define its proper-hit subset

\\[ \boxed{ H_p= \\{R\in\mathcal U_M: \operatorname{Proper}(M,p,R)\\}. } \\]

The before-stage survivor set is

\\[ \boxed{ B_p= \left\\{ R\in\mathcal U_M: \text{every earlier active stage leaves }R\text{ available} \right\\}. } \\]

Partition the proper hits into

\\[ \boxed{N_p=B_p\cap H_p} \\]

and

\\[ \boxed{O_p=H_p\setminus B_p.} \\]

The endpoint-correction set is

\\[ \boxed{C_p=\mathcal R_p\setminus H_p.} \\]

The exact local partition is

\\[ \boxed{ \mathcal R_p=N_p\ \dot\cup\ O_p\ \dot\cup\ C_p. } \\]

Therefore

\\[ \boxed{ |\mathcal R_p| = |N_p|+|O_p|+|C_p|. } \\]

The source proves equality of these modular sets with the corresponding existing physical MUR interfaces.

### 11.1 Exact native set equalities

| Native modular construction    | Physical MUR counterpart     |
| ------------------------------ | ---------------------------- |
| `modularBeforeOdd`             | `survivorsBeforeOdd`         |
| `modularRawHitsOdd`            | `stageRawHitsOdd`            |
| `modularStrictHitsOdd`         | `stageStrictHitsOdd`         |
| `modularNewHitsOdd`            | `stageNewHitsOdd`            |
| `modularPriorHitsOdd`          | `stagePriorHitsOdd`          |
| `modularEndpointCorrectionOdd` | `stageEndpointCorrectionOdd` |

The before-stage and raw-hit correspondences are stated for every modulus input.

The strict/new/prior/endpoint correspondences carry membership in the active stage inventory.

The new-hit cardinality theorem gives

\\[ \boxed{ |N_p| = \operatorname{physicalNewHitsOdd}(M,p). } \\]

The before-stage equality gives

\\[ \boxed{ |B_p| = \operatorname{physicalSBeforeOdd}(M,p). } \\]

These are source-inspected universally quantified Lean theorem statements.

## 12. The least-owner partition theorem

Let \\(\mathcal B_M\\) be the full blocked physical-radius population.

The native adapter proves

\\[ \boxed{ \mathcal B_M = \mathop{\dot\bigcup}\_{p\in\mathcal P_M}N_p, } \\]

where \\(\mathcal P_M\\) is the active prime-stage inventory.

The proof uses the least active proper-prime obstruction stage of each blocked radius.

Distinct first-owner stages are disjoint. Consequently,

\\[ \boxed{ |\mathcal B_M| = \sum\_{p\in\mathcal P_M}|N_p|. } \\]

The before-stage survivor recurrence is

\\[ \boxed{ |B\_{\operatorname{next}(p)}| = |B_p|-|N_p|. } \\]

This is the native physical counterpart of the OMC least-prime-factor ownership principle.

The theorem operates on complete physical radius rows, including both endpoints.

## 13. The four-part overlap ledger

The adapter further partitions prior proper hits into two canonical classes.

A same-endpoint prior hit arises when the current prime \\(p\\) divides an endpoint previously first-owned by a smaller prime.

A cross-endpoint prior hit arises when the current prime owns its canonical endpoint and an earlier prime owns the opposite endpoint.

The native source defines these through `canonicalObstructionEndpoint`, `oppositeObstructionEndpoint`, and `Nat.minFac`.

Write

\\[ O_p=O_p^{\mathrm{same}} \ \dot\cup\ O_p^{\mathrm{cross}}. \\]

Then

\\[ \boxed{ |\mathcal R_p| = |N_p| + |O_p^{\mathrm{same}}| + |O_p^{\mathrm{cross}}| + |C_p|. } \\]

Summing over all active stages,

\\[ \boxed{ T\_{\mathrm{raw}} = |\mathcal B_M| + T\_{\mathrm{same}} + T\_{\mathrm{cross}} + T\_{\mathrm{endpoint}}. } \\]

This is the exact raw-incidence conservation theorem.

It explicitly separates four arithmetic mechanisms: newly blocked radius, repeated strike on the same endpoint, cross-endpoint prior collision, and terminal-prime boundary correction.

### Connection to the Window Identity

Since

\\[ G(M)+|\mathcal B_M|=|\mathcal U_M|, \\]

we obtain

\\[ \boxed{ G(M)+T\_{\mathrm{raw}} = |\mathcal U_M| + T\_{\mathrm{same}} + T\_{\mathrm{cross}} + T\_{\mathrm{endpoint}}. } \\]

This is the full-target version of the window identity, with the separate modular endpoint correction retained.

It holds for all applicable physical targets.

# Part IV. HPC, zero-fiber, and physical row adapters

## 14. Adapter C — OMC to MUR-HPC indexed rows

The project also contains an HPC-oriented bridge, reviewed in the October 17 K07-001 checkpoint.

This is a third important perspective on the OMC–MUR integration.

It introduces an explicit row index \\(j\\), allowing physical candidate positions to be counted by modular progressions.

Let

\\[ n=\left\lfloor\frac{M-1}{2}\right\rfloor \\]

and

\\[ f=(M+1)\bmod2. \\]

The native radius enumeration is

\\[ \boxed{ R_j=f+2j,\qquad0\le j\<n. } \\]

Thus

\\[ L_j=M-f-2j, \\]

\\[ U_j=M+f+2j. \\]

The HPC row index \\(j\\), physical radius \\(R_j\\), and lower-source coordinate \\(L_j\\) are linked by exact arithmetic.

### 14.1 Row-order reflection

The increasing lower-source index \\(t\\), defined by

\\[ L=3+2t, \\]

is related to the native increasing-radius index \\(j\\) by

\\[ \boxed{t=n-1-j.} \\]

Consequently, a half-open row window

\\[ j\in[a,a+\ell) \\]

maps exactly to the reversed lower-source row window

\\[ \boxed{ t\in[n-a-\ell,n-a). } \\]

The interval reflection preserves cardinality, window inclusion, intersection sizes, and all pointwise arithmetic information attached to the same physical pair.

This is a universal coordinate theorem.

### 14.2 Exact row-residue obstruction formulas

Let \\(p\\) be an odd prime and define the inverse of 2 modulo \\(p\\) by

\\[ u_p=\frac{p+1}{2}, \qquad 2u_p\equiv1\pmod p. \\]

The lower endpoint satisfies \\(p\mid L_j\\) exactly when

\\[ 2j\equiv M-f\pmod p. \\]

Therefore,

\\[ \boxed{ j\equiv\lambda_p=(M-f)u_p\pmod p. } \\]

The upper endpoint satisfies \\(p\mid U_j\\) exactly when

\\[ 2j\equiv-(M+f)\pmod p. \\]

Therefore,

\\[ \boxed{ j\equiv\mu_p=-(M+f)u_p\pmod p. } \\]

These are the exact HPC row-ray formulas.

The two phase classes coincide precisely when

\\[ \boxed{p\mid2M.} \\]

For odd \\(p\\), this is equivalent to \\(p\mid M\\).

### 14.3 Exact clipped progression counts

For \\(p>0\\), define

\\[ Q(h;p,r)= \left\lfloor\frac hp\right\rfloor + \mathbf1\_{\\{r\<h\bmod p\\}} \\]

for \\(0\le r\<p\\) and \\(h\ge0\\).

Then the number of row indices in a half-open segment \\([a,b)\\) having residue \\(r\\) is

\\[ \boxed{ \\#\\{j\in[a,b):j\bmod p=r\\} = Q(b;p,r)-Q(a;p,r). } \\]

This is universal finite arithmetic.

When the two hit phases are distinct, their counts add. When they coincide, the single residue class is counted once.

The source also distinguishes raw, proper, and square-qualified physical hits:

\\[ \begin{aligned} \text{Raw:}\quad& j\equiv\lambda_p\text{ or }\mu_p\pmod p,\\\ \text{Proper:}\quad& p\mid L_j,\ p\<L_j\quad\text{or}\quad p\mid U_j,\ p\<U_j,\\\ \text{Square-qualified:}\quad& p\mid L_j,\ p^2\le L_j\quad\text{or}\quad p\mid U_j,\ p^2\le U_j. \end{aligned} \\]

For a first-owner prime of a composite endpoint, the square-qualified condition is automatic. For an arbitrary later proper divisor, the proper predicate retains its own endpoint inequality.

The K07-001 review distinguishes two implementation stages: the `MURHPCZeroFiberBridge` file provides existing aliases and supplied source theorem bodies, while `MURHPCOMCBridge` includes definitions and commented target interfaces for additional OMC/HPC connections.

Source: [K07-001 — Modular, OMC, MUR-HPC and Zero-Fiber Bridges](https://drive.google.com/file/d/1qvoA4e9bzCZat1RRFJLzIlToYmszQ72T/view?utm_source=chatgpt.com).

# Part V. Signed discrepancy and modular transport

## 15. The exact OMC–Physical MUR discrepancy bridge

The native physical telescope uses the incoming candidate count and new first-owner losses at each odd-prime stage.

Let

\\[ S_p(M)=|B_p|, \qquad N_p(M)=|N_p|. \\]

For odd prime \\(p\\), define the local paired residue-class count

\\[ \nu_p(2M)= \begin{cases} 1,&p\mid2M,\\\ 2,&p\nmid2M. \end{cases} \\]

The integer-scaled stage discrepancy is

\\[ \boxed{ \Delta_p(M) = pN_p(M)-\nu_p(2M)S_p(M). } \\]

The source-reviewed adapter proves equality between its modular incoming/new counts and the existing physical incoming/new counts.

Therefore the same stage discrepancy is obtained through either coordinate system.

At the cumulative level, the inspected Lean theorem states

\\[ \boxed{ D\_{\mathrm{modular}}(M) = D\_{\mathrm{physical}}(M). } \\]

The imported FiberSpace telescope yields

\\[ \boxed{ G(M) = A\_{\mathrm{physical}}(M) - D\_{\mathrm{modular}}(M), \qquad M\ge3, } \\]

using the real-valued signed quantities of the native interface.

Consequently,

\\[ \boxed{ G(M)>0 \iff D\_{\mathrm{modular}}(M) < A\_{\mathrm{physical}}(M). } \\]

This is a universally quantified conditional equivalence established in the inspected native source chain.

It connects the window-selection objective to the existing physical signed-discrepancy architecture.

## 16. Modular rules associated with both adapters

The following identities are universal and can be used to build additional window or owner interfaces.

| Rule                          | Exact identity or condition          | Application                         |
| ----------------------------- | ------------------------------------ | ----------------------------------- |
| Complement                    | \\(U=E-L\\)                          | OMC source ↔ MUR endpoint           |
| Radius                        | \\(R=M-L\\)                          | Physical placement                  |
| Lower strike                  | \\(R\equiv M\pmod p\\)               | First obstruction ray               |
| Upper strike                  | \\(R\equiv-M\pmod p\\)               | Reflected obstruction ray           |
| Ray collision                 | \\(p\mid E\\)                        | One versus two local strike classes |
| Prime-square activation       | \\(p^2\le N\\) for LPF owner \\(p\\) | First-owner boundary                |
| Proper hit                    | \\(p\mid N,\ p\<N\\)                 | Composite obstruction               |
| Source/cofactor               | \\(N=pz\\)                           | Quotient/owner transport            |
| Quotient reflection           | \\(N=pz=z p\\)                       | Reciprocal factor geometry          |
| CRT block                     | \\(\prod\_{p\mid W}(p-\nu_p(E))\\)   | Complete paired-safe residues       |
| Lower source Wave             | \\(L=jW+r\\)                         | Exact periodic placement            |
| Higher-prime source phase     | \\(j\equiv-rW^{-1}\pmod q\\)         | Flicker clock                       |
| Higher-prime complement phase | \\(j\equiv(E-r)W^{-1}\pmod q\\)      | Reflected Flicker                   |
| Defect                        | \\(d_p(N)=(-N)\bmod p\\)             | Distance to zero collision          |
| Prime-power depth             | \\(d\_{p^k}(N)=0\iff p^k\mid N\\)    | Native exponent profile             |
| Window translation            | Outgoing/incoming row exchange       | Exact sliding recurrence            |
| Window reflection             | \\(s\leftrightarrow R=M-s\\)         | Source/radius adapter               |

### 16.1 Defect-coordinate extension

The complementary-defect OMC from our preceding discussion adds

\\[ \boxed{d_p(N)=(-N)\bmod p.} \\]

At a physical pair,

\\[ \boxed{ d_p(M-R)=(R-M)\bmod p } \\]

and

\\[ \boxed{ d_p(M+R)=(-M-R)\bmod p. } \\]

The zero-defect states give the same lower and upper obstruction rays as the native QR construction.

This permits a future adapter to retain both the location of an obstruction and the forward modular distance to its next occurrence.

### 16.2 Arbitrary-anchor transport

For any integer anchor \\(A\\) and displacement \\(h\\),

\\[ \boxed{ d_p(A+h)=(d_p(A)-h)\bmod p. } \\]

For a factorial or primorial zero-aligned modulus,

\\[ p\mid A, \\]

so

\\[ \boxed{ d_p(A+h)=(-h)\bmod p. } \\]

These formulas can be used to translate an OMC window through a Lighthouse anchor while preserving exact modular phases.

### 16.3 Prime-power collision refinement

At modulus \\(p^k\\), the two raw Goldbach residue classes coincide exactly when

\\[ \boxed{p^k\mid E.} \\]

This gives a hierarchy of collision levels indexed by the native exponent \\(v_p(E)\\).

It is a natural additional input for PrimeEX, modular exponent-depth, species activation, and p-adic window analysis.

# Part VI. Topology and geometry

## 17. Windows as a finite path topology

Order the legal candidate rows:

\\[ s_0\<s_1<\cdots\<s\_{n-1}. \\]

Join consecutive rows to form a finite path graph.

A consecutive window is a connected subpath.

This gives a direct geometric interpretation of the window-selection theorem: the goal is to certify that a connected physical region contains a surviving arithmetic site.

The source-to-radius reflection

\\[ s\mapsto M-s \\]

reverses the path orientation and preserves adjacency.

Thus the source and radius window graphs are isomorphic.

### 17.1 Exact connected-component count

At a given prime cutoff, let \\(h_j\in\\{0,1\\}\\) indicate whether physical row \\(j\\) survives.

With \\(h\_{-1}=0\\), the number of connected survivor runs in the path is

\\[ \boxed{ \beta_0 = \sum\_{j=0}^{n-1} h_j(1-h\_{j-1}). } \\]

This is an exact universal finite-graph identity.

It measures how the surviving physical set is distributed into separate windows or runs, complementing the cardinality statistic

\\[ \sum_j h_j. \\]

Potential application: Study survivor fragmentation as prime owners activate, and relate the changing connected components to modular gap structure and Flicker.

## 18. The owner-incidence complex

The family of proper-hit sets

\\[ \\{H_p:p\in\mathcal P_M\\} \\]

defines a finite hypergraph on the physical radius carrier.

Each physical radius is incident to every prime stage that properly obstructs it.

The multiplicity

\\[ m_M(R) \\]

is its hypergraph incidence degree.

The first-owner decomposition chooses the least incident stage for every blocked vertex.

The overlap credit

\\[ P(S)= \sum\_{R\in S}\max(m_M(R)-1,0) \\]

is the total incidence excess beyond one owner per blocked vertex.

A nerve complex can be formed by declaring a collection of prime-stage labels to span a simplex when their proper-hit sets have a common physical radius.

The higher simplex counts are the higher-order intersection terms of inclusion–exclusion.

For a given radius with \\(k\\) owner labels,

\\[ \boxed{ k-1= \binom{k}{2} - \binom{k}{3} + \binom{k}{4} -\cdots+ (-1)^k\binom{k}{k}. } \\]

Therefore,

\\[ \boxed{ P(S)= \sum\_{j\ge2}(-1)^j \sum\_{R\in S}\binom{m_M(R)}j. } \\]

This gives a direct mathematical connection between the topological incidence complex and the exact OMC–MUR overlap ledger.

## 19. The CRT phase topology

For a finite prime family \\(P\\), the phase space is

\\[ \prod\_{p\in P}\mathbb Z/p\mathbb Z. \\]

CRT identifies this with the residue ring modulo

\\[ W=\prod\_{p\in P}p. \\]

A physical window selects actual integer representatives from these residue classes.

Its exact placement count combines complete periods and a terminal partial period.

The same construction extends to prime powers, compatible inverse systems, and the profinite integers

\\[ \widehat{\mathbb Z} = \varprojlim_m\mathbb Z/m\mathbb Z. \\]

This provides a natural topology for the full modular phase information.

The physical window then acts as a finite interval cut through that modular phase space.

Proposed application: Treat the candidate window as a physical fiber over a modular residue state, with owner, species, quotient, exponent, and defect data attached to each point.

# Part VII. Exact short-window bounds and research findings

## 20. The independent CRT physical-window floor

The October 24 R16A research derives a physically placed prefix count.

For a selected cutoff \\(z\\), define

\\[ W_z=\prod\_{\substack{p\le z\\\p\text{ prime}}}p \\]

and

\\[ A_z(E)=\prod\_{p\mid W_z}(p-\nu_p(E)). \\]

Let a physical integer interval have length \\(L\\). Its raw paired-safe residue count \\(V_z\\) satisfies

\\[ \boxed{ A_z(E)\left\lfloor\frac L{W_z}\right\rfloor \le |V_z| \le A_z(E)\left\lceil\frac L{W_z}\right\rceil. } \\]

The exact count can be written

\\[ \boxed{ |V_z| = A_z(E)\left\lfloor\frac L{W_z}\right\rfloor+e_z, \qquad0\le e_z\le A_z(E). } \\]

This is universal finite CRT arithmetic.

The terminal remainder \\(e_z\\) records the particular physical phase and placement.

## 21. Per-cell later-prime capacity

For a retained prefix residue \\(r\bmod W_z\\), write its actual physical positions as

\\[ x=r+tW_z. \\]

At a later prime \\(q>z\\), the two forbidden index phases are

\\[ \boxed{ t\equiv-rW_z^{-1}\pmod q } \\]

and

\\[ \boxed{ t\equiv(E-r)W_z^{-1}\pmod q. } \\]

There are \\(\nu_q(E)\\) distinct forbidden classes.

If the cell contains \\(N_r\\) consecutive quotient positions, its number of \\(q\\)-struck positions is bounded by

\\[ \boxed{ \nu_q(E)\left\lceil\frac{N_r}{q}\right\rceil. } \\]

For a selected later-prime collection \\(Q\\), the resulting union-bound reserve is

\\[ \boxed{ b_0(M,z) = \sum\_{r\text{ allowed}} \max\left( 0,\ N_r- \sum\_{q\in Q} \nu_q(E)\left\lceil\frac{N_r}{q}\right\rceil \right). } \\]

The derived arithmetic relation is

\\[ \boxed{b_0(M,z)\le H_n,} \\]

where \\(H_n\\) is the actual surviving population in the R16A high integer prefix carrier.

This supplies an independently calculated window lower bound from the CRT cell lengths and later-prime phases.

## 22. Exact second-moment overlap credit

For the same physical carrier, define

\\[ k(x)=\\#\\{\text{later prime stages striking }x\\}, \\]

\\[ T_1=\sum_xk(x) \\]

and

\\[ S_2=\sum_x\binom{k(x)}2. \\]

The exact repeated-hit excess is

\\[ R\_{\rm overlap} = \sum\_{k(x)\ge1}(k(x)-1). \\]

When the independent owner-depth cap \\(k(x)\le K\_\ast\\) holds, the project derives

\\[ \boxed{ R\_{\rm overlap} \ge \left\lceil\frac{2S_2}{K\_\ast}\right\rceil } \\]

for \\(K\_\ast>0\\).

It follows from

\\[ \binom{k}{2} \le \frac{K\_\ast}{2}(k-1). \\]

The R16A record then obtains a physical lower-bound expression

\\[ \boxed{ d_2(M,z) = L_n+|V_z|-T_1+ \left\lceil\frac{2S_2}{K\_\ast}\right\rceil \le D_n. } \\]

A strict independent comparison between this reserve and the corresponding capped demand supplies a sufficient certificate.

### R16A bounded verification

The source reports six fixed inherited \\((M,z)\\) fixtures. Independent calculations included:

- 152,319 one-prime clipped CRT root counts.
- 761,619 assertion checks.
- 36 owner-depth and second-moment comparisons.

For the displayed fixtures, the second-moment certificate exceeded the competing demand at \\(M=271\\), \\(z=5\\).

The other five fixtures identified the additional higher-order overlap credit required for the same quantitative test. The source also reports stronger positive finite margins from previously developed fifth-order CRT floors.

This is useful because it identifies where the Window-Selection Theorem can benefit from richer overlap information.

Source: [R16A — Physical Short-Window Prefix and Overlap-Credit Budget](https://docs.google.com/document/d/1ddjPv-c3iToxaklQHMZzxNIxnMMlPO73eKuCjs5NvZg/edit?utm_source=chatgpt.com).

# Part VIII. Verification status and research applications

## 23. What is mathematically established for arbitrarily large inputs?

| Theorem or identity                         | Universal domain                          | Evidence                         |
| ------------------------------------------- | ----------------------------------------- | -------------------------------- |
| Source/radius bijection                     | Every \\(M\ge3\\)                         | Elementary arithmetic            |
| Canonical physical candidate count          | Every \\(M\ge3\\)                         | Elementary arithmetic            |
| OMC prime-source/physical witness count     | Every even \\(E\ge6\\)                    | Elementary finite-set bijection  |
| \\(K+P=I+G\\)                               | Every legal finite physical window        | Sitewise integer proof           |
| Positive window certificate                 | Every window satisfying its bounds        | Conditional arithmetic theorem   |
| Sliding boundary exchange                   | Every admissible adjacent placement       | Finite-sum identity              |
| Window coverage weight                      | Every \\(1\le\ell\le n\\)                 | Interval counting                |
| Weighted window sum                         | Every finite ordered carrier              | Double counting                  |
| Matched-overlap deficit                     | Every valid finite owner-label matching   | Finite-set inequality            |
| CRT paired-safe class count                 | Every finite squarefree wheel             | Chinese Remainder Theorem        |
| Exact physical residue placement            | Every integer interval                    | Euclidean division               |
| Higher-prime quotient clock                 | Every \\(q\nmid W\\)                      | Modular inversion                |
| Paired proper-hit partition                 | Every active stage                        | Inspected native Lean source     |
| Disjoint first-owner union                  | Every physical target/stage inventory     | Inspected native Lean source     |
| Same/cross prior-owner partition            | Every active stage                        | Inspected native Lean source     |
| Modular/physical signed equality            | All \\(M\\) in source theorem domain      | Inspected native Lean source     |
| Goldbach positivity/discrepancy equivalence | \\(M\ge3\\)                               | Inspected native Lean source     |
| CRT short-window occupancy floor            | Every finite paired-wheel interval        | Universal arithmetic             |
| Second-moment overlap reserve               | Every finite carrier with valid depth cap | Universal conditional inequality |

The recorded native source theorem statements are universally quantified. The newer R011 matched-window adapter remains a separately staged integration interface, with exact finite arithmetic and independently checked test data.

## 24. Bounded research results

Original Step 6 targets

# 630

412 score-selected successes, 136 alternate-window successes, 82 five-window empty cases

R011 primary configurations

# 2,040

97,736 window-certificate checks

R011 independent windows

# 800

Independent reconstruction and comparison

R16A clipped CRT assertions

# 761,619

Six inherited test fixtures

The September Step 7 plan also specifies 410 enlarged panels, each containing 2,567 canonical candidates, with 2,417 possible placements of a 151-candidate window in a complete panel. These are exact finite design dimensions.

The October 29 R027 living theorem registry reports additional signed source/cofactor lower-bound refinements, including 216 primary even targets and 431 cutoffs. Those refinements belong to the later signed source/cofactor carrier and offer potential quantitative inputs to future window-selection adapters.

Source: [Living Goldbach Theorem Registry R027 — October 29](https://drive.google.com/file/d/1Kz_AooH3ir-r1D8E1YeqjQFrMYOa8Vtu/view?utm_source=chatgpt.com).

## 25. Additional applications

The combined theorem system supports several research directions.

Adaptive window algorithms: Sliding updates allow local incidence, owner, and witness statistics to be updated through incoming/outgoing rows. Exact CRT bounds can then rank windows before complete prime certification.

Native PrimeEX and species integration: Owner labels, factor exponents, prime powers, squares, cubes, and cofactor classifications can be retained on individual physical rows, supporting species-sensitive bounds.

Flicker/Lighthouse phase transport: Factorial and primorial anchors supply synchronized lower modulus phases. Higher-prime phase clocks determine how raw strikes move between WaveSets.

Hypergraph and topological obstruction analysis: First-owner stages give a canonical partition, while overlapping owner fibers define incidence complexes whose higher-order intersections encode overlap credit.

Interval and radius optimization: Window width, movement distance, and target growth can be measured independently. This supports midpoint, extremis, rational-anchor, and full sliding-window comparisons.

Higher-order Bonferroni and signed budgets: Exact pairwise, triple, fifth-order, and higher intersection information can refine local capacity certificates.

Formal Lean integration: The established module families give reusable native interfaces for physical candidate construction, owner partitions, modular residue arithmetic, window coverage, and signed-discrepancy transport.

## 26. The resulting theorem-development path

The full connection can be summarized as

\\[ \boxed{ \text{OMC modular signatures and owners} \longrightarrow \text{physical MUR rows} \longrightarrow \text{exact window incidence} \longrightarrow \text{independent positive capacity bound} \longrightarrow \text{Goldbach witness}. } \\]

The key exact identities are

\\[ \boxed{ G(S)=K(S)-I(S)+P(S) } \\]

and

\\[ \boxed{ G(M)= A\_{\rm physical}(M)-D\_{\rm modular}(M). } \\]

The first is the local window counting identity. The second is the global physical signed-discrepancy identity transported through the native modular adapter.

A quantitatively sufficient all-target window-selection statement is

\\[ \boxed{ \forall M\ge M_0,\ \exists S\in\mathcal A_M: K(S)-U(M,S)+L(M,S)\ge1. } \\]

An alternative uses weighted matching or signed overlap certificates:

\\[ \boxed{ \forall M\ge M_0,\ \sum\_{S\in\mathcal A_M}B(S)\ge1, \qquad B(S)\le G(S). } \\]

Both are precise mathematical routes into the existing native proof architecture.

The research foundation already includes exact physical coordinates, complete source/radius reflection, CRT phases, clipped interval counts, unique first ownership, same/cross overlap classification, endpoint corrections, sliding-window weights, and signed discrepancy equivalence.

The remaining quantitative development is focused on proving a positive window margin uniformly from these arithmetic structures, with finite base cases handled by explicit certification.

### Primary project records

[5UP Director Assignments — Window-Selection Mathematical Contract](https://drive.google.com/file/d/10Ko1sWyKOQTVNAD-HoYWS2reyukTLjzt/view?utm_source=chatgpt.com)[K07-002 — UnitModular/Physical MUR Integration and Overlap](https://drive.google.com/file/d/1W_ivLQg1goMro_-mYOvGxOe7Yzzhznae/view?utm_source=chatgpt.com)[K07-001 — OMC, MUR-HPC and Zero-Fiber Bridges](https://drive.google.com/file/d/1qvoA4e9bzCZat1RRFJLzIlToYmszQ72T/view?utm_source=chatgpt.com)[R011 Lean Handoff — Native Window Weights and Matched Credit](https://drive.google.com/file/d/1xeAizLprT-m6OOc1CHhwm1YZOCvOMEV1/view?utm_source=chatgpt.com)[B32 — Native Sliding Windows, Coverage and CRT](https://drive.google.com/file/d/1Rt0-GgVtVKmFJcbLxQTAAarBo0K-C7cI/view?utm_source=chatgpt.com)[B34 — Native Signed Windows and Owner-Overlap Budgets](https://drive.google.com/file/d/1OWOzJOprmuVwU0wDiVkzzr8cuvgiemOj/view?utm_source=chatgpt.com)
