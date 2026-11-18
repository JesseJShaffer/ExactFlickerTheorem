# CatalanRefocus — Step 04: Goldbach interfaces, MUR projections, and preserved follow-up research

**Date:** 2026-10-19  
**Research mode:** Independent Catalan/Exact Species theory, with explicit optional Goldbach interfaces.  
**Statuses:** `UNIVERSAL_EXACT` for arithmetic identities and logical translations; `CONDITIONAL_THEOREM` for proposed transfer arguments with stated premises; `RESEARCH_DIRECTION` for Goldbach surjectivity, Track A/C, secant–parabola, and gap questions; `DEFERRED` for optional Catalan controls.  
**Related:** [Ownership](01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md) · [Species](02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md) · [Catalan testing](03_Catalan_Connection_Research_and_Test_History_2026-10-19.md) · [Registry](05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md).

## 1. Director's original prompts and subsequent scope decisions

> **Part 1, initial independent-branch directive:** “This way we can look at the research in a bubble or incorporate it at a later time. There is definatly Goldbach proof related discovery, but there may be other usefull connections that we should explore.”
>
> **Part 2, exponent spacing:** “... we can force the different exponents into differently spaced windows along the numberline. I believe it was even one of Catalans conjectures proven ...”
>
> **Part 2, application-specific window distinction:** “I guess the window step was only for the goldbach relationship thinking about it. As we are using sets having infinite sequences is still valid as long as the operation maintains the well ordered state.”
>
> **Part 2, Track A:** “For a 'TrackA' the valid window is simply reducible to the MUR window. And the invalid window would be outside of that And we can also use the SEcant-parabola as a boolean.”
>
> **Part 2, Track C:** “For TrackC its irrelevant to have the window other then to create the gaps necessary. In that case we are looking for the necessary conditions for the Goldbach-False even. So the spacing would be relevant to the gaps left behind that allow the proper prime states.”
>
> **Part 2, set structure:** “Going to infinity is acceptable because its a generated set, so the set just has to be consistent, well ordered, and follow the basic rules of set/group theory so we can make the necessary relationships to the other sets.”
>
> **Part 2, semiprime-witness mapping:** “One possible proof path is two sets. One that contains the semiprime witness's and the other is all even numbers. Of coarse semiprime witnesses can be solutions for the same even so the surjective relationship is the key. -- That is where spacing comes it because is forces values of the specific semiprimes. -- But lets not get to distracted with Goldbach -- Follow your recommendation.”

The Director selected **infinite, canonical Exact Species arithmetic as the primary Catalan investigation**. Goldbach windows, MUR projections, secant–parabola predicates, semiprime witnesses and countercase gaps are retained as optional downstream applications to the completed species/ownership universe.

## 2. The infinite Exact Species algebra: general-purpose interface

Every positive integer admits unique prime-source valuations `v_p(n)`. The multiplication law `v_p(ab)=v_p(a)+v_p(b)` and the identity `1` make `N_{>0}` a commutative monoid. Every nonempty subset of positive integers has a least element in its natural ordering. Canonical P/SQ/C classes are subsets of this well-ordered universe and may be infinite.

The species arithmetic therefore exists independently of a numerical interval, a Goldbach target, a MUR window or a chosen maximum exponent. A fixed GPF stage has finitely many eligible prime sources and unlimited exponent depth; a fixed LPF stage admits unbounded larger cofactors. Within a finite physical interval, the exact prime-power ray calculation supplies a local terminal exponent and source-specific upper bounds.

For signed Catalan analysis, the further analytic property `Σ_{n≥1}n^{-σ}<∞` for `σ>1` justifies regrouping the weighted series by species and joint owner shells. For pure set constructions, membership follows the canonical integer factorization independently of any weighting function.

## 3. The exact semiprime witness-set projection

### 3.1 Two arithmetic sets and the sum map

The Director proposed relating a semiprime witness set to the set of even target integers by a surjective map. A precise candidate is

\[
\mathcal S_{\rm even}=\{4\}\cup\{pq:p,q\ge3\text{ odd primes}\},\qquad
\mathcal E=\{E\in\mathbb N:E\ge4,\ E\equiv0\pmod2\}.
\]

Since semiprime factorization into two primes is unique up to swapping, the function

\[
\boxed{\Sigma:\mathcal S_{\rm even}\longrightarrow\mathcal E,
\quad\Sigma(pq)=p+q,\quad\Sigma(4)=4}
\]

is well-defined. A single even target may have multiple distinct semiprime preimages; this is exactly the many-witness feature noted in the Director's prompt. For example, `E=10` has prime pairs `(3,7)` and `(5,5)`, corresponding to semiprime witnesses `21` and `25`.

**Universal logical equivalence (`UNIVERSAL_EQUIVALENCE`):**

\[
\boxed{\Sigma(\mathcal S_{\rm even})=\mathcal E
\quad\Longleftrightarrow\quad
\forall E\in\mathcal E,\ \exists\text{ primes }p,q\text{ with }p+q=E.}
\]

**Proof:** every source semiprime has two prime factors whose sum equals its image; conversely, for each valid pair `(p,q)` the product `pq` belongs to the source set and maps to `E`, with `(2,2)` represented by `4`. Thus universal surjectivity is the exact Goldbach research target for this mapping. The next proof-design question is how species-based restrictions, owner assignments, and gap/spacing relations constrain the image and preimage fibers of `Σ`.

### 3.2 Semiprime GPF square horizon applied to the witness domain

At each prime `p_n`, the GPF-owned semiprime products form `p_n p_i` for `i≤n`, exactly `n` products ending at `p_n²`. The next mixed-prime product `p_np_{n+1}` belongs to GPF `p_{n+1}` and LPF `p_n`. This produces a source-based ordering of possible semiprime *witness integers*, while `Σ(pq)=p+q` projects each product to an even target. An exact map of a GPF semiprime stage is therefore

\[
\boxed{\Sigma(\mathcal{PP}(p_n))=\{p_n+p_i:1\le i\le n\}}
\]

restricted to pairs with both factors odd, together with `4` at the even base. This provides a stage-by-stage finite set of target contributions. Repeated target images across different GPF stages correspond to multiple Goldbach representations of the same even integer.

### 3.3 Distinct roles of multiplication and addition

GPF/LPF ownership and Exact Species classify the **product** `pq`; Goldbach targets arise from the **sum** `p+q`. The surjection requires an explicit transport from the multiplicative owner/species structure to the additive even-target fibers. The semiprime image formula above supplies an exact basic transport for every finite GPF semiprime shell. Higher-species classification can be retained as a supplementary sieve, gap, or obstruction coordinate when the Goldbach projection is activated.

## 4. Track A: MUR admissible windows and geometric predicates

For an even `E=2M≥6`, use the odd-endpoint midpoint-offset window

\[
\boxed{\mathcal W_E=\{t\in\mathbb Z_{\ge0}:M-t\ge3,\quad M-t\text{ odd}\}.}
\]

The paired endpoints are `a=M−t` and `b=M+t`; the exact witness condition is

\[
\boxed{\exists t\in\mathcal W_E:\operatorname{Prime}(M-t)\land
\operatorname{Prime}(M+t).}
\]

Every odd-prime Goldbach pair for `E≥6` has a unique nonnegative orientation `t=(b−a)/2` after ordering `a≤b`; conversely every valid midpoint offset yields a prime pair. The even base `E=4` has the separate witness `2+2`.

This is a universal **MUR-window equivalence** for the stated domain. The Director proposed using the secant–parabola construction as an additional Boolean predicate. Preserve it as a named function on the MUR candidate set, provisionally written `SecantParabola(E,t)`; its geometry and truth-condition correspondence are to be taken from the project's native Track A/Abelian-surface discussion before selecting any filtering rule.

**Follow-up research fields:** derive the native predicate directly from its geometric definitions; classify whether it acts as a necessary condition, equivalent condition, or an informative auxiliary coordinate; compare it against the MUR admissibility and Exact Species owner projections on the same `E`-indexed candidate set.

## 5. Track C: countercase, composite strikes, and gaps

For `E=2M≥6`, the strong Goldbach countercase is precisely

\[
\boxed{\forall t\in\mathcal W_E:
\neg\operatorname{Prime}(M-t)\ \lor\ \neg\operatorname{Prime}(M+t).}
\]

The composite-strike perspective asks how the LPF-owned composite populations on the left and right endpoints can cover all candidate offsets. This is a target-dependent coverage condition defined on the same MUR window. Its complementary target is a surviving simultaneous prime-prime offset.

**Connection to the Exact Species branch:** every composite endpoint has one canonical P/SQ/C exponent structure, an LPF physical first-owner prime, and a GPF combinatorial owner. Its prime-square and higher-power source conditions can be located on the number line by exact divisibility rays. The original B02–B04 signed orbit analysis supplies examples of the difference between cofactor placement, source multiplicity, and actual first-owner exclusion; Track C can select its own target-dependent paired-endpoint population.

The project also retains the Perfect Anti-Shield countercase, semiprime-owner/second-strike ledgers, CRT/wheel coverage, and residual-slack development as complementary Track C mechanisms. A research projection can map these already-defined composite-strike classes to the canonical Exact Species coordinates and then compare their paired-endpoint gaps.

**Follow-up research fields:** (i) exact conditional paired owner count in a selected MUR domain; (ii) overlap and prior-owner removal; (iii) prime-power second-strike placement and species-aware gaps; (iv) secant–parabola Boolean crosswalk; (v) universal or domain-restricted coverage certificates in the project's existing tracks.

## 6. Intrinsic exponent spacing, perfect-power adjacency, and numerical horizons

For a fixed prime `p` and consecutive pure powers,

\[
\boxed{p^{e+1}-p^e=p^e(p-1)}
\quad(e\ge1),
\]

so each successive exponent layer has an exact increasing spacing scale. Mixed products such as `p²q`, `p²q²`, `p³q` occupy additional positions between pure powers, with ownership determined by their complete factorization. The D6 alternate-history source onset `rp⁴g` introduces a further **source-dependent first-placement threshold** within a joint owner shell.

The Director referred to Catalan's conjecture in connection with power spacing. The classical perfect-power adjacency result (Mihăilescu's theorem) states that the only consecutive positive perfect powers greater than 1 are `2³=8` and `3²=9`, a cube and a square. Its generality makes it a possible ancillary spacing comparator for the project's higher-power species layers. The research relationship to Catalan's *constant* is studied through explicit species and weight identities rather than shared terminology.

The director-approved window decision is: **intrinsic exponent spacing belongs to the infinite species arithmetic; numerical windows become optional projections for specific Goldbach targets or bounded tests.** This permits symbolic treatment of infinite sets and targeted selection of finite MUR domains when a coverage question is posed.

## 7. Suggested optional transport specifications, derived from the transcript

The following are **research design fields**; they provide a consistent notation for future experiments or symbolic theorems.

| Interface | Input | Output / exact comparison |
|---|---|---|
| `Species(n)` | positive integer and valuation map | unique canonical P/SQ/C exponent vector; indexed source relation |
| `Owners(n)` | `n>1` | `(LPF(n), GPF(n))` |
| `SemiprimeShell(g)` | prime `g=p_n` | `n` GPF-owned semiprimes ending at `g²` |
| `Sigma(pq)` | semiprime Goldbach witness | even sum `p+q` |
| `MUR(E)` | even `E≥6` | finite midpoint-offset candidate set `W_E` |
| `PairedComposite(E,t)` | selected MUR offset | endpoint strike/source/collision signature |
| `SecantParabola(E,t)` | Track A geometric definition | Boolean geometric coordinate |
| `GoldbachWitness(E)` | even `E≥4` | nonempty preimage fiber under `Σ`, with MUR witness equivalence for `E≥6` |

An optional paired-prime set map may also record `GoldbachSet(E)={ (p,q):p≤q primes, p+q=E }` and compare its cardinality with the associated semiprime preimage fiber. Unique semiprime factorization supplies a bijection between these two sets at each `E` when `E≥4`, including `4=2+2`.

## 8. Unpursued questions retained for the broader project

1. **Surjectivity path:** connect source-ordered semiprime GPF shells, their even-sum images, and owner-sensitive spacing to a statement covering the entire even target set. Status: `OPEN_TARGET`.
2. **Cross-track MUR/species equivalence:** define source-preserving maps to the MUR window and paired-strike countercase, with exact domain conditions. Status: `RESEARCH_DIRECTION`.
3. **Track A secant–parabola boolean:** recover native formula from the project's geometry, then determine its role in a target-bound witness set. Status: `DEFINITION_RECONCILIATION`.
4. **Track C residual gap capacity:** investigate whether species-specific square/cube power rays sharpen paired-strike coverage or surviving witness bounds. Status: `RESEARCH_DIRECTION`.
5. **Square horizon versus higher-species placement:** compute sharper fixed-pattern maxima and D6 first-onset thresholds for mixed source configurations. Mathematical bounds are `UNIVERSAL_EXACT`; target-gap consequences are `RESEARCH_DIRECTION`.
6. **Signed-to-unsigned bridge:** compare Catalan's `χ₄(n)/n²` on the exact same populations as unsigned physical strike indicators, retaining character and multiplicity as independent variables. Status: `RESEARCH_DIRECTION`.
7. **Optional β-function controls:** denominator powers, even odd-part character, and prime-only populations are retained as `DEFERRED`, for comparison after the current D6 source-incidence study.
8. **Data and formalization:** optional Lean implementation and integration with Track A/B/C/BC/F to be initiated by a separate explicit project decision; canonical arithmetic and already accepted datasets remain the definitions and regression source.

## 9. Status guide and source hierarchy

`UNIVERSAL_EXACT` = identity true for all arguments in its stated domain; `UNIVERSAL_EQUIVALENCE` = exact logical equivalence over the full target domain; `CONDITIONAL_THEOREM` = conclusion derived from explicitly identified premises; `EXACT_FINITE_COUNT` = finite numerical population and rational result with accepted run evidence; `OPEN_TARGET` and `RESEARCH_DIRECTION` = named research continuations; `DEFERRED` = approved future side test.

**Direct sources:** Part 1's creation directive and initial PIE/species bridge; Part 2's window revision, Track A/C framing, semiprime-surjectivity prompt, source-index and canonicalization decisions; `CatalanRefocus/notes/18_B05_INFINITE_EXACT_SPECIES_DUAL_COUNT_DESIGN_2026-10-19.md`; `CatalanRefocus/notes/29_B05_D5_CANONICAL_ORDERING_AND_TWO_HORIZONS_2026-10-19.md`; `CatalanRefocus/notes/32_B05_D6_RESEARCH_CONTINUATION_OBJECTIVE_2026-10-19.md`. Related prior work exists in the separately uploaded `CatalanResearch` T-series and the broader `5UP-MUR-Space` project kernel.
