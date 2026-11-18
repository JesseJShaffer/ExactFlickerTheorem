\# 5UP / 5iBER Exact Arithmetic Species — Lean Development Path

\*\*Date:\*\* 2026-10-07    
\*\*Project:\*\* 5UP / MUR / FiberSpace    
\*\*Active kernel:\*\* \`FiberSpace-Oct6\_Combined\_v2\` / current combined build    
\*\*Branch:\*\* Exact Species / Geometric Procession / MUR fixed-perimeter shell    
\*\*Status:\*\* ACTIVE — implementation path

\#\# 1\. Objective

The new branch changes the Goldbach proof-facing object from an exclusion budget to an exact partition of the complete physical MUR candidate space.

For an even target

\$E=2M,\$

and physical midpoint radius \$R\$, define

\$L\_R=M-R,\\qquad U\_R=M+R.\$

The physical radius domain is the existing \`FiveUP.midpointParitySpace M\`. The kernel already provides its exact parity/range characterization and cardinality.

Instead of repeatedly removing obstruction classes and bounding the remainder, every physical radius is assigned one exact endpoint-species pair:

\$R\\mapsto (\\sigma(L\_R),\\sigma(U\_R)).\$

The target theorem is an exact disjoint partition

\$\\mathcal R\_M=\\bigsqcup\_{a,b}\\mathcal R\_{a,b}(M).\$

Goldbach is the distinguished cell

\$\\mathcal R\_{P,P}(M)\\ne\\varnothing.\$

A countercase is therefore not merely “all candidates are struck”; it is

\$\\mathcal R\_{P,P}(M)=\\varnothing,\$

which forces every physical radius into the remaining exact arithmetic-species cells.

\#\# 2\. Native arithmetic rule

Prefer 5UP / 5iBER-native arithmetic wherever the current kernel already contains the required structure. Mathlib factorization may be used as an independent bridge or verification theorem when useful, but should not define the project’s canonical species semantics if the state can be reconstructed natively.

Existing kernel ingredients to reuse include:

\- \`FiveUP.midpointParitySpace\`, \`mem\_midpointParitySpace\_iff\`, and \`card\_midpointParitySpace\`;  
\- \`FiveUP.FactorialFirstOwner.IsFirstOwner\` and existing first-owner/LPF infrastructure;  
\- \`FiveUP.UnitModular.firstOwned\_cofactor\_gap\` and joint-owner/cofactor modules;  
\- \`TrackC\_FreshTailFirstOwner\`, \`TrackC\_FreshTailSemiprime\`, and \`TrackC\_CanonicalSemiprimeOwner\`;  
\- \`TrackC\_GPFFiberCount\`, \`TrackC\_GPFCosetBridge\`, and \`TrackC\_GPFSquareWindow\`;  
\- \`FiveUP.ZeroResidualPrefix\` and \`FiveUP.HasExactScaleDepth\`;  
\- \`FiveUP.zeroResidualPrefix\_iff\_pow\_dvd\` and \`FiveUP.hasExactScaleDepth\_iff\`;  
\- \`FiveUP.ScaleDepthRel\` / \`FiveUP.ScaleDivisibilityRel\` from the 5iBER scale bridge;  
\- \`FiveUP.quotientStep\`, \`quotientIter\`, and \`quotientResidual\`;  
\- \`FiveUP.OmegaMUR.OmegaHorizontalState\`, exact horizontal-state cardinality, parity-folded modulus, and \`omegaAffineIntersection\`.

The current combined build reports \`LPFOmegaMURHorizontal\` successfully built as part of the live kernel.

\#\# 3\. Corrected Geometric Procession

For \$n\\ge2\$, use the canonical Unit/Geometric Procession state

\$X=n,\\qquad Y=\\operatorname{LPF}(n),\\qquad Z=n/Y,\$

with corrected canonical perimeter

\$W=2(Y+Z).\$

Augment it with exact multiplicative state:

\$G(n)=(X,Y,Z,W,\\Omega,\\omega,\\lambda),\$

where \$\\lambda\$ is the exponent signature/partition.

The oriented Goldbach pair \$(L\_R,U\_R)\$ must be retained separately from the canonical LPF rectangle of the product \$L\_RU\_R\$. The canonical factor rectangle and the additive fixed-perimeter orientation are complementary views, not interchangeable definitions.

\#\# 4\. Native exponent depth

The existing native predicate

\`FiveUP.HasExactScaleDepth p n e\`

already represents exact prime-power divisibility. Via \`hasExactScaleDepth\_iff\`, for positive base \$p\$ it gives

\$p^e\\mid n\\quad\\land\\quad p^{e+1}\\nmid n.\$

This should be the primary exponent primitive.

Define a native prime support without relying on a global factorization object:

\$\\operatorname{PrimeSupport}\_{5UP}(n)=\\{p\\in\[2,n\]: p\\text{ prime and }p\\mid n\\}.\$

For each supported prime \$p\$, define its unique exponent by exact scale depth. Then define

\$\\omega\_{5UP}(n)=|\\operatorname{PrimeSupport}\_{5UP}(n)|,\$

\$\\Omega\_{5UP}(n)=\\sum\_{p\\in\\operatorname{PrimeSupport}\_{5UP}(n)} e\_p,\$

and the exponent signature

\$\\lambda\_{5UP}(n)=\\operatorname{sortDesc}(e\_p).\$

This is a finite, exact 5UP/5iBER construction. A later bridge may prove equality with Mathlib’s conventional arithmetic functions, but the definitions need not depend on them.

\#\# 5\. Complete species hierarchy

The exponent signature is authoritative. Named classes are projections of it.

| Species | Exponent signature | Exact condition |  
|---|---|---|  
| prime | \`(1)\` | \$\\Omega=\\omega=1\$ |  
| mixed semiprime | \`(1,1)\` | \$\\Omega=\\omega=2\$ |  
| prime square | \`(2)\` | \$\\Omega=2,\\omega=1\$ |  
| simple three-factor | \`(1,1,1)\` | \$\\Omega=\\omega=3\$ |  
| squarelike three-factor | \`(2,1)\` | \$\\Omega=3,\\omega=2\$ |  
| prime cube | \`(3)\` | \$\\Omega=3,\\omega=1\$ |  
| higher squarefree complex | \`(1,1,...,1)\` length \$k\\ge4\$ | \$\\Omega=\\omega=k\\ge4\$ |  
| higher repeated-prime complex | any other partition of \$k\\ge4\$ | \$\\Omega=k\>\\omega\$ |

The higher squarefree complex family is essential: numbers with four or more distinct prime factors and no square factor must not be merged with squarelike composites.

Thus for every \$k\\ge4\$ the \$\\Omega=k\$ layer splits exactly into:

\$\\text{squarefree higher composite}\\iff \\Omega=\\omega=k,\$

\$\\text{repeated-prime higher composite}\\iff \\Omega=k\>\\omega.\$

Within the repeated-prime branch, the full exponent partition distinguishes \$p^2qrs\$, \$p^2q^2\$, \$p^3qr\$, \$p^4\$, and all higher patterns.

\#\# 6\. Square and squarelike geometry from exponent depth

The exponent function is not merely descriptive. It supplies the squarelike component directly.

A repeated-prime component exists exactly when some supported prime has exact scale depth at least two:

\$\\exists p,e\\ge2,\\ \\operatorname{HasExactScaleDepth}(p,n,e).\$

Squarefree state is exactly the complementary condition that every supported prime has exact depth one.

Primary theorem targets:

\$\\Omega\_{5UP}(n)=\\omega\_{5UP}(n)\\iff n\\text{ is squarefree for }n\\ge2,\$

\$\\Omega\_{5UP}(n)\>\\omega\_{5UP}(n)\\iff n\\text{ has a repeated-prime component}.\$

These statements will connect the Geometric Procession to the Procession of Squares without manually labeling squarelike classes.

\#\# 7\. Fixed-perimeter MUR shell

For every physical radius

\$C\_R=L\_RU\_R=(M-R)(M+R)=M^2-R^2.\$

Exact identities:

\$L\_R+U\_R=2M=E,\$

\$L\_RU\_R=M^2-R^2.\$

The pair state is

\$\\Sigma\_M(R)=(\\sigma(L\_R),\\sigma(U\_R)).\$

The product depth may also be used as a grading:

\$\\Omega(C\_R)=\\Omega(L\_R)+\\Omega(U\_R),\$

but the endpoint pair species is the authoritative classifier because different endpoint configurations can share the same total \$\\Omega\$.

\#\# 8\. Exact species partition

Define \`ArithmeticSpecies\` generically from the native prime support and exponent signature rather than as a finite enumeration that ends at three factors.

Then define:

\`\`\`lean  
def radiusSpecies (M R : ℕ) : ArithmeticSpecies × ArithmeticSpecies := ...

def speciesCell (M : ℕ) (a b : ArithmeticSpecies) : Finset ℕ :=  
  (midpointParitySpace M).filter  
    (fun R \=\> radiusSpecies M R \= (a, b))  
\`\`\`

Primary theorem:

\$\\operatorname{midpointParitySpace}(M)=\\bigsqcup\_{a,b}\\operatorname{speciesCell}(M,a,b).\$

Required consequences:

\- every physical radius has a species pair;  
\- the pair is unique;  
\- distinct cells are disjoint;  
\- the union is exact;  
\- cell cardinalities sum exactly to the physical-domain cardinality.

Define the prime-prime cell \`PP(M)\` and prove

\$R\\in PP(M)\\iff \\operatorname{Prime}(M-R)\\land\\operatorname{Prime}(M+R).\$

\#\# 9\. Canonical owner / exponent / cofactor tree

Every composite endpoint should be refined canonically as

\$\\text{species}\\to\\text{LPF first owner}\\to\\text{exact exponent depth}\\to\\text{cofactor state}\\to\\text{GPF/remaining rail state}.\$

This produces a disjoint ownership tree rather than overlapping sieve sets.

For LPF owner \$q\$ and total multiplicative depth \$k\$, target the generalized activation theorem

\$\\operatorname{LPF}(n)=q\\land\\Omega\_{5UP}(n)=k\\Longrightarrow q^k\\le n.\$

This gives exact rail-depth fronts

\$q^2,q^3,q^4,\\ldots\$

and exponent partitions refine the geometry at each depth.

Examples:

\- \`(2)\` gives the square branch \$q^2\$;  
\- \`(2,1)\` gives a squarelike branch \$q^2r\$;  
\- \`(1,1,1)\` gives the three-distinct-prime branch \$qrs\$;  
\- \`(1,1,1,1)\` gives the four-distinct-prime squarefree complex branch \$qrst\$;  
\- \`(3)\` gives the pure cube branch \$q^3\$.

\#\# 10\. Cube cutoff as a projection, not the foundation

Define the universal species partition first. Then use the existing cube-cutoff results to prove that higher endpoint species cells vanish in the relevant Prefix-safe region.

The general hierarchy then collapses to endpoint depth \$\\Omega\\in\\{1,2\\}\$ and the paired state reduces to

\$PP,\\quad PS,\\quad SP,\\quad SS,\$

with the semiprime branch split into \`(1,1)\` and \`(2)\`.

This recovers the current three-shell/PP-PS-SS geometry as a theorem-level projection of the universal classifier.

\#\# 11\. Countercase reformulation

Assume

\$PP(M)=\\varnothing.\$

Exact partition then gives a true equality

\$|\\mathcal R\_M|=\\sum\_{(a,b)\\ne(P,P)}|\\mathcal R\_{a,b}(M)|.\$

Every right-hand cell is further constrained by LPF ownership, exponent depth, cofactor state, GPF rails, square/squarelike geometry, MUR reflection, fixed perimeter, modular residual phase, and 5iBER quotient/residual state.

The research question becomes:

\> Can the non-PP species simultaneously satisfy all of those exact constraints strongly enough to tile the complete physical shell?

This is designed to avoid introducing capacity slack merely through classification.

\#\# 12\. Lean implementation path

\#\#\# ES0 — API reconciliation

Identify and reuse the exact existing LPF/first-owner, cofactor, radius-domain, scale-depth, GPF, modular-signature, and Omega-MUR APIs. No duplicate arithmetic primitive is accepted.

\*\*Gate:\*\* no duplicate LPF, owner, exponent-depth, or physical-radius definition.

\#\#\# ES1 — \`GeometricProcessionNative.lean\`

Create the corrected canonical geometric record \$(X,Y,Z,W)\$ using the current owner/cofactor APIs.

Prove reconstruction \$X=YZ\$ and perimeter \$W=2(Y+Z)\$, plus prime/composite specializations.

\#\#\# ES2 — \`NativeExponentSignature.lean\`

Build finite native prime support and exact exponent depth from \`HasExactScaleDepth\`.

Define native \$\\omega\$, native \$\\Omega\$, and canonical exponent signature.

Priority theorems:

1\. exact exponent uniqueness;  
2\. supported-prime exponent positivity;  
3\. squarefree iff every supported exponent is one;  
4\. repeated-prime iff some exponent is at least two;  
5\. \$\\Omega=\\omega\$ iff squarefree;  
6\. \$\\Omega\>\\omega\$ iff repeated-prime;  
7\. reconstruction product from support/exponents;  
8\. optional bridge to conventional Mathlib factorization after native semantics are fixed.

\#\#\# ES3 — \`ArithmeticSpecies.lean\`

Define a generic \`ArithmeticSpecies\` from \`(omega, distinct, exponentSignature)\` with consistency proofs.

Named predicates include:

\- prime;  
\- mixed semiprime;  
\- prime square;  
\- three-factor squarefree;  
\- three-factor squarelike;  
\- prime power;  
\- higher squarefree complex (\`Ω \= ω ≥ 4\`);  
\- higher repeated-prime complex (\`Ω \> ω\`, \`Ω ≥ 4\`).

\*\*Gate:\*\* every \$n\\ge2\$ has exactly one species and species equality is decidable.

\#\#\# ES4 — \`GoldbachSpeciesPartition.lean\`

Reuse \`midpointParitySpace M\`. Define lower/upper endpoints, \`radiusSpecies\`, and exact species cells.

Prove endpoint sum/product identities, uniqueness, disjointness, exact union, and exact cardinality decomposition.

\*\*Gate:\*\* every physical MUR radius belongs to one and only one pair-species cell.

\#\#\# ES5 — \`GoldbachPrimeCell.lean\`

Define the \`PP\` cell and bridge it to the project’s existing Goldbach witness/survivor object.

\*\*Gate:\*\* no second Goldbach-witness definition remains if a canonical existing one is available.

\#\#\# ES6 — \`GoldbachSpeciesOwner.lean\`

Refine all composite endpoint cells by unique first owner using the existing owner infrastructure.

\#\#\# ES7 — \`GoldbachSpeciesExponentDepth.lean\`

Attach exact scale depth to each owner and prove generalized activation fronts \$q^k\\le n\$ together with branch-specific bounds.

\#\#\# ES8 — \`GoldbachSpeciesGPF.lean\`

Bridge the \$\\Omega=2\$ and higher cofactor layers to existing GPF rail/count/square-window modules.

\#\#\# ES9 — \`GoldbachSpeciesMURQR.lean\`

Overlay exact species cells on the reflected MUR quotient/residual field and reuse 5iBER modular-signature and Omega-MUR horizontal states.

\#\#\# ES10 — \`GoldbachSpeciesCubeProjection.lean\`

Recover the existing cube-cutoff and PP/PS/SP/SS decomposition from the universal species hierarchy.

\#\#\# ES11 — \`GoldbachSpeciesCountercase.lean\`

Assume \`PP \= ∅\` and derive exact complete occupation by non-PP species, refined by owner, exponent, GPF, and phase.

\#\#\# ES12 — compatibility / non-tiling theorem

Only after ES11 select the closing theorem. Candidate mechanisms include owner-depth incompatibility, GPF rail exhaustion, square/squarelike activation, reflected modular-phase incompatibility, fixed-perimeter pair constraints, signed owner-spectrum transfer, and exact 5iBER phase return/coalescence.

Target form:

\$PP=\\varnothing\\Longrightarrow\\text{required non-PP tiling violates an exact compatibility theorem}.\$

\#\# 13\. Immediate coding order

Start with:

1\. ES0 API reconciliation;  
2\. ES1 Geometric Procession native state;  
3\. ES2 native exponent signature;  
4\. ES3 arithmetic species;  
5\. ES4 exact Goldbach species partition.

Do not begin this branch with a new global capacity estimate.

The first major milestone is a machine-checked theorem that every physical MUR radius has one and only one endpoint-species pair.

\#\# 14\. First implementation package acceptance criteria

\- compile against the current combined kernel;  
\- no \`sorry\`;  
\- no \`native\_decide\`;  
\- no custom axiom;  
\- preserve existing accepted axiom profile only;  
\- reuse \`FactorialFirstOwner.IsFirstOwner\` and current owner/cofactor APIs;  
\- derive exponent multiplicity from native scale-depth arithmetic;  
\- include the higher squarefree complex family explicitly;  
\- distinguish all repeated-prime/squarelike patterns through exponent signatures;  
\- capture build and axiom smoke output;  
\- expose stable theorem names for ES3/ES4 consumers.

\#\# 15\. Research invariants

1\. Exactness before bounds.  
2\. Physical radius domain before relaxed residue envelopes.  
3\. Preserve oriented MUR endpoints even when product LPF geometry differs.  
4\. Prefer 5UP/5iBER-native arithmetic over surrogate global factorization.  
5\. Exponent depth is part of the canonical species state.  
6\. Square, squarelike, and higher squarefree complex classes are derived, not manually imposed.  
7\. Every refinement must be disjoint/exhaustive or explicitly labeled a projection.  
8\. Reuse current Track A/Track C modules rather than rename and reprove them.  
9\. Computational observations remain empirical until separately proved.  
10\. Goldbach is the nonemptiness of the exact \`PP\` cell.

\#\# 16\. Immediate research target

The first new theorem family should establish a native arithmetic signature satisfying:

\$n\\ge2\\Longrightarrow\\exists\!\\,\\sigma,\\ \\operatorname{NativeSpeciesOf}(n,\\sigma).\$

Then lift it pointwise to the physical shell:

\$R\\in\\operatorname{midpointParitySpace}(M)\\Longrightarrow\\exists\!\\,(a,b),\\ R\\in\\operatorname{speciesCell}(M,a,b).\$

This is the foundation for the exact-set Goldbach branch.