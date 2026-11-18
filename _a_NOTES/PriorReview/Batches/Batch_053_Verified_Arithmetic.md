# 5UP-MUR-Space — Batch 053 Verified Arithmetic Ledger

**Batch:** 053 of 057  
**Manifest group:** `Historical/` — 7 items, 167,577 source bytes  
**Evidence window:** historical research reviews, architecture checkpoints, and execution logs dated September 15–21, 2026  
**Scope convention:** Universal identities hold for every value satisfying their displayed hypotheses. Conditional theorems state complete assumptions. Formal and finite evidence preserve the exact historical source/run scope.

## Manifest source register

| ID | Source | Bytes | Google Drive |
|---|---|---:|---|
| S01 | `5UP_Late_Prime_Discussion_Analysis.json` | 12,192 | [Source](https://drive.google.com/file/d/1ngmiprb2YJ-uKxk03jj5WH4j41QJsnLq/view) |
| S02 | `5UP_Late_Prime_Discussion_Analysis.md` | 16,879 | [Source](https://drive.google.com/file/d/19xE33580VVfwAi2FiALnqbrg8QDeZAgU/view) |
| S03 | `5UP_Have_A_Talk_Conversation_Log.md` | 1,156 | [Source](https://drive.google.com/file/d/1T0hH3ubM4Q4S3FC87rXmmb03wZxXUSmt/view) |
| S04 | `5UP_5iBER_Research_Architecture_v3_Coset_OMC_2026-09-21(1).md` | 22,845 | [Source](https://drive.google.com/file/d/1dmjyt3so6C5jVoi2TILQ6zqiT3Jb8HvC/view) |
| S05 | `5UP_5iBER_Research_Architecture_v3_Coset_OMC_2026-09-21.md` | 39,762 | [Source](https://drive.google.com/file/d/1RXdXdZdPR06arvOhIMx1JzdLWBYFufgZ/view) |
| S06 | `5UP_5iBER_Architecture_and_Research_Checkpoint_2026-09-21_v2.md` | 41,146 | [Source](https://drive.google.com/file/d/1VK5jtbQBCd2it4c8Tx2bHC2UhshUQ6gT/view) |
| S07 | `5UP_5iBER_Architecture_and_Research_Checkpoint_2026-09-21.md` | 33,597 | [Source](https://drive.google.com/file/d/1TSNT-p3Aa_6x5y-pQuK-foH4lK8DtalY/view) |

**Source relationship:** S01 is the structured JSON companion to S02; S04 and S05 are successive-length versions of the v3 Coset/OMC architecture; S06 refines S07 with typed relation and dataset-identity detail. The records consolidate shared mathematics while preserving cited provenance. S03 contains the historical dataset-verification excerpt.

## Classification totals

| Classification | Count |
|---|---:|
| Exact mathematical definition | 54 |
| Universal exact arithmetic identity | 8 |
| Universal exact conditional theorem | 48 |
| Source-reported formal validation | 3 |
| Source-reported finite validation | 5 |
| **Total** | **118** |

## Verified mathematical records

#### PR-053-001 — Unit Procession canonical prime-factor coordinates

**Classification:** Exact mathematical definition
**Statement:** $X(n)=n$, $Y(n)=\operatorname{minFac}(n)$, $Z(n)=n/\operatorname{minFac}(n)$.
**Hypotheses / scope:** Integer $n\ge2$.
**Arithmetic derivation / reported evidence:** Euclidean quotient by the least prime factor defines the canonical cofactor coordinate.
**Method / project relationship:** 5UP Unit and Inverse Processions; prime plane.
**Source:** S02 §1.1; S01 foundational_components

#### PR-053-002 — Cofactor-one primality criterion

**Classification:** Universal exact conditional theorem
**Statement:** $n/\operatorname{minFac}(n)=1\iff n\text{ prime}$.
**Hypotheses / scope:** Every integer $n\ge2$.
**Arithmetic derivation / reported evidence:** For a prime, the least prime divisor equals the integer; for a composite, it is a proper divisor.
**Method / project relationship:** Unit prime plane; source-reported Lean prime criterion.
**Source:** S02 §1.1; S01 foundational_components

#### PR-053-003 — Inverse orientation

**Classification:** Exact mathematical definition
**Statement:** $Z_{\mathrm{inv}}(n)=\operatorname{minFac}(n)$ and $Y_{\mathrm{inv}}(n)=n/\operatorname{minFac}(n)$.
**Hypotheses / scope:** $n\ge2$.
**Arithmetic derivation / reported evidence:** This reverses the displayed cofactor and least-factor axis roles.
**Method / project relationship:** Inverse Procession and quotient genealogy.
**Source:** S02 §1.2; S01 foundational_components

#### PR-053-004 — Roughness of the LPF cofactor

**Classification:** Universal exact conditional theorem
**Statement:** If $n=p y$ with $p=\operatorname{LPF}(n)$ and $y\ge2$, every prime factor of $y$ is at least $p$, hence $\operatorname{minFac}(y)\ge p$.
**Hypotheses / scope:** Composite integer $n\ge4$.
**Arithmetic derivation / reported evidence:** A smaller prime dividing the cofactor would divide $n$ and contradict minimality of $p$.
**Method / project relationship:** Canonical first-owner factor geometry.
**Source:** S02 §1.2; S01 foundational_components

#### PR-053-005 — One-sided LPF ownership fiber

**Classification:** Exact mathematical definition
**Statement:** $L_p(I)=\{x\in I:x\text{ composite},\ \operatorname{LPF}(x)=p\}$.
**Hypotheses / scope:** Finite integer universe $I$, prime owner $p$.
**Arithmetic derivation / reported evidence:** Owner selection is the smallest prime dividing each composite.
**Method / project relationship:** OMC first ownership and composite partition.
**Source:** S02 §12–13

#### PR-053-006 — Disjoint least-prime-factor partition

**Classification:** Universal exact conditional theorem
**Statement:** $\{x\in I:x\text{ composite}\}=\bigsqcup_p L_p(I)$.
**Hypotheses / scope:** Any finite set $I$ of integers at least $2$.
**Arithmetic derivation / reported evidence:** Every composite has one least prime divisor; distinct owner labels yield disjoint fibers.
**Method / project relationship:** First-owner ledger; canonical disjoint accounting.
**Source:** S02 §12–13

#### PR-053-007 — Proper-prime obstruction

**Classification:** Exact mathematical definition
**Statement:** $\operatorname{EndpointObstructs}(p,x)\iff p\text{ prime}\wedge p\mid x\wedge p<x$.
**Hypotheses / scope:** Natural endpoint $x\ge2$, prime $p$.
**Arithmetic derivation / reported evidence:** The strict inequality separates composite witnesses from a prime equal to the endpoint.
**Method / project relationship:** Physical proper-hit convention in FiberSpace and paired obstruction.
**Source:** S02 §18; S06 §6.2

#### PR-053-008 — Raw paired-divisibility test

**Classification:** Exact mathematical definition
**Statement:** $\Omega_p(E)=\{0,E\bmod p\}\subseteq\mathbb Z/p\mathbb Z$.
**Hypotheses / scope:** Even $E$, prime modulus $p$.
**Arithmetic derivation / reported evidence:** For endpoints $x,E-x$, divisibility holds on $x\equiv0$ or $x\equiv E$ modulo $p$.
**Method / project relationship:** CRT raw incidence and MUR paired rays.
**Source:** S02 §6, §18; S05 §9

#### PR-053-009 — Midpoint paired endpoints

**Classification:** Exact mathematical definition
**Statement:** $E=2M$, $L(M,R)=M-R$, $U(M,R)=M+R$; therefore $L+U=2M$.
**Hypotheses / scope:** Integer midpoint $M$, integer offset $R$ giving admissible endpoints.
**Arithmetic derivation / reported evidence:** An affine reflection at $M$ preserves endpoint sum.
**Method / project relationship:** MUR midpoint, Partition and physical FiberSpace.
**Source:** S02 §6; S05 §3

#### PR-053-010 — Local collision multiplicity

**Classification:** Exact mathematical definition
**Statement:** $\nu_p(M)=|\{M,-M\}\bmod p|$ for an odd prime $p$.
**Hypotheses / scope:** $p$ an odd prime, $M\in\mathbb Z$.
**Arithmetic derivation / reported evidence:** Count distinct forbidden offset residues.
**Method / project relationship:** Core 5UP local-ray invariant.
**Source:** S02 §7; S01 local_rays

#### PR-053-011 — Odd-prime local-ray count

**Classification:** Universal exact conditional theorem
**Statement:** $\nu_p(M)=1$ when $p\mid M$ and $\nu_p(M)=2$ when $p\nmid M$.
**Hypotheses / scope:** Every odd prime $p$ and integer $M$.
**Arithmetic derivation / reported evidence:** Coincidence $M\equiv-M\pmod p$ is equivalent to $p\mid2M$, hence to $p\mid M$.
**Method / project relationship:** MUR collision and singular-series local factor.
**Source:** S02 §6–7; S01 local_rays

#### PR-053-012 — Local paired survivor count

**Classification:** Exact mathematical definition
**Statement:** $s_p(M)=p-\nu_p(M)$.
**Hypotheses / scope:** Odd prime $p$, integer $M$.
**Arithmetic derivation / reported evidence:** A modulus-$p$ residue period contains $p$ classes, with $
u_p$ distinct forbidden classes.
**Method / project relationship:** CRT paired wheel and WaveSet.
**Source:** S02 §7; S01 local_rays

#### PR-053-013 — Local surviving density

**Classification:** Universal exact conditional theorem
**Statement:** $s_p(M)/p=(p-1)/p$ if $p\mid M$, and $(p-2)/p$ if $p\nmid M$.
**Hypotheses / scope:** Odd prime $p$, integer $M$.
**Arithmetic derivation / reported evidence:** Complement the one or two distinct residue rays in a full period.
**Method / project relationship:** Goldbach/MUR paired local density.
**Source:** S02 §6–7; S01 local_rays

#### PR-053-014 — Finite ordered density telescope

**Classification:** Universal exact arithmetic identity
**Statement:** $\sum_{i=1}^{k}\frac1{p_i}\prod_{j<i}(1-1/p_j)=1-\prod_{i=1}^{k}(1-1/p_i)$.
**Hypotheses / scope:** Any finite ordered list of real numbers $p_i>1$ (including primes).
**Arithmetic derivation / reported evidence:** Subtract successive products $P_{i-1}-P_i=(1/p_i)P_{i-1}$ and telescope.
**Method / project relationship:** One-sided inverse density and Telescope.lean identity.
**Source:** S02 §5; S01 historical_branches

#### PR-053-015 — Pointwise paired-obstruction orbit symmetry

**Classification:** Universal exact arithmetic identity
**Statement:** $R\equiv M\text{ or }-M\pmod p\iff p\mid(M-R)\text{ or }p\mid(M+R)$.
**Hypotheses / scope:** Any integer $M,R$ and positive prime $p$.
**Arithmetic derivation / reported evidence:** Rearrange the two divisibility congruences.
**Method / project relationship:** Physical midpoint rays and affine-coset orbit.
**Source:** S02 §6; S05 §9.2

#### PR-053-016 — Power-of-two local baseline

**Classification:** Universal exact conditional theorem
**Statement:** $M=2^a\Longrightarrow\nu_p(M)=2$ and $s_p(M)=p-2$ for every odd prime $p$.
**Hypotheses / scope:** $a\ge0$; odd prime $p$.
**Arithmetic derivation / reported evidence:** Odd primes are coprime to powers of two.
**Method / project relationship:** Historical power-of-two floor as exact CRT local baseline.
**Source:** S02 §8; S01 recovered_connections

#### PR-053-017 — Finite odd-prime CRT wheel

**Classification:** Exact mathematical definition
**Statement:** $P_S=\prod_{p\in S}p$ for a finite set $S$ of distinct odd primes.
**Hypotheses / scope:** Finite $S$, possibly empty (empty product $1$).
**Arithmetic derivation / reported evidence:** Pairwise-coprime generators define a complete CRT period.
**Method / project relationship:** Primorial signature and period capacity.
**Source:** S02 §9; S05 §9

#### PR-053-018 — Complete-period paired survivor product

**Classification:** Universal exact conditional theorem
**Statement:** $\#\{R\bmod P_S:\forall p\in S,\ R\not\equiv\pm M\pmod p\}=\prod_{p\in S}(p-\nu_p(M))$.
**Hypotheses / scope:** Any finite set of distinct odd primes $S$, every integer $M$.
**Arithmetic derivation / reported evidence:** Chinese remainder bijection multiplies the sizes of the allowed local residue sets.
**Method / project relationship:** Exact CRT/primorial paired capacity valid for every such finite wheel.
**Source:** S02 §9, §21; S01 crt_product; S05 §9.4

#### PR-053-019 — CRT collision resonance multiplier

**Classification:** Universal exact conditional theorem
**Statement:** $\prod_{p\in S}(p-\nu_p(M))=\bigl(\prod_{p\in S}(p-2)\bigr)\prod_{\substack{p\in S\\p\mid M}}\frac{p-1}{p-2}$.
**Hypotheses / scope:** Finite set $S$ of distinct odd primes, integer $M$.
**Arithmetic derivation / reported evidence:** Factor the generic baseline $p-2$ and multiply the exact collision correction for each $p\mid M$.
**Method / project relationship:** Primorial resonance and Full Modular Signature.
**Source:** S02 §9; S01 recovered_connections

#### PR-053-020 — Paired density comparison factor

**Classification:** Universal exact arithmetic identity
**Statement:** $\frac{(p-2)/p}{(1-1/p)^2}=\frac{p(p-2)}{(p-1)^2}=1-\frac1{(p-1)^2}$.
**Hypotheses / scope:** Every prime $p>2$.
**Arithmetic derivation / reported evidence:** Clear rational denominators and use $(p-1)^2=p(p-2)+1$.
**Method / project relationship:** Local paired-prime correction and historical Twin/Golbach comparison.
**Source:** S02 §10; S01 recovered_connections

#### PR-053-021 — Raw paired collision criterion

**Classification:** Universal exact conditional theorem
**Statement:** $p\mid x\wedge p\mid(E-x)\iff p\mid E\wedge p\mid x$.
**Hypotheses / scope:** Integer $E,x$ and positive prime $p$.
**Arithmetic derivation / reported evidence:** If both endpoints vanish modulo $p$, their sum $E$ vanishes; the converse follows by subtraction.
**Method / project relationship:** LPF collision versus raw CRT ray coincidence.
**Source:** S02 §6; S05 §9.2

#### PR-053-022 — Raw incidence multiplicity

**Classification:** Exact mathematical definition
**Statement:** $m(x)=\#\{p\in S:\operatorname{EndpointObstructs}(p,x)\text{ or }\operatorname{EndpointObstructs}(p,E-x)\}$.
**Hypotheses / scope:** Finite prime set $S$, legal physical candidate $x$.
**Arithmetic derivation / reported evidence:** Count distinct stage primes with proper endpoint obstruction.
**Method / project relationship:** Exact incidence/overlap ledger.
**Source:** S02 §13, §15

#### PR-053-023 — Pointwise incidence-redundancy identity

**Classification:** Universal exact arithmetic identity
**Statement:** $\mathbf1_{m=0}=1-m+\max(m-1,0)$.
**Hypotheses / scope:** Every integer multiplicity $m\ge0$.
**Arithmetic derivation / reported evidence:** For $m=0$ RHS $1$; for $m\ge1$ RHS $0$.
**Method / project relationship:** Signed finite sieve, exact all-order overlap compression.
**Source:** S02 §15–16; S01 exact_redundancy_identity

#### PR-053-024 — Finite candidate survivor identity

**Classification:** Universal exact conditional theorem
**Statement:** $G=A-I+R$ where $A=|\Omega|$, $I=\sum_{x\in\Omega}m(x)$, $R=\sum_{x\in\Omega}\max(m(x)-1,0)$, and $G=\#\{x:m(x)=0\}$.
**Hypotheses / scope:** Every finite candidate universe $\Omega$ and integer-valued obstruction multiplicity $m\ge0$.
**Arithmetic derivation / reported evidence:** Sum the pointwise identity over $\Omega$.
**Method / project relationship:** Goldbach/MUR signed capacity criterion.
**Source:** S02 §15–17; S01 exact_redundancy_identity

#### PR-053-025 — Exact integer survival threshold

**Classification:** Universal exact conditional theorem
**Statement:** $G>0\iff R\ge I-A+1$.
**Hypotheses / scope:** Finite candidate universe and integer cardinalities from the preceding incidence identity.
**Arithmetic derivation / reported evidence:** Rewrite $G=A-I+R$ and use $G\in\mathbb N$.
**Method / project relationship:** MUR incidence-surplus closing interface.
**Source:** S02 §17; S01 recommended_route

#### PR-053-026 — Four-state paired prime/composite partition

**Classification:** Exact mathematical definition
**Statement:** Every admissible pair is classified in one of $UU,UC,CU,CC$ according to its two endpoint prime/composite states.
**Hypotheses / scope:** Finite universe with endpoint values at least $2$.
**Arithmetic derivation / reported evidence:** Prime/composite classification on each endpoint gives four disjoint cells.
**Method / project relationship:** Four-state PP/PS/SS analogies and MUR pairs.
**Source:** S02 §14; S01 four_state_partition

#### PR-053-027 — Four-state inclusion identity

**Classification:** Universal exact arithmetic identity
**Statement:** $UU=A-C_L-C_R+CC$, where $C_L$ and $C_R$ count composite-left and composite-right candidates, and $CC$ counts candidates composite on both endpoints.
**Hypotheses / scope:** Any finite four-state paired universe; endpoint labels chosen consistently.
**Arithmetic derivation / reported evidence:** Substitute the disjoint partition into the endpoint-composite incidence counts.
**Method / project relationship:** LPF double-owner credit and signed redundancy.
**Source:** S02 §14; S01 four_state_partition

#### PR-053-028 — Two-endpoint LPF owner depth

**Classification:** Universal exact conditional theorem
**Statement:** When each composite endpoint receives its unique LPF owner, a paired candidate has owner count $0$, $1$, or $2$; owner count $2$ exactly when both endpoints are composite.
**Hypotheses / scope:** Both endpoints at least $2$ and distinct endpoint slots are counted.
**Arithmetic derivation / reported evidence:** Each endpoint contributes one owner precisely when composite.
**Method / project relationship:** OMC paired ownership versus raw distinct-prime multiplicity.
**Source:** S02 §13–14

#### PR-053-029 — Odd-lattice parity certificate

**Classification:** Universal exact conditional theorem
**Statement:** $E=2M>4$ and $p+q=E$ with primes $p,q$ imply $p,q$ odd, and the midpoint offset $R=M-p$ satisfies $R\not\equiv M\pmod2$.
**Hypotheses / scope:** Even $E>4$ and an unordered prime-pair witness.
**Arithmetic derivation / reported evidence:** A pair involving prime $2$ has an even second endpoint greater than $2$; odd endpoints induce opposite offset and midpoint parity.
**Method / project relationship:** FiberSpace parity reduction and 5UP binary fiber.
**Source:** S02 §23; S06 §6.1

#### PR-053-030 — Square-root primality certification

**Classification:** Universal exact conditional theorem
**Statement:** $n\ge2$ is prime if and only if every prime $p\le\lfloor\sqrt n\rfloor$ satisfies $n\bmod p\ne0$.
**Hypotheses / scope:** Every integer $n\ge2$.
**Arithmetic derivation / reported evidence:** Any composite has a prime divisor at most its square root.
**Method / project relationship:** Exact finite prime certification depth for Full Modular Signatures.
**Source:** S02 §19–20

#### PR-053-031 — Indexed typed procession

**Classification:** Exact mathematical definition
**Statement:** $P_\alpha:I_\alpha\to S_\alpha$ is an arithmetic state map with explicitly declared index and state types.
**Hypotheses / scope:** Any chosen index and value types for the given procession.
**Arithmetic derivation / reported evidence:** The signature state is evaluated only on its declared index domain.
**Method / project relationship:** 5UP general-procession specification.
**Source:** S06 §3.1; S07 §3.1; S05 §2.2

#### PR-053-032 — Dependent procession

**Classification:** Exact mathematical definition
**Statement:** $P_\alpha:\prod_{x:I_\alpha}S_\alpha(x)$ permits the value type to depend on the index.
**Hypotheses / scope:** A family of state types $S_\alpha(x)$ over $I_\alpha$.
**Arithmetic derivation / reported evidence:** A dependent function supplies a state of its designated type for each index.
**Method / project relationship:** Partial/typed 5iBER formalization.
**Source:** S06 §3.2

#### PR-053-033 — Selected numeric signature

**Classification:** Exact mathematical definition
**Statement:** $\Sigma_I(n)=(P_i(n))_{i\in I}$ for a declared collection of number-indexed procession evaluations.
**Hypotheses / scope:** $n$ lies in every selected domain; all output types are declared.
**Arithmetic derivation / reported evidence:** A heterogeneous product combines states at a common index.
**Method / project relationship:** 5UP Numeric Signature and 19UP data.
**Source:** S06 §3.3; S05 §2.3

#### PR-053-034 — Common-base arithmetic signature

**Classification:** Exact mathematical definition
**Statement:** $\Sigma_C(b)=(P_i(\pi_i(b)))_{i\in C}$ with common base $B_C$ and typed projections $\pi_i:B_C\to I_i$.
**Hypotheses / scope:** Each selected evaluation is well-typed and admissible.
**Arithmetic derivation / reported evidence:** Evaluation is compositional along the typed projections.
**Method / project relationship:** 5iBER joins FiberSpace, OMC, Partition, modular signatures.
**Source:** S06 §3.4; S05 §2.3

#### PR-053-035 — Tagged arithmetic graph bundle

**Classification:** Exact mathematical definition
**Statement:** $\mathscr B=\bigsqcup_\alpha\{(x,P_\alpha(x)):x\in I_\alpha\}$.
**Hypotheses / scope:** Declared procession index family.
**Arithmetic derivation / reported evidence:** Disjoint-union tags distinguish equal-looking coordinates from different procession types.
**Method / project relationship:** 5iBER heterogeneous state inventory.
**Source:** S06 §4.1; S05 §2.2

#### PR-053-036 — 5iBER typed relational package

**Classification:** Exact mathematical definition
**Statement:** $\mathfrak F=(\{I_\alpha,S_\alpha,P_\alpha\}_{\alpha\in A},\{R_\lambda\}_{\lambda\in\Lambda})$.
**Hypotheses / scope:** Declared typed processions and relation symbols.
**Arithmetic derivation / reported evidence:** The package retains state maps and explicitly declared arithmetic relations.
**Method / project relationship:** 5UP Indexed Bundle of Embedded Relations.
**Source:** S06 §4.1; S05 §2.2

#### PR-053-037 — Lean-facing typed relation

**Classification:** Exact mathematical definition
**Statement:** $R_\lambda:D_\lambda\to\mathrm{Prop}$ with $D_\lambda$ an admissible product, subtype, or dependent-sigma type.
**Hypotheses / scope:** Each relation has an explicit domain and predicate.
**Arithmetic derivation / reported evidence:** Typed relation arguments preserve their arithmetic roles.
**Method / project relationship:** 5iBER formal relation schemas.
**Source:** S06 §4.1.1

#### PR-053-038 — State record classification

**Classification:** Exact mathematical definition
**Statement:** A 5iBER row distinguishes procession **state**, arithmetic **witness**, derived **measurement or flag**, and typed **relation**.
**Hypotheses / scope:** The recorded dataset has declared field semantics.
**Arithmetic derivation / reported evidence:** The distinction separates computed values, existential certificates, diagnostics, and propositions.
**Method / project relationship:** 19UP schema / theorem-facing join discipline.
**Source:** S06 §2.1

#### PR-053-039 — Scale Procession state

**Classification:** Exact mathematical definition
**Statement:** $P_{\rm scale}(E)=(\lfloor\log_2 E\rfloor,E-2^{\lfloor\log_2 E\rfloor})$.
**Hypotheses / scope:** Positive integer $E\ge1$.
**Arithmetic derivation / reported evidence:** The first coordinate locates the dyadic shell, the second is the integer remainder from its lower power of two.
**Method / project relationship:** 5UP Scale bridge for project diagnostics.
**Source:** S06 §3.1

#### PR-053-040 — Omega state

**Classification:** Exact mathematical definition
**Statement:** $P_\Omega(n)=(\Omega(n),\omega(n))$, with total prime-factor multiplicity and distinct-prime-factor count.
**Hypotheses / scope:** Positive integer $n\ge1$, with both counts $0$ at $n=1$.
**Arithmetic derivation / reported evidence:** Prime factorization supplies the two integer coordinates.
**Method / project relationship:** Exponent depth and distinct-owner depth.
**Source:** S06 §3.1

#### PR-053-041 — Totient comparison state

**Classification:** Exact mathematical definition
**Statement:** $P_\phi(n)=(\phi(n),n/\phi(n))$ with the ratio represented exactly.
**Hypotheses / scope:** Positive integer $n\ge1$.
**Arithmetic derivation / reported evidence:** Euler totient is positive on this domain; the ratio is rational.
**Method / project relationship:** 5UP totient/CRT comparison projection.
**Source:** S06 §3.1

#### PR-053-042 — OMC indexed procession

**Classification:** Exact mathematical definition
**Statement:** $P_{\rm OMC}(E,s)$ carries the complement $c=E-s$ and its certified prime-obstruction owner set.
**Hypotheses / scope:** Even target $E$, declared source-prime domain for $s$.
**Arithmetic derivation / reported evidence:** The source and complement are linked by the target sum.
**Method / project relationship:** Omega-Modular-Complement fiber.
**Source:** S06 §3.1, §5; S05 §6.1

#### PR-053-043 — Partition indexed procession

**Classification:** Exact mathematical definition
**Statement:** $P_{\rm partition}(E,\rho)$ retains reflected anchors, and the finite witness distance $K_{\min}(E,\rho)$ when defined.
**Hypotheses / scope:** Even $E$ and admissible rational fracture $0\le\rho<1/2$.
**Arithmetic derivation / reported evidence:** Anchor geometry is a rational-indexed state; a discovered prime pair provides a witness and its displacement.
**Method / project relationship:** Partition, 19UP, FiberSpace legal-anchor research.
**Source:** S06 §3.1, §7.3

#### PR-053-044 — Complement relation

**Classification:** Exact mathematical definition
**Statement:** $R_{\rm complement}(E,s,c)\iff c=E-s$.
**Hypotheses / scope:** Admissible target/source/complement indices.
**Arithmetic derivation / reported evidence:** The relation encodes the exact additive complement.
**Method / project relationship:** 5iBER OMC–MUR bridge.
**Source:** S06 §4.2; S05 §12.1

#### PR-053-045 — OMC owner relation

**Classification:** Exact mathematical definition
**Statement:** $R_{\rm owner}(E,s,r)\iff r\in O_E(s)$.
**Hypotheses / scope:** Even target $E$, admissible prime source $s$, prime owner $r$.
**Arithmetic derivation / reported evidence:** Membership connects source/complement and owner prime states.
**Method / project relationship:** 5iBER certified owner fiber.
**Source:** S06 §4.2; S05 §12.1

#### PR-053-046 — Partition witness-distance relation

**Classification:** Exact mathematical definition
**Statement:** $R_{\rm partition}(E,\rho,k)\iff K_{\min}(E,\rho)\text{ is defined and equals }k$.
**Hypotheses / scope:** Admissible target and fracture with a defined witness-distance quantity.
**Arithmetic derivation / reported evidence:** A dependent relation preserves the partiality of the minimizing measurement.
**Method / project relationship:** 5iBER Partition–physical offset bridge.
**Source:** S06 §4.2; S05 §12.1

#### PR-053-047 — Arithmetic membership signature

**Classification:** Exact mathematical definition
**Statement:** $\mathcal A_{\mathcal F}(n)=\{A\in\mathcal F:n\in A\}$.
**Hypotheses / scope:** Family of sets $\mathcal F$ over a shared element type.
**Arithmetic derivation / reported evidence:** Set comprehension collects membership fibers.
**Method / project relationship:** Generic 5iBER relational operation.
**Source:** S06 §4.3

#### PR-053-048 — OMC certified owner set

**Classification:** Exact mathematical definition
**Statement:** $O_E(s)=\{r\in\mathbb P:r^2\le E-s,\ r\mid(E-s)\}$.
**Hypotheses / scope:** Even target $E$, source prime $s$ with complement $E-s\ge2$.
**Arithmetic derivation / reported evidence:** The square-root cutoff selects a complete prime-divisor certificate set for compositeness.
**Method / project relationship:** OMC source-prime/complement ownership.
**Source:** S06 §5; S05 §6.1

#### PR-053-049 — OMC modular membership equivalence

**Classification:** Universal exact conditional theorem
**Statement:** $r\in O_E(s)\iff r\text{ prime}\wedge r^2\le E-s\wedge s\equiv E\pmod r$.
**Hypotheses / scope:** $E-s\ge2$ and declared integer source/owner variables.
**Arithmetic derivation / reported evidence:** The congruence is equivalent to $r\mid E-s$ under the displayed square and primality conditions.
**Method / project relationship:** OMC owner–CRT relation in 5iBER.
**Source:** S06 §4.2, §5; S05 §6.1

#### PR-053-050 — Empty OMC owner fiber certifies a prime complement

**Classification:** Universal exact conditional theorem
**Statement:** $O_E(s)=\\varnothing\iff E-s\text{ prime}$.
**Hypotheses / scope:** Integer complement $E-s\ge2$.
**Arithmetic derivation / reported evidence:** Composite numbers have a prime divisor at most their square root.
**Method / project relationship:** OMC prime-complement certificate.
**Source:** S06 §5; S05 §6.1

#### PR-053-051 — OMC owner incidence subset

**Classification:** Exact mathematical definition
**Statement:** $A_r(E)=\{s\in\mathcal P_E:r^2\le E-s,\ s\equiv E\pmod r\}$.
**Hypotheses / scope:** Declared finite strict-half source-prime universe $\mathcal P_E$; prime $r$.
**Arithmetic derivation / reported evidence:** The subset indexes complements certified composite by owner $r$.
**Method / project relationship:** OMC owner-incidence covering ledger.
**Source:** S06 §5

#### PR-053-052 — OMC obstructed union

**Classification:** Universal exact conditional theorem
**Statement:** $\{s\in\mathcal P_E:E-s\text{ composite}\}=\bigcup_r A_r(E)$.
**Hypotheses / scope:** Finite source-prime universe; all prime owners permitted up to the appropriate square-root thresholds.
**Arithmetic derivation / reported evidence:** Every composite complement has at least one certified owner and each owner certifies compositeness.
**Method / project relationship:** OMC saturation and cumulative union.
**Source:** S06 §5; S05 §6.1

#### PR-053-053 — Strict-half OMC count roles

**Classification:** Exact mathematical definition
**Statement:** $K(E)$ counts strict source primes; $U(E)$ counts composite complements; $G(E)$ counts prime complements; $D_{\rm diag}(E)$ records a separately represented prime-midpoint pair.
**Hypotheses / scope:** Fixed finite strict-half source convention and even $E$.
**Arithmetic derivation / reported evidence:** The three count types separate strict off-diagonal and diagonal roles.
**Method / project relationship:** OMC cardinality and source/complement bridge.
**Source:** S06 §5.1; S05 §6.2

#### PR-053-054 — OMC source partition

**Classification:** Universal exact conditional theorem
**Statement:** $K(E)=U(E)+G(E)$.
**Hypotheses / scope:** Every source prime in the strict-half universe has complement at least $2$, classified prime/composite.
**Arithmetic derivation / reported evidence:** The two complement-state subsets partition the source-prime universe.
**Method / project relationship:** OMC capacity and obstruction union.
**Source:** S06 §5.1; S05 §6.2

#### PR-053-055 — OMC diagonal-inclusive margin algebra

**Classification:** Universal exact arithmetic identity
**Statement:** $D_{\rm diag}(E)+K(E)-U(E)=D_{\rm diag}(E)+G(E)$.
**Hypotheses / scope:** Counts satisfying the strict-half partition $K=U+G$.
**Arithmetic derivation / reported evidence:** Substitute the exact source partition.
**Method / project relationship:** OMC owner margin; diagonal correction.
**Source:** S06 §5.1; S05 §6.2

#### PR-053-056 — Active owner depth

**Classification:** Exact mathematical definition
**Statement:** $d(s)=\#\{r:s\in A_r(E)\}$ is the number of certified *active* odd owner primes covering source $s$.
**Hypotheses / scope:** Fixed finite active prime-family cutoff and strict odd source universe.
**Arithmetic derivation / reported evidence:** Count the incidence fiber of a source prime.
**Method / project relationship:** OMC active-owner multiplicity; Bonferroni residual.
**Source:** S06 §5.2; S05 §6.2

#### PR-053-057 — Signed primorial-lift numerator

**Classification:** Exact mathematical definition
**Statement:** $\Delta_j=Q_jS_j-LA_j$ with $Q_j$ the first $j$ stage-prime product and $A_j=\prod_{i\le j}(q_i-\nu_i)$.
**Hypotheses / scope:** Finite stage list, real or integer ideal/survivor terms with displayed operations defined.
**Arithmetic derivation / reported evidence:** Discrepancy is exact integer-scaled deviation between actual count and CRT ideal count.
**Method / project relationship:** Primorial lift across raw/proper/OMC ledgers.
**Source:** S06 §5.3

#### PR-053-058 — Signed primorial-lift recurrence

**Classification:** Universal exact conditional theorem
**Statement:** $\Delta_j=(q_j-\nu_j)\Delta_{j-1}+Q_{j-1}(\nu_jS_{j-1}-q_j\operatorname{removed}_j)$.
**Hypotheses / scope:** $Q_j=q_jQ_{j-1}$, $A_j=(q_j-\nu_j)A_{j-1}$, $S_j=S_{j-1}-\operatorname{removed}_j$.
**Arithmetic derivation / reported evidence:** Expand $Q_jS_j-LA_j$ using the three recurrences and collect coefficients.
**Method / project relationship:** 5UP primorial carry and signed local-gain accounting.
**Source:** S06 §5.3

#### PR-053-059 — Parity-valid physical candidate universe

**Classification:** Exact mathematical definition
**Statement:** $\Omega_M=\{R\in\mathbb N:0\le R\le M-3,\ R\bmod2\ne M\bmod2\}$.
**Hypotheses / scope:** Midpoint $M\ge3$.
**Arithmetic derivation / reported evidence:** These offsets give odd lower endpoints $M-R\ge3$ and odd reflected endpoints.
**Method / project relationship:** FiberSpace parity half-space.
**Source:** S05 §7; S06 §6.1

#### PR-053-060 — Parity-valid physical capacity

**Classification:** Universal exact conditional theorem
**Statement:** $|\Omega_M|=\lfloor(M-1)/2\rfloor$.
**Hypotheses / scope:** Every integer $M\ge3$.
**Arithmetic derivation / reported evidence:** Bijection to odd integers in $[3,M]$ via $x=M-R$.
**Method / project relationship:** Compiled parity-rebase theorem as reported in the historical checkpoints.
**Source:** S06 §6.1; S07 §6.1

#### PR-053-061 — Physical stage survivor and new-hit counts

**Classification:** Exact mathematical definition
**Statement:** $C_{p^-}=\#\{R\in\Omega_M:R\text{ survives every earlier odd stage}\}$; $N_p=\#\{R\in C_{p^-}:p\text{ properly obstructs one endpoint}\}$.
**Hypotheses / scope:** $p$ an active odd prime in increasing stage order.
**Arithmetic derivation / reported evidence:** Each new loss is conditioned on survival before the stage.
**Method / project relationship:** MUR/FiberSpace first-owner stage ledger.
**Source:** S05 §5; S06 §6.1

#### PR-053-062 — Physical scaled discrepancy

**Classification:** Exact mathematical definition
**Statement:** $\Delta_p=pN_p-\nu_p C_{p^-}$.
**Hypotheses / scope:** Odd active prime $p$ and its physical survivor/new-hit stage counts.
**Arithmetic derivation / reported evidence:** The integer numerator compares actual losses to the nominal paired-ray fraction.
**Method / project relationship:** LPFOddStageDiscrepancy and signed physical telescope.
**Source:** S05 §5; S06 §6.1

#### PR-053-063 — Active Owner Residual

**Classification:** Exact mathematical definition
**Statement:** $\mathcal R_p=\Delta_p/p=N_p-(\nu_p/p)C_{p^-}$.
**Hypotheses / scope:** Positive odd stage prime $p$.
**Arithmetic derivation / reported evidence:** Divide the integer-scaled stage discrepancy by $p$.
**Method / project relationship:** OMC-to-physical signed residual normalization.
**Source:** S05 §5; S06 §6.1

#### PR-053-064 — Physical stage survivor recurrence

**Classification:** Universal exact conditional theorem
**Statement:** $C_{p^+}=C_{p^-}-N_p=(1-\nu_p/p)C_{p^-}-\Delta_p/p$.
**Hypotheses / scope:** Finite physical stage with proper new-hit count $N_p$ and definition of $\Delta_p$.
**Arithmetic derivation / reported evidence:** Remove precisely the newly obstructed survivors and substitute the discrepancy definition.
**Method / project relationship:** FiberSpace physical telescope stage recurrence.
**Source:** S05 §4–5; S06 §6

#### PR-053-065 — Physical ideal mass

**Classification:** Exact mathematical definition
**Statement:** $A(M)=C_0\prod_{p\in P(M)}(1-\nu_p/p)$, with $C_0=|\Omega_M|$ and $P(M)$ the increasing active odd-prime stages.
**Hypotheses / scope:** $M\ge3$, finite active stage set.
**Arithmetic derivation / reported evidence:** Finite product of ideal local factors applied to parity-valid candidate capacity.
**Method / project relationship:** Physical ideal mass in FiberSpace.
**Source:** S05 §4; S06 §6.1

#### PR-053-066 — Weighted physical signed discrepancy

**Classification:** Exact mathematical definition
**Statement:** $D(M)=\sum_{p\in P(M)}(\Delta_p/p)\prod_{q\in P(M),\ q>p}(1-\nu_q/q)$.
**Hypotheses / scope:** Fixed ordered active prime-stage list and full-stage weights.
**Arithmetic derivation / reported evidence:** Each local signed deviation is transported through all later ideal retention factors.
**Method / project relationship:** FiberSpace physical discrepancy.
**Source:** S05 §4; S06 §6.1

#### PR-053-067 — Exact finite physical telescope

**Classification:** Universal exact conditional theorem
**Statement:** $|\operatorname{goldbachSet}(M)|=A(M)-D(M)$.
**Hypotheses / scope:** $M\ge3$, active proper odd-prime stages complete the physical primality certification, and final survivors correspond to unordered Goldbach pairs.
**Arithmetic derivation / reported evidence:** Induct over stage survivor recurrences, then use the reported final survivor–Goldbach bijection.
**Method / project relationship:** Historical source-reported completed FiberSpace telescope.
**Source:** S05 §4; S06 §6.1

#### PR-053-068 — Exact physical positivity equivalence

**Classification:** Universal exact conditional theorem
**Statement:** $|\operatorname{goldbachSet}(M)|>0\iff D(M)<A(M)$.
**Hypotheses / scope:** Same physical telescope hypotheses as the preceding theorem.
**Arithmetic derivation / reported evidence:** Rearrange the exact cardinality equality over the real numbers.
**Method / project relationship:** FiberSpace conditional terminal equivalence.
**Source:** S05 §4; S06 §6.1

#### PR-053-069 — Stage proper obstruction set

**Classification:** Exact mathematical definition
**Statement:** $B_p(M)=\{R\in\Omega_M:p\text{ properly obstructs }M-R\text{ or }M+R\}$.
**Hypotheses / scope:** Finite parity-valid physical universe, active odd prime $p$.
**Arithmetic derivation / reported evidence:** The set uses proper-divisor endpoint semantics on the same physical universe as the telescope.
**Method / project relationship:** First-owner physical candidate set.
**Source:** S05 §7; S06 §6.2

#### PR-053-070 — Physical cumulative obstruction unions

**Classification:** Exact mathematical definition
**Statement:** $\mathcal U_{<p}=\bigcup_{q<p}B_q$, $\mathcal U_{\le p}=\mathcal U_{<p}\cup B_p$; $U_{<p}=|\mathcal U_{<p}|$, $U_{\le p}=|\mathcal U_{\le p}|$.
**Hypotheses / scope:** Finite stage list with common universe $\Omega_M$.
**Arithmetic derivation / reported evidence:** Ordinary unions collect previously lost and newly lost candidates.
**Method / project relationship:** MUR first-owner / OMC cumulative union.
**Source:** S05 §7

#### PR-053-071 — Exact first-owner stage increment

**Classification:** Universal exact conditional theorem
**Statement:** $B_p\setminus\mathcal U_{<p}=\mathcal U_{\le p}\setminus\mathcal U_{<p}$ and $U_{\le p}=U_{<p}+|B_p\setminus\mathcal U_{<p}|$.
**Hypotheses / scope:** Every finite common universe and finite stage index.
**Arithmetic derivation / reported evidence:** Partition the cumulative union into an earlier union and a disjoint new region.
**Method / project relationship:** Pure finite-set bridge for physical first ownership.
**Source:** S05 §7; S06 §6.2

#### PR-053-072 — New-hit/first-owner cardinality correspondence

**Classification:** Universal exact conditional theorem
**Statement:** $N_p=|B_p\setminus\mathcal U_{<p}|=U_{\le p}-U_{<p}$.
**Hypotheses / scope:** Physical stage survivors are exactly $\Omega_M\setminus\mathcal U_{<p}$ and strict hit predicate matches $B_p$.
**Arithmetic derivation / reported evidence:** New hits are precisely the properly obstructed elements surviving every earlier stage.
**Method / project relationship:** Exact source-proposed physical first-owner theorem interface.
**Source:** S05 §7; S06 §6.2

#### PR-053-073 — Bonferroni truncated multiplicity polynomial

**Classification:** Exact mathematical definition
**Statement:** $t_j(m)=\sum_{h=1}^{j}(-1)^{h+1}\binom mh$.
**Hypotheses / scope:** Integers $j\ge1$, $m\ge0$; binomial coefficients vanish when $h>m$.
**Arithmetic derivation / reported evidence:** Finite alternating binomial expansion of the union indicator.
**Method / project relationship:** OMC and physical paired cumulative obstruction bounds.
**Source:** S05 §8

#### PR-053-074 — Pointwise Bonferroni remainder

**Classification:** Universal exact conditional theorem
**Statement:** $t_j(m)=1+(-1)^{j+1}\binom{m-1}{j}$ for $m\ge1$.
**Hypotheses / scope:** Every $j\ge1$, $m\ge1$.
**Arithmetic derivation / reported evidence:** Apply the partial alternating-binomial identity to $(1-1)^m$ and Pascal’s rule.
**Method / project relationship:** Exact finite-overlap remainder at arbitrary order.
**Source:** S05 §8

#### PR-053-075 — Fourth-order lower Bonferroni bound

**Classification:** Universal exact conditional theorem
**Statement:** $T_4=U-\sum_{x\text{ covered}}\binom{m(x)-1}{4}\le U$.
**Hypotheses / scope:** Finite obstruction family on a common universe, with $T_4$ its inclusion-exclusion truncation and $U$ its union cardinality.
**Arithmetic derivation / reported evidence:** Sum the pointwise fourth-order identity; binomial coefficients are nonnegative.
**Method / project relationship:** Exact physical cumulative owner-union lower bound.
**Source:** S05 §8

#### PR-053-076 — Fifth-order upper Bonferroni bound

**Classification:** Universal exact conditional theorem
**Statement:** $T_5=U+\sum_{x\text{ covered}}\binom{m(x)-1}{5}\ge U$.
**Hypotheses / scope:** Finite obstruction family on a common universe, with $T_5$ its inclusion-exclusion truncation and $U$ its union cardinality.
**Arithmetic derivation / reported evidence:** Sum the pointwise fifth-order identity.
**Method / project relationship:** Exact physical/OMC owner-union upper bound.
**Source:** S05 §8; S06 §5.2

#### PR-053-077 — Physical first-owner Bonferroni stage envelope

**Classification:** Universal exact conditional theorem
**Statement:** $N_p+T_{4,<p}\le T_{5,\le p}$.
**Hypotheses / scope:** Common physical universe, earlier/current union counts, exact new-hit bridge, and their respective fourth/fifth-order Bonferroni bounds.
**Arithmetic derivation / reported evidence:** Combine $N_p=U_{\le p}-U_{<p}$ with $U_{\le p}\le T_{5,\le p}$ and $T_{4,<p}\le U_{<p}$.
**Method / project relationship:** Owner-refined Track A/B/C candidate stage capacity bound.
**Source:** S05 §8; S06 §6.2

#### PR-053-078 — Physical stage discrepancy upper envelope

**Classification:** Universal exact conditional theorem
**Statement:** $\Delta_p\le p(T_{5,\le p}-T_{4,<p})-\nu_pC_{p^-}$.
**Hypotheses / scope:** Active odd $p$, common physical universe, and preceding Bonferroni stage envelope.
**Arithmetic derivation / reported evidence:** Multiply the $N_p$ bound by positive $p$ and substitute $\Delta_p=pN_p-
u_p C_{p^-}$.
**Method / project relationship:** First-owner refined physical discrepancy.
**Source:** S05 §8

#### PR-053-079 — Normalized Active Owner Residual envelope

**Classification:** Universal exact conditional theorem
**Statement:** $\mathcal R_p\le T_{5,\le p}-T_{4,<p}-(\nu_p/p)C_{p^-}$.
**Hypotheses / scope:** Same stage/universe hypotheses as the preceding inequality.
**Arithmetic derivation / reported evidence:** Divide the integer-scaled upper bound by positive $p$.
**Method / project relationship:** OMC/FiberSpace signed local residual candidate.
**Source:** S05 §8; S06 §6.2

#### PR-053-080 — OMC fifth-order exact excess

**Classification:** Universal exact conditional theorem
**Statement:** $T_5(E)-U(E)=\sum_{s\text{ obstructed}}\binom{d(s)-1}{5}$.
**Hypotheses / scope:** Finite strict-half OMC universe and one fixed active owner family covering each obstructed source.
**Arithmetic derivation / reported evidence:** Apply the pointwise fifth-order Bonferroni remainder to the source-owner incidence depth.
**Method / project relationship:** OMC fifth-order owner ledger.
**Source:** S05 §6.2; S06 §5.2

#### PR-053-081 — OMC fifth-order survivor lower certificate

**Classification:** Universal exact conditional theorem
**Statement:** $D_{\rm diag}(E)+G(E)\ge D_{\rm diag}(E)+K(E)-T_5(E)$.
**Hypotheses / scope:** Strict-half source partition and fifth-order union upper bound.
**Arithmetic derivation / reported evidence:** Combine $U\le T_5$ with $G=K-U$.
**Method / project relationship:** Conditional OMC owner-margin estimate.
**Source:** S06 §5.2; S05 §6.2

#### PR-053-082 — Six-owner fifth-order excess in bounded regime

**Classification:** Universal exact conditional theorem
**Statement:** $T_5(E)-U(E)$ equals the number of obstructed strict source layers with exactly six active distinct odd owners.
**Hypotheses / scope:** Strict odd-complement audit universe, $E\le358{,}746$, active odd owners and complements in the source range.
**Arithmetic derivation / reported evidence:** Seven distinct odd prime factors have product at least $3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19=4{,}849{,}845>E$; fifth-order binomial is $1$ for six owners and $0$ below six.
**Method / project relationship:** Bounded OMC six-owner simplification and Track C capacity.
**Source:** S06 §5.2

#### PR-053-083 — CRT additive period group

**Classification:** Exact mathematical definition
**Statement:** $G_P=\mathbb Z/P\mathbb Z$ with $P=\prod_{p\in S}p$ for distinct odd primes $S$.
**Hypotheses / scope:** Finite $S$, standard additive group structure.
**Arithmetic derivation / reported evidence:** Squarefree modulus collects prime residue projections.
**Method / project relationship:** 5iBER affine-coset layer.
**Source:** S05 §9.1

#### PR-053-084 — Prime residue projection kernel

**Classification:** Exact mathematical definition
**Statement:** $\pi_p:G_P\to\mathbb Z/p\mathbb Z$ is the reduction homomorphism; $\operatorname{Ker}_p=\ker\pi_p$.
**Hypotheses / scope:** Prime divisor $p\mid P$.
**Arithmetic derivation / reported evidence:** Reduction modulo $p$ is an additive group homomorphism.
**Method / project relationship:** 5iBER CRT kernel geometry.
**Source:** S05 §9.1

#### PR-053-085 — Congruence classes are additive affine cosets

**Classification:** Universal exact conditional theorem
**Statement:** $\{R\in G_P:R\equiv a\pmod p\}=a+\operatorname{Ker}_p$.
**Hypotheses / scope:** Prime $p\mid P$, residue $a$ lifted to $G_P$.
**Arithmetic derivation / reported evidence:** The fiber of a homomorphism over $a$ is a translate of its kernel.
**Method / project relationship:** Additive CRT obstruction rays.
**Source:** S05 §9.1

#### PR-053-086 — Physical affine paired-obstruction set

**Classification:** Exact mathematical definition
**Statement:** $\mathcal A_p(M)=(M+\operatorname{Ker}_p)\cup(-M+\operatorname{Ker}_p)\subseteq G_P$.
**Hypotheses / scope:** Active odd $p\mid P$, integer midpoint $M$.
**Arithmetic derivation / reported evidence:** Two affine cosets encode the reflected pair of local forbidden residues.
**Method / project relationship:** MUR/FiberSpace affine-coset relation.
**Source:** S04 §9.2; S05 §9.2

#### PR-053-087 — Coset collision equivalence

**Classification:** Universal exact conditional theorem
**Statement:** $(M+\operatorname{Ker}_p)=(-M+\operatorname{Ker}_p)\iff p\mid2M\iff p\mid M$.
**Hypotheses / scope:** Odd prime $p\mid P$.
**Arithmetic derivation / reported evidence:** Coset equality holds when their difference $2M$ lies in the kernel; invertibility of $2$ modulo odd $p$ completes the equivalence.
**Method / project relationship:** Local-ray collision as group-theoretic identity.
**Source:** S04 §9.2; S05 §9.2

#### PR-053-088 — Affined paired coset count

**Classification:** Universal exact conditional theorem
**Statement:** $|\mathcal A_p(M)|=\nu_p(M)\cdot(P/p)$.
**Hypotheses / scope:** Squarefree $P$ containing the odd stage prime $p$.
**Arithmetic derivation / reported evidence:** Each projection fiber contains $P/p$ elements, and there are $
u_p$ distinct fibers.
**Method / project relationship:** CRT raw single-stage obstruction mass.
**Source:** S05 §9.1–9.2

#### PR-053-089 — Sign-reflection orbit

**Classification:** Exact mathematical definition
**Statement:** $C_2$ acts on $\mathbb Z/p\mathbb Z$ by $R\mapsto-R$ and $\operatorname{Orb}(M)=\{M,-M\}$.
**Hypotheses / scope:** Odd prime modulus $p$.
**Arithmetic derivation / reported evidence:** Involution gives orbits of size one or two.
**Method / project relationship:** MUR midpoint reflection and 5iBER orbit lens.
**Source:** S05 §9.3

#### PR-053-090 — Reflection orbit cardinality

**Classification:** Universal exact conditional theorem
**Statement:** $|\operatorname{Orb}(M)|=\nu_p(M)$, with orbit size $1$ precisely when $p\mid M$.
**Hypotheses / scope:** Odd prime $p$.
**Arithmetic derivation / reported evidence:** The orbit stabilizer condition is $M=-M$ modulo $p$.
**Method / project relationship:** Paired ray coalescence and orbit type.
**Source:** S05 §9.3

#### PR-053-091 — Sign-branch CRT cell

**Classification:** Exact mathematical definition
**Statement:** $\mathcal C_{J,\varepsilon}(M)=\{R\in G_P:R\equiv\varepsilon(p)M\pmod p\ \forall p\in J\}$ for $\varepsilon:J\to\{-1,+1\}$.
**Hypotheses / scope:** $J\subseteq S$ finite, each $p$ odd and distinct.
**Arithmetic derivation / reported evidence:** Choose one of the two paired obstruction signs independently at each modulus.
**Method / project relationship:** 5iBER CRT overlap branch.
**Source:** S04 §9.4; S05 §9.4

#### PR-053-092 — Intersection kernel

**Classification:** Exact mathematical definition
**Statement:** $\operatorname{Ker}_J=\bigcap_{p\in J}\operatorname{Ker}_p$.
**Hypotheses / scope:** Finite prime subset $J\subseteq S$.
**Arithmetic derivation / reported evidence:** Kernel intersection is the simultaneous congruence-zero subgroup.
**Method / project relationship:** Affine-coset CRT cells.
**Source:** S04 §9.4; S05 §9.4

#### PR-053-093 — CRT cell is a kernel coset

**Classification:** Universal exact conditional theorem
**Statement:** $\mathcal C_{J,\varepsilon}(M)$ is a coset of $\operatorname{Ker}_J$ in $G_P$.
**Hypotheses / scope:** Squarefree $P$ and any sign assignment $\varepsilon$ on distinct primes $J\subseteq S$.
**Arithmetic derivation / reported evidence:** Chinese remainder theorem produces the unique compatible residue modulo $\prod_{p\in J}p$, whose full preimage is the subgroup translate.
**Method / project relationship:** Exact classification of paired overlap branches.
**Source:** S04 §9.4; S05 §9.4

#### PR-053-094 — CRT intersection kernel size

**Classification:** Universal exact conditional theorem
**Statement:** $|\operatorname{Ker}_J|=P/\prod_{p\in J}p$.
**Hypotheses / scope:** Squarefree $P=\prod_{p\in S}p$, $J\subseteq S$.
**Arithmetic derivation / reported evidence:** CRT gives $\prod_{p\in J}p$ disjoint fibers of equal cardinality over the selected residue coordinates.
**Method / project relationship:** Exact CRT stage intersection capacity.
**Source:** S04 §9.4; S05 §9.4

#### PR-053-095 — Distinct paired sign-branch count

**Classification:** Universal exact conditional theorem
**Statement:** $\#\{\text{distinct cells }\mathcal C_{J,\varepsilon}(M)\}=\prod_{p\in J}\nu_p(M)$.
**Hypotheses / scope:** Distinct odd primes $J\subseteq S$; identify branches with coincident local signs.
**Arithmetic derivation / reported evidence:** Each prime contributes one or two distinct local residues, and CRT gives independent combinations.
**Method / project relationship:** Collision-aware inclusion–exclusion intersections.
**Source:** S04 §9.4; S05 §9.4

#### PR-053-096 — Complete CRT-block plus remainder count

**Classification:** Universal exact conditional theorem
**Statement:** For any $P$-periodic subset $A\subseteq\mathbb Z$ and interval $[a,a+L)$ with $L=bP+r$, $0\le r<P$, its hit count is $b|A\bmod P|$ plus the hit count in the final $r$-cell interval.
**Hypotheses / scope:** Positive period $P$, $L\ge0$ integer, and a declared phase $a$.
**Arithmetic derivation / reported evidence:** Partition the interval into $b$ complete periods and one residual block.
**Method / project relationship:** PrefixMask, phase/carry control and 5iBER affine coset period mechanics.
**Source:** S05 §10

#### PR-053-097 — Admissible paired-unit residue channel

**Classification:** Exact mathematical definition
**Statement:** $\mathcal G_E(P)=\{u\in(\mathbb Z/P\mathbb Z)^\times:E-u\in(\mathbb Z/P\mathbb Z)^\times\}$.
**Hypotheses / scope:** Positive modulus $P$ and integer target $E$.
**Arithmetic derivation / reported evidence:** Both source and reflected complement are units modulo the selected wheel.
**Method / project relationship:** Derived CRT survivor channels in 5iBER.
**Source:** S05 §9.5

#### PR-053-098 — Paired-unit channels match simultaneous coprimality

**Classification:** Universal exact conditional theorem
**Statement:** $u\in\mathcal G_E(P)\iff\gcd(u,P)=1\land\gcd(E-u,P)=1$.
**Hypotheses / scope:** Positive modulus $P$; interpret residues by integer representatives.
**Arithmetic derivation / reported evidence:** Units modulo $P$ are exactly residue classes coprime to $P$.
**Method / project relationship:** Goldbach wheel survivor classes.
**Source:** S05 §9.5

#### PR-053-099 — Prime-denominator half-fracture family

**Classification:** Exact mathematical definition
**Statement:** $\mathcal F_q=\{k/q:1\le k\le(q-1)/2\}$.
**Hypotheses / scope:** Odd prime $q$.
**Arithmetic derivation / reported evidence:** Exactly one rational fracture from each pair $k$ and $q-k$.
**Method / project relationship:** 19UP predetermined paired-phase family.
**Source:** S05 §11.2; S06 §7.3

#### PR-053-100 — Prime-half family cardinality

**Classification:** Universal exact arithmetic identity
**Statement:** $|\mathcal F_q|=(q-1)/2$.
**Hypotheses / scope:** Odd prime $q$.
**Arithmetic derivation / reported evidence:** The allowed numerators are consecutive integers $1,\ldots,(q-1)/2$.
**Method / project relationship:** 19UP prime-denominator coverage indexing.
**Source:** S05 §11.2

#### PR-053-101 — Rational reflected anchors

**Classification:** Exact mathematical definition
**Statement:** $A^-_{q,k}=\lfloor(q-2k)M/q\rfloor$, $A^+_{q,k}=\lfloor(q+2k)M/q\rfloor$.
**Hypotheses / scope:** Integer $M\ge0$, odd prime $q$, $1\le k\le(q-1)/2$.
**Arithmetic derivation / reported evidence:** Reflected rational offsets are rounded down separately.
**Method / project relationship:** 19UP floor signature, fractional anchor and MUR phase correction.
**Source:** S05 §11.3

#### PR-053-102 — Unrounded Partition anchor sum

**Classification:** Universal exact arithmetic identity
**Statement:** $(M-2kM/q)+(M+2kM/q)=2M$.
**Hypotheses / scope:** Integer or rational $M$, nonzero denominator $q$.
**Arithmetic derivation / reported evidence:** Cancellation of the symmetric displacement.
**Method / project relationship:** Partition reflected additive target geometry.
**Source:** S05 §11.2; S06 §7.3

#### PR-053-103 — Partition midpoint displacement

**Classification:** Exact mathematical definition
**Statement:** $R^*_{q,k}=2kM/q$ for a fracture $\rho=k/q$ at even target $E=2M$.
**Hypotheses / scope:** Prime denominator $q$, rational arithmetic.
**Arithmetic derivation / reported evidence:** Subtract the lower anchor $M-2kM/q$ from the midpoint $M$.
**Method / project relationship:** 19UP to FiberSpace midpoint coordinate bridge.
**Source:** S05 §11.2; S06 §7.3

#### PR-053-104 — Noncollision paired-phase bijection

**Classification:** Universal exact conditional theorem
**Statement:** $k\mapsto\{\pm2kM\bmod q\}$ is a bijection from $k=1,\ldots,(q-1)/2$ to nonzero residue pairs $\{\pm a\}$ in $(\mathbb Z/q\mathbb Z)^\times/\{\pm1\}$.
**Hypotheses / scope:** Odd prime $q$ with $q\nmid M$.
**Arithmetic derivation / reported evidence:** Multiplication by $2M$ is a permutation of nonzero residues; each sign-pair has one representative among $1,\ldots,(q-1)/2$.
**Method / project relationship:** Complete prime-denominator MUR paired-phase orbits.
**Source:** S05 §11.2; S06 §7.3

#### PR-053-105 — Collision phase collapse

**Classification:** Universal exact conditional theorem
**Statement:** $q\mid M\Longrightarrow 2kM\equiv0\pmod q$ for every numerator $k$.
**Hypotheses / scope:** Prime $q$ and integer $M$.
**Arithmetic derivation / reported evidence:** All displacements contain factor $M$.
**Method / project relationship:** 19UP/FiberSpace one-ray collision.
**Source:** S05 §11.2

#### PR-053-106 — Outermost fracture forbidden-ray congruence

**Classification:** Universal exact conditional theorem
**Statement:** $k=(q-1)/2\Longrightarrow2kM\equiv-M\pmod q$.
**Hypotheses / scope:** Odd prime $q$, integer $M$.
**Arithmetic derivation / reported evidence:** Use $2k=q-1\equiv-1\pmod q$.
**Method / project relationship:** Partition edge fracture and reflected physical $q$-ray.
**Source:** S05 §11.2

#### PR-053-107 — Rational anchor one-cell rounding identity

**Classification:** Universal exact conditional theorem
**Statement:** $A^-_{q,k}+A^+_{q,k}=2M$ if $q\mid M$, and $2M-1$ if $q\nmid M$.
**Hypotheses / scope:** Integer $M\ge0$, odd prime $q$, $1\le k\le(q-1)/2$.
**Arithmetic derivation / reported evidence:** The two unrounded anchors sum to integer $2M$; their fractional parts sum to $0$ when $q\mid2kM$, otherwise $1$; $q
mid2k$.
**Method / project relationship:** Exact 19UP floor rounding / paired local-ray count.
**Source:** S05 §11.3

#### PR-053-108 — Anchor defect equals collision multiplicity offset

**Classification:** Universal exact conditional theorem
**Statement:** $2M-(A^-_{q,k}+A^+_{q,k})=\nu_q(M)-1$.
**Hypotheses / scope:** Integer $M\ge0$, odd prime $q$, half-fracture numerator $k$.
**Arithmetic derivation / reported evidence:** Combine the one-cell rounding identity with $
u_q=1$ for $q\mid M$ and $2$ otherwise.
**Method / project relationship:** Three-way 19UP / MUR / 5iBER reflection-orbit bridge.
**Source:** S05 §11.3

#### PR-053-109 — OMC/19UP joint indexing roles

**Classification:** Exact mathematical definition
**Statement:** Base target $(E)$; Partition key $(E,\rho)$; OMC source $(E,s)$; owner incidence $(E,s,r)$; physical stage $(E,p)$.
**Hypotheses / scope:** Project research schema with exact rational fracture and declared source/stage prime types.
**Arithmetic derivation / reported evidence:** Distinct keys preserve the mathematical candidate universes when performing joins.
**Method / project relationship:** 5iBER dataset and proof provenance.
**Source:** S06 §7.5

#### PR-053-110 — Historical physical telescope and parity status

**Classification:** Source-reported formal validation
**Statement:** September 21 architecture references the compiled parity-reduction, odd-stage discrepancy, physical telescope, and terminal equivalence $|G(M)|>0\iff D(M)<A(M)$.
**Hypotheses / scope:** September 21 source-reported Lean development status; theorem types and domain requirements as recorded in source.
**Arithmetic derivation / reported evidence:** Historical status table identifies FiberSpace modules; a separate kernel checkpoint is referenced for build evidence.
**Method / project relationship:** FiberSpace historical formal chain.
**Source:** S05 §4, §16; S06 §6.1

#### PR-053-111 — Historical geometric bound module build

**Classification:** Source-reported formal validation
**Statement:** The September 21 checkpoint reports a successful targeted `lake build LPFGeometricPrefixBound LPFGeometricTailBound` reaching 8,984 jobs.
**Hypotheses / scope:** Named historical local fork and uploaded run report only.
**Arithmetic derivation / reported evidence:** Source states the natural-division proof repair and targeted module-build outcome.
**Method / project relationship:** Prefix/tail theorem-interface status.
**Source:** S06 §6.4

#### PR-053-112 — Historical Lean separation of compiled and formalizable relations

**Classification:** Source-reported formal validation
**Statement:** September 21 source records the first-owner union and affine-coset bridges as exact-formalizable research statements and lists separate compiled FiberSpace theorem interfaces.
**Hypotheses / scope:** Dated v3 architecture classification is preserved as historical evidence.
**Arithmetic derivation / reported evidence:** The v3 proof spine and bridge status ledger document its historical reported status.
**Method / project relationship:** Track A/B/C/BC status discipline for mathematical identities.
**Source:** S05 §§4, 7–10, 16

#### PR-053-113 — Eight-fracture integrated 19UP finite build

**Classification:** Source-reported finite validation
**Statement:** Reported $E=4,6,\ldots,1{,}000{,}000$: $499{,}999$ base rows, $3{,}999{,}992$ Partition rows over eight listed fractures, 10 completed chunks, and zero reported no-pair rows.
**Hypotheses / scope:** Historical local generator configuration with six workers and 50,000 even rows per chunk.
**Arithmetic derivation / reported evidence:** The September 21 v2 checkpoint quotes the original completed generator log and its configured counts.
**Method / project relationship:** 19UP empirical source for Partition/OMC joins.
**Source:** S06 §8.2

#### PR-053-114 — Historical eight-fracture run duration

**Classification:** Source-reported finite validation
**Statement:** The eight-fracture integrated run reports completion in $177.51$ seconds.
**Hypotheses / scope:** Same finite run and configuration as the preceding record.
**Arithmetic derivation / reported evidence:** Elapsed-time field in the checkpoint run summary.
**Method / project relationship:** 19UP reproducibility and throughput.
**Source:** S06 §8.2

#### PR-053-115 — Forty-million-row Partition dataset verification

**Classification:** Source-reported finite validation
**Statement:** Historical log reports verification of $39{,}999{,}984$ rows, $4{,}999{,}998$ even targets, and 500 committed blocks for `partition_affine_coordinates.csv`.
**Hypotheses / scope:** September 15 visible conversation-log excerpt and reported dataset verification.
**Arithmetic derivation / reported evidence:** The excerpt contains its final committed block and verification line; this is a historical run report.
**Method / project relationship:** Partition mirrored-fracture dataset provenance.
**Source:** S03 entire excerpt

#### PR-053-116 — Historical Partition data digest

**Classification:** Source-reported finite validation
**Statement:** The 500-block dataset verification reports SHA-256 `b39b08ad718e7cd5d241ea1fd46f1578387799c77e059cb1da410cae1ba24026`.
**Hypotheses / scope:** Same logged dataset snapshot as the preceding record.
**Arithmetic derivation / reported evidence:** Digest is transcribed from the explicit verification statement.
**Method / project relationship:** 19UP dataset integrity/provenance.
**Source:** S03 entire excerpt

#### PR-053-117 — Historical twelve-fracture research configuration

**Classification:** Exact mathematical definition
**Statement:** The planned twelve-fracture refinement uses the ratio sequence `0/2,1/8,1/7,1/5,1/4,2/7,3/10,1/3,3/8,2/5,3/7,9/20`, six workers, and 20,000 even rows per chunk.
**Hypotheses / scope:** A declared finite twelve-fracture configuration, recorded separately from the earlier completed eight-fracture dataset.
**Arithmetic derivation / reported evidence:** The twelve exact rational values and chunk policy are listed in the source configuration.
**Method / project relationship:** Distinct 19UP theorem-discovery dataset identity.
**Source:** S06 §8.3

#### PR-053-118 — Historical large-scale source run checksum linkage

**Classification:** Source-reported finite validation
**Statement:** The September 15 conversation log records the last block ending at $E=10{,}000{,}000$ with cumulative $39{,}999{,}984$ rows.
**Hypotheses / scope:** Original 500-block Partition data log excerpt.
**Arithmetic derivation / reported evidence:** The final block report gives target upper endpoint and final cumulative row count.
**Method / project relationship:** Partition finite-state materialization checkpoint.
**Source:** S03 entire excerpt

## Independent finite arithmetic cross-checks

**Arithmetic-only cross-check (this extraction):** Direct integer/rational evaluation confirmed the Bonferroni partial-binomial identity for multiplicities $1\le m\le19$ and orders $1\le t\le14$; the prime-denominator paired-phase bijection and one-cell floor identity for $q\in\{3,5,7,11,13,17,19\}$, $0\le M<100$, all allowed $k$; and the complete-period paired CRT product for prime sets $\varnothing$, $\{3\}$, $\{3,5\}$, $\{3,5,7\}$ and $1\le M<50$. These are finite exact-arithmetic regressions corresponding to the universal source-supported formulas.

## Project relation and continuation

This batch joins the recovered paired-CRT/LPF research, typed 5iBER architecture, physical new-hit/first-owner union, OMC fifth-order inclusion–exclusion, additive affine-coset CRT cells, and prime-denominator Partition half-family into one exact arithmetic catalog. The universal statements are scoped individually; reported historical builds and finite datasets are identified by their named checkpoints.

**Proof-spine interface:** The physical telescope gives $|\operatorname{goldbachSet}(M)|=A(M)-D(M)$ and the exact conditional positivity criterion $D(M)<A(M)$. Physical first-owner/Bonferroni and CRT coset estimates provide the proposed stagewise bound interface for future independent quantitative work.

**Next manifest batch:** 054 — seven files beginning with `5UP-Gemini-Additional-Review-2026-09-19.md`.
