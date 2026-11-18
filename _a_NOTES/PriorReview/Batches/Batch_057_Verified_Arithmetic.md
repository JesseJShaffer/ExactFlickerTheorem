# 5UP-MUR-Space — Batch 057 Verified Arithmetic Ledger

**Batch:** 057 of 057 (final manifest batch)  
**Manifest group:** 1 source document, 2,121 source bytes  
**Source date:** 2026-09-21  
**Scope discipline:** Universal mathematical statements hold for every configuration satisfying the recorded hypotheses. Independent bounded regressions use their specified ranges. Source-named dataset runs are retained as experimental inputs for comparison. The documentation uses affirmative mathematical descriptions.

## Manifest source register

| ID | Source location | File | Manifest bytes | Source |
|---|---|---|---:|---|
| S01 | `HideoLedger/2026-09-21/` | `5UP_V3_1_Primorial_Target_Lattice_Research_Directives.md` | 2,121 | [Google Docs source](https://docs.google.com/document/d/1oe6hfFutu4W1EErnuo-SojE_zPIsKe8TC653Rfwf7aI/edit) |

## Source terminology and mathematical evidence

- **Primorial target-lattice context:** the document names `V3_1_Full_A100000_P11_21` and `V3_1_Full_A1000000_P11_21` as datasets for extracting `omc` and phase sidecars. The filename labels encode two nominal lattice scales, $10^5$ and $10^6$. Their actual measured sidecar contents form the requested next input to the comparison.
- **Source-local OMC usage:** the directive expands OMC as *Overlap-Multicover* when discussing exact hit counts. Its set-union/multiplicity role connects to the broader 5UP/5iBER owner-ledger methods. In other 5UP documents, OMC also names an Omega-Modular-Complement owner specialization; any dataset-level correspondence can be registered explicitly during integration.
- **Affinely generated candidate:** the source writes $s=M B^e+C$, with rejected base-prime phases $C\equiv0,E_k\pmod p$. Universal arithmetic records below state $e\ge1$ for divisibility of $B^e$ by $B$, and use the integer complement $E_k-s$ to preserve signed congruences.
- **Two base objects:** $P_{11}$ denotes the source-named baseline, while $B$ denotes the affine progression base. A concrete run-derived mapping from $P_{11}$ to a prime family in $B$ is an explicit dataset-join operation.
- **Prefix Defect and signed discrepancy:** the directive names $B_z$ and $\Delta_p$ as quantities to extract and compare. Their numerical definitions and normalization are to be taken from their respective `omc`, phase and Lean sidecars before calculating reported values.

## Research directives and 5UP track relationships

| Source section | Requested operation | Track relationship | Evidence to carry forward |
|---|---|---|---|
| §1 — OMC Physical Discrepancy | Parse two target-lattice `omc` and phase sidecars; isolate offsets surviving $P_{11}$ and receiving higher-prime hits. | Track A physical signed discrepancy; Tracks B/BC obstruction union. | Measured hit counts, physical window definition, geometric expectation, $\Delta_p$ normalization. |
| §2 — Affine Coset Residues | Formalize the $p\mid B$ paired residue exemption in `LPFAffineCosetResidues.lean`, using the v3.1 dynamic offset filter. | Base-wheel Shield restriction, LPF owner placement, Track B. | Source-to-kernel argument for $s\equiv C\pmod p$ and $E_k-s\equiv E_k-C\pmod p$. |
| §3 — Bonferroni Union Bounds | Feed the higher-prime $p\nmid B$ phase permutations to `LPFPhysicalOwnerBonferroni.lean` and bound Prefix Defect $B_z$ in the $K_{min}$ window. | Track C/BC overlap capacity and finite fourth/fifth-order remainder. | Intersection sets, physical window phase and endpoints, multiplicities, $T_4,T_5$. |
| §4 — Direct Certificate Comparison | Compare exact physical survivor counts from both named lattices with the signed discrepancy budgets in `LPFDirectCertificate.lean` and `LPFCrtPrefixBound.lean`. | Track A certificate and Track B/BC physical closure interface. | Exact observed survivors and separately defined signed certificate quantities. |

## Classification totals

| Classification | Records |
|---|---:|
| Exact mathematical definition | 8 |
| Universal exact arithmetic identity | 9 |
| Universal exact conditional theorem | 10 |
| Independently checked finite arithmetic | 1 |
| **Total** | **28** |

## Verified mathematical records

#### PR-057-001 — Affine target-lattice generator

**Classification:** Exact mathematical definition  
**Statement:** For integer parameters $M,B,e,C$, the affine candidate is $s_e=M B^e+C$. The reflected target partner is $E_k-s_e$.  
**Hypotheses / scope:** $B\ge2$ and $e\ge1$; for physical paired candidates also impose $2\le s_e\le E_k-2$.  
**Arithmetic derivation / reported evidence:** This is the affine-coset form explicitly specified in the September 21 directive.  
**Method / project relationship:** 5iBER affine target-lattice coordinate; candidate input to the prime-source, OMC and physical midpoint comparisons.  
**Source:** S01 §2 (Affine Coset Residues)

#### PR-057-002 — Affine base-prime family

**Classification:** Exact mathematical definition  
**Statement:** $\mathcal P(B)=\{p\in\mathbb P:p\mid B\}$, the finite prime family supported by the affine base.  
**Hypotheses / scope:** $B\ge2$.  
**Arithmetic derivation / reported evidence:** Every divisor prime is at most B, so the family is finite.  
**Method / project relationship:** Identifies the fixed base-wheel prime stages for which affine phase invariance is sought.  
**Source:** S01 §2

#### PR-057-003 — Paired forbidden residual set

**Classification:** Exact mathematical definition  
**Statement:** $F_p(E_k)=\{0,E_k\bmod p\}\subseteq\mathbb Z/p\mathbb Z$ for a prime $p$.  
**Hypotheses / scope:** $p$ prime, $E_k\in\mathbb Z$.  
**Arithmetic derivation / reported evidence:** The two residues encode $p\mid s$ and $p\mid(E_k-s)$, respectively.  
**Method / project relationship:** Local paired-obstruction CRT rays and 5UP Shield/Anti-Shield residue interface.  
**Source:** S01 §2 (two stated excluded congruences)

#### PR-057-004 — Base-affine residue avoidance

**Classification:** Exact mathematical definition  
**Statement:** $\operatorname{Avoid}_B(C,E_k)\iff\forall p\in\mathcal P(B),\; C\not\equiv0\pmod p\ \land\ C\not\equiv E_k\pmod p$.  
**Hypotheses / scope:** $B\ge2$ and $C,E_k\in\mathbb Z$.  
**Arithmetic derivation / reported evidence:** The predicate simultaneously encodes the two source-specified local exclusions.  
**Method / project relationship:** Algebraic input to `LPFAffineCosetResidues.lean` and the v3.1 dynamic offset filter.  
**Source:** S01 §2

#### PR-057-005 — General base-wheel survivor set

**Classification:** Exact mathematical definition  
**Statement:** $H_{E_k,B}(W)=\{s\in W:\gcd(s,B)=\gcd(E_k-s,B)=1\}$ for a finite $W\subseteq\{2,\dots,E_k-2\}$.  
**Hypotheses / scope:** $E_k\ge4$, $B\ge2$, $W$ finite.  
**Arithmetic derivation / reported evidence:** Each gcd condition is equivalent to exclusion of every base-divisor prime on its endpoint.  
**Method / project relationship:** A mathematically explicit base-survivor population for the source-requested $P_{11}$-baseline extraction; the run-specific identification of $P_{11}$ is a dataset field.  
**Source:** S01 §§1–2 (base-wheel survivors and residue exclusions)

#### PR-057-006 — Higher-prime proper tail hit layer

**Classification:** Exact mathematical definition  
**Statement:** $T_p=\{s\in H_{E_k,B}(W): (p\mid s\land p<s)\lor(p\mid(E_k-s)\land p<E_k-s)\}$ for prime $p\notin\mathcal P(B)$.  
**Hypotheses / scope:** As in the base-survivor definition, all physical endpoints lie in $[2,E_k-2]$.  
**Arithmetic derivation / reported evidence:** The strict inequalities implement proper composite obstruction and preserve prime endpoint equality cases.  
**Method / project relationship:** A precise set interface for the source-requested intersection kernels: base-wheel survivors receiving higher-prime proper hits.  
**Source:** S01 §1

#### PR-057-007 — Finite tail obstruction union

**Classification:** Exact mathematical definition  
**Statement:** $U_{\mathcal Q}=\bigcup_{p\in\mathcal Q}T_p$ for a finite higher-prime family $\mathcal Q\subseteq\mathbb P\setminus\mathcal P(B)$.  
**Hypotheses / scope:** $W$ and $\mathcal Q$ finite.  
**Arithmetic derivation / reported evidence:** This union counts distinct physical tail-removed candidates once, regardless of the number of higher-prime incidences.  
**Method / project relationship:** Overlap-Multicover phase accounting and finite physical tail capacity in Tracks B/C.  
**Source:** S01 §§1,3

#### PR-057-008 — Bonferroni intersection truncations

**Classification:** Exact mathematical definition  
**Statement:** For obstruction sets $T_1,\dots,T_n$ on a finite universe, put $S_j=\sum_{J\subseteq\{1,\dots,n\},\,|J|=j}|\bigcap_{i\in J}T_i|$ and $\mathcal T_k=\sum_{j=1}^{\min(k,n)}(-1)^{j+1}S_j$.  
**Hypotheses / scope:** $n\in\mathbb N$ and all sets finite; interpret $S_j=0$ for $j>n$.  
**Arithmetic derivation / reported evidence:** The expression is the standard finite intersection expansion specified by fourth/fifth-order truncation.  
**Method / project relationship:** Foundation for the source-requested $T_4,T_5$ stage bounds and phase-defect control.  
**Source:** S01 §3

#### PR-057-009 — Base-modulus affine phase invariance

**Classification:** Universal exact arithmetic identity  
**Statement:** $s_e\equiv C\pmod B$.  
**Hypotheses / scope:** $B\ge2$, $e\ge1$, and $M,C\in\mathbb Z$.  
**Arithmetic derivation / reported evidence:** $s_e-C=MB^e$ is a multiple of $B$.  
**Method / project relationship:** Universal all-exponent arithmetic proof of the base-wheel invariant phase for affine lattice states.  
**Source:** S01 §2

#### PR-057-010 — Divisor-prime affine phase invariance

**Classification:** Universal exact arithmetic identity  
**Statement:** $s_e\equiv C\pmod p$ for every $p\mid B$.  
**Hypotheses / scope:** $p$ prime, $p\mid B$, $e\ge1$.  
**Arithmetic derivation / reported evidence:** As $p\mid B^e$, reduction of $MB^e+C$ modulo $p$ gives $C$.  
**Method / project relationship:** Precisely the $p\mid B$ residue restriction targeted by `LPFAffineCosetResidues.lean`.  
**Source:** S01 §2

#### PR-057-011 — Complementary affine phase invariance

**Classification:** Universal exact arithmetic identity  
**Statement:** $E_k-s_e\equiv E_k-C\pmod p$ for every prime $p\mid B$.  
**Hypotheses / scope:** $p\mid B$ and $e\ge1$; congruences are in $\mathbb Z/p\mathbb Z$.  
**Arithmetic derivation / reported evidence:** Subtract the identity $s_e\equiv C$ from $E_k$.  
**Method / project relationship:** Transfers the same invariant base phase to the reflected Goldbach endpoint.  
**Source:** S01 §2

#### PR-057-012 — Left-ray collision test

**Classification:** Universal exact arithmetic identity  
**Statement:** $p\mid s_e\iff C\equiv0\pmod p$.  
**Hypotheses / scope:** $p\mid B$, $p$ prime, $e\ge1$.  
**Arithmetic derivation / reported evidence:** $s_e\equiv C\pmod p$, so zero residual occurs on precisely the same condition.  
**Method / project relationship:** Exact modular-signature/Unit endpoint obstruction test inside a fixed base-wheel class.  
**Source:** S01 §2

#### PR-057-013 — Right-ray collision test

**Classification:** Universal exact arithmetic identity  
**Statement:** $p\mid(E_k-s_e)\iff C\equiv E_k\pmod p$.  
**Hypotheses / scope:** $p\mid B$, $p$ prime, $e\ge1$.  
**Arithmetic derivation / reported evidence:** $E_k-s_e\equiv E_k-C\pmod p$, whose zero condition is $E_k\equiv C$.  
**Method / project relationship:** Exact complementary OMC ray condition and reflection partner of the left-ray test.  
**Source:** S01 §2

#### PR-057-014 — Local paired-root collision cardinality

**Classification:** Universal exact arithmetic identity  
**Statement:** $\nu_p(E_k):=|F_p(E_k)|=\begin{cases}1,&p\mid E_k,\\2,&p\nmid E_k.\end{cases}$  
**Hypotheses / scope:** $p$ prime and $E_k\in\mathbb Z$.  
**Arithmetic derivation / reported evidence:** The two elements $0,E_k\bmod p$ coincide exactly when $p\mid E_k$.  
**Method / project relationship:** Maps two-endpoint local Shield collisions to the precise number of forbidden CRT rays.  
**Source:** S01 §2 (excluded residues); arithmetic derivation

#### PR-057-015 — One-prime local surviving-residue count

**Classification:** Universal exact arithmetic identity  
**Statement:** $|\,(\mathbb Z/p\mathbb Z)\setminus F_p(E_k)\,|=p-\nu_p(E_k)$.  
**Hypotheses / scope:** $p$ prime and $\nu_p(E_k)$ as above.  
**Arithmetic derivation / reported evidence:** $\mathbb Z/p\mathbb Z$ has $p$ elements; remove exactly the $\nu_p(E_k)$ distinct forbidden residues.  
**Method / project relationship:** Complete local CRT capacity for the paired source and complementary target.  
**Source:** S01 §2 (residue filter); arithmetic derivation

#### PR-057-016 — Higher-prime exponent phase periodicity

**Classification:** Universal exact arithmetic identity  
**Statement:** $s_{e+p-1}\equiv s_e\pmod p$ whenever $p\nmid B$.  
**Hypotheses / scope:** $p$ prime, $p\nmid B$, $e\ge1$, and $M,B,C\in\mathbb Z$.  
**Arithmetic derivation / reported evidence:** Fermat gives $B^{p-1}\equiv1\pmod p$; hence $MB^{e+p-1}+C\equiv MB^e+C$.  
**Method / project relationship:** A precise universal period underlying the source-requested higher-prime phase permutations.  
**Source:** S01 §3 (higher-prime phase permutations); arithmetic derivation

#### PR-057-017 — Exact fourth/fifth Bonferroni residual weights

**Classification:** Universal exact arithmetic identity  
**Statement:** Let $m(x)$ count memberships in $T_1,\dots,T_n$. Then $\mathcal T_4=|U|-\sum_{x\in U}\binom{m(x)-1}{4}$ and $\mathcal T_5=|U|+\sum_{x\in U}\binom{m(x)-1}{5}$.  
**Hypotheses / scope:** $U=\bigcup_iT_i$ finite; $\binom{a}{b}=0$ for $a<b$.  
**Arithmetic derivation / reported evidence:** For $m\ge1$, $\sum_{j=1}^{k}(-1)^{j+1}\binom mj=1+(-1)^{k+1}\binom{m-1}{k}$; sum pointwise over $U$.  
**Method / project relationship:** Exact high-multiplicity residual accounting in the physical owner Bonferroni module.  
**Source:** S01 §3 ($T_4,T_5$); arithmetic derivation

#### PR-057-018 — Left source is free of every base-prime divisor

**Classification:** Universal exact conditional theorem  
**Statement:** $C\not\equiv0\pmod p\implies p\nmid s_e$.  
**Hypotheses / scope:** $p$ prime, $p\mid B$, $e\ge1$.  
**Arithmetic derivation / reported evidence:** Immediate from the left-ray collision equivalence.  
**Method / project relationship:** A source-side Shield exemption established for all affine exponents.  
**Source:** S01 §2

#### PR-057-019 — Complement is free of every specified base-prime divisor

**Classification:** Universal exact conditional theorem  
**Statement:** $C\not\equiv E_k\pmod p\implies p\nmid(E_k-s_e)$.  
**Hypotheses / scope:** $p$ prime, $p\mid B$, $e\ge1$.  
**Arithmetic derivation / reported evidence:** Immediate from the right-ray collision equivalence.  
**Method / project relationship:** A complement-side Shield exemption established for all affine exponents.  
**Source:** S01 §2

#### PR-057-020 — Paired base-prime obstruction exclusion

**Classification:** Universal exact conditional theorem  
**Statement:** $C\not\equiv0,E_k\pmod p\implies \bigl(p\nmid s_e\land p\nmid(E_k-s_e)\bigr)$.  
**Hypotheses / scope:** $p$ prime, $p\mid B$, $e\ge1$, $2\le s_e\le E_k-2$.  
**Arithmetic derivation / reported evidence:** Combine the two exact base-prime collision equivalences.  
**Method / project relationship:** Formalization target explicitly stated in `LPFAffineCosetResidues.lean`; base-prime strict composite hits are excluded.  
**Source:** S01 §2

#### PR-057-021 — All-base-prime paired exemption

**Classification:** Universal exact conditional theorem  
**Statement:** $\operatorname{Avoid}_B(C,E_k)\implies \forall p\in\mathcal P(B),\; p\nmid s_e\land p\nmid(E_k-s_e)$.  
**Hypotheses / scope:** $B\ge2$, $e\ge1$, physical endpoints $s_e,E_k-s_e\ge2$.  
**Arithmetic derivation / reported evidence:** Apply the paired base-prime exclusion separately to each finite divisor prime of $B$.  
**Method / project relationship:** Universal affine support theorem for the P11-style base-wheel filter when its prime inventory is identified with the chosen base.  
**Source:** S01 §2

#### PR-057-022 — Paired coprimality from affine avoidance

**Classification:** Universal exact conditional theorem  
**Statement:** $\operatorname{Avoid}_B(C,E_k)\implies \gcd(s_e,B)=\gcd(E_k-s_e,B)=1$.  
**Hypotheses / scope:** $B\ge2$, $e\ge1$, $2\le s_e\le E_k-2$.  
**Arithmetic derivation / reported evidence:** Any gcd larger than one has a prime divisor in $\mathcal P(B)$, contradicting the all-base-prime paired exemption.  
**Method / project relationship:** Converts the affine residue filter into the exact base-wheel survivor predicate.  
**Source:** S01 §§1–2; arithmetic derivation

#### PR-057-023 — Full-period paired CRT product

**Classification:** Universal exact conditional theorem  
**Statement:** With $Q=\prod_{p\in\mathcal P(B)}p$, the number of residue classes $s\bmod Q$ satisfying $p\nmid s(E_k-s)$ for every $p\in\mathcal P(B)$ equals $\prod_{p\in\mathcal P(B)}(p-\nu_p(E_k))$.  
**Hypotheses / scope:** $B\ge2$, $E_k\in\mathbb Z$; $Q$ is squarefree because it contains each prime once.  
**Arithmetic derivation / reported evidence:** The Chinese remainder bijection identifies a residue modulo $Q$ with one residue modulo each distinct prime; each coordinate has $p-
u_p(E_k)$ admissible choices.  
**Method / project relationship:** Quantifies full-period base CRT capacity for the source-requested exact target-lattice comparisons.  
**Source:** S01 §§1–2 (base-wheel survivors and residue filter); arithmetic derivation

#### PR-057-024 — Square-cutoff paired primality certificate

**Classification:** Universal exact conditional theorem  
**Statement:** If $\gcd(s_e,B)=\gcd(E_k-s_e,B)=1$ and every prime $p\le\lfloor\sqrt{E_k}\rfloor$ divides $B$, then $s_e$ and $E_k-s_e$ are prime.  
**Hypotheses / scope:** $E_k\ge4$, $e\ge1$, and $2\le s_e\le E_k-2$.  
**Arithmetic derivation / reported evidence:** Every composite endpoint $n\le E_k$ possesses a prime divisor $p\le\lfloor\sqrt n\rfloor\le\lfloor\sqrt{E_k}\rfloor$, which would divide $B$ and that endpoint, contradicting coprimality.  
**Method / project relationship:** An exact universal conditional bridge from a sufficiently complete base wheel to a certified Goldbach pair.  
**Source:** S01 §§2,4 (affine base and direct survivor certificate); arithmetic derivation

#### PR-057-025 — Fourth/fifth Bonferroni bracketing

**Classification:** Universal exact conditional theorem  
**Statement:** $\mathcal T_4\le|U|\le\mathcal T_5$ for the union $U$ of any finite family of obstruction sets.  
**Hypotheses / scope:** All obstruction sets and the common universe are finite.  
**Arithmetic derivation / reported evidence:** The fourth/fifth residual identities differ from $|U|$ by sums of nonnegative binomial coefficients.  
**Method / project relationship:** Exact arithmetic capacity bounds for the source-requested phase-shifted owner Bonferroni analysis.  
**Source:** S01 §3

#### PR-057-026 — Base-survivor and tail-union decomposition

**Classification:** Universal exact conditional theorem  
**Statement:** $|H_{E_k,B}(W)\setminus U_{\mathcal Q}|=|H_{E_k,B}(W)|-|U_{\mathcal Q}|$.  
**Hypotheses / scope:** $W$ and $\mathcal Q$ finite, and $U_{\mathcal Q}\subseteq H_{E_k,B}(W)$ as defined.  
**Arithmetic derivation / reported evidence:** The disjoint union $H=(H\setminus U)\sqcup U$ gives $|H|=|H\setminus U|+|U|$.  
**Method / project relationship:** The exact base-versus-higher-prime distinction requested for extracting physical $\Delta_p$ and comparing survivor certificates.  
**Source:** S01 §§1,4

#### PR-057-027 — Conditional positive physical survivor margin

**Classification:** Universal exact conditional theorem  
**Statement:** $|U_{\mathcal Q}|<|H_{E_k,B}(W)|\implies |H_{E_k,B}(W)\setminus U_{\mathcal Q}|\ge1$. In particular, $\mathcal T_5<|H|$ suffices for this margin.  
**Hypotheses / scope:** $W$ and $\mathcal Q$ finite; $\mathcal T_5$ is formed from the proper higher-prime layers $T_p$ on this same universe.  
**Arithmetic derivation / reported evidence:** Use the exact base-tail cardinality decomposition and the fifth-order Bonferroni upper bound.  
**Method / project relationship:** An affirmative conditional Anti-Shield/Track C capacity gate, feeding `LPFDirectCertificate.lean` and `LPFCrtPrefixBound.lean`.  
**Source:** S01 §§3–4; arithmetic derivation

#### PR-057-028 — Independent finite congruence, Bonferroni and CRT regressions

**Classification:** Independently checked finite arithmetic  
**Statement:** Exact integer regression verified 21,924 affine tuples, 126 finite one-point owner-multiplicity patterns, and 220 full-period CRT product cases.  
**Hypotheses / scope:** Affine parameters $2\le B\le30$, $0\le M\le8$, $0\le C\le20$, $1\le e\le4$; Bonferroni families $1\le n\le6$; CRT prefix primes of $2,3,5,7$ and $0\le E_k\le54$.  
**Arithmetic derivation / reported evidence:** The Python integer checks used exact remainder, binomial-coefficient and exhaustive residue-class enumeration. Every tested equality and bracketing condition passed.  
**Method / project relationship:** Independent finite regression of derived arithmetic statements; the named 10^5 and 10^6 target-lattice runs remain source-identified comparison inputs.  
**Source:** S01 §§2–3 (theoretical configurations); independent arithmetic cross-check in this batch

## End-of-manifest completion and follow-through

- **Batch sequence:** records `PR-057-001` through `PR-057-028` close the 57-batch extraction sequence at the final manifest source.
- **Universal arithmetic:** the base-prime affine congruence and paired exemption hold for all eligible $M,B,e,C,E_k$, independent of the magnitudes of the two lattice runs. The finite CRT product and Bonferroni inequalities hold on every finite configuration matching their definitions.
- **Independent bounded arithmetic:** the finite regression record states explicit tested ranges and counts. It is a separate verification layer from historical run-sidecar evidence.
- **Requested next inputs:** the two named v3.1 `omc` and phase sidecars, the declared physical $K_{min}$ window convention, and the `LPFDirectCertificate`/`LPFCrtPrefixBound` signed quantity definitions will support the empirical discrepancy tables and Lean-adapter comparisons specified by §§1,3–4.
- **Next manifest batch:** none; Batch 057 is the final assigned batch.
