# Batch 011 — Verified Arithmetic and Theorem Records

**Project:** 5UP-MUR-Space / ProjectReview  
**Batch:** 011 of 057  
**Source date:** 2026-09-22  
**Source population:** 12 assigned LedgerLog source occurrences: 9 Markdown and 3 JSON; 117,809 bytes in the batch manifest.  
**Record standard:** Exact arithmetic, quantified hypotheses, source-reported Lean declarations and acceptance evidence, and finite results on expressly enumerated populations.  
**Evidence vocabulary:** *Arithmetic derivation* denotes a displayed mathematical argument; *source-reported formal* denotes a named Lean result and its archived build receipt; *source-reported finite* denotes arithmetic or enumerative data identified with the archived run.

## 1. Source register

| ID | Assigned LedgerLog source | Format |
|---|---|---|
| S01 | [5UP_FiberSpace_V8_2_Lean_Ideas_2026-09-22.json](https://drive.google.com/file/d/1rIr8L2cDi40yMzDEc5zmcTdS8pTonCZi/view) | JSON |
| S02 | [5UP_FiberSpace_V8_2_Lean_Map_2026-09-22.md](https://drive.google.com/file/d/1qJhu3ItPWsundfibjaSOXkLvXNfqYsfm/view) | MD |
| S03 | [5UP_UnitModular_StageII_Compiled_StageIII_V82_Started_2026-09-22.md](https://drive.google.com/file/d/10iXkeSunsnNOn0mD7IVIaaVGe5LwhYWx/view) | MD |
| S04 | [5UP_UnitModular_StageI_Freeze_Complete_StageII_Started_2026-09-22.md](https://drive.google.com/file/d/1-MLPLdujJATB8rOtpbuqmM5SAlv1yqF9/view) | MD |
| S05 | [5UP_UnitModular_StageI_Integration_Freeze_Checkpoint_2026-09-22.md](https://drive.google.com/file/d/1UrztKgPDvZ_RcctcUzaoWZ8COxIXc-xw/view) | MD |
| S06 | [5UP_LaneB_OwnerExponent_MUR_Idea_2026-09-22.json](https://drive.google.com/file/d/1h8adTnA49j2rLLKO-rB4qi3By3S1zZUs/view) | JSON |
| S07 | [5UP_LaneB_OwnerExponent_MUR_Lean_Plan_2026-09-22.md](https://drive.google.com/file/d/1iUBaL_ebQEQepExMqmoXFGjFiV_XVuEw/view) | MD |
| S08 | [5UP_MUR_Modular_Signature_Structural_Tangent_Checkpoint_2026-09-22.md](https://drive.google.com/file/d/1eCaZSZOcZsPi-4815zwOIxrhFbECUi7W/view) | MD |
| S09 | [5UP_MUR_Project_Status_Review_2026-09-22.md](https://drive.google.com/file/d/1QqXBNmt7fC4VJJhgIuLBsRiXSClZbLvf/view) | MD |
| S10 | [IDEA_5UP_UnitModular_MUR_FirstOwner_PIE_GateG_2026-09-22.json](https://drive.google.com/file/d/1KZusmonEu6hQv4PY5Cu7lTmFKrWB69HE/view) | JSON |
| S11 | [5UP_UnitModular_MUR_GateG_Compiled_Checkpoint_2026-09-22.md](https://drive.google.com/file/d/1FkNK67Dn3nQfD6lGMrtpS75aVMR-ZCS3/view) | MD |
| S12 | [5UP_MUR_OMC_Research_Checkpoint_2026-09-22(1)__lib-cf2eb3c6.md](https://drive.google.com/file/d/1Qa5RDWfXYFnWpHnyEcUuW7lVSybaTLz5/view) | MD |

## 2. Exact variable and carrier conventions

| Symbol | Definition and domain |
|---|---|
| \(N,n\) | Nonnegative integers; positive divisor domains are specified per result |
| \(B\) | Affine base, \(B\ge2\) |
| \(M_a,e,C\) | Affine core \(M_a\ge1\), exponent \(e\ge1\), residue \(0\le C<B\), with \(B\nmid M_a\) for canonical exact depth |
| \(Y\) | Affine carrier \(Y=N-C\) |
| \(p\) | Prime modulus or active physical odd-prime stage, as typed in each statement |
| \(E=2M\) | Even Goldbach target, integer midpoint \(M\) |
| \(R\) | Physical midpoint offset with endpoints \(x=M-R\), \(y=M+R\) |
| \(\Omega_M\) | `midpointParitySpace M`, the project-defined physical parity-valid offset carrier |
| \(S_p,N_p\) | Physical survivors before stage \(p\), and genuinely new physical first-owner hits at that stage |
| \(\nu_p\) | Number of distinct physical paired forbidden residue classes at active odd stage \(p\) |
| \(\Delta_p\) | Signed stage discrepancy \(pN_p-\nu_pS_p\) |
| \(A_{\rm phys},D_{\rm phys}\) | `physicalIdealMass`, `physicalSignedDiscrepancy` |
| \(s\) | Strict OMC prime source \(3\le s<M\), distinguished from physical stage \(p\) |
| \(c=E-s\) | Strict OMC complement |
| \(r\) | Prime first owner of a composite complement, \(r=\operatorname{lpf}(c)\) |
| \(K,G,U,D,W\) | Counts for strict OMC sources, prime complements, composite complements, midpoint diagonal, and unordered Goldbach pairs |
| \(H_r,R_t\) | Strict OMC first-owner histogram and remaining population after cutoff \(t\) |
| \(Q_d(n),r_d(n)\) | Full modular quotient \(\lfloor n/d\rfloor\) and remainder \(n\bmod d\) |
| \(V_n(b),L_e(n)\) | Exponent stack and exponent-level base fiber |

## 3. Affine coordinates, quotient depth and exponent-orbit theorems

### PR-011-001 — Canonical affine carrier reconstruction

**Classification:** Universal exact arithmetic. **Statement:** For \(N=M_aB^e+C\), with \(B\ge2\), \(M_a\ge1\), \(e\ge1\), \(0\le C<B\), one has \(N\bmod B=C\) and \(Y=N-C=M_aB^e\). **Proof:** \(B\mid M_aB^e\) and the Euclidean remainder of \(N\) is \(C\). **Scope:** Every stated affine representation. **Sources:** S01 `verified_core_identities.affine`; S02 §1.

### PR-011-002 — Quotient tower definition and exact evaluation

**Classification:** Universal exact arithmetic. **Statement:** For \(B\ge2\), \(Y\ge0\), and integer \(j\ge0\), the recursive base-\(B\) quotient coordinate is \(Q_B^{(j)}(Y)=\lfloor Y/B^j\rfloor\). If \(Y=M_aB^e\) and \(j\le e\), then \(Q_B^{(j)}(Y)=M_aB^{e-j}\). **Proof:** Integer division by powers of \(B\). **Scope:** All legal indices and affine carriers. **Sources:** S02 §1, Lane B.

### PR-011-003 — Zero-residual-prefix equivalence

**Classification:** Source-reported formal theorem and universal divisibility equivalence. **Statement:** Under the documented base/quotient definitions, \(\operatorname{ZeroResidualPrefix}(B,Y,k)\iff B^k\mid Y\). **Proof:** Every one of the first \(k\) recursive base-\(B\) remainders is zero exactly when successive division removes \(k\) full base factors. **Scope:** Nonnegative carrier, base \(B\ge2\), and eligible prefix depth \(k\). **Formal evidence:** S02 §§1,4; `ScaleDepthFromQuotients.lean` built at 8,955 jobs. **Sources:** S01–S02.

### PR-011-004 — Exact affine scale depth

**Classification:** Source-reported formal equivalence. **Statement:** For \(B\ge2\) and \(Y>0\), \(\operatorname{HasExactScaleDepth}(B,Y,e)\iff B^e\mid Y\ \land\ B^{e+1}\nmid Y\). **Proof:** The exact depth is the final base-power divisor of \(Y\) in its downward divisibility tower. **Scope:** All positive carriers and eligible depths. **Formal evidence:** `BasePowerScaleDepthEquiv.lean` at 8,956 jobs. **Sources:** S01–S02.

### PR-011-005 — Canonical affine core and depth

**Classification:** Universal exact arithmetic. **Statement:** If \(Y=M_aB^e\), \(B\ge2\), \(M_a>0\), and \(B\nmid M_a\), then \(B^e\mid Y\) and \(B^{e+1}\nmid Y\). **Proof:** Divisibility of \(M_aB^e\) by \(B^{e+1}\) is equivalent to divisibility of \(M_a\) by \(B\). **Scope:** Canonical affine forms. **Sources:** S01–S02 §1.

### PR-011-006 — Base-locked prime regime

**Classification:** Universal modular arithmetic; source-reported formal. **Statement:** For prime \(p\mid B\) and exponent \(e\ge1\), \(M_aB^e+C\equiv C\pmod p\). **Proof:** The base-power term is divisible by \(p\). **Scope:** All integer cores and offsets with stated divisibility. **Formal evidence:** `AffinePrimeRegimes.lean`, 8,957 jobs. **Sources:** S01–S02 §2.

### PR-011-007 — Core-locked prime regime

**Classification:** Universal modular arithmetic; source-reported formal. **Statement:** For prime \(p\nmid B\), \(p\mid M_a\), and \(e\ge1\), \(M_aB^e+C\equiv C\pmod p\). **Proof:** \(p\mid M_aB^e\). **Scope:** All specified affine data. **Formal evidence:** `AffinePrimeRegimes.lean`, 8,957 jobs. **Sources:** S01–S02 §2.

### PR-011-008 — Exponent-orbit residue equivalence

**Classification:** Universal finite-field equivalence; source-reported formal. **Statement:** Let \(p\) be prime, \(p\nmid B\), \(p\nmid M_a\), and \(T\) a target residue. In \(\mathrm{ZMod}\,p\),
\[
M_aB^e+C=T\quad\Longleftrightarrow\quad B^e=(T-C)M_a^{-1}.
\]
**Proof:** Multiply the first equation by the inverse of \(M_a\) in \(\mathrm{ZMod}\,p\). **Scope:** The exponent-orbit prime regime. **Formal evidence:** `AffineExponentResidues.lean`, 8,958 jobs. **Sources:** S01–S02 §2.

### PR-011-009 — Multiplicative-order periodicity of exponent hits

**Classification:** Universal conditional modular theorem; source-reported formal. **Statement:** Under PR-011-008, let \(d=\operatorname{orderOf}(B\bmod p)\). If exponent \(e_0\) satisfies \(M_aB^{e_0}+C\equiv T\pmod p\), then for every eligible exponent \(e\),
\[
M_aB^e+C\equiv T\pmod p\quad\Longleftrightarrow\quad e\equiv e_0\pmod d.
\]
**Proof:** Divide the two unit powers by \(B^{e_0}\); a power of a finite-group element is one precisely at exponents divisible by its order. **Scope:** Prime-modulus exponent orbits with a witnessed hit. **Formal evidence:** `AffineExponentPeriodicity.lean` 8,959 jobs; `AffineExponentOrder.lean` 8,960 jobs. **Sources:** S01–S02 §2.

### PR-011-010 — Quotient-band interval formula

**Classification:** Universal Euclidean-division identity; source-reported formal. **Statement:** For integers \(N\ge0\), \(q\ge1\), \(m\ge1\),
\[
\left\lfloor\frac Nm\right\rfloor=q\quad\Longleftrightarrow\quad
\left\lfloor\frac N{q+1}\right\rfloor+1\le m\le\left\lfloor\frac Nq\right\rfloor.
\]
**Proof:** Rewrite \(q\le N/m<q+1\) as \(N/(q+1)<m\le N/q\). **Scope:** All such positive quotient bands. **Formal evidence:** `FullModularQuotientBands.lean`, 8,961 jobs. **Sources:** S01–S02 §3.

### PR-011-011 — Quotient-band cardinality

**Classification:** Universal exact finite interval count. **Statement:** The number of positive integers \(m\) with \(\lfloor N/m\rfloor=q\) equals \(\lfloor N/q\rfloor-\lfloor N/(q+1)\rfloor\). **Proof:** Count the consecutive integer interval in PR-011-010. **Scope:** \(N\ge0\), \(q\ge1\). **Formal evidence:** `FullModularQuotientBands.lean`, 8,961 jobs. **Sources:** S01–S02 §3.

### PR-011-012 — Full modular state inside a quotient band

**Classification:** Universal exact arithmetic. **Statement:** If \(\lfloor N/m\rfloor=q\), then \((\lfloor N/m\rfloor,N\bmod m)=(q,N-qm)\). **Proof:** Apply \(N=qm+(N\bmod m)\). **Scope:** Every nonempty quotient band. **Sources:** S01–S02 §3.

### PR-011-013 — Top quotient band

**Classification:** Universal exact arithmetic. **Statement:** For \(N\ge1\) and \(N/2<m\le N\), \(\lfloor N/m\rfloor=1\) and the full modular state is \((1,N-m)\). **Proof:** Apply PR-011-010 and PR-011-012 at \(q=1\). **Scope:** All top-band divisors. **Sources:** S01–S02 §3.

## 4. First ownership and exponent-fiber arithmetic

### PR-011-014 — All-integer first-owner characterization

**Classification:** Universal arithmetic definition and uniqueness. **Statement:** For \(m\ge2\), an integer \(d\) satisfies
\[
\operatorname{IsFirstOwner}(m,d)\iff 2\le d\ \land\ d\mid m\ \land\ (\forall j,\ 2\le j<d\Rightarrow j\nmid m).
\]
Such \(d\) is unique and equals \(\operatorname{minFac}(m)\). **Proof:** Well-order the divisors of \(m\) from 2 upward. **Scope:** Every integer \(m\ge2\). **Formal evidence:** `FactorialFirstOwnerDefs`, `FactorialFirstOwnerExistence`; S07 §3. **Sources:** S06–S07.

### PR-011-015 — Primality of the first-owner label

**Classification:** Universal elementary arithmetic; source-reported formal. **Statement:** For \(m\ge2\), \(\operatorname{IsFirstOwner}(m,d)\Rightarrow d\) is prime. **Proof:** A proper divisor \(a\ge2\) of composite \(d\) would also divide \(m\), preceding its first owner. **Scope:** All owned integers. **Formal evidence:** S07 §3. **Sources:** S06–S07.

### PR-011-016 — Square-root coverage of composite integers

**Classification:** Universal prime-factor theorem; source-reported formal. **Statement:** Every composite \(m\ge4\) has \(d=\operatorname{minFac}(m)\) with \(d^2\le m\). **Proof:** Write \(m=du\), where \(d\le u\), and use \(u\ge d\). **Scope:** All composite positive integers. **Formal evidence:** `FactorialSqrtCoverage`. **Sources:** S06–S07 §3.

### PR-011-017 — Derived generators reconstruct standard primes

**Classification:** Source-reported formal finite-set identity. **Statement:** The derived all-integer first-owner generator construction satisfies
\[
G_{\mathrm{derived}}(n)=\{d\in\mathbb N:2\le d\le n,\operatorname{Prime}(d)\}.
\]
At the physical project cutoff, `derivedPrimeGenerators M = primeGenerators M`, and the corresponding odd sets agree. **Proof:** Low-stage owners and high-stage prime survivors partition the standard prime population. **Scope:** The stated finite generator domains. **Formal evidence:** `FactorialDerivedGenerators`, `FactorialPrimorialCRTAdapter`. **Sources:** S06–S07 §3.

### PR-011-018 — Low/high derived-prime product splitting

**Classification:** Source-reported formal finite-product identity. **Statement:** For the disjoint derived low-stage generator set and high-survivor prime set,
\[
\prod_{d\in G_{\mathrm{derived}}(n)}d
=\Big(\prod_{d\in G_{\mathrm{low}}(n)}d\Big)
 \Big(\prod_{d\in S_{\mathrm{surv}}(n)}d\Big).
\]
**Proof:** Product over a disjoint finite union factors multiplicatively. **Scope:** All finite bounds in the derived-generator construction. **Formal evidence:** `FactorialPrimorialFactorization`. **Sources:** S06–S07 §3.

### PR-011-019 — Exponent-stack and dual base-layer equivalence

**Classification:** Universal exact finite-set equivalence; source-reported formal. **Statement:** With \(V_n(b)=\{e\in[1,n]:b^e\mid n\}\) and \(L_e(n)=\{b\in[2,n]:b^e\mid n\}\), for \(2\le b\le n\), \(1\le e\le n\), one has \(e\in V_n(b)\iff b\in L_e(n)\). **Proof:** Both sides are the same divisibility predicate on the stated finite domains. **Scope:** The finite exponent-fiber carrier. **Formal evidence:** `ExponentFiber`. **Sources:** S06–S07 §4.

### PR-011-020 — Vertical downward divisibility closure

**Classification:** Universal exact arithmetic; source-reported formal. **Statement:** For \(b\ge2\), \(n>0\), and \(e\ge1\), \(b^{e+1}\mid n\Rightarrow b^e\mid n\); more generally \(b^k\mid n\) and \(1\le j\le k\) imply \(b^j\mid n\). **Proof:** \(b^k=b^jb^{k-j}\). **Scope:** All positive carriers. **Formal evidence:** `ExponentFiberInitialInterval`. **Sources:** S06–S07 §4.

### PR-011-021 — Exact vertical depth gives an initial stack interval

**Classification:** Universal conditional finite-set theorem; source-reported formal. **Statement:** If \(n>0\), \(b\ge2\), \(b^e\mid n\), and \(b^{e+1}\nmid n\), then \(V_n(b)=\{1,\ldots,e\}\) for \(e\ge1\) in the displayed finite-stack definition. **Proof:** PR-011-020 supplies levels \(1\) through \(e\); a larger level implies divisibility by \(b^{e+1}\). **Scope:** Every exact-depth fiber. **Formal evidence:** `ExponentFiberInitialInterval`. **Sources:** S06–S07 §4.

### PR-011-022 — Uniqueness of exact vertical depth

**Classification:** Universal conditional theorem. **Statement:** If \(n>0\), \(b\ge2\), and \(e,f\ge0\) both satisfy \(b^e\mid n\), \(b^{e+1}\nmid n\), and the corresponding condition for \(f\), then \(e=f\). **Proof:** For \(e<f\), \(b^{e+1}\mid b^f\mid n\), contradicting the exact-depth predicate; symmetry handles \(f<e\). **Scope:** Every positive carrier and base. **Sources:** S06–S07 §4.

### PR-011-023 — Horizontal owner-fiber disjointness

**Classification:** Source-reported formal finite-set theorem. **Statement:** For distinct first-owner labels \(d_1,d_2\), the corresponding enriched `ownerExponentFiber n d₁` and `ownerExponentFiber n d₂` are disjoint. **Proof:** An enriched point projects to an integer with a unique first owner by PR-011-014. **Scope:** Each fixed finite carrier \([2,n]\). **Formal evidence:** `OwnerExponentFiber`, `OwnerExponentFiberIncidence`. **Sources:** S06–S07 §5.

### PR-011-024 — Canonical owner embedding and cardinality

**Classification:** Source-reported formal injection. **Statement:** For a first-owned integer \(m\) at label \(d\), the enriched point \((m,(d,1))\) belongs to `ownerExponentFiber n d`; the map from the first-owner layer to the enriched layer is injective, so
\[
|\operatorname{firstOwnerLayer}(n,d)|\le |\operatorname{ownerExponentFiber}(n,d)|.
\]
**Proof:** \(d\mid m\) gives exponent level 1 and the state retains \(m\). **Scope:** Finite first-owner layers. **Formal evidence:** `OwnerExponentFiberIncidence`. **Sources:** S06–S07 §5.

### PR-011-025 — New physical hit has an endpoint first-owned at its stage

**Classification:** Source-reported formal conditional theorem. **Statement:** For an active odd physical prime stage \(p\), midpoint \(M\ge3\), and \(R\in\operatorname{stageNewHitsOdd}(M,p)\), one endpoint \(M-R\) or \(M+R\) satisfies `IsFirstOwner endpoint p`. **Proof:** New-hit membership includes a proper stage-\(p\) obstruction and survival through all earlier active stages; the first prime divisor of a composite endpoint is then \(p\). **Scope:** Proper physical paired new hits. **Formal evidence:** `LPFNewHitOwnerExponentBridge`. **Sources:** S06–S07 §6.

### PR-011-026 — New-hit injection into an owner–exponent fiber

**Classification:** Source-reported formal injection and bound. **Statement:** For \(M\ge3\) and active odd stage \(p\), the canonical obstructed-endpoint map embeds `stageNewHitsOdd M p` into `ownerExponentFiber (2*M) p`, giving
\[
|\operatorname{stageNewHitsOdd}(M,p)|\le |\operatorname{ownerExponentFiber}(2M,p)|.
\]
**Proof:** Choose the lower obstructed endpoint where applicable, and the upper endpoint otherwise; the chosen endpoint records \(R\) injectively for its side and stage. **Scope:** Active physical odd-stage new-hit sets. **Formal evidence:** `LPFNewHitOwnerExponentInjection`. **Sources:** S06–S07 §6.

### PR-011-027 — Earlier-stage witness for a prior hit

**Classification:** Source-reported formal existential theorem. **Statement:** If \(R\in\operatorname{stagePriorHitsOdd}(M,p)\), then there exists an active odd stage \(q<p\) obstructing the same physical pair. **Proof:** Prior-hit membership means current proper-hit membership together with membership in the union of earlier-stage proper hits. **Scope:** Active odd physical stages. **Formal evidence:** `LPFPriorHitOverlapClassification`. **Sources:** S06–S07 §7.

### PR-011-028 — Least earlier obstruction and endpoint ownership

**Classification:** Source-reported formal conditional theorem. **Statement:** Let \(R\) be a prior hit at active stage \(p\). The minimum earlier obstructing stage \(q_0\) satisfies \(q_0<p\); its canonical obstructed endpoint is first-owned at \(q_0\) and carries exponent level 1 at base \(q_0\). **Proof:** Well-order the finite set of earlier obstruction stages and apply first-owner uniqueness on the selected endpoint. **Scope:** The prior-hit physical carrier. **Formal evidence:** `LPFLeastEarlierOwnerBridge`. **Sources:** S06–S07 §8.

### PR-011-029 — Canonical current-endpoint minFac split

**Classification:** Source-reported formal exact dichotomy. **Statement:** For prior hit \(R\) at active stage \(p\), let \(x_R=\operatorname{canonicalObstructionEndpoint}(M,p,R)\). Then \(\operatorname{minFac}(x_R)\le p\), and the two branches are \(\operatorname{minFac}(x_R)<p\) and \(\operatorname{minFac}(x_R)=p\). **Proof:** \(p\mid x_R\) and \(\operatorname{minFac}\) is its least prime divisor. **Scope:** Proper current-stage prior hits. **Formal evidence:** `LPFPriorHitMinFacSplit`. **Sources:** S06–S07 §9.

### PR-011-030 — Same/cross prior-hit cardinal partition

**Classification:** Source-reported formal finite-set identity. **Statement:**
\[
\operatorname{stagePriorHitsOdd}(M,p)
=\operatorname{sameEndpointPriorHits}(M,p)\ \dot\cup\
\operatorname{crossEndpointPriorHits}(M,p),
\]
so \(|\operatorname{stagePriorHitsOdd}|=|\operatorname{sameEndpointPriorHits}|+|\operatorname{crossEndpointPriorHits}|\). **Proof:** PR-011-029 partitions the minimum prime factor into the two mutually exclusive cases. **Scope:** Each active odd stage. **Formal evidence:** `LPFPriorHitMinFacSplit`. **Sources:** S06–S07 §9.

### PR-011-031 — Same-endpoint tagged owner–exponent injection

**Classification:** Source-reported formal injection. **Statement:** Each same-endpoint prior hit \(R\) at stage \(p\) maps into a tagged owner–exponent state \((q,x_R,p,1)\), with \(q=\operatorname{minFac}(x_R)<p\). This induces an injection and the corresponding finite-cardinality inequality. **Proof:** The endpoint is divisible by \(p\), first-owned by \(q\), and the tagged state retains endpoint and stage. **Scope:** Same-endpoint prior hits. **Formal evidence:** `LPFPriorHitMinFacSplit` and S07 §9.4. **Sources:** S06–S07.

### PR-011-032 — Cross-endpoint prior owner lies on the opposite endpoint

**Classification:** Source-reported formal conditional theorem. **Statement:** For a cross-endpoint prior hit with \(\operatorname{minFac}(x_R)=p\), every earlier obstructing prime \(q<p\) divides the endpoint opposite the current canonical endpoint. **Proof:** The first-owner identity at \(p\) gives \(q\nmid x_R\); the prior-hit witness obstructs one of the two endpoints, hence the opposite one. **Scope:** Cross-endpoint prior hits. **Formal evidence:** S02 §1 reports `LPFCrossEndpointOwnerBridge` within the V8_2 physical compiled lane. **Sources:** S02; S07 §10 Gate B1 formulation.

## 5. Physical MUR and UnitModular Gate G identities

### PR-011-033 — Midpoint-pair additive reconstruction

**Classification:** Universal arithmetic. **Statement:** For even \(E=2M\) and an admissible integer offset \(R\), \((M-R)+(M+R)=E\). **Proof:** Cancellation of the symmetric offset. **Scope:** Every physical candidate with endpoints at least 2. **Sources:** S02 §§1,6; S09 §1; S11 §3.

### PR-011-034 — Physical proper-obstruction equivalence

**Classification:** Source-reported formal equivalence. **Statement:** At a derived active odd stage \(p\), the UnitModular `modularProperPaired` relation on \(R\in\Omega_M\) is equivalent to the existing `PairedObstructs` relation. Its branches use \(p\mid(M-R)\) with \(p<M-R\), or \(p\mid(M+R)\) with \(p<M+R\). **Proof:** Residue zero is equivalent to divisibility; the strict endpoint relation supplies the proper-factor condition. **Scope:** Active odd stages and physical parity-valid candidates. **Formal evidence:** `FiveUP.UnitModular.modularProperPaired_iff_existing`. **Sources:** S10–S11 §§3–4.

### PR-011-035 — Derived physical odd stages agree with installed stages

**Classification:** Source-reported formal set identity. **Statement:** `FiveUP.UnitModular.modularOddStages M = oddPrimeGenerators M` at the physical cutoff. **Proof:** Derived first-owner generator equivalence PR-011-017, followed by the same finite odd-stage restriction. **Scope:** The source's physical generator domain. **Formal evidence:** `modularOddStages_eq_existing`. **Sources:** S10–S11 §4; S06–S07 §3.

### PR-011-036 — Physical blocked/survivor complement

**Classification:** Source-reported formal exact set identity. **Statement:** With \(U_{<p}\) the union of proper hits at earlier active stages and \(S_p\) the set of physical survivors immediately before stage \(p\),
\[
U_{<p}=\Omega_M\setminus S_p,
\qquad |U_{<p}|+|S_p|=|\Omega_M|.
\]
Under the source's stage-2 parity convention \(|\Omega_M|=(M-1)/2\). **Proof:** Survivors are the offsets outside the earlier proper-hit union; count a finite set and its complement. **Scope:** The V8_2 physical parity carrier and active stages. **Sources:** S01–S02 §1.

### PR-011-037 — Physical first-owner set decomposition

**Classification:** Source-reported formal disjoint union. **Statement:** If \(U_{\le p}\) is the proper blocked union through stage \(p\),
\[
U_{\le p}=U_{<p}\ \dot\cup\ \operatorname{pairedFirstOwnerSet}(M,p),
\quad |U_{\le p}|=|U_{<p}|+N_p.
\]
**Proof:** A new hit belongs to the current proper hit set and survives all earlier stages; the conditions partition the enlarged union. **Scope:** Each active odd physical stage. **Sources:** S01–S02 §1.

### PR-011-038 — Modulo Stage G new/prior/endpoint partition

**Classification:** Source-reported formal exact cardinality. **Statement:** For each active odd stage \(p\) in the source's physical parity carrier, if `Raw_p`, `New_p`, `Prior_p`, and `End_p` are the adapter's respective raw, new, earlier-hit, and endpoint-equality finite sets, then
\[
|\mathrm{Raw}_p|=|\mathrm{New}_p|+|\mathrm{Prior}_p|+|\mathrm{End}_p|.
\]
**Proof:** The modular adapter partitions raw residue-zero hits according to proper new membership, proper earlier membership, and endpoint equality. **Scope:** Each active physical stage. **Formal evidence:** `modularRaw_eq_new_add_prior_add_endpoint`. **Sources:** S10–S11 §§4–5; S04 §1.

### PR-011-039 — Pairwise disjoint new-hit ownership across stages

**Classification:** Source-reported formal finite-set theorem. **Statement:** For distinct active stages \(p,q\), `modularNewHitsOdd M p` and `modularNewHitsOdd M q` are disjoint. **Proof:** Every properly blocked offset has a uniquely least active obstruction stage. **Scope:** The same fixed physical parity-valid candidate universe. **Formal evidence:** `modularNewHitsOdd_pairwiseDisjoint`. **Sources:** S10–S11 §§4–5.

### PR-011-040 — Blocked union equals first-owner disjoint sum

**Classification:** Source-reported formal exact finite-set theorem. **Statement:**
\[
\mathrm{Blocked}=igsqcup_{p\in\mathrm{Stages}}\mathrm{New}_p,
\qquad |\mathrm{Blocked}|=\sum_p|\mathrm{New}_p|.
\]
**Proof:** Assign each properly blocked offset to the least stage obstructing it; PR-011-039 supplies disjointness. **Scope:** The Gate G physical parity carrier. **Formal evidence:** `modularOwnedUnionOdd_eq_blocked`, `modularBlockedOdd_card_eq_sum_first_hits`. **Sources:** S10–S11 §§4–5.

### PR-011-041 — Raw-incidence conservation with overlap and endpoints

**Classification:** Source-reported formal exact counting identity. **Statement:**
\[
\boxed{\sum_p|\mathrm{Raw}_p|=|\mathrm{Blocked}|+\sum_p|\mathrm{Prior}_p|+\sum_p|\mathrm{End}_p|.}
\]
**Proof:** Sum PR-011-038 over active stages and apply PR-011-040. **Scope:** One fixed physical parity-valid universe, all active odd stages in the cited adapter. **Formal evidence:** `FiveUP.UnitModular.modularTotalRaw_eq_union_add_overlap_and_endpoint`; local 9,013-job build; reported theorem dependencies `[propext, choice, Quot.sound]`. **Sources:** S10–S11 §§2,5; S04 §1.

### PR-011-042 — Modular-to-physical stage incidence transport

**Classification:** Source-reported formal equivalence family. **Statement:** The UnitModular adapter identifies modular with physical before-stage survivor sets, strict hit sets, raw hit sets, new hit sets, prior hit sets, and endpoint-correction sets. **Proof:** Apply the derived-stage equality and identical physical obstruction predicates to each finite filter. **Scope:** The stages and carriers specified in the adapter. **Formal evidence:** `modularBeforeOdd_eq_survivorsBeforeOdd`, `modularStrictHitsOdd_eq_stageStrictHitsOdd`, `modularRawHitsOdd_eq_stageRawHitsOdd`, `modularNewHitsOdd_eq_stageNewHitsOdd`, `modularPriorHitsOdd_eq_stagePriorHitsOdd`, `modularEndpointCorrectionOdd_eq_existing`. **Sources:** S10–S11 §4.

### PR-011-043 — Signed stage recurrence

**Classification:** Universal exact stage accounting; source-reported formal telescope. **Statement:** At an odd stage \(p\), let \(S_{\mathrm{before}}\) and \(S_{\mathrm{after}}\) be finite survivor cardinalities, \(N_p=S_{\mathrm{before}}-S_{\mathrm{after}}\), and \(\Delta_p=pN_p-\nu_pS_{\mathrm{before}}\). Then
\[
pS_{\mathrm{after}}=(p-\nu_p)S_{\mathrm{before}}-\Delta_p.
\]
**Proof:** Substitute \(S_{\mathrm{after}}=S_{\mathrm{before}}-N_p\) and the definition of \(\Delta_p\). **Scope:** Every finite stage with these counts. **Sources:** S01–S02 §6; S10–S11 §5.

### PR-011-044 — Signed physical discrepancy transport

**Classification:** Source-reported formal equality. **Statement:** \(D_{\rm modular}(M)=D_{\rm phys}(M)\), using the adapter's exact stage discrepancy and corresponding active stage list. **Proof:** The physical/modular stage survivor and new-hit counts coincide at each stage, so their signed sums agree. **Scope:** The physical parity domain. **Formal evidence:** `modularStageDiscrepancy_eq_existing`, `modularPhysicalSignedDiscrepancy_eq_existing`; Stage I 9,013-job Gate G receipt. **Sources:** S10–S11 §§4–5; S04 §1.

### PR-011-045 — Exact physical Goldbach-cardinality telescope

**Classification:** Source-reported formal exact identity. **Statement:** For integer midpoint \(M\ge3\),
\[
|\operatorname{goldbachSet}(M)|=A_{\rm phys}(M)-D_{\rm phys}(M)
=A_{\rm phys}(M)-D_{\rm modular}(M).
\]
**Proof:** Apply the installed physical signed telescope and PR-011-044. **Scope:** The source's full parity-valid physical Goldbach carrier. **Formal evidence:** `modularPhysical_goldbach_card_eq_ideal_sub_discrepancy`. **Sources:** S01–S02 §6; S10–S11 §5.

### PR-011-046 — Conditional Goldbach positivity equivalence

**Classification:** Source-reported formal exact equivalence. **Statement:** For \(M\ge3\),
\[
|\operatorname{goldbachSet}(M)|>0
\quad\Longleftrightarrow\quad D_{\rm phys}(M)<A_{\rm phys}(M).
\]
**Proof:** Rearrange PR-011-045 using the order structure of the real numbers and finite cardinality positivity. **Scope:** Every midpoint in the installed physical theorem's domain. **Formal evidence:** `modularPhysical_goldbach_pos_iff` and `FiveUP.UnitModular.integration_goldbach_pos_iff`. **Sources:** S02 §6; S03; S10–S11 §4.

## 6. Full modular signatures, first collisions and OMC theorems

### PR-011-047 — Full modular quotient/remainder reconstruction

**Classification:** Universal Euclidean arithmetic. **Statement:** For \(n\ge0\), \(d\ge1\), define \(Q_d(n)=\lfloor n/d\rfloor\), \(r_d(n)=n\bmod d\). Then \(n=dQ_d(n)+r_d(n)\) and \(0\le r_d(n)<d\). **Proof:** Euclidean division. **Scope:** Every nonnegative integer and positive divisor base. **Sources:** S08 §2–3; S09 §1.

### PR-011-048 — Modular addition with exact carry

**Classification:** Universal Euclidean identity. **Statement:** For \(a,b\ge0\), \(d\ge1\),
\[
Q_d(a+b)=Q_d(a)+Q_d(b)+\left\lfloor\frac{r_d(a)+r_d(b)}d\right\rfloor,
\quad r_d(a+b)=(r_d(a)+r_d(b))\bmod d.
\]
**Proof:** Add the two quotient/remainder decompositions and normalize the remainder. **Scope:** All nonnegative inputs. **Sources:** S08 §3.1.

### PR-011-049 — Complementary subtraction with exact borrow

**Classification:** Universal Euclidean identity. **Statement:** For \(E\ge a\ge0\), \(d\ge1\),
\[
Q_d(E-a)=Q_d(E)-Q_d(a)-\mathbf1_{r_d(E)<r_d(a)},
\quad r_d(E-a)=(r_d(E)-r_d(a))\bmod d.
\]
**Proof:** Subtract Euclidean representations and use one borrow precisely when the first remainder is smaller. **Scope:** Every common indexed modulus. **Sources:** S08 §3.2.

### PR-011-050 — Modular multiplication quotient and residue

**Classification:** Universal Euclidean identity. **Statement:** Let \(a=dq_a+r_a\), \(b=dq_b+r_b\), with \(0\le r_a,r_b<d\). Then
\[
Q_d(ab)=dq_aq_b+q_ar_b+q_br_a+\left\lfloor\frac{r_ar_b}{d}\right\rfloor,
\quad r_d(ab)=(r_ar_b)\bmod d.
\]
**Proof:** Expand \((dq_a+r_a)(dq_b+r_b)\) and group multiples of \(d\). **Scope:** All nonnegative products and \(d\ge1\). **Sources:** S08 §3.3.

### PR-011-051 — Terminal signature, primality, and square-root criterion

**Classification:** Universal prime-divisor theorem. **Statement:** Every \(n\ge2\) has terminal entry \((Q_n(n),r_n(n))=(1,0)\). The number \(n\) is prime exactly when \(r_d(n)\ne0\) for every \(2\le d<n\); equivalently \(r_d(n)\ne0\) for every \(2\le d\le\lfloor\sqrt n\rfloor\). **Proof:** Prime divisibility characterization and the square-root factor bound. **Scope:** All integers \(n\ge2\). **Sources:** S08 §§2,3.4; S09 §2.

### PR-011-052 — Complementary residual-collision equivalence

**Classification:** Universal exact modular identity. **Statement:** For integers \(E\ge a\ge0\), \(b=E-a\), and \(d\ge2\),
\[
d\mid b\quad\Longleftrightarrow\quad r_d(a)=r_d(E).
\]
**Proof:** \(d\mid(E-a)\iff E\equiv a\pmod d\), equivalent to equality of the remainders. **Scope:** Every common divisor modulus. **Sources:** S08 §3.5.

### PR-011-053 — Composite complement and first residual collision

**Classification:** Universal exact factorization theorem. **Statement:** For \(b=E-a\ge2\), \(b\) is composite exactly when some \(d\), \(2\le d\le\lfloor\sqrt b\rfloor\), satisfies \(r_d(a)=r_d(E)\). For a composite \(b\), the least such \(d\) equals \(\operatorname{lpf}(b)\). **Proof:** Apply PR-011-052 and the least-prime-factor square-root property. **Scope:** Every complementary pair with \(b\ge2\). **Sources:** S08 §3.5; S09 §2.

### PR-011-054 — Target-dividing prime source localization

**Classification:** Universal exact prime-divisibility theorem. **Statement:** If prime \(q\mid E\) and \(a\) is prime, then \(q\mid(E-a)\iff a=q\). **Proof:** With \(q\mid E\), \(q\mid(E-a)\iff q\mid a\), and prime divisibility of prime \(a\) forces equality. **Scope:** All prime sources and target-dividing prime moduli. **Sources:** S08 §3.7; S09 §6.

### PR-011-055 — Parity quotient of paired odd endpoints

**Classification:** Universal exact arithmetic. **Statement:** If \(E=2M\), \(a=2u+1\), \(b=2v+1\) and \(a+b=E\), then \(u+v=M-1\). **Proof:** Divide \(2u+1+2v+1=2M\) by 2. **Scope:** All odd-odd representations of even integers. **Sources:** S08 §3.6.

### PR-011-056 — Strict OMC count and diagonal conservation

**Classification:** Universal exact finite-set identity. **Statement:** For even \(E=2M\ge10\), let \(P_E=\{s\text{ prime}:3\le s<M\}\), \(K=|P_E|\), \(G=\#\{s\in P_E:E-s\text{ prime}\}\), \(U=K-G\), and \(D=\mathbf1_{\operatorname{Prime}(M)}\). Then the number \(W\) of unordered Goldbach prime pairs equals
\[
W=D+G=D+K-U.
\]
**Proof:** A strict source \(s<M\) contributes exactly its partner pair; the midpoint contributes precisely the diagonal term \(D\). **Scope:** Strict non-diagonal OMC source orientation and separate diagonal at all even \(E\ge10\). **Sources:** S12 §1; S09 §4.

### PR-011-057 — Strict OMC least-owner histogram decomposition

**Classification:** Universal exact finite-set partition. **Statement:** For each prime \(r\), define \(H_r(E)=\#\{s\in P_E:E-s\text{ composite},\ \operatorname{lpf}(E-s)=r\}\). Then
\[
K(E)=G(E)+\sum_r H_r(E).
\]
**Proof:** Each eligible complement is prime or composite; each composite has one least prime factor. **Scope:** Every fixed even target \(E\ge10\), strict source-prime population. **Sources:** S12 §2; S09 §4.

### PR-011-058 — Residual owner-stage telescope

**Classification:** Universal exact finite-set identity. **Statement:** The strict OMC population remaining after owner cutoff \(t\) satisfies
\[
R_t(E)=K(E)-\sum_{r\le t}H_r(E)
       =G(E)+\sum_{r>t}H_r(E).
\]
**Proof:** Split PR-011-057's histogram at the cutoff \(t\). **Scope:** Every fixed even target, finite cutoff, and strict source-prime universe. **Sources:** S12 §2.

### PR-011-059 — First owner of a composite reflected complement

**Classification:** Universal factorization and modular identity. **Statement:** If \(s\in P_E\) and \(c=E-s\) is composite, then \(r=\operatorname{lpf}(c)\) is prime, \(r^2\le c\), \(c=r(c/r)\), and \(s\equiv E\pmod r\). **Proof:** Apply the least-prime-factor theorem to \(c\) and use \(r\mid E-s\). **Scope:** Every strict OMC composite complement. **Sources:** S12 §2; S08 §3.5.

## 7. Finite exact populations, named runs and formal receipts

### PR-011-060 — Full OMC owner cutoff for the 1,056-target census

**Classification:** Source-reported finite exact arithmetic. **Statement:** The `MUR_OMC_Full_Owner_Spectrum_v1` census contains 1,056 distinct even targets, with largest \(E=358{,}718\). Every strict complement has \(c\le358{,}715\), hence \(\lfloor\sqrt c\rfloor\le598\). Owner cutoff 601 includes every possible composite least-prime owner; consequently the archived enumeration satisfies \(R_{601}(E)=G(E)\) at all 1,056 target rows. **Proof:** \(598^2=357{,}604\le358{,}715<599^2=358{,}801\); PR-011-059 supplies the owner bound. **Scope:** Exactly the reported 1,056-target census. **Source-reported finite evidence:** S12 §§2,5, named spectrum/manifest tables.

### PR-011-061 — Full-owner census population conservation

**Classification:** Source-reported finite exact count. **Statement:** The reported census has 308 selected candidates, comprising 304 newly selected candidates and 4 reused source targets, with four matched control comparisons per candidate: \(308\times4=1{,}232\) comparisons. The reported 748 distinct controls and 308 distinct candidates form 1,056 distinct evaluated target values. **Proof:** Integer count identities \(304+4=308\), \(308\cdot4=1232\), \(748+308=1056\). **Scope:** `MUR_OMC_Full_Owner_Spectrum_v1`. **Sources:** S12 §§3,5.

### PR-011-062 — Wheel-census finite coverage arithmetic

**Classification:** Source-reported finite exact count. **Statement:** The even integers in the inclusive design interval \([280{,}000,360{,}000]\) number 40,001; the source reports 39,372 complete paired observations and 629 other positions in that interval, with \(39{,}372+629=40{,}001\). Of 314 evaluated CRT candidates, 308 entered matched comparisons, with six named candidates outside the complete paired-observation subset. **Proof:** Inclusive even-integer count \((360000-280000)/2+1=40001\), followed by the displayed exact partition counts. **Scope:** The source's named wheel and matched-control census, with its observed paired range. **Sources:** S12 §3.

### PR-011-063 — Selected hard target's owner and pair counts

**Classification:** Source-reported finite exact arithmetic. **Statement:** At \(E=345{,}502\), the archived ranker records \(K=15{,}733\), \(U=14{,}144\), \(G=1{,}589\), \(D=1\), \(W=1{,}590\), satisfying \(K=U+G\) and \(W=D+G\). Its owner fingerprint records 29,441 raw owner incidences on 14,144 obstructed layers, yielding 15,297 excess incidences. **Proof:** \(14144+1589=15733\), \(1+1589=1590\), \(29441-14144=15297\). **Scope:** This single target in the source-reported ranked and fingerprint runs. **Sources:** S12 §3.

### PR-011-064 — Five-case first-owner residual arithmetic

**Classification:** Source-reported finite exact count. **Statement:** The five enumerated pilot targets satisfy \(R_{43}=G+T_{>43}\) with the following integers:

| Target \(E\) | \(R_{43}\) | \(T_{>43}\) | \(G\) |
|---:|---:|---:|---:|
| 306,818 | 2,641 | 1,184 | 1,457 |
| 332,048 | 2,818 | 1,248 | 1,570 |
| 334,898 | 2,882 | 1,298 | 1,584 |
| 341,948 | 2,874 | 1,267 | 1,607 |
| 346,328 | 2,922 | 1,308 | 1,614 |

**Proof:** Exact integer addition in each row, using PR-011-058. **Scope:** Five source-identified pilot targets. **Sources:** S12 §4.

### PR-011-065 — Complete-spectrum seven-cutoff accounting

**Classification:** Source-reported finite validation. **Statement:** The final full-owner census records stage cutoffs \(7,11,13,17,43,101,601\). At every archived target the remaining population equals the total strict prime complements plus the still-unowned composite complements; at cutoff 601 the remaining strict population equals \(G\). The reported pairwise comparison table contains 1,232 matched rows. **Proof:** PR-011-058 and cutoff completeness PR-011-060, together with the source-reported spreadsheet/manifest checks. **Scope:** The named 1,056-target full-owner census. **Sources:** S12 §§3–5.

### PR-011-066 — Stage I Gate G build and freeze receipt

**Classification:** Source-reported bounded formal acceptance evidence. **Statement:** `UnitModularMURAdapter.lean` completed the local Gate G build at 9,013 jobs. The reported theorem `FiveUP.UnitModular.modularTotalRaw_eq_union_add_overlap_and_endpoint` lists dependencies `[propext, choice, Quot.sound]`. The later frozen source snapshot is recorded at `/home/js-one/5up_unitmodular_freezes/UnitModular_GateG_20260923T023525Z`, with its own successful 9,013-job build; the successful freeze followed the recorded Mathlib update to revision `2f3d8f63005779e9d708eb9adf3feca54aa24ceb`. **Scope:** These separate local September 22 Gate G and freeze receipts. **Sources:** S04 §1; S05 §1; S10–S11 §2.

### PR-011-067 — Stage II integration theorem acceptance

**Classification:** Source-reported bounded formal acceptance evidence. **Statement:** `UnitModularFiberSpaceIntegration.lean` completed the isolated local build at 9,014 jobs. Its four inspected declarations—`integration_stage_contract`, `integration_physical_contract`, `integration_pie_contract`, and `integration_goldbach_pos_iff`—report foundational dependencies `[propext, choice, Quot.sound]`. **Scope:** The reported `~/FiberSpace_GateG` Stage II branch build. **Sources:** S03 §Stage II.

### PR-011-068 — V8_2 affine lane acceptance register

**Classification:** Source-reported bounded formal acceptance evidence. **Statement:** The source's sequential targeted Lean receipts report `AffineScaleCore` 8,952; `RecursiveQuotientProcession` 8,954; `ScaleDepthFromQuotients` 8,955; `BasePowerScaleDepthEquiv` 8,956; `AffinePrimeRegimes` 8,957; `AffineExponentResidues` 8,958; `AffineExponentPeriodicity` 8,959; `AffineExponentOrder` 8,960; `FullModularQuotientBands` 8,961; `Scale5iBERBridge` 8,962 completed jobs. The source-reported axiom inspection lists foundational dependencies `propext`, `Classical.choice`, and `Quot.sound`. **Scope:** `Third Round/FiberSpace-Sept22_V8_2` as described in S01–S02. **Sources:** S01 `compiled_affine_lane`; S02 §4.

### PR-011-069 — Gate G source integrity receipt

**Classification:** Source-reported finite cryptographic file identity. **Statement:** The returned compiled Gate G module `UnitModularMURAdapter(1).lean` is identified by SHA-256 `26f8a5026b9fab895eefbcc91a84a63b470cd2eceff56ab964b3da5508180392`; the recorded source has 393 lines. **Scope:** The cited returned September 22 source snapshot. **Sources:** S03 §Primary kernel; S05 §2; S10 `files`; S11 §§2,7.

### PR-011-070 — Source-reported finite primorial and OMC audits

**Classification:** Source-reported finite validation receipts. **Statement:** S09 records a primorial phase-transfer audit of 93 targets and six mirror pairs, with five passing unit tests and zero reported mirror failures. S09 also identifies an 11D finite audit covering even \(E\le10^7\) and 51 separately selected outer-shell stress targets through \(E=10^{10}\). **Scope:** The source-named local test populations and configurations. **Source:** S09 §4.

---

## 8. Result and evidence register

**Result IDs:** `PR-011-001` through `PR-011-070`.  
**Universal arithmetic / finite-set identities:** affine quotient and scale depth; exponent orbit and quotient bands; first owners and exponent stacks; signed physical MUR, modular signature operations, residual collisions, and strict OMC owner telescopes.  
**Conditional theorems:** witnessed exponent-orbit congruence classes, endpoint-owner injections, and exact Goldbach positivity criterion under the declared carrier definitions.  
**Source-reported Lean evidence:** V8_2 affine lane through 8,962 jobs, UnitModular Stage I Gate G 9,013 jobs, Stage II integration 9,014 jobs.  
**Source-reported finite populations:** 1,056-target full owner census, 1,232 matched comparisons, five-pilot residual tables, named wheel and mirror audits.  
**Namespace discipline:** affine core \(M_a\), physical midpoint \(M\), physical stage \(p\), offset \(R\), OMC source \(s\), OMC owner \(r\), base \(B\), exponent \(e\), and the source-reported counted carrier appear in their specified contexts.
