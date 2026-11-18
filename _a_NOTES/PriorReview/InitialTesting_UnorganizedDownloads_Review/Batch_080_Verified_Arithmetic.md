# Batch 080 — Verified Arithmetic and Theorems

**Project:** 5UP–MUR–Space / FiberSpace
**Review intake:** `Unorganized Downloads` (separate from LedgerLog reviews)
**Batch scope:** Early MUR & UPRST, paired obstructions, correlated CRT surplus, and Goldbach-window reductions
**Reviewed on:** 2026-10-15
**Record namespace:** PR-080-###
**Source documents:** 16 (including two PDF documents, inspected visually and text-extracted)
**Records:** 48
**Source policy:** original Drive records left unchanged; all findings retain exact scope and assumptions.

## Executive mathematical synthesis

This batch reconnects the early 2026-September source mathematics to the October V69 receiving kernel. Four independent mathematical families emerged: **(1)** MUR zero-multiplicity and exact obstruction–redundancy bookkeeping; **(2)** paired CRT local collision/compensation and finite correction-product algebra; **(3)** geometric signed-mass and dual-extremal *conditional* receivers; and **(4)** prime-window tiling plus finite certificate verification.

The strongest universally valid source-level identities are

$$m_E(a)=0\iff\operatorname{Prime}(a)\land\operatorname{Prime}(E-a),$$
$$A_E+R_E=G_E+I_E,$$
$$R_E+B_E=I_E,\qquad G_E+B_E=A_E,$$
$$|\{0,E\bmod p\}|=\begin{cases}1,&p\mid E,\\2,&p\nmid E,\end{cases}$$
$$1-\frac2p=\left(1-\frac1{(p-1)^2}\right)\left(1-\frac1p\right)^2\quad(p\ge3\text{ prime}).$$

The MUR mathematical sources expressly separate exact identities from independent strict inequalities; the modern V69 capacity work supplies a complementary way to specify the required physical reserve. The exact identities hold for **every admissible integer**, including arbitrarily large targets. The closure consumers hold universally **under their explicit hypotheses**.

## Source register and custody

| Ref | Original source | Bytes | SHA-256 prefix |
|---|---|---:|---|
| S01 | [MUR.txt](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view) | 16,099 | `068dbdb167c62cdf` |
| S02 | [MUR2_0.txt](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view) | 24,264 | `ae6d2d41da77cfdd` |
| S03 | [MUR_Procession_Postulate.txt](https://drive.google.com/file/d/11vyLsJ9ZYR4UE6JoITRiSR_UkSc8yTmM/view) | 3,376 | `3932cc77f7ccdefa` |
| S04 | [DualExtremalGoldbach_Lean_Source.txt](https://drive.google.com/file/d/1b3gsmLaXMTz0EkVfvw83tWZQcG5sdxk0/view) | 10,124 | `bc56476d07f3ff93` |
| S05 | [Unified_Goldbach_UPRST_Lean4_Refined.txt](https://drive.google.com/file/d/14ze8ItQfzFRo7QYxrt1eRjCk_qHdh_6V/view) | 6,432 | `73a23eaf06c135a4` |
| S06 | [GoldbachStep1Conditional.lean](https://drive.google.com/file/d/1colzCUoz62-96PJQBSOCIdlzKoh6tng9/view) | 3,685 | `87e78aa0824d5433` |
| S07 | [Goldbach.lean](https://drive.google.com/file/d/1KIScD2-GqT93P2yZCl2nz6CXNh7p72bQ/view) | 8,180 | `7d128c60e71ef0b1` |
| S08 | [PairedObstruction.lean](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view) | 5,818 | `d5bc50d295621725` |
| S09 | [OverlapIdentity.lean](https://drive.google.com/file/d/1PWgTDch2885Ok_-LwkRXlNzzlCdd2F_c/view) | 1,692 | `01f69260dc4cd291` |
| S10 | [PairedBridge.lean](https://drive.google.com/file/d/107nv1-Q8YOZRExlv9usab7ziiejuqftR/view) | 3,567 | `9ebcb2d1c3fb9f4e` |
| S11 | [LocalSurplus.lean](https://drive.google.com/file/d/1x6RqGgry0Zjg-XAroY58_WpxEYdUjK91/view) | 6,980 | `d8f280b02ce2146d` |
| S12 | [SurplusReduction.lean](https://drive.google.com/file/d/1Rmem_fC3N3uqwDYs6EPTzQ7HSmfjNzE_/view) | 4,727 | `41836332db875328` |
| S13 | [CorrectionProduct.lean](https://drive.google.com/file/d/10igAbJ6TZVz2_S5s2j0kz0CopS4Bliuq/view) | 3,955 | `b41f428af3c5aa72` |
| S14 | [IncidenceIdentity (1).lean](https://drive.google.com/file/d/1npSqcFQhy-weWzZWvpt6B_qzsGasXp2m/view) | 5,155 | `69b7c28b81f536ef` |
| S15 | [Goldbach-Conditional-Reduction.pdf](https://drive.google.com/file/d/17MwHfn_mDQ6RHWg9vLO8SPaznFUU0cKD/view) | 45,737 | `af1125d9bbea62c6` |
| S16 | [Unified_Goldbach_UPRST_Formalization.pdf](https://drive.google.com/file/d/1Djhv4XrSjX3ad2AHtQODkSCB48Xalqet/view) | 21,116 | `3356123bccea384f` |

## Evidence taxonomy

- **Universal exact identity / equivalence:** proof uses finite arithmetic, Euclidean division, elementary primality, or pointwise counting, for every instance satisfying the stated domain.
- **Universal conditional theorem:** valid at every admissible target when the displayed hypotheses hold. The hypotheses are preserved as proof obligations.
- **Formal source dependency:** declaration and theorem provenance inspected directly in historical Lean text; current `lake build` acceptance is evaluated separately in the receiving kernel.
- **Source-corrected equality / definition / inference:** retains the earliest source framing and explicit corrected rule.
- **Fresh finite audit:** independently computed arithmetic conditions with precisely recorded target bounds.

## Numbered mathematical findings

### PR-080-001 — MUR half-domain

**Evidence:** Universal definition  
**Statement:** For even E≥6, A_E={odd a:3≤a≤E/2}. Its cardinality is floor((E−2)/4).  
**Proof / derivation:** Represent each a as 3+2i with i≥0; count the last admissible index.  
**5UP/FiberSpace relationship:** MUR physical candidate space; Track A midpoint window.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view)

### PR-080-002 — Mirror involution

**Evidence:** Universal exact identity  
**Statement:** For 0≤a≤E, σ_E(a)=E−a satisfies σ_E(σ_E(a))=a. Its even-target fixed point is E/2.  
**Proof / derivation:** Subtract twice in integers or natural numbers using a≤E.  
**5UP/FiberSpace relationship:** MUR mirror pair, V69 target-aligned carrier.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view)

### PR-080-003 — Even-target odd parity

**Evidence:** Universal exact identity  
**Statement:** For E even, a odd iff E−a odd; even a yields an even partner.  
**Proof / derivation:** Parity under subtraction modulo 2.  
**5UP/FiberSpace relationship:** Track A/F paired CRT restricted odd channel.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view)

### PR-080-004 — Proper prime obstruction

**Evidence:** Universal exact definition  
**Statement:** r properly obstructs x exactly when r is prime, r|x, and r<x.  
**Proof / derivation:** The strict inequality protects the prime self-divisor case.  
**5UP/FiberSpace relationship:** V69 LPF owner and Anti-Shield proper strike boundary.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S08](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view)

### PR-080-005 — Finite set-valued paired obstruction

**Evidence:** Universal exact definition  
**Statement:** O_E(a)={odd prime r: r properly divides a or E−a}; m_E(a)=|O_E(a)|.  
**Proof / derivation:** The set counts a prime obstructing both endpoints once.  
**5UP/FiberSpace relationship:** V69 owner-union and CRT resonance accounting.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view)

### PR-080-006 — Prime-pair zero-multiplicity bridge

**Evidence:** Universal exact equivalence  
**Statement:** For a∈A_E, m_E(a)=0 iff a and E−a are both primes.  
**Proof / derivation:** Every odd composite ≥9 has an odd proper prime factor; primes admit none.  
**5UP/FiberSpace relationship:** Goldbach witness = MUR physical uncovered candidate.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view), [S08](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view)

### PR-080-007 — Complement-as-union rays

**Evidence:** Universal exact identity  
**Statement:** Unobstructed A_E equals A_E minus the union of proper forward rays F_r and backward rays B_r over odd primes.  
**Proof / derivation:** One composite endpoint contributes its least prime factor to the proper ray union.  
**5UP/FiberSpace relationship:** 5UP shadow/void geometry, Track C owner incidence.  
**Original source:** [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view), [S08](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view)

### PR-080-008 — Prime-ray truncation

**Evidence:** Universal exact bound  
**Statement:** Every odd proper-prime ray contributing to A_E has r≤(E−3)/3.  
**Proof / derivation:** An odd composite endpoint x≤E−3 with factor r<x has odd cofactor at least 3.  
**5UP/FiberSpace relationship:** Track A finite strike depth and HPC ray cutoff.  
**Original source:** [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view)

### PR-080-009 — Local paired CRT collapse

**Evidence:** Universal exact residue count  
**Statement:** For odd prime r, forbidden residues for (a,E−a) are {0,E mod r}; there is one iff r|E and two otherwise.  
**Proof / derivation:** The two residue labels agree exactly when E≡0 (mod r).  
**5UP/FiberSpace relationship:** Track BC correlated local sieve density and V69 source phase.  
**Original source:** [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view), [S10](https://drive.google.com/file/d/107nv1-Q8YOZRExlv9usab7ziiejuqftR/view)

### PR-080-010 — Proper collapsed ray start

**Evidence:** Universal exact placement rule  
**Statement:** If odd prime r|E and E>2r, the collapsed obstruction can begin at a=r when a belongs to A_E.  
**Proof / derivation:** At a=r the partner E−r remains a proper multiple of r.  
**5UP/FiberSpace relationship:** Avoids source-era MUR overcount/undercount; V69 resonance K.  
**Original source:** [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view)

### PR-080-011 — Diagonal prime exception

**Evidence:** Universal exact boundary  
**Statement:** For E=2r and r an odd prime, a=r gives a genuine prime pair (r,r) and the prime r contributes zero proper obstruction.  
**Proof / derivation:** Both endpoints equal r; r<r is false.  
**5UP/FiberSpace relationship:** V69 diagonal classes and identical-prime species.  
**Original source:** [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view), [S08](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view)

### PR-080-012 — Pointwise redundancy identity

**Evidence:** Universal exact identity  
**Statement:** For every natural m: 1+max(m−1,0)=1_{m=0}+m.  
**Proof / derivation:** Separate cases m=0 and m≥1; natural subtraction is truncated.  
**5UP/FiberSpace relationship:** All-order overlap absorption, Track BC capacity.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S14](https://drive.google.com/file/d/1npSqcFQhy-weWzZWvpt6B_qzsGasXp2m/view)

### PR-080-013 — MUR incidence conservation

**Evidence:** Universal exact identity  
**Statement:** A_E+R_E=G_E+I_E, with I_E=Σm_E(a), R_E=Σmax(m_E(a)−1,0), G_E=#{m_E(a)=0}.  
**Proof / derivation:** Sum the pointwise redundancy identity over A_E.  
**5UP/FiberSpace relationship:** Exact physical telescope usable at every target.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view), [S14](https://drive.google.com/file/d/1npSqcFQhy-weWzZWvpt6B_qzsGasXp2m/view)

### PR-080-014 — Redundancy ownership reconciliation

**Evidence:** Universal exact identity  
**Statement:** R_E+B_E=I_E and G_E+B_E=A_E where B_E=#{a:m_E(a)≥1}.  
**Proof / derivation:** For each obstructed row, m=(m−1)+1.  
**5UP/FiberSpace relationship:** Shows the signed compensation is algebraic bookkeeping; target-independent lower reserve remains a separate input.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view)

### PR-080-015 — Signed obstruction conservation

**Evidence:** Universal exact identity  
**Statement:** As an integer equality, G_E=A_E−I_E+R_E.  
**Proof / derivation:** Transfer the balanced natural-number identity into ℤ.  
**5UP/FiberSpace relationship:** Signed physical discrepancy, Track F.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S14](https://drive.google.com/file/d/1npSqcFQhy-weWzZWvpt6B_qzsGasXp2m/view)

### PR-080-016 — Generic finite-incidence theorem

**Evidence:** Universal exact identity  
**Statement:** For any finite set S and m:S→ℕ, |S|+Σ(m−1)^+=#{m=0}+Σm.  
**Proof / derivation:** Termwise integer identity; no prime-specific hypothesis.  
**5UP/FiberSpace relationship:** Direct Lean `FiveUP.incidence_balance` and specialization.  
**Original source:** [S14](https://drive.google.com/file/d/1npSqcFQhy-weWzZWvpt6B_qzsGasXp2m/view)

### PR-080-017 — Source MUR clause separation

**Evidence:** Formal source dependency  
**Statement:** `MUR.txt` contains explicit declarations `axiom rho`, `axiom midpoint_band`, `axiom prefilter_yield`, confined to its heuristic section.  
**Proof / derivation:** Structural source inspection identifies the three axiom declarations.  
**5UP/FiberSpace relationship:** Keeps precise C0–C5 arithmetic independent from window heuristics C6–C7.  
**Original source:** [S01](https://drive.google.com/file/d/14DOXtjsmssbzQtmFf8X0sTAFNcCuiTAX/view), [S02](https://drive.google.com/file/d/1PuGLxvQA9oS1OCK7FzMtcGqQLYT2icpE/view)

### PR-080-018 — Tripartite procession geometries

**Evidence:** Definition and research relationship  
**Statement:** The early source separates Unit Procession, Procession of Squares, and modular/mirrored procession coordinates.  
**Proof / derivation:** These are different coordinate projections whose arithmetical equations can be compared at a shared target.  
**5UP/FiberSpace relationship:** Track A geometry, Track C owner, and MUR complement relation.  
**Original source:** [S03](https://drive.google.com/file/d/11vyLsJ9ZYR4UE6JoITRiSR_UkSc8yTmM/view)

### PR-080-019 — Abstract composite small obstruction

**Evidence:** Universal conditional theorem  
**Statement:** For x>1 composite, least prime factor minFac(x)≤⌊√x⌋, divides x properly.  
**Proof / derivation:** If every prime factor exceeded √x, a composite factorization would exceed x.  
**5UP/FiberSpace relationship:** Lean PairedObstruction and N² collapse.  
**Original source:** [S08](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view)

### PR-080-020 — General paired prime criterion

**Evidence:** Universal exact equivalence  
**Statement:** For endpoints L(t),U(t)>1, absence of any proper prime obstruction iff both endpoints are prime.  
**Proof / derivation:** Apply small-prime obstruction to each endpoint separately.  
**5UP/FiberSpace relationship:** One theorem covers Goldbach and twin-prime carrier geometries.  
**Original source:** [S08](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view)

### PR-080-021 — Goldbach mirrored offsets

**Evidence:** Universal exact coordinate identity  
**Statement:** For midpoint M and radius R with 0≤R<M, L=M−R and U=M+R sum to 2M.  
**Proof / derivation:** Direct arithmetic; require L≥2 and the appropriate parity for odd-prime endpoints.  
**5UP/FiberSpace relationship:** Track A window radii and K_min.  
**Original source:** [S08](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view), [S09](https://drive.google.com/file/d/1PWgTDch2885Ok_-LwkRXlNzzlCdd2F_c/view)

### PR-080-022 — Twin-prime offset specialization

**Evidence:** Universal exact conditional equivalence  
**Statement:** A pair (n,n+2), both >1, consists of primes iff neither endpoint has a proper prime obstruction.  
**Proof / derivation:** Instantiate the abstract L/U theorem with L=n and U=n+2.  
**5UP/FiberSpace relationship:** Shared 5UP owner geometry for twin-prime countercase research.  
**Original source:** [S08](https://drive.google.com/file/d/1LtvSeV86R5VHTcRqB3QqP2OxzMs5iESX/view)

### PR-080-023 — Goldbach Set / zero-obstruction overlap

**Evidence:** Universal conditional Lean theorem  
**Statement:** `OverlapIdentity` states the membership bridge between `UnitProgression.goldbachSet` and paired-obstruction zero multiplicity under its declared radius hypotheses.  
**Proof / derivation:** The proof unfolds the paired obstruction definition and endpoint bound.  
**5UP/FiberSpace relationship:** Cross-track set equivalence from Track A to Track BC.  
**Original source:** [S09](https://drive.google.com/file/d/1PWgTDch2885Ok_-LwkRXlNzzlCdd2F_c/view)

### PR-080-024 — Ordered finite prime-density telescope

**Evidence:** Universal exact algebra  
**Statement:** 1−Σ_{p in ordered P}[p^−1∏_{q<p}(1−q^−1)]=∏_{p in P}(1−p^−1), for finite ordered prime sets P.  
**Proof / derivation:** Induct by removing the least prime and factor the remaining terms.  
**5UP/FiberSpace relationship:** Historical Track B telescope, denominator-free product bridge.  
**Original source:** [S06](https://drive.google.com/file/d/1colzCUoz62-96PJQBSOCIdlzKoh6tng9/view), [S07](https://drive.google.com/file/d/1KIScD2-GqT93P2yZCl2nz6CXNh7p72bQ/view)

### PR-080-025 — Positive finite survival product

**Evidence:** Universal exact inequality  
**Statement:** For any finite set of primes p≥2, ∏(1−1/p)>0.  
**Proof / derivation:** Every factor is strictly positive and a finite product preserves positivity.  
**5UP/FiberSpace relationship:** Source floor lower bound for `convergentGoldbachLimit`.  
**Original source:** [S07](https://drive.google.com/file/d/1KIScD2-GqT93P2yZCl2nz6CXNh7p72bQ/view)

### PR-080-026 — Conditional first Goldbach bridge

**Evidence:** Universal conditional theorem  
**Statement:** If `convergentGoldbachLimit(k)≤card(goldbachSet k)` and k≥2, positive finite survival gives card(goldbachSet k)>0.  
**Proof / derivation:** The positive limit is k times the square of the nonzero survival product.  
**5UP/FiberSpace relationship:** Lean `goldbach_verified_conditional`; V69 receiving certificate analogy.  
**Original source:** [S06](https://drive.google.com/file/d/1colzCUoz62-96PJQBSOCIdlzKoh6tng9/view), [S07](https://drive.google.com/file/d/1KIScD2-GqT93P2yZCl2nz6CXNh7p72bQ/view)

### PR-080-027 — Correlated local factor

**Evidence:** Universal exact residue formula  
**Statement:** At prime p: c_p(k)=1−1/p if p|2k, and c_p(k)=1−2/p otherwise.  
**Proof / derivation:** CRT has one or two distinct forbidden residues modulo p.  
**5UP/FiberSpace relationship:** PairedBridge local correction; V69 physical phase model.  
**Original source:** [S10](https://drive.google.com/file/d/107nv1-Q8YOZRExlv9usab7ziiejuqftR/view)

### PR-080-028 — Special prime two

**Evidence:** Universal exact factor  
**Statement:** For Goldbach target E=2k, c_2(k)=1/2.  
**Proof / derivation:** The two endpoint residues coincide modulo 2.  
**5UP/FiberSpace relationship:** Odd-candidate channel and baseline product.  
**Original source:** [S10](https://drive.google.com/file/d/107nv1-Q8YOZRExlv9usab7ziiejuqftR/view), [S11](https://drive.google.com/file/d/1x6RqGgry0Zjg-XAroY58_WpxEYdUjK91/view)

### PR-080-029 — Signed CRT discrepancy

**Evidence:** Universal exact definition  
**Statement:** Defect(k)=CorrelatedMain(k)−card(goldbachSet k).  
**Proof / derivation:** A signed finite-placement discrepancy with fully specified target.  
**5UP/FiberSpace relationship:** FiberSpace physical D(M) comparison; distinguish exact finite placement from mean local density.  
**Original source:** [S10](https://drive.google.com/file/d/107nv1-Q8YOZRExlv9usab7ziiejuqftR/view)

### PR-080-030 — 13/10 surplus and defect retention

**Evidence:** Universal conditional theorem  
**Statement:** If 13L≤10Main and 13Defect≤3Main, then L≤card(goldbachSet k).  
**Proof / derivation:** From Defect=Main−card, rearrange to 10Main≤13card; chain inequalities.  
**5UP/FiberSpace relationship:** PairedBridge quantitative closure gate.  
**Original source:** [S10](https://drive.google.com/file/d/107nv1-Q8YOZRExlv9usab7ziiejuqftR/view)

### PR-080-031 — Odd-prime correction factor

**Evidence:** Universal exact identity  
**Statement:** For p≥3: (1−2/p)=(1−1/(p−1)^2)(1−1/p)^2.  
**Proof / derivation:** Expand both sides over rational numbers.  
**5UP/FiberSpace relationship:** Track B paired-vs-independent CRT correction.  
**Original source:** [S11](https://drive.google.com/file/d/1x6RqGgry0Zjg-XAroY58_WpxEYdUjK91/view)

### PR-080-032 — Prime-two correction factor

**Evidence:** Universal exact identity  
**Statement:** For p=2: c_baseline=(1/2)=2·(1−1/2)^2.  
**Proof / derivation:** Direct rational computation.  
**5UP/FiberSpace relationship:** Parity-selected source mass normalization.  
**Original source:** [S11](https://drive.google.com/file/d/1x6RqGgry0Zjg-XAroY58_WpxEYdUjK91/view)

### PR-080-033 — Collision improves local surviving fraction

**Evidence:** Universal exact bound  
**Statement:** For any prime p≥2, correlated factor c_p(k)≥baseline factor b_p, where b_2=1/2 and b_p=1−2/p for odd p.  
**Proof / derivation:** A residue collision changes two forbidden classes to one.  
**5UP/FiberSpace relationship:** Track C resonance gives positive local credit.  
**Original source:** [S11](https://drive.google.com/file/d/1x6RqGgry0Zjg-XAroY58_WpxEYdUjK91/view)

### PR-080-034 — Finite correlated-product comparison

**Evidence:** Universal exact inequality  
**Statement:** The finite product of baseline factors is ≤ the product of target-correlated factors when factors are nonnegative.  
**Proof / derivation:** Multiply factorwise inequalities with nonnegative products.  
**5UP/FiberSpace relationship:** Track B density lower envelope feeding V69 source floor.  
**Original source:** [S11](https://drive.google.com/file/d/1x6RqGgry0Zjg-XAroY58_WpxEYdUjK91/view)

### PR-080-035 — Independent square product

**Evidence:** Universal exact identity  
**Statement:** ∏_{p∈P}(1−1/p)^2=[∏_{p∈P}(1−1/p)]² for any finite P.  
**Proof / derivation:** Commutative product algebra.  
**5UP/FiberSpace relationship:** Historical density factor decomposition.  
**Original source:** [S12](https://drive.google.com/file/d/1Rmem_fC3N3uqwDYs6EPTzQ7HSmfjNzE_/view)

### PR-080-036 — Correction-product surplus gate

**Evidence:** Universal conditional theorem  
**Statement:** `SurplusReduction` reduces the desired correlated-surplus inequality to an explicit finite correction-product lower bound on `localCorrectionProduct(k)`.  
**Proof / derivation:** Substitute factorization of baseline density, use main-term cardinality and product comparison.  
**5UP/FiberSpace relationship:** Alternative Track BC proof obligation to V69E physical floor.  
**Original source:** [S12](https://drive.google.com/file/d/1Rmem_fC3N3uqwDYs6EPTzQ7HSmfjNzE_/view)

### PR-080-037 — Finite product union lower bound

**Evidence:** Universal exact inequality  
**Statement:** For 0≤u_i≤1, ∏(1−u_i)≥1−Σu_i for every finite family.  
**Proof / derivation:** Induct: (1−u)(1−v)≥1−u−v because uv≥0.  
**5UP/FiberSpace relationship:** CorrectionProduct lower bound; first Bonferroni stage.  
**Original source:** [S13](https://drive.google.com/file/d/10igAbJ6TZVz2_S5s2j0kz0CopS4Bliuq/view)

### PR-080-038 — Correction-product explicit lower bound

**Evidence:** Universal conditional theorem  
**Statement:** The odd-prime correction product is bounded below by 1 minus the sum of penalties 1/(p−1)^2, multiplied by the special p=2 contribution.  
**Proof / derivation:** Apply finite product union bound to odd correction factors.  
**5UP/FiberSpace relationship:** Historical Track B numerical alternative to local CRT product.  
**Original source:** [S13](https://drive.google.com/file/d/10igAbJ6TZVz2_S5s2j0kz0CopS4Bliuq/view)

### PR-080-039 — Dual-extremal residual algebra

**Evidence:** Universal exact identity  
**Statement:** For a listed prime pair (p,q) the source residual vanishes exactly when p+q equals the target; the associated gap is q−p in its ordered convention.  
**Proof / derivation:** Expand the definitions of represented target and residual.  
**5UP/FiberSpace relationship:** Midpoint-first / endpoint-first geometry and target transport.  
**Original source:** [S04](https://drive.google.com/file/d/1b3gsmLaXMTz0EkVfvw83tWZQcG5sdxk0/view)

### PR-080-040 — Dual approach assumed postulate

**Evidence:** Formal source dependency  
**Statement:** The source declares `axiom dualApproachPostulate : DualApproachPostulate` and derives downstream existence theorems from it.  
**Proof / derivation:** Trace the declared axiom and theorem consumers.  
**5UP/FiberSpace relationship:** Provides an explicit alternate closure interface for later proof replacement.  
**Original source:** [S04](https://drive.google.com/file/d/1b3gsmLaXMTz0EkVfvw83tWZQcG5sdxk0/view)

### PR-080-041 — UPRST signed geometric mass

**Evidence:** Universal exact definition  
**Statement:** L_w(E,α)=Σ_{a∈A_E}χ(a)χ(E−a)[owner(a)owner(E−a)]^{−α}; residualMass=L_w−GoldbachMass.  
**Proof / derivation:** Definitions of parity charge, LPF owner, and geometric weight.  
**5UP/FiberSpace relationship:** Track F signed mass and LPF canopy hypothesis.  
**Original source:** [S05](https://drive.google.com/file/d/14ze8ItQfzFRo7QYxrt1eRjCk_qHdh_6V/view), [S16](https://drive.google.com/file/d/1Djhv4XrSjX3ad2AHtQODkSCB48Xalqet/view)

### PR-080-042 — UPRST parity-barrier consumer

**Evidence:** Universal conditional theorem  
**Statement:** If L_w(E,α)>0 and residualMass(E,α)≤0, then a prime pair sums to E.  
**Proof / derivation:** GoldbachMass=L_w−residualMass>0, so its finite Goldbach candidate set has a witness.  
**5UP/FiberSpace relationship:** An alternate certificate consumer to V69D.  
**Original source:** [S05](https://drive.google.com/file/d/14ze8ItQfzFRo7QYxrt1eRjCk_qHdh_6V/view), [S16](https://drive.google.com/file/d/1Djhv4XrSjX3ad2AHtQODkSCB48Xalqet/view)

### PR-080-043 — Window Goldbach predicate

**Evidence:** Universal exact definition  
**Statement:** WindowGood(P) means every even t in (P,P+P^0.525] has two odd prime summands.  
**Proof / derivation:** Each fixed window contains finitely many even targets.  
**5UP/FiberSpace relationship:** Finite certificate interface and Batch 079 archive.  
**Original source:** [S15](https://drive.google.com/file/d/17MwHfn_mDQ6RHWg9vLO8SPaznFUU0cKD/view)

### PR-080-044 — BHP prime-window tiling

**Evidence:** Universal conditional theorem  
**Statement:** Given eventual prime gaps bounded by P^0.525, every sufficiently large even t lies in a prime-anchored window.  
**Proof / derivation:** Select the greatest prime P<t; the next prime supplied by the gap theorem lies at least t.  
**5UP/FiberSpace relationship:** Factorial/primorial anchor analogue and window coverage.  
**Original source:** [S15](https://drive.google.com/file/d/17MwHfn_mDQ6RHWg9vLO8SPaznFUU0cKD/view)

### PR-080-045 — Window coverage reduction

**Evidence:** Universal conditional theorem  
**Statement:** If every sufficiently large even t lies in some prime window, and every such window is WindowGood, then Goldbach holds above that threshold.  
**Proof / derivation:** Pick the covering P and apply WindowGood(P) to t.  
**5UP/FiberSpace relationship:** Exact finite-to-global gate; independent stage transfer or all-window certificate needed.  
**Original source:** [S15](https://drive.google.com/file/d/17MwHfn_mDQ6RHWg9vLO8SPaznFUU0cKD/view)

### PR-080-046 — Fixed-target primality decidability

**Evidence:** Universal exact computability  
**Statement:** For each fixed even t, enumerating odd p≤t/2 and testing p and t−p decides whether the odd Goldbach predicate holds.  
**Proof / derivation:** The range is finite and primality is decidable.  
**5UP/FiberSpace relationship:** Lean finite witness checking and external certificate replay.  
**Original source:** [S15](https://drive.google.com/file/d/17MwHfn_mDQ6RHWg9vLO8SPaznFUU0cKD/view)

### PR-080-047 — Complement index reverse pitfall

**Evidence:** Source-corrected equality  
**Statement:** Purely index-reversing the same prime mask pairs an entry with itself; the informative complement uses t−p, then checks primality of the reflected value.  
**Proof / derivation:** If u=N+1−w, reversal returns U[w], an identity.  
**5UP/FiberSpace relationship:** Protects MUR/OMC mirror-array implementation.  
**Original source:** [S15](https://drive.google.com/file/d/17MwHfn_mDQ6RHWg9vLO8SPaznFUU0cKD/view)

### PR-080-048 — Parity mass versus physical certificate

**Evidence:** Cross-track inference  
**Statement:** The UPRST residual-mass and V69 bilateral-capacity consumers both derive a positive witness count from a signed independent margin, with different weightings.  
**Proof / derivation:** UPRST uses weighted signed terms; V69 uses exact physical sector populations. The transfer requires explicit normalization and carrier-map lemmas.  
**5UP/FiberSpace relationship:** Prioritize V69 owner-aligned integer certificate; preserve UPRST as alternative weighting.  
**Original source:** [S05](https://drive.google.com/file/d/14ze8ItQfzFRo7QYxrt1eRjCk_qHdh_6V/view), [S10](https://drive.google.com/file/d/107nv1-Q8YOZRExlv9usab7ziiejuqftR/view), [S16](https://drive.google.com/file/d/1Djhv4XrSjX3ad2AHtQODkSCB48Xalqet/view)

## Formal acceptance and theorem dependency map

| Historical component | Mathematically available | Receiving-kernel next action |
|---|---|---|
| MUR C0–C5 / `IncidenceIdentity` | Universal counting / properness identities | Reuse one canonical proper-obstruction predicate and check exact theorem type |
| MUR C6–C7 | Explicit heuristic/axiom clauses in older `MUR.txt` | Keep in exploratory modules; derive physical bounds from independent arguments |
| `DualExtremalGoldbach` | Residual/gap identities, axiom-declared existence consumer | Isolate the postulate as a named hypothesis and compare with V69D all-target gate |
| `Goldbach`, `PairedBridge` | Ordered product telescope, correlated-main/defect conditional inequalities | Align candidate cardinalities with the V69 physical Q* carrier |
| `LocalSurplus`, `CorrectionProduct` | Exact local CRT factorization and finite product bounds | Turn phase-averaged lower factors into placed interval lower bounds |
| UPRST signed-mass receiver | Goldbach witness from a positive signed weighted margin | Test signed-mass normalization against V69 PP/PS/SP/SS sector ledger |
| Prime-window reduction PDF | BHP-conditional tiling and all-window implication | Preserve complete finite certificates and develop an independent all-window continuation |

### Preferred V69 integration

Let `Q*`, `H`, `B*`, `J`, and `G` retain the precise Oct15 V69 definitions. The established bilateral accounting is:

$$G+H+B^*=|Q^*|+J.$$

An independent integer certificate of the form

$$q_{\mathrm{floor}}(M,z)+j_{\mathrm{floor}}(M,z)\ge b_{\mathrm{cap}}(M,z)+1$$

with **separately justified** $q_{\mathrm{floor}}\le|Q^*|$, $j_{\mathrm{floor}}\le J$, and $H+B^*\le b_{\mathrm{cap}}$ yields $G\ge1$. Historical C4 collapsed-ray guards, local paired-CRT corrections, and pointwise first ownership are directly useful for constructing those inequalities.

## Fresh arithmetic audits

**Primary audit:** 4,003,992 checks PASS across 1,998 even targets, E=6..4,000; 999,000 physical pairs; zero failures. Includes 999 diagonal cases and 189,542 resonant-proper positions.

**Secondary audit:** 438,846 checks PASS over 39,800 trial-division pairs; exact two-class CRT enumeration, rational local correction identities, and integer-root boundaries; zero failures.

**Combined fresh checks:** 4,442,838 / 4,442,838 PASS.

The tests deliberately reconstruct their own prime predicates, factor sets, and integer interval boundaries. They document finite evidence independently from the 2026 historical source claims.

## Direct recommendations for the next batch and Sol

1. **Unify C4 properly:** canonicalize the collapsed residue ray when p|E, including the initial a=p incidence for E>2p and the prime diagonal E=2p.
2. **Promote `FiveUP.incidence_balance`:** use this generic finite theorem for both the source MUR half-domain and the V69 owner-aligned carrier, keeping carrier-map assumptions explicit.
3. **Use correlated CRT factors as baseline inputs:** combine finite products with exact phase remainder terms in the V69E placement-sensitive envelope.
4. **Keep source-floor and defect gates separate:** make the distinction between `CorrelatedMain` and actual Goldbach cardinality explicit and supply independently established bounds.
5. **Audit early Lean on the receiving V69 toolchain:** preserve module namespaces, `#print axioms`, and exact declaration types; source-level analysis here is recorded as historical source analysis.
6. **Proceed into additional Unorganized Downloads PDFs and Lean revisions:** target early `LocalSurplus`, threshold/correction revisions, and adversarial reviews in Batch 081.

## Research custody and reproducibility

- 16 original source files retained with Drive IDs and SHA-256 hashes.
- The review scripts run from locally downloaded source copies and generate independent arithmetic audit JSON.
- The PDF files were inspected by page rendering and by layout-aware text extraction.
- The audit archive contains the source registry, record index, independently executable test scripts, and immutable run JSON.
- No Drive research source, Lean source, or previously archived LedgerLog report was altered.
