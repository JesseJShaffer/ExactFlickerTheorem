# Batch 004 — Verified Arithmetic and Theorems

**Project:** 5UP ProjectReview  
**Batch:** 004 / 057  
**Source directory and dates:** `LedgerLog/2026-09-15/`  
**Assigned sources:** 12 Markdown records, 61,276 catalogued bytes  
**Scope:** Exact universal arithmetic, conditional general theorems, exact finite certificates, and source-reported bounded validations

## Source register

| ID | Assigned source | Direct source |
|---|---|---|
| S01 | `Astra-Step9-Research-Plan-v1-2026-09-15__lib-5326ddd8.md` | [Drive](https://drive.google.com/file/d/1XFtPteHi-aOGEVw1Wvto_8Nxbs7krffZ/view) |
| S02 | `2026-09-15__README_v1(4)__lib-8407c26e.md` | [Drive](https://drive.google.com/file/d/1s7oqHyrQZWPUztXxFGK4Iq3xDLmIsjv0/view) |
| S03 | `2026-09-15__VALIDATION_v1(1)__lib-374a8d79.md` | [Drive](https://drive.google.com/file/d/1i-rRySMnxEC0hQBV7mMHUr1e3tmh8ZxH/view) |
| S04 | `Astra-Step9-Review-v1-2026-09-15__lib-3f471e6d.md` | [Drive](https://drive.google.com/file/d/1s_EpMnYVCzJ_i4h6nRaI9XJYZzV2O7Wz/view) |
| S05 | `Lean_Midpoint_Parity_Rebase_Recommendations_2026-09-15__lib-564411e0.md` | [Drive](https://drive.google.com/file/d/127dpOLuNYmGGZE6bHXyBD6fp1thtBRPO/view) |
| S06 | `5UP_MUR_Current_Conversation_Archive_2026-09-15__lib-847e1264.md` | [Drive](https://drive.google.com/file/d/10cbNhVuuTqjehZfuhpK4ixsSPPSBGweT/view) |
| S07 | `Lean_Square_Cutoff_Sanity_HardCase_Split_2026-09-15__lib-c6d56d8d.md` | [Drive](https://drive.google.com/file/d/1qpTV_0alHTPd57N5s7p-gJ3B_fsty8Vf/view) |
| S08 | `Lean_Prime_Source_Mirror_NoCoalescence_2026-09-15__lib-ffb74ff1.md` | [Drive](https://drive.google.com/file/d/1nWsacSZkvS4NcInJ1X09ZvxEBcDowx5V/view) |
| S09 | `Lean_Even_Odd_Signature_Two_Layer_2026-09-15__lib-fd3355c0.md` | [Drive](https://drive.google.com/file/d/1yFiaNA-09w7ue7ORAmmxA9s8YIj_4hwC/view) |
| S10 | `Lean_Prime_Source_Cover_Multiplicity_2026-09-15__lib-c2c607e8.md` | [Drive](https://drive.google.com/file/d/1IJsAnjjhDu6YgNfi7BUqZbccpFylL6pa/view) |
| S11 | `Lean_Single_Active_Owner_Square_Projection_2026-09-15__lib-57be2f04.md` | [Drive](https://drive.google.com/file/d/1WSWr4AIaTLpTs9gzS122fSxSx29S3jmx/view) |
| S12 | `Lean_M1_Terminal_Chain_Affine_Transport_2026-09-15__lib-692febe3.md` | [Drive](https://drive.google.com/file/d/135t_RCzflkeiVKthj-v1C1HOTbB27MDk/view) |

**Evidence convention:** “Exact arithmetic” records a derivation valid on its quantified domain. “Conditional theorem” includes every antecedent in the displayed statement. “Finite reported result” reproduces the source's specified carrier, counts, and validation method. The Lean filenames in these September 15 recommendation files identify the proposed formalization interfaces; their mathematical conclusions are stated and proved arithmetically below.

## I. Prime-anchor interval coverage (Step 8 / Step 9)

### PR-004-001 — Uninterrupted retained-prime coverage interval

**Classification:** Universal exact definition.

**Statement and hypotheses.** Let \(P\ge7\) be an odd prime, \(E=P-3\), and \(L\ge0\) an even integer. Define
\[
\operatorname{Cov}(P,L)\iff
\forall j\in\mathbb N,\;2j\le L\Longrightarrow
\exists p,q\text{ prime},\quad p,q\le P,\quad p+q=P-3+2j.
\]
The corresponding even targets are exactly \(E,E+2,\ldots,E+L\).

**Derivation.** The quantified condition enumerates the full even lattice of the stated closed interval, with a fixed retained-prime inventory through \(P\).

**Scope/source:** Every prime \(P\ge7\), every nonnegative even \(L\). S01 §§S02,S05; S04 §S05.

### PR-004-002 — Prime-anchor overlap supplies universal even-target coverage

**Classification:** General conditional theorem with complete derivation.

**Statement.** Let \(Q(P)\) denote the prime following \(P\). Assume that for every prime \(P\ge7\) an even integer \(L_P\ge0\) satisfies
\[
\operatorname{Cov}(P,L_P),\qquad L_P>Q(P)-P.
\]
Then for every even integer \(T\ge4\) there are primes \(p,q\) with \(p+q=T\).

**Proof.** Choose \(P\) as the largest prime at most \(T+3\). Then \(P\ge7\), \(P-3\le T<Q(P)-3\), and \(T-(P-3)\) is an even nonnegative integer. Since \(L_P>Q(P)-P\), we obtain \(T-(P-3)<L_P\). Apply \(\operatorname{Cov}(P,L_P)\) with \(2j=T-(P-3)\).

**Scope/source:** All even \(T\ge4\), under the quantified interval-cover hypothesis. S04 §S05; S01 §S07.

### PR-004-003 — Maximum retained-inventory sum and coverage ceiling

**Classification:** Universal exact arithmetic bound.

**Statement.** For \(P\ge7\) prime and \(E=P-3\), any sum \(p+q\) with primes \(p,q\le P\) satisfies \(p+q\le2P\). Consequently, whenever \(\operatorname{Cov}(P,L)\) holds,
\[
\boxed{L\le2P-E=P+3=E+6.}
\]

**Proof.** The largest possible sum of two elements of the retained inventory is \(2P\). The final target in \(\operatorname{Cov}(P,L)\) is \(E+L\), so \(E+L\le2P\).

**Scope/source:** Every prime anchor \(P\ge7\). S04 §S03.

### PR-004-004 — Explicit integer candidate function

**Classification:** Universal exact integer identity.

**Statement.** For every integer \(E\ge1\), define
\[
\operatorname{bitlen}(E+3)=\lfloor\log_2(E+3)\rfloor+1,
\qquad
\boxed{F(E)=2\operatorname{bitlen}(E+3)^2.}
\]
Then \(F(E)\) is an even positive integer determined solely by \(E\). For \(E=P-3\), this becomes \(F(P-3)=2\operatorname{bitlen}(P)^2\).

**Proof.** Apply the definition of binary integer bit length and substitute \(E+3=P\).

**Scope/source:** All positive \(E\), including all tested prime anchors. S01 §S02; S02.

### PR-004-005 — Strict-gap certificate from a coverage lower bound

**Classification:** General conditional theorem.

**Statement.** Given a prime \(P\ge7\), its next prime \(Q\), and an even integer \(L\) satisfying
\[
\operatorname{Cov}(P,L)\quad\text{and}\quad L\ge F(P-3)>Q-P,
\]
the anchor's retained-inventory coverage extends past the next prime-anchor start \(Q-3\).

**Proof.** The interval reaches \(P-3+L\), and \(L>Q-P\) implies \(P-3+L>Q-3\). The hypotheses place every even target through that endpoint inside \(\operatorname{Cov}(P,L)\).

**Scope/source:** Each prime anchor satisfying the explicit inequalities. S01 §§S02,S05; S04 §S05.

### PR-004-006 — Step 9 finite audit population and comparisons

**Classification:** Finite reported exact-integer census.

**Statement.** The September 15 Step 9 return reports 565 prime anchors, with the following audit categories:

| Exact predicate on the recorded anchor population | PASS | FAIL | UNRESOLVED |
|---|---:|---:|---:|
| Recorded retained-inventory span \(K_{\min}(P-3)>Q-P\) | 565 | 0 | 0 |
| \(F(P-3)>Q-P\) | 565 | 0 | 0 |
| \(K_{\min}(P-3)\ge F(P-3)\) | 532 | 33 | 0 |
| Both candidate comparisons | 532 | 33 | 0 |

The reported local audit processed 42,082 imported target records, 25 passing regression tests, and independently audited the case records for all 565 anchors. The reported 532 candidate-coverage successes were checked through their prescribed horizons; the other 33 contain a first exhaustive retained-inventory failure. The smallest recorded lower bound for \(K_{\min}-(Q-P)\) was 6.

**Scope/source:** The exact 565-anchor Step 9 sample, with local-program validation and reported terminal/manifest reconciliation. S04 §§S01,S02,S06.

### PR-004-007 — Candidate horizon beyond retained sum ceiling: 21 specified anchors

**Classification:** General arithmetic consequence with finite specified instances.

**Statement.** For a prime \(P\ge7\), the condition \(F(P-3)>P+3\) places the candidate horizon past the retained-inventory sum ceiling. This condition holds on the following 21 recorded anchors:
\[
P\in\{7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89\}.
\]

**Proof.** PR-004-003 bounds every covered span by \(P+3\). Directly compare the integer function of PR-004-004 at each listed anchor with \(P+3\).

**Scope/source:** Universal implication; the specified 21-anchor finite subset. S04 §S03.

### PR-004-008 — Twelve exact retained-inventory failure certificates below the sum ceiling

**Classification:** Finite reported exact-integer census with arithmetic reconstruction.

**Statement.** The source supplies the following exact retained-inventory spans \(K\), candidates \(F\), and first uncovered even targets. In every row \(K>Q-P\), \(K<F\le P+3\), and the first uncovered target equals \(E+K+2\).

| P | E=P−3 | Q−P | K | F(E) | First uncovered E+K+2 |
|---:|---:|---:|---:|---:|---:|
| 97 | 94 | 4 | 78 | 98 | 174 |
| 101 | 98 | 2 | 82 | 98 | 182 |
| 103 | 100 | 4 | 86 | 98 | 188 |
| 107 | 104 | 2 | 82 | 98 | 188 |
| 131 | 128 | 6 | 112 | 128 | 242 |
| 137 | 134 | 2 | 106 | 128 | 242 |
| 139 | 136 | 10 | 118 | 128 | 256 |
| 149 | 146 | 2 | 112 | 128 | 260 |
| 151 | 148 | 6 | 122 | 128 | 272 |
| 157 | 154 | 6 | 116 | 128 | 272 |
| 167 | 164 | 6 | 126 | 128 | 292 |
| 173 | 170 | 6 | 120 | 128 | 292 |

**Verification arithmetic.** The table entries satisfy the displayed relations by integer comparison. As a direct example, \(P=173\), \(E=170\), \(K=120\), and the first uncovered retained-inventory target is \(292\). The identity \(292=113+179\) gives a prime-pair representation involving the prime \(179>P\).

**Scope/source:** The 12 named Step 9 audit anchors. S04 §S04.

## II. Midpoint parity and two-layer signature

### PR-004-009 — Canonical odd-endpoint midpoint lattice

**Classification:** Universal exact arithmetic bijection.

**Statement.** Let \(M\ge3\), \(E=2M>4\), and consider complementary integer endpoints \(L=M-R\), \(U=M+R\) with \(L,U\ge3\) and \(0\le R\le M-3\). Then both endpoints are odd exactly when
\[
\boxed{R\bmod2\ne M\bmod2.}
\]

**Proof.** Modulo 2, \(M-R\) and \(M+R\) have identical parity, since their difference is \(2R\). Their common parity is odd exactly when \(M-R\) is odd, which is equivalent to \(R\bmod2\ne M\bmod2\).

**Scope/source:** Every \(M\ge3\) and canonical physical radius. S05; S06 §§12,18.

### PR-004-010 — Exact cardinality of odd-endpoint radii

**Classification:** Universal finite-set cardinality identity.

**Statement.** For \(M\ge3\), let
\[
\mathcal R_{\rm odd}(M)=\{R\in\mathbb N:0\le R\le M-3,\ R\bmod2\ne M\bmod2\}.
\]
Then
\[
\boxed{|\mathcal R_{\rm odd}(M)|=\left\lfloor\frac{M-1}{2}\right\rfloor.}
\]

**Proof.** The map \(R\mapsto L=M-R\) is a bijection to the odd integers \(L\) in \([3,M]\). Their count is \(\lfloor(M-1)/2\rfloor\).

**Scope/source:** Every integer \(M\ge3\). S05; S06 §§12,18.

### PR-004-011 — Exact stage-two parity capacity and rebase coefficient

**Classification:** Universal rational arithmetic identity.

**Statement.** Write \(C=M-1\), \(C_{\rm odd}=\lfloor(M-1)/2\rfloor\), \(A_2=C/2\), and \(S_2=C_{\rm odd}\). Define
\[
\alpha(M)=\frac{C_{\rm odd}}{A_2}=\frac{2\lfloor(M-1)/2\rfloor}{M-1}.
\]
Then
\[
\boxed{\alpha(M)=\begin{cases}1,&M\text{ odd},\\ (M-2)/(M-1),&M\text{ even}.\end{cases}}
\]

**Proof.** Evaluate the floor function separately at even and odd \(M\). The stage-two survivors are precisely the candidates with both endpoints odd, as in PR-004-009.

**Scope/source:** Every integer \(M\ge3\). S05; S06 §13.

### PR-004-012 — Normalization transport between full and parity-rebased mains

**Classification:** Universal algebraic transformation with explicit stage hypotheses.

**Statement.** Suppose the full and odd-lattice processes share every later odd-prime removal stage, and their continuous mains use the same multiplicative factors with initial values \(A_2=(M-1)/2\) and \(A_{\rm odd,0}=C_{\rm odd}\). Then at each corresponding stage
\[
\boxed{A_{\rm odd}=\alpha A_{\rm full}.}
\]
If their common exact survivor count is \(S\), define \(\rho_{\rm full}=1-S/A_{\rm full}\) and \(\rho_{\rm odd}=1-S/A_{\rm odd}\). For positive mains,
\[
\boxed{\rho_{\rm full}=1-\alpha+\alpha\rho_{\rm odd}.}
\]

**Proof.** The main-term scaling follows by multiplying the common stage factors. Since \(A_{\rm odd}=\alpha A_{\rm full}\),
\(1-S/A_{\rm full}=1-\alpha S/A_{\rm odd}=1-\alpha+\alpha(1-S/A_{\rm odd})\).

**Scope/source:** Every midpoint \(M\ge3\) and corresponding odd-prime stage under the stated common-factor process. S05; S06 §13.

### PR-004-013 — Exact transformed retention threshold

**Classification:** Universal conditional equivalence.

**Statement.** Under the hypotheses of PR-004-012, with \(M\ge3\),
\[
\boxed{\rho_{\rm full}\le\frac3{13}\iff\rho_{\rm odd}\le\tau_{\rm odd}(M),}
\]
where
\[
\boxed{\tau_{\rm odd}(M)=\begin{cases}\frac3{13},&M\text{ odd},\\[3pt]\frac{3M-16}{13(M-2)},&M\text{ even}.\end{cases}}
\]

**Proof.** Rearrange \(1-\alpha+\alpha\rho_{\rm odd}\le3/13\) as \(\rho_{\rm odd}\le1-10/(13\alpha)\). Substitute PR-004-011 in the two parity cases and simplify.

**Scope/source:** Every \(M\ge3\) and every corresponding process stage. S05; S06 §§13,18.

### PR-004-014 — Odd-prime coalescence multiplicity

**Classification:** Universal exact divisibility and modular-class theorem.

**Statement.** Let \(p\) be an odd prime, \(E=2M\). Then
\[
\boxed{p\mid E\iff p\mid M.}
\]
On the parity-valid candidate lattice, the two forbidden classes of the complementary endpoints modulo \(p\) coincide exactly when \(p\mid M\). Hence the number of distinct forbidden residue classes is
\[
\boxed{\nu_p=\begin{cases}1,&p\mid M,\\2,&p\nmid M.\end{cases}}
\]

**Proof.** The prime \(p\) is coprime to 2. The two reflected classes coincide precisely when their difference, which is the target \(2M\) after the endpoint-coordinate transformation, vanishes modulo \(p\).

**Scope/source:** Every midpoint \(M\) and odd prime \(p\). S05; S08; S09.

### PR-004-015 — Exact odd-stage survivor recurrence

**Classification:** Universal exact finite-stage identity.

**Statement.** On a finite parity-valid candidate set, let \(S_{\rm before}\) and \(S_{\rm after}\) count survivors before and after an odd prime \(p\); let \(H_p=S_{\rm before}-S_{\rm after}\) count newly struck survivors. With \(\nu_p\) as in PR-004-014, define \(\Delta_p=pH_p-\nu_pS_{\rm before}\). Then
\[
\boxed{pS_{\rm after}=(p-\nu_p)S_{\rm before}-\Delta_p.}
\]

**Proof.** Substitute \(H_p=S_{\rm before}-S_{\rm after}\) into the definition of \(\Delta_p\) and rearrange.

**Scope/source:** Every finite candidate stage with the displayed definitions. S05; S06 §§13,18.

### PR-004-016 — Exact phase/prior decomposition on parity-valid lattice

**Classification:** Universal exact finite-set identity.

**Statement.** Let \(C_{\rm odd}\) be the initial candidate count, \(T_p\) the count of strict \(p\)-hits in that original parity-valid set, \(H_p\) the new surviving hits, \(P_p=T_p-H_p\) the prior-hit count, and \(B_{\rm before}=C_{\rm odd}-S_{\rm before}\). Define
\[
\Phi_p=pT_p-\nu_pC_{\rm odd},\qquad
K_p=pP_p-\nu_pB_{\rm before}.
\]
Then
\[
\boxed{\Delta_p=\Phi_p-K_p.}
\]

**Proof.** Expand the difference as \(p(T_p-P_p)-\nu_p(C_{\rm odd}-B_{\rm before})=pH_p-\nu_pS_{\rm before}=\Delta_p\).

**Scope/source:** Every odd-prime stage with the stated strict-hit, prior-hit and survivor definitions. S05; S06 §13.

### PR-004-017 — Even-signature half-coordinate addition

**Classification:** Universal exact arithmetic equivalence.

**Statement.** Every positive odd integer is uniquely \(X=2U+1\) with \(U\ge0\). For integers \(U,V\ge0\),
\[
\boxed{(2U+1)+(2V+1)=2M\iff U+V=M-1.}
\]
The quotient/residual arithmetic therefore has the exact addition rule \((U,1)+(V,1)=(M,0)\) at modulus 2.

**Proof.** The sum is \(2(U+V+1)\), which equals \(2M\) precisely when \(U+V=M-1\).

**Scope/source:** Every \(M\ge1\) and its positive odd endpoint coordinates. S09.

### PR-004-018 — Odd-prime classes in half-coordinates

**Classification:** Universal modular equivalence.

**Statement.** For odd prime \(r\), let \(H_r=(r-1)/2\). Then
\[
\boxed{r\mid (2U+1)\iff U\equiv H_r\pmod r.}
\]
For a Goldbach target \(2M\), the upper endpoint \(2(M-1-U)+1\) has \(r\)-divisibility class
\[
\boxed{U\equiv M-1-H_r\pmod r.}
\]
The two classes coincide exactly when \(r\mid M\).

**Proof.** Since \(2H_r+1=r\), the first equivalence follows by multiplying the modular congruence by 2. Substitute \(V=M-1-U\) for the reflected endpoint. The difference of the two resulting classes is \(M-1-2H_r=M-r\equiv M\pmod r\).

**Scope/source:** Every odd prime \(r\), integer \(M\) and valid half-coordinate. S09.

### PR-004-019 — First proper odd-endpoint hit by its prime modulus

**Classification:** Universal exact arithmetic theorem.

**Statement.** Let \(r\) be an odd prime. The positive odd multiples of \(r\), in increasing order, are \(r,3r,5r,\ldots\). The first proper \(r\)-divisibility hit on the odd positive integers is \(3r\).

**Proof.** Every odd multiple of odd \(r\) is \(r(2j+1)\). The first occurs at \(j=0\) and equals the prime endpoint \(r\); the next occurs at \(j=1\) and equals \(3r>r\).

**Scope/source:** Every odd prime \(r\). S08; S09. “Proper hit” means the divisor \(r\) is strictly smaller than the endpoint; least-prime-factor ownership is a separate classification.

## III. Prime-source Shield and canonical incidence

### PR-004-020 — Prime-midpoint diagonal witness

**Classification:** Universal conditional arithmetic theorem.

**Statement.** For every prime \(M\ge2\),
\[
\boxed{2M=M+M}
\]
is a sum of two primes.

**Proof.** Both summands are the prime \(M\).

**Scope/source:** Every prime midpoint \(M\). S07; S08.

### PR-004-021 — Composite midpoint diagonal exclusion in odd-endpoint branch

**Classification:** Universal exact arithmetic classification.

**Statement.** Let \(M\ge3\) be composite. The diagonal radius \(R=0\) has endpoints \(M,M\), which are composite. The parity-valid prime-pair candidate set on this composite-midpoint branch consequently consists of radii \(R>0\), representing distinct endpoints \(M-R<M+R\).

**Proof.** A diagonal witness would require the midpoint itself to be prime. PR-004-020 describes the prime-midpoint case. For composite \(M\), both diagonal endpoints equal the composite integer \(M\), and every remaining radius is strictly positive.

**Scope/source:** Every composite midpoint \(M\ge3\). S07.

### PR-004-022 — Prime-source wave equality and reflected residues

**Classification:** Universal exact divisibility theorem.

**Statement.** Let \(p\) be prime. In \(0<n<2p\),
\[
\boxed{p\mid n\iff n=p.}
\]
For any prime \(q<p\), any integer offset \(d\) and positive endpoints where applicable,
\[
\boxed{q\mid(p-d)\iff d\equiv p\pmod q,}
\qquad
\boxed{q\mid(p+d)\iff d\equiv-p\pmod q.}
\]

**Proof.** The only positive multiple of \(p\) strictly below \(2p\) is \(p\). The two congruences result by subtracting \(p\) on each side of the divisibility condition.

**Scope/source:** Every prime source \(p\), every earlier prime \(q\) and valid signed offset. S08.

### PR-004-023 — Prime-source complement-owner congruence

**Classification:** Universal exact modular equivalence.

**Statement.** Let \(E=2M\), let \(P\le M\) be prime, and define its reflected complement \(Q=E-P\). For every prime \(r\),
\[
\boxed{r\mid Q\iff P\equiv E\pmod r.}
\]
If \(r\mid E\), the congruence specializes to \(P\equiv0\pmod r\), which among prime sources has the unique solution \(P=r\), subject to \(r\le M\).

**Proof.** The divisibility \(r\mid(E-P)\) is exactly \(E-P\equiv0\pmod r\). When \(r\mid E\), it reduces to \(r\mid P\). A prime number divisible by prime \(r\) equals \(r\).

**Scope/source:** Every even target and prime source with the displayed inequalities; all prime moduli \(r\). S08; S09; S10.

### PR-004-024 — Prime-source multiplicity and exact overlap conservation

**Classification:** Universal finite-set identity.

**Statement.** Let \(\mathcal P_M\) be a finite set of odd prime sources \(P\le M\). Let \(\mathcal G\) be an active set of odd prime moduli such that every composite complement \(Q=2M-P\) has at least one proper divisor in \(\mathcal G\), and no prime complement has a proper divisor in \(\mathcal G\). Set
\[
 m(P)=|\{r\in\mathcal G:r\mid Q,\ r<Q\}|,
\quad K=|\mathcal P_M|,
\quad I=\sum_{P\in\mathcal P_M}m(P),
\quad \mathrm{Prior}=\sum_{P\in\mathcal P_M}(m(P)-1)_+.
\]
Let \(G\) count prime complements. Then
\[
\boxed{K+\mathrm{Prior}=I+G.}
\]

**Proof.** For every \(m\ge0\), \(1+(m-1)_+=m+\mathbf1_{m=0}\). Sum over sources. Under the stated complete proper-divisor semantics, \(m(P)=0\) exactly when \(Q\) is prime.

**Scope/source:** Every target, finite prime-source space and complete active proper-divisor family. For the sources with \(Q<2M\), the prime moduli \(r\le\lfloor\sqrt{2M}\rfloor\) are sufficient. S10; S11.

### PR-004-025 — Single-owner and multiple-owner decomposition

**Classification:** Universal exact finite-set partition.

**Statement.** Under PR-004-024, let \(B_1\) be the sources with \(m(P)=1\) and \(B_{\ge2}\) those with \(m(P)\ge2\). Then
\[
\boxed{K=G+|B_1|+|B_{\ge2}|,}
\quad
\boxed{\mathrm{Prior}=\sum_{P\in B_{\ge2}}(m(P)-1).}
\]

**Proof.** The three disjoint classes \(m=0\), \(m=1\), and \(m\ge2\) exhaust every finite source set. The prior-overlap contribution vanishes for multiplicities 0 and 1.

**Scope/source:** Every finite complete prime-source incidence system. S10; S11.

### PR-004-026 — Finite prime-source multiplicity census at M=5,000,000

**Classification:** Finite reported exact-integer identity.

**Statement.** The September 15 single-owner audit at \(M=5{,}000{,}000\) records
\[
\begin{array}{rl}
K&=348{,}512,\\
G&=38{,}807,\\
I&=652{,}673,\\
\mathrm{Prior}&=342{,}968,\\
|B_1|&=119{,}026,\\
|B_{\ge2}|&=190{,}679.
\end{array}
\]
These data satisfy the exact equalities
\[
\boxed{348{,}512+342{,}968=652{,}673+38{,}807=691{,}480,}
\]
\[
\boxed{348{,}512=38{,}807+119{,}026+190{,}679.}
\]

**Evidence/scope:** Source-reported finite complete census for the declared midpoint and odd prime-source universe; arithmetic identities verified from the reported integers. S11; S12.

## IV. Single active owner, prime powers and square projections

### PR-004-027 — Single-active-owner factorization theorem

**Classification:** Universal conditional theorem with arithmetic proof.

**Statement.** Let \(E=2M\ge6\), \(P\le M\) be odd prime, and \(Q=E-P\ge4\) be composite. Assume exactly one distinct prime \(r\le\sqrt E\) divides \(Q\). Write \(a=v_r(Q)\ge1\) and \(Q=r^aS\) with \(r\nmid S\). Then exactly one of the following holds:
\[
\boxed{S=1}
\qquad\text{or}\qquad
\boxed{S\text{ prime and }S>\sqrt E.}
\]

**Proof.** Every prime divisor of \(S\) is distinct from \(r\). By the unique-active-owner hypothesis, each such divisor exceeds \(\sqrt E\). If \(S>1\) were composite, it would contain at least two prime factors counted with multiplicity, each greater than \(\sqrt E\), giving \(S>E\) and thus \(Q=r^aS>E\), contradicting \(Q<E\). Hence \(S\) is prime and exceeds \(\sqrt E\).

**Scope/source:** Every target and complement satisfying the specified one-owner and properness hypotheses. S11.

### PR-004-028 — Terminal prime source lies strictly below midpoint

**Classification:** Universal conditional theorem.

**Statement.** In the prime \(S\) branch of PR-004-027, with odd \(r\ge3\),
\[
\boxed{S\le Q/3<2M/3<M.}
\]

**Proof.** Since \(r^a\ge3\), \(S=Q/r^a\le Q/3\). Also \(Q=2M-P<2M\), and \(2M/3<M\) for \(M>0\). Thus the terminal prime \(S\) belongs to the lower prime-source region.

**Scope/source:** Every odd-prime-source complement in the single-owner non-prime-power branch. S11; S12.

### PR-004-029 — Exact Procession-of-Squares coordinates of single-owner semiprime-shaped complement

**Classification:** Universal conditional theorem.

**Statement.** Under the prime \(S\) branch of PR-004-027, define \(a_0=r^a\). Then \(a_0<S\), \(a_0\le\sqrt Q<S\), and the largest positive divisor of \(Q\) at most \(\sqrt Q\) is \(a_0\). Hence the Procession-of-Squares factor pair is
\[
\boxed{(Y_{\rm sq}(Q),Z_{\rm sq}(Q))=(r^a,S).}
\]

**Proof.** Since \(Q=r^aS<E\) and \(S>\sqrt E\), we have \(S>\sqrt Q\), which implies \(r^a=Q/S<\sqrt Q\). The prime factorization of \(Q\) is \(r^aS\). Every divisor \(d\le\sqrt Q\) must have zero exponent of \(S\), and is therefore a divisor of \(r^a\); the largest such divisor is \(r^a\).

**Scope/source:** Every single-active-owner non-prime-power complement in PR-004-027. S11.

### PR-004-030 — Prime-power square projection

**Classification:** Universal exact divisor identity.

**Statement.** For prime \(r\) and integer \(a\ge2\), the factor pair of \(Q=r^a\) with largest factor at most \(\sqrt Q\) is
\[
\boxed{Y_{\rm sq}(Q)=r^{\lfloor a/2\rfloor},\quad Z_{\rm sq}(Q)=r^{\lceil a/2\rceil}.}
\]

**Proof.** Every divisor of \(r^a\) is a power \(r^j\) with \(0\le j\le a\). The constraint \(r^j\le\sqrt{r^a}\) is \(2j\le a\), whose maximal integer solution is \(j=\lfloor a/2\rfloor\).

**Scope/source:** Every prime power \(r^a\), \(a\ge2\). S11.

### PR-004-031 — Terminal-source affine transport and one-third localization

**Classification:** Universal conditional theorem.

**Statement.** For \(E=2M\) and an odd prime source \(P\) satisfying the non-prime-power hypothesis of PR-004-027, there exist an odd prime \(r\), integer \(a\ge1\), and prime \(S\) with
\[
\boxed{P+r^aS=E,\qquad \sqrt E<S<M,\qquad S/E<1/3.}
\]

**Proof.** The factorization and location follow from PR-004-027 and PR-004-028. From \(r^aS=E-P<E\) and \(r^a\ge3\), one gets \(S/E<1/r^a\le1/3\).

**Scope/source:** Every non-prime-power single-owner complement under the displayed hypotheses. S11; S12.

### PR-004-032 — Exact terminal-source self-loop at E=20

**Classification:** Finite explicit arithmetic certificate.

**Statement.** For \(E=20\), \(M=10\), and prime source \(P=5\),
\[
\boxed{20-5=15=3\cdot5.}
\]
The complement has one active odd prime divisor \(3\le\sqrt{20}\), its terminal prime factor is \(S=5\), and the source-to-terminal assignment sends \(5\mapsto5\).

**Proof.** Direct factorization of 15 gives prime factors 3 and 5; among odd primes at most \(\lfloor\sqrt{20}\rfloor=4\), only 3 divides 15.

**Scope/source:** The explicit target \(E=20\). S12.

### PR-004-033 — Finite prime-power split of single-owner population

**Classification:** Finite reported exact-integer partition.

**Statement.** In the recorded \(M=5{,}000{,}000\) prime-source audit, the 119,026 single-owner composite complements partition into 119,024 complements of the form \(r^aS\) with \(S\) prime and 2 pure prime powers:
\[
\boxed{119{,}026=119{,}024+2.}
\]

**Scope/source:** The single-owner population in the specified finite audit. S12.

## V. Square cutoff, reflected cofactor, and prime-source hard families

### PR-004-034 — Balanced-semiprime Unit/Squares/Inverse coordinate agreement

**Classification:** Universal conditional factorization identity.

**Statement.** Let \(p\le q\) be primes and let \(n=pq\), with \(\sqrt M<p\le q<2p\). Then
\[
\boxed{\operatorname{LPF}(n)=p,\quad n/\operatorname{LPF}(n)=q,}
\]
\[
\boxed{(Y_{\rm sq}(n),Z_{\rm sq}(n))=(p,q),}
\]
\[
\boxed{\Omega(n)=2,\quad\omega(n)=\begin{cases}1,&p=q,\\2,&p<q.\end{cases}}
\]
The swapped Inverse Procession factors are \((q,p)\).

**Proof.** The only nontrivial prime factors of \(n\) are \(p,q\); with \(p\le q\), \(p\le\sqrt{pq}\le q\). Among divisors at most \(\sqrt n\), the greatest is \(p\). The prime-factor count follows from \(n=pq\).

**Scope/source:** All primes \(p\le q\) in the stated square-cutoff tail. S07.

### PR-004-035 — Reflected composite complement LPF congruence

**Classification:** Universal conditional modular theorem.

**Statement.** Let \(E=2M\), \(n=pq\) be a tail endpoint, and let \(x=E-pq\) be composite with \(2\le x<M\). Put \(r=\operatorname{LPF}(x)\). Then
\[
\boxed{r\le\sqrt x<\sqrt M,\qquad pq\equiv2M\pmod r.}
\]
If also \(r\nmid p\), the value of \(q\) is restricted to the residue class \(q\equiv2M\,p^{-1}\pmod r\).

**Proof.** A composite integer has a prime divisor at most its square root; its least prime factor \(r\) divides \(x=2M-pq\). Rearrange the congruence and, when \(r\nmid p\), multiply by the inverse of \(p\bmod r\).

**Scope/source:** Every reflected composite/composite tail configuration satisfying the inequalities. S07.

### PR-004-036 — Characterization of composite midpoints with zero active odd coalescence

**Classification:** Universal exact arithmetic classification.

**Statement.** Let \(M\ge4\) be composite, and let the active odd primes be \(r\le\sqrt{2M}\). Suppose no active odd prime divides \(M\). Then the odd part of \(M\) is either 1 or a single prime \(s>\sqrt{2M}\). Equivalently, \(M\) has the form
\[
\boxed{M=2^a\quad\text{or}\quad M=2^a s,\qquad s\text{ odd prime},\quad s>\sqrt{2M}.}
\]
Conversely, every composite \(M\) of either stated form has zero active odd prime divisors.

**Proof.** Every odd prime divisor of \(M\) must exceed \(\sqrt{2M}\). The product of two such prime factors counted with multiplicity exceeds \(2M\), whereas the odd part divides \(M\). Thus the odd part has at most one prime factor counted with multiplicity. For the converse, powers of two have no odd prime factor; in the second case the sole odd prime factor exceeds the active cutoff.

**Scope/source:** Every composite \(M\ge4\) under the specified active-prime definition. S08.

### PR-004-037 — Prime-shadow criterion below a prime square

**Classification:** Universal exact primality equivalence.

**Statement.** For prime \(p\ge3\) and integer \(n\) with \(p<n<p^2\),
\[
\boxed{n\text{ prime}\iff \forall q<p\text{ prime},\ q\nmid n.}
\]

**Proof.** A composite \(n\) has a prime factor \(q\le\sqrt n<p\). A prime \(n>p\) has every prime factor equal to itself and hence greater than \(p\).

**Scope/source:** Every prime \(p\ge3\), integer \(n\) in the stated shell. S06 §§4,18.

### PR-004-038 — One-sided LPF stage phase/prior identity

**Classification:** Universal exact finite-stage identity.

**Statement.** For consecutive primes \(p<p'\), let \(\mathcal I=\{p+1,\dots,p'-1\}\), \(C=p'-p-1\), and let \(r<p\) be a prime generator. Define \(S_{\rm before}\) as survivors before stage \(r\), \(H_r\) as newly removed survivors with least prime owner \(r\), \(T_r\) as all \(r\)-multiples in \(\mathcal I\), \(P_r=T_r-H_r\), and \(B_{\rm before}=C-S_{\rm before}\). Then
\[
\Delta_r=rH_r-S_{\rm before},\quad
\Phi_r=rT_r-C,\quad
K_r=rP_r-B_{\rm before}
\]
satisfy
\[
\boxed{\Delta_r=\Phi_r-K_r,\qquad
rS_{\rm after}=(r-1)S_{\rm before}-\Delta_r.}
\]

**Proof.** Use \(T_r=H_r+P_r\), \(C=S_{\rm before}+B_{\rm before}\), and \(S_{\rm after}=S_{\rm before}-H_r\); expand both displayed expressions.

**Scope/source:** Every finite consecutive-prime interval and exact LPF-owner stage satisfying the stated definitions. S06 §§6,18.

### PR-004-039 — Exact count and discrepancy bound for one-sided prime hits

**Classification:** Universal floor-count identity.

**Statement.** In PR-004-038, for any prime generator \(r\),
\[
\boxed{T_r=\left\lfloor\frac{p'-1}{r}\right\rfloor-\left\lfloor\frac p r\right\rfloor.}
\]
The interval length is \(C=p'-p-1\); consequently
\[
\boxed{|rT_r-C|<r.}
\]

**Proof.** Count multiples of \(r\) in the integer interval \([p+1,p'-1]\). For arbitrary integer interval \((a,b]\), the multiple count differs from \((b-a)/r\) by less than 1. Multiply this strict error bound by \(r\).

**Scope/source:** All consecutive prime gaps and prime moduli \(r\ge2\). S06 §6.

### PR-004-040 — Terminal-coalesced prime-square family

**Classification:** Universal exact arithmetic and stage identities.

**Statement.** Let \(p\) be an odd prime and define \(E_p=p(p+1)\), \(M_p=E_p/2\). Then
\[
\boxed{p^2<E_p<(p+1)^2,\quad \lfloor\sqrt{E_p}\rfloor=p,\quad p\mid M_p.}
\]
For the terminal \(p\)-stage of the specified full-midpoint ledger, its strict-hit count satisfies \(T_p=(p+1)/2\). With \(C=M_p-1\), the phase numerator and stage discrepancy are
\[
\boxed{pT_p-C=1,\qquad \Delta_p=1+B-pP,}
\]
where \(B\) is the pre-stage blocked count and \(P\) is the terminal hit population already blocked by earlier stages.

**Proof.** The first inequalities follow from \(p^2<p^2+p<p^2+2p+1\); the midpoint is integral because \(p+1\) is even, and \(p\mid M_p\). Substitute \(T_p=(p+1)/2\) and \(C=p(p+1)/2-1\) to get phase numerator 1. The stage identity \(\Delta_p=pH_p-S_{\rm before}\), together with \(H_p=T_p-P\) and \(S_{\rm before}=C-B\), then gives \(\Delta_p=1+B-pP\).

**Scope/source:** The odd-prime family and the specified stage ledger. S06 §§1,18.

### PR-004-041 — Finite parity and square-tail validation records

**Classification:** Finite source-reported arithmetic audit.

**Statement.** The September 15 source reports these bounded test results:

| Audited source population | Recorded exact totals |
|---|---|
| Parity-rebased midpoint audit | 34 midpoint targets, 4,215 odd-stage rows, 0 identity failures, 0 threshold-equivalence failures; maximum tested parity-budget usage 0.787958734253 at \(M=496,p=31\) |
| Terminal-coalesced family | 51 selected odd-prime anchors through \(p=14,107\), 0 identity failures |
| Prime-shadow escape frontier | 664,577 prime anchors; 9,335,411 composite interior rows; 0 identity failures |
| Record-gap LPF ownership | 113 selected hard gaps, 18,751 stage rows, 1,712 quotient genealogy rows; 0 identity failures |
| Square-tail diagnostic | 113 gaps, 678 coverage rows, 113 terminal-owner rows, 52 late-tail rows; 0 identity failures |
| Square-cutoff adversarial scan | 134 targets through approximately \(10^8\); 0 identity and square-margin failures; maximum reported tail/reserve ratio 0.75 at \(M=166\) |

**Evidence/scope:** The explicitly described finite source-reported sample populations and their audit summaries. S06 §§2,5,7,9,14; S07.

### PR-004-042 — Finite observed single-owner and Procession-of-Squares distributions

**Classification:** Finite source-reported population counts and exact arithmetic examples.

**Statement.** The source-reported 113-hard-gap square-tail sample has terminal semiprime fraction \(0.938053097345\), terminal square fraction \(0.088495575221\), and terminal \(Y_{\rm sq}=\operatorname{LPF}\) fraction \(0.938053097345\). The explicit midpoint instance
\[
7{,}784{,}099=2789\cdot2791=2790^2-1
\]
produces the factor pair \((Y_{\rm sq},Z_{\rm sq})=(2789,2791)\), with \(2789^2/7{,}784{,}159=0.999275708525\ldots\).

**Derivation.** Direct difference-of-squares identity \((2790-1)(2790+1)=2790^2-1\), combined with the source's reported count ratios and nearest-square factorization.

**Scope/source:** The recorded finite 113-gap sample and the displayed explicit integer. S06 §§8–9.

## VI. Cross-source arithmetic relations

### PR-004-043 — Midpoint parity, half-coordinate, and source representations coincide

**Classification:** Universal cross-source coordinate theorem.

**Statement.** Let \(E=2M>4\), choose an odd lower candidate \(L=2U+1\) with \(3\le L\le M\), and put \(R=M-L\). Then
\[
\boxed{L=M-R=2U+1,\quad E-L=M+R=2(M-1-U)+1,}
\]
\[
\boxed{R\bmod2\ne M\bmod2,\quad U+(M-1-U)=M-1.}
\]
The map \(U\mapsto R=M-2U-1\) is a bijection between the admissible odd lower-candidate interval and the parity-valid radius set.

**Proof.** Substitute \(L=2U+1\) into \(R=M-L\); the complementary endpoint and parity identities follow by algebra. Inverting gives \(U=(M-R-1)/2\).

**Scope/source:** Every even target \(E>4\) and admissible odd lower endpoint. S05; S09.

### PR-004-044 — Active-source singleton and single-owner terminal map are compatible

**Classification:** Universal cross-source divisibility statement.

**Statement.** Let \(P\le M\) be an odd prime, \(Q=2M-P\) composite, and let a prime \(r\le\sqrt{2M}\) divide both \(2M\) and \(Q\). Then \(P=r\). For a source \(P\ne r\), every active owner \(r\) of \(Q\) satisfies \(r\nmid M\). If \(Q\) has exactly one active owner and is of non-prime-power shape \(r^aS\), the terminal prime \(S\) satisfies \(S<M\) and \(S/E<1/3\).

**Proof.** From \(r\mid2M\) and \(r\mid(2M-P)\), subtract to get \(r\mid P\). Because \(P\) is prime, \(P=r\). The final size conclusions are PR-004-028 and PR-004-031.

**Scope/source:** Every target and prime-source configuration with the specified divisibility and single-owner hypotheses. S08; S09; S10; S11; S12.

### PR-004-045 — Fixed-inventory prime-anchor bridge with unique source counting

**Classification:** Universal conditional cross-source theorem.

**Statement.** If a fixed-prime-inventory interval at an anchor \(P\) has candidate set \(\mathcal C_T\) of lower prime sources for each even target \(T\), let \(K_T\) count those sources, \(G_T\) count their prime complements, and \(I_T,\mathrm{Prior}_T\) be their complete proper-divisor incidence and overlap counts. Then
\[
\boxed{G_T=K_T+\mathrm{Prior}_T-I_T.}
\]
If this quantity is positive for every even \(T\in[P-3,P-3+L]\) and \(L>Q(P)-P\), then \(\operatorname{Cov}(P,L)\) holds and the anchor covers past the next anchor start. The same premise supplied for every prime anchor \(P\ge7\) yields the universal even-target conclusion of PR-004-002.

**Proof.** Apply the per-target source-incidence identity PR-004-024. Positive \(G_T\) supplies a retained prime pair at each target. Apply PR-004-001 and PR-004-002 to the resulting interval-cover statements.

**Scope/source:** Every finite retained-prime-source collection and every anchor meeting the quantified incidence-surplus hypotheses. S01; S04; S10.

## Batch summary

**Results:** PR-004-001 through PR-004-045 (45 records).  
**Exact universal and conditional mathematics:** Prime-anchor transport, parity quotient, modular coalescence, source Shield, proper-owner multiplicity, single-owner factorization, geometric square placement, and signed-stage recurrences.  
**Source-reported bounded populations:** Step 9 (565 anchors), prime-source audit (\(M=5{,}000{,}000\)), parity rebase (34 targets), and other specified September 15 diagnostic samples.  
**Source custody:** Every item refers to the numbered source register with a direct Drive link and its governing section.  
