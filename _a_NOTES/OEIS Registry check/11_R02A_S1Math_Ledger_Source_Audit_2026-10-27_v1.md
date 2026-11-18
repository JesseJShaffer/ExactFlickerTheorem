# 5UP — OEIS Registry Check / R02-A

Date: 2026-10-27. Source S1Math-Living-Ledger. Version v1.

## Scope and status

The folder holds 467 direct items (254 JSON, 93 Markdown, 51 Python, 44 ZIP, 21 TXT, 3 CSV, 1 native Google Doc), all inventoried at metadata level. This first R02-A substantive batch reads the v35 living registry, strongest-v2, Stage4.5 cards, current Oct24 reconciliations, and selected direct source notes/audits; remaining original files are for R02-B onward. ZIP copies and historical registry versions are not new mathematical formulas. No original file modified and no Lean compilation performed.

v35 contains 168 cards (119 originals + 49 reconciliation), 13 families, 44 original purpose selections, 67 object/formulation seeds and 68 relationships.

Current strongest ledger states: S4.5A approved; not completed by this ledger update. No same-carrier dominance or strict capacity gain inferred.; Lean status: No compilation or installation performed for this revision; historic source statuses retained without promotion.; Stage 5: ON_HOLD_FOR_DIRECTOR_RECONCILIATION.

## Mathematical source corrections retained

- `d_*(n)` = greatest divisor <= square root, for n>=1; prime input gives 1. Do not substitute least prime factor.
- `q^e` phase returns when `q^e` divides; exact v_q=e adds failure of q^(e+1).
- chi4(11)=-1 and the 11^-2 term must be negative.
- Proper prime-self survivors must be separated from composite roughness estimates.
- Physical positive weight, sign, diagonal, first-owner and native J recipient must share exact typed carrier and measure before a bound comparison.

## Formula entries F0207–F0227

### F0207 — Reciprocal quotient-fiber carry and width

**Formula.** For q>=1, d in [floor(N/(q+1))+1,floor(N/q)] yields carry=floor(N/q)-d; one zero-carry endpoint per nonempty fiber.

**Original source:** S1ML-EQ-121. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** PARAMETER_FAMILY; candidates A000720. Not a prime-count match; floors only. Adjacent to existing F0153.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0208 — Omega two-almost-prime witness projector

**Formula.** If 2<=L,U and Omega(L),Omega(U)∈{1,2}, indicator(Prime L ∧ Prime U)=(Omega(LU)-3)(Omega(LU)-4)/2.

**Original source:** S1ML-EQ-131. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** POLYNOMIAL_INDICATOR; candidates A001222. Omega source A001222 is a component, not Goldbach sequence alone.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0209 — Square-cube canonical depth conservation

**Formula.** For the canonical N=R S² C³ factorization, Omega(N)=omega(R)+2 Omega(S)+3 omega(C).

**Original source:** S1ML-EQ-129. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** ALIAS_TRANSFORM; candidates A001221, A001222. Depth arithmetic derived from canonical R,S,C and earlier F0100.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0210 — Six local exponent-class Euler factor

**Formula.** L_p(z;u)=1+u_P z+u_SQA z²+u_CA z³+u_SQB z⁴/(1-z²)+u_SQACA z⁵+u_SQBCA z⁷/(1-z²); u=1 gives 1/(1-z).

**Original source:** S1ML-EQ-134. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** MULTIVARIATE_GENERATOR; candidates A006752. Beta(2) gives Catalan constant; A006752 lists decimal digits, not coefficients of the tagged factor.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0211 — Fourteen disjoint Dirichlet-beta source species

**Formula.** beta(s) splits into 1 plus 13 mutually exclusive families, using inclusion-exclusion across P,Q,C types.

**Original source:** S1ML-EQ-137, S1ML-EQ-138. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** FORMAL_SERIES_PARTITION; candidates A006752. Formal/source decomposition of beta(s), not a 14-term OEIS integer sequence.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0212 — Squarefree-times-square Dirichlet beta factorization

**Formula.** For odd N uniquely A B² with A squarefree, beta(s)=(1-2^(-2s)) ζ(2s) sum_{odd squarefree A}χ4(A)/A^s (Re s>1).

**Original source:** S1ML-EQ-143. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** DIRICHLET_TRANSFORM; candidates A006752. Value beta(2) is Catalan constant; OEIS digits are a downstream representation.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0213 — Canonical species marked ordinary/Dirichlet generators

**Formula.** F(x;u)=sum_{odd N>=1} χ4(N)x^N/N² prod_{p^e||N}u_tau(e); Dirichlet counterpart ∏_{p>2}L_p(s;u).

**Original source:** S1ML-EQ-140. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** MULTIVARIATE_GENERATOR; candidates A006752. Absolute-convergence collapse at all markers=1 to beta(2).

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0214 — Fixed-GPF total prime-factor depth coefficient

**Formula.** [t^k]∏_{3<=p<=q}(1-χ4(p)t/p²)^(-1)=sum_{GPF(N)<=q,Omega(N)=k,odd N}χ4(N)/N².

**Original source:** S1ML-EQ-142. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** COEFFICIENT_EXTRACTION; candidates A001222. Omega/GPF-filtered coefficient; not a direct OEIS scalar sequence without fixing q and k.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0215 — Primorial Prefix polynomial next-prime recurrence

**Formula.** For gcd(W,q)=1 with q prime, P_{qW}(x)=P_W(x)Σ_{j=0}^{q-1}x^(jW)-P_W(x^q), P_W=Σ_{1<=a<W,gcd(a,W)=1}x^a.

**Original source:** S1ML-EQ-148. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** POLYNOMIAL_RECURRENCE; candidates A000010, A034386. At x=1 yields phi, but polynomial coefficients are separate.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0216 — Unique new-prime strike copy and totient increment

**Formula.** The unique copy j_q(a)≡-a W^{-1} (mod q) is deleted; P_{qW}(1)=(q-1)phi(W).

**Original source:** S1ML-EQ-149. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** TOTIENT_COMPONENT; candidates A000010. At x=1 directly phi(qW)=(q-1)phi(W); exact totient transform.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0217 — Signed Catalan Prefix prime-adjunction recurrence

**Formula.** C_{qW}=Σ_{a unit W}Σ_{j<q}χ4(a+jW)/(a+jW)² - χ4(q)q^(-2) C_W. For W≡2 mod4, χ4(a+jW)=(-1)^jχ4(a).

**Original source:** S1ML-EQ-150. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** SIGNED_WEIGHTED_RECURRENCE; candidates A006752. Catalan constant is sum-limit context; finite weighted Prefix sums not OEIS decimal digits.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0218 — Factorial full-slot Prefix replication

**Formula.** For A=m!=ΓW, W=prod_{p<=m}p, U_A(x)=P_W(x)Σ_{c=0}^{Γ-1}x^(cW); u=cW+a.

**Original source:** S1ML-EQ-152. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** POLYNOMIAL_REPLICATION; candidates A000142, A034386. Factorial and cutoff primorial as components.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0219 — Exact prime-gap pulse and next-prime selector

**Formula.** S_n(d)=∏_{i<=n}(1-[p_i|(p_n+d)]); J_n(d)=S_n(d)∏_{h<d}(1-S_n(h)); p_(n+1)=p_n+Σ_{d=1}^{p_n-1}d J_n(d).

**Original source:** S1ML-EQ-153, S1ML-EQ-154. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** DIRECT_SEQUENCE_GENERATOR; candidates A000040. With n>=1 using prime index, output p_(n+1) equals A000040 shifted by one.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0220 — Odd-prime-square step generator

**Formula.** Q_n(x)=x^(p_(n+1)^2)/p_(n+1)^4, n>=1; Σ_{p>2}x^(p²)/p^4.

**Original source:** S1ML-EQ-155. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** DIRECT_SEQUENCE_TRANSFORM; candidates A001248. Outputs A001248 starting with 9, i.e. removes first term 4 from A001248 offset 1.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0221 — Exact exponent valuation as consecutive phase test

**Formula.** If q prime and gcd(A,q)=1, q^e|(jA+u) iff j≡-u A^(-1) mod q^e; v_q=e iff level e holds and level e+1 fails.

**Original source:** S1ML-EQ-163. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** VALUATION_COMPONENT; candidates A001222. Parameterized valuation test, linked to project omega/Omega and source q-power clocks.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0222 — Joint modulo-four/nine/next-prime wave return

**Formula.** T(A;q)=lcm(4/gcd(4,A),9/gcd(9,A),q) for prime q∤A; if A primorial through 3 gives T=6q; if A=120 gives 3q; A=5040 gives q.

**Original source:** S1ML-EQ-164. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** LCM_PERIOD_FAMILY; candidates A034386. Cutoff primorial can be input A; no direct numerical OEIS assignment to T(A;q) without a schedule.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0223 — Positive complete four-slot reciprocal wave pairing

**Formula.** If 4|A, paired wave G_j=Σ_{h<A/4}(1/(jA+4h+1)^2-1/(jA+4h+3)^2)>0.

**Original source:** S1ML-EQ-165. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** RATIONAL_POSITIVITY; candidates A006752. The Catalan constant is the all-wave limit; each finite rational wave is not its decimal-digit sequence.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0224 — Polynomial fixed-wheel finite-difference annihilation

**Formula.** For deg f<=m, fixed-weight finite W(t)=Σ_n I(n) f(n+tP) satisfies Δ^(m+1)W=0; moving-catalog correction entirely Δ^(m+1)(W_actual-W_fixed).

**Original source:** S1ML-EQ-127, S1ML-EQ-128. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** FINITE_DIFFERENCE_IDENTITY; candidates none. No direct OEIS sequence: arbitrary polynomial degree and fixed wheel.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0225 — Species support roughness depth bound

**Formula.** If every prime factor of N is >=q, q^[omega(R)+2Omega(S)+3omega(C)]<=N. Thus N<q^(k+1) implies Omega(N)<=k.

**Original source:** S1ML-EQ-130. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** PARAMETERIZED_LOWER_BOUND; candidates A001222. Omega component and roughness q^Omega<=N, genuine q-rough integers or surviving composites only.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0226 — Reciprocal fixed point and narrow-carry shape

**Formula.** For Q=floor(N/d)>0, d²<=N implies floor((N mod d)/Q)=0. Reciprocal Q=d iff d²<=N<d(d+1); if d<=2Q, carry∈{0,1}.

**Original source:** S1ML-EQ-122. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** ARITHMETIC_PREDICATE; candidates none. More detailed conditions for F0153, not standalone sequence.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

### F0227 — Parity-of-power Catalan and zeta transforms

**Formula.** For odd k: Σ_{odd m>=1} χ4(m^k)/m^(ks)=beta(ks); even k: Σ_{odd m>=1} χ4(m^k)/m^(ks)=(1-2^(-ks))ζ(ks), Re(ks)>1.

**Original source:** S1ML-EQ-144. Stage4.5 research-reconciled equation-card file: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view

**OEIS status:** DIRICHLET_TRANSFORM; candidates A006752. k-dependent special-function transforms of beta(ks) or ζ(ks); not direct digit equality.

**Lean status:** research equation card, no newly verified compiled Lean theorem here.

## Cross-project relationships and limits

- F0219 selects the next prime A000040 with a shifted n-index. F0220 generates odd-prime squares 9,25,49,121,…; OEIS A001248 also includes 4 as its first term.
- F0216 is a totient transform of the primorial Prefix polynomial; it is NOT a new one-dimensional sequence unless W and q are fixed in an index schedule.
- F0210/211/212/213/217/223 reference Catalan beta(2); OEIS A006752 contains digits of that constant, rather than terms from finite signed rational sums.
- Fixed-GPF, exponents, source signatures and signed four-cell data must preserve LPF/GPF and physical clipping; alias links back to F0098–F0129 or F0153–F0154 when equivalent.
- Stage4.5 cards and strongest-v2 have research source-level status. Kernel-only results are cited from their original accepted modules, not re-certified by this extraction.

## Direct original source fingerprints

- `S1ML_Living_Registry_v35.json` | 425082 bytes | SHA-256 `a4dc2b060e733ba10d7ae7732bc0a7b00cbae12e7d94a233ce55e7efcf1fc211`
- `S1ML_Operation_Checklist_v35.json` | 24627 bytes | SHA-256 `5276233a474f27d3df98e76a16ff4ead32bcd38460f08aba2ad8812c1b963e1c`
- `S1ML_S4_5_Reconciled_Equation_Cards_v1.json` | 63557 bytes | SHA-256 `2eba92720939c5b74bb000919b907a7ef9521059035629b377a3c226b69462b5`
- `S1ML_S2_5_Strongest_Equations_v2.json` | 307592 bytes | SHA-256 `7db774c58d75cae62d3bdc8c9f9e588dba7445dc5e7d59e816248af0dff83d32`
- `S1ML_Five_Folder_Reconciliation_Plan_2026-10-24_v5.json` | 16876 bytes | SHA-256 `a4bc0841d23a3521b6b5c878a821770b681657ec5093633ce2b8ad4310675bde`
- `R01_00_Mathematical_Crosswalk_v1.json` | 18834 bytes | SHA-256 `af41ad5e664240cd582a62ed458237159d10d0004b114ed3525618014c797c6a`
- `R01_01_Mathematical_Crosswalk_v1.json` | 26201 bytes | SHA-256 `a7f0240f4fb6cac47c74d087852572e4c2675b81d527edeb033d4c3d220f016d`
- `R01_02_Mathematical_Crosswalk_v1.json` | 29750 bytes | SHA-256 `73db44154190e179fd273346df2104bdaa786c05774cbdc3c1696de2ccb606b2`
- `S1ML_R01_00_TrackA_Canonical_Reconciliation_2026-10-24_v1.json` | 1996 bytes | SHA-256 `458902f82d7889c31bc5c865e60bf7bce1ed99f36a69bd613703072c2d088ee9`
- `S1ML_R01_01_TrackA_Foundations_Species_Reconciliation_2026-10-24_v1.json` | 2051 bytes | SHA-256 `f6e93227bd303d1b441d0b51626b0393fd611765316a972910838281f7c94623`
- `S1ML_R01_02_TrackA_MUR_Prefix_Signed_Transport_2026-10-24_v1.json` | 2501 bytes | SHA-256 `cdad1087121eab46e20951136f57e6164d0030258be35e4cbd5a726a724953e3`
- `S1ML_S4_5_Primary_Audit_v1.json` | 1840 bytes | SHA-256 `770c470afc128c127a9c8b052590b6cbeeec64622c3d4fb42380e99a133d495c`
- `S1ML_S4_5_Secondary_Audit_v1.json` | 1119 bytes | SHA-256 `a78a3ea22247fbf6dfdefef705c0e587d791639689fbdf31fb3f39e3d594b404`
- `S1ML_S4_5_NonRegression_Audit_v1.json` | 1929 bytes | SHA-256 `28b83bbf73f9896afbd7b73bab5d8c40ebd2d05ae9370dfdbcbfeab39895a057`

## Source and continuation

Original source folder: https://drive.google.com/drive/folders/1pIfFqlMnb_0oBEBtpXF2vVlHbFUc59FR
Original canonical registry: https://drive.google.com/file/d/1ejNfBPCuNSOy4OgnM5uKeXW_mQW-ofFA/view
Source reconciled cards: https://drive.google.com/file/d/1jvNrAN56rFCI1RzpCenYi4Iw0y2X4NZa/view
Strongest equations: https://drive.google.com/file/d/13ay0fYhtP4I68W-SAm_Qocze439cYnAp/view

Next OEIS R02-B: audit historical S4.1–S4.4 mathematics, bound selections, source audit outputs and R01-03 continuation. Source order use complete 467-item inventory; do not conflate five-folder reconciliation R01-03 with OEIS audit R02-B. First unused formula F0228.
