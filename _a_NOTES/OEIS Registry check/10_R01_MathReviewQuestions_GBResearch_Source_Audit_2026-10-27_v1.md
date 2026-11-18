# 5UP OEIS Registry check — R01 (MathReviewQuestions + GBResearch)

**2026-10-27 v1 — source research audit; records F0180–F0206.** Original source folders read-only. Source review includes folder-level Markdown, manifests, JSON and archive members, with no new Lean compilation. G0.10 Stage 5 hold is a status of the cited research, not a project-wide proof status.

The two source folders have **46 direct files** in total; **21 ZIP archives** were fetched and verified CRC-valid, and each original ZIP SHA-256 was recorded in the JSON. Many archive files reproduce the separately stored Markdown handoffs, scripts and receipts; they are not separately counted as formulas. The GBResearch source CSV and completed bounded census have distinct evidence statuses.

## Main mathematical findings and source cautions

- **G0.4 pairwise overlap:** Square-activated events are disjoint when `E−3<a²b` for the first two primes greater than screened cutoff `z`, with proper upper prime screen and p² horizon. Threshold is not the unrelated cubic k-like source bound `a³`.
- **G0.5 third-order Bonferroni:** `C3=S1−S2+S3` upper bounds upper-composite obstruction on one identical positive-weight physical carrier and equals actual obstruction below the four-owner `abcd` frontier. At E=542,z=3, χ4=-1, C3=24 versus forest 25, yet the tested Goldbach floor remains negative.
- **G0.6–G0.10:** Explicit CRT progressions, lower prime-self rescues, Abel bounds, third-order lower/upper bounds, first-owner veto, and an optional physical-credit-to-native injection template. Do not equate physical credit to native C26/J before same-carrier/weight eligibility proof.
- **G2.2–G3:** Fixed-cutoff Wave and parabolic secant transport; exactly clipped shifted-origin-3 residue count; proper self-rescues and complete horizon h(E). Carrier `A_(200, <zipfile.ZipFile [closed]>)` is base-sieved, unlike full odd `O_E`; individual A/L/R/I terms change with z while complete witness count does not.
- **G4:** General reciprocal carry, quotient fibers and signed P03I boundary; source states no independently stronger physical capacity. Preserve F0153/F0154 existing kernel entries as aliases.
- **GBResearch:** Complement-residue reciprocity; squarefree 5-LPF strict radius classes; exact bounded target census GSP01/GB02. The GB04 follow-up is explicitly proposed/alignment only, not an executed new scan.
- **OEIS:** A002110 is first-N-primes product indexed by N (a(0)=1); P_z cutoff is A034386(z). A006752 is decimal digits of Catalan constant, not paired χ4 weight sequence. A045917 aligns with Goldbach unordered partitions after E=4 special case.

## Formula records

### F0180 — Clipped raw Wave occupancy with origin 3

Let P_z=∏_{p prime≤z}p, S_{E,z}={ρ∈[0,P_z):ρ≢0,E mod p ∀p≤z}, E=2M≥6, L=M−2=qP_z+t, 0≤t<P_z. Then |R_{E,z}|=q|S|+#{ρ∈S:((ρ−3) mod P_z)<t}.

**Status:** EXACT_SOURCE_IDENTITY. **OEIS:** A034386; A002110 (cutoff/index transform).

**Source:** [g3](https://drive.google.com/file/d/1DklztqzLKJ_PrPSr8Q_szYVD5R-mhSO2/view). **Hypotheses:** z≥2 integer, physical odd lower x in [3,M], no self rescue in R; do not replace terminal remainder by simple density

### F0181 — Prime-self rescue disjoint partition

A_{E,z}=R_{E,z} ⊔ X_{E,z}, X selected properly admissible rows with some endpoint equal to a prime p≤z. |A|=raw clipped period count+|X|.

**Status:** EXACT_FINITE_PARTITION. **OEIS:** A034386 component.

**Source:** [g3](https://drive.google.com/file/d/1DklztqzLKJ_PrPSr8Q_szYVD5R-mhSO2/view). **Hypotheses:** Distinct radius rows; avoid double counting diagonal/self-prime collisions.

### F0182 — Complete proper prime horizon gives Goldbach count

For h(E)=⌊√(E−3)⌋ and E even≥6, the full paired proper screen A_{E,h(E)} equals the set of unordered Goldbach pairs with odd endpoints; cardinal is G(E).

**Status:** ALIAS_COMPLETE_SIEVE. **OEIS:** A045917 (count with E=4 special).

**Source:** [g3](https://drive.google.com/file/d/1DklztqzLKJ_PrPSr8Q_szYVD5R-mhSO2/view). **Hypotheses:** E≥6; 2+2 pair at E=4 separate; equality does not assert positive count.. **Alias:** F0104

### F0183 — M6.4 four-field base-admissible identity

For any fixed cutoff z≥2, g(E)=|A_{E,z}|−L_{E,z}−R_{E,z}+I_{E,z}. The four terms depend on z but the total does not.

**Status:** EXACT_INCLUSION_EXCLUSION. **OEIS:** A045917 transform.

**Source:** [g3](https://drive.google.com/file/d/1DklztqzLKJ_PrPSr8Q_szYVD5R-mhSO2/view); [g23zip](https://drive.google.com/file/d/1B8OhUFTl3qLVy3VfDuRbRAixcyjskWWF/view). **Hypotheses:** A is properly base-sieved paired carrier, not full odd carrier; factorial-shell cutoff N(E) must be recomputed when E changes.

### F0184 — Fixed-cutoff primorial transport source count

For P=P_z fixed, E′=E+2P, transported carried radii have |A_{E′,z}|=|A_{E,z}|−|Self_{E,z}|+|Entrants_{E,z}|.

**Status:** EXACT_FINITE_TURNOVER. **OEIS:** A002110 / A034386 parameter.

**Source:** [g3](https://drive.google.com/file/d/1DklztqzLKJ_PrPSr8Q_szYVD5R-mhSO2/view). **Hypotheses:** Fixed z; prime-self expirations; transported old rows and new slots disjoint; not witness-survival theorem.

### F0185 — Parabolic secant second difference

C_t(r)=(M+tP)^2−r²; C_{t+1}−C_t=P(E+2tP)+P² and Δ²C=2P² independent of r.

**Status:** EXACT_QUADRATIC_IDENTITY. **OEIS:** No direct scalar OEIS.

**Source:** [g22zip](https://drive.google.com/file/d/1h9hiQlKYdaRhCZttQqmwm_DFakWGXMY9/view); [g3](https://drive.google.com/file/d/1DklztqzLKJ_PrPSr8Q_szYVD5R-mhSO2/view). **Hypotheses:** E=2M; fixed P=P_z; carried radius r unchanged.

### F0186 — Higher-prime two-root wave-time phases

For q>z prime and inv=P_z^(−1) mod q, q divides a carried endpoint at time t iff t≡(±r−M)inv (mod q); two phase roots merge exactly when q|2r.

**Status:** EXACT_MODULAR_CONGRUENCE. **OEIS:** No direct scalar OEIS.

**Source:** [g22zip](https://drive.google.com/file/d/1h9hiQlKYdaRhCZttQqmwm_DFakWGXMY9/view). **Hypotheses:** q>z and gcd(P_z,q)=1; square activation needed for composite owner.

### F0187 — Paired first-owner wave witness ledger

g(E_{t+1})=g(E_t)−departures_t+arrivals_t+new_witness_entrants_t, with σ_t(r)=(o(M+tP−r),o(M+tP+r)), o(n)=0 if prime else native LPF.

**Status:** EXACT_FINITE_LEDGER. **OEIS:** A045917 parameterized difference.

**Source:** [g22zip](https://drive.google.com/file/d/1h9hiQlKYdaRhCZttQqmwm_DFakWGXMY9/view). **Hypotheses:** Carried old radius set vs newly admitted physical radii must remain distinct; this identity needs no positivity premise.

### F0188 — Canonical odd source R S² C³ factorization

Every odd n≥1 decomposes uniquely n=R S² C³ with R=∏_{v_p=1}p, C=∏_{odd v_p≥3}p, S=∏_{even v_p≥2}p^(v_p/2)·∏_{odd v_p≥5}p^((v_p−3)/2); R,C squarefree, gcd(R,SC)=1.

**Status:** EXACT_UNIQUE_FACTOR_SIGNATURE. **OEIS:** A001221/A001222 related; no direct scalar sequence.

**Source:** [g21](https://drive.google.com/file/d/1RQ42yH_DVC_cpYR2h4wi5p4eJBI_DBVh/view). **Hypotheses:** S and C MAY share prime factors; source exponents, not multiplicity of construction histories.

### F0189 — Source factorization Dirichlet character term

For odd n=R S² C³ and real s>0, χ4(n)/n^s=χ4(R C)/(R^s S^(2s) C^(3s)); for convergence/source series require appropriate s domain.

**Status:** EXACT_MULTIPLICATIVE_PROJECTION. **OEIS:** A006752 is decimal Catalan constant, NOT this endpoint weight sequence.

**Source:** [g21](https://drive.google.com/file/d/1RQ42yH_DVC_cpYR2h4wi5p4eJBI_DBVh/view). **Hypotheses:** χ4 on odds; s≥2 used for rational finite sums.

### F0190 — Positive mirrored Catalan projector

h_{E,s}(x)=x^(−s)+ε_E(E−x)^(−s) with ε_E=+1 for E≡2 mod4, −1 for E≡0 mod4, odd 3≤x≤M; h>0, nonincreasing in x and once-diagonal correction.

**Status:** EXACT_ANALYTIC_PROPERTY. **OEIS:** A006752 RELATED LIMIT ONLY.

**Source:** [g11](https://drive.google.com/file/d/1uaEMe_Ek_EuYeOBAxyhw01zYGpHqIkI-/view); [g07](https://drive.google.com/file/d/1nDylvl72KqN4X8gToev-Kltld1GpvDO9/view). **Hypotheses:** E=2M≥6; s>0; optional once diagonal only if x=M odd; not a complete Catalan constant.

### F0191 — Primorial-shift alternating χ4 phase and Abel cap

For z≥2, P_z≡2 mod4 and χ4(x+tP_z)=(−1)^tχ4(x) for odd x. Weighted monotone alternating complete ray has |Σ(−1)^t w_t|≤w_0.

**Status:** EXACT_PHASE_AND_BOUND. **OEIS:** No direct OEIS; A002110 primorial component.

**Source:** [g02](https://drive.google.com/file/d/1s6-u0-_39xV_SwYEczgRB3bQubcDvunX/view); [g21](https://drive.google.com/file/d/1RQ42yH_DVC_cpYR2h4wi5p4eJBI_DBVh/view). **Hypotheses:** Full raw q-ray before first-owner veto; veto may destroy cancellation and requires credit.

### F0192 — Owner-veto lower Bonferroni credit

For H_q activated and V_q=∪_{z<r<q}(H_q∩H_r), L_q=max(0,max_r w(S_qr),Σ_r w(S_qr)−Σ_{r<t}w(S_qr∩S_qt))≤w(V_q), hence Σ_q(w(H_q)−L_q)≥w(∪H_q).

**Status:** EXACT_FINITE_LOWER_AND_CAP. **OEIS:** No direct OEIS.

**Source:** [g03](https://drive.google.com/file/d/13yLRwZXFZZT29pumtOJAbkadEtRKd04k/view). **Hypotheses:** Fixed identical physical carrier, sign, weight; raw owner q>z and square activation; separate native J credit.

### F0193 — Sharp pairwise square-activated collision frontier

Let a<b first two primes >z, z≥3; all upper events H_q={q|U,q²≤U} on proper z-screen are disjoint if E−3<a²b. The first permitted pairwise event is U=a²b (E=a²b+3, x=3).

**Status:** EXACT_THRESHOLD_WITH_SHARPNESS. **OEIS:** Prime product transform A000040/A002110 related, no single sequence.

**Source:** [g04](https://drive.google.com/file/d/1DQizWFpGFdi82Lit1k6lCVABlbi2EMYZ/view). **Hypotheses:** Odd U, proper-screen eliminates small factors; not cubic a³ bound; activation p²≤U essential.

### F0194 — Four-active-owner product exclusion

Let a<b<c<d first four odd primes>z. For physical upper U≤E−3, four distinct labels with q²≤U require U≥abcd; so E−3<abcd implies ≤3 active labels.

**Status:** EXACT_PRODUCT_THRESHOLD. **OEIS:** Filtered prime block product A002110 transform.

**Source:** [g05](https://drive.google.com/file/d/1kpcX7aX7H3nAKm7uDMUhUo0wk16cMmOD/view). **Hypotheses:** z≥3, proper upper processed screen, odd U, finite active labels.

### F0195 — Third-order activated Bonferroni obstruction cap

Define S1=Σ_q w(H_q), S2=Σ_{q<r}w(H_q∩H_r), S3=Σ_{q<r<s}w(H_q∩H_r∩H_s), C3=S1−S2+S3; w(∪H_q)≤C3, with equality when E−3<abcd.

**Status:** EXACT_BONFERRONI. **OEIS:** Binomial A007318 component.

**Source:** [g05](https://drive.google.com/file/d/1kpcX7aX7H3nAKm7uDMUhUo0wk16cMmOD/view). **Hypotheses:** Same strictly positive weight and physical screen across S1,S2,S3; four-label frontier equality.

### F0196 — Optimized forest capacity gap and hybrid

For optimized acyclic Γ, Cforest−w(Y)=Σ_{x:k(x)>0} w(x)(k(x)−1−eΓ(x))≥0. Cnew=min(Cforest,C3) is a valid upper bound and strict gain depends on missing forest connectivity of blocked rows when C3 exact.

**Status:** EXACT_SAME_CARRIER_COMPARISON. **OEIS:** No direct OEIS.

**Source:** [g05](https://drive.google.com/file/d/1kpcX7aX7H3nAKm7uDMUhUo0wk16cMmOD/view). **Hypotheses:** Do not infer witness when four-cell lower bound is nonpositive; E=542,z=3 sample gain 1.

### F0197 — Activated CRT clipped tuple and proper rescue

For tuple T of unprocessed odd primes q>z, Q_T=∏q and sign rσ∈{1,3}, x≡E mod Q_T, x≡rσ mod4 gives x=ρ_T+4Q_T n; clipped upper bound min(M,E−qmax²), and |A_T|=raw-phase count+lower self rescues.

**Status:** EXACT_CRT_FINITE_COUNT. **OEIS:** A034386/A002110 period component.

**Source:** [g06](https://drive.google.com/file/d/1IzpYTwAjsvVxQT8ty8qXofboRpPYfOoi/view). **Hypotheses:** Distinct q, Q_T odd, processed upper prime-self impossible inside activated event, lower prime-self must be rescued.

### F0198 — Periodic-mask Abel discrepancy envelope

For periodic B_k∈{0,1} of period P, μ=(Σ_{k<P}B_k)/P, D_j=Σ_{k<j}(B_k−μ), δ+=max D_j, δ−=−min D_j, nonincreasing w_k>0: μW−δ_minus·w_0≤Σ B_k w_k≤μW+δ_plus·w_0.

**Status:** EXACT_SUMMATION_BY_PARTS_BOUND. **OEIS:** No scalar OEIS.

**Source:** [g07](https://drive.google.com/file/d/1nDylvl72KqN4X8gToev-Kltld1GpvDO9/view). **Hypotheses:** Correct formula upper δ+ * w0, lower δ− * w0; P>0, clipped prefix, signed discrepancy.

### F0199 — Exact periodic quotient/remainder mask count

C(a,b)=⌊b/P⌋A+prefix[b mod P]−⌊a/P⌋A−prefix[a mod P] for period P binary mask with A full-period population, prefix[t]=Σ_{k<t}B_k.

**Status:** EXACT_FINITE_PERIOD_COUNT. **OEIS:** A002110 period component when P prime product.

**Source:** [g07](https://drive.google.com/file/d/1nDylvl72KqN4X8gToev-Kltld1GpvDO9/view). **Hypotheses:** Half-open index [a,b), a≤b; same phase origin required.

### F0200 — Lower-proper-composite third-order upper charge

Lower events H^L_p={x∈F: p²≤x,p|x}, p>b: w(X)≤C^L_3=L1−L2+L3; equality below product of first four eligible distinct odd primes. Combine same-carrier lower/upper caps with max(Jcross,Jfirsttwo) physical credit.

**Status:** EXACT_BONFERRONI_AND_CONDITIONAL_PORTFOLIO. **OEIS:** No direct OEIS.

**Source:** [g09](https://drive.google.com/file/d/1nyRYQRspVGMbDSbeTWqOH_8kkGaotAPu/view). **Hypotheses:** Do not equate physical CC credit to native C26 J; e.g. b=0 frontier 3·5·7·11=1155.

### F0201 — Conditional physical-credit injection into native J

If φ:S_good↪J_native is injective, same carrier/eligibility, with native weight at least physical weight pointwise, then native J≥total physical credit; strict margin requires independent qFloor+jFloor≥hCap+bCap+1.

**Status:** CONDITIONAL_TRANSFER_TEMPLATE. **OEIS:** No OEIS.

**Source:** [g10](https://drive.google.com/file/d/1QIrPNfq7bouD3fX-UbxlSeZ2myIEzeDq/view). **Hypotheses:** Proposed source-to-Lean proof path, not installed native lemma; no automatic credit comparison.

### F0202 — Complete quotient-fiber interval

For N≥1,q≥1: {d≥1:⌊N/d⌋=q}={d:⌊N/(q+1)⌋<d≤⌊N/q⌋}; labelled row weights partition by fibers without losing owners or residues.

**Status:** ALIAS_RECIPROCAL_QUOTIENT. **OEIS:** No direct OEIS.

**Source:** [g4zip](https://drive.google.com/file/d/1Aslv2PuNRw0u-Lol7IowolDWe80re6kT/view). **Hypotheses:** Exact grouping only; quotient can combine admitted and blocked rows.. **Alias:** F0153

### F0203 — Reciprocal quotient fixed-point and zero-carry branch

If N=qd+r,0≤r<d, q=⌊N/d⌋>0, then ⌊N/q⌋=d+⌊r/q⌋. Fixed q=d iff d²≤N<d(d+1); factor fixed iff additionally r=0 => N=d².

**Status:** ALIAS_WITH_REFINED_BOUNDARY. **OEIS:** Squares A000290 related, not exact sequence.

**Source:** [g4zip](https://drive.google.com/file/d/1Aslv2PuNRw0u-Lol7IowolDWe80re6kT/view). **Hypotheses:** Zero carry does not force d²≤N; e.g. N=26,d=6.. **Alias:** F0153

### F0204 — Complementary modular reciprocity and quotient carry

E=2M=P1+P2: residues (m±r) mod q, sum ≡2m≡E mod q. Quotient carry Q_E=Q1+Q2+⌊(R1+R2)/q⌋ and R_E=(R1+R2) mod q.

**Status:** ALIAS_EUCLIDEAN_CARRY. **OEIS:** No direct OEIS.

**Source:** [gb03](https://drive.google.com/file/d/13Zuto-2-5R_HdnAULYdbntOC8f1Ugi1k/view); [gb04](https://drive.google.com/file/d/1UvsIId6T0vFCDc52L106Wcg0qytjivbc/view). **Hypotheses:** q>0; midpoint residue and E residue numerically equal iff q|M.. **Alias:** F0152

### F0205 — 5-LPF squarefree midpoint strict radius classes

If M=5∏_{i≥2}p_i, primes >5 distinct, for strict Goldbach pair with lower P2>3: r mod30∈{6,12,18,24}. For q7, eligible radius classes mod210: 24 if 7|M, 20 if 7∤M, after P2=3/7 exceptions.

**Status:** EXACT_MODULAR_CLASS_RESTRICTION. **OEIS:** A000040 primes; A005117 squarefree set related.

**Source:** [gb03](https://drive.google.com/file/d/13Zuto-2-5R_HdnAULYdbntOC8f1Ugi1k/view); [gb04](https://drive.google.com/file/d/1UvsIId6T0vFCDc52L106Wcg0qytjivbc/view). **Hypotheses:** Prime P2=3 possible sole mod30 exception; P2=7 only when M mod6=1 and 7∤M. Not survivor existence theorem.

### F0206 — Exact placement gap signature from physical positions

For selected n1<...<nk physical positions, ExactGapSignature=(n2−n1−1,...,nk−n{k−1}−1), with all gaps ≥0 and telescoping sum Σgaps=nk−n1−(k−1).

**Status:** EXACT_POSITIONAL_IDENTITY. **OEIS:** No direct OEIS until specific positions selected.

**Source:** [gb04](https://drive.google.com/file/d/1UvsIId6T0vFCDc52L106Wcg0qytjivbc/view). **Hypotheses:** k≥2; source defines selected positions, not necessarily consecutive primes in the global integers.

## Bounded result evidence

- GSP01: complete selected even range E=10,000..100,000 (45,001 values). Highest observed G(99,330)=2168; minimum 92; no one-pair targets. This is a bounded census, not a monotonicity or universal lower bound.
- MathReviewQuestions G4: reported 180,300 finite reciprocal `(N,d)` states and 592 exact Wave/quotient crosswalk rows; receipts preserved in the provided package. No new kernel compile.
- Independent additional check for this registry: exact shifted-origin raw Wave count against direct residue scan on 98 even E values (6..200), four z cutoffs: **392 checked configurations**, all matched.

## Source and authorship status

Research documents and actual package receipts support the identities stated. The R01 numerical counters are transcribed from those source records; where not independently replayed, they remain source-reported finite evidence. No proof-of-Goldbach global strictness, no new Lean compilation or installation. Corrections concerning unrelated Stage 5 hold are not inferred project wide.

**Next:** R02 — S1Math-Living-Ledger (467 direct files in original planning snapshot), metadata-first partition and source-authoritative version deduplication, formula F0207 onward.
