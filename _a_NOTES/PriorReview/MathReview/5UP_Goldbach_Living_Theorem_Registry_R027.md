# 5UP–MUR–Space — Complete Living Goldbach Theorem Registry R027

**Parent R026 SHA256:** `2565c6c0b1a82b4ad40552f0adc2f5e8333daf95a104108731a2c4322710af34`. **Append-only:** 737 R026 theorem records and 155 source records preserved byte-for-byte.

**R027:** 24 new entries; **761** total theorem records and **160** total source records.

## Universal R027 mathematics

The signed squarefree high-divisor site tail t_D equals `−Σ_{e|g/r,D/r<e≤D}μ(e)` by R026 pivot cancellation. R027 charges each source site only `max(0,−t_D)` and each cofactor site only `max(0,t_D)`. Grouping signed site tails by the unique least active pivot r further improves the bound because positive part is subadditive.

With signed groups T_A(r),T_B(r), define `H27grp=Σ_r[max(0,−T_A(r))+max(0,T_B(r))]`. Then universally `L26≤L27site≤L27grp=V_D−H27grp+s−u≤S_z−U_z≤G(E)`. The signed group totals have exact first-pivot CRT progression expressions in terms of N_A(r,e),N_B(r,e), with first-pivot exclusion and physical species preserved.

## Bounded results and research status

- Primary: 216 even targets, 431 cutoffs, 8 sitewise improvements, 216 z² positive.
- Grouped: 24 improved policies, 216 z² positive, maximum group extra gain 5491.
- Independent SPF: 31 targets, 61 cutoffs through E=10000002, all checked parent and R027 values matched.
- E=6,006,002: R026 +5,619, R027site +6,294, R027group +10,059; separate true source/cofactor margin +13,749.
- Exact group lemma is universal conditional arithmetic; all-even strict positivity is an independent OPEN estimate. Native R027 Lean host compile pending.

## Complete living theorem entries R001–R027

### GBC-MATH-0001: Even-target countercase predicate
**Introduced:** R001 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** Countercase(E) :⇔ for all p,q∈ℕ, if Prime(p) and Prime(q) then p+q ≠ E.
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** A countercase is defined solely as the negation of prime-pair existence; not by an estimated capacity.
**Dependencies:** 
**Sources:** PR-SYN1, V71-C9
**Native Lean:** 
**Notes:** 

### GBC-MATH-0002: Canonical odd physical radius domain
**Introduced:** R001 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** R_M={R∈ℕ | R≤M−3 and R≡M−1 (mod 2)}; L_R=M−R; U_R=M+R.
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** The parity condition ensures both endpoints are odd; R≥0 and R≤M−3 ensure endpoints≥3.
**Dependencies:** 
**Sources:** PR-SYN1, PR-V69, KR-C7
**Native Lean:** 
**Notes:** 

### GBC-MATH-0003: Midpoint sum and physical parity
**Introduced:** R001 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For R∈R_M: L_R+U_R=2M, 3≤L_R≤M≤U_R≤2M−3; L_R and U_R are odd.
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** Substitute L_R=M−R and U_R=M+R, then use radius bound and parity.
**Dependencies:** GBC-MATH-0002
**Sources:** PR-SYN1, PR-V69
**Native Lean:** 
**Notes:** 

### GBC-MATH-0004: Odd prime-pair physical bijection
**Introduced:** R001 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** {R∈R_M | Prime(L_R)∧Prime(U_R)} ↔ {(p,q) | Prime(p)∧Prime(q)∧3≤p≤q∧p+q=E}.
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** Forward sends R to (M−R,M+R); reverse maps ordered pair to R=M−p; parity and bounds follow from odd primes.
**Dependencies:** GBC-MATH-0002, GBC-MATH-0003
**Sources:** PR-SYN1, PR-V69, V71-C9
**Native Lean:** 
**Notes:** 

### GBC-MATH-0005: Physical witness and blocked partition
**Introduced:** R001 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** G_M={R∈R_M | Prime(L_R)∧Prime(U_R)}; B_M={R∈R_M | ¬(Prime(L_R)∧Prime(U_R))}.
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** Both sets explicitly use proper physical endpoints; source-prime/self-zero is not a composite obstruction.
**Dependencies:** GBC-MATH-0002, GBC-MATH-0003
**Sources:** PR-SYN1, PR-SYN2
**Native Lean:** 
**Notes:** 

### GBC-MATH-0006: Perfect Anti-Shield is witness emptiness
**Introduced:** R001 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** G_M=∅ ⇔ B_M=R_M ⇔ ∀R∈R_M, ¬(Prime(L_R)∧Prime(U_R)).
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** The blocked family is exactly the complement of the witness family within R_M.
**Dependencies:** GBC-MATH-0005
**Sources:** PR-SYN1, PR-SYN3, PR-V69
**Native Lean:** 
**Notes:** 

### GBC-MATH-0007: Countercase iff physical total blocking
**Introduced:** R001 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Countercase(2M) ⇔ G_M=∅ ⇔ B_M=R_M.
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** Apply the odd-pair bijection, noting any prime pair of E≥6 must be odd: a pair with 2 implies the other is even ≥4 and not prime.
**Dependencies:** GBC-MATH-0001, GBC-MATH-0004, GBC-MATH-0006
**Sources:** V71-C9, PR-SYN1
**Native Lean:** 
**Notes:** 

### GBC-MATH-0008: Physical partition cardinal balance
**Introduced:** R001 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** |G_M|+|B_M|=|R_M|; |R_M|=floor((M−1)/2).
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** G and B are a disjoint finite partition; count the parity-constrained integers from 0 to M−3.
**Dependencies:** GBC-MATH-0002, GBC-MATH-0005
**Sources:** PR-SYN1, PR-V69
**Native Lean:** 
**Notes:** 

### GBC-MATH-0009: Strict physical capacity equivalence
**Introduced:** R001 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** |B_M|<|R_M| ⇔ |G_M|>0 ⇔ ¬Countercase(2M).
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** Use finite disjoint partition cardinality, plus countercase-to-witness equivalence.
**Dependencies:** GBC-MATH-0007, GBC-MATH-0008
**Sources:** PR-SYN1, PR-SYN2
**Native Lean:** 
**Notes:** 

### GBC-MATH-0010: Countercase excludes strict obstruction budget
**Introduced:** R001 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** DERIVED_ELEMENTARY
**Statement:** If B_M⊆C⊆R_M and |C|<|R_M|, then ¬Countercase(2M).
**Scope:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.
**Derivation / proof obligation:** Inclusion gives |B_M|≤|C|; the strict budget and theorem GBC-MATH-0009 imply a witness. C must be independently defined.
**Dependencies:** GBC-MATH-0009
**Sources:** PR-SYN3, KR-C4
**Native Lean:** 
**Notes:** 

### GBC-MATH-0011: Base even target four
**Introduced:** R001 | **Kind:** FINITE_BASE_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** 4=2+2 with Prime(2), so ¬Countercase(4).
**Scope:** E=4; M=2 is outside odd physical M≥3 domain.
**Derivation / proof obligation:** Direct base case; do not enlarge the M≥3 odd radius carrier by fiat.
**Dependencies:** GBC-MATH-0001
**Sources:** V71-C9, PR-SYN1
**Native Lean:** 
**Notes:** 

### GBC-MATH-0012: Global countercase exclusion equivalence
**Introduced:** R001 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** DERIVED_LOGICAL_EQUIVALENCE
**Statement:** (∀E≥4, Even(E)→¬Countercase(E)) ⇔ (∀E≥4, Even(E)→∃ prime p,q, p+q=E).
**Scope:** Every even E≥4.
**Derivation / proof obligation:** Expand the definition of Countercase under classical logic. This is an exact logical equivalence, not a proof of the premise.
**Dependencies:** GBC-MATH-0001, GBC-MATH-0011
**Sources:** V71-C9, PR-SYN3
**Native Lean:** 
**Notes:** 

### GBC-MATH-0013: Native V56 witness equivalence
**Introduced:** R001 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** SOURCE_REPORTED_EXISTING; ADAPTER_NOT_COMPILED
**Statement:** The native Goldbach witness set is extensionally equivalent to the physical prime-pair radius set with the appropriate endpoint correspondence.
**Scope:** M≥3; native UnitProgression/paired radius conventions.
**Derivation / proof obligation:** Check actual native radius/source conversion and theorem types before importing. Do not identify the Lean sets by guessed names.
**Dependencies:** GBC-MATH-0004, GBC-MATH-0005
**Sources:** PR-V69, KR-C7, V71-C9
**Native Lean:** UnitProgression.goldbachSet, V56 physical witness offsets, TrackA_RestrictedFrame_v0_3_1
**Notes:** 

### GBC-MATH-0014: Source/tail physical obstruction balance
**Introduced:** R001 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING
**Statement:** G(M)+T(M,z)=S(M,z) with S=|v65cBaseSafe M z|, T=|v65cTailLoss M z|, G=|UnitProgression.goldbachSet M|.
**Scope:** M≥3, legal native cutoff z and same physical carrier.
**Derivation / proof obligation:** Native L1 relation reported in the ProjectReview V69 audit; equality depends on exact same-carrier definitions.
**Dependencies:** GBC-MATH-0013
**Sources:** PR-V69, PR-SYN3
**Native Lean:** v65cBaseSafe, v65cTailLoss, UnitProgression.goldbachSet
**Notes:** 

### GBC-MATH-0015: Prefix owner-mass balance
**Introduced:** R001 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** remainingOwnerMass M z + |goldbachSet M| = prefixReserve M z.
**Scope:** M≥3 and legal processed odd-prime cutoff z; native TrackA prefix.
**Derivation / proof obligation:** The source defines prefix reserve independently as a proper prime-filter survivor count and assigns unique first owners; strictness is not automatic.
**Dependencies:** GBC-MATH-0013
**Sources:** KR-C1
**Native Lean:** TrackA_ExactPrefixOwnerLedger_v0_1_1.remainingOwnerMass, TrackA_ExactPrefixOwnerLedger_v0_1_1.prefixReserve
**Notes:** 

### GBC-MATH-0016: Native prefix strict-gap witness condition
**Introduced:** R001 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** remainingOwnerMass M z < prefixReserve M z ⇔ |goldbachSet M|>0.
**Scope:** M≥3, native proper-prefix definitions and legal cutoff z.
**Derivation / proof obligation:** Rearrange GBC-MATH-0015 in natural-number cardinal arithmetic, keeping the underlying proof sources and same frame.
**Dependencies:** GBC-MATH-0015
**Sources:** KR-C1, KR-C7
**Native Lean:** ownerMass_lt_prefix_iff_pp_pos, TrackA_ExactPrefixOwnerLedger_v0_1_1
**Notes:** 

### GBC-MATH-0017: Bilateral Q-star compensation ledger
**Introduced:** R001 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING
**Statement:** G(M)+H(M,z)+B*(M,z)=|Q*(M,z)|+J(M,z).
**Scope:** Legal V69/V70 cubically constrained midpoint/cutoff; coherent physical owner layers.
**Derivation / proof obligation:** Exact bilateral source/first-owner/SS-credit accounting is reported from V69 sources. Do not substitute B111 collision counts for J without an explicit bridge.
**Dependencies:** GBC-MATH-0013
**Sources:** PR-V69, PR-SYN3
**Native Lean:** V69B/C bilateral ledger, Q*, J SS intersection credit
**Notes:** 

### GBC-MATH-0018: Bilateral independent strict-margin certificate
**Introduced:** R001 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** CONDITIONAL_MATHEMATICAL_THEOREM; UNIFORM_PREMISE_OPEN
**Statement:** If q_floor≤|Q*|, j_floor≤J, H+B*≤b_cap and q_floor+j_floor≥b_cap+1 then G(M)≥1.
**Scope:** Legal V69/V70 same midpoint/cutoff; independent bounds q_floor,j_floor,b_cap.
**Derivation / proof obligation:** Apply GBC-MATH-0017 and integer inequalities. The certificate floors/caps must not depend circularly on knowing a witness.
**Dependencies:** GBC-MATH-0017
**Sources:** PR-V69, V71-C10
**Native Lean:** v69_absolute_goldbach_floor_of_bilateral_credit, V71 C10 native residue caps, V71 C11 planned carrier/credit floors
**Notes:** 

### GBC-MATH-0019: Exact signed target-advance conservation
**Introduced:** R001 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** TRACKF_REGISTERED; TRACKA_STATIC_SOURCE_AUDITED
**Statement:** |New|+|Lost|=|Old|+|Gained|+|Entrants| where transported populations and entrants are defined explicitly.
**Scope:** Finite physical row-index frames; next target E+2; valid frame transport.
**Derivation / proof obligation:** Existing Track F ESR6 and TrackA SignedTargetAdvance finite-set accounts use signed equalities; do not assume witnessed gains dominate without independent certificates.
**Dependencies:** GBC-MATH-0004
**Sources:** PR-SYN2, KR-C7, PR-INTAKE
**Native Lean:** TrackF_ES_SignedPhysicalContinuance, TrackA_SignedTargetAdvance_v0_4_2.card_signed_advance
**Notes:** 

### GBC-MATH-0020: Countercase uniform exclusion remains open
**Introduced:** R001 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_NOT_PROVED
**Statement:** Construct an independent, unconditional argument that |G_M|>0 (equivalently B_M≠R_M) for all M≥3.
**Scope:** Every M≥3.
**Derivation / proof obligation:** Neither exact decomposition nor a finite census supplies this universal strict inequality. Candidate routes: native Wave/Prefix/Flicker transfer, signed physical target advance, independent V71 carrier floor and credit.
**Dependencies:** GBC-MATH-0007, GBC-MATH-0009, GBC-MATH-0010, GBC-MATH-0018, GBC-MATH-0019
**Sources:** PR-SYN3, PR-V69, PR-REBASE, V71-C10
**Native Lean:** 
**Notes:** 

### GBC-OP-0001: Full modular-signature grid state
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For X>=0,m>=2: Q_m(X)=X div m, r_m(X)=X mod m, 0<=r_m(X)<m, X=m*Q_m(X)+r_m(X).
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Euclidean division uniqueness.
**Dependencies:** GBC-MATH-0003
**Sources:** WV-GRID, WV-REF, PR-REBASE
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0002: Downward integer-grid step and carry
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** At fixed m>=2: (Q,r) for X->X+1 becomes (Q,r+1) when r<m-1, or (Q+1,0) when r=m-1.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Write X=Qm+r and divide X+1.
**Dependencies:** GBC-OP-0001
**Sources:** WV-GRID, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0003: Upward integer-grid step and borrow
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For X>0 at fixed m>=2: X->X-1 maps (Q,r) to (Q,r-1) if r>0, or (Q-1,m-1) if r=0 (the latter requires Q>=1).
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Exact subtraction and Euclidean bounds.
**Dependencies:** GBC-OP-0001
**Sources:** WV-GRID, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0004: Rightward modulus-grid step and quotient recomputation
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** At fixed X,m>=2: move m->m+1; new (Q',r') = (X div (m+1),X mod (m+1)). If the quotient stays Q, then r'=r-Q; this conditional case requires r>=Q.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** X=Qm+r=Q(m+1)+(r-Q); if r<Q the quotient cannot stay Q.
**Dependencies:** GBC-OP-0001
**Sources:** WV-GRID, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0005: Leftward modulus-grid step and quotient recomputation
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** At fixed X and m>=3: move m->m-1; new pair by division. If quotient remains Q, r'=r+Q, with requirement r+Q<m-1.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** X=Q(m-1)+(r+Q).
**Dependencies:** GBC-OP-0001
**Sources:** WV-GRID, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0006: Down-right diagonal shear with quotient-boundary guard
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Move (X,m)->(X+1,m+1). If new quotient remains Q, r'=r-(Q-1), provided 0<=r-(Q-1)<m+1; otherwise recompute quotient and carry.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** X+1=Q(m+1)+r-(Q-1).
**Dependencies:** GBC-OP-0002, GBC-OP-0004
**Sources:** WV-GRID, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0007: Up-left diagonal shear with quotient-boundary guard
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For X>=1,m>=3 move (X,m)->(X-1,m-1). If new quotient stays Q, r'=r+(Q-1), provided 0<=r+Q-1<m-1.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** X-1=Q(m-1)+(r+Q-1).
**Dependencies:** GBC-OP-0003, GBC-OP-0005
**Sources:** WV-GRID, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0008: Factorial Lighthouse and primorial prime-zero spine
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For N>=2 set A=N!, P=product of primes p<=N and Gamma=A/P. Every m in [2,N] divides A; every prime p<=N divides P and A. A resets lower full-signature residuals; P resets lower prime residuals only.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** m|N! for m<=N; prime support of factorial, P|A.
**Dependencies:** GBC-OP-0001
**Sources:** WV-REF, WV-PREFIX, WV-STEP1
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0009: Unique anchored Wave / Prefix/copy decomposition
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For X>=0, A=Gamma P, P>0, Gamma>0: X=jA+cP+r uniquely with j=X div A, 0<=c<Gamma, 0<=r<P; r is the primorial residue, c the within-factorial copy, j the factorial segment.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Two nested Euclidean divisions: X=jA+u then u=cP+r.
**Dependencies:** GBC-OP-0008
**Sources:** WV-PREFIX, WV-STEP1, PR-REBASE
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0010: Bidirectional anchored-to-FMS coordinates
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For x=jA+cP+r and any m>=2, FMS_m(x) is uniquely ((jA+cP+r) div m,(jA+cP+r) mod m). For m|A, Q_m(x)=j(A/m)+Q_m(cP+r), r_m(x)=r_m(cP+r).
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Euclidean division and m|A, retaining all quotient/copy information.
**Dependencies:** GBC-OP-0001, GBC-OP-0009
**Sources:** WV-REF, WV-STEP1, KR-C1
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0011: PrefixFilter conditional admissibility, not primality
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** With P=product of primes <=N, x=jA+cP+r is Prefix-safe iff gcd(r,P)=1 (equivalently gcd(x,P)=1). This excludes all lower proper factors but is not a prime predicate.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** P|A; gcd(cP+r,P)=gcd(r,P); e.g. x=25 in WaveSet 1 of 4!=24 has r=1 mod 6 but is composite.
**Dependencies:** GBC-OP-0009
**Sources:** WV-PREFIX, WV-STEP1, KR-C1
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0012: Correct prime-step factorial support refinement
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** If N+1=p prime, then A_{N+1}=p A_N, P_{N+1}=pP_N and Gamma_{N+1}=Gamma_N.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Factorial recurrence and insertion of exactly one new prime into rad(N!).
**Dependencies:** GBC-OP-0008
**Sources:** WV-STEP1, WV-NEXTPRIME
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0013: Correct composite-step factorial support refinement
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** If N+1=c is composite, A_{N+1}=cA_N, P_{N+1}=P_N and Gamma_{N+1}=c Gamma_N. The prime-condition bitmap repeats rather than acquiring a new prime exclusion.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Factorial recurrence; all prime factors of c are <=N.
**Dependencies:** GBC-OP-0008
**Sources:** WV-STEP1, WV-PREFIX
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0014: Next-prime lifts lose one residue copy
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** If p>N is the next prime and gcd(r,P_N)=1, among p lifts r+kP_N (0<=k<p), exactly one is divisible by p and p-1 retain gcd(.,pP_N)=1.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** P_N invertible modulo p; unique solution k=-r P_N^{-1} mod p.
**Dependencies:** GBC-OP-0012, GBC-OP-0011
**Sources:** WV-STEP1, WV-PREFIX
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0015: Next-prime WaveSet strike phase
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For prime p>N, gcd(A,p)=1. At fixed full factorial Prefix slot u, p|(jA+u) iff j=-u A^{-1} mod p; the raw strike returns after p WaveSets.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Multiplicative inverse exists since every prime factor of A is <=N.
**Dependencies:** GBC-OP-0009, GBC-OP-0008
**Sources:** WV-NEXTPRIME, WV-FLICKER
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0016: Next-highest-prime proper strike is first owner
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Let p be least prime>N, x=jA+u>p and gcd(u,P_N)=1. If p|x then LPF(x)=p; prime-source self-zero x=p does not count as proper composite obstruction.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** No prime <=N divides x and no prime lies strictly between N and p.
**Dependencies:** GBC-OP-0011, GBC-OP-0015
**Sources:** WV-NEXTPRIME, KR-C5
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0017: Exact raw q shadow and Wave index periodicity
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For q>N prime, H_q(j)=#{u:0<=u<A, gcd(u,P)=1, q|(jA+u)}. Then H_q(j+q)=H_q(j).
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Fixed u divisibility unchanged on adding qA; Prefix is fixed.
**Dependencies:** GBC-OP-0011, GBC-OP-0015
**Sources:** WV-FLICKER, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0018: Raw strike complete-cycle conservation
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For any q>N prime, sum_{h=0}^{q-1} H_q(j+h) = Gamma*phi(P), the exact number of full Prefix-safe factorial slots.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** For each full slot u, j+h covers all q phases and is divisible by q exactly once.
**Dependencies:** GBC-OP-0017, GBC-OP-0009
**Sources:** WV-FLICKER, WV-NEXTPRIME
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0019: Raw higher-prime quotient/boundary Flicker split
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Let Gamma=a_q q+rho_q (0<=rho_q<q). Then H_q(j)=a_q phi(P)+E_q(j) for an integer 0<=E_q(j)<=phi(P).
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Each of the phi(P) safe base primorial residues has Gamma translated copies; an arithmetic progression modulo q has a_q or a_q+1 strikes.
**Dependencies:** GBC-OP-0017, GBC-OP-0009
**Sources:** WV-FLICKER, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0020: Exact Flicker remainder-cycle conservation
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For q>N prime with Gamma=a_q q+rho_q: sum_{h=0}^{q-1} E_q(j+h)=rho_q phi(P).
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Subtract q a_q phi(P) from cycle conservation.
**Dependencies:** GBC-OP-0018, GBC-OP-0019
**Sources:** WV-FLICKER
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0021: LPF first-owner Wave population
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For prime q>N, D_q(j)=#{t>=q: jA<=qt<(j+1)A, LPF(t)>=q}, with t>=2 and LPF(t) defined. All q first-owner fibers are disjoint and q cannot own a composite below q^2.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** If q is LPF(qt) then no smaller prime divides t, and conversely; q^2 activates proper ownership.
**Dependencies:** GBC-OP-0011, GBC-MATH-0007
**Sources:** WV-FLICKER, KR-C5, PR-SYN3
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0022: Inherited/frontier owner activation split
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Inherited q have q^2<jA; new frontier q satisfy jA<=q^2<(j+1)A. This partitions all q with q^2<(j+1)A, with exact endpoint conventions.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Cut the active range by q^2<jA vs >=jA.
**Dependencies:** GBC-OP-0021
**Sources:** WV-FLICKER, KR-C6
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0023: Exact first-owner segment transfer
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Let D(j)=sum_{q>N} D_q(j) over active primes. Signed transfer T_j=D(j+1)-D(j) decomposes over inherited owners and newly active frontier owners; it is not generally equal to raw H_q(j+1)-H_q(j).
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Unique LPF first owner prevents overlap; subtraction of finite sums; raw q-strike can be claimed first by a smaller prime.
**Dependencies:** GBC-OP-0021, GBC-OP-0022, GBC-MATH-0019
**Sources:** WV-FLICKER, KR-C1, PR-SYN3
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0024: MUR reflection of physical WaveSet
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For E=2M and x=jA+u with 3<=x<=M, define y=E-x, R=M-x. Then (x,y)=(M-R,M+R), x+y=E, and j->j+1 at fixed u sends (x,y)->(x+A,y-A), R->R-A whenever both windows remain physical.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Direct expansion of x=jA+u; no coordinate approximation.
**Dependencies:** GBC-MATH-0003, GBC-OP-0009
**Sources:** WV-REFLECT, KR-C1
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0025: Paired lower-fiber residual invariance under mirrored window advance
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For m|A, reflected move (x,y)->(x+A,y-A) has r_m(x+A)=r_m(x), r_m(y-A)=r_m(y); quotient increments by +A/m on x and -A/m on y provided y>=A.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Division identities for integral multiples of m.
**Dependencies:** GBC-OP-0010, GBC-OP-0024
**Sources:** WV-REFLECT, WV-REF, KR-C1
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0026: Paired PrefixFilter and synchronized-shadow classes
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** If P|A, x=jA+u,y=E-jA-u, then gcd(x,P)=gcd(u,P) and gcd(y,P)=gcd(E-u,P). For odd p|P, if p|E the x/y forbidden residue classes coincide; otherwise they are distinct.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Reduction modulo p, y=E-x; exact membership, not a primality guarantee.
**Dependencies:** GBC-OP-0011, GBC-OP-0024
**Sources:** WV-PREFIX, WV-REFLECT
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0027: Target +2k source-preserving signed transport
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For integer k>=0, fixed lower x, E->E+2k moves y=E-x to y+2k, M->M+k, R=M-x->R+k. For any finite compatible row-index frame, |new|-|old|=|gained|-|lost|.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Direct endpoint arithmetic and finite set gained/lost partition; actual witnesses may change.
**Dependencies:** GBC-OP-0024, GBC-MATH-0019
**Sources:** KR-C7, PR-SYN2
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0028: Euclidean Wave–Shear coupling on one physical span
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For physical interval length B>=0 and divisor d>=1: B=k_d d+h_d, k_d=B div d, h_d=B mod d. k and h are constrained by the same B.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Division algorithm; not a theorem of cross-modulus nonclustering.
**Dependencies:** GBC-OP-0001
**Sources:** WV-REF, PR-B118
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0029: Constant-shear plateau residual law
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For B>=1,k>=1 and d>=1: floor(B/d)=k iff B/(k+1)<d<=B/k (real inequalities). On that plateau h_d=B-k d is strictly decreasing in d.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Integer quotient inequalities and slope -k.
**Dependencies:** GBC-OP-0028
**Sources:** WV-GRID, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0030: Exact boundary-bit physical interval occupancy
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For integer interval (a,a+B], modulus d>=1 and residue beta mod d, with B=k d+h and gamma=(beta-a-1) mod d: count{x:a<x<=a+B,x=beta mod d}=k+1[gamma<h].
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Count k complete residue periods plus h consecutive remaining positions; exact irrespective of big CRT period.
**Dependencies:** GBC-OP-0028
**Sources:** PR-B118, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0031: Boundary bit vanishes for a complete local period
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Under GBC-OP-0030, if B mod d=0 then the interval occupancy is exactly B/d and its remainder indicator is zero, independent of start or beta.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** h=0 makes [gamma<h] false.
**Dependencies:** GBC-OP-0030
**Sources:** PR-B118, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0032: Shear-plateau monotonic residual does not bound boundary-hit clustering
**Introduced:** R002 | **Kind:** COUNTEREXAMPLE_TO_UNPROVED_INFERENCE | **Status:** EXACT_COUNTEREXAMPLE
**Statement:** Counterexample to proposed automatic nonclustering: B=20; for every integer d=11,...,19, the remainder h_d=20-d declines from 9 to 1, yet counting x=1 mod d on [1,20] gives boundary bit 1 for all nine moduli.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** For a=0, beta=1, gamma=0<h_d whenever h_d>0. Coupled Wave/Shear alone permits clustering.
**Dependencies:** GBC-OP-0029, GBC-OP-0030
**Sources:** WV-GRID, PR-B118
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0033: Quotient-band crossing need not pass through a zero remainder
**Introduced:** R002 | **Kind:** COUNTEREXAMPLE_TO_UNPROVED_INFERENCE | **Status:** EXACT_COUNTEREXAMPLE
**Statement:** Counterexample: B=20, at d=7, floor(20/7)=2 and h=6; at d=6, floor(20/6)=3 and h=2. Quotient rises even though both boundary remainders are nonzero.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** Direct Euclidean divisions; a quotient jump is not equivalent to divisibility of B by the visited d.
**Dependencies:** GBC-OP-0028, GBC-OP-0029
**Sources:** WV-GRID, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0034: Batch118 CRT boundary bit is an exact local Wave–Shear count
**Introduced:** R002 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For generic external B118 pair (q,s), s odd prime, gcd(q,s)=1, s does not divide E, R_{q,s}>q: m=2s, B=R_{q,s}-q; beta is unique odd r residue with qr=E mod s. N_{q,s}=B div m + 1[((beta-q-1) mod m)<(B mod m)].
**Scope:** B118 generic external branch, physical clipped interval nonempty, q,s odd primes > z and <= H, q != s, s does not divide E
**Derivation / proof obligation:** Directly apply physical interval occupancy to (q,R] and m=2s; includes quotient and remainder and carries physical clip. Does not imply global aggregate cancellation.
**Dependencies:** GBC-OP-0030, GBC-MATH-0020
**Sources:** PR-B118, WV-REF
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-OP-0035: Uniform nontrivial aggregate boundary bound remains a separate theorem
**Introduced:** R002 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_UNIFORM_BOUND
**Statement:** Neither B=k d+h nor piecewise linear h_d alone proves a saving in sums of coupled indicators with d-dependent offsets and physical interval lengths. An independently proved bound or a different physical countercase contradiction is required.
**Scope:** Integers/naturals subject to displayed positivity and domain restrictions
**Derivation / proof obligation:** GBC-OP-0032 and 0033 invalidate proposed unconditional nonclustering and zero-boundary-crossing shortcuts.
**Dependencies:** GBC-OP-0032, GBC-OP-0033, GBC-OP-0034, GBC-MATH-0020
**Sources:** PR-B118, PR-V69
**Native Lean:** 
**Notes:** Mathematical statement; kernel adapter and compilation not asserted.

### GBC-REL-0001: Finite lower-source and radius carriers are bijective
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Let X_M={x odd:3<=x<=M}. The map R↦M−R is a bijection R_M↔X_M with inverse x↦M−x.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** Endpoints and parity are preserved; inverse maps satisfy inverse identities; do not include the E=4 base in this odd carrier.
**Dependencies:** GBC-MATH-0002, GBC-MATH-0003
**Sources:** PR-SYN1, KR-D2
**Native Lean:** FiveUP.goldbachReflection
**Notes:** 

### GBC-REL-0002: Mirrored physical prime-witness source set
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Let W_M={R∈R_M:Prime(M−R)∧Prime(M+R)}. Its lower-source image is {x∈X_M:Prime(x)∧Prime(2M−x)}; image and inverse preserve membership.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** Apply the bijection from REL-0001 to the two-prime predicate.
**Dependencies:** GBC-MATH-0004, GBC-OP-0024, GBC-REL-0001
**Sources:** PR-SYN1, KR-D2
**Native Lean:** FiveUP.image_goldbachZeroMultiplicitySet_eq_goldbachSet
**Notes:** 

### GBC-REL-0003: Native zero-obstruction multiplicity set maps bijectively to Goldbach set
**Introduced:** R003 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** For M>=2, the native zero-obstruction-multiplicity offset Finset maps under R↦M−R bijectively onto native goldbachSet M, with equal cardinality.
**Scope:** M>=2; native goldbachOffsetSpace M and goldbachZeroMultiplicitySet M; retain their authored domain.
**Derivation / proof obligation:** Source reports image equality, injOn, card equality. Do not assume its offset domain equals R_M for M=2 without an explicit case bridge.
**Dependencies:** GBC-MATH-0013, GBC-REL-0002
**Sources:** KR-D2
**Native Lean:** FiveUP.goldbachZeroMultiplicitySet_card_eq_goldbachSet_card, FiveUP.image_goldbachZeroMultiplicitySet_eq_goldbachSet, FiveUP.goldbachReflection_injOn
**Notes:** 

### GBC-REL-0004: Native zero multiplicity iff both reflected endpoints prime
**Introduced:** R003 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** goldbachObstructionMultiplicity M R = 0 iff Prime(M−R) and Prime(M+R), with native offset membership required when converting to the zero-multiplicity Finset.
**Scope:** M>=2; R+2<=M for the pointwise iff; membership iff additionally uses goldbachOffsetSpace M.
**Derivation / proof obligation:** Use source-authored square-root prime-generator cutoff for proper endpoint obstructions; retain small source-prime exceptions.
**Dependencies:** GBC-MATH-0005, GBC-REL-0003
**Sources:** KR-D2
**Native Lean:** FiveUP.goldbachObstructionMultiplicity_eq_zero_iff_primes, FiveUP.mem_goldbachZeroMultiplicitySet_iff_primes
**Notes:** 

### GBC-REL-0005: Native incidence redundancy strict-capacity criterion
**Introduced:** R003 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** (M−1)+goldbachTotalRedundancy M = card(goldbachSet M)+goldbachTotalIncidence M. Hence card(goldbachSet M)>0 iff goldbachTotalIncidence M < (M−1)+goldbachTotalRedundancy M.
**Scope:** M>=2, native incidence and redundancy definitions.
**Derivation / proof obligation:** An exact equivalent criterion; not independently proved global strictness.
**Dependencies:** GBC-REL-0003, GBC-REL-0004, GBC-MATH-0009
**Sources:** KR-D2
**Native Lean:** FiveUP.goldbachSet_card_pos_iff_incidence_lt_capacity
**Notes:** 

### GBC-REL-0006: Proper prime factor exists exactly for a composite natural endpoint
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For n>=2, (∃p:Prime(p)∧p|n∧p<n) ↔ ¬Prime(n). The divisor inequality p<n excludes self-prime zero.
**Scope:** n>=2
**Derivation / proof obligation:** Use least prime factor when n is composite; prime has no smaller positive prime divisor.
**Dependencies:** GBC-MATH-0005, GBC-OP-0016
**Sources:** PR-SYN1, KR-C1, KR-D2
**Native Lean:** FiveUP.composite_endpoint_has_small_obstruction
**Notes:** 

### GBC-REL-0007: Lower and upper proper-hit physical subsets
**Introduced:** R003 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** LHit_M={R∈R_M:∃p Prime(p),p|(M−R),p<M−R}; UHit_M={R∈R_M:∃p Prime(p),p|(M+R),p<M+R}.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** The sets are physical radius subsets, not unfiltered raw divisibility classes.
**Dependencies:** GBC-REL-0006, GBC-MATH-0005
**Sources:** PR-SYN1, KR-D2
**Native Lean:** 
**Notes:** 

### GBC-REL-0008: Physical blocked union equals lower/upper proper-hit union
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** B_M = LHit_M ∪ UHit_M; W_M = R_M \ (LHit_M ∪ UHit_M).
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** Pointwise apply prime iff no proper factor to both endpoints.
**Dependencies:** GBC-MATH-0005, GBC-REL-0006, GBC-REL-0007
**Sources:** PR-SYN1, KR-D2
**Native Lean:** 
**Notes:** 

### GBC-REL-0009: Exact paired-hit overlap compensation
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** |B_M| + |LHit_M∩UHit_M| = |LHit_M|+|UHit_M|; hence |W_M| = |R_M|−|LHit_M|−|UHit_M|+|LHit_M∩UHit_M| over integers.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** Finite inclusion-exclusion on physically identical carrier. Integer form avoids negative Nat-subtraction ambiguity.
**Dependencies:** GBC-REL-0008, GBC-MATH-0008
**Sources:** PR-SYN1, KR-D2
**Native Lean:** 
**Notes:** 

### GBC-REL-0010: Per-endpoint LPF is a canonical proper owner when composite
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For each n>=2 composite, LPF(n) is the unique least proper prime divisor; for prime n no proper owner is assigned.
**Scope:** n>=2; LPF only used with composite guard.
**Derivation / proof obligation:** Do not call an endpoint equal to p a proper LPF obstruction; first owner differs from all raw p-divisibility incidents.
**Dependencies:** GBC-REL-0006, GBC-MATH-0015
**Sources:** KR-C1, KR-C5
**Native Lean:** 
**Notes:** 

### GBC-REL-0011: Paired first-owner deterministic orientation including ties
**Introduced:** R003 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** For R∈B_M, assign short/left owner if L=M−R composite and (U prime or LPF(L)<=LPF(U)); otherwise assign long/right owner LPF(U). Equality ties are assigned left.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** Ordered physical owner key (side,p,R); tie convention is registry-local and must be bridged to native definition before reuse.
**Dependencies:** GBC-REL-0008, GBC-REL-0010
**Sources:** KR-C1, PR-SYN1
**Native Lean:** 
**Notes:** 

### GBC-REL-0012: Canonical paired first-owner fibers partition the blocked set
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** OwnerFib_M(side,p)={R∈B_M:canonicalOwner(R)=(side,p)} are pairwise disjoint and their union is B_M.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** Deterministic total classification of blocked rows yields unique finite partition; NOT equal by definition to native first-owner slice without explicit adapter.
**Dependencies:** GBC-REL-0011, GBC-REL-0010
**Sources:** KR-C1, KR-C7
**Native Lean:** 
**Notes:** 

### GBC-REL-0013: First-owner mass plus witness count equals all physical rows
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Σ_{(side,p)} |OwnerFib_M(side,p)| + |W_M| = |R_M| for the finite active owner label set.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** Sum disjoint owner fibers; owner label finite because p<=2M.
**Dependencies:** GBC-REL-0012, GBC-MATH-0008
**Sources:** KR-C1, KR-C7
**Native Lean:** TrackA_ExactPrefixOwnerLedger_v0_1_1.remainingOwnerMass_eq_tailNewHits
**Notes:** 

### GBC-REL-0014: Properly sieved physical prefix is a native-compatible set candidate
**Introduced:** R003 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** For z>=2 let S_M(z)={R∈R_M: no proper prime divisor p<=z divides either endpoint}. W_M⊆S_M(z).
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2). z>=2.
**Derivation / proof obligation:** This is a registry mathematical prefix, NOT an assertion of syntactic equality to native prefixSet M z; native processedStages cutoff convention requires adapter.
**Dependencies:** GBC-REL-0006, GBC-REL-0008
**Sources:** KR-C1, KR-C7
**Native Lean:** 
**Notes:** 

### GBC-REL-0015: Physical prefix decomposes into witnesses plus tail-blocked rows
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** S_M(z)=W_M ⊎ (S_M(z)∩B_M); |S_M(z)|=|W_M|+|S_M(z)∩B_M|.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2). z>=2.
**Derivation / proof obligation:** Physical partition independent of earlier-prefix sieve ordering and all-owner overcount.
**Dependencies:** GBC-REL-0014, GBC-REL-0008
**Sources:** KR-C1, PR-SYN1
**Native Lean:** 
**Notes:** 

### GBC-REL-0016: Source-prime self-zero is permitted by proper sieve
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** If endpoint n=p is prime, p|n is a self-zero but p<n is false, so that endpoint survives proper-divisor screening at stage p. In particular E=10, (3,7) is a witness even though gcd(3,6)≠1.
**Scope:** E even >=6, each odd source endpoint n>=3; concrete illustration E=10,N=3.
**Derivation / proof obligation:** Counterexample to identifying prime-source proper screen with full gcd(Prefix) condition.
**Dependencies:** GBC-REL-0006, GBC-REL-0014, GBC-OP-0016
**Sources:** KR-C1, WV-STEP1, KR-D2
**Native Lean:** 
**Notes:** 

### GBC-REL-0017: Wave gcd Prefix mask and proper physical sieve are different types
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For p-support primorial W, gcd(n,W)=1 implies no proper prime divisor p|W divides n, but the converse fails for n prime <=max support: n has no proper factors yet gcd(n,W)>1.
**Scope:** n>=2, W product of distinct primes; self-prime case when n divides W.
**Derivation / proof obligation:** Any transport theorem must include a prime-source rescue term, not substitute a gcd mask for native proper sieve.
**Dependencies:** GBC-OP-0011, GBC-REL-0016
**Sources:** WV-STEP1, KR-C1
**Native Lean:** 
**Notes:** 

### GBC-REL-0018: Clipped factorial Wave cells form a physical source partition
**Introduced:** R003 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** At A=N! define C_{M,A,j}={x:3<=x<=M, x odd, jA<=x<(j+1)A}. The C_j are disjoint and union_j C_j = X_M over j>=0.
**Scope:** N>=2, M>=3, A=N!>0; finite j with jA<=M.
**Derivation / proof obligation:** Each integer has unique Euclidean Wave index floor(x/A); physical clip is essential.
**Dependencies:** GBC-OP-0009, GBC-REL-0001
**Sources:** WV-REFLECT, WV-PREFIX, KR-C1
**Native Lean:** 
**Notes:** 

### GBC-REL-0019: Clipped WaveSet-to-MUR map is injective and preserves endpoint sum
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For x∈C_{M,A,j}, R=M−x is unique in R_M and y=2M−x. Wave reflection maps C_j bijectively onto its radius image; x+y=2M.
**Scope:** N>=2, M>=3; x odd and 3<=x<=M.
**Derivation / proof obligation:** Distinct j images do not overlap; prime condition is a further filter.
**Dependencies:** GBC-REL-0018, GBC-OP-0024
**Sources:** WV-REFLECT, KR-C1
**Native Lean:** 
**Notes:** 

### GBC-REL-0020: Wave gcd-safe slots are only conditional prime channels
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For x=jA+cW+r with W|A, gcd(x,W)=1 iff gcd(r,W)=1, but gcd(x,W)=1 does not imply Prime(x) (e.g. 25 is coprime to 6).
**Scope:** N>=3 with W product primes <=N; x positive.
**Derivation / proof obligation:** Native prime source correction and actual higher-prime Flicker must remain explicit.
**Dependencies:** GBC-OP-0009, GBC-OP-0011, GBC-REL-0017
**Sources:** WV-STEP1, WV-NEXTPRIME
**Native Lean:** 
**Notes:** 

### GBC-REL-0021: Raw strike shadow contains non-proper self-zero and multi-hit incidences
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** RawDiv_p(C)={x∈C:p|x} is generally different from ProperHit_p(C)={x∈C:p|x∧p<x} and LPFOwner_p(C)={x∈C:composite(x)∧LPF(x)=p}. For every C: LPFOwner_p⊆ProperHit_p⊆RawDiv_p.
**Scope:** C finite subset of naturals >=2; p prime.
**Derivation / proof obligation:** Strict inclusions possible; simultaneous raw shadow is not sum of unique owners.
**Dependencies:** GBC-REL-0010, GBC-OP-0017, GBC-REL-0016
**Sources:** WV-FLICKER, KR-C1, KR-C5
**Native Lean:** 
**Notes:** 

### GBC-REL-0022: Signed wave witness-transfer is exact gained/lost conservation
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For compatible physical row sets W_old and W_new transported into a common ambient carrier, |W_new|+|W_old\W_new|=|W_old|+|W_new\W_old|. Entrants need separate accounting if carrier expands.
**Scope:** Both sets finite and expressed in common coordinate space, with explicit entrants if carrier changes.
**Derivation / proof obligation:** Source preserving +2 midpoint map and Wave j->j+1 are different transforms; no automatic witness survival.
**Dependencies:** GBC-MATH-0019, GBC-OP-0027, GBC-REL-0019
**Sources:** KR-C7, PR-SYN2
**Native Lean:** 
**Notes:** 

### GBC-REL-0023: Finset finite membership agrees with Set characteristic predicate
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For a finite physical carrier C and predicate F, (C.filter F : Finset) contains x iff x∈C∧F(x); coercion to Set yields the same subset; finite cardinality requires the Finset/finite-membership bridge.
**Scope:** C finite; decidable predicate F on natural numbers.
**Derivation / proof obligation:** No blanket equality of unrestricted infinite Set and finite Finset without the carrier bound.
**Dependencies:** GBC-MATH-0005, GBC-REL-0001
**Sources:** KR-C7, V71-C9
**Native Lean:** 
**Notes:** 

### GBC-REL-0024: V70 native Raw/Q-star/resonance split is a carrier-aligned partition
**Introduced:** R003 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** SOURCE_REPORTED_NATIVE; EXACT_API_REPLAY_PENDING
**Statement:** At common midpoint M and cutoff z, source-reported V70 native Raw(M,z) is the disjoint union of Q*(M,z) and K(M,z), where K is the dedicated resonance remainder; all terms use their native physical definitions.
**Scope:** V70 admissible midpoint/cube-frontier and cutoff hypotheses; imported source-defined Raw/Q*/K.
**Derivation / proof obligation:** Keep K resonance remainder distinct from Batch111 correction K(E) and MUR radius K_min. Never rename one symbol into another.
**Dependencies:** GBC-MATH-0017, GBC-REL-0023
**Sources:** PR-V69, PR-SYN3, V71-C10
**Native Lean:** 
**Notes:** 

### GBC-REL-0025: Bilateral physical identity and countercase strictness are distinct
**Introduced:** R003 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** CONDITIONAL_MATHEMATICAL_THEOREM; STRICT_PREMISE_OPEN
**Statement:** If on one common native carrier G+H+B*=|Q*|+J, then G>0 follows from an independently certified |Q*|+J>H+B*. Equality by itself does not imply strictness.
**Scope:** Same M,z and source-defined native Raw/Q*/J/H/B* regime.
**Derivation / proof obligation:** The strict margin requires a separate bound, not a witness-defined numerator.
**Dependencies:** GBC-MATH-0017, GBC-MATH-0018, GBC-REL-0024
**Sources:** PR-V69, V71-C10
**Native Lean:** 
**Notes:** 

### GBC-REL-0026: Finite-set intersection credit cannot be conflated with V70 J
**Introduced:** R003 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_TYPED_CARRIER_BRIDGE
**Statement:** A generic intersection |LHit∩UHit| or Batch111 collision credit may equal native J only after a proved map preserving source regime, species, cutoff and compensation. Such an equality is not asserted in R003.
**Scope:** Source-dependent carrier, z and physical orientation.
**Derivation / proof obligation:** Exact finite inclusion–exclusion remains available without pretending the credit sets coincide.
**Dependencies:** GBC-REL-0009, GBC-REL-0024, GBC-MATH-0017
**Sources:** PR-V69, PR-B111, KR-C4
**Native Lean:** 
**Notes:** 

### GBC-REL-0027: B111 retained owner triple maps to a genuinely blocked physical pair
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Under B111 hypotheses (q,r,s) retained with a=qr, b=E−a odd positive and b/s>H, the lower physical key x=min(a,b) has 3<=x<=E/2 and its radius R=E/2−x is in B_M because a=qr is composite with q<a.
**Scope:** B111 E even>=6, q,s tail primes, odd r>q, a=qr, b>0 and b/s>H; H=floor sqrt(E−3); physical parity and bounds.
**Derivation / proof obligation:** Only establishes an image injection into blocked physical keys AFTER deduplication, not equality with all blocked MUR rows.
**Dependencies:** GBC-MATH-0005, GBC-REL-0001, GBC-REL-0008
**Sources:** PR-B111, PR-B113
**Native Lean:** 
**Notes:** 

### GBC-REL-0028: B111 owner-triple quotient fibers deduplicate by physical key
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** If T is the finite set of eligible B111 owner triples and key(t)=min(qr,E−qr), then the occupied physical set D=key(T) has |D| equal to the number of nonempty fibers. Each occupied key has multiplicity m>=1 and Σ_key m=|T|.
**Scope:** Exact B111 retained owner triple predicates including exceptional q=s or s|E prime-r guard.
**Derivation / proof obligation:** General finite-function fiber identity; B111 special m∈{1,2,4} requires its extra theorem and strict regime.
**Dependencies:** GBC-REL-0027, GBC-MATH-0008
**Sources:** PR-B111
**Native Lean:** 
**Notes:** 

### GBC-REL-0029: B111 exact collision correction is confined to its retained-triple carrier
**Introduced:** R003 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** SOURCE_REPORTED_ARITHMETIC; LEAN_ADAPTER_PENDING
**Statement:** For the B111 retained triple spectrum m∈{0,1,2,4}, source-reported exact arithmetic D=A1−Cedge+N4; its D bounds the image occupation of that eligible triple carrier only.
**Scope:** B111 source-defined E,z,H,Q,u,w and exceptional handling, not unrestricted Raw or all of B_M.
**Derivation / proof obligation:** Do not promote B111 specialized occupation capacity to complete physical blocker count without a proof of coverage.
**Dependencies:** GBC-REL-0028, GBC-MATH-0017
**Sources:** PR-B111
**Native Lean:** 
**Notes:** 

### GBC-REL-0030: Raw generic external-owner count cannot replace all first owners
**Introduced:** R003 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_TYPED_CARRIER_BRIDGE
**Statement:** Batch118 CRT generic owner intervals count a restricted triple/phase population. A bijection with all native proper first-owner losses, or with Raw/Q*/J, has not been established in R003; exceptions q=s, s|E, source self-zero and carrier cutoffs must be carried.
**Scope:** B111/118 physical regime; V70/71 native regime separately.
**Derivation / proof obligation:** This is an explicit mismatch registry gate, not a claim that B118 calculations are invalid.
**Dependencies:** GBC-REL-0021, GBC-REL-0029, GBC-MATH-0017
**Sources:** PR-B118, PR-B111, V71-C10
**Native Lean:** 
**Notes:** 

### GBC-REL-0031: Countercase translates to complete proper-hit coverage
**Introduced:** R003 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Countercase(2M) iff R_M=LHit_M ∪ UHit_M iff W_M=∅. Equivalently no empty-owner row exists, using the canonical pair owner mask.
**Scope:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).
**Derivation / proof obligation:** This is the mathematical basis of the Perfect Anti-Shield; global non-coverage is not proved by the definition.
**Dependencies:** GBC-MATH-0007, GBC-REL-0008, GBC-REL-0012
**Sources:** PR-SYN1, KR-D2
**Native Lean:** 
**Notes:** 

### GBC-REL-0032: Independent exclusion requires a non-circular strict carrier surplus
**Introduced:** R003 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_UNIFORM_STRICT_MARGIN
**Statement:** Prove for all M>=3 a strict deficit in blocked physical ownership or another independently bounded native carrier, e.g. |LHit∪UHit|<|R_M|; do not infer it from a rearranged equality containing |W_M|.
**Scope:** Universal M>=3; E=4 separate.
**Derivation / proof obligation:** R004 should define final countercase Set and exact API, not silently close this arithmetic inequality.
**Dependencies:** GBC-REL-0031, GBC-MATH-0020, GBC-REL-0025
**Sources:** PR-SYN1, PR-V69, KR-D2
**Native Lean:** 
**Notes:** 

### GBC-REL-0033: Native M−1 offset frame is not the odd MUR half-carrier
**Introduced:** R003 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** The source-reviewed goldbachOffsetSpace M carries M−1 raw offsets for M>=2, while the odd-pair physical radius carrier R_M has floor((M−1)/2) members for M>=3. The zero-multiplicity witness map is a bijection on the witness subset, not an equality of the entire raw carriers.
**Scope:** M>=3; raw native offsets obey the original GoldbachMultiplicity membership domain; compare cardinalities only after defining the parity selection.
**Derivation / proof obligation:** The source reports M−1 in the native incidence identity. Require an explicit parity carrier filter before translating native incidence or redundancy onto R_M.
**Dependencies:** GBC-REL-0001, GBC-REL-0003, GBC-REL-0005
**Sources:** KR-D2, PR-SYN1
**Native Lean:** FiveUP.goldbachOffsetSpace, FiveUP.goldbachZeroMultiplicitySet_card_eq_goldbachSet_card
**Notes:** This prevents silently importing the native full-offset incidence ledger as an odd-only physical count.

### GBC-REL-0034: Carrier-restricted incidence requires a complement ledger
**Introduced:** R003 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** DERIVED_ELEMENTARY_WITH_TYPED_ADAPTER_PENDING
**Statement:** For finite native offset C and selected parity-carrier R⊆C, any raw incidence function i has Σ_{t∈C}i(t)=Σ_{t∈R}i(t)+Σ_{t∈C\R}i(t). Thus a native full-offset incidence budget needs an explicit complement term to become an odd-only MUR budget.
**Scope:** Finite native C and R⊆C with an explicit constructed inclusion; no unproved syntactic equality of C and R.
**Derivation / proof obligation:** Finite sum partition; exact native identification of C and physical parity selection remains a Lean adapter obligation.
**Dependencies:** GBC-REL-0005, GBC-REL-0033, GBC-REL-0009
**Sources:** KR-D2, KR-C7
**Native Lean:** 
**Notes:** Non-witness rows may still contribute incidences and redundancy to the source native ledger.

### GBC-FIN-0001: Finite midpoint odd-source carrier
**Introduced:** R004 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** For M≥3, A_M := {a∈ℕ : 3≤a≤M and a odd}; R_M={M−a:a∈A_M}.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Exact finite interval; correspondence a↦M−a.
**Dependencies:** GBC-MATH-0002, GBC-REL-0001
**Sources:** KR-D2
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0002: Arithmetic prime-pair predicate
**Introduced:** R004 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** Pair(E,p,q) :⇔ Prime(p)∧Prime(q)∧p+q=E. This is a pointwise predicate, not a density estimate.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Prime is Nat.Prime.
**Dependencies:** GBC-MATH-0001
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0003: Midpoint prime-source witness Finset
**Introduced:** R004 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** For M≥3, Wfin(M):={a∈A_M : Prime(a)∧Prime(2M−a)}; includes diagonal a=M when M is prime.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Finset filter of finite A_M.
**Dependencies:** GBC-FIN-0001, GBC-FIN-0002
**Sources:** KR-D2
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0004: Midpoint prime-source witness Set
**Introduced:** R004 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** Wset(M):={a∈ℕ : 3≤a≤M∧Odd(a)∧Prime(a)∧Prime(2M−a)} for M≥3.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Set comprehension of same predicate.
**Dependencies:** GBC-FIN-0003
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0005: Finset and Set witness membership agreement
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For M≥3 and a∈ℕ: a∈Wfin(M) ↔ a∈Wset(M); the Set is finite, supported within [3,M].
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Finset.Icc membership plus filter; explicit odd constraint.
**Dependencies:** GBC-FIN-0003, GBC-FIN-0004, GBC-REL-0023
**Sources:** KR-D2
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0006: Witness source to physical MUR radius
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For M≥3: a↦M−a is a bijection Wfin(M)↔G_M, with MUR radius parity and diagonal R=0 retained.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Use M−(M−a)=a since a≤M; upper endpoint 2M−a.
**Dependencies:** GBC-FIN-0005, GBC-MATH-0004, GBC-REL-0001
**Sources:** KR-D2
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0007: Finite witness source to native Goldbach set
**Introduced:** R004 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NATIVE_ADAPTER_REPLAY_PENDING
**Statement:** For M≥3, Wfin(M) has the same membership/cardinality as native UnitProgression.goldbachSet M on odd pairs; at M=2 handle 2+2 separately.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Do not equate this with the M−1 incidence frame. C9 bridge accepted only in pinned isolated host.
**Dependencies:** GBC-FIN-0005, GBC-REL-0003, GBC-REL-0033
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0008: Midpoint countercase arithmetic Set
**Introduced:** R004 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** Cmid :={M∈ℕ : 3≤M ∧ ¬∃p q, Pair(2M,p,q)}. Domain intentionally excludes midpoint 2.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Definition used as Set ℕ in stand-alone adapter.
**Dependencies:** GBC-FIN-0002, GBC-MATH-0001
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0009: Even countercase arithmetic Set
**Introduced:** R004 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** Ceven :={E∈ℕ : 6≤E ∧ Even(E) ∧ ¬∃p q, Pair(E,p,q)}. No claim of existence.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Distinct from full-even ≥4 set.
**Dependencies:** GBC-FIN-0002, GBC-FIN-0008
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0010: Full-domain countercase arithmetic Set
**Introduced:** R004 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** Cfull :={E∈ℕ : 4≤E ∧ Even(E) ∧ ¬∃p q, Pair(E,p,q)}. Includes 4 in the domain, excludes it by explicit witness.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Ready-to-state global Goldbach set interface.
**Dependencies:** GBC-FIN-0002, GBC-MATH-0011
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0011: Countercase midpoint membership
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For every M: M∈Cmid ↔ 3≤M ∧ no prime pair sums to 2M. For M≥3 this is Wset(M)=∅.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Odd-pair completeness for E≥6: a representation using 2 would force E=4.
**Dependencies:** GBC-FIN-0008, GBC-FIN-0005, GBC-MATH-0007
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0012: Countercase even membership
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For every E: E∈Ceven ↔ 6≤E ∧ Even(E) ∧ no prime pair sums to E.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Unfold membership; no cutoff drop.
**Dependencies:** GBC-FIN-0009
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0013: Midpoint-even image equivalence
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Ceven = (fun M:ℕ => 2*M) '' Cmid. Hence Ceven=∅ ↔ Cmid=∅.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Even E=2M, E≥6 iff M≥3; map injective.
**Dependencies:** GBC-FIN-0008, GBC-FIN-0009, GBC-FIN-0011
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0014: Exact base-four exclusion
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** 4∉Cfull because 2 and 2 are prime and 2+2=4. This is independent of odd-only carrier.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Explicit witness (2,2).
**Dependencies:** GBC-FIN-0010, GBC-MATH-0011
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0015: Full even-set equals even-six-set
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Cfull = Ceven, because the only even integer with 4≤E<6 is E=4, and 4 has the 2+2 representation.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** No assertion about E<4.
**Dependencies:** GBC-FIN-0009, GBC-FIN-0010, GBC-FIN-0013
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0016: Full countercase emptiness iff Goldbach
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** Cfull=∅ ↔ ∀E≥4, Even(E)→∃p q, Pair(E,p,q). Equivalently Cmid=∅.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Characterization of proof target only, not proof of emptiness.
**Dependencies:** GBC-FIN-0010, GBC-FIN-0014, GBC-FIN-0012, GBC-MATH-0012
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0017: Physical perfect Anti-Shield Set
**Introduced:** R004 | **Kind:** DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** For M≥3, Bset(M):={r∈R_M : ¬Prime(M−r)∨¬Prime(M+r)}; perfect Anti-Shield means Bset(M)=R_M.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Finite radius typed carrier; no numeric capacity substitution.
**Dependencies:** GBC-MATH-0002, GBC-REL-0008
**Sources:** KR-D2
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0018: Physical Anti-Shield iff midpoint countercase
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** For M≥3, M∈Cmid ↔ Bset(M)=R_M ↔ Wfin(M)=∅; every physical radius is properly obstructed.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Uses complete even-E≥6 representation via odd smaller endpoint.
**Dependencies:** GBC-FIN-0011, GBC-FIN-0016, GBC-FIN-0006, GBC-REL-0031
**Sources:** KR-D3
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0019: Exact signed incidence and surplus ledger
**Introduced:** R004 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** For M≥2 on native full offset frame: (M−1)+TotalRedundancy(M)=card(zeroMultiplicitySet(M))+TotalIncidence(M).
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Typed full native M−1 row carrier, not odd-only R_M.
**Dependencies:** GBC-REL-0005, GBC-REL-0033
**Sources:** KR-D3
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0020: Zero-multiplicity Set and Finset native bridge
**Introduced:** R004 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** On native complete Goldbach offset frame, zero obstruction multiplicity iff both physical endpoints prime; reflection gives cardinal equality with native goldbachSet.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** D2 inspected source; R004 adapter needs pinned host import.
**Dependencies:** GBC-REL-0003, GBC-REL-0004, GBC-FIN-0007
**Sources:** KR-D2
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0021: Exact first-owner anti-shield ledger
**Introduced:** R004 | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_ELEMENTARY
**Statement:** On R_M, disjoint proper paired first-owner fibers partition Bset(M); card(Wfin(M))+sum_fiber card(fiber)=card(R_M).
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** First owner is proper, with tie-handling; not raw divisible incidence.
**Dependencies:** GBC-FIN-0006, GBC-FIN-0016, GBC-REL-0011, GBC-REL-0012
**Sources:** KR-C1
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0022: Bilateral V70 countercase identity as conditional interface
**Introduced:** R004 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** CONDITIONAL_MATHEMATICAL_THEOREM; INDEPENDENT_STRICT_MARGIN_OPEN
**Statement:** On a pinned common M,z carrier, if G+H+B*=|Q*|+J and a genuine independent lower floor for |Q*|+J exceeds H+B*, then M∉Cmid.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** No direct equivalence between J and raw physical overlap, no mismatch of z.
**Dependencies:** GBC-MATH-0017, GBC-MATH-0018, GBC-FIN-0011
**Sources:** PR-V69
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0023: Native V71 C9 midpoint Set equivalence
**Introduced:** R004 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** HOST_ACCEPTED_PINNED_C9; R004_ADAPTER_NOT_COMPILED
**Statement:** The accepted isolated V71 C9 midpoint countercase Set has the same membership as Cmid; equivalence must be replayed for R004 stand-alone namespace adapter.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Reported 151 core/4 consumer permitted-foundation reports, 14 compiled modules; staged uninstalled.
**Dependencies:** GBC-FIN-0008, GBC-FIN-0011
**Sources:** V71-C9-ACCEPTED
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0024: Native V71 C9 even Set equivalence
**Introduced:** R004 | **Kind:** SOURCE_REPORTED_LEAN | **Status:** HOST_ACCEPTED_PINNED_C9; R004_ADAPTER_NOT_COMPILED
**Statement:** The accepted isolated V71 C9 even-target countercase Set agrees with Ceven, and emptiness is equivalent to all-even Goldbach using 4=2+2.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Avoid requiring witness of odd pair at E=4.
**Dependencies:** GBC-FIN-0009, GBC-FIN-0012, GBC-FIN-0015
**Sources:** V71-C9-ACCEPTED
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0025: Pinned V71 C10 residue-cap closure consumer
**Introduced:** R004 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** CONDITIONAL; C10_PINNED_HOST_ACCEPTED; C11_PENDING
**Statement:** C10 native capacity caps plus compatible independent C11 Raw/credit floors and strict margin would exclude Cmid; C10 acceptance does not establish that strict margin.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** No C11 acceptance in reviewed ledger.
**Dependencies:** GBC-FIN-0022, GBC-MATH-0018, GBC-REL-0024
**Sources:** V71-C10
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0026: Final Lean exclusion theorem interface
**Introduced:** R004 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_UNIVERSAL_STRICT_MARGIN
**Statement:** Discharge ∀M≥3, M∉Cmid by an independently proved uniform strict capacity/transfer theorem, then infer Cfull=∅.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Forbidden: merely assuming Cmid=∅ or an equivalent restatement as a hypothesis.
**Dependencies:** GBC-FIN-0015, GBC-FIN-0017, GBC-FIN-0021, GBC-FIN-0024
**Sources:** PR-V69
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0027: Counterexample alternative final interface
**Introduced:** R004 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** CONDITIONAL_ONLY; NO_COUNTEREXAMPLE_FOUND
**Statement:** If an even E≥4 satisfies ∀p q, Pair(E,p,q) false, then E∈Cfull; certify using exact prime-pair exclusion, not density/scan extrapolation.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** A finite computation cannot prove absence outside its certified range.
**Dependencies:** GBC-FIN-0010, GBC-FIN-0002
**Sources:** V71-C9
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0028: Finite-plus-eventual exact closure schema
**Introduced:** R004 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** CONDITIONAL_ONLY; EVENTUAL_THEOREM_OPEN
**Statement:** If (i) ∀M≥M0, M∉Cmid and (ii) ∀3≤M<M0, M∉Cmid, then Cfull=∅; second premise may be finite-certified, first requires proof.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Explicit M0 and proof certificates required.
**Dependencies:** GBC-FIN-0015, GBC-FIN-0025
**Sources:** PR-V69
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0029: Non-conflation of native and odd-offset capacities
**Introduced:** R004 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_TYPED_CARRIER_ADAPTER
**Statement:** Before replacing native incidence/capacity sums by R_M sums, prove the restricted-row image and excluded-row signed balance with identical M, z and physical endpoints.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** M−1 frame ≠ odd-only half-carrier.
**Dependencies:** GBC-REL-0033, GBC-REL-0034, GBC-FIN-0018
**Sources:** KR-D3
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0030: Wave gcd Prefix not final proper-prime witness Set
**Introduced:** R004 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_TYPED_CARRIER_ADAPTER
**Statement:** Any Wave/Prefix to final Wfin cardinal theorem must include the prime-self exceptional slots and post-Prefix higher-prime Flicker/owner removal; bare gcd mask does not equal Wfin.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Preserve user-native conditional prime channels.
**Dependencies:** GBC-REL-0016, GBC-REL-0017, GBC-OP-0016, GBC-FIN-0003
**Sources:** WV-PREFIX
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-FIN-0031: No circular closure from bookkeeping
**Introduced:** R004 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_UNIFORM_STRICT_MARGIN
**Statement:** A final countercase emptiness proof cannot be obtained solely by rewriting the equalities G+T=S or G+H+B*=|Q*|+J; a non-oracular positive reserve must be proved.
**Scope:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.
**Derivation / proof obligation:** Present exact math separately from proof-generating estimates.
**Dependencies:** GBC-MATH-0014, GBC-MATH-0017, GBC-FIN-0025
**Sources:** PR-SYN3
**Native Lean:** 
**Notes:** No new R004 Lean host compilation; all version-specific statuses as stated.

### GBC-R005-0001: Native all-offset row carrier
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** F(M)={r∈ℕ:0≤r≤M−2}. For M≥2, |F(M)|=M−1.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Cardinality of [0,M−2] is M−1.
**Dependencies:** GBC-MATH-0002, GBC-REL-0033
**Sources:** KR-D3, KR-G1
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0002: Odd-source subcarrier and complement
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** O(M)={r∈F(M): Odd(M−r)}; X(M)=F(M)\O(M). F=O ⊔ X.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** A decidable parity predicate partitions the finite offset frame.
**Dependencies:** GBC-R005-0001, GBC-REL-0033
**Sources:** KR-D2, KR-F4
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0003: Odd-source cardinal and omitted-row count
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For M≥3, |O(M)|=⌊(M−1)/2⌋ and |X(M)|=(M−1)−⌊(M−1)/2⌋.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Map r ↦ M−r bijectively from F onto [2,M]; odds there are 3,5,…,M.
**Dependencies:** GBC-R005-0002, GBC-MATH-0002
**Sources:** KR-D2
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0004: Every excluded row has an even nonprime endpoint
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For M≥3 and r∈X(M), a=M−r and b=M+r are even, 2≤a≤M and b≥M. At least one of a,b is an even integer ≥4 and therefore composite.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** If a≥4 take a. If a=2 then b=2M−2≥4. An even n≥4 is not prime.
**Dependencies:** GBC-R005-0002, GBC-MATH-0003
**Sources:** KR-D2, KR-F4
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0005: Excluded rows have positive proper paired obstruction multiplicity
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For M≥3, r∈X(M) implies goldbachObstructionMultiplicity(M,r)>0, provided this native multiplicity is the count of proper prime-factor obstructions as in GoldbachMultiplicity.lean.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Native D2 theorem: multiplicity zero iff both endpoints prime, under r+2≤M. Both cannot be prime by R005-0004. Naturals not zero are positive.
**Dependencies:** GBC-R005-0004, GBC-REL-0033
**Sources:** KR-D2, KR-F4
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0006: General positive-multiplicity row cancellation
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For finite X and h:X→ℕ with h(x)≥1 for every x, |X|+Σ_X(h(x)−1)=Σ_X h(x).
**Scope:** Any finite type and any finite set with positive integer multiplicity.
**Derivation / proof obligation:** Pointwise identity 1+(h−1)=h at h≥1; sum over X.
**Dependencies:** GBC-R005-0005
**Sources:** KR-D3
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0007: Full-frame incidence partition
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For any h:F→ℕ, I(F)=I(O)+I(X), where I(T)=Σ_{r∈T}h(r).
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Disjoint finite union and sum partition.
**Dependencies:** GBC-R005-0002
**Sources:** KR-D3
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0008: Full-frame redundancy partition
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For h:F→ℕ, R(F)=R(O)+R(X), R(T)=Σ_{r∈T}(h(r)−1).
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Apply disjoint sum partition to truncated Nat subtraction pointwise.
**Dependencies:** GBC-R005-0002
**Sources:** KR-D3
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0009: Exact omitted-row cancellation in native offset frame
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** With native h=goldbachObstructionMultiplicity(M,·) and M≥3, |X(M)|+R(X(M))=I(X(M)).
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** R005-0005 gives strict positivity on every excluded even-source row, and R005-0006 supplies exact cancellation.
**Dependencies:** GBC-R005-0005, GBC-R005-0006
**Sources:** KR-D2, KR-D3
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0010: Signed surplus invariant under odd-source restriction
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For M≥3, |F|+R(F)−I(F)=|O|+R(O)−I(O) as integers (cast exact nonnegative naturals to ℤ).
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Expand full incidence/cardinality/redundancy into O and X; use |X|+R(X)=I(X), so signed contribution of X is exactly zero.
**Dependencies:** GBC-R005-0002, GBC-R005-0007, GBC-R005-0008, GBC-R005-0009
**Sources:** KR-D3
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0011: Strict native capacity criterion stable under restricted carrier
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For M≥3, I(F)<|F|+R(F) iff I(O)<|O|+R(O). (I,R use exactly the same multiplicity h.)
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** I(F)=I(O)+I(X); |F|+R(F)=|O|+R(O)+I(X). Cancel identical nonnegative additive term, preserving strict inequality.
**Dependencies:** GBC-R005-0009, GBC-R005-0010
**Sources:** KR-D2, KR-D3
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0012: Zero-obstruction set contains no excluded even-source rows
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** Z(F)={r∈F:h(r)=0}. For M≥3 and native paired obstruction h, Z(F)=Z(O), with Z(O)={r∈O:h(r)=0}.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Excluded rows have positive multiplicity, hence zero set restricted to O equals full zero set.
**Dependencies:** GBC-R005-0002, GBC-R005-0005
**Sources:** KR-D2
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0013: Restricted native reflection cardinality
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For M≥3, |Z(O)|=|goldbachSet M| and r↦M−r maps Z(O) bijectively to odd lower-prime witness sources.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** D2 proves full zero-multiplicity set card equals native goldbachSet; R005-0012 shows all such rows belong to O.
**Dependencies:** GBC-R005-0012, GBC-REL-0031
**Sources:** KR-D2, V71-C9
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0014: Registered strict deficit reinterpretation
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For M≥3, no Goldbach witness iff I(O)=|O|+R(O) iff I(F)=|F|+R(F), using native h. Each equality is exact bookkeeping, not a new independent inequality.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Source incidence identity: |F|+R(F)=|Z(F)|+I(F). Nonnegative cardinal zero iff equality. Restriction preserves signed deficit.
**Dependencies:** GBC-R005-0010, GBC-R005-0011, GBC-R005-0013, GBC-MATH-0007
**Sources:** KR-D2, KR-D3
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0015: Safe mathematical adapter to the R004 countercase sets
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** For M≥3, M∈Cmid iff every r∈O(M) has h(r)>0; 2M∈Cfull iff that same statement; E=4 is excluded by 2+2.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Countercase iff zero witness finite set is empty; native multiplicity zero iff both endpoints prime; C9 midpoint image identifies 2M with even target.
**Dependencies:** GBC-R005-0012, GBC-R005-0013, GBC-FIN-0008, GBC-MATH-0011
**Sources:** KR-D2, V71-C9-ACCEPTED
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0016: Full-frame/raw-incidence cannot be replaced termwise by odd-only sums
**Introduced:** R005 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED
**Statement:** Generally I(F)≠I(O), R(F)≠R(O), and |F|≠|O|. The correct native bridge is the signed cancellation of R005-0010, not raw cardinality equality.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** For M=3, F has two offsets while O has one. Thus raw carriers differ, although signed deficit is preserved.
**Dependencies:** GBC-R005-0003, GBC-R005-0007, GBC-R005-0008, GBC-R005-0010
**Sources:** KR-D3
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0017: R004 Set/Finset adapter signatures require actual Lean replay
**Introduced:** R005 | **Kind:** FORMALIZATION_GATE | **Status:** STAGED_NOT_COMPILED
**Statement:** A standalone Mathlib-only R004Draft typecheck, native C9 imported declarations, and compiling consumers are three separate validation gates; neither a source-text review nor a bounded Python oracle certifies any of these as Lean accepted.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Stage guarded import/replay commands and demand exact compiler logs and axiom reports. No executable lean/lake present in this environment.
**Dependencies:** GBC-FIN-0023, GBC-FIN-0029
**Sources:** KR-E1, V71-C12-ACCEPTED
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0018: C12 native restored floor is accepted but no automatic positivity
**Introduced:** R005 | **Kind:** SOURCE_REPORTED_HOST_ACCEPTED_CONDITIONAL | **Status:** HOST_ACCEPTED_ISOLATED_STAGING_FOR_NAMED_SOURCE_ONLY
**Statement:** V71 C12 proves CarrierFloor12=CarrierFloor11+BoundaryFloor+PrimeRecovery and lower-bounds the actual aligned native carrier, but does not discharge the explicit all-midpoint strict-margin condition.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Preserve host-accepted C12 receipts (214 core, five consumer), inherited cutoff/physical carrier hypotheses, and uninstalled baseline. No universal margin in receipt.
**Dependencies:** GBC-FIN-0027, GBC-MATH-0018
**Sources:** V71-C12-ACCEPTED
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0019: C13 disjoint credit partition is pending host replay
**Introduced:** R005 | **Kind:** FORMALIZATION_GATE | **Status:** SOURCE_PREPARED_HOST_PENDING
**Statement:** C13 proposed disjoint owner-label credit aggregation and four square/mixed species partition; ProofFix1 repairs a failed proof step and still requires a 234-core/six-consumer host receipt. Not an accepted theorem at this point.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Do not merge pending C13 credit floor with accepted C12 count in a claimed compiled all-target inequality.
**Dependencies:** GBC-R005-0018, GBC-FIN-0027
**Sources:** V71-C13-FIXPENDING, V71-C13-PLAN
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0020: Wave-Shear and translated CRT bridge remains conditional
**Introduced:** R005 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_PHYSICAL_BRIDGE
**Statement:** KernelReview G1 derives local exact cancellation and period replication but retained anchorwise inequality h_bridge: finalSurvivorsTelescope≤card(goldbachSet M) at fixed midpoint. Wave/Shear phase algebra alone does not remove this bridge.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** Inspect physical fixed-target versus shifted phase target, preserve h_bridge until a source-independent proof is supplied.
**Dependencies:** GBC-OP-0012, GBC-FIN-0031, GBC-MATH-0020
**Sources:** KR-G1
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R005-0021: Independent strict-margin closure is not supplied by the R005 signed cancellation
**Introduced:** R005 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_UNIFORM_STRICT_MARGIN
**Statement:** R005-0010 and R005-0014 rewrite exact nonnegative Goldbach cardinality. Universal strict positivity needs a separately established lower/upper bound with matched physical carriers, or a certified counterexample.
**Scope:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.
**Derivation / proof obligation:** The identity equals the witness count and cannot furnish a lower bound >0 without additional independent input.
**Dependencies:** GBC-R005-0014, GBC-FIN-0031
**Sources:** PR-V69, V71-C12-ACCEPTED
**Native Lean:** 
**Notes:** R005 mathematical reconciliation; no new host Lean compilation claimed. Distinguish full offsets from odd-only MUR coordinates.

### GBC-R006-0001: Lower prime-source physical carrier
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** P_M={p∈ℕ:3≤p≤M and Nat.Prime p}; P_M is in bijection with the lower-prime portions of the R005 odd MUR witness carrier, but contains additional coordinates with composite mirrored endpoint.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Physical lower endpoint p=M−R lies in [3,M], parity odd; restrict lower endpoint primality but not upper.
**Dependencies:** GBC-R005-0002, GBC-R005-0013
**Sources:** KR-F3, KR-D2
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0002: Upper composite interval and strict-owner horizon
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For p∈P_M and E=2M, t=E−p obeys M≤t≤E−3, t odd; M>floor sqrt(E−3) for all M≥3. Thus every prime q≤floor sqrt(E−3) dividing t is a proper divisor.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** M²>2M−3 for M≥3. Every t has t≥M and q≤sqrt(E−3)<M≤t; no upper self-prime exception.
**Dependencies:** GBC-R006-0001, GBC-MATH-0003
**Sources:** KR-F4, KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0003: Complete possible upper owner-prime horizon
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** Q_E={q prime: 3≤q≤floor sqrt(E−3)}. If t=E−p is an odd composite with p∈P_M, a smallest proper prime q|t lies in Q_E.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Every composite t has a prime factor q≤sqrt(t)≤sqrt(E−3); t is odd so q≥3.
**Dependencies:** GBC-R006-0002
**Sources:** KR-F3, KR-F4
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0004: Source-conditioned physical upper strike set
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For q∈Q_E define H_q(E)={p∈P_M:q|(E−p)}. These are properly upper-blocked prime-source coordinates; the source prime p=q is not itself an upper-self-zero because E−p>q.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Definition; physical strict-owner guarantee follows from R006-0002.
**Dependencies:** GBC-R006-0001, GBC-R006-0002
**Sources:** KR-F1, KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0005: Exact upper-blocked source union
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** B_E={p∈P_M : E−p composite}=⋃_{q∈Q_E}H_q(E).
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Forward by least prime divisor; reverse since q strictly divides upper endpoint and upper≥3.
**Dependencies:** GBC-R006-0003, GBC-R006-0004
**Sources:** KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0006: Prime-pair source survivor complement
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** G_E=P_M\B_E={p∈P_M:Nat.Prime(E−p)} and |G_E|=|UnitProgression.goldbachSet M| for M≥3.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** An odd number≥3 is prime iff not composite; reflection is a bijection into the native source-prime representation.
**Dependencies:** GBC-R006-0005, GBC-R005-0013
**Sources:** KR-D2, KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0007: Upper-first-owner disjoint cells
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For q∈Q_E, Owner_q(E)=H_q(E)\⋃_{r∈Q_E, r<q}H_r(E). Distinct owner cells disjoint and their union is B_E.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Choose the least odd prime q properly dividing t. Canonical minimum gives a disjoint partition.
**Dependencies:** GBC-R006-0004, GBC-R006-0005
**Sources:** KR-F1, KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0008: Source first-owner cardinality conservation
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** |P_M|=|G_E|+Σ_{q∈Q_E}|Owner_q(E)|. The equality is exact on prime-source coordinates only.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Finite disjoint partition by the smallest upper proper prime factor.
**Dependencies:** GBC-R006-0006, GBC-R006-0007
**Sources:** KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0009: Resonant upper-prime singleton strike
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** If q∈Q_E and q|E, then H_q(E)={q}. In particular |H_q(E)|=1 even though the unrestricted modular ray can hit many integers.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** q|(E−p) iff q|p; prime p then p=q. q∈P_M because q≤sqrt(E−3)<M; upper E−q remains composite.
**Dependencies:** GBC-R006-0001, GBC-R006-0004
**Sources:** KR-F2, V71-C12-GAPS
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0010: Distinct resonant owners have disjoint source strikes
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** If distinct q,r∈Q_E both divide E, H_q(E)∩H_r(E)=∅.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Singleton sets {q} and {r} are disjoint.
**Dependencies:** GBC-R006-0009
**Sources:** KR-F2
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0011: Resonant first-owner credit cannot exceed singleton
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** If q∈Q_E divides E, Owner_q(E) is either {q} or empty according as the upper endpoint E−q has no smaller Q_E divisor or already has one.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Owner_q=H_q minus earlier hit union, and H_q={q}.
**Dependencies:** GBC-R006-0007, GBC-R006-0009
**Sources:** KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0012: Nonresonant odd residue selection
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For q∈Q_E odd prime, there is exactly one odd residue β_q in [0,2q) satisfying β_q≡E mod q. Explicitly β=E%q if odd and E%q+q if even.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Odd q makes the two lifts a and a+q have opposite parities.
**Dependencies:** GBC-R006-0004, GBC-OP-0030
**Sources:** WV-REF, KR-F2
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0013: Raw physically clipped odd phase population
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** A_q(E)=#{odd x∈[3,M]:q|(E−x)}=⌊(M−β_q)/(2q)⌋−⌊(2−β_q)/(2q)⌋, where divisions in this formula are mathematical floor on ℤ.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Count the integers n with 3≤β+2qn≤M by subtracting two floor counts.
**Dependencies:** GBC-R006-0012
**Sources:** KR-F1, WV-REF
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0014: Exact Euclidean Wave–Shear boundary bit
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For B=M−2≥1, d=2q, B=kd+h (0≤h<d), γ=(β_q−3) mod d, one has A_q(E)=k+1[γ<h].
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** The physical odd interval consists of B consecutive integer slots beginning at 3. Each d block includes one β residue and the clipped boundary bit is determined by γ<h.
**Dependencies:** GBC-R006-0013, GBC-OP-0029
**Sources:** WV-REF, PR-B118
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0015: Upper-hit subset raw odd occupancy
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For every q∈Q_E, |H_q(E)|≤A_q(E). Equality need not hold because odd progression positions can be composite lower sources.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** The inclusion P_M⊆odd [3,M] restricts the raw phase set.
**Dependencies:** GBC-R006-0004, GBC-R006-0013
**Sources:** KR-F1
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0016: Resonance-corrected phase cap
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** Let U_q(E)=1 when q|E and U_q(E)=A_q(E) otherwise. Then |H_q(E)|≤U_q(E). All terms are independent of upper-endpoint primality.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Resonance gives exact singleton; nonresonance bounded by the entire odd physical progression.
**Dependencies:** GBC-R006-0009, GBC-R006-0015
**Sources:** KR-F2, V71-C12-GAPS
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0017: Prime-source stage survivor for arbitrary modulus prefix
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For any J⊆Q_E, S_J(E)=P_M\⋃_{q∈J}H_q(E). For q∉J, S_{J∪{q}}=S_J\H_q.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Elementary finite-set filter and complement laws.
**Dependencies:** GBC-R006-0001, GBC-R006-0004
**Sources:** KR-F1, KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0018: Uniform arbitrary-subset upper-owner capacity bound
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For J⊆Q_E and U_q from R006-0016, the number of upper-blocked sources remaining in S_J is at most Σ_{q∈Q_E\J} U_q(E).
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Every remaining bad source is in at least one H_q with q not in J. Finite union cardinal≤sum of hit cardinal≤Σ U_q.
**Dependencies:** GBC-R006-0005, GBC-R006-0016, GBC-R006-0017
**Sources:** KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0019: Independent physical hybrid lower certificate
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** Define B_J(E)=|S_J(E)|−Σ_{q∈Q_E\J}U_q(E) as an integer. Then B_J(E)≤|G_E| for every J⊆Q_E.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** The portion of S_J lost to unprocessed owner hits is bounded by the nonnegative capacity sum. Cast cardinals to ℤ before subtracting.
**Dependencies:** GBC-R006-0006, GBC-R006-0018
**Sources:** KR-F1, KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0020: Hybrid certificate is monotone along source owner stages
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** If q∈Q_E\J then B_{J∪{q}}(E)−B_J(E)=U_q(E)−|S_J(E)∩H_q(E)|≥0.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** S_{J∪{q}} removes precisely the fresh hit population; U_q bounds its size.
**Dependencies:** GBC-R006-0016, GBC-R006-0017, GBC-R006-0019
**Sources:** KR-F1, KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0021: Full-frontier certificate recovers witness population
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For J=Q_E, B_J(E)=|G_E|. The certificate is exact but calculating a full frontier does not constitute an analytic uniform margin.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** S_Q=G_E and the tail sum is empty.
**Dependencies:** GBC-R006-0006, GBC-R006-0019
**Sources:** KR-F3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0022: Positive independent physical certificate implies Goldbach
**Introduced:** R006 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For E even≥6, if some J⊆Q_E satisfies B_J(E)≥1, then 2M=E has an unordered odd-prime representation. This is universally quantified but conditional.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** |G_E|≥B_J≥1 gives p∈P_M with E−p prime. J and U may be computed from divisibility and lower source primality, not witness counts.
**Dependencies:** GBC-R006-0006, GBC-R006-0019, GBC-R005-0015
**Sources:** KR-F3, V71-C12-GAPS
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0023: No nontrivial universal strict bound follows solely from Euclidean decomposition
**Introduced:** R006 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_ALL_EVEN_STRICT_MARGIN
**Statement:** The equalities B=kd+h and A=k+boundaryBit alone do not establish B_J(E)>0 uniformly; a further phase/prime-source/owner overlap estimate or native floor is needed.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Quantitative positivity is logically stronger than exact conservation. Guard fixed E versus translated phase and same-carrier hypotheses.
**Dependencies:** GBC-R006-0014, GBC-R006-0022, GBC-R005-0021
**Sources:** KR-G1-CAPSTONE-SOURCE, V71-C12-GAPS
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0024: Bounded owner and hybrid audit evidence
**Introduced:** R006 | **Kind:** FINITE_VERIFIED | **Status:** FINITE_PYTHON_ORACLES_PASSED
**Statement:** An independent sieve and trial-division oracle agree on the exact upper-first-owner partition, resonance singleton and Wave–Shear phase counts for 3,004 even targets, E=6..6000 plus six selected larger cases.
**Scope:** Even targets E∈{6,8,...,6000,10000,14002,17654,19998,25000,39998}.
**Derivation / proof obligation:** Reproducible R006_Independent_Audit.json: 701254 owner rows, 42473 direct phase comparisons, and independent upper endpoint primality comparisons; finite only.
**Dependencies:** GBC-R006-0008, GBC-R006-0014, GBC-R006-0020
**Sources:** KR-F3, PR-B118
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0025: Kernel C13 disjoint credit acceptance remains pending
**Introduced:** R006 | **Kind:** FORMALIZATION_GATE | **Status:** SOURCE_PREPARED_HOST_PENDING
**Statement:** Current LedgerLog says C12 ProofFix1 accepted in isolated staging (214 core, 5 consumer). C13 v1 failed in four-species finite cardinality proof and C13 ProofFix1 is source-prepared awaiting host acceptance (234 core, 6 consumer expected).
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Do not promote staged C13 nor retrofit preceding record statuses without actual host receipts.
**Dependencies:** GBC-R005-0018, GBC-R005-0019
**Sources:** V71-C12-ACCEPTED, V71-C13-REPAIR-CURRENT
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0026: R005 signed frame to R006 source carrier bridge
**Introduced:** R006 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** R006 P_M is the prime-lower-source subset of the R005 odd offset frame under p=M−R. First-owner upper cells restrict the R005 physical blocked set to lower-prime sources; the excluded lower-composite portion is not silently discarded in a full native capacity inequality.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Map r↦M−r gives a bijection between the prime-lower offset subset and P_M. The source-specific bad set is an intersection of the physical full bad set with the prime-lower subset.
**Dependencies:** GBC-R005-0010, GBC-R005-0013, GBC-R006-0001, GBC-R006-0005
**Sources:** KR-F3, KR-F4
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0027: Flicker transport requires independent target-aligned comparison
**Introduced:** R006 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_WAVE_TRANSPORT_BRIDGE
**Statement:** An exact physical phase period or signed Wave translation can compute the upper owner H_q under movement, but does not automatically preserve a positive B_J across changing E, changing Q_E, or changing source P_M.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** A transport theorem must include entrant/loss terms, new q activation at square thresholds, and reindexing of source-prime sets, at the actual fixed target.
**Dependencies:** GBC-R006-0019, GBC-R005-0020
**Sources:** KR-G1-CAPSTONE-SOURCE, KR-F2
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0028: Native C12 Raw/Q*/J typed injection pending
**Introduced:** R006 | **Kind:** FORMALIZATION_GATE | **Status:** OPEN_NATIVE_RAW_QSTAR_J_BRIDGE
**Statement:** R006 source-first capacity is a genuine physical subcarrier certificate. It is not identical to C12 Raw/Q*/J and cannot be added to the V71 bilateral envelope without a type-level injection and proof that owner/credit populations are not duplicated.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Compare exact midpoint M, cutoff z, source masks, resonance K, paired-owner species J and all strict boundary conventions before composing counts.
**Dependencies:** GBC-R006-0026, GBC-R005-0018
**Sources:** V71-C12-ACCEPTED, V71-C12-GAPS
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0029: Source-reported exact native unshifted survivor telescope
**Introduced:** R006 | **Kind:** SOURCE_REPORTED_LEAN_THEOREM | **Status:** SOURCE_STATIC_REVIEW_NOT_FRESH_HOST
**Statement:** KernelReview G3 records the existing native theorem physical_telescope_eq_goldbach_card: finalSurvivorsTelescope at actual physical M with physicalSBeforeOdd and physicalNewHitsOdd equals goldbachSet(M).card for M≥3. This is the unshifted, physically matched telescope.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Uses G2 physical_telescope_eq_final_survivors and G3 finalOddSurvivors_eq_zeroMultiplicity then reflected cardinal bridge; imported theorem source-reviewed, no new host replay.
**Dependencies:** GBC-R005-0013, GBC-R005-0020
**Sources:** KR-G2, KR-G3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0030: Source-reported exact native signed physical discrepancy criterion
**Introduced:** R006 | **Kind:** SOURCE_REPORTED_LEAN_THEOREM | **Status:** SOURCE_STATIC_REVIEW_NOT_FRESH_HOST
**Statement:** KernelReview G3 reports for M≥3: physicalSignedDiscrepancy(M)+card(goldbachSet M)=physicalIdealMass(M), and card(goldbachSet M)>0 iff physicalSignedDiscrepancy(M)<physicalIdealMass(M).
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Exact telescope algebra with matched physical M; strict inequality still needs an independent upper bound below the ideal mass.
**Dependencies:** GBC-R006-0029, GBC-R005-0010
**Sources:** KR-G3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0031: G1 shifted phase bridge not discharged by G3 unshifted equality
**Introduced:** R006 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_TRANSLATED_TARGET_BRIDGE
**Statement:** The G3 unshifted physical telescope equality does not automatically prove the G1 h_bridge for translatedN(M,a) at a shifted phase a, because translated hits concern a different physical target.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Any such bridge needs an independent phase/physical-target alignment theorem, not substitution of distinct functions.
**Dependencies:** GBC-R006-0029, GBC-R005-0020
**Sources:** KR-G1-CAPSTONE-SOURCE, KR-G3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R006-0032: Native quotient geometric upper envelope and its limitation
**Introduced:** R006 | **Kind:** SOURCE_REPORTED_LEAN_CONDITIONAL | **Status:** SOURCE_STATIC_REVIEW_NOT_FRESH_HOST
**Statement:** G2 source reports ZRayCapacity(M,p)=(2M)/p and physicalRawHitsOdd≤ZRayCapacity. G2/G3 physical prefix/tail upper budgets imply Goldbach only when an independent strict physical reserve bound is supplied.
**Scope:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.
**Derivation / proof obligation:** Upper bound is on raw hits across the physical target; the source-first refined cap is a different carrier, needing typed injection. Neither automatically proves strict positivity.
**Dependencies:** GBC-R006-0019, GBC-R006-0030
**Sources:** KR-G2, KR-G3
**Native Lean:** 
**Notes:** The source-first upper-owner carrier uses only physical [3,M] prime lower endpoints; do not identify it with full native Raw/Q*/J without a proved injection. No new kernel acceptance.

### GBC-R007-0001: Physical odd lower source partition
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** O_M={x odd:3≤x≤M} is disjoint union P_M ⊔ C_M, where P_M contains exactly prime x and C_M contains exactly composite x.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Odd x≥3 is either prime or composite, with disjoint predicates; finite partition gives |O|=|P|+|C|.
**Dependencies:** GBC-R006-0001, GBC-R005-0002
**Sources:** KR-F3
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0002: C13 native credit has composite lower endpoint
**Introduced:** R007 | **Kind:** SOURCE_REPORTED_CONDITIONAL | **Status:** SOURCE_PREPARED_NOT_HOST_ACCEPTED
**Statement:** On the admissible C13 cubic frontier, every lower coordinate L in the counted native J credit satisfies L=p*ℓ with prime p≤ℓ and p≥3, so L composite.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Source-prepared C13 uses ordered semiprime endpoints and unique proper owner; requires C13 native cubic and owner hypotheses for transfer.
**Dependencies:** GBC-R007-0001, GBC-R005-0018
**Sources:** V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0003: Native resonant K lower coordinate is composite
**Introduced:** R007 | **Kind:** SOURCE_REPORTED_LEAN_THEOREM | **Status:** HOST_ACCEPTED_ISOLATED_STAGING_FOR_NAMED_SOURCE_ONLY
**Statement:** The accepted C12 native resonant remainder K consists of composite lower endpoints on the aligned physical cofactor carrier, not prime lower sources.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** C12 host-accepted statement; cannot identify K with unrestricted q|E source-prime singleton without typed carrier map.
**Dependencies:** GBC-R007-0001, GBC-R005-0018
**Sources:** V71-C12-ACCEPTED, V71-C12-GAPS
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0004: Prime-source disjointness from native composite credits
**Introduced:** R007 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** OPEN_TYPED_CARRIER_MAPPING
**Statement:** After a proved common-lower-coordinate embedding, the R006 prime lower-source subcarrier has empty intersection with C13 J composite/composite credits and C12 composite-lower K.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Prime and composite predicates exclude one another. This is a conditional cross-carrier statement: maps and cutoff alignment must be proved.
**Dependencies:** GBC-R007-0001, GBC-R007-0002, GBC-R007-0003
**Sources:** V71-C13-HANDOFF, V71-C12-ACCEPTED
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0005: Do not add native J credit into a source-first budget
**Introduced:** R007 | **Kind:** FORMALIZATION_GATE | **Status:** OPEN_FULL_CARRIER_SIGNED_BRIDGE
**Statement:** The R006 source-prime Goldbach certificate has no composite lower rows to credit; native J is a composite/composite overlap correction in a larger physical carrier and cannot simply be added to B_J.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** The physical owner ledger must first partition the full carrier and track signed contributions and boundary identities. Otherwise a numeric transfer may double count or have no defined injection.
**Dependencies:** GBC-R007-0004, GBC-R006-0028
**Sources:** V71-C13-HANDOFF, KR-F3
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0006: Small-prime Prefix wheel for an odd source
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** W_b=∏{s:3≤s≤b and s prime}; gcd(x,W_b)=1 precisely when no odd prime s≤b divides x.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Prime-power-free product and elementary divisibility; b below 3 gives W_b=1. The mask is arithmetic, not primality.
**Dependencies:** GBC-OP-0009, GBC-R007-0001
**Sources:** WV-REF, R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0007: Prime-self-rescued Prefix physical carrier
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** T_b(M)={odd x∈[3,M]:(x prime and x≤b) OR gcd(x,W_b)=1}. This is a finite sieve over the actual physical lower interval.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Prime-self rows are restored before computing a physical upper-owner cap; no translation to an unphysical full CRT period.
**Dependencies:** GBC-R007-0006, GBC-R006-0001
**Sources:** PR-REBASE, R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0008: Prefix retains every prime lower source
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** P_M⊆T_b(M) for every b≥0.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** If prime x≤b, self-exception; if x>b, no prime≤b can divide x, hence coprime.
**Dependencies:** GBC-R007-0007, GBC-R006-0001
**Sources:** R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0009: Prefix-cutoff refinement is nested
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For b≤c, P_M⊆T_c(M)⊆T_b(M).
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** A composite rejected by b remains rejected by c; a prime is retained for both, possibly transferring from gcd-safe to the self-exception term.
**Dependencies:** GBC-R007-0008
**Sources:** R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0010: Complete Prefix up to the source square root
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For b≥floor(sqrt(M)), T_b(M)=P_M.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Every odd composite x≤M has a prime divisor≤sqrt(x)≤sqrt(M) and cannot be a prime-self row. This is an exact sieve but uses cutoff as large as square root.
**Dependencies:** GBC-R007-0007, GBC-R007-0008
**Sources:** R007-SECONDARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0011: Self-prime correction is necessary
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** The plain gcd-only Prefix may omit genuine prime lower sources x≤b; the self-prime union restores them exactly.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** For E=10, source prime 3 participates in 3+7, yet gcd(3,3*5)≠1.
**Dependencies:** GBC-R007-0007, GBC-REL-0016
**Sources:** WV-REF, R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0012: Factorial anchor resets the lower-residue Prefix
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** If W_b|A (for example b! for integer b≥3), then x=jA+r implies gcd(x,W_b)=gcd(r,W_b); for x>b the Prefix condition is a function of r alone.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Residue fibers are synchronized while quotient j moves; the x≤b prime-self exceptions are separately checked.
**Dependencies:** GBC-R007-0006, GBC-OP-0008
**Sources:** WV-REF, R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0013: Upper-owner affine shear in anchored coordinates
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For x=jA+r, q|E-x iff j*A+r≡E (mod q). If q|A this reduces to r≡E (mod q); for prime q∤A the j-phase has exact period q.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Euclidean reduction; q∤A has invertible A mod q, but the physical interval may clip the cycle, and no global phase equidistribution is asserted.
**Dependencies:** GBC-R007-0012, GBC-R006-0012
**Sources:** WV-REF, KR-F1
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0014: Physically clipped raw odd upper-owner hits
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** R_q(E)={odd x∈[3,M]:q|(E-x)} for odd prime q in Q_E; q hits any lower prime source only inside this set.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Native target and source physically fixed; the count is finite and equivalent to exact quotient plus residual boundary-bit formulas in R006.
**Dependencies:** GBC-R006-0013, GBC-R007-0001
**Sources:** KR-F2, R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0015: Processed-stage raw obstruction union
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** D_J(E)=⋃_{r∈J}R_r(E), and the R006 exact remaining prime sources satisfy S_J=P_M\D_J.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Intersections with P_M turn unrestricted raw divisibility into exact prime-source hits; the prime-source side is never replaced by whole O_M.
**Dependencies:** GBC-R007-0014, GBC-R006-0017
**Sources:** KR-F3, R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0016: Nonresonant Prefix-censored tail cap
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For q∈Q_E\J with q∤E, U_{q,b,J}=|R_q∩(T_b\D_J)|. The true unprocessed q hits inside S_J are a subset.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** P_M⊆T_b and S_J=P_M\D_J imply H_q∩S_J⊆R_q∩(T_b\D_J).
**Dependencies:** GBC-R007-0008, GBC-R007-0014, GBC-R007-0015
**Sources:** R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0017: Resonant source cap is an exact bit
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For q∈Q_E\J with q|E, U_{q,b,J}=1[q∈S_J]=|H_q∩S_J|; independent of cutoff b.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** R006 resonant singleton H_q={q} and the source stage definition give exact 0/1 occupancy.
**Dependencies:** GBC-R006-0009, GBC-R007-0015
**Sources:** R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0018: Hybrid Prefix and first-owner certificate
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** B_{b,J}(E)=|S_J|−Σ_{q∈Q_E\J}U_{q,b,J} (integer). For every cutoff b and stage J⊆Q_E, B_{b,J}≤|G(E)|.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Remaining blocked sources in S_J form union of H_q∩S_J; union bound and U_{q,b,J}≥|H_q∩S_J| prove the inequality.
**Dependencies:** GBC-R007-0016, GBC-R007-0017, GBC-R006-0006
**Sources:** R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0019: R006 is the b=0 unprocessed-tail baseline
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** At J=∅ and b=0, R007 B_{0,∅}=R006 bare physical phase/resonance bound. For any J, B_{0,J}≥R006 B_J because R007 deletes raw odd rows already struck by J.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** T_0=O_M; nonresonant cap is old odd cap minus already-struck raw rows; resonant cap 0/1≤the old one.
**Dependencies:** GBC-R007-0018, GBC-R006-0019
**Sources:** R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0020: Monotonicity under Prefix refinement
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For b≤c and any fixed J, B_{c,J}(E)≥B_{b,J}(E).
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Every nonresonant tail cap decreases with T_c⊆T_b; resonant bits do not depend on b.
**Dependencies:** GBC-R007-0018, GBC-R007-0009
**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0021: Monotonicity under owner-stage enlargement
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For J⊆J′⊆Q_E, B_{b,J′}(E)≥B_{b,J}(E).
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** For one added r: source-stage size drops by |S_J∩H_r|, while its old tail cap was at least that loss; surviving tail caps only decrease when D_J grows. Iterate.
**Dependencies:** GBC-R007-0018, GBC-R007-0016, GBC-R007-0017
**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0022: Full-owner stage exactness and no-oracle cutoff
**Introduced:** R007 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** At J=Q_E, B_{b,Q_E}(E)=|G(E)| for any b. At b≥floor(sqrt(M)), tail caps are exact source hits but sum may still overcount overlaps if J≠Q_E.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** No tail remains for J=Q. For full b, T_b=P_M, so every cap counts actual source rows; a union bound can still repeat shared owners.
**Dependencies:** GBC-R007-0018, GBC-R007-0010
**Sources:** R007-SECONDARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0023: Strict positivity gives a physical prime-pair witness
**Introduced:** R007 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** MATH_DERIVED_NOT_LEAN_COMPILED
**Statement:** For any E=2M≥6, b,J, B_{b,J}(E)≥1 ⇒ ∃ primes p≤M and E−p≥M such that p+(E−p)=E.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Since integer bound≤|G(E)|, positive implies nonempty source survivor set; R004 gives even-target countercase exclusion.
**Dependencies:** GBC-R007-0018, GBC-FIN-0021
**Sources:** R007-PRIMARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0024: Independent finite audit of Prefix hybrid
**Introduced:** R007 | **Kind:** FINITE_VERIFIED | **Status:** FINITE_PYTHON_ORACLES_PASSED
**Statement:** Primary set audit checked 804 even targets, 19074 cutoff/stage certificates and 84306 individual tail-owner upper comparisons; independent trial division checked 135 targets and 3198 configurations. All passed.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Numerical audits compare literal source primality and clipped upper divisibility; finite certificates only.
**Dependencies:** GBC-R007-0018, GBC-R007-0020, GBC-R007-0021
**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0025: C13 owner-pair lower-composite credits cannot be a direct source-prime gain
**Introduced:** R007 | **Kind:** FORMALIZATION_GATE | **Status:** OPEN_CARRIER_CROSSWALK
**Statement:** C13 semiprime/semiprime credit examples at E=302 have lower L=49 and 133 (both composite); they are outside R007 P_M. Any direct claim that adding these J credits raises B_{b,J} is invalid without reintroducing the full composite-lower ledger.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** C13 source-prepared native rows 49,133; check composite factors and J support. This is a strict carrier type warning, not a refutation of native J.
**Dependencies:** GBC-R007-0002, GBC-R007-0005, GBC-R007-0018
**Sources:** V71-C13-HANDOFF, KR-F3
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0026: V71 acceptance status and host gate
**Introduced:** R007 | **Kind:** FORMALIZATION_GATE | **Status:** C13_PENDING_HOST_R007_UNCOMPILED
**Statement:** V71 C12 is host accepted isolated with 214 core/5 consumers; C13 ProofFix1 source is prepared but no accepted host receipt was found in R007 review. R007 native adapter has not been compiled.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Receipt separation between static KernelReview, host staged and installed V70; no automatic source acceptance.
**Dependencies:** GBC-R006-0025, GBC-R007-0024
**Sources:** V71-C12-ACCEPTED, V71-C13-REPAIR-R007
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0027: G3 physical signed telescope shares endpoint, not intermediary capacities
**Introduced:** R007 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** OPEN_TYPED_INTERMEDIATE_BRIDGE
**Statement:** KR-G3 identifies native unshifted physical survivors with goldbachSet cardinality; R007 source first-stage bound applies to the same final witness set after R004, but native Raw/Q*/K/J intermediate counts need separate typed embeddings.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Final cardinal target can be shared without termwise equality of full versus prime-source carriers.
**Dependencies:** GBC-R006-0029, GBC-R007-0018, GBC-R007-0005
**Sources:** KR-G3, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0028: All-even margin remains an independent open theorem
**Introduced:** R007 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_NONCIRCULAR_ALL_TARGET_MARGIN
**Statement:** Neither the nested Prefix upper masks nor the exact finite owner-stage bound establish ∀M≥3 ∃b,J with B_{b,J}(2M)>0 at a non-circular, uniformly controlled cutoff/stage. Final full-stage B=G is an identity, not a new proof.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Need explicit independent lower bound for retained prime sources versus physical capacities, preferably with b and owner-stage constrained independently of the unknown Goldbach witness population.
**Dependencies:** GBC-R007-0023, GBC-R007-0027, GBC-R006-0023
**Sources:** KR-G3, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R007-0029: R008 full-carrier signed owner-credit transfer required
**Introduced:** R007 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_FULL_CARRIER_NATIVE_MAP
**Statement:** R008 must prove an aligned finite-set decomposition relating P_M and C_M to native C12 Raw/Qstar/K, C13 composite/composite J, endpoint self-prime rescue and square/mixed species, then establish an independently strict envelope.
**Scope:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0
**Derivation / proof obligation:** Prove coordinate map and inverse with identical M,z and physical clipping, and owner disjointness before any cardinal addition. Do not mix C13 credit and R007 P-M.
**Dependencies:** GBC-R007-0005, GBC-R007-0025, GBC-R007-0028
**Sources:** V71-C13-HANDOFF, V71-C12-GAPS
**Native Lean:** 
**Notes:** Derived arithmetic is distinct from native Lean-accepted declaration unless a typed source bridge and host replay are recorded.

### GBC-R008-0001: Canonical odd physical lower carrier
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** A_M={x∈ℕ | 3≤x≤M and x odd}; mirror U_E(x)=E−x with E=2M.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** On A, both endpoints odd≥3; x↦R=M−x bijects A with the parity-controlled MUR radius rows.
**Dependencies:** GBC-R007-0001, GBC-REL-0001
**Sources:** KR-F3, KR-G3
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0002: Exact lower mirror coordinate
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** For x∈A_M, R=M−x satisfies 0≤R≤M−3; (M−R,M+R)=(x,E−x). The inverse on restricted parity radii is x=M−R.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Use natural subtraction inequalities x≤M and x≥3; end mirroring preserves sum E.
**Dependencies:** GBC-R008-0001, GBC-R005-0001
**Sources:** KR-F3, KR-G3
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0003: Lower and upper primality predicates
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** LPrime(x)⇔Nat.Prime(x); UPrime(x)⇔Nat.Prime(E−x) on A_M.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** All endpoints ≥3, so odd primality/compositeness is a dichotomy; avoids conflating native gcd-conditional Prefix with primality.
**Dependencies:** GBC-R008-0001, GBC-R007-0011
**Sources:** KR-G3
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0004: Four mutually exclusive physical cells
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** PP=LPrime∩UPrime; PC=LPrime∩¬UPrime; CP=¬LPrime∩UPrime; CC=¬LPrime∩¬UPrime, all restricted to A_M.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Finite intersection of binary endpoint predicates gives pairwise disjoint cells whose union is A_M.
**Dependencies:** GBC-R008-0003
**Sources:** R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0005: Four-cell cardinality conservation
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** |A_M|=|PP|+|PC|+|CP|+|CC|.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Disjoint union; do not conflate the 4 cells with C13 four square/mixed subcells of a subset of CC.
**Dependencies:** GBC-R008-0004
**Sources:** R008-PRIMARY, KR-G4
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0006: Prime-source partition across upper outcome
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** P_M=PP ⊔ PC and C_M=CP ⊔ CC; the prime-source final Goldbach count is |PP|.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Direct restrict the four-cell partition to its prime/composite lower-source halves.
**Dependencies:** GBC-R008-0004, GBC-R006-0001
**Sources:** R008-PRIMARY, KR-G3
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0007: Upper-composite shadow intersection identities
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** Ubad_M={x∈A_M | ¬Prime(E−x)}=PC ⊔ CC; C_M∩Ubad_M=CC.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Full odd upper shadow differs from its prime-source projection PC. The C13 overlap may occur only in CC.
**Dependencies:** GBC-R008-0004, GBC-R007-0002
**Sources:** R008-PRIMARY, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0008: Signed full-carrier four-cell identity
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** |PP|=|A_M|−|C_M|−|Ubad_M|+|CC| interpreted in ℤ.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Expand each cardinality by disjoint cells. This equality does not require asymptotics, CRT independence or Goldbach assumption.
**Dependencies:** GBC-R008-0005, GBC-R008-0006, GBC-R008-0007
**Sources:** R008-PRIMARY, KR-G4
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0009: Source-prime ledger exact equivalence
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** |PP|=|P_M|−|PC|=|P_M|−|Ubad_M|+|CC| over ℤ.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Use |P_M|=|PP|+|PC|, |Ubad_M|=|PC|+|CC|. Credit |CC| here belongs ONLY to full-upper-shadow accounting.
**Dependencies:** GBC-R008-0006, GBC-R008-0007
**Sources:** R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0010: Prefix retained carrier is not prime-source carrier
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** For any b≥0, T_b={x∈A_M: for all odd prime p≤b, p∤x or x=p}; P_M⊆T_b. Composite x can remain in T_b.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** This is R007 self-prime rescue in proper-divisor form. The full carrier needed for native C13 credits is T_b, not P_M.
**Dependencies:** GBC-R007-0007, GBC-R008-0006
**Sources:** KR-F1, R008-SECONDARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0011: Residual composite and upper-shadow Prefix cuts
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** X_b=T_b∩C_M, Y_b=T_b∩Ubad_M, J_b^*=X_b∩Y_b=T_b∩CC.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** All terms have same target M and identical clipping; J_b^* is the complete double-composite overlap IN the Prefix, not native C13 J.
**Dependencies:** GBC-R008-0007, GBC-R008-0010
**Sources:** R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0012: Exact Prefix-renormalized four-cell equation
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** |PP|=|T_b|−|X_b|−|Y_b|+|J_b^*| in ℤ.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** P_M⊆T_b, so PP⊆T_b; expand T_b into its four disjoint endpoint-primality cells.
**Dependencies:** GBC-R008-0008, GBC-R008-0011
**Sources:** R008-PRIMARY, R008-SECONDARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0013: Sound partial composite credit certificate
**Introduced:** R008 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** For any J⊆J_b^* and nonnegative integer Xcap≥|X_b|, Ycap≥|Y_b|, then |T_b|−Xcap−Ycap+|J|≤|PP| over ℤ.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Replace exact X and Y by upper bounds and exact overlap by a subset lower bound. No independent positivity follows.
**Dependencies:** GBC-R008-0012
**Sources:** R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0014: Physical upper-owner horizon
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** Q_E={odd prime q:q²≤E−3}; for x∈A_M, U_E(x) composite iff ∃q∈Q_E, q | U_E(x) and q<U_E(x).
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** If upper endpoint composite, least prime factor q satisfies q²≤U_E(x)≤E−3. Converse is proper divisor test.
**Dependencies:** GBC-R006-0005, GBC-R008-0001
**Sources:** KR-F3, R008-SECONDARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0015: Physical proper upper q-hit set on Prefix
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** H_q(T_b)={x∈T_b:q|E−x and E−x>q}; Y_b=⋃_{q∈Q_E}H_q(T_b).
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Direct least-factor classification, preserving endpoint self-prime rescue. Union is on T_b not P_M.
**Dependencies:** GBC-R008-0011, GBC-R008-0014
**Sources:** R008-PRIMARY, KR-F2
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0016: Finite owner union cap and multiplicity excess
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** |Y_b|≤∑_{q∈Q_E}|H_q(T_b)| with exact nonnegative overcount Σ|H_q|−|Y_b|.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Finite union bound; the overcount is not C13 J and includes raw multiple q incidences on any lower-source species.
**Dependencies:** GBC-R008-0015
**Sources:** R008-PRIMARY, KR-F1
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0017: Native-compatible safe certificate with overlap credit
**Introduced:** R008 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** For J⊆J_b^*, Xcap≥|X_b|, and Ucap≥|Y_b|, |T_b|−Xcap−Ucap+|J|≤|PP|; taking Ucap=Σ_q|H_q(T_b)| is valid.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Exact signed four-cell identity, subset credit, union bound. Native C13 maps only if J is proved subset of this common-carrier overlap.
**Dependencies:** GBC-R008-0013, GBC-R008-0016
**Sources:** R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0018: Increasing certified overlap can only improve lower bound
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** If J₁⊆J₂⊆J_b^*, fixed Xcap,Ucap, then the lower certificate for J₂ is at least that for J₁.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Cardinal monotonicity on finite sets; do not add credit labels without disjointness.
**Dependencies:** GBC-R008-0017
**Sources:** V71-C13-HANDOFF, R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0019: Resonant single-hit rule is typed to prime sources
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** If q∈Q_E and q|E, then H_q(P_M) is either {q} or empty (depending on q∈P_M and U_E(q)>q).
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** q|E−x iff q|x, and x prime. This is NOT an upper bound of one on H_q(T_b).
**Dependencies:** GBC-R006-0010, GBC-R008-0015
**Sources:** R008-SECONDARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0020: Resonant singleton does not hold on Prefix/raw carrier
**Introduced:** R008 | **Kind:** COUNTEREXAMPLE_TO_OVERSTRONG_BRIDGE | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** At E=18, q=3, T_0=A_M contains x=3 and x=9 and both upper endpoints 15 and 9 are q-divisible composite. Thus |H_3(T_0)|≥2.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Explicit counterexample; forbids copying R006 resonant prime-source cap into native Raw or T_b.
**Dependencies:** GBC-R008-0019, GBC-R008-0010
**Sources:** R008-PRIMARY, R008-SECONDARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0021: Arithmetic ordered double-semiprime overlap subset
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** D_z={x∈CC: x=pℓ, E−x=qk with p,ℓ,q,k prime and z<p≤ℓ, z<q≤k}. Then D_z⊆CC.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Factorizations certify both endpoints composite and unique least owner labels; this is an arithmetic candidate superset, not the guarded native C13 credit.
**Dependencies:** GBC-R008-0007, GBC-R007-0002
**Sources:** V71-C13-HANDOFF, R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0022: Semiprime owner uniqueness in arithmetic subset
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** For x∈D_z, the ordered pair of least prime factors (p,q) is unique; therefore owner-pair subsets of D_z are pairwise disjoint.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Uniqueness of the least prime divisor for each semiprime endpoint; mirrors C13 reported owner uniqueness only where the native bridge hypotheses hold.
**Dependencies:** GBC-R008-0021
**Sources:** R008-PRIMARY, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0023: Four square/mixed species within D_z
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** D_z partitions into square/square, square/mixed, mixed/square, mixed/mixed according to p=ℓ and q=k; counts sum exactly to |D_z|.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Two independent endpoint equalities split a subset of CC into four disjoint species; not the four prime/composite cells of A_M.
**Dependencies:** GBC-R008-0021
**Sources:** V71-C13-HANDOFF, R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0024: Prefix–semiprime inclusion with explicit cutoff
**Introduced:** R008 | **Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** If 0≤b≤z, then D_z⊆T_b. Therefore D_z=T_b∩D_z⊆J_b^*=T_b∩CC.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Every prime factor of x∈D_z exceeds z≥b, so no odd prime ≤b divides x; no self-prime exception required for these composite x.
**Dependencies:** GBC-R008-0010, GBC-R008-0021
**Sources:** R008-PRIMARY, R008-SECONDARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0025: Native C13 credit may embed but not equal D_z
**Introduced:** R008 | **Kind:** SOURCE_REPORTED_CONDITIONAL | **Status:** C13_SOURCE_PREPARED_BRIDGE_PENDING
**Statement:** Under source-certified C11/C13 cubic, proper owner, period and TailClear guards, each counted C13 credit coordinate whose least lower/upper owners exceed z gives a mapped point of D_z. No converse is claimed.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Exact native predicate and `L=M−R` proof must be inspected in the accepted source and host-compiled before upgrading from conditional typed inclusion.
**Dependencies:** GBC-R008-0021, GBC-R008-0002
**Sources:** V71-C13-HANDOFF, V71-C13-REPAIR-R007
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0026: Counterexample to unguarded C13 credit completeness
**Introduced:** R008 | **Kind:** SOURCE_SUPPORTED_COUNTEREXAMPLE | **Status:** SOURCE_AND_FINITE_ARITHMETIC
**Statement:** At E=234, x=91=7·13 and E−x=143=11·13, z=6,b=5: x∈D_z⊆T_b, but C13 TailClear reportedly excludes this native credit row.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Source handoff documents conservative exclusion despite valid double-semiprime arithmetic. This is an explicit counterexample to equating D_z and counted C13 cells.
**Dependencies:** GBC-R008-0024, GBC-R008-0025
**Sources:** V71-C13-HANDOFF, R008-SECONDARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0027: Native K composite-lower species excluded from prime-source set
**Introduced:** R008 | **Kind:** SOURCE_REPORTED_CONDITIONAL | **Status:** C12_STAGED_HOST_ACCEPTED_GUARDED
**Statement:** On accepted native C12 resonant K guards, L=M−R is composite. Hence mapped K∩P_M=∅; it can lie in C_M, subject to its extra resonance and alignment predicates.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Uses accepted C12 lower-composite fact and common coordinate. K is NOT the prime-source q|E singleton population.
**Dependencies:** GBC-R007-0003, GBC-R008-0006
**Sources:** V71-C12-ACCEPTED, V71-C12-GAPS
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0028: Native Raw/Qstar/K crosswalk must be typed and guarded
**Introduced:** R008 | **Kind:** OPEN_TYPED_BRIDGE | **Status:** OPEN_NATIVE_PREDICATE_SIGNATURE_CHECK
**Statement:** An actual native Raw or Q*/K row needs a proof x=M−R∈A_M and matched M,z, parity, source-self and interval guards before comparing cardinalities. Algebraic maps alone do not assert Raw=T_b or Q*=P_M.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Build membership implications in both directions only where supported by original native predicates; counterexamples to unguarded equalities are preserved.
**Dependencies:** GBC-R008-0002, GBC-R008-0027, GBC-R007-0029
**Sources:** V71-C12-ACCEPTED, KR-G4
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0029: C12 restoration is an existing separate native floor identity
**Introduced:** R008 | **Kind:** SOURCE_REPORTED_LEAN_THEOREM | **Status:** C12_HOST_ACCEPTED_ISOLATED_ONLY
**Statement:** The source-accepted V71 identity CarrierFloor12=CarrierFloor11+BoundaryFloor+PrimeRecovery is internal to the native aligned carrier; it cannot simply be substituted for |T_b| or |P_M|.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Retain its exact M,z and native hypotheses; standalone counting of T_b does not establish a Raw floor injection.
**Dependencies:** GBC-R008-0028, GBC-R007-0005
**Sources:** V71-C12-ACCEPTED
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0030: J credit cannot be added to R007 prime-only certificate
**Introduced:** R008 | **Kind:** FORMALIZATION_GUARD | **Status:** MATH_DERIVED_UNCOMPILED
**Statement:** R007 B_(b,Jstage) already counts prime lower sources; native C13 J counts composite/composite lower rows. Their addition is not a justified improvement absent a full all-odd ledger and aligned shadow term.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Use R008 full-carrier bound on T_b with matched native shadow and overlap; retain stage Jstage distinct from native credit J.
**Dependencies:** GBC-R007-0005, GBC-R008-0017, GBC-R008-0025
**Sources:** V71-C13-HANDOFF, R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0031: G4 confirms native signed LPF boundaries but no new margin
**Introduced:** R008 | **Kind:** SOURCE_REPORTED_LEAN_THEOREM | **Status:** STATIC_SOURCE_REVIEW_ONLY
**Statement:** KR S02-08G4 gives exact bad/zero offset partition, signed LPF boundary defect and ordered first-owner telescope, but the strict relative defect/margin inequalities remain explicit hypotheses.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Static source evidence; preserve native full-offset vs odd-half carrier reconciliation R005. 269/541 source paths reviewed, no fresh Lean replay.
**Dependencies:** GBC-R005-0008, GBC-R008-0008
**Sources:** KR-G4
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0032: Independent R008 four-cell finite audit
**Introduced:** R008 | **Kind:** FINITE_VERIFIED | **Status:** FINITE_PRIMARY_PASSED
**Statement:** Primary independently verified 1001 even targets and 8008 configurations, including proper source Prefix, semiprime-credit candidate, union/shadow, resonant limits and four-cell accounting.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Sieve-based primary oracle; bounded evidence, not a proof to infinity.
**Dependencies:** GBC-R008-0017, GBC-R008-0024
**Sources:** R008-PRIMARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0033: Independent R008 trial-divisor audit
**Introduced:** R008 | **Kind:** FINITE_VERIFIED | **Status:** FINITE_SECONDARY_PASSED
**Statement:** Secondary independently verified 223 midpoints and 892 configurations with trial-division and strict proper-divisor Prefix test, plus E=18 and E=234 regressions.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** No imported prime sieve/gcd from primary oracle; bounded evidence, not a global proof.
**Dependencies:** GBC-R008-0020, GBC-R008-0026
**Sources:** R008-SECONDARY
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0034: Non-circular all-even positive reserve remains open
**Introduced:** R008 | **Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_ALL_EVEN_STRICT_MARGIN
**Statement:** Exact |PP|=|T_b|−|X_b|−|Y_b|+|J_b^*| and conditional lower credits alone do not prove uniform strict positivity. Need Xcap,Ycap,J floor independent of Goldbach witnesses and with compatible native guards.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Do not select all owner stages by assuming a witness; do not infer asymptotic or all-target positivity from the finite census.
**Dependencies:** GBC-R008-0017, GBC-R008-0029, GBC-R007-0028
**Sources:** KR-G4, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R008-0035: R009 typed native source and phase integration worklist
**Introduced:** R008 | **Kind:** OPEN_FORMALIZATION_WORK | **Status:** STAGED_NOT_HOST_COMPILED
**Statement:** R009 should compile a standalone generic four-cell Finset identity, then derive guarded injections to C12 Raw/Qstar/K and C13 J with an independent overlap-credit floor and upper-shadow cap on one fixed physical carrier.
**Scope:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.
**Derivation / proof obligation:** Host gate requires exact project namespace/source files, two Lean threads, 570 seconds, ≤7.5 GiB PSS, standard-foundation `#print axioms`, importing consumer, no overwrites.
**Dependencies:** GBC-R008-0028, GBC-R008-0034, GBC-R008-0030
**Sources:** V71-C12-ACCEPTED, V71-C13-REPAIR-R007
**Native Lean:** 
**Notes:** Native Lean theorem acceptance requires exact source signature, typed carrier map, compiled consumer and axiom receipts. No new R008 compilation.

### GBC-R009-0001: Exact physical lower proper-prime strike catalog
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For lower odd x∈T_b(M), composite x iff ∃odd prime p with p≤⌊√M⌋, p<x and p∣x. Define L_p(T_b) by this predicate.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Composite implies least prime divisor p≤√x≤√M and p<x; conversely a proper prime divisor proves composite. Primality of witness endpoints is not an input to L_p counts.
**Dependencies:** GBC-R008-0014, GBC-R008-0010
**Sources:** KR-F3, R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0002: Exact physical upper proper-prime strike catalog
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For upper y=E−x odd ≥3 with x∈T_b, composite y iff ∃odd prime q≤⌊√(E−3)⌋, q<y and q∣y. Define U_q(T_b).
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Least-factor proof on y≤E−3 and converse proper-divisor implication.
**Dependencies:** GBC-R008-0014, GBC-R008-0015
**Sources:** KR-G3, R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0003: Processed lower strikes as a clipped finite union
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Given cutoff c_L, L_done= ⋃_{p≤c_L}L_p(T_b) with p in the lower owner catalog. L_done⊆X_b=T_b∩lowerComposite.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** All included hits have a proper lower prime divisor; no assumption that the union is first-owner disjoint.
**Dependencies:** GBC-R009-0001, GBC-R008-0011
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0004: Processed upper strikes as a clipped finite union
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Given cutoff c_U, U_done=⋃_{q≤c_U}U_q(T_b) with q in upper owner catalog. U_done⊆Y_b=T_b∩upperComposite.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** All included hits certify composite upper y; preserve q<y even when q divides E.
**Dependencies:** GBC-R009-0002, GBC-R008-0011
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0005: Joint residual after two-sided stage elimination
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** R_{b,cL,cU}=T_b\(L_done∪U_done). Its elements have no processed proper prime divisor on either endpoint.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Definition and Finset.sdiff membership, including physical E=2M clipping.
**Dependencies:** GBC-R009-0003, GBC-R009-0004
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0006: Processed two-sided collision credit
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** J_processed=L_done∩U_done⊆J_b^*=T_b∩CC. Every x in J_processed has composite lower and upper endpoints.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Intersection of two certified proper-hit sets: each predicate includes strict proper primality p<x, q<E−x. This is not equal to C13 J.
**Dependencies:** GBC-R009-0003, GBC-R009-0004, GBC-R008-0011
**Sources:** R009-PRIMARY, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0007: Exact processed overlap cardinality identity
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** |R|=|T_b|−|L_done|−|U_done|+|J_processed|, signed over ℤ.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Since L_done,U_done⊆T_b, cardinality of complement of finite union and inclusion-exclusion. Credit counts DISTINCT physical coordinates.
**Dependencies:** GBC-R009-0005, GBC-R009-0006
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0008: Remaining bad points are covered by unprocessed proper owners
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For x∈R: if x or E−x is composite, then x∈L_p for some p>cL OR x∈U_q for some q>cU.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Full owner catalogs cover every composite endpoint by least prime factor; R avoids all processed primes.
**Dependencies:** GBC-R009-0001, GBC-R009-0002, GBC-R009-0005
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0009: Residual-only lower proper-prime tail charge
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** L_tail = Σ_{p in lower owner catalog, p>cL} |R∩L_p(T_b)|. This is a valid upper bound on the number of residual lower composites not already processed.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Union bound restricted to the common two-sided residual R; do not use an unfiltered full wheel count.
**Dependencies:** GBC-R009-0008, GBC-R009-0005
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0010: Residual-only upper proper-prime tail charge
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** U_tail=Σ_{q in upper owner catalog, q>cU}|R∩U_q(T_b)|; analogous upper-composite residual cap.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Keep q proper endpoint, resonant multiple strikes allowed on composite lower carriers. No prime-source singleton substitution.
**Dependencies:** GBC-R009-0008, GBC-R009-0005, GBC-R008-0020
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0011: Two-sided residual-only strictly sound Goldbach lower certificate
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** B_two(E,b,cL,cU)=|R|−L_tail−U_tail ≤ G(E), signed arithmetic, for every even E≥6.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** G=|R\remainingBad|; remainingBad⊆∪unprocessed lower and upper hits; union bound and full Goldbach membership. No Goldbach witness count used in B computation.
**Dependencies:** GBC-R009-0007, GBC-R009-0008, GBC-R009-0009, GBC-R009-0010, GBC-R008-0012
**Sources:** R009-PRIMARY, KR-G3
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0012: Local stage-refinement identity
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** On adding owner hit H to the processed union, R_new=R_old\H. The revised certificate difference is the sum, over other unprocessed owner hits, of their lost residual intersections, and is nonnegative.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Because  |R_old|−|R_new|=|R_old∩H| cancels exactly the removed own tail charge. For any other q, its hit-count can only decrease when R shrinks.
**Dependencies:** GBC-R009-0011, GBC-R009-0005
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0013: Two-sided owner-stage monotonicity
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** If cL≤cL′ and cU≤cU′ then B_two(E,b,cL,cU)≤B_two(E,b,cL′,cU′).
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Iterate preceding single-owner refinement in both upper/lower catalogs. No monotonicity of raw occupancy by itself is assumed.
**Dependencies:** GBC-R009-0012
**Sources:** R009-PRIMARY, R009-SECONDARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0014: Rescued Prefix monotonicity for residual-only certificate
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** If b≤b′ then B_two(E,b,cL,cU)≤B_two(E,b′,cL,cU), with fixed owner catalogs and stage cutoffs.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** T_b′⊆T_b and every removed x has a proper small-prime divisor in lower catalog (so its contribution to current residual-tail signed sum is nonpositive unless already processed). Thus deleting x cannot lower the bound.
**Dependencies:** GBC-R009-0011, GBC-R008-0010, GBC-R009-0001
**Sources:** R009-PRIMARY, R009-SECONDARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0015: Complete owner stages evaluate exact witness count
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** If cL≥⌊√M⌋ and cU≥⌊√(E−3)⌋ then L_tail=U_tail=0 and B_two=|R|=G(E).
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Full lower and upper proper-divisor sieve; no statement of positive G follows without separate witness argument.
**Dependencies:** GBC-R009-0011, GBC-R009-0008
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0016: Strict positivity extraction without target-witness assumption
**Introduced:** R009 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For any b,cL,cU, B_two(E,b,cL,cU)≥1 implies that E has a prime pair.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Since B_two≤G(E) and G(E) is a nonnegative integer, a strictly positive lower bound certifies a Goldbach witness.
**Dependencies:** GBC-R009-0011, GBC-FIN-0005
**Sources:** KR-G3, R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0017: Disjoint paired first-owner credit ledger
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Each x∈J_processed may be assigned the least processed proper lower prime p and least processed proper upper prime q; distinct (p,q) cells partition J_processed.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Uniqueness of min prime divisor. This is a physical first-owner pair partition; arbitrary C13 square/mixed species are a separate refinement.
**Dependencies:** GBC-R009-0006, GBC-R008-0022
**Sources:** KR-F4, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0018: First-owner double strike cells admit physical congruence representation
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For each owner pair (p,q), x lies on lower zero ray mod p and mirrored upper zero ray x≡E (mod q), plus parity, clipped interval, and earlier-owner exclusions.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** The residue intersection is necessary; equivalence also needs strict proper endpoint and minimal-owner predicates. Do not infer arbitrary phase independence.
**Dependencies:** GBC-R009-0017, GBC-OP-0024
**Sources:** KR-F1, R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0019: Euclidean Wave–Shear occupancy in each clipped raw owner ray
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For integers a,L,H and d≥1 with L≤H, # {x∈[L,H]:x≡a(mod d)} = ⌊(H−a)/d⌋−⌊((L−1)−a)/d⌋ using signed floor division, and quotient/remainder carry is exact.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Physical interval counting; this does not imply uniform nonclustering once earlier-owner or Prefix filters are imposed.
**Dependencies:** GBC-R009-0018, GBC-OP-0028
**Sources:** KR-F1, KR-G4
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0020: Guarded native C13 credit embeds into processed owner-pair credit
**Introduced:** R009 | **Kind:** SOURCE_CONDITIONAL_BRIDGE | **Status:** NATIVE_SIGNATURE_AND_HOST_PENDING
**Statement:** If a counted C13 coordinate R has physical x=M−R∈T_b, composite endpoints, native owner p≤cL and q≤cU with proper-divisor and all cubic/period/TailClear guards, then x∈J_processed.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Requires source-level Lean membership and owner bridge. Under b≤z and p,q>z, x∈T_b by R008, but C13 host acceptance still pending.
**Dependencies:** GBC-R008-0025, GBC-R009-0017, GBC-R009-0006
**Sources:** V71-C13-HANDOFF, V71-C13-REPAIR-R007
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0021: Processed paired-owner credit strictly larger in scope than C13 candidate species
**Introduced:** R009 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** J_processed may include double composites with three or more prime factors on an endpoint, or C13 TailClear-rejected semiprimes, without asserting equality to native J.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Pure proper-divisor overlap at fixed processed cutoffs; E=234,x=91 owner pair 7,11 can be in J_processed although C13 rejects by TailClear.
**Dependencies:** GBC-R009-0006, GBC-R008-0026, GBC-R009-0020
**Sources:** R009-SECONDARY, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0022: Native Raw/Qstar/K compatibility retains coordinate guards
**Introduced:** R009 | **Kind:** OPEN_TYPED_NATIVE_CROSSWALK | **Status:** NATIVE_SIGNATURE_CHECK_REQUIRED
**Statement:** No equality Raw=T_b, Q*=primeSources or K=prime-source resonant hits is claimed. To reuse native C12 floors require x=M−R parity, clipping, common M,z, self-prime, and resonant/composite-lower memberships.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Source C12 acceptance is isolated staging. R009 generic stage can be composed only through a genuinely proved native injection on a single carrier.
**Dependencies:** GBC-R008-0027, GBC-R008-0028, GBC-R009-0011
**Sources:** V71-C12-ACCEPTED, KR-G4
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0023: Native C12 restoration and two-sided count are different lower floors
**Introduced:** R009 | **Kind:** SOURCE_STATUS_RECONCILIATION | **Status:** NATIVE_COMPOSITION_NOT_PROVED
**Statement:** C12 CarrierFloor12=CarrierFloor11+BoundaryFloor+PrimeRecovery is accepted internally; B_two is a separate signed physical residual certificate, not a direct algebraic substitute for the native Raw/Q*/J envelope.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** A V71 theorem consumer must prove aligned carriers and signs before importing both estimates.
**Dependencies:** GBC-R008-0029, GBC-R009-0022
**Sources:** V71-C12-ACCEPTED
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0024: C13 ProofFix1 acceptance remains unverified in latest checked daily ledger
**Introduced:** R009 | **Kind:** CUSTODY_STATUS | **Status:** SOURCE_PREPARED_HOST_PENDING
**Statement:** C13 ProofFix1 shows source repair and expected 234 core and 6 consumer checks; no actual accepted host receipt was found in checked Oct16 LedgerLog.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Do not promote C13 without completed host logs/compiled artifacts and permitted-foundation axiom results.
**Dependencies:** GBC-R008-0025
**Sources:** V71-C13-REPAIR-R007
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0025: R009 54000 deterministic certificate trials
**Introduced:** R009 | **Kind:** FINITE_EVIDENCE | **Status:** PRIMARY_PASSED
**Statement:** Primary sieve/SPF oracle verifies 1,004 even targets, 54,000 proper-divisor certificate configurations, 24,006 stage monotonic and 5,002 Prefix monotonic comparisons.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Includes E=10000 and E=100000 explicit finite positive margins; all checks compare independently to actual prime pairs post hoc.
**Dependencies:** GBC-R009-0011, GBC-R009-0013, GBC-R009-0014
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0026: R009 independent 1603 explicit divisor census
**Introduced:** R009 | **Kind:** FINITE_EVIDENCE | **Status:** SECONDARY_PASSED
**Statement:** Secondary independent trial-division oracle verifies 229 even targets and 1,603 configurations, with E18 resonance and E234 TailClear exclusions.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Implementation does not import primary SPF decomposition; no inference to unbounded E.
**Dependencies:** GBC-R009-0011, GBC-R009-0021
**Sources:** R009-SECONDARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0027: Fixed small two-sided stages need not yield positive margins
**Introduced:** R009 | **Kind:** COUNTEREXAMPLE_TO_OVERSTRONG_MARGIN | **Status:** FINITE_NEGATIVE_CERTIFICATE
**Statement:** At E=50000,b=5,cL=cU=11, the sound certificate is -612 while G(E)=450; a uniform positive margin for such a fixed stage is false.
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Exact bounded counterexample to universal stage-11 positivity, not a Goldbach counterexample.
**Dependencies:** GBC-R009-0011, GBC-R009-0025
**Sources:** R009-PRIMARY
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R009-0028: R010 independent all-even strict envelope remains open
**Introduced:** R009 | **Kind:** OPEN_UNIFORM_STRICT_MARGIN | **Status:** NOT_PROVED
**Statement:** To exclude every countercase, choose stage/cutoff parameters and prove B_two(E,b(E),cL(E),cU(E))≥1 by independent analytic/native Wave-Shear/owner bounds for all E≥E0, then finite-check [4,E0).
**Scope:** E=2M≥6, odd lower x with 3≤x≤M, upper E−x≥3; all sets clipped to the same physical carrier.
**Derivation / proof obligation:** Finite success, exact identities, C12 acceptance, and C13 staged research do not establish this universal strict inequality.
**Dependencies:** GBC-R009-0016, GBC-R009-0022, GBC-R009-0027, GBC-R008-0034
**Sources:** KR-G4, V71-C13-HANDOFF
**Native Lean:** 
**Notes:** Only precise listed hypotheses. Native V71 bridging is not accepted until actual source declaration and host evidence.

### GBC-R010-0001: Odd-lattice coordinate transfer for clipped physical runs
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For each maximal residual run I={a+2i:0≤i<n}, a odd≥3, n>0 and a+2(n−1)≤M. This partitions the R009 residual as disjoint union of such runs.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Every finite subset of the finite odd carrier uniquely decomposes into maximal runs of consecutive odd lattice positions. No periodic extension of the physical interval.
**Dependencies:** GBC-R009-0005, GBC-OP-0001
**Sources:** R010-PRIMARY, KR-H1
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0002: Euclidean single-owner quotient and binary Wave remainder
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Let p be an odd prime, solve a+2i≡v (mod p) by i0=(v−a)*2^{-1} mod p in [0,p). For length n=kp+s (0≤s<p), raw strike count is k+[i0<s].
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Partition i=0..n−1 into k complete p blocks and one remainder of length s. Works for v=0 lower or v=E mod p upper. Physical run, no full primorial lift.
**Dependencies:** GBC-R010-0001, GBC-R009-0017
**Sources:** KR-H1, R010-PAIR
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0003: Proper lower self-prime correction to a raw physical wave
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** The proper lower-owner count for p on a run is the raw p|x count minus 1 iff p itself is a member of the run (and hence is a raw hit).
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** At x=p the divisibility is non-proper. For all x≠p, p divides x implies p<x on x≥3 if x positive and p prime.
**Dependencies:** GBC-R010-0002, GBC-R009-0001
**Sources:** R010-PAIR, R010-PRIMARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0004: Proper upper endpoint equality guard
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** The proper upper-owner count is the raw q|(E−x) count minus 1 if x=E−q lies in the run. In the usual E=2M physical half-carrier with q≤sqrt(E−3), this equality coordinate is outside x≤M.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Retain the correction in general odd-lattice interfaces; for M≥3 and q≤sqrt(2M−3)<M, x=2M−q>M.
**Dependencies:** GBC-R010-0002, GBC-R009-0002
**Sources:** R010-PAIR
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0005: Exact runwise Wave-Shear sum for residual tail charges
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Each R009 tail-owner hit population |A_(side,p)| equals Σ over residual odd-runs (⌊n/p⌋+[i0 < n mod p]−proper-self correction).
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Disjoint run partition and exact single-run residue count; first-owner stages are already removed from R. All terms count actual physical coordinates.
**Dependencies:** GBC-R010-0001, GBC-R010-0002, GBC-R010-0003, GBC-R010-0004
**Sources:** R010-PRIMARY, R010-PAIR
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0006: Shear-plateau linearity with phase caveat
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For fixed run length n and quotient k=floor(n/p), remainder s=n−kp is linear in p within the constant quotient plateau n/(k+1)<p≤n/k. Phase i0 depends on p and start a; no anti-clustering inequality follows from plateau linearity alone.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Euclidean division identity; phase varies by modular inverse. Avoid treating δ bits as freely independent or deterministically anti-aligned.
**Dependencies:** GBC-R010-0002, GBC-OP-0003
**Sources:** KR-H1, R010-PAIR
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0007: Two distinct owner moduli: local paired Wave phase
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For distinct odd primes p,q and run origin a, solve i≡i_p mod p, i≡i_q mod q via i*=i_p+p*((i_q−i_p)*p^{-1} mod q) mod pq. Raw coincidence count on run is floor(n/pq)+[i*<n mod pq].
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Direct Bézout/inverse arithmetic on the two physical phase coordinates; no global wheel. Proper endpoint-equality coordinates require subtraction.
**Dependencies:** GBC-R010-0002, GBC-R010-0001
**Sources:** R010-PAIR, KR-H1
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0008: Same-prime lower/upper resonance in a physical run
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For paired labels (L,p),(U,p), raw simultaneous hits occur iff p|E; if yes, they share one residue i_p modulo p and count floor(n/p)+[i_p<n mod p], before proper correction.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Require i≡−a/2 and i≡(E−a)/2 modulo p; difference E/2 modulo p, and p odd, so coincide iff p|E.
**Dependencies:** GBC-R010-0002, GBC-R009-0018
**Sources:** R010-PAIR, R009-SECONDARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0009: Exact proper pair-hit correction
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** The proper intersection |A_i∩A_j| on a physical run equals the raw common-congruence count minus the number of distinct endpoint-self coordinates that satisfy both raw congruences but fail at least one proper-divisor test.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** For each label only x=p (lower) or x=E−q (upper) can fail properness while satisfying raw divisibility. Subtract these exceptions once per physical x.
**Dependencies:** GBC-R010-0003, GBC-R010-0004, GBC-R010-0007, GBC-R010-0008
**Sources:** R010-PAIR
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0010: Tail owner event family on one residual carrier
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Let Ω index all unprocessed lower/upper proper owner events A_i⊆R and k(x)=|{i∈Ω:x∈A_i}|. The R009 baseline satisfies B9=Σ_{x∈R}(1−k(x)).
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Swap finite incidence summation over x and indexed owner labels; preserve labels L,p and U,q even when p=q.
**Dependencies:** GBC-R009-0011, GBC-R010-0005
**Sources:** R010-PRIMARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0011: Disjoint owner-label matching and sitewise pair occupancy
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** A finite matching ℳ is a set of unordered distinct-label pairs with no label in more than one pair. Let c(x)=|{(i,j)∈ℳ: x∈A_i∩A_j}|. Then 2c(x)≤k(x).
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Each matched hit at x consumes two distinct owner labels; disjointness prevents reuse.
**Dependencies:** GBC-R010-0010
**Sources:** R010-PRIMARY, R010-SECONDARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0012: Exact matching intersection credit by double-counting
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Σ_(i,j∈ℳ)|A_i∩A_j|=Σ_(x∈R)c(x) for every disjoint owner-label matching ℳ.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Finite sum swap; collisions are counted on the actual residual R. No assumption pair intersections from different matched pairs are disjoint as coordinate sets.
**Dependencies:** GBC-R010-0011, GBC-R010-0010
**Sources:** R010-PRIMARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0013: Universal R010 collision-corrected survivor lower bound
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** For any matching ℳ, B10=|R|−Σ_i|A_i|+Σ_(i,j∈ℳ)|A_i∩A_j| satisfies B9≤B10≤|GoldbachSet(M)|.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** For x with k=0, c=0 and local contribution=1; if k≥1, 2c≤k implies 1−k+c≤0. Since zero-hit x are exactly prime pairs by the complete proper-owner catalogs, sum gives B10≤G. Nonnegative matching credit yields B9≤B10.
**Dependencies:** GBC-R010-0011, GBC-R010-0012, GBC-R009-0011, GBC-R009-0012
**Sources:** R010-PRIMARY, R010-SECONDARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0014: Greedy matching is a valid deterministic finite certificate policy
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Sort positive intersection weights |A_i∩A_j| descending with deterministic ties; select pair iff neither label already used. The result is a matching and B10 is sound.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Any greedy schedule enforces unique label usage. Optimality not claimed, and a reoptimized greedy matching does not automatically inherit monotonicity across stage changes.
**Dependencies:** GBC-R010-0013
**Sources:** R010-PRIMARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0015: Physical quotient/remainder evaluation of matching credit
**Introduced:** R010 | **Kind:** UNIVERSAL_EXACT | **Status:** MATHEMATICAL_DERIVED_NOT_LEAN_COMPILED
**Statement:** Each selected pair intersection can be computed as a sum over residual odd-run Euclidean counts with one local period p*q (p≠q) or p (same resonant prime), less proper-source corrections.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Combine local paired-phase formula with disjoint run partition; match never requires a full product of all owner moduli.
**Dependencies:** GBC-R010-0007, GBC-R010-0008, GBC-R010-0009, GBC-R010-0012
**Sources:** R010-PAIR, KR-H1
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0016: R010 is not native H2 sliding pair-credit by definitional equality
**Introduced:** R010 | **Kind:** SOURCE_RECONCILIATION | **Status:** NATIVE_TYPED_BRIDGE_OPEN
**Statement:** R010 ℳ collision sums use one physical E and one fixed residual R. H2 slidingCoveragePairMultiplicity uses window-start weights and owner-first multiplicity. Any equivalence must specify a window weighting/candidate map, with no implicit equality.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Source H2 shows exact owner-weighted pair=prior+nested ledger and strict credit-budget iff successful windows; retains width and target hypotheses.
**Dependencies:** GBC-R010-0013, GBC-R009-0022
**Sources:** KR-H2, KR-G4
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0017: Native H1 shifted residue count can be reused after coordinate normalization
**Introduced:** R010 | **Kind:** NATIVE_CROSSWALK_CANDIDATE | **Status:** SOURCE_LEVEL_NOT_COMPILED
**Statement:** Odd-run index i∈[0,n) maps to physical x=a+2i; a ZMod(p) shifted-residue count supports a congruence fiber after proving the affine 2 invertible reindex and endpoint clips.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** H1 reviewed Finset(ZMod p) shifted counts and clipped interval theorems. Must prove mapping from 2i+a and proper-source correction, not assume equal carriers.
**Dependencies:** GBC-R010-0002, GBC-R010-0005
**Sources:** KR-H1
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0018: Native C12/C13 credit remains guarded and distinct
**Introduced:** R010 | **Kind:** NATIVE_GUARD_STATUS | **Status:** OPEN_TYPED_BRIDGE_AND_C13_HOST_PENDING
**Statement:** Native C12 Raw/Q*/K floors and C13 strict TailClear owner-pair J cannot be replaced by R010 matching sum without actual clipping, parity, cutoff, cubic and owner membership bridges.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** C13 host receipt remains pending in checked daily ledger; C12 isolated staged acceptance only. H2 review is static and unrelated to host-staged C13 proof status.
**Dependencies:** GBC-R009-0022, GBC-R009-0024, GBC-R010-0016
**Sources:** V71-C12-ACCEPTED, V71-C13-HANDOFF, KR-H2
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0019: Finite R010 primary and secondary certificate validation
**Introduced:** R010 | **Kind:** FINITE_EVIDENCE | **Status:** PRIMARY_AND_SECONDARY_PASSED
**Statement:** Primary audit: 5,070 configurations across 507 even E, 5,140,532 physical wave phase counts; matching improves 2,281 and turns 32 baseline nonpositive configurations positive. Secondary: 1,015 independent configurations across 203 targets.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Separate primary SPF and secondary trial-prime/sets oracle; primary comparisons actual G are post hoc; finite only.
**Dependencies:** GBC-R010-0013, GBC-R010-0014
**Sources:** R010-PRIMARY, R010-SECONDARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0020: Finite R010 local paired-phase validation
**Introduced:** R010 | **Kind:** FINITE_EVIDENCE | **Status:** PHASE_AUDIT_PASSED
**Statement:** An independent randomized and boundary regression validates 11,760 single-owner and 5,880 paired-owner run counts, including 278 equal-prime pairs and 2,009 cases with a self-coordinate in the scanned physical run.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Script enumerates literal odd lattice points as oracle and compares to quotient/remainder+inverse calculations. No Lean compilation or infinite cardinal theorem claimed.
**Dependencies:** GBC-R010-0009, GBC-R010-0015
**Sources:** R010-PAIR
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0021: Bounded R010 positive example E=30
**Introduced:** R010 | **Kind:** BOUNDED_CERTIFICATE | **Status:** FINITE_CHECKED
**Statement:** At E=30,b=0,lowerCut=upperCut=0, baseline B9=0, matching credit 2, B10=2, while direct prime-pair count is 3.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Valid positive certificate for one even target, not a uniform theorem.
**Dependencies:** GBC-R010-0013, GBC-R010-0019
**Sources:** R010-PRIMARY, R010-SECONDARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0022: Bounded R010 E=10000 and E=100000 improvement
**Introduced:** R010 | **Kind:** BOUNDED_CERTIFICATE | **Status:** FINITE_CHECKED
**Statement:** At E=10000,b=5,cl=31,cu=43: B9=105, pair credit=8, B10=113, G=127. At E=100000 same parameters: B9=343, credit=40, B10=383, G=810.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Does not by itself supply an all-target stage-policy bound; all numbers are finite independently checked by the audit.
**Dependencies:** GBC-R010-0019
**Sources:** R010-PRIMARY, R010-SECONDARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0023: Matching upper-bounds pair redundancy but cannot force unbounded strict margin
**Introduced:** R010 | **Kind:** OPEN_UNIFORM_MARGIN | **Status:** UNPROVED_ALL_TARGET
**Statement:** If for some E all residual positions have at least one tail obstruction, then every valid B10≤0. Physical Wave–Shear phase rigidity and matching credit alone do not establish such total coverage is impossible.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Logical consequence of per-coordinate bound and absence of an independently proved anti-shield theorem.
**Dependencies:** GBC-R010-0013, GBC-R009-0028
**Sources:** R010-PRIMARY, KR-H2
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0024: Exact R010 termination criterion for a global proof
**Introduced:** R010 | **Kind:** OPEN_UNIFORM_PROOF_OBLIGATION | **Status:** NOT_PROVED
**Statement:** A complete Goldbach proof would require a constructive all-even cutoff policy b(E),cl(E),cu(E), matching ℳ(E), and independently proved B10(E)≥1 beyond a threshold plus rigorously certified finite cases below it; alternatively an all-target native H2 strict credit budget via proved carrier map.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** B10≤G is a reduction, not proof B10>0; no universal positivity is claimed or host-compiled.
**Dependencies:** GBC-R010-0023, GBC-R010-0016, GBC-R009-0028
**Sources:** KR-H2, R010-PRIMARY
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0025: H3 canonical earlier-prime interval period and incomplete remainder remain separate from R010 fixed physical runs
**Introduced:** R010 | **Kind:** SOURCE_RECONCILIATION | **Status:** H3_SOURCE_REVIEWED_TYPED_BRIDGE_PENDING
**Statement:** The source H3 exact interval count splits n into complete earlier-prime product periods and a start-phase-dependent terminal remainder; only complete periods admit the canonical phase-independent block cardinal. This is not definitional equality to R010 odd-run per-owner phase counts.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Reusing requires explicit affine indexing of the earlier-prime-free multiplier interval and physical residual runs, plus boundary and proper-source guard theorems.
**Dependencies:** GBC-R010-0005, GBC-R010-0017
**Sources:** KR-H3, KR-H2
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R010-0026: H3 exact clipped sliding coverage weight must be carried into fixed-carrier map
**Introduced:** R010 | **Kind:** SOURCE_RECONCILIATION | **Status:** H3_SOURCE_REVIEWED_TYPED_BRIDGE_PENDING
**Statement:** H3 proves exact admissible window-start count from inclusive clipped endpoints, with full L only when both nonclipping conditions hold; this weight differs from a fixed physical residual coordinate counted once in R010.
**Scope:** E=2M≥6, 3≤x≤M odd; all owner hits proper, clipped to the same R009 residual R, p,q odd primes
**Derivation / proof obligation:** Any H2 weighted credit / R010 fixed-residual matching comparison must transport exact multiplicities and reject uniform L replacement at boundaries.
**Dependencies:** GBC-R010-0016, GBC-R010-0025
**Sources:** KR-H3, KR-H2
**Native Lean:** 
**Notes:** No Goldbach witness assumption for certificate. Finite testing is not an unbounded theorem; native kernel replay required before host accepted status.

### GBC-R011-0001: Exact physical window interval for a fixed lower source
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** For x∈[2,M], source x lies in the L-wide physical window starting at a exactly when 2≤a≤M+1−L and a≤x<a+L. Thus its admissible starts form the inclusive interval [max(2,x+1−L),min(x,M+1−L)].
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Intersect inequalities 2≤a≤M+1−L with a≤x and x−L+1≤a. Integer endpoint clipping retains L=1 and upper/lower edges.
**Dependencies:** GBC-R010-0026, GBC-R009-0011
**Sources:** KR-H3, R011-PRIMARY
**Native Lean:** FiveUP.slidingStartCoverageSet, FiveUP.mem_slidingStartCoverageSet
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0002: Exact physical clipped placement weight
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** w_L(x)=max(0,min(x,M+1−L)−max(2,x+1−L)+1). For 2≤x≤M and 1≤L≤M−1, 1≤w_L(x)≤L.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Count the integer interval of preceding entry; a=x−L+1..x supplies at most L starts; endpoints of [2,M] are covered.
**Dependencies:** GBC-R011-0001
**Sources:** KR-H3, R011-PRIMARY
**Native Lean:** FiveUP.slidingStartCoverageMultiplicity_eq
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0003: Window-restricted residual owner strikes
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** R_a={x∈R : a≤x<a+L}; each tail label i has clipped strike A_i(a)=A_i∩R_a; k(x)=#{i:x∈A_i}. Proper endpoint divisor guards are carried unchanged by restriction.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Window restriction commutes with intersection; no new raw proper-divisor assumptions.
**Dependencies:** GBC-R009-0011, GBC-R010-0001, GBC-R011-0001
**Sources:** R010-PRIMARY, R011-PRIMARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0004: Exact local first-order strike incidence sum
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Σ_i|A_i(a)|=Σ_{x∈R_a}k(x), for any finite label catalog.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Double count finite relation {(i,x):x∈A_i(a)}; no arithmetic approximation.
**Dependencies:** GBC-R011-0003
**Sources:** R011-PRIMARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0005: A label matching has at most floor(k(x)/2) occupied pairs at each site
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** For any matching ℳ of disjoint tail labels, c_ℳ(x)=Σ_{(i,j)∈ℳ}1_{i,j∈hits(x)} satisfies 2c_ℳ(x)≤k(x).
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Each credited edge consumes two distinct labels present in hits(x); matching disjointness is essential.
**Dependencies:** GBC-R010-0013, GBC-R011-0004
**Sources:** KR-H2, R011-PRIMARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0006: Exact pointwise local match-credit deficit identity
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** If k(x)=0 then 1−k(x)+c_ℳ(x)=1; if k(x)≥1 then 1−k(x)+c_ℳ(x)=−(k(x)−1−c_ℳ(x))≤0.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Use c≤floor(k/2)≤k−1 for positive integer k; no assumed prime witness.
**Dependencies:** GBC-R011-0005
**Sources:** R011-PRIMARY, KR-H2
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0007: Exact window-local certificate and nonnegative overcharge
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** B_a(ℳ)=|R_a|−Σ_i|A_i(a)|+Σ_{(i,j)∈ℳ}|A_i(a)∩A_j(a)|. Let Z_a={x∈R_a:k(x)=0}. Then |Z_a|−B_a=Σ_{x∈R_a:k(x)≥1}(k(x)−1−c_ℳ(x))≥0.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Sum pointwise deficit identity and finite incidence; Z_a is exactly absence of proper remaining owners, mathematically equal to Goldbach witness positions in this restricted physical carrier.
**Dependencies:** GBC-R011-0003, GBC-R011-0004, GBC-R011-0006, GBC-R008-0001
**Sources:** R011-PRIMARY, KR-H2
**Native Lean:** Proposed R011WindowMatchedDeficitIdentity
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0008: Local strict certificate implies a physical Goldbach witness
**Introduced:** R011 | **Kind:** CONDITIONAL_GOLDBACH_CERTIFICATE | **Status:** EXACT_CONDITIONAL_MATH_UNCOMPILED
**Statement:** If B_a(ℳ)≥1, then Z_a≠∅ and hence 2M=x+(2M−x) for some two primes x,2M−x with x in [a,a+L).
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Integer nonnegative witness card and exact tail-owner completeness; a strictly positive bound is a sufficient certificate, not a proof that it is positive for every target.
**Dependencies:** GBC-R011-0007, GBC-FIN-0004
**Sources:** R011-PRIMARY, V71-C9
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0009: Exact window-sum / H3 physical coverage transport
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Σ_{a=2}^{M+1−L} Σ_{x∈R_a}f(x)=Σ_{x∈R}w_L(x)f(x) for arbitrary integer-valued f on R.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Swap finite sums over incidence relation { (a,x): a window contains x }; w_L(x) is exactly H3 clipped coverage multiplicity.
**Dependencies:** GBC-R011-0001, GBC-R011-0002, GBC-R011-0003
**Sources:** KR-H3, KR-H1, R011-PRIMARY
**Native Lean:** FiveUP.slidingStartCoverageMultiplicity_eq
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0010: Fixed-matching weighted certificate transport
**Introduced:** R011 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** For any one fixed disjoint matching ℳ, Σ_a B_a(ℳ)=Σ_{x∈R}w_L(x)(1−k(x)+c_ℳ(x)); all clipped boundary weights are exact.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Insert f(x)=1−k(x)+c_ℳ(x) into previous transport identity; no w=L substitution on boundary.
**Dependencies:** GBC-R011-0007, GBC-R011-0009
**Sources:** KR-H3, R011-PRIMARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0011: Per-window optimum matching dominates every fixed matching in aggregate
**Introduced:** R011 | **Kind:** UNIVERSAL_MATCHING_OPTIMIZATION | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Let B_a* maximize B_a(ℳ) over finite label matchings ℳ (empty matching admitted). Then Σ_a B_a*≥Σ_a B_a(ℳ_fixed) for every fixed matching ℳ_fixed.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Optimality holds pointwise for each a; summing preserves inequality. Does not assume any witness.
**Dependencies:** GBC-R011-0010
**Sources:** R011-PRIMARY, R011-SECONDARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0012: Universal weighted-window lower bound on witness multiplicity
**Introduced:** R011 | **Kind:** CONDITIONAL_GOLDBACH_CERTIFICATE | **Status:** EXACT_CONDITIONAL_MATH_UNCOMPILED
**Statement:** Σ_a B_a(ℳ_a) ≤ Σ_{x∈R}w_L(x)1_{k(x)=0} ≤ L·G(E). Hence Σ_a B_a≥1 implies Goldbach, and G(E)≥max(0,ceil(Σ_a B_a/L)).
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** First inequality sums local certificates, second uses w≤L and witness inclusion; integer ceiling if positive. No universal positivity asserted.
**Dependencies:** GBC-R011-0007, GBC-R011-0009, GBC-R011-0002
**Sources:** KR-H3, R011-PRIMARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0013: Full H3 weight is strictly smaller than nominal window length at physical endpoints
**Introduced:** R011 | **Kind:** BOUNDARY_REGRESSION | **Status:** DIRECT_EXACT_ARITHMETIC
**Statement:** Example M=15,L=5,x=3 gives w_L(3)=2<L=5; x=15 gives w_L(15)=1. Therefore replacing w_L(x) by L for all x can corrupt signed carrier identities.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Evaluate exact clipped interval; preserve natural / integer endpoint conventions.
**Dependencies:** GBC-R011-0002
**Sources:** KR-H3, R011-PRIMARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0014: R011 fixed residual maps into H3 offsets only through x=M−R
**Introduced:** R011 | **Kind:** NATIVE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_TYPED_BRIDGE_PENDING
**Statement:** The H3 source uses radius R in goldbachOffsetSpace M with x=M−R; the R011 odd-lower x runs over 3≤x≤M with prime-source boundary guards. Window starts and multiplicity coincide only after proving the reflection and carrier restriction.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Explicit typed map x↦M−x and positivity, parity, strict endpoint guard, and native weight equalities.
**Dependencies:** GBC-R011-0001, GBC-R005-0001, GBC-R010-0026
**Sources:** KR-H3, KR-H2
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0015: R011 matching credit is not H2 native weighted full-window pair multiplicity by definition
**Introduced:** R011 | **Kind:** NATIVE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_TYPED_BRIDGE_PENDING
**Statement:** H2 pair-credit includes full candidate-offset multiplicities, first-owner conditioning, and nested pair correction. R011 uses residual-site tail labels and an edge-disjoint matching. A bridge must fix source/target carriers, prior-owner pruning, coverage multiplicities, and actual per-cell intersections.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** No formal equality follows from similar names or both expressions being called credit.
**Dependencies:** GBC-R011-0010, GBC-R011-0014, GBC-R010-0016
**Sources:** KR-H2, KR-H3
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0016: H3 complete-period earlier-prime multiplier counts remain a distinct phase transport
**Introduced:** R011 | **Kind:** NATIVE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_TYPED_BRIDGE_PENDING
**Statement:** Earlier-prime-free multiplier intervals have quotient/remainder decomposition by P(M,p), with exact phase-dependent terminal remainder; R011 uses physically clipped prime-side tail strikes and optimized window matchings. Their arithmetic may compose, but is not definitional equality.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Need explicit map from multiplier t to physical endpoint, owner labels and shift; retain prior-prime-free condition and window clipping.
**Dependencies:** GBC-R010-0025, GBC-R011-0014
**Sources:** KR-H3, KR-H2
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0017: Native C12/C13 Raw/Q*/K/J typed bridge remains guarded
**Introduced:** R011 | **Kind:** NATIVE_GUARD_STATUS | **Status:** OPEN_TYPED_BRIDGE_AND_C13_HOST_PENDING
**Statement:** The C13 four-species composite/composite credits are not R011 prime-source window witnesses. C12 restoration floors and C13 candidate credit maps may feed full-carrier budgets only with original cutoff, phase, Ω/PrimeEX, owner and TailClear guards.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Do not infer accepted C13 or an all-target strict margin from R011 local windows.
**Dependencies:** GBC-R008-0024, GBC-R009-0024, GBC-R011-0015
**Sources:** V71-C12-ACCEPTED, V71-C13-HANDOFF, KR-H2
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0018: R011 finite primary arithmetic witness audit
**Introduced:** R011 | **Kind:** FINITE_EVIDENCE | **Status:** FINITE_PRIMARY_CHECKED
**Statement:** 106 even targets; 2,040 stage/width configurations, 97,736 local-window certificates, 1,960 complete-window family transport identities. All lower bounds ≤ direct witness counts.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** SPF/factor-set prime factorization; exact max-weight matching via networkx; primality used only for validation after certificate.
**Dependencies:** GBC-R011-0007, GBC-R011-0010, GBC-R011-0012
**Sources:** R011-PRIMARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0019: R011 independent trial divisor and brute-force matching audit
**Introduced:** R011 | **Kind:** FINITE_EVIDENCE | **Status:** FINITE_INDEPENDENT_CHECKED
**Statement:** 800 sampled windows recomputed from trial-division factors and brute-force maximum matching, including small-prime self-source guard and lower endpoint x=3; all agree with primary records.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Independent implementation uses no SPF or NetworkX.
**Dependencies:** GBC-R011-0018
**Sources:** R011-SECONDARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0020: R011 bounded localization improvement
**Introduced:** R011 | **Kind:** BOUNDED_CERTIFICATE | **Status:** FINITE_CHECKED
**Statement:** Primary audit found 248 stage/width families with at least one positive local certificate while the global R010 certificate for those same b,cl,cu parameters was nonpositive; 3,593 windows improved from baseline nonpositive to local positive.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Finite observation; the choice of successful window is not supplied by a universal proof.
**Dependencies:** GBC-R011-0018, GBC-R011-0019, GBC-R011-0008
**Sources:** R011-PRIMARY, R011-SECONDARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0021: An exact local witness-count gap remains possible even after optimal matching
**Introduced:** R011 | **Kind:** COUNTEREXAMPLE_TO_OVERSTRONG_INFERENCE | **Status:** FINITE_CHECKED
**Statement:** For E=30, b=0, cl=cu=0, L=3, window [13,15], the optimal matched lower bound is 0 while one actual prime witness lies in the window. Owner disjoint matching credits do not account for all higher-order collision multiplicities.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Checked finite regression, demonstrates incomplete matching correction.
**Dependencies:** GBC-R011-0018, GBC-R011-0007
**Sources:** R011-PRIMARY, R011-SECONDARY
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0022: No uniform window selection or all-target strict margin has been proved
**Introduced:** R011 | **Kind:** OPEN_UNIFORM_PROOF_OBLIGATION | **Status:** NOT_PROVED
**Statement:** The existence of a positive B_a for each even target remains unproved. Enumerating all windows and finding a positive one using observed primality would be circular as an all-even proof; an independently justified window/cutoff policy or averaging lower bound is required.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Derive a constructive a(E),L(E),b(E),cl(E),cu(E), matchings ℳ(E) with B_a≥1 for every sufficiently large E, or Σ_a B_a≥1 with independent bounds; certify finite base.
**Dependencies:** GBC-R011-0012, GBC-R011-0020, GBC-R011-0021
**Sources:** KR-H2, KR-H3
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0023: Next Lean gate: exact finite sum interchange, weighted matching nonoverlap and bridge to H3
**Introduced:** R011 | **Kind:** LEAN_DEVELOPER_PROOF_OBLIGATION | **Status:** HOST_REPLAY_PENDING
**Statement:** Compile the stand-alone Finset definitions and prove the local sitewise inequality and Fubini window-weight identity, then import H3 actual slidingStartCoverageMultiplicity_eq with explicit reflection. Print actual axioms and compile consumer; no main-chain installation.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Staged source is definitions-only until host compile; no sorry/axiom may be added as proof shortcut.
**Dependencies:** GBC-R011-0007, GBC-R011-0009, GBC-R011-0014
**Sources:** KR-H3, KR-H2
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R011-0024: R012 target: independent clipped-tail comparison exploiting periodic blocks and sitewise slack
**Introduced:** R011 | **Kind:** OPEN_RESEARCH_OBLIGATION | **Status:** NOT_PROVED
**Statement:** Seek a strict lower bound on Σ_a B_a or one explicitly selected B_a, from quotient bands, H3 clipped complete-block/remainder transport, previous first-owner exclusion, and verified proper self-prime/source boundary, without inserting G(E)>0 as a hypothesis.
**Scope:** E=2M≥6, residual physical odd lower-coordinate R from R009; 1≤L≤M−1 and a∈[2,M+1−L]; proper-side tail owner labels, all self-prime boundary corrections retained
**Derivation / proof obligation:** Carry full original A0–A7 obligations and V71 C13 host gate forward; test failures/counterexamples on boundary windows and resonance.
**Dependencies:** GBC-R011-0022, GBC-R011-0023
**Sources:** KR-H3, KR-H2, V71-C12-ACCEPTED
**Native Lean:** 
**Notes:** Distinguish paper derivation, finite oracle, source-inspected Lean, and actual host-compiled theorem; no universal Goldbach closure claimed.

### GBC-R012-0001: Self-prime-rescued odd physical Prefix set
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** T_z(M)={x odd:3≤x≤M and every odd prime q≤z is NOT a proper divisor of x nor of 2M−x}; q proper iff q<n and q|n.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Physical prime-self q=n must be excluded from the obstruction, preserving prime endpoints even when q divides the modulus.
**Dependencies:** GBC-R011-0002, GBC-R008-0003
**Sources:** KR-H4, R012-PRIMARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0002: Exact clipped-weight physical Prefix reserve
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Reserve_z(M,L)=Σ_{x∈T_z(M)} w_L(x), with w_L(x)=max(0,min(x,M+1−L)−max(2,x+1−L)+1). Every physical source has 1≤w_L(x)≤L.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** H3 inclusive start interval; no uniform weight L at physical boundaries.
**Dependencies:** GBC-R012-0001, GBC-R011-0002
**Sources:** KR-H3, KR-H4, R012-PRIMARY
**Native Lean:** FiveUP.slidingStartCoverageMultiplicity_eq, FiveUP.slidingCoverageReserve_eq_survivor_weight
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0003: Actual first paired-owner index on odd physical carriers
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** For a blocked x in T_z, the first actual proper prime divisor across the two endpoints is the minimum p>z dividing at least one composite endpoint; it satisfies p²≤2M−3.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Every odd composite n≤2M−3 has a proper prime divisor ≤sqrt n; finite set minimum; prefix excludes p≤z.
**Dependencies:** GBC-R012-0001, GBC-R009-0017
**Sources:** KR-H4, R012-PRIMARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0004: Two reflected odd cofactor intervals for an owner p
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** A lower owned endpoint p*t uses odd t∈[p, floor(M/p)], x=p*t. An upper owned endpoint p*t uses odd t∈[max(p,ceil(M/p)),floor((2M−3)/p)], x=2M−p*t. Empty ranges contribute zero.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Physical 3≤x≤M and p²≤endpoint, with p odd, imply t odd; mapping from each side multiplier to x is injective.
**Dependencies:** GBC-R012-0003
**Sources:** KR-H3, KR-H4, R012-PRIMARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0005: First-owner cofactor excludes every earlier odd prime
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** If p is the least proper prime divisor of either endpoint and that endpoint=p*t with t≥p, then for every odd prime q<p, q∤t.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** If q|t, then q divides p*t and q<p<p*t, contradicting p as the first proper obstruction.
**Dependencies:** GBC-R012-0003, GBC-R012-0004
**Sources:** KR-H2, KR-H3, R012-PRIMARY
**Native Lean:** FiveUP.SlidingEarlierPrimeFree
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0006: Earlier-prime-free reflected cofactor weighted cap
**Introduced:** R012 | **Kind:** UNIVERSAL_UPPER_CAP | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** For every p>z, let C_p be the sum over both side intervals in R012-0004 of w_L(x_side(t))*1_{∀q<p odd prime, q∤t}. Then actual first-owner weighted loss at p is ≤C_p.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Every actual first-owner strike is represented on one or both sides by an earlier-prime-free t. Different sides can share an x and are deliberately overcounted; hence ≤, not equality.
**Dependencies:** GBC-R012-0002, GBC-R012-0003, GBC-R012-0004, GBC-R012-0005
**Sources:** KR-H4, R012-PRIMARY, R012-SECONDARY
**Native Lean:** FiveUP.slidingStageFirstLoss_eq_owner_weight
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0007: Odd-square unfiltered candidate cap dominates cofactor cap
**Introduced:** R012 | **Kind:** UPPER_CAP_REFINEMENT | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Let Q_p be the same two-sided weighted cofactor sum without earlier-prime-free restriction. Then C_p≤Q_p, and Σ_{p>z} C_p≤Σ_{p>z}Q_p. These Q_p are NOT asserted equal to native H4 slidingCoverageSquareTailUpper.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Cofactor admissibility is a subset filter. Native H4 SquareTailUpper uses its own window multiplicity and square multiplier bounds, requiring a separate comparison.
**Dependencies:** GBC-R012-0004, GBC-R012-0006
**Sources:** KR-H4, R012-PRIMARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0008: Exact weighted first-owner reserve partition
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Reserve_z(M,L) = Σ_{p>z} FirstOwnerLoss_p(M,L) + Σ_{x prime and 2M−x prime}w_L(x).
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Each Prefix x either has no proper obstruction (both endpoints prime) or a unique least proper prime owner p>z. Distinct first-owner slices partition blocked sites; finite weighted disjoint sum.
**Dependencies:** GBC-R012-0001, GBC-R012-0002, GBC-R012-0003
**Sources:** KR-H4, KR-H3, R012-PRIMARY
**Native Lean:** FiveUP.slidingCoverageReserve_eq_tail_add_success
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0009: Independent earlier-free cofactor strict-margin certificate
**Introduced:** R012 | **Kind:** CONDITIONAL_GOLDBACH_CERTIFICATE | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Define U_cof(M,L,z)=Σ_{p>z}C_p. Then Reserve_z−U_cof ≤ Σ_{x both endpoints prime}w_L(x). If Reserve_z>U_cof, Goldbach(E) follows.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Substitute owner-tail upper bound into R012-0008; the cap uses only arithmetic divisibility and physical clips, not primality of the target endpoints.
**Dependencies:** GBC-R012-0006, GBC-R012-0008
**Sources:** KR-H4, R012-PRIMARY, R012-SECONDARY, V71-C9
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0010: Odd multiplier earlier-prime-free phase period
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Let P_p=∏_{3≤q<p, q prime}q, with empty product 1. For odd t0 and t_i=t0+2i, u(i)=1 iff gcd(t_i,P_p)=1. Then u(i+P_p)=u(i).
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** 2P_p is divisible by each earlier odd prime. Periodicity is deterministic quotient/residue arithmetic, not independence between modular phases.
**Dependencies:** GBC-R012-0005
**Sources:** KR-H3, R012-PRIMARY
**Native Lean:** FiveUP.slidingEarlierPrimePeriod_pos, FiveUP.slidingEarlierPrimeFree_add_period_iff
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0011: Exact complete-block plus clipped remainder count
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** For n=QP+R with 0≤R<P, C=Σ_{r<P}u(r), C_R=Σ_{r<R}u(r): Σ_{i<n}u(i)=Q*C+C_R. C is independent of full-block starting phase, but C_R generally is not.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Partition i=jP+r and use period; H3 complete blocks and terminal remainder must not be interchanged.
**Dependencies:** GBC-R012-0010
**Sources:** KR-H3, R012-PRIMARY
**Native Lean:** FiveUP.slidingEarlierPrimeIntervalSurvivors_card_decomposition
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0012: Exact phase-sensitive first moment of earlier-prime-free indicators
**Introduced:** R012 | **Kind:** UNIVERSAL_WEIGHTED_WAVE_SHEAR_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Put S=Σ_{r<P}r*u(r), S_R=Σ_{r<R}r*u(r). Then Σ_{i<n}i*u(i)=P*C*Q(Q−1)/2+Q*S+Q*P*C_R+S_R.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Write i=jP+r for complete blocks and i=QP+r on tail, sum j and r separately. The phase-sensitive first moment S must not be replaced by an average.
**Dependencies:** GBC-R012-0010, GBC-R012-0011
**Sources:** R012-PRIMARY, R012-SECONDARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0013: Affine clipped cofactor-weight block formula
**Introduced:** R012 | **Kind:** UNIVERSAL_WEIGHTED_WAVE_SHEAR_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** For any affine sequence w_i=a+b*i, Σ_{i<n}w_i*u(i)=a*(Q*C+C_R)+b*(P*C*Q(Q−1)/2+Q*S+Q*P*C_R+S_R).
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Linear combination of exact zero-th and first moments. Valid for negative slopes and empty ranges.
**Dependencies:** GBC-R012-0011, GBC-R012-0012
**Sources:** R012-PRIMARY, R012-SECONDARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0014: Exact piecewise-affine physical window clipping
**Introduced:** R012 | **Kind:** UNIVERSAL_MATHEMATICAL_IDENTITY | **Status:** MATHEMATICALLY_DERIVED_UNCOMPILED
**Statement:** Along odd cofactor progression t_i=t0+2i, x_i=p*t_i or 2M−p*t_i is affine in i. The H3 clipped start weight w_L(x_i) is piecewise affine in i. Partition into maximal affine segments and apply R012-0013 to each segment.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Window start count is the clipped intersection of two linear-bound intervals; min/max cause only finitely many changes in slope, never a uniform full-L multiplier.
**Dependencies:** GBC-R012-0002, GBC-R012-0004, GBC-R012-0013
**Sources:** KR-H3, R012-PRIMARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0015: No complete-period wheel expansion needed for shorter clips
**Introduced:** R012 | **Kind:** COMPUTATIONAL_COMPLEXITY_OBSERVATION | **Status:** ARITHMETICALLY_DERIVED_UNCOMPILED
**Statement:** If the cofactor clip contains n<P_p odd terms, Q=0: the exact moment identity requires evaluating only the n-term terminal remainder; it does not require enumerating every P_p residue.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Use Q=0 in the exact block identity; evaluate only the actual physical remainder interval.
**Dependencies:** GBC-R012-0011, GBC-R012-0013, GBC-R012-0014
**Sources:** KR-H3, R012-PRIMARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0016: Phase-sensitive first moment disproves naive phase-independence
**Introduced:** R012 | **Kind:** COUNTEREXAMPLE_TO_OVERGENERALIZATION | **Status:** DIRECT_EXACT_ARITHMETIC
**Statement:** For P=3, t0=1, u on r=0,1,2 equals (1,0,1), so C=2,S=2. For t0=3, u=(0,1,1), giving C=2,S=3. Complete-block population is equal but first-moment weights differ.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Direct computation of 3-period residue indicators, showing S depends on the starting phase.
**Dependencies:** GBC-R012-0012
**Sources:** R012-PRIMARY, R012-SECONDARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0017: Concrete failure of universal strict positivity at a fixed cutoff
**Introduced:** R012 | **Kind:** FINITE_COUNTEREXAMPLE_TO_POLICY | **Status:** INDEPENDENT_FINITE_VERIFIED
**Statement:** At E=500 (M=250), z=5, L=1: Reserve=34, U_cof=41, resulting R012 bound -7, although the direct prime-pair audit finds 13 Goldbach pairs. Thus no universal positive statement is justified for this fixed choice.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Compute the source-safe Prefix and filtered cofactor stage sum directly; independently verify by trial division.
**Dependencies:** GBC-R012-0009
**Sources:** R012-PRIMARY, R012-SECONDARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0018: Finite improvement beyond unfiltered odd-square cap
**Introduced:** R012 | **Kind:** BOUNDED_COMPUTATIONAL_EVIDENCE | **Status:** INDEPENDENT_FINITE_VERIFIED
**Statement:** On independently auditable finite configurations, the earlier-free cofactor cap never exceeds the unfiltered odd-square cap. Among 12,390 tested choices of target/width/cutoff, 2,861 strict R012 positives had nonpositive unfiltered cap margins.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Finite audit report only; count not used as unbounded theorem hypothesis.
**Dependencies:** GBC-R012-0007, GBC-R012-0009
**Sources:** R012-PRIMARY, R012-SECONDARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0019: Typed H3/H4 bridge remains an implementation obligation
**Introduced:** R012 | **Kind:** LEAN_DEVELOPER_PROOF_OBLIGATION | **Status:** HOST_REPLAY_PENDING
**Statement:** Connect the odd-source x=M−R_offset, own source-safe stage-2 Prefix and clip w_L to FiveUP.slidingCoverageReserve and FirstOwnerLoss with exact source domains, parity guards, target and cutoff. H3/H4 inspection does not constitute a new R012 Lean compilation.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Prove equality of predicates after reflection and exact guard alignment; run host Lean consumer and axiom audits.
**Dependencies:** GBC-R012-0002, GBC-R012-0008, GBC-R012-0014, GBC-R011-0014
**Sources:** KR-H3, KR-H4
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0020: Wave-Shear moment does not itself establish a uniform strict tail reserve
**Introduced:** R012 | **Kind:** UNRESOLVED_UNIVERSAL_MARGIN | **Status:** OPEN
**Statement:** Universal Goldbach from R012 requires an independent all-M policy (L(M),z(M)) and proof U_cof(M,L,z)<Reserve_z(M,L,z) beyond an explicit threshold, or a further corrected two-sided/matched upper envelope. No such inequality is proved; negative finite examples demand refinement.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Independent uniform estimate is a future mathematical obligation; finite examples forbid promoting a false fixed-cutoff policy.
**Dependencies:** GBC-R012-0009, GBC-R012-0016, GBC-R012-0017
**Sources:** KR-H4, R012-PRIMARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0021: Native C13 composite-credit transport is not proved by cofactor upper caps
**Introduced:** R012 | **Kind:** NATIVE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_TYPED_BRIDGE_PENDING
**Statement:** R012 bounds genuine first-owner loss by one-sided admissible cofactor candidates. It neither makes these cofactor candidates disjoint native C13 credits nor proves membership in v68CompositeSourceCredit or Raw/Q*/K/J; the typed native guards, full carrier and cubic species restrictions remain required.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** A candidate upper-count is neither a credit lower bound nor native guarded membership.
**Dependencies:** GBC-R012-0006, GBC-R008-0026
**Sources:** KR-H4, V71-C12-ACCEPTED, R012-PRIMARY
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0022: Source status: KernelReview H4 reserve identity is source-reviewed not R012 kernel-compiled
**Introduced:** R012 | **Kind:** SOURCE_PROVENANCE | **Status:** STATIC_KERNEL_SOURCE_AUDITED_NEW_BUILD_NOT_RUN
**Statement:** At S02-08H4 285/541 carried-forward sources were reviewed, including TrackA 128/145 and Windows_and_Coverage 16/33. Exact native reserve, stage and square bound declarations are reviewed; R012 produces no fresh Lean build and no V71 C13 host receipt.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Read-only KernelReview H4 handoff and latest daily C13 preparation status.
**Dependencies:** GBC-R012-0019
**Sources:** KR-H4
**Native Lean:** 
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0023: H5 existing exact four-way sliding coverage weight and weighted-success double count
**Introduced:** R012 | **Kind:** SOURCE_EXISTING_THEOREM_RECONCILIATION | **Status:** STATIC_KERNEL_SOURCE_AUDITED_NEW_BUILD_NOT_RUN
**Statement:** H5 source states physical offset R has clipped weight min(min(L,M−L),min(M−R−1,R+1)) under 2≤M, 1≤L≤M−1. It also proves window successful count summed over starts equals the coverage weights summed over zero-multiplicity offsets. R012 uses the same arithmetic after the guarded x=M−R reflection.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** This is an existing source-reviewed theorem with finite cardinality equality. The R012 native import is pending compilation.
**Dependencies:** GBC-R012-0002, GBC-R012-0019
**Sources:** KR-H5, KR-H3
**Native Lean:** FiveUP.sum_card_slidingGoldbachWindow_eq_weighted_success
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R012-0024: H6 raw reflected residue ceiling cannot replace the proper first-owner cofactor cap
**Introduced:** R012 | **Kind:** SOURCE_EXISTING_THEOREM_RECONCILIATION | **Status:** STATIC_KERNEL_SOURCE_AUDITED_NEW_BUILD_NOT_RUN
**Statement:** H6 source proves an exact reflection between raw paired-divisibility cells and clipped shifted forbidden residue sets, with the start-independent raw bound count(residues)*((L−1)/p+1). Native earlier-owner correction is separately subtracted. This raw upper cannot be substituted for R012 filtered proper first-owner loss or C13 J credits without a guarded bridge.
**Scope:** E=2M≥6; x odd in [3,M]; U=E−x; 1≤L≤M−1; z≥2; q odd prime >z with q²≤E−3; native reflection x=M−R_offset under separate proof obligation
**Derivation / proof obligation:** Preserve the H6 raw-versus-corrected decomposition and physical placement conditions; R012 owner cap controls different filtered multipliers.
**Dependencies:** GBC-R012-0006, GBC-R012-0021, GBC-R012-0023
**Sources:** KR-H6, KR-H5
**Native Lean:** FiveUP.totalSlidingRawUpperVolume_eq_branch_sum
**Notes:** No claim of host Lean acceptance or of unconditional all-even positive margin.

### GBC-R013-0001: Proper first-owner uniqueness on each endpoint
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For every odd composite n, the least proper prime factor p is unique, n=p*t, t≥p is odd, and every smaller odd prime r<p fails to divide t; conversely any such p and t imply p is the least prime factor of n.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R012-0004, GBC-R012-0005
**Sources:** KR-H4, R013-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R013-0002: R012 lower and upper first-owner cofactor sites are individually disjoint
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For fixed E and z, one-sided R012 eligible cofactor representations partition into distinct physical coordinates on each side; each x has at most one lower owner p and at most one upper owner q.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0001, GBC-R012-0006
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0003: Exact physical first-owner site sets A_L and A_U
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** A_L={x odd 3≤x≤M: x composite and lpf(x)>z}; A_U={x odd 3≤x≤M: E−x composite and lpf(E−x)>z}. R012 one-sided cofactor cap U_cof=w(A_L)+w(A_U), with w(X)=Σ_{x∈X} w_L(x).
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0002, GBC-R012-0002
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0004: Cross-side composite collision set
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** C=A_L∩A_U. A coordinate in C has both endpoints composite with least proper prime owners >z; its two labels (p,q) are unique.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0003
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0005: Cross-side intersections lie inside Prefix
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** C ⊆ T_z because both endpoints in C are composite and have no proper prime divisor ≤z.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0004, GBC-R012-0001
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0006: Prefix-exit set and disjointness from cross credit
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** F=(A_L∪A_U)\T_z. Then F∩C=∅. Each F point has precisely one eligible >z first-owner side and an opposing endpoint with some proper prime divisor ≤z.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0003, GBC-R013-0005
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0007: Endpoint-typed Prefix-exit partition
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** F=(A_L∩{x:∃q≤z prime proper q∣(E−x)}) ⊔ (A_U∩{x:∃q≤z prime proper q∣x}); the two parts are disjoint, and no prime-self x=q is marked a proper strike.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0006
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0008: Cross collision has unique ordered owner pair
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** C is a disjoint union over ordered prime owner pairs (p,q)>z of C_{p,q}={x∈C:lpf(x)=p,lpf(E−x)=q}. Equal p=q is allowed when p∣E; if p=q and p∤E the cell is empty.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0001, GBC-R013-0004
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0009: Prefix-exit credit has unique large-small owner labels
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Each F point has a unique first >z owner on its eligible side, and the opposing ≤z owner can be uniquely assigned by taking the least proper prime divisor on that side. This produces disjoint labeled exit cells.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0001, GBC-R013-0007
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0010: Full one-sided cofactor charge equals union charge plus cross credit
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For any nonnegative physical weight w, w(A_L)+w(A_U)=w(A_L∪A_U)+w(C).
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0003, GBC-R013-0004
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0011: Exact Prefix-partition of the candidate union
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** A_L∪A_U splits into disjoint (T_z∩(A_L∪A_U)) and F; its weighted union charge is the sum of their weights.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0006, GBC-R013-0010
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0012: Exact Goldbach weighted success ledger with two disjoint credits
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For E=2M≥6, weighted Goldbach successes = w(T_z)−U_cof+w(C)+w(F). This equality is a conservation law, not a proof that its right-hand side is positive.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0003, GBC-R013-0006, GBC-R013-0010, GBC-R013-0011, GBC-R012-0008
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0013: Partial finite catalog cross credit
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For owner bound K define C_K={x∈C:lpf(x)≤K and lpf(E−x)≤K}. Then C_K⊆C, C_K grows monotonically with K, and pairwise (p,q) cells inside it are disjoint.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0008
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0014: Partial finite catalog Prefix-exit credit
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** F_K={x∈F: the unique first-owner prime >z on the eligible endpoint is ≤K}. Then F_K⊆F, F_K grows with K, and C_K∩F_K=∅.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0007, GBC-R013-0009, GBC-R013-0013
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0015: R013 two-credit partial lower certificate
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** B13(E,L,z,K):=w(T_z)−U_cof+w(C_K)+w(F_K) ≤ weighted Goldbach success. All weights are nonnegative clipped H3 window counts.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0012, GBC-R013-0013, GBC-R013-0014
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0016: Certified monotonicity over owner-catalog bound
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If K1≤K2, B13(E,L,z,K1)≤B13(E,L,z,K2). In particular B13≥R012 reserve-minus-cap.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0013, GBC-R013-0014, GBC-R013-0015
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0017: Strict R013 certificate implies a prime pair
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If B13(E,L,z,K)>0 then the weighted successful-window count is positive; because weights enumerate admissible starts, some Goldbach window contains a prime pair.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Use the strict lower bound and H5 weighted-success double count; port into actual native Finset carriers in Lean.
**Dependencies:** GBC-R013-0015, GBC-R011-0012, GBC-R012-0023
**Sources:** KR-H5, R013-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R013-0018: Full first-owner catalog exactness is not independent closure
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For K≥⌊√(E−3)⌋ all eligible first-owner primes are included: C_K=C, F_K=F and B13 equals the actual successful-window weight. This does not establish B13>0 uniformly.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0012, GBC-R013-0015
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** Avoid tautological Goldbach proof by selecting K to enumerate all owner cells.

### GBC-R013-0019: Odd-lattice raw paired divisibility is periodic with lcm
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For odd primes p,q and x_i=x0+2i, simultaneous p∣x_i and q∣(E−x_i) has period lcm(p,q). If n=QP+R, exact count=Q times number of occupied phases 0≤r<P plus occupied phases r<R. No coprimality is required for the periodic identity.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0008, GBC-R012-0011
**Sources:** R013-PRIMARY, KR-H3
**Native Lean:** 
**Notes:** 

### GBC-R013-0020: Odd CRT equal-owner resonance guard
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For p=q an odd prime, simultaneous p∣x and p∣(E−x) is possible iff p∣E; then it is one odd-grid residue class modulo p. Distinct primes have a CRT-resolvable residue class modulo pq on the unrestricted odd grid.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Use p|E from subtracting endpoint congruences and invertibility of 2 mod odd p,q; verify native CRT branch hypotheses.
**Dependencies:** GBC-R013-0019, GBC-R006-0006
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0021: Weighted clipped CRT credit requires first-owner filters
**Introduced:** R013 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Raw odd-lattice CRT phase count becomes C_{p,q} or a Prefix-exit owner cell only after adding p²/q² composite thresholds, smaller-prime exclusions, reflected interval, and self-prime properness; clipped H3 weights are then summed via piecewise-affine first moments.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0019, GBC-R013-0020, GBC-R012-0012, GBC-R012-0014
**Sources:** KR-H3, KR-H5, KR-H6, R013-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R013-0022: Finite R013 first-owner credit audit result
**Introduced:** R013 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Bounded audit: 60825 R013 certificates; 24086 R012-nonpositive/R013-positive instances; 48310 partial owner catalog monotonicity checks, 4540 odd-grid periodic phase tests.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0015, GBC-R013-0016, GBC-R013-0019
**Sources:** R013-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R013-0023: Finite regression E500 recovers positive margin
**Introduced:** R013 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=500,z=5,L=1, R012 reserve=34, one-sided cap=41, B12=−7; with K=7 the independently counted Prefix-exit credit is 8 and cross credit 0, giving B13=1≤13 actual prime pairs.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0015, GBC-R012-0017
**Sources:** R013-PRIMARY, R013-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R013-0024: Independent R013 trial-factorization reproduction
**Introduced:** R013 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** 1005 independently reconstructed finite configurations agree on base margin, disjoint cross credit, Prefix-exit credit, partial bound, and direct Goldbach count; E18 resonance and E10 self-prime are regressions.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0022
**Sources:** R013-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R013-0025: Unrestricted arithmetic collision sets are not V71 C13 native credit
**Introduced:** R013 | **Kind:** NATIVE_INTERFACE_RECONCILIATION | **Status:** SOURCE_INFERRED_NATIVE_BRIDGE_NOT_COMPILED
**Statement:** R013 C can include composite endpoints with owner values outside C13 cubic frontier or TailClear guard. C13 native J is a separately guarded subset and cannot be substituted for the entire R013 C or used in a prime-source ledger without transport.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Derived by finite set identities and uniqueness of least proper prime owner; host Lean proof not compiled.
**Dependencies:** GBC-R013-0008, GBC-R012-0021
**Sources:** KR-H5, KR-H6, V71-C12-ACCEPTED
**Native Lean:** 
**Notes:** 

### GBC-R013-0026: Universal strict margin requires an independent cutoff/catalog policy
**Introduced:** R013 | **Kind:** OPEN_UNIFORM_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** Open: prove ∀ sufficiently large even E an explicit K(E),z(E),L(E) and independently bounded w(C_K)+w(F_K) exceed U_cof−reserve; finite exactness with all owners does not satisfy independence.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** No all-target strict inequality, analytic owner-collision lower bound, or all-even proof currently derived.
**Dependencies:** GBC-R013-0015, GBC-R013-0018, GBC-R013-0021, GBC-R012-0020
**Sources:** R013-PRIMARY, KR-H4
**Native Lean:** 
**Notes:** 

### GBC-R013-0027: R013 native typed bridge requires host Lean replay
**Introduced:** R013 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** Open Lean work: define physical A_L,A_U,C_K,F_K as Finsets; prove clipping and weighted identities; connect to H2/H3/H4/H5 native offset-window weights; check original C12/C13 guards and axiom list on host.
**Scope:** E=2M≥6; odd lower x∈[3,M]; 1≤L≤M−1; z≥2; K≥0; H3 weight w_L(x) is exact admissible start multiplicity.
**Derivation / proof obligation:** Fresh Lean compilation and inherited-axiom replay required; no theorem names invented as compiled.
**Dependencies:** GBC-R013-0015, GBC-R013-0019, GBC-R013-0021, GBC-R013-0025, GBC-R012-0019
**Sources:** KR-H3, KR-H4, KR-H5, KR-H6
**Native Lean:** 
**Notes:** 

### GBC-R014-0001: Canonical physical odd-index coordinate
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Each odd lower endpoint x∈[3,M] has unique n∈[0,⌊(M−3)/2⌋] with x=3+2n; upper endpoint y=E−3−2n.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R013-0019, GBC-R012-0001
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0002: H5 clipped weight is minimum of three affine branches
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For n on odd physical domain and C=min(L,M−L), H5 coverage weight w_L(3+2n)=min(C, 2n+2, M−2−2n).
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0001, GBC-R011-0005
**Sources:** KR-H5, R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0003: Explicit left, central and right affine region boundaries
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Put left=min(⌊(C−2)/2⌋,⌊(M−4)/4⌋), right=max(⌊(M−4)/4⌋+1,⌈(M−2−C)/2⌉). Then w=2n+2 for n≤left, w=C for left<n<right, w=M−2−2n for n≥right. Integer boundaries may be negative.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0002
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** Thresholds are mathematical integers; do not emulate negative division with Nat subtraction.

### GBC-R014-0004: Exact arithmetic progression count and first moment
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For P>0 and lo≤hi, integers n≡a (mod P) in [lo,hi] have k0=ceil((lo−a)/P), k1=floor((hi−a)/P), N=max(0,k1−k0+1), Σn=N*a+P*N*(k0+k1)/2 if N>0.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0001
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** Empty intervals contribute zero; signed integer quotient semantics needed.

### GBC-R014-0005: Exact clipped weighted progression from three moments
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Partition an arithmetic progression [lo,hi]∩(a+Pℤ) into the three H5 regions. If each region has cardinal N_j and first moment S_j, total weight is 2S_left+2N_left+C*N_mid+(M−2)N_right−2S_right.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0003, GBC-R014-0004
**Sources:** KR-H5, R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0006: Two odd-prime endpoint congruences in the n index
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For odd primes p,q, p|3+2n gives n≡−3·2⁻¹ (mod p); q|E−3−2n gives n≡(E−3)·2⁻¹ (mod q). All inverses exist because p,q are odd.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0001, GBC-R013-0019
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0007: Distinct-prime owner pair CRT class
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If p≠q are odd primes, the two endpoint congruences determine exactly one n class modulo pq by CRT; the representative phase may depend on E and both primes.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0006, GBC-R013-0020
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0008: Equal-prime resonance class and obstruction
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If p=q, simultaneous divisibility requires p|E. In that case there is exactly one n class modulo p, and otherwise no raw pair cell; never replace lcm(p,q) by pq in the equal-owner case.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0006, GBC-R013-0020
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0009: Proper composite square-frontier clipping
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** To be proper first owners, p on lower and q on upper require p²≤3+2n and q²≤E−3−2n. Thus n ranges from ceil((max(3,p²)−3)/2) through floor((min(M,E−q²)−3)/2); empty ranges have zero weight.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0006, GBC-R013-0001
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0010: Exact raw physical CRT owner-pair weight
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Combining the unique CRT phase (mod pq or p) with square-frontier n interval and exact weighted progression gives raw weighted candidate mass without testing whether endpoints are prime.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0005, GBC-R014-0007, GBC-R014-0008, GBC-R014-0009
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0011: Exact small-wheel periodic refinement
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Select an arbitrary finite set W0 of earlier odd prime divisors to screen exactly on each side. Those not dividing the raw CRT period P induce a progression of at most product(W0) phase classes; the resulting complete period H=P·product_{r∈W0,r∤P}r preserves original phase.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0010, GBC-R013-0021
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** A wheel prime dividing P is screened as a constant residue condition; no product inflation or independence assumption.

### GBC-R014-0012: Exact wheel survivor weight is a lower raw mass
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Each small-wheel phase n≡a_h(mod H) is retained exactly when every screened earlier r<p fails to divide x and every screened earlier s<q fails to divide y. Summed wheel weighted mass ≤ raw CRT mass; each retained first-owner cell is among these phases.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0011, GBC-R014-0005
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0013: Tail earlier-prime residue count on one wheel phase
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For a wheel phase n=a_h+Ht, an unscreened earlier prime r not dividing H excludes exactly one t class mod r on its endpoint, from 2H invertibility; if r|H its divisibility is constant. Weight each clipped intersection with the exact progression-moment formula.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0011, GBC-R014-0006, GBC-R014-0005
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0014: Correct two-sided earlier-prime union upper charge
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** On the wheel-filtered set, sum all remaining earlier-prime violation weights separately for the lower and upper endpoints. This sum is ≥ weight of their union, irrespective of non-independent residue phases or repeated hits.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0012, GBC-R014-0013, GBC-R013-0021
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0015: Nonnegative guarded CRT credit floor
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For ordered owner pair (p,q), let W_{p,q} be wheel mass and T_{p,q} the sum of remaining earlier-prime violation weights. Define D_{p,q}=max(0,W_{p,q}−T_{p,q}). Then 0≤D_{p,q}≤exact weighted first-owner pair cell.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Use sitewise inequality of finite nonnegative weighted counting and unique owner pair injection.
**Dependencies:** GBC-R014-0012, GBC-R014-0014, GBC-R013-0008
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0016: Increasing the screened small-prime wheel does not weaken the floor
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If W0⊆W1 are exact earlier-prime screening sets, their weighted union-bound floors obey D(W0)≤D(W1): a newly exactly removed violation decreases residual mass by its union and removes at least that charge from the union-bound budget.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0015
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** No independence of prime phases assumed; this monotonicity applies to nested screened forbidden-label sets.

### GBC-R014-0017: Disjoint partial cross-credit CRT lower bound
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Sum D_{p,q} over all ordered primes z<p≤K and z<q≤K. First-owner uniqueness makes these pair cells disjoint, so C_CRT(E,L,z,K)≤w(C_K). Equal-owner resonance is included with p|E.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0015, GBC-R013-0008, GBC-R013-0013
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0018: Disjoint partial Prefix-exit CRT lower bound
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Sum D_{p,q} over ordered owner pairs where exactly one of p,q lies in (z,K] and the opposite first owner is ≤z. These distinct first-owner cells belong to F_K and are disjoint, giving F_CRT(E,L,z,K)≤w(F_K).
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0015, GBC-R013-0009, GBC-R013-0014
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0019: R014 quantitative CRT-floor certificate
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** B14(E,L,z,K)=weightedPrefixReserve−R012_one_sided_owner_cap+C_CRT+F_CRT ≤ B13(E,L,z,K) ≤ successful sliding-window weight. This is universal and requires no Goldbach witness oracle.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0017, GBC-R014-0018, GBC-R013-0015
**Sources:** R014-PRIMARY, KR-H4, KR-H5
**Native Lean:** 
**Notes:** 

### GBC-R014-0020: Positive CRT floor certificate yields Goldbach at target
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If B14(E,L,z,K)>0, some admissible window has positive successful weight, hence there exists an odd prime pair summing to E (with E=4 covered separately in R001).
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0019, GBC-R013-0017
**Sources:** R014-PRIMARY, KR-H5
**Native Lean:** 
**Notes:** 

### GBC-R014-0021: CRT positive certificate is monotone in finite catalogue K
**Introduced:** R014 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If K1≤K2, the pair-cell lists form nested disjoint catalogs and nonnegative D_{p,q} give B14(E,L,z,K1)≤B14(E,L,z,K2), keeping z,L fixed.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0017, GBC-R014-0018, GBC-R014-0019
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0022: Finite independently audited R014 credit range
**Introduced:** R014 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Bounded test: 6,391 certificates on 308 even targets; 122,342 ordered owner pair cells; 2,462 R012-nonpositive-to-R014-positive cases; weighted moments 18,720 checked.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0019, GBC-R014-0020
**Sources:** R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0023: R014 independent direct congruence and factorization reproduction
**Introduced:** R014 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Independent trial-division oracle checks 22,736 weighted ordered owner pairs and 628 complete finite catalogues; equal-owner resonances 445 tested.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0015, GBC-R014-0022
**Sources:** R014-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0024: Finite CRT regression E500 credit recovery
**Introduced:** R014 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** For E=500,z=5,K=7,L=1, R012 margin −7, CRT cross floor 0 and CRT Prefix-exit floor 8; hence B14=+1, independently certified; direct Goldbach count 13 is used only in verification.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0019, GBC-R014-0023
**Sources:** R014-PRIMARY, R014-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0025: Failure of tested fixed catalog E2000
**Introduced:** R014 | **Kind:** FINITE_COUNTEREXAMPLE_TO_POLICY | **Status:** BOUNDED_TEST_ONLY
**Statement:** For E=2000,z=5,K=17,L=1, B14=−6 (while exact partial B13=−4 and direct Goldbach count is 37). Thus this tested fixed cutoff choice does not prove positivity, and uniform strictness is not inferred.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0019, GBC-R014-0022
**Sources:** R014-PRIMARY, R014-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0026: All-even independent owner-credit margin remains unproved
**Introduced:** R014 | **Kind:** OPEN_UNIFORM_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: exhibit explicit functions z(E),K(E),L(E), a threshold E0, and independent analytic inequalities giving B14(E,L(E),z(E),K(E))>0 for all even E≥E0, plus complete certified finite base. Exact full-catalog representation alone is not such a theorem.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Derive a target-uniform strict bound with phase-sensitive clipped CRT wheel/remainder and controlled tail interaction; cannot assume an unknown witness exists.
**Dependencies:** GBC-R014-0019, GBC-R014-0025, GBC-R013-0026
**Sources:** R014-PRIMARY, KR-H6
**Native Lean:** 
**Notes:** 

### GBC-R014-0027: Native Lean host-adapter and typed CRT interface remain uncompiled
**Introduced:** R014 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** OPEN: formalize odd-lattice reflection, integer quotient first moments, CRT resonance, exact screen and later-prime violation upper bound, partial first-owner cell injections into H3-H6 windows; compile and #print axioms on host, leaving C13 guards separate.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Host compilation and consumer audit required; no installed theorem status asserted.
**Dependencies:** GBC-R014-0003, GBC-R014-0015, GBC-R014-0019, GBC-R013-0027
**Sources:** KR-H3, KR-H4, KR-H5, KR-H6, KR-H7, R014-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R014-0028: H7 exact shifted signed-window success transport
**Introduced:** R014 | **Kind:** NATIVE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_NATIVE_CONSUMER_REPLAY_PENDING
**Statement:** H7 LPFSlidingWindow.lean proves the exact signed obstruction count plus successes equals physical candidate cardinality and a strict sliding budget is equivalent to a nonempty Goldbach window. R014 weighted CRT credits apply only after a typed lower-endpoint window reflection; these are source-reviewed prior native results, not newly compiled R014 proofs.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0019, GBC-R014-0020, GBC-R013-0027
**Sources:** KR-H7, KR-H5
**Native Lean:** 
**Notes:** 

### GBC-R014-0029: H7 radius-window family must not be equated with lower-endpoint windows
**Introduced:** R014 | **Kind:** NATIVE_INTERFACE_GUARD | **Status:** SOURCE_REVIEWED_NATIVE_BRIDGE_OPEN
**Statement:** H7 LPFSlidingTailBound.lean uses a radius-offset slidingWindow L=Icc 0 L, distinct from LPFSlidingWindow.lean physical lower-endpoint candidate windows. No unproved identification of their cardinalities, stage losses, or CRT phases is permitted.
**Scope:** E=2M≥6, 1≤L≤M−1, odd physical x=3+2n ∈[3,M]; proper odd prime owners with square thresholds.
**Derivation / proof obligation:** Elementary congruence, finite weight summation and set inclusion; native Lean compilation remains required.
**Dependencies:** GBC-R014-0028, GBC-R011-0005
**Sources:** KR-H7
**Native Lean:** 
**Notes:** 

### GBC-R015-0001: Remaining earlier-prime events on CRT wheel seed
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For a fixed owner pair (p,q), raw CRT seed n≡a(mod H) and square-clipped interval, attach event (lower,r):r|x for each odd r<p not already screened, and event (upper,r):r|E−x for each odd r<q not screened. The true first-owner cell is obtained by removing the union of these events.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R014-0015, GBC-R014-0017
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0002: Single, pair, and triple event weighted moments
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each seed s, put W_s for its exact H5 clipped physical mass; S_j(s)=Σ over j-element subsets of residual labeled events of the weighted mass of their intersection, j=1,2,3. Multiple labels on the same physical prime modulus remain distinct unless CRT compatibility is imposed.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0001, GBC-R014-0008
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0003: Sitewise odd Bonferroni upper for union
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For any finite family of sets/events on a nonnegative-weighted carrier, weighted_union ≤ S1−S2+S3 and weighted_union≤S1; these hold even with repeated or incompatible labels. Proof sitewise: for m≥1, m−C(m,2)+C(m,3)=1+C(m−1,3)≥1; for m=0 both sides 0.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0002
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** The alternating signs require the triple term. Pair-only S1−S2 need not bound a union from above.

### GBC-R015-0004: Pair-only subtraction is not a valid upper union bound
**Introduced:** R015 | **Kind:** UNIVERSAL_COUNTEREXAMPLE_TO_FALSE_BOUND | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** A site incident to three owner events gives S1=3,S2=3 and union mass=1. Therefore S1−S2=0<1; a certificate using an unrestricted pair correction without its triple charge can overstate survivors. The correct odd truncation S1−S2+S3=1 here.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0003
**Sources:** R015-PRIMARY, R015-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0005: Disjoint event-label matching union upper
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Given a matching of distinct event labels (no label reused), union_weight ≤ S1−Σ_{(i,j) matched} weight(A_i∩A_j). At each site with m≥1 incident labels and k matched pairs wholly incident there, k≤⌊m/2⌋, so m−k≥1.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0002, GBC-R015-0003
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0006: Two independently valid upper envelopes may be minimized
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Define U_s=min(S1, S1−S2+S3, S1−matchedIntersectionSum). Each term upper-bounds the seed union and is nonnegative, so U_s is a valid nonnegative upper bound. No assumption of statistical independence between events is required.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0003, GBC-R015-0005
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0007: Clipped CRT intersection with distinct moduli
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For events (side,r), on fixed phase n=a+Hk, a nontrivial event r∤H restricts k to one residue modulo r. Any compatible set of such events reduces by CRT to one k residue modulo the product of distinct prime moduli; incompatible same-prime constraints give empty intersection.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0001, GBC-R014-0006, GBC-R014-0012
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0008: Equal-prime opposite-endpoint event compatibility
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For an odd prime r, constraints r|x and r|(E−x) are simultaneously possible iff r|E. Nonresonant opposite-side constraints on the same modulus are disjoint, and resonant constraints merge into one k congruence. Same-owner raw p=q also requires p|E.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0007, GBC-R014-0007
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0009: Constant earlier-prime violation on phase forces zero survivors
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If a remaining earlier-prime r divides phase step H and the associated endpoint residue is 0, every point in the CRT seed lies in that violation event, hence that seed has zero first-owner survivors. It is valid to assign zero lower credit and preserve its total singles charge in the R014 comparison.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0001, GBC-R015-0007
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0010: Weighted intersections computable without primorial wheel
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Use CRT event intersection n≡a′ mod H′ and the R014 three-piece affine clipped weight, then compute S1,S2,S3 and matching intersections exactly by arithmetic progression count and first moment. Complete primorial-wheel construction and known Goldbach witnesses are unnecessary.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0007, GBC-R015-0008, GBC-R014-0008
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0011: R014 CRT floor recovered by global single-union charge
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each typed owner pair, R014 floor D14=max(0,Σseed W_s − Σseed S1(s)) (after a fixed small exact wheel). This global positive-part operation differs from summing seedwise positive parts; R015 audit verifies the distinction and reproduces the R014 value.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0002, GBC-R014-0015
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0012: R015 phase-resolved matched Bonferroni owner credit floor
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each owner pair define D15=Σseeds max(0,W_s−U_s) with U_s from the minimized single/Bonferroni/matching upper. Then 0≤D14≤D15≤weighted genuine proper-first-owner (p,q) cell. Proof: each seed surviving mass ≥max(0,W_s−U_s), and sum of positive parts ≥ positive part of total.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0006, GBC-R015-0010, GBC-R015-0011
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0013: Owner pair credit disjointness under R015
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Ordered proper first-owner labels for the two endpoints are unique. Consequently D15 credits for different pairs are pairwise disjoint lower-credit populations and their nonnegative floors may be summed across the R013 cross-side and Prefix-exit catalogs.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0012, GBC-R013-0007, GBC-R014-0017
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0014: R015 certified Goldbach lower inequality
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let C15=sum D15 for cross pairs and F15=sum D15 for Prefix-exit pairs. Then B15=PrefixReserve−R012OneSidedCofactorUpper+C15+F15 satisfies B14≤B15≤R013ExactPartialMargin≤weightedGoldbachSuccess. If B15>0, a Goldbach prime pair exists at E.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0012, GBC-R015-0013, GBC-R014-0019, GBC-R014-0020
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0015: Catalog-extension monotonicity at fixed physical cutoff
**Introduced:** R015 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If K1≤K2 at fixed E,L,z, owner-pair catalogs are nested. All D15≥0, so C15(K1)+F15(K1)≤C15(K2)+F15(K2) and B15(K1)≤B15(K2). This does not prove any particular finite K has a strictly positive margin.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0013, GBC-R015-0014
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0016: Finite arithmetic R015 primary evidence
**Introduced:** R015 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Bounded audit passes 5,384 certificate configurations over 259 even targets, 182,072 ordered-owner cells, and 12,800 independent actual-owner checks. The new floors improve 57 configurations but make 0 previously nonpositive configurations positive; 402 configurations remain nonpositive.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0014, GBC-R015-0015
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0017: Independent residue-oracle validation and resonances
**Introduced:** R015 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** An independently implemented direct-scan oracle verifies 12,739 pair floors, 96 complete catalogs and 327 equal-prime resonances, including local clipped weights and triple-event corrections.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0012, GBC-R015-0016
**Sources:** R015-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0018: E2000 fixed cutoff remains below positivity
**Introduced:** R015 | **Kind:** FINITE_COUNTEREXAMPLE_TO_POLICY | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=2000,z=5,K=17,L=1, B14=−6, B15=−4, and exact partial R013 margin=−4 while direct Goldbach count is 37. The stronger owner-cell correction still fails to certify a pair under this cutoff policy.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0016, GBC-R014-0025
**Sources:** R015-PRIMARY, R015-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0019: E2000 expanded owner catalog passes finite certificate
**Introduced:** R015 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=2000,z=5,K=23,L=1, audited B14=+16 and B15=+19, with exact partial margin +19. This illustrates catalogue dependence and is not a uniform owner cutoff result.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0015, GBC-R015-0016
**Sources:** R015-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R015-0020: Global analytic policy remains open despite finite improvements
**Introduced:** R015 | **Kind:** OPEN_UNIFORM_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: find explicit efficiently controlled z(E),K(E),L(E), threshold E0 and target-uniform analytic bounds proving B15>0 for all even E≥E0, without selecting a known prime pair or evaluating the complete first-owner outcome. Finite deficits, including E2000,K17, rule out claiming positivity for that fixed policy.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** A separate positive arithmetic inequality and finite base verification, not the exact global success-identity, must be proved.
**Dependencies:** GBC-R015-0014, GBC-R015-0018, GBC-R014-0026
**Sources:** R015-PRIMARY, KR-H8
**Native Lean:** 
**Notes:** 

### GBC-R015-0021: R015 CRT triple and matching Lean staging remains uncompiled
**Introduced:** R015 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** OPEN: compile Mathlib finite-event Bonferroni, matching-bound, compatible-CRT intersection and positive-part ledger; prove typed injection to native H3–H8 physical source under exact hypotheses and audit #print axioms; do not install unverified source.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0003, GBC-R015-0005, GBC-R015-0008, GBC-R015-0012, GBC-R015-0014, GBC-R014-0027
**Sources:** R015-PRIMARY, KR-H8
**Native Lean:** 
**Notes:** 

### GBC-R015-0022: H8 multiplicity native bridge available for reuse
**Introduced:** R015 | **Kind:** NATIVE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_NATIVE_CONSUMER_REPLAY_PENDING
**Statement:** H8 LPFWindowMultiplicityBridge.lean source proves finite obstructing-generator set and multiplicity coincidence in the native Goldbach offset coordinate for valid offsets; native WindowBudget and WindowOwnerPartition retain window and empty-window premises. R015 owner-cell credit is not automatically the native owner-pair prior-overlap cell.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0013, GBC-R015-0021, GBC-R014-0028
**Sources:** KR-H8
**Native Lean:** 
**Notes:** 

### GBC-R015-0023: H8 Track A source review completion is not all-even proof
**Introduced:** R015 | **Kind:** SOURCE_CUSTODY_STATUS | **Status:** SOURCE_REVIEW_ONLY
**Statement:** S02-08H8 completes static review of TrackA 145/145 and Windows_and_Coverage 33/33, cumulative 302/541 project source paths. Conditional strict window/obstruction budgets and source integrity do not imply kernel replay, host acceptance or universal Goldbach closure.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0020, GBC-R015-0022
**Sources:** KR-H8
**Native Lean:** 
**Notes:** 

### GBC-R015-0024: Incomplete higher-order owner-tail cancellation remains an analytic research task
**Introduced:** R015 | **Kind:** OPEN_RESEARCH | **Status:** OPEN_UNPROVED
**Statement:** OPEN: to exceed the currently tiny corrected credit gains at moderate target sizes, investigate phase-canonical dense overlap bounds, choose bounded matchings or controlled higher odd inclusion-exclusion orders, and prove explicit uniform remainders without assuming independent residue phases.
**Scope:** Even E=2M≥6; 1≤L≤M−1; z<K and finite proper odd-prime owner pair catalogue; H3/H5 clipped lower-coordinate weights.
**Derivation / proof obligation:** Finite-site combinatorics, CRT intersection and disjoint first-owner injection; host Lean formalization not yet performed.
**Dependencies:** GBC-R015-0010, GBC-R015-0018, GBC-R015-0020
**Sources:** R015-PRIMARY, KR-H8
**Native Lean:** 
**Notes:** 

### GBC-R016-0001: R016 phasewise first through fifth labeled intersection moments
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each R015 screened CRT seed, S_j (j=1,...,5) is the weighted sum of intersections indexed by j distinct labeled earlier-prime events, retaining separate lower/upper labels and equal-prime resonance guards. The weight is the native H5 clipped covering multiplicity.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R015-0001, GBC-R015-0002, GBC-R014-0008
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0002: Exact sitewise third-order excess identity
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For a site incident to m earlier-prime event labels, m−binom(m,2)+binom(m,3) = 0 when m=0 and 1+binom(m−1,3) when m≥1. Therefore U3−actual union weight = Σ_sites with m≥1 w(site)*binom(m−1,3), an exact nonnegative surplus.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0001, GBC-R015-0003
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0003: Exact sitewise fifth-order excess identity
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For m incident labels, Σ_{j=1}^5(−1)^{j+1} binom(m,j) equals 0 if m=0 and 1+binom(m−1,5) if m≥1. Hence U5=S1−S2+S3−S4+S5 is a valid weighted union upper bound with exactly computable sitewise excess.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0001, GBC-R016-0002
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0004: Fifth order need not dominate third order
**Introduced:** R016 | **Kind:** COUNTEREXAMPLE_TO_MONOTONE_ORDER_IMPROVEMENT | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** At event multiplicity m=10, the third-order excess is binom(9,3)=84 whereas fifth-order excess is binom(9,5)=126. Thus substituting U5 for U3 globally can worsen a certificate. The safe improvement is to minimize independently valid upper bounds.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0002, GBC-R016-0003
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0005: Disjoint groups of four event labels
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Take a family of four-element subsets of the remaining event labels that are pairwise disjoint as label sets. At any physical site incident to m events, the number of four-label groups all incident there is at most floor(m/4). The matching may vary by CRT phase, never by known Goldbach witnesses.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0001, GBC-R015-0005
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0006: Four-event matching is bounded by the third-order excess
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each integer m≥4, floor(m/4) ≤ binom(m−1,3); for m<4 both sides are 0. Summing with nonnegative physical weights, Q4 (weighted sum of fully present disjoint four-label groups) ≤ U3−true union. Thus U3−Q4 remains a valid union upper bound.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0002, GBC-R016-0005
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0007: R016 minimized valid union upper
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Define U16=min(U15,U5,U3−Q4), where U15 is R015’s min(S1,U3,S1−paired-matching credit). Every term is at least the true violation union weight and nonnegative; hence 0≤union≤U16≤U15. No independence assumptions appear.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0003, GBC-R016-0004, GBC-R016-0006, GBC-R015-0006
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0008: Higher-order CRT phase floor
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each owner pair, D16(p,q)=Σ_eligible_seed max(0,W_seed−U16(seed)), using square-guarded clipped H5 weights. Because U16≤U15 and U16 bounds actual violations, D15(p,q)≤D16(p,q)≤weighted true first-owner pair count.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0007, GBC-R015-0012, GBC-R014-0008
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0009: R016 owner catalog credit sum preserved by uniqueness
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Different ordered proper first-owner pairs label disjoint genuine endpoint-class cells. Consequently the R016 cross-side and Prefix-exit CRT floors may be summed with no new between-pair inclusion-exclusion, exactly as in R013–R015.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0008, GBC-R015-0013
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0010: R016 physical Goldbach certificate inequality
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let B16=PrefixReserve−R012OneSidedCofactorUpper+Σcross D16+Σexit D16. Then B15≤B16≤R013 exact partial certificate≤weightedGoldbachSuccess. A positive B16 for a specified target certifies Goldbach at that target.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0009, GBC-R015-0014, GBC-R013-0015
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0011: Small-wheel and resonance restrictions remain physical
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Eligible seed a mod H uses actual lower x=3+2n and upper E−x, exact 3/5 screening, p²/q² guards, earlier-prime inequalities and compatible same-prime event constraints. A simultaneous opposite-side violation r|x and r|(E−x) requires r|E. No generic one-hit singleton rule is imposed on composite physical carriers.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0001, GBC-R015-0008, GBC-R014-0007
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0012: R016 credit catalog monotone in K at fixed z
**Introduced:** R016 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For fixed E,L,z,wheel, enlarging the owner catalogue K only adds disjoint ordered first-owner cells with individually nonnegative D16 floors. Thus B16(K) is nondecreasing in K. This is not uniform positivity for any fixed or growing K.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0009, GBC-R016-0010, GBC-R015-0015
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0013: Explicit screened raw owner-cell high-multiplicity seed
**Introduced:** R016 | **Kind:** EXPLICIT_ARITHMETIC_CONSTRUCTION | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For E0=646680, x0=323323=19*7*11*13*17 and y0=323357=23*14059. x0≤E0/2, x0≥19², y0≥23², 19|x0, 23|y0; neither endpoint is divisible by 3 or 5, but x0 is divisible by four unscreened earlier primes 7,11,13,17. This is a RAW owner candidate, not a genuine first-owner or Goldbach witness.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0011, GBC-R016-0002
**Sources:** R016-ANALYTIC, R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0014: Infinite primorial-period family of screened multiple hits
**Introduced:** R016 | **Kind:** UNIVERSAL_EXPLICIT_INFINITE_FAMILY | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let P=3*5*7*11*13*17*19*23=111546435, E_n=646680+2nP, x_t=323323+2tP for n≥0 and 0≤t≤floor(n/2). Then x_t are distinct odd coordinates in [3,E_n/2], square admissible for raw p=19,q=23, preserve 3/5 screening, and have at least four unscreened earlier-prime violations on the lower endpoint.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0013
**Sources:** R016-ANALYTIC
**Native Lean:** 
**Notes:** 

### GBC-R016-0015: Third-order Bonferroni residual grows without bound on fixed raw cell
**Introduced:** R016 | **Kind:** UNIVERSAL_ASYMPTOTIC_OBSTRUCTION | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For the family E_n and raw (19,23) owner pair, the third-order overcharge U3−true violation union on the full 3/5-screened raw cell, with L=1, is at least floor(n/2)+1, by counting the distinct x_t and the exact sitewise excess binom(m−1,3)≥1 at each. Hence fixed third-order truncation cannot be called asymptotically exact in absolute error for this family.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0014, GBC-R016-0002
**Sources:** R016-ANALYTIC
**Native Lean:** 
**Notes:** This is an obstruction to a particular union-estimator exactness claim, NOT to Goldbach or to all growing-cutoff proof strategies.

### GBC-R016-0016: Fifth-order and four-group floors at E646680
**Introduced:** R016 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=646680, p=19,q=23, L=1, wheel=(3,5), direct computation yields D15=89 and D16=93, where the full true first-owner pair count is 93. With L=64668 the corresponding floors are 4797884 and 4797956, both checked by brute physical odd-coordinate enumeration.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0008, GBC-R016-0013
**Sources:** R016-PRIMARY, R016-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R016-0017: Primary R016 finite catalogue certificate verification
**Introduced:** R016 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Primary audit checked 3,093 finite configurations on 208 even targets and 121,929 ordered owner cells, with 960 separate actual-owner audits and 930 infinite-family finite progression tests; no floor exceeded its independently computed witness count.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0010, GBC-R016-0012
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0018: Independent direct-coordinate verification
**Introduced:** R016 | **Kind:** INDEPENDENT_FINITE_VALIDATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Independent enumeration reconstructed 4,938 owner-cell/window checks without CRT inversion and reproduced all compared D15/D16 floors, including E646680 examples and the exact third-order multiplicity excess at directly observed high-overlap coordinates.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0016, GBC-R016-0017
**Sources:** R016-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R016-0019: R016 bounded improvement and failed strict policy
**Introduced:** R016 | **Kind:** FINITE_COUNTEREXAMPLE_TO_CUTOFF_POLICY | **Status:** BOUNDED_TEST_ONLY
**Statement:** In the tested policies R016 strictly improved 3 certificates, with 6 improved owner-cell floors, 0 nonpositive→positive flips and 63 remaining nonpositive configurations. At E646680,z=5,K=23,L=1 B15=−20443 and B16=−20437, while independently checked actual witnesses total 7964.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0017, GBC-R016-0018
**Sources:** R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0020: Native H5/H8 source-level typed integration contract
**Introduced:** R016 | **Kind:** NATIVE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_BRIDGE_PENDING
**Statement:** H5 LPFSlidingCoverageWeights provides exact clipped slidingStartCoverageMultiplicity and H8 LPFWindowMultiplicityBridge provides obstruction-multiplicity equivalence in the true Goldbach offset space. R016’s raw CRT pair p,q must be injected via square guards, prior-prime exclusions and x=M−R before using these native declarations. Merely importing them is not that proof.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0008, GBC-R016-0011, GBC-R015-0022
**Sources:** KR-H8
**Native Lean:** 
**Notes:** 

### GBC-R016-0021: Native host compilation of R016 remains unverified
**Introduced:** R016 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** R016 Lean module imports native H5/H8 names and defines signed upper and native weight interfaces, but the host Lean/lake compiler is unavailable here; no new R016 sitewise/cross-carrier claims are counted as kernel accepted. Check native import path, compile in isolated build, inspect #print axioms, and obtain a host receipt.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0020, GBC-R016-0007
**Sources:** KR-H8, R016-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R016-0022: Unproved positive all-even cutoff remains independent
**Introduced:** R016 | **Kind:** OPEN_UNIFORM_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: supply non-circular explicit z(E), K(E), L(E) and threshold E0 plus uniformly valid analytic estimates proving B16(E)>0 for all even E≥E0; audit the bounded range E<E0 separately. The exact third-order truncation obstruction forces error control, but alone does not rule out other cutoff choices.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0010, GBC-R016-0015, GBC-R016-0019
**Sources:** R016-PRIMARY, R016-ANALYTIC
**Native Lean:** 
**Notes:** 

### GBC-R016-0023: Fixed-order truncation limitations require a quantified remainder
**Introduced:** R016 | **Kind:** ANALYTIC_RESEARCH_LIMITATION | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** At each site third-order error is binom(m−1,3), fifth-order error binom(m−1,5), so a finite odd truncation at fixed level needs a separate bound on high-multiplicity sites; the residue-wheel example makes a vanishing ABSOLUTE third-order-error assumption false. A uniform margin may still be possible if controlled signed error is smaller than the independent survivor reserve.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0002, GBC-R016-0003, GBC-R016-0015, GBC-R016-0022
**Sources:** R016-ANALYTIC
**Native Lean:** 
**Notes:** 

### GBC-R016-0024: R017 independent uniform prime-source roughness and phase-tail research
**Introduced:** R016 | **Kind:** OPEN_RESEARCH | **Status:** OPEN_UNPROVED
**Statement:** NEXT: prove or falsify quantitative bounds on actual first-owner/survivor residual populations after growing z(E), K(E), L(E). Prioritize truly independent positive margins and host Lean acceptance of R016 generic fifth-order and four-event proofs; avoid another formal restatement of witness positivity.
**Scope:** Even E=2M≥6; 1≤L≤M−1; prime cutoffs z<K and finite proper ordered owner catalog, 3/5 small-screened phase, exact H5 clipped weights.
**Derivation / proof obligation:** Finite weighted event counting, CRT phase representation, and native H5/H8 typed bridge require host replay.
**Dependencies:** GBC-R016-0021, GBC-R016-0022, GBC-R016-0023
**Sources:** R016-PRIMARY, KR-H8
**Native Lean:** 
**Notes:** 

### GBC-R017-0001: Raw ordered first-owner square/physical guard
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** The raw CRT cell x odd, 3≤x≤M, p²≤x, q²≤E−x, p|x and q|(E−x) is only a necessary carrier for a genuine (p,q) first-owner coordinate. Every earlier-prime event is a proper-divisor failure; one must eliminate all of them on both sides.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R016-0011, GBC-R014-0007
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0002: Distinct earlier-prime product divides the quotient
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For a raw coordinate, any distinct lower earlier primes r_1,...,r_k<p dividing x obey p∏r_i | x, because p and all r_i are distinct primes; hence p∏r_i≤x≤M. Similarly q∏s_j | (E−x) and q∏s_j≤E−x.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0001
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0003: Physical packing minimum side mass
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If k_l distinct unscreened earlier primes divide x and k_u divide E−x, then x≥max(p²,p∏_{i≤k_l}r_i) and E−x≥max(M,q²,q∏_{j≤k_u}s_j). Here r_i and s_j are in increasing order among unscreened eligible primes; their products minimize the k-fold divisors. Thus these minima must sum to ≤E, and the lower minimum must be ≤M.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0002
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0004: Universal computable product multiplicity ceiling
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Define cap(E,p,q,z_wheel) as maximum k_l+k_u over splits satisfying the product/physical inequalities in R017-0003; cap=−1 if no raw square-guard coordinate is possible. Then at every physically screened raw coordinate the number of labeled unscreened earlier-prime violation events is ≤cap. The bound uses E,p,q and prime products, not endpoint primality tests or known Goldbach witnesses.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0003
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0005: Product bound remains valid with two labels for a resonant prime
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** When an earlier prime r divides both x and E−x it necessarily divides E. The product ceiling counts r separately on the lower and upper sides when both event labels exist, even though the underlying r is shared. Therefore no erroneous unique-prime compression is assumed in the product argument.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0004, GBC-R016-0011
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0006: Exact cross-side resonance equivalence
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For 0≤x≤E and r>0, r|E implies (r|x ↔ r|(E−x)); conversely if both r|x and r|(E−x), then r|E. Therefore lower and upper earlier-prime events for the same r are identical whenever r|E.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0001, GBC-R016-0011
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0007: Resonant duplicate-event compression preserves the violation union
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If r<p and r<q and r|E, replace the two labeled events {r|x} and {r|(E−x)} by a single labeled event; the union of invalid raw coordinates is unchanged, and each coordinate has no larger compressed event multiplicity. This is a set identity, not a probabilistic independence assumption.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0006
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0008: Nonresonant opposite-side identical-prime events disjoint
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For an odd prime r with r∤E, r cannot divide both x and E−x, so its opposite-side earlier-prime events are disjoint, including raw CRT phases. Their intersection CRT progression is empty.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0006
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0009: Exact seventh-order sitewise binomial surplus
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For m compressed earlier-prime labels at a physical site, Σ_{j=1}^7(−1)^{j+1}C(m,j)=0 for m=0 and 1+C(m−1,7) for m≥1. Consequently U7=S1−S2+S3−S4+S5−S6+S7 is always an upper bound on the true weighted violation union; excess vanishes for m≤7.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0007, GBC-R016-0003
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0010: Seventh-order does not always beat fifth-order
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** At m=12, the fifth-order excess C(11,5)=462, while seventh-order excess C(11,7)=330; but at m=15 the fifth-order excess C(14,5)=2002 is smaller than seventh-order C(14,7)=3432. Therefore R017 takes the minimum of already valid upper bounds rather than assuming monotonicity in odd order.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0009, GBC-R016-0004
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0011: Compressed phase moments retain genuine CRT conditions
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Every screened CRT seed uses exact physical lower x=3+2n and upper E−x, 3/5 residue screening, p²/q² and x≤M guards, and actual compatible earlier-prime congruences. Intersections of compressed event subsets are counted by the merged congruence progression with H5 clipped positive weights.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0007, GBC-R017-0008, GBC-R014-0008
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0012: R017 minimized union upper and monotone owner floor
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let U16 be the source-valid R016 upper on uncompressed labels and U17compressed=min(S1c,U3c,U5c,U7c,S1c−D2c,U3c−Q4c) on compressed labels. Both bound the same rejected set; their minimum remains valid. Thus D17(p,q)=max(D16(p,q),∑seed max(0,W−U17compressed)) is an independently certified owner-pair floor with D16≤D17≤true owner pair weighted cardinality.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0009, GBC-R017-0010, GBC-R017-0011, GBC-R016-0008
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0013: Certified exact owner-cell criterion from product support
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Whenever cap(E,p,q,z_wheel)≤7 and the owner cell is physically admissible, every screened site has at most 7 compressed events. U7c is then the exact union weight and R017’s phasewise credit equals the true weighted (p,q) first-owner cell. This can certify exact owner-cell counts without directly factoring a Goldbach pair; it is not a uniformly positive whole-carrier claim.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0004, GBC-R017-0007, GBC-R017-0009, GBC-R017-0012
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0014: R017 catalogue sum and Goldbach lower certificate
**Introduced:** R017 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For a finite selected pair catalogue, genuine ordered owner-pair cells remain disjoint and individually receive nonnegative D17 floor. Replacing R016 floors with D17 in the R013 Prefix-reserve–cofactor-upper+cross/exit-credit expression gives B16≤B17≤R013 exact partial bound≤weighted Goldbach successful coverage.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0012, GBC-R016-0010
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0015: R017 certified strict implication is conditional on arithmetic margin
**Introduced:** R017 | **Kind:** CONDITIONAL_GOLDBACH_CERTIFICATE | **Status:** DERIVED_CONDITIONAL_NOT_UNIFORM
**Statement:** For E≥6, a proved B17(E,z,K,L)>0 implies a nonempty Goldbach window and a prime pair, using H5 positive clipped coverage and the native success carrier. The universal statement ∀even E B17>0 is not established by this implication.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0014, GBC-R016-0022
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0016: Concrete 661584 raw cell support-compression example
**Introduced:** R017 | **Kind:** EXPLICIT_ARITHMETIC_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=661584, x=323323=19·7·11·13·17 and y=338261=23·7·11·191 satisfy 19|x,23|y and both square guards, x≤E/2, 3/5 screening. Four earlier-prime labels hit x and two hit y; 7 and 11 divide E, so the common-side pairs compress. The product ceiling for (19,23) is 7.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0004, GBC-R017-0006, GBC-R017-0007
**Sources:** R017-PRIMARY, R017-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R017-0017: R017 exact 661584 ordered owner credit
**Introduced:** R017 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** For E=661584, p=19,q=23,L=1,wheel=(3,5), R016 gives D16=84 and R017 gives D17=85; the independent full least-prime-factor trial division confirms 85 true (19,23) first-owner coordinates. The owner cell is exact under cap=7, while the complete B17(661584,5,23,1) remains negative.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0013, GBC-R017-0016
**Sources:** R017-PRIMARY, R017-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R017-0018: R017 primary policy audit
**Introduced:** R017 | **Kind:** BOUNDED_ARITHMETIC_AUDIT | **Status:** BOUNDED_TEST_ONLY
**Statement:** The independent-checkable R017 primary audit evaluated 907 (E,z,K,L) configurations on 156 even targets, 32481 raw ordered owner cells, 9097 directly checked product bounds and 520 owner-cell factorization checks. All floors respected the independently computed exact partial and weighted survivor totals.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0014, GBC-R017-0017
**Sources:** R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0019: Independent R017 trial-division arithmetic verification
**Introduced:** R017 | **Kind:** INDEPENDENT_FINITE_VALIDATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** A distinct trial-factorization implementation compared 520 raw owner-cell floors, checked 9100 product restrictions and 34368 opposite-side resonance conditions; 83 sampled cells reached exact owner mass when their product cap was ≤7. No CRT inversion was used by this oracle.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0013, GBC-R017-0018
**Sources:** R017-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R017-0020: R017 bounded policy progress and strict-margin counterexamples
**Introduced:** R017 | **Kind:** FINITE_COUNTEREXAMPLE_TO_POLICY_CLOSURE | **Status:** BOUNDED_TEST_ONLY
**Statement:** Among 907 tested policy configurations exactly 1 improved over R016 and 0 changed nonpositive→positive; 9 remained nonpositive. For E=661584,z=5,K=23,L=1, B16=−23109, B17=−23108 and the independent weighted Goldbach count is 7648. For E=2000,z=5,K=17,L=1, B17=−4 despite 37 witnesses.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0018, GBC-R017-0019
**Sources:** R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R017-0021: TrackB S02-09A paired-safe primorial CRT ray source interface
**Introduced:** R017 | **Kind:** NATIVE_SOURCE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_NOT_HOST_RECOMPILED
**Statement:** The S02-09A source review identifies paired-safe CRT residue existence avoiding both 0 and E mod p in the small-prime base; phase-lift and ray placement require distinct interval/capacity conditions. Its existence theorem does not assert an all-target Goldbach witness. These are read-only reviewed source declarations, not freshly compiled here.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0007, GBC-R016-0020
**Sources:** KR-B09A
**Native Lean:** 
**Notes:** 

### GBC-R017-0022: TrackB S02-09B actual base/tail physical-carrier interface
**Introduced:** R017 | **Kind:** NATIVE_SOURCE_INTERFACE_RECONCILIATION | **Status:** SOURCE_REVIEWED_BRIDGE_PENDING
**Statement:** The S02-09B source review records exact base/tail stage splitting, genuine first-tail-owner loss restricted to base survivors and a final arithmetic-survivor equality. R017 raw CRT pair cells are NOT automatically these native first-tail-owner sets: earlier-prime exclusion, parity, endpoint correction and cutoff guards must be transported explicitly.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0001, GBC-R017-0021
**Sources:** KR-B09B
**Native Lean:** 
**Notes:** 

### GBC-R017-0023: R017 isolated Lean formalization and host acceptance
**Introduced:** R017 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** R017 stages generic seventh-order upper arithmetic, resonant duplicate-event predicate and exact H5 clipped weight with read-only Track B native interface notes. No lean/lake compiler is installed in the current runtime; no R017 theorem is declared compiled, and no new source-edit or deployment approval is inferred.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0012, GBC-R017-0013, GBC-R017-0021, GBC-R017-0022
**Sources:** R017-PRIMARY, KR-B09B
**Native Lean:** 
**Notes:** 

### GBC-R017-0024: R018 independent uniform roughness and quantitative margin objective
**Introduced:** R017 | **Kind:** OPEN_UNIVERSAL_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: obtain a proved bound on high first-owner multiplicity and/or a uniform prime-source-survivor floor for explicitly chosen z(E),K(E),L(E); establish all-even strict B17(E)>0 beyond an explicit E0, and independently validate the finite base. Product packing and resonant duplicate compression alone provide no such positivity.
**Scope:** Even E=2M≥6, 1≤L≤M−1, raw owner p,q odd primes with p²≤x≤M, q²≤E−x, screened wheel 3/5, proper first-owner exclusions.
**Derivation / proof obligation:** Verify arithmetic proof in Lean and type transport to H5/H8 and Track B actual physical carrier; all-even positive margin not claimed.
**Dependencies:** GBC-R017-0015, GBC-R017-0020, GBC-R017-0023
**Sources:** R017-PRODUCT, R017-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0001: Paired-safe physical wheel carrier
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** For even E=2M>=6 and z>=2, A_z(E)={odd x in [3,M]: for every prime p<=z, p∤x and p∤(E−x)}. This conservative, physically clipped paired-safe carrier is defined from small-prime residues only; it intentionally excludes endpoints equal to a prime <=z.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R017-0021, GBC-R017-0022
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0002: Conservative wheel base-survivor inclusion
**Introduced:** R018 | **Kind:** UNIVERSAL_ARITHMETIC_WITH_NATIVE_MAP_PENDING | **Status:** DERIVED_UNCOMPILED
**Statement:** Every x∈A_z(E) is unblocked by all proper base-prime divisibility tests p<=z on either endpoint. The reverse inclusion can fail for x=p<=z or y=p<=z, because such prime endpoints are self-exceptions. A_z is not identified with the entire native antiShieldBaseOffsets set without a proved typed offset bridge.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0001
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0003: Primorial wheel period and paired forbidden classes
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** Put W_z=∏_{prime p<=z}p. On the residue r (mod W_z), A_z avoidance is r≠0 and r≠E (mod p) for each p|W_z; the parity p=2 has exactly one allowed residue because E is even. Complete blocks of length W_z repeat exactly.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0001, GBC-R017-0021
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0004: Exact paired-safe CRT residue product
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** The count Φ_z(E) of allowed residues modulo W_z is ∏_{prime p<=z} (1 if p=2, else p−1 if p|E, else p−2). All factors are positive. This follows from distinct local forbidden residues and finite coprime CRT; in particular Φ_z(E)>=1.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0003
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0005: Exact clipped wheel survivor cardinal
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** For each allowed r in [0,W_z), let C_[3,M](W_z,r)=floor((M−r)/W_z)−floor((2−r)/W_z) with zero if the interval is empty. Then |A_z(E)| is the sum over allowed r; no phase-zero or density approximation is made.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0003, GBC-R018-0004
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0006: Complete-block lower and upper wheel counts
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** With N=M−2 and C=Φ_z(E), the exact wheel count obeys C*(N/W_z−1) ≤ |A_z(E)| ≤ C*(N/W_z+1) in real arithmetic. The sharper exact formula is R018-0005; the coarse form is sufficient for the fixed-cutoff no-go proof.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0005
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0007: Composite endpoint has a least prime square divisor
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** If n>=3 is composite then its least prime divisor q=Nat.minFac(n) satisfies q^2<=n and q|n. If n is also free of all prime divisors <=z then q>z. For n=x or E−x from A_z(E), q^2<=E−3.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0001, GBC-R017-0002
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0008: Finite square-eligible tail-prime horizon
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** The owner-label tail horizon is Q={prime q:z<q<=floor(sqrt(E−3))}. Every composite lower or upper endpoint of a paired-safe wheel coordinate is hit by at least one q in this finite set satisfying its proper square guard.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0007
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0009: Square-guarded paired tail strike set
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** Define S_q(E,z)={x∈A_z(E):(q|x AND q^2<=x) OR (q|(E−x) AND q^2<=E−x)} for q∈Q. Its definition requires only divisibility and physical size comparisons, not least-factor evaluation on candidate endpoints.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0008
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0010: Square ray is a subset of raw tail ray
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** For each q, S_q⊆T_q where T_q={x∈A_z(E):q|x or q|(E−x)}. Thus the square test discards raw hits that cannot be a least prime factor of the endpoint, without missing any composite endpoint obstruction.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0009
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0011: Same-prime resonance merges physical square branches
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** If q|E then q|x iff q|(E−x). Since x<=E−x on the physical lower carrier, the lower square condition q^2<=x implies upper square condition q^2<=E−x. Thus S_q is one congruence class x≡0 (mod q), clipped by x<=E−q^2 and 3<=x<=M.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0009, GBC-R017-0006
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0012: Nonresonant square branches disjoint
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** If q∤E, the congruences x≡0 (mod q) and x≡E (mod q) are disjoint. The lower branch is clipped to x>=q^2, while the upper branch is clipped to x<=E−q^2; both also lie in [3,M].
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0009, GBC-R017-0008
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0013: Single-q clipped CRT ray count
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** For any allowed wheel residue r and square-event branch x≡t (mod q), gcd(W_z,q)=1, so x=r+W_z(k0+qj) where k0≡(t−r)W_z^{-1} (mod q). The exact branch count is a difference of floors on its clipped physical interval. Summing over r and the disjoint branch classes gives |S_q| exactly.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0003, GBC-R018-0011, GBC-R018-0012
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0014: Distinct owner-pair clipped CRT intersection
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** For q≠r tail primes, solve their branch congruences on a wheel residue by coprime CRT modulo W_z*q*r, restrict to the intersection of the two square-clipped branch intervals, and sum floor counts. The resulting cardinal equals |S_q∩S_r| exactly, even when one owner is resonant.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0013
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0015: All surviving paired-safe points are Goldbach witnesses
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** If x∈A_z(E) avoids every S_q for q in the finite tail horizon, then neither endpoint can be composite: a hypothetical composite has a least prime q>z satisfying its square guard and would place x in S_q. Hence both x and E−x are prime.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0007, GBC-R018-0008, GBC-R018-0009
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0016: All-target wheel-square union lower certificate
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** The signed count |A_z(E)|−Σ_{q∈Q}|S_q| is ≤ the number of Goldbach lower-coordinate witnesses, because the owner-ray union contains every composite endpoint of the conservative wheel carrier.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0015
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0017: Disjoint q-label matching collision credit
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** For any matching of DISTINCT q labels in Q, the sum Σ_(q,r)matched |S_q∩S_r| can be credited exactly once per owner label; hence B18=|A_z|−Σ|S_q|+Σ_matched|S_q∩S_r| is still ≤ the total Goldbach witness count. Credit overlap across different matched pairs is harmless because their owner labels are disjoint.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0014, GBC-R018-0016, GBC-R010-0001
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0018: Matched square certificate dominates matched raw-wheel certificate
**Introduced:** R018 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_UNCOMPILED
**Statement:** For the same paired-safe wheel A_z(E), tail prime set Q and owner-label matching, S_q⊆T_q for all q. A matching partitions the charged union upper bound into pair-union cardinalities and unmatched singleton cardinalities. Shrinking T_q to S_q cannot increase any such union, so B_rawWheel<=B18<=Goldbach cardinality.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0010, GBC-R018-0017
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0019: Explicit noncircular strict-positive finite consumer
**Introduced:** R018 | **Kind:** UNIVERSAL_CONDITIONAL_GOLDBACH_CERTIFICATE | **Status:** DERIVED_UNCOMPILED
**Statement:** If B18(E,z,matching)>=1 then E has a Goldbach prime pair. B18 is calculated from allowed wheel residues and clipped CRT owner rays, not from a witness lookup; the strict bound is checked separately for each input target or proved from an independent analytic estimate.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0017
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0020: R018 physical fixed-cutoff real upper envelope
**Introduced:** R018 | **Kind:** UNIVERSAL_ANALYTIC_UPPER_BOUND | **Status:** ELEMENTARY_DERIVATION_RATIONAL_FINITE_AUDIT_PASS_NOT_LEAN_COMPILED
**Statement:** Let N=M−2, Q0=floor(sqrt(E−3)), W=W_z, C=Φ_z(E), H=Σ_{z<prime q<=sqrt M}1/q. For any disjoint matched tail q labels: B18(E,z,matching) <= C * [(N/W)*(1−H+4/z)+1+3*Q0]. Count upper q-branch full for q²<=M, count pair intersections by ≤4C(N/(Wqr)+1), use Σ_matched1/(qr)<=1/z and #pairs<=Q0/2.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0006, GBC-R018-0011, GBC-R018-0013, GBC-R018-0014, GBC-R018-0017
**Sources:** R018-FIXED-CUTOFF-NOGO, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0021: No-go theorem for every fixed base cutoff with pair matching
**Introduced:** R018 | **Kind:** UNIVERSAL_METHOD_OBSTRUCTION | **Status:** MATHEMATICAL_ARGUMENT_CLASSICAL_PRIME_RECIPROCALS_NOT_LEAN_COMPILED
**Statement:** For any fixed prime-wheel cutoff z>=2 and ANY disjoint matching policy on q labels, B18(E,z,matching)<0 for all sufficiently large even E. In R018-0020, W is fixed, Q0/N tends to zero, and H_z(sqrt M) diverges by the classical divergence of the reciprocal-prime series. This limits the particular square-ray union bound plus disjoint pair credits; it is NOT a Goldbach counterexample and does not limit growing z(E) or higher-order cancellation.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Formalize the fixed-cutoff analytic limit, especially reciprocal-prime divergence and clipped CRT count inequalities, in Lean.
**Dependencies:** GBC-R018-0020
**Sources:** R018-FIXED-CUTOFF-NOGO
**Native Lean:** 
**Notes:** 

### GBC-R018-0022: Growing-cutoff versus primorial phase-error tradeoff
**Introduced:** R018 | **Kind:** OPEN_QUANTITATIVE_CUTOFF_POLICY | **Status:** OPEN_RESEARCH
**Statement:** To evade R018-0021, a closure policy must not rely exclusively on any fixed z paired-wheel and owner-label pair matching. A growing cutoff z(E) increases W_z roughly primorial-fast, potentially making clipped remainder counts dominate; controlling this tradeoff is an OPEN quantitative theorem, not a proven impossibility for adaptive sieves.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Prove an independent adaptive cutoff and clipped remainder estimate yielding a positive lower bound, or give an explicit obstruction.
**Dependencies:** GBC-R018-0021
**Sources:** R018-WHEEL-PROOF, R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0023: Concrete E10000 square-tail improvement
**Introduced:** R018 | **Kind:** FINITE_VERIFIED_CERTIFICATE | **Status:** TWO_INDEPENDENT_ARITHMETIC_AUDITS_PASS
**Statement:** At E=10000,z=11, the paired wheel has 390 positions; raw tail matching gives −9, square guard + matching gives +64, while independent trial primality finds 127 Goldbach lower witnesses. This is an arithmetic certificate for one target, not an all-even proof.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0018, GBC-R018-0019
**Sources:** R018-PRIMARY, R018-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R018-0024: R018 primary grid and square-guard quantitative gains
**Introduced:** R018 | **Kind:** FINITE_REPRODUCIBLE_AUDIT | **Status:** PASS_BOUND_NOT_UNIVERSAL
**Statement:** The primary audit checked 310 even targets, 1240 cutoff policies, 4170 tail ray counts and 1810 paired intersections. 919 policies improved over raw-wheel matching; 121 changed from nonpositive to positive; all signed lower bounds were <= trial-division Goldbach witness counts. Fixed-cutoff envelope was verified with exact rational arithmetic in all 1240 configurations.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0018, GBC-R018-0020
**Sources:** R018-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018-0025: R018 independent direct-coordinate validation
**Introduced:** R018 | **Kind:** INDEPENDENT_FINITE_VALIDATION | **Status:** PASS_BOUND_NOT_UNIVERSAL
**Statement:** An independent oracle checked 836 (E,z) cases over 209 even targets by directly enumerating physical odd coordinates, trial-dividing, and constructing individual and pair-intersection tail strike sets without using CRT inversion. Its owner-ray charges, matched credits, and certificate margins agreed exactly with R018 primary arithmetic.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0024
**Sources:** R018-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R018-0026: S02-09C native capacity and first-tail-owner bridge interface
**Introduced:** R018 | **Kind:** NATIVE_SOURCE_RECONCILIATION | **Status:** SOURCE_REVIEWED_BRIDGE_PENDING
**Statement:** S02-09C sources provide a conditional injective-slot capacity gate and distinct tagged owner/exponent and bracket/raw-first-moment bounds for genuine native tail losses. R018 wheel A_z is a conservative base subset; square-tail S_q is a raw NECESSARY cover of composite endpoints, not an equality with native first-owner slices. Native offset, prime-generator cutoff and endpoint correction maps are formalization obligations.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0002, GBC-R018-0017, GBC-R017-0022
**Sources:** KR-B09C, KR-B09B
**Native Lean:** 
**Notes:** 

### GBC-R018-0027: R019 host proof and independent adaptive margin objective
**Introduced:** R018 | **Kind:** OPEN_LEAN_AND_UNIVERSAL_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: compile the generic wheel/square-tail CRT lemmas and typed Track B 09B/09C bridge with no new project axioms. Prove a quantitatively positive strict lower margin for a growing z(E) or higher-order overlap policy beyond an explicit E0, then independently verify E<E0. Fixed-z eventual nonpositivity of THIS bound is not evidence against Goldbach.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0019, GBC-R018-0021, GBC-R018-0022, GBC-R018-0026
**Sources:** R018-WHEEL-PROOF, KR-B09C
**Native Lean:** 
**Notes:** 

### GBC-R018-0028: S02-09D1 native canonical paired-safe ray transport interface
**Introduced:** R018 | **Kind:** NATIVE_SOURCE_RECONCILIATION | **Status:** SOURCE_REVIEWED_NATIVE_EQUIVALENCE_PENDING
**Statement:** S02-09D1 source proves a physically placed canonical CRT ray point with 3<=x<=M and N>=2 injects into the native AntiShield base via offset M−x. R018 pairedWheel has many permissible residues rather than only the singled-out canonical CRT residue, so this native theorem is a transport model, NOT yet a complete set equality for R018 A_z.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0001, GBC-R018-0002, GBC-R018-0026
**Sources:** KR-B09D1
**Native Lean:** 
**Notes:** 

### GBC-R018-0029: S02-09D1 canonical-ray countercase strict slot condition
**Introduced:** R018 | **Kind:** NATIVE_CONDITIONAL_COUNTERCASE_INTERFACE | **Status:** SOURCE_REVIEWED_STRICT_COMPARISON_OPEN
**Statement:** The source-defined antiShieldCountercaseImpossible and canonical-ray slot injection require the separate STRICT tail-capacity-versus-ray-population bound. The countercase owner/cofactor classification and injective selection are proved under all-blocked/physical premises, not a standalone strict uniform margin. R018 leaves that numeric comparison OPEN and does not import conditional conclusions unguarded.
**Scope:** Even E=2M>=6, odd 3<=x<=M, base cutoff z>=2, q prime with z<q and q^2<=E-3, strict physical endpoint clipping.
**Derivation / proof obligation:** Host-compile in Lean and type against native 09B/09C base and proper first-owner carriers before declaring native acceptance.
**Dependencies:** GBC-R018-0021, GBC-R018-0027, GBC-R018-0028
**Sources:** KR-B09D1
**Native Lean:** 
**Notes:** 

### GBC-R018A-0001: R018A strict two-sided physical base carrier
**Introduced:** R018A | **Kind:** PHYSICAL_CARRIER_DEFINITION | **Status:** DERIVED_ELEMENTARY
**Statement:** Define B_z(E)={x odd:3≤x≤M, every prime r≤z divides neither x nor E−x}. This is a strict base-sieved subcarrier, not the R017 prime-self-rescued Prefix T_z; x≤z small-prime sources are intentionally omitted.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R017-0022
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0002: Strict base exclusion of small-prime self and carrier inclusion
**Introduced:** R018A | **Kind:** UNIVERSAL_CARRIER_INCLUSION | **Status:** DERIVED_ELEMENTARY
**Statement:** Every x∈B_z has x>z and E−x>z; x and E−x have no prime divisor ≤z. Every strict-base Goldbach pair is a genuine Goldbach witness, but the converse fails for prime-self endpoint ≤z.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0001
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0003: Local two-sided wheel residue class count
**Introduced:** R018A | **Kind:** EXACT_CRT_WHEEL_COUNT | **Status:** DERIVED_ELEMENTARY
**Statement:** Let P_z=∏_{prime r≤z}r. For even E, admissible x mod r avoid {0,E mod r}; their number is r−1 if r|E and r−2 otherwise (r=2 gives 1). By CRT the number of allowed residues modulo P_z is A_z(E)=∏_{prime r≤z}(r−1−1_{r∤E}).
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0001
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0004: Full-block plus physical terminal remainder exact base count
**Introduced:** R018A | **Kind:** EXACT_PERIODIC_COUNT_AND_LOWER_BOUND | **Status:** DERIVED_ELEMENTARY
**Statement:** The number of strict-base coordinates x∈[3,M] equals A_z(E)⌊(M−2)/P_z⌋ plus a start-phase-dependent terminal remainder count between 0 and A_z(E). Consequently |B_z|≥A_z(E)⌊(M−2)/P_z⌋, with no assertion that the remainder is phase independent.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0003
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0005: Odd-lattice progression indexing of base coordinates
**Introduced:** R018A | **Kind:** EXACT_WEIGHTED_PROGRESSIONS | **Status:** DERIVED_ELEMENTARY
**Statement:** For each allowed odd residue a mod P_z, the physical x=3+2n coordinates have n≡(a−3)/2 mod (P_z/2). Summing the exact H5 clipped weight over those arithmetic progressions gives weighted base mass W(B_z), without a primality test on endpoints.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0003, GBC-R018A-0004, GBC-R017-0014
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0006: First proper owner characterization by a rough cofactor
**Introduced:** R018A | **Kind:** UNIVERSAL_FIRST_FACTOR_EQUIVALENCE | **Status:** DERIVED_ELEMENTARY
**Statement:** For odd prime p>z, x=pt is composite with least prime owner p iff t≥p, t odd, and every prime r<p fails to divide t. The upper endpoint y=E−x has the symmetric characterization y=pt; this is an exact least-factor equivalence, not a raw-owner upper envelope.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0002, GBC-R017-0007
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0007: Lower first-owner cofactor interval
**Introduced:** R018A | **Kind:** PHYSICAL_COF_INTERVAL | **Status:** DERIVED_ELEMENTARY
**Statement:** Within strict B_z and lower first owner p>z, write x=pt with odd t∈[p,⌊M/p⌋]. Proper earlier-prime conditions are r∤t for r<p; the strict-base opposite-end condition adds r∤(E−pt) for r≤z.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0001, GBC-R018A-0006
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0008: Upper first-owner cofactor interval
**Introduced:** R018A | **Kind:** PHYSICAL_COF_INTERVAL | **Status:** DERIVED_ELEMENTARY
**Statement:** Within strict B_z and upper first owner q>z, write E−x=qt with odd t∈[max(q,⌈M/q⌉),⌊(E−3)/q⌋]. Proper earlier-prime conditions are r∤t for r<q; strict-base opposite-end adds r∤(E−qt) for r≤z.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0001, GBC-R018A-0006
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0009: Exact first-owner allowed cofactor residue classes
**Introduced:** R018A | **Kind:** EXACT_COF_WHEEL_RESIDUE | **Status:** DERIVED_ELEMENTARY
**Statement:** For either side owner p>z, the allowed t mod each r<p forbid 0; for r≤z also forbid E·p^{-1} mod r, with coincident exclusions when r|E. At r=2 this enforces odd t. CRT yields exact allowed classes modulo W_{p-1}=∏_{r<p}r, no endpoint-primality oracle.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0007, GBC-R018A-0008, GBC-R018A-0003
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0010: First-owner periodic cofactor mass with clipped weights
**Introduced:** R018A | **Kind:** EXACT_FIRST_OWNER_WEIGHTED_COUNT | **Status:** DERIVED_ELEMENTARY
**Statement:** For each allowed cofactor residue t mod W_{p−1}, x=pt or E−pt maps bijectively to one odd-lattice progression n mod pW_{p−1}/2. Intersect with the physical lower or upper cofactor interval and sum affine H5 clipped weights; this equals the genuine strict-base weighted first-owner population.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0005, GBC-R018A-0009
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0011: Native strict base one-side owner partition
**Introduced:** R018A | **Kind:** EXACT_DISJOINT_FIRST_OWNER_PARTITIONS | **Status:** DERIVED_ELEMENTARY
**Statement:** Let L_p={x∈B_z: x composite and lpf(x)=p>z}, U_q={x∈B_z: E−x composite and lpf(E−x)=q>z}. Lower L_p are mutually disjoint; upper U_q are mutually disjoint, and their sums can be computed exactly using the cofactor formulas.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0006, GBC-R018A-0010
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0012: Strict-base signed two-sided owner conservation
**Introduced:** R018A | **Kind:** EXACT_SIGNED_WEIGHTED_IDENTITY | **Status:** DERIVED_ELEMENTARY
**Statement:** With nonnegative physical weight w_L and G_z={x∈B_z: Prime(x) and Prime(E−x)}, W(G_z)=W(B_z)−Σ_pW(L_p)−Σ_qW(U_q)+Σ_{p,q}W(L_p∩U_q). All sums run over eligible proper first owner primes.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0002, GBC-R018A-0011, GBC-R008-0001
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0013: First-owner pair overlap cells lie inside strict base
**Introduced:** R018A | **Kind:** TYPED_ARITHMETIC_CARRIER_INCLUSION | **Status:** DERIVED_ELEMENTARY
**Statement:** For p,q>z, R017 genuine first-owner pair cells impose no earlier prime divisor on either endpoint, including all r≤z. Their physical intersection L_p∩U_q therefore lies in B_z. Distinct (p,q) first-owner pair cells are disjoint.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0001, GBC-R018A-0006, GBC-R017-0013
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0014: Certified partial cross-owner credit bounded by true overlap
**Introduced:** R018A | **Kind:** UNIVERSAL_PARTIAL_CREDIT_LOWER_BOUND | **Status:** DERIVED_ELEMENTARY
**Statement:** For finite catalogue z<p,q≤K, each R017 seventh-order floor D17(E,L,p,q)≤W(L_p∩U_q). Summing the disjoint cells gives C17(z,K)≤Σ_{p,q}W(L_p∩U_q). The raw CRT upper-cell population itself is not added as credit.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0011, GBC-R018A-0013, GBC-R017-0014
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0015: R018A strict-base independent quantitative witness lower bound
**Introduced:** R018A | **Kind:** UNIVERSAL_GOLDBACH_LOWER_BOUND | **Status:** DERIVED_CONDITIONAL_TO_NATIVE_BRIDGE
**Statement:** Define B18=W(B_z)−Σ_pW(L_p)−Σ_qW(U_q)+Σ_{z<p,q≤K}D17(E,L,p,q). Then B18≤W(G_z)≤weighted Goldbach success. Each one-side sum is exact modular cofactor arithmetic and each cross credit is a rigorously certified lower bound.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0010, GBC-R018A-0012, GBC-R018A-0014
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0016: R018A strict positivity implies Goldbach at the target
**Introduced:** R018A | **Kind:** CONDITIONAL_GOLDBACH_CERTIFICATE | **Status:** DERIVED_CONDITIONAL_NOT_UNIFORM
**Statement:** For any even E≥6, z≥2,K≥z, 1≤L≤M−1, a independently verified B18(E,z,K,L)>0 forces G_z nonempty and hence a prime pair p+(E−p)=E. No uniform assertion B18>0 is supplied.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0015
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0017: Finite E2000 new strict-base quantitative certificate
**Introduced:** R018A | **Kind:** INDEPENDENT_FINITE_CERTIFICATE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=2000,z=5,K=17,L=1, strict base mass=133; lower first-owner loss=53; upper loss=66; R017 partial cross-owner credit=11. Thus B18=25>0. Independent factorization finds 36 strict-base Goldbach witnesses; prior R017 self-prime Prefix policy had B17=−4 at z=5,K=17,L=1.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0015, GBC-R017-0020
**Sources:** R018A-PRIMARY, R018A-INDEPENDENT
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0018: Prime-self exclusion E6 regression
**Introduced:** R018A | **Kind:** CARRIER_REGRESSION_COUNTEREXAMPLE | **Status:** DERIVED_EXPLICIT_EXAMPLE
**Statement:** At E=6,z=5 the strict base B_z is empty and B18=0 although 6=3+3. This is correct lower-subcarrier behavior; prime-self rescue remains necessary for universal small-target coverage or the native V72 diagonal branch.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0001, GBC-R018A-0002
**Sources:** R018A-INDEPENDENT, R018A-MATH
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0019: R018A bounded primary audit
**Introduced:** R018A | **Kind:** BOUNDED_POLICY_AUDIT | **Status:** BOUNDED_TEST_ONLY
**Statement:** Primary arithmetic audit passed 2142 configurations over 411 even targets; 1644 base-period count checks, 6956 cofactor CRT-vs-direct weight checks, 9640 independent congruence checks; 2038 positive and 104 nonpositive policy margins.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0015, GBC-R018A-0017
**Sources:** R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0020: R018A direct trial-division independent oracle
**Introduced:** R018A | **Kind:** INDEPENDENT_ARITHMETIC_AUDIT | **Status:** BOUNDED_TEST_ONLY
**Statement:** Independent trial-division implementation passed 270 configurations across 90 even targets and 198 CRT residue-product checks; 14011 strict physical coordinates separately checked, zero false positive certificates.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0019
**Sources:** R018A-INDEPENDENT
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0021: R018A modular residue resource tradeoff
**Introduced:** R018A | **Kind:** COMPUTATIONAL_COMPLEXITY_SCOPE | **Status:** DERIVED_ELEMENTARY
**Statement:** Exact first-owner CRT wheels W_{p−1} can grow superpolynomially in p; the validator uses exact cofactor interval congruence checks when full residue-wheel expansion exceeds its deterministic resource gate. The existence of an exact formula is not an efficient uniform bound.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0009, GBC-R018A-0019
**Sources:** R018A-MATH, R018A-PRIMARY
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0022: Track B native strict-base embedding and endpoint guards
**Introduced:** R018A | **Kind:** NATIVE_SOURCE_BRIDGE_OBLIGATION | **Status:** SOURCE_REVIEWED_BRIDGE_PENDING
**Statement:** Read-only Track B S02-09B and retrospective NL06C preserve antiShieldBaseOffsets, rawSafeBase and endpoint corrections as distinct populations. R018 strict B_z is a separately defined small-prime-free subcarrier; proving its exact membership injection into the native same-cutoff frame (including prime-self, parity, boundary) is an uncompiled Lean obligation.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0001, GBC-R018A-0015, GBC-R017-0022
**Sources:** KR-B09B, NL04A-TRACKB, NL06C-TRACKBC
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0023: V72 BC10 accepted staged host receipt reconciled
**Introduced:** R018A | **Kind:** NATIVE_HOST_STATUS_RECONCILIATION | **Status:** HOST_ACCEPTED_BC10_NOT_R018
**Statement:** The 2026-10-22 host checkpoint accepts BC10 in isolated staging with 2003 core,114 research,339 consumer reports and Lake 9921 jobs, only the usual accepted Lean axioms. The BC10 integration package is a separate prepared operation, not a proven installed receipt. R018 own adapter is not compiled.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0022
**Sources:** V72-BC10-ACCEPTED, V72-BC10-CALC
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0024: BC10 remaining-midpoint calculation-provider contract
**Introduced:** R018A | **Kind:** OPEN_SAME_FRAME_CALCULATION_BRIDGE | **Status:** OPEN_PROOF_ARGUMENT
**Statement:** BC10.full_original_family requires ∀M in v72P09A04RemainingMidpoints, arithmeticPrefixMass M f.modulus (BC07B.period M f) f.strikeBound + 1 ≤ primeCandidates(M).card + remainingGuard M f.modulus (BC07B.period M f) f.strikeBound. R018A B18>0 at finite targets is not this native same-frame inequality; a separate transport/provider proof is required.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0016, GBC-R018A-0023
**Sources:** V72-BC10-CALC
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0025: Exact Species integration reserved for forthcoming user documents
**Introduced:** R018A | **Kind:** FUTURE_SOURCE_INTAKE_BOUNDARY | **Status:** SOURCE_PENDING_FROM_DIRECTOR
**Statement:** The Director has designated Exact Species documents for the next integration. R018 preserves the independent strict-base/first-owner and BC10 native interfaces and does not presume or replace the forthcoming Exact Species definitions, owner/exponent memberships, formulas or acceptance receipts.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0022, GBC-R018A-0024
**Sources:** NL06C-TRACKBC, V72-BC10-CALC
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018A-0026: Universal strict-base margin remains a quantitative research objective
**Introduced:** R018A | **Kind:** OPEN_UNIVERSAL_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: derive an explicit growing z(E),K(E),L(E) and an independently proved strict B18>0 for all sufficiently large even E, with valid finite base including small-prime rescue. The 104 nonpositive sampled policies, full-wheel growth and missing native BC10 calculation adapter prevent promoting bounded success to all-even closure.
**Scope:** E=2M≥6 even; 2≤z; 1≤L≤M−1, odd lower x∈[3,M]; owner prime cutoffs K≥z when used.
**Derivation / proof obligation:** Elementary exact CRT/first-divisor and weighted-set derivation. Typed identification with the native H5/H8/TrackB/V72 frame remains a separate Lean proof obligation.
**Dependencies:** GBC-R018A-0018, GBC-R018A-0019, GBC-R018A-0021, GBC-R018A-0024
**Sources:** R018A-PRIMARY, R018A-MATH
**Native Lean:** 
**Notes:** Canonical R018 wheel/square-tail record is separately preserved; this R018A refinement uses an independently defined strict base and first-owner cofactor population.

### GBC-R018B-0001: Odd lower physical carrier and reflected endpoint
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For E=2M≥6, x=3+2j with 0≤j≤floor((M−3)/2) parametrizes every odd x in [3,M] exactly once; y=E−x is odd and lies [M,E−3].
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R017-0022
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0002: Two forbidden residue classes per odd base prime
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For any odd prime r≤z, the odd index j is forbidden by r|x iff j≡−3·2⁻¹ (mod r), and by r|y iff j≡(E−3)·2⁻¹ (mod r). The classes coincide iff r|E.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0001
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0003: Wheel local allowed count
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** At each odd prime r≤z, exactly r−2+1[r|E] residue classes avoid both x and E−x divisibility; this is ≥1 for odd prime r≥3.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0002
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0004: Product primorial odd-index wheel count
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For P_z=∏_{3≤r≤z prime}r, complete odd-index blocks of length P_z contain exactly C_z(E)=∏_{r≤z odd prime}(r−2+1[r|E]) paired-coprime coordinates; holds for every even E.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0003
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0005: Exact quotient-remainder wheel count
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** Writing N=floor((M−3)/2)+1=Q P_z+R (0≤R<P_z), count(W_z)=Q C_z(E)+#{a<R : a is an allowed wheel index}; hence Q C_z(E)≤count(W_z)≤(Q+1) C_z(E).
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0004
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0006: Exact clipped weighted wheel first moment
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For w_L(x)=min(L,M−L,x−1,M−x+1), each permitted residue j=a (mod P_z) contributes its exact weighted progression via three affine index ranges, computed from count and first moment of each clipped arithmetic progression.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0005, GBC-R012-0006
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0007: Small-prime proper strike criterion
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For any odd prime r dividing positive odd endpoint n≥3, r is a composite-endpoint strike iff n≠r; the singleton n=r is prime-self and must survive its own small prime.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0001
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0008: Complete proper base-safe physical carrier
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** Define Base_z={x odd 3≤x≤M : for every odd prime r≤z, (r∤x or x=r) and (r∤y or y=r)}. Base_z contains every Goldbach lower coordinate.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0007
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0009: Exact wheel-plus-self-edge partition
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** Base_z=W_z ⊔ Edge_z with Edge_z comprised of base-safe coordinates x≤z or y≤z outside W_z; wheel and edge are disjoint. For M>z only lower prime-self edges are possible.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0004, GBC-R018B-0008
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0010: Exact weighted base reserve without prime-pair oracle
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** weight(Base_z)=Σ_{a∈allowed residues} w_L on [0,N−1]∩(a+P_zℤ) + Σ_{x∈Edge_z} w_L(x). This formula uses only small-prime divisibility, quotient first moments, and prime-self cases.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0006, GBC-R018B-0009
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0011: Active proper p-stage on both endpoints
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For odd prime p>z let Hit_p(x):=(p|x∧p²≤x)∨(p|y∧p²≤y). For any composite endpoint n, at least one Hit_p with p=minFac(n) holds; if x∈Base_z then every such p exceeds z.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0008
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0012: Nonresonant same-prime two-sided disjointness
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** If p∤E, lower event p|x and upper event p|y are disjoint, hence the proper physical Hit_p count is the sum of two clipped rays.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0011, GBC-R018B-0002
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0013: Resonant p ray reduces to upper strike on lower-half carrier
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** If p|E and x≤M≤y, lower proper hit (p|x,p²≤x) implies upper proper hit (p|y,p²≤y). Thus Hit_p on the physical lower half equals the upper p-ray alone, with no twice-counted resonant slot.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0011
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0014: Exact CRT wheel–proper p-ray intersection count
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For p>z, gcd(p,P_z)=1. Each allowed wheel phase a combines uniquely with the p-ray residue j via CRT modulo pP_z; clipping to x≥p² for lower and y≥p² for upper gives exact number and weighted mass, with resonant branch from R018-0013.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0004, GBC-R018B-0012, GBC-R018B-0013
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0015: Finite prime-self edge tail-ray capacity correction
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** The complete Hit_p∩Base_z count equals the CRT wheel-stage count plus direct finite Edge_z proper-hit mass. Prime-self edges have no overlap with W_z.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0009, GBC-R018B-0014
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0016: Processed owner-stage residual carrier
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For z≤K define R_K=Base_z \ ⋃_{z<p≤K, odd prime} Hit_p. Every physical witness lies in R_K. R_K can be generated from small-prime base membership and proper divisibility without consulting Goldbach pairs.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0008, GBC-R018B-0011
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0017: Noncircular CRT-tail union upper certificate
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** Define T_K=Σ_{p>K} weight(Base_z∩Hit_p), where p ranges over primes with p²≤E−3 and every summand is an exact R018-0015 CRT/edge count. Then weight(R_K)−T_K ≤ weighted Goldbach success for all E; stage K may be specified without witness knowledge.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0015, GBC-R018B-0016
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0018: Geometric tail shell localization
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** If p>K and p²>M, the lower p-ray is empty; if p²>E−3, both p-rays are empty. Thus tail support is geometrically clipped to upper endpoint square frontiers, and K≥floor(sqrt(E−3)) produces the terminal exact stage.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0011, GBC-R018B-0016
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0019: Adaptive cubic-cutoff exact support policy
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For every even E≥6 and z≥3, the integer K=max(z,floor_cuberoot(E−3)) obeys E−3<(K+1)^3, ensuring a uniform target-dependent cubic frontier without appeal to prime-pair existence.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0016
**Sources:** R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0020: Residual endpoint semiprime under cubic guard
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** Assume E−3<(K+1)^3 and x∈R_K. Every composite endpoint n∈{x,y} has all prime factors >K; hence n is a product of exactly two primes counting multiplicity and has exactly one proper prime-divisor p with p²≤n.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0016, GBC-R018B-0019
**Sources:** R018B-MATH, KR-B09G1
**Native Lean:** 
**Notes:** 

### GBC-R018B-0021: Residual tail multiplicity at most two
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** Under the same cubic guard, each residual lower coordinate has at most one lower-tail owner hit and one upper-tail owner hit; total residual tail incidence multiplicity t(x)∈{0,1,2}.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0020
**Sources:** R018B-CUBIC, KR-B09G1
**Native Lean:** 
**Notes:** 

### GBC-R018B-0022: Exact clipped weighted depth-two tail identity
**Introduced:** R018B | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** DERIVED_MATHEMATICAL_PROOF_HOST_UNCOMPILED
**Statement:** For cubic residual R_K, let T1 be the weighted count of lower plus upper tail incidences and T2 be their joint weighted intersection. Then weighted Goldbach success = weight(R_K)−T1+T2 for every E satisfying the guard.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0021
**Sources:** R018B-CUBIC, KR-B09G1
**Native Lean:** 
**Notes:** 

### GBC-R018B-0023: Certified partial cross-side owner credit and strict implication
**Introduced:** R018B | **Kind:** CONDITIONAL_CERTIFICATE | **Status:** DERIVED_UNIVERSAL_INEQUALITY_STRICT_INPUT_OPEN
**Statement:** For any preselected catalogue Q≥K, the joint tail credit restricted to first owners p,q≤Q is a subset of total T2 and contributes a nonnegative independent partial credit T2(Q). Therefore B18=weight(R_K)−T1+T2(Q)≤weighted Goldbach success; B18>0 implies Goldbach at E.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0022
**Sources:** R018B-CUBIC, R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0024: R018 primary wheel and one-sided CRT finite audit
**Introduced:** R018B | **Kind:** FINITE_ARITHMETIC_AUDIT | **Status:** BOUNDED_TEST_ONLY
**Statement:** 14580 physical sieve policies, 18294 direct CRT stage checks, 1632 wheel-count validations, 6408 exact clipped-weight comparisons and 1545 resonance branches passed across 408 even targets; 474 naive tail policies nonpositive.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0017, GBC-R018B-0018
**Sources:** R018B-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R018B-0025: R018 independent oracle comparison
**Introduced:** R018B | **Kind:** INDEPENDENT_FINITE_VALIDATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Separate direct trial-divisor and window-start code passed 640 independent policies, 56 separate wheel periods, 1289 cubic first-owner depth checks, and 280 independently reconstructed cubic policies.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0024, GBC-R018B-0021
**Sources:** R018B-SECONDARY, R018B-CUBIC-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R018B-0026: R018 cubic finite certificate frontier
**Introduced:** R018B | **Kind:** FINITE_POSITIVE_CERTIFICATE_GRID | **Status:** BOUNDED_TEST_ONLY
**Statement:** The tested cubic-policy grid contains 2424 configurations and 121496 physical site checks, each producing a positive partial B18 with Q=K+19. Examples at L=1: E500 z5 K7 B18=13/actual13; E10000 z5 K21 B18=111/actual127; E100000 z7 K46 B18=651/actual810. Each certificate uses explicit residual divisibility, not an all-even quantitative bound.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0023, GBC-R018B-0025
**Sources:** R018B-CUBIC, R018B-CUBIC-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R018B-0027: Native B and BC source reconciliation boundary
**Introduced:** R018B | **Kind:** SOURCE_REVIEWED_NATIVE_BRIDGE | **Status:** SOURCE_REVIEWED_TYPED_BRIDGE_PENDING
**Statement:** S02-09G1 already describes a prime-source zero-fiber base-safe/tail partition and cubic depth-two Bonferroni. S02-11I describes a source-masked Wave and V65 clipped phase. R018 Base_z is a full physical odd lower-coordinate carrier with proper small-divisor prime-self exceptions. A typed membership/reflection map is required before native theorem reuse.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0008, GBC-R018B-0021, GBC-R018B-0023
**Sources:** KR-B09G1, KR-BC11I, KR-BC11L
**Native Lean:** 
**Notes:** 

### GBC-R018B-0028: R018 native Lean adapter and current source status
**Introduced:** R018B | **Kind:** LEAN_STAGING | **Status:** STAGED_UNCOMPILED
**Statement:** R018 presents staged Finset definitions and Lean proof obligations for exact residue counts, prime-self edge partition, resonant upper-ray collapse, cubic tail depth and partial cross-credit. Source review through S02-11L covers 468/541 paths; Oct19 NL-06C is documentary only. No local Lean compiler/host receipt was produced for the new R018 code.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0027
**Sources:** KR-BC11L, KR-NL06C, R018B-MATH
**Native Lean:** 
**Notes:** 

### GBC-R018B-0029: R019 uniform quantitative margin and analytic non-enumeration objective
**Introduced:** R018B | **Kind:** OPEN_UNIVERSAL_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: replace the explicit full residual per-coordinate sieve used by finite R018 cubic certificates with independently proved lower bounds on weight(R_K)−T1 and lower bounds on a finite, explicitly parameterized T2(Q). Prove strict positivity for every even E≥E0 under a specified z(E),K(E),Q(E),L(E), with separate finite verification E<E0.
**Scope:** E=2M≥6 even; odd x∈[3,M], y=E−x; z,K natural cutoffs, 1≤L≤M−1, physical clipping.
**Derivation / proof obligation:** Elementary finite-set partition, prime-divisor square property, CRT residue count, and clipped geometric weights; formal Lean transport staged separately.
**Dependencies:** GBC-R018B-0023, GBC-R018B-0026, GBC-R018B-0028
**Sources:** R018B-MATH, R018B-CUBIC
**Native Lean:** 
**Notes:** 

### GBC-R019C-0001: R018B canonical parent and Oct17 historical R019 disambiguation
**Introduced:** R019C | **Kind:** RESEARCH_CUSTODY_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** R019C is the immutable successor to R018B Oct23 SHA-256 0c49e0e626f28886ff8c638c34d4b96e34a749aa336f2a81dde55f4f044592ab containing 551 inherited theorem objects and 109 inherited sources. The earlier Oct17 R019 is a separate historical branch.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R018B-0029
**Sources:** R019C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R019C-0002: Exact proper-small-prime endpoint predicate
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** ProperClear_z(n): every prime r≤z dividing n satisfies n=r. For prime n, ProperClear holds for every z; for composite n, ProperClear_z(n) is equivalent to all prime factors of n exceeding z.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R018B-0007, GBC-R018B-0008
**Sources:** R019C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R019C-0003: Cubic z policy over every even E
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** For E≥6 even, z=max(2, floor_cuberoot(E)) satisfies E−3<(z+1)^3. Every endpoint of the physical odd half-carrier lies in [3,E−3], so any ProperClear_z composite endpoint has at most two prime factors with multiplicity.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0002, GBC-R018B-0019, GBC-R018B-0020
**Sources:** R019C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R019C-0004: Universal prime-or-semiprime physical collapse
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** Every proper-z-cleared odd endpoint in the physical half-carrier is either an odd prime or a product q*k of two odd primes satisfying z<q≤k, including the q=k square species. This follows from E−3<(z+1)^3.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0003, GBC-R018B-0021
**Sources:** R019C-MATH, ES-R10X-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0005: ProperBase exact four disjoint endpoint species
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** The complete proper base B_z(E) splits disjointly into PP, PS, SP, SS, where P denotes an endpoint prime and S denotes a semiprime with both factors >z. The lower endpoint is odd 3≤x≤M, upper y=E−x, and x=y diagonal belongs to PP exactly when M is an odd prime.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0004, GBC-R018B-0009
**Sources:** R019C-MATH, ES-SPECIES-BOUNDS
**Native Lean:** 
**Notes:** 

### GBC-R019C-0006: Canonical prime-source rows equal PP plus PS
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** Define S_z(E)={x∈B_z(E):Prime(x)}. This is the disjoint union PP ⊔ PS. Its count is a prime-source count, defined without testing the upper endpoint for primality.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0005
**Sources:** R019C-MATH, BC15-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0007: Cofactor upper-capacity without complementary-prime filtering
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** Define U_z(E) as {x∈B_z(E): E−x=q*k, z<q≤k both prime}. The upper semiprime owner q and cofactor k are unique, yielding a one-to-one enumeration by (q,k) constrained by x=E−q*k∈[3,M], odd, ProperClear_z(x). No primality test on x enters U_z.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0004, GBC-R019C-0005
**Sources:** R019C-MATH, BC15-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0008: Exact upper-capacity four-species partition
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** The cofactor-capacity set U_z(E) is exactly PS ⊔ SS. The PS component consists of actual prime-source obstructions; the SS component consists of lower-and-upper semiprime coordinates, including their own prime-square subtypes.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0005, GBC-R019C-0007
**Sources:** R019C-MATH, ES-R10X-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0009: Prime-source and cofactor-capacity exchange equality
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** For every even E≥6 with cubic z, |S_z(E)|−|U_z(E)| = |PP_z(E)|−|SS_z(E)| as an equality of integers. The |PS| component cancels by finite disjointness. The identity and all four species are exact and require no asymptotic hypothesis.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0006, GBC-R019C-0008
**Sources:** R019C-MATH, ES-S11-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0010: Independent positive source-capacity sufficiency
**Introduced:** R019C | **Kind:** UNIVERSAL_CONDITIONAL_GOLDBACH_CERTIFICATE | **Status:** DERIVED_STRICT_INPUT_OPEN
**Statement:** For every such even E, |S_z(E)|>|U_z(E)| implies PP_z(E) is nonempty; hence at least one unordered Goldbach prime pair exists. More generally certified independent bounds S_low≤|S_z| and U_high≥|U_z| imply Goldbach whenever S_low>U_high.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0009, GBC-R018B-0023
**Sources:** R019C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R019C-0011: Square and mixed cofactor row partition
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** For the upper semiprime u=q*k with z<q≤k prime, q=k yields one square cofactor species q² and q<k yields one mixed-semiprime species. The pair q,k and its unique least proper owner are canonical, and all physical u correspond to exactly one complement x=E−u.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0007, GBC-R018B-0022
**Sources:** R019C-MATH, BC15-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0012: Proper-source and raw wheel population distinction
**Introduced:** R019C | **Kind:** NATIVE_CARRIER_RECONCILIATION | **Status:** SOURCE_REVIEWED_BRIDGE_PENDING
**Statement:** ProperBase includes finite small-prime-self edges, while StrictBase excludes their divisibility phases. R019C sourceRows correspond to the prime-lower slice of ProperBase and their native BC15 transport retains prime-self, x=3, diagonal and resonant guards.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0002, GBC-R019C-0005, GBC-R018B-0009
**Sources:** BC15-OCT23, BC16-V4-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0013: Complementary-prefix capacity antitonicity
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** For fixed E,z and 2≤b1≤b2≤z, define U_b as upper z-rough semiprimes whose complementary lower endpoint satisfies ProperClear_b. Then U_b2⊆U_b1, so the certificate S_z−|U_b| is monotone nondecreasing in b. U_z is the sharpest certificate among these prefix-only choices.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0007, GBC-R019C-0010
**Sources:** R019C-MATH, R019C-SENSITIVITY
**Native Lean:** 
**Notes:** 

### GBC-R019C-0014: Midpoint odd-prime coalescence derived from exact source support
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** For any odd prime ℓ, ℓ|E iff ℓ|M; the reflected forbidden residues r≡±M (mod ℓ) coalesce exactly in this case. Therefore the odd-prime support of Spec(M), rather than the full exponent multiset alone, controls the local merged/split phase type; quotient/remainder addresses retain the actual M.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R018B-0002, GBC-R019C-0005
**Sources:** ES-R10X-OCT23, ES-SPECIES-BOUNDS
**Native Lean:** 
**Notes:** 

### GBC-R019C-0015: Exact midpoint-to-target exponent transformation
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** Writing E=2M, for every odd prime p, v_p(E)=v_p(M), and v₂(E)=v₂(M)+1. This transports the exact prime-labelled species of M to that of E while retaining GPF, LPF, Ω, ω, and the special diagonal predicate Prime(M) as distinct attributes.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0014
**Sources:** ES-R10X-OCT23, R019C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R019C-0016: Unique Catalan exponent normalization for all positive integers
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** For e≥0 set a=1 iff e=1, c=1 iff e odd and at least 3, and b=(e−a−3c)/2. Then b≥0, e=a+2b+3c. For n≥1, canonical factors R,S,C give n=R*S²*C³ and retain every actual prime owner and its exponent; R,C squarefree and gcd(R,S*C)=1. These are integer identities, with construction-history count stored separately.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0015
**Sources:** ES-R10X-OCT23, ES-S11-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0017: Depth-two Exact Species classification within cubic proper carrier
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** For every composite endpoint surviving the cubic proper wheel, Ω=2 and the Exact Species are SQ-A (square q²) or P-B (distinct prime pair q*k with q<k), with owner LPF=q and GPF=k. Their Catalan normalized R/S/C carriers follow directly from e=2 or two e=1 sources.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0004, GBC-R019C-0011, GBC-R019C-0016
**Sources:** ES-R10X-OCT23, ES-S11-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0018: Fixed GPF arithmetic semiprime population versus physical placement
**Introduced:** R019C | **Kind:** UNIVERSAL_ARITHMETIC_IDENTITY | **Status:** ARITHMETICALLY_DERIVED_HOST_UNCOMPILED
**Statement:** For prime greatest factor g=p_j, ESR1 counts exactly j−1 distinct-prime semiprimes p*g with p<g, plus one square g² at Ω=2. These are arithmetic source populations; imposing u≤E−3, u≥M, lower complementary ProperClear and parity produces the physical U_z population.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0011, GBC-R019C-0017
**Sources:** ES-S11-OCT23, BC15-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0019: Native BC15 physical source/capacity correspondence contract
**Introduced:** R019C | **Kind:** NATIVE_INTERFACE_CONTRACT | **Status:** SOURCE_REVIEWED_TYPED_BRIDGE_PENDING
**Statement:** BC15 sourceRows and squareCofactors/mixedCofactors count prime-lower source obstructions inside native Qstar with the source mask, exact cofactor address R=q*k−M and cube guard. R019C S_z and its PS subset correspond after an explicit typed carrier bridge; U_z includes the additional SS class and hence supplies an independent upper mass for the BC15 source obstruction.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0006, GBC-R019C-0008, GBC-R019C-0011, GBC-R019C-0012
**Sources:** BC15-OCT23, BC16-V4-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0020: Native BC16 raw/Qstar/K/J source exchange custody
**Introduced:** R019C | **Kind:** NATIVE_SOURCE_REVIEW | **Status:** BC16_V4_HOST_COMPILATION_QUEUED
**Statement:** BC16 v4 provides source_rows_subset_candidates, droppedRows, candidate_partition, obstruction_partition, exact_carrier_exchange and same-row weighted_carrier_exchange in staged Lean source. The canonical Raw=Qstar⊔K and source rows carry separate resonance and clipping guards; their host-accepted deployment follows the TrackBC living ledger status gates.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0019
**Sources:** BC16-V4-OCT23, BC-LIVING-V7-OCT23
**Native Lean:** 
**Notes:** 

### GBC-R019C-0021: R019C exhaustive and sampled source-capacity arithmetic audit
**Introduced:** R019C | **Kind:** BOUNDED_CERTIFIED_ARITHMETIC | **Status:** FINITE_TESTED
**Statement:** For every even E=6..10000 and 96 selected larger even targets through E=1200000, 5094 source/cofactor certificates satisfy S_z−U_z=PP−SS exactly, with 5094 positive finite margins. Exact integer canonical normalization passed 10000 integers and 66222 midpoint coalescence checks.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0009, GBC-R019C-0010, GBC-R019C-0016
**Sources:** R019C-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R019C-0022: R019C independent SPF physical audit
**Introduced:** R019C | **Kind:** INDEPENDENT_FINITE_VERIFICATION | **Status:** FINITE_TESTED
**Statement:** An independent smallest-prime-factor physical enumeration checked 605 even targets, 73358 admitted proper-base positions, all four species and 108 prime diagonals. It reproduced the source/cofactor cancellation and compared numerical values with the primary approach without its semiprime generator.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0021
**Sources:** R019C-SECONDARY
**Native Lean:** 
**Notes:** 

### GBC-R019C-0023: R019C prefix-strength finite bound verification
**Introduced:** R019C | **Kind:** FINITE_VERIFICATION | **Status:** FINITE_TESTED
**Statement:** On 82 selected even targets with 169 increasing b cutoffs, U_b shrank monotonically and S_z−U_b grew monotonically; e.g. E10000 margin increases from −95 at b2 to +110 at b21. This is a finite audit of the universal antitonicity theorem.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0013, GBC-R019C-0021
**Sources:** R019C-SENSITIVITY
**Native Lean:** 
**Notes:** 

### GBC-R019C-0024: R019C precise universal closure inequality to supply
**Introduced:** R019C | **Kind:** OPEN_ALL_EVEN_QUANTITATIVE_CLOSURE | **Status:** OPEN_ANALYTIC_BOUND
**Statement:** OPEN: derive explicit functions S_low(E),U_high(E) from prime-source distribution, Wave/Shear placement and first-owner/coset corrections satisfying S_low(E)≤S_z(E) and U_z(E)≤U_high(E) for every sufficiently large even E and prove S_low(E)>U_high(E) independently of known Goldbach witnesses; combine with finite base and native BC16 typed transport.
**Scope:** E=2M even, E>=6; odd lower x in [3,M], upper E-x; z=floor_cuberoot(E), or any z>=2 with E-3<(z+1)^3; proper small-prime screen.
**Derivation / proof obligation:** Elementary unique factorization, disjoint four-species partition or finite-set inclusion under the precise stated hypotheses.
**Dependencies:** GBC-R019C-0010, GBC-R019C-0019, GBC-R019C-0020, GBC-R019C-0021
**Sources:** BC-LIVING-V7-OCT23, R019C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0001: R020C canonical parent and historical branch separation
**Introduced:** R020C | **Kind:** RESEARCH_CUSTODY_IDENTITY | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** R020C follows the immutable Oct23 R019C with exact registry SHA256 bc7ce5a32692cf4f69a3d91249f78d63daa789aae440279615640598eb472cda, inheriting 575 theorem objects and 119 sources; the Oct17 R020 is historical.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Exact finite arithmetic using fundamental theorem of arithmetic, CRT and finite-set disjointness; universal symbolic statement.
**Dependencies:** GBC-R019C-0001
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0002: Proper prime-self source/capacity core decomposition
**Introduced:** R020C | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** Let W=product of odd primes ≤z. Define S0 as lower primes x>z with gcd(E−x,W)=1, source edge s as lower primes 3≤x≤z with this screen. Define T as upper odd semiprimes pq with z<p≤q and M≤pq≤E−3, U0 as those with gcd(E−pq,W)=1, and u as those with prime lower complement x=E−pq≤z. Then S=S0+s and U=U0+u, 0≤s,u≤π(z)−1.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Exact finite arithmetic using fundamental theorem of arithmetic, CRT and finite-set disjointness; universal symbolic statement.
**Dependencies:** GBC-R019C-0006, GBC-R019C-0007, GBC-R019C-0008
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0003: Resonant MUR conductor quotient W-star
**Introduced:** R020C | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** On the source-core primes x>z and cofactor-core semiprimes pq with both factors>z, divisibility at any odd prime ℓ≤z dividing E cannot occur on the reflected lower endpoint. Therefore their shared admissibility screen factors through W*=∏_{3≤ℓ≤z, ℓ prime, ℓ∤E}ℓ; lower prime-self edges remain a separate finite component.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Exact finite arithmetic using fundamental theorem of arithmetic, CRT and finite-set disjointness; universal symbolic statement.
**Dependencies:** GBC-R020C-0002, GBC-R019C-0014
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0004: Universal common CRT unit residue density coefficient
**Introduced:** R020C | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** On (Z/WZ)^×, f_E(a)=1[gcd(E−a,W)=1] has exact average α(E,z)=∏_{3≤ℓ≤z, odd prime, ℓ∤E}(ℓ−2)/(ℓ−1). For ℓ|E, the local unit condition is identically one. The same α applies to prime x and prime factor products pq before physical interval clipping.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Exact finite arithmetic using fundamental theorem of arithmetic, CRT and finite-set disjointness; universal symbolic statement.
**Dependencies:** GBC-R020C-0003, GBC-R018B-0002
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0005: Exact paired prime/cofactor modular discrepancy decomposition
**Introduced:** R020C | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** Write P=#{prime x:z<x≤M}, T=#{z-rough semiprimes pq in [M,E−3]}, dS=S0−αP, dU=U0−αT and ε=dS−dU. Then S−U=α(P−T)+ε+s−u, identically for all even E≥6. No Goldbach-pair membership test enters P,T or the core progression definitions.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Exact finite arithmetic using fundamental theorem of arithmetic, CRT and finite-set disjointness; universal symbolic statement.
**Dependencies:** GBC-R020C-0002, GBC-R020C-0004, GBC-R019C-0009
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0006: CRT local Dirichlet character coefficients and resonance elimination
**Introduced:** R020C | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For χ on (Z/WZ)^×, fhat_E(χ)=φ(W)^{-1}Σ_a f_E(a)conj(χ(a)). At odd ℓ|E the local principal coefficient is 1 and all nonprincipal coefficients vanish. At odd ℓ∤E the principal coefficient is (ℓ−2)/(ℓ−1), and every nonprincipal local coefficient equals −conj(χ_ℓ(E))/(ℓ−1). Global coefficients multiply over odd prime CRT factors.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Character orthogonality over unit residue classes and multiplicative Chinese remainder tensor factorization.
**Dependencies:** GBC-R020C-0003, GBC-R020C-0004
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0007: Exact coupled prime/semiprime spectral discrepancy identity
**Introduced:** R020C | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** Define Aχ=Σ_{prime z<q≤M}χ(q) and Bχ=Σ_{prime z<p≤sqrt(E−3)}χ(p)Σ_{prime q with max(p,ceil(M/p))≤q≤floor((E−3)/p)}χ(q). Then ε(E)=Σ_{χ≠principal} fhat_E(χ)(Aχ−Bχ), with the local resonant factors vanishing. The prime-square sector p=q is included once.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Fourier inversion of the common CRT unit indicator, multiplicativity χ(pq)=χ(p)χ(q), and exact physical q interval.
**Dependencies:** GBC-R020C-0005, GBC-R020C-0006
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0008: Parseval variance for the shared Wave admissibility screen
**Introduced:** R020C | **Kind:** UNIVERSAL_EXACT | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** Σ_{χ≠principal}|fhat_E(χ)|²=α(E,z)(1−α(E,z)). Consequently |ε(E)|≤sqrt(α(1−α))*sqrt(Σ_{χ≠principal}|Aχ−Bχ|²); α=1 has ε=0.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Orthogonality/Parseval on the finite group and Boolean identity f_E²=f_E.
**Dependencies:** GBC-R020C-0006, GBC-R020C-0007
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0009: Upper rough semiprime log-two asymptotic
**Introduced:** R020C | **Kind:** UNCONDITIONAL_CLASSICAL_ASYMPTOTIC | **Status:** DERIVED_FROM_PNT_AND_PARTIAL_SUMMATION_LEAN_PENDING
**Statement:** As even E→∞ with M=E/2 and z=floor(E^(1/3)), P(E,z)=(1+o(1))M/log E, T(E,z)=(log 2+o(1))M/log E, so P−T=(1−log 2+o(1))M/log E. The lower factor p exponent t ranges from 1/3 to 1/2 and the prime-harmonic integral ∫dt/[t(1−t)]=log 2.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Apply the prime number theorem uniformly away from the square-root frontier; sum the prime lower factors by partial summation, bound the δ-near-square-root region, then let δ→0.
**Dependencies:** GBC-R020C-0002, GBC-R020C-0005
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0010: Universal resonant alpha product and Mertens floor
**Introduced:** R020C | **Kind:** UNCONDITIONAL_CLASSICAL_ASYMPTOTIC | **Status:** DERIVED_FROM_MERTENS_PRODUCT_LEAN_PENDING
**Statement:** For C₂=∏_{p>2}(1−1/(p−1)²), α(E,z)=∏_{3≤p≤z}(p−2)/(p−1) *∏_{3≤p≤z,p|E}(p−1)/(p−2), uniformly ≥(2C₂e^(−γ)+o(1))/log z. The enhanced factor for any odd p|E is ≥1.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Factor (p−2)/(p−1) as (1−1/p)*(1−1/(p−1)²), then apply the classical Mertens prime product theorem.
**Dependencies:** GBC-R020C-0004
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0011: Unconditional positive coupled main term with uniform even-target floor
**Introduced:** R020C | **Kind:** UNCONDITIONAL_CLASSICAL_ASYMPTOTIC | **Status:** DERIVED_PNT_MERTENS_LEAN_PENDING
**Statement:** α(E,z)[P(E,z)−T(E,z)] ≥ (6 C₂ e^(−γ)(1−log 2)+o(1))M/(log E)², for even E→∞. The leading universal numerical coefficient is approximately 0.68241756; prime-self bound π(z)−1=o(M/(log E)²).
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Combine the unconditional log-two rough semiprime deficit with the α minimum product, use log z∼(log E)/3 and π(z)=O(z).
**Dependencies:** GBC-R020C-0009, GBC-R020C-0010, GBC-R020C-0002
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0012: Independent one-sided coupled phase error strict criterion
**Introduced:** R020C | **Kind:** UNIVERSAL_CONDITIONAL_STRICT_CERTIFICATE | **Status:** DERIVED_HYPOTHESIS_QUANTITATIVE_OPEN
**Statement:** If ε(E)≥−B(E) for an independently proven arithmetic B(E), and α(E,z)[P(E,z)−T(E,z)]>B(E)+π(z)−1, then S(E)>U(E) and PP(E)>SS(E), hence a Goldbach prime pair exists. A uniform ε(E)≥−c M/(log E)² for fixed c<6 C₂ e^(−γ)(1−log 2) suffices for all sufficiently large even E.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Use exact identity, edge lower bound s−u≥−(π(z)−1), asymptotic main floor and R019C four-cell witness implication.
**Dependencies:** GBC-R020C-0005, GBC-R020C-0011, GBC-R019C-0010
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R020C-0013: R020C independent bounded exact CRT exchange audit
**Introduced:** R020C | **Kind:** BOUNDED_ARITHMETIC_VALIDATION | **Status:** FINITE_VERIFIED
**Statement:** An independent SPF and coprimality traversal checked 626 even targets (all even 6..1200 plus 28 selected targets through 1200000); exact source/core/capacity/edge identities and R019C independent semiprime generator values agreed on all; 626 positive exact and 626 positive α(P−T) main. Conservative absolute-discrepancy sufficient test positive on 622. On 203 targets the unscreened T exceeded S, a finite countercase to using T directly as a sufficient upper capacity.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Exact finite arithmetic using fundamental theorem of arithmetic, CRT and finite-set disjointness; universal symbolic statement.
**Dependencies:** GBC-R020C-0005, GBC-R020C-0012
**Sources:** R020C-SPF-AUDIT
**Native Lean:** 
**Notes:** 

### GBC-R020C-0014: R020C independent local/global character reconstruction audit
**Introduced:** R020C | **Kind:** BOUNDED_INDEPENDENT_FOURIER_VALIDATION | **Status:** FINITE_VERIFIED
**Statement:** Character orthogonality independently reconstructed 340 local prime-field Fourier coefficients, 192 global unit-class values at W=105 over four E targets and four complete coupled prime/semiprime character balances; max complex roundoff below 2e−15.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** Exact finite arithmetic using fundamental theorem of arithmetic, CRT and finite-set disjointness; universal symbolic statement.
**Dependencies:** GBC-R020C-0006, GBC-R020C-0007, GBC-R020C-0008
**Sources:** R020C-FOURIER
**Native Lean:** 
**Notes:** 

### GBC-R020C-0015: R020C unresolved uniform coupled analytic estimate
**Introduced:** R020C | **Kind:** OPEN_ANALYTIC_GOLDBACH_CLOSURE_GATE | **Status:** OPEN_UNIFORM_COUPLED_CHARACTER_BOUND
**Statement:** OPEN: derive a one-sided uniform even-target estimate ε(E)≥−c M/(log E)² with c<6 C₂e^(−γ)(1−log 2), or an explicit E-dependent bound B(E) satisfying the strict R020C criterion, using source/semiprime character sums, physical Wave/Shear clipping and correct prime-self margins. Then compile native BC15/BC16 transport and certify finite complement.
**Scope:** E=2M even ≥6; z=max(2,floor_cuberoot E); odd physical lower x in [3,M] and upper E−x; squarefree odd wheel W_z.
**Derivation / proof obligation:** The statement isolates an exact independent quantitative provider; its arithmetic inequality is the next research goal.
**Dependencies:** GBC-R020C-0007, GBC-R020C-0011, GBC-R020C-0012
**Sources:** R020C-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0001: R021 canonical R020C predecessor and source custody
**Introduced:** R021 | **Kind:** SOURCE_CUSTODY | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** Canonical R021 directly succeeds SHA256 ec8c2d0b9c4e9ff4eb11e7db98ce6a72f911d605c010699fadc7dcb73e1629ef; all 590 R020C theorem entries and 124 source entries remain object-identical, including the historical R019C branch correction.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R020C-0001
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0002: R021 common active small-prime screen
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For even E and cubic z let R(E)={odd prime r≤z:r∤E}; define m_E(n)=#{r∈R(E):r|(E−n)} for lower prime n and upper rough-semiprime n in their separately typed R020C pools. Resonant primes r|E are harmless on both unit populations.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0001, GBC-R020C-0003, GBC-R020C-0004
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0003: Exact screened core indicator from violation multiplicity
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For any n in the lower prime or upper rough-semiprime pool, gcd(E−n,W_z)=1 iff m_E(n)=0. Thus S0=Σ_{a∈A}1[m_E(a)=0] and U0=Σ_{b∈B}1[m_E(b)=0], retaining separate exact small-prime self terms s,u.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0002, GBC-R020C-0002
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0004: Binomial truncated sieve site identity
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For integer m≥1, b_k(m)=Σ_{j=0}^k(−1)^j C(m,j)=(−1)^k C(m−1,k), with b_k(0)=1. Consequently odd k yields a one-sided site lower indicator and even k a one-sided upper indicator.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0003
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0005: R021 odd prime-source and even cofactor capacity floors
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For h≥0 define C_h(E)=Σ_{a∈A}b_(2h+1)(m_E(a))−Σ_{b∈B}b_(2h)(m_E(b))+s−u. Then C_h(E)≤S(E)−U(E) for every even E≥6 with the R020C physical pools.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0004, GBC-R020C-0005
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0006: Exact signed fifth/fourth sieve error ledger
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** The exact nonnegative difference (S−U)−C_h is Σ_{a,m_a≥2h+2}C(m_a−1,2h+1)+Σ_{b,m_b≥2h+1}C(m_b−1,2h). At h=2 the only losses are sixfold lower-prime and fivefold upper rough-semiprime violation rows.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0004, GBC-R021-0005
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0007: R021 one-sided prime-pair implication
**Introduced:** R021 | **Kind:** UNIVERSAL_CONDITIONAL | **Status:** CONDITIONAL_PROVED_UNIFORM_POSITIVITY_OPEN
**Statement:** R019C gives S−U=|PP|−|SS|≤|PP|. Therefore C_h(E)>0 implies |PP(E)|>0, hence a prime Goldbach representation of E, with E=4 separately 2+2. The premise of uniform C_h>0 is tracked as OPEN.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0005, GBC-R019C-0008
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0008: CRT arithmetic-progression event moment identity
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For each j≥0 define A_j=Σ_{|D|=j} #{prime a∈A:a≡E mod ∏_{r∈D}r}, and B_j with b∈B. Then A_j=Σ_{a∈A}C(m_E(a),j), B_j=Σ_{b∈B}C(m_E(b),j). For j=0 these equal P and T.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0002, GBC-R021-0004
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0009: Physical quotient cutoffs for active CRT moments
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For d=∏_{r∈D}r> E−z−1, no lower prime a>z can satisfy d|(E−a); for d>M, no upper semiprime b≥M can satisfy d|(E−b) with 3≤E−b≤M. Thus corresponding prime/cofactor CRT moments are identically zero, rather than a large-modulus distribution assumption.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0008
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0010: R021 exact fifth/fourth prime-progressions certificate
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** C_2(E)=A0−A1+A2−A3+A4−A5−(B0−B1+B2−B3+B4)+s−u is a certified finite arithmetic lower bound for the signed source/cofactor margin. All Aj,Bj are CRT residue prime or ordered rough-semiprime counts using actual clipped intervals.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0005, GBC-R021-0008, GBC-R021-0009
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0011: Multiplicative small-prime support ceiling
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** If κ_R(N) is the largest k with the product of k smallest active primes ≤N, then m_E(a)≤κ_R(E−z−1) for each lower prime a, and m_E(b)≤κ_R(M) for each upper rough-semiprime b; proof multiplies distinct prime divisors of the complementary endpoint.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0002, GBC-R021-0003
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0012: Exact finite-order screening criterion
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** If κ_R(E−z−1)≤2h+1 and κ_R(M)≤2h then C_h(E)=S−U exactly, since the binomial truncations are exact when the site multiplicity is no larger than the relevant order.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0006, GBC-R021-0011
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0013: Uniform bounded-depth equality for E up to 1.2 million
**Introduced:** R021 | **Kind:** UNIVERSAL_BOUNDED_RANGE_IDENTITY | **Status:** ARITHMETIC_DERIVED_BOUND_TO_1200000
**Statement:** The product of the first seven odd primes is 4,849,845>1,200,000. Therefore for every even 6≤E≤1,200,000 both source and cofactor multiplicity are at most six, and C_3(E) (seventh/sixth orders with exact prime-self edges) equals S(E)−U(E) universally in this bounded range. Separate positivity for each E is an independent question.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0012
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0014: Exact low-conductor phase projection on active prime support
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** Partition R into R_low and R_high. With α=α_lowα_high, the orthogonal projection of the common f_E onto characters principal at every high prime is α_high*f_low. Therefore ε_low=α_high[(Σ_A f_low−Σ_B f_low)−α_low(P−T)] and ε=ε_low+ε_high exactly.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0002, GBC-R020C-0006, GBC-R020C-0007
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0015: High-conductor Fourier coefficient energy split
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For the high-prime character-support sector from x14, Σ_{χ nonprincipal at some high r}|fhat_E(χ)|²=α(1−α_high). This is an exact tensor/Parseval identity, including α_high=1 and fully resonant empty-active cases.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0014, GBC-R020C-0008
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0016: Large-primorial exact signed character orthogonality energy
**Introduced:** R021 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** If odd primorial W_z>E, distinct prime-source and rough-semiprime input numbers lie in disjoint unique unit classes modulo W_z. Thus Σ_{χ≠χ0}|Aχ−Bχ|²=φ(W_z)(P+T)−(P−T)² exactly by character orthogonality.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0002, GBC-R021-0014
**Sources:** R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R021-0017: Countercase to sufficient bare global Cauchy control
**Introduced:** R021 | **Kind:** EXACT_BOUND_AND_FINITE_FAILURE_OF_ESTIMATE | **Status:** DERIVED_MATHEMATICAL_HOST_UNCOMPILED
**Statement:** For W_z>E, the unweighted global R020C Parseval–Cauchy upper on |ε| is sqrt[α(1−α)(φ(W_z)(P+T)−(P−T)²)]. At E=1,000,000 the upper bound exceeds the positive main term by about 1.439×10^16; hence this particular global Cauchy provider cannot certify the target there. The exact Fourier identity remains valid.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0015, GBC-R021-0016, GBC-R020C-0012
**Sources:** R021-MATH, R021-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R021-0018: R021 primary 610-target odd/even depth verification
**Introduced:** R021 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Primary checked all even 6–1200 plus 10 selected targets through 1200000. Exact self-edge fifth/fourth certificate is positive on 610/610, third/second on 608/610; conservative self-edge fifth/fourth is positive on 609/610. All one-sided floors and product caps pass.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0006, GBC-R021-0010, GBC-R021-0011
**Sources:** R021-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R021-0019: R021 independent ordered-product semiprime and binomial-loss audit
**Introduced:** R021 | **Kind:** INDEPENDENT_FINITE_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Separate Eratosthenes and ordered prime-product generation verified 307 target population comparisons, source/cofactor fifth/fourth floors, exact binomial loss and product-support bounds through E=1200000; at E=1000000 cofactor fivefold error is 66 and source sixfold error zero.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0018, GBC-R021-0006
**Sources:** R021-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R021-0020: R021 independent direct CRT AP-moment verification
**Introduced:** R021 | **Kind:** INDEPENDENT_FINITE_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** On eight sample targets, a separate direct CRT quotient progression audit reconstructed 72 prime/cofactor moments and 15167 qualifying moduli through fifth order. For E=1000000, A5 truncation returns 8818 prime-core rows and B4 returns 5094 upper-cofactor charges vs 5028 actual upper-core rows.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0008, GBC-R021-0009, GBC-R021-0019
**Sources:** R021-CRT-MOMENTS
**Native Lean:** 
**Notes:** 

### GBC-R021-0021: R021 native Lean staging and R022 independent analytic closure
**Introduced:** R021 | **Kind:** OPEN_UNIFORM_ANALYTIC_AND_NATIVE_LEAN_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** The R021 Mathlib adapter stages source/cofactor hit multiplicity and integer signed Bonferroni interfaces, not host-compiled. OPEN R022: prove a uniform positive C_2(E) from independently bounded prime/rough-semiprime AP moments or a sufficiently strong conductor-specific signed dispersion estimate, then certify the finite remainder and native V72 source/BC15/BC16 carrier bridge.
**Scope:** Even E=2M≥6; z=max(2,floor(E^(1/3))); exact R020C physical prime-source and ordered rough-semiprime pools with prime-self corrections.
**Derivation / proof obligation:** Finite arithmetic proof follows R021 handoff; the host source carrier and proof objects require separate Lean compilation.
**Dependencies:** GBC-R021-0007, GBC-R021-0010, GBC-R021-0015, GBC-R021-0017, GBC-R021-0020, GBC-R020C-0015
**Sources:** R021-LEAN, R021-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0001: R022 source-cofactor canonical inherited status
**Introduced:** R022 | **Kind:** SOURCE_CUSTODY | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** R022 succeeds exact R021 SHA256 e912d78e31cab0f404fc6e428a3e095ae3a69e09585d842a3476b866d566ef61 and preserves its 611 theorems/129 sources object-identically; R021 C2 and loss formulas remain unchanged.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R021-0001
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0002: R022 active fivefold modulus carrier
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Let R={odd primes ℓ≤z:ℓ∤E}; let D be any five-element subset and d_D=∏_{ℓ∈D}ℓ. A high-cofactor collision b=pq from the ordered rough-semiprime population B has at least five violating primes iff there exists such D with d_D | (E−pq).
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0001, GBC-R021-0002, GBC-R021-0006
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0003: Cubic rough-semiprime cofactor invertibility
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For every b=pq in R021 B, z<p≤q, p and q primes; for fivefold active modulus d_D all prime factors of d_D are ≤z, so gcd(p,d_D)=gcd(q,d_D)=1. Thus d_D | E−pq iff q≡E*p^(-1) (mod d_D), with the inverse taken modulo d_D.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0002
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0004: Physical smaller-factor prime cofactor interval
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** The ordered upper-semiprime range M≤pq≤E−3 and p≤q is equivalent to max(p,ceil(M/p))≤q≤floor((E−3)/p), with z<p≤floor(sqrt(E−3)) prime. The conditions include the midpoint and upper endpoint exactly, with no Goldbach-pair oracle.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0003, GBC-R019C-0005
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0005: Odd cofactor CRT parity-lift and exact slot count
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Because p,q,E−pq are odd/odd/even respectively, q must be odd. For odd d_D, the unique residue q≡E*p^(-1) (mod d_D) lifts to a unique odd class modulo 2d_D. In interval [Qlo,Qhi], its raw slot count is max(0,1+floor((Qhi−first)/2d_D)), where first is the least class member ≥Qlo.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0003, GBC-R022-0004
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0006: Fivefold physical modulus threshold
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** If d_D>M then no upper b≥M can give d_D|E−b with 3≤E−b≤M. Thus fivefold upper-cofactor collision moment terms vanish for d_D>M, and their CRT slot envelope may restrict to d_D≤M.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0002, GBC-R022-0004, GBC-R021-0009
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0007: Exact fifth-binomial cofactor moment
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For upper rough semiprimes B, define m(b) as the number of active small primes dividing E−b. Then B5=Σ_{b∈B}C(m(b),5)=Σ_{|D|=5} #{(p,q) in B:d_D|E−pq}, where the pair is ordered by p≤q and each semiprime has a unique such factorization.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0002, GBC-R022-0003, GBC-R021-0008
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0008: Independent non-primality CRT-slot fifth-moment upper
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Define H5raw(E)=Σ_{|D|=5,d_D≤M}Σ_{p prime z<p≤√(E−3)} slots(E,p,d_D), where slots counts all odd integer q in the exact physical interval satisfying the CRT congruence, even composite q. Every genuine upper semiprime counted by B5 is counted among these slots, so B5≤H5raw universally.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0005, GBC-R022-0006, GBC-R022-0007
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0009: Small-wheel cofactor slot upper improvement
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Let R0 be any finite set of odd primes ≤z. Define H5wheel by retaining only the raw q slots with r∤q for every r∈R0. Every genuine cofactor prime q>z survives this exclusion; consequently B5≤H5wheel≤H5raw. This does not assume a uniform prime-in-progressions theorem.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0008
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0010: Fivefold true error below fifth raw moment
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** R021 fifth/fourth certificate has upper-cofactor loss LB=Σ_{b,m(b)≥5}C(m(b)−1,4). For each m≥5, C(m−1,4)=(5/m)C(m,5)≤C(m,5); hence 0≤LB≤B5≤H5wheel≤H5raw.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0007, GBC-R022-0009, GBC-R021-0006
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0011: Large modulus cofactor progression singleton bound
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For any fixed ordered p and d_D, if 2d_D>Qhi−Qlo then its odd cofactor class intersects the admissible q interval at most once. Such cells can be certified by testing one explicit integer residue, independent of a general PNT-AP bound.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0005, GBC-R022-0008
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0012: Sixfold lower-prime signed error below CRT odd-slot envelope
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** The R021 source loss LA=Σ_{a prime in A,m(a)≥6}C(m(a)−1,5) satisfies LA≤A6, its sixth binomial moment. For six-element active D with d_D≤E−z−1, each source prime a has a≡E (mod d_D) and a odd with z<a≤M. Ignoring primality yields an exact odd-progressions arithmetic upper H6raw, so LA≤A6≤H6raw universally.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0002, GBC-R021-0008, GBC-R021-0009
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0013: R022 signed exchange two-sided arithmetic interval
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Put C2=R021 exact-self fifth/fourth signed lower certificate. Since S−U=C2+LA+LB and both losses are nonnegative, C2≤S−U≤C2+H6raw+H5wheel; all capacities use only CRT arithmetic slot counts and allowed source/upper-prime-factor populations.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0010, GBC-R022-0012, GBC-R021-0010
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0014: Restricted cofactor prime-factor collision credit
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For any explicit prime-factor cutoff K≥z, define LB_K=Σ_{b=pq in B, p≤K,m(b)≥5} C(m(b)−1,4). Then 0≤LB_K≤LB, and this is computable by upper-semiprime prime-factor arithmetic without inspecting whether E−b is prime. Thus C22=C2+LB_K satisfies C2≤C22≤S−U.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0010, GBC-R022-0013
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0015: R022 conditional strict Goldbach implication
**Introduced:** R022 | **Kind:** CONDITIONAL_GOLDBACH_CERTIFICATE | **Status:** DERIVED_CONDITIONAL_UNIFORM_OPEN
**Statement:** For each E≥6 and explicit K, if C22(E,K)>0, then S−U>0 and by the R019C exchange identity PP>SS≥0; hence E has a Goldbach prime pair. The premise is an independently evaluable arithmetic capacity condition, not a universal positive-margin theorem.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0014, GBC-R021-0007
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0016: R022 exact fivefold collision zero criterion
**Introduced:** R022 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** If the product of the five smallest active primes exceeds M then the upper cofactor error LB, the fifth binomial moment B5, and both slot envelopes H5raw/H5wheel are identically zero. This criterion depends on the actual E-resonant active prime set, and the same product argument applies independently to sixth-order source loss with bound E−z−1.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0006, GBC-R022-0010, GBC-R022-0012
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0017: R022 infinite rough-cofactor phase retains unbounded modulus dependence
**Introduced:** R022 | **Kind:** OPEN_UNIFORM_ANALYTIC_BOUND | **Status:** OPEN_UNPROVED
**Statement:** The complete H5wheel upper involves prime p>z and fivefold products d_D up to M. Converting its exact arithmetic counts into an all-even asymptotic remainder smaller than the R020C main term requires further estimates on prime-factor progressions and coupled source/cofactor phases. A finite sample or its leading count alone is insufficient to guarantee uniform strictness.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0013, GBC-R022-0015
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0018: R022 finite direct CRT cofactor capacity audit
**Introduced:** R022 | **Kind:** BOUNDED_ARITHMETIC_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Primary computation covers 113 targets through E=1200000, validates H5wheel upper and H6raw upper and exact R021 identity, with 4 strict partial-credit improvements and 113 positive arithmetic certificates.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0013, GBC-R022-0014
**Sources:** R022-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R022-0019: R022 independent SPF and direct q-slot verification
**Introduced:** R022 | **Kind:** INDEPENDENT_BOUNDED_VALIDATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Separate smallest-prime-factor enumeration and direct odd-q divisibility search, with no modular inversion, reproduces the prime/cofactor populations, B5, restricted credit, raw slots, small-wheel slots on 15 targets through E=1200000.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0018
**Sources:** R022-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R022-0020: R022 million target CRT capacity certificate
**Introduced:** R022 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=1000000, z=100 and cutoff K=150, C2=3728, upper-cofactor fivefold loss=66, H5raw=109, H5wheel(3,5,7)=101 and LB_K=13, yielding C22=3741≤exact signed margin 3794; source sixfold error is 0. Each assertion reproduced by independent direct semiprime/factorization audits.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0014, GBC-R022-0019
**Sources:** R022-PRIMARY, R022-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R022-0021: R022 Lean staging and BC15/BC16 typed separation
**Introduced:** R022 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** R022 provides a staged generic cofactor CRT module; host Lean compilation is unverified. Native BC15/BC16 first-tail-owner cells are distinct from raw R022 q progression candidates; prime-self exceptions and physical parity/midpoint guards require explicit proof of membership equivalence before any native theorem can be promoted.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0003, GBC-R022-0015, GBC-R021-0021
**Sources:** R022-LEAN
**Native Lean:** 
**Notes:** 

### GBC-R022-0022: R023 coupled low-conductor phase and explicit analytic uniform margin objective
**Introduced:** R022 | **Kind:** OPEN_GLOBAL_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: prove an independently valid all-large-even source-floor/cofactor-capacity bound such as C22(E,K(E))>0 with explicit E0 and K(E) (or another rigorous independent certificate), controlling prime/cofactor AP signed discrepancy. Verify E<E0 independently and compile native Lean theorems; retain bounded counterexamples.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0017, GBC-R022-0020, GBC-R022-0021
**Sources:** R022-MATH
**Native Lean:** 
**Notes:** 

### GBC-R022-0023: Selected cofactor collision credit increases monotonically with factor cutoff
**Introduced:** R022 | **Kind:** UNIVERSAL_MONOTONICITY_WITH_BOUNDED_REGRESSION | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For z≤K1≤K2, the subset of upper rough semiprime pairs with smaller prime factor p≤K1 is contained in that with p≤K2. Every high-collision credit C(m−1,4) is nonnegative; consequently LB_K and the R022 lower certificate C22(E,K)=C2+LB_K are monotone in K. Four independent bounded cutoff paths were checked, including E=1000000 credits 6 at K110, 13 at K150, 25 at K200 and complete loss 66 at K999.
**Scope:** Even E=2M≥6, z=max(2,floor(E^(1/3))); R021 lower prime-source A and upper ordered rough-semiprime B; active odd small-prime screen, all physical intervals and prime-self corrections retained.
**Derivation / proof obligation:** Elementary integer congruence and signed counting proof as in R022 handoff; staged native Lean proof requires host compilation.
**Dependencies:** GBC-R022-0014, GBC-R022-0019
**Sources:** R022-MATH, R022-CUTOFF
**Native Lean:** 
**Notes:** 

### GBC-R023-0001: Cubic cofactor absolute size from smaller prime owner
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Because z=floor(E^(1/3)), E<(z+1)^3 and p>z, for every physical upper b=pq≤E−3 we have q≤(E−3)/p<(z+1)^2. Moreover q≥p≥z+1 and q is odd by the carrier parity.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R022-0004, GBC-R022-0005
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0002: Composite cofactor has a small prime divisor under cubic guard
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For integer q with z<q<(z+1)^2, if q is composite then q=ab with 1<a≤b and a≤sqrt(q)<z+1, hence a has a prime divisor r≤z. This implication holds for every E and every upper cofactor q on the R022 physical carrier.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0001
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0003: Exact cubic rough-cofactor primality equivalence
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For upper odd cofactor q≥p>z and q<(z+1)^2: q is prime iff no prime r≤z divides q. Thus a full small-prime wheel determines cofactor q primality exactly on the entire physical CRT interval, independently of the lower endpoint E−pq being prime.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0001, GBC-R023-0002, GBC-R022-0003
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0004: Exact ordered semiprime population as modular cofactor sieve
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** With p an odd prime >z and q in [max(p,ceil(M/p)),floor((E−3)/p)], full screening by all primes≤z selects exactly the prime q. Hence all upper rough semiprime (p,q) members of R021 B can be enumerated by p primality plus q congruence/divisibility alone. The lower complement is never tested for Goldbach primality.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0003, GBC-R022-0004
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0005: Fivefold CRT union deduplicated by physical owner pair
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Let C5 be the union of odd physical q slots for all five-element active D and p prime>z with d_D|E−pq. A physical ordered pair (p,q) occurs once in the union, although it may satisfy multiple D; with m(E−pq) active divisors it lies in exactly C(m,5) labeled fivefold intersections.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0004, GBC-R022-0005, GBC-R022-0007
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0006: Exact combinatorial fivefold multiplicity collapse
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For m≥5, C(m,5)=C(m−1,4)+C(m−1,5). Summing on deduplicated physical CRT candidate cells shows the labeled raw-fivefold slot count exceeds the coalesced cofactor-loss weighted count by exactly Σ_{candidate m≥5}C(m−1,5), an independently computable sixth-overlap correction.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0005, GBC-R022-0010
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0007: Cofactor upper envelope from unprimalized distinct slots
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Given any selected small-wheel W0⊆{r prime≤z}, let H_coalesced(W0)=Σ_{(p,q) in C5:q not divisible by r∈W0}C(m(E−pq)−1,4). Every true upper cofactor prime q>z survives; thus 0≤LB≤H_coalesced(W0)≤H5wheel(W0)≤H5raw, with H5wheel the labeled fifth moment raw-slot upper. This is universal and needs no prime-in-AP estimates.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0005, GBC-R023-0006, GBC-R022-0009
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0008: Cofactor upper envelope monotonic with wheel inclusion
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** If W0⊆W1⊆{prime r≤z}, then H_coalesced(W1)≤H_coalesced(W0). All corrected cells are nonnegative and exclusions only remove composite q candidates. This holds for all physical CRT intervals and positive multiplicity weights.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0007
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0009: Full cubic wheel equals exact fivefold cofactor loss
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For W0 containing every prime r≤z, the coalesced candidate q values are prime by R023-0003. Thus H_coalesced(W0)=LB=Σ_{p≤q prime>z,M≤pq≤E−3}C(m(E−pq)−1,4)_{m≥5}. The equality uses only q modular screening, not a Goldbach witness test.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0003, GBC-R023-0004, GBC-R023-0007
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0010: R023 exact source-cofactor bracket
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** R021 supplies exact signed S−U=C2+LA+LB with LA,LB≥0. Using the modular full-wheel equality from R023-0009, the all-E identities are C23=C2+H_coalesced(full z wheel)=S−U−LA and C23≤S−U≤C23+H6raw, where H6raw is R022 source-sixfold odd-slot upper. C23>0 suffices for Goldbach at the target, while its universal strict positivity is OPEN.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0009, GBC-R022-0012, GBC-R022-0013
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0011: Sparse conductor single-slot exact interval rule
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** For odd fivefold modulus d and p>z prime, the valid odd q progression has period 2d. If its physical interval [Qlo,Qhi] has Qhi−Qlo<2d, the progression contains at most one q; this cell needs one residue and a small-prime wheel test, not a uniform prime-in-AP asymptotic.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0005, GBC-R022-0011
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0012: Uniform cubic cofactor progression interval ceiling
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Every physical q interval lies inside [z+1,(z+1)^2), hence has span strictly smaller than (z+1)^2. Consequently 2d≥(z+1)^2 is a sufficient condition for at most one odd q in each fivefold CRT residue class, regardless of E mod d.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0001, GBC-R023-0011
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0013: Uniform singleton stopping range through E 5177716
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** If at least five active odd primes exist, their fivefold modulus d≥3·5·7·11·13=15015. For E≤5,177,716, z≤172 so (z+1)^2≤173²=29929<2·15015=30030. Therefore every possible fivefold physical CRT cofactor progression in this entire finite E range is singleton or empty.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0012, GBC-R022-0006
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0014: Target-specific minimum-fivefold-product singleton condition
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Let d5min(E) be the product of the five smallest active odd primes≤z, or undefined if fewer than five. If d5min exists and 2*d5min≥(z+1)^2, all fivefold cofactor CRT physical progressions are singleton or empty; if fewer than five active primes, all fivefold losses vanish. This condition is arithmetically checkable from E and its small-prime residues.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0012, GBC-R023-0013
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0015: Target-specific sixth-source-collision zero criterion
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Let d6min(E) be the product of the six smallest active primes or undefined for fewer than six. For lower-prime source a with z<a≤M, its complement x=E−a≤E−z−1. A sixfold active collision requires d6min≤x; therefore d6min>E−z−1 (or fewer than six active primes) forces LA=0 identically, independently of lower-source primality.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0010, GBC-R022-0012
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0016: Uniform sixth-source-collision zero range E≤255255
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** The least possible product of six distinct odd primes is 3·5·7·11·13·17=255255. For E≤255255 and z≥2, all lower-source complements obey E−a≤E−z−1<255255, so no sixfold active collision occurs and LA=0 for every even E in this range.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0015
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0017: Conditional exact signed exchange when source-sixfold collision excluded
**Introduced:** R023 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** ARITHMETIC_DERIVED_LEAN_UNCOMPILED
**Statement:** Whenever the d6min condition of R023-0015 holds, LA=0 and the exact modular full-wheel certificate satisfies C23(E)=S_z(E)−U_z(E). This applies uniformly to E≤255255 and at further targets with sufficiently large active sixfold product, without establishing C23(E)>0 by itself.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0009, GBC-R023-0010, GBC-R023-0015, GBC-R023-0016
**Sources:** R023-MATH
**Native Lean:** 
**Notes:** 

### GBC-R023-0018: Independent finite audit of cubic cofactor CRT completion
**Introduced:** R023 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Primary calculations check 119 even targets through 10000002, including 6 large stress targets, all upper envelopes, fivefold dedup and full-wheel exact cofactor loss. 113 of the 113 targets with inherited R021 source baseline have positive C23.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0007, GBC-R023-0009, GBC-R023-0010
**Sources:** R023-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R023-0019: Independent cofactor cube and CRT direct odd-q audit
**Introduced:** R023 | **Kind:** INDEPENDENT_BOUNDED_VALIDATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** The separate direct q/divisibility oracle checked 20 targets through 6006002, 3773 cofactor rough→prime cases and full agreement with CRT envelopes and loss totals; the independent implementation makes no modular inverse calls.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0003, GBC-R023-0018
**Sources:** R023-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R023-0020: R023 conductor and source-sixfold finite stopping audit
**Introduced:** R023 | **Kind:** FINITE_EMPIRICAL_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Among 119 targets the sufficient fivefold singleton condition applied to 118, with no observed multislot progressions; the d6min source-sixfold-zero condition applied to 112 and matched all source-loss audit fields where supplied.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0013, GBC-R023-0014, GBC-R023-0015
**Sources:** R023-SPARSE
**Native Lean:** 
**Notes:** 

### GBC-R023-0021: R023 stress example CRT capacity improvement at E6006002
**Introduced:** R023 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** For E=6006002, cubic z=181: raw fifth-moment CRT slots=5259; de-duplicated raw weighted upper=5110; 3/5/7 wheel upper=4039; extended 3/5/7/11/13/17/19 wheel upper=3262; full cubic wheel exact cofactor LB=2276. These numbers describe the upper-semiprime high-collision population, not the complete Goldbach margin.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0007, GBC-R023-0009, GBC-R023-0018
**Sources:** R023-PRIMARY, R023-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R023-0022: R023 cubic cofactor source/exchange numeric example at E1000000
**Introduced:** R023 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** For E=1000000,z=100, the R021 base C2=3728. The full cubic cofactor wheel recovers exact LB=66 by modular q screening and yields C23=3794; the exact source sixfold audit is LA=0 and signed S−U=3794. The restricted K=150 credit remains R022 C22=3741, and the 3/5/7 coalesced upper=101.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0010, GBC-R023-0017, GBC-R023-0018
**Sources:** R023-PRIMARY, R022-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R023-0023: R023 native Lean typed cubic wheel proof pending
**Introduced:** R023 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** The R023 staged Lean definitions distinguish raw q arithmetic progressions, genuine q prime via the complete ≤z wheel, first p owner, H5 physical windows, prime-self exemptions and BC15/BC16 base-first-tail predicates. Generic cubic cofactor lemma and signed cofactor ledger need host compilation and permitted-axiom audit; no R023 kernel acceptance is asserted.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0003, GBC-R023-0009, GBC-R023-0010, GBC-R022-0021
**Sources:** R023-LEAN
**Native Lean:** 
**Notes:** 

### GBC-R023-0024: R024 independent growing-source margin and small-conductor analytic objective
**Introduced:** R023 | **Kind:** OPEN_UNIFORM_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: prove an independently quantitative all-large-even positive inequality C23(E)>0 (or another certified source/cofactor lower bound), including prime-source distribution in coupled modulus classes, sixfold source loss control and conductor phase remainders, plus bounded verification and native Lean replay. Cubic q wheel completion only removes upper-cofactor primality ambiguity; it is not a Goldbach proof.
**Scope:** Even E=2M≥6; z=max(2,⌊E^(1/3)⌋), upper rough b=pq with p,q odd, p>z prime, p≤q, M≤pq≤E−3; paired active small-prime set R(E,z).
**Derivation / proof obligation:** Elementary divisibility and finite CRT counting proof in R023 handoff; native Lean kernel compilation and source-exact BC15/BC16 bridge pending.
**Dependencies:** GBC-R023-0010, GBC-R023-0021, GBC-R023-0023
**Sources:** R023-MATH, R023-SPARSE
**Native Lean:** 
**Notes:** 

### GBC-R024-0001: Sixfold source event lives on unscreened lower-prime pool
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** R021 lower-source sixth error LA is counted on unscreened lower primes a with z<a≤M; these a typically have upper E−a struck by small active primes and so are absent from proper-screened source S. The two carriers are distinct.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R021-0006, GBC-R023-0015
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0002: Six active primes produce an odd source CRT modulus
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For a six-element subset D of distinct active odd primes, d=product D is odd and coprime to E, and incidence on lower source a is equivalent to d | E−a. The r|E exclusion is preserved.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0001, GBC-R022-0012
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0003: Exact source sixfold k progression parity
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For E even and d odd, a=E−k*d is odd iff k is odd. Every admissible source incidence is thus an arithmetic progression in odd k with step 2, or equivalently in a with step 2d.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0002
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0004: Exact source sixfold physical k interval
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** The source physical guard z<a≤M is equivalent to ceil(M/d)≤k≤floor((E−z−1)/d), with k positive odd, for a=E−kd. Empty ranges contribute zero. This uses the exact midpoint, not a symmetric surrogate.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0003
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0005: Sixfold raw CRT source-slot upper moment
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each six-active subset D with d≤E−z−1, let slots_D count odd integers k in the exact clipped interval. Then A6=Σ_D #prime sources in that progression ≤Σ_D slots_D. R021 LA≤A6, so the raw slot sum independently upper-bounds the source-sixfold loss.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0004, GBC-R022-0012
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0006: Deduplicated physical source CRT coordinate
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** One prime source a can satisfy several six-active D labels. Deduplicating by the physical a before attaching its full active multiplicity yields one owner coordinate per source; no cross-D duplicate can be treated as a distinct prime source.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0004, GBC-R024-0005
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0007: Source-only prime certification on CRT coordinates
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each enumerated physical a, checking Nat.Prime(a) uses a alone and does not inspect primality of E−a. Its full active hit multiplicity m_E(a) depends only on small-prime divisibility of E−a and E. This is independent of a Goldbach witness test.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0006
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0008: Sixfold prime-source error exact binomial weight
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** At a prime source a with m=m_E(a)≥6, the R021 sixth source signed error is binom(m−1,5). The full source-error LA is the sum of these weights over distinct eligible lower prime sources; each is nonnegative.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0001, GBC-R024-0007, GBC-R021-0006
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0009: Restricted sixfold event-prime cutoff yields lower credit
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For z≥K≥3, let A_K be the deduplicated prime source a admitted by at least one six-active subset D with max(D)≤K. Define LA_K=Σ_{a∈A_K}binom(m_E(a)−1,5). Then 0≤LA_K≤LA on every target, without any paired Goldbach primality test.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0008
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0010: Restricted source sixfold CRT credit monotonicity
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If K1≤K2≤z, then A_K1⊆A_K2 and LA_K1≤LA_K2 by nonnegative physical site weights.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0009
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0011: Full event-prime cutoff recovers source loss
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Taking K=z includes every active six-subset and hence every prime source with m_E(a)≥6. Therefore LA_z=LA exactly for every even target; this is a source-only arithmetic census, not a universal positivity assertion.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0008, GBC-R024-0009
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0012: R024 additive source-error Goldbach lower certificate
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** R023 exact exchange gives S−U=C23+LA. Hence C24(E,K):=C23(E)+LA_K(E) satisfies C23≤C24≤S−U≤G for all E with valid R023 baseline C23. Strict C24>0 certifies a prime pair.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0009, GBC-R024-0011, GBC-R023-0010
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0013: R024 source sixfold odd progression singleton guard
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If 2d≥M−z−1, an odd k progression of step 2d produces at most one admissible physical source a∈(z,M]. A populated single-slot cell can be certified by exactly one candidate a, preserving primality and proper-source exceptions.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0004
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0014: Uniform sixfold source singleton range through 1021020
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Every six-distinct-active-prime modulus d≥3·5·7·11·13·17=255255. For even E≤1021020, M≤510510 and z≥2, hence 2d>M−z−1. Every sixfold source CRT cell contains at most one odd physical candidate. This extends the R023 source-zero range E≤255255 to a singleton range.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0013, GBC-R023-0016
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0015: Screened partial lower source interval definition
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For fixed 0≤τ<1, let S_τ(E) be lower primes a≥max(3,ceil(τM)) in the actual proper-prefix screened source carrier S(E). This is a physical subset S_τ⊆S and is evaluated without querying primality of the complementary E−a.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0001, GBC-R019C-0006
**Sources:** R024-INTERVAL
**Native Lean:** 
**Notes:** 

### GBC-R024-0016: Full cofactor capacity remains independent of source truncation
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For any τ, retain the entire upper rough-semiprime physical capacity U(E) from R019C. It is counted via unique upper factors p,q>z, p≤q, M≤pq≤E−3 and lower proper-prefix screen, without a prime-lower complement predicate.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0015, GBC-R019C-0007
**Sources:** R024-INTERVAL
**Native Lean:** 
**Notes:** 

### GBC-R024-0017: Partial source interval versus entire cofactor capacity lower certificate
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** C24,τ(E):=|S_τ(E)|−|U(E)| ≤ |S(E)|−|U(E)|=|PP|-|SS|≤G(E). Strict positivity for a specified E certifies Goldbach; this theorem is universally conditional and invokes no paired-prime oracle in C24,τ.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0015, GBC-R024-0016, GBC-R019C-0009, GBC-R019C-0010
**Sources:** R024-INTERVAL
**Native Lean:** 
**Notes:** 

### GBC-R024-0018: Partial source interval inclusion monotonicity
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For 0≤τ1≤τ2<1, S_τ2⊆S_τ1 and consequently C24,τ2(E)≤C24,τ1(E). Shorter source intervals give no larger signed certificate when U remains complete.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0017
**Sources:** R024-INTERVAL
**Native Lean:** 
**Notes:** 

### GBC-R024-0019: PNT fixed interval prime-source pool asymptotic
**Introduced:** R024 | **Kind:** UNCONDITIONAL_CLASSICAL_NUMBER_THEORY | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For any fixed 0<τ<1, the unscreened prime pool P_τ(E)={prime a:ceil(τM)≤a≤M} obeys P_τ=(1−τ+o(1))*M/log E as E→∞, since E^(1/3)=o(M) and PNT counts primes on a fixed proportion of [0,M].
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0015, GBC-R020C-0009
**Sources:** R024-ASYMPTOTIC
**Native Lean:** 
**Notes:** 

### GBC-R024-0020: Sharp unfiltered source interval versus semiprime critical fraction
**Introduced:** R024 | **Kind:** UNCONDITIONAL_CLASSICAL_NUMBER_THEORY | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** R020C gives T=(log 2+o(1))*M/log E. Hence P_τ−T=(1−τ−log 2+o(1))*M/log E. The sign threshold is τ*=1−log2≈0.3068528194400547. This concerns UNSCREENED source/cofactor pools and leaves coupled residue-phase discrepancy separate.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0019, GBC-R020C-0009
**Sources:** R024-ASYMPTOTIC
**Native Lean:** 
**Notes:** 

### GBC-R024-0021: Quarter source interval has positive unfiltered main term
**Introduced:** R024 | **Kind:** UNCONDITIONAL_MAIN_TERM_ASYMPTOTIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** At τ=1/4, leading unfiltered coefficient is 3/4−log2≈0.05685281944>0. Combining with the inherited uniform α lower factor gives a positive common-wave main-term lower coefficient ≈0.12643639*M/(log E)^2; independent coupled phase error control remains necessary.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0020, GBC-R020C-0010, GBC-R020C-0011
**Sources:** R024-ASYMPTOTIC
**Native Lean:** 
**Notes:** 

### GBC-R024-0022: One-third interval eventually has negative unfiltered leading comparison
**Introduced:** R024 | **Kind:** UNCONDITIONAL_NEGATIVE_MAIN_TERM_COUNTERCASE | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** At τ=1/3, leading unfiltered coefficient 2/3−log2≈−0.02648051389. Consequently P_(1/3)−T<0 for all sufficiently large even E. Finite positive screened C24,1/3 examples do not make this an eventually positive unfiltered-main-term policy.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0020
**Sources:** R024-ASYMPTOTIC
**Native Lean:** 
**Notes:** 

### GBC-R024-0023: Partial-source coupled phase discrepancy exact decomposition
**Introduced:** R024 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let α be R020C common residue mean, Pτ unfiltered interval source primes, U0 strict upper capacity, and T unscreened semiprimes. Put ετ=(Sτ−αPτ)−(U0−αT). When τM>z, Sτ−U=α(Pτ−T)+ετ−u, with u the exact lower prime-self capacity boundary. This is an equality, not an error estimate.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0015, GBC-R024-0016, GBC-R024-0020, GBC-R020C-0002, GBC-R020C-0005
**Sources:** R024-ASYMPTOTIC
**Native Lean:** 
**Notes:** 

### GBC-R024-0024: Full-source margin provides greater analytic leading slack
**Introduced:** R024 | **Kind:** COMPARATIVE_ASYMPTOTIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** The inherited full-source common-wave main coefficient ≈0.68241756 exceeds the quarter-source coefficient ≈0.12643639. Either route requires an independent one-sided bound on its own coupled phase ε; the quarter policy is a valid diagnostic with a stricter quantitative error budget.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0021, GBC-R024-0023, GBC-R020C-0011
**Sources:** R024-ASYMPTOTIC
**Native Lean:** 
**Notes:** 

### GBC-R024-0025: R024 primary bounded sixfold source CRT audit
**Introduced:** R024 | **Kind:** BOUNDED_ARITHMETIC_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** A source-only CRT generator checked 119 inherited R023 targets and 179 cutoff configurations up to E=10000002; six large stress targets have exact full L_A losses (5,60,130,49,340,52). Cutoff monotonicity and all inherited C23 comparison guards passed.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0012, GBC-R024-0014
**Sources:** R024-CRT
**Native Lean:** 
**Notes:** 

### GBC-R024-0026: R024 full cofactor upper vs truncated prime-source finite audit
**Introduced:** R024 | **Kind:** BOUNDED_ARITHMETIC_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** On 14 selected E≥10000 targets through 10000002, 98 interval configurations compared an independently counted prime source subset against FULL U. τ=1/4 positive 14/14, τ=1/3 positive 14/14, τ=2/5 positive 9/14, τ=1/2 positive 0/14.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0017, GBC-R024-0018
**Sources:** R024-INTERVAL
**Native Lean:** 
**Notes:** 

### GBC-R024-0027: Independent R024 SPF species and source-sixfold replay
**Introduced:** R024 | **Kind:** INDEPENDENT_FINITE_VALIDATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** A separate least-prime-factor implementation reconstructed 14 source/cofactor populations and 98 truncation certificates, verified 14 S−U=PP−SS identities, and independently reproduced 14 full sixth-order source errors. Paired-prime checks occur only in this validation, not certificate construction.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0025, GBC-R024-0026
**Sources:** R024-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R024-0028: E6006002 source-cofactor noncircular finite certificate
**Introduced:** R024 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=6006002,z=181, the finite physical source population is S=32106; the entire upper rough-semiprime capacity is U=18357. Their difference 13749 is strictly positive, certified without testing paired upper primality of source primes. The independent oracle finds PP=19544 and SS=5795, confirming the exchange; full sixth source loss is 340.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0025, GBC-R024-0027
**Sources:** R024-INTERVAL, R024-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R024-0029: R024 Lean/native carrier bridge staged, host replay pending
**Introduced:** R024 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** R024 definitions preserve odd physical source, source-only sixfold incidences, proper-prime-self guards and full semiprime capacity; the actual BC15/BC16 source-first-owner and native H5 window carrier maps remain proof obligations. No R024 Lean compilation was performed; no host-accepted status is assigned.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0012, GBC-R024-0017, GBC-R024-0023
**Sources:** R024-LEAN, R023-LEAN
**Native Lean:** 
**Notes:** 

### GBC-R024-0030: R025 all-target coupled conductor-discrepancy target
**Introduced:** R024 | **Kind:** OPEN_UNIFORM_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: prove a uniform one-sided coupled phase-discrepancy bound smaller than the positive full-source coefficient ≈0.68241756*M/log²E (including self boundaries), or an alternate independent all-even positive source-capacity inequality, then certify the finite base and compile native Lean. Fixed partial interval τ=1/4 has smaller ≈0.12643639 coefficient and requires stronger error control.
**Scope:** Even E=2M≥6; z=floor(cuberoot E); odd physical lower 3≤a≤M; active primes 3≤r≤z, r∤E; proper divisor and selfprime guards.
**Derivation / proof obligation:** Finite arithmetic proof and typed native BC15/BC16 source-owner carrier transport; new R024 Lean module not host compiled.
**Dependencies:** GBC-R024-0022, GBC-R024-0023, GBC-R024-0024, GBC-R024-0029
**Sources:** R024-ASYMPTOTIC, R024-LEAN
**Native Lean:** 
**Notes:** 

### GBC-R025-0001: R025 fixed prime-source and upper rough-semiprime unscreened carriers
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let A be odd primes z<a≤M; let B be upper odd semiprime values b=pq, z<p≤q, M≤b≤E−3. They are physical arithmetic populations and no paired-prime predicate is used by their definitions.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R020C-0001, GBC-R024-0001
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0002: Resonant prime elimination from conductor wheel
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For r≤z dividing E and every a∈A or b∈B, r∤a and r∤b since each is a unit at these small primes. Thus r∤(E−a) and r∤(E−b). Use the active squarefree conductor wheel W*=product of odd primes r≤z with r∤E.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0001, GBC-R020C-0002
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0003: Exact source and cofactor divisor occupation numbers
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For squarefree conductor d|W*, A_d=#{a∈A:d|(E−a)} and B_d=#{b∈B:d|(E−b)} are finite nonnegative integers. A_1=|A| and B_1=|B|. The upper population remains ordered by unique rough semiprime factorization, including prime squares exactly once.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0002, GBC-R023-0004
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0004: Squarefree Möbius proper-prefix screening identity
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each physical source or cofactor endpoint n which is a unit at W*, sum_{d|W*, d|(E−n)} μ(d) equals 1 if gcd(E−n,W*)=1 and 0 otherwise. This is the identity ∑_{d|gcd(N,W*)}μ(d)=1_{gcd(N,W*)=1}.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0002, GBC-R025-0003
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0005: R025 exact coupled conductor core and self correction
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let core=Σ_{d|W*}μ(d)(A_d−B_d), s/u be the R020C lower-prime and lower-self-capacity corrections. Then S−U=core+s−u=α(P−T)+ε+s−u, with α the common CRT mean and ε the coupled discrepancy.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0004, GBC-R020C-0005
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0006: R025 low-conductor signed difference
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For any integer D≥0 define V_D=Σ_{d|W*,d≤D}μ(d)(A_d−B_d). This uses only individually defined prime-source and upper-semiprime congruence incidences; no Goldbach witness selection is needed.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0003, GBC-R025-0005
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0007: One-sided high-conductor tail capacity
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let H_D=Σ_{d|W*, d>D, μ(d)=−1} A_d + Σ_{d|W*, d>D, μ(d)=+1} B_d. The excluded high-conductor signed contribution R_D=Σ_{d>D}μ(d)(A_d−B_d) satisfies R_D≥−H_D by nonnegativity of every A_d and B_d.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0003, GBC-R025-0006
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0008: Universal coupled conductor Goldbach lower certificate
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Define L25(E,D)=V_D−H_D+s−u. Then L25≤S−U=PP−SS≤PP=G(E) for every admissible E,D. Hence any certified L25(E,D)>0 proves a prime-pair witness for that even E; G(E) remains the physical odd-pair count.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0005, GBC-R025-0006, GBC-R025-0007, GBC-R019C-0006
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0009: Cutoff monotonicity from signed conductor credit increments
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** When D crosses an occupied squarefree conductor d>1, L25 increases exactly by A_d if μ(d)=+1 and by B_d if μ(d)=−1; at d=1 the increment from D=0 is A_1. Thus L25 is nondecreasing in D. The telescoping rule is a finite arithmetic theorem independent of prime distribution.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0006, GBC-R025-0007, GBC-R025-0008
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0010: Complete conductor cutoff recovers exact source-capacity margin
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** All lower-source complements satisfy E−a≤E−z−1, and upper complements satisfy E−b≤M. Thus for D≥E−z−1 every high occupancy A_d,B_d vanishes and L25(E,D)=S−U. A finite first-positive cutoff exists exactly when the true S−U margin is positive.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0008, GBC-R025-0009
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0011: Upper cofactor midpoint conductor support vanishes
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For every b∈B, x=E−b lies in [3,M]. If d>M, then d cannot divide x. Consequently B_d=0 for every conductor d>M, regardless of phase resonance, exponent depth or prime-square subtype.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0001, GBC-R025-0003
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0012: High source conductor singleton physical slot
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For d>M and any a∈A satisfying d|(E−a), the odd quotient k=(E−a)/d is positive and <2; hence k=1, and a=E−d is the only possible source position. Therefore A_d∈{0,1}; it equals 1 precisely when E−d is an admissible lower prime source.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0003, GBC-R025-0011
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0013: Exact one-sided high-sector simplification at midpoint
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For D≥M, H_D is purely odd-Möbius-source charge, H_D=Σ_{d>D,μ(d)=−1} A_d, with each contributing d having at most one admissible prime-source coordinate. The opposite upper-capacity tail is identically zero.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0007, GBC-R025-0011, GBC-R025-0012
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0014: R025 finite cutoff phase statistic D_cert
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Define D_cert(E)=min{D≥1:L25(E,D)>0}, when this set is nonempty. By monotonicity and exact completion, D_cert is defined iff S−U>0. This threshold is distinct from K_min (minimum witness radius) and measures the necessary conductor resolution, not a Goldbach window radius.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0009, GBC-R025-0010
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0015: Fixed conductor-positive criterion is an independently certified target proof
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Any cutoff D with V_D>H_D+u−s yields L25>0. The theorem uses only source-prime incidences A_d, upper-semiprime incidences B_d and explicit self-prime boundary counts; upper primality paired to a source is never tested in this provider.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0008, GBC-R025-0014
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0016: Centered low-conductor density coefficient
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let α_D=Σ_{d|W*,d≤D}μ(d)/φ(d) and ε_D=Σ_{d≤D}μ(d)[A_d−B_d−(P−T)/φ(d)]. Then V_D=α_D(P−T)+ε_D exactly; α_D can be signed for incomplete conductor truncation.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0003, GBC-R025-0006, GBC-R020C-0004
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0017: Exact conductor-centered coupled discrepancy tail
**Introduced:** R025 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** With α=Σ_{d|W*}μ(d)/φ(d), ε=core−α(P−T), one has ε=ε_D+R_D−(α−α_D)(P−T). Therefore ε≥ε_D−H_D−(α−α_D)(P−T), equivalent to the direct certified lower L25 after adding α(P−T)+s−u.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0005, GBC-R025-0007, GBC-R025-0016
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0018: Finite physical coupled tail one-sided charge cannot be replaced with global Cauchy
**Introduced:** R025 | **Kind:** METHOD_AND_CORRECTION_SCOPE | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** The high-conductor charge H_D retains the signs of each source-minus-cofactor event and the physical d≤M upper-cofactor cutoff. The unrestricted primorial Parseval–Cauchy bound is not substituted: it ignores these sign and support cancellations and was quantitatively loose in the inherited R021 tests.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0011, GBC-R025-0013, GBC-R025-0017, GBC-R021-0011
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0019: R025 bounded conductor cutoff grid validation
**Introduced:** R025 | **Kind:** BOUNDED_ARITHMETIC_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Finite audit: 216 even targets through E=10000002, 1484 conductor configurations, 211 positive at D=z², and 216 positive at D=max(1,floor(M/16)); all one-sided inequalities and full-conductor completions passed.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0008, GBC-R025-0013
**Sources:** R025-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R025-0020: R025 independent SPF and divisor-combinations agreement
**Introduced:** R025 | **Kind:** INDEPENDENT_FINITE_VALIDATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** A separate direct-SPF physical semiprime scan and combinations oracle verified 412 conductor lower certificates across 61 targets up to E=6006002, confirming source-self corrections and all exact source-capacity margins.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0019
**Sources:** R025-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R025-0021: First-positive conductor audit and examples
**Introduced:** R025 | **Kind:** BOUNDED_ARITHMETIC_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** On 216 tested targets D_cert is finite and was computed exactly; 211 have D_cert≤z² and 216 have D_cert≤M/16. At E=1000000 D_cert=5133, at E=1200000 it is 629, and at E=6006002 it is 127463.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0014, GBC-R025-0019
**Sources:** R025-MINIMUM
**Native Lean:** 
**Notes:** 

### GBC-R025-0022: R025 centered rational conductor balance replay
**Introduced:** R025 | **Kind:** BOUNDED_ARITHMETIC_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** A separate rational-centering audit verified 28 cases on 14 targets, reproducing α_D, ε_D and the identity between the centered discrepancy bound and L25 with exact fractions (not floating prime-wave averages).
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0016, GBC-R025-0017
**Sources:** R025-CENTERED
**Native Lean:** 
**Notes:** 

### GBC-R025-0023: Explicit E1million partial conductor certificate
**Introduced:** R025 | **Kind:** FINITE_CERTIFIED_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** For E=1000000,z=100, D=10000, L25=978 and the exact source-minus-capacity margin is 3794; D=31250 raises the certificate to 2163. The full proper prime-source population is 8824, while the full upper semiprime capacity is 5030, independently factor-verified.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0008, GBC-R025-0020, GBC-R025-0021
**Sources:** R025-PRIMARY, R025-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R025-0024: Variable conductor cutoff uniform proof remains open
**Introduced:** R025 | **Kind:** OPEN_UNIFORM_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: exhibit explicit D(E) and a proved uniform estimate V_D(E)−H_D(E)+s(E)−u(E)>0 beyond an explicit E0 using independent prime-source and upper-semiprime progression bounds, followed by a finite base; observed D_cert values do not provide an all-target growth law.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0017, GBC-R025-0019, GBC-R025-0021
**Sources:** R025-PRIMARY, R025-CENTERED
**Native Lean:** 
**Notes:** 

### GBC-R025-0025: R025 native Lean signed conductor and BC15 BC16 transport pending
**Introduced:** R025 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** The staged R025 Lean module contains physical owner/self-frontier definitions and signed-truncation interfaces. Native BC15/BC16 source and cofactor carriers, exact μ/φ arithmetic and #print axioms require host compilation; no new theorem from R025 is marked host-accepted.
**Scope:** Every even E=2M≥6, z=floor(cuberoot E), odd source z<a≤M, upper rough semiprime M≤b≤E−3, active primes r≤z with r∤E.
**Derivation / proof obligation:** Finite inclusion-exclusion and physical endpoint proof. Native Lean transport and all-even strict positivity audited separately.
**Dependencies:** GBC-R025-0008, GBC-R025-0012, GBC-R025-0017, GBC-R025-0024
**Sources:** R025-LEAN
**Native Lean:** 
**Notes:** 

### GBC-R026-0001: R026 per-site active-radical squarefree divisor carrier
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For n=E−a with source a∈A, or n=E−b with rough upper semiprime b∈B, let R(n) be the set of distinct active primes r|n and g=∏_{r∈R(n)}r. Every d|g is squarefree, and the signed divisor μ(d) is exactly the parity of its selected active primes.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R025-0002, GBC-R025-0003, GBC-R025-0004
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0002: Pivot-prime Boolean-divisor involution
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** If R(n) is nonempty and r∈R(n) is fixed, the divisor lattice of g decomposes into disjoint pairs {e,re} for e|g/r, with μ(re)=−μ(e) and e coprime to r. This is a canonical involution for each chosen pivot and uses no primality of any Goldbach partner.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0001
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0003: Both-high conductor terms cancel exactly
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For any e|g/r, if e>D then re>D and the μ(e),μ(re) contributions to Σ_{d|g,d>D}μ(d) cancel. If re≤D both lie below the cutoff. Only the range e≤D<re crosses the cutoff.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0002
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0004: Exact pivot-boundary band identity
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For R(n) nonempty, Σ_{d|g,d>D}μ(d)=−Σ_{e|g/r, D/r<e≤D}μ(e), where D/r denotes a strict rational boundary. When R(n) is empty the high-divisor sum is zero for D≥1. This is exact for every D and any chosen pivot r∈R(n).
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0002, GBC-R026-0003
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0005: Finite pivot-boundary negative and positive terms
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For each physical endpoint n and pivot r, define N(n,D,r)=# {e|g/r:D/r<e≤D, μ(e)=+1} and P(n,D,r)=# {e|g/r:D/r<e≤D, μ(e)=−1}. The high Mobius tail is P−N, with both counts nonnegative and computable from endpoint modular divisors.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0004
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0006: Prime-source high-tail lower by even boundary charge
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For A the unscreened prime-source population and a deterministic pivot at each n=E−a having active hits, define Q_A(E,D)=Σ_{a∈A}N(n,D,r(n)). Then the high-conductor source contribution Σ_{d>D}μ(d)A_d is at least −Q_A, since its exact sitewise value is P−N.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0005, GBC-R025-0003
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0007: Semiprime high-tail upper by odd boundary charge
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For B the unscreened upper rough semiprime population, define Q_B(E,D)=Σ_{b∈B}P(E−b,D,r(E−b)). Its high-conductor Mobius contribution Σ_{d>D}μ(d)B_d is at most Q_B, since its exact sitewise value is P−N.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0005, GBC-R025-0003
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0008: R026 boundary charge improves R025 conductor charge
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Set H26=Q_A+Q_B. Each N source band element maps injectively to a negative μ(re) original high source conductor, and each P cofactor band element maps injectively to a positive μ(re) original high semiprime conductor. Hence 0≤H26(E,D)≤H25(E,D).
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0006, GBC-R026-0007, GBC-R025-0007
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0009: Universal strengthened coupled conductor certificate
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Define L26(E,D)=V_D(E)−H26(E,D)+s(E)−u(E). The exact tail identity gives L25(E,D)≤L26(E,D)≤S_z(E)−U_z(E)=PP−SS≤G(E). Any strict L26>0 certifies a Goldbach prime pair at that E.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0008, GBC-R025-0006, GBC-R025-0008, GBC-R019C-0006
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0010: Exact R026 signed-tail reconstruction with favorable omitted credits
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Let P_A be the summed beneficial positive A boundary counts and N_B the summed beneficial negative B boundary counts. Then the exact source-capacity difference equals L26+P_A+N_B. Thus the gap to the true signed margin is a sum of two explicit nonnegative endpoint populations.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0004, GBC-R026-0006, GBC-R026-0007, GBC-R026-0009
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0011: Active-radical D support stopping rule
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For a source or cofactor site with active radical g≤D, every active squarefree divisor lies below D, the pivot boundary band is empty, and the high-conductor tail at that site is exactly zero. This is an arithmetic support criterion, independent of Goldbach witness selection.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0001, GBC-R026-0004
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0012: Upper cofactor tail vanishes beyond midpoint, source can persist
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** When D≥M, every upper-semiprime complement n=E−b lies at most M, so its active radical g≤M≤D and Q_B=0. The lower-source boundary Q_A may remain nonzero until the source conductor support is exhausted at D≥E−z−1.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0011, GBC-R025-0011, GBC-R025-0012
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0013: First-pivot ordered conductor incidence labels
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Choosing the smallest active prime r(n) partitions the physical source/cofactor sites by first pivot. For a boundary e|g/r with e made from active primes >r, the overlap predicate is re|n and no smaller active prime divides n. This produces disjoint, typed joint-conductor cells.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0001, GBC-R026-0005
**Sources:** R026-BOUNDARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0014: Unconditional odd CRT-slot envelope for pivot-boundary charges
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** Drop the prime-source/rough-semiprime and first-pivot exclusion predicates from each joint conductor cell of R026-0013. Each surviving site must have odd complementary n divisible by re and lying in source interval [M,E−z−1] or cofactor interval [3,M]. Thus Q_A/Q_B are bounded by sums of exact counts of odd multiples of re on their respective intervals.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0013, GBC-R025-0012
**Sources:** R026-BOUNDARY, R026-SLOT
**Native Lean:** 
**Notes:** 

### GBC-R026-0015: Progression-slot envelope is materially weaker than filtered source/cofactor charge
**Introduced:** R026 | **Kind:** FINITE_COMPARISON_OF_VALID_UPPERS | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=6006002,z=181,D=z²=32761, an arithmetic odd-slot envelope for the R026 harmful boundary is 97514, while the filtered actual charge is 7623. Both bounds are valid; an asymptotic positive cutoff will require a sharper prime-source/rough-semiprime progression estimate than the bare integer-slot count.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0014
**Sources:** R026-SLOT, R026-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0016: Fixed-cutoff R026 lower is not globally monotone in D
**Introduced:** R026 | **Kind:** EXPLICIT_COUNTEREXAMPLE_TO_MONOTONICITY | **Status:** EXACT_ARITHMETIC_VERIFIED
**Statement:** For E=128, the valid R026 bound equals 3 at D=4 and 1 at D=5 (true source-capacity margin 3). Also E=502, source a=157 and E−a=345 with active strikes 3,5 gives local source credit 0 at D=3 and −1 at D=5. Hence R025 cutoff monotonicity must be retained separately.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0009, GBC-R025-0009
**Sources:** R026-MONO, R026-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0017: A finite-cutoff maximum envelope restores monotonicity
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** For any fixed ordered finite admissible cutoff set T, define L26^max(E,D)=max{L26(E,d):d∈T,1≤d≤D} when nonempty. Then L26^max is nondecreasing in D and still ≤S−U because every candidate L26 is a valid lower bound. This does not assume L26 itself is monotone.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0009, GBC-R026-0016
**Sources:** R026-MONO
**Native Lean:** 
**Notes:** 

### GBC-R026-0018: R026 primary 216-target bounded conductor grid
**Introduced:** R026 | **Kind:** BOUNDED_ARITHMETIC_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** Primary checked 216 even targets and 1268 finite cutoffs; at D=z² positive certificates increased from 211 to 216. The boundary charge sharpened 171 tested configurations, with every exact-tail reconstruction and one-sided inequality satisfied.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0009, GBC-R026-0010
**Sources:** R026-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0019: Independent physical SPF/source-and-cofactor audit
**Introduced:** R026 | **Kind:** INDEPENDENT_FINITE_VERIFICATION | **Status:** BOUNDED_TEST_ONLY
**Statement:** A separate SPF trial factorization and direct physical upper-semiprime scan reproduced 170 cutoff certificates across 31 targets through E=6006002, checking exact Mobius high-tail signs, pivot matching, lower bounds and the true signed source-capacity value.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0009, GBC-R026-0018
**Sources:** R026-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R026-0020: E6006002 z² policy repairs earlier negative margin
**Introduced:** R026 | **Kind:** FINITE_POSITIVE_CERTIFICATE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=6006002,z=181,D=32761, R025 charge 25340 becomes R026 charge 7623 and the certificate improves from −12098 to +5619; independent exact source-capacity margin is 13749. This gives a valid strictly positive finite Goldbach certificate at that target.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0018, GBC-R026-0019
**Sources:** R026-PRIMARY, R026-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R026-0021: E1000000 boundary tightening and quantitative remaining slack
**Introduced:** R026 | **Kind:** FINITE_SIGNED_TAIL_EXAMPLE | **Status:** BOUNDED_TEST_ONLY
**Statement:** At E=1000000,z=100,D=10000, R025 signed-tail charge 2869 becomes R026 charge 1038 and the lower bound increases from +978 to +2809; the exact source-capacity margin is +3794. The residual difference +985 equals favorable omitted source/cofactor boundary terms.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0010, GBC-R026-0019
**Sources:** R026-PRIMARY, R026-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R026-0022: R026 centered conductor representation of the new one-sided epsilon bound
**Introduced:** R026 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** DERIVED_MATHEMATICAL_NOT_LEAN_COMPILED
**Statement:** With the existing α_D,ε_D and α of R025, the R026 coupled Fourier/conductor error lower is ε≥ε_D−H26−(α−α_D)(P−T). This substitutes a proved smaller harmful-tail charge into the exact R025 rational centered identity; additional uniformly quantitative estimates are required for large-E positivity.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0008, GBC-R026-0009, GBC-R025-0016
**Sources:** R026-BOUNDARY, R026-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R026-0023: R026 Lean host formalization and BC15/BC16 physical transport pending
**Introduced:** R026 | **Kind:** OPEN_LEAN_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** The staged R026 Lean interface records the finite pivot-involution and one-sided boundary charge, with R025 native base-safe prime-source/upper-semiprime carriers and prime-self corrections as external parameters. Compilation, exact native BC15/BC16 injection, and #print axioms are deferred to the pinned Lean host.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0004, GBC-R026-0009, GBC-R026-0013
**Sources:** R026-LEAN
**Native Lean:** 
**Notes:** 

### GBC-R026-0024: R027 analytic uniform z² cutoff and prime/cofactor progression goal
**Introduced:** R026 | **Kind:** OPEN_UNIFORM_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: give a target-uniform independent bound for the first-pivot joint conductor source and rough semiprime cells proving L26(E,z²)>0 beyond explicit E0, then verify the base and compile its native consumer. The 216 positive bounded targets, slot-envelope weakness, and R026 cutoff nonmonotonicity are preserved as constraints, not assumed as all-even premises.
**Scope:** Even E=2M≥6, z=floor(cuberoot E), lower odd source primes z<a≤M, upper rough semiprimes M≤b≤E−3, active odd primes r≤z with r∤E, D≥1.
**Derivation / proof obligation:** Finite signed-Mobius divisor argument and physical source/cofactor carrier injection; native host Lean replay pending.
**Dependencies:** GBC-R026-0015, GBC-R026-0017, GBC-R026-0018, GBC-R026-0022, GBC-R026-0023
**Sources:** R026-PRIMARY, R026-SLOT
**Native Lean:** 
**Notes:** 

### GBC-R027-0001: Exact signed active-radical conductor high tail
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** For each separately classified source or rough-semiprime complementary endpoint n, t_D(n)=Σ_{d|g(n), d>D} μ(d), with g(n)=∏{active r:r|n}. The R025 exact coupled margin is S_z−U_z=V_D+Σ_A t_D(E−a)−Σ_B t_D(E−b)+s−u.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R025-0003, GBC-R026-0001
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0002: Least-active-pivot disjoint physical site partition
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** Every complementary endpoint with at least one active strike has a unique least active prime r, hence source and cofactor populations each partition into first-pivot groups A_r and B_r plus zero-hit sites. Sites with zero active hits have t_D=0 for any D≥1.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0001, GBC-R026-0013
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0003: R026 exact paired-band site signed tail
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** For site n with least active pivot r, t_D(n)=−Σ_{e|g(n)/r,D/r<e≤D} μ(e). Write N=#μ(e)=+1 and P=#μ(e)=−1; then t_D=P−N. The integer boundary is strict D/r<e, equivalently D//r<e.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0001, GBC-R026-0004
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0004: Sitewise source harmful charge is the negative part
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** For a source site t=P−N, the smallest nonnegative charged amount C_A making t≥−C_A is C_A=(N−P)_+=max(0,−t). Since max(0,N−P)≤N, it improves R026 source charges at every site.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0003, GBC-R026-0007
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0005: Sitewise upper-semiprime harmful charge is the positive part
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** For a cofactor site t=P−N, the smallest nonnegative charged amount C_B making t≤C_B is C_B=(P−N)_+=max(0,t). Since max(0,P−N)≤P, it improves R026 cofactor charges at every site.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0003, GBC-R026-0007
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0006: R027 sitewise signed lower certificate
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** Let H27site=Σ_A max(0,−t_D)+Σ_B max(0,t_D). Then 0≤H27site≤H26, and L26≤L27site=V_D−H27site+s−u≤S_z−U_z≤weighted Goldbach prime-pair success.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0001, GBC-R027-0004, GBC-R027-0005, GBC-R026-0009
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0007: Exact nonnegative residual of sitewise signed certificate
**Introduced:** R027 | **Kind:** UNIVERSAL_EXACT_RESIDUAL_IDENTITY | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** S_z−U_z−L27site equals Σ_A max(0,t_D(E−a))+Σ_B max(0,−t_D(E−b)), which is nonnegative and depends only on separate arithmetic populations.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0006
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0008: R027 signed first-pivot group totals
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** For each active r let T_A(r)=Σ_{a∈A_r}t_D(E−a), T_B(r)=Σ_{b∈B_r}t_D(E−b). The full high-tail source and cofactor sums decompose as Σ_r T_A(r) and Σ_r T_B(r), since the no-hit sites have zero tail.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0001, GBC-R027-0002
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0009: Positive-part subadditivity across source/cofactor groups
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** For any finite integer family, max(0,−Σ_i t_i)≤Σ_i max(0,−t_i) and max(0,Σ_i t_i)≤Σ_i max(0,t_i). Applied separately to each first-pivot group, net group charges are no larger than summed sitewise charges.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0004, GBC-R027-0005, GBC-R027-0008
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0010: R027 grouped least-pivot harmful charge
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** Define H27grp=Σ_r max(0,−T_A(r))+Σ_r max(0,T_B(r)). Then 0≤H27grp≤H27site≤H26, for every admissible finite cutoff, without any prime-independence assumption.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0009, GBC-R027-0006
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0011: R027 grouped conditional Goldbach certificate
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** Define L27grp=V_D−H27grp+s−u. Universally L25≤L26≤L27site≤L27grp≤S_z−U_z≤Goldbach witness count. For a particular even E, L27grp>0 certifies a prime-pair representation.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0010, GBC-R026-0010
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0012: Exact favorable grouped signed residual identity
**Introduced:** R027 | **Kind:** UNIVERSAL_EXACT_RESIDUAL_IDENTITY | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** The exact missing part S_z−U_z−L27grp equals Σ_r max(0,T_A(r))+Σ_r max(0,−T_B(r)). This identity provides a nonnegative independent cross-check against direct physical source/cofactor counts.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0008, GBC-R027-0010, GBC-R027-0011
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0013: First-pivot congruence and prior-prime exclusion predicates
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** A site n has least active pivot r iff r|n and gcd(n,W_<r)=1, where W_<r is the squarefree product of active primes below r. For an additional squarefree e|W_>r, the event e|n is equivalent to re|n, and the first-pivot guard preserves disjointness of r-classes.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0002, GBC-R027-0003
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0014: Exact source/capacity first-pivot joint progression ledger
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** Define N_A(r,e)=#{a∈A:re|(E−a),gcd(E−a,W_<r)=1} and N_B analogously over B. Then T_A(r)=−Σ_{e|W_>r,D/r<e≤D} μ(e)N_A(r,e) and T_B(r)=−Σ_{e|W_>r,D/r<e≤D} μ(e)N_B(r,e), with physical intervals and species guards.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0008, GBC-R027-0013
**Sources:** R027-MATH, R027-GROUP
**Native Lean:** 
**Notes:** 

### GBC-R027-0015: Number of first-pivot signed groups bounded by active prime count
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** The group ledger has at most π(z) nonzero source groups and π(z) nonzero upper-cofactor groups, one for each active prime r≤z with r∤E. This reduces the target uniformity problem to a collection of signed prime/cofactor progression totals rather than individual collision-site charges.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0002, GBC-R027-0014
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0016: Exact prime-self correction and physical coordinate preserved
**Introduced:** R027 | **Kind:** UNIVERSAL_ELEMENTARY_ARITHMETIC | **Status:** MATHEMATICAL_DERIVATION_HOST_LEAN_PENDING
**Statement:** All R027 bounds inherit R020C/R025 actual physical source a∈(z,M], upper rough b=pq∈[M,E−3], distinct source and cofactor endpoint roles and the fixed corrections s(E),u(E). A raw CRT slot, integer divisor and generic source cannot be silently treated as a Goldbach prime pair.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0001, GBC-R027-0011, GBC-R025-0012
**Sources:** R027-MATH
**Native Lean:** 
**Notes:** 

### GBC-R027-0017: R027 sitewise finite 216-target audit
**Introduced:** R027 | **Kind:** BOUNDED_COMPUTATIONAL_VERIFICATION | **Status:** FINITE_TEST_GRID_PASSED
**Statement:** The primary sitewise test checked 216 even targets and 431 cutoff configurations with all parent R026 lower and exact population margins matching, 8 improvements, and 216 strictly positive D=z² certificates; maximal gain 675.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0006, GBC-R027-0007
**Sources:** R027-PRIMARY
**Native Lean:** 
**Notes:** 

### GBC-R027-0018: R027 first-pivot group finite 216-target audit
**Introduced:** R027 | **Kind:** BOUNDED_COMPUTATIONAL_VERIFICATION | **Status:** FINITE_TEST_GRID_PASSED
**Statement:** The grouped audit checked 216 targets and 431 policies, improving 24 cutoffs over R026 and 24 over R027 sitewise, with 216 positive D=z² certificates and maximal group extra gain 5491.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0011, GBC-R027-0012
**Sources:** R027-GROUP
**Native Lean:** 
**Notes:** 

### GBC-R027-0019: Independent direct SPF and squarefree subset oracle
**Introduced:** R027 | **Kind:** INDEPENDENT_FINITE_VERIFICATION | **Status:** FINITE_TEST_GRID_PASSED
**Statement:** An independently programmed SPF and physical odd upper-semiprime scan reconstructed 61 signed sitewise and grouped certificates across 31 targets through E=10000002, including all parent charge/margin fields compared. No CRT inversion or Goldbach-pair lookup was used.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0017, GBC-R027-0018
**Sources:** R027-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R027-0020: R027 strict improvement at E1000000
**Introduced:** R027 | **Kind:** FINITE_CERTIFICATE_EXAMPLE | **Status:** FINITE_TEST_GRID_PASSED
**Statement:** At E=1000000, z=100,D=10000, R026 lower 2809, R027 sitewise 2825 and grouped 3262, while separate independent exact source-capacity margin is 3794; the grouped credit is +453 over R026.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0017, GBC-R027-0018, GBC-R027-0019
**Sources:** R027-PRIMARY, R027-GROUP, R027-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R027-0021: R027 strict improvement at E6006002
**Introduced:** R027 | **Kind:** FINITE_CERTIFICATE_EXAMPLE | **Status:** FINITE_TEST_GRID_PASSED
**Statement:** At E=6006002,z=181,D=32761, R026 lower 5619, sitewise 6294 and grouped 10059; exact source-capacity difference 13749. The grouped certificate gains 4440 over R026 without looking up Goldbach witnesses.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0019, GBC-R027-0020
**Sources:** R027-PRIMARY, R027-GROUP, R027-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R027-0022: R027 strict improvement at E10000002
**Introduced:** R027 | **Kind:** FINITE_CERTIFICATE_EXAMPLE | **Status:** FINITE_TEST_GRID_PASSED
**Statement:** At E=10000002,z=215,D=46225, R026 lower 29827, sitewise 30318 and grouped 35809, versus independently reconstructed exact source-capacity margin 40845.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0019, GBC-R027-0021
**Sources:** R027-PRIMARY, R027-GROUP, R027-INDEPENDENT
**Native Lean:** 
**Notes:** 

### GBC-R027-0023: R027 Lean and native BC15/BC16 carriage obligation
**Introduced:** R027 | **Kind:** OPEN_LEAN_HOST_INTEGRATION | **Status:** STAGED_UNCOMPILED
**Statement:** The isolated R027 Lean draft defines signed tail and the two sitewise charge functions with elementary integer order proofs. It is not host compiled; higher group Finset, pivot CRT first-owner transport, H5/H8 clipping and BC15/BC16 source/rough-cofactor native injection require compilation and axiom audit in the pinned host.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0011, GBC-R027-0014
**Sources:** R027-LEAN
**Native Lean:** 
**Notes:** 

### GBC-R027-0024: R028 uniform signed-group prime progression estimate goal
**Introduced:** R027 | **Kind:** OPEN_UNIFORM_ANALYTIC_CLOSURE | **Status:** OPEN_UNPROVED
**Statement:** OPEN: establish an independently verified uniform lower bound V_{z²}+s−u>Σ_r[max(0,−T_A(r))+max(0,T_B(r))] for all sufficiently large even E, or an alternate provably sufficient cutoff. The 216 bounded positive cases and exact group identity do not determine a global E0.
**Scope:** Even E=2M≥6; z=⌊E^(1/3)⌋; R025 source primes z<a≤M and upper rough semiprimes b=pq∈[M,E−3]; active odd r≤z, r∤E; integer cutoff D≥1; proper prime-self s(E),u(E).
**Derivation / proof obligation:** Prove site/group positive-part inequalities in Lean and type-check the native source/cofactor carrier; uniform strict margin not asserted.
**Dependencies:** GBC-R027-0014, GBC-R027-0015, GBC-R027-0018, GBC-R027-0023
**Sources:** R027-MATH, R027-GROUP
**Native Lean:** 
**Notes:** 

