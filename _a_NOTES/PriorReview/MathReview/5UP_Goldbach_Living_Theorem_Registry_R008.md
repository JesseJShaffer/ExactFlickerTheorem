# 5UP–MUR–Space Living Theorem Registry — R008

**Stage:** full odd physical carrier and native credit reconciliation.

**Parent R007 SHA-256:** `23c12ee22bb24c933f6e9702b93892e372b1fd5191e98d8deafdd9c35a845cc6`  
**R008 SHA-256:** `782ccb675dacebc8064e2dc21bf0753bbfafd4fb862f429bac9c61781d4b884d`  
**Registry:** 237 mathematical and formalization entries; 202 predecessors preserved exactly; 35 R008 additions; 55 source records.

**Formal status:** Source-reviewed / finite-tested mathematics. R008 Lean is uncompiled. C12 is host-accepted in isolated staging; C13 proof repair remains source-prepared in checked LedgerLog. The all-even strict-margin theorem is not proved.

## Mathematical executive result

For E=2M≥6, A={x odd:3≤x≤M}, P={x∈A:prime x}, C=A\P, Ubad={x∈A:composite(E−x)}, and CC=C∩Ubad:

**|Goldbach(E)|=|A|−|C|−|Ubad|+|CC|** (signed integers).

For the proper-prime-self-rescued Prefix T_b containing P, write X_b=T_b∩C, Y_b=T_b∩Ubad, J*_b=X_b∩Y_b:

**|Goldbach(E)|=|T_b|−|X_b|−|Y_b|+|J*_b|.**

If certified Xcap≥|X_b|, Ucap≥|Y_b|, J⊆J*_b, then **|T_b|−Xcap−Ucap+|J|≤|Goldbach(E)|**.

C13 counted J is a guarded subset of double-composite native cells; it is not the complete arithmetic double-semiprime set, and is not additive to an R007 prime-source-only certificate. Native C12 Raw/Q*/K membership bridges remain proof obligations on a shared x=M−R coordinate.

## Current source and audit evidence

- KernelReview S02-08G4: 269/541 legacy source paths; 112/145 Track A paths; Telescope_and_Reductions 16/16. Static source review, not fresh Lean compilation.
- V71 C12 ProofFix1: 17 compiled staged modules, 214 standard-foundation core and 5 consumer axiom reports; installed=false.
- V71 C13 ProofFix1: new source prepared, no accepted host receipt found in checked daily LedgerLog.
- Primary finite audit: 1001 targets; 8008 configurations. Secondary independent factor oracle: 223 midpoints, 892 configurations.

## Complete theorem register (preserved records and new records)

### GBC-MATH-0001 — Even-target countercase predicate

**Introduced:** R001 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** Countercase(E) :⇔ for all p,q∈ℕ, if Prime(p) and Prime(q) then p+q ≠ E.

**Derivation / open obligation:** A countercase is defined solely as the negation of prime-pair existence; not by an estimated capacity.

**Depends on:** none

**Sources:** PR-SYN1, V71-C9

### GBC-MATH-0002 — Canonical odd physical radius domain

**Introduced:** R001 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** R_M={R∈ℕ | R≤M−3 and R≡M−1 (mod 2)}; L_R=M−R; U_R=M+R.

**Derivation / open obligation:** The parity condition ensures both endpoints are odd; R≥0 and R≤M−3 ensure endpoints≥3.

**Depends on:** none

**Sources:** PR-SYN1, PR-V69, KR-C7

### GBC-MATH-0003 — Midpoint sum and physical parity

**Introduced:** R001 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** For R∈R_M: L_R+U_R=2M, 3≤L_R≤M≤U_R≤2M−3; L_R and U_R are odd.

**Derivation / open obligation:** Substitute L_R=M−R and U_R=M+R, then use radius bound and parity.

**Depends on:** GBC-MATH-0002

**Sources:** PR-SYN1, PR-V69

### GBC-MATH-0004 — Odd prime-pair physical bijection

**Introduced:** R001 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** {R∈R_M | Prime(L_R)∧Prime(U_R)} ↔ {(p,q) | Prime(p)∧Prime(q)∧3≤p≤q∧p+q=E}.

**Derivation / open obligation:** Forward sends R to (M−R,M+R); reverse maps ordered pair to R=M−p; parity and bounds follow from odd primes.

**Depends on:** GBC-MATH-0002, GBC-MATH-0003

**Sources:** PR-SYN1, PR-V69, V71-C9

### GBC-MATH-0005 — Physical witness and blocked partition

**Introduced:** R001 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** G_M={R∈R_M | Prime(L_R)∧Prime(U_R)}; B_M={R∈R_M | ¬(Prime(L_R)∧Prime(U_R))}.

**Derivation / open obligation:** Both sets explicitly use proper physical endpoints; source-prime/self-zero is not a composite obstruction.

**Depends on:** GBC-MATH-0002, GBC-MATH-0003

**Sources:** PR-SYN1, PR-SYN2

### GBC-MATH-0006 — Perfect Anti-Shield is witness emptiness

**Introduced:** R001 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** G_M=∅ ⇔ B_M=R_M ⇔ ∀R∈R_M, ¬(Prime(L_R)∧Prime(U_R)).

**Derivation / open obligation:** The blocked family is exactly the complement of the witness family within R_M.

**Depends on:** GBC-MATH-0005

**Sources:** PR-SYN1, PR-SYN3, PR-V69

### GBC-MATH-0007 — Countercase iff physical total blocking

**Introduced:** R001 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** Countercase(2M) ⇔ G_M=∅ ⇔ B_M=R_M.

**Derivation / open obligation:** Apply the odd-pair bijection, noting any prime pair of E≥6 must be odd: a pair with 2 implies the other is even ≥4 and not prime.

**Depends on:** GBC-MATH-0001, GBC-MATH-0004, GBC-MATH-0006

**Sources:** V71-C9, PR-SYN1

### GBC-MATH-0008 — Physical partition cardinal balance

**Introduced:** R001 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** |G_M|+|B_M|=|R_M|; |R_M|=floor((M−1)/2).

**Derivation / open obligation:** G and B are a disjoint finite partition; count the parity-constrained integers from 0 to M−3.

**Depends on:** GBC-MATH-0002, GBC-MATH-0005

**Sources:** PR-SYN1, PR-V69

### GBC-MATH-0009 — Strict physical capacity equivalence

**Introduced:** R001 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** |B_M|<|R_M| ⇔ |G_M|>0 ⇔ ¬Countercase(2M).

**Derivation / open obligation:** Use finite disjoint partition cardinality, plus countercase-to-witness equivalence.

**Depends on:** GBC-MATH-0007, GBC-MATH-0008

**Sources:** PR-SYN1, PR-SYN2

### GBC-MATH-0010 — Countercase excludes strict obstruction budget

**Introduced:** R001 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** If B_M⊆C⊆R_M and |C|<|R_M|, then ¬Countercase(2M).

**Derivation / open obligation:** Inclusion gives |B_M|≤|C|; the strict budget and theorem GBC-MATH-0009 imply a witness. C must be independently defined.

**Depends on:** GBC-MATH-0009

**Sources:** PR-SYN3, KR-C4

### GBC-MATH-0011 — Base even target four

**Introduced:** R001 | **Type:** FINITE_BASE_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** E=4; M=2 is outside odd physical M≥3 domain.

**Statement:** 4=2+2 with Prime(2), so ¬Countercase(4).

**Derivation / open obligation:** Direct base case; do not enlarge the M≥3 odd radius carrier by fiat.

**Depends on:** GBC-MATH-0001

**Sources:** V71-C9, PR-SYN1

### GBC-MATH-0012 — Global countercase exclusion equivalence

**Introduced:** R001 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** DERIVED_LOGICAL_EQUIVALENCE

**Domain:** Every even E≥4.

**Statement:** (∀E≥4, Even(E)→¬Countercase(E)) ⇔ (∀E≥4, Even(E)→∃ prime p,q, p+q=E).

**Derivation / open obligation:** Expand the definition of Countercase under classical logic. This is an exact logical equivalence, not a proof of the premise.

**Depends on:** GBC-MATH-0001, GBC-MATH-0011

**Sources:** V71-C9, PR-SYN3

### GBC-MATH-0013 — Native V56 witness equivalence

**Introduced:** R001 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** SOURCE_REPORTED_EXISTING; ADAPTER_NOT_COMPILED

**Domain:** M≥3; native UnitProgression/paired radius conventions.

**Statement:** The native Goldbach witness set is extensionally equivalent to the physical prime-pair radius set with the appropriate endpoint correspondence.

**Derivation / open obligation:** Check actual native radius/source conversion and theorem types before importing. Do not identify the Lean sets by guessed names.

**Depends on:** GBC-MATH-0004, GBC-MATH-0005

**Sources:** PR-V69, KR-C7, V71-C9

### GBC-MATH-0014 — Source/tail physical obstruction balance

**Introduced:** R001 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING

**Domain:** M≥3, legal native cutoff z and same physical carrier.

**Statement:** G(M)+T(M,z)=S(M,z) with S=|v65cBaseSafe M z|, T=|v65cTailLoss M z|, G=|UnitProgression.goldbachSet M|.

**Derivation / open obligation:** Native L1 relation reported in the ProjectReview V69 audit; equality depends on exact same-carrier definitions.

**Depends on:** GBC-MATH-0013

**Sources:** PR-V69, PR-SYN3

### GBC-MATH-0015 — Prefix owner-mass balance

**Introduced:** R001 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN

**Domain:** M≥3 and legal processed odd-prime cutoff z; native TrackA prefix.

**Statement:** remainingOwnerMass M z + |goldbachSet M| = prefixReserve M z.

**Derivation / open obligation:** The source defines prefix reserve independently as a proper prime-filter survivor count and assigns unique first owners; strictness is not automatic.

**Depends on:** GBC-MATH-0013

**Sources:** KR-C1

### GBC-MATH-0016 — Native prefix strict-gap witness condition

**Introduced:** R001 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN

**Domain:** M≥3, native proper-prefix definitions and legal cutoff z.

**Statement:** remainingOwnerMass M z < prefixReserve M z ⇔ |goldbachSet M|>0.

**Derivation / open obligation:** Rearrange GBC-MATH-0015 in natural-number cardinal arithmetic, keeping the underlying proof sources and same frame.

**Depends on:** GBC-MATH-0015

**Sources:** KR-C1, KR-C7

### GBC-MATH-0017 — Bilateral Q-star compensation ledger

**Introduced:** R001 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING

**Domain:** Legal V69/V70 cubically constrained midpoint/cutoff; coherent physical owner layers.

**Statement:** G(M)+H(M,z)+B*(M,z)=|Q*(M,z)|+J(M,z).

**Derivation / open obligation:** Exact bilateral source/first-owner/SS-credit accounting is reported from V69 sources. Do not substitute B111 collision counts for J without an explicit bridge.

**Depends on:** GBC-MATH-0013

**Sources:** PR-V69, PR-SYN3

### GBC-MATH-0018 — Bilateral independent strict-margin certificate

**Introduced:** R001 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** CONDITIONAL_MATHEMATICAL_THEOREM; UNIFORM_PREMISE_OPEN

**Domain:** Legal V69/V70 same midpoint/cutoff; independent bounds q_floor,j_floor,b_cap.

**Statement:** If q_floor≤|Q*|, j_floor≤J, H+B*≤b_cap and q_floor+j_floor≥b_cap+1 then G(M)≥1.

**Derivation / open obligation:** Apply GBC-MATH-0017 and integer inequalities. The certificate floors/caps must not depend circularly on knowing a witness.

**Depends on:** GBC-MATH-0017

**Sources:** PR-V69, V71-C10

### GBC-MATH-0019 — Exact signed target-advance conservation

**Introduced:** R001 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** TRACKF_REGISTERED; TRACKA_STATIC_SOURCE_AUDITED

**Domain:** Finite physical row-index frames; next target E+2; valid frame transport.

**Statement:** |New|+|Lost|=|Old|+|Gained|+|Entrants| where transported populations and entrants are defined explicitly.

**Derivation / open obligation:** Existing Track F ESR6 and TrackA SignedTargetAdvance finite-set accounts use signed equalities; do not assume witnessed gains dominate without independent certificates.

**Depends on:** GBC-MATH-0004

**Sources:** PR-SYN2, KR-C7, PR-INTAKE

### GBC-MATH-0020 — Countercase uniform exclusion remains open

**Introduced:** R001 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_NOT_PROVED

**Domain:** Every M≥3.

**Statement:** Construct an independent, unconditional argument that |G_M|>0 (equivalently B_M≠R_M) for all M≥3.

**Derivation / open obligation:** Neither exact decomposition nor a finite census supplies this universal strict inequality. Candidate routes: native Wave/Prefix/Flicker transfer, signed physical target advance, independent V71 carrier floor and credit.

**Depends on:** GBC-MATH-0007, GBC-MATH-0009, GBC-MATH-0010, GBC-MATH-0018, GBC-MATH-0019

**Sources:** PR-SYN3, PR-V69, PR-REBASE, V71-C10

### GBC-OP-0001 — Full modular-signature grid state

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For X>=0,m>=2: Q_m(X)=X div m, r_m(X)=X mod m, 0<=r_m(X)<m, X=m*Q_m(X)+r_m(X).

**Derivation / open obligation:** Euclidean division uniqueness.

**Depends on:** GBC-MATH-0003

**Sources:** WV-GRID, WV-REF, PR-REBASE

### GBC-OP-0002 — Downward integer-grid step and carry

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** At fixed m>=2: (Q,r) for X->X+1 becomes (Q,r+1) when r<m-1, or (Q+1,0) when r=m-1.

**Derivation / open obligation:** Write X=Qm+r and divide X+1.

**Depends on:** GBC-OP-0001

**Sources:** WV-GRID, WV-REF

### GBC-OP-0003 — Upward integer-grid step and borrow

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For X>0 at fixed m>=2: X->X-1 maps (Q,r) to (Q,r-1) if r>0, or (Q-1,m-1) if r=0 (the latter requires Q>=1).

**Derivation / open obligation:** Exact subtraction and Euclidean bounds.

**Depends on:** GBC-OP-0001

**Sources:** WV-GRID, WV-REF

### GBC-OP-0004 — Rightward modulus-grid step and quotient recomputation

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** At fixed X,m>=2: move m->m+1; new (Q',r') = (X div (m+1),X mod (m+1)). If the quotient stays Q, then r'=r-Q; this conditional case requires r>=Q.

**Derivation / open obligation:** X=Qm+r=Q(m+1)+(r-Q); if r<Q the quotient cannot stay Q.

**Depends on:** GBC-OP-0001

**Sources:** WV-GRID, WV-REF

### GBC-OP-0005 — Leftward modulus-grid step and quotient recomputation

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** At fixed X and m>=3: move m->m-1; new pair by division. If quotient remains Q, r'=r+Q, with requirement r+Q<m-1.

**Derivation / open obligation:** X=Q(m-1)+(r+Q).

**Depends on:** GBC-OP-0001

**Sources:** WV-GRID, WV-REF

### GBC-OP-0006 — Down-right diagonal shear with quotient-boundary guard

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Move (X,m)->(X+1,m+1). If new quotient remains Q, r'=r-(Q-1), provided 0<=r-(Q-1)<m+1; otherwise recompute quotient and carry.

**Derivation / open obligation:** X+1=Q(m+1)+r-(Q-1).

**Depends on:** GBC-OP-0002, GBC-OP-0004

**Sources:** WV-GRID, WV-REF

### GBC-OP-0007 — Up-left diagonal shear with quotient-boundary guard

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For X>=1,m>=3 move (X,m)->(X-1,m-1). If new quotient stays Q, r'=r+(Q-1), provided 0<=r+Q-1<m-1.

**Derivation / open obligation:** X-1=Q(m-1)+(r+Q-1).

**Depends on:** GBC-OP-0003, GBC-OP-0005

**Sources:** WV-GRID, WV-REF

### GBC-OP-0008 — Factorial Lighthouse and primorial prime-zero spine

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For N>=2 set A=N!, P=product of primes p<=N and Gamma=A/P. Every m in [2,N] divides A; every prime p<=N divides P and A. A resets lower full-signature residuals; P resets lower prime residuals only.

**Derivation / open obligation:** m|N! for m<=N; prime support of factorial, P|A.

**Depends on:** GBC-OP-0001

**Sources:** WV-REF, WV-PREFIX, WV-STEP1

### GBC-OP-0009 — Unique anchored Wave / Prefix/copy decomposition

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For X>=0, A=Gamma P, P>0, Gamma>0: X=jA+cP+r uniquely with j=X div A, 0<=c<Gamma, 0<=r<P; r is the primorial residue, c the within-factorial copy, j the factorial segment.

**Derivation / open obligation:** Two nested Euclidean divisions: X=jA+u then u=cP+r.

**Depends on:** GBC-OP-0008

**Sources:** WV-PREFIX, WV-STEP1, PR-REBASE

### GBC-OP-0010 — Bidirectional anchored-to-FMS coordinates

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For x=jA+cP+r and any m>=2, FMS_m(x) is uniquely ((jA+cP+r) div m,(jA+cP+r) mod m). For m|A, Q_m(x)=j(A/m)+Q_m(cP+r), r_m(x)=r_m(cP+r).

**Derivation / open obligation:** Euclidean division and m|A, retaining all quotient/copy information.

**Depends on:** GBC-OP-0001, GBC-OP-0009

**Sources:** WV-REF, WV-STEP1, KR-C1

### GBC-OP-0011 — PrefixFilter conditional admissibility, not primality

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** With P=product of primes <=N, x=jA+cP+r is Prefix-safe iff gcd(r,P)=1 (equivalently gcd(x,P)=1). This excludes all lower proper factors but is not a prime predicate.

**Derivation / open obligation:** P|A; gcd(cP+r,P)=gcd(r,P); e.g. x=25 in WaveSet 1 of 4!=24 has r=1 mod 6 but is composite.

**Depends on:** GBC-OP-0009

**Sources:** WV-PREFIX, WV-STEP1, KR-C1

### GBC-OP-0012 — Correct prime-step factorial support refinement

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** If N+1=p prime, then A_{N+1}=p A_N, P_{N+1}=pP_N and Gamma_{N+1}=Gamma_N.

**Derivation / open obligation:** Factorial recurrence and insertion of exactly one new prime into rad(N!).

**Depends on:** GBC-OP-0008

**Sources:** WV-STEP1, WV-NEXTPRIME

### GBC-OP-0013 — Correct composite-step factorial support refinement

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** If N+1=c is composite, A_{N+1}=cA_N, P_{N+1}=P_N and Gamma_{N+1}=c Gamma_N. The prime-condition bitmap repeats rather than acquiring a new prime exclusion.

**Derivation / open obligation:** Factorial recurrence; all prime factors of c are <=N.

**Depends on:** GBC-OP-0008

**Sources:** WV-STEP1, WV-PREFIX

### GBC-OP-0014 — Next-prime lifts lose one residue copy

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** If p>N is the next prime and gcd(r,P_N)=1, among p lifts r+kP_N (0<=k<p), exactly one is divisible by p and p-1 retain gcd(.,pP_N)=1.

**Derivation / open obligation:** P_N invertible modulo p; unique solution k=-r P_N^{-1} mod p.

**Depends on:** GBC-OP-0012, GBC-OP-0011

**Sources:** WV-STEP1, WV-PREFIX

### GBC-OP-0015 — Next-prime WaveSet strike phase

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For prime p>N, gcd(A,p)=1. At fixed full factorial Prefix slot u, p|(jA+u) iff j=-u A^{-1} mod p; the raw strike returns after p WaveSets.

**Derivation / open obligation:** Multiplicative inverse exists since every prime factor of A is <=N.

**Depends on:** GBC-OP-0009, GBC-OP-0008

**Sources:** WV-NEXTPRIME, WV-FLICKER

### GBC-OP-0016 — Next-highest-prime proper strike is first owner

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Let p be least prime>N, x=jA+u>p and gcd(u,P_N)=1. If p|x then LPF(x)=p; prime-source self-zero x=p does not count as proper composite obstruction.

**Derivation / open obligation:** No prime <=N divides x and no prime lies strictly between N and p.

**Depends on:** GBC-OP-0011, GBC-OP-0015

**Sources:** WV-NEXTPRIME, KR-C5

### GBC-OP-0017 — Exact raw q shadow and Wave index periodicity

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For q>N prime, H_q(j)=#{u:0<=u<A, gcd(u,P)=1, q|(jA+u)}. Then H_q(j+q)=H_q(j).

**Derivation / open obligation:** Fixed u divisibility unchanged on adding qA; Prefix is fixed.

**Depends on:** GBC-OP-0011, GBC-OP-0015

**Sources:** WV-FLICKER, WV-REF

### GBC-OP-0018 — Raw strike complete-cycle conservation

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For any q>N prime, sum_{h=0}^{q-1} H_q(j+h) = Gamma*phi(P), the exact number of full Prefix-safe factorial slots.

**Derivation / open obligation:** For each full slot u, j+h covers all q phases and is divisible by q exactly once.

**Depends on:** GBC-OP-0017, GBC-OP-0009

**Sources:** WV-FLICKER, WV-NEXTPRIME

### GBC-OP-0019 — Raw higher-prime quotient/boundary Flicker split

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Let Gamma=a_q q+rho_q (0<=rho_q<q). Then H_q(j)=a_q phi(P)+E_q(j) for an integer 0<=E_q(j)<=phi(P).

**Derivation / open obligation:** Each of the phi(P) safe base primorial residues has Gamma translated copies; an arithmetic progression modulo q has a_q or a_q+1 strikes.

**Depends on:** GBC-OP-0017, GBC-OP-0009

**Sources:** WV-FLICKER, WV-REF

### GBC-OP-0020 — Exact Flicker remainder-cycle conservation

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For q>N prime with Gamma=a_q q+rho_q: sum_{h=0}^{q-1} E_q(j+h)=rho_q phi(P).

**Derivation / open obligation:** Subtract q a_q phi(P) from cycle conservation.

**Depends on:** GBC-OP-0018, GBC-OP-0019

**Sources:** WV-FLICKER

### GBC-OP-0021 — LPF first-owner Wave population

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For prime q>N, D_q(j)=#{t>=q: jA<=qt<(j+1)A, LPF(t)>=q}, with t>=2 and LPF(t) defined. All q first-owner fibers are disjoint and q cannot own a composite below q^2.

**Derivation / open obligation:** If q is LPF(qt) then no smaller prime divides t, and conversely; q^2 activates proper ownership.

**Depends on:** GBC-OP-0011, GBC-MATH-0007

**Sources:** WV-FLICKER, KR-C5, PR-SYN3

### GBC-OP-0022 — Inherited/frontier owner activation split

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Inherited q have q^2<jA; new frontier q satisfy jA<=q^2<(j+1)A. This partitions all q with q^2<(j+1)A, with exact endpoint conventions.

**Derivation / open obligation:** Cut the active range by q^2<jA vs >=jA.

**Depends on:** GBC-OP-0021

**Sources:** WV-FLICKER, KR-C6

### GBC-OP-0023 — Exact first-owner segment transfer

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Let D(j)=sum_{q>N} D_q(j) over active primes. Signed transfer T_j=D(j+1)-D(j) decomposes over inherited owners and newly active frontier owners; it is not generally equal to raw H_q(j+1)-H_q(j).

**Derivation / open obligation:** Unique LPF first owner prevents overlap; subtraction of finite sums; raw q-strike can be claimed first by a smaller prime.

**Depends on:** GBC-OP-0021, GBC-OP-0022, GBC-MATH-0019

**Sources:** WV-FLICKER, KR-C1, PR-SYN3

### GBC-OP-0024 — MUR reflection of physical WaveSet

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For E=2M and x=jA+u with 3<=x<=M, define y=E-x, R=M-x. Then (x,y)=(M-R,M+R), x+y=E, and j->j+1 at fixed u sends (x,y)->(x+A,y-A), R->R-A whenever both windows remain physical.

**Derivation / open obligation:** Direct expansion of x=jA+u; no coordinate approximation.

**Depends on:** GBC-MATH-0003, GBC-OP-0009

**Sources:** WV-REFLECT, KR-C1

### GBC-OP-0025 — Paired lower-fiber residual invariance under mirrored window advance

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For m|A, reflected move (x,y)->(x+A,y-A) has r_m(x+A)=r_m(x), r_m(y-A)=r_m(y); quotient increments by +A/m on x and -A/m on y provided y>=A.

**Derivation / open obligation:** Division identities for integral multiples of m.

**Depends on:** GBC-OP-0010, GBC-OP-0024

**Sources:** WV-REFLECT, WV-REF, KR-C1

### GBC-OP-0026 — Paired PrefixFilter and synchronized-shadow classes

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** If P|A, x=jA+u,y=E-jA-u, then gcd(x,P)=gcd(u,P) and gcd(y,P)=gcd(E-u,P). For odd p|P, if p|E the x/y forbidden residue classes coincide; otherwise they are distinct.

**Derivation / open obligation:** Reduction modulo p, y=E-x; exact membership, not a primality guarantee.

**Depends on:** GBC-OP-0011, GBC-OP-0024

**Sources:** WV-PREFIX, WV-REFLECT

### GBC-OP-0027 — Target +2k source-preserving signed transport

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For integer k>=0, fixed lower x, E->E+2k moves y=E-x to y+2k, M->M+k, R=M-x->R+k. For any finite compatible row-index frame, |new|-|old|=|gained|-|lost|.

**Derivation / open obligation:** Direct endpoint arithmetic and finite set gained/lost partition; actual witnesses may change.

**Depends on:** GBC-OP-0024, GBC-MATH-0019

**Sources:** KR-C7, PR-SYN2

### GBC-OP-0028 — Euclidean Wave–Shear coupling on one physical span

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For physical interval length B>=0 and divisor d>=1: B=k_d d+h_d, k_d=B div d, h_d=B mod d. k and h are constrained by the same B.

**Derivation / open obligation:** Division algorithm; not a theorem of cross-modulus nonclustering.

**Depends on:** GBC-OP-0001

**Sources:** WV-REF, PR-B118

### GBC-OP-0029 — Constant-shear plateau residual law

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For B>=1,k>=1 and d>=1: floor(B/d)=k iff B/(k+1)<d<=B/k (real inequalities). On that plateau h_d=B-k d is strictly decreasing in d.

**Derivation / open obligation:** Integer quotient inequalities and slope -k.

**Depends on:** GBC-OP-0028

**Sources:** WV-GRID, WV-REF

### GBC-OP-0030 — Exact boundary-bit physical interval occupancy

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** For integer interval (a,a+B], modulus d>=1 and residue beta mod d, with B=k d+h and gamma=(beta-a-1) mod d: count{x:a<x<=a+B,x=beta mod d}=k+1[gamma<h].

**Derivation / open obligation:** Count k complete residue periods plus h consecutive remaining positions; exact irrespective of big CRT period.

**Depends on:** GBC-OP-0028

**Sources:** PR-B118, WV-REF

### GBC-OP-0031 — Boundary bit vanishes for a complete local period

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Under GBC-OP-0030, if B mod d=0 then the interval occupancy is exactly B/d and its remainder indicator is zero, independent of start or beta.

**Derivation / open obligation:** h=0 makes [gamma<h] false.

**Depends on:** GBC-OP-0030

**Sources:** PR-B118, WV-REF

### GBC-OP-0032 — Shear-plateau monotonic residual does not bound boundary-hit clustering

**Introduced:** R002 | **Type:** COUNTEREXAMPLE_TO_UNPROVED_INFERENCE | **Evidence:** EXACT_COUNTEREXAMPLE

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Counterexample to proposed automatic nonclustering: B=20; for every integer d=11,...,19, the remainder h_d=20-d declines from 9 to 1, yet counting x=1 mod d on [1,20] gives boundary bit 1 for all nine moduli.

**Derivation / open obligation:** For a=0, beta=1, gamma=0<h_d whenever h_d>0. Coupled Wave/Shear alone permits clustering.

**Depends on:** GBC-OP-0029, GBC-OP-0030

**Sources:** WV-GRID, PR-B118

### GBC-OP-0033 — Quotient-band crossing need not pass through a zero remainder

**Introduced:** R002 | **Type:** COUNTEREXAMPLE_TO_UNPROVED_INFERENCE | **Evidence:** EXACT_COUNTEREXAMPLE

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Counterexample: B=20, at d=7, floor(20/7)=2 and h=6; at d=6, floor(20/6)=3 and h=2. Quotient rises even though both boundary remainders are nonzero.

**Derivation / open obligation:** Direct Euclidean divisions; a quotient jump is not equivalent to divisibility of B by the visited d.

**Depends on:** GBC-OP-0028, GBC-OP-0029

**Sources:** WV-GRID, WV-REF

### GBC-OP-0034 — Batch118 CRT boundary bit is an exact local Wave–Shear count

**Introduced:** R002 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** B118 generic external branch, physical clipped interval nonempty, q,s odd primes > z and <= H, q != s, s does not divide E

**Statement:** For generic external B118 pair (q,s), s odd prime, gcd(q,s)=1, s does not divide E, R_{q,s}>q: m=2s, B=R_{q,s}-q; beta is unique odd r residue with qr=E mod s. N_{q,s}=B div m + 1[((beta-q-1) mod m)<(B mod m)].

**Derivation / open obligation:** Directly apply physical interval occupancy to (q,R] and m=2s; includes quotient and remainder and carries physical clip. Does not imply global aggregate cancellation.

**Depends on:** GBC-OP-0030, GBC-MATH-0020

**Sources:** PR-B118, WV-REF

### GBC-OP-0035 — Uniform nontrivial aggregate boundary bound remains a separate theorem

**Introduced:** R002 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_UNIFORM_BOUND

**Domain:** Integers/naturals subject to displayed positivity and domain restrictions

**Statement:** Neither B=k d+h nor piecewise linear h_d alone proves a saving in sums of coupled indicators with d-dependent offsets and physical interval lengths. An independently proved bound or a different physical countercase contradiction is required.

**Derivation / open obligation:** GBC-OP-0032 and 0033 invalidate proposed unconditional nonclustering and zero-boundary-crossing shortcuts.

**Depends on:** GBC-OP-0032, GBC-OP-0033, GBC-OP-0034, GBC-MATH-0020

**Sources:** PR-B118, PR-V69

### GBC-REL-0001 — Finite lower-source and radius carriers are bijective

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** Let X_M={x odd:3<=x<=M}. The map R↦M−R is a bijection R_M↔X_M with inverse x↦M−x.

**Derivation / open obligation:** Endpoints and parity are preserved; inverse maps satisfy inverse identities; do not include the E=4 base in this odd carrier.

**Depends on:** GBC-MATH-0002, GBC-MATH-0003

**Sources:** PR-SYN1, KR-D2

### GBC-REL-0002 — Mirrored physical prime-witness source set

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** Let W_M={R∈R_M:Prime(M−R)∧Prime(M+R)}. Its lower-source image is {x∈X_M:Prime(x)∧Prime(2M−x)}; image and inverse preserve membership.

**Derivation / open obligation:** Apply the bijection from REL-0001 to the two-prime predicate.

**Depends on:** GBC-MATH-0004, GBC-OP-0024, GBC-REL-0001

**Sources:** PR-SYN1, KR-D2

### GBC-REL-0003 — Native zero-obstruction multiplicity set maps bijectively to Goldbach set

**Introduced:** R003 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN

**Domain:** M>=2; native goldbachOffsetSpace M and goldbachZeroMultiplicitySet M; retain their authored domain.

**Statement:** For M>=2, the native zero-obstruction-multiplicity offset Finset maps under R↦M−R bijectively onto native goldbachSet M, with equal cardinality.

**Derivation / open obligation:** Source reports image equality, injOn, card equality. Do not assume its offset domain equals R_M for M=2 without an explicit case bridge.

**Depends on:** GBC-MATH-0013, GBC-REL-0002

**Sources:** KR-D2

### GBC-REL-0004 — Native zero multiplicity iff both reflected endpoints prime

**Introduced:** R003 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN

**Domain:** M>=2; R+2<=M for the pointwise iff; membership iff additionally uses goldbachOffsetSpace M.

**Statement:** goldbachObstructionMultiplicity M R = 0 iff Prime(M−R) and Prime(M+R), with native offset membership required when converting to the zero-multiplicity Finset.

**Derivation / open obligation:** Use source-authored square-root prime-generator cutoff for proper endpoint obstructions; retain small source-prime exceptions.

**Depends on:** GBC-MATH-0005, GBC-REL-0003

**Sources:** KR-D2

### GBC-REL-0005 — Native incidence redundancy strict-capacity criterion

**Introduced:** R003 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN

**Domain:** M>=2, native incidence and redundancy definitions.

**Statement:** (M−1)+goldbachTotalRedundancy M = card(goldbachSet M)+goldbachTotalIncidence M. Hence card(goldbachSet M)>0 iff goldbachTotalIncidence M < (M−1)+goldbachTotalRedundancy M.

**Derivation / open obligation:** An exact equivalent criterion; not independently proved global strictness.

**Depends on:** GBC-REL-0003, GBC-REL-0004, GBC-MATH-0009

**Sources:** KR-D2

### GBC-REL-0006 — Proper prime factor exists exactly for a composite natural endpoint

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** n>=2

**Statement:** For n>=2, (∃p:Prime(p)∧p|n∧p<n) ↔ ¬Prime(n). The divisor inequality p<n excludes self-prime zero.

**Derivation / open obligation:** Use least prime factor when n is composite; prime has no smaller positive prime divisor.

**Depends on:** GBC-MATH-0005, GBC-OP-0016

**Sources:** PR-SYN1, KR-C1, KR-D2

### GBC-REL-0007 — Lower and upper proper-hit physical subsets

**Introduced:** R003 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** LHit_M={R∈R_M:∃p Prime(p),p|(M−R),p<M−R}; UHit_M={R∈R_M:∃p Prime(p),p|(M+R),p<M+R}.

**Derivation / open obligation:** The sets are physical radius subsets, not unfiltered raw divisibility classes.

**Depends on:** GBC-REL-0006, GBC-MATH-0005

**Sources:** PR-SYN1, KR-D2

### GBC-REL-0008 — Physical blocked union equals lower/upper proper-hit union

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** B_M = LHit_M ∪ UHit_M; W_M = R_M \ (LHit_M ∪ UHit_M).

**Derivation / open obligation:** Pointwise apply prime iff no proper factor to both endpoints.

**Depends on:** GBC-MATH-0005, GBC-REL-0006, GBC-REL-0007

**Sources:** PR-SYN1, KR-D2

### GBC-REL-0009 — Exact paired-hit overlap compensation

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** |B_M| + |LHit_M∩UHit_M| = |LHit_M|+|UHit_M|; hence |W_M| = |R_M|−|LHit_M|−|UHit_M|+|LHit_M∩UHit_M| over integers.

**Derivation / open obligation:** Finite inclusion-exclusion on physically identical carrier. Integer form avoids negative Nat-subtraction ambiguity.

**Depends on:** GBC-REL-0008, GBC-MATH-0008

**Sources:** PR-SYN1, KR-D2

### GBC-REL-0010 — Per-endpoint LPF is a canonical proper owner when composite

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** n>=2; LPF only used with composite guard.

**Statement:** For each n>=2 composite, LPF(n) is the unique least proper prime divisor; for prime n no proper owner is assigned.

**Derivation / open obligation:** Do not call an endpoint equal to p a proper LPF obstruction; first owner differs from all raw p-divisibility incidents.

**Depends on:** GBC-REL-0006, GBC-MATH-0015

**Sources:** KR-C1, KR-C5

### GBC-REL-0011 — Paired first-owner deterministic orientation including ties

**Introduced:** R003 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** For R∈B_M, assign short/left owner if L=M−R composite and (U prime or LPF(L)<=LPF(U)); otherwise assign long/right owner LPF(U). Equality ties are assigned left.

**Derivation / open obligation:** Ordered physical owner key (side,p,R); tie convention is registry-local and must be bridged to native definition before reuse.

**Depends on:** GBC-REL-0008, GBC-REL-0010

**Sources:** KR-C1, PR-SYN1

### GBC-REL-0012 — Canonical paired first-owner fibers partition the blocked set

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** OwnerFib_M(side,p)={R∈B_M:canonicalOwner(R)=(side,p)} are pairwise disjoint and their union is B_M.

**Derivation / open obligation:** Deterministic total classification of blocked rows yields unique finite partition; NOT equal by definition to native first-owner slice without explicit adapter.

**Depends on:** GBC-REL-0011, GBC-REL-0010

**Sources:** KR-C1, KR-C7

### GBC-REL-0013 — First-owner mass plus witness count equals all physical rows

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** Σ_{(side,p)} |OwnerFib_M(side,p)| + |W_M| = |R_M| for the finite active owner label set.

**Derivation / open obligation:** Sum disjoint owner fibers; owner label finite because p<=2M.

**Depends on:** GBC-REL-0012, GBC-MATH-0008

**Sources:** KR-C1, KR-C7

### GBC-REL-0014 — Properly sieved physical prefix is a native-compatible set candidate

**Introduced:** R003 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2). z>=2.

**Statement:** For z>=2 let S_M(z)={R∈R_M: no proper prime divisor p<=z divides either endpoint}. W_M⊆S_M(z).

**Derivation / open obligation:** This is a registry mathematical prefix, NOT an assertion of syntactic equality to native prefixSet M z; native processedStages cutoff convention requires adapter.

**Depends on:** GBC-REL-0006, GBC-REL-0008

**Sources:** KR-C1, KR-C7

### GBC-REL-0015 — Physical prefix decomposes into witnesses plus tail-blocked rows

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2). z>=2.

**Statement:** S_M(z)=W_M ⊎ (S_M(z)∩B_M); |S_M(z)|=|W_M|+|S_M(z)∩B_M|.

**Derivation / open obligation:** Physical partition independent of earlier-prefix sieve ordering and all-owner overcount.

**Depends on:** GBC-REL-0014, GBC-REL-0008

**Sources:** KR-C1, PR-SYN1

### GBC-REL-0016 — Source-prime self-zero is permitted by proper sieve

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** E even >=6, each odd source endpoint n>=3; concrete illustration E=10,N=3.

**Statement:** If endpoint n=p is prime, p|n is a self-zero but p<n is false, so that endpoint survives proper-divisor screening at stage p. In particular E=10, (3,7) is a witness even though gcd(3,6)≠1.

**Derivation / open obligation:** Counterexample to identifying prime-source proper screen with full gcd(Prefix) condition.

**Depends on:** GBC-REL-0006, GBC-REL-0014, GBC-OP-0016

**Sources:** KR-C1, WV-STEP1, KR-D2

### GBC-REL-0017 — Wave gcd Prefix mask and proper physical sieve are different types

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** n>=2, W product of distinct primes; self-prime case when n divides W.

**Statement:** For p-support primorial W, gcd(n,W)=1 implies no proper prime divisor p|W divides n, but the converse fails for n prime <=max support: n has no proper factors yet gcd(n,W)>1.

**Derivation / open obligation:** Any transport theorem must include a prime-source rescue term, not substitute a gcd mask for native proper sieve.

**Depends on:** GBC-OP-0011, GBC-REL-0016

**Sources:** WV-STEP1, KR-C1

### GBC-REL-0018 — Clipped factorial Wave cells form a physical source partition

**Introduced:** R003 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** N>=2, M>=3, A=N!>0; finite j with jA<=M.

**Statement:** At A=N! define C_{M,A,j}={x:3<=x<=M, x odd, jA<=x<(j+1)A}. The C_j are disjoint and union_j C_j = X_M over j>=0.

**Derivation / open obligation:** Each integer has unique Euclidean Wave index floor(x/A); physical clip is essential.

**Depends on:** GBC-OP-0009, GBC-REL-0001

**Sources:** WV-REFLECT, WV-PREFIX, KR-C1

### GBC-REL-0019 — Clipped WaveSet-to-MUR map is injective and preserves endpoint sum

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** N>=2, M>=3; x odd and 3<=x<=M.

**Statement:** For x∈C_{M,A,j}, R=M−x is unique in R_M and y=2M−x. Wave reflection maps C_j bijectively onto its radius image; x+y=2M.

**Derivation / open obligation:** Distinct j images do not overlap; prime condition is a further filter.

**Depends on:** GBC-REL-0018, GBC-OP-0024

**Sources:** WV-REFLECT, KR-C1

### GBC-REL-0020 — Wave gcd-safe slots are only conditional prime channels

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** N>=3 with W product primes <=N; x positive.

**Statement:** For x=jA+cW+r with W|A, gcd(x,W)=1 iff gcd(r,W)=1, but gcd(x,W)=1 does not imply Prime(x) (e.g. 25 is coprime to 6).

**Derivation / open obligation:** Native prime source correction and actual higher-prime Flicker must remain explicit.

**Depends on:** GBC-OP-0009, GBC-OP-0011, GBC-REL-0017

**Sources:** WV-STEP1, WV-NEXTPRIME

### GBC-REL-0021 — Raw strike shadow contains non-proper self-zero and multi-hit incidences

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** C finite subset of naturals >=2; p prime.

**Statement:** RawDiv_p(C)={x∈C:p|x} is generally different from ProperHit_p(C)={x∈C:p|x∧p<x} and LPFOwner_p(C)={x∈C:composite(x)∧LPF(x)=p}. For every C: LPFOwner_p⊆ProperHit_p⊆RawDiv_p.

**Derivation / open obligation:** Strict inclusions possible; simultaneous raw shadow is not sum of unique owners.

**Depends on:** GBC-REL-0010, GBC-OP-0017, GBC-REL-0016

**Sources:** WV-FLICKER, KR-C1, KR-C5

### GBC-REL-0022 — Signed wave witness-transfer is exact gained/lost conservation

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Both sets finite and expressed in common coordinate space, with explicit entrants if carrier changes.

**Statement:** For compatible physical row sets W_old and W_new transported into a common ambient carrier, |W_new|+|W_old\W_new|=|W_old|+|W_new\W_old|. Entrants need separate accounting if carrier expands.

**Derivation / open obligation:** Source preserving +2 midpoint map and Wave j->j+1 are different transforms; no automatic witness survival.

**Depends on:** GBC-MATH-0019, GBC-OP-0027, GBC-REL-0019

**Sources:** KR-C7, PR-SYN2

### GBC-REL-0023 — Finset finite membership agrees with Set characteristic predicate

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** C finite; decidable predicate F on natural numbers.

**Statement:** For a finite physical carrier C and predicate F, (C.filter F : Finset) contains x iff x∈C∧F(x); coercion to Set yields the same subset; finite cardinality requires the Finset/finite-membership bridge.

**Derivation / open obligation:** No blanket equality of unrestricted infinite Set and finite Finset without the carrier bound.

**Depends on:** GBC-MATH-0005, GBC-REL-0001

**Sources:** KR-C7, V71-C9

### GBC-REL-0024 — V70 native Raw/Q-star/resonance split is a carrier-aligned partition

**Introduced:** R003 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** SOURCE_REPORTED_NATIVE; EXACT_API_REPLAY_PENDING

**Domain:** V70 admissible midpoint/cube-frontier and cutoff hypotheses; imported source-defined Raw/Q*/K.

**Statement:** At common midpoint M and cutoff z, source-reported V70 native Raw(M,z) is the disjoint union of Q*(M,z) and K(M,z), where K is the dedicated resonance remainder; all terms use their native physical definitions.

**Derivation / open obligation:** Keep K resonance remainder distinct from Batch111 correction K(E) and MUR radius K_min. Never rename one symbol into another.

**Depends on:** GBC-MATH-0017, GBC-REL-0023

**Sources:** PR-V69, PR-SYN3, V71-C10

### GBC-REL-0025 — Bilateral physical identity and countercase strictness are distinct

**Introduced:** R003 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** CONDITIONAL_MATHEMATICAL_THEOREM; STRICT_PREMISE_OPEN

**Domain:** Same M,z and source-defined native Raw/Q*/J/H/B* regime.

**Statement:** If on one common native carrier G+H+B*=|Q*|+J, then G>0 follows from an independently certified |Q*|+J>H+B*. Equality by itself does not imply strictness.

**Derivation / open obligation:** The strict margin requires a separate bound, not a witness-defined numerator.

**Depends on:** GBC-MATH-0017, GBC-MATH-0018, GBC-REL-0024

**Sources:** PR-V69, V71-C10

### GBC-REL-0026 — Finite-set intersection credit cannot be conflated with V70 J

**Introduced:** R003 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_TYPED_CARRIER_BRIDGE

**Domain:** Source-dependent carrier, z and physical orientation.

**Statement:** A generic intersection |LHit∩UHit| or Batch111 collision credit may equal native J only after a proved map preserving source regime, species, cutoff and compensation. Such an equality is not asserted in R003.

**Derivation / open obligation:** Exact finite inclusion–exclusion remains available without pretending the credit sets coincide.

**Depends on:** GBC-REL-0009, GBC-REL-0024, GBC-MATH-0017

**Sources:** PR-V69, PR-B111, KR-C4

### GBC-REL-0027 — B111 retained owner triple maps to a genuinely blocked physical pair

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** B111 E even>=6, q,s tail primes, odd r>q, a=qr, b>0 and b/s>H; H=floor sqrt(E−3); physical parity and bounds.

**Statement:** Under B111 hypotheses (q,r,s) retained with a=qr, b=E−a odd positive and b/s>H, the lower physical key x=min(a,b) has 3<=x<=E/2 and its radius R=E/2−x is in B_M because a=qr is composite with q<a.

**Derivation / open obligation:** Only establishes an image injection into blocked physical keys AFTER deduplication, not equality with all blocked MUR rows.

**Depends on:** GBC-MATH-0005, GBC-REL-0001, GBC-REL-0008

**Sources:** PR-B111, PR-B113

### GBC-REL-0028 — B111 owner-triple quotient fibers deduplicate by physical key

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Exact B111 retained owner triple predicates including exceptional q=s or s|E prime-r guard.

**Statement:** If T is the finite set of eligible B111 owner triples and key(t)=min(qr,E−qr), then the occupied physical set D=key(T) has |D| equal to the number of nonempty fibers. Each occupied key has multiplicity m>=1 and Σ_key m=|T|.

**Derivation / open obligation:** General finite-function fiber identity; B111 special m∈{1,2,4} requires its extra theorem and strict regime.

**Depends on:** GBC-REL-0027, GBC-MATH-0008

**Sources:** PR-B111

### GBC-REL-0029 — B111 exact collision correction is confined to its retained-triple carrier

**Introduced:** R003 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** SOURCE_REPORTED_ARITHMETIC; LEAN_ADAPTER_PENDING

**Domain:** B111 source-defined E,z,H,Q,u,w and exceptional handling, not unrestricted Raw or all of B_M.

**Statement:** For the B111 retained triple spectrum m∈{0,1,2,4}, source-reported exact arithmetic D=A1−Cedge+N4; its D bounds the image occupation of that eligible triple carrier only.

**Derivation / open obligation:** Do not promote B111 specialized occupation capacity to complete physical blocker count without a proof of coverage.

**Depends on:** GBC-REL-0028, GBC-MATH-0017

**Sources:** PR-B111

### GBC-REL-0030 — Raw generic external-owner count cannot replace all first owners

**Introduced:** R003 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_TYPED_CARRIER_BRIDGE

**Domain:** B111/118 physical regime; V70/71 native regime separately.

**Statement:** Batch118 CRT generic owner intervals count a restricted triple/phase population. A bijection with all native proper first-owner losses, or with Raw/Q*/J, has not been established in R003; exceptions q=s, s|E, source self-zero and carrier cutoffs must be carried.

**Derivation / open obligation:** This is an explicit mismatch registry gate, not a claim that B118 calculations are invalid.

**Depends on:** GBC-REL-0021, GBC-REL-0029, GBC-MATH-0017

**Sources:** PR-B118, PR-B111, V71-C10

### GBC-REL-0031 — Countercase translates to complete proper-hit coverage

**Introduced:** R003 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** M>=3, E=2M, physical odd radius R with 0<=R<=M-3 and R≡M−1 (mod 2).

**Statement:** Countercase(2M) iff R_M=LHit_M ∪ UHit_M iff W_M=∅. Equivalently no empty-owner row exists, using the canonical pair owner mask.

**Derivation / open obligation:** This is the mathematical basis of the Perfect Anti-Shield; global non-coverage is not proved by the definition.

**Depends on:** GBC-MATH-0007, GBC-REL-0008, GBC-REL-0012

**Sources:** PR-SYN1, KR-D2

### GBC-REL-0032 — Independent exclusion requires a non-circular strict carrier surplus

**Introduced:** R003 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_UNIFORM_STRICT_MARGIN

**Domain:** Universal M>=3; E=4 separate.

**Statement:** Prove for all M>=3 a strict deficit in blocked physical ownership or another independently bounded native carrier, e.g. |LHit∪UHit|<|R_M|; do not infer it from a rearranged equality containing |W_M|.

**Derivation / open obligation:** R004 should define final countercase Set and exact API, not silently close this arithmetic inequality.

**Depends on:** GBC-REL-0031, GBC-MATH-0020, GBC-REL-0025

**Sources:** PR-SYN1, PR-V69, KR-D2

### GBC-REL-0033 — Native M−1 offset frame is not the odd MUR half-carrier

**Introduced:** R003 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN

**Domain:** M>=3; raw native offsets obey the original GoldbachMultiplicity membership domain; compare cardinalities only after defining the parity selection.

**Statement:** The source-reviewed goldbachOffsetSpace M carries M−1 raw offsets for M>=2, while the odd-pair physical radius carrier R_M has floor((M−1)/2) members for M>=3. The zero-multiplicity witness map is a bijection on the witness subset, not an equality of the entire raw carriers.

**Derivation / open obligation:** The source reports M−1 in the native incidence identity. Require an explicit parity carrier filter before translating native incidence or redundancy onto R_M.

**Depends on:** GBC-REL-0001, GBC-REL-0003, GBC-REL-0005

**Sources:** KR-D2, PR-SYN1

### GBC-REL-0034 — Carrier-restricted incidence requires a complement ledger

**Introduced:** R003 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** DERIVED_ELEMENTARY_WITH_TYPED_ADAPTER_PENDING

**Domain:** Finite native C and R⊆C with an explicit constructed inclusion; no unproved syntactic equality of C and R.

**Statement:** For finite native offset C and selected parity-carrier R⊆C, any raw incidence function i has Σ_{t∈C}i(t)=Σ_{t∈R}i(t)+Σ_{t∈C\R}i(t). Thus a native full-offset incidence budget needs an explicit complement term to become an odd-only MUR budget.

**Derivation / open obligation:** Finite sum partition; exact native identification of C and physical parity selection remains a Lean adapter obligation.

**Depends on:** GBC-REL-0005, GBC-REL-0033, GBC-REL-0009

**Sources:** KR-D2, KR-C7

### GBC-FIN-0001 — Finite midpoint odd-source carrier

**Introduced:** R004 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For M≥3, A_M := {a∈ℕ : 3≤a≤M and a odd}; R_M={M−a:a∈A_M}.

**Derivation / open obligation:** Exact finite interval; correspondence a↦M−a.

**Depends on:** GBC-MATH-0002, GBC-REL-0001

**Sources:** KR-D2

### GBC-FIN-0002 — Arithmetic prime-pair predicate

**Introduced:** R004 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Pair(E,p,q) :⇔ Prime(p)∧Prime(q)∧p+q=E. This is a pointwise predicate, not a density estimate.

**Derivation / open obligation:** Prime is Nat.Prime.

**Depends on:** GBC-MATH-0001

**Sources:** V71-C9

### GBC-FIN-0003 — Midpoint prime-source witness Finset

**Introduced:** R004 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For M≥3, Wfin(M):={a∈A_M : Prime(a)∧Prime(2M−a)}; includes diagonal a=M when M is prime.

**Derivation / open obligation:** Finset filter of finite A_M.

**Depends on:** GBC-FIN-0001, GBC-FIN-0002

**Sources:** KR-D2

### GBC-FIN-0004 — Midpoint prime-source witness Set

**Introduced:** R004 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Wset(M):={a∈ℕ : 3≤a≤M∧Odd(a)∧Prime(a)∧Prime(2M−a)} for M≥3.

**Derivation / open obligation:** Set comprehension of same predicate.

**Depends on:** GBC-FIN-0003

**Sources:** V71-C9

### GBC-FIN-0005 — Finset and Set witness membership agreement

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For M≥3 and a∈ℕ: a∈Wfin(M) ↔ a∈Wset(M); the Set is finite, supported within [3,M].

**Derivation / open obligation:** Finset.Icc membership plus filter; explicit odd constraint.

**Depends on:** GBC-FIN-0003, GBC-FIN-0004, GBC-REL-0023

**Sources:** KR-D2

### GBC-FIN-0006 — Witness source to physical MUR radius

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For M≥3: a↦M−a is a bijection Wfin(M)↔G_M, with MUR radius parity and diagonal R=0 retained.

**Derivation / open obligation:** Use M−(M−a)=a since a≤M; upper endpoint 2M−a.

**Depends on:** GBC-FIN-0005, GBC-MATH-0004, GBC-REL-0001

**Sources:** KR-D2

### GBC-FIN-0007 — Finite witness source to native Goldbach set

**Introduced:** R004 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NATIVE_ADAPTER_REPLAY_PENDING

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For M≥3, Wfin(M) has the same membership/cardinality as native UnitProgression.goldbachSet M on odd pairs; at M=2 handle 2+2 separately.

**Derivation / open obligation:** Do not equate this with the M−1 incidence frame. C9 bridge accepted only in pinned isolated host.

**Depends on:** GBC-FIN-0005, GBC-REL-0003, GBC-REL-0033

**Sources:** V71-C9

### GBC-FIN-0008 — Midpoint countercase arithmetic Set

**Introduced:** R004 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Cmid :={M∈ℕ : 3≤M ∧ ¬∃p q, Pair(2M,p,q)}. Domain intentionally excludes midpoint 2.

**Derivation / open obligation:** Definition used as Set ℕ in stand-alone adapter.

**Depends on:** GBC-FIN-0002, GBC-MATH-0001

**Sources:** V71-C9

### GBC-FIN-0009 — Even countercase arithmetic Set

**Introduced:** R004 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Ceven :={E∈ℕ : 6≤E ∧ Even(E) ∧ ¬∃p q, Pair(E,p,q)}. No claim of existence.

**Derivation / open obligation:** Distinct from full-even ≥4 set.

**Depends on:** GBC-FIN-0002, GBC-FIN-0008

**Sources:** V71-C9

### GBC-FIN-0010 — Full-domain countercase arithmetic Set

**Introduced:** R004 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Cfull :={E∈ℕ : 4≤E ∧ Even(E) ∧ ¬∃p q, Pair(E,p,q)}. Includes 4 in the domain, excludes it by explicit witness.

**Derivation / open obligation:** Ready-to-state global Goldbach set interface.

**Depends on:** GBC-FIN-0002, GBC-MATH-0011

**Sources:** V71-C9

### GBC-FIN-0011 — Countercase midpoint membership

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For every M: M∈Cmid ↔ 3≤M ∧ no prime pair sums to 2M. For M≥3 this is Wset(M)=∅.

**Derivation / open obligation:** Odd-pair completeness for E≥6: a representation using 2 would force E=4.

**Depends on:** GBC-FIN-0008, GBC-FIN-0005, GBC-MATH-0007

**Sources:** V71-C9

### GBC-FIN-0012 — Countercase even membership

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For every E: E∈Ceven ↔ 6≤E ∧ Even(E) ∧ no prime pair sums to E.

**Derivation / open obligation:** Unfold membership; no cutoff drop.

**Depends on:** GBC-FIN-0009

**Sources:** V71-C9

### GBC-FIN-0013 — Midpoint-even image equivalence

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Ceven = (fun M:ℕ => 2*M) '' Cmid. Hence Ceven=∅ ↔ Cmid=∅.

**Derivation / open obligation:** Even E=2M, E≥6 iff M≥3; map injective.

**Depends on:** GBC-FIN-0008, GBC-FIN-0009, GBC-FIN-0011

**Sources:** V71-C9

### GBC-FIN-0014 — Exact base-four exclusion

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** 4∉Cfull because 2 and 2 are prime and 2+2=4. This is independent of odd-only carrier.

**Derivation / open obligation:** Explicit witness (2,2).

**Depends on:** GBC-FIN-0010, GBC-MATH-0011

**Sources:** V71-C9

### GBC-FIN-0015 — Full even-set equals even-six-set

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Cfull = Ceven, because the only even integer with 4≤E<6 is E=4, and 4 has the 2+2 representation.

**Derivation / open obligation:** No assertion about E<4.

**Depends on:** GBC-FIN-0009, GBC-FIN-0010, GBC-FIN-0013

**Sources:** V71-C9

### GBC-FIN-0016 — Full countercase emptiness iff Goldbach

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Cfull=∅ ↔ ∀E≥4, Even(E)→∃p q, Pair(E,p,q). Equivalently Cmid=∅.

**Derivation / open obligation:** Characterization of proof target only, not proof of emptiness.

**Depends on:** GBC-FIN-0010, GBC-FIN-0014, GBC-FIN-0012, GBC-MATH-0012

**Sources:** V71-C9

### GBC-FIN-0017 — Physical perfect Anti-Shield Set

**Introduced:** R004 | **Type:** DEFINITION | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For M≥3, Bset(M):={r∈R_M : ¬Prime(M−r)∨¬Prime(M+r)}; perfect Anti-Shield means Bset(M)=R_M.

**Derivation / open obligation:** Finite radius typed carrier; no numeric capacity substitution.

**Depends on:** GBC-MATH-0002, GBC-REL-0008

**Sources:** KR-D2

### GBC-FIN-0018 — Physical Anti-Shield iff midpoint countercase

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For M≥3, M∈Cmid ↔ Bset(M)=R_M ↔ Wfin(M)=∅; every physical radius is properly obstructed.

**Derivation / open obligation:** Uses complete even-E≥6 representation via odd smaller endpoint.

**Depends on:** GBC-FIN-0011, GBC-FIN-0016, GBC-FIN-0006, GBC-REL-0031

**Sources:** KR-D3

### GBC-FIN-0019 — Exact signed incidence and surplus ledger

**Introduced:** R004 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** For M≥2 on native full offset frame: (M−1)+TotalRedundancy(M)=card(zeroMultiplicitySet(M))+TotalIncidence(M).

**Derivation / open obligation:** Typed full native M−1 row carrier, not odd-only R_M.

**Depends on:** GBC-REL-0005, GBC-REL-0033

**Sources:** KR-D3

### GBC-FIN-0020 — Zero-multiplicity Set and Finset native bridge

**Introduced:** R004 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** On native complete Goldbach offset frame, zero obstruction multiplicity iff both physical endpoints prime; reflection gives cardinal equality with native goldbachSet.

**Derivation / open obligation:** D2 inspected source; R004 adapter needs pinned host import.

**Depends on:** GBC-REL-0003, GBC-REL-0004, GBC-FIN-0007

**Sources:** KR-D2

### GBC-FIN-0021 — Exact first-owner anti-shield ledger

**Introduced:** R004 | **Type:** UNIVERSAL_EXACT | **Evidence:** DERIVED_ELEMENTARY

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** On R_M, disjoint proper paired first-owner fibers partition Bset(M); card(Wfin(M))+sum_fiber card(fiber)=card(R_M).

**Derivation / open obligation:** First owner is proper, with tie-handling; not raw divisible incidence.

**Depends on:** GBC-FIN-0006, GBC-FIN-0016, GBC-REL-0011, GBC-REL-0012

**Sources:** KR-C1

### GBC-FIN-0022 — Bilateral V70 countercase identity as conditional interface

**Introduced:** R004 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** CONDITIONAL_MATHEMATICAL_THEOREM; INDEPENDENT_STRICT_MARGIN_OPEN

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** On a pinned common M,z carrier, if G+H+B*=|Q*|+J and a genuine independent lower floor for |Q*|+J exceeds H+B*, then M∉Cmid.

**Derivation / open obligation:** No direct equivalence between J and raw physical overlap, no mismatch of z.

**Depends on:** GBC-MATH-0017, GBC-MATH-0018, GBC-FIN-0011

**Sources:** PR-V69

### GBC-FIN-0023 — Native V71 C9 midpoint Set equivalence

**Introduced:** R004 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** HOST_ACCEPTED_PINNED_C9; R004_ADAPTER_NOT_COMPILED

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** The accepted isolated V71 C9 midpoint countercase Set has the same membership as Cmid; equivalence must be replayed for R004 stand-alone namespace adapter.

**Derivation / open obligation:** Reported 151 core/4 consumer permitted-foundation reports, 14 compiled modules; staged uninstalled.

**Depends on:** GBC-FIN-0008, GBC-FIN-0011

**Sources:** V71-C9-ACCEPTED

### GBC-FIN-0024 — Native V71 C9 even Set equivalence

**Introduced:** R004 | **Type:** SOURCE_REPORTED_LEAN | **Evidence:** HOST_ACCEPTED_PINNED_C9; R004_ADAPTER_NOT_COMPILED

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** The accepted isolated V71 C9 even-target countercase Set agrees with Ceven, and emptiness is equivalent to all-even Goldbach using 4=2+2.

**Derivation / open obligation:** Avoid requiring witness of odd pair at E=4.

**Depends on:** GBC-FIN-0009, GBC-FIN-0012, GBC-FIN-0015

**Sources:** V71-C9-ACCEPTED

### GBC-FIN-0025 — Pinned V71 C10 residue-cap closure consumer

**Introduced:** R004 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** CONDITIONAL; C10_PINNED_HOST_ACCEPTED; C11_PENDING

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** C10 native capacity caps plus compatible independent C11 Raw/credit floors and strict margin would exclude Cmid; C10 acceptance does not establish that strict margin.

**Derivation / open obligation:** No C11 acceptance in reviewed ledger.

**Depends on:** GBC-FIN-0022, GBC-MATH-0018, GBC-REL-0024

**Sources:** V71-C10

### GBC-FIN-0026 — Final Lean exclusion theorem interface

**Introduced:** R004 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_UNIVERSAL_STRICT_MARGIN

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Discharge ∀M≥3, M∉Cmid by an independently proved uniform strict capacity/transfer theorem, then infer Cfull=∅.

**Derivation / open obligation:** Forbidden: merely assuming Cmid=∅ or an equivalent restatement as a hypothesis.

**Depends on:** GBC-FIN-0015, GBC-FIN-0017, GBC-FIN-0021, GBC-FIN-0024

**Sources:** PR-V69

### GBC-FIN-0027 — Counterexample alternative final interface

**Introduced:** R004 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** CONDITIONAL_ONLY; NO_COUNTEREXAMPLE_FOUND

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** If an even E≥4 satisfies ∀p q, Pair(E,p,q) false, then E∈Cfull; certify using exact prime-pair exclusion, not density/scan extrapolation.

**Derivation / open obligation:** A finite computation cannot prove absence outside its certified range.

**Depends on:** GBC-FIN-0010, GBC-FIN-0002

**Sources:** V71-C9

### GBC-FIN-0028 — Finite-plus-eventual exact closure schema

**Introduced:** R004 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** CONDITIONAL_ONLY; EVENTUAL_THEOREM_OPEN

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** If (i) ∀M≥M0, M∉Cmid and (ii) ∀3≤M<M0, M∉Cmid, then Cfull=∅; second premise may be finite-certified, first requires proof.

**Derivation / open obligation:** Explicit M0 and proof certificates required.

**Depends on:** GBC-FIN-0015, GBC-FIN-0025

**Sources:** PR-V69

### GBC-FIN-0029 — Non-conflation of native and odd-offset capacities

**Introduced:** R004 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_TYPED_CARRIER_ADAPTER

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Before replacing native incidence/capacity sums by R_M sums, prove the restricted-row image and excluded-row signed balance with identical M, z and physical endpoints.

**Derivation / open obligation:** M−1 frame ≠ odd-only half-carrier.

**Depends on:** GBC-REL-0033, GBC-REL-0034, GBC-FIN-0018

**Sources:** KR-D3

### GBC-FIN-0030 — Wave gcd Prefix not final proper-prime witness Set

**Introduced:** R004 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_TYPED_CARRIER_ADAPTER

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** Any Wave/Prefix to final Wfin cardinal theorem must include the prime-self exceptional slots and post-Prefix higher-prime Flicker/owner removal; bare gcd mask does not equal Wfin.

**Derivation / open obligation:** Preserve user-native conditional prime channels.

**Depends on:** GBC-REL-0016, GBC-REL-0017, GBC-OP-0016, GBC-FIN-0003

**Sources:** WV-PREFIX

### GBC-FIN-0031 — No circular closure from bookkeeping

**Introduced:** R004 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_UNIFORM_STRICT_MARGIN

**Domain:** Universal ℕ; for M≥3 where physical odd-only carrier invoked; E=4 handled explicitly. All carrier/phase parameters as written.

**Statement:** A final countercase emptiness proof cannot be obtained solely by rewriting the equalities G+T=S or G+H+B*=|Q*|+J; a non-oracular positive reserve must be proved.

**Derivation / open obligation:** Present exact math separately from proof-generating estimates.

**Depends on:** GBC-MATH-0014, GBC-MATH-0017, GBC-FIN-0025

**Sources:** PR-SYN3

### GBC-R005-0001 — Native all-offset row carrier

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** F(M)={r∈ℕ:0≤r≤M−2}. For M≥2, |F(M)|=M−1.

**Derivation / open obligation:** Cardinality of [0,M−2] is M−1.

**Depends on:** GBC-MATH-0002, GBC-REL-0033

**Sources:** KR-D3, KR-G1

### GBC-R005-0002 — Odd-source subcarrier and complement

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** O(M)={r∈F(M): Odd(M−r)}; X(M)=F(M)\O(M). F=O ⊔ X.

**Derivation / open obligation:** A decidable parity predicate partitions the finite offset frame.

**Depends on:** GBC-R005-0001, GBC-REL-0033

**Sources:** KR-D2, KR-F4

### GBC-R005-0003 — Odd-source cardinal and omitted-row count

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For M≥3, |O(M)|=⌊(M−1)/2⌋ and |X(M)|=(M−1)−⌊(M−1)/2⌋.

**Derivation / open obligation:** Map r ↦ M−r bijectively from F onto [2,M]; odds there are 3,5,…,M.

**Depends on:** GBC-R005-0002, GBC-MATH-0002

**Sources:** KR-D2

### GBC-R005-0004 — Every excluded row has an even nonprime endpoint

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For M≥3 and r∈X(M), a=M−r and b=M+r are even, 2≤a≤M and b≥M. At least one of a,b is an even integer ≥4 and therefore composite.

**Derivation / open obligation:** If a≥4 take a. If a=2 then b=2M−2≥4. An even n≥4 is not prime.

**Depends on:** GBC-R005-0002, GBC-MATH-0003

**Sources:** KR-D2, KR-F4

### GBC-R005-0005 — Excluded rows have positive proper paired obstruction multiplicity

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For M≥3, r∈X(M) implies goldbachObstructionMultiplicity(M,r)>0, provided this native multiplicity is the count of proper prime-factor obstructions as in GoldbachMultiplicity.lean.

**Derivation / open obligation:** Native D2 theorem: multiplicity zero iff both endpoints prime, under r+2≤M. Both cannot be prime by R005-0004. Naturals not zero are positive.

**Depends on:** GBC-R005-0004, GBC-REL-0033

**Sources:** KR-D2, KR-F4

### GBC-R005-0006 — General positive-multiplicity row cancellation

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** Any finite type and any finite set with positive integer multiplicity.

**Statement:** For finite X and h:X→ℕ with h(x)≥1 for every x, |X|+Σ_X(h(x)−1)=Σ_X h(x).

**Derivation / open obligation:** Pointwise identity 1+(h−1)=h at h≥1; sum over X.

**Depends on:** GBC-R005-0005

**Sources:** KR-D3

### GBC-R005-0007 — Full-frame incidence partition

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For any h:F→ℕ, I(F)=I(O)+I(X), where I(T)=Σ_{r∈T}h(r).

**Derivation / open obligation:** Disjoint finite union and sum partition.

**Depends on:** GBC-R005-0002

**Sources:** KR-D3

### GBC-R005-0008 — Full-frame redundancy partition

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For h:F→ℕ, R(F)=R(O)+R(X), R(T)=Σ_{r∈T}(h(r)−1).

**Derivation / open obligation:** Apply disjoint sum partition to truncated Nat subtraction pointwise.

**Depends on:** GBC-R005-0002

**Sources:** KR-D3

### GBC-R005-0009 — Exact omitted-row cancellation in native offset frame

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** With native h=goldbachObstructionMultiplicity(M,·) and M≥3, |X(M)|+R(X(M))=I(X(M)).

**Derivation / open obligation:** R005-0005 gives strict positivity on every excluded even-source row, and R005-0006 supplies exact cancellation.

**Depends on:** GBC-R005-0005, GBC-R005-0006

**Sources:** KR-D2, KR-D3

### GBC-R005-0010 — Signed surplus invariant under odd-source restriction

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For M≥3, |F|+R(F)−I(F)=|O|+R(O)−I(O) as integers (cast exact nonnegative naturals to ℤ).

**Derivation / open obligation:** Expand full incidence/cardinality/redundancy into O and X; use |X|+R(X)=I(X), so signed contribution of X is exactly zero.

**Depends on:** GBC-R005-0002, GBC-R005-0007, GBC-R005-0008, GBC-R005-0009

**Sources:** KR-D3

### GBC-R005-0011 — Strict native capacity criterion stable under restricted carrier

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For M≥3, I(F)<|F|+R(F) iff I(O)<|O|+R(O). (I,R use exactly the same multiplicity h.)

**Derivation / open obligation:** I(F)=I(O)+I(X); |F|+R(F)=|O|+R(O)+I(X). Cancel identical nonnegative additive term, preserving strict inequality.

**Depends on:** GBC-R005-0009, GBC-R005-0010

**Sources:** KR-D2, KR-D3

### GBC-R005-0012 — Zero-obstruction set contains no excluded even-source rows

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** Z(F)={r∈F:h(r)=0}. For M≥3 and native paired obstruction h, Z(F)=Z(O), with Z(O)={r∈O:h(r)=0}.

**Derivation / open obligation:** Excluded rows have positive multiplicity, hence zero set restricted to O equals full zero set.

**Depends on:** GBC-R005-0002, GBC-R005-0005

**Sources:** KR-D2

### GBC-R005-0013 — Restricted native reflection cardinality

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For M≥3, |Z(O)|=|goldbachSet M| and r↦M−r maps Z(O) bijectively to odd lower-prime witness sources.

**Derivation / open obligation:** D2 proves full zero-multiplicity set card equals native goldbachSet; R005-0012 shows all such rows belong to O.

**Depends on:** GBC-R005-0012, GBC-REL-0031

**Sources:** KR-D2, V71-C9

### GBC-R005-0014 — Registered strict deficit reinterpretation

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For M≥3, no Goldbach witness iff I(O)=|O|+R(O) iff I(F)=|F|+R(F), using native h. Each equality is exact bookkeeping, not a new independent inequality.

**Derivation / open obligation:** Source incidence identity: |F|+R(F)=|Z(F)|+I(F). Nonnegative cardinal zero iff equality. Restriction preserves signed deficit.

**Depends on:** GBC-R005-0010, GBC-R005-0011, GBC-R005-0013, GBC-MATH-0007

**Sources:** KR-D2, KR-D3

### GBC-R005-0015 — Safe mathematical adapter to the R004 countercase sets

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** For M≥3, M∈Cmid iff every r∈O(M) has h(r)>0; 2M∈Cfull iff that same statement; E=4 is excluded by 2+2.

**Derivation / open obligation:** Countercase iff zero witness finite set is empty; native multiplicity zero iff both endpoints prime; C9 midpoint image identifies 2M with even target.

**Depends on:** GBC-R005-0012, GBC-R005-0013, GBC-FIN-0008, GBC-MATH-0011

**Sources:** KR-D2, V71-C9-ACCEPTED

### GBC-R005-0016 — Full-frame/raw-incidence cannot be replaced termwise by odd-only sums

**Introduced:** R005 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** Generally I(F)≠I(O), R(F)≠R(O), and |F|≠|O|. The correct native bridge is the signed cancellation of R005-0010, not raw cardinality equality.

**Derivation / open obligation:** For M=3, F has two offsets while O has one. Thus raw carriers differ, although signed deficit is preserved.

**Depends on:** GBC-R005-0003, GBC-R005-0007, GBC-R005-0008, GBC-R005-0010

**Sources:** KR-D3

### GBC-R005-0017 — R004 Set/Finset adapter signatures require actual Lean replay

**Introduced:** R005 | **Type:** FORMALIZATION_GATE | **Evidence:** STAGED_NOT_COMPILED

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** A standalone Mathlib-only R004Draft typecheck, native C9 imported declarations, and compiling consumers are three separate validation gates; neither a source-text review nor a bounded Python oracle certifies any of these as Lean accepted.

**Derivation / open obligation:** Stage guarded import/replay commands and demand exact compiler logs and axiom reports. No executable lean/lake present in this environment.

**Depends on:** GBC-FIN-0023, GBC-FIN-0029

**Sources:** KR-E1, V71-C12-ACCEPTED

### GBC-R005-0018 — C12 native restored floor is accepted but no automatic positivity

**Introduced:** R005 | **Type:** SOURCE_REPORTED_HOST_ACCEPTED_CONDITIONAL | **Evidence:** HOST_ACCEPTED_ISOLATED_STAGING_FOR_NAMED_SOURCE_ONLY

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** V71 C12 proves CarrierFloor12=CarrierFloor11+BoundaryFloor+PrimeRecovery and lower-bounds the actual aligned native carrier, but does not discharge the explicit all-midpoint strict-margin condition.

**Derivation / open obligation:** Preserve host-accepted C12 receipts (214 core, five consumer), inherited cutoff/physical carrier hypotheses, and uninstalled baseline. No universal margin in receipt.

**Depends on:** GBC-FIN-0027, GBC-MATH-0018

**Sources:** V71-C12-ACCEPTED

### GBC-R005-0019 — C13 disjoint credit partition is pending host replay

**Introduced:** R005 | **Type:** FORMALIZATION_GATE | **Evidence:** SOURCE_PREPARED_HOST_PENDING

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** C13 proposed disjoint owner-label credit aggregation and four square/mixed species partition; ProofFix1 repairs a failed proof step and still requires a 234-core/six-consumer host receipt. Not an accepted theorem at this point.

**Derivation / open obligation:** Do not merge pending C13 credit floor with accepted C12 count in a claimed compiled all-target inequality.

**Depends on:** GBC-R005-0018, GBC-FIN-0027

**Sources:** V71-C13-FIXPENDING, V71-C13-PLAN

### GBC-R005-0020 — Wave-Shear and translated CRT bridge remains conditional

**Introduced:** R005 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_PHYSICAL_BRIDGE

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** KernelReview G1 derives local exact cancellation and period replication but retained anchorwise inequality h_bridge: finalSurvivorsTelescope≤card(goldbachSet M) at fixed midpoint. Wave/Shear phase algebra alone does not remove this bridge.

**Derivation / open obligation:** Inspect physical fixed-target versus shifted phase target, preserve h_bridge until a source-independent proof is supplied.

**Depends on:** GBC-OP-0012, GBC-FIN-0031, GBC-MATH-0020

**Sources:** KR-G1

### GBC-R005-0021 — Independent strict-margin closure is not supplied by the R005 signed cancellation

**Introduced:** R005 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_UNIFORM_STRICT_MARGIN

**Domain:** For M≥3, on the native full offset frame or its typed odd-source subcarrier; multiplicity h:full→ℕ as defined; all conditions explicit.

**Statement:** R005-0010 and R005-0014 rewrite exact nonnegative Goldbach cardinality. Universal strict positivity needs a separately established lower/upper bound with matched physical carriers, or a certified counterexample.

**Derivation / open obligation:** The identity equals the witness count and cannot furnish a lower bound >0 without additional independent input.

**Depends on:** GBC-R005-0014, GBC-FIN-0031

**Sources:** PR-V69, V71-C12-ACCEPTED

### GBC-R006-0001 — Lower prime-source physical carrier

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** P_M={p∈ℕ:3≤p≤M and Nat.Prime p}; P_M is in bijection with the lower-prime portions of the R005 odd MUR witness carrier, but contains additional coordinates with composite mirrored endpoint.

**Derivation / open obligation:** Physical lower endpoint p=M−R lies in [3,M], parity odd; restrict lower endpoint primality but not upper.

**Depends on:** GBC-R005-0002, GBC-R005-0013

**Sources:** KR-F3, KR-D2

### GBC-R006-0002 — Upper composite interval and strict-owner horizon

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For p∈P_M and E=2M, t=E−p obeys M≤t≤E−3, t odd; M>floor sqrt(E−3) for all M≥3. Thus every prime q≤floor sqrt(E−3) dividing t is a proper divisor.

**Derivation / open obligation:** M²>2M−3 for M≥3. Every t has t≥M and q≤sqrt(E−3)<M≤t; no upper self-prime exception.

**Depends on:** GBC-R006-0001, GBC-MATH-0003

**Sources:** KR-F4, KR-F3

### GBC-R006-0003 — Complete possible upper owner-prime horizon

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** Q_E={q prime: 3≤q≤floor sqrt(E−3)}. If t=E−p is an odd composite with p∈P_M, a smallest proper prime q|t lies in Q_E.

**Derivation / open obligation:** Every composite t has a prime factor q≤sqrt(t)≤sqrt(E−3); t is odd so q≥3.

**Depends on:** GBC-R006-0002

**Sources:** KR-F3, KR-F4

### GBC-R006-0004 — Source-conditioned physical upper strike set

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For q∈Q_E define H_q(E)={p∈P_M:q|(E−p)}. These are properly upper-blocked prime-source coordinates; the source prime p=q is not itself an upper-self-zero because E−p>q.

**Derivation / open obligation:** Definition; physical strict-owner guarantee follows from R006-0002.

**Depends on:** GBC-R006-0001, GBC-R006-0002

**Sources:** KR-F1, KR-F3

### GBC-R006-0005 — Exact upper-blocked source union

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** B_E={p∈P_M : E−p composite}=⋃_{q∈Q_E}H_q(E).

**Derivation / open obligation:** Forward by least prime divisor; reverse since q strictly divides upper endpoint and upper≥3.

**Depends on:** GBC-R006-0003, GBC-R006-0004

**Sources:** KR-F3

### GBC-R006-0006 — Prime-pair source survivor complement

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** G_E=P_M\B_E={p∈P_M:Nat.Prime(E−p)} and |G_E|=|UnitProgression.goldbachSet M| for M≥3.

**Derivation / open obligation:** An odd number≥3 is prime iff not composite; reflection is a bijection into the native source-prime representation.

**Depends on:** GBC-R006-0005, GBC-R005-0013

**Sources:** KR-D2, KR-F3

### GBC-R006-0007 — Upper-first-owner disjoint cells

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For q∈Q_E, Owner_q(E)=H_q(E)\⋃_{r∈Q_E, r<q}H_r(E). Distinct owner cells disjoint and their union is B_E.

**Derivation / open obligation:** Choose the least odd prime q properly dividing t. Canonical minimum gives a disjoint partition.

**Depends on:** GBC-R006-0004, GBC-R006-0005

**Sources:** KR-F1, KR-F3

### GBC-R006-0008 — Source first-owner cardinality conservation

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** |P_M|=|G_E|+Σ_{q∈Q_E}|Owner_q(E)|. The equality is exact on prime-source coordinates only.

**Derivation / open obligation:** Finite disjoint partition by the smallest upper proper prime factor.

**Depends on:** GBC-R006-0006, GBC-R006-0007

**Sources:** KR-F3

### GBC-R006-0009 — Resonant upper-prime singleton strike

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** If q∈Q_E and q|E, then H_q(E)={q}. In particular |H_q(E)|=1 even though the unrestricted modular ray can hit many integers.

**Derivation / open obligation:** q|(E−p) iff q|p; prime p then p=q. q∈P_M because q≤sqrt(E−3)<M; upper E−q remains composite.

**Depends on:** GBC-R006-0001, GBC-R006-0004

**Sources:** KR-F2, V71-C12-GAPS

### GBC-R006-0010 — Distinct resonant owners have disjoint source strikes

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** If distinct q,r∈Q_E both divide E, H_q(E)∩H_r(E)=∅.

**Derivation / open obligation:** Singleton sets {q} and {r} are disjoint.

**Depends on:** GBC-R006-0009

**Sources:** KR-F2

### GBC-R006-0011 — Resonant first-owner credit cannot exceed singleton

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** If q∈Q_E divides E, Owner_q(E) is either {q} or empty according as the upper endpoint E−q has no smaller Q_E divisor or already has one.

**Derivation / open obligation:** Owner_q=H_q minus earlier hit union, and H_q={q}.

**Depends on:** GBC-R006-0007, GBC-R006-0009

**Sources:** KR-F3

### GBC-R006-0012 — Nonresonant odd residue selection

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For q∈Q_E odd prime, there is exactly one odd residue β_q in [0,2q) satisfying β_q≡E mod q. Explicitly β=E%q if odd and E%q+q if even.

**Derivation / open obligation:** Odd q makes the two lifts a and a+q have opposite parities.

**Depends on:** GBC-R006-0004, GBC-OP-0030

**Sources:** WV-REF, KR-F2

### GBC-R006-0013 — Raw physically clipped odd phase population

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** A_q(E)=#{odd x∈[3,M]:q|(E−x)}=⌊(M−β_q)/(2q)⌋−⌊(2−β_q)/(2q)⌋, where divisions in this formula are mathematical floor on ℤ.

**Derivation / open obligation:** Count the integers n with 3≤β+2qn≤M by subtracting two floor counts.

**Depends on:** GBC-R006-0012

**Sources:** KR-F1, WV-REF

### GBC-R006-0014 — Exact Euclidean Wave–Shear boundary bit

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For B=M−2≥1, d=2q, B=kd+h (0≤h<d), γ=(β_q−3) mod d, one has A_q(E)=k+1[γ<h].

**Derivation / open obligation:** The physical odd interval consists of B consecutive integer slots beginning at 3. Each d block includes one β residue and the clipped boundary bit is determined by γ<h.

**Depends on:** GBC-R006-0013, GBC-OP-0029

**Sources:** WV-REF, PR-B118

### GBC-R006-0015 — Upper-hit subset raw odd occupancy

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For every q∈Q_E, |H_q(E)|≤A_q(E). Equality need not hold because odd progression positions can be composite lower sources.

**Derivation / open obligation:** The inclusion P_M⊆odd [3,M] restricts the raw phase set.

**Depends on:** GBC-R006-0004, GBC-R006-0013

**Sources:** KR-F1

### GBC-R006-0016 — Resonance-corrected phase cap

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** Let U_q(E)=1 when q|E and U_q(E)=A_q(E) otherwise. Then |H_q(E)|≤U_q(E). All terms are independent of upper-endpoint primality.

**Derivation / open obligation:** Resonance gives exact singleton; nonresonance bounded by the entire odd physical progression.

**Depends on:** GBC-R006-0009, GBC-R006-0015

**Sources:** KR-F2, V71-C12-GAPS

### GBC-R006-0017 — Prime-source stage survivor for arbitrary modulus prefix

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For any J⊆Q_E, S_J(E)=P_M\⋃_{q∈J}H_q(E). For q∉J, S_{J∪{q}}=S_J\H_q.

**Derivation / open obligation:** Elementary finite-set filter and complement laws.

**Depends on:** GBC-R006-0001, GBC-R006-0004

**Sources:** KR-F1, KR-F3

### GBC-R006-0018 — Uniform arbitrary-subset upper-owner capacity bound

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For J⊆Q_E and U_q from R006-0016, the number of upper-blocked sources remaining in S_J is at most Σ_{q∈Q_E\J} U_q(E).

**Derivation / open obligation:** Every remaining bad source is in at least one H_q with q not in J. Finite union cardinal≤sum of hit cardinal≤Σ U_q.

**Depends on:** GBC-R006-0005, GBC-R006-0016, GBC-R006-0017

**Sources:** KR-F3

### GBC-R006-0019 — Independent physical hybrid lower certificate

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** Define B_J(E)=|S_J(E)|−Σ_{q∈Q_E\J}U_q(E) as an integer. Then B_J(E)≤|G_E| for every J⊆Q_E.

**Derivation / open obligation:** The portion of S_J lost to unprocessed owner hits is bounded by the nonnegative capacity sum. Cast cardinals to ℤ before subtracting.

**Depends on:** GBC-R006-0006, GBC-R006-0018

**Sources:** KR-F1, KR-F3

### GBC-R006-0020 — Hybrid certificate is monotone along source owner stages

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** If q∈Q_E\J then B_{J∪{q}}(E)−B_J(E)=U_q(E)−|S_J(E)∩H_q(E)|≥0.

**Derivation / open obligation:** S_{J∪{q}} removes precisely the fresh hit population; U_q bounds its size.

**Depends on:** GBC-R006-0016, GBC-R006-0017, GBC-R006-0019

**Sources:** KR-F1, KR-F3

### GBC-R006-0021 — Full-frontier certificate recovers witness population

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For J=Q_E, B_J(E)=|G_E|. The certificate is exact but calculating a full frontier does not constitute an analytic uniform margin.

**Derivation / open obligation:** S_Q=G_E and the tail sum is empty.

**Depends on:** GBC-R006-0006, GBC-R006-0019

**Sources:** KR-F3

### GBC-R006-0022 — Positive independent physical certificate implies Goldbach

**Introduced:** R006 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** For E even≥6, if some J⊆Q_E satisfies B_J(E)≥1, then 2M=E has an unordered odd-prime representation. This is universally quantified but conditional.

**Derivation / open obligation:** |G_E|≥B_J≥1 gives p∈P_M with E−p prime. J and U may be computed from divisibility and lower source primality, not witness counts.

**Depends on:** GBC-R006-0006, GBC-R006-0019, GBC-R005-0015

**Sources:** KR-F3, V71-C12-GAPS

### GBC-R006-0023 — No nontrivial universal strict bound follows solely from Euclidean decomposition

**Introduced:** R006 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_ALL_EVEN_STRICT_MARGIN

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** The equalities B=kd+h and A=k+boundaryBit alone do not establish B_J(E)>0 uniformly; a further phase/prime-source/owner overlap estimate or native floor is needed.

**Derivation / open obligation:** Quantitative positivity is logically stronger than exact conservation. Guard fixed E versus translated phase and same-carrier hypotheses.

**Depends on:** GBC-R006-0014, GBC-R006-0022, GBC-R005-0021

**Sources:** KR-G1-CAPSTONE-SOURCE, V71-C12-GAPS

### GBC-R006-0024 — Bounded owner and hybrid audit evidence

**Introduced:** R006 | **Type:** FINITE_VERIFIED | **Evidence:** FINITE_PYTHON_ORACLES_PASSED

**Domain:** Even targets E∈{6,8,...,6000,10000,14002,17654,19998,25000,39998}.

**Statement:** An independent sieve and trial-division oracle agree on the exact upper-first-owner partition, resonance singleton and Wave–Shear phase counts for 3,004 even targets, E=6..6000 plus six selected larger cases.

**Derivation / open obligation:** Reproducible R006_Independent_Audit.json: 701254 owner rows, 42473 direct phase comparisons, and independent upper endpoint primality comparisons; finite only.

**Depends on:** GBC-R006-0008, GBC-R006-0014, GBC-R006-0020

**Sources:** KR-F3, PR-B118

### GBC-R006-0025 — Kernel C13 disjoint credit acceptance remains pending

**Introduced:** R006 | **Type:** FORMALIZATION_GATE | **Evidence:** SOURCE_PREPARED_HOST_PENDING

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** Current LedgerLog says C12 ProofFix1 accepted in isolated staging (214 core, 5 consumer). C13 v1 failed in four-species finite cardinality proof and C13 ProofFix1 is source-prepared awaiting host acceptance (234 core, 6 consumer expected).

**Derivation / open obligation:** Do not promote staged C13 nor retrofit preceding record statuses without actual host receipts.

**Depends on:** GBC-R005-0018, GBC-R005-0019

**Sources:** V71-C12-ACCEPTED, V71-C13-REPAIR-CURRENT

### GBC-R006-0026 — R005 signed frame to R006 source carrier bridge

**Introduced:** R006 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** R006 P_M is the prime-lower-source subset of the R005 odd offset frame under p=M−R. First-owner upper cells restrict the R005 physical blocked set to lower-prime sources; the excluded lower-composite portion is not silently discarded in a full native capacity inequality.

**Derivation / open obligation:** Map r↦M−r gives a bijection between the prime-lower offset subset and P_M. The source-specific bad set is an intersection of the physical full bad set with the prime-lower subset.

**Depends on:** GBC-R005-0010, GBC-R005-0013, GBC-R006-0001, GBC-R006-0005

**Sources:** KR-F3, KR-F4

### GBC-R006-0027 — Flicker transport requires independent target-aligned comparison

**Introduced:** R006 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_WAVE_TRANSPORT_BRIDGE

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** An exact physical phase period or signed Wave translation can compute the upper owner H_q under movement, but does not automatically preserve a positive B_J across changing E, changing Q_E, or changing source P_M.

**Derivation / open obligation:** A transport theorem must include entrant/loss terms, new q activation at square thresholds, and reindexing of source-prime sets, at the actual fixed target.

**Depends on:** GBC-R006-0019, GBC-R005-0020

**Sources:** KR-G1-CAPSTONE-SOURCE, KR-F2

### GBC-R006-0028 — Native C12 Raw/Q*/J typed injection pending

**Introduced:** R006 | **Type:** FORMALIZATION_GATE | **Evidence:** OPEN_NATIVE_RAW_QSTAR_J_BRIDGE

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** R006 source-first capacity is a genuine physical subcarrier certificate. It is not identical to C12 Raw/Q*/J and cannot be added to the V71 bilateral envelope without a type-level injection and proof that owner/credit populations are not duplicated.

**Derivation / open obligation:** Compare exact midpoint M, cutoff z, source masks, resonance K, paired-owner species J and all strict boundary conventions before composing counts.

**Depends on:** GBC-R006-0026, GBC-R005-0018

**Sources:** V71-C12-ACCEPTED, V71-C12-GAPS

### GBC-R006-0029 — Source-reported exact native unshifted survivor telescope

**Introduced:** R006 | **Type:** SOURCE_REPORTED_LEAN_THEOREM | **Evidence:** SOURCE_STATIC_REVIEW_NOT_FRESH_HOST

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** KernelReview G3 records the existing native theorem physical_telescope_eq_goldbach_card: finalSurvivorsTelescope at actual physical M with physicalSBeforeOdd and physicalNewHitsOdd equals goldbachSet(M).card for M≥3. This is the unshifted, physically matched telescope.

**Derivation / open obligation:** Uses G2 physical_telescope_eq_final_survivors and G3 finalOddSurvivors_eq_zeroMultiplicity then reflected cardinal bridge; imported theorem source-reviewed, no new host replay.

**Depends on:** GBC-R005-0013, GBC-R005-0020

**Sources:** KR-G2, KR-G3

### GBC-R006-0030 — Source-reported exact native signed physical discrepancy criterion

**Introduced:** R006 | **Type:** SOURCE_REPORTED_LEAN_THEOREM | **Evidence:** SOURCE_STATIC_REVIEW_NOT_FRESH_HOST

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** KernelReview G3 reports for M≥3: physicalSignedDiscrepancy(M)+card(goldbachSet M)=physicalIdealMass(M), and card(goldbachSet M)>0 iff physicalSignedDiscrepancy(M)<physicalIdealMass(M).

**Derivation / open obligation:** Exact telescope algebra with matched physical M; strict inequality still needs an independent upper bound below the ideal mass.

**Depends on:** GBC-R006-0029, GBC-R005-0010

**Sources:** KR-G3

### GBC-R006-0031 — G1 shifted phase bridge not discharged by G3 unshifted equality

**Introduced:** R006 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_TRANSLATED_TARGET_BRIDGE

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** The G3 unshifted physical telescope equality does not automatically prove the G1 h_bridge for translatedN(M,a) at a shifted phase a, because translated hits concern a different physical target.

**Derivation / open obligation:** Any such bridge needs an independent phase/physical-target alignment theorem, not substitution of distinct functions.

**Depends on:** GBC-R006-0029, GBC-R005-0020

**Sources:** KR-G1-CAPSTONE-SOURCE, KR-G3

### GBC-R006-0032 — Native quotient geometric upper envelope and its limitation

**Introduced:** R006 | **Type:** SOURCE_REPORTED_LEAN_CONDITIONAL | **Evidence:** SOURCE_STATIC_REVIEW_NOT_FRESH_HOST

**Domain:** For even E=2M with M≥3, and the exact bounded physical carriers and predicates explicitly displayed.

**Statement:** G2 source reports ZRayCapacity(M,p)=(2M)/p and physicalRawHitsOdd≤ZRayCapacity. G2/G3 physical prefix/tail upper budgets imply Goldbach only when an independent strict physical reserve bound is supplied.

**Derivation / open obligation:** Upper bound is on raw hits across the physical target; the source-first refined cap is a different carrier, needing typed injection. Neither automatically proves strict positivity.

**Depends on:** GBC-R006-0019, GBC-R006-0030

**Sources:** KR-G2, KR-G3

### GBC-R007-0001 — Physical odd lower source partition

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** O_M={x odd:3≤x≤M} is disjoint union P_M ⊔ C_M, where P_M contains exactly prime x and C_M contains exactly composite x.

**Derivation / open obligation:** Odd x≥3 is either prime or composite, with disjoint predicates; finite partition gives |O|=|P|+|C|.

**Depends on:** GBC-R006-0001, GBC-R005-0002

**Sources:** KR-F3

### GBC-R007-0002 — C13 native credit has composite lower endpoint

**Introduced:** R007 | **Type:** SOURCE_REPORTED_CONDITIONAL | **Evidence:** SOURCE_PREPARED_NOT_HOST_ACCEPTED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** On the admissible C13 cubic frontier, every lower coordinate L in the counted native J credit satisfies L=p*ℓ with prime p≤ℓ and p≥3, so L composite.

**Derivation / open obligation:** Source-prepared C13 uses ordered semiprime endpoints and unique proper owner; requires C13 native cubic and owner hypotheses for transfer.

**Depends on:** GBC-R007-0001, GBC-R005-0018

**Sources:** V71-C13-HANDOFF

### GBC-R007-0003 — Native resonant K lower coordinate is composite

**Introduced:** R007 | **Type:** SOURCE_REPORTED_LEAN_THEOREM | **Evidence:** HOST_ACCEPTED_ISOLATED_STAGING_FOR_NAMED_SOURCE_ONLY

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** The accepted C12 native resonant remainder K consists of composite lower endpoints on the aligned physical cofactor carrier, not prime lower sources.

**Derivation / open obligation:** C12 host-accepted statement; cannot identify K with unrestricted q|E source-prime singleton without typed carrier map.

**Depends on:** GBC-R007-0001, GBC-R005-0018

**Sources:** V71-C12-ACCEPTED, V71-C12-GAPS

### GBC-R007-0004 — Prime-source disjointness from native composite credits

**Introduced:** R007 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** OPEN_TYPED_CARRIER_MAPPING

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** After a proved common-lower-coordinate embedding, the R006 prime lower-source subcarrier has empty intersection with C13 J composite/composite credits and C12 composite-lower K.

**Derivation / open obligation:** Prime and composite predicates exclude one another. This is a conditional cross-carrier statement: maps and cutoff alignment must be proved.

**Depends on:** GBC-R007-0001, GBC-R007-0002, GBC-R007-0003

**Sources:** V71-C13-HANDOFF, V71-C12-ACCEPTED

### GBC-R007-0005 — Do not add native J credit into a source-first budget

**Introduced:** R007 | **Type:** FORMALIZATION_GATE | **Evidence:** OPEN_FULL_CARRIER_SIGNED_BRIDGE

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** The R006 source-prime Goldbach certificate has no composite lower rows to credit; native J is a composite/composite overlap correction in a larger physical carrier and cannot simply be added to B_J.

**Derivation / open obligation:** The physical owner ledger must first partition the full carrier and track signed contributions and boundary identities. Otherwise a numeric transfer may double count or have no defined injection.

**Depends on:** GBC-R007-0004, GBC-R006-0028

**Sources:** V71-C13-HANDOFF, KR-F3

### GBC-R007-0006 — Small-prime Prefix wheel for an odd source

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** W_b=∏{s:3≤s≤b and s prime}; gcd(x,W_b)=1 precisely when no odd prime s≤b divides x.

**Derivation / open obligation:** Prime-power-free product and elementary divisibility; b below 3 gives W_b=1. The mask is arithmetic, not primality.

**Depends on:** GBC-OP-0009, GBC-R007-0001

**Sources:** WV-REF, R007-PRIMARY-AUDIT

### GBC-R007-0007 — Prime-self-rescued Prefix physical carrier

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** T_b(M)={odd x∈[3,M]:(x prime and x≤b) OR gcd(x,W_b)=1}. This is a finite sieve over the actual physical lower interval.

**Derivation / open obligation:** Prime-self rows are restored before computing a physical upper-owner cap; no translation to an unphysical full CRT period.

**Depends on:** GBC-R007-0006, GBC-R006-0001

**Sources:** PR-REBASE, R007-PRIMARY-AUDIT

### GBC-R007-0008 — Prefix retains every prime lower source

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** P_M⊆T_b(M) for every b≥0.

**Derivation / open obligation:** If prime x≤b, self-exception; if x>b, no prime≤b can divide x, hence coprime.

**Depends on:** GBC-R007-0007, GBC-R006-0001

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0009 — Prefix-cutoff refinement is nested

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** For b≤c, P_M⊆T_c(M)⊆T_b(M).

**Derivation / open obligation:** A composite rejected by b remains rejected by c; a prime is retained for both, possibly transferring from gcd-safe to the self-exception term.

**Depends on:** GBC-R007-0008

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0010 — Complete Prefix up to the source square root

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** For b≥floor(sqrt(M)), T_b(M)=P_M.

**Derivation / open obligation:** Every odd composite x≤M has a prime divisor≤sqrt(x)≤sqrt(M) and cannot be a prime-self row. This is an exact sieve but uses cutoff as large as square root.

**Depends on:** GBC-R007-0007, GBC-R007-0008

**Sources:** R007-SECONDARY-AUDIT

### GBC-R007-0011 — Self-prime correction is necessary

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** The plain gcd-only Prefix may omit genuine prime lower sources x≤b; the self-prime union restores them exactly.

**Derivation / open obligation:** For E=10, source prime 3 participates in 3+7, yet gcd(3,3*5)≠1.

**Depends on:** GBC-R007-0007, GBC-REL-0016

**Sources:** WV-REF, R007-PRIMARY-AUDIT

### GBC-R007-0012 — Factorial anchor resets the lower-residue Prefix

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** If W_b|A (for example b! for integer b≥3), then x=jA+r implies gcd(x,W_b)=gcd(r,W_b); for x>b the Prefix condition is a function of r alone.

**Derivation / open obligation:** Residue fibers are synchronized while quotient j moves; the x≤b prime-self exceptions are separately checked.

**Depends on:** GBC-R007-0006, GBC-OP-0008

**Sources:** WV-REF, R007-PRIMARY-AUDIT

### GBC-R007-0013 — Upper-owner affine shear in anchored coordinates

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** For x=jA+r, q|E-x iff j*A+r≡E (mod q). If q|A this reduces to r≡E (mod q); for prime q∤A the j-phase has exact period q.

**Derivation / open obligation:** Euclidean reduction; q∤A has invertible A mod q, but the physical interval may clip the cycle, and no global phase equidistribution is asserted.

**Depends on:** GBC-R007-0012, GBC-R006-0012

**Sources:** WV-REF, KR-F1

### GBC-R007-0014 — Physically clipped raw odd upper-owner hits

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** R_q(E)={odd x∈[3,M]:q|(E-x)} for odd prime q in Q_E; q hits any lower prime source only inside this set.

**Derivation / open obligation:** Native target and source physically fixed; the count is finite and equivalent to exact quotient plus residual boundary-bit formulas in R006.

**Depends on:** GBC-R006-0013, GBC-R007-0001

**Sources:** KR-F2, R007-PRIMARY-AUDIT

### GBC-R007-0015 — Processed-stage raw obstruction union

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** D_J(E)=⋃_{r∈J}R_r(E), and the R006 exact remaining prime sources satisfy S_J=P_M\D_J.

**Derivation / open obligation:** Intersections with P_M turn unrestricted raw divisibility into exact prime-source hits; the prime-source side is never replaced by whole O_M.

**Depends on:** GBC-R007-0014, GBC-R006-0017

**Sources:** KR-F3, R007-PRIMARY-AUDIT

### GBC-R007-0016 — Nonresonant Prefix-censored tail cap

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** For q∈Q_E\J with q∤E, U_{q,b,J}=|R_q∩(T_b\D_J)|. The true unprocessed q hits inside S_J are a subset.

**Derivation / open obligation:** P_M⊆T_b and S_J=P_M\D_J imply H_q∩S_J⊆R_q∩(T_b\D_J).

**Depends on:** GBC-R007-0008, GBC-R007-0014, GBC-R007-0015

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0017 — Resonant source cap is an exact bit

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** For q∈Q_E\J with q|E, U_{q,b,J}=1[q∈S_J]=|H_q∩S_J|; independent of cutoff b.

**Derivation / open obligation:** R006 resonant singleton H_q={q} and the source stage definition give exact 0/1 occupancy.

**Depends on:** GBC-R006-0009, GBC-R007-0015

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0018 — Hybrid Prefix and first-owner certificate

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** B_{b,J}(E)=|S_J|−Σ_{q∈Q_E\J}U_{q,b,J} (integer). For every cutoff b and stage J⊆Q_E, B_{b,J}≤|G(E)|.

**Derivation / open obligation:** Remaining blocked sources in S_J form union of H_q∩S_J; union bound and U_{q,b,J}≥|H_q∩S_J| prove the inequality.

**Depends on:** GBC-R007-0016, GBC-R007-0017, GBC-R006-0006

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0019 — R006 is the b=0 unprocessed-tail baseline

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** At J=∅ and b=0, R007 B_{0,∅}=R006 bare physical phase/resonance bound. For any J, B_{0,J}≥R006 B_J because R007 deletes raw odd rows already struck by J.

**Derivation / open obligation:** T_0=O_M; nonresonant cap is old odd cap minus already-struck raw rows; resonant cap 0/1≤the old one.

**Depends on:** GBC-R007-0018, GBC-R006-0019

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0020 — Monotonicity under Prefix refinement

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** For b≤c and any fixed J, B_{c,J}(E)≥B_{b,J}(E).

**Derivation / open obligation:** Every nonresonant tail cap decreases with T_c⊆T_b; resonant bits do not depend on b.

**Depends on:** GBC-R007-0018, GBC-R007-0009

**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT

### GBC-R007-0021 — Monotonicity under owner-stage enlargement

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** For J⊆J′⊆Q_E, B_{b,J′}(E)≥B_{b,J}(E).

**Derivation / open obligation:** For one added r: source-stage size drops by |S_J∩H_r|, while its old tail cap was at least that loss; surviving tail caps only decrease when D_J grows. Iterate.

**Depends on:** GBC-R007-0018, GBC-R007-0016, GBC-R007-0017

**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT

### GBC-R007-0022 — Full-owner stage exactness and no-oracle cutoff

**Introduced:** R007 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** At J=Q_E, B_{b,Q_E}(E)=|G(E)| for any b. At b≥floor(sqrt(M)), tail caps are exact source hits but sum may still overcount overlaps if J≠Q_E.

**Derivation / open obligation:** No tail remains for J=Q. For full b, T_b=P_M, so every cap counts actual source rows; a union bound can still repeat shared owners.

**Depends on:** GBC-R007-0018, GBC-R007-0010

**Sources:** R007-SECONDARY-AUDIT

### GBC-R007-0023 — Strict positivity gives a physical prime-pair witness

**Introduced:** R007 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** MATH_DERIVED_NOT_LEAN_COMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** For any E=2M≥6, b,J, B_{b,J}(E)≥1 ⇒ ∃ primes p≤M and E−p≥M such that p+(E−p)=E.

**Derivation / open obligation:** Since integer bound≤|G(E)|, positive implies nonempty source survivor set; R004 gives even-target countercase exclusion.

**Depends on:** GBC-R007-0018, GBC-FIN-0021

**Sources:** R007-PRIMARY-AUDIT

### GBC-R007-0024 — Independent finite audit of Prefix hybrid

**Introduced:** R007 | **Type:** FINITE_VERIFIED | **Evidence:** FINITE_PYTHON_ORACLES_PASSED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** Primary set audit checked 804 even targets, 19074 cutoff/stage certificates and 84306 individual tail-owner upper comparisons; independent trial division checked 135 targets and 3198 configurations. All passed.

**Derivation / open obligation:** Numerical audits compare literal source primality and clipped upper divisibility; finite certificates only.

**Depends on:** GBC-R007-0018, GBC-R007-0020, GBC-R007-0021

**Sources:** R007-PRIMARY-AUDIT, R007-SECONDARY-AUDIT

### GBC-R007-0025 — C13 owner-pair lower-composite credits cannot be a direct source-prime gain

**Introduced:** R007 | **Type:** FORMALIZATION_GATE | **Evidence:** OPEN_CARRIER_CROSSWALK

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** C13 semiprime/semiprime credit examples at E=302 have lower L=49 and 133 (both composite); they are outside R007 P_M. Any direct claim that adding these J credits raises B_{b,J} is invalid without reintroducing the full composite-lower ledger.

**Derivation / open obligation:** C13 source-prepared native rows 49,133; check composite factors and J support. This is a strict carrier type warning, not a refutation of native J.

**Depends on:** GBC-R007-0002, GBC-R007-0005, GBC-R007-0018

**Sources:** V71-C13-HANDOFF, KR-F3

### GBC-R007-0026 — V71 acceptance status and host gate

**Introduced:** R007 | **Type:** FORMALIZATION_GATE | **Evidence:** C13_PENDING_HOST_R007_UNCOMPILED

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** V71 C12 is host accepted isolated with 214 core/5 consumers; C13 ProofFix1 source is prepared but no accepted host receipt was found in R007 review. R007 native adapter has not been compiled.

**Derivation / open obligation:** Receipt separation between static KernelReview, host staged and installed V70; no automatic source acceptance.

**Depends on:** GBC-R006-0025, GBC-R007-0024

**Sources:** V71-C12-ACCEPTED, V71-C13-REPAIR-R007

### GBC-R007-0027 — G3 physical signed telescope shares endpoint, not intermediary capacities

**Introduced:** R007 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** OPEN_TYPED_INTERMEDIATE_BRIDGE

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** KR-G3 identifies native unshifted physical survivors with goldbachSet cardinality; R007 source first-stage bound applies to the same final witness set after R004, but native Raw/Q*/K/J intermediate counts need separate typed embeddings.

**Derivation / open obligation:** Final cardinal target can be shared without termwise equality of full versus prime-source carriers.

**Depends on:** GBC-R006-0029, GBC-R007-0018, GBC-R007-0005

**Sources:** KR-G3, V71-C13-HANDOFF

### GBC-R007-0028 — All-even margin remains an independent open theorem

**Introduced:** R007 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_NONCIRCULAR_ALL_TARGET_MARGIN

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** Neither the nested Prefix upper masks nor the exact finite owner-stage bound establish ∀M≥3 ∃b,J with B_{b,J}(2M)>0 at a non-circular, uniformly controlled cutoff/stage. Final full-stage B=G is an identity, not a new proof.

**Derivation / open obligation:** Need explicit independent lower bound for retained prime sources versus physical capacities, preferably with b and owner-stage constrained independently of the unknown Goldbach witness population.

**Depends on:** GBC-R007-0023, GBC-R007-0027, GBC-R006-0023

**Sources:** KR-G3, V71-C13-HANDOFF

### GBC-R007-0029 — R008 full-carrier signed owner-credit transfer required

**Introduced:** R007 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_FULL_CARRIER_NATIVE_MAP

**Domain:** E=2M≥6; all sets physically clipped as stated; J subset upper-owner horizon Q_E; b≥0

**Statement:** R008 must prove an aligned finite-set decomposition relating P_M and C_M to native C12 Raw/Qstar/K, C13 composite/composite J, endpoint self-prime rescue and square/mixed species, then establish an independently strict envelope.

**Derivation / open obligation:** Prove coordinate map and inverse with identical M,z and physical clipping, and owner disjointness before any cardinal addition. Do not mix C13 credit and R007 P-M.

**Depends on:** GBC-R007-0005, GBC-R007-0025, GBC-R007-0028

**Sources:** V71-C13-HANDOFF, V71-C12-GAPS

### GBC-R008-0001 — Canonical odd physical lower carrier

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** A_M={x∈ℕ | 3≤x≤M and x odd}; mirror U_E(x)=E−x with E=2M.

**Derivation / open obligation:** On A, both endpoints odd≥3; x↦R=M−x bijects A with the parity-controlled MUR radius rows.

**Depends on:** GBC-R007-0001, GBC-REL-0001

**Sources:** KR-F3, KR-G3

### GBC-R008-0002 — Exact lower mirror coordinate

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** For x∈A_M, R=M−x satisfies 0≤R≤M−3; (M−R,M+R)=(x,E−x). The inverse on restricted parity radii is x=M−R.

**Derivation / open obligation:** Use natural subtraction inequalities x≤M and x≥3; end mirroring preserves sum E.

**Depends on:** GBC-R008-0001, GBC-R005-0001

**Sources:** KR-F3, KR-G3

### GBC-R008-0003 — Lower and upper primality predicates

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** LPrime(x)⇔Nat.Prime(x); UPrime(x)⇔Nat.Prime(E−x) on A_M.

**Derivation / open obligation:** All endpoints ≥3, so odd primality/compositeness is a dichotomy; avoids conflating native gcd-conditional Prefix with primality.

**Depends on:** GBC-R008-0001, GBC-R007-0011

**Sources:** KR-G3

### GBC-R008-0004 — Four mutually exclusive physical cells

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** PP=LPrime∩UPrime; PC=LPrime∩¬UPrime; CP=¬LPrime∩UPrime; CC=¬LPrime∩¬UPrime, all restricted to A_M.

**Derivation / open obligation:** Finite intersection of binary endpoint predicates gives pairwise disjoint cells whose union is A_M.

**Depends on:** GBC-R008-0003

**Sources:** R008-PRIMARY

### GBC-R008-0005 — Four-cell cardinality conservation

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** |A_M|=|PP|+|PC|+|CP|+|CC|.

**Derivation / open obligation:** Disjoint union; do not conflate the 4 cells with C13 four square/mixed subcells of a subset of CC.

**Depends on:** GBC-R008-0004

**Sources:** R008-PRIMARY, KR-G4

### GBC-R008-0006 — Prime-source partition across upper outcome

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** P_M=PP ⊔ PC and C_M=CP ⊔ CC; the prime-source final Goldbach count is |PP|.

**Derivation / open obligation:** Direct restrict the four-cell partition to its prime/composite lower-source halves.

**Depends on:** GBC-R008-0004, GBC-R006-0001

**Sources:** R008-PRIMARY, KR-G3

### GBC-R008-0007 — Upper-composite shadow intersection identities

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** Ubad_M={x∈A_M | ¬Prime(E−x)}=PC ⊔ CC; C_M∩Ubad_M=CC.

**Derivation / open obligation:** Full odd upper shadow differs from its prime-source projection PC. The C13 overlap may occur only in CC.

**Depends on:** GBC-R008-0004, GBC-R007-0002

**Sources:** R008-PRIMARY, V71-C13-HANDOFF

### GBC-R008-0008 — Signed full-carrier four-cell identity

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** |PP|=|A_M|−|C_M|−|Ubad_M|+|CC| interpreted in ℤ.

**Derivation / open obligation:** Expand each cardinality by disjoint cells. This equality does not require asymptotics, CRT independence or Goldbach assumption.

**Depends on:** GBC-R008-0005, GBC-R008-0006, GBC-R008-0007

**Sources:** R008-PRIMARY, KR-G4

### GBC-R008-0009 — Source-prime ledger exact equivalence

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** |PP|=|P_M|−|PC|=|P_M|−|Ubad_M|+|CC| over ℤ.

**Derivation / open obligation:** Use |P_M|=|PP|+|PC|, |Ubad_M|=|PC|+|CC|. Credit |CC| here belongs ONLY to full-upper-shadow accounting.

**Depends on:** GBC-R008-0006, GBC-R008-0007

**Sources:** R008-PRIMARY

### GBC-R008-0010 — Prefix retained carrier is not prime-source carrier

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** For any b≥0, T_b={x∈A_M: for all odd prime p≤b, p∤x or x=p}; P_M⊆T_b. Composite x can remain in T_b.

**Derivation / open obligation:** This is R007 self-prime rescue in proper-divisor form. The full carrier needed for native C13 credits is T_b, not P_M.

**Depends on:** GBC-R007-0007, GBC-R008-0006

**Sources:** KR-F1, R008-SECONDARY

### GBC-R008-0011 — Residual composite and upper-shadow Prefix cuts

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** X_b=T_b∩C_M, Y_b=T_b∩Ubad_M, J_b^*=X_b∩Y_b=T_b∩CC.

**Derivation / open obligation:** All terms have same target M and identical clipping; J_b^* is the complete double-composite overlap IN the Prefix, not native C13 J.

**Depends on:** GBC-R008-0007, GBC-R008-0010

**Sources:** R008-PRIMARY

### GBC-R008-0012 — Exact Prefix-renormalized four-cell equation

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** |PP|=|T_b|−|X_b|−|Y_b|+|J_b^*| in ℤ.

**Derivation / open obligation:** P_M⊆T_b, so PP⊆T_b; expand T_b into its four disjoint endpoint-primality cells.

**Depends on:** GBC-R008-0008, GBC-R008-0011

**Sources:** R008-PRIMARY, R008-SECONDARY

### GBC-R008-0013 — Sound partial composite credit certificate

**Introduced:** R008 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** For any J⊆J_b^* and nonnegative integer Xcap≥|X_b|, Ycap≥|Y_b|, then |T_b|−Xcap−Ycap+|J|≤|PP| over ℤ.

**Derivation / open obligation:** Replace exact X and Y by upper bounds and exact overlap by a subset lower bound. No independent positivity follows.

**Depends on:** GBC-R008-0012

**Sources:** R008-PRIMARY

### GBC-R008-0014 — Physical upper-owner horizon

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** Q_E={odd prime q:q²≤E−3}; for x∈A_M, U_E(x) composite iff ∃q∈Q_E, q | U_E(x) and q<U_E(x).

**Derivation / open obligation:** If upper endpoint composite, least prime factor q satisfies q²≤U_E(x)≤E−3. Converse is proper divisor test.

**Depends on:** GBC-R006-0005, GBC-R008-0001

**Sources:** KR-F3, R008-SECONDARY

### GBC-R008-0015 — Physical proper upper q-hit set on Prefix

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** H_q(T_b)={x∈T_b:q|E−x and E−x>q}; Y_b=⋃_{q∈Q_E}H_q(T_b).

**Derivation / open obligation:** Direct least-factor classification, preserving endpoint self-prime rescue. Union is on T_b not P_M.

**Depends on:** GBC-R008-0011, GBC-R008-0014

**Sources:** R008-PRIMARY, KR-F2

### GBC-R008-0016 — Finite owner union cap and multiplicity excess

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** |Y_b|≤∑_{q∈Q_E}|H_q(T_b)| with exact nonnegative overcount Σ|H_q|−|Y_b|.

**Derivation / open obligation:** Finite union bound; the overcount is not C13 J and includes raw multiple q incidences on any lower-source species.

**Depends on:** GBC-R008-0015

**Sources:** R008-PRIMARY, KR-F1

### GBC-R008-0017 — Native-compatible safe certificate with overlap credit

**Introduced:** R008 | **Type:** UNIVERSAL_CONDITIONAL | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** For J⊆J_b^*, Xcap≥|X_b|, and Ucap≥|Y_b|, |T_b|−Xcap−Ucap+|J|≤|PP|; taking Ucap=Σ_q|H_q(T_b)| is valid.

**Derivation / open obligation:** Exact signed four-cell identity, subset credit, union bound. Native C13 maps only if J is proved subset of this common-carrier overlap.

**Depends on:** GBC-R008-0013, GBC-R008-0016

**Sources:** R008-PRIMARY

### GBC-R008-0018 — Increasing certified overlap can only improve lower bound

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** If J₁⊆J₂⊆J_b^*, fixed Xcap,Ucap, then the lower certificate for J₂ is at least that for J₁.

**Derivation / open obligation:** Cardinal monotonicity on finite sets; do not add credit labels without disjointness.

**Depends on:** GBC-R008-0017

**Sources:** V71-C13-HANDOFF, R008-PRIMARY

### GBC-R008-0019 — Resonant single-hit rule is typed to prime sources

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** If q∈Q_E and q|E, then H_q(P_M) is either {q} or empty (depending on q∈P_M and U_E(q)>q).

**Derivation / open obligation:** q|E−x iff q|x, and x prime. This is NOT an upper bound of one on H_q(T_b).

**Depends on:** GBC-R006-0010, GBC-R008-0015

**Sources:** R008-SECONDARY

### GBC-R008-0020 — Resonant singleton does not hold on Prefix/raw carrier

**Introduced:** R008 | **Type:** COUNTEREXAMPLE_TO_OVERSTRONG_BRIDGE | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** At E=18, q=3, T_0=A_M contains x=3 and x=9 and both upper endpoints 15 and 9 are q-divisible composite. Thus |H_3(T_0)|≥2.

**Derivation / open obligation:** Explicit counterexample; forbids copying R006 resonant prime-source cap into native Raw or T_b.

**Depends on:** GBC-R008-0019, GBC-R008-0010

**Sources:** R008-PRIMARY, R008-SECONDARY

### GBC-R008-0021 — Arithmetic ordered double-semiprime overlap subset

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** D_z={x∈CC: x=pℓ, E−x=qk with p,ℓ,q,k prime and z<p≤ℓ, z<q≤k}. Then D_z⊆CC.

**Derivation / open obligation:** Factorizations certify both endpoints composite and unique least owner labels; this is an arithmetic candidate superset, not the guarded native C13 credit.

**Depends on:** GBC-R008-0007, GBC-R007-0002

**Sources:** V71-C13-HANDOFF, R008-PRIMARY

### GBC-R008-0022 — Semiprime owner uniqueness in arithmetic subset

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** For x∈D_z, the ordered pair of least prime factors (p,q) is unique; therefore owner-pair subsets of D_z are pairwise disjoint.

**Derivation / open obligation:** Uniqueness of the least prime divisor for each semiprime endpoint; mirrors C13 reported owner uniqueness only where the native bridge hypotheses hold.

**Depends on:** GBC-R008-0021

**Sources:** R008-PRIMARY, V71-C13-HANDOFF

### GBC-R008-0023 — Four square/mixed species within D_z

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** D_z partitions into square/square, square/mixed, mixed/square, mixed/mixed according to p=ℓ and q=k; counts sum exactly to |D_z|.

**Derivation / open obligation:** Two independent endpoint equalities split a subset of CC into four disjoint species; not the four prime/composite cells of A_M.

**Depends on:** GBC-R008-0021

**Sources:** V71-C13-HANDOFF, R008-PRIMARY

### GBC-R008-0024 — Prefix–semiprime inclusion with explicit cutoff

**Introduced:** R008 | **Type:** UNIVERSAL_EXACT | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** If 0≤b≤z, then D_z⊆T_b. Therefore D_z=T_b∩D_z⊆J_b^*=T_b∩CC.

**Derivation / open obligation:** Every prime factor of x∈D_z exceeds z≥b, so no odd prime ≤b divides x; no self-prime exception required for these composite x.

**Depends on:** GBC-R008-0010, GBC-R008-0021

**Sources:** R008-PRIMARY, R008-SECONDARY

### GBC-R008-0025 — Native C13 credit may embed but not equal D_z

**Introduced:** R008 | **Type:** SOURCE_REPORTED_CONDITIONAL | **Evidence:** C13_SOURCE_PREPARED_BRIDGE_PENDING

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** Under source-certified C11/C13 cubic, proper owner, period and TailClear guards, each counted C13 credit coordinate whose least lower/upper owners exceed z gives a mapped point of D_z. No converse is claimed.

**Derivation / open obligation:** Exact native predicate and `L=M−R` proof must be inspected in the accepted source and host-compiled before upgrading from conditional typed inclusion.

**Depends on:** GBC-R008-0021, GBC-R008-0002

**Sources:** V71-C13-HANDOFF, V71-C13-REPAIR-R007

### GBC-R008-0026 — Counterexample to unguarded C13 credit completeness

**Introduced:** R008 | **Type:** SOURCE_SUPPORTED_COUNTEREXAMPLE | **Evidence:** SOURCE_AND_FINITE_ARITHMETIC

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** At E=234, x=91=7·13 and E−x=143=11·13, z=6,b=5: x∈D_z⊆T_b, but C13 TailClear reportedly excludes this native credit row.

**Derivation / open obligation:** Source handoff documents conservative exclusion despite valid double-semiprime arithmetic. This is an explicit counterexample to equating D_z and counted C13 cells.

**Depends on:** GBC-R008-0024, GBC-R008-0025

**Sources:** V71-C13-HANDOFF, R008-SECONDARY

### GBC-R008-0027 — Native K composite-lower species excluded from prime-source set

**Introduced:** R008 | **Type:** SOURCE_REPORTED_CONDITIONAL | **Evidence:** C12_STAGED_HOST_ACCEPTED_GUARDED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** On accepted native C12 resonant K guards, L=M−R is composite. Hence mapped K∩P_M=∅; it can lie in C_M, subject to its extra resonance and alignment predicates.

**Derivation / open obligation:** Uses accepted C12 lower-composite fact and common coordinate. K is NOT the prime-source q|E singleton population.

**Depends on:** GBC-R007-0003, GBC-R008-0006

**Sources:** V71-C12-ACCEPTED, V71-C12-GAPS

### GBC-R008-0028 — Native Raw/Qstar/K crosswalk must be typed and guarded

**Introduced:** R008 | **Type:** OPEN_TYPED_BRIDGE | **Evidence:** OPEN_NATIVE_PREDICATE_SIGNATURE_CHECK

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** An actual native Raw or Q*/K row needs a proof x=M−R∈A_M and matched M,z, parity, source-self and interval guards before comparing cardinalities. Algebraic maps alone do not assert Raw=T_b or Q*=P_M.

**Derivation / open obligation:** Build membership implications in both directions only where supported by original native predicates; counterexamples to unguarded equalities are preserved.

**Depends on:** GBC-R008-0002, GBC-R008-0027, GBC-R007-0029

**Sources:** V71-C12-ACCEPTED, KR-G4

### GBC-R008-0029 — C12 restoration is an existing separate native floor identity

**Introduced:** R008 | **Type:** SOURCE_REPORTED_LEAN_THEOREM | **Evidence:** C12_HOST_ACCEPTED_ISOLATED_ONLY

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** The source-accepted V71 identity CarrierFloor12=CarrierFloor11+BoundaryFloor+PrimeRecovery is internal to the native aligned carrier; it cannot simply be substituted for |T_b| or |P_M|.

**Derivation / open obligation:** Retain its exact M,z and native hypotheses; standalone counting of T_b does not establish a Raw floor injection.

**Depends on:** GBC-R008-0028, GBC-R007-0005

**Sources:** V71-C12-ACCEPTED

### GBC-R008-0030 — J credit cannot be added to R007 prime-only certificate

**Introduced:** R008 | **Type:** FORMALIZATION_GUARD | **Evidence:** MATH_DERIVED_UNCOMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** R007 B_(b,Jstage) already counts prime lower sources; native C13 J counts composite/composite lower rows. Their addition is not a justified improvement absent a full all-odd ledger and aligned shadow term.

**Derivation / open obligation:** Use R008 full-carrier bound on T_b with matched native shadow and overlap; retain stage Jstage distinct from native credit J.

**Depends on:** GBC-R007-0005, GBC-R008-0017, GBC-R008-0025

**Sources:** V71-C13-HANDOFF, R008-PRIMARY

### GBC-R008-0031 — G4 confirms native signed LPF boundaries but no new margin

**Introduced:** R008 | **Type:** SOURCE_REPORTED_LEAN_THEOREM | **Evidence:** STATIC_SOURCE_REVIEW_ONLY

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** KR S02-08G4 gives exact bad/zero offset partition, signed LPF boundary defect and ordered first-owner telescope, but the strict relative defect/margin inequalities remain explicit hypotheses.

**Derivation / open obligation:** Static source evidence; preserve native full-offset vs odd-half carrier reconciliation R005. 269/541 source paths reviewed, no fresh Lean replay.

**Depends on:** GBC-R005-0008, GBC-R008-0008

**Sources:** KR-G4

### GBC-R008-0032 — Independent R008 four-cell finite audit

**Introduced:** R008 | **Type:** FINITE_VERIFIED | **Evidence:** FINITE_PRIMARY_PASSED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** Primary independently verified 1001 even targets and 8008 configurations, including proper source Prefix, semiprime-credit candidate, union/shadow, resonant limits and four-cell accounting.

**Derivation / open obligation:** Sieve-based primary oracle; bounded evidence, not a proof to infinity.

**Depends on:** GBC-R008-0017, GBC-R008-0024

**Sources:** R008-PRIMARY

### GBC-R008-0033 — Independent R008 trial-divisor audit

**Introduced:** R008 | **Type:** FINITE_VERIFIED | **Evidence:** FINITE_SECONDARY_PASSED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** Secondary independently verified 223 midpoints and 892 configurations with trial-division and strict proper-divisor Prefix test, plus E=18 and E=234 regressions.

**Derivation / open obligation:** No imported prime sieve/gcd from primary oracle; bounded evidence, not a global proof.

**Depends on:** GBC-R008-0020, GBC-R008-0026

**Sources:** R008-SECONDARY

### GBC-R008-0034 — Non-circular all-even positive reserve remains open

**Introduced:** R008 | **Type:** OPEN_PROOF_OBLIGATION | **Evidence:** OPEN_ALL_EVEN_STRICT_MARGIN

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** Exact |PP|=|T_b|−|X_b|−|Y_b|+|J_b^*| and conditional lower credits alone do not prove uniform strict positivity. Need Xcap,Ycap,J floor independent of Goldbach witnesses and with compatible native guards.

**Derivation / open obligation:** Do not select all owner stages by assuming a witness; do not infer asymptotic or all-target positivity from the finite census.

**Depends on:** GBC-R008-0017, GBC-R008-0029, GBC-R007-0028

**Sources:** KR-G4, V71-C13-HANDOFF

### GBC-R008-0035 — R009 typed native source and phase integration worklist

**Introduced:** R008 | **Type:** OPEN_FORMALIZATION_WORK | **Evidence:** STAGED_NOT_HOST_COMPILED

**Domain:** Even E=2M≥6; A_M odd x with 3≤x≤M; physical U(x)=E−x.

**Statement:** R009 should compile a standalone generic four-cell Finset identity, then derive guarded injections to C12 Raw/Qstar/K and C13 J with an independent overlap-credit floor and upper-shadow cap on one fixed physical carrier.

**Derivation / open obligation:** Host gate requires exact project namespace/source files, two Lean threads, 570 seconds, ≤7.5 GiB PSS, standard-foundation `#print axioms`, importing consumer, no overwrites.

**Depends on:** GBC-R008-0028, GBC-R008-0034, GBC-R008-0030

**Sources:** V71-C12-ACCEPTED, V71-C13-REPAIR-R007

## R009 exact proof gates

1. Compile generic four-cell `Finset` algebra and the proof that proper self-prime Prefix retains P.
2. Inspect actual compiled C12/C13 Lean definitions and prove guarded physical x=M−R map (not just equal-looking names).
3. Supply an independently bounded upper-shadow capacity and nontrivial lower source/credit floors; native source rescue and resonance guard mandatory.
4. Host replay under existing 570 s, 7.5 GiB PSS, two Lean threads, permitted standard axioms, accepting consumer; main installation unchanged.
5. Update the next registry append-only with source receipts and an independent strict-margin theorem if obtained.
