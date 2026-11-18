# 5UP–MUR–Space | Living Goldbach Theorem Registry R004

**Phase:** canonical mathematical countercase Set/Finset definitions, native C9/V71 reconciliation, strict closure interface.
**Immutable R003 SHA-256:** `5c419bbaaa2afe4b1378db25cb06b15b51484c55cc5eb5cd6d8fc3d90e465567`. **Current R004 SHA-256:** `b81ed84bffd9e81fac4a64066eb510816b5763310eb53910afb4a41d0d04151f`.
**Status:** mathematical set definitions reconciled; R004 Lean adapter staged uncompiled; no global Goldbach resolution claimed.

## 1. Final intended proof

For even $E\ge4$, define $\mathcal C_{\ge4}=\{E:\text{Even}(E)\land\neg\exists p,q\;\text{Prime}(p)\land\text{Prime}(q)\land p+q=E\}$.

The final theorem target is $\mathcal C_{\ge4}=\varnothing$. For $E=2M\ge6$, this is equivalent to no complete proper blocking of the odd MUR carrier. These equivalences alone do not establish the set is empty.

## 2. Canonical four-layer API

1. Arithmetic `Pair(E,p,q)` and concrete `Wfin(M)` / `Wset(M)` on the odd source carrier.
2. Midpoint countercase `Cmid : Set ℕ`, even-target countercase `Ceven : Set ℕ`, full even `Cfull : Set ℕ` including E=4.
3. `Cfull = Ceven = image(2·) Cmid` with 4 excluded using the literal 2+2 witness.
4. Native `UnitProgression.goldbachSet`, V71 C9 `v71GoldbachCountercaseSet` and `v71EvenGoldbachCountercaseSet` as the authoritative compiled interfaces in their pinned accepted C9 environment.

## 3. R003 reconciliation invariants that R004 must preserve

- The M−1 native offset incidence carrier is *not* the odd MUR half-carrier; witness subsets correspond, total incidence sums require excluded-row accounting.
- gcd Prefix safety is only conditional prime eligibility; proper-divisor physical sieve preserves prime-source self-zeros.
- `Raw/Q*/K/J` and B111 owner triples require explicitly typed common (M,z) bridges; bare notation similarity does not identify carriers.
- V71 C9/C10 host accepted in isolated staging is different from R004 new adapter acceptance or installation.

## 4. Historical registry — immutable R001–R003 objects

### GBC-MATH-0001 — Even-target countercase predicate
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** Countercase(E) :⇔ for all p,q∈ℕ, if Prime(p) and Prime(q) then p+q ≠ E.
**Dependencies:** none; **introduced:** R001

### GBC-MATH-0002 — Canonical odd physical radius domain
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** R_M={R∈ℕ | R≤M−3 and R≡M−1 (mod 2)}; L_R=M−R; U_R=M+R.
**Dependencies:** none; **introduced:** R001

### GBC-MATH-0003 — Midpoint sum and physical parity
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For R∈R_M: L_R+U_R=2M, 3≤L_R≤M≤U_R≤2M−3; L_R and U_R are odd.
**Dependencies:** GBC-MATH-0002; **introduced:** R001

### GBC-MATH-0004 — Odd prime-pair physical bijection
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** {R∈R_M | Prime(L_R)∧Prime(U_R)} ↔ {(p,q) | Prime(p)∧Prime(q)∧3≤p≤q∧p+q=E}.
**Dependencies:** GBC-MATH-0002, GBC-MATH-0003; **introduced:** R001

### GBC-MATH-0005 — Physical witness and blocked partition
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** G_M={R∈R_M | Prime(L_R)∧Prime(U_R)}; B_M={R∈R_M | ¬(Prime(L_R)∧Prime(U_R))}.
**Dependencies:** GBC-MATH-0002, GBC-MATH-0003; **introduced:** R001

### GBC-MATH-0006 — Perfect Anti-Shield is witness emptiness
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** G_M=∅ ⇔ B_M=R_M ⇔ ∀R∈R_M, ¬(Prime(L_R)∧Prime(U_R)).
**Dependencies:** GBC-MATH-0005; **introduced:** R001

### GBC-MATH-0007 — Countercase iff physical total blocking
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Countercase(2M) ⇔ G_M=∅ ⇔ B_M=R_M.
**Dependencies:** GBC-MATH-0001, GBC-MATH-0004, GBC-MATH-0006; **introduced:** R001

### GBC-MATH-0008 — Physical partition cardinal balance
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** |G_M|+|B_M|=|R_M|; |R_M|=floor((M−1)/2).
**Dependencies:** GBC-MATH-0002, GBC-MATH-0005; **introduced:** R001

### GBC-MATH-0009 — Strict physical capacity equivalence
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** |B_M|<|R_M| ⇔ |G_M|>0 ⇔ ¬Countercase(2M).
**Dependencies:** GBC-MATH-0007, GBC-MATH-0008; **introduced:** R001

### GBC-MATH-0010 — Countercase excludes strict obstruction budget
**Kind / status:** UNIVERSAL_CONDITIONAL / DERIVED_ELEMENTARY
**Statement:** If B_M⊆C⊆R_M and |C|<|R_M|, then ¬Countercase(2M).
**Dependencies:** GBC-MATH-0009; **introduced:** R001

### GBC-MATH-0011 — Base even target four
**Kind / status:** FINITE_BASE_EXACT / DERIVED_ELEMENTARY
**Statement:** 4=2+2 with Prime(2), so ¬Countercase(4).
**Dependencies:** GBC-MATH-0001; **introduced:** R001

### GBC-MATH-0012 — Global countercase exclusion equivalence
**Kind / status:** UNIVERSAL_CONDITIONAL / DERIVED_LOGICAL_EQUIVALENCE
**Statement:** (∀E≥4, Even(E)→¬Countercase(E)) ⇔ (∀E≥4, Even(E)→∃ prime p,q, p+q=E).
**Dependencies:** GBC-MATH-0001, GBC-MATH-0011; **introduced:** R001

### GBC-MATH-0013 — Native V56 witness equivalence
**Kind / status:** SOURCE_REPORTED_LEAN / SOURCE_REPORTED_EXISTING; ADAPTER_NOT_COMPILED
**Statement:** The native Goldbach witness set is extensionally equivalent to the physical prime-pair radius set with the appropriate endpoint correspondence.
**Dependencies:** GBC-MATH-0004, GBC-MATH-0005; **introduced:** R001

### GBC-MATH-0014 — Source/tail physical obstruction balance
**Kind / status:** SOURCE_REPORTED_LEAN / SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING
**Statement:** G(M)+T(M,z)=S(M,z) with S=|v65cBaseSafe M z|, T=|v65cTailLoss M z|, G=|UnitProgression.goldbachSet M|.
**Dependencies:** GBC-MATH-0013; **introduced:** R001

### GBC-MATH-0015 — Prefix owner-mass balance
**Kind / status:** SOURCE_REPORTED_LEAN / STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** remainingOwnerMass M z + |goldbachSet M| = prefixReserve M z.
**Dependencies:** GBC-MATH-0013; **introduced:** R001

### GBC-MATH-0016 — Native prefix strict-gap witness condition
**Kind / status:** UNIVERSAL_CONDITIONAL / STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** remainingOwnerMass M z < prefixReserve M z ⇔ |goldbachSet M|>0.
**Dependencies:** GBC-MATH-0015; **introduced:** R001

### GBC-MATH-0017 — Bilateral Q-star compensation ledger
**Kind / status:** SOURCE_REPORTED_LEAN / SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING
**Statement:** G(M)+H(M,z)+B*(M,z)=|Q*(M,z)|+J(M,z).
**Dependencies:** GBC-MATH-0013; **introduced:** R001

### GBC-MATH-0018 — Bilateral independent strict-margin certificate
**Kind / status:** UNIVERSAL_CONDITIONAL / CONDITIONAL_MATHEMATICAL_THEOREM; UNIFORM_PREMISE_OPEN
**Statement:** If q_floor≤|Q*|, j_floor≤J, H+B*≤b_cap and q_floor+j_floor≥b_cap+1 then G(M)≥1.
**Dependencies:** GBC-MATH-0017; **introduced:** R001

### GBC-MATH-0019 — Exact signed target-advance conservation
**Kind / status:** SOURCE_REPORTED_LEAN / TRACKF_REGISTERED; TRACKA_STATIC_SOURCE_AUDITED
**Statement:** |New|+|Lost|=|Old|+|Gained|+|Entrants| where transported populations and entrants are defined explicitly.
**Dependencies:** GBC-MATH-0004; **introduced:** R001

### GBC-MATH-0020 — Countercase uniform exclusion remains open
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_NOT_PROVED
**Statement:** Construct an independent, unconditional argument that |G_M|>0 (equivalently B_M≠R_M) for all M≥3.
**Dependencies:** GBC-MATH-0007, GBC-MATH-0009, GBC-MATH-0010, GBC-MATH-0018, GBC-MATH-0019; **introduced:** R001

### GBC-OP-0001 — Full modular-signature grid state
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For X>=0,m>=2: Q_m(X)=X div m, r_m(X)=X mod m, 0<=r_m(X)<m, X=m*Q_m(X)+r_m(X).
**Dependencies:** GBC-MATH-0003; **introduced:** R002

### GBC-OP-0002 — Downward integer-grid step and carry
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** At fixed m>=2: (Q,r) for X->X+1 becomes (Q,r+1) when r<m-1, or (Q+1,0) when r=m-1.
**Dependencies:** GBC-OP-0001; **introduced:** R002

### GBC-OP-0003 — Upward integer-grid step and borrow
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For X>0 at fixed m>=2: X->X-1 maps (Q,r) to (Q,r-1) if r>0, or (Q-1,m-1) if r=0 (the latter requires Q>=1).
**Dependencies:** GBC-OP-0001; **introduced:** R002

### GBC-OP-0004 — Rightward modulus-grid step and quotient recomputation
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** At fixed X,m>=2: move m->m+1; new (Q',r') = (X div (m+1),X mod (m+1)). If the quotient stays Q, then r'=r-Q; this conditional case requires r>=Q.
**Dependencies:** GBC-OP-0001; **introduced:** R002

### GBC-OP-0005 — Leftward modulus-grid step and quotient recomputation
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** At fixed X and m>=3: move m->m-1; new pair by division. If quotient remains Q, r'=r+Q, with requirement r+Q<m-1.
**Dependencies:** GBC-OP-0001; **introduced:** R002

### GBC-OP-0006 — Down-right diagonal shear with quotient-boundary guard
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Move (X,m)->(X+1,m+1). If new quotient remains Q, r'=r-(Q-1), provided 0<=r-(Q-1)<m+1; otherwise recompute quotient and carry.
**Dependencies:** GBC-OP-0002, GBC-OP-0004; **introduced:** R002

### GBC-OP-0007 — Up-left diagonal shear with quotient-boundary guard
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For X>=1,m>=3 move (X,m)->(X-1,m-1). If new quotient stays Q, r'=r+(Q-1), provided 0<=r+Q-1<m-1.
**Dependencies:** GBC-OP-0003, GBC-OP-0005; **introduced:** R002

### GBC-OP-0008 — Factorial Lighthouse and primorial prime-zero spine
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For N>=2 set A=N!, P=product of primes p<=N and Gamma=A/P. Every m in [2,N] divides A; every prime p<=N divides P and A. A resets lower full-signature residuals; P resets lower prime residuals only.
**Dependencies:** GBC-OP-0001; **introduced:** R002

### GBC-OP-0009 — Unique anchored Wave / Prefix/copy decomposition
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For X>=0, A=Gamma P, P>0, Gamma>0: X=jA+cP+r uniquely with j=X div A, 0<=c<Gamma, 0<=r<P; r is the primorial residue, c the within-factorial copy, j the factorial segment.
**Dependencies:** GBC-OP-0008; **introduced:** R002

### GBC-OP-0010 — Bidirectional anchored-to-FMS coordinates
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For x=jA+cP+r and any m>=2, FMS_m(x) is uniquely ((jA+cP+r) div m,(jA+cP+r) mod m). For m|A, Q_m(x)=j(A/m)+Q_m(cP+r), r_m(x)=r_m(cP+r).
**Dependencies:** GBC-OP-0001, GBC-OP-0009; **introduced:** R002

### GBC-OP-0011 — PrefixFilter conditional admissibility, not primality
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** With P=product of primes <=N, x=jA+cP+r is Prefix-safe iff gcd(r,P)=1 (equivalently gcd(x,P)=1). This excludes all lower proper factors but is not a prime predicate.
**Dependencies:** GBC-OP-0009; **introduced:** R002

### GBC-OP-0012 — Correct prime-step factorial support refinement
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** If N+1=p prime, then A_{N+1}=p A_N, P_{N+1}=pP_N and Gamma_{N+1}=Gamma_N.
**Dependencies:** GBC-OP-0008; **introduced:** R002

### GBC-OP-0013 — Correct composite-step factorial support refinement
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** If N+1=c is composite, A_{N+1}=cA_N, P_{N+1}=P_N and Gamma_{N+1}=c Gamma_N. The prime-condition bitmap repeats rather than acquiring a new prime exclusion.
**Dependencies:** GBC-OP-0008; **introduced:** R002

### GBC-OP-0014 — Next-prime lifts lose one residue copy
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** If p>N is the next prime and gcd(r,P_N)=1, among p lifts r+kP_N (0<=k<p), exactly one is divisible by p and p-1 retain gcd(.,pP_N)=1.
**Dependencies:** GBC-OP-0012, GBC-OP-0011; **introduced:** R002

### GBC-OP-0015 — Next-prime WaveSet strike phase
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For prime p>N, gcd(A,p)=1. At fixed full factorial Prefix slot u, p|(jA+u) iff j=-u A^{-1} mod p; the raw strike returns after p WaveSets.
**Dependencies:** GBC-OP-0009, GBC-OP-0008; **introduced:** R002

### GBC-OP-0016 — Next-highest-prime proper strike is first owner
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Let p be least prime>N, x=jA+u>p and gcd(u,P_N)=1. If p|x then LPF(x)=p; prime-source self-zero x=p does not count as proper composite obstruction.
**Dependencies:** GBC-OP-0011, GBC-OP-0015; **introduced:** R002

### GBC-OP-0017 — Exact raw q shadow and Wave index periodicity
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For q>N prime, H_q(j)=#{u:0<=u<A, gcd(u,P)=1, q|(jA+u)}. Then H_q(j+q)=H_q(j).
**Dependencies:** GBC-OP-0011, GBC-OP-0015; **introduced:** R002

### GBC-OP-0018 — Raw strike complete-cycle conservation
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For any q>N prime, sum_{h=0}^{q-1} H_q(j+h) = Gamma*phi(P), the exact number of full Prefix-safe factorial slots.
**Dependencies:** GBC-OP-0017, GBC-OP-0009; **introduced:** R002

### GBC-OP-0019 — Raw higher-prime quotient/boundary Flicker split
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Let Gamma=a_q q+rho_q (0<=rho_q<q). Then H_q(j)=a_q phi(P)+E_q(j) for an integer 0<=E_q(j)<=phi(P).
**Dependencies:** GBC-OP-0017, GBC-OP-0009; **introduced:** R002

### GBC-OP-0020 — Exact Flicker remainder-cycle conservation
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For q>N prime with Gamma=a_q q+rho_q: sum_{h=0}^{q-1} E_q(j+h)=rho_q phi(P).
**Dependencies:** GBC-OP-0018, GBC-OP-0019; **introduced:** R002

### GBC-OP-0021 — LPF first-owner Wave population
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For prime q>N, D_q(j)=#{t>=q: jA<=qt<(j+1)A, LPF(t)>=q}, with t>=2 and LPF(t) defined. All q first-owner fibers are disjoint and q cannot own a composite below q^2.
**Dependencies:** GBC-OP-0011, GBC-MATH-0007; **introduced:** R002

### GBC-OP-0022 — Inherited/frontier owner activation split
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Inherited q have q^2<jA; new frontier q satisfy jA<=q^2<(j+1)A. This partitions all q with q^2<(j+1)A, with exact endpoint conventions.
**Dependencies:** GBC-OP-0021; **introduced:** R002

### GBC-OP-0023 — Exact first-owner segment transfer
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Let D(j)=sum_{q>N} D_q(j) over active primes. Signed transfer T_j=D(j+1)-D(j) decomposes over inherited owners and newly active frontier owners; it is not generally equal to raw H_q(j+1)-H_q(j).
**Dependencies:** GBC-OP-0021, GBC-OP-0022, GBC-MATH-0019; **introduced:** R002

### GBC-OP-0024 — MUR reflection of physical WaveSet
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For E=2M and x=jA+u with 3<=x<=M, define y=E-x, R=M-x. Then (x,y)=(M-R,M+R), x+y=E, and j->j+1 at fixed u sends (x,y)->(x+A,y-A), R->R-A whenever both windows remain physical.
**Dependencies:** GBC-MATH-0003, GBC-OP-0009; **introduced:** R002

### GBC-OP-0025 — Paired lower-fiber residual invariance under mirrored window advance
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For m|A, reflected move (x,y)->(x+A,y-A) has r_m(x+A)=r_m(x), r_m(y-A)=r_m(y); quotient increments by +A/m on x and -A/m on y provided y>=A.
**Dependencies:** GBC-OP-0010, GBC-OP-0024; **introduced:** R002

### GBC-OP-0026 — Paired PrefixFilter and synchronized-shadow classes
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** If P|A, x=jA+u,y=E-jA-u, then gcd(x,P)=gcd(u,P) and gcd(y,P)=gcd(E-u,P). For odd p|P, if p|E the x/y forbidden residue classes coincide; otherwise they are distinct.
**Dependencies:** GBC-OP-0011, GBC-OP-0024; **introduced:** R002

### GBC-OP-0027 — Target +2k source-preserving signed transport
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For integer k>=0, fixed lower x, E->E+2k moves y=E-x to y+2k, M->M+k, R=M-x->R+k. For any finite compatible row-index frame, |new|-|old|=|gained|-|lost|.
**Dependencies:** GBC-OP-0024, GBC-MATH-0019; **introduced:** R002

### GBC-OP-0028 — Euclidean Wave–Shear coupling on one physical span
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For physical interval length B>=0 and divisor d>=1: B=k_d d+h_d, k_d=B div d, h_d=B mod d. k and h are constrained by the same B.
**Dependencies:** GBC-OP-0001; **introduced:** R002

### GBC-OP-0029 — Constant-shear plateau residual law
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For B>=1,k>=1 and d>=1: floor(B/d)=k iff B/(k+1)<d<=B/k (real inequalities). On that plateau h_d=B-k d is strictly decreasing in d.
**Dependencies:** GBC-OP-0028; **introduced:** R002

### GBC-OP-0030 — Exact boundary-bit physical interval occupancy
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For integer interval (a,a+B], modulus d>=1 and residue beta mod d, with B=k d+h and gamma=(beta-a-1) mod d: count{x:a<x<=a+B,x=beta mod d}=k+1[gamma<h].
**Dependencies:** GBC-OP-0028; **introduced:** R002

### GBC-OP-0031 — Boundary bit vanishes for a complete local period
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Under GBC-OP-0030, if B mod d=0 then the interval occupancy is exactly B/d and its remainder indicator is zero, independent of start or beta.
**Dependencies:** GBC-OP-0030; **introduced:** R002

### GBC-OP-0032 — Shear-plateau monotonic residual does not bound boundary-hit clustering
**Kind / status:** COUNTEREXAMPLE_TO_UNPROVED_INFERENCE / EXACT_COUNTEREXAMPLE
**Statement:** Counterexample to proposed automatic nonclustering: B=20; for every integer d=11,...,19, the remainder h_d=20-d declines from 9 to 1, yet counting x=1 mod d on [1,20] gives boundary bit 1 for all nine moduli.
**Dependencies:** GBC-OP-0029, GBC-OP-0030; **introduced:** R002

### GBC-OP-0033 — Quotient-band crossing need not pass through a zero remainder
**Kind / status:** COUNTEREXAMPLE_TO_UNPROVED_INFERENCE / EXACT_COUNTEREXAMPLE
**Statement:** Counterexample: B=20, at d=7, floor(20/7)=2 and h=6; at d=6, floor(20/6)=3 and h=2. Quotient rises even though both boundary remainders are nonzero.
**Dependencies:** GBC-OP-0028, GBC-OP-0029; **introduced:** R002

### GBC-OP-0034 — Batch118 CRT boundary bit is an exact local Wave–Shear count
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For generic external B118 pair (q,s), s odd prime, gcd(q,s)=1, s does not divide E, R_{q,s}>q: m=2s, B=R_{q,s}-q; beta is unique odd r residue with qr=E mod s. N_{q,s}=B div m + 1[((beta-q-1) mod m)<(B mod m)].
**Dependencies:** GBC-OP-0030, GBC-MATH-0020; **introduced:** R002

### GBC-OP-0035 — Uniform nontrivial aggregate boundary bound remains a separate theorem
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_UNIFORM_BOUND
**Statement:** Neither B=k d+h nor piecewise linear h_d alone proves a saving in sums of coupled indicators with d-dependent offsets and physical interval lengths. An independently proved bound or a different physical countercase contradiction is required.
**Dependencies:** GBC-OP-0032, GBC-OP-0033, GBC-OP-0034, GBC-MATH-0020; **introduced:** R002

### GBC-REL-0001 — Finite lower-source and radius carriers are bijective
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Let X_M={x odd:3<=x<=M}. The map R↦M−R is a bijection R_M↔X_M with inverse x↦M−x.
**Dependencies:** GBC-MATH-0002, GBC-MATH-0003; **introduced:** R003

### GBC-REL-0002 — Mirrored physical prime-witness source set
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Let W_M={R∈R_M:Prime(M−R)∧Prime(M+R)}. Its lower-source image is {x∈X_M:Prime(x)∧Prime(2M−x)}; image and inverse preserve membership.
**Dependencies:** GBC-MATH-0004, GBC-OP-0024, GBC-REL-0001; **introduced:** R003

### GBC-REL-0003 — Native zero-obstruction multiplicity set maps bijectively to Goldbach set
**Kind / status:** SOURCE_REPORTED_LEAN / STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** For M>=2, the native zero-obstruction-multiplicity offset Finset maps under R↦M−R bijectively onto native goldbachSet M, with equal cardinality.
**Dependencies:** GBC-MATH-0013, GBC-REL-0002; **introduced:** R003

### GBC-REL-0004 — Native zero multiplicity iff both reflected endpoints prime
**Kind / status:** SOURCE_REPORTED_LEAN / STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** goldbachObstructionMultiplicity M R = 0 iff Prime(M−R) and Prime(M+R), with native offset membership required when converting to the zero-multiplicity Finset.
**Dependencies:** GBC-MATH-0005, GBC-REL-0003; **introduced:** R003

### GBC-REL-0005 — Native incidence redundancy strict-capacity criterion
**Kind / status:** SOURCE_REPORTED_LEAN / STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** (M−1)+goldbachTotalRedundancy M = card(goldbachSet M)+goldbachTotalIncidence M. Hence card(goldbachSet M)>0 iff goldbachTotalIncidence M < (M−1)+goldbachTotalRedundancy M.
**Dependencies:** GBC-REL-0003, GBC-REL-0004, GBC-MATH-0009; **introduced:** R003

### GBC-REL-0006 — Proper prime factor exists exactly for a composite natural endpoint
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For n>=2, (∃p:Prime(p)∧p|n∧p<n) ↔ ¬Prime(n). The divisor inequality p<n excludes self-prime zero.
**Dependencies:** GBC-MATH-0005, GBC-OP-0016; **introduced:** R003

### GBC-REL-0007 — Lower and upper proper-hit physical subsets
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** LHit_M={R∈R_M:∃p Prime(p),p|(M−R),p<M−R}; UHit_M={R∈R_M:∃p Prime(p),p|(M+R),p<M+R}.
**Dependencies:** GBC-REL-0006, GBC-MATH-0005; **introduced:** R003

### GBC-REL-0008 — Physical blocked union equals lower/upper proper-hit union
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** B_M = LHit_M ∪ UHit_M; W_M = R_M \ (LHit_M ∪ UHit_M).
**Dependencies:** GBC-MATH-0005, GBC-REL-0006, GBC-REL-0007; **introduced:** R003

### GBC-REL-0009 — Exact paired-hit overlap compensation
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** |B_M| + |LHit_M∩UHit_M| = |LHit_M|+|UHit_M|; hence |W_M| = |R_M|−|LHit_M|−|UHit_M|+|LHit_M∩UHit_M| over integers.
**Dependencies:** GBC-REL-0008, GBC-MATH-0008; **introduced:** R003

### GBC-REL-0010 — Per-endpoint LPF is a canonical proper owner when composite
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For each n>=2 composite, LPF(n) is the unique least proper prime divisor; for prime n no proper owner is assigned.
**Dependencies:** GBC-REL-0006, GBC-MATH-0015; **introduced:** R003

### GBC-REL-0011 — Paired first-owner deterministic orientation including ties
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** For R∈B_M, assign short/left owner if L=M−R composite and (U prime or LPF(L)<=LPF(U)); otherwise assign long/right owner LPF(U). Equality ties are assigned left.
**Dependencies:** GBC-REL-0008, GBC-REL-0010; **introduced:** R003

### GBC-REL-0012 — Canonical paired first-owner fibers partition the blocked set
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** OwnerFib_M(side,p)={R∈B_M:canonicalOwner(R)=(side,p)} are pairwise disjoint and their union is B_M.
**Dependencies:** GBC-REL-0011, GBC-REL-0010; **introduced:** R003

### GBC-REL-0013 — First-owner mass plus witness count equals all physical rows
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Σ_{(side,p)} |OwnerFib_M(side,p)| + |W_M| = |R_M| for the finite active owner label set.
**Dependencies:** GBC-REL-0012, GBC-MATH-0008; **introduced:** R003

### GBC-REL-0014 — Properly sieved physical prefix is a native-compatible set candidate
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** For z>=2 let S_M(z)={R∈R_M: no proper prime divisor p<=z divides either endpoint}. W_M⊆S_M(z).
**Dependencies:** GBC-REL-0006, GBC-REL-0008; **introduced:** R003

### GBC-REL-0015 — Physical prefix decomposes into witnesses plus tail-blocked rows
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** S_M(z)=W_M ⊎ (S_M(z)∩B_M); |S_M(z)|=|W_M|+|S_M(z)∩B_M|.
**Dependencies:** GBC-REL-0014, GBC-REL-0008; **introduced:** R003

### GBC-REL-0016 — Source-prime self-zero is permitted by proper sieve
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** If endpoint n=p is prime, p|n is a self-zero but p<n is false, so that endpoint survives proper-divisor screening at stage p. In particular E=10, (3,7) is a witness even though gcd(3,6)≠1.
**Dependencies:** GBC-REL-0006, GBC-REL-0014, GBC-OP-0016; **introduced:** R003

### GBC-REL-0017 — Wave gcd Prefix mask and proper physical sieve are different types
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For p-support primorial W, gcd(n,W)=1 implies no proper prime divisor p|W divides n, but the converse fails for n prime <=max support: n has no proper factors yet gcd(n,W)>1.
**Dependencies:** GBC-OP-0011, GBC-REL-0016; **introduced:** R003

### GBC-REL-0018 — Clipped factorial Wave cells form a physical source partition
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** At A=N! define C_{M,A,j}={x:3<=x<=M, x odd, jA<=x<(j+1)A}. The C_j are disjoint and union_j C_j = X_M over j>=0.
**Dependencies:** GBC-OP-0009, GBC-REL-0001; **introduced:** R003

### GBC-REL-0019 — Clipped WaveSet-to-MUR map is injective and preserves endpoint sum
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For x∈C_{M,A,j}, R=M−x is unique in R_M and y=2M−x. Wave reflection maps C_j bijectively onto its radius image; x+y=2M.
**Dependencies:** GBC-REL-0018, GBC-OP-0024; **introduced:** R003

### GBC-REL-0020 — Wave gcd-safe slots are only conditional prime channels
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For x=jA+cW+r with W|A, gcd(x,W)=1 iff gcd(r,W)=1, but gcd(x,W)=1 does not imply Prime(x) (e.g. 25 is coprime to 6).
**Dependencies:** GBC-OP-0009, GBC-OP-0011, GBC-REL-0017; **introduced:** R003

### GBC-REL-0021 — Raw strike shadow contains non-proper self-zero and multi-hit incidences
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** RawDiv_p(C)={x∈C:p|x} is generally different from ProperHit_p(C)={x∈C:p|x∧p<x} and LPFOwner_p(C)={x∈C:composite(x)∧LPF(x)=p}. For every C: LPFOwner_p⊆ProperHit_p⊆RawDiv_p.
**Dependencies:** GBC-REL-0010, GBC-OP-0017, GBC-REL-0016; **introduced:** R003

### GBC-REL-0022 — Signed wave witness-transfer is exact gained/lost conservation
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For compatible physical row sets W_old and W_new transported into a common ambient carrier, |W_new|+|W_old\W_new|=|W_old|+|W_new\W_old|. Entrants need separate accounting if carrier expands.
**Dependencies:** GBC-MATH-0019, GBC-OP-0027, GBC-REL-0019; **introduced:** R003

### GBC-REL-0023 — Finset finite membership agrees with Set characteristic predicate
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For a finite physical carrier C and predicate F, (C.filter F : Finset) contains x iff x∈C∧F(x); coercion to Set yields the same subset; finite cardinality requires the Finset/finite-membership bridge.
**Dependencies:** GBC-MATH-0005, GBC-REL-0001; **introduced:** R003

### GBC-REL-0024 — V70 native Raw/Q-star/resonance split is a carrier-aligned partition
**Kind / status:** SOURCE_REPORTED_LEAN / SOURCE_REPORTED_NATIVE; EXACT_API_REPLAY_PENDING
**Statement:** At common midpoint M and cutoff z, source-reported V70 native Raw(M,z) is the disjoint union of Q*(M,z) and K(M,z), where K is the dedicated resonance remainder; all terms use their native physical definitions.
**Dependencies:** GBC-MATH-0017, GBC-REL-0023; **introduced:** R003

### GBC-REL-0025 — Bilateral physical identity and countercase strictness are distinct
**Kind / status:** UNIVERSAL_CONDITIONAL / CONDITIONAL_MATHEMATICAL_THEOREM; STRICT_PREMISE_OPEN
**Statement:** If on one common native carrier G+H+B*=|Q*|+J, then G>0 follows from an independently certified |Q*|+J>H+B*. Equality by itself does not imply strictness.
**Dependencies:** GBC-MATH-0017, GBC-MATH-0018, GBC-REL-0024; **introduced:** R003

### GBC-REL-0026 — Finite-set intersection credit cannot be conflated with V70 J
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_TYPED_CARRIER_BRIDGE
**Statement:** A generic intersection |LHit∩UHit| or Batch111 collision credit may equal native J only after a proved map preserving source regime, species, cutoff and compensation. Such an equality is not asserted in R003.
**Dependencies:** GBC-REL-0009, GBC-REL-0024, GBC-MATH-0017; **introduced:** R003

### GBC-REL-0027 — B111 retained owner triple maps to a genuinely blocked physical pair
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Under B111 hypotheses (q,r,s) retained with a=qr, b=E−a odd positive and b/s>H, the lower physical key x=min(a,b) has 3<=x<=E/2 and its radius R=E/2−x is in B_M because a=qr is composite with q<a.
**Dependencies:** GBC-MATH-0005, GBC-REL-0001, GBC-REL-0008; **introduced:** R003

### GBC-REL-0028 — B111 owner-triple quotient fibers deduplicate by physical key
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** If T is the finite set of eligible B111 owner triples and key(t)=min(qr,E−qr), then the occupied physical set D=key(T) has |D| equal to the number of nonempty fibers. Each occupied key has multiplicity m>=1 and Σ_key m=|T|.
**Dependencies:** GBC-REL-0027, GBC-MATH-0008; **introduced:** R003

### GBC-REL-0029 — B111 exact collision correction is confined to its retained-triple carrier
**Kind / status:** SOURCE_REPORTED_LEAN / SOURCE_REPORTED_ARITHMETIC; LEAN_ADAPTER_PENDING
**Statement:** For the B111 retained triple spectrum m∈{0,1,2,4}, source-reported exact arithmetic D=A1−Cedge+N4; its D bounds the image occupation of that eligible triple carrier only.
**Dependencies:** GBC-REL-0028, GBC-MATH-0017; **introduced:** R003

### GBC-REL-0030 — Raw generic external-owner count cannot replace all first owners
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_TYPED_CARRIER_BRIDGE
**Statement:** Batch118 CRT generic owner intervals count a restricted triple/phase population. A bijection with all native proper first-owner losses, or with Raw/Q*/J, has not been established in R003; exceptions q=s, s|E, source self-zero and carrier cutoffs must be carried.
**Dependencies:** GBC-REL-0021, GBC-REL-0029, GBC-MATH-0017; **introduced:** R003

### GBC-REL-0031 — Countercase translates to complete proper-hit coverage
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Countercase(2M) iff R_M=LHit_M ∪ UHit_M iff W_M=∅. Equivalently no empty-owner row exists, using the canonical pair owner mask.
**Dependencies:** GBC-MATH-0007, GBC-REL-0008, GBC-REL-0012; **introduced:** R003

### GBC-REL-0032 — Independent exclusion requires a non-circular strict carrier surplus
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_UNIFORM_STRICT_MARGIN
**Statement:** Prove for all M>=3 a strict deficit in blocked physical ownership or another independently bounded native carrier, e.g. |LHit∪UHit|<|R_M|; do not infer it from a rearranged equality containing |W_M|.
**Dependencies:** GBC-REL-0031, GBC-MATH-0020, GBC-REL-0025; **introduced:** R003

### GBC-REL-0033 — Native M−1 offset frame is not the odd MUR half-carrier
**Kind / status:** SOURCE_REPORTED_LEAN / STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** The source-reviewed goldbachOffsetSpace M carries M−1 raw offsets for M>=2, while the odd-pair physical radius carrier R_M has floor((M−1)/2) members for M>=3. The zero-multiplicity witness map is a bijection on the witness subset, not an equality of the entire raw carriers.
**Dependencies:** GBC-REL-0001, GBC-REL-0003, GBC-REL-0005; **introduced:** R003

### GBC-REL-0034 — Carrier-restricted incidence requires a complement ledger
**Kind / status:** UNIVERSAL_CONDITIONAL / DERIVED_ELEMENTARY_WITH_TYPED_ADAPTER_PENDING
**Statement:** For finite native offset C and selected parity-carrier R⊆C, any raw incidence function i has Σ_{t∈C}i(t)=Σ_{t∈R}i(t)+Σ_{t∈C\R}i(t). Thus a native full-offset incidence budget needs an explicit complement term to become an odd-only MUR budget.
**Dependencies:** GBC-REL-0005, GBC-REL-0033, GBC-REL-0009; **introduced:** R003

## 5. R004 append-only additions

### GBC-FIN-0001 — Finite midpoint odd-source carrier
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** For M≥3, A_M := {a∈ℕ : 3≤a≤M and a odd}; R_M={M−a:a∈A_M}.
**Depends on:** GBC-MATH-0002, GBC-REL-0001. **Source:** KR-D2.
**Proof / guard:** Exact finite interval; correspondence a↦M−a.

### GBC-FIN-0002 — Arithmetic prime-pair predicate
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** Pair(E,p,q) :⇔ Prime(p)∧Prime(q)∧p+q=E. This is a pointwise predicate, not a density estimate.
**Depends on:** GBC-MATH-0001. **Source:** V71-C9.
**Proof / guard:** Prime is Nat.Prime.

### GBC-FIN-0003 — Midpoint prime-source witness Finset
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** For M≥3, Wfin(M):={a∈A_M : Prime(a)∧Prime(2M−a)}; includes diagonal a=M when M is prime.
**Depends on:** GBC-FIN-0001, GBC-FIN-0002. **Source:** KR-D2.
**Proof / guard:** Finset filter of finite A_M.

### GBC-FIN-0004 — Midpoint prime-source witness Set
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** Wset(M):={a∈ℕ : 3≤a≤M∧Odd(a)∧Prime(a)∧Prime(2M−a)} for M≥3.
**Depends on:** GBC-FIN-0003. **Source:** V71-C9.
**Proof / guard:** Set comprehension of same predicate.

### GBC-FIN-0005 — Finset and Set witness membership agreement
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For M≥3 and a∈ℕ: a∈Wfin(M) ↔ a∈Wset(M); the Set is finite, supported within [3,M].
**Depends on:** GBC-FIN-0003, GBC-FIN-0004, GBC-REL-0023. **Source:** KR-D2.
**Proof / guard:** Finset.Icc membership plus filter; explicit odd constraint.

### GBC-FIN-0006 — Witness source to physical MUR radius
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For M≥3: a↦M−a is a bijection Wfin(M)↔G_M, with MUR radius parity and diagonal R=0 retained.
**Depends on:** GBC-FIN-0005, GBC-MATH-0004, GBC-REL-0001. **Source:** KR-D2.
**Proof / guard:** Use M−(M−a)=a since a≤M; upper endpoint 2M−a.

### GBC-FIN-0007 — Finite witness source to native Goldbach set
**Kind / status:** SOURCE_REPORTED_LEAN / STATIC_KERNEL_SOURCE_AUDITED; NATIVE_ADAPTER_REPLAY_PENDING
**Statement:** For M≥3, Wfin(M) has the same membership/cardinality as native UnitProgression.goldbachSet M on odd pairs; at M=2 handle 2+2 separately.
**Depends on:** GBC-FIN-0005, GBC-REL-0003, GBC-REL-0033. **Source:** V71-C9.
**Proof / guard:** Do not equate this with the M−1 incidence frame. C9 bridge accepted only in pinned isolated host.

### GBC-FIN-0008 — Midpoint countercase arithmetic Set
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** Cmid :={M∈ℕ : 3≤M ∧ ¬∃p q, Pair(2M,p,q)}. Domain intentionally excludes midpoint 2.
**Depends on:** GBC-FIN-0002, GBC-MATH-0001. **Source:** V71-C9.
**Proof / guard:** Definition used as Set ℕ in stand-alone adapter.

### GBC-FIN-0009 — Even countercase arithmetic Set
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** Ceven :={E∈ℕ : 6≤E ∧ Even(E) ∧ ¬∃p q, Pair(E,p,q)}. No claim of existence.
**Depends on:** GBC-FIN-0002, GBC-FIN-0008. **Source:** V71-C9.
**Proof / guard:** Distinct from full-even ≥4 set.

### GBC-FIN-0010 — Full-domain countercase arithmetic Set
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** Cfull :={E∈ℕ : 4≤E ∧ Even(E) ∧ ¬∃p q, Pair(E,p,q)}. Includes 4 in the domain, excludes it by explicit witness.
**Depends on:** GBC-FIN-0002, GBC-MATH-0011. **Source:** V71-C9.
**Proof / guard:** Ready-to-state global Goldbach set interface.

### GBC-FIN-0011 — Countercase midpoint membership
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For every M: M∈Cmid ↔ 3≤M ∧ no prime pair sums to 2M. For M≥3 this is Wset(M)=∅.
**Depends on:** GBC-FIN-0008, GBC-FIN-0005, GBC-MATH-0007. **Source:** V71-C9.
**Proof / guard:** Odd-pair completeness for E≥6: a representation using 2 would force E=4.

### GBC-FIN-0012 — Countercase even membership
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For every E: E∈Ceven ↔ 6≤E ∧ Even(E) ∧ no prime pair sums to E.
**Depends on:** GBC-FIN-0009. **Source:** V71-C9.
**Proof / guard:** Unfold membership; no cutoff drop.

### GBC-FIN-0013 — Midpoint-even image equivalence
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Ceven = (fun M:ℕ => 2*M) '' Cmid. Hence Ceven=∅ ↔ Cmid=∅.
**Depends on:** GBC-FIN-0008, GBC-FIN-0009, GBC-FIN-0011. **Source:** V71-C9.
**Proof / guard:** Even E=2M, E≥6 iff M≥3; map injective.

### GBC-FIN-0014 — Exact base-four exclusion
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** 4∉Cfull because 2 and 2 are prime and 2+2=4. This is independent of odd-only carrier.
**Depends on:** GBC-FIN-0010, GBC-MATH-0011. **Source:** V71-C9.
**Proof / guard:** Explicit witness (2,2).

### GBC-FIN-0015 — Full even-set equals even-six-set
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Cfull = Ceven, because the only even integer with 4≤E<6 is E=4, and 4 has the 2+2 representation.
**Depends on:** GBC-FIN-0009, GBC-FIN-0010, GBC-FIN-0013. **Source:** V71-C9.
**Proof / guard:** No assertion about E<4.

### GBC-FIN-0016 — Full countercase emptiness iff Goldbach
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** Cfull=∅ ↔ ∀E≥4, Even(E)→∃p q, Pair(E,p,q). Equivalently Cmid=∅.
**Depends on:** GBC-FIN-0010, GBC-FIN-0014, GBC-FIN-0012, GBC-MATH-0012. **Source:** V71-C9.
**Proof / guard:** Characterization of proof target only, not proof of emptiness.

### GBC-FIN-0017 — Physical perfect Anti-Shield Set
**Kind / status:** DEFINITION / DERIVED_ELEMENTARY
**Statement:** For M≥3, Bset(M):={r∈R_M : ¬Prime(M−r)∨¬Prime(M+r)}; perfect Anti-Shield means Bset(M)=R_M.
**Depends on:** GBC-MATH-0002, GBC-REL-0008. **Source:** KR-D2.
**Proof / guard:** Finite radius typed carrier; no numeric capacity substitution.

### GBC-FIN-0018 — Physical Anti-Shield iff midpoint countercase
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** For M≥3, M∈Cmid ↔ Bset(M)=R_M ↔ Wfin(M)=∅; every physical radius is properly obstructed.
**Depends on:** GBC-FIN-0011, GBC-FIN-0016, GBC-FIN-0006, GBC-REL-0031. **Source:** KR-D3.
**Proof / guard:** Uses complete even-E≥6 representation via odd smaller endpoint.

### GBC-FIN-0019 — Exact signed incidence and surplus ledger
**Kind / status:** SOURCE_REPORTED_LEAN / STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** For M≥2 on native full offset frame: (M−1)+TotalRedundancy(M)=card(zeroMultiplicitySet(M))+TotalIncidence(M).
**Depends on:** GBC-REL-0005, GBC-REL-0033. **Source:** KR-D3.
**Proof / guard:** Typed full native M−1 row carrier, not odd-only R_M.

### GBC-FIN-0020 — Zero-multiplicity Set and Finset native bridge
**Kind / status:** SOURCE_REPORTED_LEAN / STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN
**Statement:** On native complete Goldbach offset frame, zero obstruction multiplicity iff both physical endpoints prime; reflection gives cardinal equality with native goldbachSet.
**Depends on:** GBC-REL-0003, GBC-REL-0004, GBC-FIN-0007. **Source:** KR-D2.
**Proof / guard:** D2 inspected source; R004 adapter needs pinned host import.

### GBC-FIN-0021 — Exact first-owner anti-shield ledger
**Kind / status:** UNIVERSAL_EXACT / DERIVED_ELEMENTARY
**Statement:** On R_M, disjoint proper paired first-owner fibers partition Bset(M); card(Wfin(M))+sum_fiber card(fiber)=card(R_M).
**Depends on:** GBC-FIN-0006, GBC-FIN-0016, GBC-REL-0011, GBC-REL-0012. **Source:** KR-C1.
**Proof / guard:** First owner is proper, with tie-handling; not raw divisible incidence.

### GBC-FIN-0022 — Bilateral V70 countercase identity as conditional interface
**Kind / status:** UNIVERSAL_CONDITIONAL / CONDITIONAL_MATHEMATICAL_THEOREM; INDEPENDENT_STRICT_MARGIN_OPEN
**Statement:** On a pinned common M,z carrier, if G+H+B*=|Q*|+J and a genuine independent lower floor for |Q*|+J exceeds H+B*, then M∉Cmid.
**Depends on:** GBC-MATH-0017, GBC-MATH-0018, GBC-FIN-0011. **Source:** PR-V69.
**Proof / guard:** No direct equivalence between J and raw physical overlap, no mismatch of z.

### GBC-FIN-0023 — Native V71 C9 midpoint Set equivalence
**Kind / status:** SOURCE_REPORTED_LEAN / HOST_ACCEPTED_PINNED_C9; R004_ADAPTER_NOT_COMPILED
**Statement:** The accepted isolated V71 C9 midpoint countercase Set has the same membership as Cmid; equivalence must be replayed for R004 stand-alone namespace adapter.
**Depends on:** GBC-FIN-0008, GBC-FIN-0011. **Source:** V71-C9-ACCEPTED.
**Proof / guard:** Reported 151 core/4 consumer permitted-foundation reports, 14 compiled modules; staged uninstalled.

### GBC-FIN-0024 — Native V71 C9 even Set equivalence
**Kind / status:** SOURCE_REPORTED_LEAN / HOST_ACCEPTED_PINNED_C9; R004_ADAPTER_NOT_COMPILED
**Statement:** The accepted isolated V71 C9 even-target countercase Set agrees with Ceven, and emptiness is equivalent to all-even Goldbach using 4=2+2.
**Depends on:** GBC-FIN-0009, GBC-FIN-0012, GBC-FIN-0015. **Source:** V71-C9-ACCEPTED.
**Proof / guard:** Avoid requiring witness of odd pair at E=4.

### GBC-FIN-0025 — Pinned V71 C10 residue-cap closure consumer
**Kind / status:** UNIVERSAL_CONDITIONAL / CONDITIONAL; C10_PINNED_HOST_ACCEPTED; C11_PENDING
**Statement:** C10 native capacity caps plus compatible independent C11 Raw/credit floors and strict margin would exclude Cmid; C10 acceptance does not establish that strict margin.
**Depends on:** GBC-FIN-0022, GBC-MATH-0018, GBC-REL-0024. **Source:** V71-C10.
**Proof / guard:** No C11 acceptance in reviewed ledger.

### GBC-FIN-0026 — Final Lean exclusion theorem interface
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_UNIVERSAL_STRICT_MARGIN
**Statement:** Discharge ∀M≥3, M∉Cmid by an independently proved uniform strict capacity/transfer theorem, then infer Cfull=∅.
**Depends on:** GBC-FIN-0015, GBC-FIN-0017, GBC-FIN-0021, GBC-FIN-0024. **Source:** PR-V69.
**Proof / guard:** Forbidden: merely assuming Cmid=∅ or an equivalent restatement as a hypothesis.

### GBC-FIN-0027 — Counterexample alternative final interface
**Kind / status:** UNIVERSAL_CONDITIONAL / CONDITIONAL_ONLY; NO_COUNTEREXAMPLE_FOUND
**Statement:** If an even E≥4 satisfies ∀p q, Pair(E,p,q) false, then E∈Cfull; certify using exact prime-pair exclusion, not density/scan extrapolation.
**Depends on:** GBC-FIN-0010, GBC-FIN-0002. **Source:** V71-C9.
**Proof / guard:** A finite computation cannot prove absence outside its certified range.

### GBC-FIN-0028 — Finite-plus-eventual exact closure schema
**Kind / status:** UNIVERSAL_CONDITIONAL / CONDITIONAL_ONLY; EVENTUAL_THEOREM_OPEN
**Statement:** If (i) ∀M≥M0, M∉Cmid and (ii) ∀3≤M<M0, M∉Cmid, then Cfull=∅; second premise may be finite-certified, first requires proof.
**Depends on:** GBC-FIN-0015, GBC-FIN-0025. **Source:** PR-V69.
**Proof / guard:** Explicit M0 and proof certificates required.

### GBC-FIN-0029 — Non-conflation of native and odd-offset capacities
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_TYPED_CARRIER_ADAPTER
**Statement:** Before replacing native incidence/capacity sums by R_M sums, prove the restricted-row image and excluded-row signed balance with identical M, z and physical endpoints.
**Depends on:** GBC-REL-0033, GBC-REL-0034, GBC-FIN-0018. **Source:** KR-D3.
**Proof / guard:** M−1 frame ≠ odd-only half-carrier.

### GBC-FIN-0030 — Wave gcd Prefix not final proper-prime witness Set
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_TYPED_CARRIER_ADAPTER
**Statement:** Any Wave/Prefix to final Wfin cardinal theorem must include the prime-self exceptional slots and post-Prefix higher-prime Flicker/owner removal; bare gcd mask does not equal Wfin.
**Depends on:** GBC-REL-0016, GBC-REL-0017, GBC-OP-0016, GBC-FIN-0003. **Source:** WV-PREFIX.
**Proof / guard:** Preserve user-native conditional prime channels.

### GBC-FIN-0031 — No circular closure from bookkeeping
**Kind / status:** OPEN_PROOF_OBLIGATION / OPEN_UNIFORM_STRICT_MARGIN
**Statement:** A final countercase emptiness proof cannot be obtained solely by rewriting the equalities G+T=S or G+H+B*=|Q*|+J; a non-oracular positive reserve must be proved.
**Depends on:** GBC-MATH-0014, GBC-MATH-0017, GBC-FIN-0025. **Source:** PR-SYN3.
**Proof / guard:** Present exact math separately from proof-generating estimates.

## 6. Active formalization and proof gates

1. Replay the R004 staged standalone Lean definitions in the receiving host; prove an *explicit* namespace-level bridge to C9, do not replace the native C9 API.
2. Formally prove Finset/Set witness correspondence, odd physical carrier equivalence, and the base E=4 exception.
3. Keep accepted C10 native upper caps distinct from planned C11 independent Raw/SS/credit lower floors.
4. To settle Goldbach: derive a noncircular universal strict surplus or provide a verified counterexample; arithmetic identities alone do not discharge this.
5. Update registry R005 only after hash validation of R004, live KernelReview/LedgerLog refresh, carrier/hypothesis/evidence audit, and append-only delta.

## 7. Current source-review synchronization

KernelReview S02-08D3 static review: 234/541 paths, TrackA 77/145, Goldbach_and_Surplus 14/16; no fresh Lean compilation. V71 C9 accepted as isolated 151-core/4-consumer audit; C10 accepted isolated 168-core/4-consumer; C11 planned in the reviewed ledger.

## 8. Source URLs

- `PR-SYN1` — ProjectReview 001–025 synthesis: https://drive.google.com/file/d/1uv9PGj1o3HA7FwWgJkyDXvic9LBtCQaW/view (derived secondary archive)
- `PR-SYN2` — ProjectReview 026–050 synthesis: https://drive.google.com/file/d/1q630km_3eKWgOdLLPq7Ks2Q--TPCt-jk/view (derived secondary archive)
- `PR-SYN3` — ProjectReview 051–075 synthesis: https://drive.google.com/file/d/1FZnlYfT40IpZA_D0s7ic6yEmh3JDZ6s0/view (derived secondary archive)
- `PR-V69` — ProjectReview V69 final closure review: https://drive.google.com/file/d/14AzyTvzc7TYjAKgoMewCIp_b7t3HsqqO/view (read-only historical source text)
- `PR-B111` — ProjectReview B111 physical edge census: https://drive.google.com/file/d/1WGY2bqAdIWefFlfb2DcF8HmnHZc9bS3X/view (finite arithmetic and universal identities)
- `PR-B118` — ProjectReview B118 theorem register: https://drive.google.com/file/d/1FEjb_WXk7CKcFrwKPSRZq5LeIW-2H5am/view (not host-compiled)
- `PR-REBASE` — Native Grid/Wave rebase checkpoint: https://drive.google.com/file/d/1YycNvJuvOrugOM6DexLMGDfuqRQ04HVK/view (uncompiled draft)
- `PR-INVENTORY` — LedgerLog original 467-source inventory: https://drive.google.com/file/d/14mYOZCSoPLVFsV_CaBtsrxP-Zijm_RAa/view (snapshot Oct 13 only)
- `PR-INTAKE` — LedgerLog post-manifest additional-source intake: https://drive.google.com/file/d/1wpaLnqpvo8wwVBT2dly78hV0eYUgC3iV/view (43 additional source IDs)
- `PR-LL2` — LedgerLog2 missed-source audit: https://drive.google.com/file/d/1p7bR-4iq4tKMSgtrstDP2SqboBkMQ66J/view (94 curated source occurrences)
- `KR-C1` — KernelReview S02-08C1 exact prefix and flicker: https://drive.google.com/file/d/1IBsZh6yS82AeobKu3l0lMlX-Swd6AFax/view (source-byte-audited; no new Lean compilation)
- `KR-C4` — KernelReview S02-08C4 physical capacity closure: https://drive.google.com/file/d/1XKTjQwMN0-NqXJoTJpF6_AXo7unONAGV/view (source-byte-audited; no new Lean compilation)
- `KR-C5` — KernelReview S02-08C5 primorial population and transfer: https://drive.google.com/file/d/1wdgoCSX2BcMKqxVWauwn1nVABAyyRrBx/view (source-byte-audited; no new Lean compilation)
- `KR-C6` — KernelReview S02-08C6 primorial signatures/species: https://drive.google.com/file/d/1W5uz0uWsD7IdfFobNvUQ4IL4A81avvUl/view (source-byte-audited; no new Lean compilation)
- `KR-C7` — KernelReview S02-08C7 restricted frame and signed advance: https://drive.google.com/file/d/1OF5INYOPIXzfVMUJrKQ8mtyTe0-720Rh/view (source-byte-audited; no new Lean compilation)
- `V71-C9` — V71 C9 even-target countercase source handoff: https://drive.google.com/file/d/1_o0Xu2Cz_qEeAG7J_OEHpdczjXkLowa2/view (original report says awaiting host, later C10 parent establishes C9 accepted)
- `V71-C10` — V71 C10 host acceptance and C11 plan: https://drive.google.com/file/d/1oJdAbjIMPkRcTCnuljQRynEDUfh-Ded6/view (C10 isolated host accepted 168 core 4 consumer, not installed)
- `WV-REF` — Full Modular Wave reference: https://drive.google.com/file/d/1UilCCiqmJx_RbFDhhMs7P8JDO3dvMuG7/view (arithmetic source definition)
- `WV-FLICKER` — Exact segment Flicker formulation: https://drive.google.com/file/d/12oSnec2mkpJekEZb2GyQcB-fQ26Tr0iE/view (exact identities with conditional closure)
- `WV-NEXTPRIME` — Next-prime cycle and multi-prime return: https://drive.google.com/file/d/1JtrdNvlW3-qq96z0au57utJpiQBHzDJp/view (finite next-prime cycle acceptance distinct from Lean)
- `WV-GRID` — Original full modular signature grid and diagonal research: https://drive.google.com/file/d/1uFCECMKUBsKd4HrixwNu6ZTWb7IX6C-6/view (source-derived mathematical geometry, not host proof)
- `WV-PREFIX` — PrefixSet/Bitmap/WaveSet/MUR geometry checkpoint: https://drive.google.com/file/d/17rrBI3SIoow-gigGMAyd8fI91L7gEfVP/view (source-derived exact identities and research hypotheses)
- `WV-STEP1` — V3 Step 1 prefix-conditioned Wave specification: https://drive.google.com/file/d/1AHt-8rBOcj7hQeWZy9KiUftdIS_UbBl3/view (arithmetic specification, no new host replay)
- `WV-REFLECT` — Reflected Prefix/Wave MUR physical windows: https://drive.google.com/file/d/11JmsjmehdIHwGHBrwBXJIrB2tGPJEHMF/view (source-defined reflected intervals and transport)
- `KR-D1` — KernelReview S02-08D1 Goldbach/Surplus correction finite: https://drive.google.com/file/d/1FHuoj-Wy-NkrnAeO-kYTS6Yj8_Oma0hl/view (six source paths static byte audit; no new Lean compile)
- `KR-D1-LEDGER` — KernelReview S02-08D1 source registry: https://drive.google.com/file/d/1cpywYlsK0T82d2tXRvc_BxMAGSqFBYlI/view (source registry audit; no new Lean compile)
- `WV-FMS-DRAFT` — Native grid/Wave rebase staged Lean draft: https://drive.google.com/file/d/1E1ZORdispkpCnzo84vDnaLlcvOhj4ZYj/view (staged uncompiled; interface proposal only)
- `KR-D2` — KernelReview S02-08D2 Goldbach cardinality/multiplicity/surplus: https://drive.google.com/file/d/1Sq3L1W-DRnbbnF_5wXylcGNz1tXv5PTP/view (V67/V69/V70 source SHA256/byte-identical static inspection; NO new Lean compilation or axiom replay)
- `KR-D2-LEDGER` — KernelReview S02-08D2 raw source and declaration ledger: https://drive.google.com/file/d/1hHQ9YyjP2zyJ2UJsOYFAoaUnBEsmYQZC/view (source custody and declaration ledger; not standalone compiled proof evidence)
- `PR-B113` — ProjectReview Batch 113 double-long external collision census: https://drive.google.com/file/d/11HoYhYWYN6UwhatKa9ql0M0DFV27yqE7/view (source-derived universal conditional identities and finite audited targets; no fresh Lean host acceptance)
- `KR-D3` — KernelReview S02-08D3 incidence/local surplus/overlap/paired bridge: https://drive.google.com/file/d/13BPatTYqiq8KTqZ_B4U2Hr1rqgo4tWdN/view (234/541 static SHA256 original source comparison; no fresh Lean compilation)
- `KR-D3-LEDGER` — KernelReview S02-08D3 source declaration inventory: https://drive.google.com/file/d/1Aq7vqZ8DmNZuPu4imCYtWcZayc961ELB/view (source proof text and hashes, not host proof receipt)
- `V71-C9-ACCEPTED` — V71 C9 actual staged host acceptance and next C10 plan: https://drive.google.com/file/d/1YA2_lya8-eL4gf47XXgWwOoCobelPT63/view (151 core, four consumer report foundation audits; isolated installed=false)
