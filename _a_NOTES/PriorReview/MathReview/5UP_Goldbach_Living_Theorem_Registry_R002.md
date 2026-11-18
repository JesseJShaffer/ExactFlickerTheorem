# 5UP–MUR–Space | Living Goldbach Countercase Theorem Registry — R002

**Stage II: OPERATIONS.** Append-only successor to R001 countercase mathematics; retains the full original 20 theorem objects and their source records unchanged.

**Parent R001 SHA-256:** `2f4f8bc4ea6b1850dd17658515d1884ea6b0219372ae442309ffa02663512926`  
**R002 JSON SHA-256:** `57a69f71a2d70fc267f165db0e543776f682d3ccfcd16b79bee0f64cff872eed`  
**Ledger:** 55 total theorem/operation records; 35 new R002; 88 dependency edges; 27 source references; 11 work items.

**Status boundaries:** Exact algebra is mathematical; bounded tests are finite; reviewed Lean source is not a fresh compiled replay; the separate V71 C10 host-accepted stage is uninstalled; no new R002 Lean build or unconditional Goldbach closure.

## 1. Governing countercase and no-drift commitments

For even E=2M with M≥3, the physical odd candidate radii and their complementary prime witnesses remain exactly as in `GBC-MATH-0001`–`GBC-MATH-0020` (R001). The strict global countercase-exclusion theorem is still open.

The new R002 operations are not competing countercase definitions. They are bijective coordinate changes, exact finite counts, or explicit counterexamples to unjustified inferences. Both the **Full Modular Signature (FMS) grid** and the **factorial/primorial Wave grid** remain active, and the MUR reflection retains the physical endpoints.

### Consistent variables

| Symbol | Meaning |
|---|---|
| `X,m` | Absolute integer X and FMS divisor m≥2 |
| `Q_m(X), r_m(X)` | Full-grid quotient and residual of X mod m |
| `A=N!` | Factorial lighthouse segment length |
| `P=∏_{p≤N}p` | Primorial core, not a physical interval length |
| `Γ=A/P` | Count of primorial copies in a factorial segment |
| `j,c,r` | Factorial segment index, primorial copy, primorial residue |
| `B` | Physical interval length in the local Euclidean Wave–Shear lemma |
| `d` | Local modulus/period when analyzing a physical span B |
| `β` | One selected residue in a physically clipped progression |

## 2. Exact linked operations

The operation graph is organized by the mathematical function of each construction. R001 dependencies are cited directly in each new theorem record.

### 2.1 Full Modular Signature grid, movement, diagonal shear (R002-0001 to 0007)

For every admissible cell, `X = m Q_m(X) + r_m(X)` and `0≤r_m(X)<m`. Horizontal/vertical/diagonal changes must recompute `div` and `mod` at quotient boundaries. The familiar diagonal law `Δr=−(Q−1)` is conditional on remaining in the same quotient band.

### 2.2 Zero-factorial anchoring, Prefix, and Wave (0008 to 0014)

`X=jA+cP+r` with the correct range constraints is unique. Under `m|A`, a WaveSet shift adds `A/m` to the FMS quotient and leaves the FMS residual unchanged. The PrefixFilter `gcd(r,P)=1` allows but never requires primality. Prime factorial steps introduce one new forbidden lift; composite steps repeat the old bitmap.

### 2.3 Next-prime clock and OMC Flicker (0015 to 0023)

For the least prime `p>N`, the next-prime raw strike has exactly one phase mod p. Proper strikes are automatically first-owned by p for a Prefix-safe source. Raw `q` shadows have exact q-segment periodicity, a constant quotient bulk and an exact remainder wave. OMC first-owner ownership removes overlaps and admits an inherited/frontier square activation split.

### 2.4 MUR reflection and signed target transport (0024 to 0027)

For `E=2M`, `(x,E−x)=(M−R,M+R)`; moving one factorial Wave window inward transports endpoints `(x,y)->(x+A,y−A)` on legal physical windows, preserving low-fiber phases while oppositely translating their quotients. Advancing the target by +2k at fixed x uses a different signed gain/loss transport. The two transports are not conflated.

### 2.5 Physical Euclidean Wave–Shear and Batch 118 (0028 to 0035)

For a physical span `B` and actual local period `d`, `B = (B div d)*d + B mod d`. For the clipped progression `(a,a+B]`, the count in one residue β mod d is exactly `floor(B/d)+1[((β−a−1) mod d)<(B mod d)]`. In the generic B118 branch, `d=2s` and **`B=R_{q,s}−q`**, not the full even target E or an unphysical primorial period.

#### Verification of the externally proposed Wave–Shear strengthening

- **Supported:** quotient/remainder coupling is exact; on a fixed B and fixed quotient k plateau, `B mod d = B−kd` decreases linearly in d; a boundary bit vanishes for a whole local period `d|B`.
- **Not supported without additional hypotheses:** that coupling prevents clustering across moduli; that every quotient transition occurs at a visited zero residual; that the local identities alone prove a nontrivial aggregate margin.
- **Concrete correction 1:** B=20, d=11,…,19, residue 1. All nine boundary bits are 1 while the remainders decrease 9,…,1.
- **Concrete correction 2:** B=20, d=7 gives quotient/remainder (2,6), d=6 gives (3,2). The quotient steps upward with neither visited remainder equal to zero.

### 2.6 Full R002 theorem ledger

#### GBC-OP-0001 — Full modular-signature grid state
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For X>=0,m>=2: Q_m(X)=X div m, r_m(X)=X mod m, 0<=r_m(X)<m, X=m*Q_m(X)+r_m(X).
**Reason / proof requirement:** Euclidean division uniqueness.
**Dependencies:** `GBC-MATH-0003`.
**Source IDs:** `WV-GRID`, `WV-REF`, `PR-REBASE`.

#### GBC-OP-0002 — Downward integer-grid step and carry
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** At fixed m>=2: (Q,r) for X->X+1 becomes (Q,r+1) when r<m-1, or (Q+1,0) when r=m-1.
**Reason / proof requirement:** Write X=Qm+r and divide X+1.
**Dependencies:** `GBC-OP-0001`.
**Source IDs:** `WV-GRID`, `WV-REF`.

#### GBC-OP-0003 — Upward integer-grid step and borrow
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For X>0 at fixed m>=2: X->X-1 maps (Q,r) to (Q,r-1) if r>0, or (Q-1,m-1) if r=0 (the latter requires Q>=1).
**Reason / proof requirement:** Exact subtraction and Euclidean bounds.
**Dependencies:** `GBC-OP-0001`.
**Source IDs:** `WV-GRID`, `WV-REF`.

#### GBC-OP-0004 — Rightward modulus-grid step and quotient recomputation
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** At fixed X,m>=2: move m->m+1; new (Q',r') = (X div (m+1),X mod (m+1)). If the quotient stays Q, then r'=r-Q; this conditional case requires r>=Q.
**Reason / proof requirement:** X=Qm+r=Q(m+1)+(r-Q); if r<Q the quotient cannot stay Q.
**Dependencies:** `GBC-OP-0001`.
**Source IDs:** `WV-GRID`, `WV-REF`.

#### GBC-OP-0005 — Leftward modulus-grid step and quotient recomputation
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** At fixed X and m>=3: move m->m-1; new pair by division. If quotient remains Q, r'=r+Q, with requirement r+Q<m-1.
**Reason / proof requirement:** X=Q(m-1)+(r+Q).
**Dependencies:** `GBC-OP-0001`.
**Source IDs:** `WV-GRID`, `WV-REF`.

#### GBC-OP-0006 — Down-right diagonal shear with quotient-boundary guard
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Move (X,m)->(X+1,m+1). If new quotient remains Q, r'=r-(Q-1), provided 0<=r-(Q-1)<m+1; otherwise recompute quotient and carry.
**Reason / proof requirement:** X+1=Q(m+1)+r-(Q-1).
**Dependencies:** `GBC-OP-0002`, `GBC-OP-0004`.
**Source IDs:** `WV-GRID`, `WV-REF`.

#### GBC-OP-0007 — Up-left diagonal shear with quotient-boundary guard
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For X>=1,m>=3 move (X,m)->(X-1,m-1). If new quotient stays Q, r'=r+(Q-1), provided 0<=r+Q-1<m-1.
**Reason / proof requirement:** X-1=Q(m-1)+(r+Q-1).
**Dependencies:** `GBC-OP-0003`, `GBC-OP-0005`.
**Source IDs:** `WV-GRID`, `WV-REF`.

#### GBC-OP-0008 — Factorial Lighthouse and primorial prime-zero spine
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For N>=2 set A=N!, P=product of primes p<=N and Gamma=A/P. Every m in [2,N] divides A; every prime p<=N divides P and A. A resets lower full-signature residuals; P resets lower prime residuals only.
**Reason / proof requirement:** m|N! for m<=N; prime support of factorial, P|A.
**Dependencies:** `GBC-OP-0001`.
**Source IDs:** `WV-REF`, `WV-PREFIX`, `WV-STEP1`.

#### GBC-OP-0009 — Unique anchored Wave / Prefix/copy decomposition
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For X>=0, A=Gamma P, P>0, Gamma>0: X=jA+cP+r uniquely with j=X div A, 0<=c<Gamma, 0<=r<P; r is the primorial residue, c the within-factorial copy, j the factorial segment.
**Reason / proof requirement:** Two nested Euclidean divisions: X=jA+u then u=cP+r.
**Dependencies:** `GBC-OP-0008`.
**Source IDs:** `WV-PREFIX`, `WV-STEP1`, `PR-REBASE`.

#### GBC-OP-0010 — Bidirectional anchored-to-FMS coordinates
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For x=jA+cP+r and any m>=2, FMS_m(x) is uniquely ((jA+cP+r) div m,(jA+cP+r) mod m). For m|A, Q_m(x)=j(A/m)+Q_m(cP+r), r_m(x)=r_m(cP+r).
**Reason / proof requirement:** Euclidean division and m|A, retaining all quotient/copy information.
**Dependencies:** `GBC-OP-0001`, `GBC-OP-0009`.
**Source IDs:** `WV-REF`, `WV-STEP1`, `KR-C1`.

#### GBC-OP-0011 — PrefixFilter conditional admissibility, not primality
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** With P=product of primes <=N, x=jA+cP+r is Prefix-safe iff gcd(r,P)=1 (equivalently gcd(x,P)=1). This excludes all lower proper factors but is not a prime predicate.
**Reason / proof requirement:** P|A; gcd(cP+r,P)=gcd(r,P); e.g. x=25 in WaveSet 1 of 4!=24 has r=1 mod 6 but is composite.
**Dependencies:** `GBC-OP-0009`.
**Source IDs:** `WV-PREFIX`, `WV-STEP1`, `KR-C1`.

#### GBC-OP-0012 — Correct prime-step factorial support refinement
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** If N+1=p prime, then A_{N+1}=p A_N, P_{N+1}=pP_N and Gamma_{N+1}=Gamma_N.
**Reason / proof requirement:** Factorial recurrence and insertion of exactly one new prime into rad(N!).
**Dependencies:** `GBC-OP-0008`.
**Source IDs:** `WV-STEP1`, `WV-NEXTPRIME`.

#### GBC-OP-0013 — Correct composite-step factorial support refinement
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** If N+1=c is composite, A_{N+1}=cA_N, P_{N+1}=P_N and Gamma_{N+1}=c Gamma_N. The prime-condition bitmap repeats rather than acquiring a new prime exclusion.
**Reason / proof requirement:** Factorial recurrence; all prime factors of c are <=N.
**Dependencies:** `GBC-OP-0008`.
**Source IDs:** `WV-STEP1`, `WV-PREFIX`.

#### GBC-OP-0014 — Next-prime lifts lose one residue copy
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** If p>N is the next prime and gcd(r,P_N)=1, among p lifts r+kP_N (0<=k<p), exactly one is divisible by p and p-1 retain gcd(.,pP_N)=1.
**Reason / proof requirement:** P_N invertible modulo p; unique solution k=-r P_N^{-1} mod p.
**Dependencies:** `GBC-OP-0012`, `GBC-OP-0011`.
**Source IDs:** `WV-STEP1`, `WV-PREFIX`.

#### GBC-OP-0015 — Next-prime WaveSet strike phase
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For prime p>N, gcd(A,p)=1. At fixed full factorial Prefix slot u, p|(jA+u) iff j=-u A^{-1} mod p; the raw strike returns after p WaveSets.
**Reason / proof requirement:** Multiplicative inverse exists since every prime factor of A is <=N.
**Dependencies:** `GBC-OP-0009`, `GBC-OP-0008`.
**Source IDs:** `WV-NEXTPRIME`, `WV-FLICKER`.

#### GBC-OP-0016 — Next-highest-prime proper strike is first owner
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Let p be least prime>N, x=jA+u>p and gcd(u,P_N)=1. If p|x then LPF(x)=p; prime-source self-zero x=p does not count as proper composite obstruction.
**Reason / proof requirement:** No prime <=N divides x and no prime lies strictly between N and p.
**Dependencies:** `GBC-OP-0011`, `GBC-OP-0015`.
**Source IDs:** `WV-NEXTPRIME`, `KR-C5`.

#### GBC-OP-0017 — Exact raw q shadow and Wave index periodicity
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For q>N prime, H_q(j)=#{u:0<=u<A, gcd(u,P)=1, q|(jA+u)}. Then H_q(j+q)=H_q(j).
**Reason / proof requirement:** Fixed u divisibility unchanged on adding qA; Prefix is fixed.
**Dependencies:** `GBC-OP-0011`, `GBC-OP-0015`.
**Source IDs:** `WV-FLICKER`, `WV-REF`.

#### GBC-OP-0018 — Raw strike complete-cycle conservation
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For any q>N prime, sum_{h=0}^{q-1} H_q(j+h) = Gamma*phi(P), the exact number of full Prefix-safe factorial slots.
**Reason / proof requirement:** For each full slot u, j+h covers all q phases and is divisible by q exactly once.
**Dependencies:** `GBC-OP-0017`, `GBC-OP-0009`.
**Source IDs:** `WV-FLICKER`, `WV-NEXTPRIME`.

#### GBC-OP-0019 — Raw higher-prime quotient/boundary Flicker split
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Let Gamma=a_q q+rho_q (0<=rho_q<q). Then H_q(j)=a_q phi(P)+E_q(j) for an integer 0<=E_q(j)<=phi(P).
**Reason / proof requirement:** Each of the phi(P) safe base primorial residues has Gamma translated copies; an arithmetic progression modulo q has a_q or a_q+1 strikes.
**Dependencies:** `GBC-OP-0017`, `GBC-OP-0009`.
**Source IDs:** `WV-FLICKER`, `WV-REF`.

#### GBC-OP-0020 — Exact Flicker remainder-cycle conservation
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For q>N prime with Gamma=a_q q+rho_q: sum_{h=0}^{q-1} E_q(j+h)=rho_q phi(P).
**Reason / proof requirement:** Subtract q a_q phi(P) from cycle conservation.
**Dependencies:** `GBC-OP-0018`, `GBC-OP-0019`.
**Source IDs:** `WV-FLICKER`.

#### GBC-OP-0021 — LPF first-owner Wave population
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For prime q>N, D_q(j)=#{t>=q: jA<=qt<(j+1)A, LPF(t)>=q}, with t>=2 and LPF(t) defined. All q first-owner fibers are disjoint and q cannot own a composite below q^2.
**Reason / proof requirement:** If q is LPF(qt) then no smaller prime divides t, and conversely; q^2 activates proper ownership.
**Dependencies:** `GBC-OP-0011`, `GBC-MATH-0007`.
**Source IDs:** `WV-FLICKER`, `KR-C5`, `PR-SYN3`.

#### GBC-OP-0022 — Inherited/frontier owner activation split
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Inherited q have q^2<jA; new frontier q satisfy jA<=q^2<(j+1)A. This partitions all q with q^2<(j+1)A, with exact endpoint conventions.
**Reason / proof requirement:** Cut the active range by q^2<jA vs >=jA.
**Dependencies:** `GBC-OP-0021`.
**Source IDs:** `WV-FLICKER`, `KR-C6`.

#### GBC-OP-0023 — Exact first-owner segment transfer
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Let D(j)=sum_{q>N} D_q(j) over active primes. Signed transfer T_j=D(j+1)-D(j) decomposes over inherited owners and newly active frontier owners; it is not generally equal to raw H_q(j+1)-H_q(j).
**Reason / proof requirement:** Unique LPF first owner prevents overlap; subtraction of finite sums; raw q-strike can be claimed first by a smaller prime.
**Dependencies:** `GBC-OP-0021`, `GBC-OP-0022`, `GBC-MATH-0019`.
**Source IDs:** `WV-FLICKER`, `KR-C1`, `PR-SYN3`.

#### GBC-OP-0024 — MUR reflection of physical WaveSet
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For E=2M and x=jA+u with 3<=x<=M, define y=E-x, R=M-x. Then (x,y)=(M-R,M+R), x+y=E, and j->j+1 at fixed u sends (x,y)->(x+A,y-A), R->R-A whenever both windows remain physical.
**Reason / proof requirement:** Direct expansion of x=jA+u; no coordinate approximation.
**Dependencies:** `GBC-MATH-0003`, `GBC-OP-0009`.
**Source IDs:** `WV-REFLECT`, `KR-C1`.

#### GBC-OP-0025 — Paired lower-fiber residual invariance under mirrored window advance
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For m|A, reflected move (x,y)->(x+A,y-A) has r_m(x+A)=r_m(x), r_m(y-A)=r_m(y); quotient increments by +A/m on x and -A/m on y provided y>=A.
**Reason / proof requirement:** Division identities for integral multiples of m.
**Dependencies:** `GBC-OP-0010`, `GBC-OP-0024`.
**Source IDs:** `WV-REFLECT`, `WV-REF`, `KR-C1`.

#### GBC-OP-0026 — Paired PrefixFilter and synchronized-shadow classes
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** If P|A, x=jA+u,y=E-jA-u, then gcd(x,P)=gcd(u,P) and gcd(y,P)=gcd(E-u,P). For odd p|P, if p|E the x/y forbidden residue classes coincide; otherwise they are distinct.
**Reason / proof requirement:** Reduction modulo p, y=E-x; exact membership, not a primality guarantee.
**Dependencies:** `GBC-OP-0011`, `GBC-OP-0024`.
**Source IDs:** `WV-PREFIX`, `WV-REFLECT`.

#### GBC-OP-0027 — Target +2k source-preserving signed transport
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For integer k>=0, fixed lower x, E->E+2k moves y=E-x to y+2k, M->M+k, R=M-x->R+k. For any finite compatible row-index frame, |new|-|old|=|gained|-|lost|.
**Reason / proof requirement:** Direct endpoint arithmetic and finite set gained/lost partition; actual witnesses may change.
**Dependencies:** `GBC-OP-0024`, `GBC-MATH-0019`.
**Source IDs:** `KR-C7`, `PR-SYN2`.

#### GBC-OP-0028 — Euclidean Wave–Shear coupling on one physical span
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For physical interval length B>=0 and divisor d>=1: B=k_d d+h_d, k_d=B div d, h_d=B mod d. k and h are constrained by the same B.
**Reason / proof requirement:** Division algorithm; not a theorem of cross-modulus nonclustering.
**Dependencies:** `GBC-OP-0001`.
**Source IDs:** `WV-REF`, `PR-B118`.

#### GBC-OP-0029 — Constant-shear plateau residual law
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For B>=1,k>=1 and d>=1: floor(B/d)=k iff B/(k+1)<d<=B/k (real inequalities). On that plateau h_d=B-k d is strictly decreasing in d.
**Reason / proof requirement:** Integer quotient inequalities and slope -k.
**Dependencies:** `GBC-OP-0028`.
**Source IDs:** `WV-GRID`, `WV-REF`.

#### GBC-OP-0030 — Exact boundary-bit physical interval occupancy
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** For integer interval (a,a+B], modulus d>=1 and residue beta mod d, with B=k d+h and gamma=(beta-a-1) mod d: count{x:a<x<=a+B,x=beta mod d}=k+1[gamma<h].
**Reason / proof requirement:** Count k complete residue periods plus h consecutive remaining positions; exact irrespective of big CRT period.
**Dependencies:** `GBC-OP-0028`.
**Source IDs:** `PR-B118`, `WV-REF`.

#### GBC-OP-0031 — Boundary bit vanishes for a complete local period
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Under GBC-OP-0030, if B mod d=0 then the interval occupancy is exactly B/d and its remainder indicator is zero, independent of start or beta.
**Reason / proof requirement:** h=0 makes [gamma<h] false.
**Dependencies:** `GBC-OP-0030`.
**Source IDs:** `PR-B118`, `WV-REF`.

#### GBC-OP-0032 — Shear-plateau monotonic residual does not bound boundary-hit clustering
**Classification:** `COUNTEREXAMPLE_TO_UNPROVED_INFERENCE` · **Status:** `EXACT_COUNTEREXAMPLE`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Counterexample to proposed automatic nonclustering: B=20; for every integer d=11,...,19, the remainder h_d=20-d declines from 9 to 1, yet counting x=1 mod d on [1,20] gives boundary bit 1 for all nine moduli.
**Reason / proof requirement:** For a=0, beta=1, gamma=0<h_d whenever h_d>0. Coupled Wave/Shear alone permits clustering.
**Dependencies:** `GBC-OP-0029`, `GBC-OP-0030`.
**Source IDs:** `WV-GRID`, `PR-B118`.

#### GBC-OP-0033 — Quotient-band crossing need not pass through a zero remainder
**Classification:** `COUNTEREXAMPLE_TO_UNPROVED_INFERENCE` · **Status:** `EXACT_COUNTEREXAMPLE`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Counterexample: B=20, at d=7, floor(20/7)=2 and h=6; at d=6, floor(20/6)=3 and h=2. Quotient rises even though both boundary remainders are nonzero.
**Reason / proof requirement:** Direct Euclidean divisions; a quotient jump is not equivalent to divisibility of B by the visited d.
**Dependencies:** `GBC-OP-0028`, `GBC-OP-0029`.
**Source IDs:** `WV-GRID`, `WV-REF`.

#### GBC-OP-0034 — Batch118 CRT boundary bit is an exact local Wave–Shear count
**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.
**Domain:** B118 generic external branch, physical clipped interval nonempty, q,s odd primes > z and <= H, q != s, s does not divide E
**Statement:** For generic external B118 pair (q,s), s odd prime, gcd(q,s)=1, s does not divide E, R_{q,s}>q: m=2s, B=R_{q,s}-q; beta is unique odd r residue with qr=E mod s. N_{q,s}=B div m + 1[((beta-q-1) mod m)<(B mod m)].
**Reason / proof requirement:** Directly apply physical interval occupancy to (q,R] and m=2s; includes quotient and remainder and carries physical clip. Does not imply global aggregate cancellation.
**Dependencies:** `GBC-OP-0030`, `GBC-MATH-0020`.
**Source IDs:** `PR-B118`, `WV-REF`.

#### GBC-OP-0035 — Uniform nontrivial aggregate boundary bound remains a separate theorem
**Classification:** `OPEN_PROOF_OBLIGATION` · **Status:** `OPEN_UNIFORM_BOUND`.
**Domain:** Integers/naturals subject to displayed positivity and domain restrictions
**Statement:** Neither B=k d+h nor piecewise linear h_d alone proves a saving in sums of coupled indicators with d-dependent offsets and physical interval lengths. An independently proved bound or a different physical countercase contradiction is required.
**Reason / proof requirement:** GBC-OP-0032 and 0033 invalidate proposed unconditional nonclustering and zero-boundary-crossing shortcuts.
**Dependencies:** `GBC-OP-0032`, `GBC-OP-0033`, `GBC-OP-0034`, `GBC-MATH-0020`.
**Source IDs:** `PR-B118`, `PR-V69`.

## 3. Source and Lean status reconciliation

- `KernelReview S02-08D1` is the newest observed static review: six more TrackA Goldbach/Surplus files, 226/541 unchanged carried-forward paths reviewed, Track A 69/145, Goldbach_and_Surplus 6/16. Next review S02-08D2 is planned. No fresh Lean build or `#print axioms` replay for D1.
- `KernelReview S02-08C7` completed the existing TrackA Exact_Prefix_and_Advance 14/14 source review; use the native module names in that inventory rather than guessing new namespaces.
- `V71 C10 ProofFix1` has a separately documented host-accepted isolated stage, 168 core + 4 consumer `#print axioms` reports, standard foundations, **installed=false**. C11 remains planned until a new receipt is established.
- The staged `FiveUP.NativeGridWaveDraft` is an uncompiled additive proposal. R002 has not installed or rebuilt it.

## 4. Existing R001 theorem chain (unchanged)

- `GBC-MATH-0001` — Even-target countercase predicate; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0002` — Canonical odd physical radius domain; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0003` — Midpoint sum and physical parity; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0004` — Odd prime-pair physical bijection; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0005` — Physical witness and blocked partition; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0006` — Perfect Anti-Shield is witness emptiness; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0007` — Countercase iff physical total blocking; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0008` — Physical partition cardinal balance; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0009` — Strict physical capacity equivalence; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0010` — Countercase excludes strict obstruction budget; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0011` — Base even target four; `DERIVED_ELEMENTARY`.
- `GBC-MATH-0012` — Global countercase exclusion equivalence; `DERIVED_LOGICAL_EQUIVALENCE`.
- `GBC-MATH-0013` — Native V56 witness equivalence; `SOURCE_REPORTED_EXISTING; ADAPTER_NOT_COMPILED`.
- `GBC-MATH-0014` — Source/tail physical obstruction balance; `SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING`.
- `GBC-MATH-0015` — Prefix owner-mass balance; `STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN`.
- `GBC-MATH-0016` — Native prefix strict-gap witness condition; `STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN`.
- `GBC-MATH-0017` — Bilateral Q-star compensation ledger; `SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING`.
- `GBC-MATH-0018` — Bilateral independent strict-margin certificate; `CONDITIONAL_MATHEMATICAL_THEOREM; UNIFORM_PREMISE_OPEN`.
- `GBC-MATH-0019` — Exact signed target-advance conservation; `TRACKF_REGISTERED; TRACKA_STATIC_SOURCE_AUDITED`.
- `GBC-MATH-0020` — Countercase uniform exclusion remains open; `OPEN_NOT_PROVED`.

## 5. Stage queue and working gates

**R003** must define exact sets and relationships (witness/blocked/owner, Raw/Q*/J, native wave-lifted counterpart), prove genuine bijections/finite-set partitions with physical/prime-source exceptions, and cross-reference every newly used existing theorem ID. Do not equate differently clipped carriers by shared labels.

**R004** will define final arithmetic and Lean `Set` countercase objects using R001–R003; it must separate logical emptiness equivalences from independently proved strict nonemptiness.

**Future proof gate:** a uniform all-even margin or an explicit counterexample, independent of actual Goldbach witness counts; current data does not assert one.

## 6. Registry invariants and reproducibility

- Parent R001 SHA from immutable delta verified before all R002 adds.
- Every new theorem dependency points to an earlier theorem; every source ID is resolvable; all 20 old theorem objects and old 20 source records preserved.
- Independent bounded oracle: 244132 direct arithmetic checks across 27 categories; finite, not Lean.
- R002 successor JSON, delta, source index, audit and scripts are included in the versioned source ZIP. No old Drive files overwritten.

## 7. New source links

- `WV-GRID` — [Original full modular signature grid and diagonal research](https://drive.google.com/file/d/1uFCECMKUBsKd4HrixwNu6ZTWb7IX6C-6/view) — source-derived mathematical geometry, not host proof.
- `WV-PREFIX` — [PrefixSet/Bitmap/WaveSet/MUR geometry checkpoint](https://drive.google.com/file/d/17rrBI3SIoow-gigGMAyd8fI91L7gEfVP/view) — source-derived exact identities and research hypotheses.
- `WV-STEP1` — [V3 Step 1 prefix-conditioned Wave specification](https://drive.google.com/file/d/1AHt-8rBOcj7hQeWZy9KiUftdIS_UbBl3/view) — arithmetic specification, no new host replay.
- `WV-REFLECT` — [Reflected Prefix/Wave MUR physical windows](https://drive.google.com/file/d/11JmsjmehdIHwGHBrwBXJIrB2tGPJEHMF/view) — source-defined reflected intervals and transport.
- `KR-D1` — [KernelReview S02-08D1 Goldbach/Surplus correction finite](https://drive.google.com/file/d/1FHuoj-Wy-NkrnAeO-kYTS6Yj8_Oma0hl/view) — six source paths static byte audit; no new Lean compile.
- `KR-D1-LEDGER` — [KernelReview S02-08D1 source registry](https://drive.google.com/file/d/1cpywYlsK0T82d2tXRvc_BxMAGSqFBYlI/view) — source registry audit; no new Lean compile.
- `WV-FMS-DRAFT` — [Native grid/Wave rebase staged Lean draft](https://drive.google.com/file/d/1E1ZORdispkpCnzo84vDnaLlcvOhj4ZYj/view) — staged uncompiled; interface proposal only.
