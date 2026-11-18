# Batch 113 — Residual Single-Owner CRT Dispersion and External Collision Credits

**Project:** 5UP-MUR-Space / 5iBER · Goldbach physical carriers · Tracks A/B/C/BC/F  
**Checkpoint:** 2026-10-16, following accepted Batch 112 arithmetic and the newest inspected LedgerLog V71 C7/C8 handoffs.  
**Formal stage:** Arithmetic derivations and bounded independent audits; Lean theorem candidates supplied for host stage verification.  
**Evidence standard:** Quantified universal identities; quantified conditional certificates; exact finite audits; source-custody metadata. Prior records and host source files are preserved.

## Goals, operating rules and scope

Goal: construct explicit target-only cutoffs u(E),w(E) and an analytic bound for the positive capacity gap L2(E)−B(E;u,w), including an explicit threshold and a separately audited finite complement. Each operation uses exact physical parity, prime-self resonance, short/long owner guards, signed CRT prefix floors and an independent counting implementation. Computation is segmented into short bounded runs, with process memory well below the 8-GiB host budget. New records are versioned; source archives stay read-only.

Let E≥6 be even, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), and Q={p prime:z<p≤H}. The physical owner triples have q,s∈Q, q<r≤H odd, a=qr>0, b=E−a>0, s|b, b/s>H, small-prime sieve exclusions through u on r and w on b, and prime r on the shared-prime/target-divisor exceptional branches. The physical key is min(a,b); its unique-cardinality population is D. Let L2 and K be the accepted Batch 112 compensated-carrier quantities, with K=N₂,₁^square+3N₂,₂. When Q is nonempty, u†=floor(H/min Q).

## Main mathematical discovery — universal external-root cancellation

For **all admissible E with Q nonempty** and cutoffs u†≤u≤z, 0≤w≤z, the Batch 112 collision-collapse theorem gives

\[
D(E;u,w)=A_1(E;u,w)-C_S(E;u,w).
\]

Partition C_S by a double-long endpoint b=n s₁s₂ (s₁<s₂∈Q) and the short owner q of a=E−b:

* External class: q∉{s₁,s₂}. Here q|E−n s₁s₂ is equivalent to n≡E(s₁s₂)⁻¹ (mod q), and **0<n<z<q gives at most one n per fixed (s₁,s₂,q)**.
* Resonant class: q∈{s₁,s₂}. Necessarily q|E, and the full native prime-r and physical guards apply.

Both classes are disjoint, exhaustive, and nonnegative. Therefore, **to infinity within the quantified domain**,

\[
\boxed{D=A_1-C_S^{ext}-C_S^{res},\qquad D\le A_1-C_S^{ext}.}
\]

Since the compensated envelope C_z≤K+D and the exact carrier relation is G=L₂−C_z,

\[
\boxed{L_2(E)>K(E)+A_1(E;u,w)-C_S^{ext}(E;u,w)
\quad\Longrightarrow\quad G(E)>0.}
\]

The exceptional collision credit can be bounded entirely by target data:

\[
0\le C_S^{res}\le |T_E|(|Q|-1)\left\lfloor\frac{z-1}{2}\right\rfloor,
\qquad T_E=\{s\in Q:s\mid E\},\quad |T_E|\le2.
\]

The external-only envelope exactly equals D whenever T_E is empty. This is a positive, universal structural statement; the remaining root dispersion estimates are the target of the next mathematical stage.

## Generic CRT root and exact signed prefix-floor theorem

For q≠s in Q with s∤E, define

\[
R(q,s)=\min\left(H,\left\lfloor\frac{E-s(H+1)}q\right\rfloor\right),\quad
x_{q,s}\equiv E q^{-1}\pmod s,
\]

and let β∈[0,2s) be the unique **odd** residue with β≡x (mod s). A generic owner has q<r≤R(q,s), r≡β (mod 2s). For the nonempty physical interval R(q,s)>q, the unsieved exact root count is

\[
N_{q,s}^{raw}=\left\lfloor\frac{R(q,s)-\beta}{2s}\right\rfloor-
\left\lfloor\frac{q-\beta}{2s}\right\rfloor.
\]

At asymmetric cutoffs u,w, let P be the product of odd primes up to max(u,w), M=2sP and v=min(u,w). CRT gives the following permitted class count, independent of the individual q,s (under the generic branch hypotheses):

\[
\kappa(E;u,w)=
\prod_{3\le p\le v,\ p\text{ prime}}(p-2+\mathbf1_{p\mid E})
\prod_{v<p\le\max(u,w),\ p\text{ prime}}(p-1).
\]

With A the exact permitted classes modulo M and R(q,s)>q, the filtered physical count is

\[
N_{q,s}(E;u,w)=
\sum_{\alpha\in A}
\left(\left\lfloor\frac{R(q,s)-\alpha}M\right\rfloor-
\left\lfloor\frac{q-\alpha}M\right\rfloor\right).
\]

Writing ℓ=max(0,R−q), and defining the empty-interval count as zero, the uniform **signed phase remainder bound** is

\[
\boxed{N_{q,s}=\kappa\left\lfloor\frac{\ell}M\right\rfloor+\delta_{q,s},\qquad 0\le\delta_{q,s}\le\kappa.}
\]

In the short-prefix regime ℓ<M, the actual count equals the phase remainder δ. Therefore the next universal capacity estimate should bound or aggregate these actual integer phase remainders with explicit endpoints, rather than replace them with period-averaged density.

## Independently audited finite results

**Eight cutoff records on seven selected large even targets** were reconciled with predecessor Batch 112 numeric fields and a new independently structured CRT and double-long-factorization oracle. Seven cutoff records have a positive external-only margin. The signed negative row is retained exactly at the structural-collapse cutoff of the 56M stress target.

| E | u | w | L₂ | K | A₁ | External CS | Resonant CS | Exact D | External-only margin |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10000000 | 14 | 0 | 44643 | 567 | 41205 | 7289 | 0 | 33916 | +10160 |
| 1000000 | 9 | 0 | 6328 | 132 | 5122 | 829 | 0 | 4293 | +1903 |
| 100000 | 5 | 0 | 913 | 18 | 486 | 63 | 0 | 423 | +472 |
| 10000 | 4 | 0 | 139 | 0 | 54 | 3 | 0 | 51 | +88 |
| 2000000 | 11 | 0 | 11248 | 154 | 9421 | 1595 | 0 | 7826 | +3268 |
| 5000000 | 12 | 0 | 24457 | 296 | 22727 | 4010 | 0 | 18717 | +5444 |
| 56000002 | 19 | 0 | 150480 | 1647 | 197303 | 35413 | 335 | 161555 | -13057 |
| 56000002 | 29 | 0 | 150480 | 1647 | 180849 | 32395 | 335 | 148119 | +379 |

* **21** separate physical-fiber direct/CRT/factorization reconciliations include E=154,182,396,432,442,1000,10000,100000,1000000 and 56000002.
* **300** independent CRT full-period class tests match both exact residue-products and interval progressions. All 300 have physical_length<period, certifying a purely local phase-remainder count in the selected regimes.
* At E=56,000,002 and (u,w)=(29,0): L₂=150480, K=1647, A₁=180849, CS_ext=32395, CS_res=335, D=148119. The **external-only margin is +379**; the **exact physical margin is +714**.

Arithmetic provenance: `Batch_113_Certified_Target_Census.csv`, `Batch_113_Independent_Physical_Fiber_Oracle.csv`, `Batch_113_Independent_Period_CRT.csv`, independent source scripts, predecessor Batch 112 target/cutoff snapshots, source digests and ZIP integrity manifest.

## LedgerLog review and live formalization relationship

The October 16 `LedgerLog` review includes the later V71-C8 handoff [`V71_C8_Sieved_Cofactors_And_Countercase_Handoff_2026-10-16.md`](https://drive.google.com/file/d/1p6bwWen2B0LQlSS0UOlb1toiaFJhntCf/view): **C8 source prepared, host compilation to follow**. Its receiving **V71-C7** parent was accepted staged with 113 core axiom reports and four importing-consumer reports, and C5/C6 were accepted in their earlier staged checkpoints. The countercase-set API is a separate candidate included in the C8 stage; native prime cofactors, physical clipping, parity, resonance, source masks, and upper/lower prefix guards remain explicit.

**Cross-track mapping:** Track A: cubic frontier and primorial residue classes; Track C: LPF/GPF/PrimeEX owner-depth guards; Track BC: short/long cancellation and exact CRT physical-prefix root counts; Track F: compensated positive-margin implication; V71 C5: cofactor modular inversion and resonance; C6: signed floor transport; C7: prime square and mixed-semiprime cofactor intervals; C8: pending native integration and countercase set interface. All original V70/V71 installed/staged source files are preserved.

## Current proof target and next Batch 114

Construct a uniform analytic inequality that controls **the sum of local phase remainders** across generic owner columns and **the external collision credits** across double-long pairs. The exact universal expression is

\[
L_2(E)-K(E)-A_1(E;u,w)+C_S^{ext}(E;u,w).
\]

Target explicit functions u(E),w(E), an independently bounded L_min(E) and U_max(E), and E₀ such that L_min(E)>U_max(E) for each even E≥E₀; certify the finite interval [4,E₀) separately. Preserve full physical conditions and the self-prime exceptions. Develop Lean theorem statements and consumers in the receiving V71 staged structure, with source hashes, complete axiom rosters and permitted-foundation checks at host acceptance.

---

## 50 numbered mathematical findings
### PR-113-001 — Cubic frontier

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** E≤z³ for z=ceil(E^(1/3)).  
**Arithmetic proof / verification:** This is the defining ceiling property of the integer cube root.  
**5UP-MUR relationship:** Track A canonical cubic cutoff.

### PR-113-002 — Tail-prime separation

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Every q∈Q satisfies z<q≤H.  
**Arithmetic proof / verification:** Definition of the finite tail-prime set.  
**5UP-MUR relationship:** 5UP prime support.

### PR-113-003 — Endpoint prime depth

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Every 0<d<E has at most two Q-prime factors counted with multiplicity.  
**Arithmetic proof / verification:** The product of any three factors exceeding z is greater than z³≥E.  
**5UP-MUR relationship:** Track C PrimeEX depth.

### PR-113-004 — Tail divisors of target

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** The set T_E={s∈Q:s|E} has at most two distinct members.  
**Arithmetic proof / verification:** Three distinct tail-prime divisors have product >z³≥E.  
**5UP-MUR relationship:** Track B resonance budget.

### PR-113-005 — Constructive cutoff

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** When Q is nonempty u†=floor(H/min Q) is an integer in [0,z].  
**Arithmetic proof / verification:** H<z² and min Q>z imply H/min Q<z.  
**5UP-MUR relationship:** Batch 112 multiplier cutoff.

### PR-113-006 — Mixed-owner elimination

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For u≥u†, all mixed short/long endpoint multiplicities are excluded by the r-sieve.  
**Arithmetic proof / verification:** A mixed endpoint has multiplier m≤H/min Q≤u†, so a prime factor of m divides r.  
**5UP-MUR relationship:** Track C factor owner.

### PR-113-007 — Opposite-orientation collapse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At u≥u† the opposite-orientation edge count C_X equals zero.  
**Arithmetic proof / verification:** Two occupied orientations require a mixed endpoint.  
**5UP-MUR relationship:** MUR mirror quotient.

### PR-113-008 — Shared-long collapse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At u≥u† the shared-long edge count C_T equals zero.  
**Arithmetic proof / verification:** A double-short endpoint requires m≤H/q1≤u†.  
**5UP-MUR relationship:** Track BC collisions.

### PR-113-009 — Four-owner collapse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At u≥u† the physical four-owner count N4 equals zero.  
**Arithmetic proof / verification:** A four-owner fiber contains a shared-long edge.  
**5UP-MUR relationship:** Track BC fourth-order capacity.

### PR-113-010 — Residual multiplicity spectrum

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At u≥u† each physical owner fiber has multiplicity 0, 1 or 2.  
**Arithmetic proof / verification:** The inherited {0,1,2,4} spectrum and disappearance of N4.  
**5UP-MUR relationship:** Physical anti-shield.

### PR-113-011 — Residual union count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At u≥u† the exact owner population is D=A1−CS.  
**Arithmetic proof / verification:** Every remaining duplicate is a two-description shared-short edge.  
**5UP-MUR relationship:** Tracks BC/F.

### PR-113-012 — Double-long endpoint factorization

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Every shared-short edge has b=n s1 s2, where s1<s2 lie in Q and n is odd, 3≤n<z.  
**Arithmetic proof / verification:** Distinct long tail divisors and b<E≤z³ bound the multiplier; long-quotient guards give n>1.  
**5UP-MUR relationship:** Track C semiprime fibers.

### PR-113-013 — Long-cofactor lower boundary

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For the ordered long owners s1<s2, n s1>H and hence n≥floor(H/s1)+1.  
**Arithmetic proof / verification:** Both s1 and s2 are long owners of b.  
**5UP-MUR relationship:** V71 C7 guarded interval.

### PR-113-014 — Physical upper boundary

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** The same n obeys n≤min(z−1,floor((E−1)/(s1s2))).  
**Arithmetic proof / verification:** The positive complementary endpoint a=E−n s1s2 requires b≤E−1.  
**5UP-MUR relationship:** MUR physical prefix.

### PR-113-015 — Odd multiplier exactness

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** The double-long multiplier n ranges only over odd integers in the closed bounds above.  
**Arithmetic proof / verification:** The physical endpoints and both tail primes are odd.  
**5UP-MUR relationship:** 5UP parity.

### PR-113-016 — External-short classification

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** A shared-short edge is external precisely when its short prime q differs from both s1 and s2.  
**Arithmetic proof / verification:** Partition the finite short-prime owner choices by equality with either long prime.  
**5UP-MUR relationship:** Track C owner cosets.

### PR-113-017 — External modular inversion

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For an external short prime q, q | (E−n s1s2) iff n≡E(s1s2)^(-1) (mod q).  
**Arithmetic proof / verification:** q is prime and coprime to s1s2, so modular multiplication is invertible.  
**5UP-MUR relationship:** V71 C5 coprime inversion.

### PR-113-018 — Unique external multiplier

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Each fixed (s1,s2,q) external triple has at most one integer n with 0<n<z satisfying its CRT root.  
**Arithmetic proof / verification:** The modulus q is strictly greater than z; two such n would differ by at least q.  
**5UP-MUR relationship:** CRT physical-phase uniqueness.

### PR-113-019 — External short-prime reconstruction

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** The short cofactor is r=(E−n s1s2)/q, constrained by q<r≤H and r odd.  
**Arithmetic proof / verification:** Integer divisibility, short-owner definition, and physical parity give the exact interval.  
**5UP-MUR relationship:** V71 C7 cofactor cells.

### PR-113-020 — Exceptional prime-support guard

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Whenever q=s_i or E is divisible by either long owner s_i, the associated r is prime in the retained owner set.  
**Arithmetic proof / verification:** Inherited Batch 108/112 actual exceptional owner predicate.  
**5UP-MUR relationship:** V71 C5 same-prime resonance.

### PR-113-021 — Shared-prime divisibility

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** A shared-short edge with q∈{s1,s2} satisfies q|E.  
**Arithmetic proof / verification:** q divides both E−b and b=n s1s2, hence q divides their sum E.  
**5UP-MUR relationship:** Target-divisor resonance.

### PR-113-022 — Collision partition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** At u≥u†, CS=CS_external+CS_resonant.  
**Arithmetic proof / verification:** External q and shared q classes are disjoint and exhaustive.  
**5UP-MUR relationship:** Track BC edge ledger.

### PR-113-023 — External credit nonnegativity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** CS_external≥0 and CS_resonant≥0 for all admissible inputs.  
**Arithmetic proof / verification:** Both are finite cardinalities of explicitly defined owner sets.  
**5UP-MUR relationship:** Capacity certificates.

### PR-113-024 — Resonance budget

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** CS_resonant≤|T_E|(|Q|−1)floor((z−1)/2).  
**Arithmetic proof / verification:** For each target-dividing q, choose the other long prime and an odd multiplier n<z; r is then determined.  
**5UP-MUR relationship:** Target-only resonance ceiling.

### PR-113-025 — Resonance-free exact credit

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** When T_E is empty, CS_resonant=0 and CS=CS_external.  
**Arithmetic proof / verification:** Every resonant shared-short choice has q|E.  
**5UP-MUR relationship:** Track BC generic isolation.

### PR-113-026 — Exact residual formula

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** D=A1−CS_external−CS_resonant for u≥u†.  
**Arithmetic proof / verification:** Substitute the disjoint collision partition into D=A1−CS.  
**5UP-MUR relationship:** Goldbach anti-shield.

### PR-113-027 — External-only upper envelope

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** D≤A1−CS_external for u≥u†.  
**Arithmetic proof / verification:** Subtract the nonnegative resonant collision count from the exact formula.  
**5UP-MUR relationship:** Track F physical capacity.

### PR-113-028 — Exact external-gap size

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** (A1−CS_external)−D=CS_resonant.  
**Arithmetic proof / verification:** Rearrange the exact residual formula.  
**5UP-MUR relationship:** Signed capacity accounting.

### PR-113-029 — Generic owner root

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For q≠s and s∤E, a long-owner incidence requires r≡E q⁻¹ (mod s).  
**Arithmetic proof / verification:** s divides E−qr and gcd(q,s)=1.  
**5UP-MUR relationship:** V71 C5 root equation.

### PR-113-030 — Odd root lift

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** That generic root admits exactly one odd residue β mod 2s.  
**Arithmetic proof / verification:** s is odd; β=x or x+s according to parity of x.  
**5UP-MUR relationship:** MUR parity lift.

### PR-113-031 — Exact generic upper interval

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** The generic r prefix is q<r≤R=min(H,floor((E−s(H+1))/q)).  
**Arithmetic proof / verification:** The guards r≤H, r>q and (E−qr)/s≥H+1 are equivalent to this interval.  
**5UP-MUR relationship:** V71 C7 physical cofactor intervals.

### PR-113-032 — Generic progression formula

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** When R>q, the number of unsieved generic r in (q,R] equals floor((R−β)/(2s))−floor((q−β)/(2s)); for R≤q it equals zero.  
**Arithmetic proof / verification:** r runs over the arithmetic progression β+2sk; signed floor difference counts its members.  
**5UP-MUR relationship:** V71 C6 exact interval transport.

### PR-113-033 — Prime-self external branch

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For q=s, divisibility of E−qr by s is equivalent to s|E.  
**Arithmetic proof / verification:** q=s divides qr, so divisibility of the complement is divisibility of E.  
**5UP-MUR relationship:** Resonant CRT branch.

### PR-113-034 — Different-owner target-divisor branch

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For q≠s and s|E, divisibility of E−qr by s forces r=s.  
**Arithmetic proof / verification:** s|qr with q,s distinct primes implies s|r; the inherited exceptional prime-support restriction makes r prime.  
**5UP-MUR relationship:** Target-divisor selection.

### PR-113-035 — Small-wheel residues

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For odd p≤u the multiplier r excludes residue 0; for odd p≤w it excludes E q⁻¹ (mod p).  
**Arithmetic proof / verification:** q>z≥u,w is invertible mod each small prime.  
**5UP-MUR relationship:** LPF and CRT screens.

### PR-113-036 — Coincident forbidden residues

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** When p|E and p≤min(u,w), the two forbidden small-wheel residues coincide.  
**Arithmetic proof / verification:** E q⁻¹ is zero mod p precisely when p|E.  
**5UP-MUR relationship:** Primorial alignment.

### PR-113-037 — Wheel class-count product

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** For generic q,s the permitted classes modulo 2s times the odd-prime product P=∏_{3≤p≤max(u,w)}p number κ=∏_{p≤min(u,w),p odd}(p−2+1_{p|E}) ∏_{min(u,w)<p≤max(u,w),p odd}(p−1).  
**Arithmetic proof / verification:** CRT combines one odd root modulo 2s with independent admissible small-prime classes.  
**5UP-MUR relationship:** Track A exact modular signature.

### PR-113-038 — Period count floor identity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** When R>q, the filtered generic count equals ∑_{β in allowed classes} [floor((R−β)/M)−floor((q−β)/M)], M=2sP; for R≤q it equals zero.  
**Arithmetic proof / verification:** Each allowed CRT class is one progression modulo M.  
**5UP-MUR relationship:** Track BC signed physical floor.

### PR-113-039 — Phase-remainder bound

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Writing ℓ=R−q, the exact generic count equals κ floor(ℓ/M)+δ with integer 0≤δ≤κ.  
**Arithmetic proof / verification:** Each permitted class contributes floor(ℓ/M) or its successor over any length-ℓ interval.  
**5UP-MUR relationship:** Track F dispersion target.

### PR-113-040 — Short-prefix regime

**Classification:** UNIVERSAL—TO INFINITY  
**Statement / domain:** Whenever ℓ<M, the exact generic count is the phase remainder δ alone.  
**Arithmetic proof / verification:** Then floor(ℓ/M)=0 in the period count identity.  
**5UP-MUR relationship:** Flicker and phase localization.

### PR-113-041 — Universal compensated certificate

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement / domain:** For all admissible even E and u≥u†, L2>K+A1−CS_external implies G(E)>0.  
**Arithmetic proof / verification:** C_z≤K+D≤K+A1−CS_external and G=L2−C_z.  
**5UP-MUR relationship:** Tracks BC/F Goldbach witness.

### PR-113-042 — Exact residual certificate

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement / domain:** For all admissible even E and u≥u†, L2>K+A1−CS_external−CS_resonant implies G(E)>0.  
**Arithmetic proof / verification:** Use the exact physical owner count D and the compensated carrier inequality.  
**5UP-MUR relationship:** Track F positive capacity.

### PR-113-043 — Seven target census

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** Seven selected large even targets have eight independently checked cutoff records, including u=19 and u=29 at E=56000002.  
**Arithmetic proof / verification:** Batch_113_Certified_Target_Census.csv and the exact predecessor target list.  
**5UP-MUR relationship:** Bounded regression.

### PR-113-044 — Physical oracle reconciliation

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** 21 independently computed direct-fiber records match the CRT A1 and factorized double-long CS populations.  
**Arithmetic proof / verification:** Batch_113_Independent_Physical_Fiber_Oracle.csv compares distinct enumeration algorithms.  
**5UP-MUR relationship:** Owner-fiber audit.

### PR-113-045 — Period wheel verification

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** 300 sampled generic CRT phases have identical period-floor, progression and class-product counts.  
**Arithmetic proof / verification:** Batch_113_Independent_Period_CRT.csv, all class-count and interval-count columns reconciled.  
**5UP-MUR relationship:** CRT phase audit.

### PR-113-046 — Short-prefix observation

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** All 300 sampled generic phases lie in intervals shorter than their exact small-wheel period.  
**Arithmetic proof / verification:** Each row has physical_length<period and a directly checked integer remainder.  
**5UP-MUR relationship:** Physical flicker research.

### PR-113-047 — 56M external certificate

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** At E=56000002,u=29,w=0, the external-only signed margin equals +379.  
**Arithmetic proof / verification:** 150480−1647−(180849−32395)=379, independently reconciled with the full physical owner oracle.  
**5UP-MUR relationship:** High-range capacity fixture.

### PR-113-048 — 56M resonance reconciliation

**Classification:** FINITE CERTIFICATE  
**Statement / domain:** The same target has CS_resonant=335, physical D=148119 and exact margin +714.  
**Arithmetic proof / verification:** 180849−32395−335=148119; 150480−1647−148119=714.  
**5UP-MUR relationship:** Resonance-specific positive credit.

### PR-113-049 — Source custody

**Classification:** SOURCE CUSTODY  
**Statement / domain:** Batch 112 reference files, direct/CRT scripts, phase oracles and versioned output hashes are retained in the Batch 113 reproducibility archive.  
**Arithmetic proof / verification:** Archive generation records member SHA-256 values and compares them against the ZIP payload.  
**5UP-MUR relationship:** ProjectReview integrity.

### PR-113-050 — V71 development bridge

**Classification:** LEAN HANDOFF  
**Statement / domain:** V71 C7 is the accepted physical-species/interval baseline; C8 is a separately prepared staged extension. The new external-root and floor theorems are source-independent host formalization targets.  
**Arithmetic proof / verification:** October 16 LedgerLog C7 host acceptance and C8 source handoff are explicitly referenced and versioned.  
**5UP-MUR relationship:** Track A/C/BC/F Lean integration.

