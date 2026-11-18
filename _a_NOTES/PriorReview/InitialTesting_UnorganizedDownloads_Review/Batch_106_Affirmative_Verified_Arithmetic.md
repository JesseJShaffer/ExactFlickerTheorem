# Batch 106 — Prime-Supported CRT Phase Discrepancy and Zero-Wheel Capacity

**Project:** 5UP-MUR-Space · Goldbach strong/binary · V69 / Tracks A, B, C, BC, F.  
**Archive sequence:** 106, continuing the affirmative arithmetic records of Batches 101–105.  
**Source policy:** Originals read-only; this batch has new versioned artifacts.  
**Report date:** 2026-10-16.  

## Executive arithmetic result

The prime-supported long-cofactor owner capacity removes the composite-integer r rays retained in the Batch 105 wheel. For every even E≥6 and 0≤w≤z(E),

\[\boxed{N_{2,1}^{\mathrm{large}}(E)\le V_{106}(E,w)\le U_{\mathrm{long}}(E,w),\quad V_{106}(E,z)=N_{2,1}^{\mathrm{large}}(E).}\]

Together with the exact fourth-order correction,

\[\boxed{B_{106}(E,w)=V_{106}(E,w)+N_{2,1}^{\mathrm{square}}(E)+3N_{2,2}(E),\quad C_z(E)\le B_{106}(E,w).}\]

The universally quantified positive-carrier implication is

\[\boxed{L_2(E)>B_{106}(E,w)\Longrightarrow G(E)>0.}\]

The bounded audit proves positive zero-wheel margins for **504 of 504 specified even targets**, from E=6 through 1000 consecutively and six larger fixtures through E=10,000,000. The independent CRT implementation and physical half-carrier SPF oracle agree on 2,782 cutoff rows; the physical oracle visited 4,587,808 candidate positions.

## Exact definitions and universal derivation

Take even E≥6, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={q prime:z<q≤H}, and P_w=product of primes p≤w. The Batch 105 long owner corresponds to a uniquely oriented double-tail endpoint a=qr with q<r in Q and complementary endpoint b=E−qr=st, with s in Q, t>H and t<z². Define

\[V_{106}(E,w)=\sum_{q<r\in Q}\sum_{s\in Q}\mathbf1_{s\mid E-qr}\mathbf1_{(E-qr)/s>H}\mathbf1_{\gcd(E-qr,P_w)=1}.\]

In this expression q<r∈Q denotes two primes; all quotient conditions are restricted to exact positive divisibility. The CRT wheel requires coprimality only on the complementary endpoint because r is selected from the prime-support set Q. Each full long-owner representation appears once, by unique factorization. Enlarging w preserves nested wheel subsets, and for w=z every t satisfies z<t<z² or, more generally, H<t<z² with H≥z whenever Q contains owner triples; primality is characterized by coprimality with every p≤z.

The precise improvement over Batch 105 is the nonnegative integer count of composite-r positions retained in its integer wheel,

\[U_{\mathrm{long}}(E,w)-V_{106}(E,w)=\#\{(q,r,s)\text{ accepted by Batch 105}:r\text{ composite}\}.\]

By the inherited complete-sieve occupancy identity G=L2−C_z and C_z=N21square+N21large+3N22, every strict margin L2−B106 is a constructive arithmetic certificate for a prime pair in the physical MUR half-carrier.

## Exact prime-phase discrepancy and wheel-density identity

For each nonresonant q≠s with s outside the prime divisors of E, write M=sP_w. The CRT root r≡E q^(−1) (mod s), together with the paired small wheel, picks an allowed subset A of W=W_w(E) reduced classes modulo M. For the physical interval I=(q,min(H,floor((E−s(H+1))/q))], define pi_Q(I;M,a) as the number of primes r∈Q∩I in class a and Pi_M(I) as the total coprime-to-M prime support in I. Then

\[N_{q,s}(I)=\sum_{a\in A}\pi_Q(I;M,a)=\frac{W}{\varphi(M)}\Pi_M(I)+\Delta_{q,s}(I),\]

\[\Delta_{q,s}(I)=\sum_{a\in A}\left(\pi_Q(I;M,a)-\frac{\Pi_M(I)}{\varphi(M)}\right).\]

Summation over all reduced classes gives the **exact zero-sum identity** \(\sum_{a\in(\mathbb Z/M\mathbb Z)^\times}\delta_a(I)=0\). The scaled integer discrepancy is D=phi(M)N−W Pi_M. The elementary universal bounds are \(-W\Pi_M/\varphi(M)\le\Delta\le(1-W/\varphi(M))\Pi_M\).

For s=q dividing E, owner roots lie on the wheel modulo P_w. For q≠s with s dividing E, the prime root equals r=s; this yields an exact single-position exceptional term. The three categories partition the full V106 owner count.

The class-density factor is

\[\frac{W_w(E)}{\varphi(sP_w)}=\frac1{s-1}\prod_{p\le w,\ p\text{ prime}}\frac{p-2+\mathbf1_{p\mid E}}{p-1},\quad (q\ne s,\ s\nmid E).\]

Adding a new wheel prime p multiplies this ratio by \((p-2+\mathbf1_{p\mid E})/(p-1)\). For p dividing E it equals one; for odd p outside the divisors of E it equals \(1-1/(p-1)\). At w=3, the nonresonant ratio is \((2\text{ if }3\mid E\text{ else }1)/(2(s-1))\). These equations hold for every E in their stated domains.

## Bounded arithmetic certificates and direct cross-audit

The certified population comprises 498 consecutive even E in [6,1000] and six extensions E=10000,100000,1000000,2000000,5000000,10000000. The independent methods are (i) factoring E−qr after selecting prime q,r, (ii) solving q,s CRT phases then sieving r for primality, and (iii) physical half-carrier LPF/inclusion–exclusion for L2, C_z, and G. All 2,782 partial-wheel rows agree, including every complete-wheel recovery V106(E,z)=N21large(E).

| E | L2 | V106(E,0) | N21square | N22 | B106(E,0) | Margin L2−B106 | Physical G |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 154 | 9 | 0 | 0 | 1 | 3 | +6 | 6 |
| 182 | 8 | 1 | 0 | 1 | 4 | +4 | 5 |
| 396 | 24 | 1 | 0 | 1 | 4 | +20 | 20 |
| 432 | 20 | 0 | 1 | 0 | 1 | +19 | 19 |
| 442 | 16 | 1 | 0 | 1 | 4 | +12 | 12 |
| 10,000 | 139 | 33 | 0 | 0 | 33 | +106 | 127 |
| 100,000 | 913 | 322 | 0 | 6 | 340 | +573 | 808 |
| 1,000,000 | 6,328 | 3,403 | 0 | 44 | 3,535 | +2,793 | 5,398 |
| 2,000,000 | 11,248 | 6,384 | 4 | 50 | 6,538 | +4,710 | 9,716 |
| 5,000,000 | 24,457 | 14,691 | 11 | 95 | 14,987 | +9,470 | 21,286 |
| 10,000,000 | 44,643 | 27,750 | 0 | 189 | 28,317 | +16,326 | 38,804 |

On the **501 inherited Batch 105 targets**, the w=0 capacity certificate improves from **475** certified margins to **501**, adding **26** first-cutoff certifications. The direct prime-support restriction removes **22,580** admitted composite-r positions from the inherited zero-wheel envelope summed over those targets. The additional three targets through 10 million also satisfy strict positive margins at w=0.

### CRT phase arithmetic audit

Eight representative target values contribute **14,577** q,s phase entries and **97** explicit reduced-class zero-sum tests.

| E | Admissible q,s phases | Class-averaged prime mass | Signed discrepancy | Exceptional divisor mass | Exact prime-supported V106(E,3) |
|---:|---:|---:|---:|---:|---:|
| 396 | 2 | 1.000000 | +0.000000 | 0 | 1 |
| 442 | 2 | 0.000000 | +0.000000 | 1 | 1 |
| 10,000 | 152 | 15.962126 | +0.037874 | 0 | 16 |
| 100,000 | 1,414 | 167.488562 | +0.511438 | 0 | 168 |
| 1,000,000 | 13,003 | 1,701.093007 | +9.906993 | 0 | 1,711 |

These decimal displays are rounded presentations of exact rational class-count identities. Source rows retain the integral scaled discrepancy and the CRT phases.

### Additional target regime

The next optional stress extension targets 20–80 million through a segmented or target-local prime-factorization implementation with the project budget of 570 seconds and 8 GiB per run. The certified range in this report comprises the 504 completed target records and their independent audit matches. A preliminary unsegmented sieve trial reached its 180-second execution allocation during initialization and is recorded in the run audit.

## 50 source-supported findings

Each record gives an arithmetic statement, derivation, and project relationship. UNIVERSAL means every integer under its quantified hypotheses; FINITE CERTIFICATE gives the explicit completed sample; DEFINED METHOD identifies a future Lean or analytic proof dependency.

### PR-106-001 · SOURCE CUSTODY · Inherited certified baseline

**Statement.** The batch imports the Batch 105 long-cofactor owner wheel, the compensated C_z identity, and the Batch 101–105 MUR physical carrier.

**Domain.** Source and development scope stated in the result.

**Derivation.** Source files were read from versioned local copies and audited by SHA-256 in the new registry.

**Method / project relationship.** Continuity of CRT, Track C owners, Track BC capacity and Track F surplus.

**Evidence.** `Batch_105_Affirmative_Verified_Arithmetic.md; Batch_105_Universal_Theorem_Register.md`.

### PR-106-002 · UNIVERSAL—TO INFINITY · Cube-root and square-root thresholds

**Statement.** For every even E≥6, z=ceil(E^(1/3)) and H=floor(sqrt(E−3)) bound every admissible tail prime z<q≤H.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Integer cube and square inequalities bound the tail window.

**Method / project relationship.** 5UP N^3 collapse and the physical prime-shell geometry.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-003 · UNIVERSAL—TO INFINITY · Unique double-tail prime anchor

**Statement.** Every complete-sieve endpoint with two distinct tail hits has one factorization a=qr, z<q<r≤H.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Small-sieve roughness and E≤z³ enforce a unit multiplier and unique prime factorization.

**Method / project relationship.** Track C semiprime LPF owner classification.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-004 · UNIVERSAL—TO INFINITY · Long-cofactor constraint

**Statement.** For a double-tail qr and long-owner s, t=(E−qr)/s>H implies 1<t<z².

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Since s>z, t<E/s<z².

**Method / project relationship.** Track A cube-root cofactor collapse.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-005 · UNIVERSAL—TO INFINITY · Prime-supported owner set

**Statement.** The prime-supported long-owner set consists of triples (q,r,s) of tail primes with q<r, s dividing E−qr, and (E−qr)/s>H.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Factorization of each physical double-tail endpoint orients the owner uniquely.

**Method / project relationship.** Track C exact owner support, MUR mirror orientation.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-006 · UNIVERSAL—TO INFINITY · Small wheel reduction

**Statement.** For s>z≥w, gcd((E−qr)/s,P_w)=1 is equivalent to gcd(E−qr,P_w)=1.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** s is coprime to every prime p≤w; division by a unit preserves p-divisibility.

**Method / project relationship.** Primorial MUR wheel and inverse procession cofactor.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-007 · UNIVERSAL—TO INFINITY · Prime-supported owner capacity definition

**Statement.** V_106(E,w) is the cardinality of the prime-supported triples satisfying the long-cofactor and small-wheel conditions, for every w in [0,z].

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The defining finite set consists of prime labels and modular divisibility conditions.

**Method / project relationship.** Track BC explicit upper-capacity object.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-008 · UNIVERSAL—TO INFINITY · Prime-supported domination

**Statement.** For every E and 0≤w≤z, V_106(E,w)≤U_long(E,w).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The Batch 105 integer r-wheel includes every prime-supported r; the new count restricts r to Q.

**Method / project relationship.** Capacity strengthening from batch 105 to 106.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-009 · UNIVERSAL—TO INFINITY · Monotonic wheel refinement

**Statement.** If 0≤w≤v≤z, V_106(E,v)≤V_106(E,w).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The prime set through w is contained in the prime set through v; each added congruence selects a subset.

**Method / project relationship.** Adaptive cutoff and primorial filtration.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-010 · UNIVERSAL—TO INFINITY · Full-wheel exact recovery

**Statement.** V_106(E,z)=N21large(E) for every even E≥6.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The long cofactor satisfies H<t<z² and is prime exactly when its gcd with P_z is one; each complete owner is unique.

**Method / project relationship.** Track C long-cofactor owner equality.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-011 · UNIVERSAL—TO INFINITY · Weighted owner correction

**Statement.** C_z(E)=N21square(E)+N21large(E)+3*N22(E).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The finite binomial h=3,4 occupancy weights are 1 and 3 for semiprime-owner type (2,1) and (2,2).

**Method / project relationship.** Fourth-order compensated BC capacity.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-012 · UNIVERSAL—TO INFINITY · Prime-supported capacity envelope

**Statement.** B_106(E,w)=V_106(E,w)+N21square(E)+3*N22(E) satisfies C_z(E)≤B_106(E,w).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Substitute V_106(E,z)=N21large and apply wheel monotonicity.

**Method / project relationship.** Track BC upper envelope.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-013 · UNIVERSAL CONDITIONAL—TO INFINITY · Goldbach certificate from B106

**Statement.** For every even E≥6 and 0≤w≤z, L2(E)>B106(E,w) implies a Goldbach prime pair on the specified physical half-carrier.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** G=L2−C_z≥L2−B106, hence G>0.

**Method / project relationship.** Track F final positive-witness implication.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-014 · UNIVERSAL—TO INFINITY · Exact prime-support improvement mass

**Statement.** U_long(E,w)−V106(E,w) equals the number of Batch 105 wheel positions with composite integer r.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Partition all admitted integer r into prime and composite fibers; prime fibers coincide with V106.

**Method / project relationship.** 5UP composite ray removal and ownership.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-015 · UNIVERSAL—TO INFINITY · Zero-wheel anchor capacity

**Statement.** V106(E,0) counts long-owner positions over prime q,r,s with no small-prime exclusions on t.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The empty wheel has P0=1, and gcd(n,1)=1.

**Method / project relationship.** Constructive zero-cutoff certificate and Track C prime support.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-016 · UNIVERSAL—TO INFINITY · Exact physical owner interval

**Statement.** Each (q,s) long-owner root lies among integers q<r≤min(H,floor((E−s(H+1))/q)).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Rearrange t=(E−qr)/s≥H+1 in positive integers.

**Method / project relationship.** 5UP physical-prefix placement geometry.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-017 · UNIVERSAL—TO INFINITY · External CRT prime root

**Statement.** For q≠s, the owner root condition is r≡E*q^(-1) mod s.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Invert q modulo the distinct prime s.

**Method / project relationship.** Track B CRT root-phase transfer.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-018 · UNIVERSAL—TO INFINITY · Shared owner resonance

**Statement.** For q=s, the condition s divides E−qr is equivalent to q divides E.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Reduce the complementary endpoint modulo q.

**Method / project relationship.** Track C resonant same-prime owner class.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-019 · UNIVERSAL—TO INFINITY · Target-prime external resonance

**Statement.** For q≠s and s dividing E, the owner congruence forces the prime r=s.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The root residue modulo s is zero, and r prime.

**Method / project relationship.** Arithmetic exceptional phase channel.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-020 · UNIVERSAL—TO INFINITY · External resonance contributes a single prime phase

**Statement.** For fixed q≠s with s dividing E, the owner interval contains at most the one prime-supported phase r=s.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Prime r=s is the unique prime multiple of s.

**Method / project relationship.** Exact E-divisor correction.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-021 · UNIVERSAL—TO INFINITY · Small-prime two-residue sieve

**Statement.** For prime p≤w, admissible r residues exclude 0 and E*q^(-1) mod p, merging precisely when p divides E.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Invert q modulo p and check r and the complementary E−qr endpoint.

**Method / project relationship.** Goldbach paired residue geometry.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-022 · UNIVERSAL—TO INFINITY · Exact primorial wheel product

**Statement.** W_w(E)=product over p≤w prime of (p−2+1_{p divides E}) counts admissible r residues modulo P_w.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Local residue cardinality multiplies under the Chinese remainder theorem.

**Method / project relationship.** 5UP primorial modular signature.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-023 · UNIVERSAL—TO INFINITY · Uniform reduced-wheel density

**Statement.** For s>z≥w, the proportion of reduced classes allowed by the paired wheel modulo sP_w is W_w(E)/phi(sP_w) for s not dividing E.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** CRT gives W_w allowed unit classes and phi(sP_w)=(s−1)*product(p−1).

**Method / project relationship.** Root-phase density parameter for Track BC.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-024 · UNIVERSAL—TO INFINITY · Prime-factor wheel contraction

**Statement.** Adjoining a new small prime p to the wheel multiplies reduced-class density by (p−2+1_{p divides E})/(p−1).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Take the ratio of the corresponding CRT factors.

**Method / project relationship.** Small-wheel uniform density growth and primorial transitions.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-025 · UNIVERSAL—TO INFINITY · Dividing-prime resonance density

**Statement.** For every small prime p dividing E, its wheel contraction factor equals one.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The two forbidden endpoint residues coincide modulo p.

**Method / project relationship.** Shared wave phase and E-divisor resonance.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-026 · UNIVERSAL—TO INFINITY · Distinct-prime density contraction

**Statement.** For each odd p≤w with p outside the prime divisors of E, the density contraction factor equals 1−1/(p−1).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The local wheel has p−2 admissible of p−1 reduced classes.

**Method / project relationship.** Explicit primorial coverage ratio.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-027 · UNIVERSAL—TO INFINITY · Modulo-six nonresonant density

**Statement.** For w=3, q≠s and s outside the prime divisors of E, the class ratio is (2 if 3 divides E else 1)/(2(s−1)).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** p=2 contributes one reduced class; p=3 contributes one or two.

**Method / project relationship.** MUR Mod 6 and Goldbach singular signatures.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-028 · UNIVERSAL—TO INFINITY · Prime progression class count

**Statement.** For modulus M and residue a, pi_Q(I;M,a) counts prime r∈Q∩I with r≡a mod M.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** This defines a finite arithmetic progression count for every physical interval.

**Method / project relationship.** Prime-supported CRT ray occupancy.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-029 · UNIVERSAL—TO INFINITY · Reduced prime support count

**Statement.** Pi_M(I) equals the sum of pi_Q(I;M,a) over all unit residue classes a modulo M.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The reduced residue classes partition prime integers coprime to M.

**Method / project relationship.** Inverse-floor CRT mass accounting.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-030 · UNIVERSAL—TO INFINITY · Exact signed class discrepancy

**Statement.** For unit residue a, define delta_a=pi_Q(I;M,a)−Pi_M(I)/phi(M).

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** This is an exact rational-valued difference of integer counts and their class average.

**Method / project relationship.** 5UP phase offset/flicker decomposition.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-031 · UNIVERSAL—TO INFINITY · Zero-sum CRT discrepancy

**Statement.** The sum of delta_a over all unit residue classes modulo M equals zero.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Summing the class counts gives Pi_M, and phi(M) copies of the average also give Pi_M.

**Method / project relationship.** Exact phase cancellation over the Abelian modular wheel.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-032 · UNIVERSAL—TO INFINITY · Selected residue-phase identity

**Statement.** For any admissible unit class subset A with W entries, N_A(I)=W*Pi_M(I)/phi(M)+sum_{a∈A}delta_a.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Add the class-specific identities over the selected classes.

**Method / project relationship.** Physical prime-prefix capacity decomposition.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-033 · UNIVERSAL—TO INFINITY · Scaled integral discrepancy

**Statement.** Let D_A=phi(M)*N_A−W*Pi_M. Then D_A is an integer and phi(M)*N_A=W*Pi_M+D_A.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Multiply the exact selected phase identity by phi(M).

**Method / project relationship.** Lean/Nat-Z arithmetic representation.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-034 · UNIVERSAL—TO INFINITY · Discrepancy interval bounds

**Statement.** The selected signed discrepancy lies between −W*Pi_M/phi(M) and (1−W/phi(M))*Pi_M.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Apply 0≤N_A≤Pi_M to N_A−W*Pi_M/phi(M).

**Method / project relationship.** Universal elementary root-dispersion envelope.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-035 · UNIVERSAL—TO INFINITY · External nonresonant augmented modulus

**Statement.** For distinct tail primes q,s with s outside the prime divisors of E, the allowed root phases are W_w(E) unit classes modulo M=sP_w.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** CRT combines the root modulo s and each paired wheel residue modulo P_w.

**Method / project relationship.** Track B physical prefix and tail-root phase rank.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-036 · UNIVERSAL—TO INFINITY · Regular external owner discrepancy

**Statement.** For q≠s, s outside the divisors of E, N_{q,s}=W_w*Pi_M/phi(M)+Delta_{q,s} exactly.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Apply the selected residue-phase identity to M=sP_w.

**Method / project relationship.** Analytic Track BC prime AP bridge.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-037 · UNIVERSAL—TO INFINITY · Shared-prime owner discrepancy

**Statement.** When s=q divides E, the owner phase classes reside modulo P_w and the same selected-phase identity applies.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The tail divisibility condition is automatic; the remaining wheel controls r.

**Method / project relationship.** Resonant owner overlap and OMC.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-038 · UNIVERSAL—TO INFINITY · Exceptional external divisor term

**Statement.** When q≠s divides E, the owner phase is selected by r=s together with the physical interval and wheel tests.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** The external target-divisor resonance lemma reduces the progression to one candidate.

**Method / project relationship.** Track C target-prime exceptional ledger.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-039 · UNIVERSAL—TO INFINITY · Three-channel owner phase partition

**Statement.** V106 is the sum of regular external, equal-owner, and external target-divisor resonance phase counts.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Partition pairs (q,s) by equality and divisibility of E.

**Method / project relationship.** BC/F overlap compensation across owner channels.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-040 · UNIVERSAL—TO INFINITY · Geometric and modular method equivalence

**Statement.** Prime-supported cofactor factorization and the q,s CRT progression count enumerate the same finite owner triples.

**Domain.** All admissible even E≥6 and the explicit parameters stated in the result.

**Derivation.** Fixing (q,r) and factoring E−qr or fixing (q,s) and solving modular r describe equivalent triples.

**Method / project relationship.** 5UP geometric ownership equals CRT-phase counting.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv; b106_prime_supported_owner.py`.

### PR-106-041 · FINITE CERTIFICATE · Consecutive E population

**Statement.** Every even E from 6 through 1000 was certified in the 498-target consecutive audit.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Two independent enumerators reconciled all selected wheel counts with the physical half-carrier.

**Method / project relationship.** Bounded computational kernel regression.

**Evidence.** `Batch_106_Direct_Oracle_Census.csv; Batch_106_Audit_Summary.json`.

### PR-106-042 · FINITE CERTIFICATE · Extended E population

**Statement.** Targets 10000, 100000, 1000000, 2000000, 5000000, 10000000 were audited in addition to the consecutive range.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Scalar physical-carrier SPF counts and independent CRT progression counts agreed.

**Method / project relationship.** Arithmetic stress-range extensions.

**Evidence.** `Batch_106_Direct_Oracle_Census.csv`.

### PR-106-043 · FINITE CERTIFICATE · Exact total audited population

**Statement.** The audit certified 504 targets, 2782 cutoff rows, and 4,587,808 physical candidate positions.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Counted target keys, cutoff records, and physical-oracle iteration ranges.

**Method / project relationship.** Cross-track finite positive-margin registry.

**Evidence.** `Batch_106_Audit_Summary.json`.

### PR-106-044 · FINITE CERTIFICATE · Uniform observed zero-wheel success

**Statement.** The prime-supported cutoff w=0 yields L2>B106 for all 504 audited even targets.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Direct signed L2 and exact prime-supported B106 were independently recomputed.

**Method / project relationship.** Numerical evidence for a constructive constant-cutoff target.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv`.

### PR-106-045 · FINITE CERTIFICATE · Inherited zero-wheel gains

**Statement.** Of the 501 predecessor targets, Batch 105 zero-wheel capacity certified 475 and Batch 106 zero-wheel capacity certifies 501; 26 gain a first-cutoff certificate.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Compare the source U_long(E,0) with the new V106(E,0) on identical rows.

**Method / project relationship.** Phase-aware capacity strengthening.

**Evidence.** `Batch_105_CRT_Wheel_Capacity.csv; Batch_106_Prime_Supported_Cutoffs.csv`.

### PR-106-046 · FINITE CERTIFICATE · Total inherited overcount removed

**Statement.** Summed across the 501 inherited target rows, U_long(E,0)−V106(E,0)=22580.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Integer row-by-row differences of the inherited source and new prime-supported oracle.

**Method / project relationship.** 5UP composite integer-ray filtration.

**Evidence.** `Batch_106_Prime_Supported_Cutoffs.csv`.

### PR-106-047 · FINITE CERTIFICATE · Largest independently certified target

**Statement.** At E=10000000, L2=44643, V106(E,0)=27750, N22=189, N21square=0, margin=16326 and G=38804.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Physical SPF oracle plus owner-factorization/CRT agreement at the same E.

**Method / project relationship.** High-range 5UP/MUR signed capacity fixture.

**Evidence.** `Batch_106_Direct_Oracle_Census.csv`.

### PR-106-048 · FINITE CERTIFICATE · Phase discrepancy stress audit

**Statement.** Eight targets contributed 14577 q,s owner-phase rows, and 97 explicit reduced-class zero-sum audits passed.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Independent selected-prime residues exactly reconstructed the q,s owner counts, including E=396 and 442 resonance cases.

**Method / project relationship.** Track B prime phase dispersion baseline.

**Evidence.** `Batch_106_Prime_Phase_Discrepancy.csv; Batch_106_Phase_Audit.json`.

### PR-106-049 · FINITE CERTIFICATE · One-million prime-phase reconstruction

**Statement.** At E=1000000, the regular phase contribution 1701.0930074 plus signed discrepancy 9.9069926 equals V106(E,3)=1711.

**Domain.** Exactly the target/cutoff population stated in the result.

**Derivation.** Sum exact CRT class counts across 13003 applicable q,s phase records.

**Method / project relationship.** Numerical bridge to weighted prime-AP discrepancy.

**Evidence.** `Batch_106_Prime_Phase_Summary.csv`.

### PR-106-050 · DEFINED METHOD / HANDOFF · Constructive closure target

**Statement.** Develop an explicit cutoff w(E) and an explicit threshold E0 for which L2(E)>B106(E,w(E)) for all even E≥E0, with a finite audited complement.

**Domain.** Source and development scope stated in the result.

**Derivation.** Lean handoff isolates prime-AP discrepancy control and lower signed L2 capacity as quantitative proof dependencies.

**Method / project relationship.** Track BC/F universal closure project.

**Evidence.** `Batch_106_Lean_Handoff.md`.

## Constructive next proof targets (Track BC/F)

1. Bound the aggregate **positive prime-phase discrepancy** across nonresonant (q,s) intervals using prime-support distribution with moduli s in the physical tail range.
2. Establish a matching effective lower bound for the signed second-order carrier L2(E), calculated from the exact small-sieved tail incidence sums.
3. Supply a fully specified w(E) and an explicit E0 such that L2(E)>B106(E,w(E)) for every even E≥E0.
4. Combine the theorem with independent integer certificates for 4≤E<E0; E=4 has the representation 2+2.
5. Formalize the prime-supported owner injection, wheel monotonicity, phase discrepancy identity, exceptional resonance split, and B106 positive-margin implication in the versioned Lean kernel.

**Research archive destination:** `5UP-MUR-Space/Working/5UP-Project-Coordination-Folders/ProjectReview/InitialTesting_UnorganizedDownloads_Review/`. Original predecessor files retain their original versions and SHA-256 custody.
