# Batch 106 — Universal Arithmetic Theorem Register

**Project:** 5UP-MUR-Space · V69 / Tracks A, B, C, BC, F.
**Domain:** even E≥6, z=ceil(cuberoot(E)), H=floor(sqrt(E−3)), Q={tail primes z<q≤H}, and 0≤w≤z unless a theorem supplies narrower hypotheses.
**Scope tags:** UNIVERSAL—TO INFINITY, UNIVERSAL CONDITIONAL—TO INFINITY, and explicitly identified finite ranges.

The accompanying 50-finding report contains full definitions, proof details, bounded audits and source lineage.

## PR-106-002 — Cube-root and square-root thresholds

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For every even E≥6, z=ceil(E^(1/3)) and H=floor(sqrt(E−3)) bound every admissible tail prime z<q≤H.

**Proof.** Integer cube and square inequalities bound the tail window.

**5UP-MUR relationship.** 5UP N^3 collapse and the physical prime-shell geometry.

## PR-106-003 — Unique double-tail prime anchor

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** Every complete-sieve endpoint with two distinct tail hits has one factorization a=qr, z<q<r≤H.

**Proof.** Small-sieve roughness and E≤z³ enforce a unit multiplier and unique prime factorization.

**5UP-MUR relationship.** Track C semiprime LPF owner classification.

## PR-106-004 — Long-cofactor constraint

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For a double-tail qr and long-owner s, t=(E−qr)/s>H implies 1<t<z².

**Proof.** Since s>z, t<E/s<z².

**5UP-MUR relationship.** Track A cube-root cofactor collapse.

## PR-106-005 — Prime-supported owner set

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** The prime-supported long-owner set consists of triples (q,r,s) of tail primes with q<r, s dividing E−qr, and (E−qr)/s>H.

**Proof.** Factorization of each physical double-tail endpoint orients the owner uniquely.

**5UP-MUR relationship.** Track C exact owner support, MUR mirror orientation.

## PR-106-006 — Small wheel reduction

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For s>z≥w, gcd((E−qr)/s,P_w)=1 is equivalent to gcd(E−qr,P_w)=1.

**Proof.** s is coprime to every prime p≤w; division by a unit preserves p-divisibility.

**5UP-MUR relationship.** Primorial MUR wheel and inverse procession cofactor.

## PR-106-007 — Prime-supported owner capacity definition

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** V_106(E,w) is the cardinality of the prime-supported triples satisfying the long-cofactor and small-wheel conditions, for every w in [0,z].

**Proof.** The defining finite set consists of prime labels and modular divisibility conditions.

**5UP-MUR relationship.** Track BC explicit upper-capacity object.

## PR-106-008 — Prime-supported domination

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For every E and 0≤w≤z, V_106(E,w)≤U_long(E,w).

**Proof.** The Batch 105 integer r-wheel includes every prime-supported r; the new count restricts r to Q.

**5UP-MUR relationship.** Capacity strengthening from batch 105 to 106.

## PR-106-009 — Monotonic wheel refinement

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** If 0≤w≤v≤z, V_106(E,v)≤V_106(E,w).

**Proof.** The prime set through w is contained in the prime set through v; each added congruence selects a subset.

**5UP-MUR relationship.** Adaptive cutoff and primorial filtration.

## PR-106-010 — Full-wheel exact recovery

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** V_106(E,z)=N21large(E) for every even E≥6.

**Proof.** The long cofactor satisfies H<t<z² and is prime exactly when its gcd with P_z is one; each complete owner is unique.

**5UP-MUR relationship.** Track C long-cofactor owner equality.

## PR-106-011 — Weighted owner correction

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** C_z(E)=N21square(E)+N21large(E)+3*N22(E).

**Proof.** The finite binomial h=3,4 occupancy weights are 1 and 3 for semiprime-owner type (2,1) and (2,2).

**5UP-MUR relationship.** Fourth-order compensated BC capacity.

## PR-106-012 — Prime-supported capacity envelope

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** B_106(E,w)=V_106(E,w)+N21square(E)+3*N22(E) satisfies C_z(E)≤B_106(E,w).

**Proof.** Substitute V_106(E,z)=N21large and apply wheel monotonicity.

**5UP-MUR relationship.** Track BC upper envelope.

## PR-106-013 — Goldbach certificate from B106

**Certainty/horizon:** UNIVERSAL CONDITIONAL—TO INFINITY.

**Theorem.** For every even E≥6 and 0≤w≤z, L2(E)>B106(E,w) implies a Goldbach prime pair on the specified physical half-carrier.

**Proof.** G=L2−C_z≥L2−B106, hence G>0.

**5UP-MUR relationship.** Track F final positive-witness implication.

## PR-106-014 — Exact prime-support improvement mass

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** U_long(E,w)−V106(E,w) equals the number of Batch 105 wheel positions with composite integer r.

**Proof.** Partition all admitted integer r into prime and composite fibers; prime fibers coincide with V106.

**5UP-MUR relationship.** 5UP composite ray removal and ownership.

## PR-106-015 — Zero-wheel anchor capacity

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** V106(E,0) counts long-owner positions over prime q,r,s with no small-prime exclusions on t.

**Proof.** The empty wheel has P0=1, and gcd(n,1)=1.

**5UP-MUR relationship.** Constructive zero-cutoff certificate and Track C prime support.

## PR-106-016 — Exact physical owner interval

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** Each (q,s) long-owner root lies among integers q<r≤min(H,floor((E−s(H+1))/q)).

**Proof.** Rearrange t=(E−qr)/s≥H+1 in positive integers.

**5UP-MUR relationship.** 5UP physical-prefix placement geometry.

## PR-106-017 — External CRT prime root

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For q≠s, the owner root condition is r≡E*q^(-1) mod s.

**Proof.** Invert q modulo the distinct prime s.

**5UP-MUR relationship.** Track B CRT root-phase transfer.

## PR-106-018 — Shared owner resonance

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For q=s, the condition s divides E−qr is equivalent to q divides E.

**Proof.** Reduce the complementary endpoint modulo q.

**5UP-MUR relationship.** Track C resonant same-prime owner class.

## PR-106-019 — Target-prime external resonance

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For q≠s and s dividing E, the owner congruence forces the prime r=s.

**Proof.** The root residue modulo s is zero, and r prime.

**5UP-MUR relationship.** Arithmetic exceptional phase channel.

## PR-106-020 — External resonance contributes a single prime phase

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For fixed q≠s with s dividing E, the owner interval contains at most the one prime-supported phase r=s.

**Proof.** Prime r=s is the unique prime multiple of s.

**5UP-MUR relationship.** Exact E-divisor correction.

## PR-106-021 — Small-prime two-residue sieve

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For prime p≤w, admissible r residues exclude 0 and E*q^(-1) mod p, merging precisely when p divides E.

**Proof.** Invert q modulo p and check r and the complementary E−qr endpoint.

**5UP-MUR relationship.** Goldbach paired residue geometry.

## PR-106-022 — Exact primorial wheel product

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** W_w(E)=product over p≤w prime of (p−2+1_{p divides E}) counts admissible r residues modulo P_w.

**Proof.** Local residue cardinality multiplies under the Chinese remainder theorem.

**5UP-MUR relationship.** 5UP primorial modular signature.

## PR-106-023 — Uniform reduced-wheel density

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For s>z≥w, the proportion of reduced classes allowed by the paired wheel modulo sP_w is W_w(E)/phi(sP_w) for s not dividing E.

**Proof.** CRT gives W_w allowed unit classes and phi(sP_w)=(s−1)*product(p−1).

**5UP-MUR relationship.** Root-phase density parameter for Track BC.

## PR-106-024 — Prime-factor wheel contraction

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** Adjoining a new small prime p to the wheel multiplies reduced-class density by (p−2+1_{p divides E})/(p−1).

**Proof.** Take the ratio of the corresponding CRT factors.

**5UP-MUR relationship.** Small-wheel uniform density growth and primorial transitions.

## PR-106-025 — Dividing-prime resonance density

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For every small prime p dividing E, its wheel contraction factor equals one.

**Proof.** The two forbidden endpoint residues coincide modulo p.

**5UP-MUR relationship.** Shared wave phase and E-divisor resonance.

## PR-106-026 — Distinct-prime density contraction

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For each odd p≤w with p outside the prime divisors of E, the density contraction factor equals 1−1/(p−1).

**Proof.** The local wheel has p−2 admissible of p−1 reduced classes.

**5UP-MUR relationship.** Explicit primorial coverage ratio.

## PR-106-027 — Modulo-six nonresonant density

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For w=3, q≠s and s outside the prime divisors of E, the class ratio is (2 if 3 divides E else 1)/(2(s−1)).

**Proof.** p=2 contributes one reduced class; p=3 contributes one or two.

**5UP-MUR relationship.** MUR Mod 6 and Goldbach singular signatures.

## PR-106-028 — Prime progression class count

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For modulus M and residue a, pi_Q(I;M,a) counts prime r∈Q∩I with r≡a mod M.

**Proof.** This defines a finite arithmetic progression count for every physical interval.

**5UP-MUR relationship.** Prime-supported CRT ray occupancy.

## PR-106-029 — Reduced prime support count

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** Pi_M(I) equals the sum of pi_Q(I;M,a) over all unit residue classes a modulo M.

**Proof.** The reduced residue classes partition prime integers coprime to M.

**5UP-MUR relationship.** Inverse-floor CRT mass accounting.

## PR-106-030 — Exact signed class discrepancy

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For unit residue a, define delta_a=pi_Q(I;M,a)−Pi_M(I)/phi(M).

**Proof.** This is an exact rational-valued difference of integer counts and their class average.

**5UP-MUR relationship.** 5UP phase offset/flicker decomposition.

## PR-106-031 — Zero-sum CRT discrepancy

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** The sum of delta_a over all unit residue classes modulo M equals zero.

**Proof.** Summing the class counts gives Pi_M, and phi(M) copies of the average also give Pi_M.

**5UP-MUR relationship.** Exact phase cancellation over the Abelian modular wheel.

## PR-106-032 — Selected residue-phase identity

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For any admissible unit class subset A with W entries, N_A(I)=W*Pi_M(I)/phi(M)+sum_{a∈A}delta_a.

**Proof.** Add the class-specific identities over the selected classes.

**5UP-MUR relationship.** Physical prime-prefix capacity decomposition.

## PR-106-033 — Scaled integral discrepancy

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** Let D_A=phi(M)*N_A−W*Pi_M. Then D_A is an integer and phi(M)*N_A=W*Pi_M+D_A.

**Proof.** Multiply the exact selected phase identity by phi(M).

**5UP-MUR relationship.** Lean/Nat-Z arithmetic representation.

## PR-106-034 — Discrepancy interval bounds

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** The selected signed discrepancy lies between −W*Pi_M/phi(M) and (1−W/phi(M))*Pi_M.

**Proof.** Apply 0≤N_A≤Pi_M to N_A−W*Pi_M/phi(M).

**5UP-MUR relationship.** Universal elementary root-dispersion envelope.

## PR-106-035 — External nonresonant augmented modulus

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For distinct tail primes q,s with s outside the prime divisors of E, the allowed root phases are W_w(E) unit classes modulo M=sP_w.

**Proof.** CRT combines the root modulo s and each paired wheel residue modulo P_w.

**5UP-MUR relationship.** Track B physical prefix and tail-root phase rank.

## PR-106-036 — Regular external owner discrepancy

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** For q≠s, s outside the divisors of E, N_{q,s}=W_w*Pi_M/phi(M)+Delta_{q,s} exactly.

**Proof.** Apply the selected residue-phase identity to M=sP_w.

**5UP-MUR relationship.** Analytic Track BC prime AP bridge.

## PR-106-037 — Shared-prime owner discrepancy

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** When s=q divides E, the owner phase classes reside modulo P_w and the same selected-phase identity applies.

**Proof.** The tail divisibility condition is automatic; the remaining wheel controls r.

**5UP-MUR relationship.** Resonant owner overlap and OMC.

## PR-106-038 — Exceptional external divisor term

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** When q≠s divides E, the owner phase is selected by r=s together with the physical interval and wheel tests.

**Proof.** The external target-divisor resonance lemma reduces the progression to one candidate.

**5UP-MUR relationship.** Track C target-prime exceptional ledger.

## PR-106-039 — Three-channel owner phase partition

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** V106 is the sum of regular external, equal-owner, and external target-divisor resonance phase counts.

**Proof.** Partition pairs (q,s) by equality and divisibility of E.

**5UP-MUR relationship.** BC/F overlap compensation across owner channels.

## PR-106-040 — Geometric and modular method equivalence

**Certainty/horizon:** UNIVERSAL—TO INFINITY.

**Theorem.** Prime-supported cofactor factorization and the q,s CRT progression count enumerate the same finite owner triples.

**Proof.** Fixing (q,r) and factoring E−qr or fixing (q,s) and solving modular r describe equivalent triples.

**5UP-MUR relationship.** 5UP geometric ownership equals CRT-phase counting.

## Bounded proof certificates

The 504 independently reconciled target records, 2,782 cutoff records and 14,577 CRT phase records are in the accompanying reproducibility ZIP. The 50-finding report contains the exact finite population and positive margins.

## Quantitative theorem interface

A constructive final arithmetic bound may be supplied through explicit w(E), E0 and a lower L2(E) estimate meeting L2(E)>B106(E,w(E)) for each even E≥E0. The universal implication is already established by the prime-supported owner injection and G=L2−Cz.
