# Batch 107 — Universal Arithmetic Theorem Register

**Domain:** every even E≥6, z=ceil_cuberoot(E), H=floor_sqrt(E−3), Q={prime q:z<q≤H}, 0≤u,w≤z. Extra hypotheses appear within each entry. **Certainty:** universal arithmetic theorems are valid over the infinite quantified domain; conditional results supply exact implications.

## PR-107-002 — Cube-root and square-root windows

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For every even E≥6, z=ceil_cuberoot(E), H=floor_sqrt(E−3), and Q contains exactly primes q with z<q≤H.

**Proof:** Integer power inequalities and prime-set comprehension.

**5UP-MUR relationship:** Track A cube collapse

## PR-107-003 — Unique oriented double-tail endpoint

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** Every complete-sieve two-distinct-tail endpoint has the unique form qr with z<q<r≤H.

**Proof:** Three factors greater than z have product greater than E; unique prime factorization.

**5UP-MUR relationship:** Track C LPF semiprime owners

## PR-107-004 — External long-owner decomposition

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** The large-cofactor (2,1) owner is represented by E=qr+st with q<r,s∈Q, H<t<z².

**Proof:** Orientation of the double-tail endpoint plus proper single-tail cofactor.

**5UP-MUR relationship:** MUR mirror and Track C

## PR-107-005 — Tail window lies below square of cube threshold

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For every E≥6, H<z² and floor_sqrt(H)<z.

**Proof:** H²≤E−3<z³≤z⁴ for z≥2.

**5UP-MUR relationship:** 5UP N² collapse

## PR-107-006 — Exact multiplier prime cutoff

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For every integer r with z<r≤H, r prime iff gcd(r,P_floor_sqrt(H))=1.

**Proof:** Each composite r has a prime divisor at most floor_sqrt(r)≤floor_sqrt(H); prime r>z exceeds the cutoff.

**5UP-MUR relationship:** Track A/C direct prime support

## PR-107-007 — Exact long-cofactor prime cutoff

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For long cofactor H<t<z², t prime iff gcd(t,P_z)=1.

**Proof:** Every composite t<z² has a prime factor less than z; prime t>H≥z is coprime to P_z.

**5UP-MUR relationship:** Track C long-cofactor ownership

## PR-107-008 — Asymmetric two-cutoff owner function

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** D107(E;u,w) counts q,s∈Q, integer q<r≤H with s|(E−qr), t=(E−qr)/s>H, gcd(r,P_u)=gcd(t,P_w)=1 for 0≤u,w≤z.

**Proof:** Finite constrained triple set; multiplication by s is invertible modulo primes≤w.

**5UP-MUR relationship:** CRT and modular procession

## PR-107-009 — Finite capacity construction

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** D107(E;u,w) is a nonnegative integer defined by a finite triple set for every admissible E,u,w.

**Proof:** Bounds on q,s,r by H and on t by E.

**5UP-MUR relationship:** Lean Finset owner ledger

## PR-107-010 — Raw integer-root base

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** D107(E;0,0) counts the positive eligible CRT integer-root positions with multiplicity in q,s.

**Proof:** P_0=1, so both gcd conditions hold.

**5UP-MUR relationship:** Batch 105 starting envelope

## PR-107-011 — Multiplier-axis monotonicity

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For 0≤u≤u′≤z, D107(E;u′,w)≤D107(E;u,w).

**Proof:** Additional prime factors in P_u′ enforce nested conditions.

**5UP-MUR relationship:** Track BC capacity refinement

## PR-107-012 — Cofactor-axis monotonicity

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For 0≤w≤w′≤z, D107(E;u,w′)≤D107(E;u,w).

**Proof:** Divisibility exclusions on t form nested primorial sieves.

**5UP-MUR relationship:** Track C long-owner sieve

## PR-107-013 — Two-axis product partial order

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For u≤u′ and w≤w′, D107(E;u′,w′)≤D107(E;u,w).

**Proof:** Apply the two coordinatewise monotonicity inclusions.

**5UP-MUR relationship:** CRT adaptive wheel

## PR-107-014 — Batch 105 diagonal recovery

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For 0≤w≤z, D107(E;w,w)=Ulong105(E,w) with the inherited integer-multiplier wheel definition.

**Proof:** The small-prime exclusions on r and t match the two-sided Batch 105 congruence filter.

**5UP-MUR relationship:** Exact B105→B107 compatibility

## PR-107-015 — Batch 106 prime-supported recovery

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For every 0≤w≤z, D107(E;floor_sqrt(H),w)=V106(E,w).

**Proof:** The multiplier sieve selects exactly prime r in the physical prefix.

**5UP-MUR relationship:** Exact B106→B107 compatibility

## PR-107-016 — Full cofactor recovery

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** D107(E;floor_sqrt(H),z)=N21large(E).

**Proof:** Both r and t are prime under their factor-bound cutoff tests.

**5UP-MUR relationship:** Track C exact owner count

## PR-107-017 — Upper owner capacity

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For all admissible cutoffs, N21large(E)≤D107(E;u,w).

**Proof:** Every full prime-supported owner survives both partial sieves.

**5UP-MUR relationship:** Track BC capacity

## PR-107-018 — Exact weighted fourth-order owner identity

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** C_z(E)=N21square(E)+N21large(E)+3N22(E).

**Proof:** Binomial compensation choose(h,3)−choose(h,4) equals 1 for h=3 and 3 for h=4.

**5UP-MUR relationship:** V69 corrected CRT closure

## PR-107-019 — Asymmetric weighted envelope

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** B107(E;u,w)=D107(E;u,w)+N21square(E)+3N22(E) obeys C_z(E)≤B107(E;u,w).

**Proof:** Substitute the upper owner capacity into the exact compensated fourth-order identity.

**5UP-MUR relationship:** Track BC sufficient envelope

## PR-107-020 — Terminal exact compensated recovery

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** At (u,w)=(floor_sqrt(H),z), B107(E;u,w)=C_z(E).

**Proof:** Use the exact long-owner recovery in the weighted formula.

**5UP-MUR relationship:** Track BC exact boundary

## PR-107-021 — Universal Goldbach carrier certificate

**Certainty:** UNIVERSAL CONDITIONAL—TO INFINITY

**Theorem:** For every even E≥6 and admissible u,w: L2(E)>B107(E;u,w) implies G(E)>0.

**Proof:** G=L2−C_z and C_z≤B107.

**5UP-MUR relationship:** Track F positive witness

## PR-107-022 — Exact excess fiber

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** D107(E;u,w)−N21large(E) counts admitted triples having composite r or composite t, with triple multiplicity.

**Proof:** Partition partial-survivor triples by their full-prime status.

**5UP-MUR relationship:** Anti-shield excess capacity

## PR-107-023 — Multiplier-axis removable mass

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** D107(E;u,w)−D107(E;u′,w) counts admitted triples whose r has a prime divisor in (u,u′], for u≤u′.

**Proof:** Difference of nested finite sets.

**5UP-MUR relationship:** 5UP composite multiplier removal

## PR-107-024 — Cofactor-axis removable mass

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** D107(E;u,w)−D107(E;u,w′) counts admitted triples whose t has a prime divisor in (w,w′], for w≤w′.

**Proof:** Difference of nested finite sets.

**5UP-MUR relationship:** 5UP complementary progression

## PR-107-025 — Inclusion–exclusion of axis removal

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** The joint excess reduction equals the union cardinality of positions struck by the two new sieve layers, with overlap subtracted exactly.

**Proof:** Finite two-set inclusion–exclusion.

**5UP-MUR relationship:** Track BC overlap compensation

## PR-107-026 — External CRT root

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For q≠s, s|(E−qr) iff r≡E q^(-1) mod s.

**Proof:** The inverse of q exists mod the distinct prime s.

**5UP-MUR relationship:** Track B CRT phase geometry

## PR-107-027 — Shared-owner resonance

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For q=s, s|(E−qr) holds iff s|E, throughout the integer r progression.

**Proof:** Reduction of qr modulo q.

**5UP-MUR relationship:** Track C resonance channel

## PR-107-028 — Target-divisor external phase

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For q≠s with s|E, the CRT root is r≡0 mod s.

**Proof:** The modular inverse root of E≡0 is zero.

**5UP-MUR relationship:** Track B/C divisor resonance

## PR-107-029 — Paired small-prime forbidden residues

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** If p≤min(u,w), allowable r excludes 0 and E q^(-1) modulo p; the two forbidden residues coincide iff p|E.

**Proof:** Invert q modulo p since q>z≥p.

**5UP-MUR relationship:** MUR mirrored modular signatures

## PR-107-030 — One-sided small-prime sieve factor

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For min(u,w)<p≤max(u,w), exactly one residue r modulo p is excluded.

**Proof:** Either r itself or E−qr is required coprime modulo p.

**5UP-MUR relationship:** Asymmetric wheel capacity

## PR-107-031 — Two-sided small-prime sieve factor

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For p≤min(u,w), exactly p−2+1_{p|E} residues r modulo p survive.

**Proof:** Count the two forbidden residues and their merging for p|E.

**5UP-MUR relationship:** CRT paired residue density

## PR-107-032 — Exact local factor product

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** Writing m=max(u,w), K=∏_{p≤min(u,w)}(p−2+1_{p|E})·∏_{min<p≤m}(p−1), the number of wheel residues modulo P_m is exactly K.

**Proof:** CRT multiplicativity over distinct prime moduli.

**5UP-MUR relationship:** Primorial processions

## PR-107-033 — External-owner full-period class count

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For q≠s, the number of admissible r classes modulo sP_m equals K.

**Proof:** A single congruence class modulo s combines with K wheel classes modulo P_m.

**5UP-MUR relationship:** Track B external-root capacity

## PR-107-034 — Shared-owner full-period class count

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For q=s|E, the number of r classes modulo sP_m equals sK; for q=s∤E it equals 0.

**Proof:** The shared-owner divisibility condition is constant in r, leaving s free residues modulo s.

**5UP-MUR relationship:** Resonant capacity correction

## PR-107-035 — Exact physical-prefix floor sum

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For eligible interval I=[L,R] and period M=sP_m, the root count equals Σ_{a∈A}(floor((R−a)/M)−floor((L−1−a)/M)).

**Proof:** Each allowed residue repeats every M positions; signed integer floors count interval hits exactly.

**5UP-MUR relationship:** Physical MUR placement

## PR-107-036 — Uniform prefix upper bound

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** Writing n=R−L+1=qM+v with 0≤v<M and W=|A|, count(I)≤qW+min(W,v).

**Proof:** Each complete period holds W positions and the remaining v positions admit at most min(W,v).

**5UP-MUR relationship:** CRT upper envelope

## PR-107-037 — Uniform prefix lower bound

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For the same interval, count(I)≥qW+max(0,v−(M−W)).

**Proof:** Among v remainder positions at most M−W belong to the complement of A.

**5UP-MUR relationship:** CRT physical complement capacity

## PR-107-038 — Signed prefix discrepancy bound

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** The exact integer-root prefix discrepancy count(I)−W·n/M is bounded between the signed deviations from the preceding upper and lower formulas.

**Proof:** Subtract Wn/M from both certified period-count inequalities.

**5UP-MUR relationship:** Track BC arithmetic discrepancy

## PR-107-039 — Strict-margin arithmetic certificate

**Certainty:** UNIVERSAL—TO INFINITY

**Theorem:** For any admissible u,w, margin M107=L2−B107 is an integer and M107>0 yields a physical Goldbach witness.

**Proof:** All counted families are integer cardinalities; apply the universal carrier implication.

**5UP-MUR relationship:** Track F witness-radius bridge

