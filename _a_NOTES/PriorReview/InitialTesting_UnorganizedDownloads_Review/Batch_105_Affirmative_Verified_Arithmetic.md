# Batch 105 — Uniform External-Root Dispersion and Long-Cofactor Owner Bounds

**Project:** 5UP-MUR-Space · strong binary Goldbach · V69 / Tracks C, BC, F  
**Research date:** 2026-10-16  
**Status:** Arithmetic derivations and finite independent audits completed; universal closure criterion specified as a constructive inequality target.  
**Source custody:** Original Batch 101–104 records retained read-only; all Batch 105 research objects are versioned separately.  
**Documentation:** Affirmative statements with explicitly quantified universal domains, conditional theorems, bounded arithmetic results, methods and source provenance.

## Executive discoveries

This batch reduces the long-cofactor sector of the complete small-sieved Goldbach carrier to **exact CRT congruences combined with a small-prime wheel**. The cube-root bound shows that every long cofactor t has t<z², and every other owner prime r satisfies r<z²; the complete sieve through z therefore recovers both primality conditions by elementary divisibility. The local wheel factor p−2+1_{p|E} is exact for every small prime p and its product gives a target-only class count per CRT period. An alternative certified owner envelope B105(E,w) bounds the complete compensated correction and gives a uniform positive-margin implication. The finite w=min(3,z) certificate is positive on all 501 independently evaluated targets.

## Definitions and proof formulas

Fix even E≥6, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={prime p:z<p≤H}. The physical half-carrier contains odd a with z<a≤E/2 and b=E−a; full sieve S_z discards endpoints with prime factors ≤z. Define L₂(E)=T−I₁+I₂ and C_z(E)=I₃−I₄ from the full-sieve tail-incidence counts. Define D_E={q r:q,r∈Q, q<r}, with q r<E−z on the physical domain.

A long-cofactor owner has E=q r+s t with q<r in Q, s in Q, t>H prime. The congruence is r ≡ E·q^(−1) mod s when q≠s; when q=s, it requires q|E. For each p≤w≤z the two paired local conditions are p∤r and p∤(E−q r). Their forbidden residues are 0 and E·q^(−1) modulo p. The number of surviving residues is p−1 if p|E, or p−2 otherwise. Hence

\[ P_w=\prod_{p\le w}p,\qquad W_w(E)=\prod_{p\le w}(p-2+\mathbf1_{p\mid E}). \]

Let U_long(E,w) count all integer owner candidates r with q<r≤min(H,⌊(E−s(H+1))/q⌋), s|(E−q r), and p∤r(E−q r) for all primes p≤w. Under the complete cutoff w=z, r and t are prime by the cube-root criterion, so U_long(E,z)=N21large(E). For every 0≤w≤z,

\[ N21large(E)\le U_{long}(E,w),\quad U_{long}(E,v)\le U_{long}(E,w)\ (w\le v\le z). \]

Define the exact semiprime-sumset owner corrections N21square and N22. For K=#{A∈D_E:E−A∈D_E} and δ=1_{E/2∈D_E}, the diagonal-sensitive formula is N22=(K+δ)/2. The Batch 105 universal arithmetic capacity is

\[oxed{B_{105}(E,w)=U_{long}(E,w)+N21square(E)+3N22(E).}\]
\[oxed{G(E)=L_2(E)-C_z(E),\quad C_z(E)\le B_{105}(E,w),\quad L_2(E)>B_{105}(E,w)\Rightarrow G(E)>0.}\]

At the complete wheel w=z, B105(E,z)=C_z(E) and the exact owner identity becomes

\[oxed{G(E)=L_2(E)-N21square(E)-N21large(E)-3N22(E).}\]

These identities and implications apply to all even E≥6 with the definitions above. For E=4, 4=2+2 supplies the exceptional base case directly.

## Uniform CRT period and prefix bounds

For q≠s, the owner congruence modulo s augments the small-sieve wheel of period P_w to a period sP_w, with exactly W_w(E) eligible residue classes. For the resonant q=s|E family, the period is P_w with the same eligible-class count. For any physical integer interval of length L, a wheel with period M and W admissible residues satisfies

\[\left\lfloorrac L Mightfloor W\le \#\{r\in I:r	ext{ is wheel-admissible}\}\le \left\lfloorrac L Mightfloor W+\min(W,Lmod M).\]

The local class count is common across all tail-owner labels; their phase positions and interval endpoints define the placement-specific count. This provides an exact CRT counting bridge and a uniform floor-count envelope for subsequent analytic work.

## Independent finite audit

| Audit | Result |
|---|---:|
| Consecutive even E=6,8,…,1000 | 498 targets |
| Larger isolated E=10000,100000,1000000 | 3 targets |
| Complete exact owner and wheel reconciliations | 501 of 501 |
| w(E)=min(3,z) positive-margin certifications | 501 of 501 |
| Independent scalar-primality targets | 499 |
| Independent scalar field matches | 2,495 |
| Independent complete CRT period counts | 192 |
| Finite wheel-cutoff rows | 2,778 |

| E | L₂ | U_long(E,3) | N21square | N22 | B105(E,3) | L₂−B105 | G |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 139 | 27 | 0 | 0 | 27 | +112 | 127 |
| 100,000 | 913 | 324 | 0 | 6 | 342 | +571 | 808 |
| 1,000,000 | 6328 | 3732 | 0 | 44 | 3864 | +2464 | 5398 |

The complete small-sieve owner formula is independently recovered at E=154 and 182 (fourth-order diagonal), E=396 (resonant q=s long cofactor), E=432 (prime-square cofactor), and E=442 (s|E, s≠q, r=s external resonance).

## 50 numbered research findings

### PR-105-001 · DEFINITION · Physical mirrored half-carrier

**Arithmetic statement.** A_E consists of odd a with z<a≤E/2 and b=E−a.

**Domain.** The exactly specified finite input set.

**Proof / method.** Canonical mirrored representative for each unordered odd-odd pair.

**5UP-MUR relation.** MUR physical mirror geometry and baseplate coordinate.

**Source.** B105 independent CSV audit

### PR-105-002 · DEFINITION · Cube-root and square-root horizons

**Arithmetic statement.** z=⌈E^(1/3)⌉, H=⌊√(E−3)⌋, Q={prime q:z<q≤H}.

**Domain.** The exactly specified finite input set.

**Proof / method.** Integer power comparisons define finite prime horizons.

**5UP-MUR relation.** Prime-square activation and cube-root truncation.

**Source.** B105 independent CSV audit

### PR-105-003 · DEFINITION · Small-sieved carrier

**Arithmetic statement.** S_c is the subset of A_E whose endpoints have no prime divisor ≤c, 0≤c≤z.

**Domain.** The exactly specified finite input set.

**Proof / method.** Paired modular exclusions define each carrier.

**5UP-MUR relation.** 5UP modular procession and Union set.

**Source.** B105 independent CSV audit

### PR-105-004 · DEFINITION · Proper tail-hit depth

**Arithmetic statement.** h_E(a)=u_E(a)+v_E(b), where each distinct q∈Q is a proper divisor of its endpoint.

**Domain.** The exactly specified finite input set.

**Proof / method.** Tagged side-factor incidences.

**5UP-MUR relation.** 5UP cofactor ownership and MUR mass summation.

**Source.** B105 independent CSV audit

### PR-105-005 · DEFINITION · Second-order signed ledger

**Arithmetic statement.** T=|S_z|, I_j=Σ_{a∈S_z} C(h(a),j), L₂=T−I₁+I₂.

**Domain.** The exactly specified finite input set.

**Proof / method.** Finite binomial sums indexed by the full small sieve.

**5UP-MUR relation.** BC/F discrete signed capacity.

**Source.** B105 independent CSV audit

### PR-105-006 · DEFINITION · Compensated correction

**Arithmetic statement.** C_z=I₃−I₄, with h≤4; G=L₂−C_z.

**Domain.** The exactly specified finite input set.

**Proof / method.** Fourth-order termination of finite inclusion–exclusion.

**5UP-MUR relation.** Batch 101–104 compensated capacity identity.

**Source.** B105 independent CSV audit

### PR-105-007 · DEFINITION · Long-owner and square-owner classes

**Arithmetic statement.** N21large counts h-pattern (2,1)/(1,2) with the single-tail endpoint st, t>H; N21square counts the q² subtype; N22 counts (2,2).

**Domain.** The exactly specified finite input set.

**Proof / method.** Full-sieve semiprime factor classes.

**5UP-MUR relation.** Track C LPF owner/exponent and BC/F correction.

**Source.** B105 independent CSV audit

### PR-105-008 · UNIVERSAL—TO INFINITY · Cube-root physical inequality

**Arithmetic statement.** For z=⌈E^(1/3)⌉ and s>z, E/s<z².

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** E≤z³ and s>z imply E/s<z³/s<z².

**5UP-MUR relation.** N³ cofactor collapse.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-009 · UNIVERSAL—TO INFINITY · Long-cofactor strict ceiling

**Arithmetic statement.** For E=qr+st with s>z and t>H, 1<t<E/s<z².

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** t=(E−qr)/s and qr>0; apply the cube-root bound.

**5UP-MUR relation.** Long-cofactor owner confinement.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-010 · UNIVERSAL—TO INFINITY · Tail-prime r small-square ceiling

**Arithmetic statement.** For every r∈Q, 1<r≤H<z².

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** H²≤E−3<E≤z³<z⁴ for z≥2.

**5UP-MUR relation.** Short prime-cofactor certification.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-011 · UNIVERSAL—TO INFINITY · Exact rough-to-prime criterion

**Arithmetic statement.** If 1<n<z², n is prime iff every prime p≤z is coprime to n.

**Domain.** All integers n with z<n<z² and z≥2.

**Proof / method.** A composite n contains a prime divisor ≤√n<z; a prime n>z has no such divisor. The forward statement for primes n≤z uses the ordinary prime-specific p=n exception; the application fixes n>z.

**5UP-MUR relation.** Small sieve as a deterministic primality detector.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-012 · UNIVERSAL—TO INFINITY · Full owner pair representation

**Arithmetic statement.** Every h=(2,1) long-cofactor pair has a unique double-tail endpoint qr with z<q<r≤H and a unique single-tail partner st with z<s≤H<t.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Fundamental theorem of arithmetic and the complete-sieve semiprime classification.

**5UP-MUR relation.** Track C owner ledger and inverse procession.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-013 · UNIVERSAL—TO INFINITY · Long cofactor owner uniqueness

**Arithmetic statement.** In E=qr+st with t>H, s is the unique small factor of st and lies in Q.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** The second factor t>H exceeds every q∈Q.

**5UP-MUR relation.** Unique long-owner summation.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-014 · UNIVERSAL—TO INFINITY · Mirror orientation uniqueness

**Arithmetic statement.** The unordered mirrored (2,1) carrier pair is indexed once by its unique double-tail endpoint qr.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** The complementary endpoint has exactly one Q hit; hence the double-tail endpoint is unique.

**5UP-MUR relation.** MUR mirror orientation.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-015 · UNIVERSAL—TO INFINITY · Resonant owner congruence

**Arithmetic statement.** For s=q, s|(E−qr) iff q|E; t=E/q−r.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Reduction of E−qr modulo q.

**5UP-MUR relation.** Shared-tail-prime resonance.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-016 · UNIVERSAL—TO INFINITY · External owner CRT residue

**Arithmetic statement.** For s≠q in Q, s|(E−qr) iff r≡E q^(−1) (mod s).

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** q is invertible modulo the distinct prime s.

**5UP-MUR relation.** Tail CRT phase transfer.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-017 · UNIVERSAL—TO INFINITY · Target-divisor owner sharing

**Arithmetic statement.** When s≠q and s|E, a prime r∈Q with s|(E−qr) necessarily equals s.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** CRT residue becomes r≡0 (mod s); primality of r gives r=s.

**5UP-MUR relation.** Prime-divisor resonance and shared endpoints.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-018 · UNIVERSAL—TO INFINITY · Long cofactor interval ceiling

**Arithmetic statement.** For E=qr+st with t>H, q<r≤min(H,⌊(E−s(H+1))/q⌋).

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** t≥H+1 implies E−qr≥s(H+1).

**5UP-MUR relation.** Placement-sensitive finite interval.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-019 · UNIVERSAL—TO INFINITY · Residue prohibition for r

**Arithmetic statement.** For each p≤w≤z, prime r>z satisfies r≢0 (mod p).

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Prime r is strictly larger than p.

**5UP-MUR relation.** Prime-wheel low-order coordinate.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-020 · UNIVERSAL—TO INFINITY · Residue prohibition for t

**Arithmetic statement.** For p≤w≤z, p|t iff r≡E q^(−1) (mod p), where t=(E−qr)/s is integral.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Both q and s exceed p, hence invertible mod p.

**5UP-MUR relation.** Goldbach-correlated wheel elimination.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-021 · UNIVERSAL—TO INFINITY · Single obstruction for p|E

**Arithmetic statement.** When p|E, the two forbidden residues 0 and E q^(−1) coincide modulo p.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** E q^(−1)≡0 (mod p).

**5UP-MUR relation.** Resonant local prime-wave class.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-022 · UNIVERSAL—TO INFINITY · Two obstructions for p∤E

**Arithmetic statement.** When p∤E, the two forbidden residues 0 and E q^(−1) are distinct modulo p.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Invertibility of q and nonzero E mod p.

**5UP-MUR relation.** Correlated local sieve class.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-023 · UNIVERSAL—TO INFINITY · Exact local admissible class count

**Arithmetic statement.** The number of residues r modulo p preserving both r and E−qr from divisibility by p is p−1 for p|E and p−2 for p∤E.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Remove one or two distinct forbidden residues.

**5UP-MUR relation.** MUR CRT sign-collision count.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-024 · UNIVERSAL—TO INFINITY · Exact wheel-class product

**Arithmetic statement.** For P_w=∏_{p≤w}p, W_w(E)=∏_{p≤w}(p−2+1_{p|E}) is the exact number of local admissible r classes modulo P_w.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Chinese Remainder Theorem across distinct small primes.

**5UP-MUR relation.** Primorial wheel and Goldbach singular signature.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-025 · UNIVERSAL—TO INFINITY · Independence from tail-owner label

**Arithmetic statement.** W_w(E) depends on E and w; for q,s>z, its numerical value is independent of the selected tail-owner labels.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Every q has an inverse modulo every p≤w; forbidden residues shift while their number remains fixed.

**5UP-MUR relation.** Universal wheel cardinality, phase-sensitive placement.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-026 · UNIVERSAL—TO INFINITY · External augmented CRT period

**Arithmetic statement.** For distinct q,s∈Q, adding r≡E q^(−1) (mod s) yields exactly W_w(E) admissible residue classes modulo sP_w.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** s is coprime to P_w, so each allowed P_w class lifts uniquely to the fixed s-class.

**5UP-MUR relation.** Long-owner CRT factorization.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-027 · UNIVERSAL—TO INFINITY · Resonant augmented period

**Arithmetic statement.** For s=q with q|E, the local owner system has W_w(E) admissible classes modulo P_w.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Divisibility by s holds identically; only the small-prime wheel remains.

**5UP-MUR relation.** Shared-prime owner channel.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-028 · UNIVERSAL—TO INFINITY · Finite physical interval CRT bound

**Arithmetic statement.** For an interval of L consecutive integers and an owner wheel of period M with W admissible classes, floor(L/M)W≤count≤floor(L/M)W+min(W,L mod M).

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Partition into full M periods plus a final partial interval.

**5UP-MUR relation.** Placement-sensitive floor envelope.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-029 · UNIVERSAL—TO INFINITY · Monotone wheel-prefix capacity

**Arithmetic statement.** For 0≤w≤v≤z, U_long(E,v)≤U_long(E,w).

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Every extra small prime adds modular prohibitions.

**5UP-MUR relation.** Adaptive sieving and owner-capacity monotonicity.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-030 · UNIVERSAL—TO INFINITY · Exact full-wheel long-owner recovery

**Arithmetic statement.** U_long(E,z)=N21large(E).

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Both r≤H<z² and t<z²; full small-prime roughness is equivalent to primality for r>z and t>H≥z.

**5UP-MUR relation.** CRT small-wheel equals geometric long-cofactor ledger.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-031 · UNIVERSAL—TO INFINITY · Exact square-owner sumset

**Arithmetic statement.** N21square(E)=#{q<r∈Q:E−qr=s² for some s∈Q}.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** A square has its unique prime square root and the double-tail endpoint is uniquely oriented.

**5UP-MUR relation.** Track C exponent-square interaction.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-032 · UNIVERSAL—TO INFINITY · Exact two-two ordered sumset

**Arithmetic statement.** Let D_E={qr:q<r∈Q}. Set K=#{A∈D_E:E−A∈D_E}, D=1_{E/2∈D_E}. Then N22=(K+D)/2.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Every off-diagonal unordered pair gives two ordered entries and the diagonal gives one.

**5UP-MUR relation.** Fourth-order compensation and diagonal convention.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-033 · UNIVERSAL—TO INFINITY · Complete owner-pattern correction

**Arithmetic statement.** C_z=N21square+N21large+3N22.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Complete-sieve semiprime patterns (2,1)/(1,2) carry weight one, (2,2) carries weight three.

**5UP-MUR relation.** V69 compensated CRT capacity.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-034 · UNIVERSAL—TO INFINITY · Goldbach owner-wheel identity

**Arithmetic statement.** G(E)=L₂(E)−N21square(E)−N21large(E)−3N22(E).

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Substitute the complete owner correction into G=L₂−C_z.

**5UP-MUR relation.** 5UP/MUR analytic bridge to Goldbach representation count.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-035 · UNIVERSAL—TO INFINITY · Universal wheel owner upper capacity

**Arithmetic statement.** B105(E,w)=U_long(E,w)+N21square(E)+3N22(E) satisfies C_z(E)≤B105(E,w).

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Use monotone small-wheel upper count and exact square/two-two counts.

**5UP-MUR relation.** Independent CRT owner envelope.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-036 · UNIVERSAL CONDITIONAL—TO INFINITY · Uniform wheel positive-margin certificate

**Arithmetic statement.** For every even E≥6 and 0≤w≤z, L₂(E)>B105(E,w) implies G(E)>0.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** G=L₂−C_z≥L₂−B105.

**5UP-MUR relation.** Constructive Goldbach capacity criterion.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-037 · UNIVERSAL—TO INFINITY · Closed-form owner-wheel finite sum

**Arithmetic statement.** U_long(E,w) equals the sum, over q,s∈Q, of integer r in q<r≤min(H,floor((E−s(H+1))/q)) that satisfy s|(E−qr), p∤r, and p∤(E−qr) for every prime p≤w.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** Direct CRT owner parametrization, with q=s handled by q|E.

**5UP-MUR relation.** Lean-ready finite Finset count.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-038 · UNIVERSAL—TO INFINITY · Wheel positivity for even targets

**Arithmetic statement.** For every even E and w≤z, W_w(E)≥1.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** The factor for p=2 is 1; for odd p≥3 the factor is at least p−2≥1.

**5UP-MUR relation.** Universal nonempty local CRT signature.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-039 · UNIVERSAL—TO INFINITY · Modulo-six class identity

**Arithmetic statement.** For every even E with z≥3, the allowed paired-owner residues modulo 6 number 2 when 3|E and 1 when 3∤E; all are odd residues.

**Domain.** All even E≥6 and parameters satisfying the stated factor and cutoff hypotheses.

**Proof / method.** At p=2 the surviving class is odd; the p=3 count is 2 if 3|E and 1 otherwise, by the CRT product.

**5UP-MUR relation.** 5UP Mod 6 shadow and correlated prime-wheel density.

**Source.** B105 CRT wheel engine and arithmetic derivation

### PR-105-040 · FINITE CERTIFICATE · Consecutive even-target census

**Arithmetic statement.** All 498 even targets E=6,8,…,1000 passed the complete owner identity and the w(E)=min(3,z) positive-margin certificate.

**Domain.** 498 exact targets.

**Proof / method.** Independent direct SPF count and exact CRT wheel count.

**5UP-MUR relation.** Finite complementary Goldbach range.

**Source.** B105 consecutive full and capacity CSVs

### PR-105-041 · FINITE CERTIFICATE · Independent scalar regression oracle

**Arithmetic statement.** 499 targets (all consecutive 6..1000 even and E=10000) agree across 2495 independently calculated fields.

**Domain.** 499 exact targets and five fields per target.

**Proof / method.** Scalar trial-prime calculation with independent carrier incidence enumeration.

**5UP-MUR relation.** Audit provenance and secondary validation.

**Source.** B105 scalar verifier CSV

### PR-105-042 · FINITE CERTIFICATE · Independent CRT full-period census

**Arithmetic statement.** 192 inspected owner CRT systems have period counts exactly equal to W_w(E).

**Domain.** 192 explicit (E,q,s,w) systems.

**Proof / method.** Brute enumeration of each finite residue period using a separate scalar implementation.

**5UP-MUR relation.** Phase-period second audit.

**Source.** B105 CRT period audit CSV

### PR-105-043 · FINITE CERTIFICATE · 154 and 182 diagonal double-tail tests

**Arithmetic statement.** For E=154 and E=182 the semiprime sumset diagonal contributes N22=1 and the owner identity recovers G=6 and G=5.

**Domain.** E∈{154,182}.

**Proof / method.** K+D diagonal correction applied to the complete wheel.

**5UP-MUR relation.** Diagonal fourth-order regression.

**Source.** B105 owner crosscheck CSV

### PR-105-044 · FINITE CERTIFICATE · 396 shared-prime resonance test

**Arithmetic statement.** E=396 has a resonant long-owner pair 143+253=11·13+11·23, with N21large=1 and G=20.

**Domain.** E=396.

**Proof / method.** The s=q=11, q|E branch produces r=13 and t=23.

**5UP-MUR relation.** Track C shared-owner cofactor resonance.

**Source.** B105 wheel / scalar regressions

### PR-105-045 · FINITE CERTIFICATE · 432 square-owner test

**Arithmetic statement.** E=432 includes 143+289=11·13+17²; N21square=1 and G=19.

**Domain.** E=432.

**Proof / method.** The square-owner sumset counts the 17² branch.

**5UP-MUR relation.** Track C prime exponent and semiprime sumset.

**Source.** B105 wheel / scalar regressions

### PR-105-046 · FINITE CERTIFICATE · 442 external shared-factor test

**Arithmetic statement.** E=442 has 143+299=11·13+13·23, with the external target-divisor root s=r=13; N21large=1 and G=12.

**Domain.** E=442.

**Proof / method.** The s|E, s≠q branch forces r=s.

**5UP-MUR relation.** Residue-zero external owner phenomenon.

**Source.** B105 wheel / scalar regressions

### PR-105-047 · FINITE CERTIFICATE · 10000 owner-capacity certification

**Arithmetic statement.** E=10000: L₂=139, U_long(E,3)=27, N21square=N22=0, positive margin 112; G=127.

**Domain.** E=10000,w=3.

**Proof / method.** CRT prefix wheel plus independent direct carrier.

**5UP-MUR relation.** Finite adaptive owner certificate.

**Source.** B105 capacity census

### PR-105-048 · FINITE CERTIFICATE · 100000 owner-capacity certification

**Arithmetic statement.** E=100000: L₂=913, U_long(E,3)=324, N21square=0, N22=6, positive margin 571; G=808.

**Domain.** E=100000,w=3.

**Proof / method.** CRT prefix and exact fourth-order semiprime sumset.

**5UP-MUR relation.** Long-cofactor owner/slack bound.

**Source.** B105 capacity census

### PR-105-049 · FINITE CERTIFICATE · 1000000 owner-capacity certification

**Arithmetic statement.** E=1000000: L₂=6328, U_long(E,3)=3732, N21square=0, N22=44, positive margin 2464; G=5398.

**Domain.** E=1000000,w=3.

**Proof / method.** CRT prefix and independent SPF carrier counts.

**5UP-MUR relation.** Large-target arithmetic certificate.

**Source.** B105 capacity census

### PR-105-050 · FINITE CERTIFICATE · Universal/bounded evidence custody

**Arithmetic statement.** The 501-target audit consists of 498 consecutive targets and three larger targets; the complete owner-count reconciliation passed for every case.

**Domain.** 501 explicitly enumerated targets.

**Proof / method.** Cross-compare CRT-wheel, semiprime sumset and direct SPF oracle rows.

**5UP-MUR relation.** Versioned archival reproducibility.

**Source.** B105 501-target audit JSON

## V69 closure and research continuation

The next uniform proof target is an explicit target-only small-sieve wheel cutoff w(E), a constructive bound for the physical intervals containing each CRT owner phase, and an arithmetic estimate proving L₂(E)>B105(E,w(E)) above an explicit E₀. A bounded verification of 4≤E<E₀ provides the complementary finite certificate. The exact residual phase positions, resonance classes and long-cofactor semantics are provided as Lean-ready hypotheses in the companion handoff.

**Arithmetic result status:** The quantified CRT/cube-root/owner identities above hold across their full stated domains. The 501-case numerical census supplies certified bounded outcomes. The target-only uniform strict-margin inequality is the specified Batch 106 analytic research objective.

## Preservation and sources

The carried-forward Batch 104 theorem register, Lean handoff and original source ZIP form the predecessor checkpoint. All Batch 105 computations were performed in a new working directory, with independent scalar and CRT-period auditors. Source hashes and reproducibility instructions appear in the companion ZIP registry.
