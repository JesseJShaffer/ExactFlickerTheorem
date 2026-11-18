# Batch 114 — Uniform Signed-Phase Remainders and Exact External Collision Margins

**Project:** 5UP-MUR-Space / 5iBER · Tracks A, B, C, BC, F.  
**Date:** 2026-10-16 (America/Phoenix).  
**Status:** Universal arithmetic identities; universally valid conditional Goldbach certificates; seven-target independent exact finite audit; staged Lean handoff.
**Custody:** Historical archives and native source files are read-only; all B114 deliverables are new versioned objects.

## Executive mathematical result

Fix even E≥6, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={p prime:z<p≤H}. For Q nonempty and 0≤u,w≤z with u≥u†=floor(H/min Q), the B112–B113 physical owner rules apply. Distinct generic prime-owner pairs q≠s with s∤E contribute odd CRT roots in intervals [lo(q,s),hi(q,s)]; the exact odd residue is β(q,s) (mod 2s).

For every nonempty interval of length ℓ=hi−lo+1, **universally to infinity**,

\[ N_{q,s}=\lfloor(hi-\beta)/(2s)\rfloor-\lfloor((lo-1)-\beta)/(2s)\rfloor=\frac{\ell}{2s}+\Delta_{q,s},\quad -1<\Delta_{q,s}<1. \]

The centered fractional-part term is exactly  \(\Delta_{q,s}=\{(lo-1-\beta)/(2s)\}-\{(hi-\beta)/(2s)\}\). Empty intervals count zero by definition. Grouping all eligible q under each s yields integers \(d_s=2sX_s-L_s\) and the **exact rational global identity**

\[N_{\mathrm{gen}}^{\mathrm{raw}}=\mu(E)+\Delta(E),\qquad \mu(E)=\sum_s\frac{L_s}{2s},\qquad \Delta(E)=\sum_s\frac{d_s}{2s}.\]

Let F(E;u,w) be the generic positions rejected by the partial sieves, R(E;u,w) the retained exceptional owner positions, and \(C_S^{ext}\) the exact external double-long collision credit. The unsaturated count is \(A_1=\mu+\Delta-F+R\); the physical owner count satisfies \(D\le A_1-C_S^{ext}\). The new **exact signed-phase positive certificate** is

\[\boxed{L_2-K-\mu-\Delta+F-R+C_S^{ext}>0\quad\Longrightarrow\quad G(E)>0.}\]

This implication is universal and conditional. The quantified strict inequality \(L_{min}(E)>U_{max}(E)\) remains a separately specified universal research target.

## Method, role separation and formal scope

The raw generic CRT model counts integers r, not primes; small-prime sieve losses F are therefore essential. Shared-owner and target-divisor resonances use exact prime r, rather than being folded into the generic inversion. An external double-long cofactor phase has a unique n<z per eligible (s1,s2,q), and the shared-prime collision credit is tracked separately. Each physical pair is counted once in D. The D-based upper estimate is compared with the exact Goldbach carrier \(G=L_2-C_z\), with \(C_z\le K+D\).

## Independently audited finite arithmetic

| E | u | generic pairs | short-period pairs | raw generic | signed Δ (display) | retained A1 | external CS | external margin |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 4 | 152 | 137 | 79 | -0.508916 | 54 | 3 | +88 |
| 100,000 | 5 | 1,414 | 1,122 | 939 | +1.317484 | 486 | 63 | +472 |
| 1,000,000 | 9 | 13,003 | 9,192 | 11,242 | -33.091332 | 5,122 | 829 | +1,903 |
| 2,000,000 | 11 | 24,696 | 17,133 | 22,582 | +102.314812 | 9,421 | 1,595 | +3,268 |
| 5,000,000 | 12 | 56,694 | 38,481 | 54,630 | -73.474861 | 22,727 | 4,010 | +5,444 |
| 10,000,000 | 14 | 106,968 | 71,589 | 107,861 | -215.950365 | 41,205 | 7,289 | +10,160 |
| 56,000,002 | 19 | 512,367 | 332,873 | 573,564 | -386.115535 | 197,303 | 35,413 | -13,057 |
| 56,000,002 | 29 | 512,367 | 332,873 | 573,564 | -386.115535 | 180,849 | 32,395 | +379 |

Exact rational discrepancy numerators and denominators appear in the CSV ledger; decimals above are display only. Results include 1965 grouped-modulus records; 245 independently trial-enumerated residue intervals; 8 direct-factor physical-crossaudits. **Seven of eight** selected external-only margins are positive; the remaining nonpositive margin is the known stress cutoff u=19 at E=56,000,002.

### Interpretation of the signed remainder

The finite sample contains both positive and negative aggregate signed discrepancy. Each local \(|\Delta_{q,s}|<1\) bound is exact and uniform, but adding this worst-case error separately over every q,s produces an overlarge global allowance. The observed global cancellations are finite evidence, not a theorem of square-root cancellation or an all-target positive margin. The next task is to prove a **uniform aggregate discrepancy bound** strong enough to combine with independent carrier floors and external collision credit.

## Numbered affirmative findings (50)

### PR-114-001 — Even target and tail interval

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For every even E≥6, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={p prime:z<p≤H} define the cubic short/long region.  
**Derivation / verification:** Exact integer root definitions; retain E=4=2+2 as a separate base.  
**5UP-MUR relationship:** 5UP cubic frontier, Track A/C.

### PR-114-002 — Parity of eligible owners

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every q,s∈Q is odd; every generic multiplier r retained in this batch is odd.  
**Derivation / verification:** For nonempty Q, z≥2 and every prime greater than z is odd.  
**5UP-MUR relationship:** MUR odd physical carrier.

### PR-114-003 — Physical upper multiplier bound

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For q,s∈Q, proper long cofactor t=(E−qr)/s>H forces q<r≤min(H,floor((E−s(H+1))/q)), with integer positivity guards.  
**Derivation / verification:** Multiply t≥H+1 by positive s and solve for r.  
**5UP-MUR relationship:** Track C tail owner and physical clipping.

### PR-114-004 — Generic CRT inverse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For q≠s and s∤E, s|(E−qr) iff r≡E*q^(-1) (mod s).  
**Derivation / verification:** Distinct primes are coprime; use modular inversion.  
**5UP-MUR relationship:** V71 C5 modular inversion.

### PR-114-005 — Unique odd lift

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For any residue x modulo odd s, exactly one odd residue β modulo 2s reduces to x.  
**Derivation / verification:** Represent x in [0,s); choose x or x+s according to parity.  
**5UP-MUR relationship:** V71 C6 phase transport.

### PR-114-006 — Physical odd-root congruence

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For generic q,s, odd r satisfies s|(E−qr) iff r≡β(q,s) (mod 2s).  
**Derivation / verification:** Combine invertible q mod s with the unique odd lift.  
**5UP-MUR relationship:** Track BC physical CRT.

### PR-114-007 — Signed floor count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For integers lo≤hi and odd β mod m=2s, N=⌊(hi−β)/m⌋−⌊(lo−1−β)/m⌋ counts every odd root in [lo,hi].  
**Derivation / verification:** Count integers k with lo≤β+mk≤hi, retaining signed lower endpoint.  
**5UP-MUR relationship:** V71 C6 exact signed floors.

### PR-114-008 — Empty physical interval convention

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** When hi<lo the exact root count is 0, and the interval contributes zero to the aggregate.  
**Derivation / verification:** Count the empty finite set directly, independent of floor subtraction outside its range.  
**5UP-MUR relationship:** Boundary-safe formal Lean.

### PR-114-009 — Exact local density decomposition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For nonempty interval length L=hi−lo+1 and m=2s, N=L/m+Δ with Δ={((lo−1)−β)/m}−{(hi−β)/m}.  
**Derivation / verification:** Use floor(x)=x−{x} in the signed floor count.  
**5UP-MUR relationship:** Physical phase discrepancy.

### PR-114-010 — Sharp local discrepancy

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every generic physical root interval satisfies −1<Δ<1, uniformly over all admissible E,q,s and interval lengths.  
**Derivation / verification:** Both fractional parts lie in [0,1); their difference lies in (−1,1).  
**5UP-MUR relationship:** Universal independent of target magnitude.

### PR-114-011 — Full-period cancellation

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** When L is a multiple of m, Δ=0 and N=L/m.  
**Derivation / verification:** Any interval of m consecutive integers contains exactly one member of a fixed residue class.  
**5UP-MUR relationship:** Primorial-period transport.

### PR-114-012 — Subperiod dichotomy

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** When 0<L<m, N∈{0,1}; Δ equals −L/m for an empty phase and 1−L/m for an occupied phase.  
**Derivation / verification:** An interval shorter than its modulus has at most one representative.  
**5UP-MUR relationship:** Physical-prefix occupancy.

### PR-114-013 — Exact phase non-negativity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For every generic root interval, N≥0 and N is integer even when Δ is negative.  
**Derivation / verification:** Residue-class cardinality defines N as a nonnegative integer.  
**5UP-MUR relationship:** CRT source counting.

### PR-114-014 — Modulus-group raw count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For each s, let L_s=sum_q L(q,s) and X_s=sum_q N(q,s) over all eligible generic q. Then d_s=2s*X_s−L_s is an integer.  
**Derivation / verification:** Multiply each exact local phase equation by common denominator 2s.  
**5UP-MUR relationship:** 5UP same-modulus aggregation.

### PR-114-015 — Modulus-group signed discrepancy

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Δ_s = d_s/(2s) is an exact rational number, and X_s=L_s/(2s)+Δ_s.  
**Derivation / verification:** Apply the previous identity with denominator 2s.  
**5UP-MUR relationship:** Constructive rational certificate.

### PR-114-016 — Modulus-group bound

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** If k_s is the number of eligible generic q, then |d_s|<2s*k_s for k_s>0; d_s=0 for k_s=0.  
**Derivation / verification:** Sum the k_s individual strict discrepancy bounds.  
**5UP-MUR relationship:** Uniform local error bound.

### PR-114-017 — Global rational phase decomposition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Define μ=sum_s L_s/(2s), Δ=sum_s d_s/(2s). Then N_raw_gen=μ+Δ exactly for every even E≥6.  
**Derivation / verification:** Finite sum of modulus-group equalities.  
**5UP-MUR relationship:** Exact signed-phase research spine.

### PR-114-018 — Raw candidate cutoff invariance

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** μ, Δ and N_raw_gen depend on E and the physical generic CRT conditions, but not on the later small-prime sieve cutoffs u and w.  
**Derivation / verification:** They count all generic integer roots before applying the sieves.  
**5UP-MUR relationship:** Two-axis sieve bookkeeping.

### PR-114-019 — Generic retained and sieve-loss partition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For each u,w, N_raw_gen=N_kept_gen+F(u,w), where F is the number of rejected generic multiplier positions.  
**Derivation / verification:** Partition roots by both endpoint divisibility guards.  
**5UP-MUR relationship:** Track B strike removal.

### PR-114-020 — Nonnegative sieve loss

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** F(u,w)≥0, and F is nondecreasing if either small-prime cutoff increases.  
**Derivation / verification:** Increasing the sieve adds exclusion conditions.  
**5UP-MUR relationship:** Track C adaptive cutoffs.

### PR-114-021 — Exceptional retained partition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** R(u,w) counts the retained shared-owner and target-divisor branches with prime r; it is disjoint from the generic retained branch.  
**Derivation / verification:** Partition by q=s or s|E versus q≠s and s∤E; retain the prime-self guard.  
**5UP-MUR relationship:** V71 C5 same-prime resonance.

### PR-114-022 — Exact unsaturated owner formula

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The raw retained triple count satisfies A1=μ+Δ−F(u,w)+R(u,w).  
**Derivation / verification:** Combine the exact raw generic count and the generic/exception partition.  
**5UP-MUR relationship:** Track BC owner-multiplicity first moment.

### PR-114-023 — Constructive cutoff collapse

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For nonempty Q and u≥u†=floor(H/min Q), the B112 physical owner fibers satisfy D=A1−CS.  
**Derivation / verification:** Use the B112 double-short and opposite-orientation collapse theorem with exact physical guards.  
**5UP-MUR relationship:** B112 physical quotient.

### PR-114-024 — External/resonant collision partition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** CS=CS_ext+CS_res, both nonnegative; external short q differs from the two long primes, while resonant q equals one of them.  
**Derivation / verification:** Partition every shared-short collision by membership of its short prime in the two long owners.  
**5UP-MUR relationship:** B113 dual CRT oracle.

### PR-114-025 — Single external short-root

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** If q>z, q∤B and 0<n<z with B=s1*s2, then Bn≡E (mod q) has at most one such n.  
**Derivation / verification:** Invert B modulo q; two distinct n in (0,z) differ by less than q.  
**5UP-MUR relationship:** Track C multiplier uniqueness.

### PR-114-026 — Target-divisor external zero

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For q>z, q∤B and q|E, an integer 0<n<z cannot satisfy Bn≡E (mod q).  
**Derivation / verification:** Invert B to obtain n≡0 (mod q), incompatible with 0<n<q.  
**5UP-MUR relationship:** Resonant exclusion / phase obstruction.

### PR-114-027 — Physical owner upper envelope

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** At collapse cutoffs, D=A1−CS_ext−CS_res ≤ A1−CS_ext.  
**Derivation / verification:** Both collision classes are nonnegative, and B112 identifies D.  
**5UP-MUR relationship:** Track BC upper budget.

### PR-114-028 — Exact margin decomposition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Define M_ext=L2−K−A1+CS_ext. Then M_ext=L2−K−μ−Δ+F−R+CS_ext exactly.  
**Derivation / verification:** Substitute A1=μ+Δ−F+R.  
**5UP-MUR relationship:** Track F signed certificate.

### PR-114-029 — Exact collision uplift

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The full owner margin M_phys=L2−K−D satisfies M_phys=M_ext+CS_res at collapse cutoffs.  
**Derivation / verification:** Substitute D=A1−CS_ext−CS_res.  
**5UP-MUR relationship:** Anti-shield residual slack.

### PR-114-030 — Monotone owner sieve

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** If u or w increases, the retained triple set contracts, and its physical image D is nonincreasing.  
**Derivation / verification:** Filtered triple-set inclusion induces physical image inclusion.  
**5UP-MUR relationship:** Adaptive capacity selection.

### PR-114-031 — External-only Goldbach certificate

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement:** For every even E≥6 with Q nonempty and admissible u≥u†, M_ext(E;u,w)>0 implies a physical prime Goldbach pair exists.  
**Derivation / verification:** Use C_z≤K+D and G=L2−C_z, together with D≤A1−CS_ext.  
**5UP-MUR relationship:** Global Goldbach sufficient condition.

### PR-114-032 — Exact signed-phase certificate

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement:** For the same quantified domain, L2−K−μ−Δ+F−R+CS_ext>0 implies G(E)>0.  
**Derivation / verification:** By the exact margin decomposition, the antecedent equals M_ext>0.  
**5UP-MUR relationship:** V71 signed phase + BC/F.

### PR-114-033 — Seven independently audited targets

**Classification:** FINITE CERTIFICATE  
**Statement:** The arithmetic audit covers E∈{10000,100000,1000000,2000000,5000000,10000000,56000002}.  
**Derivation / verification:** The cutoff census and direct physical audit list exact inputs and results.  
**5UP-MUR relationship:** Bounded regression.

### PR-114-034 — Eight cutoff certifications

**Classification:** FINITE CERTIFICATE  
**Statement:** All eight recorded (E,u,w) configurations reconcile exact A1, external CS, resonant CS and physical image D.  
**Derivation / verification:** Compare the two differently organized enumerators field-for-field.  
**5UP-MUR relationship:** Independent source crosscheck.

### PR-114-035 — Groupwise rational reconciliations

**Classification:** FINITE CERTIFICATE  
**Statement:** All seven target sums of the exact d_s/(2s) agree exactly with raw CRT occupancy.  
**Derivation / verification:** Use Fraction arithmetic over modulus groups, no floating error.  
**5UP-MUR relationship:** Exact signed remainder.

### PR-114-036 — Modulus-group population

**Classification:** FINITE CERTIFICATE  
**Statement:** The aggregate contains 1,965 independently checked modulus-group rows.  
**Derivation / verification:** Count Batch_114_Grouped_Phase_Rational.csv and recompute the rational totals.  
**5UP-MUR relationship:** Period checkpoint.

### PR-114-037 — Independent local residue oracle

**Classification:** FINITE CERTIFICATE  
**Statement:** 245 sampled local CRT intervals were checked by enumerating candidate integers directly; every floor count and signed numerator agrees.  
**Derivation / verification:** B114 independent residue audit enumerates integer r, rather than using the floor as its oracle.  
**5UP-MUR relationship:** Second validation.

### PR-114-038 — Independent direct physical oracle

**Classification:** FINITE CERTIFICATE  
**Statement:** Eight physical quotient cases match the CRT method at exact retained generic/exceptional and collision counts.  
**Derivation / verification:** Direct a=q*r product enumeration with SPF factorization.  
**5UP-MUR relationship:** Track C physical owner audit.

### PR-114-039 — Six standard targets positive

**Classification:** FINITE CERTIFICATE  
**Statement:** At the collapse cutoff u†, all six standard targets E≤10,000,000 have positive external-only margins.  
**Derivation / verification:** Read the exact margin cells of the certified census.  
**5UP-MUR relationship:** Bounded Goldbach certificates.

### PR-114-040 — Stress target strict certificate

**Classification:** FINITE CERTIFICATE  
**Statement:** For E=56,000,002 at u=29,w=0, L2=150480,K=1647,A1=180849,CS_ext=32395 give M_ext=379.  
**Derivation / verification:** Integer subtraction 150480−1647−180849+32395=379.  
**5UP-MUR relationship:** Physical countercase exclusion for that input.

### PR-114-041 — Stress target complete owner credit

**Classification:** FINITE CERTIFICATE  
**Statement:** The same E,u,w has CS_res=335, physical D=148119 and full owner margin 714.  
**Derivation / verification:** Use D=A1−CS_ext−CS_res and M_phys=M_ext+335.  
**5UP-MUR relationship:** Exact anti-shield credit.

### PR-114-042 — Stress collapse-only control

**Classification:** FINITE CERTIFICATE  
**Statement:** For E=56,000,002 at u=19,w=0, M_ext=−13057 and the exact owner margin is −12722.  
**Derivation / verification:** Selected physical-cutoff census; sign refers to the sufficient lower bound, not to Goldbach primality.  
**5UP-MUR relationship:** Finite adversarial test.

### PR-114-043 — Discrepancy sign variation

**Classification:** FINITE CERTIFICATE  
**Statement:** Among the seven targets, signed global Δ is positive for E=100000 and E=2000000 and negative for the other five.  
**Derivation / verification:** Compare exact rational numerators from the certified census.  
**5UP-MUR relationship:** Density-substitution caution.

### PR-114-044 — Short-period physical dominance

**Classification:** FINITE CERTIFICATE  
**Statement:** For E=56,000,002, 332873 of 512367 generic owner pairs have physical interval length below modulus 2s.  
**Derivation / verification:** Count phase_only_pairs/generic_pairs at this target.  
**5UP-MUR relationship:** Short-window CRT obstruction.

### PR-114-045 — High-range discrepancy measured

**Classification:** FINITE CERTIFICATE  
**Statement:** For E=56,000,002 the exact raw generic occupancy is 573564, and the signed global discrepancy is approximately −386.115535.  
**Derivation / verification:** Exact group rational summation, with decimal only for display.  
**5UP-MUR relationship:** Quantitative phase clustering.

### PR-114-046 — Native V71 staged bridge

**Classification:** DEFINED METHOD / LEAN HANDOFF  
**Statement:** Map signed floor Δ and cofactor CRT root β to the accepted V71 C5 inversion and C6 signed interval transport without losing C7/C8 source/prefix masks.  
**Derivation / verification:** Formal theorem interface and dependency order are recorded in the Lean handoff.  
**5UP-MUR relationship:** V71 C8 staged host-accepted, C9 source-prepared.

### PR-114-047 — Analytic positive-margin objective

**Classification:** DEFINED METHOD / LEAN HANDOFF  
**Statement:** Derive independent L_min(E)≤L2(E), an upper bound for μ+Δ−F+R−CS_ext and explicit E0 such that their strict difference is ≥1 for every even E≥E0.  
**Derivation / verification:** This is a named research obligation, not an established universal strict estimate.  
**5UP-MUR relationship:** Track F closure.

### PR-114-048 — Finite complement and base

**Classification:** DEFINED METHOD / LEAN HANDOFF  
**Statement:** After a proved E0 is available, certify every even E∈[4,E0) with exact independent arithmetic, including E=4=2+2.  
**Derivation / verification:** Retain physical and midpoint endpoint guards.  
**5UP-MUR relationship:** Global all-even theorem delivery.

### PR-114-049 — October 16 native ledger acceptance

**Classification:** SOURCE CUSTODY  
**Statement:** The reviewed LedgerLog accepts isolated V71 C8 with 137 core axiom reports and four importing-consumer reports; V71 C9 is source-prepared for host compilation.  
**Derivation / verification:** Source registry carries exact Drive links and keeps staged versus installed distinct.  
**5UP-MUR relationship:** V70 main-chain custody preserved.

### PR-114-050 — Read-only archive and next checkpoint

**Classification:** SOURCE CUSTODY  
**Statement:** B113 archives and prior MathReview files are read-only. B114 adds new verified inputs, scripts, digest registry, and a continuation checkpoint.  
**Derivation / verification:** Hash manifests and uploaded destination metadata establish provenance.  
**5UP-MUR relationship:** ProjectReview/MathReview.

## Direct V71 and LedgerLog crossover

- [V71 C8 accepted stage and C9 plan](https://drive.google.com/file/d/1OpvosahYgk2nJv6pGebMrLdWIzPjBqcA/view): 137/137 core checks and four consumer reports; installed=false; parent V70 unchanged.
- [V71 C9 even-target handoff](https://drive.google.com/file/d/1_o0Xu2Cz_qEeAG7J_OEHpdczjXkLowa2/view): 14 bridge theorem candidates, source prepared, host compilation pending.
- [Batch 113 mathematical report](https://drive.google.com/file/d/11HoYhYWYN6UwhatKa9ql0M0DFV27yqE7/view); [theorem register](https://drive.google.com/file/d/1tRCvfZibNpOL0xti7kVgU3f_DmS8seKG/view); [audit archive](https://drive.google.com/file/d/1JSrqxjcIjJcfu7O5MoHsQb0F8RayDtDW/view).
- B114 Lean handoff to map source-preserving root, signed floor and collision definitions to accepted C5–C8 native modules.

## Continuation objectives (Batch 115)

Derive a nontrivial **aggregate** bound on Δ(E) or a phase-structured *upper bound* on μ+Δ−F+R−CS_ext. Combine it with a separately justified L_min(E) and explicit cutoff functions u(E),w(E). Seek a provable E0 such that the strict margin holds for all even E≥E0, then certify the finite complement. Preserve the V71 C9 host receipt as a distinct formal gate, and keep all existing LedgerLog and ProjectReview objects immutable.

