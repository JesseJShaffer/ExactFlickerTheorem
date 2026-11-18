# Batch 111 — Four-Owner Edge-Collision Partition and Constructive Capacity Refinement

**Project:** 5UP–MUR–Space / 5iBER.  
**Research stream:** ProjectReview mathematical Batches 101–111; canonical MathReview checkpoint issued separately.  
**Evidence:** universal arithmetic derivations to infinity, universal conditional capacity theorem, independently verified finite target/cutoff census, V71 bridge handoff.  
**Source custody:** predecessor files retained read-only; this batch publishes versioned outputs.  
**Date:** 2026-10-16.

## Executive mathematical result

For every even E≥6, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={prime q:z<q≤H}, and admissible sieve cutoffs 0≤u,w≤z, use the Batch 109/110 odd retained owner triples (q,r,s): q,s∈Q, q<r≤H, r odd; b=E−qr>0; s|b and b/s>H; gcd(r,P_u)=gcd(b,P_w)=1; and prime r on the exceptional branches s=q or s|E. A physical fiber is the set of triples sharing min(qr,E−qr).

Let A1 be the sum of fiber multiplicities, A2 the sum of choose(m,2), N4 the number of multiplicity-four fibers, and D_phys the number of nonempty fibers. Let CS count owner-description pairs with matching orientation and short-owner q, CT count pairs with matching orientation and long-owner s, and CX count pairs with opposite orientations. Put Cedge=CS+CT+CX.

For every fiber m∈{0,1,2,4}. A four-owner fiber is a full 2×2 owner rectangle. Its six unordered owner-description pairs split into two shared-short edges, two shared-long edges, and two opposite-corner diagonal pairs. A double-owner fiber contributes exactly one edge in CS, CT or CX. Summing gives

    A2 = Cedge + 2*N4,
    D_phys = A1 - Cedge + N4,
    2*N4 <= CS, 2*N4 <= CT, 4*N4 <= Cedge,
    4*N4 <= A1, 6*N4 <= A2, N4 <= U4geom(E,u).

Therefore set U4cap=min(U4geom,floor(CS/2),floor(CT/2),floor(Cedge/4),floor(A1/4),floor(A2/6)), Uedge=A1-Cedge+U4cap, U2=A1-ceil(A2/2), and U111=min(U2,Uedge). Then

    D_phys <= U111 <= U110_hybrid.

The 5UP/MUR compensated correction satisfies Cz(E)<=K(E)+D_phys with K=N_2,1^square+3*N_2,2 (Batch 109), hence

    L2(E)>K(E)+U111(E;u,w)  ==>  G(E)>0.

All formulas are arithmetic identities or inequalities for every integer in their quantified domains. Independently chosen explicit cutoff functions and global lower/upper estimates form the next uniform threshold construction.

## Exact proof method and owner geometry

The short and long owner sets of an endpoint are disjoint subsets of its at-most-two tail prime divisors. When both orientations of a physical pair have retained triples, the endpoint partitions force one choice in each direction, producing a two-owner fiber. In one orientation, the two-short-owner case uses a common small multiplier and the same exceptional resonance guard, hence the retained incidence grid is rectangular. A fiber of size four consequently comprises exactly two short-owner choices and two long-owner choices. The only collision pairs outside the common-owner edges are its two diagonal pairs. The complete pair partition gives A2=Cedge+2N4, and the prior exact physical quotient identity yields D=A1−Cedge+N4.

Two shared-short and two shared-long edges accompany every quadruple fiber, producing independent factor-of-two bounds on N4. The exact double-short geometric upper bound is inherited from the prior Batch 110 source. Taking their joint minimum gives a refined fourth-order ceiling and a monotone improvement over the prior hybrid bound. The CRT calculation uses the odd lift of r≡E q⁻¹ (mod s) together with the exact q=s and s|E resonance branches.

## Independent bounded arithmetic audit

- **512** audited even targets, carried from the inherited Batch 110 census.
- **4,059** independently reproduced sieve-cutoff records.
- **101,475** compared nonalgorithm values in exact agreement between direct owner and CRT progression implementations.
- **85** strict envelope reductions across **14** distinct even targets.
- **47,463** largest single observed upper-bound reduction; **601,232** sum of reductions over the audited rows (repeated cutoffs retained as separate observations).
- **500** positive cutoff-zero certificates in the audited target population.
- **2** cutoff records advance to positive strict margin; first positive tested cutoffs move from 5 to 3 for E=1,000,000 and from 7 to 5 for E=5,000,000.

| E | u at w=0 | CS | CT | CX | N4 | Batch 111 margin | Prior hybrid margin |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100,000 | 0 | 129 | 16 | 0 | 0 | +93 | +29 |
| 1,000,000 | 3 | 1,228 | 96 | 11 | 18 | +6 | -595 |
| 2,000,000 | 5 | 2,037 | 50 | 0 | 9 | +1091 | +774 |
| 5,000,000 | 5 | 5,094 | 138 | 7 | 26 | +127 | -868 |
| 10,000,000 | 7 | 8,732 | 42 | 3 | 9 | +3665 | +3386 |
| 56,000,002 | 86 | 24,473 | 0 | 0 | 0 | +38214 | +38214 |

**Bounded verification method:** The first implementation enumerates odd q,r products and factors the complementary endpoint by least prime factor. The second enumerates q,s CRT residue progressions, with odd lifts and independent exceptional prime support. Each applies the same explicit (u,w)-retention predicates and independently computes the edge populations. Reconciliation includes A1,A2,N4,D and the Batch 110 geometric ceiling. Both processes stay below 8 GiB PSS and within 570 seconds per run in the current computing environment.

## Mathematical relationships across 5UP–MUR–Space

**Track A:** The prime-supported CRT root lifting is a residue-fiber refinement, linked to the currently staged V71 cofactor-inversion equivalences.  
**Track B:** Exact same-prime and target-divisor resonance classes preserve proper-strike and self-prime guards.  
**Track C:** The two short and two long factor owners form a 2×2 semiprime fiber; the B111 edge partition is an exact population theorem.  
**Track BC:** The second collision moment splits into orientation and common-owner edges plus a two-diagonal four-owner correction, giving U111.  
**Track F:** The new capacity envelope yields the universal strict-margin implication for Goldbach physical carrier occupation.  
**MUR/OMC:** Each owner triple projects through min(a,E−a), preserving mirrored physical locations and complementary composite obstruction capacity.

## LedgerLog and receiving-kernel integration

The current October 16 LedgerLog review includes the **C4 62/62 host-accepted** canonical cubic-cutoff stage with five downstream consumer reports; the **C5/A4.9 cofactor modular inversion** source and theorem/path registry are prepared for pinned host compilation. These are separate source-status claims with their stated host evidence. Batch 111's modular inverse root and resonance predicates are candidates for integrating with native C5 screens. The installed baseline recorded by the current ledger handoff is V70; Batch 111's own Lean theorem declarations are supplied as staged interfaces with host acceptance to be recorded from compilation receipts.

Key ledger references:
- [C4 acceptance and C5/A4.9 handoff](https://drive.google.com/file/d/1JuLWtA8JLptywKwdJZUN1G_HD3DWGeZ0/view)
- [Full Lean path reconciliation](https://drive.google.com/file/d/1THEw94LFLuQCR_ImdTbj9EqtyOngI4xY/view)
- [Exact constructive species partition](https://drive.google.com/file/d/1lVkXKFhgkerndfnxVlGlR6fmNPBVjoa0/view)
- [LedgerLog2 Track C/BC handoff](https://drive.google.com/file/d/102lp9v4Wct0RlIeFWwQX0Y4zLAiAoRz_/view)
- [Batch 110 source report](https://drive.google.com/file/d/1NNfVxIP9dRTx0ea_tqdRHCr9SLij7hCn/view)

## Fifty source-grounded findings

### PR-111-001 — Tail prime-depth bound

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For every even E≥6 and every endpoint 0<d<E, at most two distinct primes q with z<q≤H divide d.  
**Derivation / verification:** A product of three distinct tail primes exceeds z³≥E.  
**Project relationship:** Track C LPF/PrimeEX endpoint depth.

### PR-111-002 — Short/long owner partition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For each endpoint d, S(d) and T(d) are disjoint subsets of its tail-prime support.  
**Derivation / verification:** The quotient d/p falls in exactly one of the regimes d/p≤H and d/p>H.  
**Project relationship:** Track C owner-ray partition.

### PR-111-003 — Physical pair orientation

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every retained owner triple projects onto the unordered physical pair {qr,E−qr}.  
**Derivation / verification:** Canonical physical key min(qr,E−qr) identifies the same pair under reflection.  
**Project relationship:** MUR mirrored half-carrier.

### PR-111-004 — Owner-fiber spectrum

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every retained physical owner fiber has size 0, 1, 2 or 4.  
**Derivation / verification:** Two short primes produce paired rows under the shared multiplier sieve; the exceptional prime-support rule keeps whole columns.  
**Project relationship:** B110 physical owner rigidity.

### PR-111-005 — Four-owner rectangle

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every four-owner fiber is one orientation with exactly two short-owner rows and two long-owner columns.  
**Derivation / verification:** Both orientations together contribute at most two; a four-owner fiber arises from a full 2×2 incidence rectangle.  
**Project relationship:** Track C × Track BC collision geometry.

### PR-111-006 — Horizontal edge definition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** C_S counts pairs of retained triples on one physical fiber with the same short-owner label q.  
**Derivation / verification:** Group unordered pairs of distinct triples by the common short-owner and orientation labels.  
**Project relationship:** 5UP short-factor rays.

### PR-111-007 — Vertical edge definition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** C_T counts pairs of retained triples on one physical fiber with the same long-owner label s.  
**Derivation / verification:** Group unordered pairs of distinct triples by the common long-owner and orientation labels.  
**Project relationship:** Long cofactor owner fibers.

### PR-111-008 — Opposite orientation edge definition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** C_X counts pairs of retained triples with the same physical key and opposite orientations.  
**Derivation / verification:** Partition the physical fiber by the direction of its short-anchor placement.  
**Project relationship:** MUR mirror quotient.

### PR-111-009 — Disjoint edge classes

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The three edge classes C_S, C_T, C_X are pairwise disjoint.  
**Derivation / verification:** Two distinct triples in one orientation share at most one of q or s; opposite orientations are separately labeled.  
**Project relationship:** Track BC collision partition.

### PR-111-010 — Single-fiber edge count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** A multiplicity-one physical fiber contributes zero owner-collision edges.  
**Derivation / verification:** There is exactly one retained triple in the fiber.  
**Project relationship:** First owner populations.

### PR-111-011 — Double-fiber edge count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** A multiplicity-two fiber contributes exactly one edge, in C_S, C_T or C_X.  
**Derivation / verification:** The unique unordered pair of descriptions has either a common short label, a common long label or opposite orientations.  
**Project relationship:** Track C paired incidence.

### PR-111-012 — Four-fiber edge count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** A multiplicity-four fiber contributes two C_S edges, two C_T edges and two diagonal collision pairs.  
**Derivation / verification:** A 2×2 rectangle has two rows, two columns and exactly six unordered vertex pairs.  
**Project relationship:** Fourth-order capacity.

### PR-111-013 — Single-orientation quadruple rigidity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every multiplicity-four fiber has zero C_X edges.  
**Derivation / verification:** Four-owner fibers occupy a single orientation by the short/long depth-two restriction.  
**Project relationship:** MUR anti-shield geometry.

### PR-111-014 — Second collision moment partition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** A₂=C_S+C_T+C_X+2N₄ for every admissible even E and cutoff pair.  
**Derivation / verification:** Sum the collision-pair partitions over fiber sizes 0,1,2,4.  
**Project relationship:** Track BC exact second moment.

### PR-111-015 — Edge census identity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** C_edge=C_S+C_T+C_X=A₂−2N₄.  
**Derivation / verification:** Rearrange the exact second collision-moment partition.  
**Project relationship:** Physical CRT edge ledger.

### PR-111-016 — Physical occupation identity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys=A₁−C_edge+N₄.  
**Derivation / verification:** Combine D_phys=A₁−A₂+3N₄ from Batch 110 with A₂=C_edge+2N₄.  
**Project relationship:** Track F physical occupation.

### PR-111-017 — Shared-short fourth owner ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** 2N₄≤C_S.  
**Derivation / verification:** Every four-owner rectangle contributes exactly two distinct shared-short edges.  
**Project relationship:** Track C short-owner collision budget.

### PR-111-018 — Shared-long fourth owner ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** 2N₄≤C_T.  
**Derivation / verification:** Every four-owner rectangle contributes exactly two distinct shared-long edges.  
**Project relationship:** Track C long-owner collision budget.

### PR-111-019 — Total edge fourth owner ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** 4N₄≤C_edge.  
**Derivation / verification:** Each four-owner rectangle contributes exactly four cardinal edges.  
**Project relationship:** Track BC total edge budget.

### PR-111-020 — First moment fourth owner ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** 4N₄≤A₁.  
**Derivation / verification:** Each four-owner fiber contributes four retained triples.  
**Project relationship:** 5UP incidence capacity.

### PR-111-021 — Second moment fourth owner ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** 6N₄≤A₂.  
**Derivation / verification:** Each four-owner fiber contributes six unordered owner-description pairs.  
**Project relationship:** Track BC second-moment capacity.

### PR-111-022 — Geometric fourth owner ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** N₄≤U₄geom(E,u), the Batch 110 double-short multiplier geometric count.  
**Derivation / verification:** Every four-owner fiber has a unique 3≤m<z, q₁<q₂ short-anchor source satisfying the cutoff and height conditions.  
**Project relationship:** 5UP multiplier anchors.

### PR-111-023 — Joint fourth-owner upper cap

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** N₄≤U₄cap:=min(U₄geom,⌊C_S/2⌋,⌊C_T/2⌋,⌊C_edge/4⌋,⌊A₁/4⌋,⌊A₂/6⌋).  
**Derivation / verification:** Take the minimum of the six independently established upper bounds.  
**Project relationship:** Uniform fourth-order CRT capacity.

### PR-111-024 — Edge capacity envelope

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys≤U_edge:=A₁−C_edge+U₄cap.  
**Derivation / verification:** Substitute the joint fourth-owner ceiling into the exact physical occupation identity.  
**Project relationship:** Track BC compensating geometry.

### PR-111-025 — Quadratic collision envelope

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys≤U₂:=A₁−⌈A₂/2⌉.  
**Derivation / verification:** Use the Batch 110 bounded degree-four fiber inequality.  
**Project relationship:** Second-moment occupancy.

### PR-111-026 — Combined Batch 111 envelope

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys≤U₁₁₁:=min(U₂,U_edge).  
**Derivation / verification:** Both upper envelopes bound the same exact physical occupation.  
**Project relationship:** Track BC enhanced anti-shield capacity.

### PR-111-027 — Batch 110 hybrid domination

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** U₁₁₁≤min(U₂,A₁−A₂+3U₄geom).  
**Derivation / verification:** Use A₂=C_edge+2N₄, U₄cap≤U₄geom, and N₄≤U₄geom to compare the geometric branches.  
**Project relationship:** Batch 110→111 exact refinement.

### PR-111-028 — Directional short-only ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys≤A₁−C_T−C_X−⌈C_S/2⌉.  
**Derivation / verification:** Use N₄≤⌊C_S/2⌋ in D=A₁−C_S−C_T−C_X+N₄.  
**Project relationship:** Short-ray capacity.

### PR-111-029 — Directional long-only ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys≤A₁−C_S−C_X−⌈C_T/2⌉.  
**Derivation / verification:** Use N₄≤⌊C_T/2⌋ in the same exact edge identity.  
**Project relationship:** Long-ray capacity.

### PR-111-030 — Diagonal collision identity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The population of diagonal unordered collision pairs equals 2N₄.  
**Derivation / verification:** Each full 2×2 owner rectangle has exactly two opposite-corner pairs.  
**Project relationship:** CRT four-root coincidence.

### PR-111-031 — Exact four-owner zero criterion

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** If C_T<2 or C_S<2, then N₄=0 and D_phys=A₁−C_edge.  
**Derivation / verification:** A four-owner rectangle requires at least two edges of each direction.  
**Project relationship:** Track C sparse-owner cutoff selection.

### PR-111-032 — Full-cutoff edge identity preservation

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** At a fully exact carrier, the same arithmetic edge partition and occupancy formulas hold for the exact retained owner population.  
**Derivation / verification:** Every identity is evaluated using the same cutoff-relative retained triple definition.  
**Project relationship:** Lean finite-set realization.

### PR-111-033 — CRT odd multiplier lift

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For nonresonant q,s, q≠s, s∤E, admissible odd r lie in one residue class modulo 2s.  
**Derivation / verification:** Invert q modulo s and select the unique odd lift of the residue.  
**Project relationship:** V71 C5 cofactor modular inversion connection.

### PR-111-034 — Four-owner CRT uniqueness

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For ordered tail-prime pairs A=q₁q₂,B=s₁s₂ with gcd(A,B)=1, m≡EA⁻¹ mod B with 3≤m<z<B selects at most one multiplier.  
**Derivation / verification:** Invert A modulo B and use the strict physical prefix m<B.  
**Project relationship:** Track A residue / Track C semiprime fibers.

### PR-111-035 — Improved positive-capacity implication

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement:** For all admissible even E and u,w: L₂(E)>K(E)+U₁₁₁(E;u,w) ⇒ G(E)>0.  
**Derivation / verification:** Use C_z≤K+D_phys≤K+U₁₁₁ and the exact G=L₂−C_z.  
**Project relationship:** Track F Goldbach carrier certificate.

### PR-111-036 — Constructive threshold implication

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement:** Given explicit u(E),w(E), E₀ and arithmetic bounds L_min≤L₂ and U_max≥K+U₁₁₁ with L_min>U_max for all even E≥E₀, the physical Goldbach carrier has G(E)≥1 on that domain.  
**Derivation / verification:** Chain the universally quantified lower and upper bounds with the improved conditional capacity theorem.  
**Project relationship:** Closure target / finite complement bridge.

### PR-111-037 — Inherited corpus reconfirmed

**Classification:** FINITE CERTIFICATE  
**Statement:** 512 inherited even targets have paired direct and CRT Batch 111 edge population records.  
**Derivation / verification:** Recompute odd q,r products independently from q,s CRT residue progressions.  
**Project relationship:** Finite independent cross-audit.

### PR-111-038 — Complete cutoff census agreement

**Classification:** FINITE CERTIFICATE  
**Statement:** All 4,059 paired cutoff records agree field-for-field between the two implementations.  
**Derivation / verification:** Read and compare all fields except algorithm provenance.  
**Project relationship:** Arithmetic software audit.

### PR-111-039 — Individual numeric field agreement

**Classification:** FINITE CERTIFICATE  
**Statement:** 101,475 compared nonalgorithm field values agree across the paired census.  
**Derivation / verification:** Multiply 4,059 records by the exact number of compared fields.  
**Project relationship:** Independent arithmetic data custody.

### PR-111-040 — Earlier million cutoff

**Classification:** FINITE CERTIFICATE  
**Statement:** At E=1,000,000 and w=0, new first successful tested multiplier cutoff is u=3 with margin +6.  
**Derivation / verification:** Direct and CRT counts and L₂,K values matched inherited Batch 110 sources.  
**Project relationship:** Small-wheel capacity improvement.

### PR-111-041 — Earlier five-million cutoff

**Classification:** FINITE CERTIFICATE  
**Statement:** At E=5,000,000 and w=0, new first successful tested cutoff is u=5 with margin +127.  
**Derivation / verification:** Direct and CRT counts and previous u=7 threshold comparison.  
**Project relationship:** Adaptive multiplier sieve.

### PR-111-042 — One-hundred-thousand zero wheel

**Classification:** FINITE CERTIFICATE  
**Statement:** At E=100,000 and (u,w)=(0,0), the certified margin is +93.  
**Derivation / verification:** C_S/C_T cap plus second moment reconciled against direct owner enumeration.  
**Project relationship:** Physical prefix cutoff-zero fixture.

### PR-111-043 — Improved finite rows

**Classification:** FINITE CERTIFICATE  
**Statement:** The revised upper envelope is strictly smaller on 85 of the 4,059 checked cutoff rows.  
**Derivation / verification:** Compare U111 to the archived Batch 110 hybrid bound on every matched row.  
**Project relationship:** Quantitative improvement census.

### PR-111-044 — Improved targets

**Classification:** FINITE CERTIFICATE  
**Statement:** The 85 improved records cover 14 distinct even targets.  
**Derivation / verification:** Count distinct E values among strict improvement rows.  
**Project relationship:** Cutoff optimization evidence.

### PR-111-045 — Largest bound reduction

**Classification:** FINITE CERTIFICATE  
**Statement:** The largest observed envelope reduction is 47,463 integer physical positions.  
**Derivation / verification:** Take the maximum prior_hybrid_U−new_hybrid_U over the 4,059 input rows.  
**Project relationship:** High-range placement stress.

### PR-111-046 — Zero-wheel certification retention

**Classification:** FINITE CERTIFICATE  
**Statement:** 500 of the 512 audited targets have a positive cutoff-zero Batch 111 margin.  
**Derivation / verification:** Evaluate L₂−K−U111 at u=w=0 across the specified target population.  
**Project relationship:** Finite carrier certifications.

### PR-111-047 — Positive margin flip count

**Classification:** FINITE CERTIFICATE  
**Statement:** 2 audited cutoff records gain a positive margin under the Batch 111 bound relative to the Batch 110 hybrid.  
**Derivation / verification:** Compare signs of the recorded margin fields.  
**Project relationship:** Certificate transition ledger.

### PR-111-048 — V71 C4/C5 integration handoff

**Classification:** DEFINED METHOD  
**Statement:** V71 C4 host acceptance has a 62/62 core roster; C5 cofactor inverse/resonance source is prepared in LedgerLog.  
**Derivation / verification:** Use the dated host receipt and C5 theorem/path registry; align residue-lift lemmas with actual native predicates.  
**Project relationship:** V70/V71 receiving kernel.

### PR-111-049 — Source custody and MathReview

**Classification:** SOURCE CUSTODY  
**Statement:** Original Batch 110 archived sources and October 16 LedgerLog documents are retained as read-only provenance.  
**Derivation / verification:** Record exact source paths, ids and SHA-256 hashes in package registry and release versioned outputs.  
**Project relationship:** ProjectReview/MathReview continuity.

### PR-111-050 — Next uniform analytic objective

**Classification:** DEFINED METHOD  
**Statement:** Construct target-only bounds on C_S,C_T,C_X and U₄cap and an independent lower bound on L₂ beyond an explicit E₀.  
**Derivation / verification:** Compose the short-/long-owner CRT phase restrictions with the improved positive-capacity theorem.  
**Project relationship:** Batch 112 research roadmap.


## Next mathematical milestone — Batch 112

**Working title:** Placement-Sensitive Short/Long Edge Dispersion and Threshold Capacity Construction.

**Theorem target:** Construct explicit target-only cutoffs u(E),w(E), an E0, a provable lower bound L_min(E)≤L2(E) and an explicit CRT/owner upper estimate U_max(E)≥K(E)+U111(E;u(E),w(E)) with L_min(E)>U_max(E) for every even E≥E0. Integrate the certified interval 4≤E<E0 and the E=4 base case. The proof development should prioritize uniform lower bounds on shared-owner edge collisions and upper bounds on four-owner CRT intersections with exact resonance handling.

**Implementation:** Lean stages should formalize the three disjoint edge classes; the 2×2 rectangle shape; A2=Cedge+2N4; the two directional N4 ceilings; the improved U111 envelope; the strict positive-margin implication; and the final target-only cutoff theorem. Run host compilation with per-theorem axiom reports and actual downstream consumer.

**Source manifest:** `Batch_111_Source_Registry.json`, two independently generated census CSV files, independent audit JSON, source program, and the read-only Batch 110 input snapshots in the attached reproducibility ZIP.
