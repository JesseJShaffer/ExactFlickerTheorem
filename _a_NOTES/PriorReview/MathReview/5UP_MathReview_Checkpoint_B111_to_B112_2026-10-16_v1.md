# 5UP–MUR–Space — MathReview Checkpoint B111 → B112

**Date:** 2026-10-16. **Current math batch:** 111 completed arithmetic/audit and research documentation.  
**Research mode:** self-contained mathematical development, source-integrity protected.  
**Project aim:** exact unconditional Goldbach closure for all even E≥4 via physical MUR carrier positive capacity, explicit target-only cutoffs, rigorous finite complement, and staged native Lean proof.  
**Source status:** original LedgerLog and prior research reviewed before this batch; full arithmetic findings and scripts in Batch 111 reproducibility archive.

## Preserved prior theorem chain (Batches 101–110)

- B101: compensated fourth-order identity G=L₂−C_z with C_c=F3_c−F4_c and C_z≤C_c.
- B102–B104: multiplier anchor d=mqr, bounded external CRT roots, correction and partial physical-prefix capacity.
- B105–B108: cube-root long-cofactor small-prime sieve, CRT wheel, asymmetric cutoff u,w, resonance-isolated owner descriptions.
- B109: odd CRT lift, saturation onto the mirrored physical carrier, and a monotone upper capacity envelope.
- B110: owner-fiber sizes (0, 1, 2, 4), D=A₁−A₂+3N4, quadratic upper U₂=A₁−ceil(A₂/2), and four-owner multiplier CRT uniqueness.

## Batch 111 arithmetic discovery — universal to infinity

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

## Finite audit and research progress

- 512 target records with 4059 cutoff configurations; two independent implementations agree on 101,475 numerical/source fields.
- 85 stronger hybrid rows spanning 14 targets, maximum envelope reduction 47,463 positions.
- Earlier tested positive cutoff for E=1,000,000: u=3,w=0, margin +6. Earlier tested positive cutoff for E=5,000,000: u=5,w=0, margin +127.
- 500 positive cutoff-zero target certificates on the historical target population.
- Four-owner edge bound is exactly linked to Track C semiprime owner products and Track BC fourth-order capacity; strict margin uses Track F.

## LedgerLog review and concurrent Lean branch

Read the October 16 LedgerLog V71 C4 host acceptance / C5 A4.9 handoff, C3c/ C4 stage sources, complete full-path reconciliation, exact-species partition and October 13 LedgerLog2 Track C/BC handoff. The latest dated source records C4 host-accepted with 62/62 core reports and 5/5 consumer reports; C5 modular inversion source is prepared for pinned host compilation. V70 is the recorded installed receiving baseline. The Batch 111 odd-lift congruence should reuse the accepted C4 canonical cutoff and the native C5 coprime inverse and resonance predicates after receipt-based acceptance. The 62-entry catalog and per-theorem host acceptance roster remain distinctly tracked.

## Future goals and next research step

**Batch 112 — Placement-Sensitive Short/Long Edge Dispersion and Threshold Capacity Construction.** Develop an independently proved global lower estimate on short/long owner edge collisions, upper estimates on four-owner CRT configurations, and a lower bound on the signed base L₂. Construct u(E), w(E), E0 with L_min(E)>U_max(E) for every even E≥E0. Certify the finite complement, preserve E=4, and stage the full theorem chain in Lean with exact source hashes and axiom/consumer receipts.

**Operational parameters:** read-only originals, only versioned outputs; 50 numbered findings per batch; universal/conditional/bounded evidence classes; independent direct/CRT checks; local bounded runs ≤570 s and target <8 GiB RAM; checkpoint after each completed mathematical batch or major universal result in `ProjectReview/MathReview`.

**Resume:** Start from `Batch_111_Universal_Theorem_Register.md` and `Batch_111_Lean_Handoff.md`, inspect the latest dated `LedgerLog` before new mathematics, and run a focused Batch 112 analytic search for a target-only strictly positive margin.
