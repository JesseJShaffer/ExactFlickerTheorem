# R026 — Pivot-Paired Conductor Tail Cancellation: Mathematical / Lean Handoff

**Parent:** immutable R025 SHA-256 `ce52cc44b2202d4049608eec06586743c6407430890e68942c60e609a4bfbe19`. **R026 new mathematics:** signed tail involution, a tighter capacity charge, physical CRT-slot envelope, explicit cutoff-monotonicity correction, and independent arithmetic validation. **Host status:** Lean staged, not host compiled; no source or kernel overwritten.

## 1. Physical types / guards

Write E=2M≥6; z=floor(cuberoot(E)); A={odd prime a:z<a≤M}; B={odd upper rough semiprimes b=pq with z<p≤q, M≤b≤E−3}. Active primes are odd r≤z with r∤E. The R025 integers A_d and B_d count separately the source a and cofactor b satisfying d|(E−a), respectively d|(E−b), with d squarefree on the active wheel. The R020C prime-self corrections s and u are retained exactly. A Goldbach pair test occurs in **none** of the certificate providers.

## 2. The pivotal exact identity

For either site n=E−a or n=E−b, let g=∏_{r active,r|n}r. When g=1, the high sum is zero. When g>1, choose the smallest active prime r|g, and write all squarefree d|g uniquely as e or re, with e|g/r. Since μ(re)=−μ(e), each pair's terms cancel if e>D. Both are excluded if re≤D. The remaining case is e≤D<re. Thus

\[
\sum_{\substack{d\mid g\\d>D}}\mu(d)
=-\sum_{\substack{e\mid g/r\\D/r<e\le D}}\mu(e).
\]

This holds for every integer D≥1; products need no probabilistic assumption or prime-in-progression estimate.

For an individual source a, the high-tail signed value is `P_A(a)−N_A(a)`, where N counts band divisors with μ(e)=+1, and P with μ(e)=−1. Hence the source-tail value is at least −N_A(a). For an upper cofactor b the signed tail is also P_B−N_B, so it is at most +P_B(b).

Define H26(E,D)=Σ_{a∈A}N_A(a)+Σ_{b∈B}P_B(b). The injection e↦re identifies every counted harmful boundary term with a distinct harmful original R025 high conductor **on that site**, proving

\[
0\le H_{26}(E,D)\le H_{25}(E,D),\quad
L_{25}(E,D)\le L_{26}(E,D)
=V_D(E)-H_{26}(E,D)+s(E)-u(E)\le S_z(E)-U_z(E)\le G(E).
\]

The exact remaining difference equals the sum of omitted favorable source P_A and cofactor N_B boundary units.

## 3. Numerical evidence and independent replay

- Primary: 216 even targets, 1,268 cutoff configurations. At D=z², R025 was positive on 211 and R026 is positive on all 216. R026 strictly improves 171 cutoff configurations. All sitewise tail reconstructions and global inequalities checked.
- Independent SPF: 31 even targets and 170 cutoff configurations, including E=6,006,002. Separate upper-semiprime values were enumerated as odd physical positions and accepted by SPF least-factor/prime-quotient conditions; all compared primary fields match.
- E=1,000,000,D=10,000: harmful charge 2,869→1,038; certificate +978→+2,809; exact source-capacity margin +3,794.
- E=6,006,002,D=32,761: harmful charge 25,340→7,623; certificate −12,098→+5,619; exact margin +13,749.
- Source-only/capacity-only odd integer progression slot envelope: 12 validations, all rigorous upper bounds, but at E=6,006,002,D=z² envelope 97,514 vs filtered charge 7,623. Quantitative conductor estimates need prime/rough-semiprime restrictions to become strong enough asymptotically.

## 4. Cutoff monotonicity boundary

R025 L25 is monotone in conductor D. R026 L26 can decrease when a newly admitted signed conductor has an unfavorable sign before a larger cancelling term appears. An explicit **global** example: E=128, L26(D=4)=3 and L26(D=5)=1, while the true signed source-capacity margin is 3. A physical prime-source site E=502, a=157 prime, E−a=345 has active hits r=3 and 5 and individual source lower 0 at D=3 and −1 at D=5.

The finite monotone envelope `max{L26(E,d):d∈T, d≤D}` for a fixed finite candidate cutoff set T remains a valid lower bound and is monotone. Its definition does not turn finite positivity into a universal positivity theorem.

## 5. R027 analytic target

Produce explicit D(E), preferably z(E)², and uniformly valid **prime-filtered** upper estimates for the first-pivot joint conductor bad cells. For a given pivot r and coprime band divisor e, an eligible source/cofactor must occupy the CRT progression re|E−a or re|E−b with additional exclusion of earlier active pivot primes. The integer progression-slot envelope is proven but too large. Required next stage: control the net signed source–semiprime conductors with actual prime-source and rough-semiprime arithmetic, using no assumption that the distribution of primes is independent of the E-dependent primorial wheel. Establish L26(E,D(E))>0 for all even E≥E0, then certify E<E0.

## 6. Lean source staging

`5UP_R026_Pivot_Conductor_Adapter_Draft.lean` defines band predicates and verifies the elementary integer-order lemmas, with explicit obligations for the divisor involution, squarefree Möbius parity, native BC15/BC16 source/cofactor type transport, exact prime-self corrections, and #print axioms. `lake`/`lean` unavailable in the current runtime; R026 compilation and host acceptance remain pending. Do not install uncompiled source into the main kernel.
