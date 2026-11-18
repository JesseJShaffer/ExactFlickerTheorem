# R026 → R027 Checkpoint — Prime-Filtered Joint Conductor Uniformity

**R026:** 737 total theorem records (713 immutable R025 +24), 155 sources (149 immutable +6), 1,618 DAG dependency links. Parent R025 SHA256 `ce52cc44b2202d4049608eec06586743c6407430890e68942c60e609a4bfbe19`. Full R019C–R026 integrity and tamper checks accompany the archive.

## New universal result

At an endpoint n, let g be the squarefree product of active r≤z that divide n. Choose a pivot r|g. The Mobius high-tail divisors `d>D` pair by toggling r; only e|g/r satisfying `D/r<e≤D` contribute, with exact high-tail value `−Σ μ(e)`. A source-site lower charge keeps μ(e)=+1; an upper-rough-semiprime-site upper charge keeps μ(e)=−1. The resulting combined H26 satisfies `0≤H26≤H25`, giving

`L25(E,D)≤L26(E,D)=V_D−H26+s−u≤S_z−U_z≤G(E)`.

The signed discrepancy remaining from L26 is exactly the omitted favorable boundary populations, both nonnegative.

## Independent bounded results

- 216 even targets; 1,268 cutoff policies; 216/216 z² certificates positive (R025 had 211/216); 171 cutoff policies improved.
- Independent SPF 31 targets / 170 policies through E=6,006,002 matched source counts, cofactor counts, Mobius high-tail involution and signed full margins.
- At E=6,006,002,z=181,D=32,761: charge drops 25,340→7,623, L25=−12,098→L26=+5,619, while exact margin +13,749.
- At E=1,000,000,z=100,D=10,000: L25 +978→L26 +2,809; exact +3,794.
- Bare integer CRT-slot upper 97,514 at E6,006,002 vs filtered 7,623: a numeric example of the missing prime-source/cofactor distribution input.

## Important counterexample and guards

**R026 cutoff L26 is not monotone:** E=128, L26(D4)=3>L26(D5)=1. R025 L25 remains monotone. A finite running maximum of individually proved R026 bounds can be used as an explicitly monotone alternate provider. For D≥M the upper cofactor boundary vanishes, while the source boundary may persist; the source completion threshold remains D≥E−z−1.

## R027 priority

1. Prove prime-filtered upper estimates for `N_A(r,e)` and `P_B(r,e)` along each first-pivot CRT progression. Use physically clipped intervals, r|n, first-pivot constraints and cubic rough-semiprime factorization.
2. Assemble these into an explicit **uniform** upper bound for H26(E,z²) which is less than V_{z²}(E)+s(E)−u(E) for all sufficiently large even E. Bare odd-integer progression capacity is too weak in the tested large examples.
3. Compare conductor bands by modulus and source/cofactor species, exploiting sparse singleton upper-modulus regimes and the complete semiprime cofactor cubic sieve.
4. Independently certify the finite base once a proven threshold is available. Preserve negative cutoff policies as counterexamples to overstrong intermediate estimates.
5. Compile the R026 pivot-involution and typed BC15/BC16 carrier bridge in isolated Lean, retaining pinned original kernel and source files. Audit #print axioms and build receipts.
6. Append only R027 theorem registry, tests, manifest, developer handoff and checkpoint; retain R026 SHA lineage.

**Status:** R026 universal one-sided bound derived and independently tested; all-even Goldbach strict-margin theorem remains OPEN.
