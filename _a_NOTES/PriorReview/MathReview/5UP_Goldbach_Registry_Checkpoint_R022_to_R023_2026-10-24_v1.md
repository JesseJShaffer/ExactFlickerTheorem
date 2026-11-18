# R022 → R023 checkpoint: coupled CRT fivefold cofactor correction

**R022 parent:** R021 SHA-256 `e912d78e31cab0f404fc6e428a3e095ae3a69e09585d842a3476b866d566ef61`.
**R022 full registry:** 634 theorem records, 611 unchanged parent objects + 23 appended; 134 sources, 129 unchanged parent objects + 5 new. Verify final registry hash from `R022_Registry_Integrity.json` and the ZIP manifest before R023.

## Proven elementary mathematics

Let `E=2M`, cubic cutoff z, active primes r≤z with r∤E. R021 source/cofactor gap is `S−U=C2+LA+LB`, where LA is prime-source sixfold error and LB upper semiprime fivefold error. For each fivefold active product d≤M and ordered smaller prime p>z, every corresponding upper semiprime p*q has q in the physical interval `max(p,ceil(M/p))≤q≤floor((E−3)/p)` and satisfies `q≡E*inv(p,d) (mod d)`. As q is odd, the solution is an arithmetic progression modulo `2d`. The exact count of **all odd integer slots** is an upper to the fifth prime-semiprime moment. Excluding slots divisible by any fixed wheel prime r≤z retains a valid, potentially sharper upper:

`0≤LB≤B5≤H5wheel≤H5raw`, `0≤LA≤H6raw`.

For any explicit smaller prime-factor cutoff K≥z, `LB_K=Σ_{p≤K,b=pq in B,m(b)≥5}choose(m(b)−1,4)` is a genuine partial upper-semiprime cofactor loss and increases with K. This uses p,q primality and complementary divisibility only, with **no lower-endpoint primality/witness filter**. Hence

`C22(E,K)=C2(E)+LB_K ≤ S−U ≤ C2(E)+H6raw(E)+H5wheel(E)`, and strict `C22>0` certifies Goldbach for that target.

The complete K catalogue is used only for bounded audit and exact-loss verification. It is not a global all-even positive-margin theorem.

## Finite primary + independent evidence

- Primary: 113 targets up to 1,200,000; 113/113 C22 positive, 4 target improvements over C2; complete upper envelopes and source sixfold checks passed.
- Independent: 15 targets via separate SPF sieve and direct odd-q divisibility; each raw/screened CRT envelope, fifth moment and restricted prime-factor credit matched.
- K monotonic: four larger targets, 24 cutoff checkpoints; full catalog recovers exact upper-semiprime fivefold loss as a correctness audit.
- E=1,000,000: z=100, C2=3728, H5raw=109, H5wheel(3,5,7)=101, exact LB=66, K=150 restricted LB_K=13, C22=3741, S−U=3794, LA=0.

## Source and Lean status

No new Lean compiler/host proof acceptance in R022. Native BC15/BC16 first-tail-owner cells are not automatically raw cofactor p,q slots: parity, square threshold, self prime and earlier owner exclusions need a source-exact typed bridge. Latest inspected KernelReview NL06C / original S02-11L remains read-only source evidence, separate from acceptance.

## R023 priority

1. Seek a quantitatively useful **uniform** one-sided bound on the *coupled* prime-source/rough-semiprime CRT phase moment difference, sufficient for C22(E,K(E))>0 beyond explicit threshold.
2. Use the exact phase intervals to separate sparse/singleton moduli d from small-conductor moduli requiring quantitative prime-in-AP information; avoid claiming all d admit classical unrestricted PNT-in-AP.
3. Study richer small-wheel sieve for cofactor q to tighten H5wheel and bound source A6 error; prove asymptotic error below the R020C leading main term **before** claiming closure.
4. Compile the staged native CRT-cofactor lemma against pinned FiberSpace/Mathlib; connect BC15/BC16 typed base survivor and first-owner carriers with exact self edges, output complete `#print axioms` and source manifest.
5. Preserve append-only R001–R022 registry. A universally positive lower inequality or explicit mathematical countercase is the desired R023 outcome; if open, record the exact missing estimate, not a tautology.

**Strong Goldbach all-even status: OPEN.**
