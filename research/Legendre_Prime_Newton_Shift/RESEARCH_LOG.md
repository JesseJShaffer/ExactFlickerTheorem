# Prime-source Newton shifts in a Legendre shell

2026-12-02. Tier C Python research. The predictor uses the Run 14B W3 division pulses and physical FTDM wave coordinates. It starts from prime sources and earlier cofactors. A second W3 raster runs after prediction and checks the complete prime address sets in the current and following shells.

## Worked example

Take source prime 11 and shell index 97. The open window (9409, 9604) has 194 integer addresses and 97 odd addresses. The odd cofactors on the 11 row are 857, 859, …, 873. Exactly one carries another 11 pulse, at 869 = 11 × 79. Raising the exponent at fixed precursor 79 sends 869 to 9559 = 11² × 79, a displacement of 11(11−1)79 = 8690. The repeated prime is the smaller factor. Selecting only repeated greatest prime factors would miss it.

| Row | Odd-address stride | First offset from 9409 | First offset from 9604 | Hits in the two shells |
| --- | ---: | ---: | ---: | --- |
| 11 divides n | 22 | 18 | 21 | 9 and 8 |
| 11² divides n | 242 | 150 | 197 | 1 and 0 |

The row keeps its stride as the shell origin advances by 195. The next odd multiple of 121 is 9801, exactly the excluded upper square. Raising the exponent multiplies the physical stride by 11. On an individual Mod-12 prime rail the compatible progression has period 12 × 11ᵉ.

## The two shifts

Write L = S², U = (S+1)²−1, and z = ⌊√S⌋. The offsets are 1 through 2S. For odd p the threshold pulse pᵉ dividing n on odd addresses has period D = 2pᵉ. Its first offset is j = 1 + ((pᵉ−L−1) mod D). In the next shell the first offset is

    j′ = 1 + ((j − (2S+1) − 1) mod D).

Clip its copies at the new width 2S+2. To select exact depth e, remove the depth e+1 row. Exact Species adds the precursor restrictions. When p = S+1 is a new odd prime source, its first proper odd multiple in the new open shell is p(p+2) = (p+1)²−1, the last integer address. When the head grows by a prime, screen that source in the new head. We validated 55,877 existing source-power phase transitions and every predicted next-shell prime address, including 88 square-cutoff source births and five head promotions. [Square shell and Pven theorem](../../LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean) · [Fixed-base progression and power step](../../LimitsAndBounds/GPFownershipRules.lean) · [Power-tail geometry](../../Goldbach/Research/PairedContinuation/LegendreShellPowerTail.lean)

## Exact species generation and a cheaper lower bound

For S ≥ 25 let T contain the odd shell addresses clearing every prime through z. Every shell prime belongs to T. The full composite-owner cutoff is S. Since U < (z+1)⁴, each composite in T has at most three prime factors counted with multiplicity. The open shell contains no perfect squares.

1. For two factors write n = pv with p < v. Necessarily z < p ≤ S < v. The exact semiprime count N₂ is the sum over these source primes p of π(⌊U/p⌋) − π(⌊L/p⌋). Both arguments lie below L. The predictor obtains these cofactor classifications by square-cutoff pulses on earlier addresses.
2. For three factors fix the two smallest primes z < p ≤ q. Only p³ ≤ U and q² ≤ U/p are eligible. Since pq > S, the odd-multiple stride 2pq exceeds the window width. The sole candidate last cofactor r is the first odd integer greater than ⌊L/(pq)⌋. Retain the offer if r ≥ q and pqr ≤ U.
3. Charging every such offer gives the all-offer floor. Keeping just r on the four prime rails 1, 5, 7, 11 modulo 12 gives the four-rail debit A₁₂. Intersecting with the full head gives the exact debit. Indeed a composite r on that carrier would have at least two factors greater than z, forcing pqr ≥ (z+1)⁴. Ordered factors give the distinct triprime, repeated-prime and pure-cube species without a primality query on r. The independently generated square rows agree exactly with the last two classes.

For every S ≥ 25 this gives the lower bound

    π(U) − π(L) ≥ |T| − N₂(S) − A₁₂(S).

The right side uses earlier prime information, local quotient intervals, and the four rails. The full-head debit gives equality. Strict positivity of the cheaper expression for every sufficiently large S, together with a finite prefix, would suffice for Legendre. If that expression reaches zero, the more selective full-head test still applies. [Three-factor and cofactor kernel](../../Goldbach/Research/PairedContinuation/Batch23LegendreConstructiveCofactorAndParityFloor.lean) · [Mixed triprime ceiling](../../Goldbach/Research/PairedContinuation/Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean)

## Finite results

We tested every S from 25 through 512 and S = 1000, 2000, 5000, 10000. The four-rail lower bound was positive in all 492 shells. Its minimum was 7 at S = 26. Both shell address sets and the current-shell species counts matched the independent replay. The repeated column counts p²q with distinct primes, in either factor order.

| S | Head survivors | Distinct semiprimes | Distinct triprimes | Repeated | Cubes | All-offer floor | Four-rail floor | Exact primes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 97 | 44 | 19 | 2 | 1 | 0 | 20 | 22 | 22 |
| 100 | 46 | 18 | 3 | 2 | 0 | 22 | 22 | 23 |
| 500 | 171 | 88 | 9 | 3 | 0 | 58 | 69 | 71 |
| 1000 | 309 | 142 | 12 | 3 | 0 | 126 | 140 | 152 |
| 2000 | 566 | 266 | 29 | 4 | 0 | 192 | 224 | 267 |
| 5000 | 1297 | 605 | 75 | 4 | 0 | 389 | 488 | 613 |
| 10000 | 2408 | 1164 | 159 | 4 | 0 | 678 | 858 | 1081 |

At S = 10000 the four-rail debit admits 386 three-factor offers. The full head leaves 163. The largest queried earlier cofactor was 990297, below the lower square 100000000. Run 16B's paired-discrepancy method gave 635. The new floor of 858 uses exact earlier semiprime-cofactor information. This difference in inputs matters when considering an all-shell proof. [Run 16B findings](../Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/findings_r16b_c2flexp_scaleinv_rmhb_discrete.md)

## Cross-check of Run 16B feedback

- **Jensen.** The exponent fits around 0.28 cover indices 9 through 33. They cannot establish an all-index asymptotic or divergence of the recurrence series Σ1/aⱼ. There is an independent route to determinacy for the positive half-line measures. The theta decay estimate in the receipt gives finite exponential moments Cₜ for every t > 0, hence M₂ⱼ ≤ Cₜ(2j)!/t²ʲ and the moment Carleman sum diverges. All-degree Jensen positivity remains a separate question.
- **Shell transfer.** The density-matched control passed both gates in 30 of 37 shell/dimension settings for each basis. The pattern is consistent with finite-sample effects. A square-root scaling law or a unique explanation for the failures would need an independent estimate.
- **Goldbach.** The increasing +2 witness-exit result already has a Lean theorem. An odd address a can exit at E = 8a, when its old complement 7a is composite. The +4 counterexample concerns an actual prime pair. The three zero-hit targets in the feedback are divisible by 31. [Core-exit diode](../../Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean)
- **Legendre.** The six reported floors and the paired/unpaired comparisons match the receipt. The actual floor-to-prime-count fractions range from 57.7% to 69.6%. Run 16B checked greatest-prime-factor gaps after reconstructing factors of struck rows. Its paired Cauchy–Schwarz floor did not use those gaps. This experiment generates the address offers prospectively. [Earlier probe](../Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/probe_r16b_c2flexp_scaleinv_rmhb_discrete.py)

## Reproduction

Two fresh executions produced identical JSON bytes. The canonical results SHA-256 is **767d1f4b406c3fc30265d089a4b5abdc79d04b127d95a7b029d35c5efa8f3191**. The file SHA-256 is **059a9b0b786c42defede94687fa3f5236619831ae3d2d6e58ab63c2a8268d003**. The EFT audit reported zero violations.

From the ExactFlickerTheorem root, run

~~~bash
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B research/Legendre_Prime_Newton_Shift/probe_prime_newton_shift.py
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Legendre_Prime_Newton_Shift --mode eft --json
~~~

[Probe](probe_prime_newton_shift.py) · [Per-shell receipt](receipt_prime_newton_shift.json)
