# Goldbach change log for the fixed greatest-prime-factor run

**21 November 2026 · ExactFlickerTheorem · G6 remains ranked third**

The run extended the project's Lean proof from **12,612,598** through **13,273,258** inclusive. For all 330,330 even targets in the added band, Lean certifies a prime input \(a\) and primes \(q<r\) with \(E=a+qr\), \(r^2>E\), and \(E-r\) prime. The same greatest prime factor (GPF) \(r\) gives the pair \(r+(E-r)\). Each even rail contributes 55,055 targets. The reviewed sources and numerical ledgers are in revision `dfe3366` on `ClosingStep08`. [Band theorem](../Goldbach/Research/ProofPathChecks/GreatestFactorTransferBand.lean#L59) · [Contiguous prefix](../Goldbach/Research/ProofPathChecks/GreatestFactorTransferBand.lean#L88)

## Lean changes in the run

| Research module | Public theorems | What the run added |
|---|---:|---|
| [CoherentTransferStages](../Goldbach/Research/ProofPathChecks/CoherentTransferStages.lean) | 7 | Follows the original prime input and the same reflected factor through every promotion, with the FTDM quotient, slot, signed pulse and square-onset guard. |
| [TransferReturnCounts](../Goldbach/Research/ProofPathChecks/TransferReturnCounts.lean) | 11 | Counts each branch and their intersection through a complete chain of promotions. The correction counts shifts restored before a source reaches its square. |
| [SplitOwnerFamilies](../Goldbach/Research/ProofPathChecks/SplitOwnerFamilies.lean) | 2 | Constructs arbitrarily large rows on each even rail where 11 strikes \(E-q\), 13 strikes \(E-r\), and the two sets of strikes are disjoint. A factor choice at every individual source can therefore fail on that row. |
| [GreatestFactorOwnerConcentration](../Goldbach/Research/ProofPathChecks/GreatestFactorOwnerConcentration.lean) | 4 | Bounds the rows sharing a GPF by their eligible prime cofactors, classifies both source-3 pools, and gives a conditional alternative between a pair and concentrated least-prime-factor (LPF) losses. |
| [GreatestFactorTransferBand](../Goldbach/Research/ProofPathChecks/GreatestFactorTransferBand.lean) | 4 | Checks the full band \(12{,}612{,}600\le E<13{,}273{,}260\) with \(11\le q\le67\) and \(3644\le r\le5077\), then joins it to the preceding prefix. The ceiling 5,077 was selected experimentally and verified by kernel reduction. |

## Findings from the review

- The initial audit counted 27 public theorems. The final source also contains `source_three_pools`, bringing the count to **28**. For rows with \(a,q>3\), both branches clear source 3 on rails 0 and 6. Exactly one clears on rails 4 and 10. On rails 2 and 8 both clear precisely when \(q\equiv1\bmod3\). These statements count original addresses. [Finite pool theorem](../Goldbach/Research/ProofPathChecks/GreatestFactorOwnerConcentration.lean#L48)
- Corrected the machine-readable research maximum from 11,999,998 to 13,273,258 and the midpoint maximum from 5,999,999 to 6,636,629. Updated G6's band in the scoreboard and the current capstone in both specification versions. The written cofactor estimate now states why its hypothesis \(q\nmid E\) holds on these rows. The all-even implication still requires a witness at every residual \(M\ge6{,}636{,}630\). The written large-target concentration argument has no verified numerical threshold connecting it to the finite band. [Hypothesis tracker](Outstanding_Hypotheses_Tracker.json) · [All-even implication](../Goldbach/Research/ProofPathChecks/GreatestFactorTransferBand.lean#L97) · [Concentration argument](Goldbach_Spec_sheet_v02.md#what-a-failure-would-require-of-the-smaller-owners)
- Clarified the direct-pair column in the Python log. It counts odd prime inputs \(a\nmid E\). For example, at 60,094 the pooled window reports zero direct pairs on that carrier. The full receiver also has the prime diagonal \(30{,}047+30{,}047\). [Window definitions and example](Goldbach_Python_Research_Log.md#fixed-factor-replay-and-large-gpf-transfers) · [Full receiver membership](../Goldbach/Research/ForwardBitmapStepping.lean#L90)

## Point for external review

Write \(E=2M\). A residual midpoint has \(M\ge4\) with both \(M\) and \(2M-3\) composite, so the diagonal and the prime seed 3 have already been disposed of. For an arbitrary such target beyond the prefix, can the FTDM placements force one fixed reflected factor to clear every remaining square source? The precise alternative to inspect is `pair_or_heavy_mass`. It identifies the upper LPFs shared by many distinct GPFs. An upper bound on their reciprocal sum at the prescribed target, under the theorem's supply hypothesis, would exclude that alternative. An eventual estimate would also need a starting range that connects to the verified prefix. [Residual midpoint definition](../LimitsAndBounds/Shield_AntiShield/AntiShieldCountercaseCover.lean#L16) · [Finite alternative and hypotheses](../Goldbach/Research/ProofPathChecks/GreatestFactorOwnerConcentration.lean#L123) · [Written family criterion](Goldbach_Spec_sheet_v02.md#what-a-failure-would-require-of-the-smaller-owners)

## Verification

The saved verification rebuilt 149 of the 150 project modules in the import closure with pinned Lean 4.36.0. The earlier `Goldbach.OtherLocalLawsAndLimits` dependency came from the pinned release and matched the source in this revision byte for byte. All five reviewed modules compiled with warnings treated as errors. The standalone kernel checker replayed each module. The axiom report for the 28 public theorems contains only `propext`, `Classical.choice` and `Quot.sound`. The saved receipt includes every theorem name, the native FTDM output and the three CSV hashes. [Kernel replay and axiom reports](Build_Audits/Goldbach_Fixed_GPF_Kernel_Replay_2026-11-21.txt)

A separate sieve and trial factorization reproduced all 360 physical window records at 90 targets and all 24 frontier records. Checking the source-3 sets on disjoint input windows gave 9,691 eligible rows. Of the 6,006 labeled translations tested at the full square cutoff, 2,198 allow a factor choice at each source and 1,068 retain one factor throughout. An independent bit-vector intersection also recovered every target in the contiguous band and all six archived examples. [Python producer](Build_Audits/audit_goldbach_coherent_gpf.py) · [Window ledger](Build_Audits/Goldbach_Coherent_GPF_Windows_2026-11-21.csv) · [Frontier ledger](Build_Audits/Goldbach_Coherent_GPF_Stages_2026-11-21.csv) · [Band ledger](Build_Audits/Goldbach_Coherent_GPF_Band_2026-11-21.csv) · [Per-rail counts and method](Goldbach_Python_Research_Log.md#independent-replay-and-source-3-on-the-six-rails)

The checked-in Python producer regenerated all three CSV files byte for byte, both with and without the native Lean receiver. The native replay checked 108 FTDM endpoint records and 558 signed band samples. The producer also passed 18 exact rational sieve controls and four prime-seed controls. The independent replay uses only the Python standard library. For a standalone numerical review, place the script and the three CSVs in the same directory. From `ExactFlickerTheorem` run `python3 -B Tracking/Build_Audits/review_goldbach_fixed_gpf.py`. [Independent verifier](Build_Audits/review_goldbach_fixed_gpf.py) · [Producer command and run log](Goldbach_Python_Research_Log.md#fixed-factor-replay-and-large-gpf-transfers)

To replay the five modules in a checkout with the pinned Lake dependencies, run from `ExactFlickerTheorem`.

~~~sh
set -e
for name in CoherentTransferStages TransferReturnCounts SplitOwnerFamilies GreatestFactorOwnerConcentration GreatestFactorTransferBand
do
  module="Goldbach.Research.ProofPathChecks.$name"
  lake build "+$module:olean"
  lake env leanchecker -v "$module"
done
~~~
