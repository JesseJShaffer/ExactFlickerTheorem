# Phase 3 research log — 2026-12-05

## Carrier and theorem scope

The physical shell is `I_N=(N²,N²+2N]`. The late cofactor row at index `j≥2` is `q` with `N²<jq≤N²+2N`; its actual fourth-root head is based on `B_j=⌊(N²+2N)/j⌋`. The next prime `u` after the cleared head `z` supplies the exact condition `B_j<u⁴`. `actualProperSources q` is the native prime-divisor support filtered by `p²≤q`. It retains the quotient rather than using `p²≤jq`.

`PhaseThreeGeodeFaces.lean` proves `Ω(q)<4` on this carrier, the proper-source equality for every three-prime product below `u⁴`, and the rank-one cases for semiprimes, squares and cubes. Repeated and squarefree triprimes have ranks two and three. The actual finite-carrier identity is

`3K + 3M1 = 3M0 + 2M2 + Qrank2`,

where `Qrank2` counts rows with exactly two proper sources. The forward repeated-triprime direction is in `PhaseThreeGeodeFaces.lean`. A subsequent standalone [rank-two converse](PhaseThreeRankTwoSpecies.lean) proves that any rank-two row under the same fourth-root hypotheses is `p²r` for distinct primes. It compiled with `lake -d research/LegendreLMT env lean -DwarningAsError=true`, but **was not yet registered as a default Lake target, added to `AxiomAudit.lean`, or replayed with `leanchecker` when work paused**. The explicit iff and the finite-sum rewrite from `Qrank2` to `Qsq` remain to be packaged. The abstract row identity does not delete physical triple intersections. The two actual windows `[239,325]` and `[329,415]` are rechecked by `check_pairwise_discrepancy.py`: both have `(M0,M1,M2)=(30,18,3)`, while `(Qsq,K)=(3,15)` and `(0,14)`. The Lean numeric equality currently proves the arithmetic difference using these counts; it does not kernel-evaluate the windows.

The small-square source bound `≤⌊2N/p²⌋+1` is proved on the exact clipped shell and summed over any finite source bank. The fixed-cofactor `p²t` uniqueness is proved for every `t>0`, with no `N^(2/3)` hypothesis. An all-shell bound of `Oβ(N^(1−β/4)+N^(2/3))` is present in the read-only Saito derivation; the aggregate exponent estimate is **not** a Lean theorem in this workbench. The weighted and unweighted MUR cubic identity and the ternary/mixed Geode coefficients 24/16 are proved as polynomial identities.

## Shared-residue and block receiver

`PhaseThreeSharedResidue.lean` proves CRT residue existence, affine conditional faces, min-after-gluing versus sum-of-minima, a strict incompatible-mod-13 example, and insertion into the existing rational prefix-price dual. The new midpoint-centered rational tail bound uses a balanced divisor mass and each actual fractional-part range. Density-two capacity gives `|f−1|≤1`, a finite physical-cell residual estimate, block endpoints `L=(λ−1)−(λ+1)e`, `U=(λ−1)+(λ+1)e`, the native debit `L−ηU`, and conditional mass-to-shell-fraction formulas.

`check_shared_residue_gluing.py` reads our local 17# bank receipt and preserves all 510510 physical residues. It finds strict improvement over **independent component minima**, including components 13, 91, 143 on the shared mod-13 face. The existing `JointPrefixEnvelope` input already uses the **exact full-period minimum**, so this replay gives zero additional improvement to its recorded 1.035 net ratio. A coupled prime-phase restriction or a different admissible bank is required to improve that particular dual. The read-only Saito v3 sparse-bank result at fixed ratios 1.00101/1.00190 is a separate block theorem; neither result locates a prime on every prescribed shell.

## Pairwise wall

`PhaseThreePairwiseBridge.lean` proves the exact source-outer first- and second-moment swaps and their combined integer-scaled `3M0−3M1+2M2` identity, retaining the physical `j,q` carrier. It proves zero-mean complete-wave subtraction, arbitrary clipped partition, late single-fibre degeneracy for `q>2N`, and the all-phase variance inequality `W D(s)²≤(W−1)ΣD(t)²`. The conductor-energy theorem is an exact rank-one residue decomposition with an integer Möbius-weight parameter. It is an identity, not a bound. Conductor-six `B6` four-class values, zero mean, crest recovery and mass identity are also proved. The eight reported mod-144 square-one parent classes have Lean-checked lift counts of two or zero modulo 1728. Exhaustiveness of those eight parents and the all-depth lift theorem remain outside this module.

`check_pairwise_discrepancy.py` replays exact fourth-root owner pairs with native factorization and physical `(wave,slot,cofactor,remainder)` records on shells `N=1000,2000,4000`. Their signed pair totals are `−5,−14,−9`; scale-band signs vary. A fixed late quotient can contribute at most one physical cofactor address, so complete-period cancellation cannot be assigned separately to each such fibre. The experiment gives no monotone integrated-energy or all-shell cancellation theorem.

The sharp remaining algebraic obligation is a **uniform bound on the coupled physical signed expression** `Σ_j a_j[(M0,j−M1,j+(2/3)M2,j) log(U/j)−|J_j|]`, after the proved repeated-square correction is inserted with its actual head and weight. A bound on each independent residue or each single quotient cannot substitute for a common-phase inequality. This is the gap between the current exact accounting and Legendre's conjecture.

## Final verification

- New JSON receipts: `receipt_shared_residue_gluing.json`, `receipt_pairwise_discrepancy.json`; both reproduced byte for byte in two fresh interpreters. `receipt_joint_prefix.json` was likewise reproduced before this phase.
- All new scripts retain exact integer/rational sign decisions and native-operator receipt counters.
- `lake -d research/LegendreLMT build --wfail` succeeded with 5599 jobs. `leanchecker` succeeded separately on all three Phase 3 modules. The warning-as-error axiom audit succeeded; 161 registered theorems depend only on Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms. The EFT research audit passed with zero violations. Each new Lean module has fewer than 400 lines and zero occurrences of the project forbidden tokens.
- SHA-256: `receipt_joint_prefix.json` `86e702c3e7e7d3b79d5acc08a2568c5cdb60c5c1bacd04e45fbca56a0c6804da`; `receipt_shared_residue_gluing.json` `bacfb4b27810006e4a0908741d6d31183580900bf92e0436f85406a74e62902f`; `receipt_pairwise_discrepancy.json` `9958f86b6f65bba4568d7c9885df027c66f03360bb0efa598d5a1cc065595e66`.

## Pause checkpoint

The user requested a pause during the rank-two converse integration. The three registered Phase 3 modules retain the final seal above. The new converse module is an unregistered, warning-as-error compiled draft. On resumption: add it to the local `lakefile.toml`, register its theorem in `AxiomAudit.lean`, run its `leanchecker`, prove the explicit rank-two/repeated-triprime iff and actual `Qsq` face-sum rewrite, then repeat the full local seal. No root kernel or outside research directory was edited in this phase.
