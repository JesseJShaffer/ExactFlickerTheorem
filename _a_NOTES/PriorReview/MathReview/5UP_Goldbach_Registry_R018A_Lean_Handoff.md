# R018A — Strict-Base First-Owner CRT Native Lean Handoff

**Date:** 2026-10-22. **Immutable canonical parent:** October 17 R018 registry SHA-256 `38949dcca4b4668b34cdfd06a191c6d3773970ecdc98ede95972842c72e8e3e7`. The R017 parent SHA is `5c979d346e4dce94c8c4aa02e43bd582576d8904408cfefe39e3b2fa10d666cd`. Preserve the installed kernel and all historical registry/source objects. The accompanying `.lean` is **staged and uncompiled**, with no `sorry` or project axioms.

## 0. Canonical R018 preserved in full

The Oct 17 canonical R018 paired-safe wheel/square-tail and its fixed-cutoff no-go theorem are **separate, inherited immutable records**. R018A strengthens the one-sided composite-owner accounting on its separately defined strict base; do not rewrite or conflate the canonical R018 arithmetic.

## 1. Arithmetic theorem to implement (exact target)

For `E=2*M ≥ 6`, `2≤z`, `1≤L≤M−1`, put `O = {x odd : 3≤x≤M}`, `y=E−x`. Define the **strict** two-sided base

\[
 B_z(E)=\{x\in O:\forall r\le z\text{ prime},\ r\nmid x\wedge r\nmid y\}.
\]

This is not the prime-self-rescued R007/R017 Prefix and need not equal native `antiShieldBaseOffsets`. Every represented strict-base prime pair is a true Goldbach pair, but `E=6,z=5` has empty strict base despite `3+3`.

If `P_z=∏_{r≤z}r`, CRT gives `A_z(E)=∏_{r≤z}(r−1−1_{r∤E})` two-sided safe residues mod `P_z`. On `[3,M]`, their exact count is `A_z floor((M−2)/P_z)` plus the **start-phase dependent remainder**. For every allowed odd residue `a`, `x=3+2n` maps to `n≡(a−3)/2 (mod P_z/2)`; sum H5's clipped weight `w_L(x)` over these progressions with exact first moments.

For `p>z` odd prime, **lower** proper first-owner has `x=pt`, odd `t∈[p, floor(M/p)]`; **upper** proper first-owner has `y=pt`, odd `t∈[max(p,ceil(M/p)), floor((E−3)/p)]`. For each prime `r<p` forbid `t≡0 (mod r)`; for every `r≤z` additionally forbid `t≡E*p^{-1} (mod r)`, merging coincident exclusions when `r|E`. These are exact one-sided first-owner tests and preserve the physical clipping. The cofactor wheel `W_{p−1}` is a symbolic exact period; the test harness uses an interval-congruence fallback rather than expanding unbounded primorials in RAM.

Let `L_p,U_q` be the genuine disjoint one-sided first-owner slices **inside `B_z`**, and `C_{p,q}=L_p∩U_q`. Then

\[
\mathrm{GoldbachStrictWeight}=w(B_z)-\sum_p w(L_p)-\sum_qw(U_q)+\sum_{p,q}w(C_{p,q}).
\]

R017's `D17(E,L,p,q)` is a lower bound on the *proper first-owner* `C_{p,q}` for `p,q>z`. Hence

\[
 B18=w(B_z)-\sum_pw(L_p)-\sum_qw(U_q)
       +\sum_{z<p,q\le K}D17(E,L,p,q)
 \le w(\mathrm{GoldbachStrict})\le w(\mathrm{GoldbachFull}).
\]

A certified `B18>0` yields a Goldbach witness at **that E**. The 2000/5/17/1 certificate is `133−53−66+11=25`, and independent trial division gives 36 strict-base prime pairs. The previous R017 rescued-Prefix certificate at the same z,K,L was −4; **the two general formulas do not have an unconditional monotonicity relation**.

## 2. Ordered host proof plan

1. Implement `physicalOddLower`, `strictBase`, `lowerProperOwner`, `upperProperOwner` as finite sets, with a matched `E=2*M` proof and exact parity/finite-bounds guards. Use existing H5 `slidingStartCoverageMultiplicity_eq_min_four` after a proven radius `R=M−x` bridge. Do not substitute the H7 direct radius-window `[0,L]` for the placed lower interval.
2. Prove CRT residue count `A_z(E)` plus the physical terminal remainder and odd-lattice map. Treat `r=2`, `r|E` and `r∤E` separately in allowed classes.
3. Prove the cofactor-first-owner biconditional using `Nat.minFac`/LPF with `p²≤endpoint`, `p>z`, odd cofactor and all `r<p` excluded. Prove the exact lower and upper `t` intervals.
4. Prove `weightedMass` equality against filtered residue CRT first moments. The Python primary method enumerates residue wheels only when the period is bounded and otherwise uses congruence testing; both are exact, not asymptotic estimates.
5. Prove disjointness of `L_p`, of `U_q`, and of `C_{p,q}` for distinct ordered pairs. Reuse R017's odd Bonferroni proof after original H5 first-owner cell-inclusion guards; avoid credit to raw paired divisibility cells.
6. Prove the four-cell signed identity and `B18≤strictGoldbachWeight`; derive positivity consumer only with a **separate numeric proof term** `B18>0`.
7. Map strict `B_z` into the native Track B `antiShieldBaseOffsets` / `rawSafeBase` and V72 `primeCandidates` only with an explicit proof of population inclusion and all native endpoint corrections, self-prime branches, diagonal cases, cutoff and phase. The R018A standalone carrier is not automatically the installed BC10 source.
8. For the accepted staged `BC10.full_original_family`, the precise remaining-midpoint calculation argument is `arithmeticPrefixMass M (frames M).modulus (BC07B.period M (frames M)) (frames M).strikeBound + 1 ≤ (primeCandidates M).card + remainingGuard M (frames M).modulus (BC07B.period M (frames M)) (frames M).strikeBound`. **R018A finite B18>0 does not supply that proof term.**

## 3. Current native receipt evidence and what it does not prove

- **V72 BC10 host accepted staged 2026-10-22**, 2,003 core/114 research/339 consumer reports, 9,921 Lake jobs, no unexpected axioms; previous installed BC09 retained. Source: https://drive.google.com/file/d/1aS5xoJTUek-ZAl6jwJp0sxN48nh0Nkhw/view
- **BC10 integration handoff** is a prepared separate installation operation, not proof of installed BC10; it retains the explicit universal calculation-provider argument. Source: https://drive.google.com/file/d/1fOqOHgHKIpuj7oqPoayw_JTp2klT3-D-/view
- **TrackB Base/Tail S02-09B** last numbered 315/541 historical path count. Later NL04A/NL06C reviewed source language and exact guards; those reports are not fresh host compilation or new source-path totals.
- New **R018A Lean file** is uncompiled in this runtime (`lean`, `lake` unavailable). No source files were modified.

## 4. Audit evidence and consumer checks

The primary suite passed 2,142 configured certificates across 411 even E targets: 1,644 base-period count checks, 6,956 CRT-vs-cofactor first-owner weight comparisons, 9,640 direct congruence comparisons. The independent oracle passed 270 configurations, 14,011 strict coordinate instances, and 198 small-wheel residue checks. It is strictly a *finite* audit; there are 104 nonpositive tested policies.

Host compilation should run within the original user's machine constraints (≤7.5 GiB PSS, bounded worker count, guard/rollback, full logs, secondary validation). The new source should be staged separately and should not modify installed Mathlib, routes or prior Track BC pins.

## 5. Reserved Exact Species integration

The Director stated that **Exact Species documents will follow R018A**. Preserve their original definitions, owner/exponent/coset species and native `Raw/Qstar/K/J` population interfaces. Review the supplied documents as first-class sources before proposing the R019 native placement/species adapter. No inferred Exact Species lemma is introduced here.
