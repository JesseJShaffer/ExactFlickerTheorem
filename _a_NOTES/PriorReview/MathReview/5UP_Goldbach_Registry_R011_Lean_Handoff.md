# 5UP–MUR–Space R011 — Lean Handoff: Native Wave–Shear Local Credit and Exact H3 Window Weights

**Stage:** R011, based on immutable R010. **Mathematical identities and bounded tests complete; Lean adapter uncompiled.** No installed files modified. Preserve original A0–A7 research, V71 sources, C12 accepted proofs and all earlier registry snapshots.

## Canonical custody

The R011 machine registry is `5UP_Goldbach_Living_Theorem_Registry_R011.json`, containing 291 byte-for-byte inherited theorem objects and 24 new ones. The parent R010 file is pinned by SHA-256 in `ancestry.prev_registry_sha256` and in the R011 delta. Check this hash and all predecessor links *before* any edit or import.

## Native physical carriers

Work at target E=2M≥6. Reuse R009's odd lower-source Prefix `T_b`, including proper-source self-prime exceptions. Remove previously processed lower/upper prime obstructions, obtaining R. For each remaining side-tagged owner label `i`, use **proper** tail-strike set `A_i⊆R`. A global sliding start a satisfies `2≤a≤M+1−L` and `1≤L≤M−1`. The site set for that start is `R_a={x∈R:a≤x<a+L}`.

The exact H3 *clipped* weight is

\[
 w_L(x)=\max\big(0,\min(x,M+1-L)-\max(2,x+1-L)+1\big),\qquad 1\le w_L(x)\le L.
\]

Use the native **reflection x=M−R_offset** to connect the physical lower source to `FiveUP.slidingStartCoverageSet` / `slidingStartCoverageMultiplicity_eq`. Preserve the actual parity and offset-space conditions. This is a proposed typed equivalence, not a compiled fact in R011.

## R011 theorem path

1. Define `windowStarts`, `windowSites`, and `clippedWeight` as in the additive draft. Prove clipped finite set membership and the exactly bounded interval formula; verify `L=1`, extreme sites x=2/M, and no-clipping cases.
2. Prove the finite Fubini identity `Σ_aΣ_{x∈R_a}f(x)=Σ_{x∈R}w_L(x)f(x)` for integer-valued f. This is valid without any sieve or Goldbach assumption.
3. Let `k(x)=# {i:x∈A_i}`. A valid matching ℳ of **pairwise label-disjoint** edges gives `c_ℳ(x)=# {(i,j)∈ℳ:i,j∈hits(x)}`; prove `2*c_ℳ(x)≤k(x)`. Explicitly require every matching endpoint to lie in the owner-label catalog; the draft's ValidMatching definition handles disjointness, and membership is an additional necessary gate.
4. Derive the **exact deficit identity**

   \[
   \#\{x\in R_a:k(x)=0\}-B_a
     =\sum_{\substack{x\in R_a\\k(x)\ge1}}(k(x)-1-c_{\mathcal M}(x))\ge0,
   \quad
   B_a=|R_a|-\sum_i|A_i\cap R_a|+\sum_{(i,j)\in\mathcal M}|A_i\cap A_j\cap R_a|.
   \]

   Prove this generic Finset inequality without assuming Goldbach. The zero-hit sites correspond to prime pairs only after the R009 proper-factor coverage theorem and self-prime boundary have been proven in the host.
5. Prove the weighted fixed-matching sum and the dominance of per-window optimal matching over any globally fixed matching. For a complete window family, `Σ_a B_a≤Σ_xw_L(x)1_{k(x)=0}≤L*|goldbachSet M|`. Any independent `Σ_a B_a≥1` gives a valid target certificate. Do not assume the desired positivity while establishing the upper bound.
6. **H2 is not this R011 incidence ledger.** H2's `slidingCoveragePairMultiplicity`, nested correction and successful-coverage count use full native offset frames and window-start multiplicities. Relate them via typed maps and exact site weights before reusing H2 strict pair-credit theorems. H3 earlier-prime-free complete-period/remainder arithmetic is a separate multiplier-carrier mechanism, not automatically equal to R011 collision phases.
7. Native V71 C12 Raw/Q*/K and prospective C13 J membership must be restored with the original cubic cutoff, owner, prime self-source, TailClear and PrimeEX/Ω restrictions; no C13 host acceptance was found in the checked ledger.

## Evidence and development guard

Primary Python: 106 even targets, 2,040 configurations, 97,736 window certificates, 1,960 full-family H3 count validations, 248 configurations with a localized positive certificate despite nonpositive global R010 bound. Secondary trial division and brute-force matching: 800 windows. Generic prime-free sitewise incidence/matching audit: 2,310 finite incidence families and 6,930 checks. All audits are finite; R011 is **not an all-even Goldbach proof**.

The staged file `5UP_R011_ClippedWindow_MatchedCredit_Adapter_Draft.lean` contains pure Mathlib definitions, not a completed Lean proof of the statements above. Use an isolated developer host with the pinned FiberSpace/Mathlib environment, max 570 seconds, two Lean threads, PSS below 7.5 GiB, plus at least 1 GiB host reserve. Keep a full compilation log, `#print axioms` of newly proven declarations, exact module hashes, and a downstream native consumer compilation before changing theorem evidence from staged to accepted. No `sorry`, `axiom`, `admit` or extra foundations are permitted. Never edit accepted parent sources or upload an overwrite.

## Independent strict-margin obstacle

To prove Goldbach, find a mathematically specified window/cutoff/matching policy giving `B_a≥1` for all sufficiently large even E, or a non-circular aggregate `Σ_a B_a≥1`, plus finite validated base. Searching windows until prime pairs are found is **not** itself a uniform theorem. R011 has not supplied that missing inequality.
