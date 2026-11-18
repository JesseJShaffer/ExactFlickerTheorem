# 5UP–MUR–Space — R010 Lean Handoff

**Status:** mathematical R010 bridge, independently finite-audited; standalone Lean draft **not compiled**. No existing `.lean` or Drive research file edited. Compile only in a protected host staging branch.

## Authoritative registry

R009 SHA-256 `e46d840c65fe8d1793a906689cf83d104ef236720094ab0617a07b7ab4fbb6c5` is the immutable parent. The R010 JSON includes all 265 inherited records, plus 26 new records R010-0001 through R010-0026, with their source dependencies. Read and hash-check the JSON before modifying anything.

## Mathematics to transfer

For even E=2M≥6, take the *same* R009 self-prime-corrected Prefix `T_b(M)` and *same* jointly stripped residual `R(E,b,cL,cU)`. Owner labels are side-tagged (L,p)/(U,q), including equal prime labels on opposite sides. Proper lower hit `p<x∧p|x`; proper upper hit `q<E−x∧q|(E−x)`. Every hit is clipped to R, not the full `[3,M]`.

Partition residual into maximal odd-grid runs I={a+2i:0≤i<n}. Each owner's raw count uses i0=((v−a)*2^{-1}) mod p, q=floor(n/p), s=n%p, count=q+[i0<s], with lower self-prime x=p correction (general upper correction x=E−q). For distinct p,q, intersect using i=i_p+p*((i_q−i_p)*p^{-1} mod q) mod pq, local period pq. For equal prime across sides, shared phase iff p|E and period p. Correct raw coincidences for proper-source exceptions. This is localized Wave–Shear; global CRT wheel expansion is not a prerequisite.

Choose a finite **disjoint matching** ℳ of owner labels. Because each physical x can occupy at most floor(k(x)/2) matched pairs when k(x) owner hits are present, its signed local contribution `1−k(x)+c(x)` is ≤0 at any obstructed x and equals 1 at an unobstructed x. Therefore

`B10 = |R| − Σ_i |R∩Hit_i| + Σ_(i,j)∈ℳ |R∩Hit_i∩Hit_j| ≤ |goldbachSet M|`.

All correction counts are nonnegative; thus B9≤B10. A greedy matching can improve a finite bound but **stage monotonicity of independently reoptimized greedy matchings is not asserted**.

## Existing Lean source interfaces: reuse rather than replace

- **R009 draft:** `FiveUP.R009Draft.residualCarrier`, `lowerHit`, `upperHit`, `twoSidedLowerCertificate` (draft not compiled).
- **KernelReview H1:** `LPFShiftedResidueCount.lean` source defines clipped shifted ZMod-fiber counts; prove the affine odd-lattice map first.
- **KernelReview H2:** `LPFSlidingCoverageCancellation.lean` and `LPFSlidingCoverageCreditLedger.lean` provide weighted owner-first sliding-window pair correction and strict success criterion. Those are **not definitionally the same** as R010 fixed-residual matching credit. Prove weight/offset/cutoff transport to reuse.
- **KernelReview H3:** `LPFSlidingCoverageEarlierPrimePeriod.lean`, `LPFSlidingCoverageEarlierPrimeInterval.lean` and `LPFSlidingCoverageExact.lean` define exact earlier-prime product periods, phase-specific incomplete remainders and clipped sliding-window weights. No identity with the fixed R010 carrier has yet been proved.
- **V71 C12 ProofFix1:** isolated host-accepted staged, accepted fixed native Raw/Q*/K/restored floor. R010 matching is not that floor.
- **V71 C13 ProofFix1:** source repaired, **no verified host acceptance receipt** in the checked daily ledger. Actual TailClear, cubic, owner uniqueness and common-period guards are required before counting C13 J rows.

## Stage-gated proof order for Sol

1. Compile the standalone `5UP_R010_WaveShear_MatchedTail_Adapter_Draft.lean` in an isolated Mathlib context, recording Lean version, exact compile command, full log, `#print axioms` for the two staged proof lemmas, process PSS and original file hashes. Repair errors in a **new** source version, never overwrite this R010 custody file.
2. Compile R009 generic Finset source and prove its residual-cover, baseline signed inequality and target witness correspondence before using any R010 result with native `goldbachSet`.
3. Prove odd-run decomposition; the single-wave/equal-prime/two-prime local physical residue counts and prime self-exceptions. Include n=0/1, p|E, p∤E, zero remainder and clipped endpoints.
4. Define a disjoint-label matching Finset, count incidence and pair occupancy, derive `2*c(x)≤k(x)` and the generic matched-certificate theorem without a Goldbach assumption.
5. Prove typed H1/H2/V71 coordinate and source map only when the owning module API has been inspected and compiled. Preserve `3≤M`, `L≤M−1`, `1≤L`, cutoff regimes, and R009 physical parity/horizon. Do not conflate sliding coverage with one fixed source frame.
6. Accept a global conclusion only after a **separate, independently proved** all-even `B10(E)≥1` (or an equivalent native H2 strict inequality) plus finite base certificates. R010 finite tests are not this theorem.

**Resource and integrity policy:** host compilation only; `--max-seconds 570`, two Lean threads, process-group PSS under 7.5 GiB with 1 GiB reserve; parent V70 and all accepted staged source files unchanged. New versioned read-only result uploads only. No `axiom`, `sorry`, `admit` or extra foundations permitted for acceptance.
