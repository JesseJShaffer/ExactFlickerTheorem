# MUR V11 Exact Grouped Admission and Owner Species Hardening

**26 November 2026 · Verified finite identities and conditional closure receivers**

V11 replaces the remaining lower and reflected overlap charges with an exact finite union of native ExactFlicker clocks. For every eligible high-owner row, the resulting gain equals its full physical reflected-LPF novelty. The exact gain feeds consecutive-prime evolution, the growing admission telescope, and the native PA–PA/FTDM endpoint receiver. The separate species refinement derives its stronger source triple from each lower endpoint's actual least-prime owner.

The three new modules contain **60 public theorems and 18 definitions**. All 78 public declarations have foundation queries, and each module passed Lean 4.36.0 compilation with warnings as errors and separate `leanchecker` replay. **A uniform strict cardinal margin, global Goldbach closure, Peano escape, and repair of the historical `full_MUR_success` are not established by this continuation.**

## 1. Deliverables and evidence

| Module | Lines | Theorems | Definitions | Main result |
| --- | ---: | ---: | ---: | --- |
| [NativeGroupedClockCover.lean](Goldbach/Research/PairedContinuation/NativeGroupedClockCover.lean) | 228 | 14 | 3 | Exact finite union as disjoint first-hit native clock masses |
| [NativeOwnerSpeciesClips.lean](Goldbach/Research/PairedContinuation/NativeOwnerSpeciesClips.lean) | 310 | 23 | 8 | Actual-owner source eligibility, exact species/RSC refinement, reciprocal and GPF clips |
| [NativeExactGroupedAdmission.lean](Goldbach/Research/PairedContinuation/NativeExactGroupedAdmission.lean) | 429 | 23 | 7 | Physical LPF novelty equality, growing telescope, nonregression, conditional PA–PA/FTDM receivers |

All three use namespace `ExactFlickerTheorem.Goldbach.Research.PairedContinuation`, `set_option autoImplicit false`, and the public module structure used by the current kernel. Source hashes, commands, complete logs, object identities, and import evidence are in [V11Verification.json](Verification/V11Verification.json). The small diagnostic is [native_exact_mixed_rows.json](Diagnostics/native_exact_mixed_rows.json), with its reproducible [Python script](Diagnostics/native_exact_mixed_rows.py).

The native source snapshot and V6–V10 dependencies were restored from their pinned receipts. Existing compiled project objects were reused. No duplicate native kernel, PDF archive, or runtime is included in the proof package. A separate compiler-object delta preserves the three new modules for continuation.

## 2. Exact finite union with both affine arms

For a retained native mask `g`, a finite source-label set `T`, and strike predicate `hit(t,k)`, assign each covered position to its least hitting label:

\[
R_t=\{k\in[a,a+n):g(k)\land\operatorname{hit}(t,k)
 \land\forall s\in T,\ s<t\Rightarrow\neg\operatorname{hit}(s,k)\}.
\]

The proved first-hit partition gives

\[
\left|\{k\in[a,a+n):g(k)\land\exists t\in T,\operatorname{hit}(t,k)\}\right|
=\sum_{t\in T}|R_t|.
\]

Every summand is nonnegative and each physical position is charged once. The labels are union bookkeeping; **the existing least-prime-factor ownership remains the physical ownership rule**.

The general strike is the native signed affine condition

\[
m(t)\mid A k+u(t)\quad\text{in }\mathbb Z.
\]

Earlier exclusions enlarge the period to

\[
P_t=\operatorname{lcm}\!\left(P,
 \prod_{d\in\{m(s):s\in T,\ s<t\}}d\right).
\]

The finite set in this product deduplicates equal moduli. Equal moduli with different offsets still have separate predicates and labels. This retains incompatible shared-source intersections instead of treating them as independent events.

`phaseWindowCount_eq_nativeGroupedClock` converts the disjoint union to a sum of the native `shiftedClockCountNat` masses. It retains the gcd compatibility condition, the original starting address, and every finite remainder tail. `nativeGroupedClockMass_le_base` separately proves that the covered mass cannot exceed the base. Therefore natural subtraction in the cleared count is justified by an exact partition.

For the MUR row, omitted lower sources use labels `t < p`, modulus `t`, and offset zero. Remaining reflected sources use labels `p+t`, modulus `t`, and offset `−E`. Thus the two physical conditions remain:

\[
t\mid pk,\qquad t\mid E-pk.
\]

The second condition passes through the signed clock only under the checked physical window bridge. V11 does not replace natural reflection outside its clip with an unchecked integer congruence.

The retained lower wheel and reflected block are now **choices of exact counting decomposition**. `concreteExactClockRowGain_policy_independent` proves that any valid choices produce the same exact row gain after all omitted constraints are restored. The resulting formula may have large prior periods; exactness alone is not a complexity bound.

## 3. Physical novelty and the growing telescope

Write `E = 2M`. The lower owned cofactor window retains

\[
a=\max\!\left(p,\left\lceil\frac3p\right\rceil\right),\qquad
b=\min\!\left(\left\lfloor\frac{M-1}{p}\right\rfloor,
\left\lfloor\frac{2M-r^2}{p}\right\rfloor\right),\qquad
n=(b+1-a)_+.
\]

The mask is the existing `groupedPhaseMask`: the **cofactor** residue `k mod 12` belongs to `concreteCollisionResidues (2M) p`; full lower first ownership and the reflected congruence are restored; all earlier reflected source hits are excluded. The reflected onset `r² ≤ 2M−pk` and both reciprocal clips remain explicit. There is no primality or rank-two restriction on the lower cofactor `k`.

For prime `p ≥ 5`, prime `r`, and valid retained subsets, the new theorem is an equality:

\[
\operatorname{ExactGain}_{p,r}
=\left|\{k\in\operatorname{concreteProperCredit}(M,p,r):
 \operatorname{LPF}(2M-pk)=r\}\right|.
\]

If `r² > 2M`, the proper-credit row is proved empty. Low owners retain zero new gain and the previous cap/headroom treatment; the displayed full-novelty equality is not asserted for them.

`concreteNativeClockRowGain_le_exact` proves nonregression from V10 under V10's explicit cover and subset assumptions. The owner and growing-path versions preserve these assumptions. The new exact path itself no longer needs a separately supplied omission cover or selected pair: it restores the complete omitted lower and reflected sets internally.

For each native `PnPlusOneEvolutionStep`, the new row and owner lemmas prove

\[
\operatorname{Cap}_{i+1}+\operatorname{ExactGain}_i\le\operatorname{Cap}_i.
\]

Finite induction gives

\[
\operatorname{Cap}_{n}+\sum_{i<n}\operatorname{ExactGain}_i
\le\operatorname{Cap}_{0}.
\]

This is a credit conservation inequality using actual native consecutive-prime steps. It does not infer independent new credits at every index from periodicity alone.

The terminal receiver retains `M ≥ 26`, a prime seed at least three, valid finite schedules, and a prime screen bounded by `M`. With

\[
S(M)=\pi(2M-3)-\pi(M),
\]

its explicit quantitative obligation is

\[
\operatorname{Cap}_{0}+\operatorname{FinalCapacity}
<S(M)+\sum_{i<n}\operatorname{ExactGain}_i.
\]

Once that inequality is supplied, `concrete_exact_clock_screened_prime_pair` produces primes `a,g` with `a+g=2M` and `3≤a<M<g`. For every grid parameter `A≥1`, `concrete_exact_clock_screened_ftdm_pair` then constructs the native `FTDMPrimeSource` endpoints on the existing physical grid and proves both native endpoint pulses equal one. These are conditional receivers for a supplied midpoint, not a proof of the strict inequality for every midpoint.

## 4. Actual-owner ExactSpecies and full RSC refinement

For a selected lower endpoint `x` whose actual least-prime owner is `p`, let `p⁺` and `p⁺⁺` be the next two native primes. `native_owner_source_eligibility` derives from source support and first ownership that every prime source of `x` is `p`, is `p⁺`, or is at least `p⁺⁺`. Eligibility is proved rather than added as a new assumption.

The native species theorem then gives

\[
\operatorname{speciesMinBirth}(s,p,p^+,p^{++})\le x,
\qquad
\operatorname{GPF}(x)\le
\operatorname{speciesGPFMaxBound}(s,p,p^+,p^{++},M-1).
\]

Examples are the exact native births `SQ_A: p²`, `P_B: p·p⁺`, and `C_A: p³`. All other species continue through the existing native theorem. V11 preserves the native taxonomy, exponent data, and indexed RSC coordinates; it introduces no replacement species system.

On the selected upper row `g = ell·k`, the new birth gives the reciprocal bound

\[
k\le\left\lfloor\frac{2M-\operatorname{nativeOwnerFirstBirth}(s,p)}{\ell}\right\rfloor.
\]

The implemented upper endpoint is the minimum of this bound and the previous endpoint; the implemented GPF cap is likewise the minimum of the owner-specific and previous caps. `nativeOwnerSpeciesCofactorFiber_eq_clipped` proves **set equality** with the original selected fiber. Its original nonprime selector, actual lower owner, species pair, and physical bounds remain in place. If the owner-specific birth exceeds `M−1`, the fiber is empty.

The exact prime-window quota for each owner/species cell is at most its preceding V10 quota. This is a **cellwise** nonregression theorem. Summing a whole-window upper bound over multiple owners may itself overcount; V11 does not claim a smaller aggregated numerical bound merely from that sum.

Actual-owner fibers are disjoint, the species fibers reconstruct their parent selected rows exactly, and the full indexed RSC fibers reconstruct the same owner rows. The named `nativeOwnerSpeciesBudget` equals the canonical joint screened obstruction. Its selected cutoff is **`canonicalSquareHorizonPrime M + 1`**, so the final lower owner is retained.

For `M≥26` and `canonicalSquareHorizonPrime M≤u≤M`, the exact balance and margin equivalence are now available as `canonical_native_owner_species_budget_balance` and `canonical_native_owner_species_margin_iff`. They express the remaining task as

\[
\operatorname{nativeOwnerSpeciesBudget}(M,u)
<\#\{\text{actual promotion donors with prime lower reflection}\}.
\]

The right side is the actual successful-donor cardinality. Rewriting the obligation in these exact coordinates does not furnish an independent lower bound for it. Separate owner/species prime-pair and FTDM receivers accept this same strict inequality without dropping its assumptions.

## 5. Numerical diagnostic and the recovered overlap

The compact Python diagnostic evaluates exact sparse generalized CRT intersections on retained native phase fibers, then checks them independently by trial factorization of actual physical endpoints. It checks every first-hit label mass, not only the final total. The main CRT counts do not use the crosscheck totals.

For `M=2,097,153`, `p=17`, `r=31`, and retained wheels through seven:

| Quantity | Exact integer count |
| --- | ---: |
| Retained native base | 568 |
| Lower omission union | 94 |
| Fully lower-owned base | 474 |
| Reflected single-veto sum on retained base | 168 |
| V10 gain | 306 |
| Reflected single-veto sum on fully owned base | 147 |
| Existing grouped floor | 327 |
| Reflected veto union on fully owned base | 133 |
| Complete mixed lower/reflected union | 227 |
| Full reflected-LPF novelty | **341** |

Thus the local improvement has the exact decomposition

\[
341-306=(168-147)+(147-133)=21+14.
\]

The first 21 remove reflected charges attached to positions already removed by lower ownership. The next 14 remove repeated reflected veto charges among the surviving lower-owned positions. The mixed first-hit masses sum to 227, and `568−227=341`.

| Midpoint M | Reflected source r | Owner eligibility | V10 gain | Grouped floor | Exact novelty |
| ---: | ---: | --- | ---: | ---: | ---: |
| 2,097,153 | 31 | Eligible | 306 | 327 | 341 |
| 2,097,153 | 37 | Eligible | 242 | 258 | 277 |
| 2,097,153 | 41 | Eligible | 204 | 222 | 240 |
| 2,097,154 | 31 | Excluded: 17 divides E | 0 | 0 | 0 |
| 2,097,154 | 37 | Excluded: 17 divides E | 0 | 0 | 0 |
| 2,097,154 | 41 | Excluded: 17 divides E | 0 | 0 | 0 |
| 111,546,646 | 31 | Eligible | 8,177 | 8,707 | 9,162 |
| 111,546,646 | 37 | Eligible | 6,440 | 6,954 | 7,429 |
| 111,546,646 | 41 | Eligible | 5,507 | 6,014 | 6,518 |
| 111,546,648 | 31 | Eligible | 16,350 | 17,410 | 18,322 |
| 111,546,648 | 37 | Eligible | 12,886 | 13,906 | 14,853 |
| 111,546,648 | 41 | Eligible | 11,009 | 12,023 | 13,029 |

All twelve rows matched the physical crosscheck. These are exact integer computations, **not Lean numeral certificates**. The sparse CRT Python evaluator is not yet formally proved to refine the Lean native-clock evaluator. These local gains are not added to an already exact final endpoint balance; doing so would spend the same improvement twice. No claim about a uniform positive bank margin follows from this table.

## 6. Verification boundary and continuing obligations

The pinned compiler is Lean **4.36.0**, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; the pinned Mathlib revision is `8f0b06a5e55dda386538d4d631fca67d6a523055`. All new public declarations have foundation dependencies contained in `{propext, Classical.choice, Quot.sound}`. Independent replay applies to each new module against its imported environment. It is not a fresh replay of every imported declaration.

Raw-substring and token scans of the three new proof modules, including comments, are empty for the prohibited list. They contain no continuous carriers or prohibited continuous imports, and each is below 800 lines. Auxiliary foundation-query files contain the explicitly required `#print axioms` commands; those query lines are recorded separately from production proof text.

**The literal zero-occurrence requirement across every inherited dependency remains unsatisfied.** Earlier receipts already identify inherited native/toolchain occurrences. V11 adds no new upstream import branch and does not relabel that inherited gap as clean. A global LAW-1–LAW-5 compliance claim would therefore exceed this evidence. The new discrete proof sources and their scoped foundation checks pass; the whole-tree text contract remains a separate open obligation.

The historical `full_MUR_success` dependency on `sorryAx` remains in the research ledger as an unresolved capstone issue. V11's audited declarations do not depend on it. These new receivers neither repair nor re-audit that historical declaration. Likewise, the existing OMC6/chiral sign, ratchet, anchor, wave, and decoder results retain their previous scopes; no cancellation of `chi_4(x_L)·chi_4(E−x_L)` is introduced.

| Ledger entry | Status after V11 | Consequence |
| --- | --- | --- |
| Finite lower/reflected union overcharge | Formally removed for the exact high-owner row | Full physical reflected-LPF novelty is available to the telescope |
| Retained-wheel dependence | Formally removed from the exact result | Wheels choose the decomposition, not the surviving physical set |
| Owner-specific source eligibility | Formally derived | Native birth and GPF bounds can use the actual owner triple |
| Exact species and full RSC accounting | Formally preserved | No endpoint address or lower-rank restriction is substituted |
| Fast sparse evaluator | Numerically checked on twelve rows | A Lean refinement proof remains open |
| Aggregate owner/species estimate | Exact partition proved; independent sharp bound open | Avoid repeated whole-window quota charges across owners |
| Uniform strict surplus and renewal | Open | Needed to turn the conditional receivers into closure |
| OMC6/chiral and legacy demodulator integration | Existing crosswalk obligations remain | Endpoint pulse witnesses alone do not certify every legacy interface |
| Historical capstone repair | Open | Must be rebuilt and replayed before a closure claim |

## 7. Next proof sequence

1. **Certify the sparse native evaluator.** Prove a finite CRT-state merge and original-phase interval-count refinement for the exact first-hit predicate. Retain incompatibility, shared-source offsets, proper square onset, and empty-window cases. This would turn the compact numerical procedure into a reusable certificate path without evaluating an unnecessarily huge full period.
2. **Bound the exact joint remainder without owner duplication.** Use the disjoint actual-owner/species/RSC fibers, their native source triples, and reciprocal/GPF clips to prove a combined bound for `nativeOwnerSpeciesBudget`. Prove a separate successful-donor lower bound from the native prime supply and actual transport/promotion mechanics; do not put success existence into an assumed quota.
3. **Choose and prove an explicit growing schedule on the residual domain.** Combine the exact admission telescope with independently proved initial-capacity, final-capacity, and supply bounds. The current ledger's anchored residual domain remains `M>2,097,152` with composite `M` and composite `2M−3`; the larger source-inspected prefix claim retains its separate evidence level. The target is the displayed strict inequality, not merely increasing a local row count.
4. **Promote through bisection and finish the native interfaces.** Prove anchor/coset and native next-source promotion preserve the strict surplus, including the relevant full-wave growing-width obligations. Carry the full OMC6/chiral and FTDM/Burau selectors through the remaining decoder crosswalk, replace the historical capstone's missing proof, and replay its actual dependency closure.

The following are proposed next lemma targets, not existing declarations or verified claims:

| Proposed lemma | Exact obligation |
| --- | --- |
| `nativeSparseCRT_merge_correct` | The merged finite CRT state represents the conjunction of the two signed affine conditions, including an empty state for incompatible phases |
| `nativeSparseCRT_window_count` | Original-phase clipped progression count equals the physical finite-set cardinality |
| `nativeGroupedFirstHit_sparse_refinement` | Sparse first-hit evaluation equals `nativeGroupedClockMass`, preserving both arms and every prior exclusion |
| `nativeOwnerSpeciesBudget_le_disjointQuota` | A joint owner/species/RSC quota bounds the exact obstruction without repeatedly charging one prime window |
| `nativePromotionSuccess_ge_certifiedSupply` | An independently justified native lower bound for the actual successful-donor count |
| `nativeGrowingPolicy_strict_margin` | A specified schedule and bounds establish the terminal strict inequality on the residual domain |
| `nativeAnchorCoset_surplus_promotion` | Bisection and native source promotion carry the proved strict margin beyond the anchor |
| `nativePhysicalWinner_legacyDecoder_iff` | The actual physical PA–PA winner is equivalent to the full legacy decoder output with RSC, OMC6 and both chiral signs retained |

The fixed reflected-bank diagnostic through 31 stays closed. The improvement here concerns exact grouping at native consecutive-prime admissions and actual-owner species constraints; it does not reopen that fixed-bank sufficiency claim.

## 8. Replaying the additions

Use the pinned Lean 4.36.0/Mathlib environment with the native and V6–V10 dependencies already built. Import the two suppliers before `NativeExactGroupedAdmission`. The supplied helper checks source identities and declaration inventories before compiling only the selected V11 additions, querying their foundations, and replaying each new module:

```bash
python3 /path/to/v11/Verification/replay_v11.py \
  --project-root /path/to/ExactFlickerTheorem \
  --package-root /path/to/v11 \
  --object-root /path/to/unified_objects
```

For a restored archive runtime, also pass `--runtime-root /path/to/runtime`; that directory contains `lean-4.36.0-linux` and `mathlib4`. This direct mode avoids asking Lake to create dependency checkouts from an archive layout. `--prepare-only` checks the selected environment and source inventory without rerunning the proofs. The normal Lake route requires an ordinary existing checkout. Its archive-layout limitation and the successful direct preparation smoke are recorded in `Verification/PortableReplayHelperCheck.json`.

The separate V11 object delta requires the pinned V7 base and V8, V9, and V10 deltas first. `restore_v11_project_delta.py` verifies compiler identity, the Mathlib dependency manifest, all predecessor objects, the three V11 source hashes, and every incoming sidecar before restoring the 15 new objects. The archive is a continuation cache; the proof package and its logs are the evidence.
