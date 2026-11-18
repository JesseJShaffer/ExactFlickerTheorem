# 5UP / FiberSpace — Track C Native API Range Extension from v0.4.6

**Date:** 2026-10-09  
**Status:** Design and acceptance plan only — **no source or API cap has been changed**  
**Primary objective:** Raise the usable range of `signed_owner_spectrum_summary` and `trackc_capacity_summary` while preserving the accepted **GPF** semantics, pinned v0.4.6 baseline, and resource guards.  
**Secondary context:** V5/V6 Flicker verified native modular phase transport and matched Primorial/Factorial coordinates. These support *optimization approaches*, **not** an equivalence of LPF Flicker and Track C GPF spectra.

## 1. Current v0.4.6 endpoint contracts — source-inspected

Source: accepted release `lean/MURHPCNativeAPIService.lean` and `lean/MURHPCNativeAPIArithmetic.lean` plus `python/murhpc_native_api/client.py`.

| Operation | Current midpoint cap | Other argument guards | Result |
|---|---:|---|---|
| `trackc_capacity_summary(M,N,D=N,S=[])` | `M ≤ 65,536` | `N ≤ 1,024`; `D ≤ 1,024` and `D ≤ N`; `S` ≤ 128 integers each ≤4,096 | `capacity`, `actual_owner`, `stage_count`; **GPF** convention; no per-stage rows |
| `signed_owner_spectrum_summary(M,N,M_next,N_next)` | both `M`, `M_next ≤ 65,536` | both `N`, `N_next ≤ 1,024` | `rise`, `fall`, signed `net`, `distance=rise+fall`, `stage_count`; **GPF** convention; no per-stage rows |
| `trackc_capacity` / `signed_owner_spectrum` detailed | `M ≤ 4,096` | standard target guards | stage-by-stage rows; must not be confused with the summary API |
| `source_window_summary` / `source_window_count_cached` | `M ≤ 1,000,000` | physical `[lo,hi)` within `[2,M+1]`, span ≤4,096 | exact paired-source H/species or count, **not** Track C GPF owner capacity |
| `arithmetic_signature` | `n ≤ 8,192` | scalar, species/LPF support | distinct from Track C summary |

For each Track C summary target, `readHighTarget` also requires:

`M ≥ 3`, `N ≥ 2`, `2*M < (N+1)^3` (strict cube cutoff).

**Do not lift `M` without checking `N`:** a larger `M` with unchanged `N` may be rejected by the cube guard. The service has integer args expressed as canonical decimal strings. Process safeguards: at most six CPU cores, **12,000,000,000 bytes** aggregate process-group RSS, four-hour session limit, and client request timeout (user-configurable, max four hours). Preserve the existing pinned integrity check and v0.4.6 process startup behavior.

### Current implementation paths

`trackc_capacity_summary` currently executes:

```
stages := TrackC.freshTailWindowGPFStages M N
capacity     := NativeAPI.capacity M N D S
actual_owner := Σ_{r ∈ stages} NativeAPI.spectrumCount M N r
```

`NativeAPI.capacity` is a sum of `stageCost` across the *same canonical stage set*, where `stageCost` is a resonance-sensitive cap on the cardinality of **retained wheel multipliers**.

`signed_owner_spectrum_summary` currently executes:

```
transferStages := stages(M,N) ∪ stages(M_next,N_next)
rise := Σ_{r ∈ transferStages} (count_next(r) - count_old(r))  -- Nat truncated difference
fall := Σ_{r ∈ transferStages} (count_old(r) - count_next(r))  -- Nat truncated difference
net := (rise : Int) - (fall : Int)
distance := rise + fall
```

`NativeAPI.spectrumCount` computes `(ownerSources M N r).card` if `r` belongs to the canonical fresh GPF stage set; otherwise zero. The present `ownerSources` uses `sievedSources`, which filters **all** `p ∈ Finset.Icc 2 M` for a prime cofactor satisfying `2M = p + q*r`, then filters `Nat.Prime p`. Therefore the expensive part is the repeated stage-by-stage finite enumeration, **not the small JSON response**.

The implementation already contains theorem bridges `capacity_eq`, `spectrumCount_eq`, `spectrumRise_eq`, `spectrumFall_eq` to installed Track C canonical definitions. These equalities are the reference specification for any optimized replacement.

## 2. Which Flicker discoveries can be reused safely?

**Reusable arithmetic mechanism:** An interval with a fixed Prefix has repeatable modular residues. The V6 reindexing `XA+u=(ΓX+j)W+a` and paired phase work in v0.4.6 suggest precomputing stage phases or reusing quotient/remainder, with a proof of equal native predicates.

**Not transferable by assumption:** V6 ~50% adjacent *prime* Flicker, LPF first-owner spectra, and prime/Primorial Prefix cardinalities do **not** bound, predict, or define Track C GPF `capacity` or `ownerSpectrumRise/Fall`. Track C's stage `r` is the canonical GPF owner stage on a paired source domain; its exact predicate and resonance correction must remain in force.

**Conclusion:** Use Flicker as evidence of a working, high-range native phase implementation pattern, and use finite-set reindexing to improve expensive Track C *computation*. Do not relabel the GPF summary as a Flicker score.

## 3. Recommended optimization A: reindex GPF spectrum by cofactor (priority 1)

**Existing source representation for stage `r`:** a source `p ∈ [2,M]` is selected if there exists `q ∈ [N+1,r]` with `q` prime, `r` prime, `2M=p+q*r`, source-clear condition for `p`, and `p` prime. This is how `sievedSources` and `ownerSources` are defined in `MURHPCNativeAPIArithmetic.lean`.

For **fixed** `M,N,r`, we can enumerate each eligible `q` and reconstruct uniquely:

```
p := 2*M - q*r
max(N+1, ceil(M/r)) ≤ q ≤ min(r, floor((2*M-2)/r))
```

with the **identical** canonical `q` primality, `r` primality, `p` primality, `sourceSmallPrimeClear N p`, and stage-membership checks. Bounds ensure `2 ≤ p ≤ M`; the correspondence is injective for positive `r`. No CRT or independent Python factoring is necessary.

**Proposed new internal definitions:**

- `ownerSourcesByCofactor M N r : Finset Nat` (may enumerate `q`, with returned `p=2M-q*r` via `Finset.image`, or use a count-only cardinal expression).
- `spectrumCountByCofactor M N r : Nat`.
- A shared native fold over stages computing `old`, `next`, `rise`, `fall` once per stage rather than independently recomputing each count for the rise and fall sums.

**Proof obligations before use:**

1. `cofactor_bounds_iff_physical_source`: equivalence between `2 ≤ p ≤ M` and the above `q` bounds, assuming `r>0` and `p=2M-q*r`.
2. `cofactor_to_source_injective` and `source_to_cofactor` bijection for a fixed stage `r`.
3. `ownerSourcesByCofactor_eq_ownerSources` (or equality of counts), preserving all prime and clear predicates, stage support, equality cases and `r` resonance.
4. `spectrumCountByCofactor_eq_spectrumCount`, then `spectrumRiseFold_eq_spectrumRise` and `spectrumFallFold_eq_spectrumFall`.
5. Zero theorem/admission debt: no `sorry`, custom axioms, `decide`, `native_decide`, or unproved primitive substitutions.

**Expected advantage (hypothesis):** loop work per stage becomes proportional to the **physical `q` range**, not an unconditional scan of `[2,M]` per `r`. Whether it improves real wall time and memory depends on stage distribution and primality costs; benchmark on the host before claiming a speedup.

## 4. Recommended optimization B: exact stage-sliced summaries (priority 2)

Large GPF summaries can be subdivided by **disjoint canonical stage sets** without changing mathematics. This provides bounded work per request and resumability. Unlike a physical-window split, a stage split also respects resonance-specific `stageCost` because each stage's cap is applied **before** aggregation.

**Proposed additive endpoints, names provisional:**

```
trackc_capacity_stage_slice_summary(M,N,D,S,r_lo,r_hi)
signed_owner_spectrum_stage_slice_summary(M,N,M_next,N_next,r_lo,r_hi)
```

Select canonical stages `r` with `r_lo ≤ r < r_hi`; never substitute arbitrary `[lo,hi)` source-window masking for stage membership. Add `slice_stage_count`, stage bounds, and clear completion/continuation metadata; preserve current `owner_convention = "GPF"`.

Exact reconstruction checks:

```
capacity_full = Σ_slice capacity_slice
actual_owner_full = Σ_slice actual_owner_slice
rise_full = Σ_slice rise_slice
fall_full = Σ_slice fall_slice
net_full = Σ_slice net_slice
```

Slicing requires that stage filters are disjoint and together cover the **union** of canonical transfer stages. `rise` and `fall` must be aggregated as per-stage positive differences, not derived by taking the difference of total owner counts. Response fields should distinguish **partial** from **complete**.

**Caution:** do not make `source_window_count_cached` the replacement for GPF stage summary: it reports a different (paired small-prime-clear) predicate. Any reuse of phase/zero-fiber computation for stage costs requires a Lean equality bridge to the original Track C predicate.

## 5. Recommended optimization C: cache reusable native phase state (priority 3)

The accepted v0.4.6 `source_window_page` already uses paired native phase computations with proved equality to accepted source-window behavior. Consider equivalent **internal** residue/cache reuse for the `p` and `q` predicates above, with mandatory `p=q` / prime-self exceptions and strict physical endpoint guards.

Do **not** precompute a full `N!` or giant Primorial bitmap. Use bounded chunks or one prime-stage residue state. This can reduce redundant modulo operations but cannot replace primality/canonical owner checks without proof.

## 6. Proposed cap-increase decision gate

**Do not change the two 65,536 limits merely because another endpoint handles one million.** Instead:

1. **Baseline preserved v0.4.6:** measure these *two exact summary endpoints*, not V6 Flicker or source-window proxies, at representative valid midpoint/N combinations: `M=4096`, `16384`, `32768`, `65535` and `65536`. For spectrum compare valid nearby `M_next` and, when requested, unchanged/changed `N`. Record per-call wall seconds, 6-core CPU usage, peak *aggregate* RSS and exact response JSON.
2. **Prove and benchmark optimized implementations** at identical below-cap requests; compare all numeric fields (including `rise`, `fall`, `net`, `distance`, `capacity`, `actual_owner`, `stage_count`) to frozen v0.4.6.
3. **Candidate cap tier 1:** `M ≤ 131,072` **only if** optimized code meets strict host resource gates and the cubic target condition. This is a proposed evaluation target, **not** an established safe limit.
4. **Candidate cap tier 2:** `M ≤ 262,144` after tier-1 host acceptance; again conditional.
5. **Longer-range goal:** `M ≤ 1,000,000` (to match existing source-window target range) only after independent stress tests with optimizations and/or bounded stage slicing. Do not silently alter timeouts, capacity meaning, cutoff, or physical-domain conventions to make a number pass.

When comparing near the old ceiling, avoid requesting `M_next > 65,536` in the frozen baseline; the new service may test a larger `M_next` only after implementation. Choose `N` separately for each target so `2M<(N+1)^3` remains true. Preserving constant `N` across a pair is useful for an isolated transfer benchmark, but not always possible or appropriate for a broad target sweep.

Suggested acceptance conditions, to be agreed before promoting a cap: *all* responses match canonical exact counts, no protocol/output truncation, no resource-guard bypass, no timeout at the accepted test envelope, no unresolved kernel axioms, and no materially regressed performance at legacy inputs. Report individual measurements, not only an overall PASS flag.

## 7. Regression tests that must accompany a higher-range release

- Legacy equality: both summary endpoints at all existing valid baselines and edge conditions.
- GPF owner convention remains separate from LPF first-owner Flicker.
- Cubic cutoff and all argument-range errors remain enforced; no accidental rejection of otherwise valid high-N targets.
- Transition with identical M/N and true zero rise/fall; varied M; varied N; across a stage boundary.
- Proper-prime-equality exceptions and physical paired-source endpoint guards.
- Resonance branch `r ∣ 2M` (`min(card,1)`) for capacity, and nonresonant branch.
- `S=[]`, nonempty `S`, duplicate entries, and maximum supported `S` length; `D≤N`.
- Zero, missing, and shifted canonical GPF stages; stage-slice coverage and overlap controls.
- Native v0.4.6 equality tests for `source_window_summary`, `source_window_count_cached`, and other existing endpoints to ensure no collateral regression.
- 6 CPU / 12 GB / 4h caps, per-call timeouts, JSON line 8 MiB cap, API version and integrity pinning.

## 8. Concrete implementation order

1. **First deliverable:** microbenchmark of frozen v0.4.6 `signed_owner_spectrum_summary` and `trackc_capacity_summary`, with strict valid argument generation and time/RSS logging. This tells us whether there is enough headroom to try a limited cap increase.
2. **Second:** additive internal `ownerSourcesByCofactor` implementation and its canonical Lean equality theorem; optionally a fused transfer-stage fold.
3. **Third:** exact stage-sliced summary APIs if raw unpaginated requests remain costly; keep old names and behavior backward compatible.
4. **Fourth:** staged 131k→262k→1M host proof/performance gates; freeze v0.4.6 as rollback reference, install a new version only after acceptance.
5. **Separate/deferred:** formal `factorialAdjacentFlicker_eq_primorialLagSum` and future proof-facing paired capacity inequalities, documented in `FLICKER_PROOF_IMPLICATIONS_LEAN_CHECKPOINT_2026-10-09.md`.

## 9. Evidence boundary

**Verified from accepted v0.4.6 source:** exact limits, GPF owner convention, current finite implementations and existing equality theorems, 6-core/12GB/4h controls. **Verified from supplied host logs:** V5/V6 Prime/Primorial/Factorial Flicker tests and independent matched-window checks passed. **Not yet tested:** time or correctness of either GPF summary **above 65,536**; speedup from cofactor enumeration; future stage-sliced endpoints; higher-tier resource behavior.

**Decision:** recommend a guarded optimization and profiling track before any cap change, while leaving the agreed proof obligations in a deferred standalone Lean checkpoint.
