# Prefix mask index checkpoint and next path

Date: 2026-10-03 (America/Phoenix)

## Accepted starting checkpoint

PrefixExceptions V6 Fix1 passed a 9,069-job build, all 231 expected axiom
reports, and 3,369 smoke checks. Its four payload hashes matched the delivered
repair and its 31 earlier baseline files remained unchanged. Those four
payloads join the prior 31 as this package's 35-file reviewed baseline.
`accepted_checkpoint.json` preserves the uploaded successful summary.

## New candidate checkpoint

The new source adds 21 generic index lemmas and nine paired bridge lemmas.
They are complete proof bodies submitted for compilation, not placeholders.
The Python regression and installer checks passed. Lean elaboration,
compilation, the 261-name axiom audit, and the 10,946-check Lean smoke run are
pending on the user's pinned kernel.

The proof chain is:

1. Array push preserves earlier reads and returns the appended value at its end.
2. The scan has length `n+1`; each entry is the exclusive sum of bitmap weights.
3. The constructed bitmap has precisely the supplied canonical period values.
4. Every prefix lookup, including the full-period mass, meets the compiled
   periodic-mask oracle contract.
5. Rank and window queries equal the existing finite-window count.
6. Storing `rescueRows` alongside the array yields the existing exception-aware
   `queryWith` specification and its physical-stage bridge.

This is an executable representation refinement. The generic module imports
only `MURHPCPeriodicMask`; the MUR-specific contracts are in the bridge file.

## Integration of the Flicker research review

The October 3 milestone checkpoint reports exact compact raw phase
reconstruction in the tested N=11 horizon, one-sided candidate invariance, and
LPF ownership measurements. It reports 93.14% coordinate-owner turnover for
Segment 1 to 2 alongside a net obstruction change of 0.764% of the candidate
population. This supports testing phase reconstruction and summary queries
independently of coordinate-delta sparsity.

The paired v6.0–v6.2 summaries agree at E=512, 542, 1042, and 1,000,000.
The latest intersection method represents `q*a+s*b=E` by an arithmetic
parameter interval with excluded modular classes. That representation is a
natural future consumer of the generic Boolean-mask index. Its arithmetic
parameterization and LPF equivalence have not been imported as assumptions in
this package; they need their own lemmas.

The new code preserves these distinctions:

- **Spatial index versus WaveSet index:** current query `s,n` are physical row
  bounds; a future WaveSet displacement receives a separate variable.
- **Strict raw mask versus proper obstruction:** source rescues remain an
  explicit finite correction. They are not absorbed into a falsely periodic
  physical primality mask.
- **Full separation versus radius:** new work uses `R` for midpoint radius;
  the project's full separation is `G=2R` (historical canonical `K`).
- **Counts versus transfer:** counts are natural numbers; signed changes in
  candidate and obstruction populations should be formulated over integers.
- **Raw phase return versus owner return:** a returning raw phase can still
  encounter changed smaller-owner competition.

## Next modules after accepting this package

### 1. Paired coordinate/domain bridge

The research radius domain is `[0,M-2]`, while the HPC row domain is
`j < (M-1)/2`, mapped by `R=(M+1)%2+2*j`. Prove the map is a bijection onto
the odd-endpoint radius subdomain, retaining the odd-prime diagonal. Handle
source 2 separately where relevant to an all-radius interpretation.

### 2. Paired owner-intersection phase masks

For distinct prime owners q,s, parameterize

`a=a0+s*t`, `b=b0-q*t`, `q*a+s*b=E`.

Prove the bounded parameter interval represents exactly the intended proper
composite endpoint pairs; encode no-smaller-prime conditions as Boolean phase
exclusions; then use this package's generic query theorem. Treat q=s
separately, preserve `a>=q`, `b>=s`, physical endpoint bounds, and diagonal
conventions. Signed parameter bounds require an explicit translation into a
nonnegative array index.

The left and right LPF families are separately disjoint. Their cross-family
intersections support the exact union ledger without higher-order overlap
within each family. A good checkpoint is equivalence between those fibers,
their bounded phase masks, and the independently defined physical obstruction
set.

### 3. Segment transfer accounting

Prove the general signed relation

`margin(next)-margin(now) = candidateDelta - obstructionDelta`.

Then add return/disjointness lemmas under appropriate coprimality assumptions,
and split inherited ownership from activation at `q^2`. Use half-open interval
bounds consistently. Keep any phase/owner capacity inequality as an explicit
subsequent proof obligation.

Minimum-owner merge combines stage contributions. Removing or relocating a
stage contribution requires a separate update theorem; the existing merge
law is not a deletion algorithm.

### 4. Execution refinements

Sorted exception arrays and binary-search counts; a stack-safe iterative
builder; bounded integer representations; packed bitmaps; parallel
construction; and repeated interleaved runtime/memory benchmarks.

## Reviewed source references

- [Flicker research plan](https://drive.google.com/file/d/1i8IVZUpXggmSjXtHApHu6bsFm1ZBNSEX/view)
- [Milestones 2–4 checkpoint](https://drive.google.com/file/d/1Mz9r-jNeikyhA_6rpEjvJtpc0ldSJEHO/view)
- [Wave, Shears, Rays, Flicker reference](https://drive.google.com/file/d/1--8sLyafpixGIaM108HjphOVOer_Xk8r/view)
- [Notation update](https://drive.google.com/file/d/1_7HQMsyD3XRlmnQfnaT6GTxVJErIeROA/view)
- Accepted PrefixExceptions sources and uploaded build-results summary.
- Paired research run summaries and summary CSVs reviewed in this conversation.
- [Lean Array API documentation](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Array/Lemmas.html): push, optional lookup, and `ofFn` lemma signatures checked during drafting. This is live documentation; the pinned kernel build remains the compatibility gate.
