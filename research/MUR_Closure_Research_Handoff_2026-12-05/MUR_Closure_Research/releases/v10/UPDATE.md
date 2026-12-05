# MUR V10 Native ExactFlicker and ExactSpecies Hardening

25 November 2026 · Lean 4.36.0

V10 supplies exact native phase clocks to the grouped-credit construction, corrects a selected omission pair by its exact intersection, adds native ExactSpecies and full indexed RSC fibers to the selected obstruction, and connects the strengthened gain to the existing square-horizon and FTDM endpoint receivers. All four new modules compile with warnings treated as errors and pass separate `leanchecker` replay. They contain 61 public theorems and 16 public definitions. The strict global surplus remains open. [Verification](Verification/V10Verification.json)

The review did not find a need to replace V9's physical carrier. Its ownership, reflection, reciprocal bounds and proper square onset remain essential. The improvement replaces selected coarse count envelopes with exact native counts and inserts stronger native species restrictions into those same physical sets. This distinguishes a proved construction from a more familiar estimate that might erase information needed later.

## Verified modules

| Module | Lines | Theorems | Definitions | Contribution |
| --- | ---: | ---: | ---: | --- |
| [NativePhaseClockFibers](Goldbach/Research/PairedContinuation/NativePhaseClockFibers.lean) | 210 | 12 | 4 | Exact physical phase decomposition and native signed-offset clocks |
| [NativeClockGroupedAdmission](Goldbach/Research/PairedContinuation/NativeClockGroupedAdmission.lean) | 285 | 13 | 4 | Exact pair intersection, exhaustive omission correction, physical floor and V9 nonregression |
| [NativeSpeciesSelectedObstruction](Goldbach/Research/PairedContinuation/NativeSpeciesSelectedObstruction.lean) | 336 | 24 | 6 | Native species/RSC partitions, rank separation, first-birth reciprocal clips and GPF bounds |
| [NativeHardenedAdmissionSchedule](Goldbach/Research/PairedContinuation/NativeHardenedAdmissionSchedule.lean) | 266 | 12 | 2 | Actual owner cap decreases, finite telescope, species budget and conditional native FTDM pair |

All use `ExactFlickerTheorem.Goldbach.Research.PairedContinuation` and disable implicit variables. The exact declaration lists, commands, source hashes, compiler-object hashes and logs accompany the verification summary.

## 1. Exact native clocks retain physical placement

Let the physical cofactor interval start at a and have length n. Let g be the retained native grouped mask, periodic with positive period P. Every offset has a unique decomposition:

```math
i=c+Pj,\qquad 0\le c<\min(P,n),\qquad
0\le j<J_c,\qquad
J_c=1+\left\lfloor\frac{n-1-c}{P}\right\rfloor.
```

The code proves this decomposition and its finite-cardinality identity. The exact base count is the sum of J_c over allowed original phases g(a+c). For an affine strike with coefficient A and signed offset u, each allowed fiber contributes the existing native `shiftedClockCountNat` at step A·P and offset A(a+c)+u. The new theorem `phaseWindowCount_eq_nativePhaseClock` identifies that sum with the original physical finite count. [Phase module](Goldbach/Research/PairedContinuation/NativePhaseClockFibers.lean)

For each fiber, the native clock retains the gcd solvability condition, reduced period and original phase. If d=gcd(A·P,m), the clock is empty unless d divides A(a+c)+u. In the compatible case its period is m/d and its phase uses the corresponding reduced inverse. The finite count includes the exact endpoint remainder. No independence or coprimality approximation is inserted. The supplier is the current kernel's [PrimeFlicker_Definitions](https://drive.google.com/file/d/1oalqjlq00H_oOMqWaHM8YA5C_djytD3h/view), specifically `shiftedClockCountNat_eq_intFloor_and_card`.

Lower strikes use u=0. Reflected congruences use u=−E. The equivalence between a congruence and signed integer divisibility is valid generally; converting it to natural divisibility of E−A·k additionally requires the physical clip A·k≤E. The reflected adapter exposes that clip, and the physical admission theorem obtains it through the inherited exact window equality.

The native mask still includes the mod-12 rail, retained lower-source exclusions, the new reflected source r, and the grouped reflected block. Full ownership is recovered by charging every omitted lower source. A periodic finite-source mask does not make full species or RSC classification periodic; V10 does not make that substitution.

## 2. Exact pair overlap strengthens grouped admission

Let O be all lower sources omitted from the retained wheel. Choose t,s in O. Write C_j for the exact native lower-strike clock mass on the retained mask. The exact union of the selected pair is:

```math
C_{\{t,s\}}=C_t+C_s-C_{\operatorname{lcm}(t,s)}.
```

This equality is proved from finite union/intersection cardinality and lcm divisibility. It needs no coprimality assumption and remains correct when t=s. Every source in O outside this pair is still charged explicitly. The resulting corrected lower mass is:

```math
L_{\rm native}=
\left[|g|-C_{\{t,s\}}-
\sum_{j\in O\setminus\{t,s\}}C_j\right]_+.
```

For each remaining reflected source j, V10 uses its exact clock count on the retained mask as an upper bound on its full-owned-row count. Subtracting their sum from the corrected lower mass gives `nativePairPhaseBound`. The final row gain is the maximum of this checked native candidate and the existing V9 short-window gain. Thus every valid V9 policy remains sufficient, even if a chosen pair is invalid or the new candidate is weaker. Invalid pair choices contribute zero to the new branch. [Admission module](Goldbach/Research/PairedContinuation/NativeClockGroupedAdmission.lean)

The actual physical row keeps:

```math
\max\!\left(p,\left\lceil\frac{3}{p}\right\rceil\right)
\le k\le
\min\!\left(
\left\lfloor\frac{M-1}{p}\right\rfloor,
\left\lfloor\frac{2M-r^2}{p}\right\rfloor
\right).
```

In particular, the proper reflected onset r²≤2M−p·k is retained. No restriction to prime or semiprime lower cofactors is introduced. The active reflected-block reduction is used only through its proved equality on the full owned physical row. A removed source can still strike the relaxed retained mask and is conservatively charged there; the proof does not incorrectly erase it from that larger set.

### Exact finite diagnostic

At M=2,097,153, p=17 and r=31, take retained lower sources and original grouped block through 7. The active reflected block is {5,7}; the omitted lower sources are {11,13}. The physical cofactor interval is 17 through 123,361. Its length is 123,345 and its retained period is 13,020. The main certificate uses 60 allowed phase fibers. [Diagnostic](Diagnostics/native_clock_pair_row.json) · [Reproducible script](Diagnostics/native_clock_pair_row.py)

| Count | Value |
| --- | ---: |
| Exact retained-mask base | 568 |
| Lower strike at 11 | 53 |
| Lower strike at 13 | 44 |
| Common lower strike at lcm(11,13)=143 | 3 |
| Exact lower omission union | 94 |
| Full grouped base in this two-omission example | 474 |
| Remaining reflected-veto upper sum on retained mask | 168 |
| **Native paired certificate** | **306** |
| Recomputed V9 singleton certificate | 132 |
| Actual grouped floor from independent physical check | 327 |
| Exact reflected-LPF novelty from independent physical check | 341 |

The certificate is 568−(53+44−3)−168=306. Relative to V9, the lower mass increases from 420 to 474 and the remaining-veto upper sum falls from 288 to 168, improving the certificate by 174. The remaining gap of 21 to the grouped floor is retained-mask veto overcount; the further gap of 14 to exact novelty is overlap among the remaining reflected vetoes.

These are arbitrary-precision integer diagnostics, separately checked against the physical row; they are not Lean numeral certificates. The universal count identities and inequalities are kernel checked. This is one row beyond the earlier anchor, not a survey of all four earlier target midpoints. It belongs in a telescope starting before source 31. Adding it again to the already-screened q=1447 endpoint bank would double-count a decrease already present there.

## 3. Native ExactSpecies hardening changes the available reciprocal bounds

V10 partitions the unchanged selected joint remainder by both endpoint species and by both complete native `IndexedRSC5Tuple` records. The RSC partition refines the species partition, and both finite sums equal the original physical cardinality. The physical addresses and selected masks remain attached to every member. A record alone is not asserted to identify an entire factorization. [Species module](Goldbach/Research/PairedContinuation/NativeSpeciesSelectedObstruction.lean)

The native classifier includes Unit plus the 13 non-unit species. The selected upper prime-product row is split exactly into its square diagonal and distinct-prime rank-two branch. This is essential: generic P_B includes all squarefree `PureP(k)` for k≥2. It is not globally interchangeable with semiprime. The stronger upper restriction is used only for a proved prime-by-prime row or after the canonical native horizon establishes it. The lower reflected endpoint retains arbitrary rank.

For an actual selected upper cofactor k with prime owner ell, let s be the lower endpoint's native species and let b_s=`speciesMinBirth s 5 7 11`. V10 derives the eligible source triple 5,7,11 from the existing lower LPF≥5 condition; it adds no eligibility assumption. The native first-birth and GPF theorem then yields:

```math
b_s\le 2M-\ell k,\qquad
k\le\left\lfloor\frac{2M-b_s}{\ell}\right\rfloor,
```

```math
\operatorname{GPF}(2M-\ell k)
\le\operatorname{speciesGPFMaxBound}(s,5,7,11,M-1).
```

`nativeSelectedCofactorFiber_eq_clipped` proves equality between the original selected species fiber and its more tightly described prime-cofactor row. Its upper endpoint is:

```math
U_{\ell,s}=\min\!\left(
\left\lfloor\frac{2M-3}{\ell}\right\rfloor,
\left\lfloor\frac{2M-b_s}{\ell}\right\rfloor\right),
\qquad
L_\ell=\max\!\left(\ell,\left\lfloor\frac M\ell\right\rfloor+1\right).
```

The lower-composite condition, its LPF interval, both species, and the native GPF bound remain in the equality. The companion prime-count quota is at most π(U_ell,s)−π(L_ell−1), with natural truncated subtraction. That quota can be loose if masks are discarded or it is summed independently over species. The stronger exact fiber equality is the object to carry forward. Species whose first birth exceeds M−1 have empty lower fibers. These results use [GPFownershipRules](https://drive.google.com/file/d/1dEOcXqlfYwCAl0w8kRK9xkIff5uCTHVj/view) and [UniversalExactSpeciesDensities](https://drive.google.com/file/d/191Djd83OLIERM5yZE8JMeE3M13vTAxZB/view) under their actual hypotheses.

## 4. Native source progression reaches the FTDM endpoint receiver

The pair choice, retained wheel and omission policy may vary with both reflected stage and lower owner. `concrete_native_clock_row_step` spends only a proved decrease in the actual grouped cap. The low-owner branch explicitly has zero gain, preserving inherited headroom. Summing over actual earlier owners and the native consecutive-prime path proves:

```math
\mathcal B_{\rm final}+\sum_{i<n}\mathcal G_{\rm native}(i)
\le\mathcal B_{\rm initial}.
```

The canonical singleton cover discharges the coverage obligation for arbitrary retained cutoffs. The terminal receiver for M≥26 remains conditional on:

```math
\mathcal B_{\rm initial}(M)+K_{\rm phase}(M,T)
<\bigl(\pi(2M-3)-\pi(M)\bigr)+\mathcal G_{\rm native}(M).
```

Given this inequality and the stated source-policy hypotheses, the proof constructs primes a,g with 3≤a<M<g and a+g=2M. For every anchor A≥1, it constructs native `FTDMPrimeSource A` records with grid reconstruction and both exact square-onset endpoint pulses equal to one. [Schedule and receiver module](Goldbach/Research/PairedContinuation/NativeHardenedAdmissionSchedule.lean)

The species route also connects exactly: `canonical_native_species_margin_iff` expresses the existing budget comparison as the exact selected species-row sum being less than the actual prime-pair success carrier. This equality exposes the required comparison; it does not establish its strictness. Full screening can reduce the excess to zero while leaving the condition “the success carrier is nonempty” as the remaining task.

```mermaid
flowchart TD
  C["Native exact phase clocks"] --> R["Physical row gains"]
  R --> T["Native source telescope"]
  S["Exact species and RSC fibers"] --> J["Selected obstruction budget"]
  T --> M["Strict surplus obligation"]
  J --> M
  M --> P["Physical PA–PA pair"]
  P --> F["Native FTDM endpoints"]
```

## 5. Source and correction ledger

Eighteen current files were retrieved for this focused review: six phase/FTDM sources, ten species/ownership/reciprocal/Catalan Lean sources, and two newly available `_a_NOTES` documents. Fifteen Lean sources match the restored native snapshot byte-for-byte. The current V39 reciprocal-band file was inspected but not independently replayed here as a whole module. The two notes are mathematical handoffs, not compiled evidence for their combined proposed declarations. Full retrieval identities and hashes are retained in [the phase receipt](Verification/SourceReview/CurrentNativeSourceReceipt.json) and [the species receipt](Verification/SourceReview/CurrentSpeciesSourceReceipt.json).

| Topic | Verified state or correction | Consequence |
| --- | --- | --- |
| Physical sets | V9 ownership and clips remain in the proved bridge | Improve counts on those same sets |
| Native clocks | Exact original-phase finite counts now feed admission | Avoid unnecessary full-period count losses |
| Pair overlap | Exact lcm intersection removes one duplicate charge | Other overlaps still require proof |
| P_B and rank | P_B includes all squarefree ranks≥2 | Restrict rank only under proved horizon/row hypotheses |
| Pven | Native proper-composite partition separates the prime seed | Do not charge the owner's prime as a proper composite |
| Exponent clocks | Native all-exponent sum is multiplicity mass | Do not treat it as union cardinality |
| Placed prefix | Native waveform breakdown includes proper-onset rescue | A raw wheel count alone does not describe the full PA prefix |
| RSC and position | Full records partition actual selected addresses | Do not infer address or complete factorization from a species label alone |
| Chiral weighting | Native reflected weighting retains its sign | No cancellation of the reflected chiral product is used |
| Historical capstone | No repair of `full_MUR_success` or its reported `sorryAx` dependency | New clean declarations do not certify that historical theorem |

The current `CatalanCorrelatedOwners` source contains 30 excluded tactic lines and is not imported by V10. The detailed source review records which statements are usable suppliers and which still require a selected physical-mask bridge. [Species review](Verification/SourceReview/NativeSpeciesSourceReview.json) · [Phase review](Verification/NativePhaseSourceReview.md)

## 6. Verification scope

The pinned compiler is Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib is pinned to `8f0b06a5e55dda386538d4d631fca67d6a523055`. All 77 public declarations have complete foundation queries. Their union is exactly `{propext, Classical.choice, Quot.sound}`. Every new proof module has zero prohibited complete-token and raw-substring hits, including comments, and no continuous carrier or prohibited continuous import. All modules are below 800 lines. Separate kernel replays and a joint import check pass. [Runtime](Verification/RuntimeVersions.json) · [Verification](Verification/V10Verification.json)

The import-delta gate introduces zero external modules outside the inherited verified union. Predecessor source and object evidence is frozen and hash matched; it was not replaced by a claim of a fresh whole-kernel replay. The literal prohibition across all inherited dependency text remains unsatisfied because documented native comments/identifiers and standard-toolchain occurrences remain. Required foundation-query files are identified separately. V10 is not labeled 100% compliant with that whole-dependency literal rule.

The eight requested invariant lanes remain explicit: pure PA–PA endpoint success; full square-horizon first ownership with arbitrary lower cofactor rank; OMC six-cardinality conservation; chiral sign; One-Arm Ratchet; factorial/K-orial/squarorial anchors; native mod-12 split; and honest conditional closure. The new code directly connects the ownership, native phase and PA–PA receiver lanes. It does not newly prove the complete OMC6/chiral, ratchet, anchor or legacy demodulator integration. Existing results in those lanes retain their separate scope.

## 7. Next proof sequence

1. Extend exact pair clocks to finite grouped omissions and remaining reflected unions using collision-aware native allocation. Same-arm intersections use the exact lcm clock; opposite-arm intersections must retain the native two-offset compatibility condition. The local 21 and 14 gaps identify concrete overcounts, not a universal gain estimate.
2. Refine selected species rows with owner-specific eligible source triples obtained from native consecutive-prime rules, and connect exact address/exponent selectors before aggregating. Keep all lower ranks, the square diagonal and both endpoint masks.
3. Specify a growing reflected policy and derive independent quantitative bounds for its initial cap, final screened capacity, native prime supply and total native gain. Prove the strict surplus on the actual residual domain. Exact cardinal identities alone are insufficient.
4. Use the project's anchor/coset bisection and native promotion rules to prove continuation of that strict surplus. Preserve full waves, original phase, proper-onset rescue and the declared frame transition. Then complete the OMC6/chiral and legacy decoder crosswalk and independently replay the repaired historical capstone.

No fixed reflected bank through 31 is proposed as a global solution, and no global Goldbach closure or Peano escape is claimed by this release.
