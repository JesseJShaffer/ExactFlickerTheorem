# 5UP h_bridge review: exact sets and phase transfer

**Research checkpoint, 2026-09-25 (America/Phoenix).** This note distinguishes an exact set identity, a counterexample to the currently quantified Layer 10 bridge, and viable new proof obligations. It is not a claim of a Goldbach proof.

## Source and build scope

- The named [FiberSpace-Sept25_V2 folder](https://drive.google.com/drive/folders/1mdmzYuBdwapA_N25udnBOkSfJ_0T09fy) listed **zero files** when inspected. The most recent available source snapshot was [FiberSpace-Sept25_V1_3_1](https://drive.google.com/drive/folders/1bV1iCAffPBJpcvX0kDup9VORh7irBiV8). No V2 build or source claim is inferred from the empty folder.
- The [September 25 LedgerLog](https://drive.google.com/drive/folders/1bqp_nt-DHLfO47H7iCzF8Ed_aABBO4Ay) records the V1_3 baseline and a user-reported isolated build of the Track B phase module. The inherited full build log reports 9,434 jobs for V1_2; it is not a fresh full V1_3_1 or V2 build.
- The [LedgerLog2 research review](https://drive.google.com/file/d/1beGPJ6TiHzh8X9Ty7XLOSOoTJhO1MYO8/view) gives the signed OMC and overlap results, including failed absolute bounds. The [Development findings index](https://drive.google.com/file/d/1ipBZ1GNWEUiCsv8OG2wNSOh01-E0-6ju/view) flags the universal `h_bridge` as an open truth test (K6) and separates the physical offset universe from a prime-source window (K12). The codec/HPC portions of Development do not establish an arithmetic inequality for `h_bridge`.

## 1. What the kernel already proves exactly

Let `U_M = midpointParitySpace M`, with lower and upper endpoints `M-R` and `M+R`. Let `P_M = oddPrimeGenerators M`. The file [ExactTelescopingBridge.lean](https://drive.google.com/file/d/1-E9tjCL7YUrV-lpgQQ-OyDj8vqS_uupl/view) defines

\[
F_M=\{R\in U_M:\forall p\in P_M,\ \neg\operatorname{PairedObstructs}(p,R)\}.
\]

[LPFPhysicalDiscrepancy.lean](https://drive.google.com/file/d/16Fz5e3kyPmgDiqbc2dxe_byAow2GDYBl/view) proves, for `M ≥ 3`, `finalOddSurvivors M = goldbachZeroMultiplicitySet M`, and, by the existing reflection/cardinality theorem, `#F_M = #(goldbachSet M)`. [LPFExactTelescope.lean](https://drive.google.com/file/d/1D1NnX8RBWikyxJb2EHCumDPrPwCC3MGx/view) proves the exact physical recurrence. Together they give the already stated theorem

```lean
physical_telescope_eq_goldbach_card (M) (hM : 3 ≤ M) :
  finalSurvivorsTelescope M (continuousParityCapacity M)
    (oddPrimeGenerators M) (physicalSBeforeOdd M) (physicalNewHitsOdd M) =
    ((goldbachSet M).card : ℝ)
```

This is the sought **exact set theoretic bridge at the physical anchor**. A second existing theorem, `telescope_evaluates_to_discrete_survivors`, permits replacement counts only when `S_before p = physicalSBeforeOdd M p` and `N_p p = physicalNewHitsOdd M p` for every active odd prime. Those equalities are the essential typing contract for any proposed bridge.

The exact signed criterion is also present: `goldbach_pos_iff_physical_discrepancy_lt` says that positivity is equivalent to `physicalSignedDiscrepancy M < physicalIdealMass M`. The equality bridge therefore transfers the problem to a strict residual bound; it does not supply that bound by itself.

## 2. The current all-anchor h_bridge fails

[FiberSpaceUnconditional.lean](https://drive.google.com/file/d/1rZ65_19rl3wL11zqUYwaM3vZmF-cQVJx/view) instantiates [FiberSpaceMasterTheorem.lean](https://drive.google.com/file/d/1pYvh90MNVx18gtKRxjd9v8vlWtofg1mh/view) with a **fixed physical** `survivorsBeforeOdd M p` at every anchor, while `translatedN M a p` counts strict hits after shifting its offsets by `a`. It assumes, for every `a` in the full CRT period,

\[
T_a:=\operatorname{finalSurvivorsTelescope}
 (M,C_M,P_M,\operatorname{invariantSBefore}(M),\operatorname{translatedN}(M,a))
 \le \#\operatorname{goldbachSet}(M).
\]

The following finite instance contradicts that inequality using the source definitions:

| Quantity | Exact value for `M = 6` |
|---|---:|
| `P_M` and CRT anchors | `{3}` and `{0,1,2}` |
| `U_M` and parity capacity | `{1,3}` and `2` |
| `survivorsBeforeOdd 6 3` | `{1,3}` |
| `localRayCount 6 3` | `1`, because `3 ∣ 6` |
| `goldbachSet 6` | `{5}` (lower endpoint of `5+7=12`), cardinality `1` |

At anchor `0`, `R=3` gives endpoints `(3,9)`; the upper endpoint has a **proper** obstruction by `3`. `R=1` gives `(5,7)` and survives. Hence `translatedN 6 0 3 = 1`. At anchor `1`, the shifted offsets are `2,4`, giving endpoint pairs `(4,8)` and `(2,10)`; neither is obstructed by `3`. Hence `translatedN 6 1 3 = 0`. The one-stage survival fraction is `2/3` and the stage discrepancy is `3N - 1·2`. Thus

\[
T_0=2(2/3)-(3-2)/3=1,
\qquad
T_1=2(2/3)-(0-2)/3=2>1=\#\operatorname{goldbachSet}(6).
\]

Anchor `1` really belongs to `Finset.range 3`. Anchor `2` has one strict hit and `T_2=1`, so even the proposed *average* bridge fails here: `(T_0+T_1+T_2)/3=4/3>1`. This is a hand-checked evaluation of the Lean definitions and an independent exact rational Python check; it has **not** yet been compiled as a Lean counterexample theorem.

The Layer 10 conditional theorem remains logically valid. Its specific universal `h_bridge` cannot be discharged for all `M≥3`, because the `M=6` instance is false. Replacing `∀ a` by `a=0` gives an exact bridge but loses the all-anchor averaging inference: local phase cancellation does not say the physical phase has nonpositive discrepancy.

## 3. Exact phase-defect identity to formalize

For fixed `M`, write `N_a(p)=translatedN M a p`, `N_0(p)=physicalNewHitsOdd M p`, and `f_q=stageSurvivalFraction M q`. The `S_before` terms are the same at all anchors, so subtraction of the two telescope formulas gives the finite identity

\[
T_a-\#\operatorname{goldbachSet}(M)
=\sum_{p\in P_M}\bigl(N_0(p)-N_a(p)\bigr)
    \prod_{\substack{q\in P_M\\q>p}}f_q.
\]

It follows that the universal Layer 10 bridge is **equivalent** to a pointwise lower bound on weighted translated strict hits, with physical phase `0` as the asserted global minimum of that hit sum. The `M=6,a=1` calculation shows why such a minimum is unavailable. This identity is a useful diagnostic: it identifies the exact phase transfer term that an alternative theorem must control, including boundary and proper-endpoint effects.

Lean next step: add a small `BridgePhaseDefect` module importing `FiberSpaceUnconditional` and `LPFPhysicalDiscrepancy`; prove the formula by `Finset.sum_sub_distrib`, `stageDiscrepancy` expansion, and `physical_telescope_eq_goldbach_card`. Then formalize the `M=6,a=1` counterexample with `norm_num` or `decide` **only for exploratory evaluation**; the final proof-policy version should use explicit finite-set membership and arithmetic tactics rather than `decide`/`native_decide`.

## 4. Valid set based proof routes

### A. Physical obstruction union and signed multiplicity

Define `A_p={R∈U_M: PairedObstructs p R}`. The exact identity is

\[
F_M=U_M\setminus\bigcup_{p\in P_M}A_p,
\qquad
\#F_M=\#U_M-\#\bigcup_{p\in P_M}A_p.
\]

The [LPF paired partition](https://drive.google.com/file/d/1tHfyWToV6VbfFvMPrQJJvO7FyO0vD5gj/view) already has disjoint least-owner slices. The [finite Bonferroni module](https://drive.google.com/file/d/1VKPkZPjOTHwX0o6Fqrwru6S3WtI1BRpn/view) and LedgerLog2 signed-overlap work can supply exact intersection reindexing. The proof-critical target is a **strict noncoverage** theorem `#(⋃A_p)<#U_M`, ideally by an injective charge or a signed intersection bound retaining cancellation. The partition identity alone is an equivalent formulation of Goldbach; a new uniform strictness argument is required.

### B. Prime-source covering on a physical window

The Development K7/K12 observations suggest choosing lower endpoints `x` that are *already prime*, preferably in `sqrt(2M)<x≤M`. Define the finite source set `P` and covering fibers `B_q={x∈P:q∣(2M-x)}` for `q≤sqrt(2M)`. For these `x`, an unblocked complement `2M-x` is prime, with proper-divisor and boundary cases handled explicitly. The exact target is `#(⋃B_q)<#P`, plus a separate check for sources below the window. This may make the union structure easier to bound, but the cardinality comparison is a new theorem and cannot be imported from the physical `U_M` ledger without an explicit map.

### C. Track B canonical ray and phase-compatible owner slots

The [September 25 phase checkpoint](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view) and [phase compatibility module](https://drive.google.com/file/d/17LWea7Hrl2pM0D3-E-H_IsMWHqb6yOgP/view) show that `AntiShieldAllBlocked M N` injects the physical canonical-ray offsets into phase-compatible `(side, owner, cofactor)` tail slots. The existing conditional closure applies if an **explicit cutoff policy** gives a strict slot-capacity bound below the ray population. Intersection counts of proper tail-stage sets on the physical ray, retaining signed overlaps and endpoint exceptions, are a precise next target. The [revised Track B path](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view) proposes finite Bonferroni after the nested phase adapter. A single canonical ray can be empty for some choices of cutoff; population and capacity must be checked for the same `M,N`.

## 5. Recommended execution order

1. Record the `M=6,a=1` Layer 10 counterexample in Lean, then mark that universal hypothesis as a tested false route. Keep the existing compiled theorem as a valid conditional result.
2. Expose the already proved `physical_telescope_eq_goldbach_card` as the canonical **physical** bridge and give arbitrary anchor data a separate type or compatibility predicate. Avoid substituting translated hits into the physical set identity without a transport theorem.
3. Prove the finite phase-defect formula above. Use it to test any proposed anchor selection or transport correction before building more phase infrastructure. The plain all-anchor average correction also fails at `M=6`.
4. Choose one strictness target for the next kernel increment: the full physical union, a prime-source covering window with an explicit map, or the Track B ray/slot union. For each, specify the domain, endpoint exceptions, exact set equality, and the independent strict bound in the theorem statement.
5. When V2 source appears, compare its bridge/phase modules against this example and run a fresh build and axiom audit. At review time its Drive folder was empty, so no V2 verification is asserted here.

**Status:** exact physical bridge verified in the inspected source; universal translated `h_bridge` refuted by an exact finite instance; strict noncoverage remains open. The set theoretic routes identify concrete next lemmas without turning an identity into a claimed positivity proof.
