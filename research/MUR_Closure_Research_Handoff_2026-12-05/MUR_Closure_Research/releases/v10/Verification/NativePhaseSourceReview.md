# V10 native phase source and mathematical review

## Outcome

The reviewed `NativeClockGroupedAdmission.lean` preserves the native physical row, reciprocal interval, reflected square onset, lower first ownership, and target-specific mod-12 phase. Its new count supplier uses the kernel's exact signed-offset Flicker clocks. Its conclusions remain finite lower bounds on the existing grouped admission floor; no uniform positivity or global closure premise is hidden in the construction.

This is a focused mathematical source review. Compilation, declaration-dependency audits, and independent replay are recorded separately in the two modules' verification JSON/logs. Six directly retrieved current-kernel files were byte-identical to the restored native sources; metadata and hashes are in [SourceReview/CurrentNativeSourceReceipt.json](SourceReview/CurrentNativeSourceReceipt.json). No native source copies are included here.

## What the new count proves

`NativePhaseClockFibers` partitions the actual window `k = a+i`, `i<n`, uniquely as

\[
k=a+c+Pj,\qquad c<\min(P,n),\qquad
j<J_c=1+\left\lfloor\frac{n-1-c}{P}\right\rfloor.
\]

For each retained-good phase, it calls the native `PrimeFlicker_Definitions.shiftedClockCountNat` with stride `A*P`, the actual offset `A*(a+c)+u`, and exact length `J_c`. The native supplier keeps its gcd compatibility condition, reduced period, and original-phase floor difference. Thus the finite count is not replaced by an average density or an unplaced CRT residue count.

V9 already retained the exact physical grouped mask. Its selected cycle lower and upper estimates could lose information in short windows. V10 supplies exact retained-mask counts and exact individual source-hit counts on that same window. For two omission sources, the common-hit clock at `lcm(t,s)` is removed once, giving the exact pair-union charge.

## Review checks

| Point | Finding |
|---|---|
| Physical window | `groupedCofactorLower` keeps the reciprocal lower clip and `k≥p`; `groupedCofactorUpper` keeps both `U/p` and `(E-r*r)/p`. The exact inherited physical-floor equality connects this interval to natural reflected divisibility. Empty clipped windows remain empty. |
| Native phase and ownership | The full mask retains the target-specific residue set, all earlier lower-source exclusions, reflected `r` incidence, and the grouped reflected exclusions. The physical bridge requires prime `p` and `r` and recovers the existing LPF-owned cofactor row of arbitrary rank. |
| Pair may coincide | No distinctness assumption is required. If `t=s`, `lcm(t,t)=t` and the pair-union formula charges that source once. Finite-set removal also removes it once. |
| All lower omissions | The new component uses `O = earlierPrimeSources p \ L₀`. The selected pair is charged as a union; every source in `O \ {t,s}` remains in the explicit sum. Physical validity requires both selected sources to belong to `O`. |
| Previous omission policy | The old V9 component still requires its explicit `hD` and complete `hcover` hypotheses. They are retained in the new concrete bound theorem. |
| Active reflected block | Erasure is justified on the full owned physical row through `physical_grouped_floor_active_block`, with `p` prime, `U≤E`, and `p∤E`. It is not asserted as an equality of the relaxed retained-lower mask. |
| Conservative residual charges | An erased source can hit the relaxed mask even when it is inert on the full owned row. Its exact relaxed-mask count is still an upper bound and may be charged conservatively. Intersections between other omission groups and between remaining reflected vetoes can also remain overcounted. |
| Nonregression | `concreteNativeClockRowGain` takes the maximum of the existing V9 policy and the new clock bound. The new component is not claimed to dominate every earlier bound by itself. An invalid pair sets only the new component to zero. |
| Positivity | Theorems establish finite `≤` bounds. They do not assume or prove a positive margin uniformly in the midpoint, source owner, or admission index. A positive numerical row is not a global supply theorem. |

## Native source cautions that remain relevant

**Proper square onset and rescue.** The kernel's `QuotientWaveShearCRT.placedWaveWindowBreakdown` includes complete raw-coprime periods, the actual remainder, and a rescue count for proper-stage survivors excluded by raw wheel coprimality. Its exact placed-prefix theorem proves the sum equals the proper bilateral stage-coset count. V10's composite-credit branch inherits its proper reflected square clip. A future broader PA capacity receiver must preserve the rescue distinction rather than replacing the proper stage filter globally by bare coprimality.

**Multiplicity is not a union count.** `ExactSpeciesBridge.affine_bigOmega_mass_eq_sum_shiftedClockCount` is an exact all-exponent RSC mass identity. It counts factor multiplicity, so it cannot be substituted directly for disjoint obstruction cardinality. The new pair correction explicitly accounts for its selected overlap instead.

**Species and full placement.** `ExactFlicker.pulseGridFlickerPoly_eq_quotientZoneFlickerPoly` preserves both quotient-wave and residue-slot monomials and exact species. The quotient-zone construction uses the full GPF-power shell precursor; it is distinct from division by one GPF factor. Full species/RSC classification is not assumed periodic merely because the retained finite source mask is periodic.

**PA production requires its premises.** `exactFlicker_square_horizon_pure_PA` gives an exact PA quota only after all-source screening and physical square-horizon fit are proved. Species conservation and the FTDM prime-carrier identity alone do not produce a positive PA quota. This count module does not replace the OMC conservation or chiral transport theorems.

## Evidence boundary

The new phase-fiber and grouped-clock modules have direct source hygiene checks and separate compilation/replay evidence. Some reviewed native dependencies still contain literal excluded text in comments or existing identifiers. The focused review therefore does not certify the entire transitive native source tree as satisfying the literal text contract. Current-source identity, proof dependencies, and source-text hygiene remain separate recorded claims.
