# Native promotion and quantitative credit admission

This is a narrow crosswalk of the existing compiled sources into `CreditAdmissionBound.lean`. No native file, frozen diagnostic, or prior proof module was changed. No numerical scan was performed.

## Applicable unconditional native estimate

[CatalanCorrelatedOwners.lean](https://drive.google.com/file/d/1FA2fn2t3u3-qnNqhpBiiAWyx2F-Q4gi0/view) is present in the compiled native baseline, with manifest SHA256 `7a6f4a530c339716f68a8ba92f1a2c9fd6f1431704cf05effac4f19b405096a2`.

Its `mem_cleanJoint` theorem, for prime owners p,r and both physical endpoints at least two, identifies the cleaned cell with exactly the proper composite endpoints having least factors p and r. Its `t11_lower_le_cleanJoint` theorem proves

\[
|\mathrm{rawJoint}|-(V_{\mathrm{lower}}+V_{\mathrm{reflected}})
\le |\mathrm{cleanJoint}|.
\]

It needs no surviving witness or positive-surplus assumption. The new bridge takes the physical lower set to be the image of the existing joint cofactor carrier under k↦p k. On this set the lower least factor is already exactly p, so every earlier lower-source veto is empty. The native cell becomes exactly the image of `jointComplementOwnerRow`.

Writing C_r=`jointProperCredit E L U p r`, the resulting finite estimate is

\[
F_{p,r}=\left(|C_r|-\sum_{t<r\;\mathrm{prime}}
 |\{k\in C_r:t\mid E-pk\}|\right)_+
\le |\mathrm{jointComplementOwnerRow}_{p,r}|.
\]

Every veto retains its exact native clock condition: gcd(p,t) divides −E and the cofactor lies at `clockPhaseInt p t (−E)` modulo `clockPeriod p t`. This includes noncoprime strides, resonance, the actual square onset, and all cofactor ranks. The compiled native `dvd_wave_iff_clock` is used directly. The companion native `shiftedClockCountNat_eq_intFloor_and_card` is an exact clipped floor-count interface for a single positive modulus; it must still be restricted to the actual joint carrier when used for these vetoes.

`CreditCutoffPromotion` identifies the novelty of the next consecutive prime with this reflected-LPF row. `CreditBankGrowth` proves the exact retained-cap recurrence. If N_p is the old uncredited cardinal and b_p the inherited collision cap, the usable floor is `(F_{p,r}−(N_p−b_p))₊`. The new module proves both its row bound and its sum over the unchanged `promotionEarlierOwners`, then obtains

\[
B_{\mathrm{next}}+\sum_p(F_{p,r}-(N_p-b_p))_+\le B_{\mathrm{old}}.
\]

This is an unconditional quantitative producer. The floor may still vanish because the reflected veto sum can charge overlapping addresses repeatedly; no uniform positivity is claimed.

## What the other promotion theorems supply

| Existing source/declaration | Exact contribution and limit |
|---|---|
| `PnPlusOneFlickerEvolution.pnPlusOne_survivor_card_evolution` | Complete-wheel unit count multiplies by q−1. It does not identify the prime donor count in one prescribed physical clip. |
| `transported_flicker_roots_and_bilateral_pn1_continuance` | Complete bilateral coset count is \(|C|(q-\omega_E(q))\); clipped tracks use the exact native phase counts. Assumptions include positive stride, q≥3, coprime stride/source, and C⊆range(stride). |
| `fullSlot_wave_clock_and_nextPrime_first_owner` | A next-source pulse is the actual first owner when the full earlier source alphabet divides the wheel, the old slot is wheel-coprime, and the physical endpoint is above one. |
| `waveExternalStrikeCount_prefix_diff_and_period_sum` | Exact reciprocal raw-strike prefix difference, full-cycle conservation and a first-owner upper bound. It does not give a positive first-owner lower count. |
| `high_primorial_pn1_corrected_continuance` | Its local survival conclusion explicitly assumes `B_X + O_X < S_n`. |
| `pnPlusOneContinuanceCertificate_witnessNext_pos` | Its positive-next-count conclusion explicitly assumes a strict turnover margin. |
| `CosetContinuation.unbounded_prime_pairs_on_coset` | Supplies arbitrarily large prime pairs in each target residue class; the exact target is existential, not prescribed. |

The earlier recorded Pn+1 and CosetPromotionApplicability audits retain their statuses. The current factorial full-Wave-0 and sibling files remain source-inspected only in this environment. Their source-generation and sibling debit laws do not supply a universal prescribed-target donor surplus.

## Terminal horizon and residual domain

For every guarded reflected endpoint g≤V, every composite has a proper least prime factor at most sqrt(V). Therefore a contiguous credit bank containing every prime through sqrt(V) covers `jointRejectedCofactors` exactly. The existing `jointRejected_card_eq_owner_sum` already records the disjoint LPF accounting. On the upper raster V=2M−3, the full credit cap consequently reduces to the actual aligned row losses. **This terminal full-cap equality is an algebraic consequence of the existing LPF partition and row balance, not a newly compiled terminal-cap identity in this continuation.** Its separate Lean adapter has not been added here. This finite-completeness observation leaves positivity of the candidate count beyond final-source capacity as an explicit endpoint obligation.

The compiled `ValidGoldbachEvenRules.goldbach_or_residualMidpoint` reduces the unresolved midpoint domain to `4≤M ∧ ¬Prime M ∧ ¬Prime(2M−3)`; `residualMidpoint_six_le` derives M≥6. There is no added M≥129 premise. `PrimorialWaveSteps.wave_coverage_iff` further removes already successful anchor-complement, diagonal-midpoint and valid boundary-donor targets from a fixed target wave, with positive W, B≥6, and each boundary donor B−d prime and d≤B. These reductions should be preserved when the eventual quantified gain estimate is stated.

The finite prefix through E=4,194,304 keeps its independently compiled status; the stronger E=223,093,290 prefix remains source-inspected only. The fixed-Q31 ceiling is unchanged. This module adds an exact quantitative route for admitting new sources; it does not replace the outstanding all-residual-target inequality with an assumed survival gate.
