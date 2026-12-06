# Phase 5 research seal — 2026-12-05

## Scope and mathematical result

All source edits and artifacts for this seal are inside `research/LegendreLMT/`. The three Phase 5 Lean modules are pure `ℕ`/`ℤ`/`ℚ`, contain 399, 153, and 261 lines respectively, and each builds to an `.olean` below 150 KB. They contain 15, 14, and 17 public theorem declarations, all registered in `AxiomAudit.lean`. `PhaseThreeRankTwoSpecies.lean` contains the shared finite-binomial and physical-species lemmas needed by the new modules; its 29 public theorems are also all registered. It is an existing module and is now 833 lines; the three named Phase 5 deliverables satisfy the requested 400-line limit.

* `PhaseFiveMultiFaceAndTriangularGeode.lean` proves the finite-carrier multi-face identity for `d ≥ 2`, `1 ≤ h < d`, and `rank x ≤ d`, with explicit `(4,2)` and `(8,3)` forms. Its triangular geode has a rank-cap-free odd-degree minorant and even-degree majorant for every natural rank, including degrees 3, 5, 7 and 4, 6. The all-arm rank-sum lemma applies to paired Goldbach and twin-arm clear conditions. The physical `Q₂` count is a disjoint sum of squareful and squarefree ordered-triprime rows, using `actualProperSources` with the local square-onset condition. The concrete row `106913 = 17·19·331` has proper sources `{17,19}` and `331² > 106913`.
* `PhaseFiveDiscreteBandEnergyAndOddModeDetector.lean` proves rational reversal involution, even/odd reconstruction, zero DC on every odd vector, nonnegative band energy, even/odd decoupling, strict odd-mode visibility under the stated separation hypothesis, and `(0 < D+R ∧ 0 < D-R) ↔ |R| < D`.
* `PhaseFiveFTDMDecoderAndBandReversibility.lean` proves quotient/remainder coordinate equivalence for positive anchor `A`, exact `A·t_wave+r_slot=d·u_cof+rem` shear, mod-4 phase retention when `4∣A`, and noninjectivity of the coarse quotient alone for `A≥2`. It partitions each half-open physical interval into left sliver, aligned whole tiles, and right sliver. Raw periodic, zero-mean discrepancy vanishes on complete tiles; every Geode moment and mod-4 rail moment is additive over the three physical pieces.

The raw periodic hypothesis in the complete-tile discrepancy theorem is essential. Arbitrary nonperiodic owner masks can change within a complete tile: on `[0,4)` with `A=2`, the mask `f(0)=1` and `f(1)=f(2)=f(3)=0` has a nonzero complete-tile sum. Consequently the formal result does **not** claim that every nonperiodic discrepancy is confined to slivers. The multi-face equality needs its rank cap; only the triangular odd/even inequalities remove that cap. Band-energy strict visibility needs the sine-family separation premise. These statements do not supply a pointwise positive prime count on every Legendre shell.

## Native Flicker and physical receipt

The receipt follows the kernel's `PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator` and `PrimeWavePulseFlickerBridge.squareOnsetPrimePulse`: a source `p` fires at physical `x=A·t_wave+r_slot` when its adjacent quotient pulse `⌊x/p⌋−⌊(x−1)/p⌋` is one, and is a composite obstruction only after `p²≤x`. `PhaseThreeGeodeFaces.mem_actualProperSources_iff` identifies exactly the prime, square-onset, and divisor conditions. The Python paths `source_bank`, `proper_sources`, and `shell_case` generate prime sources by additive first-hit recurrence, check each recorded pulse, and preserve `u_cof` and `rem` through `divmod(x,p)`. The FTDM decoder verifies `(t_wave,r_slot)=divmod(x,A)` and reconstructs every address. No destination prime table is read.

Two fresh `python3 -B` interpreters produced byte-identical `receipt_phase_five_geode_band.json`, SHA-256 `37947fed51a1e7fbd1fae33318b50b5a1eb63252f0338f66d67d2722101dbba9`. Its finite checks include:

| Physical check | Exact result |
|---|---|
| `106913` proper-source witness | `{17,19}`, rank 2; terminal `331` is above square onset |
| `D=427=7·61` gate | Both sign rails have `(-1,0,+1)=(58,64,58)` and admission `61/90` |
| Odd band vector `(1,0,0,-1)` | DC `0`, cosine `0`, sine `2`, energy `4`; `D=3`, `R=1`, so `D−R=2>0` |
| Prescribed `N=10000`, `A=30030` shell | `[100000001,100020001)`; 20,000 addresses, 1,081 prime rows, 5,772 rank-two rows, 49,672 proper-source events |
| Three-piece shell cut | `[20000,0,0]`; no full 30,030 tile fits this particular shell; moments `k=0..3` conserve on rails 0, 1, 3 |
| Supplemental longer physical clip | Two full tiles; signed periodic weight `+1` at residue 0 and `−1` at residue 15000 gives sliver/tile/sliver sums `[-1,0,+1]` |

These are finite-carrier checks of the formulas. The Lean declarations carry their quantified finite-set conclusions independently of the sampled numbers.

## Verification

`lake -d research/LegendreLMT build --wfail` passed (5,633 jobs). `LEAN_NUM_THREADS=1 lake env leanchecker` passed on all three new modules, modified `PhaseThreeRankTwoSpecies`, and `AxiomAudit`. The local `AxiomAudit.lean` has 294 `#print axioms` registrations; the warning-as-error audit output has 294 entries and no axiom beyond `propext`, `Classical.choice`, or `Quot.sound`. `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/LegendreLMT --mode eft --json` passed with `violation_count=0`. This invokes the Tracking audit read-only and writes nothing outside this workbench.

### SHA-256 and size receipts

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `PhaseFiveMultiFaceAndTriangularGeode.lean` | 16,355 | `2a7908b27ecf2374370d1952b234ccd31fd27816ebd6fe222f81fd8704e19796` |
| `PhaseFiveDiscreteBandEnergyAndOddModeDetector.lean` | 5,735 | `62f76a8a934880c6e8332c16f578da1a2fbd32bc4adc05e8c39cf048c75a2e82` |
| `PhaseFiveFTDMDecoderAndBandReversibility.lean` | 10,639 | `f893024183160cd01f399a59046399aa33637432e9acca45b61dbf10a2b1f6d5` |
| `PhaseThreeRankTwoSpecies.lean` | 34,401 | `e3d058f7f694c346615e18fc679aac416e04ed9d1fdb73bf0b55445b85b16c69` |
| `AxiomAudit.lean` | 12,725 | `ad64687275afe8c291af843232fdaa701c33594c9041a516627d6126642f1117` |
| `check_phase_five_geode_band_decoder.py` | 7,401 | `f0112c5666876fb423d52f25e8de942d4af1081d261a280869218517e6b8d8f0` |
| `receipt_phase_five_geode_band.json` | 1,662 | `37947fed51a1e7fbd1fae33318b50b5a1eb63252f0338f66d67d2722101dbba9` |
| `PhaseFiveMultiFaceAndTriangularGeode.olean` | 46,312 | `1c4eb1bd56eab55e732f09cef06546884e1f5c7bc81de69ea54ed1e648924c73` |
| `PhaseFiveDiscreteBandEnergyAndOddModeDetector.olean` | 50,408 | `5081a3b5388edb6f95548da54b1859970180d0136b268944acecf8f0824ccc6e` |
| `PhaseFiveFTDMDecoderAndBandReversibility.olean` | 50,904 | `73f42bf66278e91dea295fa709aff69266004c32572f0a1fd1d2188612c240e6` |
| `PhaseThreeRankTwoSpecies.olean` | 73,096 | `1989e90d48329d352f358a6372961090e7788bb17586b810bcabc19e547ad9f1` |
| `AxiomAudit.olean` | 3,664 | `43bc1a9aebcac03c27fbc5193e92ef3b64906430a1894dafdc4a3661984d775e` |

The log itself is excluded from its hash table to avoid a self-referential digest. No git commit or push was made.
