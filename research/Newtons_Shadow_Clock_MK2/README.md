# Newton’s Shadow Clock MK.2

Protected J1 workbench for interleaved FTDM, ordered gaps, and individual-target MUR renewal. The [research brief](MK2_Research_Brief.md) is the supplied handoff. The current [J1 theory tracker](../../Tracking/Goldbach_Unconditional_Theory_Tracker.md), [kernel receipts](../../Tracking/Closures.MD), and [Legendre G6 workbench](../../Tracking/Legendre_Unconditional_Theory_Tracker.md) provide the source and status baseline.

The [dual-gear and cofactor update](Dual_Gear_And_Cofactor_Clock.md) now leads the ordered-capacity work. It combines the linear and square Fibonacci timing chains with the Lucas return restrictions, then transfers cofactor-wheel credits onto the binding J1 rail. The centered MUR clip remains the carrier for every required lag.

The [full-lag capacity pass](Full_Lag_Capacity.md) embeds translated gear packets in a strict A.7 Extremis frame, compares complete-cycle capacity floors, and constructs the two moments of the signed margin directly from clipped source-ray intersections.

The [return-period pass](Grouped_Lag_Gram.md) groups the complete parts of the Gram sum by their common period, keeps the signed interaction with clipped rays, and tests exact source-phase refinement on a wider reset.

## Reconciled kernel interfaces

| Existing compiled interface | Inputs and use | Remaining production step |
|---|---|---|
| [FactorialCosetOMCRatchet](../../Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean), especially `ratchet_forward_sum_eq`, `extremis_reverse_step_transpose_sum`, `disjoint_lpf_owner_partition`, and `jesse_three_way_survival_equivalence` | Consume bounded physical ratchet slots and clipped windows. Disjoint LPF counts and the void-polynomial constant coefficient recover P-A/P-A survival on the same bank. | Supply survival on the prescribed recycled clips. The current capstone accepts an existential witness window and the repeating-middle interface accepts existential ratchet coordinates. |
| [OverlapFrontiersAndForestCapsArchiveImport](../../Goldbach/Research/PairedContinuation/OverlapFrontiersAndForestCapsArchiveImport.lean), `f0196_acyclic_forest_cap_ge_covered` and `ps10_two_channel_continuance_floor` | The forest cap uses a valid acyclic overlap certificate on one carrier. PS10 sums carried-witness and rescued-owner floors on pairwise disjoint subsets of next-target witnesses. | Produce a positive floor on each legal lag. `ps09_empty_diagonal_temporal_transition` excludes a repeated owner across a two-step transition. Distinct-owner handoff remains possible. |
| [BurauAnchoredSemiprimeExclusion](../../Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean), `anchored_maxGap_exclusion_general` and `burau_quadratic_energy_exclusion` | The strict anchored maximum-step inequality, or the quadratic energy inequality, produces a screened radius outside the semiprime catalog. Preserve the common anchors and the screening hypotheses. | Derive either strict inequality from ordered, clipped progression bounds. The compiled gate quantifies over midpoints. |
| [OffsetTimingReciprocalWave](../../Goldbach/Research/OffsetTimingReciprocalWave.lean), `primeMirrorCount_ge_cofactor_floor` | Requires the subcubic inequality and a bank whose mirrors have minimum prime factor beyond the cutoff. Provides exact offset-timed fibers and candidate-cofactor upper counts. The current closure ledger records its clean build. | Match the screened fiber to the intended tile and lag before importing its cofactor cap. The unrestricted offset-margin interface is equivalent to binary Goldbach. |
| [FirstPivotMobiusEngineArchiveImport](../../Goldbach/Research/PairedContinuation/FirstPivotMobiusEngineArchiveImport.lean), `r027_exact_gap_identity` | Uses a prime source set and a positive conductor cutoff. Identifies signed grouped-tail slack between exact survivor differences and the grouped ledger. | Rebase both sides to the same rail, clip, and obstruction population before using its bound in a tile portfolio. |
| [CosetTensorBridge](../../FTDM_Orthogonal_WaveModulator/CosetTensorBridge.lean), [TimeDivisionGapMultiplexor](../../FTDM_Orthogonal_WaveModulator/TimeDivisionGapMultiplexor.lean), and [FTDMPulseLocalSet](../../FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.lean) | Keep the physical coordinate, quotient and residue, source and exponent, and both primary and pseudo timing through the FTDM carrier. | Attach ordered restrictions to these registers when developing the symbolic tile producer. |

## Centered transport on the prescribed clip

**Unconditional identities.** For either A.7 ratchet, start with its existing legal slot set and the two physical coordinates from the compiled ratchet. Each prime coordinate at least 5 has a unique centered form \(6i+\sigma\) with \(\sigma\in\{-1,+1\}\). A legal pair at target \(E\) maps to \(i+j=k\) where \(E=6k+\sigma+\tau\). The converse holds on the projected index set defined by those same physical slots. In the midpoint chart recover the ratchet slot by \(j_{\rm slot}=(H-1-b)/2\) from the pinned upper endpoint \(b\). In the Extremis chart recover it by \(j_{\rm slot}=(a-3)/2\) from the pinned lower endpoint \(a\). These equalities use the original ratchet bounds before subtraction. The index projection carries each endpoint’s original clip, a lower-half restriction when used, and the original inclusion of midpoint diagonals.

This describes the centered projection per legal slot set. Certifying reset coverage for an entire prescribed sequence of such sets is open in this workbench. Prime 3 belongs in the separately counted branch from the original clip. Prime 2 is outside the odd ratchet, and any full-even-target claim must use the appropriate small-target or exceptional branch.

The centered target order is \(6k-2,6k,6k+2,6(k+1)-2\). Even \(k\) gives E10/E00/E02, and odd \(k\) gives E04/E06/E08. Retain both mixed orientations on a one-sided donor clip. With \(j=k-i\), \(D_i=R_i-L_i\), and \(C_j=L_{j+1}-R_j\), the pointwise common-index increments in a fixed orientation are

\[
L_iD_j,\qquad D_iR_j,\qquad -D_iR_j+L_iC_j.
\]

For each adjacent pair of clips \(I_{\rm old},I_{\rm new}\) in the common lower-index chart, sum the appropriate increment over their intersection, add the new integrand over \(I_{\rm new}\setminus I_{\rm old}\), and subtract the old integrand over \(I_{\rm old}\setminus I_{\rm new}\). This is an exact boundary correction. The second increment can be written with \(R_iD_j\) after summing over a reflection-invariant common clip. For a one-sided counterexample take \(i=1,j=8\), so the two centered pairs are \((5,7)\) and \((47,49)\). The second increment is \(D_1R_8=0\) while \(R_1D_8=-1\). The on-clip expressions retain the signed \(+2/+4/+6\) evolution.

## Disjoint physical tiles improve the synchronized floor

**Unconditional inequality.** Fix one coupling and one lag \(s\) on an actual lower-prime bank \(F(s)\) with every reflected address at least 2. Partition this bank by disjoint physical tiles and exact lower rails, giving sets \(F_j(s)\). Apply the existing forest bound to the guarded raw strike sets restricted to each tile. Track first ownership separately by the disjoint LPF partition. Let \(U_j\) be the raw count and \(C_{T,j}\) the credited overlap for a forest \(T\) on that tile. For the same portfolio of forests used globally, the witness count satisfies

\[
W(s)\ \ge\
\sum_j\max\left(0,\ |F_j(s)|-U_j(s)+\max_T C_{T,j}(s)\right)
\ \ge\ |F(s)|-\sum_j U_j(s)+\max_T\sum_j C_{T,j}(s).
\]

The first inequality follows by applying the existing ceiling on each tile and using that the integer witness cardinality of a tile is nonnegative. The second follows by testing any one forest throughout the partition. Taking the minimum over the same lags preserves both inequalities. The same argument lets each tile use the smallest of any valid forest, Coset, or grouped-pivot obstruction ceilings after matching their physical carriers.

The exact gain over the global signed floor splits into the gain from choosing a different forest on each tile and the sum of the magnitudes of the negative tile floors. Each tile already has a zero floor, so a negative signed certificate in one tile cannot consume a positive floor in another. Forests may also be selected per physical address using only guarded intersection credit. Summing their pointwise bounds strengthens the tile bound. The guard requires \(q^2\le E_s-a\) for a source \(q\). An intersection for \(p<q\) then requires \(pq\mid E_s-a\) and \(q^2\le E_s-a\). The identity uses raw intersections before LPF ownership.

### Binding branch replay

**Finite computational observation.** Reused the weakest archived mod-2310 branch from Newton’s Shadow Clock v2. The factorial anchor is \(10!=3{,}628{,}800\), the target phase is 268, and the 157 lags run from 3,629,278 through 3,989,638. The residual lower bank has 29,572 donors between 362,897 and 1,814,357 after owners \(3,5,7,11\) are absorbed. The replay uses the native 5UP wave source through the full square-root horizon. It covers E04 and E10 on their actual mod-12 rails.

| Lower bound | E04 minimum | E10 minimum | All 157 lags |
|---|---:|---:|---:|
| Archived path or star, selected over the entire bank per lag | 1,183 | 1,476 | 1,183 |
| Physical 2,310-wide tiles, one forest per tile | 2,779 | 2,908 | 2,779 |
| Same physical tiles, one forest per address | 2,931 | 3,079 | 2,931 |

The binding target remains \(E=3{,}936{,}508\) in E04. The tile-only gain of 1,596 consists of 129 credits from local forest choice and 1,467 from clipping negative tile floors. The pointwise refinement raises the total improvement over the archived bound to 1,748. Independent upper-prime verification gives 9,150 witnesses at the binding target and checks every floor at all 157 lags. The replay also records the raw margin and two coarser tile scales. This archived v2 bank supplies a capacity comparison on matched carriers. The growing A.7 reset schedule needs its own bank construction and proof.

Run from this directory using Python with NumPy in the workspace environment.

~~~bash
python -B replay_tiled_forest.py
~~~

[Replay source](replay_tiled_forest.py) · [Saved results with per-family minima and binding-target slack](tiled_forest_10_factorial.json)

## Common-lag restriction for the ordered obstruction word

**Unconditional necessary condition.** A donor \(a\) at lag \(s\) with owner-depth divisor \(q^e\) satisfies \(hs\equiv a-E_0\pmod{q^e}\). Write \(g=\gcd(h,q^e)\). Feasibility requires \(g\mid a-E_0\) and fixes the reduced lag residue modulo \(q^e/g\). Keep the cofactor \(m=(E_0+hs-a)/q\) and its exact interval on the original clip. For exact valuation impose the next-depth exclusion. For disjoint ownership impose absence of earlier owners. Joint residue restrictions give a common quotient chart \(s=r+Mt\). The actual legal quotient interval for a lag clip \([\ell,u]\) is

\[
\left\lceil\frac{\ell-r}{M}\right\rceil\ \le t\le\
\left\lfloor\frac{u-r}{M}\right\rfloor .
\]

Intersect it with the onset and cofactor constraints before declaring a simultaneous event possible. For donors on the same mod-12 rail, two hits by a source \(q\ge5\) at the same lag force their physical separation to be a multiple of \(12q\). Thus a tile of diameter strictly below \(12q\) has source capacity at most one for that \(q\), even before the exact exponent and earlier-owner exclusions. On two centered blocks the differences are \(2,4,6,8\). Since all positions are coprime to 6, their supports are pairwise disjoint. Those exclusions are inputs to a short-block capacity, and a full distinct-owner handoff still needs to be bounded.

## Open production steps

- **P1 and P3.** Produce a positive tile floor on each legal target and coupling. Compute source availability from the ordered spacing, exact cofactor ranges, and common clipped quotient. Bound the late-owner budget without reading upper-prime outcomes.
- **P2.** Transport the resulting ordered semiprime obstruction ceilings into the common anchored Burau radii and discharge one strict inequality on that carrier.
- **P4 and P5.** Establish the actual reset coverage and transport the tile capacity through the retained core, entrants, exits, and growing source horizon. Identify the first required handoff for which the ordered constraints forbid total coverage.
- **G6.** Keep the square-shell specialization separate. Its phase shift is quadratic before reducing modulo source powers. A Legendre shell certificate must use the shell's own guard and source horizon.

The new partition and transport arguments are written deductions with an exact numerical replay. The Lean closure ledger above refers to existing compiled interfaces.
