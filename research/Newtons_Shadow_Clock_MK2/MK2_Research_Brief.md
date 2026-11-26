# 5UP — Newton's Shadow Clock MK.2
## Interleaved FTDM, Burau Gap Evolution, and Three-Coupling MUR Renewal

**Kernel:** ExactFlickerTheorem  
**Baseline:** Updated November 23, 2026 snapshot, including G2.31/G2.32 ArchiveImport modules  
**Primary route:** Protected J1  
**Secondary application:** Legendre Gate G6  
**Research objective:** Unconditional, individual-target survival through the complete overlapping MUR frame.

---

# 0. Critical research directive

We are no longer investigating whether the arithmetic objects needed for J1 exist. Much of that infrastructure is already constructed and compiled.

We have:

- Native prime generation.
- Exact and PseudoPrime Species.
- Canonical RSC.
- Disjoint P-ven ownership.
- GPF and LPF combinatorial placement.
- PrefixCoset and WaveSegment evolution.
- P(n+1) continuation.
- Prime and prime-power Flicker.
- Coset tensor coordinates.
- Normal and pseudoprime timing chains.
- Timing Burau and ordered gap coalescence.
- FTDM orthogonal frequency modulation.
- MUR and OMC.
- Exact six-cardinality conservation.
- Combined Shadow Band.
- Factorial Coset ratchets.
- Offset Timing.
- Anchored maximum-gap and quadratic gap-energy exclusion.
- Collision forests and exact overlap slack.
- First-pivot Möbius accounting.
- Newton's Shadow Clock research.

The remaining objective is to establish that the **overlapping, growing MUR frame cannot permit an isolated zero-survival configuration in any of the six even subspecies**.

Do not spend the majority of the research cycle constructing alternative definitions, restating conjectures, performing broad inventories, or verifying Goldbach over larger finite ranges.

The principal task is direct mathematical construction.

Investigate the temporal interleaving of the existing arithmetic objects and derive the strongest possible upper bounds on simultaneous obstruction capacity.

If an existing mathematical producer already supplies part of the result, reuse it.

If an existing result is conditional, trace its condition to the actual missing producer.

Do not replace the missing producer with another equivalent hypothesis.

---

# 1. Current kernel authority and protection rules

Read the current versions of:

- `CurrentInstructions-FromJesse.txt`
- `Tracking/00_Tracking_Index.md`
- `Tracking/Closures.MD`
- `Tracking/Goldbach_Unconditional_Theory_Tracker.md`
- `Tracking/Legendre_Unconditional_Theory_Tracker.md`
- `Tracking/Outstanding_Hypotheses_Tracker.md`
- Relevant canonical Specsheets and build receipts.

These take precedence over older MK.1 instructions and historical research summaries.

Maintain J1 as a protected research route. Do not replace it with A1–A4 or J-ESC.

Follow the Difference-of-Squares Rule:

1. Generate the operational arithmetic sequence.
2. Preserve every meaningful intermediate term.
3. Inspect the recursive or interleaved structure.
4. Derive valid simplifications only after understanding the mechanism.
5. Preserve the original operational representation and its relationship to the simplified result.

Maintain:

- Physical cardinal coordinates.
- Quotient and residual coordinates.
- All primary and pseudoprime RSC identities.
- LPF/GPF source identity.
- Prime-power depths.
- Exact clipping and boundary terms.
- Disjoint ownership.
- Chiral information.
- Six-cardinality conservation.

Never use naked CRT without retaining its quotient and physical carrier.

Use the native square-cutoff machinery as the complete primality horizon. A cube-root-screened subcarrier may be investigated only as a clearly identified, justified specialization. It must not silently replace the full carrier or certify rough survivors as primes.

---

# 2. MK.2 — mandatory reuse of newly available producers

The following modules are newly relevant to the research plan. Locate their exact current declarations and inspect their hypotheses before creating any replacement.

## 2.1 Factorial Coset and J1 capstones

`Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean`

Reuse:

- `waveSegmentPA_exact_prime_iff`
- `waveSegmentPA_clip_eq`
- `stepOMC_self_contained_promotion`
- `stepOMC_four_mul_le_sq`
- `stepOMC_six_mul_le_sq`
- `omc_six_cardinality_conservation`
- `disjoint_lpf_owner_partition`
- `ratchet_forward_sum_eq`
- `ratchet_reset_replay_identity`
- `midpoint_repeating_middle_overlap_and_growth`
- `extremis_reverse_step_transpose_sum`
- `extremis_repeating_middle_in_surviving_overlap`
- `voidPolyConstCoeff_eq_pa_pa`
- `jesse_three_way_survival_equivalence`

Existing consumer interfaces include:

- `FactorialCosetSteppingSurvivalGate`
- `RepeatingMiddleRatchetSurvivalGate`
- `factorialCosetStepping_of_repeatingMiddleRatchet`
- `binary_goldbach_of_factorial_coset_stepping_above_fact7_sq`
- `binary_goldbach_of_factorial_coset_stepping_above_fact6_sq`

Important distinction:

The current `FactorialCosetSteppingSurvivalGate` allows an existentially selected finite witness window. The current `RepeatingMiddleRatchetSurvivalGate` supplies ratchet coordinates existentially.

Neither declaration, merely by its name, imposes every intended operational restriction of the growing recycled J1 frame.

Therefore, establish a constructive producer on the prescribed frame, rather than choosing a singleton window around an already known Goldbach witness.

Do not confuse the existential closure interface with a proof of the intended renewal mechanism.

## 2.2 Burau maximum-gap and energy exclusion

`Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean`

Prioritize:

- `anchored_maxGap_exclusion_general`
- `burau_anchored_maxGap_exclusion`
- `burau_quadratic_energy_exclusion`
- `burauLocal3_crossing_energy_drop_and_coalescence`
- `same_owner_semiprime_radius_stride`
- `square_vs_mixed_semiprime_exact_vp1`
- `different_valuation_gap_exact_depth`
- `class420k_semiprime_activation_and_collision`

The existing closure interface is:

`BurauGapOrEnergySurvivalGate`

Its producer must establish at least one of the existing anchored maximum-gap or quadratic gap-energy inequalities at every required midpoint.

Investigate whether Newton's Shadow Clock and interleaved TDM can produce either inequality.

Do not re-prove the already existing exclusion theorem.

In particular, use the exact fact that a same-owner semiprime progression and a square-to-mixed-semiprime transition impose distinct gap and valuation-depth restrictions.

## 2.3 Offset Timing Reciprocal Wave

`Goldbach/Research/OffsetTimingReciprocalWave.lean`

This module directly addresses the MK.1 offset-clock proposal.

Inspect:

- `syncAnchorMod6`
- `even_eq_syncAnchorMod6_add_delta`
- `odd_coprime_add_two`
- `odd_coprime_add_four`
- `shifting_cascade_owner_escape`
- `offsetTimedFiber`
- `rawDivisorFiber`
- `eliminatedGpfFiber`
- `unique_offsetTimed_owner_of_subcubic`
- `offset_timing_zero_slack_identity`
- `offset_timing_lower_zero_slack_identity`
- `offsetTimedLowerFiber_subset_singleton_of_dvd_target`
- `candidateCofactors`
- `card_offsetTimedLowerFiber_le_cofactors`
- `primeMirrorCount_ge_cofactor_floor`
- `goldbachPrimePair_of_offsetTiming_margin`
- `hardMiddle_H1_H4_conservation`
- `double_hit_gpf_in_H4`
- `raw_hits_eq_offset_plus_eliminated_H4`

The source also contains:

`offsetTimingMarginAbove_30030_iff_binary_goldbach`

This explicitly demonstrates that the unrestricted offset-margin premise is equivalent to the original conjecture.

Do not present its discharge as trivial or treat the equivalent formulation as closure.

Use the exact offset-timed fibers, GPF elimination, and cofactor ceilings as components of a new independent capacity producer.

Check this module's current build and LAW-5 status before importing it into a clean proof path.

## 2.4 Collision forests and temporal continuation

`Goldbach/Research/PairedContinuation/OverlapFrontiersAndForestCapsArchiveImport.lean`

Reuse:

- `g04_no_two_square_activated_divisors`
- `g04_activated_events_pairwise_disjoint`
- `g05_at_most_three_prime_divisors_below_abcd`
- `g05_depth3_universal_and_exact`
- `f0353_t4_t5_sandwich_and_stage_ceiling`
- `k09_002_pascal_nested_triple_cancellation`
- `f0196_forest_cap_exact_slack`
- `f0196_acyclic_forest_cap_ge_covered`
- `f0232_f0237_hybrid_portfolios`
- `f0265_two_slack_conservation`
- `ps08_forced_star_zero_defect`
- `ps09_empty_diagonal_temporal_transition`
- `ps10_two_channel_continuance_floor`

These are especially important to Newton's Shadow.

The forest-cap identity already accounts for overlap and nonnegative slack. The temporal diagonal exclusion and owner-conditioned continuation floor already provide the basic structure of the desired turnover argument.

The missing task is to construct the actual positive carried-witness and rescued-owner lower bounds required by `ps10_two_channel_continuance_floor`.

Do not assume these lower bounds are positive.

## 2.5 Remaining G2.31/G2.32 producers

Inspect:

- `DualCayleyEndpointDecoder.lean`
- `FirstPivotMobiusEngineArchiveImport.lean`
- `FirstPivotGoldbachAndLegendreArchiveImport.lean`
- `CurvedOwnerCreditAndPincerArchiveImport.lean`
- `CompressedAnchorsAndReciprocityArchiveImport.lean`
- `Support/MURAndShieldArchiveBridges.lean`
- `Support/SecantAndSemiprimeArchiveBridges.lean`
- `Support/SingularSeriesAndCoprimeCapacityArchiveImport.lean`
- `Support/ProjectorsGapCellsAndTransportArchiveImport.lean`

The newly restored research includes:

- R025–R027 first-pivot Möbius and grouped CRT ledgers.
- Nonnegative differences between progressively stronger lower bounds.
- Finite-Q exact cyclic maximum-gap thresholds.
- Same-owner factorial wave return.
- Fixed-prime-leg Anti-Shield noncollision.
- R1–R10 four-slack species-credit decomposition.
- Curved owner-cell credits.
- Three-window local pincer.
- Compressed anchor and prime-power jump laws.
- Physical conductor cutoff.
- Quotient-preserving reciprocity.
- Slack-adjusted signed transport.

Cross-compare these against the previous Newton worst-case bounds.

Do not regress to independent raw-strike summation if a stronger exact owner, forest, grouped-pivot, or physical-gap bound is already available.

---

# 3. Restore the complete original FTDM architecture

The architecture in `CurrentInstructions-FromJesse.txt` is authoritative.

Preserve the sequence:

Topologies → Native Prime Generation → Exact/PseudoPrime Species → Cardinal Gap Generation → Number-Line Bisection → PrefixCoset/WaveSegments → Flicker → Timing Burau/TDM → Orthogonal RSC Frequency Modulation → FTDM Carrier → Local Laws/Filters → MUR/OMC → Closure.

Newton's Shadow Clock must operate within this architecture.

It is not a replacement prime generator, a separate sieve, or a new independent proof kernel.

Review:

- `FTDM_Orthogonal_WaveModulator/TimeDivisionGapMultiplexor.lean`
- `FTDM_Orthogonal_WaveModulator/CosetTensorBridge.lean`
- `FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean`
- `FTDM_Orthogonal_WaveModulator/BurauPseudoGapRepresentation.lean`
- `FTDM_Orthogonal_WaveModulator/OrthogonalFrequencyTDMmultiplexor.lean`
- `FTDM_Orthogonal_WaveModulator/ExactFTDMWaveform.lean`
- `FTDM_Orthogonal_WaveModulator/PseudoFTDMWaveform.lean`
- `FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.lean`
- `FTDM_Orthogonal_WaveModulator/SignedFTDMGaussBurauBridge.lean`
- `Goldbach/Research/PvenFlickerFTDMBridge.lean`
- `Goldbach/Research/PairedFTDMWave.lean`
- `Goldbach/Research/FlickerFTDMTransmission.lean`

Retain both timing chains:

1. Primary prime/source timing.
2. Pseudoprime and prime-power/species timing.

Retain the existing square absorber and the associated amplitude transformation, according to its actual canonical definition.

Do not equate the pseudoprime species with ordinary probable-prime testing terminology.

The existing `ScopedFTDMCarrier` and native carrier readouts should remain connected through the final filter.

Investigate whether the existing `ExactFlickerGeneralizedGoldbachBinary.lean` selector can directly consume the new timing inequalities. Avoid reconstructing its entire mathematical pipeline.

---

# 4. Centered three-coupling MUR frame

For \(i\ge1\), introduce the centered contributor block:

\[
B_i=(6i-1,6i+1).
\]

Let

\[
L_i=[6i-1\text{ is P-A}],
\qquad
R_i=[6i+1\text{ is P-A}].
\]

These must be projections of the existing native FTDM carrier, not a newly independent primality oracle.

For \(i+j=k\):

\[
\begin{aligned}
(6i-1)+(6j-1)&=6k-2,\\
(6i-1)+(6j+1)&=6k,\\
(6i+1)+(6j+1)&=6k+2.
\end{aligned}
\]

Therefore:

| Index parity | Minus-minus | Mixed | Plus-plus |
|---|---|---|---|
| Even \(k\) | E10 | E00 | E02 |
| Odd \(k\) | E04 | E06 | E08 |

This is the common interleaved TDM index frame.

Preserve the complete four-rail coupling:

| Family | Required coupling |
|---|---|
| E02 | R1–R1 or R7–R7 |
| E04 | R5–R11 |
| E06 | R1–R5 or R7–R11 |
| E08 | R1–R7 |
| E10 | R5–R5 or R11–R11 |
| E00 | R1–R11 or R5–R7 |

The mod-6 contributor populations are disjoint. Their mod-12 subrails must not be discarded.

Handle prime 2, prime 3, midpoint diagonals, unit coordinates, and edge cases explicitly.

## 4.1 Operational embedding

For every legal J1 reset interval, construct the physical index carrier from the actual recycled windows.

Prove:

- Both endpoints lie within the original certified prime bitmap.
- Reflection is well-defined.
- No natural-number underflow occurs.
- All required targets are covered.
- The reset handoff does not omit an even target.
- The common carrier is reflection-invariant whenever that property is used.

Do not assume that the centered frame automatically fits the original clipped J1 carrier.

If necessary, retain separate clipped carriers for the three couplings and their common overlap.

Record the exact entrant/exit corrections.

---

# 5. Interleaved Newton transitions

Define signed integer signals:

\[
D_j=R_j-L_j,
\qquad
C_j=L_{j+1}-R_j.
\]

The first is the \(+2\) transition.

The second is the \(+4\) transition.

Their combined \(+6\) progression is:

\[
D_j+C_j=L_{j+1}-L_j.
\]

Do not collapse the two components.

On a common symmetric clipped index carrier \(I_k\), define:

\[
W_{--}(k)=\sum_{i\in I_k}L_iL_{k-i},
\]

\[
W_{-+}(k)=\sum_{i\in I_k}L_iR_{k-i},
\]

\[
W_{++}(k)=\sum_{i\in I_k}R_iR_{k-i}.
\]

Retain the distinction between ordered and unordered counts.

Establish the operational identities:

\[
W_{-+}(k)-W_{--}(k)=\sum_iL_iD_{k-i},
\]

\[
W_{++}(k)-W_{-+}(k)=\sum_iR_iD_{k-i}.
\]

The second uses reflection symmetry to equate the two mixed orientations.

For the next frame, with \(j=k-i\):

\[
L_iL_{j+1}-R_iR_j
=-D_iR_j+L_iC_j.
\]

Sum over the shared carrier and add the exact boundary corrections.

The target evolution is:

\[
--\rightarrow-+\rightarrow++\rightarrow--_{\mathrm{next}}.
\]

Combine these identities with the existing A.10 operational conservation:

\[
\Delta W
=\mathrm{Rel}-\mathrm{Blk}
+\mathrm{Ent}_W-\mathrm{Ext}_W.
\]

For each transition, investigate how the exact P-ven and species timing constraints bound \(\mathrm{Blk}\) and force or bound \(\mathrm{Rel}\).

A signed conservation identity is not by itself a positive-survival producer.

---

# 6. Centered neighbor exclusion

Two consecutive centered blocks contain:

\[
6i-1,\quad6i+1,\quad6i+5,\quad6i+7.
\]

Their pairwise differences belong to:

\[
\{2,4,6,8\}.
\]

All four positions are coprime to 6, so they are pairwise coprime.

Consequences:

- Their prime-factor supports are mutually disjoint.
- A single prime source cannot obstruct two of these four positions.
- Four composite positions require at least four distinct LPF owners.
- Their canonical RSC source registers cannot share a prime factor.

This extends the existing \(+2/+4\) owner-escape laws.

Investigate longer centered blocks, preserving exact pairwise separation instead of treating neighboring species as independent.

Generalize a repeated prime-power strike at separation \(d\):

\[
p^e\mid6d+\varepsilon_2-\varepsilon_1,
\qquad
\varepsilon_1,\varepsilon_2\in\{-1,+1\}.
\]

This is the fundamental spatial and temporal compatibility relation.

Do not infer that coprimality of neighboring composites forces an intervening prime. Distinct-owner handoff remains possible.

The goal is to combine the required handoffs with the finite physical source capacity and the growing clipped carrier.

---

# 7. Directional prime and prime-power return clocks

Let \(m=p^e\ge5\), with \(\gcd(m,6)=1\), and write

\[
m=6u-1\quad\text{or}\quad m=6u+1.
\]

The two opposite-channel raw divisibility return intervals are:

\[
2u,\qquad m-2u.
\]

Their sum is \(m\).

Direction matters:

- If \(m=6u-1\), the short return is plus-to-minus.
- If \(m=6u+1\), the short return is minus-to-plus.

The same-channel return is \(m\) centered blocks.

Examples:

| Source | Short return | Long return |
|---|---:|---:|
| 5 | 2 | 3 |
| 7 | 2 | 5 |
| 11 | 4 | 7 |
| 13 | 4 | 9 |
| 17 | 6 | 11 |
| 19 | 6 | 13 |

The short return of a twin-prime source pair coincides, while its long return differs.

Investigate whether this paired clock relationship supplies nontrivial joint constraints on composite coverage.

Preserve separately:

- Raw divisibility timing.
- Square-onset activation.
- Exact exponent depth.
- Earlier-owner absorption.
- Disjoint P-ven ownership.
- Full RSC species progression.
- Pseudoprime timing.

An absorbed raw event must not be counted as an owned composite event.

---

# 8. Internal P-ven and species sequencing

For a prime \(p=P_n\), define the composite-owned procession:

\[
V_p^C=
\{pm:m\ge p,\ \text{all prime factors of }m\ge p\}.
\]

The raw source progression is not the same as the disjoint P-ven progression.

Retain the prime header \(p\) separately.

The exact exponent transition is:

\[
v_q(pm)=v_q(m)+[q=p].
\]

The owner procession has an eventual periodic placement skeleton governed by \(P_n\#\).

Its exact owner-depth selector has a different clock, governed by the appropriate prime-power and earlier-owner periods.

The complete RSC species progression need not repeat with the owner period.

For every species and source progression, investigate:

1. First activation.
2. Minimum permitted spacing.
3. Consecutive event structure.
4. Exact internal cofactor gaps.
5. Exponent-depth restrictions.
6. Neighboring species exclusions.
7. Interleaving with other P-vens.
8. GPF-controlled physical placement.
9. Shared source information.
10. Pseudoprime/absorbed-square timing.

Use the existing exact species minima, GPF/LPF combinatorial caps, square onset, cube onset, distinct-contributor onset, and native RSC definitions.

Do not sum individually valid species ceilings if they overlap or count the same physical address more than once.

Use the existing ordered gap relations rather than constructing a new approximate species-density model.

---

# 9. Coset SuperTensor as a space-time occupancy grid

Use the existing Coset tensor bridge and canonical quotient/residual representation.

For

\[
x=jA+r,
\]

retain

\[
\mathscr T_{j,r,p,e}=[p^e\mid jA+r].
\]

For MUR lag \(s\), with \(E_s=E_0+hs\):

\[
\mathscr T^-_{s,j,r,p,e}
=[p^e\mid jA+r],
\]

\[
\mathscr T^+_{s,j,r,p,e}
=[p^e\mid E_0+hs-jA-r].
\]

Retain all quotient carries and reflection borrows.

The Newton tensor readout is

\[
\mathscr N^{(d)}_{s,j,r,p,e}
=\Delta_s^d\mathscr T^+_{s,j,r,p,e}.
\]

The raw temporal period is

\[
T_{p,e}(h)=\frac{p^e}{\gcd(p^e,h)}.
\]

For a disjoint composite owner \(p=P_n\), the eventual owner-mask period is

\[
\frac{P_n\#}{\gcd(P_n\#,h)}.
\]

Retain square-onset corrections.

When \(P_n\#\mid h\), the guarded first-owner indicator satisfies

\[
\Delta_h O_p(x)
=
U_p(x)[x<p^2\le x+h],
\]

where \(U_p\) is the corresponding unguarded periodic owner mask.

Do not remove the owner-activation term at a square frontier.

Preserve the same distinction for exact depth and species masks.

## 9.1 Two-dimensional timing compatibility

Suppose physical source \(a_i\) is struck at MUR lag \(s\), and source \(a_j\) is struck at lag \(t\).

A common prime-power source at depths \(e,f\) requires:

\[
p^{\min(e,f)}
\mid h(t-s)-(a_j-a_i).
\]

This relation links:

- Spatial source displacement.
- Temporal lag displacement.
- Prime-power depth.
- TDM sequencing.

Investigate this as a genuine two-dimensional compatibility lattice.

A physical gap constraint and a temporal turnover constraint are different slices of the same relation.

Retain the actual physical quotient coordinate throughout.

---

# 10. Burau, First Incidence, and ordered gap evolution

The earlier research already supplies ordered species gap signatures and Burau transformations.

Do not reduce these to unordered gap histograms unless the ordered sequence is also preserved.

For neighboring physical source coordinates:

\[
d_i=a_{i+1}-a_i,
\]

and invertible \(h\bmod p^e\), the strike phase is

\[
\tau_i=h^{-1}(a_i-E_0)\bmod p^e.
\]

Hence:

\[
\tau_{i+1}-\tau_i
\equiv h^{-1}d_i\pmod{p^e}.
\]

Generalize using the existing gcd-compatible affine timing machinery when \(h\) is not invertible.

The source gap is therefore encoded in the relative shadow-clock displacement.

Use this to connect the directed First Incidence gap generator to the interleaved TDM states.

Investigate:

- Parent gap replication.
- Next-prime deletion.
- Consecutive deletion exclusions.
- Ordered gap coalescence.
- Burau crossing energy.
- Anchored maximum-gap exclusion.
- Quadratic gap-energy exclusion.
- Species-specific valuation-gap restrictions.
- Cross-owner gap sequences.
- Cross-rail first incidence.
- Factorial and primorial promotion.

For a fixed linear Burau operator \(B\),

\[
\Delta^d(BG)=B\Delta^dG.
\]

Keep this linear transformation separate from nonlinear first-owner selection and shadow saturation.

Do not treat arbitrary transformed signed gaps as realizable physical prime gaps.

## 10.1 Immediate target: existing Burau gate

Read the exact statement of `BurauGapOrEnergySurvivalGate`.

Attempt to use synchronized timing and owner-return constraints to derive either:

\[
D_R<D_S,
\]

or

\[
\mathcal E_R<D_S^2.
\]

Here \(D_R,D_S,\mathcal E_R\) must be the actual quantities defined by the existing screened carrier and semiprime catalog, with its anchored endpoints.

These are already sufficient closure conditions through the existing consumers.

The new task is their unconditional production or a proof that an alternative existing stronger criterion covers the cases they cannot.

---

# 11. Newton Shadow Clock capacity: retain every existing improvement

On a fixed residual prime bank \(F\), let \(S_p(t)\) be the guarded raw strike set for owner channel \(p\).

The raw total is

\[
U(t)=\sum_p|S_p(t)|.
\]

For an acyclic collision forest \(\mathcal T\), retain

\[
C_{\mathcal T}(t)=
\sum_{(p,q)\in\mathcal T}|S_p(t)\cap S_q(t)|.
\]

Then

\[
W(E_t)\ge |F|-U(t)+C_{\mathcal T}(t).
\]

Use the current forest-cap theorems instead of recreating them.

Investigate exact additional collision credit, forced-star zero defect, stage ceilings, and the existing two-slack decomposition.

Preserve the synchronized lag coordinate.

Do not replace

\[
\max_t\bigl(U(t)-C_{\mathcal T}(t)\bigr)
\]

with independent maxima unless explicitly recording the resulting weaker bound.

Do not recover collision credit from an already-disjoint LPF partition.

## 11.1 Coset physical capacity

Retain the earlier bound:

\[
K_p^{\mathrm{Coset}}
=\max_u\sum_r\min(B_{p,u,r},C_{p,r}).
\]

Here:

- \(B_{p,u,r}\) counts eligible lower sources.
- \(C_{p,r}\) counts physically available owned upper cofactors.
- Both are clipped and guarded.
- The modular coordinates use the same physical carrier.

Investigate tighter bounds through ordered physical subtiles.

Reuse the existing cofactor fiber upper bounds from `OffsetTimingReciprocalWave.lean`.

## 11.2 First-pivot and overlap refinements

Compare the Coset and synchronized clock capacities against the newly imported R025/R026/R027 first-pivot engine.

Determine precisely where the grouped first-pivot ledger improves the obstruction ceiling.

Use the strongest valid bound for each disjoint sector.

When combining multiple methods, prove their carrier equality or inclusion direction.

Maintain the existing slack decomposition to identify losses caused by:

- Carrier undercount.
- Catalog excess.
- Row-cap slack.
- Uncaptured rejection credit.
- Forest topology defect.
- Uncredited CC overlap.

The objective is not merely to improve a numerical lower bound. Identify which mathematical slack can be eliminated symbolically.

---

# 12. New MK.2 focus: ordered sequence-capacity, not aggregate owner counts

A hypothetical complete shadow must assign every lower-prime source a valid upper obstruction owner.

Such an assignment must obey a common MUR lag.

For blocked sources \(a_i,a_j\):

\[
E-a_i=pm_i,
\]

\[
E-a_j=qm_j,
\]

so

\[
a_j-a_i=pm_i-qm_j.
\]

For the same owner:

\[
a_j-a_i=p(m_i-m_j).
\]

These equations connect P-ven cofactor placement to the actual ordered lower-prime gap sequence.

The earlier research supplied necessary capacity inequalities:

\[
k_p\le K_p,
\]

\[
\binom{k_p}{2}\le J_p,
\]

\[
k_pk_q\le J_{p,q}.
\]

Strengthen these using:

- Orientation.
- Consecutive neighbors.
- Cumulative gap sums.
- Directional owner return times.
- Exact depth changes.
- Species-specific activation.
- Pairwise coprimality of centered block neighbors.
- Common lag compatibility.
- Physical clipping.
- Available cofactor ranges.

## 12.1 Ordered owner-word formulation

Represent a hypothetical complete shadow by an ordered word of owner/species events.

Each event retains:

\[
(a_i,p_i,m_i,e_i,\sigma_i,s).
\]

Do not allow the lag \(s\) to vary independently between entries.

A legal owner word must satisfy every physical and temporal compatibility condition.

Investigate whether the existing interleaving rules imply a strict upper bound on the length of such a word in the growing J1 carrier.

Do not assume an arbitrary locally compatible sequence is globally realizable.

## 12.2 Short-block capacity and required distinct sources

For a physical subblock with sufficiently small diameter, the same external prime owner cannot strike two of its odd coordinates.

Connect this to the existing Anti-Shield short-ray noncollision producer.

For each disjoint spatial tile:

1. Count eligible lower-prime sources.
2. Determine available owner channels.
3. Apply exact species and cofactor restrictions.
4. Apply the minimum-return exclusion.
5. Derive a local obstruction-capacity ceiling.
6. Retain only physically possible owner assignments.

Investigate whether the local capacities can be combined across overlapping tiles without double-counting.

A possible finite research formulation is an owner-allocation matching or interval-capacity model.

The final proof must justify its upper bound arithmetically, without treating a generic numerical optimizer as a universal proof.

## 12.3 Common-lag compatibility

All strike events in a hypothetical obstruction word impose congruence restrictions on the same lag.

Retain:

- Modulus.
- Residue.
- Quotient interval.
- Onset threshold.
- Earlier-owner exclusion.
- Exact physical cofactor range.

Two compatible congruences may still have no realization inside the permitted lag interval.

Use the original quotient-preserving Coset/CRT machinery to test complete groups of restrictions.

Investigate whether the required number of distinct owner handoffs forces the first common admissible lag outside the J1 reset interval.

Do not assume that a large modulus alone implies absence of a legal lag.

The exact quotient and physical clipping must establish that exclusion.

---

# 13. Positive-survival producers — the main research priority

The existing kernel already contains closure consumers.

The objective is to prove one of their required inequalities from independent arithmetic information.

## Producer P1 — Owner-conditioned continuation

Use:

`ps10_two_channel_continuance_floor`

Construct explicit carried-witness and rescued-owner populations:

\[
T_{\mathrm{PP}},
\qquad
\mathrm{Gain}_p.
\]

Derive their lower bounds without assuming knowledge of a successful next-target pair.

Prove:

\[
L_P+\sum_pL_p\ge1.
\]

Use ordered First Incidence timing, P-ven return constraints, cofactor placement, and the available physical reserve.

The temporal diagonal being empty does not alone establish a gain.

## Producer P2 — Burau gap or energy exclusion

Use the existing `BurauGapOrEnergySurvivalGate` consumers.

Derive the necessary strict gap or energy inequality from the ordered obstruction progression.

Preserve all anchor endpoints.

Investigate whether a hypothetical complete obstruction imposes a gap coalescence or energy cost exceeding the permitted carrier budget.

## Producer P3 — Strict synchronized capacity

Construct a mathematically justified upper bound:

\[
K_{\mathrm{TDM}}^{\sigma,\tau}(k)
\]

for each of the three contributor couplings.

Combine it with the existing valid ceilings:

\[
K^{\sigma,\tau}
=
\min\left\{
K_{\mathrm{TDM}}^{\sigma,\tau},
K_{\mathrm{Coset}}^{\sigma,\tau},
K_{\mathrm{forest}}^{\sigma,\tau},
K_{\mathrm{pivot}}^{\sigma,\tau},
K_{\mathrm{other}}^{\sigma,\tau}
\right\}.
\]

Prove:

\[
|F_{\sigma,\tau}(k)|
-K^{\sigma,\tau}(k)\ge1.
\]

If using a bilateral all-position carrier instead of a prime-conditioned carrier, explicitly adjust the obstruction definition and CC accounting.

The minimum of valid upper bounds is valid only when all bounds refer to the same obstruction population.

## Producer P4 — Growing-frame renewal

Compare the exact change in donor capacity with the exact maximum possible increase in obstruction capacity at reset.

Preserve the original J1 frame:

- Overlapping middle core.
- One-arm ratchet.
- Extremis transpose.
- \(H\mapsto1.5H\) renewal.
- Factorial spawning.
- \(+6/-6\) compressed Square Group ratchet.

Investigate whether a positive lower margin at the prior frame necessarily transfers to the next frame.

Do not discard the changing prime horizon.

Incorporation of an owner into a frozen clock eliminates its contribution to the difference equation, not its contribution to the original obstruction population.

## Producer P5 — First isolated countercase

Assume the first legal target with zero survival in the prescribed J1 frame.

Trace:

- The preceding successful frame.
- Its contributor coupling.
- Exact owner transitions.
- Lost witnesses.
- Retained witnesses.
- Released shadows.
- Entrants and exits.
- P-ven cofactor availability.
- RSC depth changes.
- Directed gap evolution.
- Mod-12 parity transitions.
- The next required clock return.

Determine whether this configuration contradicts an existing arithmetic law.

Do not simply assume that all witness losses are compensated by releases.

Derive that compensation, or derive a contradiction from the required complete handoff.

---

# 14. Parity and individual-subspecies closure

For either fixed mod-6 contributor population, consecutive prime locations have compressed gaps

\[
g_i=\frac{p_{i+1}-p_i}{6}.
\]

Even \(g_i\) preserves the mod-12 subrail.

Odd \(g_i\) changes the mod-12 subrail.

Retain this as part of the ordered gap signal.

Investigate the differences between:

- Same-subrail continuation.
- Cross-subrail continuation.
- Mixed mod-6 continuation.

E04 and E08 require internal cross-subrail coupling.

E02 and E10 allow same-subrail coupling.

E00 and E06 couple opposite mod-6 populations.

Use the exact square-immune restrictions already implemented in:

- `Mod12SquareImmunityAndF37.lean`
- `Mod12SquareGroupExtremisCert.lean`
- `SixRail_EvenSpecies.lean`
- `FourRailPrimeSpecies.lean`

Rough odd squares coprime to 6 lie at residue 1 modulo 24.

This gives different admissible species-obstruction populations for the respective rails.

Do not equate modular parity with the classical sieve parity problem.

The desired result must preserve actual P-A/P-A primality and not merely show that an admissible parity or roughness class survives.

## Required final individual guarantees

For every legal complete centered MUR frame:

\[
W_{--}(k)\ge1,
\]

\[
W_{-+}(k)\ge1,
\]

\[
W_{++}(k)\ge1.
\]

Alternatively, establish the same individual guarantees on separately justified clipped carriers for each target.

Do not replace these with:

\[
W_{--}(k)+W_{-+}(k)+W_{++}(k)>0.
\]

A surplus in one family cannot compensate for an escape in another.

A future release cannot compensate for a zero at the present target.

---

# 15. Progressive refinement and the P(n+1) rule

When the next prime \(q=P_{n+1}\) is introduced into a phase branch, preserve the exact child construction.

For a fixed lower-prime bank \(F\) and parent stride \(h\), coprime to \(q\):

\[
E_t=E_0+ht.
\]

The \(q\) child phases have guarded residual banks \(F_r\).

When every relevant square-onset guard is active across the complete cycle,

\[
\sum_{r=0}^{q-1}|F_r|=(q-1)|F|.
\]

With inactive guards or incomplete cycles, retain the exact onset and clipping corrections instead.

The zero residue of the target may eliminate an owner channel, subject to the prime-self boundary.

Investigate the minimum child population, not merely the sum over all children.

Use:

- Existing P(n+1) Coset evolution.
- Exact child cardinality.
- Ordered deletion and coalescence.
- Prime-power timing.
- Physical cofactor capacity.
- Native square-frontier certification.

The remaining task is to show that refinement cannot exhaust the available donor population within the permitted physical frame.

A recursion which eventually verifies every upper endpoint individually is an exact computation, but it is not yet the required uniform symbolic closure proof.

---

# 16. Legendre application

After establishing the common timing mechanism, examine its direct transfer to Legendre.

For square-shell origin

\[
X_s=(S+s)^2,
\]

retain

\[
\beta_{p,e}(s)=-X_s\bmod p^e.
\]

The unwrapped origin has the exact Newton progression:

\[
\Delta X_s=2(S+s)+1,
\]

\[
\Delta^2X_s=2,
\]

\[
\Delta^3X_s=0.
\]

The prime-power occupancy masks themselves remain periodic rather than polynomial.

Review the existing canonical and research sources:

- `Gate1WPhaseTemplates.lean`
- `KorialFTDMFilterBank.lean`
- `KRootReciprocalTower.lean`
- `TwinLaneBlockageAndDualGears.lean`
- `LegendreSingleSquareShellCapstone.lean`
- `LegendreWaveSumAndPvenFreeWindow.lean`
- `ShellShadowMoments.lean`
- `ShellFTDMReadout.lean`
- `OrderedVoidTransfer.lean`
- `FirstPivotGoldbachAndLegendreArchiveImport.lean`

Use the existing square-shell no-square, LPF horizon, exact partition, and owner-budget theorems.

Investigate:

- Quadratic phase evolution.
- Ordered owner capacity across consecutive shells.
- Prime-square and pseudoprime timing.
- First Incidence maximum waiting time.
- Exact two-channel and cross-rail blockage.
- Monotone void-envelope improvements.
- First-pivot conductor restrictions.

The objective is to discharge Gate G6 independently.

Do not assume Legendre in the Goldbach proof, or Goldbach in the Legendre proof, unless a separately established unconditional theorem justifies the dependency.

---

# 17. Computational investigation priorities

Do not begin with a large new Goldbach verification.

Begin with the existing research:

- `research/5UP_Newtons_Shadow_Clock_v2`
- Previous Newton's Shadow v1 and WorstCase v3 research.
- TDM Interleaving Notes.
- FirstIncidence research.
- Rank-two spatial gap bounds.
- Stage11 RailTensor v0.3a.
- Stage11 DualClock FTDM G6 v0.4.
- Existing gap and species datasets.

Use finite experiments primarily to test new mathematical inequalities.

Prioritize the binding cases where:

- Independent owner capacity fails.
- Synchronized capacity improves it.
- Collision credit is essential.
- Coset physical capacity is insufficient.
- Next-prime refinement is required.
- A stronger first-pivot or Burau bound might eliminate the remaining slack.

For each proposed inequality, retain:

- Exact physical carrier.
- Target or lag interval.
- Contributor family.
- Mod-12 and relevant higher phase coordinates.
- Minimum and maximum margin.
- Exact binding target.
- Owner and RSC obstruction sequence.
- Gap signature.
- Onset corrections.
- Boundary corrections.
- Raw and credited collisions.
- Existing competing bound.
- New bound.
- Difference between them.

Compare the previous Newton bound, Coset/cofactor bound, forest bound, pivot bound, gap/energy exclusion, and new TDM sequence bound on the same carrier.

Do not average away exceptions.

A proposed prospective bound must not depend on knowing that the upper endpoint is prime.

Use independent exact primality only as validation of the bound.

If heavy computation is required, provide a reproducible local script. Keep research focused on the mathematical structure rather than exhausting computational resources on larger finite Goldbach ranges.

---

# 18. Proof integrity and Lean implementation

Follow the current LAW-5, canonical namespace, and quarantine requirements.

- `autoImplicit` OFF.
- Zero `sorry`.
- Zero `admit`.
- Zero `decide`.
- Zero `native_decide`.
- Zero `omega`.
- Zero custom axioms.
- Zero disguised closure hypotheses.
- Zero `maxRecDepth` or `maxHeartbeats` overrides.
- Warnings treated as errors.
- Preserve the current module-size budget.
- Preserve the canonical #001–#149 backbone.
- Add only the minimum necessary clean producers.
- Maintain the intended pure discrete proof domain.
- Keep signed differences where needed without importing quarantined signed or complex closure assumptions.
- Keep J-ESC and RH/GRH quarantine boundaries intact.

The updated tracker reports additional clean research producers. Verify their current source and build receipts before creating new modules.

Do not blindly import historical exploratory files.

Do not promote an uncompiled derivation to a compiled theorem.

Use targeted builds while developing the mathematics. Perform the necessary final integration and dependency checks only when the mathematical producers are ready.

If the existing theorem is equivalent to Goldbach or Legendre, identify it as a closure interface. Do not count its renaming, transport, or re-expression as unconditional progress.

---

# 19. Required research ledger

For each substantial result, provide:

1. Existing source declaration.
2. Exact hypotheses.
3. Mathematical role.
4. Whether the result is already compiled.
5. New derivation, if required.
6. Operational formula.
7. Carrier and coordinate preservation.
8. Strongest available inequality.
9. Actual improvement over the previous bound.
10. Binding case or counterexample.
11. Intended consumer.
12. Remaining hypothesis and its intended producer.

Classify every result as:

- Existing compiled producer.
- Newly derived unconditional identity.
- Newly proved unconditional inequality.
- Sufficient conditional statement.
- Finite computational observation.
- Failed or regressed formulation.
- Open closure condition.

Maintain a persistent record of corrections and reasoning transitions so a rejected formulation is not repeatedly rediscovered.

---

# 20. Execution order and acceptance criteria

## Pass A — Targeted source reconciliation

Read the actual J1, Offset Timing, Burau, Forest, First Pivot, and FTDM declarations.

Identify the exact current frontier.

Do not repeat the full-kernel census.

## Pass B — Preserve the operational interleaving

Construct the centered three-coupling frame and embed it into the actual J1 recycled windows.

Retain the complete \(+2/+4/+6\) temporal transitions.

## Pass C — Produce the ordered timing restrictions

Combine:

- Neighbor coprimality.
- Directional return clocks.
- P-ven cofactor gaps.
- Primary and pseudoprime RSC timing.
- First Incidence.
- Burau coalescence.
- Physical quotient constraints.

## Pass D — Derive stronger worst-case inequalities

Apply the existing offset/cofactor, forest, pivot, Anti-Shield, and Burau producers.

Investigate whether their synchronized combination produces a strict positive margin.

Focus specifically on producing P1–P5 from Section 13.

## Pass E — Test the weakest configurations

Use finite exact computation to identify mathematical errors, regressions, missing corrections, and genuinely binding configurations.

Do not replace the symbolic objective with finite verification.

## Pass F — Surgical Lean implementation

Formalize newly established mathematical producers in the most appropriate existing source homes.

Connect them directly to the existing closure consumers.

If full closure remains unavailable, preserve every valid new producer and state the precise remaining mathematical condition.

---

# Final acceptance target

The research succeeds when it establishes an unconditional mathematical producer showing that no legal individual even target can experience complete shadow saturation inside the prescribed growing J1 frame.

The desired operational conclusion is:

\[
\forall k\text{ in the legal frame},\qquad
\min\{W_{--}(k),W_{-+}(k),W_{++}(k)\}\ge1,
\]

with all necessary physical clipping, reset, parity, and small-prime branches proved.

The result must connect to the current J1 capstone without introducing an additional unproved Goldbach-equivalent assumption.

The investigation should exploit the fact that the obstruction is not merely a collection of independent composite populations.

It is an ordered, physically clipped, source-resolved, prime-power-timed interleaving of exact P-ven and RSC progressions.

The Coset SuperTensor retains their coordinates.

The Gap Generator and Burau retain their spatial sequencing.

FTDM retains their amplitude, species, and frequency.

Newton's Shadow Clock retains their temporal transitions.

MUR and OMC compare the resulting synchronized physical populations.

The goal is to turn those combined constraints into the strict worst-case survival inequality that J1 still requires.

**Research name: Newton's Shadow Clock MK.2 — Interleaved FTDM Three-Coupling MUR Renewal.**

Preserve the whole mechanism. Focus on the mathematics.