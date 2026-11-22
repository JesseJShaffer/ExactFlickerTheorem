# 5UP / ExactFlickerTheorem — Stage 11 Full FTDM Void Cardinality Bridge v0.3

**Date:** 2026-11-22. **Status:** Mathematical identities derived from the existing Stage 11 kernel declarations; Python research engine and independent numerical crosscheck passed. New Lean module supplied as an **uncompiled candidate**. Does **not** establish universal Legendre positivity (Gate G6).

## 1. Source-first crosswalk

- `LegendreClosure/KorialFTDMFilterBank.lean` **#125**: `wOrthZ q n`, `channelHitCount R q`, `parsevalE2Q R Q`, DC lock, AC cancellation and 4-band FTDM spectral partition.
- `LegendreClosure/LegendreSingleSquareShellCapstone.lean` **#128**: `bp1RoughSurvivors`, `bp2Primes`, `bp2OwnerFiberOnSubset`, `subset_bp2_zero_self_overlap_and_exact_owner_witness`, `subset_single_square_shell_exact_partition`, and `subset_bp2_card_eq_sum_owner_fibers`.
- `FlickerWaveform/ExactFlicker.lean`: `wavesetPlacementMonomial`, `pulseGridFlickerPoly`, `quotientZoneFlickerPoly` and `pulseGridFlickerPoly_eq_quotientZoneFlickerPoly` (GPF-shell decomposition). The new construction projects the *physical* position into the same quotient/remainder WaveSet coordinate; its LPF owner is a different label from the existing GPF quotient-zone label. Full polynomial equivalence with that species-indexed kernel theorem is **not claimed** in v0.3.
- `LegendreSpatialTemporalVoidCapacity_v0_2_UNCOMPILED.lean` and `5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py`: preceding physical-cell cofactor upper bound and monotone owner release.

## 2. Exact FTDM-to-prime cardinality theorem

Fix any `S>=33`, set `A=S*S+1`, `B=(S+1)*(S+1)-1`, and `z=floor_cuberoot(B)`. Choose any physical subcell `J⊆[A,B]`. Its small-source rough survivor set is

`T = {n∈J: no prime p<=z divides n}`.

Its complete remaining higher-owner bank is `Q={q prime: z<q<=S}`. Define the raw channel hit `delta_q(n)=1 if q|n else 0`; the *actual* centered FTDM channel of #125 is

`wOrthZ(q,n) = q*delta_q(n)-1`, so `delta_q(n)=(wOrthZ(q,n)+1)/q` exactly.

Stage 11 #128 proves that a **composite** `n∈T` has the **unique** form `n=q*r` with `q∈Q`, `r>S` prime, and `q=n.minFac`. A prime `n∈T` is not divisible by any `q∈Q` (since `n>S²>S>=q`). Therefore, for every `n∈T`, its full-bank multiplicity `m(n)=Σ_{q∈Q} delta_q(n)` is *either* `0` (prime) *or* `1` (distinct-prime semiprime). There are no two-channel collisions on the rough carrier.

Define the finite *full FTDM zero-hit polynomial*

`F_T(u) = Σ_{n∈T} u^{m(n)} = π(J)+H(J)*u`, where `H(J)=Σ_{q∈Q} channelHitCount(T,q)`.

Consequently **for every admissible square-shell cell**:

`π(J) = |T| - Σ_{q∈Q} channelHitCount(T,q)`.

This is an exact, unconditionally valid counting **identity** (not an assertion that `π(J)>0`). Every measured `channelHitCount` is a physical divisibility hit, not a primality query for a candidate n. In centered form:

`π(J) = |T| - Σ_{q∈Q} (|T| + Σ_{n∈T} wOrthZ(q,n))/q`.

The sum is integer because each numerator is a multiple of `q`.

### Complete physical-shell conservation

The full physical shell has `2*S` positions. Its three *exclusive* first-owner/zero-hit layers are:

`2S = small-source shadow positions + higher-owner FTDM single hits + true-prime FTDM zero hits`.

**Caveat:** the initial *raw* small-prime shadow channels may overlap. The engine assigns each early-shadow position to its **first/least** small owner so it is counted exactly once. It also exports **overlapping** `q²|n` and `q³|n` timing flags; those are overlays, *not* additive species counts.

There is no integer square strictly between `S²` and `(S+1)²`, and the surviving BP2 composites are already forced to be P-B distinct-prime semiprimes. Squares, cubelike and mixed exact-species phenomena are therefore preserved in the **early-shadow provenance** and the external squarorial timing system, not incorrectly assigned as late BP2 species.

## 2a. Extension: all finite integer intervals (full proper-shadow FTDM)

The source geometry above makes the higher-owner hit spectrum **linear** on the square-shell rough carrier. The general prime-cardinality functional does *not* depend on square shells, however. For any finite interval `2<=A<=B`, put `K=floor_sqrt(B)` and `Q={q prime:q<=K}`. Define proper-shadow hits `delta_q^proper(n) = 1 if (q|n and q<n), else 0`; the `q<n` condition preserves each prime's own birth coordinate. The completely general polynomial is

`F_[A,B](u) = Σ_(n=A..B) u^{Σ_(q∈Q) delta_q^proper(n)}`.

Its **constant coefficient** is exactly `π(B)-π(A-1)` because a composite has a proper prime divisor no greater than `sqrt(n)<=K`, whereas a prime has none. Higher powers `u²,u³,...` record real multi-source shadow collisions. An equivalent direct zero-hit indicator is

`1_{prime(n)} = ∏_(q∈Q) (1-delta_q^proper(n))` for `n>=2`.

**This is the complete generalization.** The square-shell BP1/BP2 system is a special case where raw higher-owner collisions disappear *after* early screening, permitting exact prime cardinality from just the first source-hit moment, without higher intersection terms. The arbitrary-window Python function `general_ftdm_window(A,B,primes)` implements this extension and passed the independent check: on `[2,1000]`, the hit-multiplicity polynomial coefficients are `{0:168,1:346,2:275,3:187,4:23}`. The `u^0` coefficient recovers exactly **168 primes**. On this unfiltered interval, `|J|-Σ h_q` is generally **not** the prime count; retain the full zero-hit polynomial.

## 3. Quotient/remainder WaveSet, rails, and Mod-4

For physical wave modulus `W`, each candidate has exact grid address `(t,r)=(n//W,n%W)`. The full positional polynomial is

`F_T(u,x,y) = Σ_{n∈T} u^{m(n)} x^{floor(n/W)} y^{n mod W}`.

Its coefficient at `u^0` gives the **complete prime-location polynomial** over `(t,r)`, and evaluating `x=y=1` yields the exact prime cardinality. This matches the WaveSet quotient/remainder *placement design* of the current Flicker kernel, without pretending that the existing GPF-shell species polynomial is already this same LPF-owned polynomial.

The same exact identity holds after filtering the carrier to **any** of the four prime subfamilies `P_R1,P_R5,P_R7,P_R11` (residues mod 12). Their sum is the shell prime count. Signed modulo-4 count is `(#R1+#R5)-(#R7+#R11)`; Catalan-style `χ4(n)/n²` can be weighted on the zero-hit positions separately, but a signed sum cannot replace unsigned prime cardinality.

The *Parseval* energy `parsevalE2Q` of #125 is valuable as a jam/phase constraint, but it is **not** itself the exact zero-hit cardinal. Here the key extra input is #128's disjointness: the **first hit moment** is sufficient after the cube-root screen, whereas on an arbitrary unfiltered carrier higher intersection moments would be needed.

## 4. Connection to the previous prospective spatial–temporal method

For the same cell `T`, at owner depth `j`:

- `V_j`: rough voids not yet closed by first j higher-owner prime sources.
- `U_{>j}`: remaining prospective cofactor-wheel capacities, with cofactors `r>S`, `gcd(r,W)=1` and `q*r∈J`.
- `L_j = |V_j|-U_{>j}`: valid lower margin, and `|V_j|` is a valid upper bound on `π(J)`.

Thus `max(0,L_j) ≤ π(J) ≤ |V_j|` and `L_{j+1}-L_j = cap_{q_{j+1}}-closed_{q_{j+1}} ≥ 0`. At the complete owner horizon, both bounds meet the exact FTDM count: `L_final=|V_final|=π(J)`. Spatial additivity holds for **all** three quantities at every owner depth.

This creates a *cardinality interval at every space × time coordinate*, even before all owner sources have been activated. It also supplies a direct check on the prior v0.2 positive-cell certificates and gives a route to identify where the prospective capacities are excessively loose.

## 5. Exact finite tests (independent audit)

| Shell S | Physical positions | Small shadows | Rough voids | FTDM higher-owner hits | Exact primes | Initial W210 lower margin |
|---:|---:|---:|---:|---:|---:|---:|
| 36 | 72 | 56 | 16 | 7 | 9 | 9 |
| 177 | 354 | 303 | 51 | 21 | 30 | 19 |
| 316 | 632 | 544 | 88 | 37 | 51 | 33 |
| 6,715 | 13,430 | 12,172 | 1,258 | 506 | 752 | -1 |
| 9,489 | 18,978 | 17,249 | 1,729 | 715 | 1,014 | -70 |
| 10,000 | 20,000 | 18,191 | 1,809 | 728 | 1,081 | -1 |
| 50,000 | 100,000 | 92,204 | 7,796 | 3,191 | 4,605 | -1,482 |

Every row satisfies complete physical-cardinality conservation, BP2 zero-self-overlap, and phase-rail conservation. **Thirteen Python regression checks passed.** The prime-source generator was cross-checked with an independent Eratosthenes sieve, and the final shell zero-hit masks were separately checked against a segmented sieve *after* FTDM generation. These are independent computational checks, not a new Lean build.

Example: at S=9,489, the full W210 shell margin -70 gives an inconclusive *lower bound*, yet complete-channel FTDM counts 1,014 primes. The 8 predetermined cells have initial margins `[-10, +1, -33, -3, -9, -5, 0, -11]` and actual exact FTDM counts `[123,127,112,133,131,138,123,127]` respectively. They sum to -70 (margins) and 1,014 (exact primes).

The fixed full-channel computation can be mathematically understood as an exact stagewise sieve. It is valuable because it preserves the complete FTDM wave/owner structure and cardinal outputs, not because it avoids all divisibility work.

## 6. Output ledger and kernel integration

Files emitted by `5UP_Stage11_FullFTDM_VoidCardinality_v0_3.py`:

1. `ftdm_cell_cardinalities.csv`: exact prime count, raw/shadow counts, cofactor lower bound on any fixed cell.
2. `ftdm_owner_stage_bounds.csv`: per-owner `(raw hit, capacity, unused credit, current lower, current upper, final exact)`, including the conservation law.
3. `ftdm_wave_frames.csv`: per-physical-wave quotient-index zero-hit count and signed mod4 count.
4. `ftdm_prime_subfamily_cardinalities.csv`: exact four-rail decomposition by shell and cell.
5. `ftdm_early_shadow_provenance.csv`: first small LPF owner and squared/cubed divisor timing overlays.
6. `ftdm_void_coordinate_histories.csv` (opt-in): every rough Void's physical coordinate, FTDM wave address, final owner, shallow-first-two status, and prime-cofactor if closed.
7. `ftdm_zero_hit_prime_positions.csv` (opt-in): all coordinates classified prime by complete FTDM with their WaveSet/rail addresses.
8. `ftdm_general_window_spectrum.json` (opt-in): arbitrary-window proper-shadow multiplicity polynomial (full higher-order collisions) and its prime zero-hit coordinates.

Lean candidate: `LegendreFullFTDMVoidCardinality_v0_3_UNCOMPILED.lean` imports the actual Stage 11 #128 module and derives `fullFTDM_prime_cardinality_exact`, `physicalCell_fullFTDM_prime_cardinality`, and `mod12Rail_fullFTDM_prime_cardinality`, with `fullFTDMHitSum_eq_bp2Closed` bridging to #125 `channelHitCount`. Source was not compiled in this runtime (Lean/Lake unavailable). It uses no new axiom or proof hole.

### What remains for Gate G6

Exact counting does **not** imply a positive count for every S. The universal existence inequality is a *separate* mathematical target: prove, from independent source capacity/phase restrictions and before the full bank has been measured, a strictly positive lower margin on at least one cell. The new full FTDM spectrum gives **exact cardinal knowledge** to compare against each partial certified lower bound and isolate which owner/phase losses are responsible for the gap.
