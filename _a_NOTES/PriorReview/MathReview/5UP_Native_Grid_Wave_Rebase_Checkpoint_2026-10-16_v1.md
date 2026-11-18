# 5UP–MUR–Space | Native full-grid and anchored-wave rebase checkpoint v1

**Research state:** source-verified architectural alignment and additive staged Lean definitions. **Not compiled or accepted in Lean. No Goldbach closure claimed.**
**Date / continuity:** October 16, 2026 (America/Phoenix). Existing B101–B118 reports, Track A/BC/F source material, C10 accepted receipts, and planned C11 are preserved unchanged.

## 1. Correction of the research baseline

The director selected **both** geometries, not a choice between them. Previous batches 101–118 remain arithmetic evidence and finite/collision-capacity research, but they cannot stand in for the full native 5UP construction. A CRT residue count is one projection of the arithmetic geometry, not the governing object. The assistant is responsible for recovering and maintaining this context.

## 2. Source-derived definitions and exact invariances

1. **FMS grid:** For integer x and modulus m≥2, `QR_m(x) = (x / m, x % m)`. The Full Modular Signature retains all moduli, prime and composite. PMS is the restriction to prime m. Right, left, up, down and diagonal movement act on `(x,m)`; recompute the entire QR pair after movement, including quotient-boundary carries.
2. **Lighthouse and anchor:** `A=N!`, `W=∏_{p≤N, prime}p`, `Γ=A/W`. The factorial resets every residual fiber m≤N, while the primorial resets the prime-indexed fibers p≤N. For m|A and `x=jA+u`, `r_m(x)=r_m(u)` and `Q_m(x)=j(A/m)+Q_m(u)`. Thus residuals repeat while quotients transport.
3. **Prefix:** `PrefixSet(A)=[0,A)`. Structural admissibility is `gcd(u,W)=1`, not primality. A source-prime self-zero must not be confused with a proper strike. The reduced residue bitmap has φ(W) eligible locations per primorial period.
4. **Anchored wave:** `WaveSet_j(A)=[jA,(j+1)A)`. The refined coordinates are `x=jA+cW+r`, `0≤r<W`, `0≤c<Γ`. Both c and r are needed: aggregating all c into a single r can lose true post-Prefix Flicker information.
5. **Higher-prime flicker:** For q>N prime, `q|jA+u` has one wave-index phase modulo q, and repeats after q segments. The exact raw count includes an invariant quotient term plus a changing bounded remainder. Raw strike ≠ first LPF ownership, especially around q² activation and smaller-owner overlap.
6. **MUR:** Paired endpoints `(x,E−x)` or `(M−R,M+R)` produce the target E. The physically permitted parity/domain and source-prime boundary are retained. Two conditions need checking for a Goldbach witness: the lower and upper endpoints both prime. Paired structural prefix safety is necessary only (outside original source-prime exceptions), never sufficient.

## 3. The two distinct existing transition rules

### 3a. N→N+1 factorial / primorial **support-refinement rule** (STEP1_SPEC)

* If `p=N+1` is prime: `W_{N+1}=pW_N`, `A_{N+1}=pA_N`, `Γ_{N+1}=Γ_N`. Each old lower-safe residue has p lifts, precisely one banned and p−1 allowed.
* If `m=N+1` is composite: `W_{N+1}=W_N`, `A_{N+1}=mA_N`, `Γ_{N+1}=mΓ_N`. The old prime mask repeats, adding no new excluded prime support.

### 3b. Next-highest-prime **Flicker/owner rule** (Next-Prime Cycle, Oct 7)

Let `p=min{q prime:q>N}`, `A=N!`, and u be the full factorial Prefix slot (including its c copy). Then `p|(jA+u)` has exactly one phase modulo p. For a Prefix-safe slot and a *proper* strike (`p<jA+u`), LPF is p, as no earlier prime outside the Prefix intervenes. The raw p-phase is exactly p-periodic; a later full first-owner mask must also respect properness and changing owner horizon. This is NOT an inferred prime-gap formula giving p solely from the previous prime's numerical value.

## 4. New Lean draft and intended native adapters

The additive staged file `5UP_Native_FullGrid_Wave_Bridge_v1.lean` provides:

- `GridCell`, `fullSignature`, `primeSignature`, and five coordinate transitions;
- `factorialAnchor`, `primorialCore`, `gamma`, `prefixSet`, `prefixSafe`;
- `waveSet`, structured `WaveCell(segment,copy,residue)`, `waveValue`, `waveToGrid`, `waveSignature`;
- `wavePrefixSafe`, `wavePrimeRealized`, `rawHigherStrike`, `firstOwner`;
- `nextPrimeLayer`, `nextPrimeStrike`, factorial-refinement case predicates;
- `reflectedPair`, `physicalPair`, `pairedPrefixSafe`, `pairedPrimeWitness`;
- four definitional projection lemmas. **No `sorry`, project axioms or installation.**

The draft uses a disjoint `FiveUP.NativeGridWaveDraft` namespace. It is NOT an assertion that the native kernel lacks these concepts. Check existing source and reuse actual namespace signatures before any install. Candidate native adapters: Track A `TrackA_ExactPrefixOwnerLedger_v0_1_1`, `TrackA_ExactPlacedPrefix_v0_2_1`, `TrackA_FlickerPhysicalBridge_v0_6_0`, `TrackA_L4_SecantInversePlacement_v0_9_3_Fix1`, `TrackA_MURProductWitness_v0_5_1`, `TrackA_PhysicalCapacityClosure`; Track F ESR6; V71 C9/C10; and C11 when a successful host receipt exists.

## 5. Required meaningful Lean bridge theorems (NOT yet proven in draft)

- `W_divides_A`; `gamma_mul_W_eq_A`.
- `wave_decomposition_unique`: every x decomposes uniquely into `(segment,copy,residue)` in the specified ranges.
- `full_grid_wave_compat`: FMS(x,m) and WaveCell give identical QR, plus exact lower residual/quotient transport for every m|A.
- `four_grid_moves` and `diagonal_shear_with_quotient_boundary`: carry, borrow, and shear rules; no false claim that Q is fixed through boundary crossings.
- `prefix_step_prime_lifts`, `prefix_step_composite_repeats`, `next_prime_phase_unique`, `next_prime_proper_first_owner`.
- `prefix_safe_not_prime`: preserve one-way prime→safe implications under correct source exceptions, never the converse.
- `raw_flicker_exact_cycle`, `omc_first_owner_unique`, `omc_square_activation`, `owner_transfer_inherited_frontier`.
- `mur_wave_embedding`, `mur_pair_prefix_transport`, `mur_prime_witness_equiv_native`, `native_signed_gain_loss_bridge`.
- Consumers: existing native Track A/BC/F/V71 APIs and a final Goldbach witness bridge with all independent strict-margin hypotheses explicit.

## 6. Independent check of the draft mathematics

Pure Python bounded oracle `5up_native_rebase_v1/audit_native_wave_bridge.py` checked **42,272** elementary cases, including factorial/primorial support transitions, absolute/relative decompositions, quotient plus remainder, all lower-fiber phase transports, Prefix safety, next-prime return and proper first ownership, diagonal shear, and MUR mirror sums. No arithmetic mismatches in the corrected admissible-domain audit. Its scope is **finite arithmetic regression only, not Lean compilation or the universal strict-margin theorem**.

## 7. Immediate controlled rebase action

**Before Batch 119:** obtain actual native Lean declarations for the above components; produce an exact name-by-name mapping to this additive draft and delete/reuse duplicate code in a NEW versioned staging source. Prove the coordinate embeddings and support transitions in Lean first. Then re-express B101–B118 capacities as fields/aggregations of that common native object and compare exact test oracles, without changing earlier files.

**Batch 119 revised objective:** full grid ↔ factorial Wave ↔ primorial prefix ↔ MUR transport equivalences and exact Next-Prime/first-owner interfaces. Only after this structural gate should the next mathematical obstruction be chosen (e.g. signed WaveSet OMC transfer, factor-frontier capacity, or CRT phase occupancy), with the user/director involved in prioritizing its precise missing premise.

## 8. Source links

- Full modular geometry: https://drive.google.com/file/d/1UilCCiqmJx_RbFDhhMs7P8JDO3dvMuG7/view
- Original directional grid: https://drive.google.com/file/d/1uFCECMKUBsKd4HrixwNu6ZTWb7IX6C-6/view
- Prefix / bitmap / MUR: https://drive.google.com/file/d/17rrBI3SIoow-gigGMAyd8fI91L7gEfVP/view
- Segment/Flicker exact formulations: https://drive.google.com/file/d/12oSnec2mkpJekEZb2GyQcB-fQ26Tr0iE/view
- Step 1 Prefix state: https://drive.google.com/file/d/1AHt-8rBOcj7hQeWZy9KiUftdIS_UbBl3/view
- Next-prime cycle research: https://drive.google.com/file/d/1JtrdNvlW3-qq96z0au57utJpiQBHzDJp/view
- Track A source audit: https://drive.google.com/file/d/1IBsZh6yS82AeobKu3l0lMlX-Swd6AFax/view
- V71 C10 acceptance/C11 plan: https://drive.google.com/file/d/1oJdAbjIMPkRcTCnuljQRynEDUfh-Ded6/view
- B118 checkpoint: https://drive.google.com/file/d/1bVXvO7SSpqHtk5zqUCI8UPwq8hHPKNFb/view

**Research integrity:** all predecessor sources remain immutable. The new draft/notes do not certify a compiled Lean theorem, a main-chain install, or a Goldbach solution.
