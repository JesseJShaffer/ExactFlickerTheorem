# `01` — Shared ExactFlickerTheorem Backbone Specsheet (`v3.29.0` Sealed)

**Index:** [00_Proof_Path_Index.md](00_Proof_Path_Index.md) · **Consumers:** [02_Legendre](02_Legendre_Proof_Path_Specsheet.md) · [03_Twin_Primes](03_Twin_Primes_Proof_Path_Specsheet.md) · [04_Goldbach](04_Goldbach_Proof_Path_Specsheet.md) · [05_RH_And_GRH](05_RH_And_GRH_Proof_Path_Specsheet.md)  
**Lean Baseline:** **`ExactFlickerTheorem v3.29.0`** (`172` canonical `#001–#172` + `834` research = **`1,006` files**, `0` `sorry`/`omega`/`decide`/overrides; `exactFlickerTheorem_v3_29_0_master_capstone` sealed)  
**Rewiring Companion:** [EFT_Pipeline_Rewiring_And_Hardening_Specsheet.md](file:///home/nothideokuze/.gemini/antigravity/brain/1bf3d9f6-878f-4e4e-a741-71f82c046ad5/EFT_Pipeline_Rewiring_And_Hardening_Specsheet.md)

> **Ownership Rule:** Every engine, identity, carrier law, and library component shared by `≥ 2` conjectures lives **once** here. Proof-specific specsheets (`02`–`05`) link back to these anchors rather than duplicating definitions.

---

## 1. Layer 0 — Constructive Wave Bank, 4-Coordinate Grid & Precomputed Spaces

### 1.1 Tier A (Proved in Lean `v3.21`)
- **Constructive Prime Wave Bank (`#016–#020`, `#039`, `#072`, `#171`, `PureNDyadicPrimeSupply`):**
  - `n → n! → P_n# → n Primes` via zero-`gcd`, zero-sieve integer-division pulses (`#016`), exact first-owner density telescope `∑_{q ≤ p_n} δ_q = 1 - ∏(1 - 1/q) < 1`, strictly decreasing surviving density `singleRailWheelSurvivalQ` / `bilateralOddMURSurvivalQ`, pure-`ℕ` Bertrand (`p < q < 2p < p^2`, `#072`), and `erdosDyadicPrimeFloor` certifying `(p_n, p_n^2)` never fills with composites.
  - **Recursive Prime Wave Bank Promotion (`#171`, [RecursivePrimeWaveBankPromotion.lean](../../PrimePulseGenerator/RecursivePrimeWaveBankPromotion.lean)):** `GeneratedStageState`, `extendBankLead`, `primorialPromotion_with_old_complete_bank`, `factorialPromotion_with_old_complete_bank` — proving the bank inside `W_n = P_n#` resolves the entire next primorial `W_{n+1} = P_{n+1} W_n < (P_n# + 1)^2` with zero external prime tables.
- **Full 4-Coordinate Grid (`#001–#014`):** `#010` `GridCoord A` + `#013` `WaveShearQuotientWitness` (`A · t_wave + r_slot = d · u_cof + rem`), 14-Procession spatial registry (Unit, Squares, Omega, Modular), and `#150` pure-integer Euclidean `FractionPair` / `RationalPincer`.
- **Hard Architectural Gates (`CurrentInstructions-FromJesse.txt`):**
  1. **Zero Bare 1D CRT:** Every modular relation carries `(t_wave, r_slot, u_cof, rem)`; bare 1D CRT fails out at `67#` (`G_Q(67#) ≥ 140 > 134` at `X_0 ≈ 5.6 × 10^{24}`, `v3.22` negative control), which is inconsequential inside EFT because `#171`'s Wave-0 Prefix step gives pure primality & Exact Species up to `(P_n#)^2` while only needed through `P_{n+1}#`.
  2. **Disjoint Pvens `q > 2` & Chiral Split `W^±`:** Never regress to bare odd-number counting or rough-count `|HeadRough| - ∑ cap(q)` scoreboards (`R50-DRIFT-RETIRE-HEADROUGH`).
  3. **Square Cutoff Only (`q ≤ ⌊√U⌋`):** Sole primary composite boundary; zero CubeShell prime-sieve proxies.

### 1.2 Tier B (Verified `v3.22–v3.29-research` Infrastructure)
- **Canonical Python Kernel Library ([`Python/eft_kernel_lib/`](../../Python/eft_kernel_lib/__init__.py)):** `22` pure-Python stdlib files, `100+` `@lean_spec` anchors, **`10` native engines** (the 9 original engines + `v328_receiver_primitives.py` syncing `v3.28.0` compiled Lean receivers plus `v3.29` Golden-Ratio `midpoint_injective_2c_odd_exact` & non-tautological `fuss_catalan_17m3_rho_shell_exact`), **`831 / 831`** Stage-0 + **`664 / 664`** core parity checks, **`0` NFF violations**.
- **Disk-Backed Precomputed Spaces (Read-Only, Outside `.git`):** `/home/nothideokuze/NewMagik/EFT_Precomputed_Space/` (`2.6 GB`):
  - **Space #1 (5UP–19UP Coordinate Grid, `N = 10,000,000`):** `664,579` primes built in `4` `#171` bank-lead jumps (`6.88 s`, `0` sieves), `142,725,365` verified internal zero events, `prime_bank.bin` + `cardinal_spine.bin` (certifying zero-sieve shells up to `x = 10^{12}`!).
  - **Space #2 (Lemniscate `inv3D` + `!0` / `#146` `NativeOmegaV4` + `#085` Crescent + Cornacchia `ℤ[i]`/`ℤ[ω]` + `allgaps_cache.sqlite`)** + external C++17 compiled helpers under `EFT_Precomputed_Space/bin/`.

---

## 2. Layer 1 — Exact & PseudoPrime Species, `PrimeEX` `D·T²` & `#146` `i^Ω` Rotor

- **Tier A (Lean `v3.21`):**
  - `#021–#033`, `#162`: Reversible `PrimeEX` dehydration/rehydration (`#023`, `#024`), `13` disjoint canonical species (`#027`), Indexed RSC (`x = R · S² · C³ ↔ D · T²`), `PseudoSpecies9` (`little ω > 1` offset timing), Catalan weighting (`#032–#033`), Klein-4 subgroup quadratic immunity (`#162`), and `#146` Quarter-Turn `NativeOmegaV4` (`i^Ω` rotor).
  - `#043`, `#068`: Dual LPF/GPF square horizon (`p² < pg < g² < g p_next`), `8`-of-`12` composite species extinction above `√E`, exact WaveSet-Grid = GPF Quotient-Zone polynomial duality (`pulseGridFlickerPoly_eq_quotientZoneFlickerPoly`).
- **Tier B (Verified `v3.22–v3.26`):**
  - **`#023/#024` `D · T²` Tower:** Verified `100%` across `1,000,000` integers (`39.2074%` square-block absorption; squarefree `T = 1 → 15/π²`, squares `D = 1 → ζ(4)` reconstruct `ζ(2)` to `3.42e-7`; Space #2 `ℤ[i]`/`ℤ[ω]` match Catalan `G = L(2, χ_{-4})` to `3.5e-11` and `1.11e-16` on `lcm(4, A)`). Consumed by **`05_RH_And_GRH`**, **`03_Twin_Primes`**, and **`04_Goldbach`**.
  - **`#146` `i^Ω` Rotor:** Annihilates `100%` of `Ω = 2` semiprimes (`P-2` and `SQ-A`) identically; coupled with `16-M3` `C_3` clearing gives exact `Im_{C_3}(i^Ω) == π` with `0` triprime leaks (`v3.23`, `v3.26` up to `N = 1M`). Consumed by **`02_Legendre`**, **`04_Goldbach`**, and **`05_RH_And_GRH`**.

---

## 3. Layer 2 — Exact Flicker, `#163` Lifted Quotient Shear & `#084 ↔ #085` Reciprocal Hyperbola

- **Tier A (Lean `v3.21`):**
  - `#034–#048`, `#151`, `#161`, `#163`, `#165`, `#166`: `ExactFlicker`, `PnPlusOneFlickerEvolution`, `ExactFlickerInfinitePnPlusOneClosure`, `Wave 0 = Prefix` causal cones (`#161`), factorial/primorial/squarorial/`lcmAnchor` locks (`#151`), **`#163` lifted quotient shear** `(p·d)·((X/d)/p) + (X % d + d·((X/d) % p)) = X` (`Q_{pd}, R_{pd}`), anchored Prefix/Tail bisection, `ProperFlicker` (`#165`), and disjoint P-ven valuation shells `V_{p,k,r}` + Newton's Shadow Clock (`#166`).
  - **`#084` ([ModularComplementRules.lean](../../Operations/ReciprocityRules/ModularComplementRules.lean)):** `QRCoordinate = (N/m, N%m)`, `omcDefect`, `omcDefectDecode`, `midpointLowerBorrow`, `midpointUpperCarry`, `qrAddCarry`, `primeEXCarryPair`, `oneCellReflectionDefect`.
  - **`#085` ([ComplexReciprocalRules.lean](../../Operations/ReciprocityRules/ComplexReciprocalRules.lean)):** `mobiusUnitInversion`, `mobiusUnitDiskU`, `hilbert90GridUnit`, `signedHilbert90GridSwitch(t, r)` (`(t, 0) ↦ +1`, `(0, r) ↦ -1`, `(t, -r) ↦ h₉₀⁻¹`), `kRootTowerGridLift(k, t, r)` (maps onto `Re(s) = 1/(2k)`), and `!0` `bangZeroCircleSwitch(√N)` (`+d ↔ -u`, fixes `±i√N`, `0 ↦ 0`).
- **Tier B (Verified `v3.25–v3.26`):**
  - **Full `(Q_d, r_d)` Reciprocal Hyperbola (`d · Q_d + r_d = N`) 3-Zone Structure:**
    - *Zone 1 (`Q_d = 1`, `d > N/2`):* pure complement `r_d = N - d`.
    - *Zone 2 (`2 ≤ Q_d < √N`):* linear `-Q_d` arithmetic progression blocks (`r_{d+1} - r_d = -Q_d`, `7,381/7,381` exact steps on Legendre shells; `100%` of `(C_3, N/2]` primes live in ONE single block `Q = q - 1`; Goldbach Zone-2 `q > √(E/2) ⇔ Q_q < 2q` gives `0` lower hits!).
    - *Zone 3 (`d ≈ √N`):* symmetric difference-of-squares parabola `r_{S±k} = r_S + k²` (`Δ³r = 0`), governing local `Ω`-window births.
  - **Exact `#084 ↔ #085` Cauchy–Lorentzian Block Law (`v3.26` Bridge 1A + `T1`):** Inside every Zone-1/2 block `B_q(N)`, `q²` cancels identically: `h₉₀(q, r_d) = -1 + 2 / (1 + i(j + θ_q))`, and `kRootTowerGridLift(k, q, r_d)` traces an exact uniform vertical comb stepping by `Δt = -1/(2k)` hitting `t = 0 ⇔ q | N`. Unconditional `L¹` step-defect `< 5.153√X` and compiled Lean compression theorem `|M_PX + H90_PX_Re| = |P_90(X)| ≤ (31/5)·√X = 6.2√X` (`p90_unconditional_sqrt_compression_bound` in `DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge.lean:364`).
  - **Exact `#163` Two-Stage Boolean-Cube Carry Cancellation (`v3.25–v3.26`):** Separates base `R_d` from lifted `d(Q_d % q)` shear, achieving **`99.81%` (`10k`) → `99.87%` (`100k`) → `99.90%` (`250k`) → `99.9102%` (`1M`, `x = 10^{12}`)** cancellation (and powering `T5`'s exact 2-stage CRT projection across `50.71T` Twin Prime slots!).
  - **Exact `#085` `SL(2, ℝ)` Beltrami Factorization (`v3.25`):** `A(u(s)) = L(-2t) diag(y⁻¹, y) L(-2t)^T` (`y = 2σ - 1`, `det = 1`) removes `O(t⁴)` shear blowup through `t = 10^{24}` while proving geometry alone sits at infinite geodesic distance `ln(1/y)` as `σ ↓ 1/2` (`v3.25-GUARD-02`).

---

## 4. Layer 3 — Shared Wave-Clearing (`16-M3`), Faithful `#049` Burau, `#159` Outward Quintic, `24-M1` & Tail 8

- **Unified `16-M3` `C_3` Cube-Root Wave Clearing (`v3.23–v3.26` — Unifies `02_Legendre`, `04_Goldbach`, PrimeGaps & `05_RH`):**
  - Clearing lower primes `p ≤ C_3 = ⌊U^{1/3}⌋` kills **`100%` of `Ω ≥ 3` composites (`0` leaks)** across all `3,160+` Legendre shells up to `N = 1M` (`10^{12}`), all `94` Goldbach targets up to `E = 100M`, and all `75` first-occurrence PrimeGaps (`2.63×` Redundant `C_3` Prefix Shear removal).
  - Both Legendre shells (`59.00%` at `10^{12}`) and Goldbach `6`-Rail chords (`60.46%–61.34%` at `10M`, `~59.5%` at `100M`) converge to the **exact same Buchstab `u = 3` constant**:
    $$\frac{1}{1 + \ln 2} = \mathbf{59.0616\%} \quad (> 50\% \text{ prime majority, } 0\ \Omega \ge 3\text{ leaks}).$$
  - Coupled with `17-M3` Fuss–Catalan cubic contraction `ρ(N)·(ln N)² → (27/16) ln 2 (1 + ln 2) = 1.98045` (`0.000598 ≪ 1` at `N = 10^{25}`).
- **Faithful Low-Strand (`B_3`/`B_4`) `#049` Timing Burau Lock (`v3.25–v3.26` — Used by `02_Legendre` & `03_Twin_Primes`):**
  - Lean `#049` ([BurauGapRepresentation.lean](../../FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean)) + `IntegralB4SquierConeAndLKBRelationBridge.lean` prove `∑ d_i² = G''(1) + G'(1)`, `2·d_a·d_b` coalescence energy, and `B_3/B_4` Squier `LDL` unitarity.
  - **`v3.25` Dual Bigelow `B_5` Certification (`Aut(F_5)` + `10×10` `LKB_5`):** Explicit `122`-crossing `B_5` kernel witness `Burau_5(w) == I_4` proves **Primorial Bisection (`≤ 4` strands, coprime to anchor `W`)** is mandatory for all `N ≥ 11` (`0` collisions in `B_3/B_4`).
- **`#159` Wave-0 Primorial Anchors & Outward `C^2` Quintic Wave-Tail (`v3.25–v3.26` — Used by `05_RH_And_GRH`):**
  - Freeze Wave 0 `[1, X]` verbatim and attach the **outward** `C^2` quintic tail `w_5(u) = 1 - 10u³ + 15u⁴ - 6u⁵` strictly on `(X, X + W_tail]` (never inward `[X/2, X]`, `v3.26-GUARD-02`).
- **`24-M1` Discrete Abel Summation + Piecewise Dusart (2010) Bounds (`v3.24–v3.26` — Used by `02_Legendre` & `04_Goldbach`):**
  - Verified with `0` mismatches across `728 / 728` Space #1 `pi(x)` checkpoints (`[17, 10^7]`); cuts Legendre rounding `16.3×–22.3×` and yields Goldbach's unconditional single-arm ceiling `≤ 0.8094` (`100M`) and `≤ 0.8119` (`10^{50}`).
- **Layered Tail 8 Architecture (`v3.22` Shootout Verdict):**
  - Replaces `44-M1c`'s lossy scalar `min` (which dropped `36,541` Goldbach / `807` Legendre witnesses) with witness-preserving `RW-2` `PlacedShadowWitness` + OMC `S_cof ∩ S_ph` + `p5_2d_diag_m2` + `#146` Rotor (`0` dropped witnesses; `97.72%` at `E = 2M`; `340/340` at `N = 3,000`).
- **Bidirectional PrimeGaps Shared Bridge (`v3.22–v3.24`, `prime_gaps_merit20/` + `allgaps_cache.sqlite`):**
  - `#172` `(q - p)² ≤ 4p ⇔ Legendre` (`664,578/664,578` verified); Goldbach bilateral radius blackout `K_min ≥ max(t, g - t)` (`0/1,711` exceptions); `2.63×` Redundant `C_3` Prefix Shear cut (`75/75` gaps); Script 12 log-free rational dyadic gap law (`123/256`, `19/8`, `S_tilde(g)`) passes `787/787` (`5.88×` tighter RMSE than Cramér).

---

## 5. Layer 4 — Shared Lean Rewiring Spine (`RW-1..RW-4`, **PROMOTED TO TIER A IN `v3.28.0`**)

All `5` shared pure-discrete rewiring modules compiled cleanly under `Goldbach/Research/PairedContinuation/` (`LAW-1`–`LAW-5`, `< 600`L each, `.olean < 190` KiB, `0` `ℝ`/`ℂ`/`Classical`/`sorry`/`omega`/`decide`) and are wired into **`exactFlickerTheorem_v3_28_0_master_capstone`** ([ExactFlickerFrameworkV4MasterCapstone.lean](../../Goldbach/Research/PairedContinuation/ExactFlickerFrameworkV4MasterCapstone.lean)):

| Compiled `v3.28.0` Module | Shared Seam Closed | Key Lean-Proved Declarations |
|---|---|---|
| [Rewire1BankScaleAndFlickerRulerBridge.lean](../../Goldbach/Research/PairedContinuation/Rewire1BankScaleAndFlickerRulerBridge.lean) (`RW-1`, `584`L) | Connects `#171` `GeneratedStageState` directly into `#043`/`#048`/`#166` Flicker & `P_{n+1}` ruler + scale invariance (`mod 4 = 2`, `p_n#` ruler) | `genPrimorial_mod_four_eq_two`, `stageToAnchorRefinement`, `generatedStage_waveShear_transport`, `generatedStage_bank_resolves_flicker_square_horizon` |
| [Rewire2PlacedShadowAndC3HyperbolaBridge.lean](../../Goldbach/Research/PairedContinuation/Rewire2PlacedShadowAndC3HyperbolaBridge.lean) (`RW-2`, `554`L) | Binds `PlacedShadowWitness`, `#163` `R_{pd}`, `#166` `V_{p,k,r}`, `16-M3` `C_3` zero-`Ω ≥ 3`, `#146` `Im_{C_3}(i^Ω) = π`, and `#084` 3-Zone `(Q_d, r_d)` hyperbola | `hyperbola_zone1_unit_quotient`, `hyperbola_zone2_linear_step`, `hyperbola_zone3_parabola_third_diff`, `c3_cleared_zero_omega_ge_three` |
| [Rewire3PlacedShadowOMCMURShieldBridge.lean](../../Goldbach/Research/PairedContinuation/Rewire3PlacedShadowOMCMURShieldBridge.lean) (`RW-3`, `488`L) | Feeds `PlacedShadowWitness` + witness-preserving layered Tail 8 (`S_cof ∩ S_ph` vs. lossy scalar `min`) into `#086–#097` OMC/MUR/Shield & `#167`/`#169` Gram | `layered_tail8_scalar_min_vs_intersection_counterexample`, `placedShadow_bilateral_omc_carrier`, `placedShadow_disjoint_pven_conservation` |
| [CrescentOpenShellTimedInv3DAndWPromotionBridge.lean](../../Goldbach/Research/PairedContinuation/CrescentOpenShellTimedInv3DAndWPromotionBridge.lean) (`Run 50`, `595`L) | Formalizes Run 50 open-shell `C34-G3` guard, timed `inv3D` Lemniscate transport, and `W → qW` affine discrepancy recurrence (`R79-GUARD-PROMO-CYCLE`) | `crescent_timed_inv3D_and_w_promotion_bundle` |
| [Rewire4DiscreteCapstoneConsumersAndPrimeGapsBridge.lean](../../Goldbach/Research/PairedContinuation/Rewire4DiscreteCapstoneConsumersAndPrimeGapsBridge.lean) (`RW-4`, `578`L) | Connects `RW-1..RW-3` to discrete Goldbach/Legendre/Twin consumers + Script 12 log-free dyadic PrimeGaps envelope + bilateral blackout `K_min ≥ max(t, g - t)` + anti-1D-CRT wave-shear refutation | `rewire4_consumers_and_primeGaps_bundle` |
