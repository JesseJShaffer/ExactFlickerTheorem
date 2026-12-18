# Next Runs Planning Note — ExactFlickerTheorem (`v3.82 → v3.83+`)

> **Purpose:** Durable circle-back roadmap after completing **`v3.82.0` (Native EFT 5-Track Wave-Decay, Multi-Order `p^k` & Polynomial-Mask Lab `NativeEFTWaveDecayAndMasksLab_v382` [`W1–W5`] + Paired Lean 4.36 Harvest + Burner 4 Reset + Paired Peg Board Sprint `#35` [`#173–#176`])** — executing all 5 native EFT workers (`NFF-LAW-2c [PASS]`, `0` violations, `15/15` independent recomputations exact, `0` control false positives), promoting **`+7` zero-debt Lean `4.36` modules** (`4,247` lines, `84` audited public theorems [`121` decls], `7/7` `leanchecker --verbose` PASS, `0` unused direct EFT imports, `0` forbidden tokens, **`1,638` compiled files**, **`73/73` TwinPrimes zero-debt**, **Peg Board `176 + 12`**, `passed=True`), resetting Burner 4 (`1 → 0`) so **ALL 4 BURNERS HIT ZERO (`0 / 0 / 0 / 0`)**, and refreshing Crystal Caverns `v2.3` (`SHA256SUMS_v383.txt`)!

---

## 1. Current Baseline & Stove Clock Snapshot (`v3.82.0` Sealed)

| Conjecture | Stove Clock (`Max = 2`) | Sealed Compiled Baseline (`v3.82.0`) | Exact Open Frontier |
|---|---:|---|---|
| **Legendre & Tail 9** | **`0`** | `244` promoted pure-discrete modules (`24` `LegendreFirstOwner` incl. **`v3.82.0`** `LegendreFLogVerticalBandPKAndDualBlindspotMaskBridge`: vertical `fLog` `k! → (k+1)!` anchor + `#163`/`#013` shear, multi-order `p^k` valuation partition + cube-onset extinction, pure-`ℚ` 2/3-band Cauchy dominance [`12/12` wins], falling-factorial/cubic 13-Species & `y`-trim identities, `Deg 2` Tail-Zero `32M-17C₁+2C₂-15Q_pow ≤ 15π`, & **HEADLINE `Deg 4` Exact `Ω ≤ 5` Lithographic Identity** `1024M-709C₁+394C₂-144C₃+24C₄-315Q_pow = 315π` at `b = icbrtNat N` + Dual-Blindspot slack receivers; `W1` doubly-screened `(u, p)` `16.38×` gain & `R1(24)` `T5c` `94.84%` cut) + `5` `Compiled ℝ/ℂ` unconditional wall bridges (`1,649.20 / 200/11`, `907.06 / 10`, `604.70 / 20/3` on Order-8 `R1(24)`)! | Uniform doubly-screened Type-II `(u, p)` dispersion (`E_flat < 20/3` or `quadEnergy < 1,649.20`), uniform `C₂` bound for Dyadic `M` at `N^{1/3}`, uniform Dual-Blindspot slack, or `ConicPairs` uniform supply |
| **Goldbach** | **`0`** | `GoldbachCondX1RowSpaceAndBDHFano` + `ShiftedGammaPrimeRails/` + `OptionCThreeBurners/` (`9` Goldbach + `v3.81.0` `Burner13` + **`v3.82.0` `W3` 2-band `p^k` [`6/6` wins] + shared pure-`ℚ` `twoBand_cauchy_dominates_unbanded_rat` + Peg Board `#174` Cauchy–Davenport**; last dedicated Goldbach Lean file `v3.81.0` `Burner13`) | Uniform all-`E` `RemainingRoom T (2*M)`, uniform `∑ ub(p) < M_ch`, or uniform `goldbachChiralFlatEnergy < 1/ρ` (`null_cost`) |
| **Twin Primes** | **`0`** | `TwinZeroTailAndTwoMergeLocks` + `TwinContinuousTiltCerts` + `OptionCThreeBurners/` (`10` mods, **`73/73` zero-debt**, incl. **`v3.82.0` `Burner2_Twin2Fac6SeamCascadeAndWaveDecayBridge`**: exact `2!` adjacent-wave & `3!=6` boundary-seam bijection + opposite chirality `χ₄ = -1` [`4,802/4,802` twins], `4!=24` 4-lane & general `k!` cascade, dynamic prime-wave decay step conservation, Square-Cutoff primality iff, & `infinitely_many_twins_iff_persistent_sixSeams`) | Uniform localized `sink` + `no-tail` contraction on `[pₙ², pₙ₊₁²)`, uniform persistent `6`-seam wave-decay survival, uniform `∑ (ub₅ + ub₃) < M_open`, or uniform `twinOpenDualFlatEnergy < null_cost` |
| **Direct RH & GRH/ERH** | **`0`** | `V357AnalyticSeamConsolidation` + `OptionCThreeBurners/` (`13` mods in `RiemannHypothesis/Research/` incl. **`v3.82.0` `Burner4_DirectRH40ZeroTableAndGRH1DFiveGapBridge` — Burner 4 Reset `1 → 0`!** Zero-hypothesis `57323/1000 < log(67#) < 57325/1000`, pure-`ℕ` interval-safe `sideCertOk` + certified **`40`-zero Odlyzko bracket table** `zero40Table` at `g = 161/10` proving `elem_40 ≤ 9943/10^6 < 1/100 ≤ 125/10000` [`29.04×` sharper than OFF] wired directly into **`fejer_strip_67p_05009_from_40zero_table`**; plus GRH/ERH `#122` `Ξ` `< 0.27%` Lebesgue moment-integral sandwich, exact `(1 - d_k)` gap stability, & `fiveGap_momentToRayA_box_transfer`!) | Direct RH: Riemann–Siegel / argument-principle completeness for `zero40Table` up to `T₀ = 121` + non-circular `|H_ratio(s)|` as `σ → 1/2⁺`; GRH/ERH: uniform analytic **1D (`M ≥ 28`)** bounds on the 5 gaps `(d₁..d₅)` of `Φ₁(t)` + `ε_R ≤ 1/100` at `n ≥ (5/2)·d`; & symbolic-`H` Weil positivity |

**CLOCK STATUS:** **`0 / 0 / 0 / 0`** (ALL 4 BURNERS AT ZERO — next natural steps: **Kirara Chapter 14 + Website Refresh + Git Sync**, followed by **`v3.83`** targeting dedicated Goldbach multi-band/Cauchy–Davenport Lean bridge, doubly-screened Type-II `(u, p)` dispersion & `R1(24)` `T5c` formalization on Legendre, `6`-seam wave-decay quantitative bounds on Twin Primes, and Riemann–Siegel `T₁₂₁` completeness + `Φ₁(t)` 5-gap `M ≥ 28` analytic bounds on Burner 4!).

### Completed & Next Queue (`2026-12-18`)
1. ~~**Round +1 (`v3.76.0`) — Deep Option 4: Peg Board Sprint #34 (`#169–#172`) + Circle-Back Round 3 (`#111+, #129+, #156+, #164+`)**~~ — **SEALED `v3.76.0`!** (`172 + 12` Peg Board, `1,617` compiled files, `SHA256SUMS_v376.txt`!)
2. ~~**Round +2 (`v3.77.0`) — Burners 1 & 3 (Goldbach + Twin Primes) Stove-Clock Reset (`1/2/2/1` → `2/0/0/2`)**~~ — **SEALED `v3.77.0`!** (`1,619` compiled files, `70/70` TwinPrimes zero-debt, `SHA256SUMS_v377.txt`!)
3. ~~**Round +3 (`Crystal Caverns v2.3` + `Mod12PQC v2.2 Gate G14`)**~~ — **SEALED!** (`54,175` Prop 3.1 keys, `17` bounded TT keys, Tier-0 direct `apply/exact`, `STRUCT-DRIFT-01/02/03`, MCP Tool `#11`, `SHA256SUMS_v378.txt`, `MODE_WHT_LOSSLESS_EF = 2` `20.9×` 64-QAM / `5.54×` FSK / `17.66` MS/s AVX2, `G1–G14` PASS!)
4. ~~**Neon Path 09 (`v3.78.0`) — Burners 2 & 4 (Legendre + Direct RH & GRH/ERH) Stove-Clock Reset (`2/0/0/2` → `0/1/1/0`)**~~ — **SEALED `v3.78.0`!** (`+2` zero-debt modules, `1,658`L, `44` audited thms, `2/2` `leanchecker`, `1,621` compiled files, `SHA256SUMS_v379.txt`!)
5. ~~**Neon Path 10 (`v3.79.0`) — Paired Option 1 + Option 3: Burners 1, 2, & 3 Push (`0/1/1/0` → `0/0/0/1`)**~~ — **SEALED `v3.79.0`!** (`+3` zero-debt modules, `1,763`L, `39` audited thms, `3/3` `leanchecker`, `1,624` compiled files, `71/71` TwinPrimes zero-debt, unconditional `824.60 / 477.40 / 412.30` Legendre walls, `SHA256SUMS_v380.txt`!)
6. ~~**Neon Path 11 (`v3.80.0`) — Paired Parity-Break & Option 2 Lab (`ParityBreakAndOption2ProbeLab_v380`) + Lean Harvest + Burner 4 Reset (`0/0/0/1` → `0/1/1/0`)**~~ — **SEALED `v3.80.0`!** (`7` Python scripts + `16` JSON receipts + `19/19` independent recomputations + `NFF-LAW-2c [PASS]` + `+3` zero-debt Lean modules, `1,504`L, `47` audited thms, `3/3` `leanchecker`, `1,627` compiled files, `SHA256SUMS_v381.txt`!)
7. ~~**Neon Path 12 (`v3.81.0`) — Rev 2 Inclusive 4-Discipline Lab (`PostProbe4DisciplineLab_v381`, `D1–D5`) + Paired Lean Harvest + Burners 1 & 3 Reset (`0/1/1/0` → `0/0/0/1`)**~~ — **SEALED `v3.81.0`!** (`7` Python scripts + `6` JSON receipts + `18/18` independent recomputations + `NFF-LAW-2c [PASS]` + `+4` zero-debt Lean modules, `2,432`L, `56` audited thms [`78` decls], `4/4` `leanchecker`, `0` unused direct EFT imports, `1,631` compiled files, `72/72` TwinPrimes zero-debt, doubled unconditional Order-8 `R1(24)` walls `1,649.20 / 907.06 / 604.70`, `SHA256SUMS_v382.txt`!)
8. ~~**Neon Path 13 (`v3.82.0`) — Native EFT 5-Track Wave-Decay, Multi-Order `p^k` & Polynomial-Mask Lab (`NativeEFTWaveDecayAndMasksLab_v382`, `W1–W5`) + Paired Lean Harvest + Burner 4 Reset (`1 → 0`) + Paired Peg Board Sprint `#35` (`#173–#176`)**~~ — **SEALED `v3.82.0`!** (`7` Python scripts + `6` JSON receipts + `15/15` independent recomputations + `NFF-LAW-2c [PASS]` + `+7` zero-debt Lean modules, `4,247`L, `84` audited thms [`121` decls], `7/7` `leanchecker`, `0` unused direct EFT imports, **`1,638` compiled files**, **`73/73` TwinPrimes zero-debt**, **Peg Board `176 + 12`**, **Stove Clock `0/0/0/0`**, `SHA256SUMS_v383.txt`!)
9. **Next Queue (`v3.83+`):** (1) **Kirara Chapter 14 + Website Refresh** (`lemniscate.shaffer.one` + `crystal_public_data.js` synced to `v3.82.0` / `SHA256SUMS_v383.txt`) + Git sync; (2) **`v3.83` Research + Lean Harvest:** Dedicated Goldbach multi-band / Cauchy–Davenport Lean bridge, doubly-screened Type-II `(u, p)` dispersion & `R1(24)` `T5c` flow formalization on Legendre, quantitative `6`-seam wave-decay bounds on Twin Primes, and Direct RH `T₁₂₁` completeness + GRH `Φ₁(t)` 5-gap analytic `M ≥ 28` bounds on Burner 4!

---

## 2. Option A — Neon Path 1 (Part 1 SEALED `v3.67.0` · Part 2 SEALED `v3.69.0`!)

- **Part 1 (`v3.67.0` `AnnulusBSafePrimitivityAndWall252.lean`):** Zero-`gcd` `bSafeGen` thin-annulus primitivity & `#024` squarefree characterization, exact bare `C₁ − 2 C₂` accounting (`~70%` at `√N`, negative at `cbrt`).
- **Part 2 — PROBED & SEALED (`LegendreNeonPathsPart2Lab_v369` → `v3.69.0` `AnnulusSpeciesAnnihilatorAndScreenedLagBridge.lean`):**
  - Proved the **Exact-Species Lattice-Annulus Annihilator Tower (ZERO `upperCredit`!)**:
    - **Level 1 (`2M - C₁ - Q_pow`, universal ALL cutoffs):** `1,768/1,768` dense + `48/48` landmarks positive (`93.0%` at `√N`, `64.5%–67.6%` at `cbrt` where `C₁ - 2 C₂` crashed to `-60.5%`), strictly dominates `C₁ - 2 C₂` at every `r ≥ 4`.
    - **Level 2 (`8M - 5C₁ + 2C₂ - 3Q_pow = 3π_chart`, exact at `√N`):** Proves `(Nat.sqrt N + 1)^4 > N² + 2N` (`∀ N`), forcing `ω(x) ≤ 3` (`r ∈ {1, 2, 4}`) and recovering **`100.00%` of chart primes** with ZERO `upperCredit` and `0` on both zero-prime controls (`v3.69-GUARD-LEG-02`: restricted strictly to `b ≥ √N` since `ω = 4` gives `+24`).
    - **Level 3 (`64M - 43C₁ + 22C₂ - 6C₃ - 21Q_pow ≤ 21π`, universal ALL cutoffs):** `0` pointwise composite overpayments across all `1,816` runs, **`100.00%` exact** at `⌊N^(2/5)⌋`, and **`98.53%–100.00%`** at `7/19` and `cbrt` with ZERO `upperCredit`.

---

## 3. Option B — Neon Path 2 (Part 1 SEALED `v3.67.0` · Part 2 SEALED `v3.69.0`!)

- **Part 1 (`v3.67.0` `AnnulusBSafePrimitivityAndWall252.lean`):** Certified `2^60` `heightRate` sweep through `N = 2M` (`sqrt < 36/100`, `cbrt < 56/100`), upgraded parametric walls `251.96 / 259.63` & `161.97 / 166.91`, strict `yTrim > 2×`.
- **Part 2 — PROBED & SEALED (`LegendreNeonPathsPart2Lab_v369` → `v3.69.0` `AnnulusSpeciesAnnihilatorAndScreenedLagBridge` + `LegendrePrimitiveCharacterHeightRateAndWall252Bridge`):**
  - **Closed `G-06` unconditionally:** Pure-`ℤ` primitive `χ₄`/`χ₃` (`|∑_{Ioc} χ_q| ≤ 1`, `3×` sharper than period-12 `chartSign`) + exact `χ₃` cancellation `-log 2/2 + log 4/4 = 0` prove `|S₄| ≤ 57/16`, `|S₃| ≤ 19/4`, error constants `81/16` (`C₅`, `3.06×` tighter) and `25/4` (`C₃`, `2.48×` tighter), discharging `hrho` into unconditional all-`N` **`251.96`** (`√N`, `N ≥ 2^1182`/`2^1440`) and **`161.97`** (`cbrt`, `N ≥ 2^2226`/`2^2712`) single-chart receivers!
  - **Screened lag-transposed `openBandEnergy`:** Proved exact lag transposition `screenedOpenPairs2x L S = 2 * ∑ lagHitCount S Δ` & monotonicity (`actual ≤ √N-screened ≤ W13 ≤ W7 ≤ yTrim ≤ flat`). At `N = 510,510 C₅`, `√N`-screened cofactor slots collapse flat `35.068` → `yTrim 15.409` → **`0.431`** (**`81.33×` below flat**, **`1.89×`** of actual `0.228`, flat ratio across `10k..510k`), leaving a uniform short-progression `I_p` rough-count bound (`v3.69-GUARD-LEG-03`) as the exact remaining analytic seam.

---

## 4. Option C — SEALED IN `v3.68.0` (All 3 Burners Reset `Clock 2 → 0`!)

- **Lab (`OptionCThreeBurnersLab_v368/`):** `4` scripts (`b1`, `b2`, `b3`, `independent_recompute`), `NFF-LAW-2c Audit [PASS] | violations=0`, paired `EFT-ON > EFT-OFF` across all 3 burners.
- **Burner 1 — Goldbach (`clock 2 → 0`):** Promoted `Burner1_GoldbachBSafeMirrorAndBandwiseO1Bridge.lean` (`392`L, `13` thms, `0` `ℝ`/`ℂ`) — square-immune `R5/R7/R11` `bSafeMirror`, universal `goldbachQuadCappedScore` (`0` overpayments across `474` runs), & pure-`ℚ` bandwise CS `(O1)` elimination (`3`-band ≤ `1`-band < coarse `12/12`, totient Fano `≤ 0.3245`).
- **Burner 2 — Twin Primes (`clock 2 → 0`):** Promoted `Burner2_TwinBSafeJoinAndMergePigeonholeBridge.lean` (`449`L, `11` thms, `0` `ℝ`/`ℂ`) — bilateral `(R5, R7)` square-immune `bSafeTwin`, `#024`-hardened `twinQuadCappedTerm` catching `(125, 127) = (5³, 127)`, additive join `S₅ + S₃ - 1` (`4.04×` stronger), & exact `physicalMergePartition` `2m` kill-budget + 2-residue mod-`p` pigeonhole cap (`k₂ - k₀ ≥ p` & `6g ≡ ±2 mod p`, `3.86×` tail suppression).
- **Burner 3/4 — Direct RH & GRH/ERH (`clock 2 → 0`):** Promoted `Burner34_AllOddMEMStripSidebandAndLinearStieltjesBridge.lean` (`372`L, `9` thms, `ℝ/ℂ`) — universal all-odd-`m` (`m = 2r + 1`) `emBoundarySum = 0` for `K ≤ 2r + 3`, analytic continuous-strip relative sideband absorption (`≤ 6.44%` on `23#` `[0.5048, 1]`), & linear-`n` (`n ≥ 2d`, `d²/2 ×` below `d³`!) Direct Stieltjes `0 < B_k` over widened `-(13/8) t² ≤ u ≤ 0`.

---

## 5. Option D — Executed in `v3.66.0` (Consolidation, Peg Board Sprint #32 & Website Sync)

- Synced all Tier-1 Tracking ledgers (`00_Tracking_Index.md`, `Closures.MD`, `4_Burner_Stove_Tracker.md`, `Master_Guardrail_Registry.md`, `PegBoard_Master_Tracker.md`, `Legendre_Unconditional_Theory_Tracker.md`).
- Pure-discrete **Peg Board Sprint #32 (`#161–#164`)**: Schur's Theorem + $3^r$ sum-free partition, Erdős–Ko–Rado, Erdős–Szekeres monotone subsequences, and Kővári–Sós–Turán $K_{2, t}$-free bipartite double-counting.
- Refreshed 7-Crystal Shelf + TheoremCrystal v2 Overlay + Website (`lemniscate.shaffer.one`) introducing **Kirara** (twin-tailed nekomata companion beside Kurama's nine tails, upgraded in `v3.67.0` with BOTH Kurama-style wireframe blueprint art & Cosmic Watch art + home-page cards).

---

## 6. Astra's Permanent 5-Point Hardening Checklist (Enforce on Every Future Run)

1. Always scan `upperCredit` to **`bSafe N = Nat.sqrt ((N^2 + 2N) / (Nat.sqrt N + 1))`** (never bare `⌊N^(3/4)⌋`, which misses `N = 12,766: 113·1201²`).
2. Enforce **pointwise composite checks** (`∀ x composite, score(x) ≤ 0`) alongside BOTH aggregate zero-prime controls (`deleted`, `double_even`).
3. Keep **restricted `#016`-pulse producers** strictly decoupled from full-factorization reference evaluators.
4. Formalize **exact algebraic ratios** (`2m/(m-4)` rather than overstated aggregate averages).
5. Expose **explicit rational hypotheses** (`rho0 > 0`, `heightRate ≤ rho0`) whenever relaxing a cutoff past a previously proved rate bound (`52/100`).
