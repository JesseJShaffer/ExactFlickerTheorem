# Next Runs Planning Note — ExactFlickerTheorem (`v3.79 → v3.80+`)

> **Purpose:** Durable circle-back roadmap after completing **`v3.79.0` Neon Path 10 (Paired Option 1 + Option 3: Burners 1, 2, & 3 Push)** — promoting **`+3` zero-debt Lean `4.36` modules** (`1,763` lines, `39` audited public theorems [`49` decls], `3/3` `leanchecker --verbose` PASS, `0` unused direct EFT imports, `0` forbidden tokens, **`1,624` compiled files**, `71/71` TwinPrimes zero-debt, `passed=True`), resetting Goldbach, Twin Primes, & Legendre to **`0`** (`0/1/1/0 → 0/0/0/1`, ALL 4 BURNERS `≤ 1`!), unconditionally discharging `hrho` on ALL FOUR `v3.78` Legendre walls (`824.60 / 849.72 / 477.40 / 412.30`), and refreshing Crystal Caverns `v2.3` (`SHA256SUMS_v380.txt`)!

---

## 1. Current Baseline & Stove Clock Snapshot (`v3.79.0` Sealed)

| Conjecture | Stove Clock (`Max = 2`) | Sealed Compiled Baseline (`v3.79.0`) | Exact Open Frontier |
|---|---:|---|---|
| **Legendre & Tail 9** | **`0`** | `240` promoted pure-discrete modules (`WFKHGDRCBXL` + `v3.64–v3.78` `LegendreFirstOwner` 12-module hardening) + `2` `Compiled ℝ/ℂ` unconditional wall bridges incl. **`v3.79.0` `LegendreKlein4R1UnconditionalHeightRateAndWall825Bridge`**: primitive `χ₁₂` (`L₁₂ ≥ 23/35`, `|T₁₂| ≤ 5/8`, `|S₁₂| ≤ 71/10`), Klein-4 `R1` `heightRate ≤ (1/4) log(log b / log a) + (17/2)/log a`, & **UNCONDITIONAL `hrho`-FREE ALL-`N` WALLS `824.60 / 849.72` (`R1@cbrt(U)`, `N ≥ 2^2190`), `477.40` (`R1@√N`, `N ≥ 2^1498`), & `412.30` (`C₅: N ≥ 2^684`, `C₃: N ≥ 2^834`)**! | Uniform `b`-rough short-progression `I_p` rough-count / `quadEnergy` bound (`< 824.60` `R1@cbrt(U)`, `< 477.40` `R1@√N`, `< 412.30` `C₅/C₃@cbrt(U)`, or `< 251.96` `C₅/C₃@√N`), uniform pure cube-root headroom `C₁ < 2M`, or `ConicPairs` uniform supply |
| **Goldbach** | **`0`** | `GoldbachCondX1RowSpaceAndBDHFano` + `ShiftedGammaPrimeRails/` + `OptionCThreeBurners/` (`9` mods incl. **`v3.79.0` `Burner1_GoldbachCascadedSubwheelAndMod12ChiralStepBridge`**: **Mod-6 / Mod-12 Chiral Step Locks** [`E ≡ 4 → 6`, `E ≡ 2 → 12` incl. ALL bilateral `2N²` with `3 ∤ N`, `E ≡ 0 → disjoint 6+12`], multi-level Cascaded Sub-Wheel + 2-Ray Bonferroni on stepped `ℕ`-safe modular slices, certifying **`+305..+2,428` positive Goldbach pairs** on `16/16` targets `50k..250k` & `7/7` bilateral `2N²`, `15.2×–53.7×` sharper than blind `W_13`!) | Uniform all-`E` `RemainingRoom T (2*M)` or uniform `∑_{p ∈ (b, √E]} ub(p) < M_ch` in `goldbach_chiral_split_6_12_receiver` |
| **Twin Primes** | **`0`** | `TwinZeroTailAndTwoMergeLocks` + `TwinContinuousTiltCerts` + `OptionCThreeBurners/` (`8` mods incl. **`v3.79.0` `Burner2_TwinCascadedSubwheelAndCrossArmFusedBridge`**, **`71/71` zero-debt**, `0` `ℝ`/`ℂ`: Cross-Arm Sum-Parity Law `q ∣ (m₁+m₂)`, Sub-Block Bilateral Exclusion `L.card + R.card ≤ max ubL ubR` [`15,910` active quarter-block exclusions, `0` violations], Mod-30 index lock, & multi-level Cascaded Sub-Wheel + 2-Ray Bonferroni certifying **`64/168` open `(p₁², p₂²)` windows strictly positive** up to `p₁ = 449`, `8.60×` vs blind `W_13`!) | Uniform localized `sink` + `no-tail` contraction on `[pₙ², pₙ₊₁²)` or uniform `∑_{q ∈ (b, p₁]} (ub₅ q + ub₃ q) < M_open` inside `(p₁², p₂²)` in `twin_openPrimeSq_cascaded_fused_receiver` |
| **Direct RH & GRH/ERH** | **`1`** | `V357AnalyticSeamConsolidation` + `OptionCThreeBurners/` (`11` mods in `RiemannHypothesis/Research/` incl. **`v3.78.0` `Burner34_Primorial67Sub0501StripAndGRHXiKernel5GapBridge`**: cures `v3.78-GUARD-RH-01` via independent two-band `L ≤ 60`, breaks `0.5010` with **`67# @ [0.5009, 1]`** & `40`-zero `T₁₂₁` discharge; `#122` Jacobi-theta `Ξ` kernel `m = 1` super-exponential dominance `∑ Φ_m ≤ 33 exp(-3π e^{2t}) Φ_1`; exact scale-free 5-gap reduction + `C₃ = 2d₁² - (1-d₁)²(d₂ - d₁/(1-d₁))` + pure Laguerre `a = db = dc = 0` + analytic 2-gap discharge of Witness `#21` `|t(M)|√M ≤ 2`!) | Formalize finite zero table `T₀ ≈ 121` (`40` zeros at `67#`) in Lean + non-circular `|H_ratio(s)|` as `σ → 1/2⁺`; uniform analytic **1D (`M ≥ 28`)** bounds on the 5 gaps `(d₁..d₅)` of Riemann `Ξ` + `ε_R ≤ 1/100` at `n ≥ (5/2)·d`; & symbolic-`H` Weil positivity |

**CLOCK STATUS:** **`0 / 0 / 0 / 1`** (ALL 4 BURNERS `≤ 1` — next natural cycle highlights Burner 4 Direct RH `40`-zero table + GRH `Ξ` 5-gap analytic bounds, Peg Board Sprint #35, or Kirara Chapter 11 website update!).

### Completed & Next Queue (`2026-12-17`)
1. ~~**Round +1 (`v3.76.0`) — Deep Option 4: Peg Board Sprint #34 (`#169–#172`) + Circle-Back Round 3 (`#111+, #129+, #156+, #164+`)**~~ — **SEALED `v3.76.0`!** (`172 + 12` Peg Board, `1,617` compiled files, `SHA256SUMS_v376.txt`!)
2. ~~**Round +2 (`v3.77.0`) — Burners 1 & 3 (Goldbach + Twin Primes) Stove-Clock Reset (`1/2/2/1` → `2/0/0/2`)**~~ — **SEALED `v3.77.0`!** (`1,619` compiled files, `70/70` TwinPrimes zero-debt, `SHA256SUMS_v377.txt`!)
3. ~~**Round +3 (`Crystal Caverns v2.3` + `Mod12PQC v2.2 Gate G14`)**~~ — **SEALED!** (`54,175` Prop 3.1 keys, `17` bounded TT keys, Tier-0 direct `apply/exact`, `STRUCT-DRIFT-01/02/03`, MCP Tool `#11`, `SHA256SUMS_v378.txt`, `MODE_WHT_LOSSLESS_EF = 2` `20.9×` 64-QAM / `5.54×` FSK / `17.66` MS/s AVX2, `G1–G14` PASS!)
4. ~~**Neon Path 09 (`v3.78.0`) — Burners 2 & 4 (Legendre + Direct RH & GRH/ERH) Stove-Clock Reset (`2/0/0/2` → `0/1/1/0`)**~~ — **SEALED `v3.78.0`!** (`+2` zero-debt modules, `1,658`L, `44` audited thms, `2/2` `leanchecker`, `1,621` compiled files, `SHA256SUMS_v379.txt`!)
5. ~~**Neon Path 10 (`v3.79.0`) — Paired Option 1 + Option 3: Burners 1, 2, & 3 Push (`0/1/1/0` → `0/0/0/1`)**~~ — **SEALED `v3.79.0`!** (`+3` zero-debt modules, `1,763`L, `39` audited thms, `3/3` `leanchecker`, `1,624` compiled files, `71/71` TwinPrimes zero-debt, unconditional `824.60 / 477.40 / 412.30` Legendre walls, `SHA256SUMS_v380.txt`!)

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
