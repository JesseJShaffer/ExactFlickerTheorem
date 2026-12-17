# Next Runs Planning Note — ExactFlickerTheorem (`v3.77 → v3.78+`)

> **Purpose:** Durable circle-back roadmap after completing **`v3.77.0` Neon Path 08 (Round +2 — Burners 1 & 3 [Goldbach + Twin Primes] Stove-Clock Reset)** — promoting **`+2` pure-discrete zero-debt Lean `4.36` modules** (`1,671` lines, `31` audited public theorems, `2/2` `leanchecker --verbose` PASS, `0` `ℝ`/`ℂ`, `0` `Classical`, `0` unused direct EFT imports, **`1,619` compiled files**, `passed=True`), resetting Goldbach & Twin Primes straight back to **`0`** (`1/2/2/1 → 2/0/0/2`, Twin Primes **`70/70` zero-debt**), and refreshing Crystal Caverns `v2.2` (`SHA256SUMS_v377.txt`, `1,624` EFT mods, `40,512` EFT decls, `143,615` total Lean decls, `71,576` v2.2 public skeletons)!

---

## 1. Current Baseline & Stove Clock Snapshot (`v3.77.0` Sealed)

| Conjecture | Stove Clock (`Max = 2`) | Sealed Compiled Baseline (`v3.77.0`) | Exact Open Frontier |
|---|---:|---|---|
| **Legendre & Tail 9** | **`2`** *(Reset after Round +3!)* | `239` promoted pure-discrete modules (`WFKHGDRCBXL` + `v3.64–v3.75` `LegendreFirstOwner` 11-module hardening incl. `v3.75.0` `LegendreClearShellCubeRootAndShortProgIpBridge` [pure zero-correction `2M - C₁ = π_chart` at `cbrt`, bilateral `4M - C₁ = π₋ + π₊` & `3M - C₁ ≤ π_both`, cube-root `b`-rough cofactor primality, anchored sub-wheel + pure-`ℕ` 2-Ray Bonferroni `screenedOpenPairs2x`]) + `Compiled ℝ/ℂ` `LegendrePrimitiveCharacterHeightRateAndWall252Bridge` (`G-06` closed unconditionally: all-`N` `251.96` `√N` & `161.97` `cbrt` single-chart walls!) | Uniform short-progression `I_p` rough-count / `quadEnergy` upper bound (`< 251.96` or `< 161.97`), uniform pure cube-root headroom `C₁ < 2M` (or `2|ω=3| < π_chart` at `√N`), or `ConicPairs` uniform supply |
| **Goldbach** | **`0`** | `GoldbachCondX1RowSpaceAndBDHFano` + `ShiftedGammaPrimeRails/` + `OptionCThreeBurners/` (`8` mods incl. **`v3.77.0` `Burner1_GoldbachCubeRootCofactorPrimalityAndShortProgMirrorBridge`**: `40,750/40,750` prime cofactors, 3-Pair Mod-12 `chiralNoSq` zero-square pure `2M_ch - C₁_ch = π_ch` across ALL even `E ≥ 28` [`305/305` exact, `100%` full-carrier on `E ≡ 4 mod 6`], disjoint `#052` pure-`P-2` bilinear partition, & sound anchored+2-Ray mirror floor certifying `+487..+1,000` Goldbach pairs on `50k..250k`!) | Uniform all-`E` `RemainingRoom T (2*M)` or uniform `∑_{p ∈ (b, √E]} ub(p) < M_ch` in `exists_goldbachPrimePair_of_shortProg_certified_floor` |
| **Twin Primes** | **`0`** | `TwinZeroTailAndTwoMergeLocks` + `TwinContinuousTiltCerts` + `OptionCThreeBurners/` (`7` mods incl. **`v3.77.0` `Burner2_TwinOpenPrimeSqCofactorPrimalityAndShortProgBridge`**, **`70/70` zero-debt**, `0` `ℝ`/`ℂ`: `35,672/35,672` prime cofactors across `163/163` open `(p₁², p₂²)` windows, mod-6 cofactor locks, `#052` zero crosstalk, disjoint bilinear semiprime partition, & sound anchored+2-Ray short-prog receiver!) | Uniform localized `sink` + `no-tail` contraction on `[pₙ², pₙ₊₁²)` or uniform `∑_{q ∈ (b, p₁]} (ub₅ q + ub₃ q) < M_open` inside `(p₁², p₂²)` |
| **Direct RH & GRH/ERH** | **`2`** *(Reset after Round +3!)* | `V357AnalyticSeamConsolidation` + `OptionCThreeBurners/` (`10` mods in `RiemannHypothesis/Research/` incl. `v3.75.0` `Burner34_Primorial43T300SelfContainedAndGRHAnalyticMomentBridge`: `43# @ [0.5018, 1]`, `L ≤ 60` engine, Abel-Stieltjes FTC tail curing Witness `#19` on `31#/43#`, exact `M = n + d` 1D invariance, all-`M` `T ≤ 2` `c = 5/2` hyperbolicity curing Witness `#21`!) | Formalize finite zero table `T₀ ≈ 396` in Lean + non-circular `|H_ratio(s)|` as `σ → 1/2⁺`; uniform analytic **1D (`M ≥ 28`)** Riemann `Ξ` top-6 ratio bounds (`-(1/8) ≤ a(M) ≤ 5/8, |db(M)| ≤ 3/10, |dc(M)| ≤ 7/4, |t(M)|√M ≤ 2`) + `ε_R ≤ 1/100` at `n ≥ (5/2)·d`; & symbolic-`H` Weil positivity |

**CLOCK STATUS:** **`2 / 0 / 0 / 2`** (ALL 4 BURNERS `≤ 2`; **Option 5 + Option 3 Infrastructure/Hardware Round NEXT in `v3.78.0`**, then Burners 2 & 4 Reset!).

### Locked Multi-Round Queue (Jesse `2026-12-17`)
1. ~~**Round +1 (`v3.76.0`) — Deep Option 4: Peg Board Sprint #34 (`#169–#172`) + Circle-Back Round 3 (`#111+, #129+, #156+, #164+`)**~~ — **SEALED `v3.76.0`!** (`+8` pure-discrete modules, `5,679`L, `63` audited thms, **`172 + 12`** Peg Board, `1,617` compiled files, `SHA256SUMS_v376.txt`!)
2. ~~**Round +2 (`v3.77.0`) — Burners 1 & 3 (Goldbach + Twin Primes) Stove-Clock Reset (`1/2/2/1` → `2/0/0/2`)**~~ — **SEALED `v3.77.0`!** (`+2` pure-discrete `0 ℝ/ℂ` `0 Classical` modules, `1,671`L, `31` audited thms, `2/2` `leanchecker`, `0` unused direct imports, NFF `0` violations, `1,619` compiled files, `70/70` TwinPrimes zero-debt, `SHA256SUMS_v377.txt`!)
3. **NEXT UP — Round +3 (`v3.78.0`) — Option 5 + Option 3 Paired:**
   - **Option 5 — Crystal Caverns `v2.3` Librarian Upgrade:** Automated `EFT-ON vs EFT-OFF` guardrail-drift check (MCP Tool `#11`) across all `101+` active guardrails & `21+` firewalled witnesses, plus refreshing `EFT_SetTheoretic_Logical_Map.md` from `v3.72` → `v3.77/v3.78`.
   - **Option 3 — Production `CrystalCaverns/Mod12PQC/` Hardware Upgrade (`5UPCL-EF` `MODE_WHT_LOSSLESS_EF = 2`):** Promote the `v3.73.0` Lean-proved lossless `#150` `5UPCL-EF` codec into production Rust/AVX2 `mod12_5upcl_core/src/lib.rs` + `fiveupcl_mod12_pqc_pipeline.py` + `5UPQ-2` Gate `G14` with full roundtrip + Rust/AVX2 throughput benchmarks.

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
