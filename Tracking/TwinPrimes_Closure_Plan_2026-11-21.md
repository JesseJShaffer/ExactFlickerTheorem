# Twin Primes — Master Closure Plan, Research Inventory & Gap-Filling Dossier (`2026-11-21`)

> [!NOTE]
> **STATUS: ACTIVE RESEARCH (`2026-11-21`) — Stage 09 Canonical Frozen + Opt-In `TwinPrimesResearch` Live**
> - **Canonical Stage 09 (`TwinPrimes/` `#115`–`#118`):** Frozen and clean (`defaultTargets` pinned strictly to the 4 canonical modules).
> - **Opt-In Research Tree (`TwinPrimes/Research/`, `[[lean_lib]] TwinPrimesResearch`):** All Phase 0 bridges (`P0-1`–`P0-4`) discharged unconditionally, plus Gates 1–4 built out across `R1`–`R12` (`15` modular files, all `< 1,200` lines, `78` public `def`/structures, `102` proved public theorems, `0` `ℝ`/`ℂ`, `0` `omega`/`sorry`/`decide`, `102/102` axioms `⊆ {propext, Classical.choice, Quot.sound}`), backed by `20` Python empirical probes.
> - **Live Master Ledger:** See [TwinPrimes_Research_Running_Log.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/Research/TwinPrimes_Research_Running_Log.md) for current module-by-module receipts, Gate 3A/3B & Gate 4 results, and open analytic walls.

- **Target Stage:** `ExactFlickerTheorem/TwinPrimes/` (Stage 9, `#115`–`#118`; standalone pure discrete `ℕ / ℤ / ℚ` extension under `LAW-4` / `LAW-5`, `0` `ℝ`/`ℂ`, `0` `omega`, `0` `decide`/`native_decide`, `0` `sorry`/`admit`/custom `axiom`)
- **Audited Sources:**
  - Live Stage 9 Kernel: [TwinWaveFunctions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinWaveFunctions.lean) (`#115`), [TwinReciprocalSegmentReduction.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinReciprocalSegmentReduction.lean) (`#116`), [TwinMod24ParityExclusion.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinMod24ParityExclusion.lean) (`#117`), [TwinSegmentRelayAndBisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinSegmentRelayAndBisection.lean) (`#118`), and [Stage09_TwinPrimes_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage09_TwinPrimes_Specsheet.md)
  - Research Crossovers (Read-Only, Active Codex Area): [TwinGoldbachTransfer.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/TwinGoldbachTransfer.lean), [MURPlacements.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MURPlacements.lean), [mur_twin_bridge_and_e8_report.md](file:///home/nothideokuze/NewMagik/Python/research_mur_twin_bridge_and_e8_catalan/mur_twin_bridge_and_e8_report.md)
  - `_a_NOTES/` (`1,321` files): [TP-CC.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TP-CC.pdf), [Bypassing the Barrier-PrimeBoundingWork.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/Bypassing%20the%20Barrier-PrimeBoundingWork.pdf), [5UP_TwinFlicker_T1_to_T5_Cofactor_Lean_Kernel_Checkpoint_2026-10-06.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/02_Lean_Proof_Development/5UP_TwinFlicker_T1_to_T5_Cofactor_Lean_Kernel_Checkpoint_2026-10-06.md), [5UP_Twin_Prime_Proof_Strategy_v2_Lean_Path_2026-10-12.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/02_Lean_Proof_Development/5UP_Twin_Prime_Proof_Strategy_v2_Lean_Path_2026-10-12.md), [5UP_TwinPrimesv2_R8_Formal_Handoff_2026-10-13.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/02_Lean_Proof_Development/5UP_TwinPrimesv2_R8_Formal_Handoff_2026-10-13.md)
  - `PartialResearchData/` & `Research/GBTesting/SampleResearchData/` (`6,172` files; identical `119`-file Twin/Jacobsthal/`K09` corpus): [5UP_TwinFlicker_CofactorSpace_Infinite_Certainty_Checkpoint_2026-10-13.md](file:///home/nothideokuze/NewMagik/PartialResearchData/ForReview/01_Current_Priority_Research/5UP_TwinFlicker_CofactorSpace_Infinite_Certainty_Checkpoint_2026-10-13.md), [5UP_TwinPrimesv2_R0_R7_Research_Results_AllH_Obligation_2026-10-13.md](file:///home/nothideokuze/NewMagik/PartialResearchData/ForReview/01_Current_Priority_Research/5UP_TwinPrimesv2_R0_R7_Research_Results_AllH_Obligation_2026-10-13.md), [5UP_Twin_Prime_Infinity_Scope_Original_Strategy_Through_R8_v2_2026-10-13.md](file:///home/nothideokuze/NewMagik/PartialResearchData/ForReview/01_Current_Priority_Research/5UP_Twin_Prime_Infinity_Scope_Original_Strategy_Through_R8_v2_2026-10-13.md), [5UP_Twin_Prime_Strategy_v2_PartA_R0_Mod4_Alignment_Addendum_2026-10-12.md](file:///home/nothideokuze/NewMagik/PartialResearchData/ForReview/04_Project_Plans_Coordination/5UP_Twin_Prime_Strategy_v2_PartA_R0_Mod4_Alignment_Addendum_2026-10-12.md), [5UP_Goldbach_CounterCase_K09-008_Twin_Prime_Interface_Physical_Sieve_and_CRT_Ledgers_2026-10-19.md](file:///home/nothideokuze/NewMagik/PartialResearchData/PlainLanguage-In%20progress/5UP_Goldbach_CounterCase_K09-008_Twin_Prime_Interface_Physical_Sieve_and_CRT_Ledgers_2026-10-19.md)
  - Legacy Sibling Lean/Python Goldmines (`NewMagik/ES_Zeros/` & `NewMagik/FiberSpace/`): [Step55_FlickerDecayPositiveSignatureAndTwinRadiusOneBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step55_FlickerDecayPositiveSignatureAndTwinRadiusOneBridge_v1.lean), [Step93_DeterministicDiscrepancyT5CofactorAndZeroFiberOmega_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step93_DeterministicDiscrepancyT5CofactorAndZeroFiberOmega_v1.lean), [Step122_QRMidpointCarryReciprocityAndEulerJacobsthalBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step122_QRMidpointCarryReciprocityAndEulerJacobsthalBridge_v1.lean), [Step151_ThreevenEvenW6TwinPrimeBilateralCofactorWeld_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step151_ThreevenEvenW6TwinPrimeBilateralCofactorWeld_v1.lean), [caterpillar_twin_flicker_bisection_auditor.py](file:///home/nothideokuze/NewMagik/ES_Zeros/Python/caterpillar_twin_flicker_bisection_auditor.py), [research_crt_decollimation_qmax_tradeoff.py](file:///home/nothideokuze/NewMagik/ES_Zeros/Python/research_crt_decollimation_qmax_tradeoff.py)

---

## 1. Verified Baseline: What Is Already Proved vs. What Is Open

### 1.1 Already Formally Proved Unconditionally in Live Stage 9 (`#115`–`#118`, `33` Public Theorems)

| Layer | Live Module | Formally Proved Unconditional Content (`C0`/`C1`) |
|:---|:---|:---|
| **Wheel, Paired Capacity & `T2`** | [`#115` TwinWaveFunctions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinWaveFunctions.lean) (`8` thms) | `6k ± 1` coprimality to `2, 3`; single wave `q ≥ 5` never hits both rails; `STRUCT-∞` (`∃ x > H, StructuralAt W x`); exact paired primorial capacity `|A_W^(2)| = ∏_{3 ≤ p ≤ P}(p - 2)`; CRT separation witness `(119, 121)`; `q - 2` open external phases; exact signed `T2` recurrence `Δ_new = (q - 2)Δ_old + Q_old(2S - qR_q)`; pure-`ℚ` `K09-008` density positivity; `FTDM` carrier equivalence `.P_A × .P_A ↔ TwinAt`. |
| **Reciprocal Segment & `T4`/`T5` Cofactor Space** | [`#116` TwinReciprocalSegmentReduction.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinReciprocalSegmentReduction.lean) (`9` thms) | Unconditional `reciprocal_segment_reduction_proved` (every non-twin in `(p_curr^2, p_next^2)` has active prime wave `5 ≤ q ≤ p_curr`); First-Order Wave-Sum Catch-22 (`p_next^2 - p_curr^2 = (p_curr + p_next) + 2 ∑_{Ioo} m ≥ 4(p_curr + p_next)` when `g_n ≥ 4`); Cube-root semiprime rail (`X < q^3 ⇒ y = q·p` with `p ≥ q` prime); unique mod-3 `+2` orientation; opposite-endpoint prime/rough-semiprime dichotomy; single forbidden nonzero cofactor residue `p ≡ ±2 q⁻¹ (mod ℓ)` (`(ℓ - 2)/(ℓ - 1)`); exact `T5` local `J_ℓ = C_- - (ℓ - 1)M_ℓ` & cumulative `E_new = (ℓ - 2)E_old + B_old J_ℓ`; concrete `Finset` `cofactorMask_finset_partition_and_local_J`; factorial next-prime proper first-owner. |
| **Mod-24 Polarity & Square Extinction** | [`#117` TwinMod24ParityExclusion.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinMod24ParityExclusion.lean) (`6` thms) | Lower-rail `6k - 1` permanent immunity to Chain-2 PseudoSquares (`SQ_A, SQ_B, SQ_SQ`); upper-rail square forces `4 ∣ k` (`24 ∣ 6k`); zero `SQ_A` in strict first wave segment `(p_curr^2, p_next^2)`; stage-`s` bisected zero-PseudoSquare extinction when `p_next ≤ q_next(s)^2`; bilateral power-free lane immunity; mod-4/mod-12 center transport (`W ≡ 2 mod 4` odd-`Γ` swap vs. even-`Γ` `Q_{j,0} = Q_{j,2}` balance). |
| **Conservation, Return Transfer & Conditional `TP-∞` Gates** | [`#118` TwinSegmentRelayAndBisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinSegmentRelayAndBisection.lean) (`10` thms) | `Candidates = Survivors ⊔ Failed`; `RETURN-TRANSFER` (`S_{j+L_Q} + H_{j+L_Q} = S_j + H_j`); `arbitrary_twin_candidate_multiplicity_balance` (`|S| + Q_S = |Z_S| + I_S`); `BilateralTwinBisectionLedger` (`Twins + T_minus_QS + T_plus_QS = |A_s| + J_both` & Origin-Collimation split `rawActiveStrikes = wastedOnWheel_s + T_minus_QS + T_plus_QS + higherOmegaOverlap`); `FiveWindowMatchedFilterWitness`; **`HYP-TP-01`** (`allH_twin_of_independent_unique_loss_bound`); **`HYP-TP-02`** (`unbounded_twin_primes_from_bisected_collimation`). |

### 1.2 Hard Falsified Traps (`R3`–`R7`, `T4R`, `NOGO-01`) — Routes We MUST NOT Repeat

1. **CRT Full-Period Positivity ≠ Finite-Window Twin Positivity (`U3` / `R7`):** `(119, 121)` survives `W = 30`; `R7` audited `140` finite windows finding `57` configurations (`18` distinct intervals, e.g. `[501, 510]`) with `Q > 0` and `0` twins. Window width/support must grow with `H`.
2. **Naive Per-Stage Uniform Cofactor Ceiling Fails (`R3`):** `M_ℓ ≤ ⌈C_- / (ℓ - 1)⌉` failed `39` times in `2,442` shared-rail stages (`q = 1279, ℓ = 41, C_- = 154, M_ℓ = 5 > 4, J_ℓ = -46`).
3. **Fixed Constant `|Z_q|` Fails (`T4R`):** `|Z_q| ≤ 12` fails at `1B` (`12.612`) and `10B` (`17.870`).
4. **Raw Incidence Union Bounds Collapse (`R4` / `R6`):** At `[999999960, 1000001039]`, `Q = 108`, unique losses `U = 105`, twins `S = 3`, raw incidences = `333` (`228` repeats), so naive `max(0, 108 - 333) = 0`.
5. **Raw Mask Return Does Not Preserve Twins (`R5`):** Period `L_Q = 1001` preserved `26` raw-unstruck slots while twins dropped `20 → 4` (`7,359 / 34,362` turnovers).
6. **Classical Parity Barrier (`NOGO-01` / `GUARD-43`):** Symmetric 1D parity-blind sieves cannot separate `(P_1, P_1)` from `(P_1, P_3)` or `(P_2, P_2)`.

---

## 2. Phase 0 — Immediately Formalizable Kernel Bridges (Zero Open Conjectures)

- **`P0-1` (`L4` First-Owner Disjoint Partition + Prime-Self Rescue):** Canonical `twinLeastProperOwner` partitioning `twinFailed = ⨆_{q ≤ √(hi+2)} firstOwnerFiber q` with explicit exclusion of `q = x` and `q = x + 2`.
- **`P0-2` (`L5`/`L6` Cube-Root Cofactor Bijection & `Step93` Phase-Energy):** `Finset.card_bij` linking `firstOwnerFiber q` (`hi + 2 < q^3`) to clipped prime-cofactor rails `C_q`, multi-prime cumulative `T5` fold, and pure `0`-`omega` port of `Step93`'s `∑ J_r = 0` and `∑ J_r^2 = m^2 ∑ M_r^2 - m C_m^2`.
- **`P0-3` (`Step257a/b` Modified 5iBER Quotient-Wave-Shear CRT + Triple Single-Hit Injectivity + Concrete `BilateralTwinBisectionLedger`):** Direct `6k ± 1` instantiation on `(p_curr^2, p_next^2)` with exact `Finset.card` ledger fields (`supply_As`, `wastedOnWheel_s`, `T_minus_QS`, `T_plus_QS`, `J_both`, `higherOmegaOverlap`).
- **`P0-4` (`Step151` Threeven-Even `W_6` Bilateral Weld & `Step122` Jacobsthal `(Q, R)` Bridge):** Clean `0`-`omega` port of `(3K - r, 3K + r) ↔ (6k - 1, 6k + 1)` chirality bijection and `(Q, R)` survivor primality.

---

## 3. Four Projected Mathematical Paths to Closure (`Path A` – `Path D`)

| Path | Live Lean Target | Core Mechanism | Irreducible Open Bottleneck / Parity Wall |
|:---|:---|:---|:---|
| **Path A (`T5` Cofactor Discrepancy)** | `HYP-TP-01` (`#118`) | Dyadic-averaged `∑_{q ∈ [Q, 2Q]} J_ℓ(q)` cancellation via `Step93` zero-mean phase balance on growing windows `[X, 2X]`. | Controlling `∑_{q ≤ √X} |firstOwnerFiber q| < Q(X)` requires distribution level / bilinear asymmetry beyond `θ = 1/2` (Selberg parity wall). |
| **Path B (`Origin-Collimation` CRT)** | `HYP-TP-02` (`#118`) | On `(p_n^2, p_{n+1}^2)` (`g_n ≥ 4`), zero new waves activate, `~74%` of strikes waste on `P_8#`, and single-hit primes satisfy `ln(p_{n+1}^2) ≪ ln(P_CRT)`. | Unconstrained two-residue Jacobsthal `j_2(P_n#) ≫ p_n log p_n`; must prove an **origin-pinned (`0 mod q`)** twin-gap upper bound `< 4(p_n + p_{n+1}) = o(√X)`. |
| **Path C (`J_both` Bilateral Overlap)** | `HYP-TP-02` (`#118`) / `HYP-TP-04` (`MURPlacements`) | Exact M6.4 law `Twins = |A_s| - (T^- + T^+) + J_both` + `As·Twins - (As - T^-)(As - T^+) = As·J_both - T^-·T^+` + `TwinGoldbachTransfer` / `Step151` weld. | Non-trivial bilinear lower bound on `(C, C)` collisions `J_both` overcoming `T^- + T^+ > |A_s|` at scale `≥ 10^9`. |
| **Path D (Quarantined Analytic Synergy)** | `#123` `SiegelZeroParityInterface` (Quarantined) | Heath-Brown (1983) Siegel-zero dichotomy (infinitely many Landau–Siegel zeros ⇒ `TP-∞`) + Maynard–Tao / Polymath8b bounded gaps (`≤ 246` unconditional, `≤ 6` under `GEH`). | Strictly quarantined from discrete Stage 9; `gap = 2` still blocked by parity even under `GEH`. |

---

## 4. Empirical Data Caveat (Verified on Disk)

- [twin_prime_squares_analysis.txt](file:///home/nothideokuze/NewMagik/PartialResearchData/Misc-Python-Library/twin_prime_squares_analysis.txt) reported a `k-gap = 10,000,080` at `P1 = 70,000,451` (`9,999,973` to `70,000,451`) in `twin_prime_squares_10B_part1..62.csv`.
- [desert_gap_report.txt](file:///home/nothideokuze/NewMagik/PartialResearchData/Misc-Python-Library/desert_gap_report.txt) **already proved** `262,486` twin pairs exist inside `[9,999,973, 70,000,451]` — confirming a missing chunk in the archived CSVs rather than a true desert.
- All Step 2 probes in [probe_twin_closure_paths.py](file:///home/nothideokuze/NewMagik/Python/twin_primes_research/probe_twin_closure_paths.py) therefore compute fresh verified segments directly via pure-integer sieving.

---

## 5. Resume Checklist — Open Questions Pending From Jesse

1. **Missing Archives:** Location of the ten `R0`–`R7` ZIP snapshots (`R8_THEOREM_LEDGER.json`, `lean/R8_FormalBridge.lean`) and `FiberSpaceCombined` `C2b`/`C3b` sources (or confirm green-light to rebuild `L4`–`L6` cleanly in Stage 9).
2. **`OpenAI_Math_v1` `Jacobsthal` Lean Reference:** Whether a local copy of `Jacobsthal/Primes/HighPrimeRemoval.lean` is available to inspect for Path B.
3. **`10B` CSV Contiguity:** Confirm whether to ignore archived CSV contiguity and run fresh segmented sieves in `probe_twin_closure_paths.py`.
4. **Newer Parity-Breaking Ideas:** Any post-Oct-19 mechanism (e.g., `k`-root reciprocal peel tower / `korial` shells on `(6k - 1)(6k + 1) = 36k^2 - 1`, dynamic bisection `s(p_n)`, or `J_both` collision bounds).
5. **Preferred Resume Order:** Phase 0 Lean first, Step 2 Python probes first, or both in parallel.
