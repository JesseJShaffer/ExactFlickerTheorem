# ExactFlickerTheorem — Live 4-Burner Stove Tracker & Anti-Drift Dashboard

**Updated:** `2026-12-13` · **Kernel Baseline:** **`v3.37.0`** (`172` canonical + `925` research [`782` zero-debt, `143` baselined] = **`1,097` Lean files**, `5,303` `AxiomAudit.lean` checks, `0` `sorry`/`axiom`/`omega`/`decide`/`lia`/overrides; `+3` `P5-RH-MABS-FIBER-SAWTOOTH` modules in `RiemannHypothesis/Research/DirectRHMabsFiberSawtooth/`, `passed=True` under `--strict-mathlib --audit-research`) · **Latest Research Lab Audited:** **`v3.36B` Legendre Overlapping Survey 2 of 3 (`W = 30..9,699,690`, discovered `y_cube_all ~ U^{2/9} ≤ 3√W` forcing `100%` strict-cube `Ω(u) = 2` at `R_max = 0.3230` + `GEM-07(c)` `Bonf2` `max 0.355×` + single-quotient `hW < pa` collapse)** (`PASS | py=2 | receipts=1 | violations=0 | 0 JSON floats | FINAL_TWO_RUN_BYTE_IDENTICAL_OK`)  
**Canonical Instructions:** [`CurrentInstructions-FromJesse.txt`](../CurrentInstructions-FromJesse.txt) · **Master Index:** [`00_Tracking_Index.md`](00_Tracking_Index.md) · **Always-On Rule:** `GEMINI.md §1.6 (EFT-USE-GATE)`

> **Plain-English Purpose:** One short page Jesse can read in 15 seconds to verify that (1) we are actually running **ExactFlickerTheorem** rather than rough-count peer scoreboards, (2) all **4 conjectures** stay on the stove ("backburner = still cooking every ≤ 2 cycles"), and (3) no rotating codenames hide drift.

---

## 1. Live 4-Burner Stove Clock (`Max Allowed Idle = 2 Runs` — `Direct RH` & `ERH/GRH` Tracked Explicitly)

| Conjecture | Burner Status | Runs Since Last Real **Native EFT** Step | Active Native EFT Engine (`CurrentInstructions-FromJesse.txt`) | `v3.37.0` Compiled Lean Baseline + `v3.36B` Verified Advances ([`Proof_Path_Specsheets/00–05`](Proof_Path_Specsheets/00_Proof_Path_Index.md)) |
|---|---|---:|---|---|
| **Direct RH** *(Sub-Burner 4b)* | **JUST COOKED (`v3.37.0` `M_abs` + `GEM-04` SAWTOOTH)** | **`0`** *(`v3.37.0` Lean: `DirectRHMabsFiberSawtooth`)* | `DirectRHMabsFiberSawtooth` (`sawQ_quotient_lift`, `flicker_sawtooth_window_telescope`, `sqFree_fiber_peel_two_three`, `quartic_horizon_necessary`, `pronic_quartic_horizon`, `three_tier_nonvanishing_hierarchy`, `absorb_packet_mabs`, `disk_ratio_mabs_receiver`, `phase148_sawtooth_window`) + `DirectRHJointHead` | **Compiled `v3.37.0` (`334`L, `28` thms, `10/10` axioms, `4/4` Crystal decls; Modules 1–2 strictly `0` `ℝ`/`ℂ`):** Proved `#016/#023/#163` `GEM-04` sawtooth telescope, `#148` `m = 1, 2, 3` fiber peel (`m = 4` zero, `m ≥ 5` tail `≤ Q/25`), pure-`[propext]` `m^4 ≤ c`, `absorb_packet_mabs`, `#085` `disk_ratio_mabs_receiver` (`32/32` `M_abs > 0` down to `σ = 0.505`), & `phase148_sawtooth_window`. **Seam (`RH-SEAM-Z2Z1`):** Uniform `packetTailNorm < ‖1 + jointHead‖` across `Re s > 1/2` |
| **Legendre & Tail 9** | **JUST COOKED (`v3.36B` SURVEY 2 → `v3.36C` LEAN READY)** | **`0`** *(`v3.36B` Survey 2: `P4-LEG-SHIELD-SURVEY-2`)* | `LegendreM7` (`wideSpill_trim`, `wideLeaks_pure_two_factor_of_cube_cutoff`, `shield_fallback_shell_prime`, `shield_pass_iff`) + `GEM-07(c)` `LeastBankShadowPairing` (`bonfPoly 2/4`) + `#013/#088` transposed single-quotient `(a, p) → b` | **Compiled `v3.33.0` + `v3.36B` Survey 2 (`PASS`, `W = 30..9,699,690`, `356M` strict-cube reads `0` `Ω ≥ 3`):** Discovered admissible **`y_cube_all = ⌈(U/(z+1))^{1/3}⌉ ~ U^{2/9} ≤ 3√W`** forcing **`100%` strict-cube `Ω(u) = 2`** at **`R_max = 0.3230`** (`67.7%` cushion, `0` fails `W ≥ 210`, even `h = 1` passes `100%`!), single-quotient `hW < pa` collapse, & `GEM-07(c)` `Bonf2` **`max 0.355×`** (`LEG-GUARD-SURVEY2-01..05`). **Next (`P4-LEG-V336C-CUBE-LPF-GEODE` → Astra):** Formalize 4 pure-`ℕ`/`ℤ` structural lemmas |
| **Goldbach** | **SIMMERING (`1` RUN AGO)** | **`1`** *(`v3.36.0` Lean: `AlphaZeroBounds`)* | `AlphaZeroBounds` (`extremisDivisorHits_card_le_two`, `extremis_alpha0_denom_lower`, `ext03_f28_pade_linear_sup_bound`, `ext03_late_linear_bound`, `goldbach_alpha0_of_one_sided_caps`, `binary_alpha0_after_prefix`) + `GoldbachAlphaZeroCS` + `Covariant163` + `PronicRungBracket` | **Compiled `v3.36.0` (`299`L, `10/10` axioms, `4/4` Crystal decls, `0` `ℝ`/`ℂ`):** Proved **`D ≤ 2` unconditionally `∀ E : ℕ`**, pure-`ℚ` `EXT-03` Padé **`rF28Pade α ≤ 2430/2057`** (wired to `#150` `radixAnchor 2`), and hooked `goldbach_through_223093290` (`60/60` pass past `223M` at `≤ 0.368866` even under conservative `D = 2`, `72/72` universal `≤ 0.531587`). **Seam (`GB-SEAM-KAPPA`):** Uniform one-sided `(O1)` & `(O2)` caps past `223,093,290` |
| **GRH / ERH** *(Sub-Burner 4a)* | **AT MAX IDLE = `2` (ROTATE IN SOON)** | **`2`** *(`v3.35.0` Lean: `GRH19bJacobi`)* | `GRH19bJacobi` (`hermite_jacobi_charpoly`, `laguerre_jacobi_charpoly`, `weyl_sorted`, **`jacobi_matching_unconditional`**, **`v334_grh19b_unconditional_all_degree_closure`**, **`factPolynomial_hyperbolic`**) + `GRH19bTschirnhausD5ZeroGap` + `DirectRHVPole30030AndWeilFactor` | **Compiled `v3.35.0` (`10/10` axioms, `4/4` Crystal decls):** Unconditionally discharged `JacobiMatching` for **every `d ≥ 2`, both modes, and every `n ∈ ℕ`**, closing all-degree sign preservation (`n ≥ d³` centered / `4d³` unshifted) with **zero spectral hypothesis** + `factPolynomial_hyperbolic` for ALL `d, n`! **Seam (`P5-GRH-BOXES-WEIL`):** Analytic `jensenPoly` vs `factRead` moment transfer, `d = 6..10` boxes, symbolic-`H` `V_pole` |
| **Twin Primes** | **OVERDUE (`3 > 2` — FRONT BURNER NEXT!)** | **`3`** *(`v3.34.0` Lean: `InductiveFq` — **MUST FIRE NEXT**)* | `InductiveFq` (`finiteF_closed_form`, `finiteF_quantitative_floor`, `beta_eff_three_zone_split`, `pass_of_inductive_transfer`, `twin_of_inductive_transfer`) + `WakeBitmap` (`#118` + `Φ_β`) + `GEM-07(a)` `GrowingSquarefreeRuns` | **Compiled `v3.34.0` (`49/49` zero-debt, `0` inherited `Classical`, `10/10` axioms, `4/4` Crystal decls):** Proved pure-`ℚ` floor `F_q(r) ≤ -(c_q/q²)·r(1-r^{q-1})/(1-r^q)` (`c_q = 4` for `q ≥ 17`), 3-zone `(S, M, R)` split, & `p ≥ 17` 1-step `D_n → D_{n+1}` transfer (`1,508/1,508` positive Bernstein interval coeffs through `p = 37`). **Next Strike (`P4-TP-SEAM-C-ZONE-S-SURVEY` → Tachikoma):** Attack `OneStep` physical lift (`D_n → D_{n+1}`) & Zone-S Mod-5/7/11 island decay through `p = 41`! |

*Modular Specsheet Suite Synced (`Tracking/Proof_Path_Specsheets/00–05`): All `5` `v3.30-research` tracks (`P0–P2` Lean promotion queue) & `8` new guardrails synced (`0` `.lean` edits in `v3.30-research`).*

---

## 2. Retired Drift Record (`Runs 42 → 50`) — Never Repeat

- **What happened:** Pillars `30–34` (`#160–#168`) and `Run 39B` genuinely hardened ExactFlicker (`Wave 0 = Prefix`, `#024` `x²`-absorber, `R_{pd} = R_d + d(Q_d % p)`, `V_{p,k,r}` P-ven valuation shells, Newton's Shadow Clock, Mirrored FAPA Gram). Starting in `Run 42`, the Legendre track locked onto a narrow centered-pronic rough-count fixture (`R = 278` `HeadRough` integers) with outer bound `|HeadRough| - ∑ cap(q)`. `Run 43` (`R43-BLOCK-W1-01`) caught dead-code Flicker theater, patched AST call liveness, but kept the rough-count outer inequality; `Runs 48A–50` + `Borma R6–R7.9` then piled onto `10M`/`20M` rough-count macroblocks while Goldbach and Twin Primes stopped cooking.
- **Permanent Ban (`R50-DRIFT-RETIRE-HEADROUGH`):** Rough composite-capacity scoreboards (`|HeadRough| - ∑ cap(q)` on `R = 278`, `10M`, `20M`) are retired as primary research goals.
- **Terminology Lock (No Misleading "Quarantined"):**
  - **`Compiled (ℝ/ℂ folder)`** = active, compiled, axiom-audited Lean files in `RiemannHypothesis/Research/` (`429` files) and `Goldbach/AnalyticLegacy/` (`10` files), separated only to keep `ℝ`/`ℂ` out of the pure-`ℕ`/`ℤ`/`ℚ` spine.
  - **`Hard-Blocked (bug)`** = permanently excluded broken legacy detours (`Archive/Legacy_Kernel_Triage_And_Snapshots/ES_Zeros_Allow_And_Quarantine_Ledger.md` Tier 3 + `Skill G8`).
  - **`Deferred`** = explicitly postponed Lean promotion (`45-M2b` promoted in `v3.28.0`; Round-2 Discharges `B1, B2, B3` all promoted in `v3.29.0`; zero deferred items remain).
  - **`Off-Stove`** = neglected research tracks that must return to active rotation (all 4 currently **ON STOVE, clock = `0`** after `v3.29.0`).

---

## 3. Mandatory 8-Line Pre-Launch Accountability Card

Print and verify this card at the top of **every** Tachikoma, Saito, or Borma research prompt before Jesse approves launch:

```text
=== EFT PRE-LAUNCH ACCOUNTABILITY CARD ===
1. Conjecture(s) & Burners:  Front = [Goldbach|Legendre|Twin Primes|GRH] | Simmering = [...]
2. Stove Clock Before Run:   Goldbach=[0]  Legendre=[0]  Twin Primes=[0]  GRH=[0]  (Max allowed = 2)
3. Exact Native EFT Engine:  [Exact module #s & mechanisms from CurrentInstructions-FromJesse.txt]
4. Outer Proof Mechanism:    [Plain English — MUST NOT be "|HeadRough| - sum cap(q)"]
5. Flicker-OFF Kill-Switch:  [Exact control where turning EFT OFF causes the bound to collapse]
6. Disjoint Pvens (q > 2):   [Confirmed: NO bare odd-number counting; full (t_wave, r_slot, u_cof, rem)]
7. Peer Role Check:          [Confirmed: NOT chasing a peer's rough-count scoreboard]
8. New Nicknames Added:      NONE (0)
```
