# `ExactFlickerTheorem/Tracking` — Master Directory & Cleanup Index

**Updated:** `2026-11-25`  
**Purpose:** Single entry point into `Tracking/` so you never have to dig through `62` historical files to find current verified truth or active workbenches. All historical files remain in place so zero cross-links break and `audit_eft_skeleton_and_hygiene.py --strict-mathlib` stays 100% green.

---

## Tier 1 — Live Active Truth & Workbenches (Start Here)

| File | Role | Current Baseline (`2026-11-25`) |
|---|---|---|
| [Closures.MD](Closures.MD) | Master verified closure statement & honest open-frontier ledger across all conjectures | Canonical **`152/152`** (`v1.15.2`, `100%` `< 900`L) & **`15/15` `[[lean_lib]]` green**, **`GRH28`–`GRH31` (`6` new modules, `4,612`L: R1 Backlund/Fejer–Hann Zero-Counting & Smoothed Legendre Density, R2 `#085` Cayley Quartet Li Divergence & Cyclotomic Langlands, R3 Pólya–Schur Multipliers, Hutchinson Turán-4 & Global Row-0 Engine, R4 Universal All-Conductor Page Siegel-Zero Uniqueness & `#085` Hemisphere Transfer)**, **`GRH23`–`GRH27` (`22` modules, `14,173`L: G1 Hemisphere/HB/de Bruijn–Newman/Pick–Nevanlinna, G2 Unconditional de la Vallée Poussin & Hemisphere Lens Zero-Free Strip/Siegel, G3 Universal Real Quadratic Dedekind $\zeta_{\mathbb{Q}(\sqrt{+D})}$ All-Degree GORZ + Parametric $L''' \le 0$ Turán Families, G4 Multi-Frequency Weil/Chebyshev–Abel/`lcmAnchor`/Quartet-Refutation Engine, G5 Hemisphere Zero-Density $A_{\mathrm{crit}} = 2$ & `GRH8`/`GRH14` Legendre `#128` Gate `G6` Bridge)**, **`GRH22` (ALL Complex Primitive `χ ⊕ χ̄` + ALL Imaginary Quadratic Dedekind All-Degree GORZ)**, `GRH21-A` (`7th` all-$n$ deg-2 Turán $L(s, \chi_{-8})$), `GRH21-B` (Row-0 `1 ≤ d ≤ 12` Trifecta), `GRH10`/`GRH15`/`GRH16` (`∀ n` cubic), `GRH17b`/`GRH18b`/`GRH18` (All-$n$ Quartic Trifecta), `GRH19a`/`GRH19b`/`GRH20` (All-Conductor Real GORZ), `GRH11`/`GRH13`/`GRH14`, Goldbach `223,093,290` binary / `319,093,301` ternary, **`46` new `LAW-5`-clean Goldbach modules (`G2.27`–`G2.45`)** + promoted `OffsetTimingReciprocalWave.lean` (`871`L), `SignedPvenFoldLedger.lean` (`268`L), & `#150`-deduplicated `FactorialDecimalSignature.lean` (`331`L), + `TwinPincerAndCatalanProjectionArchiveImport` (`10` `ArchiveImport.lean` modules total) |
| [Goldbach_Unconditional_Theory_Tracker.md](Goldbach_Unconditional_Theory_Tracker.md) | **Active Goldbach Unconditional Scaffolding** (`A1`–`A4`, Jesse's protected `J1`/`J2`, quarantined `J-ESC`, & full uncollapsed Formula Addendum **`Appendix A.1`–`A.13`** incl. Combined Shadow Band, `ES-Calculations-Research`, `G2.32` `ArchiveImport`, `R027+G0.5` carry-back, `G2.33` `NSC-1`–`NSC-12`, `G2.34` `H0–H4`, `G2.35b` `H5`/`H4b`/`#151b`/`H6`, `G2.36` `DiscreteAbelAndPincerCalculus`, `G2.37`–`G2.44`, & **`G2.45` Batch 11 `T1b/T2a/T3/T4` Full-Wave CRT + MUR `v5` Upper-Raster Promotion/Frame Transport + Bilateral `J_small`/Stratified `H1`/Coupled Per-Hit Variance** + **`GB-GUARD-01`–`16`, `TP-GUARD-01`, `LEG-GUARD-03`**) | Active workbench — 100% synced with **`G2.30`–`G2.45`** (`46` `LAW-5`-clean core modules + promoted `OffsetTimingReciprocalWave.lean` `871`L & `SignedPvenFoldLedger.lean` `268`L, `94/180` `Goldbach/Research/` clean) + `NSC-1`–`NSC-15` & `BS-1`–`BS-3` ([Compulsory Bitmap-Shear Credit](../research/Antigravity_Bitmap_Shear_Compulsory_Credit/REPORT_Compulsory_Bitmap_Shear_Credit.md)) |
| [Legendre_Unconditional_Theory_Tracker.md](Legendre_Unconditional_Theory_Tracker.md) | **Active Legendre Projected Closure Workbench** (`#124`–`#128`, `#143`, `GRH11`, `GRH14`, **`GRH27` (`G5` Hemisphere Zero-Density $A_{\mathrm{crit}} = 2$ & `GRH8` Odd-Power Cap `< 2S` $\to$ `#128` Gate `G6`)**, **`GRH28` (`R1` Backlund `1/γ²` Tail, Fejer/Hann Smoothed Kernel, `RH-GUARD-19a/b/c`, & Halved-Margin `oddPowerCap < S + 1/2` Bridge)**, Stage 11 spatial/shadow-moment modules, Projected Combined Shadow Band, `ArchiveImport` `R026/R027` + `G0.4/G0.5` + `F0324`/Brocard/Grimm bridges, `G2.33`–`G2.44`, & **`G2.45` MUR `v5` Upper-Raster Promotion + Batch 11 `T2a` Disjoint-Stratum Weighted Cauchy–Schwarz `H1` Floor** + **`LEG-GUARD-03`, `RH-GUARD-17/18a/18b/19a/19b/19c`**) | Active workbench — synced with `GRH14`, **`GRH27` (`HemisphereZeroDensityShellEngine.lean` `609`L + `HemisphereZeroDensityToLegendreBridge.lean` `736`L, `15/15` clean)**, **`GRH28` (`ZeroCountingAndSmoothedLegendreDensity.lean` `846`L + `ZeroCountingSmoothedToLegendreBridge.lean` `403`L, `17/17` clean)**, `R027+G0.5` through `S = 10^6`, `G2.33`–`G2.44`, & **`G2.45`** (`UpperRasterPromotionAndFrameTransport.lean` `714`L, `8/8` clean + `Batch11BilateralJSmallStrataAndCoupledVariance.lean` `585`L, `10/10` clean) |
| [Conversation_Segments_Index.md](Conversation_Segments_Index.md) | **Catalog of all `97` files (`~91 MB`) in `_a_NOTES/Conversations/`** mapped cleanly to `Appendix A.1`–`A.10` & canonical kernel | All Nov 22–23 segments reconciled; enforced on every turn via [GEMINI.md](../../GEMINI.md) & `.agents/skills/eft-framework/SKILL.md` |
| [Goldbach_Proof_Path_Scoreboard.md](Goldbach_Proof_Path_Scoreboard.md) | Goldbach theorem register (`K1`–`K5`, `G1`–`G6`, `G2.27`–`G2.45`) and rank history | Synced through **`G2.45`** (`3` modules, `1,982`L, `16` pub defs, `60` pub thms, `26/26` clean: Batch 11 `T1b`/`T2a`/`T3`/`T4` + MUR `v5` Upper-Raster Promotion/Frame Transport) |
| [GRH_Stage10_Research_Running_Log.md](GRH_Stage10_Research_Running_Log.md) | Authoritative Stage 10 RH/GRH build & probe log (`GRH1`–`GRH31`) | **`154/154` modules `< 900`L (`93,815`L), `447` pub defs, `854` pub thms, `641/641` axioms clean, `0` overrides** (incl. **`GRH28`–`GRH31`** [R1 Zero-Counting & Smoothed Legendre Density, R2 `#085` Cayley Quartet Li Divergence & Cyclotomic Langlands, R3 Pólya–Schur Multipliers & Row-0 Global Engine, R4 Universal Page Siegel-Zero Uniqueness & `#085` Hemisphere Transfer], **`GRH23`–`GRH27`** [G1–G5], **`GRH22`** Universal Complex Characters & Imaginary Dedekind GORZ, `GRH21-A/B`, All-$n$ Quartic Trifecta, & Universal Real GORZ!) |
| [GRH_AttackPlan.md](GRH_AttackPlan.md) | Stage 10 strategic roadmap | Active |
| [TwinPrimes_Closure_Plan_2026-11-21.md](TwinPrimes_Closure_Plan_2026-11-21.md) & [Three_Conjecture_Research_Priorities_2026-11-21.md](Three_Conjecture_Research_Priorities_2026-11-21.md) | Cross-conjecture priorities & Twin Primes plan | Reference |

---

## Tier 2 — Canonical Audited Kernel Registries (`audit_eft_skeleton_and_hygiene.py` Inputs)

Do **not** rename or delete these files — they are verified directly by `Build_Audits/audit_eft_skeleton_and_hygiene.py --strict-mathlib`:

- [Canonical_Namespace_Tracker.md](Canonical_Namespace_Tracker.md) / [Canonical_Namespace_Tracker.json](Canonical_Namespace_Tracker.json) (`152/152` canonical modules, `v1.15.2`, `100%` `< 900`L)
- [Crosswalk_Ledger_v1.md](Crosswalk_Ledger_v1.md) / [Crosswalk_Ledger_v1.json](Crosswalk_Ledger_v1.json)
- [Theory_Tracker_v1.md](Theory_Tracker_v1.md) / [Theory_Tracker_v1.json](Theory_Tracker_v1.json) (kernel laws `LAW 1–5`, signal-flow spine)
- [Outstanding_Hypotheses_Tracker.md](Outstanding_Hypotheses_Tracker.md) / [Outstanding_Hypotheses_Tracker.json](Outstanding_Hypotheses_Tracker.json) (`v1.9.1` snapshot + `2026-11-22` pointer)
- [ES_Zeros_Allow_And_Quarantine_Ledger.md](ES_Zeros_Allow_And_Quarantine_Ledger.md) & [FiberSpace_Module_Triage_Ledger.md](FiberSpace_Module_Triage_Ledger.md) (legacy quarantine triage)
- [Specsheets/00_Master_Specsheet_Index.md](Specsheets/00_Master_Specsheet_Index.md) (`13` specsheets covering `152/152` modules)
- [Build_Audits/audit_eft_skeleton_and_hygiene.py](Build_Audits/audit_eft_skeleton_and_hygiene.py) & `Build_Audits/Stage*_Build_And_Axioms.md` (`123` audit scripts, logs, CSVs, and receipts)

---

## Tier 3 — Historical Research Logs, Spec Sheets & Dated Reviews (Frozen Reference Only)

These `43` files are kept intact on disk for historical auditability and link integrity from `Goldbach_Proof_Path_Scoreboard.md`, but **new work goes into Tier 1 only** (never spawn new sprawling dated review files):

- **Goldbach Research History (`28` files):** `Goldbach_Spec_sheet_v01.md` / `v02.md` / `v03.md`, `Goldbach_Research_Change_Log.md`, `Goldbach_Python_Research_Log.md`, `Goldbach_MUR_*.md` (`4` files), `Goldbach_*_2026-11-20/21/22.md` (`18` dated review logs), `Goldbach_GSR_Species_Census_2026-11-21.csv`.
- **Legendre Dated Reviews (`4` files):** `Legendre_FTDM_Spatial_Margins_2026-11-22.md`, `Legendre_Goldbach_Ordered_Void_Transfer_2026-11-22.md`, `Legendre_Shallow_Void_Review_2026-11-21.md`, `Legendre_Shell_Factor_Geometry_2026-11-21.md`.
- **Legacy Kernel Transition Ledgers & Inventories (`11` files):** `v1_to_v1_5_Change_Ledger.md`, `v1_5_Stage03_04_Review_Change_Ledger.md`, `Kernel_Status_Update_2026-11-20.md`, `Astra_Deferred_Goldbach_Patch_v1_13_1.md`, `GRH_ComplexReciprocalRules_Handoff_Note.md`, `ES_Zeros_ESRH_*` (`2`), `FiberSpace_ESRH_*` (`2`).

---

## Lean-and-Mean Source Health Snapshot (`2026-11-25`)

| Layer | Files | Lines | Executable `sorry`/`admit`/`axiom` | `LAW-5` Clean (`<900`L, `0` forbidden, `0` overrides) |
|---|---:|---:|---:|---:|
| **Canonical Kernel (`#001`–`#152`, `v1.15.2`)** | `152` | `~57.2k` | **`0`** | **`152/152` (`100%`)** *(`#123` split into `#123` `565`L + `#152` `652`L; `0` warnings!)* |
| **`RiemannHypothesis/Research/` (`GRH1`–`GRH31`)** | `154` | `93,815` | **`0`** | **`154/154` (`100%` exec; `641/641` axioms clean)** |
| **`Goldbach/Research/` — New Lean-and-Mean Core (`G2.27`–`G2.45`, incl. `4` `Support/`)** | `46` | `28,403` | **`0`** | **`46/46` (`100%`)** |
| **`Goldbach/Research/` — All Opt-In Files (incl. promoted `OffsetTimingReciprocalWave` & `SignedPvenFoldLedger`)** | `180` | `58,473` | **`0`** | `94/180` *(`86` legacy files kept at stable paths for transitive imports & `5UP_v12`–`v39` cross-links, quarantined from new proof core)* |
| **`TwinPrimes/Research/` (incl. `TwinPincerAndCatalanProjectionArchiveImport`)** | `18` | `13,557` | **`0`** | `11/18` *(new `ArchiveImport` `100%` `LAW-5`-clean)* |
