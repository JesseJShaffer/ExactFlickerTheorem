# `ExactFlickerTheorem/Tracking` — Master Directory & Cleanup Index

**Updated:** `2026-11-22`  
**Purpose:** Single entry point into `Tracking/` so you never have to dig through `61` historical files to find current verified truth or active workbenches. All historical files remain in place so zero cross-links break and `audit_eft_skeleton_and_hygiene.py --strict-mathlib` stays 100% green.

---

## Tier 1 — Live Active Truth & Workbenches (Start Here)

| File | Role | Current Baseline (`2026-11-22`) |
|---|---|---|
| [Closures.MD](Closures.MD) | Master verified closure statement & honest open-frontier ledger across all conjectures | Canonical `149/149`, `GRH10` (`∀ n` cubic Jensen for $\chi_{-4}$), `GRH11`, Goldbach `223,093,290` binary / `319,093,301` ternary, `6` new `LAW-5`-clean Goldbach modules |
| [Goldbach_Unconditional_Theory_Tracker.md](Goldbach_Unconditional_Theory_Tracker.md) | **Active Goldbach Unconditional Scaffolding** (`A1`–`A3`, Jesse's protected `J1`/`J2+`, & quarantined `ℕ ↪ ℤ` Escape Hatch `J-ESC`, Difference-of-Squares Rule, Lean-and-Mean Module Budget, & `140`-file source audit) | Active workbench — ready for Jesse's paper routes (`JR-00`/`JR-01`/`JR-ESC-01`) |
| [Goldbach_Proof_Path_Scoreboard.md](Goldbach_Proof_Path_Scoreboard.md) | Goldbach theorem register (`K1`–`K5`, `G1`–`G6`, `G2.27`–`G2.29`) and rank history | Synced through `G2.29` (`Mod12ZeroOverlapChildMUR.lean`) |
| [GRH_Stage10_Research_Running_Log.md](GRH_Stage10_Research_Running_Log.md) | Authoritative Stage 10 RH/GRH build & probe log (`GRH1`–`GRH11`) | `48/48` modules `< 900`L (`30,888`L), `220/220` axioms clean, `0` overrides |
| [GRH_AttackPlan.md](GRH_AttackPlan.md) | Stage 10 strategic roadmap | Active |
| [TwinPrimes_Closure_Plan_2026-11-21.md](TwinPrimes_Closure_Plan_2026-11-21.md) & [Three_Conjecture_Research_Priorities_2026-11-21.md](Three_Conjecture_Research_Priorities_2026-11-21.md) | Cross-conjecture priorities & Twin Primes plan | Reference |

---

## Tier 2 — Canonical Audited Kernel Registries (`audit_eft_skeleton_and_hygiene.py` Inputs)

Do **not** rename or delete these files — they are verified directly by `Build_Audits/audit_eft_skeleton_and_hygiene.py --strict-mathlib`:

- [Canonical_Namespace_Tracker.md](Canonical_Namespace_Tracker.md) / [Canonical_Namespace_Tracker.json](Canonical_Namespace_Tracker.json) (`149/149` canonical modules)
- [Crosswalk_Ledger_v1.md](Crosswalk_Ledger_v1.md) / [Crosswalk_Ledger_v1.json](Crosswalk_Ledger_v1.json)
- [Theory_Tracker_v1.md](Theory_Tracker_v1.md) / [Theory_Tracker_v1.json](Theory_Tracker_v1.json) (kernel laws `LAW 1–5`, signal-flow spine)
- [Outstanding_Hypotheses_Tracker.md](Outstanding_Hypotheses_Tracker.md) / [Outstanding_Hypotheses_Tracker.json](Outstanding_Hypotheses_Tracker.json) (`v1.9.1` snapshot + `2026-11-22` pointer)
- [ES_Zeros_Allow_And_Quarantine_Ledger.md](ES_Zeros_Allow_And_Quarantine_Ledger.md) & [FiberSpace_Module_Triage_Ledger.md](FiberSpace_Module_Triage_Ledger.md) (legacy quarantine triage)
- [Specsheets/00_Master_Specsheet_Index.md](Specsheets/00_Master_Specsheet_Index.md) (`13` specsheets covering `149/149` modules)
- [Build_Audits/audit_eft_skeleton_and_hygiene.py](Build_Audits/audit_eft_skeleton_and_hygiene.py) & `Build_Audits/Stage*_Build_And_Axioms.md` (`123` audit scripts, logs, CSVs, and receipts)

---

## Tier 3 — Historical Research Logs, Spec Sheets & Dated Reviews (Frozen Reference Only)

These `43` files are kept intact on disk for historical auditability and link integrity from `Goldbach_Proof_Path_Scoreboard.md`, but **new work goes into Tier 1 only** (never spawn new sprawling dated review files):

- **Goldbach Research History (`28` files):** `Goldbach_Spec_sheet_v01.md` / `v02.md` / `v03.md`, `Goldbach_Research_Change_Log.md`, `Goldbach_Python_Research_Log.md`, `Goldbach_MUR_*.md` (`4` files), `Goldbach_*_2026-11-20/21/22.md` (`18` dated review logs), `Goldbach_GSR_Species_Census_2026-11-21.csv`.
- **Legendre Dated Reviews (`4` files):** `Legendre_FTDM_Spatial_Margins_2026-11-22.md`, `Legendre_Goldbach_Ordered_Void_Transfer_2026-11-22.md`, `Legendre_Shallow_Void_Review_2026-11-21.md`, `Legendre_Shell_Factor_Geometry_2026-11-21.md`.
- **Legacy Kernel Transition Ledgers & Inventories (`11` files):** `v1_to_v1_5_Change_Ledger.md`, `v1_5_Stage03_04_Review_Change_Ledger.md`, `Kernel_Status_Update_2026-11-20.md`, `Astra_Deferred_Goldbach_Patch_v1_13_1.md`, `GRH_ComplexReciprocalRules_Handoff_Note.md`, `ES_Zeros_ESRH_*` (`2`), `FiberSpace_ESRH_*` (`2`).

---

## Lean-and-Mean Source Health Snapshot (`2026-11-22`)

| Layer | Files | Lines | Executable `sorry`/`admit`/`axiom` | `LAW-5` Clean (`<900`L, `0` forbidden, `0` overrides) |
|---|---:|---:|---:|---:|
| **Canonical Kernel (`#001`–`#149`)** | `149` | `~55k` | **`0`** | `148/149` *(only `#123` is `1167`L — pre-existing warn)* |
| **`RiemannHypothesis/Research/` (`GRH1`–`GRH11`)** | `48` | `30,888` | **`0`** | **`48/48` (`100%`)** |
| **`Goldbach/Research/` — New Lean-and-Mean Core (`G2.27`–`G2.29`)** | `6` | `3,565` | **`0`** | **`6/6` (`100%`)** |
| **`Goldbach/Research/` — All Opt-In Files (incl. legacy exploration)** | `140` | `33,297` | **`0`** | `53/140` *(`87` legacy files quarantined from new proof core)* |
