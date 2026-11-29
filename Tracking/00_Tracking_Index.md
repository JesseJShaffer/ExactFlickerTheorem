# `ExactFlickerTheorem/Tracking` — Master Directory & Cleanup Index

**Updated:** `2026-11-28`  
**Purpose:** Single entry point into `Tracking/` so you never have to dig through `62` historical files to find current verified truth or active workbenches. All historical files remain in place so zero cross-links break and `audit_eft_skeleton_and_hygiene.py --strict-mathlib` stays 100% green.

---

## Tier 1 — Live Active Truth & Workbenches (Start Here)

| File | Role | Current Baseline (`2026-11-29`, `v1.16.0`) |
|---|---|---|
| [Closures.MD](Closures.MD) | Master verified closure statement, restored track-organized Formal Closure Catalog, guardrail registry & honest open-frontier ledger *(supersedes [Closures_v1.15.2_Archive_2026-11-28.md](Archive/Closures_v1.15.2_Archive_2026-11-28.md))* | Canonical + Run-2..Run-5 verified (`ClosingStep08`): **`AxiomAudit.lean` `1,086` checked decls (`zero=9, deps=1077`, `bad_axioms=[]`, `⊆ {propext, Classical.choice, Quot.sound}`), `audit_eft_skeleton_and_hygiene.py --strict-mathlib --audit-research` `passed=True` (`v1.16.0`, `modules=159`, `stubs=0`, `specsheets=152/152`, `RC_quarantine=True`, `research_files=574 (zero_debt=303, baselined=271)`), `lake build RiemannHypothesisResearch` (`8,892` jobs) & `lake build` (`4,794` jobs) PASS**; synced through Run-5 Part I (`D1` Wall #1 discharge, `2A` column-lattice, `H1` all-`k` `3-4-1` + low-weight Turán, `Run5Wall1AndHeckeClosureHub`) & Part II (`R3`/`R4` deep research in [RESEARCH_LOG.md](../research/Run5_DeepResearch_L3_T4/RESEARCH_LOG.md)) |
| [RH_GRH_Countercase_Attack_Plan.md](RH_GRH_Countercase_Attack_Plan.md) | **Active RH/GRH Countercase Proof Plan (`C1` / `C2` / `C3`)** + `ComplexBridge`/`#150`–`#151` health audit + `CC-G0` Python & `GRH63a`–`GRH63c` Lean guardrails | Updated `2026-11-28` after verified `CC-G0` (`all_probes_ok=true`, `45.462s`, `< 1 GB`) and Lean 4.36 formalization (`G2.68`, `GRH63a`–`GRH63c`, `RH-GUARD-42/43/44`) |
| [Slack_Ledger_v1.md](Slack_Ledger_v1.md) | **Verification, Scaling & 3-Way `(A)/(B)/(C)` Epistemic Slack Ledger (`GRH36`–`GRH63c`, `G2.47`–`G2.68`, `H3`–`H4`, `R13a→R24`)** | Synced with `9,291`-job research build, `753/753` `AxiomAudit.lean`, Gate `G0` (`1,148,886` + `g1=2490, 11b=96` + `CC-G0`), & green `v1.15.3` audit (`527` research files: `256` zero-debt, `271` baselined, `errors=[]`); records `G2.68`, `GRH63a`–`GRH63c`, `G2.67`, `GRH62a`–`GRH62b`, `GRH61a`–`GRH61d`, `GRH62`, `G2.63`–`G2.66`, `H3`–`H4`, & `RH-GUARD-31`..`44`/`Q1`–`Q3` |
| [Goldbach_Unconditional_Theory_Tracker.md](Goldbach_Unconditional_Theory_Tracker.md) | **Active Goldbach Unconditional Scaffolding** (`A1`–`A4`, Jesse's protected `J1`/`J2`, quarantined `J-ESC`, & Formula Addendum **`Appendix A.1`–`A.15`** incl. `G2.27`–`G2.68` + `H3`/`H4` + **`GB-GUARD-01`–`22`, `TP-GUARD-01`–`03`, `LEG-GUARD-03`–`05`**) | Active workbench — **`202/202` `Goldbach/Research/` (`69,702`L) `100% < 900`L & `100%` `LAW-4` pure discrete (`0` `ℝ`/`ℂ`/analysis leaks)**; `10` analytic legacy files (`1,800`L) quarantined in `Goldbach/AnalyticLegacy/`; synced through `G2.68` (`394`L), `G2.67` (`548`L), `G2.66` (`858`L), `G2.65` (`570`L), `G2.64` (`387`L), `G2.63` (`713`L), `H3`–`H4`, `PureNatBertrand`, `ExternalMathDiscreteCrossWiringBridge` |
| [Legendre_Unconditional_Theory_Tracker.md](Legendre_Unconditional_Theory_Tracker.md) | **Active Legendre Projected Closure Workbench** (`#124`–`#128`, `#143`, `GRH11`, `GRH14`, **`GRH27`**, **`GRH28`**, **`GRH33`**, **`GRH38`**, **`GRH41`–`GRH62`**, `G2.33`–`G2.66`, `H3`–`H4`, & Run-5 `R3`) | Active workbench — synced through `GRH61b`/`GRH62`, **`G2.63`**, & Run-5 Part II Track `R3` ([track_r3_receipt.json](../research/Run5_DeepResearch_L3_T4/track_r3_receipt.json) `all_checks_ok: true`, `R5-GUARD-L1-L4`, `R5-GUARD-GB1`, Run-6 specs `L3-A`/`L3-B`/`R3-C`) |
| [Conversation_Segments_Index.md](Conversation_Segments_Index.md) | **Catalog of all `102` files (`~93 MB`) in `_a_NOTES/Conversations/`** mapped cleanly to `Appendix A.1`–`A.15`, canonical kernel & `RH_GRH_Countercase_Attack_Plan.md` | All `5` Nov 28 segments (`Cauchy and Negative Numbers.pdf`, `Goldbach-Stablization.pdf`, `RH-Equivelance.pdf`, `Branch • Branch • Branch • Goldbach Closure Path.pdf`, `Hardening.pdf`) + Nov 22–23 segments 100% audited & reconciled |
| [Goldbach_Proof_Path_Scoreboard.md](Goldbach_Proof_Path_Scoreboard.md) | Goldbach theorem register (`K1`–`K5`, `G1`–`G6`, `G2.27`–`G2.54`) and rank history | Synced through **`G2.53`** (`213`L, `3/3` clean) & **`G2.54`** (`177`L, `3/3` clean) |
| [GRH_Stage10_Research_Running_Log.md](GRH_Stage10_Research_Running_Log.md) | Authoritative Stage 10 RH/GRH build & probe log (`GRH1`–`GRH63c` + Run-2 `#01`–`#09` + Run-3 `#10`–`#12` + Run-4 `#13`–`#16` + Run-5 `D1`/`2A`/`H1`) | **`333` modules `< 900`L (`192,999`L, max `894`L), `0` overrides** (`8,892`-job `RiemannHypothesisResearch` & `4,794`-job `lake build` PASS; Run-5 `D1` Wall #1 discharge, `2A` `ColumnLatticeClock` `LAW-4`, `H1` all-`k` `3-4-1` + `k=1,2` Turán, `Run5Wall1AndHeckeClosureHub` `120`L, `ExternalMathStage10CrossWiringBridge` `841`L) |
| [GRH_AttackPlan.md](GRH_AttackPlan.md) | Stage 10 strategic roadmap | Active |
| [TwinPrimes_Closure_Plan_2026-11-21.md](TwinPrimes_Closure_Plan_2026-11-21.md) & [Three_Conjecture_Research_Priorities_2026-11-21.md](Three_Conjecture_Research_Priorities_2026-11-21.md) | Cross-conjecture priorities & Twin Primes plan | Reference |

---

## Tier 2 — Canonical Audited Kernel Registries (`audit_eft_skeleton_and_hygiene.py` Inputs)

Do **not** rename or delete these files — they are verified directly by `Build_Audits/audit_eft_skeleton_and_hygiene.py --strict-mathlib`:

- [Canonical_Namespace_Tracker.md](Canonical_Namespace_Tracker.md) / [Canonical_Namespace_Tracker.json](Canonical_Namespace_Tracker.json) (`152/152` canonical modules, `v1.15.3`, `100%` `< 900`L)
- [Crosswalk_Ledger_v1.md](Crosswalk_Ledger_v1.md) / [Crosswalk_Ledger_v1.json](Crosswalk_Ledger_v1.json)
- [Theory_Tracker_v1.md](Theory_Tracker_v1.md) / [Theory_Tracker_v1.json](Theory_Tracker_v1.json) (kernel laws `LAW 1–5`, signal-flow spine)
- [Outstanding_Hypotheses_Tracker.md](Outstanding_Hypotheses_Tracker.md) / [Outstanding_Hypotheses_Tracker.json](Outstanding_Hypotheses_Tracker.json) (`v1.9.1` snapshot + `2026-11-22` pointer)
- [ES_Zeros_Allow_And_Quarantine_Ledger.md](ES_Zeros_Allow_And_Quarantine_Ledger.md) & [FiberSpace_Module_Triage_Ledger.md](FiberSpace_Module_Triage_Ledger.md) (legacy quarantine triage)
- [Specsheets/00_Master_Specsheet_Index.md](Specsheets/00_Master_Specsheet_Index.md) (`13` specsheets covering `152/152` modules)
- [Build_Audits/AxiomAudit.lean](Build_Audits/AxiomAudit.lean), [Build_Audits/audit_eft_skeleton_and_hygiene.py](Build_Audits/audit_eft_skeleton_and_hygiene.py), & [Build_Audits/research_legacy_baseline_v1_15_3.json](Build_Audits/research_legacy_baseline_v1_15_3.json) (`1,086`-check centralized axiom target, Run-5 verified)

---

## Tier 3 — Historical Research Logs, Spec Sheets & Dated Reviews (Frozen Reference Only)

These `43` files are kept intact on disk for historical auditability and link integrity from `Goldbach_Proof_Path_Scoreboard.md`, but **new work goes into Tier 1 only** (never spawn new sprawling dated review files):

- **Goldbach Research History (`28` files):** `Goldbach_Spec_sheet_v01.md` / `v02.md` / `v03.md`, `Goldbach_Research_Change_Log.md`, `Goldbach_Python_Research_Log.md`, `Goldbach_MUR_*.md` (`4` files), `Goldbach_*_2026-11-20/21/22.md` (`18` dated review logs), `Goldbach_GSR_Species_Census_2026-11-21.csv`.
- **Legendre Dated Reviews (`4` files):** `Legendre_FTDM_Spatial_Margins_2026-11-22.md`, `Legendre_Goldbach_Ordered_Void_Transfer_2026-11-22.md`, `Legendre_Shallow_Void_Review_2026-11-21.md`, `Legendre_Shell_Factor_Geometry_2026-11-21.md`.
- **Legacy Kernel Transition Ledgers & Inventories (`11` files):** `v1_to_v1_5_Change_Ledger.md`, `v1_5_Stage03_04_Review_Change_Ledger.md`, `Kernel_Status_Update_2026-11-20.md`, `Astra_Deferred_Goldbach_Patch_v1_13_1.md`, `GRH_ComplexReciprocalRules_Handoff_Note.md`, `ES_Zeros_ESRH_*` (`2`), `FiberSpace_ESRH_*` (`2`).

---

## Lean-and-Mean Source Health Snapshot (`2026-11-29`, `v1.16.0`)

| Layer | Files | Lines | Executable `sorry`/`admit`/`axiom` | `LAW-5` Clean (`<900`L, `0` forbidden, `0` overrides) |
|---|---:|---:|---:|---:|
| **Canonical Kernel (`#001`–`#152`, `v1.15.3`)** | `152` | `56,576` | **`0`** | **`152/152` (`100%`)** *(`0` `maxHeartbeats`, `0` comment forbidden tokens, `25` `Classical` files, `286 + 44` `AxiomAudit.lean` checks clean)* |
| **`RiemannHypothesis/Research/` (`GRH1`–`GRH63c` + Run-2..Run-5)** | `333` | `192,999` | **`0`** | `333/333 < 900`L *(max `894`L; Run-5 `D1` Wall #1 discharge, `2A` `ColumnLatticeClock` `LAW-4`, `H1` all-`k` `3-4-1` + `k=1,2` Turán, `Run5Wall1AndHeckeClosureHub` `120`L, `ExternalMathStage10CrossWiringBridge` `841`L; `0` `#print axioms` in libs)* |
| **`Goldbach/Research/` (`LAW-4` Pure Discrete Core & All Opt-In)** | `202` | `69,702` | **`0`** | `202/202 < 900`L *(max `872`L; **`0` `ℝ`/`ℂ`/analysis leaks**; `0` `grind`; incl. `G2.61`–`G2.68`, `H3`–`H4`, `PureNatBertrand`, `ExternalMathDiscreteCrossWiringBridge`)* |
| **`Goldbach/AnalyticLegacy/` (`GoldbachAnalyticLegacy` Quarantine)** | `10` | `1,800` | **`0`** | **`10/10` (`100% < 900`L, max `313`L)** *(explicit opt-in quarantine of analytic `LSeries`/Fourier files)* |
| **`TwinPrimes/Research/` (`R13a→R24`, Re-Anchored `H4-1`)** | `29` | `17,222` | **`0`** | `0` `ℝ`/`ℂ`/analysis leaks *(all new modules `< 900`L, `R23`/`R24` re-anchored on `#010`/`#013`/`#070` `PairedWaveShearAddress`, `0` `lia`)* |
| **Historical Snapshot (`Closures.MD v1.15.2`)** | `1` | `535` | — | Archived verbatim at [Archive/Closures_v1.15.2_Archive_2026-11-28.md](Archive/Closures_v1.15.2_Archive_2026-11-28.md) |
