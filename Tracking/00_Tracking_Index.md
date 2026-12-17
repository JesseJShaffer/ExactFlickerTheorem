# `ExactFlickerTheorem/Tracking` — Clean Master Directory (`v3.77.0`, `2026-12-17`)

**Baseline:** `ExactFlickerTheorem v3.77.0` (`172` canonical + `1,447` research [`1,304` zero-debt, `143` baselined] = **`1,619` Lean files**, `0` `sorry`/`axiom`/`omega`/`decide`/`native_decide`/`bv_decide`/`grind`/`lia`/`maxHeartbeats`/`maxRecDepth` repo-wide; `25` promoted `OptionCThreeBurners` modules across Goldbach [`8`], Twin Primes [`7`, `70/70` zero-debt], and Direct RH/GRH [`10`] + **`239`** promoted pure-discrete Legendre/CubicRSC modules + `LegendrePrimitiveCharacterHeightRateAndWall252Bridge` + lossless `#150` EF-QAM/FPSK & `5UPCL-EF` bridge + **`172` deduplicated Peg Board targets + `12` promoted Circle-Back Deep Upgrades**; Stove Clock **`2/0/0/2`**; Crystal Caverns **`v2.2` Librarian** `all_gates_green: true` [`5/5` zero-debt, **`21` firewalled witnesses**, `143,615` Lean decls, `71,576` v2.2 skeletons]; `passed=True` under `--strict-mathlib --audit-research`)  
**Three-Sweep Cleanup (`2026-12-09`):** Archived **`73`** stale snapshots/logs + **`4`** full verbatim changelog backups losslessly into `Tracking/Archive/`, leaving **`13`** crisp root files (`~520 KB` total, down from `86` files / `4.5 MB`) — zero stale `v1.9.0` snapshots and zero duplicated changelogs.

---

## Tier 1 — Live Front Doors & Active Workbenches (`11` Entries)

| File | Role | Plain-English Focus |
|---|---|---|
| [**4_Burner_Stove_Tracker.md**](4_Burner_Stove_Tracker.md) | **START HERE — Live 4-Burner Stove Clock & Anti-Drift Card** | Plain-English status across **Goldbach**, **Legendre**, **Twin Primes**, and **GRH / Direct RH** + mandatory 8-line Pre-Launch Accountability Card (`GEMINI.md §1.6`) |
| [**PegBoard_Master_Tracker.md**](PegBoard_Master_Tracker.md) | **CENTRALIZED PEG BOARD (`#1–#172` + `12` Upgrades)** | Single consolidated numerical quick-review board listing Open / Solved / Proven (`TL`) / Variant (`VAR`) / Open Foundation (`OPEN-FND`) / Upgrade (`UPGRADE`) status, spine, and Lean modules (`v3.76.0`) |
| [**Next_Runs_Planning_Note.md**](Next_Runs_Planning_Note.md) | **Next-Run Roadmap (`v3.77+` Stove `2/0/0/2`)** | Durable queue after Neon Path 08 (`v3.77.0`, `1,619` files, Goldbach & Twin reset `2 → 0`, clock `2/0/0/2` — Option 5 + Option 3 next!) |
| [**Proof_Path_Specsheets/00_Proof_Path_Index.md**](Proof_Path_Specsheets/00_Proof_Path_Index.md) | **Modular Proof-Path Specsheets (`01` Shared + `02`–`05` Proofs)** | Shared EFT backbone (`01`) + cross-referenced proof-specific blueprints for **Legendre (`02`)**, **Twin Primes (`03`)**, **Goldbach (`04`)**, and **Direct RH & ERH/GRH (`05`)** |
| [**Closures.MD**](Closures.MD) | **Verified Mathematical Closures & Open Frontier (`< 25 KB`)** | What is unconditionally proved in Lean (`v3.77.0`) across all 4 flagship conjectures + canonical `#001–#172` + link to centralized `PegBoard_Master_Tracker.md` |
| [**Master_Guardrail_Registry.md**](Master_Guardrail_Registry.md) | **Active Mathematical Guardrails Handbook (`< 25 KB`)** | Permanent architectural & mathematical obstructions across the 4 conjectures (`v3.75.0` Lean-enforced tags incl. `v3.75-GUARD-GRH-01` + `v3.74-GUARD-RH-01` cure) |
| [EFT_SetTheoretic_Logical_Map.md](EFT_SetTheoretic_Logical_Map.md) & [JSON](EFT_SetTheoretic_Logical_Map.json) | **Logical Dependency Map (`v3.72.0`)** | Bottom-up set-theoretic construction from Layer 0 (`#001–#020`) through `yTrim`, Ouroboros, `bSafeGen`, `#052` LPF partitions, 2-Ray Bonferroni, `37#` node-tuned strips, `kappaLaguerreRay`, and all 4 burners to the `v3.72.0` Hard Stop line |
| [Goldbach_Unconditional_Theory_Tracker.md](Goldbach_Unconditional_Theory_Tracker.md) | **Burner 1 — Goldbach Workbench & Verbatim `Appendix A.1`–`A.10`** | Ranked `G1–G6` + `J1`/`J2`/`J-ESC` routes + Jesse's verbatim uncollapsed operational formulas (`A.1`–`A.10`) |
| [Legendre_Unconditional_Theory_Tracker.md](Legendre_Unconditional_Theory_Tracker.md) | **Burner 2 — Legendre Workbench** | Canonical `#124–#128`, `#143`, `#160–#172` (`R_{pd}`, FAPA Gram, Prime Wave Generator), Projected Shadow Band, and Lanes `L1–L5` |
| [Conversation_Segments_Index.md](Conversation_Segments_Index.md) | **Conversation PDF Digest (`104` files)** | Static index of Jesse's `_a_NOTES/Conversations/` PDFs mapped to kernel stages and formulas |

*(Burner 3 — **Twin Primes** [`70/70` zero-debt compiled modules in `TwinPrimes/Research/`] and Burner 4 — **Direct RH & ERH / GRH** [`526` compiled modules in `RiemannHypothesis/Research/`] are tracked live in [4_Burner_Stove_Tracker.md](4_Burner_Stove_Tracker.md), [Closures.MD](Closures.MD), and [Proof_Path_Specsheets/00_Proof_Path_Index.md](Proof_Path_Specsheets/00_Proof_Path_Index.md).)*

---

## Tier 2 — Automated Audit-Script Registries (`4` Files + `2` Dirs — Do Not Move)

Required or auto-generated directly by `Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py --strict-mathlib`:

- [Canonical_Namespace_Tracker.md](Canonical_Namespace_Tracker.md) & [JSON](Canonical_Namespace_Tracker.json) (**read & validated by audit script** — live `172/172` canonical modules `#001–#172`)
- [Crosswalk_Ledger_v1.json](Crosswalk_Ledger_v1.json) & [Theory_Tracker_v1.json](Theory_Tracker_v1.json) (auto-generated by `--write-json`)
- [Specsheets/00_Master_Specsheet_Index.md](Specsheets/00_Master_Specsheet_Index.md) (`13` declaration-level specsheets covering `#001–#152`)
- [Build_Audits/](Build_Audits/) (`AxiomAudit.lean`, `audit_eft_skeleton_and_hygiene.py`, `audit_nff_research_lab.py`, `research_legacy_baseline_v1_17_0.json`, `baseline_audit_v1.json`)

---

## Tier 3 — Lossless Historical Archives (`Tracking/Archive/`)

Everything removed or trimmed from the root remains preserved verbatim inside `Tracking/Archive/`:

- **Full Verbatim Changelogs & Tracker Backups (`Archive/` root — `9` files):**
  - `Closures_Full_Changelog_v1.15_to_v3.21_2026-12-09.md` (`543 KB`) & `Closures_v1.15.2_Archive_2026-11-28.md`
  - `Master_Guardrail_Registry_Full_675_Log_v3.21_2026-12-09.md` (`532 KB`)
  - `Goldbach_Unconditional_Theory_Tracker_Full_A1ToA45_Backup_2026-12-09.md` (`293 KB`) & `Goldbach_Unconditional_Theory_Tracker_PreRun8_Archive_2026-11-30.md`
  - `Legendre_Unconditional_Theory_Tracker_Full_v3.20_Backup_2026-12-09.md` (`221 KB`)
  - `GRH_Stage10_Research_Running_Log_Runs30To48B_Archive_2026-12-09.md` (`54 KB`), `GRH_Stage10_Research_Running_Log_Runs8To29_Archive_2026-12-06.md`, & `GRH_Stage10_Research_Running_Log_PreRun8_Archive_2026-11-30.md`
- **`Archive/Legacy_Prompts_And_Plans/` (`18` files):** November Codex prompts (`Batch 14–23`), legacy attack plans, and external repo deep-dives.
- **`Archive/Legacy_Goldbach_And_Legendre_Reviews/` (`39` files):** `Goldbach_Proof_Path_Scoreboard_Full_v3.12_Archive_2026-12-09.md`, November dated review logs, early Goldbach spec sheets (`v01–v03`), CSV census, `Slack_Ledger_v1.md`, `Continuance_Research_Ledger.md`.
- **`Archive/Legacy_Kernel_Triage_And_Snapshots/` (`15` files):** `Theory_Tracker_v1_Snapshot_v1.9.0.md`, `Crosswalk_Ledger_v1_Snapshot_v1.9.0_plus_P37.md`, `PROVED_VS_OPEN_SPEC_v2_0_0.md`, `ES_Zeros` / `FiberSpace` triage & CSV inventories, `Outstanding_Hypotheses_Tracker`, early `v1` change ledgers.
