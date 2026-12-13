# ExactFlickerTheorem — Live 4-Burner Stove Tracker & Anti-Drift Dashboard

**Updated:** `2026-12-13` · **Kernel Baseline:** **`v3.33.0`** (`172` canonical + `913` research [`770` zero-debt, `143` baselined] = **`1,085` Lean files**, `5,263` `AxiomAudit.lean` checks, `0` `sorry`/`axiom`/`omega`/`decide`/`lia`/overrides; `+4` `P4-LEG-M7A-BRIDGE` pure-`ℕ`/`ℚ` modules in `Goldbach/Research/LegendreM7/`, `passed=True` under `--strict-mathlib --audit-research`) · **Latest Research Lab Audited:** **`v3.34` Twin Primes `TWIN-SEAM-C` Transfer Lab (`60`-digit Decimal, `70` cells `p = 5..37 × θ ≤ 13/20`)** (`PASS | py=2 | receipts=1 | violations=0 | 0 JSON floats | 70/70 β_eff < 0 | 35/35 post-p=17 Δβ < 0`)  
**Canonical Instructions:** [`CurrentInstructions-FromJesse.txt`](../CurrentInstructions-FromJesse.txt) · **Master Index:** [`00_Tracking_Index.md`](00_Tracking_Index.md) · **Always-On Rule:** `GEMINI.md §1.6 (EFT-USE-GATE)`

> **Plain-English Purpose:** One short page Jesse can read in 15 seconds to verify that (1) we are actually running **ExactFlickerTheorem** rather than rough-count peer scoreboards, (2) all **4 conjectures** stay on the stove ("backburner = still cooking every ≤ 2 cycles"), and (3) no rotating codenames hide drift.

---

## 1. Live 4-Burner Stove Clock (`Max Allowed Idle = 2 Runs`) — **ROTATE NEXT TO GOLDBACH (`2`) + TWIN PRIMES LEAN (`0`)**

| Conjecture | Burner Status | Runs Since Last Real **Native EFT** Step | Active Native EFT Engine (`CurrentInstructions-FromJesse.txt`) | `v3.33.0` Compiled Lean Baseline + `v3.34` Verified Advances ([`Proof_Path_Specsheets/00–05`](Proof_Path_Specsheets/00_Proof_Path_Index.md)) |
|---|---|---:|---|---|
| **Legendre & Tail 9** | **JUST COOKED (`v3.33.0` Lean)** | **`0`** *(`v3.33.0` Lean: `LegendreM7`)* | `LegendreM7` (`wideSpill_trim`, `wideLeaks_pure_two_factor_of_cube_cutoff`, `shield_fallback_shell_prime`, `shield_triple_fit`, `cubic_near_band_bridge`, `shield_pass_iff`) + `JhObstruction` (`29` mods) + `FLogCurves` + `CubicRSC` + `PowerBitmapClock` | **Compiled `v3.33.0` (`12/12` axioms, `4/4` Crystal decls, `0` `ℝ`/`ℂ`):** Exact `p·max(2p,(y+1)²) ≤ U` support, `1,491,097,336` strict-cube reads `100%` `Ω = 2` (`9.59M` squares), `shield_triple_fit` recovering `9/9` dual + `19/19` triple losses (`31,175/31,175` starts), & `ShieldPass ↔ TroughPass`. **Seam (`P4-LEG-M7-SHIELD`):** Uniform `∀ n ≥ 3, ShieldPass n 2` |
| **Twin Primes** | **FRONT BURNER LEAN NEXT (`v3.34` Probe → Astra)** | **`0`** *(`v3.34` Lab → **P4-TP-INDUCTIVE-FQ queued**)* | `TwinWakePhiBetaCapstone` (`#118` + `Φ_β`) + `UniversalWOrthLaplaceNegativity` (`F_q(r) < 0`) + `AntiShadowWakeLockout` (`shortCov`) + `v3.34` closed-form `F_q(r)` floor & `p ≥ 17` 1-step inductive transfer | **Compiled `v3.30.0` (`46/46` zero-debt) + `v3.34` Transfer Lab (`PASS`):** `70/70` `β_eff(n, θ) < 0` across `p = 5..37 × θ ≤ 13/20`, `35/35` post-`p = 17` monotone contraction tracking `F_{p_n}(1 - 1/μ_n)` in `[0.803, 1.285]`, exact floor `F_q(r) ≤ -(c_q/q²)·r(1-r^{q-1})/(1-r^q)`, `R_pos` `960×` collapse (`-3,006×` net Zone R), Mod-5/7/11 Zone-S island (`70.04%` of `β_+`), & `280/280` transfer witnesses. **Next Strike (`P4-TP-INDUCTIVE-FQ`):** Formalize floor + 3-zone split + `p ≥ 17` `D_n → D_{n+1}` receiver |
| **GRH / ERH / Direct RH** | **SIMMERING (`1` RUN AGO)** | **`1`** *(`v3.32.0` Lean + `v3.33` RH Lab)* | **Direct RH:** `DirectRHJointHead` (`jointHead_telescoped_exact`, `#148` `sqFree_harmonicPartial_mobius_shift`, `absorb_packet_half`, `re_pos_jointHead_receiver`) + `BlockGroupedAbel2` (`W_sq = 36, 900`); **GRH/ERH:** `GRH19bAllDegreeRolleSturm`, `GRH19bTschirnhausD5ZeroGap`, `DirectRHVPole30030AndWeilFactor` | **Compiled `v3.32.0` (`10/10` axioms, `4/4` Crystal decls) + `v3.33` Horizon Lab (`PASS`):** At minimal `c = 1`, `M_re` hits `29/32` (`32/32` @ `q_0 = 1,800`) & `M_abs` hits **`32/32 = 100%`** down to `σ = 0.505` on `fLogQ_rung`; proved quartic `c_crit(m) ≈ (2/3)m⁴` law (`m = 2` @ `c = 16`, `m = 3` @ `c = 81`). **Seam (`RH-SEAM-Z2Z1`):** Uniform half-plane / reverse-triangle positivity at `c = 1` + algebraic `m = 2, 3` fiber extraction |
| **Goldbach** | **FRONT BURNER NEXT (AT MAX IDLE = `2`)** | **`2`** *(`v3.31.0` Lean → **P3-GB-EXCESS-SURVEY-1 queued**)* | 3 MUR (`A1–A3`) + `A.7` Extremis `L_cd = 0` + `PronicPairBudget` + `Covariant163` (`#163` `DR_pair ≤ 1`, `GEM-08` cancellation `= 1`, covariant ceiling `T - L < C`) + `GoldbachAlphaZeroCS` (`α = 0` receiver, `j1_no_repeat`) | **Compiled `v3.31.0` (`257/257` exact, `254/257` Pronic at `≤ 1.0253×`, `25/25` `α = 0`):** Unifies `1,000,016` & `1,000,172` under common ceiling `13,518.338`. **Next Strike (`P3-GB-EXCESS-SURVEY-1`, Overlapping Survey 1):** Map centered excess `T - L` across `q ≤ s`, `s < q ≤ 2s`, `q > 2s`, diagnose M3's `168/257` underestimation, & compare against `α = 0` up to `10⁹` (past `223,093,290` Lean floor) before Survey 2 generalization |

*Modular Specsheet Suite Synced (`Tracking/Proof_Path_Specsheets/00–05`): All `5` `v3.30-research` tracks (`P0–P2` Lean promotion queue) & `8` new guardrails synced (`0` `.lean` edits in `v3.30-research`).*

---

## 2. Retired Drift Record (`Runs 42 → 50`) — Never Repeat

- **What happened:** Pillars `30–34` (`#160–#168`) and `Run 39B` genuinely hardened ExactFlicker (`Wave 0 = Prefix`, `#024` `x²`-absorber, `R_{pd} = R_d + d(Q_d % p)`, `V_{p,k,r}` P-ven valuation shells, Newton's Shadow Clock, Mirrored FAPA Gram). Starting in `Run 42`, the Legendre track locked onto a narrow centered-pronic rough-count fixture (`R = 278` `HeadRough` integers) with outer bound `|HeadRough| - ∑ cap(q)`. `Run 43` (`R43-BLOCK-W1-01`) caught dead-code Flicker theater, patched AST call liveness, but kept the rough-count outer inequality; `Runs 48A–50` + `Borma R6–R7.9` then piled onto `10M`/`20M` rough-count macroblocks while Goldbach and Twin Primes stopped cooking.
- **Permanent Ban (`R50-DRIFT-RETIRE-HEADROUGH`):** Rough composite-capacity scoreboards (`|HeadRough| - ∑ cap(q)` on `R = 278`, `10M`, `20M`) are retired as primary research goals.
- **Terminology Lock (No Misleading "Quarantined"):**
  - **`Compiled (ℝ/ℂ folder)`** = active, compiled, axiom-audited Lean files in `RiemannHypothesis/Research/` (`426` files) and `Goldbach/AnalyticLegacy/` (`10` files), separated only to keep `ℝ`/`ℂ` out of the pure-`ℕ`/`ℤ`/`ℚ` spine.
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
