# ExactFlickerTheorem — Live 4-Burner Stove Tracker & Anti-Drift Dashboard

**Updated:** `2026-12-14` · **Kernel Baseline:** **`v3.53.0`** (`172` canonical + `1,004` research [`861` zero-debt, `143` baselined] = **`1,176` Lean files**, `5,463` `AxiomAudit.lean` checks, `0` `sorry`/`axiom`/`omega`/`decide`/`native_decide`/`grind`/`lia`/overrides; `+5` `P6-PEGBOARD-V353B-ERDOS-939-961-FIVE-POINTS` modules [`4` pure-`ℕ` in `Goldbach/Research/PegBoard/` + `1` isolated Hardening #3 `Wheel-2310` module in `RiemannHypothesis/Research/PegBoard/`], `1,232`L, `81/81` standard axioms, `10/10` PART 4P checks, `4/4` Crystal decls, `0` `open scoped Classical`, lifting the **Peg Board Scoreboard `5 → 11`!** [`erdos_939_{infinite_of_six_le, finite, seven, eight, triples}` + `erdos_961_sylvester_schur`] + unconditional `Wheel-2310` `∀ m ≥ 10^{12}, ∃ p ∈ (m, 1.0904 m]` & `∀ k ≥ 10^{100}, f(k) ≤ ⌊k/3⌋ + 1`, `passed=True` under `--strict-mathlib --audit-research`) · **Latest Research Lab Audited:** **`v3.53A` RH/GRH Joint Hardening Survey (`P5-RH-GRH-V353A-HARDENING-SURVEY`: resets BOTH overdue `Direct RH` & `GRH/ERH` clocks `3 → 0`! Direct RH closed-form `ζ`-free IBP `PoleSub` cuts `ε` `4,829×–1.24×10⁷×`, flipping `2×` non-circular passes `29/36 → 36/36 (100%)` at `c=1, α=0.5` & reversing `c`-rebound into `c^{-5.5}` decay; Hardening #4 `5/5` `2·19#` exact-`ℚ` `V_pole` LDLT + Fejér `B_1 (h=L/3)` catches `5/5` at `0.60`, `3/5` at `0.55`, & `ζ` at `0.52 / 0.515` (`β_crit = 0.51017`), Appell–Stieltjes analytic remainder `≤ 0.371%` headroom [`(1/16, 1/64)`]; Hardening #5 discovers ZERO-ENUMERATION Stage-4 Legendre `D_cut = 117` & `[437, 1265]` `|sw| ≤ 1` closure + `3.7×–9.0×` compressed Twin continuous-tilt certs, [`RH/GRH/LEG/TP-GUARD-V353A-*`])** (`PASS | py=2 | receipts=1 | violations=0 | 0 JSON floats | ALL_CHECKS_PASSED | SHA 5698034e`)  
**Canonical Instructions:** [`CurrentInstructions-FromJesse.txt`](../CurrentInstructions-FromJesse.txt) · **Master Index:** [`00_Tracking_Index.md`](00_Tracking_Index.md) · **Always-On Rule:** `GEMINI.md §1.6 (EFT-USE-GATE)`

> **Plain-English Purpose:** One short page Jesse can read in 15 seconds to verify that (1) we are actually running **ExactFlickerTheorem** rather than rough-count peer scoreboards, (2) all **4 conjectures** stay on the stove ("backburner = still cooking every ≤ 2 cycles"), and (3) no rotating codenames hide drift.

---

## 1. Live 4-Burner Stove Clock (`Max Allowed Idle = 2 Runs` — `Direct RH` & `ERH/GRH` Tracked Explicitly)

| Conjecture | Burner Status | Runs Since Last Real **Native EFT** Step | Active Native EFT Engine (`CurrentInstructions-FromJesse.txt`) | `v3.53.0` Compiled Lean Baseline + `v3.53A` RH/GRH Hardening Survey ([`Proof_Path_Specsheets/00–05`](Proof_Path_Specsheets/00_Proof_Path_Index.md)) |
|---|---|---:|---|---|
| **Goldbach** | **HEALTHY (`1` RUN AGO — `v3.52A` TRIPLE `60/60` & `-87.93%`!)** | **`1`** *(`v3.52A` Survey 5: `P3-GB-BILINEAR-DISPERSION-SURVEY-5`)* | `GoldbachO1GreedyDualOffDiag` + Global Single-2D `PairCand_{P, W_5}` + `v3.50.0` `Λ₂(D, m)` Grouping + `v3.51.0` Zero-`√` Type-II Dispersion (`m`/`q`/cond-`x`) + BDH `Fano_BDH ≤ 1` | **Compiled `v3.45.0` + `v3.52A` Survey 5 (`SHA eb12c599`):** `Λ₂(D, m)` triple `60/60` (`0.9869` / `0.8700` / `0.7254`); `q`-outer `-87.93%` off-diag; cond-`x_1` `13/13` (`0.4786..0.8558`); `Fano_BDH ≤ 0.7018`. **Banked (`v3.55`):** `3` `< 360`L pure-`ℕ`/`ℤ`/`ℚ` Lean modules ready! |
| **Twin Primes** | **HEALTHY (`1` RUN AGO — `v3.52.0` `3 → 2` BYPASS + `v3.54B` HARDENING #5!)** | **`1`** *(`v3.52.0` Lean: `TwinZeroTailAndTwoMergeLocks`)* | `TwinZeroTailAndTwoMergeLocks` + `v3.53A` Hardening #5 `3.7×–9.0×` Compressed Continuous-Tilt Polynomial Certificates (`D > E_Y/625`, `S > E_Y/800`) | **Compiled `v3.52.0` (`786`L, `32` thms, `0` `ℝ`/`ℂ`):** Eliminated `TailPayment` (`3 → 2` obligations). **Active Next (`P4-LEG-V354B-STAGE4-ZERO-ENUM-AND-TWIN-TILTS`, Pair A Astra):** Promote `TiltPolyCert` + `tiltCert_sound` + `5/5` compressed `by rfl` continuous-tilt certs into Lean (`1 → 0`)! |
| **Legendre & Tail 9** | **AT MAX IDLE = `2` (FRONT BURNER NOW: PAIR A ASTRA + TACHIKOMA!)** | **`2`** *(`v3.51.0` Lean: `LegendreTail98ASliceDispersion` — **ROTATING TO FRONT BURNER NOW!**)* | `LegendreTail98ASliceDispersion` + `LegendreTail98LargeLcmAndBlockPure` + **`v3.53A` Zero-Enumeration Stage-4 `D_cut = 117` & `[437, 1265]` Closure (`totalG ≤ 1.8105 < 2`)** | **Compiled `v3.51.0` (`378`L, `31` thms, `70.34%` off-diag cancel) + `v3.53A` Stage-4 breakthrough!** **Active Next (`v3.54` Pair A):** Astra closes **Tail 9.8 at Stage 4 unconditionally with ZERO enumeration (`n ≥ 4 → n ≥ 5`!)** while Tachikoma probes **Stage 5+ (`totalG > 2`) `aSlice` off-diagonal cancellation & `Tail 9.9` `blockPure` floor** (`2 → 0`)! |
| **Direct RH** *(Sub-Burner 4b)* | **JUST RESET (`v3.53A` `3 → 0` — `36/36` CLOSED-FORM `PoleSub`!)** | **`0`** *(`v3.53A` Survey: `P5-RH-GRH-V353A-HARDENING-SURVEY`)* | `DirectRHHratioAutoSqueezeFejer` + **`v3.53A` Closed-Form `ζ`-Free IBP Pole Subtraction `I_w(s; X_0, X_e)` (`4,829×–1.24×10⁷×` error drop, `c^{-5.5}` decay!)** + `w_11/w_13` (`22, 26`) | **Compiled `v3.49.0` (`787`L, `54` thms) + `v3.53A` (`SHA 5698034e`):** Flipped `2×` non-circular receiver **`29/36 → 36/36 (100%)`** at identical `c = 1, α = 0.5`! **Banked:** `DirectRHPoleSubtractedSmoothstepBridge.lean` (`~280`L) ready for Lean promotion. |
| **GRH / ERH** *(Sub-Burner 4a)* | **JUST RESET (`v3.53A` `3 → 0` — HARDENING #4 `2·19#` `β = 0.515`!)** | **`0`** *(`v3.53A` Survey: `P5-RH-GRH-V353A-HARDENING-SURVEY`)* | `GRH19bAsym4WeylAndFejerB1` + **`v3.53A` `5/5` `2·19#` Exact-`ℚ` `V_pole` LDLT + Fejér `B_1 (h=L/3)` (`β = 0.515`)** + Explicit Appell–Stieltjes `(1/16, 1/64)` Remainder | **Compiled `v3.46.0` + `v3.53A` (`SHA 5698034e`):** `5/5` `2·19#` exact-`ℚ` LDLT (`≤ 205` digits), `h = L/3` catches `5/5` at `0.60`, `3/5` at `0.55`, & `ζ` at `0.52 / 0.515`; Appell–Stieltjes analytic remainder `≤ 0.371%` headroom (`108/108`). **Banked:** `2` `< 380`L Lean modules ready! |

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
