# ExactFlickerTheorem — Live 4-Burner Stove Tracker & Anti-Drift Dashboard

**Updated:** `2026-12-10` · **Kernel Baseline:** **`v3.29.0`** (`172` canonical + `834` research [`691` zero-debt, `143` baselined] = **`1,006` Lean files**, `5,192` `AxiomAudit.lean` checks, `0` `sorry`/`axiom`/`omega`/`decide`/`lia`/overrides; `+7` new `v3.29.0` modules + Round-2 Discharges `B1, B2, B3` + `exactFlickerTheorem_v3_29_0_master_capstone`, `passed=True` under `--strict-mathlib --audit-research`) · **Latest Research Lab Audited:** **`v3.30-research`** (`PASS | py=11 | receipts=11 | csv=0 | violations=0`, `10/10` `EFT-ON > EFT-OFF`, `0` prose-vs-JSON mismatches, [`v3_30_multibias_lens_synthesis.md`](../research/v3_30_FiveTrack_DualNQD_SelectedWave_Lab/notes/v3_30_multibias_lens_synthesis.md))  
**Canonical Instructions:** [`CurrentInstructions-FromJesse.txt`](../CurrentInstructions-FromJesse.txt) · **Master Index:** [`00_Tracking_Index.md`](00_Tracking_Index.md) · **Always-On Rule:** `GEMINI.md §1.6 (EFT-USE-GATE)`

> **Plain-English Purpose:** One short page Jesse can read in 15 seconds to verify that (1) we are actually running **ExactFlickerTheorem** rather than rough-count peer scoreboards, (2) all **4 conjectures** stay on the stove ("backburner = still cooking every ≤ 2 cycles"), and (3) no rotating codenames hide drift.

---

## 1. Live 4-Burner Stove Clock (`Max Allowed Idle = 2 Runs`) — ALL 4 AT `0` (`v3.30-research` 5-Track Complete)

| Conjecture | Burner Status | Runs Since Last Real **Native EFT** Step | Active Native EFT Engine (`CurrentInstructions-FromJesse.txt`) | `v3.29.0` Lean Baseline + `v3.30-research` Verified Advances ([`Proof_Path_Specsheets/00–05`](Proof_Path_Specsheets/00_Proof_Path_Index.md)) |
|---|---|---:|---|---|
| **GRH / ERH / Direct RH** | **FRONT BURNER #1 (ZERO BERNSTEIN)** | **`0`** *(`v3.30-research` `B4`/`T4`)* | **GRH/ERH:** `GRH19b` all-`d` Rolle + Sturm–Wronskian + Jacobi Weyl (`∀ d ≥ 2`) + `1`-box Tschirnhaus `d = 5` + `H = 30,030` exact-`ℚ` `V_pole` Weil `L D L^T` + `3/3` `F_dipole`; **Direct RH:** `d`-outer `μ`-free smooth `F_{w5}` + `#148` Abel-2 `L^2` (`t ≤ 25k`) | **`v3.30-research` Ready (`V330-PROMO-GRH-01` & `RH-02`):** Closed zero-table analytic `∀ d ≥ 2` proof of `N_0^{fact}(d) ≤ 4d³` & centered `≤ d³` (verified to `d = 100`, `0.9945×` `N_0^{ODE}`); `1`-box Tschirnhaus `[0, 300]` + `14`-box Lean `[300, ∞)` closes `d = 5` with zero gap; Direct RH `21/21` cells to `t = 25k` (`72.27×` `#148` Abel-2); `44/44` `H = 30,030` `V_pole` `L D L^T` & `3/3` negative `F_dipole` (`ζ, χ_{-4}, χ_{+12}`). **Seam:** Coherent inter-block `#148` Abel-2 (`v3.30-GUARD-RH-DOUTER-L1-BLOWUP`) & lone `D_exc` |
| **Legendre & Tail 9** | **FRONT BURNER #2 (100% DETERMINISTIC)** | **`0`** *(`v3.30-research` `B3`/`T3` + `B5`/`T5`)* | `#084` wall + `16-M3` `w_orth`/`C_3` + `#171` prime bank + Golden-Ratio `(2c-odd)` + `W_b = 4` `B_4` Burau (`510,510 = 17#`) + Selected-Frame `K9-SW2` (`g_W(m)` phase clip, coupled `G_cap < A + 1` → `#172`/`RW-4`) | **`v3.30-research` Ready (`V330-PROMO-LEG-01`):** Full-Shell `R_{C_3}/Pure_P2_tot → 2.4427×` drops `16-M3` `w_orth` dispersion **strictly below `1.0` to `θ*_full = 0.9579 < 1.0`** (`2.3399× < 2.4427×` at `D = √N`; factored `FACT_d1` cuts `L^1` `13.6×–52.3×`); `B_4` `W_b = 4` + HK clears `60.06%` of `W1` at `A = 510,510 = 17#` (`7.13×` multi-block `G_cap` tightening); Tail-9 `K9-SW2` exact-phase `C_3` gate hits `1.000000×` (`33,349 == 33,349`), frame-coupled non-enumerative `L3` reaches `N = 4,564` (`508/520` live, `8/8` rescues), `#169` smooth main `→ 0.4621 < 1/2` to `10^{25}`. **Seam:** `FACT_d1` / Type-II dispersion at `θ = 0.96 < 1` & wide-slab `K_b^{sym}` (`LEG-GUARD-SW2-SYM-GAP`) |
| **Twin Primes** | **FRONT BURNER #3 (HEAVY QUASI-HARMONIC)** | **`0`** *(`v3.30-research` `B1`/`T1`)* | Progressive `(p_n, p_{n+1}²)` + `M1–M4` + `±6⁻¹` automaton + `Φ_β(θ)` + 1-line 2D survival-tail Abel + 1-step `#163` merge covariance + universal `w_orth` Laplace–Parseval `F_q(r) < 0` | **`v3.30-research` Ready (`V330-PROMO-TP-01`):** Exact `217.9B`-slot `p = 37` torus falsifies pointwise `sup Q_n ≤ 1 + β_0` (`9.307` resonant double-merge, `v3.30-GUARD-TWIN-TAIL-DMERGE`) while weighted 2D Abel `β_eff(0.65) = -0.11955 < 0` holds `10/10` (`β_-` beats `β_+` `171.1×`), `tailNet < 0` & `Cov_{≥2} ≤ 0` on `8/8` transitions; **5-line universal theorem `min S_m(q) ≥ 1 ⇒ F_q(r) < 0` `∀ q ≥ 5, r ∈ (0, 1)`** from `a_q = (q ± 1)/3 > q/4`. **Seam (`TWIN-SEAM-C`):** Transfer `F_q(r) < 0` & short-pair `-4/(p-2)²` to `β_eff(0.65) ≤ 0` `∀ n` |
| **Goldbach** | **ACTIVE — ON STOVE (3 MUR / 6 RAILS)** | **`0`** *(`v3.30-research` `B2`/`T2`)* | 3 MUR (`A1–A3`) + `5/6`-rail immunity + `A.7` Extremis `L_cd = 0` + Dual `(x, y)` `#169` Weighted Gram (`Diag + OffDiag`) + `T_cross`-free uncentered `α = 0` CS + `#113` `J1` + PrimeGaps `K_min` | **`v3.30-research` Ready (`V330-PROMO-GB-01`):** `125/125` (`B2`) & `120/120` (`T2`) exact dual `(x, y)` splits show **`OffDiag_w < 0` on `100%` of point targets** (`594/595` `J1` steps, `80/80` desert steps to `436.3M` + `16/16` at `7.18T`), `0` double-prime coincidences (`p_0³ > E`), `w(q) = q^{1/2}` diagonal CS optimum (`25/25`), **uncentered `T_cross`-free `α = 0` CS certifies `25/25` & `24/24` (`→ (ln(3/2))² = 0.1644 < 1`, `6.08×` margin)**, & `0 / 1,878` `K_min` blackout exceptions. **Seam (`GB-SEAM-KAPPA`):** Prove `OffDiag_w ≤ 0` or `T_{coinc,0} < 2.4663` (`v3.30-GUARD-GB-TAIL6-LOG2`) |

*Modular Specsheet Suite Synced (`Tracking/Proof_Path_Specsheets/00–05`): All `5` `v3.30-research` tracks (`P0–P2` Lean promotion queue) & `8` new guardrails synced (`0` `.lean` edits in `v3.30-research`).*

---

## 2. Retired Drift Record (`Runs 42 → 50`) — Never Repeat

- **What happened:** Pillars `30–34` (`#160–#168`) and `Run 39B` genuinely hardened ExactFlicker (`Wave 0 = Prefix`, `#024` `x²`-absorber, `R_{pd} = R_d + d(Q_d % p)`, `V_{p,k,r}` P-ven valuation shells, Newton's Shadow Clock, Mirrored FAPA Gram). Starting in `Run 42`, the Legendre track locked onto a narrow centered-pronic rough-count fixture (`R = 278` `HeadRough` integers) with outer bound `|HeadRough| - ∑ cap(q)`. `Run 43` (`R43-BLOCK-W1-01`) caught dead-code Flicker theater, patched AST call liveness, but kept the rough-count outer inequality; `Runs 48A–50` + `Borma R6–R7.9` then piled onto `10M`/`20M` rough-count macroblocks while Goldbach and Twin Primes stopped cooking.
- **Permanent Ban (`R50-DRIFT-RETIRE-HEADROUGH`):** Rough composite-capacity scoreboards (`|HeadRough| - ∑ cap(q)` on `R = 278`, `10M`, `20M`) are retired as primary research goals.
- **Terminology Lock (No Misleading "Quarantined"):**
  - **`Compiled (ℝ/ℂ folder)`** = active, compiled, axiom-audited Lean files in `RiemannHypothesis/Research/` (`414` files) and `Goldbach/AnalyticLegacy/` (`10` files), separated only to keep `ℝ`/`ℂ` out of the pure-`ℕ`/`ℤ`/`ℚ` spine.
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
