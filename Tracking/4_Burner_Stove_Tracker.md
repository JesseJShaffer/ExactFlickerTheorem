# ExactFlickerTheorem — Live 4-Burner Stove Tracker & Anti-Drift Dashboard

**Updated:** `2026-12-10` · **Kernel Baseline:** **`v3.29.0`** (`172` canonical + `834` research [`691` zero-debt, `143` baselined] = **`1,006` Lean files**, `5,192` `AxiomAudit.lean` checks, `0` `omega`, `0` `decide`, `0` overrides; `+7` new `v3.29.0` modules + Round-2 Discharges `B1, B2, B3` + `exactFlickerTheorem_v3_29_0_master_capstone`, `passed=True` under `--strict-mathlib --audit-research`) · **Latest Research Consolidated:** `v3.22-research` through `v3.29-research` ([`v3_29_FourReceiver_SymbolicAssault_Lab`](../research/v3_29_FourReceiver_SymbolicAssault_Lab/notes/v3_29_multibias_lens_synthesis.md))  
**Canonical Instructions:** [`CurrentInstructions-FromJesse.txt`](../CurrentInstructions-FromJesse.txt) · **Master Index:** [`00_Tracking_Index.md`](00_Tracking_Index.md) · **Always-On Rule:** `GEMINI.md §1.6 (EFT-USE-GATE)`

> **Plain-English Purpose:** One short page Jesse can read in 15 seconds to verify that (1) we are actually running **ExactFlickerTheorem** rather than rough-count peer scoreboards, (2) all **4 conjectures** stay on the stove ("backburner = still cooking every ≤ 2 cycles"), and (3) no rotating codenames hide drift.

---

## 1. Live 4-Burner Stove Clock (`Max Allowed Idle = 2 Runs`) — ALL 4 AT `0` (`v3.29.0` Lean Build Sealed)

| Conjecture | Burner Status | Runs Since Last Real **Native EFT** Step | Active Native EFT Engine (`CurrentInstructions-FromJesse.txt`) | Promoted in Lean `v3.29.0` & Sharpened Seam ([`Proof_Path_Specsheets/00–05`](Proof_Path_Specsheets/00_Proof_Path_Index.md)) |
|---|---|---:|---|---|
| **GRH / ERH / Direct RH** | **FRONT BURNER #1 (ZERO BERNSTEIN)** | **`0`** *(`v3.29.0` Lean `W5–W7` + `B1/B2`)* | **GRH/ERH:** `GRH19b` all-`d` Hermite ODE + Laguerre–Mixture + `95`-box `d = 5..10` tail + `GRH31/57b` DH + `#159` `17#` + exact-`ℚ` `V_pole` Weil `L D L^T`; **Direct RH:** Unified `#084+#159` Ring + 2nd-order backward Abel + `#148` squarefree ring | **Lean `v3.29.0` Promoted (`+3` modules + `B2` `< 200 KiB`):** Universal all-`d` `ℤ[X]`/`ℝ[X]` Hermite 3rd-order ODE, `C_0^{cent} = 1` / Tschirnhaus `0.25 d³`, Laguerre–Mixture, `d ≤ 64` ceiling `< 4 d³`; kernel-verified `95`-box `18/18` `d = 5..10` contiguous tail (`B1`) + `182 KiB` polish (`B2`); 2nd-/3rd-order backward Abel, `#148` squarefree ring, exact-`ℚ` `V_pole` `L D L^T` vs. unprojected `(+,+,-)` contrast, & dipole `log H_min` / `2h ≤ log 2` vanishing. **Seam:** Inter-block `q`-coherence on `T_Abel` & lone `D_exc` |
| **Legendre** | **FRONT BURNER #2 (100% DETERMINISTIC)** | **`0`** *(`v3.29.0` Lean `W1–W2` + `B3`)* | `#084` cross-multiplied wall + `16-M3` `C_3` + Golden-Ratio `(2c-odd)` + prime-free `K_q = 2` + `2k ≤ m` multi-shell + `W_b = 4` `self-QR + #163 + B_4` Burau | **Lean `v3.29.0` Promoted (`+2` modules + `B3`):** **5-line Golden-Ratio `(2c-odd)` theorem** (`4m² ≥ 5N² + 4N + 4`, `100%` of `Pure_P2_mid` `∀ N ≥ 2`, `≤ 1` odd transition lock), AM-GM `17-M3` tautology + non-tautological `rho_shell`, faithful `B_4` `#049` Burau `0`-mask monotonicity & disjoint `(c_1+tail)` matching/Kőnig bounds, and **unconditional `[1, 434]` `#172` relay closure (`B3`, `733` primes)**. **Seam (`B2-OPEN`):** 2D bundled discrepancy `|Pure_P2_mid - A_strip_mid|` (`0.20%` of budget at `1M`) or symbolic `B_4` `W_b = 4` ceiling |
| **Twin Primes** | **FRONT BURNER #3 (HEAVY QUASI-HARMONIC)** | **`0`** *(`v3.29.0` Lean `W4`)* | Progressive `(p_n, p_{n+1}²)` frame + `M1–M4` quasi-harmonic + `±6⁻¹ mod p` automaton + Mod-5/35/210 extinction + `Φ_β(θ)` + `#052` Palm + `16-M3` `w_orth` CRT repulsion | **Lean `v3.29.0` Promoted (`+1` module, `42/42` zero-debt):** Exact 1-step BBGKY `N_3 → +(6/(p-2)) N_4` & linear lag-2 identities, time-reversal weighted CS & fiber variance-splitting, unconditional `#049` linear-limit `τ_obs(0+) ≤ R_n - 1 < 1`, `63/125` Mod-35 4-pt extinction, & exact `16-M3` `w_orth` (`-4/q²`, `q ≥ 5`) + 4-pt CRT repulsion (`1 - 4/(q - 6)² < 1`, `q ≥ 11`). **Seam (`TWIN-SEAM-C`):** All-order `#052` Palm / `16-M3` `w_orth` CRT negative association on `θ ≤ 0.65` past 1+2-gap BBGKY |
| **Goldbach** | **ACTIVE — ON STOVE (3 MUR / 6 RAILS)** | **`0`** *(`v3.29.0` Lean `W3`)* | 3 MUR (`A1–A3`) + `5/6`-rail square immunity + `J1` `E ↦ E + 12` + `#069` K-orial Fubini + `A.7` Extremis `L_cd = 0` + **`#169` Extremis Weighted-Gram pure-`ℚ` CS receiver** + Signed OMC Telescope | **Lean `v3.29.0` Promoted (`+1` module):** Exact Extremis `#169` `G_{0,0}` identity, `gpf_dbl_ext`-safe conservation + `9,740,646` (`x = 6,247`) witness, **pointwise `K = 1` pure-`ℚ` `#169` Weighted-Gram CS receiver (`⇒ W_ext ≥ 1`)** wired into `#113`, and exact 4-band pure-`ℚ` Signed OMC Telescope. **Seam (`GB-SEAM-KAPPA`):** Pointwise `E_{169,w} < 0.87177` (or `κ_U^{ext} < 2.4427`) beyond single-`E` Large Sieve (`Q² = E ≫ E^{2/3}`) |

*Modular Specsheet Suite Synced (`Tracking/Proof_Path_Specsheets/00–05`): All `7` new `v3.29.0` Lean modules + `B1/B2/B3` discharges + `exactFlickerTheorem_v3_29_0_master_capstone` promoted into Tier A.*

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
