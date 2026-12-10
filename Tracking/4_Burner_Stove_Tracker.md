# ExactFlickerTheorem — Live 4-Burner Stove Tracker & Anti-Drift Dashboard

**Updated:** `2026-12-10` · **Kernel Baseline:** **`v3.28.0`** (`172` canonical + `827` research [`684` zero-debt, `143` baselined] = **`999` Lean files**, `5,160` `AxiomAudit.lean` checks, `0` `omega`, `0` `decide`, `0` overrides; `17` new `v3.28.0` modules + `ExactFlickerFrameworkV4MasterCapstone.lean`, `passed=True` under `--strict-mathlib --audit-research`) · **Latest Research Consolidated:** `v3.22-research` through `v3.27-research` + `45-M2b` + Run 50 + Hardening Specsheets #1 & #2  
**Canonical Instructions:** [`CurrentInstructions-FromJesse.txt`](../CurrentInstructions-FromJesse.txt) · **Master Index:** [`00_Tracking_Index.md`](00_Tracking_Index.md) · **Always-On Rule:** `GEMINI.md §1.6 (EFT-USE-GATE)`

> **Plain-English Purpose:** One short page Jesse can read in 15 seconds to verify that (1) we are actually running **ExactFlickerTheorem** rather than rough-count peer scoreboards, (2) all **4 conjectures** stay on the stove ("backburner = still cooking every ≤ 2 cycles"), and (3) no rotating codenames hide drift.

---

## 1. Live 4-Burner Stove Clock (`Max Allowed Idle = 2 Runs`) — ALL 4 AT `0` (`v3.28.0` Lean Build Sealed)

| Conjecture | Burner Status | Runs Since Last Real **Native EFT** Step | Active Native EFT Engine (`CurrentInstructions-FromJesse.txt`) | Promoted in Lean `v3.28.0` & Sharpened Seam ([`Proof_Path_Specsheets/00–05`](Proof_Path_Specsheets/00_Proof_Path_Index.md)) |
|---|---|---:|---|---|
| **GRH / ERH / Direct RH** | **FRONT BURNER #1 (ZERO BERNSTEIN)** | **`0`** *(`v3.28.0` Lean `#12–#17`)* | **GRH/ERH:** `GRH19b` canonical `δ_1` + pure-int IVT box engine + `GRH31/57a/57b` Deuring–Heilbronn + `#159` `17#` 6-sector + Weil B-spline `L D L^T`; **Direct RH:** Unified `#084+#159` Abel–Saddle Ring + `#085` `2σ - 1` + `X_strict = k(k+1)` | **Lean `v3.28.0` Promoted (`6` modules):** `GRH19b` canonical `δ_1` cancellation, log-space Laplace, pure-int IVT box engine, `H_5..H_10` perturbation balls & `18/18` `T2` Pass-2 cubic-tail receivers; `GRH57b` **`1,466.89×` `K*(D)` boost** (`∀ D ≥ 4, D ≠ D_exc`); universal Euler-ratio invariance & 6-sector Sector-C dominance; Direct RH Unified `#084+#159` Ring, `X_strict = k(k+1)`, `O(√X)` Cauchy–Lorentzian, `!0` Abel–Mertens & `#148` Quarter-Turn lock; `#085` height-invariant `2σ - 1`, `SL(2, ℝ)` Beltrami, `fLog/pLog` real parallax & `C^6` Boole Peano; cubic B-spline `sinc^4` + exact-`ℚ` `L D L^T` lift + quartet `4(2β - 1)²`. **Seam:** Coherent cancellation on `ζ`-free `T_Abel` & lone `D_exc` |
| **Legendre** | **FRONT BURNER #2 (100% DETERMINISTIC)** | **`0`** *(`v3.28.0` Lean `#6–#7` + `RW-1..4`)* | `#084` cross-multiplied wall + `16-M3` `C_3` + prime-free `K_q = 2` + `2k ≤ m` multi-shell + universal `self-QR` + `#172` live wave | **Lean `v3.28.0` Promoted (`2` modules + `RW-1..4`):** Exact cross-multiplied `#084` wall `hi·(q - 1) ≤ N²·q ↔ q ≤ N/2 + 1`, `K_max ≤ C_3 ∀ N ≥ 2`, prime-free 1-line `K_q = 2` bound (`Pure_P2(q) ≤ #{odd u ∈ I_q}`), `2k ≤ m` multi-shell injectivity (`m = 12, k = 6`; `m = 30, k = 15`), `z = √N` dual razor, `17-M3` Fuss–Catalan contraction, universal `self-QR` edge-cut (`q ∣ (N² + a) ⇒ -a ∈ QR(q)`), `v3.26-GUARD-02` `≥ 4`-wave non-singleton guard, `#172` `D_□ = 1` & contiguous relay. **Seam (`B2-OPEN`):** Symbolic bound on `Pure_P2_mid` or localized `W_b = 4` `self-QR + #163` capacity |
| **Twin Primes** | **FRONT BURNER #3 (HEAVY QUASI-HARMONIC)** | **`0`** *(`v3.28.0` Lean `#8–#9`)* | Progressive ownership frame `(p_n, p_{n+1}²)` + `M1–M4` quasi-harmonic + `±6⁻¹ mod p` 2-state automaton + Mod-5/210 extinction + 5-line `Φ_β(θ)` super-solution | **Lean `v3.28.0` Promoted (`2` modules):** Progressive ownership frame zero-external-obstruction, `M1–M4` quasi-harmonic non-obstruction (`W_twin + δ_min⁻¹ < 7 W_twin`), `±6⁻¹ mod p` 2-state automaton (`a_p, b_p` spans, `L_j ∩ R_j = ∅`), Mod-5 hard-core & `Mod-5 × Mod-7` (`mod 210`) multi-order arc extinction, `#049` deficit cascade, `HM2` Tier-1 `R_span < 1` exact identity, **5-line `Φ_β(θ)` discrete super-solution**, `T1` restoring drag, and uniform-`λ` `#118` closure receiver (weakening `Cov ≤ 0` to any constant `Cov ≤ +β(M - 1)²`). **Seam (`TWIN-SEAM-C`):** Uniform `∀ λ ∈ [0, θ_0/μ_n]` `O(1)` tilted lag-2 bound `τ_obs ≤ β(1 + β(M - 1))` |
| **Goldbach** | **ACTIVE — ON STOVE (3 MUR / 6 RAILS)** | **`0`** *(`v3.28.0` Lean `#10–#11`)* | 3 MUR arrangements (`A1–A3`) + `5/6`-rail square immunity + `J1` `E ↦ E + 12` & `#069` K-orial Fubini + Zone-2 extinction + clamped `ρ_eff` + `A.7` Extremis `L_cd = 0` sliver | **Lean `v3.28.0` Promoted (`2` modules):** 3 shared MUR arrangements (`A1–A3`) across 6 even rails, `5/6`-rail square immunity + `E_R8` square cap, `P_5# = 2310` exact self-clearing, `J1` `E ↦ E + 12` zero-persistence & K-orial Fubini, `#084` bilateral disjointness, Zone-2 lower extinction (`Q_q < 2q ⇒ L_z2 = 0`), `#169` rank-1 `S_c` Gram, clamped `ρ_eff = min(ρ, 1)` 2D box monotonicity, and **`A.7` Extremis `L_cd = 0` sliver (`p_0² ≤ E/2 ∀ E ≥ 50` via Bertrand → unconditional `Bdry_ext == 0`, `+144%` single-arm margin)**. **Seam (`GB-SEAM-KAPPA`):** Single-arm `κ_U^{ext} < 2.4427` on Extremis (or `κ < 1.4260` on `S_c`) |

*Modular Specsheet Suite Synced (`Tracking/Proof_Path_Specsheets/00–05`): All `17` new `v3.28.0` Lean modules + `ExactFlickerFrameworkV4MasterCapstone.lean` (`RW-1..RW-4` + all 4 conjectures + PrimeGaps) promoted into Tier A.*

---

## 2. Retired Drift Record (`Runs 42 → 50`) — Never Repeat

- **What happened:** Pillars `30–34` (`#160–#168`) and `Run 39B` genuinely hardened ExactFlicker (`Wave 0 = Prefix`, `#024` `x²`-absorber, `R_{pd} = R_d + d(Q_d % p)`, `V_{p,k,r}` P-ven valuation shells, Newton's Shadow Clock, Mirrored FAPA Gram). Starting in `Run 42`, the Legendre track locked onto a narrow centered-pronic rough-count fixture (`R = 278` `HeadRough` integers) with outer bound `|HeadRough| - ∑ cap(q)`. `Run 43` (`R43-BLOCK-W1-01`) caught dead-code Flicker theater, patched AST call liveness, but kept the rough-count outer inequality; `Runs 48A–50` + `Borma R6–R7.9` then piled onto `10M`/`20M` rough-count macroblocks while Goldbach and Twin Primes stopped cooking.
- **Permanent Ban (`R50-DRIFT-RETIRE-HEADROUGH`):** Rough composite-capacity scoreboards (`|HeadRough| - ∑ cap(q)` on `R = 278`, `10M`, `20M`) are retired as primary research goals.
- **Terminology Lock (No Misleading "Quarantined"):**
  - **`Compiled (ℝ/ℂ folder)`** = active, compiled, axiom-audited Lean files in `RiemannHypothesis/Research/` (`411` files) and `Goldbach/AnalyticLegacy/` (`10` files), separated only to keep `ℝ`/`ℂ` out of the pure-`ℕ`/`ℤ`/`ℚ` spine.
  - **`Hard-Blocked (bug)`** = permanently excluded broken legacy detours (`Archive/Legacy_Kernel_Triage_And_Snapshots/ES_Zeros_Allow_And_Quarantine_Ledger.md` Tier 3 + `Skill G8`).
  - **`Deferred`** = explicitly postponed Lean promotion (`45-M2b` is now **Promoted in `v3.28.0`** via `Crescent085PencilBeltramiHNFAndFLogBooleBridge.lean`; zero deferred items remain).
  - **`Off-Stove`** = neglected research tracks that must return to active rotation (all 4 currently **ON STOVE, clock = `0`** after `v3.28.0`).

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
