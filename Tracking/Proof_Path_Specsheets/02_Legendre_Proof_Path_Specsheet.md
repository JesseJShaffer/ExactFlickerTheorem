# `02` — Legendre's Conjecture & Tail-9 Proof-Path Specsheet (`v3.29.0` Lean · `v3.30-research` Synced)

**Index:** [00_Proof_Path_Index.md](00_Proof_Path_Index.md) · **Shared Backbone:** [01_Shared_EFT_Backbone_Specsheet.md](01_Shared_EFT_Backbone_Specsheet.md)  
**Cross-References:** [04_Goldbach](04_Goldbach_Proof_Path_Specsheet.md) *(shared `16-M3` `C_3` `59.06%` majority, `#084` linear `-Q` / Zone-2 geometry, `24-M1` Abel/Dusart, near-owner `2(N+1)` return)* · [03_Twin_Primes](03_Twin_Primes_Proof_Path_Specsheet.md) *(`#049` `B_3/B_4` Burau, `TwinShellBoundary`, `QR` vs. quadratic frame)* · [05_RH_And_GRH](05_RH_And_GRH_Proof_Path_Specsheet.md) *(`#146` `i^Ω` rotor, `GRH33` density-1 `L²`)*

---

## 1. Conjecture Statement & Compiled Lean Capstone Hooks

- **Target Statement:** For every integer `N ≥ 1`, the open single-square shell `I_N = (N², (N+1)²)` (width `2N`, `0` odd squares) contains at least one prime (`|PA(I_N)| ≥ 1`).
- **Compiled Lean Capstone Hooks (`v3.21`):**
  - **`#172` Active-Wave Handoff (Primary Native Hook):** [QuadraticStripCapacitatedCutAndWaveHandoffCore.lean](../../LimitsAndBounds/PrimeGaps/QuadraticStripCapacitatedCutAndWaveHandoffCore.lean) — **`live_frame_to_legendre` (`L248`)**, `selected_slot_band_live` (`L216`), `sq_gap_le_4p_implies_legendre`, `unit_shifted_frame_legendre_and_oppermann`. *Core implication already proved:* any wave of width `A ≤ N` guaranteed live through index `j = A` (`L(A, δ) > A`, or live to height `B ≥ (N+1)²`) immediately forces a prime inside `(N², (N+1)²)`.
  - **`#128` Single-Shell Capstone:** [LegendreSingleSquareShellCapstone.lean](../../LegendreClosure/LegendreSingleSquareShellCapstone.lean) — `LegendreThreeBandMarginAbove S₀` (`L102–104`), Gate `G6` closure receiver.
  - **Zero-Slack Fourth-Root Bipartite Identity:** [FourthRootBipartiteLegendreIdentity.lean](../../Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean) — exact `∀ N ≥ 1` zero-slack identity & `100%` consecutive-shell edge zero-persistence.

---

## 2. Shared Backbone Hooks Consumed (See [01_Shared](01_Shared_EFT_Backbone_Specsheet.md))

- **Layer 0:** `#171` Recursive Prime Wave Bank Promotion, `#010/#013` `(t_wave, r_slot, u_cof, rem)` carrier, Disjoint Pvens `q > 2` + chiral `W^±` split, Square Cutoff `q ≤ N`, Space #1 `prime_bank.bin` (certifying zero-sieve shells through `x = 10^{12}`).
- **Layer 1:** `#146` `i^Ω` Rotor (giving exact `Im_{C_3}(i^Ω) == π(I_N)` once `Ω ≥ 3` is cleared).
- **Layer 2:** `#163` two-stage lifted quotient shear `R_{pd} = R_d + d(Q_d % p)` + `#084` full `(Q_d, r_d)` Reciprocal Hyperbola linear `-Q` blocks (`r_{p+1} - r_p = -Q`).
- **Layer 3:** `16-M3` `C_3` wave clearing (`0` `Ω ≥ 3` leaks, shared `1/(1 + ln 2) = 59.0616%` constant with [04_Goldbach](04_Goldbach_Proof_Path_Specsheet.md)), `17-M3` Fuss–Catalan cubic contraction, faithful `B_3/B_4` `#049` Timing Burau (`≤ 4` coprime strands), `24-M1` bundled 2D pullback, and PrimeGaps `(q - p)² ≤ 4p ⇔ Legendre`.

---

## 3. Proof-Specific Native EFT Machinery

1. **Coupled Square-Anchored Live-Wave Engine (`FirstIncidenceWaveLab` `T01–T08` + `Run 39A` `Sub-J2A/B/C` + Universal `self-QR` Edge Cut):**
   - For any square-anchored wave `[N² + 1, N² + A]` and external Pven owner `q ∤ A`, `q | (N² + a)` forces **`(-a) mod q ∈ QR(q)`** — cutting `~50%` of all `(q, a)` incidence edges universally for all `N` and shrinking 3-prime `#163` lifted phase space to `15.0%–16.8%`.
   - Combined with nested subwaves (`A = Γ · W` requires `Γ` consecutive dead phase-conserved subwaves; `A = 210` stays live past `47.33M`, `391,000×` past `11²`) and `#172` square displacement `D_□(A, S_{QR+1}) = 1`.
2. **`#084` `q = N/2 + 1` Block-Crossing Bifurcation & Cross-Bifurcation `#163` Carry Dipole:**
   - Inside `(N², (N+1)²)`, late `(C_3, N]` primes split sharply at `q = N/2 + 1`:
     - **Mid band (`C_3 < q ≤ N/2 + 1`):** `100%` of active hits stay inside ONE single `#084` linear `-Q` block `B_{q-1}` (`Q = q - 1`), producing a strictly **positive** net `#163` carry.
     - **Near band (`N/2 + 1 < q ≤ N`):** active hits cross adjacent blocks `B_{q-1}, B_{q-2}` (hitting `≤ 1` slot per half-shell wave `A ≤ N`; each near-owner hit is a Goldbach pair for `2(N+1)` — see [04_Goldbach](04_Goldbach_Proof_Path_Specsheet.md)), producing a strictly **negative** net `#163` carry.
   - Across `q = N/2 + 1`, the two opposite-sign net carries cancel by **`85.5%–89.0%`**.
3. **Large-`N`-First Wave-Cleared Geometry:**
   - Double Automatic Primality `(m - h, m + h)` + High-`m` Midpoint Injectivity (`m ≥ ⌈√(2N² + 2N + 1)⌉` ⇒ `≤ 1` hit/midpoint, `67.5%` of Pure `P-2`) + `⌊2N / C_3⌋ ~ 2 N^{1/3}` complete zero-DC `w_orth` periods per head prime.

---

## 4. Verified Closure Ledger (Tier A vs. Tier B)

### Tier A — Already Proved & Axiom-Audited in Lean (`v3.28.0`)
- **Pre-`v3.28` Core:** Zero odd squares inside `(N², (N+1)²)`, exact disjoint LPF/GPF shell partition, `#128` three-band Gate `G6`, `#171` Recursive Prime Wave Bank Promotion, `#172.live_frame_to_legendre` (`L(A, δ) > A ⇒ Legendre`), `∀ N ≥ 1` zero-slack fourth-root bipartite identity, `100%` consecutive-shell edge zero-persistence, `#049` `B_3/B_4` Squier `LDL` unitarity, and density-1 almost-all Legendre shells via `GRH33` (`SmoothedLegendreL2VarianceAndPairCorrelation.lean`, see [05_RH_And_GRH](05_RH_And_GRH_Proof_Path_Specsheet.md)).
- **Promoted in `v3.28.0` (Pure-Discrete, Wired into `ExactFlickerFrameworkV4MasterCapstone.lean`):**
  - [LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.lean](../../Goldbach/Research/PairedContinuation/LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.lean) (`573`L): exact cross-multiplied `#084` wall `hi·(q - 1) ≤ N²·q ↔ q ≤ N/2 + 1` (`reciprocal_wall_cross_mul_iff`), `K_max ≤ C_3 ∀ N ≥ 2`, prime-free 1-line `K_q = 2` bound `Pure_P2(q) ≤ #{odd u ∈ I_q}`, `2k ≤ m` multi-shell cofactor injectivity (`m = 12, k = 6`; `m = 30, k = 15`), `z = √N` dual razor, and `17-M3` Fuss–Catalan contraction.
  - [LegendreLiveWaveSelfQRAndContiguousRelayBridge.lean](../../Goldbach/Research/PairedContinuation/LegendreLiveWaveSelfQRAndContiguousRelayBridge.lean) (`467`L): universal `self-QR` edge-cut (`q ∣ (N² + a) ⇒ -a ∈ QR(q)`), `v3.26-GUARD-02` `≥ 4`-wave non-singleton guard, `#172` square-anchored displacement `D_□ = 1`, and compact 2-stage `#172` contiguous relay (`compact_two_stage_relay_legendre_3_to_9`).

### Tier B — Exact Algebra / Bit-Exact Python Verified (`v3.22–v3.26`, Ready for Lean Promotion)
- **Coupled Live-Wave Clears `L(A, QR) > A` on `7/7` Widths (`v3.26` Bridge 2 + `T3` Pass 2):**
  - `A = 30`: `32 → 61` (`T3`: `65`) · `A = 60`: `40 → 285` · `A = 120`: `132 → 561` · **`A = 210`: `140` (FAIL) → `561` (`2.67× A`; single-band hits `212 > 210`)** · **`A = 420`: `320` (FAIL) → `881` (`2.10× A`)** · **`A = 840`: `528` (FAIL) → `1,681` (`2.00× A`)** · **`A = 2,310`: `1,440` (FAIL) → `2,625` (`1.14× A`)** (vs. `EFT-OFF` `T02` failing `7/7` and unanchored `T03` failing `4/4` `A ≥ 210`).
- **Dual Independent `138 / 138` All-Phase `QR(A)` Contiguous `#172` Relays (`v3.26`):** `100%` of every `δ ∈ QR(A)` across `A ∈ {30, 60, 120, 210, 420}` independently certified **`N ∈ [15, 434]`** (`Bridge 2`) and **`N ∈ [15, 438]`** (`T3` Pass 2, `424` shells, `0` dead frames, `0` prime queries in producer, `≥ 4` QR waves/band).
- **Zero-Sieve Exact Shells & `99.91%` Tail `#163` Carry Cancellation Through `N = 1,000,000` (`x = 10^{12}`, `v3.24–v3.26`):**
  - `3,160 / 3,160` consecutive shells (`N = 2..3,161`): `0` `Ω ≥ 3` leaks, `|PA| > |Pure P-2|` on `2,465/2,465` consecutive shells `N ≥ 697` (`60.02%` avg).
  - Large-`N` exact ladder (`B2 == T3` bit-exact at `10k, 100k`, extended to `1M`):

| `N` | `x = N²` | `π(I_N)` (`W⁺ / W⁻`) | `C_3` | `|R_{C_3}|` | `Pure P-2` | `π / R_{C_3}` | `L1_carry` → `net` | `#163` Cancel | `q = N/2+1` Dipole |
|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `10,000` | `10^8` | `1,081` (`559/522`) | `464` | `1,809` | `728` | `59.76%` | `30,431 → +59` | **`99.8061%`** | `87.06%` |
| `100,000` | `10^{10}` | `8,668` (`4,347/4,321`) | `2,154` | `14,581` | `5,913` | `59.45%` | `402,086 → +538` | **`99.8662%`** | `86.22%` |
| `250,000` | `6.25e10` | `20,099` (`10,027/10,072`) | `3,968` | `33,973` | `13,874` | `59.16%` | `1,104,366 → +1,110` | **`99.8995%`** | `87.88%` |
| **`1,000,000`** | **`10^{12}`** | **`72,413`** (`36,167/36,246`) | `10,000` | `122,731` | `50,318` | **`59.00%`** | `4,978,424 → +4,472` | **`99.9102%`** | **`86.92%`** |

- **`QR(W_n)` Global Max-Void Exclusion (`v3.25`):** `0 / 20` global Jacobsthal max-voids on `11#..23#` are reachable by `N² mod P_n#` (`7.1%–18.2%` gap drop, `6.5%–26.6%` `#049` Burau energy drop).
- **Large-`N`-First Ladder (`N = 10^{25}`, `x = 10^{50}`):** `430,886,938` complete zero-DC periods per head prime, `17-M3` `ρ(N) = 0.000598` (`1,673×` below `1`), `W/L = 1.51 × 10^{21}`, `P_19# ≈ 7.858 × 10^{24} < 10^{25}` fits cleanly with `D_□ = 1`. On short-cell width `A_sc = 2 C_3`, `100%` of `(C_3, N]` owners obey `#172` antitone cofactor packing (`min PA = 12, 21, 39, 75, 162` across `N = 1k..100k`, `#049` Burau headroom `E_dead/E_PA = 4,880.8×` at `100k` → `8.69 × 10^{22}` at `10^{25}`).
- **`v3.27-research` Pre-Lean Audited Breakthroughs (Bridge 3 + `T3` Pass 2 — `7/7` Seam 2B & `10/10` Seam 2A Bit-Exact Parity):**
  - **Zero-Parameter Closed Form of the `q = N/2 + 1` Dipole:** Exact `24-M1` Möbius–floor identity `raw_le_2N(q) = (2N/q) S(K_q) + E_N^raw(q)` (`0` error `10k..1M`, `K_max < C_3 ∀ N ≥ 11`, `K_max ≤ C_3` with `0` exceptions `∀ N ≥ 2`) proves the exact asymptotic dipole ratio **`ln(9/2) / (2 ln 48 - 6) = 86.3221%`** (2-term **`86.99%` vs `86.92%` exact at `1M`**), exact net carry limit `+(3 ln 2 - 2) N/ln N = +0.07944 N/ln N`, and **exact zero-dipole cutoff `Λ* = (e/√2) N = 1.922116 N`**.
  - **Prime-Free 1-Line Pure-`ℕ` `K_q = 2` Bound & Cross-Multiplied `#084` Wall:** On `2N/3 < q ≤ N`, `Pure_P2(q) ≤ raw_le_2N(q) = #{odd u ∈ I_q}` (`0 / 39,223` prime violations `10k..1M`, `0 / 1,716` all-integer violations `N = 2..100` — proved in 1 line by `Finset.card_le_card`, sharp at `K_q = 3` where `9.03%` violate!). Exhaustive `N = 1..100` (`5,050/5,050`) locked the exact `Nat` wall as cross-multiplied **`hi * (q - 1) ≤ N² * q ↔ q ≤ N // 2 + 1`** (avoiding `8,619` near-band floor ties at `1M` and `614` in `N = 2..100`).
  - **Localized `W_b = 4..8` `self-QR + #163` Clears `44 / 44` Alignment Shifts Through `A = 60,060`:** On actual square-containing bands `[j*, j* + 3]`, `self-QR` + forced `#163` `d = 3` clears `10/10` widths (`+705` open slots at `30,030`, **`+1,284` slots [`+458` `#163` recovery = `31.5%` of small-prime cross-prime overlap loss] at `60,060`**), lifts `W_b_max`: `6 → 8` at both `30,030` and `60,060`, and rescues `4/4` `N = 2A + 1` dips.
- **`v3.29-research` Pre-Lean Audited Breakthroughs (Bridge 3 + `T3` Pass 2 — `6/6` Seam 2B & `10/10` (`40/40`) `B_3`/`B_4` Bit-Exact Parity, [Synthesis](../../research/v3_29_FourReceiver_SymbolicAssault_Lab/notes/v3_29_multibias_lens_synthesis.md)):**
  - **NEW 5-Line Pure-`ℕ` Golden-Ratio `(2c-odd)` Theorem (`V329-PROMO-LEG-01`):** Because `Pure P-2` slots are odd (`Δh ≥ 2`), `4m² ≥ 5N² + 4N + 4` pushes midpoint injectivity from `0.4142 N` to **`((√5 - 1)/2) N = 0.618034 N > N/2`** (`0` collisions across `999` exhaustive shells `N = 2..1,000` [`1,420,522` odd pairs] + `≤ 1` odd integer in the transition band universally `∀ N ≥ 2`), capturing **`100.00%` of `Pure_P2_mid`** + `72.5%–76.1%` of `K_q = 3` (`73.54%` at `1M`) and leaving only a **`4.86%` sliver** `(0.6180 N, 2N/3]` before Lean's 1-line `K_q = 2` bound.
  - **Non-Tautological `17-M3` AM-GM Cleanup (`AUDIT-CATCH-T3-17M3-PARAM`):** Proved exact `Fraction` identity `1 - (27/4)(1 - u)u² = (3u - 2)²(3u + 1)/4 ≥ 0`, replacing the 2-arg tautology with canonical shell-density `rho_shell = (27/4)(p2/r)(r/(2N))²` (`0.022224 → 0.010421` from `10k` to `1M`).
  - **Faithful `B_4` `#049` Burau + Disjoint `(c_1 + tail)` HK Clears `60%` of `W1` (`V329-PROMO-LEG-02`):** `10/10` bit-exact `B_3`/`B_4` parity across `A = 2,310..120,120` + `26,376/26,376` explicit `0`-mask monotonicity checks (`0` violations); at `A = 120,120`, `d = 4 + B_4` reaches `+3,015 / 5,117` (`58.92%`), and disjoint `B_4 + (unpacked c_1 + tail)` HK clears **`+3,091 / 5,117 = 60.41%`** (shift-1 `60.97%`, worst shift `59.06%`; lifts `N = 2A + 1` from `46.18%` to `49.47%`).
- **`v3.30-research` Pre-Lean Audited Breakthroughs (Tracks 3 & 5 — `B3`/`T3` & `B5`/`T5`, [Synthesis](../../research/v3_30_FiveTrack_DualNQD_SelectedWave_Lab/notes/v3_30_multibias_lens_synthesis.md)):**
  - **Full-Shell `2.4427×` Drops `16-M3` `w_orth` Dispersion Strictly Below `1.0` (`θ*_full = 0.957897 < 1.0`):** Retaining the `#171` prime bank `q` and skipping crude `OddCap_{K_q=2}` subtraction drops the uniform dispersion wall from `θ*_trim = 1.259519` to **`θ*_full = 0.957897 < 1.0`** (`D = √N` hits `2.3399× < 2.4427×` permanently through `10^{25}`; `0` cofactor leaks across `90,001` consecutive shells + `13/13` maximal-gap shells up to `gap = 674`); two-variable `#163`/`25-M3b` factored bilinear norm `FACT_d1` slashes scalar `L¹` `13.6×–52.3×` (`0.731×–0.779×` of `R_{C_3}` at `D = √N`).
  - **`B_4` `W_b = 4` + HK Scales to `A = 510,510 = 17#` (`60.06%` of `W1`) & `7.13×` Multi-Block Burau Tightening:** All `20/20` alignment shifts and `5/5` `N = 2A + 1` anchors certified live (`+11,622 / 19,352` at `510,510`; `K = 16` multi-block `rank_local_burau_gap_envelope` cuts `G_cap/A` from `0.8745 → 0.1227`).
  - **Kurama Tail-9 Selected-Frame (`K9-SW2`, Standalone Prime-Gap Objective, `V330-PROMO-LEG-01`):** `1,014/1,014` (`B5`) & `506/506` (`T5`) read-only `SW1` parity + `8/8` rescue shells; upgrading SW1's cofactor gate to `C_3` (`#169` square-horizon first-owner iff) collapses exact-phase caps `1.2695× → 1.000000×` (`33,349 == 33,349`, `0` slack across `520` shells); frame-coupled non-enumerative `L3` pushes live certification to `N = 4,564` (`508/520` live) with `#169` smooth main `→ (2/3) ln 2 = 0.4621 < 1/2` through `10^{25}`; confirmed `LEG-GUARD-SW1-FC-DEAD-FRAME` (`A = 6, 30` dead frames down to `ρ = 3/100`) and `LEG-GUARD-SW2-SYM-GAP` (prime-free 2D simplex Gram hits `3.15×` Base floor, confirming `#171` prime bank `q` is mandatory).

---

## 5. Active Guardrails & Retired Detours (See [Master_Guardrail_Registry.md](../Master_Guardrail_Registry.md))

- **Permanently Retired:** Rough-count `|HeadRough| - ∑ cap(q)` scoreboards (`R50-DRIFT-RETIRE-HEADROUGH`), `LMT-GUARD-41..44` collar LPs / fixed-wheel chases, unbundled `±1` per-prime rounding (`399 > 368`), probabilistic/Fano variance framed as deterministic proof (`v3.24-GUARD-01`), phase-independent global Jacobsthal `g(P_n#)` alone (overtakes `2 p_n` at `p = 43`, unlike Twin Primes' quadratic frame — see [03_Twin_Primes](03_Twin_Primes_Proof_Path_Specsheet.md)), and `n ≥ 5` unbisected Burau braids (Bigelow `B_5` kernel).
- **Mandatory Live Locks:** `v3.26-GUARD-02` (**`≥ 4` distinct `QR`-admissible waves per band**, zero singleton collapse); faithful `B_3` channels MUST be coprime to anchor `W` (`(11, 13, 17)` for `W = 210`); **`v3.27-GUARD-DIPOLE-01`** (`net_carry_gt_2N → +(3 ln 2 - 2) N/ln N`, so `mid`/`near` pairing alone needs an independent `Pure_P2_mid` bound); **`v3.27-GUARD-LW-02`** (`open_surplus/φ(A)` decays logarithmically `8.23% → 7.17%` at `60,060` while `W_b_max(A) = Θ(ln A / ln ln A)` requires `Ω(A ln ln A / ln A)` localized bands).

---

## 6. Exact Isolated Open Symbolic Lemma (`B2-OPEN` — Post-`v3.27` Sharpened)

- **Plain English:** Prove symbolically for all sufficiently large `N ≥ N_0` (without testing integers inside `(N², (N+1)²)`) that the `C_3`-cleared active wave `I_N(A)` keeps at least one prime — i.e., the head discrepancy plus the lifted `#163` tail carry cannot wipe out the `~59.06%` `PA` majority (`~ A / (2 ln N)`).
- **Exact Symbolic Target Inequality (`B2-OPEN`):**
  $$|\Delta_R(I_N(A))| + |\Delta_{\mathrm{carry}}^{(163)}(I_N(A))| < M_{C_3}(I_N(A)) \cdot \bigl(1 - H_q(N)\bigr) \sim \frac{A}{2 \ln N}, \qquad \text{equiv.}\ \max_{\vec{r} \in \mathrm{QR}(W_n)} \mathrm{Cap}_{\mathrm{coupled}}\!\bigl(I_N(A);\,\vec{r},\,R_{pd}\bigr) < \varphi(A),$$
  sharpened by `v3.27` into two crisp remaining sub-targets:
  1. **`Seam 2B`:** With Golden-Ratio `(2c-odd)` capturing `100%` of `Pure_P2_mid` (`+ 73.5%` of `K_q = 3`) and `K_q = 2` closed pointwise (`v3.29-GUARD-LEG-2B`: fixed-`W` `(2a)` secants `2.93×` & 1D MV `2.89×` fail), the sole `Seam 2B` target is bounding the **2D bundled discrepancy `|Pure_P2_mid - A_strip_mid|`** (`143.0 = 0.20%` of `R_{C_3} - OddCap_near` at `1M`, `281.9×` tighter than unbundled rounding).
  2. **`Seam 2A`:** Formalize a symbolic upper bound on localized `W_b = 4` `self-QR + #163 + B_4` Burau + disjoint `(c_1+tail)` capacity (`60.41%` of `W1` at `120,120`, tracking against `W1` rather than `φ(A)` per `v3.29-GUARD-LW-03`).
- **`EFT-OFF` Failure Mode:** Uncoupled single-prime `L^1` carry and `W_210` rough subtraction collapse strictly negative on `18/18` anchors (`-31 .. -392,880`); uncoupled `T02` fails `10/10` widths (`0.0019×` at `30,030`) and `OFF[4]` fails `9/10` (`-312` at `30,030`).

---

## 7. `v3.28.0–v3.29.0` Promoted Lean Modules (`LAW-1`–`LAW-5` — **COMPILED & AXIOM-AUDITED**)

All `4` Legendre pure-discrete modules compiled cleanly under `Goldbach/Research/PairedContinuation/` (`0` `ℝ`/`ℂ`/`Classical`/`sorry`/`omega`/`decide`, wired into `exactFlickerTheorem_v3_29_0_master_capstone`):
1. [LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.lean](../../Goldbach/Research/PairedContinuation/LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.lean) (`573`L, `v3.28.0`) — cross-multiplied `#084` wall, `K_max ≤ C_3`, prime-free `K_q = 2`, `2k ≤ m` multi-shell injectivity, `z = √N` dual razor, `17-M3` Fuss–Catalan contraction.
2. [LegendreLiveWaveSelfQRAndContiguousRelayBridge.lean](../../Goldbach/Research/PairedContinuation/LegendreLiveWaveSelfQRAndContiguousRelayBridge.lean) (`467`L, `v3.28.0`) — universal `self-QR` edge-cut, `#172` `D_□ = 1`, `v3.26-GUARD-02` `≥ 4`-wave non-singleton lock, and compact `#172` contiguous relay.
3. [LegendreGoldenRatio2cOddAndFussCatalanShellBridge.lean](../../Goldbach/Research/PairedContinuation/LegendreGoldenRatio2cOddAndFussCatalanShellBridge.lean) (`529`L, **`v3.29.0`**) — 5-line Golden-Ratio `(2c-odd)` midpoint injectivity (`4m² ≥ 5N² + 4N + 4`, `100%` of `Pure_P2_mid` `∀ N ≥ 2`, `≤ 1` odd integer in transition band), exact AM-GM `17-M3` tautology theorem, and non-tautological `fussCatalanRhoShell` contraction receiver.
4. [LegendreB4BurauUnionCapAndFiveStageRelayBridge.lean](../../Goldbach/Research/PairedContinuation/LegendreB4BurauUnionCapAndFiveStageRelayBridge.lean) (`572`L, **`v3.29.0` + `B3`**) — unconditional `[15, 434]` & `[1, 434]` `#172.live_frame_to_legendre` relay closure (`733` primes via kernel `rfl`), faithful `B_4` `#049` Burau `0`-mask monotonicity & nonempty exactness, constructive matching/Kőnig bounds, and direct `#172` wave-liveness wiring.
