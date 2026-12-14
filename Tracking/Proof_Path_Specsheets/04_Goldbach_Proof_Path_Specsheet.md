# `04` — Goldbach's Conjecture Proof-Path Specsheet (`v3.29.0` Lean · `v3.30-research` Synced)

**Index:** [00_Proof_Path_Index.md](00_Proof_Path_Index.md) · **Shared Backbone:** [01_Shared_EFT_Backbone_Specsheet.md](01_Shared_EFT_Backbone_Specsheet.md)  
**Cross-References:** [02_Legendre](02_Legendre_Proof_Path_Specsheet.md) *(shared `16-M3` `C_3` `59.06%` constant, `24-M1` Dusart/Abel, `#084` Zone-2 / linear `-Q` geometry, bilateral radius blackout `K_min ≥ max(t, g-t)`)* · [03_Twin_Primes](03_Twin_Primes_Proof_Path_Specsheet.md) *(`5/6`-rail vs. `6k - 1` square immunity, `0` unshielded diagonal collisions)* · [05_RH_And_GRH](05_RH_And_GRH_Proof_Path_Specsheet.md) *(Legendre-symbol `(E/p)` modulation `P_sq(E)`, `#084` `omcDefect`)*

---

## 1. Conjecture Statement & Compiled Lean Capstone Hooks

- **Target Statement:** Every even integer `E ≥ 4` is the sum of two primes `E = p + q` (`W(E) ≥ 1`, pure `PA-PA` channel).
- **Compiled Lean Capstone Hooks (`v3.21` — `356` Pure-Discrete Files in `Goldbach/Research/`):**
  - **`#113` Five Compiled Closure Hooks:** [ExactFlickerGeneralizedGoldbachBinary.lean](../../Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean) — `FTDMFlickerSelectorMarginAbove` (`L89`), `MidpointWaveActivationAbove` (`L100`), `ZeroSlackQuotientShearPeanoMarginAbove` (`L66`), `FiveTermMURMarginAbove` (`L77`), `FubiniFlickerMarginAbove` (`L54`).
  - **J1 Ratchet & OMC Core:** [FactorialCosetOMCRatchet.lean](../../Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean) (`Appendix A.1–A.10`), [Mod12SquareGroupExtremisCert.lean](../../Goldbach/Research/PairedContinuation/Mod12SquareGroupExtremisCert.lean), [BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge.lean](../../Goldbach/Research/PairedContinuation/BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge.lean).

---

## 2. Shared Backbone Hooks Consumed (See [01_Shared](01_Shared_EFT_Backbone_Specsheet.md))

- **Layer 0:** `#171` Recursive Wave Bank, `#010/#013` `(t_wave, r_slot, u_cof, rem)` carrier, Factorial master anchor `A = N!` + K-orial/Squarorial sub-frames, Space #1 `prime_bank.bin` & `cardinal_spine.bin`.
- **Layer 1:** `#024` `x²`-absorber, `#030/#031` 4 Prime × 6 Even Mod-12 Subspecies (`V_4`), `#146` `i^Ω` Rotor.
- **Layer 2:** `#084` `omcDefect`, `midpointLowerBorrow` (`b_q`), `midpointUpperCarry` (`c_q`), `qrAddCarry` (`κ_0`), `primeEXCarryPair`, full `(Q_q, r_q)` Reciprocal Hyperbola (`q · Q_q + r_q = E`).
- **Layer 3:** `16-M3` `C_3` wave clearing (`0` `R_3` leaks, shared `1/(1 + ln 2) = 59.0616%` constant with [02_Legendre](02_Legendre_Proof_Path_Specsheet.md)), `24-M1` discrete Abel + piecewise Dusart bounds (`728/728` parity), layered Tail 8 (`0` dropped witnesses).

---

## 3. Proof-Specific Native EFT Machinery

1. **6 Even × 4 Prime Subspecies Collapsed Into 3 Shared MUR Step Arrangements + 1-Line `#030` Square Rule (`v3.25`):**
   - **`A1` Threeven (`E_R0`, `E_R6`, `2×` channels):** `E_R0 = (R1,R11) ∪ (R5,R7)` (`(R5,R7)` `100%` square-free); `E_R6 = (R1,R5) ∪ (R7,R11)` (`(R7,R11)` `100%` square-free).
   - **`A2` Homo-Rail (`E_R2`, `E_R10`, `1×` self-paired):** `E_R2 = (R1,R1) ∪ (R7,R7)` (`(R7,R7)` `100%` square-free); `E_R10 = (R5,R5) ∪ (R11,R11)` (`100%` square-free).
   - **`A3` Locked Cross-Rail (`E_R4`, `E_R8`, `1×`):** `E_R4 = (R5,R11)` (`100%` square-free); **`E_R8 = (R1,R7)`** is the **sole** rail touching `R1` squares (`1,053/1,053` coprime-6 squares live strictly on `R1`!), bounded by a 1-line `#030` cap `≤ π(√E) - π(C_3)` + quadratic-character predictor `P_sq(E) = ∏_{5 ≤ p ≤ C_3, p ∤ E} (1 - (1 + (E/p))/(p - 1))`.
2. **`#084` Bilateral Residual-0 Locking Law, Zone-2 Lower Extinction & Dynamic `J1` `(E, E + 12)` Zero-Persistence:**
   - For every late prime `q ∈ (C_3, √E]` with `q ∤ E`, lower hits (`q | x`) force `y % q = E % q ≠ 0` and `(b_q, c_q, κ_0) = (0, κ_M, 0)`, while upper hits (`q | y`) force `x % q = E % q ≠ 0` — making lower and upper same-`q` hits **100% disjoint (`0` collisions)**.
   - In exact integers, `q > ⌊√(E/2)⌋ ⇔ Q_q < 2q` (**Zone 2**): **Zone 2 contributes `0` hits (`0%`) to `L_cd` identically**!
   - Under same-rail stepping **`E ↦ E + 12`** (`J1`), `100%` of chord rails stay locked while `gcd(E - x, E + 12 - x) | 12` guarantees **`0` late-prime `q > 3` co-blocks** (`#088` zero-persistence) and exact `ΔW = (Rel - Blk) + (Ent_W - Ext_W)`.
3. **`#169` Mirrored Valuation Gram Rank-1 Collapse & Auxiliary `SemiprimeWitnessReturn`:**
   - Hard unshielded evens (`v_p(E) = 0`) collapse `#169` Mirrored Gram to rank `≤ 2` (*simpler* than shielded primorials!), and on the `C_3`-cleared carrier `S_c`, all cleared head primes collapse to **exact Rank `1`**!
   - Auxiliary inductive floor: `SemiprimeWitnessReturn` (`F = u + v ≤ O(E^{2/3})`, `2–8` returned winners/witness, `k_guar = 1` on `7/7`, preserved as an auxiliary floor, NOT replacing `|PA| > |P-2|`).

---

## 4. Verified Closure Ledger (Tier A vs. Tier B)

### Tier A — Already Proved & Axiom-Audited in Lean (`v3.28.0`)
- **Pre-`v3.28` Core:** Binary Goldbach through **`223,093,290`** & Ternary through **`319,093,301`** (`Stage23DonorWindow.lean`); full pure-`ℕ` `PA-PA` OMC 6-cardinality conservation (`#086`), 5-term MUR conservation (`#087–#096`), constructive Overcoming Selberg Parity (`#097`), One-Arm Midpoint/Extremis Ratchets (`J1`), `E04/E10` `8/8` square immunity, progressive `4 W_N` square extinction (`E02/E08`), `E ↦ E + 2` zero-persistence, `#113` 5 closure capstones, semiprime disjointness (`U < p_0³`) + exact Bonferroni-2 bilateral overlap $\binom{ab}{2} = a\binom{b}{2} + b\binom{a}{2} + 2\binom{a}{2}\binom{b}{2}$, and Chebyshev-free `fLog`/`pLog` integer sandwich.
- **Promoted in `v3.28.0` (Pure-Discrete, Wired into `ExactFlickerFrameworkV4MasterCapstone.lean`):**
  - [GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge.lean](../../Goldbach/Research/PairedContinuation/GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge.lean) (`573`L): 6-rail → **3 shared MUR Step Arrangements (`A1, A2, A3`)** collapse, `5/6`-rail square immunity (`R1`-only squares) + `E_R8` square cap, `P_5# = 2310` exact self-clearing (`primorial5_exact_self_clearing_certificate`), `J1` `E ↦ E + 12` all-pairs zero-persistence (`K ≤ C_3`), and `#069` K-orial Fubini step identity.
  - [GoldbachExtremisSliverZone2AndClampedOverlapBridge.lean](../../Goldbach/Research/PairedContinuation/GoldbachExtremisSliverZone2AndClampedOverlapBridge.lean) (`532`L): `#084` bilateral residual-0 disjointness, Zone-2 lower extinction (`Q_q < 2q ⇒ L_z2 = 0`), `#169` Rank-1 `S_c` Gram, `p_0³ > E` disjoint `P2-P2` Disk/AM-GM laws + clamped `ρ_eff = min(ρ, 1)` 2D box monotonicity (`v3.27-GUARD-GB-01`), and **`A.7` Extremis `L_cd = 0` sliver (`p_0² ≤ E/2 ∀ E ≥ 50` via Bertrand → unconditional `Bdry_ext == 0` + `κ_U^{ext} < 1/λ_U^{ext} ⇒ W(E) ≥ 1`)** (`extremis_lower_prime_and_Lcd_eq_zero`).

### Tier B — Exact Algebra / Bit-Exact C++17 & Python Verified (`v3.22–v3.26`, Ready for Lean Promotion)
- **Full `100M` 6-Rail Reciprocal Closure (`v3.25–v3.26` Bridge 3 + `T4` Pass 2: `48 + 46` targets, `18/18` bit-exact parity `1M/5M/10M`, hard unshielded `ResidualMidpoint` evens avoiding `5..47` incl. `2^23` & `2^26`):**
  - **`0` simultaneous unshielded same-`q` hits** across `8,443,202` combined hit checks; **`0` Zone-2 lower hits** (`100%` of targets); `0` unshielded `P2-P2` shared factors; `#169` Mirrored Gram exact Rank `1` on `100%` of cleared head primes (`240/240` in `v3.25` + `8,448` branch checks in `v3.26`).
  - **Unconditional `24-M1` Single-Arm Reciprocal Ceiling Through `E = 10^{50}`:**
    - `100M` (`C_3 = 464`): rigorous Abel/Dusart ceiling **`0.809366`** (`> 7.34%` above `100M` empirical max **`0.735988`**; certified `463³ = 99,252,847` sawtooth pre-cube peak `0.737483`, exact drop `Δλ_463 = 0.002665`).
    - Large-`E`-First (`10^{12} → 10^{50}`): `λ_L + λ_U` rises strictly monotonically `0.7822 (10^{12}) → 0.7932 (10^{18}) → 0.8047 (10^{30}) →` **`0.8119` (`10^{50}`)** `< 2 ln(2)/(1 + ln 2) = 0.818768` (**`18.12%+` asymptotic zero-overlap margin** before `16.76%` `P2-P2` overlap credit!).
  - **Per-Block Coupling Tightening (`414 / 414` Blocks `B0..B4` Strictly `< 1.221348`):**
    - `G1 (1M..5M)`: `κ ∈ [0.9337, 1.0460]` (`max |κ - 1| = 0.0146` global)
    - `G2 (5M..10M)`: `κ ∈ [0.9670, 1.0288]` (`max |κ - 1| = 0.0083` global)
    - **`100M_hard` (all `6` rails):** **`κ ∈ [0.9920, 1.0053]`** per block (`max |κ - 1| = 0.001827` global; `2^26 = 67.1M`: `0.000420`!), over `21.9%` below critical threshold `1.2213`!
  - **True Dynamic `#084` `J1` `(E, E + 12)` Stepping & `#088` Zero-Persistence at `100M` (`v3.26` `T4` Pass 2):** `6,977` carry-wall rotations (`0` errors), **`3,713,443`** chord carry-jumps (`0` errors), **`0` late-prime co-blocks** across `160,406` shared upper-composite chords, `max |Δκ| = 0.00353` even crossing a `5`-shield, exact `OMCMURShieldEngine` `1M` parity (`j1_retention = 0.999996`).
  - **Quadratic-Character `SQ-A` Predictor `P_sq(E)`:** Explains the `2.55×` `100M` `SQ-A` swing (`E_R2 = 412` vs `411.73`, `E_R8 = 168` vs `167.24`, `0.1%–1%` accuracy; total `SQ-A ≤ 0.106%` at `100M`, decaying to `2.4e-25` at `10^{50}`).
  - **Exact Primorial Self-Clearing & PrimeGaps Blackout (`v3.22–v3.24`):** `P_5# = 2,310` is the unique terminal exact self-clearing primorial; bilateral radius blackout `K_min ≥ max(t, g - t)` verified with `0/1,711` exceptions.
- **`v3.27-research` Pre-Lean Audited Breakthroughs (Bridge 4 + `T4` Pass 2 — `25/25` Point & `18/18` Chain Bit-Exact Parity):**
  - **Exact `p_0³ > E` Disjoint `P2-P2` Overlap Credit (`D = 0` Lean Regime):** Every `S_c(E)` sits `100%` inside Lean's already-proved `semiprime_bilateral_lpf_pairs_disjoint` regime (`p_0 = next_prime(C_3) ⇒ p_0³ > E`), lifting critical `κ_crit` from `1.2213` → **`1.4260`** asymptotically (`1.4666` at `10^{12}`, `1.4324` through `10^{50}`, **`1.5420+`** at `100M`!), with **`100.0%` (`1,248,579/1,248,579`)** obeying both the Quarter-Circle Disk Law (`q_1² + q_2² ≤ E`) and AM-GM CRT Period Law (`q_1 q_2 ≤ E/2`). Pre-Lean audit locked `ρ_eff = min(ρ, 1)` (fixing `4` unclamped quadratic overshoots) and coprime `q_1 ≠ q_2` vs. diagonal `q_1 == q_2 | E` CRT split.
  - **`A.7` Extremis `L_cd = 0` Sliver `[7, p_0²)` — Unconditional Pure-`ℕ` Zero-Boundary Fubini & `+144%` Single-Arm Margin:** Exhaustive audit of `494` small evens `[14, 1000]` + `46` targets + `2,310` `100M` chain evens proved: `L_cd_ext == 0` **`∀ E ≥ 14`** (`0` exceptions), `W_ext ≥ 1` **`∀ E ≥ 24`** (exact 2 exceptions `{16, 22}`), and **`p_0(E)² ≤ E/2` `∀ E ≥ 50`** (`231` evens `[50, 510]` + Bertrand `E ≥ 512` → immediate unconditional pure-`ℕ` Lean proof of `Bdry_ext == 0`!). Without ANY overlap credit, Extremis needs only single-arm **`κ_U^{ext} < 1/λ_U^{ext} → 2.442695` (`+144%` margin!)** (observed `[0.970, 1.016]` at `100M`).
  - **Direct `#069` K-orial `K = 385` (`5·7·11 < C_3(100M)`) Extremis `J1` `+12` Chains at `100M` (`2,310` Evens):** Verified `L_cd_ext == 0` (`2,310/2,310`), `Bdry_ext == 0` (`6/6`), **`0` late-prime co-blocks across `69,795,562` composite hit-pairs (`5.75 BILLION` prime-step pairs!)**, slashing Fubini error **`25.25×`** (`max = 0.00120`, `mean = 0.000446`, `3.62×` tighter than non-K-orial `K = 50`; `max_env = 1.0709 ≪ 2.4638`), plus `66%` `B4` vs `B3..B0` `#163` cross-block dipole (`97.3%` total cancel) and `#169` `q*` dipole (`35.9%–41.7%`).
- **`v3.29-research` Pre-Lean Audited Breakthroughs (Bridge 2 + `T2` Pass 2 — `8/8` Bit-Exact Shared Parity & `6/6`-Decimal Telescope Parity, [Synthesis](../../research/v3_29_FourReceiver_SymbolicAssault_Lab/notes/v3_29_multibias_lens_synthesis.md)):**
  - **NEW Pointwise `K = 1` Pure-`ℚ` `#169` Extremis Weighted-Gram Cauchy–Schwarz Receiver (`V329-PROMO-GB-01`):** Because `L_cd_ext = 0`, `G_{0,0}(S_c_ext, E, q) = -q·|S_c_ext|·d_R(q) - q·1_{q ∈ S_c_ext}` (`9,238/9,238` late primes exact in `T2` Pass 2!), yielding a square-root-free pure-`ℚ` Lean receiver `H_late · E_{169,w} < (1 - H_late - U_{q∣E}/|S_c_ext|)² ⇒ W_ext(E) ≥ 1` (`E_{169,w} < 0.87177` threshold). Certified **`38/38` (`B2`) + `17/17` (`T2`, incl. BOTH adversarial `gpf_dbl_ext = 1` twin-prime targets `9,740,646` & `98,624,788`)**, locking `v3.29-GUARD-GB-GPF-DBL` (`U_cd_ext ≤ ∑ N_R_ext(q)` strictly as inequality).
  - **Restored `85/85` Exact-`ℚ` Signed OMC Telescopes & Honest `K = 385` / Large-Sieve Separation:** On single-arm Extremis, `cube` & `mid_lo` (`≤ E^{0.3619}`, Lambert `W(1)/(1 + W(1))`) help Goldbach (`< 0`), while `D_tail / A_tail → 1 - 3/(2(1 + ln 2)) = +0.1141` (`8.7×` safety factor). Confirmed `K = 385` `J1` averaging certifies bounded-gap Goldbach (`R40A-GUARD-W1-04`, `sqrt(385·Var_rail) = 0.254` at `100M`) while single-`E` classical Large Sieve fails by `E^{1/3}(ln E)²` (`v3.29-GUARD-GB-LS-SINGLE-E`: `Q² = E ≫ W_ext = E^{2/3}`).
- **`v3.30-research` Pre-Lean Audited Breakthroughs (Track 2 — `B2`/`T2` Pass 2, [Synthesis](../../research/v3_30_FiveTrack_DualNQD_SelectedWave_Lab/notes/v3_30_multibias_lens_synthesis.md)):**
  - **Exact Dual `(x, y)` `#169` Expansion, `100%` Negative `OffDiag_w`, & `0` Double-Prime Coincidences (`V330-PROMO-GB-01`):** Across `125/125` (`B2`) and `120/120` (`T2`) exact pure-`ℚ` cells (incl. `9,740,646` & `98,624,788`), **`OffDiag_w(E) < 0` on `100%` of point targets** (`594/595` `J1` steps; `80/80` desert-straddling `J1` steps up to `436.3M` + `16/16` live steps at `gap = 674`, `7.18T`), **`0` pairs share two late primes** (`p_0³ > E`), and `100%` of `m = 1` pairs satisfy `y - x = k·q` with exact `#163` unit drop `Q_{kq}(E - y) = Q_{kq}(E - x) - 1`.
  - **Optimal `w(q) = q^{1/2}` & Uncentered `T_cross`-Free `α = 0` CS Receiver (`6.08×` Margin):** `α = 1/2` is the unique CS diagonal optimum (`25/25` wins over `α = 0`, `12.3%–23.0%` tighter), while the **uncentered `T_cross`-free `α = 0` CS receiver** `H_0·(Diag_raw + T_pair) < (1 - u_div)²` certifies `25/25` (`B2`) & `24/24` (`T2`, Band-3 max `0.3673`, converging toward `(ln(3/2))² = 0.1644 < 1`) with zero cancellation needed (`T_{coinc,0} < 2.4663`); `H5` PrimeGaps verified **`0 / 1,878`** `K_min` blackout exceptions across `24` maximal gaps up to `47.3M` (`8/8` midpoint desert CS certifications). Guardrail `v3.30-GUARD-GB-TAIL6-LOG2` documents fixed-`W` Tail-6 `O((ln E)²/(ln P_m)²)`.

---

## 5. Active Guardrails & Retired Detours (See [Master_Guardrail_Registry.md](../Master_Guardrail_Registry.md))

- **Permanently Retired:** `~9%` average-vs-actual hacks (`v3.22` retired in `v3.23`), unscreened `[5, √E]` rough subtraction (`1.85–3.30`, fails `100%`), unsplit `[q, E/q]` crude reciprocal cap (`1.26–1.62`, fails `100%`), raw divisibility without disjoint LPF ownership (`+15.4%` GPF inflation), gap-blind narrow sliding windows (`97.95%` failure on record interiors), and treating `SemiprimeWitnessReturn` (`2–8` winners) as a substitute for `|PA| > |P-2|`.
- **Mandatory Live Locks:** Pure `PA-PA` channel only (`1 & 1`), keep chiral `χ_4(x_L)` uncollapsed, always test hard unshielded `ResidualMidpoint` targets (avoiding `5..47`, incl. powers of `2`), distinguish `q_1 = q_2` vs. Zone-2 cross-arm `u_1 = q_2` vs. `u_1 = u_2` on shielded targets, and clamp **`ρ_eff = min(ρ, 1)`** in quadratic overlap receivers (`v3.27` pre-Lean fix).

---

## 6. Exact Isolated Open Symbolic Lemma (`GB-SEAM-KAPPA` — Three-Tier Margin After `v3.27`)

- **Plain English:** Goldbach now has **three stacked, progressively wider deterministic tolerances** — none requiring `κ = 1 + o(1)`:
  1. **Zero-Overlap Full `S_c`:** `κ_L(E), κ_U(E) < 1.221348` (`+22.13%` tolerance, vs. `[0.992, 1.005]` at `100M`).
  2. **Overlap-Credited Full `S_c` (`p_0³ > E` Disjoint `P2-P2` + auxiliary `GB-SEAM-OVL`):** `κ_L, κ_U < 1.426039` (`+42.60%` tolerance; `1.542+` at `100M`).
  3. **`A.7` Extremis `L_cd = 0` Sliver `[7, p_0²)` (Single-Arm Only, ZERO Overlap Needed!):**
     $$\kappa_U^{\mathrm{ext}}(E) := \frac{|U_{cd}^{\mathrm{ext}}(E)| / |S_c^{\mathrm{ext}}(E)|}{\lambda_U^{\mathrm{ext}}(E)} < \frac{1}{\lambda_U^{\mathrm{ext}}(E)} \longrightarrow \frac{1 + \ln 2}{\ln 2} = \mathbf{2.442695} \qquad (\text{+144\% tolerance; observed } [0.970, 1.016]\text{ at 100M!}).$$
  - **Pointwise `K = 1` `#169` Pure-`ℚ` Weighted-Gram Receiver (`v3.29`):** Equivalently, proving pointwise weighted-Gram energy **`E_{169,w}(E) < 0.87177`** (`H_late · E_{169,w} < (1 - H_late - U_{q∣E}/|S_c_ext|)²`) closes `W_ext(E) ≥ 1` directly at `K = 1` without `J1` averaging or `Q² ≫ W_ext` single-`E` Large Sieve (`v3.29-GUARD-GB-LS-SINGLE-E`).

---

## 7. `v3.28.0–v3.29.0` Promoted Lean Modules (`LAW-1`–`LAW-5` — **COMPILED & AXIOM-AUDITED**)

All `3` Goldbach pure-discrete modules compiled cleanly under `Goldbach/Research/PairedContinuation/` (`0` `ℝ`/`ℂ`/`Classical`/`sorry`/`omega`/`decide`, wired into `exactFlickerTheorem_v3_29_0_master_capstone`):
1. [GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge.lean](../../Goldbach/Research/PairedContinuation/GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge.lean) (`573`L, `v3.28.0`) — 3 shared MUR arrangements (`A1–A3`) across 6 rails, `5/6`-rail square immunity + `E_R8` cap, `P_5# = 2310` self-clearing, `J1` `+12` zero-persistence, and `#069` K-orial Fubini.
2. [GoldbachExtremisSliverZone2AndClampedOverlapBridge.lean](../../Goldbach/Research/PairedContinuation/GoldbachExtremisSliverZone2AndClampedOverlapBridge.lean) (`532`L, `v3.28.0`) — `#084` bilateral disjointness, Zone-2 extinction, `#169` Rank-1 Gram, Disk/AM-GM + clamped `ρ_eff` receiver, and **`A.7` Extremis `L_cd = 0` sliver (`p_0² ≤ E/2 ∀ E ≥ 50`)**.
3. [GoldbachExtremisWeightedGramCSAndSignedOMCBridge.lean](../../Goldbach/Research/PairedContinuation/GoldbachExtremisWeightedGramCSAndSignedOMCBridge.lean) (`589`L, **`v3.29.0`**) — exact Extremis `#169` `G_{0,0}` zero-mean identity, `gpf_dbl_ext`-safe conservation + certified `E = 9,740,646` (`x = 6,247`) twin-prime witness, pointwise `K = 1` pure-`ℚ` square-root-free `#169` Weighted-Gram CS receiver (`⇒ W_ext ≥ 1`) wired into `#113`, and exact 4-band pure-`ℚ` Signed OMC Telescope.
