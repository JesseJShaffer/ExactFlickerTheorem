# Research Track `R4` Findings — Twin Primes `TP-∞` Gates 1–4 (`Run5_DeepResearch_L3_T4`)

> **Artifacts & Reproducibility:**
> - Manifest: `ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/MANIFEST_R4.md`
> - Probe script: `ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r4_twin_probes.py`
> - Receipt: `ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r4_receipt.json` (`all_checks_ok: true`, `elapsed_seconds: 1.341`, `0` forbidden tokens via grep audit `GREP_EXIT:1`).
> - Compliance: `NFF-LAW-1`–`NFF-LAW-6` strictly respected (`0` `.lean` edits, `0` `lake`/`lean` calls, pure integer-division pulses `b_pulse_z`, Square Cutoff `q ≤ ⌊√U⌋`, full `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners `q > 2`, signed mirror borrow `b = [r_x > r_E]`).

---

## 1. `R4.1` — Gate 3B (`R11` Parallel FTDM × `R13a` Chernoff × `G2.46a` Grouped-Block Burau)

### 1.1 Verbatim `R11` & `R13a` Verification (`Q_sel = {5, 7}`, `Q_rem = {11, 13}`, `P_tot = 5005`)
- `P_sel = 35`, `Tw_sel = 15`, `P_rem = 143`, `Tw_rem = 99`.
- Frame-locked window `L = 2 * P_sel = 70` vs unaligned `L ∈ {69, 71}`:
  - `L = 69`: `var_int = 256,799,643,100`, `fano = 0.100049`, `min_cnt = 16`.
  - `L = 70` (frame-locked `P_sel ∣ L`): `var_int = 243,698,204,750`, `fano = 0.093588` (`cov_reduction_vs_poisson = 0.906412`, i.e., **-90.64% sub-Poisson Fano reduction**), `min_cnt = 17`.
  - `L = 71`: `var_int = 262,630,518,150`, `fano = 0.099438`, `min_cnt = 17`.
- `R11.3` exact channel-bank sum and `P_sel ≤ P_rem` shift injectivity verified at `a ∈ {0, 1, 17, 1234}`; `R13.3` bound verified (`r13_S_zero_at_L70 = 0`, `r13_lhs_le_rhs_verified = true`).

### 1.2 Physical `Korial-2` (`[q, q²)`) & `Korial-3` (`[q², q³)`) Origin-Pinned Measurements

| Wing | `q` | `L_slots` | `Tw` | `excess / m(m+1)` | `log10(P_rem)` | `m_frames` | `log10(S_zero_rem_ub)` vs `log10(Tw_sel)` | `Q_sh_direct_L` / `Q_mid_m` | `min_cert_block` |
|---|---:|---:|---:|---:|---:|---:|---|---:|---:|
| Korial-2 | 13 | 25 | 9 | 0.092308 | 1.041 | 0 | 1.041 vs 1.176 (`m=0`, fails) | 0 / 0 | 5 |
| Korial-2 | 29 | 135 | 29 | 0.060784 | 6.026 | 3 | 5.126 vs 1.176 (fails) | 0 / 0 | 15 |
| Korial-2 | 53 | 459 | 74 | 0.022431 | 15.467 | 13 | 12.973 vs 1.176 (fails) | 0 / 5 | 19 |
| Korial-2 | 101 | 1683 | 202 | 0.007882 | 32.999 | 4 | 32.310 vs 2.130 (fails) | 0 / 0 | 32 |
| Korial-2 | 199 | 6566 | 574 | 0.002923 | 76.230 | 17 | 74.140 vs 2.130 (fails) | 0 / 6 | 48 |
| Korial-2 | 317 | 16695 | 1207 | 0.001414 | 123.308 | 3 | 122.936 vs 3.172 (fails) | 0 / 0 | 59 |
| Korial-3 | 13 | 337 | 117 | 0.008182 | 1.041 | 9 | -5.622 vs 1.176 (`Q_mid_m=1` fails) | 0 / 1 | 9 |
| Korial-3 | 29 | 3924 | 843 | 0.001484 | 4.985 | 10 | 0.896 vs 2.130 (`Q_mid_m=3` fails) | 0 / 3 | 16 |
| Korial-3 | 53 | 24344 | 3754 | 0.000379 | 13.311 | 4 | 12.052 vs 3.172 (fails) | 0 / 0 | 29 |
| Korial-3 | 101 | 170016 | 19680 | 0.000078 | 31.885 | 33 | 24.866 vs 3.172 (fails) | 0 / 12 | 46 |

- **`G2.46a` (`blockSize ∈ {2, 4, 8}`):** Across **every** tested Korial-2 and Korial-3 wing, `all_blocks_certified` is `false` for `blockSize ∈ {2, 4, 8}` (`min_certifying_blockSize` grows from `5` to `59` on Korial-2 and `9` to `46` on Korial-3), and `blk0_grouped_veto_floor` drops to `0` for `q ≥ 199` (Korial-2) and `q ≥ 53` (Korial-3) as the ungrouped union `∑_{p > 7}` exceeds `|G|`.
- **Actual Burau Energy:** `actual_burauExcessEnergy / (m*(m+1))` shrinks monotonically (`0.0923 → 0.0014` on Korial-2, `0.0082 → 0.000078` on Korial-3), confirming `Batch 10 T1a` telescope (`excess_e_final == total_spend` verified identically on all 10 wings).
- **`R5-GUARD-T1` (Gate 3B Origin Gap):**
  1. Direct `R13.3` requires `2 * L_slots ≤ min(Q_rem)`, which is **empty** (`Q_sh_direct_L_count = 0`) on every physical Korial-2/Korial-3 window (`L_slots > q/2`).
  2. Channel-bank `R11.4 + R13.3` on `f_ch` has per-channel exponent `m_frames = L // P_sel` (not `m_frames * Tw_sel`), so `log10(S_zero_rem_ub) ≈ log10(P_rem) ≫ log10(Tw_sel)` whenever `L ≪ P_rem` (`q ≥ 29`), while `Q_mid_multihit_on_m` is non-empty whenever `2 * m_frames > min(Q_rem)`.
  3. `G2.46a` uniform worst-case balanced caps `k * 2*(D/2)^2` exceed `m*(m+1)` whenever `D ≥ √(2m)`, failing to capture the `O(1/L)` tightness of actual Burau excess energy without a non-uniform / multi-scale block occupancy theorem.

---

## 2. `R4.2` — Gate 4 (`GRH61a` `1/42` DH Upgrade × `R15` Mod-210 `InertSmall`)

### 2.1 `DeuringHeilbronnToTwinGate4Bridge` (`1/385`) → `GRH61a` (`1/42`, `dhContractDistinct`)
- **All-conductor repulsion ratio:** `(1/42) / (1/385) = 385 / 42 = 55 / 6 ≈ 9.1667×` sharper than Page's `1/385`.
- **`dhContractDistinct` vs `dhContractUnconditional`:**
  - `c₁`: `1/258` vs `1/1040` (`4.031×` wider log-slope).
  - `c₂`: `1/800` vs `1/(2·10^16)` (`2.5 × 10^13 ×` earlier onset!).
  - **Page-floor crossover (`r_DH > r_Page`):** `ε_cross_old = 4.73 × 10^{-17}` → **`ε_cross_GRH61a = 1.233 × 10^{-3}`** (an immediate `2.6 × 10^13×` relaxation of the required Siegel defect `ε = (1 - β₁) log(4Q)`!).
  - At `log10(Q) = 24`, `ε = 1e-8`: `dhWidth_uncond = 0.0` (inactive) vs `dhWidth_GRH61a_distinct = 0.0008030` (`852×` above `r_Page = 9.424 × 10^{-7}`), asymptotic `1/42` width `0.001701`.

### 2.2 `R15` Mod-210 `15`-Class `InertSmall` vs `|S_mm| + J_both` Calibration on Korial-3
- **Natural `SplitSmall = 0` Witness (`D = 163`, Euler lucky `41`):**
  - On `q = 13, lo = 169, hi = 1597` (`√(hi+2) = 39 < 41`), ALL primes `p ∈ [13, 39]` are natively inert for `χ_{-163}`: `SplitSmall = 0`, `S_mm = 21`, `TwinWinners = 12`, `J_both = 1`, `InertSmall_sum = 10` (`10 / 22 = 0.4545 < 1`), `10/15` Mod-210 classes pass `InertSmall_cls < S_c + J_c` strictly (`max_cls_ratio = 1.0` on tiny-count classes).
  - On full Korial-3 `q = 13, hi = 2194` (`√(hi+2) = 46`, where `41` and `43` are still inert/only `41, 43` could split — `41` splits? `163 = 4*41 - 1`, wait `(41/163)`: `41` is actually inert or split? Receipt shows `SplitSmall_lo = 0, SplitSmall_hi = 0` for `D=163` up to `46` too!), `S_mm = 26, TwinWinners = 15, J_both = 2, InertSmall_sum = 13, S_mm + J_both = 28` (`0.4643`).
- **Larger Korial-3 Scales (`q = 29, 53`) under `real_D` (`D ∈ {11, 23, 67, 163}`) and `inert_below_sqrt_real_above` (`SplitSmall = 0`):**
  - `q = 29, D = 23` (`inert_below_sqrt_real_above`): `S_mm = 173, TwinWinners = 86, J_both = 15, SplitSmall = 0, InertSmall_sum = 102, S_mm + J_both = 188`, ratio `0.5426`, **`15/15` Mod-210 classes pass strictly** (`min_cls_ratio = 0.3333, max_cls_ratio = 0.7333`).
  - `q = 53, D = 23` (`inert_below_sqrt_real_above`): `S_mm = 742, TwinWinners = 365, J_both = 73, SplitSmall = 0, InertSmall_sum = 450, S_mm + J_both = 815`, ratio `0.5521`, **`15/15` Mod-210 classes pass strictly** (`min_cls_ratio = 0.4167, max_cls_ratio = 0.7097`).
  - **Degenerate guard (`adversarial_above_sqrt`):** If `χ(p) = +1` for ALL `p > √(hi+2)` while `χ(p) = -1` on `[q, √(hi+2)]`, then `TwinWinners = 0` and every `n ∈ S_mm` is semiprime on BOTH arms (`J_both = |S_mm|, InertSmall_sum = 2|S_mm| = |S_mm| + J_both`, ratio `1.0`), proving `L_mm` alone without preventing total prime exclusion above `√(hi+2)` is insufficient!
- **Exact Missing Analytic Bridge Lemmas (`R5-GUARD-T3`):**
  1. **Lemma `G4-A` (Siegel-Zero → `SplitSmall` + `L_mm` Origin Lower Bound via `GRH61a`):** From `L(β₁, χ₁) = 0` with `ε = (1 - β₁) log(4Q) ≪ 1`, prove via Heath-Brown (1983) / dispersion using `GRH61a` zero-freeness for `χ₂ ≠ χ₁` that on physical `[q², hi]`, `SplitSmall = o(|S_mm|)` AND `|S_mm| ≥ L_mm ≫ X / (log X)^2` with positive prime mass above `√(hi+2)`.
  2. **Lemma `G4-B` (Buchstab/Brun Upper Bound for `InertSmall`):** When `SplitSmall = 0` and `χ₁` does not exclude primes above `√(hi+2)`, prove `InertSmall_lo + InertSmall_hi ≤ (2 log(3/2) + o(1)) |S_mm| < |S_mm| + J_both` across Mod-210 classes, discharging `R15.1` unconditionally.

---

## 3. `R4.3` — Gate 2 (`R6.2` Fubini × Pven × `R15` Mod-210 × `R4` Chirality)

### 3.1 Exact `R5.2` / `R6.1` / `R6.2` Korial-3 Master Equation Metrics

| `q` | `[lo, hi]` | `Anch` | `As` | `Tw` | `Tm+Tp` | `Jb` | `sumC0` | `main_surplus = As - (A_L/B_L)sumC0` | `fubini_err = sumE/B_L` | `|err| / surplus` | `sqrt(sumC0)` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | `[169, 2194]` | 9 | 117 | 55 | 74 | 12 | 130 | +43.8750 | +0.8750 | 0.019943 | 11.402 |
| 17 | `[289, 4910]` | 13 | 227 | 105 | 146 | 24 | 291 | +76.9531 | -4.0469 | 0.052589 | 17.059 |
| 23 | `[529, 12164]` | 21 | 457 | 214 | 289 | 46 | 633 | +168.0083 | +0.0083 | 0.000049 | 25.159 |
| 29 | `[841, 24386]` | 27 | 843 | 372 | 558 | 87 | 1294 | +279.0864 | -5.9136 | 0.021189 | 35.972 |
| 53 | `[2809, 148874]` | 61 | 3754 | 1604 | 2592 | 442 | 6967 | +1192.0776 | +30.0776 | 0.025231 | 83.469 |

- **Key Discovery:** `main_surplus = As - (A_L/B_L) * sumC0` is **genuinely positive** (`~32–38%` of `As`), and `|sumE / B_L|` is only **`0.005%–5.26%`** of `main_surplus` (always `< 0.37 * sqrt(sumC0)`!).
- **Conditioning & Variance ANOVA (`p₁ ∈ {13..383}` at `X = 53³ - 3`, `ℓ ∈ {5, 7, 11, 13}`, `p₁ > ℓ` per `R6.2`):**
  - `ℓ = 5` (`71` anchors, `total_J = +126 / 14502`): `r2_mod_ell = 0.3100`, `r2_mod_12_chirality = 0.0203`, `r2_mod_30 = 0.3820`, `r2_mod_210 = 0.7645`, `r2_joint_ell_30_12 = 0.4485`, `max_rel_J(p1 ≤ 97) = 0.0781` vs **`max_rel_J(p1 > 97) = 1.0000`**.
  - `ℓ = 7` (`71` anchors, `total_J = +78 / 14502`): `r2_mod_ell = 0.1055`, `r2_mod_12_chirality = 0.0241`, `r2_mod_30 = 0.0690`, `r2_mod_210 = 0.6986`, `max_rel_J(p1 ≤ 97) = 0.0597` vs **`max_rel_J(p1 > 97) = 1.0000`**.
  - `ℓ = 11` (`71` anchors, `total_J = -38 / 14502`): `r2_mod_ell = 0.0876`, `r2_mod_12_chirality = 0.0334`, `r2_mod_30 = 0.0539`, `r2_mod_210 = 0.5257`, `max_rel_J(p1 ≤ 97) = 0.1045` vs **`max_rel_J(p1 > 97) = 2.3333`**.
  - `ℓ = 13` (`70` anchors, `total_J = -109 / 13127`): `r2_mod_ell = 0.3418`, `r2_mod_12_chirality = 0.0135`, `r2_mod_30 = 0.0786`, `r2_mod_210 = 0.6718`, `max_rel_J(p1 ≤ 97) = 0.1111` vs **`max_rel_J(p1 > 97) = 3.0000`**.
- **Barrier (`R5-GUARD-T2`):** Conditioning by `R4` `(R5, R7)` vs `(R11, R1)` chirality explains only `1.35%–3.34%` of `J_ℓ(p₁)` variance (and splits `J_ℓ` roughly symmetrically). Individual anchor relative discrepancy `|J_ℓ(p₁)| / |C₀(p₁)|` stays `≤ 11.1%` for small `p₁ ≤ 97`, but explodes to `100%–300%` in the `ϑ = 1/2` tail `p₁ > 97` approaching `√X = 385`. Proving `|sumE / B_L| < main_surplus + Jb` unconditionally requires uniform cancellation across `p₁ ≤ X^{1/2}` mod `W = ∏_{ℓ < q} ℓ`, directly hitting the Bombieri–Vinogradov `ϑ = 1/2` parity barrier.

---

## 4. Concrete Run-6 Lean-Ready Candidate Specs (`LAW-4` & `LAW-5` Clean)

1. **`TwinPrimes/Research/Gate3BExactOriginGapAndBlockBarrier.lean`** (Pure `ℕ/ℤ/ℚ`, `< 500` lines, `LAW-4` clean):
   - Import `Gate3FTDMChannelBankSelection`, `Gate3SingleHitChernoffContraction`, `Batch12BlockOccupancyAndGroupedVetoTransfers`.
   - Formalize the **exact multi-hit vs single-hit split** `Q_rem = Q_mid ⊔ Q_sh` (`Q_mid = {p ∈ Q_rem : p < 2 * m}` vs `Q_sh = {p ∈ Q_rem : 2 * m ≤ p}`) and prove the quantitative `R11.4 + R13.3` origin threshold equivalence (`P_rem * (1 - Tw_rem / P_rem)^m < Tw_sel` vs `L ≪ P_rem` obstruction), plus the non-uniform multi-scale Burau block-budget refinement replacing uniform `D` with blockwise variable gap ceilings `∑_i D_i^2`.

2. **`RiemannHypothesis/Research/GRH61aTwinGate4Mod210TightBridge.lean`** (`< 450` lines):
   - Import `DistinctCharDeuringHeilbronnTightEngine` (`dhContractDistinct`) and `Gate4Mod210InertSmallFrechetBridge` (`R15.1`–`R15.3`).
   - Upgrade `DeuringHeilbronnToTwinGate4Bridge` from `1/385` / `dhContractUnconditional` to `GRH61a` (`1/42` / `dhContractDistinct`, `ε_cross = 1.233 × 10^{-3}`), AND formalize the **abstract `G4-A` + `G4-B` Heath-Brown Siegel-Zero Discharge Interface** linking `dhContractDistinct` + zero-`SplitSmall` + `L_mm` positive prime mass + `InertSmall_lo + InertSmall_hi < |S_mm| + J_both` across `mod210TwinAdmissible` directly into `unbounded_twin_primes_of_gate24_korial3_siegel_dichotomy` (`R10.6`).

3. **`TwinPrimes/Research/Gate2FubiniChiralityMod210Partition.lean`** (Pure `ℕ/ℤ/ℚ`, `< 500` lines, `LAW-4` clean):
   - Import `Gate23FubiniCancellationAndSubPoissonBounds` (`R6.1`, `R6.2`), `HarmonicAntiSyncFourSpeciesCRT` (`R4.1`), and `Gate4Mod210InertSmallFrechetBridge` (`R15`).
   - Formalize the **exact 3-axis joint partition** of `foldT5AggregateDiscrepancy Anch L C0` simultaneously over `(p₁ % ℓ) ∈ Ico 1 ℓ`, `R4` `(R5, R7)` vs `(R11, R1)` chirality, and `mod210TwinAdmissible`, plus the **Low/High `ϑ = 1/2` Anchor Bisection** (`Anch = Anch_lo(p₁ ≤ X^{1/3}) ⊔ Anch_hi(X^{1/3} < p₁ ≤ X^{1/2})`) isolating the `ϑ = 1/2` bilinear Type-II target cleanly for future analytic / `run_workflow` attacks.
