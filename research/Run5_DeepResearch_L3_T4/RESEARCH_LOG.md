# Run 5 Deep Research Master Log (`Part II: Tracks R3 & R4`, `NFF-LAW-1`–`6`)

> **Scope & Isolation:** Strictly read-only on `.lean` files (`0` edits across `LegendreClosure/**`, `Goldbach/**`, `TwinPrimes/**`; `0` `lake`/`lean` commands; `0` `ES_Zeros`/`FiberSpace`/`FiveUP` imports). Composes verified native EFT Lean operators first (`NFF-LAW-1`), using pure integer-division pulses, Square Cutoff $q \le \lfloor\sqrt{U}\rfloor$, full `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners $q > 2$, and general signed mirror borrow `b = [r_x > r_E]` (`0` code hits for `math.gcd`, `pow(..., -1,`, `mobius_table_1d`, `mp.e1`, `Akatsuka`).

---

## 1. Audited Artifact & Reproducibility Registry

| Track | Native Function Manifest | Pure-Pulse Python Probe | Audited JSON Receipt (`all_checks_ok`) | Track Findings & Specs |
|---|---|---|---|---|
| **`R3` (Legendre `Gate G6` + Piggybacked Goldbach `#128`)** | [MANIFEST_R3.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/MANIFEST_R3.md) | [track_r3_legendre_goldbach_probes.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r3_legendre_goldbach_probes.py) | [track_r3_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r3_receipt.json) (`true`, `1.172 s`) | [track_r3_findings.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r3_findings.md) |
| **`R4` (Twin Primes `TP-∞` Gates 1–4)** | [MANIFEST_R4.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/MANIFEST_R4.md) | [track_r4_twin_probes.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r4_twin_probes.py) | [track_r4_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r4_receipt.json) (`true`, `1.341 s`) | [track_r4_findings.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r4_findings.md) |

---

## 2. Track `R3` Summary: Legendre (`Gate G6`) & Piggybacked Goldbach (`#128`)

### 2.1 `R3.1` — `T_{z4}` Quadratic Shadow Floor × `G2.53` `κ_+` × `G2.40` Regime-3 × `G2.63` × Pven-Burau (`S = 100..50,000`)
- **99.34%–100.00% Prime Capture under Square Cutoff $q \le S$:** Across `S ∈ {100, 316, 1000, 3162, 10000, 25000, 50000}` (`(S+1)^2 \approx 2.5 \times 10^9`), `S_1 < |T_{z4}|` holds at every scale (`7,004 < 10,269` at `S = 50,000`), and `⌈|T_{z4}| - S_1 + (2/3) E_pairs⌉` annihilates all `m = -2` triples (`666` triples at `S = 50,000`) while losing only `2` primes out of `4,605` (`4,603 / 4,605 = 99.96%`).
- **100.00% `G2.40` Regime-3 Equivalence:** `2,006 / 2,006` pair cofactors `k_cof = n / (pq)` at `S = 50,000` satisfy `z_4 < k_cof < (z_4 + 1)^2` and `Nat.Prime k_cof`.
- **`LEG-GUARD-03/04` Immunity (`G2.53`):** Active pair weight obeys `max_pair_weight = 1` and `κ_+(pairs) = 1.0000` identically across all 7 scales; `κ_+(cof) ∈ [1.124, 2.594]` vs `κ_g(cof) ∈ [2.950, 16.344]`.
- **Pven Conservation & `G2.63` `mixedTriprimeCap`:** `pi_shell + sum(odd_pven_counts) == S` identically (`2,318` owners at `S = 50,000`; `mixed_triprimes ∈ [2, 8] ≤ mixedTriprimeCap_h1_primes ∈ [6, 422]`).

### 2.2 `R3.2` — `GRH33` `L^2/L^4/L^6` Fejér & `C¹` Hann Moments × `ShellIndexSlack` `S^{1/20}`
- **Dyadic `L^4`/`L^6` Clearance:** Empirical `N_exc = 0` everywhere; `N_exc_markov_L4 ≤ 0.3828` and `N_exc_markov_L6 ≤ 0.0472` clear both `1.0` and `S^{1/20}` (`1.3195–1.4624`) on all tested dyadic and `H = S^θ` windows, whereas dyadic `L^2` fails (`4.67–6.69 > S^{1/20}`, confirming `RH-GUARD-24`).
- **`R5-GUARD-L1-L4` (Logged Guardrail):** Dyadic `L^4` (`H = S`) clears `RH-GUARD-24` (`O((\log S)^4 / S) → 0` under GUE or RH+Selberg), whereas short windows `θ < 1/3` retain uncancelled coherent bins of width `S / H` without pair-correlation cancellation.

### 2.3 `R3.3` — Piggybacked Goldbach `#128` Reflected Square Shells Across All 6 Mod-12 Rails
- **`18 / 18` Shells Certified (`100.00%` Capture):** At `base_e ∈ {10008, 100008, 1000008}` across `E00..E10`, pure `PA-PA` (`0` `P-2`/`SQ-A`) `T_{z4}` quadratic shadow floors capture `100.00%` of `PA-PA` pairs (`min_quad_capture_ratio = 1.0000`), annihilating up to `3` `m = -2` triples; `3,440 / 3,440` signed mirror borrow checks and `5,438 / 5,438` `G2.56` reduced `F37` congruence/lift checks match identically.
- **`R5-GUARD-GB1` (Logged Guardrail):** `+2` shifts `E02 → E04` and `E08 → E10` (`2 → 1 mod 3`) invert the surviving `mod 3` class and cause `100%` `q = 3` blocking of old `W0` winners (`retained_survivors = 0`), whereas `+2` within `{E00→E02, E04→E06, E06→E08}` and all `+6` shifts preserve positive donors.

---

## 3. Track `R4` Summary: Twin Primes (`TP-∞` Gates 1–4)

### 3.1 `R4.1` — `Gate 3B` (`R11` Parallel FTDM × `R13a` Chernoff × `G2.46a` Grouped-Block Burau)
- **`R11` Sub-Poisson Covariance:** Toy bank (`Q_sel={5,7}`, `Q_rem={11,13}`, frame-locked `L = 70`) achieves `fano = 0.093588` (`-90.64%` variance reduction), `S_zero = 0`, and verified `R11.3` injectivity.
- **`Korial-2`/`Korial-3` Scaling & `R5-GUARD-T1` (Logged Guardrail):** `Batch 10 T1a` Burau telescope holds identically on all `10` wings with actual `burauExcessEnergy / m(m+1)` shrinking `0.0923 → 0.0014` (`Korial-2`) and `0.0082 → 0.000078` (`Korial-3`). However: (i) direct `R13.3` (`2L ≤ min Q_rem`) is empty (`Q_sh_direct_L = 0`) on all physical wings; (ii) channel-bank `R11.4 + R13.3` has exponent `m_frames` so `log10(S_zero_rem_ub) ≫ log10(Tw_sel)` when `L ≪ P_rem` (`24.866 vs 3.172` at `Korial-3 q=101`); and (iii) uniform `G2.46a` `blockSize ∈ {2, 4, 8}` fails `100%`-block certification (`min_certifying_blockSize = 5..59`).

### 3.2 `R4.2` — `Gate 4` (`GRH61a` `1/42` DH Upgrade × `R15` Mod-210 `InertSmall`)
- **Sharp Relaxation:** Upgrading `DeuringHeilbronnToTwinGate4Bridge` from `1/385` to `GRH61a` `1/42` (`dhContractDistinct`) gives `9.1667×` stronger all-conductor repulsion and shifts the `r_DH > r_Page` crossover from `ε = 4.73 × 10^{-17}` to `ε = 1.233 × 10^{-3}` (`2.6 × 10^{13}×` relaxation).
- **`R15` Mod-210 Calibration & `R5-GUARD-T3` (Exact Missing Interface):** Under `SplitSmall = 0` (`D = 163` natively on `q = 13`, `0.4545–0.4643`; `inert_below_sqrt_real_above` at `q = 29, 53`, `0.5426, 0.5521`), `15/15` Mod-210 classes strictly satisfy `InertSmall < |S_mm| + J_both`, while an adversarial `χ(p) = +1` above `√(hi+2)` forces ratio `1.0` — isolating exact missing analytic lemmas `G4-A` (Siegel-zero → `SplitSmall = o(|S_mm|)` + `L_mm` + positive prime mass above `√(hi+2)`) and `G4-B` (Buchstab/Brun upper bound `InertSmall < |S_mm| + J_both`).

### 3.3 `R4.3` — `Gate 2` (`R6.2` Fubini × Pven × `R15` Mod-210 × `R4` Chirality)
- Across `Korial-3` `q ∈ {13, 17, 23, 29, 53}`, `main_surplus = As - (A_L/B_L) sumC0` is `+43.88..+1192.08` while `|sumE / B_L| / main_surplus` stays `0.005%–5.26%`.
- **`R5-GUARD-T2` (`ϑ = 1/2` Parity Barrier):** At `X = 53^3 - 3`, `R4` `(R5, R7)` vs `(R11, R1)` chirality explains only `1.35%–3.34%` of `J_ℓ(p₁)` variance (vs `52.57%–76.45%` for `mod 210`). Relative discrepancy `|J_ℓ(p₁)| / |C₀(p₁)|` stays `≤ 0.1111` for `p₁ ≤ 97` but jumps to `1.00–3.00` in the `p₁ → √X` tail (`ϑ = 1/2`).

---

## 4. Prioritized Run-6 Lean-Ready Candidate Specs

1. **`L3-A` (`Goldbach/Research/PairedContinuation/LegendreFourthRootShadowFloorAndRegime3.lean`, `< 500`L pure `ℕ/ℤ/ℚ`)** — `T_{z4}` `m = -2` quadratic shadow floor + all-`S` `G2.40` Regime-3 cofactor primality + `G2.53` `κ_+` wiring (`LEG-GUARD-03/04` immune).
2. **`L3-B` (`Goldbach/Research/PairedContinuation/GoldbachReflectedFourthRootShadowBridge.lean`, `< 450`L pure `ℕ/ℤ`)** — `#128` reflected `T_{z4}` quadratic Goldbach floor + signed mirror borrow + `G2.56` reduced `F37` + `R5-GUARD-GB1` Mod-3 rail theorem.
3. **`T4-A` (`RiemannHypothesis/Research/GRH61aTwinGate4Mod210TightBridge.lean`, `< 450`L)** — `GRH61a` `1/42` (`dhContractDistinct`) upgrade of `DeuringHeilbronnToTwinGate4Bridge` + `R15` Mod-210 `G4-A/G4-B` Heath-Brown Siegel-zero discharge interface.
4. **`R3-C` (`RiemannHypothesis/Research/SmoothedLegendreL4MomentAndShellSlackBridge.lean`, `< 650`L)** — `GRH33` dyadic `L^4` Markov exceptional-shell bound + `ShellIndexSlack` `S^{1/20}` bridge (`R5-GUARD-L1-L4` guarded for `θ < 1/3`).
5. **`T4-B` (`TwinPrimes/Research/Gate3BExactOriginGapAndBlockBarrier.lean`, `< 500`L pure `ℕ/ℤ/ℚ`)** — `Q_rem = Q_mid ⊔ Q_sh` split + `R5-GUARD-T1` non-uniform Burau block ceiling.
6. **`T4-C` (`TwinPrimes/Research/Gate2FubiniChiralityMod210Partition.lean`, `< 500`L pure `ℕ/ℤ/ℚ`)** — 3-axis joint Fubini partition + `Anch_lo(≤ X^{1/3}) ⊔ Anch_hi(X^{1/3}..X^{1/2})` `ϑ = 1/2` bisection (`R5-GUARD-T2`).
