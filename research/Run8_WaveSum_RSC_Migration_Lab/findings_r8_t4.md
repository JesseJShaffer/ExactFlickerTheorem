# Research Track `R8-T4` Findings (`Run8_WaveSum_RSC_Migration_Lab`)

> **Audit & Fidelity Receipt (`NFF-LAW-1`–`NFF-LAW-6` + `NFF-LAW-2b`):** Executed afresh via `/home/nothideokuze/VirtualFiles/venv/bin/python3 -B probe_r8_t4_complex_shat_and_g4a.py` in `< 10 s` (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0` across all 4 owned files `MANIFEST_R8_T4.md`, `probe_r8_t4_complex_shat_and_g4a.py`, `receipt_r8_t4.json`, `findings_r8_t4.md`). All `14` `native_operator_receipts` counters are strictly `> 0` (`b_pulse_z_calls: 456,462`, `tdm_endpoint_pulse_calls: 2,549`, `b_pulse_gauss_calls: 170,883`, `b_pulse_eisen_calls: 5,390`, `column_lattice_clock_checks: 14`, `wave_shear_coord_checks: 80`, `shat_that_cone_checks: 3,036`, `method2_walk_checks: 5,252`, `semiprime_witness_mod12_checks: 13,084`, `species14_migration_checks: 50,002`, `gauge_crosswalk_checks: 58,338`, `gauss_3ch_rsc_telescoping_checks: 2,453`, `bandpass_h_pie_checks: 24`, `mellin_zd_quadrature_checks: 2,432`).

---

## 1. Denominator-Free `S_hat`/`T_hat` Squier Cone & Method 2 Signed Walk (`N ≤ 50,000`)

1. **`CommRing` Denominator-Free Verification (`#14`):**
   - Verified `487` algebraic `CommRing` identities for `T_hat(z) = z(z+1)` and `S_hat(a, b) = (b - a + 1)(a + b)` across `ℤ`, `ℤ[i]`, and `ℤ[ω]` (`T_hat(z) - z = z²`, `S_hat(a, b) - (a + b) = b² - a²`, `2 T_hat(b) - S_hat(a, b) + a - b = a² + b²`, `4ab = S_hat(b - a, b + a) - 2b`), avoiding `1/2` division obstructions (`T(1 + i) ∉ ℤ[i]`).
2. **Squier Unitary Cone Equivalence (`0` Mismatches):**
   - Pure-pulse enumeration of `0 < a < b` with `a² + b² ≤ 50,000` (via `tdm_endpoint_pulse` and `b_pulse_gauss`) recovered all **`2,549`** rational split primes `p ≡ 1 (mod 4) ≤ 50,000`, corresponding to **`5,098`** `Q1`-primary Gaussian split primes `a + bi` and `b + ai`.
   - Across all `2,549` pairs, `4 (S_hat(a, b) - (a + b))² > (S_hat(b - a, b + a) - 2b)²` agreed identically with `b⁴ + a⁴ > 6 a² b²` (**`0` mismatches**).
   - Exactly **`1,261 / 2,549` (`49.4704%`)** rational split primes (`2,522 / 5,098` `Q1`-primary Gaussian split primes) lie inside the Squier unitary cone (`1,288` lie outside).
3. **Method 2 Inclusive Signed Walk `W(X)` & `I(a, b)` (`0` Mismatches):**
   - Across `X ∈ [-50, 50]` and `-50 ≤ a ≤ b ≤ 50` (**`5,252`** checks total), `W(X) = X(|X|+1)/2`, `X² = 2|W(X)| - |X| = sgn(X)(2W(X) - X)`, `b² - a² = 2 I(a, b) - (a + b)`, and `a² + b² = 4|W(b)| - 2 I(a, b) + a + b - 2|b|` held with **`0` mismatches**.

---

## 2. 2D Complex `SemiprimeWitness` Mod-12 Rank Lock (`60,060 + {0,2,4,6,8,10}`, `p, q > 3`)

Across all **`4,128`** Goldbach Semiprime Witnesses `n = p · q` (`p + q = E`, `p, q > 3`) on `60,060 + {0, 2, 4, 6, 8, 10}`:
- **Channel Invariance:** `100%` (`4,128 / 4,128`, **`0` failures**) preserve species `P_B → P_B` simultaneously in `ℤ`, `ℤ[i]`, and `ℤ[ω]`.
- **Deterministic Mod-12 Complex Rank Lock:** **`0` exceptions** across all `6` rails:

| Target `E` | Rail | Goldbach `R_1` Total | `R_1` `(Ω_{ℤ[i]}, Ω_{ℤ[ω]})` Distribution | Split Primes in Squier Cone (`%`) | Sub-Half `R_1 / R_2 / R_3` Counts | `R_2` Outside `R_1` Ranks | `R_3` Outside `R_1` Ranks |
|---|---|---|---|---|---|---|---|
| `60,060` | `E00` | `1,564` | `(3,3): 1564` | `771 / 1,564` (`49.2967%`) | `727 / 696 / 70` | `655 / 696` (`94.1%`) | `70 / 70` (`100%`) |
| `60,062` | `E02` | `387` | `(2,4): 204`, `(4,4): 183` | `175 / 366` (`47.8142%`) | `179 / 457 / 857` | `261 / 457` (`57.1%`) | `857 / 857` (`100%`) |
| `60,064` | `E04` | `394` | `(3,2): 394` | `211 / 394` (`53.5533%`) | `183 / 453 / 857` | **`453 / 453` (`100%`)** | **`857 / 857` (`100%`)** |
| `60,066` | `E06` | `846` | `(2,3): 404`, `(4,3): 442` | `445 / 884` (`50.3394%`) | `389 / 623 / 481` | `503 / 623` (`80.7%`) | `481 / 481` (`100%`) |
| `60,068` | `E08` | `400` | `(3,4): 400` | `210 / 400` (`52.5000%`) | `180 / 475 / 837` | `405 / 475` (`85.3%`) | `837 / 837` (`100%`) |
| `60,070` | `E10` | `537` | `(2,2): 269`, `(4,2): 268` | `257 / 536` (`47.9478%`) | `242 / 545 / 705` | **`545 / 545` (`100%`)** | **`705 / 705` (`100%`)** |

- **Key Separation Finding:** On `E04` and `E10` (`E ≡ 1 mod 3`), every Goldbach witness has `p ≡ q ≡ 2 (mod 3)`, pinning `Ω_{ℤ[ω]} = 2`, whereas every Role-A composite `M + r ≡ 2 (mod 3)` in `R_2` or `R_3` contributes `≥ 2` Eisenstein prime factors (`Ω_{ℤ[ω]}(p·(M+r)) ≥ 3`). Thus `R_1` and `R_2 ∪ R_3` are **`100%` rank-disjoint** on both `E04` (`0 / 1,310` overlap) and `E10` (`0 / 1,250` overlap)! Across all 6 rails, `R_3` has `0%` overlap with `R_1` ranks, and aggregate Goldbach split-prime Squier cone occupancy is **`2,069 / 4,144` (`49.9276%`)**.

---

## 3. Full `14×14` Migration (`N ≤ 50,000` + `{5^7, 7^7}`), Gauge Crosswalks & 2D Gaussian RSC

1. **Canonical `B = ∑ sqExp` vs. `max_B` (`50,002` Integers Checked):**
   - Canonical `B = ∑ sqExp(e_p)` achieved **`0` `Ω`-conservation failures** across all `50,002` test integers simultaneously in `ℤ`, `ℤ[i]`, and `ℤ[ω]`.
   - Replacing `B` with `max_B` caused **`1,822`** `Ω`-failures in `ℤ`, **`5,164`** in `ℤ[i]`, and **`5,483`** in `ℤ[ω]`.
2. **Exact 6 Non-Identity Intra-Channel Transitions:**
   - Across all odd integers (`25,002` tested in `ℤ → ℤ[i]`) and all `3 ∤ N` integers (`33,336` tested in `ℤ → ℤ[ω]`), the **only** non-identity transitions observed were the exact 6 intra-channel rank-doubling maps:
     `{P_A→P_B, SQ_A→SQ_SQ, SQ_B→SQ_SQ, C_A→C_C, SQ_A_C_A→C_C, SQ_B_C_A→C_C}`.
   - In particular, `5⁷ = 78,125` (`e = 7 = 2·2 + 3 ⇒ B = 2`) is `SQ_B_C_A` in `ℤ`, migrates `SQ_B_C_A → C_C` in `ℤ[i]`, and stays `SQ_B_C_A` in `ℤ[ω]`; symmetrically, `7⁷ = 823,543` is `SQ_B_C_A` in `ℤ`, stays `SQ_B_C_A` in `ℤ[i]`, and migrates `SQ_B_C_A → C_C` in `ℤ[ω]`.
   - Cross-channel species shifts occurred **strictly** on `2 ∣ N` (`14,825` cases in `ℤ → ℤ[i]`) and `3 ∣ N` (`10,042` cases in `ℤ → ℤ[ω]`).
3. **Gauge Crosswalks (`0` Failures):**
   - `Q1`-primary vs conjugate-pair (`u = 1`) gauge: `(-i)^{Ω_{1(4)}(N)} · ∏_{Q1} π_k^{e_k} = (N, 0)` verified across all **`25,002`** odd integers (`0` failures).
   - `S6`-primary vs conjugate-pair (`u = 1`) gauge: `(-ω)^{Ω_{1(3)}(N)} · ∏_{S6} π_k^{e_k} = (N, 0)` verified across all **`33,336`** `3 ∤ N` integers (`0` failures).
4. **3-Channel 2D Gaussian RSC Telescoping Along `ColumnLatticeClock` Scan Lines vs `H_{π,e}` Bandpass:**
   - Across `π ∈ {(2,1), (1,2), (3,2), (4,1)}` (`e ∈ {1, 2}`) in `Q1` up to norm `5,000`, all **`2,453`** consecutive scan-line 3-channel telescoping sums `tR_g + tS_g + tC_g = α_{k+1} - α_k` matched identically (`0` mismatches), while `H_{π,e}` Poisson bandpass checks (`4k`, `k = 1..3`) matched dual sums to **`max_rel_err = 4.607 × 10⁻¹⁵`**.
   - Stepping `e = 1 → e = 2` on a `ColumnLatticeClock` scan line (`π² ∣ α`, locking `π` out of `R` into `S/C`) sharply collapses `tR_g` norm share while concentrating energy in `tS_g + tC_g`:
     - `π = (2,1)`: `tR_g` drops `0.421488 → 0.116592` (`tS_g + tC_g: 0.578512 → 0.883409`; `H_{π,e}` energy `395.0078 → 76.0000`).
     - `π = (1,2)`: `tR_g` drops `0.449240 → 0.117842` (`tS_g + tC_g: 0.550760 → 0.882158`).
     - `π = (3,2)`: `tR_g` drops `0.386016 → 0.007371` (`tS_g + tC_g: 0.613984 → 0.992629`; `H_{π,e}` energy `1163.0078 → 56.5074`).
     - `π = (4,1)`: `tR_g` drops `0.163091 → 0.002083` (`tS_g + tC_g: 0.836909 → 0.997916`; `H_{π,e}` energy `1535.0078 → 34.7401`).

---

## 4. `R7-GUARD-T5` Zero-Density Exponent Sweep & `σ_v` Optimization

1. **Exact `R7-A3` Benchmark Verification:** At `log10(Q) = 12, ε = 10⁻⁴, A = 2.40, σ_v = 1.0`, `δ_42(0) = 0.00035142`, `k_req = 160.39` (`vs_siegel`) / `246.14` (`vs ε/100`), matching `R7-A3` verbatim.
2. **Zero-Density Exponent Sweep (`A ∈ {2.40, 30/13, 2.15, 2.00}`, `σ_v = 1.0`):**

| `log10(Q)` | `ε` | `A = 2.40` (Huxley) (`self / ε/100`) | `A = 30/13` (Guth–Maynard) | `A = 2.15` | `A = 2.00` (Density Hyp.) | `σ_v ∈ [0.1, 4.0]` Opt (`A = 2.40`, `self / ε/100`) | `σ_v ∈ [0.1, 4.0]` Opt (`A = 2.00`, `self / ε/100`) |
|---|---|---|---|---|---|---|---|
| `6` | `1e-3` | `207.69 / 400.36` | `207.52 / 400.15` | `207.23 / 399.81` | `206.96 / 399.48` | `158.78 / 340.31` (`σ_v*=4.0`) | `158.09 / 339.45` (`σ_v*=4.0`) |
| `6` | `1e-4` | `251.62 / 423.20` | `251.45 / 422.99` | `251.14 / 422.65` | `250.86 / 422.32` | `207.60 / 372.02` (`σ_v*=4.0`) | `206.86 / 371.15` (`σ_v*=4.0`) |
| `6` | `1e-6` | `315.09 / 452.80` | `314.91 / 452.60` | `314.59 / 452.26` | `314.29 / 451.93` | `279.02 / 413.03` (`σ_v*=4.0`) | `278.23 / 412.17` (`σ_v*=4.0`) |
| `12` | `1e-3` | `130.21 / 218.90` | `130.04 / 218.70` | `129.76 / 218.37` | `129.49 / 218.06` | `104.64 / 188.71` (`σ_v*=4.0`) | `103.94 / 187.88` (`σ_v*=4.0`) |
| `12` | `1e-4` | `160.39 / 246.14` | `160.22 / 245.95` | `159.92 / 245.62` | `159.64 / 245.30` | `136.01 / 218.48` (`σ_v*=4.0`) | `135.28 / 217.64` (`σ_v*=4.0`) |
| `12` | `1e-6` | `210.78 / 288.66` | `210.60 / 288.47` | `210.29 / 288.14` | `210.00 / 287.83` | `188.94 / 264.92` (`σ_v*=4.0`) | `188.18 / 264.09` (`σ_v*=4.0`) |
| `24` | `1e-3` | `80.04 / 119.71` | `79.87 / 119.52` | `79.58 / 119.19` | `79.31 / 118.89` | `66.83 / 104.57` (`σ_v*=4.0`) | `66.13 / 103.76` (`σ_v*=4.0`) |
| `24` | `1e-4` | `98.23 / 138.40` | `98.06 / 138.21` | `97.77 / 137.89` | `97.49 / 137.58` | `85.25 / 123.94` (`σ_v*=4.0`) | `84.52 / 123.13` (`σ_v*=4.0`) |
| `24` | `1e-6` | `131.49 / 171.11` | `131.31 / 170.92` | `131.01 / 170.59` | `130.72 / 170.29` | `119.16 / 157.83` (`σ_v*=4.0`) | `118.40 / 157.02` (`σ_v*=4.0`) |

3. **Honest Guardrail Verdict (`R7-GUARD-T5` Refined):**
   - **Why `A` barely shifts `k_req` (`Δk ≈ 0.7–0.9` from `2.40 → 2.00`):** At `k ≥ 66`, `u_Y = ½ k log Q ≥ 33 log Q ≫ A log Q`, so the `Q^{A(1-σ)}` zero-density slope is completely dominated by `GRH61a`'s boundary collar `σ = 1 - δ_42(0)` near `γ = 0`.
   - **Why `σ_v` hits a hard edge/tradeoff:** Inside `σ_v ∈ [0.1, 4.0]`, `k_req` decreases monotonically to the boundary `σ_v = 4.0` (e.g. `202.57` at `σ_v = 0.1` → `160.39` at `1.0` → `136.01` at `4.0` for `(12, 1e-4, A=2.40)`), yet the minimum `k_req` across all `36` cases remains **`66.13 > 12`**. Pushing `σ_v` further (`8..128` at `(12, 1e-4)`) reveals the exact physical saddle-wall: `k_req` bottoms out around `σ_v ≈ 64` at **`90.92`** (`Huxley`) / **`90.23`** (`DensityHyp`), still `> 7.5×` above `k = 12`, and then explodes quadratically via `k_deep ≈ 2A + σ_v²/(2 log Q)` (`171.16` at `σ_v = 96`, `299.87` at `σ_v = 128`). Thus neither tightening `A → 2.0` nor tuning `σ_v` alone reaches `k ≤ 12` without an amplified / mollified zero-density input or wider `δ_42(0)` Deuring–Heilbronn collar.
