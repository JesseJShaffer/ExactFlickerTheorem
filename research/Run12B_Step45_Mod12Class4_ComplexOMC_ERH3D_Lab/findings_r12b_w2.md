# Findings `R12B-W2` — 2D Complex OMC (`ℤ[i]` / `ℤ[ω]`), Exact `Fraction` Cayley-Angle `X^k` & Newton Shadow Bomb, and `Ω`-Depth / Squarefull / Smooth-Tail Decay up to `(6!)² = 518,400`

- **Run ID:** `Run12B-Step45-Mod12Class4-ComplexOMC-ERH3D-Lab-W2`
- **Lean Anchor Bridge:** `Goldbach/Research/PairedContinuation/ComplexOMCAndRational3DInversionBridge.lean` (`12A` `L2`), `RiemannHypothesis/Research/ImaginaryPvenWellOrderAndBurauGapBridge.lean` (`PVEN-GUARD-E1`), `Goldbach/Research/PairedContinuation/OddChannelInvarianceMod12AndSquierConeBridge.lean` (Squier `H_3` cone)
- **Script:** `research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/probe_r12b_w2_complex_omc_zi_zw_cayley_xk_flog_decay.py` (pure Python 3 stdlib only, zero third-party packages)
- **Runtime (`OPENBLAS_NUM_THREADS=1 python3 -B`):** `9.3546 s` (Run 1) / `9.5353 s` (Run 2), strictly `< 180 s`
  - Section breakdown (Run 2): Part A `0.6258 s`, Part B `4.3617 s`, Part C `4.5164 s` (stored strictly outside `"results"`)
- **Receipt:** `research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/receipt_r12b_w2.json` (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`)
- **Compact Canonical `"results"` SHA-256 (`2×` Byte-Identical):** `85fbd149e1e0d55e77eef53f01b2a3152966d0f9cd60d6357a0ddb4d58b24a07`
- **`NFF-LAW-2c+` Audit (`--mode eft`):** `PASS` (`0` violations on script and receipt, `0` `.csv` files)

---

## 0. Native EFT Operator Receipts (`#016` Pulses & `#013` Wave-Shear)

All `9` counters in `native_operator_receipts` are strictly positive non-boolean integers totaling **`39,188,425`**:
- `division_difference_pulses`: `38,123,736` (`#016` `b_pulse_z`)
- `flog_omega_factorizations`: `518,399`
- `gaussian_norm_pulses`: `232,471` (`#016` `b_pulse_gauss`)
- `eisenstein_norm_pulses`: `150,563` (`#016` `b_pulse_eisen`)
- `wave_shear_witness_checks`: `122,997` (`#013` `A * t_wave + r_slot == d * u_cof + rem`)
- `complex_lpf_owner_checks`: `38,491`
- `newton_shadow_bomb_checks`: `1,086`
- `cayley_fraction_harmonic_checks`: `640`
- `complex_omc_target_checks`: `42` (`24` Gaussian + `18` Eisenstein)

---

## 1. Part (A) — 2D Complex OMC on `ℤ[i]` and `ℤ[ω]`

### 1.1 Guardrail Verification (`IG-LPF-GUARD-1`, `PVEN-GUARD-E1`, `COMPLEX-OMC-GUARD-1` & `ℤ[ω]` Real-Axis Analogue)

- **`IG-LPF-GUARD-1` (`ℤ[i]` Norm-5 Tie-Break):** Using lexicographic key `(norm, re, im)`, `(1, 2) ≺ (2, 1)` at norm `5`, both divide `(5, 0)` via `b_pulse_gauss`, and exact `#016` LPF assignment gives `LPF((5, 0)) = (1, 2)` with `Ω_{ℤ[i]}(5, 0) = 2`.
- **`PVEN-GUARD-E1` (`ℤ[ω]` Dyadic Pre-Filter):** In `S_6` (`0 ≤ b < a`), `(4, 2) = (2, 0) · (2, 1)` has norm `12 < N(2, 0)² = 16`, with `b_pulse_eisen((2, 0), (4, 2)) = 1` and `b_pulse_eisen((2, 1), (4, 2)) = 1`, yet `LPF((4, 2)) = (2, 1)` (norm `3 < 4`). Across `S_6` with `N(a, b) ≤ 10,000`, **`506 / 1,509` (`33.5321%`)** of even-norm composites are owned away from `(2, 0)` by `(2, 1)`.
- **`COMPLEX-OMC-GUARD-1` (`ℤ[i]` 1D Real-Axis Collapse):** Across `15` targets `E = (4k, 0)` (`k = 1..15`, `E_0 = 4..60`), the collapsed 1D real-axis box `b = 0` yields **`W = 0` on `15 / 15` targets** (`100%` collapse), whereas 2D midpoint-centered Complex OMC recovers `(20, 0) = (10, 3) + (10, -3)` (`N = 109` prime) and `W = 112` on `R = 12`.
- **`R12-GUARD-ZW1` (`ℤ[ω]` Real-Axis Analogue):** On `ℤ[ω]`, real-axis Eisenstein primes `(a, 0)` require `a ≡ 2 (mod 3)`, so 1D real-axis sums `(a, 0) + (b, 0)` satisfy `E_0 ≡ 1 (mod 3)`. Testing `30` even real targets `E_0 = 4..62` confirms **`W = 0` identically on `20 / 20` targets with `E_0 ≢ 1 (mod 3)`** (`6k` and `6k + 2`), while `E_0 ≡ 1 (mod 3)` (`6k + 4`) reaches `max W = 7`.

### 1.2 Scaled 2D Midpoint-Centered Complex OMC (`R = 12` around `M = E/2`, `N(E) ≤ 25,000`)

Both exact 2D 6-cardinality conservation laws (`|P_low| = W + |A_miss|` with `∑_π |H_π^{LPF}| = |A_miss|`, and `W + |W_win| = |P_low| + |P_up| + |CC|`) and pairwise-disjoint LPF owner partitions hold identically across **`24 / 24` Gaussian** (`min W = 13`, `max W = 120`, total `W = 1,146`) and **`18 / 18` Eisenstein** (`min W = 18`, `max W = 114`, total `W = 1,003`) targets:

| Ring (`Targets`) | Conservation Laws & Disjoint LPF | `min W` / `max W` | Total `W` | `α ∈ C` Ratio | `β ∈ C` Ratio | Both `α, β ∈ C` Ratio |
|---|---|---:|---:|---:|---:|---:|
| **`ℤ[i]` (`24` targets)** | `24/24` PASS (`100%`) | `13` / `120` | `1,146` | `0.550611` (`631/1146`) | `0.542757` (`622/1146`) | `0.381326` (`437/1146`) |
| **`ℤ[ω]` (`18` targets)** | `18/18` PASS (`100%`) | `18` / `114` | `1,003` | `0.601196` (`603/1003`) | `0.601196` (`603/1003`) | `0.376869` (`378/1003`) |

Selected target breakdown (`W_win = 611..625`):

| Ring | Family | `E` | `N(E)` | `|W_win|` | `|P_low|` | `|P_up|` | `W(E)` | `|A_miss|` | `|CC|` | Distinct `LPF` Owners | Both `∈ C` Ratio |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ℤ[i]` | `4k` | `(20, 0)` | `400` | `615` | `157` | `157` | `112` | `45` | `413` | `8` | `0.428571` |
| `ℤ[i]` | `4k` | `(120, 0)` | `14,400` | `625` | `91` | `91` | `48` | `43` | `491` | `14` | `1.000000` |
| `ℤ[i]` | `4k` | `(156, 0)` | `24,336` | `625` | `92` | `92` | `30` | `62` | `471` | `16` | `1.000000` |
| `ℤ[i]` | `4k+2` | `(142, 0)` | `20,164` | `625` | `87` | `87` | `13` | `74` | `464` | `16` | `1.000000` |
| `ℤ[i]` | `4k+2` | `(158, 0)` | `24,964` | `625` | `94` | `94` | `25` | `69` | `462` | `18` | `1.000000` |
| `ℤ[i]` | `diag` | `(111, 111)` | `24,642` | `625` | `88` | `90` | `28` | `60` | `475` | `13` | `0.000000` |
| `ℤ[i]` | `skew` | `(150, 50)` | `25,000` | `625` | `88` | `88` | `32` | `56` | `481` | `18` | `0.375000` |
| `ℤ[ω]` | `real_6k` | `(156, 0)` | `24,336` | `625` | `108` | `108` | `40` | `68` | `449` | `15` | `1.000000` |
| `ℤ[ω]` | `real_6k+2` | `(152, 0)` | `23,104` | `625` | `107` | `107` | `18` | `89` | `429` | `14` | `1.000000` |
| `ℤ[ω]` | `real_6k+4` | `(154, 0)` | `23,716` | `625` | `110` | `110` | `26` | `84` | `431` | `14` | `1.000000` |
| `ℤ[ω]` | `diag` | `(150, 150)` | `22,500` | `625` | `118` | `118` | `48` | `70` | `437` | `17` | `0.000000` |
| `ℤ[ω]` | `skew` | `(170, 70)` | `21,900` | `625` | `118` | `118` | `40` | `78` | `429` | `17` | `0.000000` |

*Geometric Squier Cone note:* For real-axis targets with `N(E) ≥ 6,400`, the `R = 12` midpoint box lies strictly inside the Squier cone `C` (`both ∈ C` ratio `= 1.0`), whereas on diagonal targets `(A, A)` (`arg(M) = 45°` in `ℤ[i]` and `60°` in `ℤ[ω]`), the midpoint box lies outside `C` (`both ∈ C` ratio `= 0.0` at large `N`), yielding overall bilateral `C`-survival `38.13%` (`ℤ[i]`) and `37.69%` (`ℤ[ω]`).

- **Aggregate Native `Ω` Depth Histograms:**
  - `ℤ[i]` `A_miss` (`1,522` composites): `{2: 1096, 3: 366, 4: 52, 5: 7, 8: 1}` (`72.01%` semiprime in `ℤ[i]`).
  - `ℤ[i]` `CC` lower (`10,774` composites): `{2: 3568, 3: 3445, 4: 1944, 5: 964, 6: 483, 7: 228, 8: 90, 9: 26, 10: 17, 11: 4, 12: 4, 13: 1}`.
  - `ℤ[ω]` `A_miss` (`1,657` composites): `{2: 1120, 3: 425, 4: 82, 5: 24, 6: 5, 8: 1}` (`67.59%` semiprime in `ℤ[ω]`).
  - `ℤ[ω]` `CC` lower (`7,881` composites): `{2: 3147, 3: 2271, 4: 1040, 5: 331, 6: 77, 7: 12, 8: 3}`.

---

## 2. Part (B) — Exact `Fraction` Cayley-Angle `X^k` Harmonics & Newton Shadow Bomb

### 2.1 Cayley-Angle `X^k` & Chebyshev `T_k` Exact `Fraction` Identities (`p ≤ 1,000`, `k = 1..8`)

Across **all `80` split primes `p ≤ 1,000` (`p ≡ 1 mod 4`)** and **`k = 1..8`** (`640 / 640` exact `Fraction` assertions):
- `cayleyU(π^k) == qComplexPow(cayleyU(π), k)` (`0` failures),
- `Re(cayleyU(π^k)) == chebyshevT(k, (a² - b²)/p)` (`0` failures),
- `Re² + Im² == 1` (`0` failures).
- **Selective Chebyshev `T_k` Harmonic Notching (`k = 2, 3, 4`):**
  - **`T_2(x) > 0 ⟺ b⁴ + a⁴ > 6 a² b²` (`100%` algebraic equivalence with Squier `H_3` Cone `C`):** `39 / 80` (`0.4875`) primes have `T_2 > 0`; `mean T_2 = -0.033645`, `mean T_2² = 0.474038`, notch `mean(1 - T_2²) = 0.525962`.
  - **`k = 3`:** `55 / 80` (`0.6875`) have `T_3 > 0`, `mean T_3 = 0.271196`, `mean T_3² = 0.489848`, `mean(1 - T_3²) = 0.510152`.
  - **`k = 4`:** `38 / 80` (`0.4750`) have `T_4 > 0`, `mean T_4 = -0.051924`, `mean T_4² = 0.454972`, `mean(1 - T_4²) = 0.545028`.
  - Cross-means: `E[T_2 T_3] = -0.367257`, `E[T_2 T_4] = -0.026975`, `E[T_3 T_4] = -0.237554`.
- Representative exact `Fraction` values (`π = (a, b)` with `0 < a < b`):
  - `p = 5`, `(1, 2)`: `x = -3/5`, `T_2 = -7/25` (`∉ C`), `T_3 = 117/125`, `T_4 = -527/625`
  - `p = 17`, `(1, 4)`: `x = -15/17`, `T_2 = 161/289` (`∈ C`), `T_3 = -495/4913`, `T_4 = -31679/83521`
  - `p = 997`, `(6, 31)`: `x = -925/997`, `T_2 = 717241/994009` (`∈ C`), `T_3 = -407437525/991026973`, `T_4 = 40815412081/988053892081`

### 2.2 `#013` `p^k` Shear-Ray Periods `p^k / gcd(A, p^k)` (Zero `math.gcd`) & Newton Shadow Bomb

- **Fixed-prime `#016` peeling (`peel_prime_valuation`):** Verified across `7` anchors (`24, 120, 720, 840, 2310, 5040, 518400`) × `7` primes (`2, 3, 5, 7, 11, 13, 17`) × `k = 1..5`:
  - At `A = 6! = 720` (`v_2=4, v_3=2, v_5=1`): `2^4` has period `1`, `3^2` has period `1` (`3^4` has period `9`), `5^1` has period `1` (`5^2` has period `5`), `7^2` has period `49`.
  - At `A = K(4, 4) = 840` (`v_2=3, v_3=1, v_5=1, v_7=1`): `7^1` locks to period `1`, `7^2` has period `7` (vs. `49` at `6!`), `3^2` has period `3`.
  - At `A = (6!)² = 518,400` (`v_2=8, v_3=4, v_5=2`): `2^k` (`k ≤ 8`), `3^k` (`k ≤ 4`), and `5^2` all lock to period `1` (`5^4` has period `25`).
- **Newton Shadow Bomb (`x = p^e c = D T²`, `Δ³ = 0`):**
  - `Δ³(D (A j + r)²) == 0` and `Δ² == 2 D A²` verified across **`45 / 45`** `(A, D, r)` families.
  - Squared-gear orbits `u' = p² u + (1 - p²) E mod q` verified: `(p=5, E=720, q=13) → period 2 | 6`, `(7, 720, 17) → 8 | 8`, `(11, 5040, 29) → 14 | 14`, `(13, 5040, 31) → 15 | 15`.
  - Exact Wave-0-anchored Shadow Bomb composite census on `[A, A²)`:

| Frame | `[lo, hi)` | Integers | Primes (`P_A`) | Squarefree Composites (`T=1`) | Pure Square Bombs (`D=1, T>1`) | Mixed Bombs (`D>1, T>1`) | Total Bombs (`T>1`) | Bomb Share | `max ρ_A / ρ_B` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `4! = 24` | `[24, 576)` | `552` | `96` | `239` | `19` | `198` | `217` | `0.393116` | `5 / 5` |
| `5! = 120` | `[120, 14400)` | `14,280` | `1,656` | `7,021` | `109` | `5,494` | `5,603` | `0.392367` | `7 / 6` |
| `6! = 720` | `[720, 518400)` | `517,680` | `42,810` | `271,895` | `693` | `202,282` | `202,975` | `0.392086` | `10 / 7` |

*(Note: `1 - 6/π² ≈ 0.392073` — the exact `[720, 518400)` powered Shadow Bomb share `0.392086` matches `1 - 1/ζ(2)` to `4` decimal places!)*

---

## 3. Part (C) — `Ω`-Depth Distributions, External Squarefull Shares & Smooth-Tail Decay to `N = 518,400 = (6!)²`

Factorizing all `518,399` integers `2 ≤ x ≤ 518,400` strictly via `#016` `b_pulse_z` + `#013` Wave-Shear (`π(518,400) = 42,938`; exact `0` external squarefull hits for `q > 720` since `721² > 518,400`):

### 3.1 Prefix Frames `[2, N]` — `Ω`-Depth (`k = 1..7, 8+`), External Squarefull (`q > N_anchor`) & Smooth-Tail Decay

| Frame (`Kind`) | `N` | `N_anc` | `Ω = 1..7, 8+` Counts | Ext. Sqfull (`All` / `Coprime`) | `Ψ(N, y_smooth)` (`Share`) | Dickman `u` / `ρ(u)` | `1/(2N_base)!` |
|---|---:|---:|---|---|---|---|---|
| `5! = 120` (`Fac`) | `120` | `5` | `30, 39, 28, 13, 7, 2, 0, 0` | `1.6807%` / `3.2258%` | `35` (`29.1667%`, `y=5`) | `2.9746` / `5.113e-2` | `2.756e-7` |
| `7# = 210` (`Prim`) | `210` | `7` | `46, 68, 49, 27, 13, 4, 2, 0` | `0.9569%` / `4.2553%` | `67` (`31.9048%`, `y=7`) | `2.7479` / `8.108e-2` | `1.147e-11` |
| `6! = 720` (`Fac`) | `720` | `6` | `128, 218, 178, 103, 54, 22, 11, 5` | `3.7552%` / `4.7120%` | `75` (`10.4167%`, `y=5`) | `4.0879` / `3.918e-3` | `2.088e-9` |
| `K(4,4) = 840` (`K-or`) | `840` | `7` | `146, 252, 207, 124, 61, 30, 13, 6` | `1.7878%` / `2.6178%` | `130` (`15.4762%`, `y=7`) | `3.4603` / `1.759e-2` | `1.147e-11` |
| `11# = 2,310` (`Prim`) | `2,310` | `11` | `343, 658, 583, 368, 190, 96, 41, 30` | `1.6457%` / `2.2965%` | `282` (`12.2078%`, `y=11`) | `3.2299` / `2.963e-2` | `8.897e-22` |
| `7! = 5,040` (`Fac`) | `5,040` | `7` | `675, 1372, 1286, 839, 455, 227, 104, 81` | `2.6196%` / `3.0408%` | `265` (`5.2579%`, `y=7`) | `4.3811` / `1.848e-3` | `1.147e-11` |
| `K(20,3) = 9,240` (`K-or`) | `9,240` | `11` | `1145, 2441, 2365, 1582, 884, 444, 208, 170` | `1.9374%` / `2.1886%` | `504` (`5.4545%`, `y=11`) | `3.8080` / `7.802e-3` | `8.897e-22` |
| `(6!)² = 518,400` (`Sq`) | `518,400` | `6` | `42938, 112102, 130929, 101285, 62778, 34415, 17583, 16369` | `5.0023%` / `5.0145%` | `444` (`0.0856%`, `y=5`) | `8.1758` / `1.746e-8` | `2.088e-9` |

- **Sathe–Selberg Comparison at `(6!)² = 518,400` (`log log 518,400 = 2.577`):**
  - `k = 1`: obs `42,938` vs. Sathe–Selberg `39,396.58` (`1.0899×`)
  - `k = 2`: obs `112,102` vs. Sathe–Selberg `105,088.78` (`1.0667×`, Poisson `101,527.67`)
  - `k = 3`: obs `130,929` vs. Sathe–Selberg `131,631.48` (`0.9947×`, Poisson `130,821.86`)
  - `k = 4`: obs `101,285` vs. Sathe–Selberg `114,367.56` (`0.8856×`, Poisson `112,378.95`)
  - `k = 5`: obs `62,778` vs. Sathe–Selberg `92,814.61` (`0.6764×`, Poisson `72,402.05`)
  - `k = 6`: obs `34,415` vs. Sathe–Selberg `247,942.53` (`0.1388×` — **`z = 1.940` nears `p = 2` pole `z = 2`**, Poisson `37,317.01`)
  - `k = 7`: obs `17,583` vs. Poisson `16,028.08`, **`Sathe–Selberg pole-blocked (z = 2.328 ≥ 2)`** (`R12-GUARD-SATHE1`).

### 3.2 Wave-1 & `7!`-Aligned Slices up to `518,400 = (6!)²`

| Slice | Interval | Width | `N_anc` | `Ω = 1` (Primes) | `Ω = 2..4` | `Ω ≥ 5` | Ext. Sqfull (`All` / `Coprime`) | Smooth Anchor Share |
|---|---|---:|---:|---:|---:|---:|---|---|
| `Wave1_5!` | `[121, 240]` | `120` | `5` | `22` | `85` | `13` | `3.3333%` / `6.2500%` | `10.8333%` |
| `Wave1_7#` | `[211, 420]` | `210` | `7` | `35` | `146` | `29` | `2.3810%` / `4.1667%` | `13.3333%` |
| `Wave1_6!` | `[721, 1440]` | `720` | `6` | `100` | `505` | `115` | `4.5833%` / `5.2083%` | `2.9167%` |
| `Wave1_K(4,4)` | `[841, 1680]` | `840` | `7` | `117` | `584` | `139` | `2.6190%` / `2.6042%` | `5.1190%` |
| `Wave1_11#` | `[2311, 4620]` | `2,310` | `11` | `280` | `1,599` | `431` | `1.9913%` / `1.6667%` | `4.2857%` |
| `Wave1_7!` | `[5041, 10080]` | `5,040` | `7` | `562` | `3,466` | `1,012` | `2.9167%` / `3.0382%` | `1.4484%` |
| `Wave1_K(20,3)` | `[9241, 18480]` | `9,240` | `11` | `971` | `6,324` | `1,945` | `2.1320%` / `2.3438%` | `1.6775%` |
| `7!_t10` | `[50401, 55440]` | `5,040` | `7` | `456` | `3,404` | `1,180` | `2.9960%` / `3.2118%` | `0.3175%` |
| `7!_t50` | `[252001, 257040]` | `5,040` | `7` | `396` | `3,334` | `1,310` | `3.0159%` / `3.0382%` | `0.0992%` |
| `7!_t101` | `[509041, 514080]` | `5,040` | `7` | `383` | `3,307` | `1,350` | `2.9563%` / `2.9514%` | `0.0397%` |
| `6!_t719_top` | `[517681, 518400]` | `720` | `6` | `53` | `467` | `200` | `4.8611%` / `5.7292%` | `0.1389%` |
| `7!_tail` | `[513361, 518400]` | `5,040` | `7` | `391` | `3,288` | `1,361` | `3.1548%` / `3.4722%` | `0.0595%` |

---

## 4. Disjoint `R12-GUARD-*` & `R12-POS-*` Summary (Zero Collisions with `223` Registry Rules)

- **`R12-POS-OMC1`:** 2D midpoint-centered Complex OMC around `M = E/2` satisfies both 6-cardinality conservation laws and disjoint LPF owner partitions across all `24` Gaussian (`min W = 13`) and `18` Eisenstein (`min W = 18`) targets up to `N(E) ≤ 25,000`, rescuing `100%` of 1D collapsed real-axis targets (`COMPLEX-OMC-GUARD-1` & `R12-GUARD-ZW1`).
- **`R12-POS-CAY1`:** Exact `Fraction` Cayley-Angle `X^k` identities (`cayleyU(π^k) = (cayleyU(π))^k`, `Re = T_k((a²-b²)/p)`) hold across `80 / 80` split primes `p ≤ 1,000` (`k = 1..8`, `640 / 640` checks), with `T_2 > 0 ⟺ b⁴ + a⁴ > 6 a² b²` (Squier `H_3` cone `C`).
- **`R12-POS-FLOG1`:** Up to `(6!)² = 518,400`, external squarefull shares `q² (q > N_anchor)` stabilize around `~5.00%` (`N_anchor = 6`), `~2.95%–3.47%` (`N_anchor = 7`), and `~2.19%–2.34%` (`N_anchor = 11`), while `5`-smooth tail shares fall from `29.1667%` (`5!`) to `0.0856%` (`(6!)²`, `0.0397%` on `[509041, 514080]` for `7`-smooth).
- **`R12-GUARD-ZW1`:** In `ℤ[ω]`, 1D real-axis sums `(a, 0) + (b, 0)` force `E_0 ≡ 1 (mod 3)`, collapsing `W = 0` identically on `2/3` of even real targets (`E_0 ≡ 0, 2 mod 3`) unless lifted to 2D Complex OMC.
- **`R12-GUARD-SATHE1`:** At finite Factorial/Squarorial scales (`N ≤ 518,400`), the Sathe–Selberg `G((k-1)/log log X)` factor hits its `p = 2` pole (`z ≥ 2`) at `k ≥ 7` (with `z = 1.940` already inflating `k = 6` to `247,942.5` vs. `34,415` observed), bounding naive `G(z)` use on high-`Ω` tails.
