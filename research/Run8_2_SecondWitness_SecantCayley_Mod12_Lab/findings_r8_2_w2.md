# Run 8.2 Worker 2 (`R8.2-W2`) Findings: 3-Mode Geometric Ablation (`Secant-Parabola` vs. `Dual Cayley Triangles + CayleyCone` vs. `Joint A + B`)

> **Strict `NFF-LAW-2c` & Isolation Compliance:**
> Executed via `/home/nothideokuze/VirtualFiles/venv/bin/python3 -B` in **`20.66 s`** (`< 300 s`) using pure integer-division `#016`/`#020` `b_pulse` / `tdm_endpoint_pulse` and live Wave-0 $\xrightarrow{\Phi_{0 \to t}}$ Wave-$t$ RASTER propagation (`A = 720`, `max_n = 1,002,000`, `422,350` live `#013` composite slots). Zero `.lean` edits, zero `lake`/`lean` invocations, zero `gcd` calls, zero 3-arg `pow`, zero flat `[0..max_n]` lookup tables, **`total_forbidden_hits = 0`** across all `4` owned files, **`audit_passed: true`**, and **`all_checks_ok: true`**.

---

## 1. Native Operator Receipts & Verification Summary

| Receipt Counter (`receipt_r8_2_w2.json`) | Verified Count (`> 0`) | Scope Covered |
|---|---:|---|
| `wave_shear_live_carrier_checks` | **`422,350`** | Full live Wave-0 $\to$ Wave-$t$ RASTER (`A = 720`, `max_n = 1,002,000`, `168` Square-Cutoff primes `<= 1000`) |
| `secant_parabola_ptolemy_checks` | **`124,817,891`** | `secantProduct == secantW == 2*S(r,M)-(r+M)` strict antitonicity + `T1.1–T1.5` Ptolemy (`q <= 73` & `q <= isqrt(M+r)`) |
| `cayley_triangle_cone_checks` | **`997,084`** | Dual areas, cyclic Ptolemy, `-M^2` power, `T04` slopes, Pyelotomy wedges, Mod-12 `r % 6`, Wave-Sum `#14` `CayleyCone` |
| `joint_secant_cayley_weld_checks` | **`869,152`** | Exact 5-way joint weld across all `867,690` Goldbach radii (`12` targets) + all `1,462` Legendre radii (`4` scales) |
| `plucker_insertion_drop_checks` | **`323,127`** | Exact Plücker–Ptolemy LHS `==` `8 M^2 (y-x)(z-y)(M^2 + xz)` across consecutive `R_1, R_2, R_3, CC` triples |
| `legendre_shell_secant_cayley_checks` | **`2,195`** | Legendre `T_{z4}(S)` (`S ∈ {50, 100, 316, 1000}`, `M_shell = S^2 + S`, `r ∈ [1, S - 1]`) |

---

## 2. Clean 3-Column Ablation Table (`Mode A` vs. `Mode B` vs. `Mode A + B`)

| Criterion / Metric | **Mode A: Secant-Parabola + Ptolemy Alone** | **Mode B: Dual Cayley Triangles + `CayleyCone` Alone** | **Mode A + B: Joint Weld + `B03` + Pyelotomy + Legendre** |
|---|---|---|---|
| **Exact Algebraic Identities (`0` Exceptions)** | `secantProduct == secantW == S_hat(r,M) - (r+M)`, `strict_antitone` & `injective`, `J_q = W + q r^2`, Universal Odd-Prime Ptolemy (`T1.1–T1.5`) across `q <= 73` (`0` mismatches) | `dualAreaUpper/Lower`, cyclic Ptolemy, `-M^2` circle power, `T01` cells, `T04` slopes `(t, w, v)` & sector `k`, Pyelotomy wedges, Mod-12 `r % 6`, `B03` balance, Wave-Sum `#14` `CayleyCone` (`x^2 + y^2 == norm^2`), Plücker Insertion-Drop (`0` mismatches) | **All Mode A + Mode B identities** PLUS **5-way joint weld** (`xNum == W`, `yNum == A_+ + A_-`, `norm - yNum == (M-r)^2`, `norm + yNum == (M+r)^2`, `norm == gaussNormSq(M+ri)`), pole lock (`q \| xNum ∧ q \| (yNum ± norm)`), and `q ≡ 3 (4) ∧ q ∤ M => q ∤ norm` (`0` exceptions) |
| **Goldbach `60,060+{0..10}` (`90,090` odd radii; `4,128 R_1`, `6,974 R_2`, `8,380 R_3`, `57,852 CC`)** | **Ptolemy `q <= 73`:** `R_1` recall `100%`, `R_1` precision `65.04%` (`4,128 / 6,347`); `R_3` hi-arm recall **`100.00%`**; `R_2` hi-arm recall `63.48%` (`E00`)–`85.43%` (`E08`); `CC` both-arms recall `87.18%–94.44%` (`>=1` arm `99.32%–99.85%`). **Square Cutoff `q <= 300`:** `100.00%` exact arm separation (`0` errors). | **Sector `W/S`:** `k=1`: `4.21%`, `k=2`: `4.24%`, `k>=3`: `4.95%` (`+17.5%` relative lift in Extremis `M-r <= M/2`, `CC/S` drops `~2.5 pp`). **Insertion-Drop (`E_drop / 8M^4`):** `R_1`: `1,628.7–7,600.2` (non-`E00`) vs `R_2`: `649.1–1,227.7` vs `R_3`: `327.0–1,055.7` (`39,657` on `E00`) vs `CC`: **`10.7–14.0`** (`median_gap_prod = 8.0`). | **Joint Sector × Ptolemy `q <= 73`:** `R_1` precision improves from `58.45%–63.00%` (`k=1`) to **`66.98%–70.24%`** (`k>=3`). **Mod-12 `norm` lock:** **`100.00%`** of `R_1` (`4,128/4,128`) satisfy `norm ≡ 1 (mod 12)`; `norm ≡ 5` (`E02/04/08/10`) and `norm ≡ 9` (`E00/06`) have **`0` `R_1`**. **`J_q × norm`:** exact affine lock `J_q = (q-1) norm - (q-2) M^2` (`corr = 1.000000`). |
| **Goldbach `518,400+{0..10}` (`777,600` odd radii; `22,608 R_1`, `47,011 R_2`, `67,029 R_3`, `542,587 CC`)** | **Ptolemy `q <= 73`:** `R_1` recall `100%`, `R_1` precision `42.76%` (`22,608 / 52,869`); `R_3` hi-arm recall **`99.98%–100.00%`**; `R_2` hi-arm recall `61.50%` (`E00`)–`76.60%` (`E02`); `CC` both-arms recall `78.10%–84.65%` (`>=1` arm `98.16%–99.27%`). **Square Cutoff `q <= 881`:** `100.00%` exact arm separation. | **Sector `W/S`:** `k=1`: `2.74%`, `k=2`: `2.75%`, `k>=3`: `3.07%` (`+12.3%` relative lift). **Insertion-Drop (`E_drop / 8M^4`):** `R_1`: `2,151.1–15,924.6` vs `R_2`: `835.9–2,233.0` vs `R_3`: `423.3–2,146.1` vs `CC`: **`10.3–11.4`** (`median_gap_prod = 8.0`). | **Joint Sector × Ptolemy `q <= 73`:** `R_1` precision improves from `39.13%–40.60%` (`k=1`) to **`44.72%–46.79%`** (`k>=3`). **Mod-12 `norm` lock:** **`100.00%`** of `R_1` (`22,608/22,608`) lie in `norm ≡ 1 (mod 12)`; `0` `R_1` in `norm ≡ 5, 9`. **Gaussian `norm` `1000`-roughness (`norm ≡ 1 mod 12`):** enriches `R_1` when `5 \| M` (`E00`: `8.37%` vs `6.84%`; `E10`: `8.86%` vs `6.73%`), anti-correlates when `5 ∤ M` (`E02`: `2.89%` vs `6.11%`). |
| **Legendre `T_{z4}(S)` (`S ∈ {50, 100, 316, 1000}`, `M_shell = S^2 + S`)** | **Even `r` (`729` pairs):** `100% CC` (`2 \| M ± r`). **Ptolemy `q <= 73` on `T_{z4}`-paired:** `100%` `PA-PA` precision at `S=50, 100`; drops to `25.00%` (`S=316`, `1/4`) and `34.88%` (`S=1000`, `15/43`) due to `Q_band ∩ (73, S]`. **Square Cutoff `q <= S`:** `100.00%` exact `PA-PA` vs `PA-Comp` vs `CC` separation across all `4` scales! | **Cayley Sector:** `100%` locked at **`k = 1`** (`r/M_shell < 1/(S+1)`). **Insertion-Drop (`E_drop / 8M^4`):** `S=1000` `PA-PA`: `4,101.2` (`13` triples) vs `PA-Comp`: `64.3` vs `CC`: `7.51` (`3` orders of magnitude separation *only post-hoc* across consecutive class triples). | **5-way weld + `B03`:** `0` exceptions across all `1,462` radii. **Gaussian `norm` `1000`-roughness on `T_{z4}`-paired (`S=1000`):** `PA-PA` rate `25.00%` (`norm` `1000`-rough, `7/28`) vs `24.24%` (`norm` `1000`-hit, `8/33`) — confirming `norm` roughness does **not** separate `PA-PA` from `CC` inside `T_{z4}` once `z_4` and `mod 3` are cleared! |

---

## 3. Mode-by-Mode Quantitative Findings

### 3.1 Mode A Alone (`SecantParabola` + `SecantCubeFloorPtolemyDecoder`)
1. **Exactness Without Factoring:** Across all `867,690` Goldbach odd radii (`12` targets) and all `1,462` Legendre shell radii (`4` scales), `secantProduct(M, r) == secantW(M, r) == S_hat(r, M) - (r + M)` is strictly antitone and injective (`0` exceptions), and the **Universal Odd-Prime Ptolemy Decoder (`T1.4`/`T1.5`)** matches `b_pulse(q, M ± r)` bit-for-bit via `(J_q, D_{q,∓})` across all `20` odd primes `q <= 73` (`0` mismatches across `> 124M` checks).
2. **Arm-Specific Decoding Power (`q <= 73` vs. Square Cutoff):**
   - Because `47^3 = 103,823 > 90,095` and `89^3 = 704,969 < 777,615 < 97^3`, fixed-bank Ptolemy `q <= 73` captures **`100.00%`** of `R_3` (`Ω >= 3`) on all `6` `60k` targets and **`99.98%–100.00%`** of `R_3` on all `6` `518.4k` targets!
   - Conversely, `R_2` semiprimes (`q_1 q_2` with `q_1 > 73`) and `CC` pairs with one prime factor `> 73` leak through the `q <= 73` bank: `R_1` precision in the `q <= 73`-cleared pool is `62.42%–66.04%` at `60k` and drops to `42.38%–43.31%` at `518.4k` (`R_2` upper-arm recall `61.50%–85.43%`, `CC` both-arms recall `78.10%–94.44%`).
   - Extending the Ptolemy bank to Square Cutoff `q <= isqrt(M + r)` (`300` at `60k`, `881` at `518.4k`, `S` at Legendre) achieves **`100.00%` exact separation** of `R_1`, `R_2 ∪ R_3`, `LoComp_HiPrime`, and `CC` (`0` misclassifications). (Ptolemy alone detects *at least one* prime divisor per arm; distinguishing `R_2` from `R_3` requires cofactor `Ω` extraction or `M^2 - r^2 < q^3` Cube-Floor sub-cubic bounds.)

### 3.2 Mode B Alone (`DualCayleyEndpointDecoder` + `CayleyTrianglesPyelotomy` + `CayleyCone`)
1. **Exact Geometric Conservation (`0` Exceptions):** Dual areas `𝒜_+`, `𝒜_-`, cyclic Ptolemy, constant circle power `-M^2`, `T01` quotient cells, `T04` half-angle slopes `(t, w, v)` & reduced-denominator recovery, `pyelotomyOddCofactorWedge` containment on `100%` of `R_2 ∪ R_3`, Mod-12 `r % 6` classes, `B03` Boolean overlap balance `|G| + |H_up| + |H_lo| == |S| + |CC|`, and Wave-Sum `#14` `CayleyCone(xNum, yNum, norm)` Pythagorean closure `xNum^2 + yNum^2 == norm^2` all hold with **`0` exceptions**.
2. **Cayley-Sector Occupancy (`k = (M + r) // (M - r)`):**
   - On Goldbach, `S_odd` splits cleanly into `1/3` `k = 1` (`r < M/3`), `1/6` `k = 2` (`M/3 <= r < M/2`), and `1/2` `k >= 3` (`r >= M/2`, Extremis).
   - Because `M - r` is smaller in `k >= 3` (`<= M/2`), `W/S` is consistently higher in `k >= 3` (`4.95%` at `60k`, `3.07%` at `518.4k`) than in `k = 1` (`4.21%` / `2.74%`) and `k = 2` (`4.24%` / `2.75%`), while `CC/S` is `~1.5–2.5` percentage points lower in `k >= 3`.
   - On Legendre `T_{z4}(S)`, `r < S` forces `100%` of radii into sector `k = 1`.
3. **Plücker–Ptolemy Insertion-Drop Energy (`E_drop = 8 M^2 (y-x)(z-y)(M^2 + xz)`):**
   - Across consecutive triples `(x < y < z)` *within* a fixed class, normalized `E_drop / (8 M^4)` separates `R_1` (`1,628.7–15,924.6`) from `CC` (`10.3–14.0`, `median_gap_prod = 8.0`) by `2–3` orders of magnitude (`R_2`: `649–2,233`; `R_3`: `327–2,146` on non-`E00` or `39,657` on `60,060 E00` where `R_3` is sparse `177` rows).
   - However, Insertion-Drop Energy is strictly a **spacing/density functional** (`(y - x)(z - y)`); at an individual radius `r` (without prior primality/compositeness labels), `(xNum, yNum, norm)` alone cannot classify `R_1` vs. `CC`.

### 3.3 Mode A + B Together (`projRat_ofFrame_secant_parabola` Joint Weld)
1. **5-Way Joint Weld & Pole Lock (`0` Exceptions):** Every Goldbach and Legendre radius (`869,152 / 869,152`) satisfies the exact 5-way weld linking `CayleyCone` to `SecantParabola`, `DualCayleyEndpointDecoder`, and `GaussInt`:
   $$x_{\mathrm{Num}} = W = (M-r)(M+r), \quad y_{\mathrm{Num}} = \mathcal{A}_+ + \mathcal{A}_- = 2Mr, \quad \mathrm{norm} \mp y_{\mathrm{Num}} = (M \mp r)^2, \quad \mathrm{norm} = N_{\mathbb{Z}[i]}(M + ri).$$
   Moreover, `secantJ(q, M, r)` and `CayleyCone.norm` obey the **exact affine identity**:
   $$J_q(M, r) = (q - 1)\,\mathrm{norm}(M, r) - (q - 2)\,M^2 \quad (\text{Pearson } r = 1.000000),$$
   and every Ptolemy strike `q | (M ± r)` locks simultaneously onto `q | xNum` and `q | (yNum ± norm)` (`0` exceptions).
2. **Universal Mod-12 `CayleyCone.norm` Lock (`100%` of `R_1` in `norm ≡ 1 mod 12`):**
   - Across ALL `12` Goldbach targets (`60k` & `518.4k`), **`100.00%` (`26,736 / 26,736`)** of `R_1` witnesses lie exclusively in `CayleyCone.norm ≡ 1 (mod 12)`, while `norm ≡ 9 (mod 12)` (`3 | M ∧ 3 | r` on `E00/E06`) and `norm ≡ 5 (mod 12)` (`3 ∤ M ∧ 3 ∤ r` on `E02/E04/E08/E10`) contain **`0` `R_1` (`0%`)**.
   - Thus attaching Mode A's `q = 3` condition to Mode B's `CayleyCone.norm` collapses the Mod-12 `E00..E10` obstruction split into a single invariant residue `norm % 12 == 1`.
3. **Why `CayleyCone.norm` Roughness Flips Sign Across `{E00, E10}` vs. `{E02, E04, E06, E08}`:**
   - Inside `norm ≡ 1 (mod 12)`, `1000`-roughness of `norm = M^2 + r^2` **raises** the `R_1` rate when `5 | M` (`E00`: `8.37%` vs `6.84%` at `518.4k`; `E10`: `8.86%` vs `6.73%`), because `5 | M` forces `5 | norm <=> 5 | r <=> 5 | (M ± r)`.
   - Conversely, when `5 ∤ M` (`E02, E04, E06, E08`), `1000`-roughness of `norm` **lowers** the `R_1` rate (`2.89%` vs `6.11%` on `518,402 E02`), because `5 | (M^2 + r^2)` (`r^2 ≡ -M^2 mod 5`) is **mutually exclusive** with `5 | (M^2 - r^2)` (`r^2 ≡ +M^2 mod 5`), so `5`-roughness of `norm` preferentially retains `5`-struck endpoints!
   - On Legendre `T_{z4}(S)` (`S = 1000`, `5 | M_shell`, `z_4 = 31` already cleared), `1000`-roughness of `norm` gives `25.00%` vs `24.24%` `PA-PA` rate (`0` meaningful separation beyond small-prime congruence).
4. **Joint Sector × Ptolemy Synergy (`k >= 3` Extremis Lift):**
   - Attaching Mode A's `q <= 73` Ptolemy decoder onto Mode B's Cayley sectors lifts `R_1` precision inside `k >= 3` (`69.35%` on `60,060`, `70.24%` on `60,070`, `45.94%` on `518,400`, `46.79%` on `518,404`) by `+5.5–8.8` percentage points over `k = 1` (`60.55%`, `59.55%`, `39.94%`, `39.13%`), while isolating `B03` `CC` overlaps and mapping `100%` of `R_2 ∪ R_3` hits directly into `pyelotomyOddCofactorWedge` and `CayleyCone` tangent poles.

---

## 4. Honest Guardrail: `R8.2-GUARD-SC1`

> **`R8.2-GUARD-SC1` (Exact Geometric Equivalence & Non-Circular Decoding Frontier of `SecantParabola × CayleyCone`):**
> 1. **Exact Structural Weld (Zero Loss):** Mode A (`SecantParabola` + `SecantCubeFloorPtolemyDecoder`) and Mode B (`DualCayleyEndpointDecoder` + `CayleyTrianglesPyelotomy` + `CayleyCone`) are **algebraically welded without loss**: `xNum = W`, `yNum = 𝒜_+ + 𝒜_-`, `norm ∓ yNum = (M ∓ r)^2`, `norm = |M + ri|^2`, `J_q = (q - 1) norm - (q - 2) M^2`, and `100%` of `R_1` witnesses obey `CayleyCone.norm ≡ 1 (mod 12)`. Combining Mode A (`q <= 73`) with Mode B's Cayley sector `k >= 3` yields the highest unfactored `R_1` precision (`66.98%–70.24%` at `60k`, `44.72%–46.79%` at `518.4k`) and captures `99.98%–100.00%` of `R_3`.
> 2. **Non-Circular Asymptotic Limit:** Neither Mode B alone (`CayleyCone`, `k`, or Plücker Insertion-Drop Energy) nor `CayleyCone.norm` primality/roughness provides a `Q_band`-free prime-vs-composite oracle: single-point `(xNum, yNum, norm)` cannot detect `LPF > 73` obstructions in `R_2` (`14.6%–38.5%` missed at `q <= 73`) or `T_{z4}(S)` (`S >= 316`), and `norm` roughness correlates with `R_1` only via small-modulus Legendre/Jacobi congruence (`q | M` vs `q ∤ M` for `q ≡ 1 mod 4`).
> 3. **Lean 4.36 Takeaway:** `SecantParabola`, `SecantCubeFloorPtolemyDecoder`, `DualCayleyEndpointDecoder`, and `ProjRatCayleyEscapeBridge` are already cleanly compatible under `LAW-4` (`0 ℝ/ℂ`). Incremental Run 8 Lean additions should record the affine lock `secantJ q M r = (q - 1) * norm - (q - 2) * M^2` and the universal `CayleyCone.norm % 12 = 1` prime-pair lock without claiming `Q_band`-free separation from `norm` or Insertion-Drop alone.
