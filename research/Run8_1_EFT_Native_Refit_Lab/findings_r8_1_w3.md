# Research Worker `R8.1-W3` Findings: `#043` `ExactFlicker`, `#025` Formula Set I, `K_{σ, τ}(720, 30, t)` & `Model-B r = -1` on `R11` and Prime-Square Shells

**Run ID:** `Run8.1-EFT-Native-Refit-Lab-R8.1-W3`  
**Execution Command:** `/home/nothideokuze/VirtualFiles/venv/bin/python3 -B probe_r8_1_w3_exact_flicker_turnover_r11.py`  
**Compliance:** `NFF-LAW-1`–`NFF-LAW-2c` (`0` AST hits, `0` regex hits across all `4` owned files; `0` `.lean` edits; `0` `lake`/`lean` calls; `0` comma-separated data dumps).

---

## 1. `#043` `ExactFlicker` (`Rep 1 == Rep 2`), `#025` Formula Set I, & Live `#013` TDM Carriers

### 1.1 Coefficient-for-Coefficient Equality `pulseGridFlickerPoly == quotientZoneFlickerPoly` (`#043`)
Verified across all `14` `ExactSpecies14` classes at `A = 6! = 720`, `W = 30` (`conditionalAnchorCapacity(720, 30) = 192`) for both `U = 7,200` (`1,919` monomials per weight mode) and `U = 36,000` (`9,599` monomials per weight mode) under both `unit_weight` (`w(n) = 1`) and `chi4_weight` (`w(n) = χ_4(n)`):
- **`UNIT` class:** vanishes identically on `[2, U]` in both Representation 1 (`At + r` pulse-grid) and Representation 2 (`m_sh · p^e` disjoint GPF quotient-zone).
- **All `13` non-`UNIT` classes:** `0` coefficient mismatches on `(q^t, x^r)` across all `23,092` checks (`exact_flicker_rep1_eq_rep2_checks = 23,092`).
- **`waveset_chi4_sign_transport`:** since `4 ∣ 720`, `χ_4(720 t + r) == χ_4(r)` holds across all `1,919` (`U = 7,200`) and `9,599` (`U = 36,000`) coprime slots with `0` exceptions.

| Species (`ExactSpecies14`) | `U = 7,200` (`[2, 7200]`, `gcd(n,30)=1`) | `U = 36,000` (`[2, 36000]`, `gcd(n,30)=1`) |
|---|---:|---:|
| `UNIT` | `0` | `0` |
| `P_A` | `916` | `3,821` |
| `P_B` | `905` | `5,299` |
| `SQ_A` | `20` | `39` |
| `SQ_B` | `1` | `3` |
| `SQ_SQ` | `1` | `7` |
| `C_A` | `5` | `8` |
| `SQ_A_C_A` | `0` | `1` |
| `SQ_B_C_A` | `0` | `0` |
| `C_C` | `0` | `0` |
| `P_SQ` | `67` | `390` |
| `P_C` | `4` | `31` |
| `SQ_C` | `0` | `0` |
| `P_SQ_C` | `0` | `0` |
| **Total** | **`1,919`** | **`9,599`** |

### 1.2 `#025` (`#027`) `GlobalExactSpeciesFormulaBundle` Formula Set I & `H_P * H_Q` Decoupling
Verified `mkGlobalExactSpeciesFormulas` (`H_P, H_Q, H_C, H_PQ, H_PC, H_QC, H_PQC → D_PA..D_PSQC, D_PP_distinct, D_SP_semiprime`) across `4` finite `S`-smooth multiplicative boxes (`69` exact rational checks, `0` discrepancies):
1. `S = {7, 11, 13}`, `E_max = 7` (`512` elements), `weight = 1`: `1 + ∑ D_i = 512 = H_PQC`, every single one of the `14` species terms matches empirical counts (`P_A=3, P_B=4, SQ_A=3, SQ_B=6, SQ_SQ=54, C_A=3, SQ_A_C_A=3, SQ_B_C_A=3, C_C=54, P_SQ=54, P_C=54, SQ_C=216, P_SQ_C=54`, `D_PP_distinct=3`, `D_SP_semiprime=6`).
2. `S = {7, 11, 13}`, `E_max = 7` (`512` elements), `weight = χ_4(n) / n²`: exact rational match across all `14` species (`D_PP_distinct = -1/1002001`, `D_SP_semiprime = 520887602/1004006004001`, `D_PB = 0` because `(7·11 + 7·13 + 11·13 + 7·11·13) · χ_4` cancels cleanly!).
3. `S = {7, 11, 13, 17}`, `E_max = 5` (`1,296` elements) and `S = {2, 3, 5, 7}`, `E_max = 5` (`1,296` elements): exact `14`-species match (`D_PP_distinct=6`, `D_SP_semiprime=10`), plus `C_p = P_p Q_p ⇒ H_PQC == H_P * H_Q` verified on `{7, 11, 13, 17}`.

### 1.3 Genealogical TDM Offsets & Live `#013` `(t_wave, r_slot, u_cof, rem)` Carriers
- Across all `9,599` elements of `[2, 36,000]` coprime to `30`, live `#013` `(t_wave, r_slot, u_cof, rem)` witnesses (`A = 720`, `d = minFac(n)` for all elements and `d = gpf(n)` for all `5,778` composites) pass `A · t_wave + r_slot == d · u_cof + rem == n` with `rem = 0`.
- All `5,778` composites satisfy `offsetFromGPF(n) = (gpfCofactorOne(n) - 1) · gpf(n) == n - gpf(n)` and `offsetFromLPF(n) = n - minFac(n) ≥ minFac(n)(minFac(n) - 1) ≥ 42` (`q_next = 7`), and all `51` prime powers `p^e` (`e ≥ 2`) satisfy `powerStepOffset(p^e) == p^{e-1}(p - 1)`.
- Combined with `T_{z4} ∩ R11` carriers (`S ∈ {50..3162}`), total live `#013` checks = **`15,898`**.

---

## 2. Wave-to-Wave Turnover `K_{σ, τ}(720, 30, t)` & Prime-Square Shells (`P_n ≤ 1,000`)

Because `12 ∣ 720` and `30 ∣ 720`, `720 t + r ≡ r (mod 12)` is invariant under `t ↦ t + 1`, so `K_{σ, τ}(720, 30, t)` decomposes with zero cross-rail leakage across `(R1, R5, R7, R11)` (`48` slots/rail/wave, `192` total/wave). Every wave satisfies `∑_{σ,τ} K^{(rail)}_{σ,τ} = 48` and `∑_σ K^{(rail)}_{σ,σ} + Turn^{(rail)} = 48`. On `U ≤ 36,000` (`t = 1..48`), all `192` slots obey `ExactFlickerCertificate` 7-quota conservation over `J = 49` waves.

| Range & Rail | Transitions (`48 × #waves`) | Diagonal Stay | Switching `Turn` | Switching Rate | `SQ_A + SQ_B + SQ_SQ` | `P_A` | `P_B` | `P_SQ` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `U ≤ 36,000` (`t=1..48`) `R1` | `2,304` | `1,044` | `1,260` | `0.546875` | **`43`** (`33+3+7`) | `887` | `1,288` | `79` |
| `U ≤ 36,000` (`t=1..48`) `R5` | `2,304` | `1,066` | `1,238` | `0.537326` | **`0`** | `917` | `1,281` | `96` |
| `U ≤ 36,000` (`t=1..48`) `R7` | `2,304` | `1,017` | `1,287` | `0.558594` | **`0`** | `915` | `1,272` | `107` |
| `U ≤ 36,000` (`t=1..48`) `R11` | `2,304` | `1,035` | `1,269` | `0.550781` | **`0`** | `911` | `1,285` | `97` |
| Shells `P_n ≤ 1,000` (`t=1..1413`) `R1` | `67,824` | `34,676` | `33,148` | `0.488736` | **`262`** (`159+9+94`) | `19,870` | `44,521` | `2,888` |
| Shells `P_n ≤ 1,000` (`t=1..1413`) `R5` | `67,824` | `34,751` | `33,073` | `0.487630` | **`0`** | `19,925` | `44,527` | `3,080` |
| Shells `P_n ≤ 1,000` (`t=1..1413`) `R7` | `67,824` | `34,797` | `33,027` | `0.486952` | **`0`** | `19,954` | `44,460` | `3,126` |
| Shells `P_n ≤ 1,000` (`t=1..1413`) `R11` | `67,824` | `34,722` | `33,102` | `0.488057` | **`0`** | `19,953` | `44,495` | `3,088` |

Across all `168` prime-square shells `[P_n², P_{n+1}²)` (`P_1=2 .. P_168=997 → P_169=1009`, upper limit `1,018,081`), `R11` has **`0` `SQ_A/SQ_B/SQ_SQ` entries** (`0` exceptions out of `67,866` `R11` elements: `19,986 P_A + 44,509 P_B + 3,089 P_SQ + 272 P_C + 6 C_A + 6 SQ_C + 3 P_SQ_C + 1 SQ_A_C_A`), while `R1` holds all `268` pure-square entries (`165 SQ_A + 9 SQ_B + 94 SQ_SQ`) because `m² ≡ 1 (mod 12)` for all `gcd(m, 6) = 1`.

**`R11` Turnover Lack of Predictive Separation (`P_A` vs `P_B`):** Because `(720(t+1) + r) - (720 t + r) = 720` has only `{2, 3, 5}` as prime factors, consecutive wave entries at fixed `r` are coprime (`gcd = 1`). On `P_n ≤ 1,000` (`t = 1..1413`), `R11` exhibits `P_A→P_A = 5,551`, `P_A→P_B = 13,286`, `P_B→P_A = 13,307`, `P_B→P_B = 29,058`:
- `P(next = P_A | curr = P_A) = 5,551 / 19,953 = 0.278204` (`27.82%`),
- `P(next = P_A | curr = P_B) = 13,307 / 44,495 = 0.299067` (`29.91%`),
tracking the overall `R11` `P_A` density (`29.42%`) with no `Q_band`-free deterministic signal.

---

## 3. `Model-B r = -1` (1D & 2D) on `T_{z4} ∩ R11`, `QS_m` & `R8.1-GUARD-MIG1`

### 3.1 1D (`ℤ`) vs. 2D (`ℤ[i]` & `ℤ[ω]`) Parity & Squarefree Isolation on `T_{z4} ∩ R11`

| `S` | `z_4` | `\|T_{z4} ∩ R11\|` | `P_A` | `R11` Semiprimes (`P_B`, `Ω=2`) | Triprimes (`P_B`, `Ω=3`) | `P_SQ` | 1D `EvenΩ-PB` (`2 S_{sqf}`) | 2D `ℤ[i]` & `ℤ[ω]` `EvenΩ` Count | 2D Full `T_{z4}∩R11` `S^{MB}(-1) + S = 2 S_{sqf}` | Full `T_{z4}` 2D `EvenΩ-PB` (`ℤ[i]` / `ℤ[ω]`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `50` | `7` | `7` | `4` | `3` | `0` | `0` | `3` (`3+3 = 2·3`) | **`0` (`100%` odd-`Ω`)** | `7 + 7 = 2·7` (`0` err) | `11` / `12` (`0` err) |
| `100` | `10` | `12` | `8` | `2` | `1` | `1` | `2` (`2+2 = 2·2`) | **`0` (`100%` odd-`Ω`)** | `10 + 12 = 2·11` (`0` err) | `24` / `21` (`0` err) |
| `316` | `17` | `29` | `11` | `17` | `1` | `0` | `17` (`17+17 = 2·17`) | **`0` (`100%` odd-`Ω`)** | `29 + 29 = 2·29` (`0` err) | `56` / `54` (`0` err) |
| `1000` | `31` | `77` | `40` | `32` | `5` | `0` | `32` (`32+32 = 2·32`) | **`0` (`100%` odd-`Ω`)** | `77 + 77 = 2·77` (`0` err) | `155` / `150` (`0` err) |
| `3162` | `56` | `218` | `102` | `101` | `14` | `1` | `101` (`101+101 = 2·101`) | **`0` (`100%` odd-`Ω`)** | `216 + 218 = 2·217` (`0` err) | `433` / `435` (`0` err) |

Key structural findings (`120` `Model-B r = -1` exact + smooth `exp(-π n / S²)` checks, `0` exceptions):
1. **Why `R11` semiprimes are `EvenΩ-PB` in 1D (`ℤ`) yet 100% odd-`Ω` in 2D (`ℤ[i]` and `ℤ[ω]`):**
   - In 1D (`ℤ`), `n ≡ 11 ≡ 3 (mod 4)` cannot be a square, so every `Ω_ℤ(n) = 2` element in `T_{z4} ∩ R11` is `p_1 p_2` with `p_1 < p_2` (`P_B`, `EvenΩ-PB`), isolated `100%` by `Model-B r = -1` restricted to `2 ∣ Ω_ℤ(n)` (`101/101` at `S = 3162`).
   - In **both 2D rings** (`ℤ[i]` and `ℤ[ω]`), `n ≡ 3 (mod 4)` forces an odd number of inert `3 (mod 4)` prime factors while split `1 (mod 4)` primes contribute `+2` (`even`) to `Ω_{ℤ[i]}`; similarly `n ≡ 2 (mod 3)` forces an odd number of inert `2 (mod 3)` factors while split `1 (mod 3)` primes contribute `+2` to `Ω_{ℤ[ω]}`. Hence **every single element of `T_{z4} ∩ R11` (`100%`!) has ODD `Ω_{ℤ[i]}` and ODD `Ω_{ℤ[ω]}` (`∈ {1, 3, 5}`)**. Specifically, `R11` semiprimes lift to squarefree **`PureP(3)`** (`Ω = 3`, odd!) in both `ℤ[i]` and `ℤ[ω]`, leaving `EvenΩ-PB = 0` on `T_{z4} ∩ R11` in 2D! (By contrast, on full `T_{z4}`, `R1 ∪ R5` gives `433` 2D `EvenΩ-PB` in `ℤ[i]` and `R1 ∪ R7` gives `435` 2D `EvenΩ-PB` in `ℤ[ω]` at `S = 3162`, each isolating `2 · S_{EvenΩ-PB}` and canceling `P_SQ` with `0` error.)
2. **Disjoint `#068` Quotient-Zones (`QS_m`) on `T_{z4} ∩ R11`:**
   - Every composite in `T_{z4} ∩ R11` is partitioned with zero slack into `QS_m` (`m = n / gpf(n)`): `3, 4, 16, 34, 106` distinct `m` fibers across `S ∈ {50, 100, 316, 1000, 3162}`.
   - For every `R11` semiprime `n = p_1 p_2` (`p_1 < p_2`), `m = p_1 < √n ≤ S`, so **`100%` of `R11` semiprime cofactors `m` lie inside `Q_band = (z_4, S]`** (`3/3, 2/2, 17/17, 32/32, 101/101`), distributed across all `4` Mod-12 rails (`R11_sm*R1_lg`: `30/101`, `R1_sm*R11_lg`: `26/101`, `R5_sm*R7_lg`: `23/101`, `R7_sm*R5_lg`: `22/101` at `S = 3162`).
3. **Why `K_{σ, τ}`, `Model-B r = -1`, and `QS_m` stay circular without `Q_band`:**
   - On full `T_{z4} ∩ R11`, `Model-B r = -1` cancels `P_SQ` and `C_A` (`B + ℓ > 0`) but weights primes `P_A`, semiprimes `P_B`, and squarefree triprimes `P_B` identically with `+1`.
   - `K_{σ, τ}(720, 30, t)` and `#068` `QS_m` are exact zero-slack output ledgers whose computation (or `m ∈ Q_band` classification) directly invokes `Q_band` prime divisibility.

### 3.2 `R8.1-GUARD-MIG1` (Superseding `R8-GUARD-MIG1`)
> **`R8.1-GUARD-MIG1`:** On `R11`, `ExactSpecies14` excludes `100%` of `SQ_A, SQ_B, SQ_SQ` across `U ≤ 36,000`, all `168` prime-square shells `P_n ≤ 1,000`, and all `T_{z4} ∩ R11` scales (`0` exceptions). In 1D (`ℤ`), `R11` semiprimes are `100%` squarefree `P_B` (`EvenΩ-PB`), isolated by `#028` `Model-B r = -1` on `2 ∣ Ω_ℤ`; in 2D (`ℤ[i]` and `ℤ[ω]`), `100%` of `T_{z4} ∩ R11` has **odd** `Ω_{ℤ[i]}` and `Ω_{ℤ[ω]}` (`∈ {1, 3, 5}`), migrating `R11` semiprimes to `PureP(3)` (`EvenΩ-PB = 0` on `T_{z4} ∩ R11` in 2D). Combining `#043` `K_{σ, τ}(720, 30, t)`, `Model-B r = -1`, and `#068` `QS_m` (`100%` of `R11` semiprimes having `m = p_1 ∈ Q_band`) gives an exact zero-slack structural decomposition (`P_A ⊔ P_B` after `P_SQ/C_A` cancellation), but remains **strictly circular without `Q_band` divisibility** for separating `P_A` primes from `R11` semiprimes `P_B`.
