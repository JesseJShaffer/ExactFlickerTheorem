# Research Worker `R8.2-W3` Findings: Full Mod-12 Complex Prime Parity (`ℤ[ζ_{12}] = ℤ[i, ω]` + `ℤ[√3]`, `χ_{12} = χ_{-4} χ_{-3}`) vs. Mod-4 Parity

**Run ID:** `Run8.2-SecondWitness-SecantCayley-Mod12-Lab-R8.2-W3`  
**Execution Command:** `/home/nothideokuze/VirtualFiles/venv/bin/python3 -B probe_r8_2_w3_mod12_complex_parity.py`  
**Elapsed Time:** `1.5648 s` (`< 300 s`)  
**Compliance:** `NFF-LAW-2c` AST + regex self-audit across all `4` owned files (`audit_passed: true`, `total_forbidden_hits: 0`, `all_checks_ok: true`); `0` `.lean` edits, `0` `lake`/`lean` invocations, `0` tabular exports.  
**Verified `native_operator_receipts` (All Strictly `> 0`):**
- `wave_shear_live_carrier_checks`: `26,630`
- `b_pulse_sqrt3_and_mod12_checks`: `45,725`
- `r11_threeway_mod12_separation_checks`: `667`
- `coprime6_channel_invariance_checks`: `50,003`
- `squier_cone_mod12_r1_r5_checks`: `2,549`
- `goldbach_mod12_cc_witness_checks`: `47,274`

---

## 1. 3rd Quadratic Leg `ℤ[√3]` (`N(x + y√3) = x² - 3 y²`), Pure-Pulse `b_pulse_sqrt3` & Complete Mod-12 Splitting (`5 ≤ p ≤ 50,000`)

Using `#016`/`#020` pure integer-division pulses (`b_pulse_z`, `tdm_endpoint_pulse`), `b_pulse_sqrt3` (`x² - 3 y²` divisibility without Euclidean `gcd` or 3-arg modular power), and exact `ℤ⁴` `ℤ[ζ_{12}] = ℤ[x]/(x⁴ - x² + 1)` arithmetic across all **`5,131`** primes `5 ≤ p ≤ 50,000`:

1. **Complete Mod-12 Splitting & Norm-Sign Classification (`0` Exceptions):**
   - **`R1` (`p ≡ 1 mod 12`, `1,264` primes):** Splits in `ℤ[√3]` with **positive norm `+p = x² - 3 y²`** (`1,264 / 1,264`), splits in `ℤ[i]` (`3 ∣ a ∨ 3 ∣ b`), and splits in `ℤ[ω]` $\implies \Omega_{\mathbb{Z}[\zeta_{12}]}(p) = 4$ (e.g. `13 = 4² - 3·1²`, `37 = 7² - 3·2²`, exact `ℤ[ζ_{12}]` ideal norms `13` and `37` verified).
   - **`R11` (`p ≡ 11 mod 12`, `1,290` primes):** Inert in `ℤ[i]` & `ℤ[ω]`, splits **ONLY in `ℤ[√3]` with negative norm `-p = x² - 3 y²` (`3 y² - x² = p`)** (`1,290 / 1,290`) $\implies \Omega_{\mathbb{Z}[\zeta_{12}]}(p) = 2$ (e.g. `11 = 3·2² - 1²`, `23 = 3·3² - 2²`, exact `ℤ[ζ_{12}]` ideal norms `11² = 121` and `23² = 529` verified, `0` norm-`p` elements).
   - **`R5` (`p ≡ 5 mod 12`, `1,285` primes):** Splits **ONLY in `ℤ[i]`** (`3 ∤ a ∧ 3 ∤ b`), inert in `ℤ[ω]` & `ℤ[√3]` (`1,285 / 1,285`) $\implies \Omega_{\mathbb{Z}[\zeta_{12}]}(p) = 2$.
   - **`R7` (`p ≡ 7 mod 12`, `1,292` primes):** Splits **ONLY in `ℤ[ω]`**, inert in `ℤ[i]` & `ℤ[√3]` (`1,292 / 1,292`) $\implies \Omega_{\mathbb{Z}[\zeta_{12}]}(p) = 2$.
   - Kronecker character lock `χ_{12}(p) = χ_{-4}(p) χ_{-3}(p)` matches `ℤ[√3]` splitting (`+1` on `R1, R11`; `-1` on `R5, R7`) with `0` exceptions.
2. **`ℤ[√3]` Hyperbolic `ColumnLatticeClock` Trichotomy (`35,455` Checks, `0` Exceptions):**
   - On `R1, R11` (split in `ℤ[√3]`): `period = p`, `row_step = 1`, `advance = (x · y^{p-2}) mod p`.
   - On `R5, R7` (inert in `ℤ[√3]`): `period = p`, `row_step = p`, `advance = 0`.
   - Exact pointwise agreement `col_lattice_pulse(clk, gx, gy) == b_pulse_sqrt3(pi, (gx, gy))` across all `5,131` primes (`0` exceptions).

---

## 2. Solving `R8.1-W3`'s `R11` Blind Spot & Coprime-6 `ExactSpecies14` Channel Invariance

### 2.1 Exact 3-Way Separation on `T_{z4}(S) ∩ R11` & Full 4-Rail Projection Comparison (`S = 50..5000`)

Across all `6` Legendre scales `S ∈ {50, 100, 316, 1000, 3162, 5000}` (`2,657` `T_{z4}` elements total, `667` in `T_{z4} ∩ R11`):
- **Exact `R11` 3-Way Signature Separation (`0` Exceptions):**
  - `R11` Primes: **`(1, 1, 2; 2)`**
  - `R5·R7` Semiprimes: **`(3, 3, 2; 4)`**
  - `R1·R11` Semiprimes: **`(3, 3, 4; 6)`**
- **`Model-B r = -1` Parity Restoration on `T_{z4} ∩ R11`:** Unlike `ℤ[i]` and `ℤ[ω]` (where `100%` of `T_{z4} ∩ R11` has odd `Ω` and `EvenΩ-PB = 0`), **`100%` of `T_{z4} ∩ R11` has EVEN `Ω_{ℤ[√3]}` and EVEN `Ω_{ℤ[ζ_{12}]}`** (`667 / 667`), restoring non-vacuous `Model-B r = -1` squarefree isolation `S^{MB}(-1) + |T_{z4} ∩ R11| = 2 S_{sqf}` (`0` exceptions).

| `S` | `z_4` | `\|T_{z4} \cap R11\|` | `R11` Primes `(1,1,2;2)` | `R5·R7` `(3,3,2;4)` | `R1·R11` `(3,3,4;6)` | `Tri / Pow` | `EvenΩ` (`ℤ[√3]`, `ℤ[ζ_{12}]`) | `S_{sqf}` | Semi-Prime Collisions (`Mod-4` / `Mod-4×3` / `Full Mod-12`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `50` | `7` | `7` | `4` | `1` | `2` | `0 / 0` | `100%` / `100%` | `7` | `2` (`R5`) / `0` / **`0`** |
| `100` | `10` | `12` | `8` | `1` | `1` | `1 / 1` | `100%` / `100%` | `11` | `6` (`4 R1, 2 R5`) / `2` (`R1`) / **`0`** |
| `316` | `17` | `29` | `11` | `9` | `8` | `1 / 0` | `100%` / `100%` | `29` | `12` (`3 R1, 9 R5`) / `2` (`R1`) / **`0`** |
| `1000` | `31` | `77` | `40` | `17` | `15` | `5 / 0` | `100%` / `100%` | `77` | `35` (`15 R1, 20 R5`) / `9` (`R1`) / **`0`** |
| `3162` | `56` | `218` | `102` | `45` | `56` | `14 / 1` | `100%` / `100%` | `217` | `120` (`59 R1, 61 R5`) / `29` (`R1`) / **`0`** |
| `5000` | `70` | `324` | `149` | `81` | `73` | `20 / 1` | `100%` / `100%` | `323` | `149` (`70 R1, 79 R5`) / `35` (`R1`) / **`0`** |

Across ALL `4` rails (`R1, R5, R7, R11`), `(Ω_i, Ω_ω, Ω_{√3}; Ω_{12})` yields **`0` prime-vs-semiprime collisions** (versus `149` collisions under Mod-4 alone and `35` under Mod-4×Mod-3 at `S = 5000`!) and obeys the exact conservation law across all `2,657` elements (`0` exceptions):
$$\Omega_i(n) + \Omega_\omega(n) + \Omega_{\sqrt{3}}(n) - \Omega_{12}(n) = 2\,\Omega_{\mathbb{Z}}(n) + v_2(n) + v_3(n).$$

### 2.2 Coprime-6 (`2 ∤ N ∧ 3 ∤ N`) `ExactSpecies14` Channel Invariance (`N ≤ 50,000` + `{5^7, 7^7, 11^7}`)

- **Canonical `B = ∑ sqExp(e_p)` Conservation:** `0` `Ω`-conservation failures across all `50,003` test integers in `ℤ`, `ℤ[√3]`, and `ℤ[ζ_{12}]` (versus `10,597` failures in `ℤ[√3]` and `11,583` failures in `ℤ[ζ_{12}]` under `max_B`).
- **Exact Intra-Channel Migration:**
  - In `ℤ[ζ_{12}]`, coprime-6 (`2 ∤ N ∧ 3 ∤ N`) admits **strictly** the `6` non-identity intra-channel transitions `{P_A→P_B, SQ_A→SQ_SQ, SQ_B→SQ_SQ, C_A→C_C, SQ_A_C_A→C_C, SQ_B_C_A→C_C}`, and **`5,131 / 5,131` (`100%`)** of coprime-6 primes `5 ≤ p ≤ 50,000` migrate `P_A → P_B`.
  - In `ℤ[√3]`, `50,000` + `{5^7, 7^7, 11^7}` exhibits `5` of the `6` (`2,554` primes migrate `P_A → P_B` on `R1 ∪ R11`; `2,577` stay `P_A` on `R5 ∪ R7`), and `11^5 = 161,051` supplies the `6`th transition `SQ_A_C_A → C_C` (smallest `ℤ[√3]`-split prime is `11`).
  - `11^7 = 19,487,171` stays `SQ_B_C_A` in `ℤ, ℤ[i], ℤ[ω]` and migrates `SQ_B_C_A → C_C` in BOTH `ℤ[√3]` and `ℤ[ζ_{12}]`.
  - Cross-channel species shifts (`21,024` cases in both `ℤ[√3]` and `ℤ[ζ_{12}]`) occur **strictly** when `2 ∣ N` or `3 ∣ N`.

---

## 3. Mod-12 Squier Cone (`R1` vs `R5`), Weight-`12k` Invariance & Goldbach `R_1`/`R_2`/`R_3`/`CC` Full Mod-12 Lock

### 3.1 Squier Unitary Cone (`R1` vs `R5`) & Weight-`12k` (`lcm(4, 6) = 12`) Unit Invariance

Across all **`2,549`** rational Gaussian split primes `p = a² + b² ≤ 50,000` (`0 < a < b`):
- `S_hat`/`T_hat` cone equivalence `4(S_hat(a, b) - (a + b))² > (S_hat(b - a, b + a) - 2b)² ↔ b⁴ + a⁴ > 6 a² b²`: **`0` mismatches**.
- **`R1` (`1,264` primes):** **`625 / 1,264` (`0.494462`)** in Squier cone; **`100%` (`1,264 / 1,264`)** satisfy `3 ∣ a ∨ 3 ∣ b`.
- **`R5` (`1,285` primes):** **`636 / 1,285` (`0.494942`)** in Squier cone; **`100%` (`1,285 / 1,285`)** satisfy `3 ∤ a ∧ 3 ∤ b`.
- **Weight-`12k` Unit Invariance (`31,644` exact `ℤ⁴` checks, `0` failures):** `(ζ_{12}^m · π)^{12k} == π^{12k}` for all `12` units `m = 0..11` across all `2,549` split primes (`k = 1`, and `k = 2, 3` for `p ≤ 500`).

### 3.2 Goldbach `60,060 + {0..10}` (`R_1`, `R_2`, `R_3`, `CC`): Mod-4 Alone vs. Mod-4×Mod-3 vs. Full Mod-12

| `E` | Rail | `R_1` Full (`sub`) | `R_1` `(Ω_i, Ω_ω, Ω_{√3}; Ω_{12})` | `R_2` (`sub`) | `R_2` Out of `R_1` (`M4` / `M4×3` / `M12`) | `R_3` (`sub`) | `R_3` Out of `R_1` (`M4` / `M4×3` / `M12`) | `CC` (`sub`) | `CC` Out of `R_1` (`M4` / `M4×3` / `M12`) |
|---:|---|---:|---|---:|---|---:|---|---:|---|
| `60,060` | `E00` | `1564` (`727`) | `(3,3,2;4): 797`, `(3,3,4;6): 767` | `696` | `498` / `655` / **`696` (`100%`)** | `70` | `70` / `70` / **`70` (`100%`)** | `5312` | `5312` / `5312` / **`5312` (`100%`)** |
| `60,062` | `E02` | `387` (`179`) | `(2,4,2;4): 204`, `(4,4,4;8): 183` | `457` | `94` / `261` / **`457` (`100%`)** | `857` | `746` / `857` / **`857` (`100%`)** | `4764` | `4588` / `4755` / **`4764` (`100%`)** |
| `60,064` | `E04` | `394` (`183`) | `(3,2,3;4): 394` | `453` | `304` / `453` / **`453` (`100%`)** | `857` | `857` / `857` / **`857` (`100%`)** | `4769` | `4769` / `4769` / **`4769` (`100%`)** |
| `60,066` | `E06` | `846` (`389`) | `(2,3,3;4): 404`, `(4,3,3;6): 442` | `623` | `154` / `503` / **`623` (`100%`)** | `481` | `442` / `481` / **`481` (`100%`)** | `4975` | `4792` / `4975` / **`4975` (`100%`)** |
| `60,068` | `E08` | `400` (`180`) | `(3,4,3;6): 400` | `475` | `325` / `405` / **`475` (`100%`)** | `837` | `837` / `837` / **`837` (`100%`)** | `4767` | `4767` / `4767` / **`4767` (`100%`)** |
| `60,070` | `E10` | `537` (`242`) | `(2,2,4;4): 269`, `(4,2,2;4): 268` | `545` | `70` / `545` / **`545` (`100%`)** | `705` | `556` / `705` / **`705` (`100%`)** | `4829` | `4607` / `4829` / **`4829` (`100%`)** |
| **Total** | **All 6** | **`4,128` (`1,900`)** | **Disjoint across all 6** | **`3,249`** | **`1,445` / `2,822` / `3,249`** | **`3,807`** | **`3,508` / `3,807` / `3,807`** | **`29,416`** | **`28,835` / `29,407` / `29,416`** |

### 3.3 Honest Guardrail `R8.2-GUARD-MOD12`

> **`R8.2-GUARD-MOD12`:** Adding the 3rd quadratic leg `ℤ[√3]` (`N = x² - 3 y²`, `χ_{12} = χ_{-4} χ_{-3}`) and full `ℤ[ζ_{12}]` solves `R8.1-W3`'s `R11` blind spot cleanly:
> 1. On `T_{z4} ∩ R11` across all `6` scales `S = 50..5000`, `R11` primes `(1,1,2;2)`, `R5·R7` semiprimes `(3,3,2;4)`, and `R1·R11` semiprimes `(3,3,4;6)` separate **`100%`** (`0` exceptions), while `ℤ[√3]` and `ℤ[ζ_{12}]` restore `100%` `EvenΩ` parity on `T_{z4} ∩ R11` (making `Model-B r = -1` non-vacuous);
> 2. Across all `4` rails `R1/R5/R7/R11`, `(Ω_i, Ω_ω, Ω_{√3}; Ω_{12})` separates **`100%`** of primes from **`100%`** of Klein-4 semiprimes (`0` collisions vs `149` under Mod-4 alone at `S = 5000`);
> 3. On Goldbach `60,060 + {0..10}`, `R_1` (`4,128` witnesses) is **`100%` rank-disjoint** from `R_2` (`3,249`), `R_3` (`3,807`), AND `CC` (`29,416` rows, `Ω_{12} ≥ 8` and `Ω_i + Ω_ω + Ω_{√3} ≥ 16`) across all `6` rails in Full Mod-12.
>
> **HOWEVER (Non-Circularity Scope):** The exact conservation law `Ω_i(n) + Ω_ω(n) + Ω_{√3}(n) - Ω_{12}(n) = 2 Ω_ℤ(n) + v_2(n) + v_3(n)` proves that the 3rd leg `ℤ[√3]` / `Ω_{12}` still obeys the quadratic-reciprocity parity lock `χ_{12}(n) = (-1)^{Ω_{R5}(n) + Ω_{R7}(n)}` (`(-1)^{Ω_{√3}(n)} = χ_{12}(n)` on coprime-to-6 `n`) and provides **zero `Q_band`-free non-circular prime separation** without `Q_band` divisibility.
