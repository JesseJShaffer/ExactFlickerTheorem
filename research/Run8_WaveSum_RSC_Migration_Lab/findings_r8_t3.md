# Track `R8-T3` Findings — Goldbach `SemiprimeWitness` (`#107`), `SemiprimeDifference`, `3`-Channel RSC Reflection & Multi-Shell Anchored Bisection

> **Execution, Isolation & Compliance Receipt (`NFF-LAW-1` – `NFF-LAW-6` + `NFF-LAW-2b`):**
> - **Manifest (Written First):** [MANIFEST_R8_T3.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run8_WaveSum_RSC_Migration_Lab/MANIFEST_R8_T3.md)
> - **Fresh Probe Script:** [probe_r8_t3_goldbach_3ch_bisection.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run8_WaveSum_RSC_Migration_Lab/probe_r8_t3_goldbach_3ch_bisection.py)
> - **JSON Receipt:** [receipt_r8_t3.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run8_WaveSum_RSC_Migration_Lab/receipt_r8_t3.json) (`all_checks_ok: true`, elapsed `2.202 s`: `pure_pulse_lpf_prep: 0.342 s`, `part1: 1.599 s`, `part2: 0.259 s`).
> - **Mandatory `native_operator_receipts` (All Strictly `> 0`):**
>   - `b_pulse_and_tdm_calls`: **`39,113`** (`#020` `b_pulse` / `tdmSquareOnsetFactor` / `tdmEndpointPulse`)
>   - `wave_shear_coord_checks`: **`180`** (`#013` `WaveShearQuotientWitness`)
>   - `mirror_borrow_checks`: **`180`** (`G2.70` `goldbachMirrorBorrow` + `goldbachMirrorBorrow_divmod`)
>   - `endpoint_sum_identity_checks`: **`145,636`** (`#131` `endpointSumFromTo`, Identities `#2`, `#8`, `#9`, `fixed_target_rectangle_area`)
>   - `rsc_3ch_telescoping_checks`: **`72,824`** (3-channel RSC `2r = tR + tS + tC`)
>   - `exact_species14_checks`: **`72,824`** (`ExactSpecies14` with canonical `B = sum sqExp(e_p)`)
>   - `semiprime_witness_checks`: **`60,269`** (`#107` `UpperCompositeFactorWitness`)
>   - `semiprime_diff_cototient_checks`: **`102,684`** (`matchingRectangles`, `clipped_rectangle_sets`, `high_cototient_fiber_iff`)
>   - `parseval_e2q_checks`: **`156`** (`#125` `parsevalE2Q` + `#125.10a`)
>   - `dual_ring_mod12_checks`: **`85,379`** (`Z[i] x Z[omega]` Mod-12 rank & `R11` `Delta_joint`)
> - **Self-Audit & Workspace Hygiene:** AST + regex self-audit `total_forbidden_hits = 0` (`audit_passed: true`) across all 4 owned files (`MANIFEST_R8_T3.md`, `probe_r8_t3_goldbach_3ch_bisection.py`, `receipt_r8_t3.json`, `findings_r8_t3.md`); `0` `.lean` edits, `0` `lake`/`lean` invocations.

---

## 1. Part 1: Direct `SemiprimeWitness` (`#107`), `SemiprimeDifference`, `3`-Channel RSC & Dual-Ring Mod-12 Migration (`12` Targets)

Across both coset-anchored ladders `2·13# = 60,060 + {0,2,4,6,8,10}` (`M = 30,030..30,035`) and `(6!)^2 = 518,400 + {0,2,4,6,8,10}` (`M = 259,200..259,205`), operating strictly on `subHalfLowerPrimeRadii M` (`1 <= r <= (M-1)//2`, `M - r >= 3` prime, pure `PA-PA` channel):

### 1.1 `(R_1, R_2, R_3)` Partition, `3`-Channel RSC Split (`2r = tR + tS + tC`), & `R11` `Delta_joint = 2`

| `E` | Rail | Supply `|R_low|` | `R_1` (`Omega=1`) | `R_2` (`Omega=2`: `SQ_A` / `P_B`) | `R_3` (`Omega>=3`: `tS>0,tC=0` / `tC>0` / `P_B`) | `R11∩R_2` (`Delta_joint=2`) | `Id #2->#8` pairs | `Mod-30` Immune |
|---:|---|---:|---:|---|---|---:|---:|---:|
| `60060` | `E00` | `1493` | `727` | `696` (`3 / 693`) | `70` (`19 / 0 / 51`) | `170` (`0` exc) | `726` (`0` exc) | `6 / 8` |
| `60062` | `E02` | `1493` | `179` | `457` (`2 / 455`) | `857` (`305 / 82 / 470`) | `0` (`0` exc) | `178` (`0` exc) | `7 / 8` |
| `60064` | `E04` | `1493` | `183` | `453` (**`0`**` / 453`) | `857` (`299 / 84 / 474`) | `159` (`0` exc) | `182` (`0` exc) | **`8 / 8`** |
| `60066` | `E06` | `1493` | `389` | `623` (`1 / 622`) | `481` (`135 / 20 / 326`) | `164` (`0` exc) | `388` (`0` exc) | `7 / 8` |
| `60068` | `E08` | `1492` | `180` | `475` (`1 / 474`) | `837` (`298 / 70 / 469`) | `0` (`0` exc) | `179` (`0` exc) | `7 / 8` |
| `60070` | `E10` | `1492` | `242` | `545` (**`0`**` / 545`) | `705` (`233 / 75 / 397`) | `175` (`0` exc) | `241` (`0` exc) | **`8 / 8`** |
| `518400` | `E00` | `10644` | `2957` | `4811` (`0 / 4811`) | `2876` (`524 / 58 / 2294`) | `1203` (`0` exc) | `2956` (`0` exc) | **`8 / 8`** |
| `518402` | `E02` | `10644` | `1103` | `2980` (`5 / 2975`) | `6561` (`2068 / 592 / 3901`) | `0` (`0` exc) | `1102` (`0` exc) | `6 / 8` |
| `518404` | `E04` | `10645` | `1172` | `3057` (**`0`**` / 3057`) | `6416` (`2085 / 577 / 3754`) | `1062` (`0` exc) | `1171` (`0` exc) | **`8 / 8`** |
| `518406` | `E06` | `10645` | `2703` | `4567` (`3 / 4564`) | `3375` (`767 / 103 / 2505`) | `1145` (`0` exc) | `2702` (`0` exc) | `7 / 8` |
| `518408` | `E08` | `10645` | `1241` | `3181` (`3 / 3178`) | `6223` (`2031 / 572 / 3620`) | `0` (`0` exc) | `1240` (`0` exc) | `6 / 8` |
| `518410` | `E10` | `10645` | `1479` | `3595` (**`0`**` / 3595`) | `5571` (`1804 / 484 / 3283`) | `1237` (`0` exc) | `1478` (`0` exc) | **`8 / 8`** |

**Exact Zero-Exception Invariants Verified Across All `72,824` Radii (`12` Targets):**
1. **`#107` Role-A & Identity `#9` (`0` exceptions):** `|R_2| + |R_3| + 1 <= |R_low|` holds at all `12` targets (`|R_1| >= 179`). Every composite `M + r` (`60,269` witnesses) satisfies `M + r = d * u = 2 * S((u - d)//2, (u + d)//2) - u` with `d = minFac(M+r) >= 3`, `d <= u`, `d \nmid 2M`.
2. **`3`-Channel RSC Telescoping (`2r = tR + tS + tC`, `0` exceptions):** Across all `72,824` radii, `tR + tS + tC = 2r`, `(tS == 0 and tC == 0) <-> Squarefree(M+r)`, and `tC > 0 => r in R_3` hold with `0` exceptions. Crucially, inside `R_2`, square-bearing `SQ_A` (`tS > 0`) is identically **`0`** on all `E04` and `E10` targets (`0/453`, `0/545`, `0/3057`, `0/3595`) alongside **`8/8` Mod-30 square immunity** (`#147`).
3. **`SemiprimeDifference` & Identity `#2 -> #8` Collapse (`0` exceptions):**
   - `fixed_target_rectangle_area`: `(M-r)*(M+r) = M^2 - r^2 = 2*S(r, M) - (r + M)` (`0` exceptions across `72,824` pairs).
   - `matchingRectangles` / `clipped_rectangle_sets` / `no_cube_on_one_mod_three`: **`0` cubic rows** on ALL `T_clipped = [isqrt(E)+1, M]` sets (`clipped_unit_only == clipped_match == clipped_wins`: `385..6,268`) AND **`0` cubic rows** even on unclipped `[2, M]` for all `12` targets (especially `E04/E10` where `E % 3 = 1`).
   - `high_cototient_fiber_iff`: `0` exceptions across all `72,824` `(M-r)*(M+r)` rectangles satisfying `(E-1)^3 < n^2` AND `0` exceptions across `3,006` blind consecutive integers (`[M^2 - 500, M^2]` at `60,060 + {0..10}`, yielding exact match `n = 901,798,079 = 28,607 * 31,453` at `E = 60,060`).
   - Identity `#2 -> #8`: across all `12,477` consecutive Goldbach witness pairs `(p_1, q_1), (p_2, q_2)`, `p_2*q_2 - p_1*q_1 = 2*S(r_2, r_1) - (r_2 + r_1) = (p_2 - p_1)*(q_1 - p_2)` holds with **`0` exceptions**.
4. **Bilateral `Z[i] x Z[omega]` Mod-12 Migration (`0` exceptions):**
   - Goldbach `SemiprimeWitness` `n = p * q` (`p, q > 3`) obeys the exact Mod-12 rank lock (`E00->(3,3)`, `E04->(3,2)`, `E08->(3,4)`, `E02->({2,4},4)`, `E06->({2,4},3)`, `E10->({2,4},2)`) with `0` exceptions across `12,489` witnesses.
   - Every `R_2` semiprime on `R11` (`4,070` total across `E00/E04/E06/E10`) has `(Delta_Zi, Delta_Zw) = (1, 1)` and **`Delta_joint = 2`** (`0` exceptions; `E02/E08` have `0` `R11` elements because `E - p in {R1, R7, M03, M09}`).
   - `+2` `R5-GUARD-GB1` blocks `100%` of `E02/E08` winners via `q = 3` (`179/179`, `180/180` at `60k`; `1103/1103`, `1241/1241` at `518.4k`), while `+6` same-rail shifts preserve `mod 3` with `0` external LPF `>= 5` persistence (`181/40/58` retained at `60k`, `754/201/313` at `518.4k`).

---

## 2. Part 2: Multi-Shell Anchored Bisection (`SemiprimeWitnessLock` & `#128`)

### 2.1 Lifting `#128` Reflected Shell `T_E` to `K in {1, 4, 8, 16}` Consecutive Shells (`T_E^{(K)}`)

Anchored strictly inside `(M/2, M)` (`S_0 = 155` on `60,060..60,070`; `S_0 = 490` on `518,400..518,410`), lifting `#128`'s single reflected shell (`K=1`) to `K = 4, 8, 16` consecutive fourth-root shells monotonically collapses `C_asym_parseval_split / (A_supply + C_credit)`:

| Ladder | `K = 1` Clear (`Ratio` range) | `K = 4` Clear (`Ratio` range) | `K = 8` Clear (`Ratio` range) | `K = 16` Clear (`Ratio` range) |
|---|---|---|---|---|
| `60,060 + {0..10}` | `0 / 6` (`1.20677..2.00862`) | `0 / 6` (`1.03236..1.33745`) | **`6 / 6`** (`0.83486..0.98791`) | **`6 / 6`** (`0.65216..0.83449`) |
| `518,400 + {0..10}` | `0 / 6` (`1.46949..2.08942`) | `2 / 6` (`0.92727..1.31742`) | `2 / 6` (`0.83706..1.13903`) | **`5 / 6`** (`0.76651..1.03056`, only `518404 E04` at `1.03056`) |

Total `T_E^{(K)}` clearance jumps from **`0/12`** (`K=1`) -> **`2/12`** (`K=4`) -> **`8/12`** (`K=8`) -> **`11/12`** (`K=16`).

### 2.2 `SemiprimeWitnessLock` (`parityBypass_on_subHalf_subset_yields_goldbachPrimePair`): `q in [3,13]` Absorption vs. `tS + tC` Exclusion vs. Anchored Wave-Tail Tiles

Measuring `C_asym_parseval_split / (A_supply + C_credit)` across all `12` targets (`6` rails `E00..E10` at `60k` & `518.4k`, tile anchor `4*W_4 = 840` at `60k`, `7! = 5,040` at `518.4k`):

| Subset `S_sel <= subHalfLowerPrimeRadii M` | Mode | Cleared `< 1` | `60k` Ratio Range (`E00..E10`) | `518.4k` Ratio Range (`E00..E10`) | Mechanism |
|---|---|---:|---|---|---|
| `S_full_m0` (unfiltered) | `m=0` (`C=0`) | `1 / 12` | `0.69389` (`E00`) / `1.26264..1.82130` | `1.19943..1.95170` | Unabsorbed `q in [3,13]` gives `sum 1/(q-1) > 1.15` |
| **`S_rough13_m0`** (`q in [3,13]` absorbed) | `m=0` (`C=0`) | **`12 / 12`** | **`0.69389..0.89388`** | **`0.82181..0.91447`** | `O(1)` `W_13`-rough filter forces `sum_{q>13} 1/(q-1) <= 0.80316 < 1` |
| `S_rough13_q2free_z4_m0` (`q^2` free `<= z_4`) | `m=0` (`C=0`) | **`12 / 12`** | `0.69389..0.89388` | `0.82433..0.91046` | Slight `E2` tightening on `518402 E02` (`0.91447->0.91046`) |
| `S_rough13_sqf_m0` (`tS = tC = 0`) | `m=0` (`C=0`) | **`12 / 12`** | `0.70669..0.90530` | `0.82440..0.91648` | Excludes non-squarefree `tS+tC>0` (`1.6-2.1%` supply drop) |
| **`S_rough_z4_m_neg2`** (`q <= z_4` rough, `m=-2`) | `m=-2` (`2E_pairs`) | **`12 / 12`** | **`0.63857..0.82579`** | **`0.61599..0.67777`** | Cuts `sum 1/(q-1)` to `0.570..0.640` with `2*E_pairs` credit |
| `Wave0_rough13_m0` (`r < A_tile`) | `m=0` (`C=0`) | `0 / 12` | `1.11843..1.91432` | `1.21502..1.56194` | Single frozen Wave-0 prefix too narrow (`|W0| = 16..3329`) |
| `WaveTail_K4_rough13_m0` (`4` tail tiles) | `m=0` (`C=0`) | `6 / 12` | `0.79888..1.07998` | `0.97341..1.11827` | Narrower rails (`E02/E08`) need `>= 8` tiles |
| `WaveTail_K8_rough13_m0` (`8` tail tiles) | `m=0` (`C=0`) | `11 / 12` | `0.73346..0.98280` | `0.91757..1.01636` | Only `518402 E02` at `1.01636` |
| **`WaveTail_K16_rough13_m0`** (`16` tail tiles) | `m=0` (`C=0`) | **`12 / 12`** | **`0.69276..0.90463`** | **`0.84987..0.94184`** | Anchored multi-tile bisection clears all `6` rails at both scales |

---

## 3. Honest Guardrail: `R8-GUARD-GB2`

**`R8-GUARD-GB2` (Multi-Shell Anchored Bisection & Asymptotic Mertens / Dispersion Residual):**
1. **Finite-Scale Breakthrough:** Lifting `#128`'s single reflected shell `T_E` (`0/12` clear) to `K=16` consecutive shells clears `11/12` targets (`0.652..0.889`, leaving only `518,404 E04` at `1.03056`), while `W_13`-rough `SemiprimeWitnessLock` (`q in [3, 13]` absorbed) clears **`12/12` (`100%`)** across ALL `6` Mod-12 rails `E00..E10` (`max_ratio = 0.91447 < 1` on `S_rough13_m0`, `0.94184 < 1` on `WaveTail_K16_rough13_m0`, and `0.82579` on `S_rough_z4_m_neg2`). Separating `q in [3, 13]` absorption from non-squarefree `tS + tC > 0` exclusion shows that `q in [3, 13]` absorption delivers the decisive `~53%` drop (`1.9517 -> 0.9145` on `518402`), whereas `tS + tC > 0` removal alone is a secondary `~0.4%` refinement unless paired with `z_4`-roughness (`m = -2`).
2. **Asymptotic Obstruction (`E -> infinity`):** For any fixed finite `s` (here `s = 13`), Mertens' growth `sum_{s < q <= sqrt(E)} 1/(q - 1)` eventually crosses `1` at huge `E`, and the `#125` Parseval dispersion term `sqrt(|Q| * E2_nr)` still requires an *a priori* upper bound on `parsevalE2Q` plus a non-circular lower bound on `|S_sel|` (addressed asymptotically only by growing `StepOMC` anchors `W_{N(E)} / N(E)!` or `z_4`-rough `m = -2` + Type-II / `L^4` bilinear dispersion).
