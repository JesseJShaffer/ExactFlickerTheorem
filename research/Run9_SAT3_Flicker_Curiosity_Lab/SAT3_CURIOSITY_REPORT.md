# Run 9 Part II-A (`M_P2A`): 3-SAT / Flicker Mechanics Curiosity Lab — Consolidated Report

> **Scope & Epistemic Standard:** Exploratory read-only Python investigation inside `ExactFlickerTheorem/research/Run9_SAT3_Flicker_Curiosity_Lab/`. Zero `.lean` files, `Tracking/**`, `lakefile.toml`, or canonical modules were modified; zero `lake`/`lean` invocations and zero `.csv` outputs were produced. All reported measurements come strictly from verified pure-Python stdlib runs recorded in `receipt_s1.json`, `receipt_s2.json`, and `receipt_s3.json`.

---

## 1. Executive Summary & Wall-Clock Timing Table

Part II-A probed 3-SAT and 3-Coloring through three independent ExactFlickerTheorem (EFT) lenses—disjoint first-ownership + One-Arm Ratchet (`S1`), Walsh–Hadamard + `#125` Parseval `Q_lo`/`Q_hi` + Squier `LDL^T` (`S2`), and Eisenstein `ℤ[ω]` / Mod-12 `4-Rail` 3-Coloring (`S3`)—while testing all **5 EFT toolkit mechanisms** (Newton Shadow, `P_k` operators, `X^2`/`X^k` absorbers, `#085` reciprocity duals, and Exact Flicker Factorial Anchoring).

Across all three lenses, EFT carriers are **100% algebraically exact** and yield substantial compression, certification, or speedup on **structured/bounded-cutwidth/local-gadget regimes**, while cleanly exposing the **exact combinatorial and algebraic barriers** (`SAT-GUARD-1..3`) that separate those regimes from worst-case random 3-SAT near $\alpha_c \approx 4.267$ and triangle-free 4-chromatic graphs (`Mycielski M_4`).

| Lens | Script & Receipt | Wall-Clock Time (`s`) | Sub-Phase Breakdown (`s`) | `all_checks_ok` | `self_audit_nff_law_2c` | Positive `native_operator_receipts` |
|---|---|---|---|---|---|---|
| **`S1`** | `probe_s1_first_ownership_ratchet_sat3.py` → `receipt_s1.json` | **`2.5313`** | `part1_first_ownership`: `0.0865`<br>`part2_ratchet_vs_dpll`: `1.544`<br>`part3_eft_5_mechanism_toolkit`: `0.9007` | `true` | `audit_passed: true` (`0` forbidden hits) | `7` counters (`48`, `16`, `288`, `174`, `30`, `70`, `3`) |
| **`S2`** | `probe_s2_squier_parseval_unsat_sat3.py` → `receipt_s2.json` | **`36.631`** | `part1_walsh_lift_exact`: `0.223`<br>`part2_phase_sweep_deg2_parseval`: `7.1543`<br>`part3_max3sat_and_deg4_barrier`: `25.5213`<br>`part4_eft_mechanisms_1_and_3`: `3.732` | `true` | `audit_passed: true` (`0` forbidden hits) | `8` counters (`5376`, `338`, `392`, `290`, `158`, `241`, `20`, `274`) |
| **`S3`** | `probe_s3_eisenstein_mod12_3col_sat3.py` → `receipt_s3.json` | **`8.8301`** | `part1_eisenstein_mod12_sat3`: `0.0817`<br>`part2_3_canonical_gadgets`: `1.0082`<br>`part2_er_c_sweep`: `7.74` | `true` | `audit_passed: true` (`0` forbidden hits) | `6` counters (`5872`, `36`, `30`, `4264`, `663446`, `200`) |
| **Total** | `research/Run9_SAT3_Flicker_Curiosity_Lab/` | **`47.9924`** (`< 900 s` budget) | All 3 scripts `< 60 s` per-script cap | `true` (`3/3`) | `0` violations across `py=3`, `receipts=3` | `21/21` strictly positive |

**Exploratory Validator Status (`audit_nff_research_lab.py`):**
- `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py --mode exploratory research/Run9_SAT3_Flicker_Curiosity_Lab/` → **`NFF-LAW-2c Audit [PASS] | mode=exploratory | target=research/Run9_SAT3_Flicker_Curiosity_Lab | py=3 | receipts=3 | csv=0 | violations=0`**.

---

## 2. Cross-Lens Comparison Table (`S1` vs `S2` vs `S3`)

| Lens | EFT Operator / Carrier | Positive Regime (What Worked Cleanly) | Exact Wall / Barrier | Guardrail ID |
|---|---|---|---|---|
| **`S1`** | `#067` Disjoint First-Violated-Clause Partition (`2^n = #SAT + \sum_j \|H_j^{\mathrm{first}}\|`) + One-Arm Ratchet (`W_0` anchor `k=6`, Quotient-Shear cut signatures) + `P_k` overlap strata + Factorial / K-orial / Squarorial anchors | `48/48` exact conservation (`n=8..14`). On `carry_chain` & `xor_chain` (`n=12..32`), Iterative Ratchet holds `peak_states = 4` (`w0_compression = 3.0` on carry chains), beating DPLL by **`~191.2x`** on `carry_chain_unsat` at `n=32` (`0.613 ms` vs `117.191 ms`, `4,841` DPLL decisions) and giving exact `#SAT` (`17,215` at `n=32`). On `3! = 6` periodic-tiled 3-SAT (`n=6..36`), `log2(#SAT)` linearizes with **`R^2 = 1.0`** and `peak_states <= 6`. | On random 3-SAT near $\alpha_c = 4.267$, expander topology induces $\Omega(n)$ bisection cutwidth: `w0_compression` collapses to `1.0` (`n \ge 20`) and `log2(mean_ratchet_peak_states)` scales linearly with `n` (`slope = 0.396195`, `R^2 = 0.994796`, reaching `308.0` states at `n=22`), resisting fixed factorial/korial/squarorial anchors. | `SAT-GUARD-1` |
| **`S2`** | Degree-2/3 Walsh–Hadamard Flicker Lift (`E_\varphi(s)`) + `#125` `parsevalE2Q` (`denom = q`) `Q_lo`/`Q_hi` split + Squier `LDL^T` PSD Gram certificates + Newton Shadow + `X^2, X^3, X^4` Boolean absorbers | Exact Walsh lift across `5,376` assignments (`0` integer/float discrepancies, `max_parseval_identity_err = 0.0`) and exact `Q_lo + Q_hi` additivity (`338` checks). `X^2..X^4` absorbers monotonically tighten `MAX-3-SAT` bounds (`ldlt_recon_err <= 1.11e-16`), and Degree-4 Squier `LDL^T` certifies UNSAT cleanly at $\alpha_{\mathrm{Squier}} = 4.5$ (`n=6`) and `6.0` (`n=8`) with `0` false positives. | `Q_hi` (`deg=3`) holds `~12–14.3%` (`~1/7`) of `L^2` variance yet carries `100%` of odd spin-flip frustration (`||c_3||_1 = m/8 >= c_0` → `0%` naive Parseval-CS certification at every $\alpha$). Sound `deg-2` spectral Squier needs $\alpha_{\mathrm{Squier}} = 16.0$ at `n=12` ($\Omega(n)$), while `deg-4 LDL^T` UNSAT certification at $\alpha \in \{5.0, 6.0, 8.0\}$ collapses to **`0.0`** at `n=10, 12` (Grigoriev–Schoenebeck $\Omega(n)$ degree barrier). | `SAT-GUARD-2` |
| **`S3`** | Eisenstein `ℤ[ω]` (`x_u^3 - 1 = 0`, `x_u^2 + x_u x_v + x_v^2 = 0`) + Mod-12 `4-Rail` (`ℤ[ζ_{12}]`, `𝔽_7`, `𝔽_{13}`) + `X^3 - 1` Cubic Absorber PC + `#085` Reciprocity (`mobiusUnitInversion`, `bangZeroCircleSwitch`) | `30/30` exact 3-SAT-to-3-COL equivalence (`|V|=3+2n+6m`, `|E|=3+3n+13m`, avg degree `-> 4.33`). `#085` `mobiusUnitInversion` detects non-bipartite odd cycles (`Im sum w != 0`, $\chi \ge 3$) on all `6/6` gadgets. `k=3` `X^3 - 1` PC certifies `W_5, W_7, W_9` unpinned and `K_4`, `Moser_Spindle` pinned. On `n=18` ER graphs, local ego `N[v]` `k=3` PC catches `12/19` UNSAT at `c=4.69` and `24/25` at `c=5.5`. | Triangle-free `Mycielski_M4_Grotzsch` (`11v, 20e, Tr(A^3)=0`) defeats `pin+AC3+bipartite`, Hoffman (`2.37016 < 3`), Eisenstein Rayleigh (`-2.70156 < -1.81818`), `#085` lifting ($\chi \ge 3$ only), and `k=2, 3, 4` `X^3 - 1` PC (`1,217` pivots at `k=4`), marking an algebraic degree wall `>= 5`. Global `k=3` PC hits the `600`-pivot cap (`0/19` at `c=4.69` on `n=18` ER). | `SAT-GUARD-3` |

---

## 3. Detailed Findings by Lens

### 3.1 Lens `S1`: `#067` Disjoint First-Ownership & One-Arm Ratchet vs. DPLL

1. **Exact `#067` First-Violated-Clause Partition (`48` runs, `n = 8, 10, 12, 14`):**
   - Across all `4` families (`structured_carry_sat`, `structured_xor_unsat`, `structured_pigeonhole_k4_unsat`, `random_3sat_alpha_4.267`), `4` sizes (`n = 8, 10, 12, 14`), and `3` clause orderings (`natural_order`, `jw_order`, `cluster_order`), the conservation identity $2^n = \#\mathrm{SAT} + \sum_{j=1}^m |H_j^{\mathrm{first}}|$ held with `conservation_exact: true` in `48/48` runs.
   - **Clause-order sensitivity:** Reordering clauses preserves the total partition sum identically while redistributing owner concentration:
     - On `structured_pigeonhole_k4_unsat` at `n = 14` (`m = 48`, `2^{14} = 16,384`): `natural_order` concentrates all falsifications in `16` active owners (`gini = 0.770833`, `normalized_entropy = 0.671446`, `prefix_50_coverage = 1.0`), whereas `jw_order` and `cluster_order` interleave padding clauses and spread ownership to `44` (`gini = 0.750163`, `normalized_entropy = 0.715859`, `prefix_50_coverage = 0.984375`) and `48` active owners (`gini = 0.750081`, `normalized_entropy = 0.716034`).
     - Conversely, on `random_3sat_alpha_4.267` at `n = 14` (`m = 60`, `#SAT = 3`), `cluster_order` raises concentration relative to `natural_order`: `gini` increases from `0.761458` to `0.812577`, `normalized_entropy` drops from `0.722331` to `0.66146`, `prefix_25_coverage` increases from `0.872474` to `0.91423`, and `active_owners` decreases from `44` to `36`.

2. **Structured Arithmetic 3-SAT (`n = 12, 16, 20, 24, 28, 32`):**
   - **Carry-chain UNSAT (`carry_chain_unsat`):** DPLL decision nodes and runtime scale exponentially across `n = 12..32`, whereas Iterative One-Arm Ratchet (with `W_0` anchor `k_anchor = 6`, `w0_raw_survivors = 12`, `w0_unique_sigs = 4`, `w0_compression = 3.0`) holds `peak_states = 4` identically at every size:

     | `n` | `m` | DPLL Decisions | DPLL Backtracks | DPLL Time (`ms`) | Iterative Ratchet `peak_states` | Iterative Ratchet `total_unique_states` | Iterative Ratchet Time (`ms`) | Speedup (`DPLL / Ratchet`) |
     |---:|---:|---:|---:|---:|---:|---:|---:|---:|
     | `12` | `29` | `22` | `23` | `0.58` | `4` | `9` | `0.258` | `2.25x` |
     | `16` | `39` | `60` | `61` | `1.721` | `4` | `17` | `0.336` | `5.12x` |
     | `20` | `49` | `182` | `183` | `4.892` | `4` | `25` | `0.409` | `11.96x` |
     | `24` | `59` | `404` | `405` | `10.278` | `4` | `33` | `0.485` | `21.19x` |
     | `28` | `69` | `1,848` | `1,849` | `42.796` | `4` | `41` | `0.535` | `79.99x` |
     | `32` | `79` | `4,841` | `4,842` | `117.191` | `4` | `49` | `0.613` | **`191.18x`** |

     *(Note: `receipt_s1.json` records `117.191 ms` vs `0.613 ms` (`~191.2x`); `worker_s1/handoff.md` recorded an earlier run at `162.071 ms` vs `0.787 ms`, `~206x`.)*
   - **Carry-chain SAT (`carry_chain_sat`, `n = 12..32`):** Iterative Ratchet maintains `peak_states = 4` (`w0_compression = 3.0`) and returns exact `#SAT` (`68 -> 175 -> 615 -> 1,576 -> 5,750 -> 17,215` at `n = 32`, `0.641 ms` vs DPLL `0.809 ms` / `16` decisions).
   - **Coupled XOR chains (`xor_chain_sat` & `xor_chain_unsat`, `n = 12..32`):** DPLL unit propagation resolves `xor_chain_sat` in `2` decisions (`1.078 ms` at `n = 32`) and `xor_chain_unsat` in `7` decisions / `8` backtracks (`6.772 ms` at `n = 32`, `224` unit propagations); Iterative Ratchet holds `peak_states = 4` (`w0_compression = 1.0`, `exact_num_sat = 4` for SAT, `0` for UNSAT) in `0.697 ms` and `0.696 ms` at `n = 32`.

3. **Random 3-SAT Phase Sweep (`alpha in {3.0, 4.267, 5.5}`, `10` seeds/cell):**
   - Across `n = 12..28`, DPLL resolves instances in `3.2..11.0` mean decisions (`0.161..3.28 ms`).
   - Meanwhile, `w0_ratchet_mean_compression` drops to `1.0` at `n >= 20` (with a minor `1.0143` at `n = 28, alpha = 4.267`), and Iterative Ratchet `iter_ratchet_mean_peak_states` grows exponentially across `n = 12, 16, 20`:
     - `alpha = 3.0`: `31.9 -> 101.4 -> 362.6` (`iter_ratchet_mean_compression`: `1.5965 -> 1.4956 -> 1.36`)
     - `alpha = 4.267`: `20.4 -> 53.1 -> 165.2` (`iter_ratchet_mean_compression`: `1.2224 -> 1.1052 -> 1.1214`)
     - `alpha = 5.5`: `9.0 -> 28.1 -> 60.0` (`iter_ratchet_mean_compression`: `1.022 -> 1.0421 -> 1.0301`)
   - Dedicated `alpha_c = 4.267` scaling (`n = 8..22`, `8` trials/point) fits `log2(mean_ratchet_peak_states) = 0.396195 * n - 0.467205` with **`R^2 = 0.994796`** (`mean_ratchet_peak_states` rises from `6.75` at `n = 8` to `308.0` at `n = 22`).

---

### 3.2 Lens `S2`: Walsh–Hadamard Lift + `#125` Parseval `Q_lo`/`Q_hi` + Squier `LDL^T`

1. **Exact Walsh–Hadamard Lift (`5,376` assignments, `n = 8, 10, 12`):**
   - Exhaustive checks over all `2^n` assignments for `(n, m) = (8, 34), (10, 43), (12, 51)` confirmed $E_\varphi(s) = \frac{m}{8} + \sum_i c_1[i] s_i + \sum_{i<j} c_2[i,j] s_i s_j + \sum_{i<j<k} c_3[i,j,k] s_i s_j s_k$ with `int_8E_discrepancies = 0`, `max_float_err = 0.0`, and `max_parseval_identity_err = 0.0` ($\mathrm{Var}_s(E_\varphi) = E_{\mathrm{walsh,lo}} + E_{\mathrm{walsh,hi}}$: `3.15625`, `4.484375`, `7.328125`).

2. **`#125` `parsevalE2Q` & Degree-2 Phase-Transition Sweep (`alpha in [2.0, 8.0]`, `n = 12, 16, 20`, `6` trials/point):**
   - Prime-indexed `#125` `parsevalE2Q` (strictly `denom = q` in `Fraction`) passed `338` band checks with exact `Q_lo + Q_hi` additivity.
   - In Walsh degree space, `Q_hi` (`deg = 3`) carries `avg_qhi_var_frac` of `~0.124–0.161` (`~1/7` of non-constant `L^2` variance), yet `avg_qhi_c3_l1` closely tracks $c_0 = m/8$ (specifically, `||c_3||_1 <= m/8` with equality when cubic triples are distinct, while `Q_2(0) = c_0 = m/8 >= min_s Q_2(s)`), so any degree-2 bound subtracting `||c_3||_1` or naive `Q_hi` Parseval Cauchy–Schwarz yields **`deg2_parseval_qhi_cs_unsat_frac = 0.0`** at every $\alpha \in [2.0, 8.0]$.
   - Dropping `E_3` (`Q_2` projection-only with `X^2` absorber) turns positive at `alpha = 4.5` (`n = 12`), `4.0` (`n = 16`), and `4.267` (`n = 20`), whereas the sound spectral `E_3` bound yields `deg2_spectral_unsat_frac = 0.0` across `[2.0, 8.0]` for all three sizes. In the extended `n = 12` sweep (`alpha = 8.0..32.0`), sound `deg-2` Squier first certifies UNSAT at **`alpha_squier_deg2_spectral_n12 = 16.0`** (`25%` at `16.0`, `50%` at `20.0`, `75%` at `24.0`, `87.5%` at `28.0`, `100%` at `32.0`).

3. **`MAX-3-SAT` Tightness Gap, Degree-4 Squier `LDL^T`, & Grigoriev–Schoenebeck Barrier:**
   - **`MAX-3-SAT` gap at `n = 10` (`alpha = 2.0..8.0`):** `avg_max3sat_gap_vs_deg2_sound` stays between `4.3407` (`alpha = 2.0`, `avg_true_min_E = 0.0`, `avg_deg2_sound_lb = -4.3407`) and `6.6726` (`alpha = 8.0`, `avg_true_min_E = 2.25`, `avg_deg2_sound_lb = -4.4226`, `avg_q2_x2_lb = 1.7996`, `avg_parseval_cs_lb = -5.7317`). At `alpha = 4.267`, `avg_true_min_E = 0.25`, `avg_q2_x2_lb = -0.1085`, `avg_deg2_sound_lb = -4.5833`, `gap = 4.8333`.
   - **Degree-4 Squier `LDL^T` (`M_4`):** Achieves `ldlt_verified_frac = 1.0` (`0` false positives) and tightens `MAX-3-SAT` gaps down to `0.1988..0.459` at `n = 6` (`D = 22`) and `0.5627..1.4587` at `n = 8` (`D = 37`), certifying UNSAT starting at **`alpha_squier_deg4 = 4.5`** (`n = 6`) and **`6.0`** (`n = 8`).
   - **Grigoriev–Schoenebeck `Omega(n)` Degree Barrier (`grigoriev_schoenebeck_scaling` on certified-UNSAT instances):**
     - `n = 6` (`D = 22`): `deg4_cert_rate_on_unsat = 1.0` at `alpha = 5.0, 6.0, 8.0`.
     - `n = 8` (`D = 37`): `0.5` at `alpha = 5.0` (`deg4_lbs = [0.1755, -0.2308]`), `1.0` at `alpha = 6.0, 8.0`.
     - `n = 10` (`D = 56`): **`0.0`** at `alpha = 5.0, 6.0, 8.0` (`deg4_lbs = [-0.656, -0.2693]`, `[-0.2014, -0.1043]`, `[-0.4293, -0.0658]`).
     - `n = 12` (`D = 79`): **`0.0`** at `alpha = 5.0, 6.0, 8.0` (`deg4_lbs = [-3.0787], [-1.8587], [-1.059]`).

---

### 3.3 Lens `S3`: Eisenstein `ℤ[ω]` & Mod-12 `4-Rail` 3-Coloring / 3-SAT-to-3-COL

1. **Eisenstein `ℤ[ω]`, Mod-12 `4-Rail` (`ℤ[ζ_{12}]`), and 3-SAT-to-3-COL Equivalence:**
   - The `ℤ[ω]` edge polynomial $x_u^2 + x_u x_v + x_v^2$ vanishes identically on $x_u \neq x_v \in \{1, \omega, \omega^2\}$ and has norm `9` on monochromatic edges (`eisenstein_edge_matrix_exact: true`).
   - Lifting via $\omega = \zeta_{12}^4 = \zeta_{12}^2 - 1$ onto the Mod-12 `4-Rail` Galois automorphisms $\sigma_r(\zeta_{12}) = \zeta_{12}^r$ yields exact orientation separation: `R1, R7 -> identity_omega` (`N_{ℚ(ζ_{12})/ℚ}(3) = 81` on monochromatic pairs), `R5, R11 -> conjugate_omega2`, with $X^2 + X + 1$ splitting completely over `𝔽_7` (`R7`, roots `[2, 4]`) and `𝔽_{13}` (`R1`, roots `[3, 9]`) while remaining inert over `𝔽_5` (`R5`, `[]`).
   - Across `30` 3-SAT instances (`n = 4..8`, `19` SAT / `11` UNSAT), the 3-SAT-to-3-COL reduction (`|V| = 3 + 2n + 6m`, `|E| = 3 + 3n + 13m`) matched DPLL 100% (`all_equivalences_exact: true`), with `max_vertex_blowup_V_over_n = 37.571`, `max_edge_blowup_E_over_m = 14.25`, and reduced graph average degree `4.12..4.237` (asymptotic limit `13/3 ≈ 4.33`, just below the ER 3-colorability threshold `c ≈ 4.69`).

2. **Canonical Non-3-Colorable Gadget Triage (`6` Gadgets):**

   | Gadget (`n`, `m`, triangles) | `pin+AC3+bip` | Hoffman (`bound` / refutes) | Eisenstein Rayleigh (`l_min` vs `thresh`) | `#085` `mobius_im_sum_w` (`chi >= 3`) | `k=2` `X^3-1` PC (`F_7`) | `k=3` unpinned `X^3-1` PC (`F_7`) | `k=3` pinned `X^3-1` PC (`F_7` / `F_{13}`) | `k=4` pinned (`F_7`) |
   |---|---:|---:|---:|---:|---:|---:|---:|---:|
   | `K4` (`4v, 6e, 4Δ`) | `true` | `4.0` (`true`) | `-1.0 > -1.5` (`true`) | `2.07568` (`true`) | `false` (`6` piv) | `false` (`22` piv) | **`true`** (`31` piv) | — |
   | `Moser_Spindle` (`7v, 11e, 4Δ`) | `false` | `2.71218` (`false`) | `-1.85577 < -1.57143` (`false`) | `0.84007` (`true`) | `false` (`11` piv) | `false` (`75` piv) | **`true`** (`109` piv) | — |
   | `OddWheel_W5` (`6v, 10e, 5Δ`) | `true` | `3.1319` (`true`) | `-1.61803 > -1.66667` (`true`) | `-0.49498` (`true`) | `false` (`10` piv) | **`true`** (`63` piv) | **`true`** (`65` piv) | — |
   | `OddWheel_W7` (`8v, 14e, 7Δ`) | `true` | `3.09384` (`true`) | `-1.82843 < -1.75` (`false`) | `1.8874` (`true`) | `false` (`14` piv) | **`true`** (`115` piv) | **`true`** (`117` piv) | — |
   | `OddWheel_W9` (`10v, 18e, 9Δ`) | `true` | `2.92495` (`false`) | `-2.16228 < -1.8` (`false`) | `-0.25792` (`true`) | `false` (`18` piv) | **`true`** (`183` piv) | **`true`** (`185` piv) | — |
   | `Mycielski_M4_Grotzsch` (`11v, 20e, 0Δ`) | `false` | `2.37016` (`false`) | `-2.70156 < -1.81818` (`false`) | `-1.24075` (`true`) | `false` (`20` piv) | `false` (`210` piv) | **`false`** (`267` piv) | **`false`** (`1,217` piv) |

3. **Erdős–Rényi `G(n, c/n)` Sweep (`n = 18`, `25` trials per `c` across `c = 2.5..6.5`):**
   - `sat_3col_fraction` drops across the phase transition: `0.96` (`c=2.5`) → `0.56` (`3.5`) → `0.56` (`4.0`) → `0.16` (`4.5`) → `0.24` (`4.69`) → `0.12` (`5.0`) → `0.0` (`5.5, 6.5`).
   - At `c = 4.69` (`19` UNSAT instances): `pin+AC3+bipartite` catches `11/19`, `K_4` subgraph catches `11/19`, **localized ego-neighborhood `N[v]` `k = 3` `X^3 - 1` PC catches `12/19`**, while truncated global `k = 3` PC (`max_pivots = 600`), Hoffman, and Eisenstein Rayleigh each catch **`0/19`**.
   - At `c = 5.0` (`22` UNSAT): local ego `k = 3` PC catches `19/22` vs `15/22` (`pin+AC3+bip`), `16/22` (`K_4`), `1/22` (Hoffman), `0/22` (Rayleigh / global `k = 3` PC).
   - At `c = 5.5` (`25` UNSAT): local ego `k = 3` PC catches **`24/25`** vs `22/25` (`pin+AC3+bip`), `23/25` (`K_4`), and **`0/25`** (Hoffman / Rayleigh / global `k = 3` PC).
   - At `c = 6.5` (`25` UNSAT): local ego `k = 3` PC catches `24/25`, `pin+AC3+bip` `24/25`, `K_4` `23/25`, Hoffman `12/25`, Rayleigh `3/25`, global `k = 3` PC `0/25`.

---

## 4. 5-Mechanism EFT Toolkit Synthesis (All 5 Mechanisms Tested & Logged)

All 5 mechanisms from the EFT toolkit were implemented, executed, and verified across `S1`, `S2`, and `S3`:

| # | EFT Mechanism | Lens & Receipt Evidence | Positive Regime | Exact Wall / Breakdown | Verdict |
|---|---|---|---|---|---|
| **1** | **Newton Shadow** (`P_1..P_6`, Newton–Girard `e_2, e_3`, Laguerre–Samuelson, Schatten-4/6) | `S2` (`241` moment checks, `n=12`, `alpha=3.5..12.0`) | Sound spectral trace bounds from power sums `P_k` of `M_2` | Strictly weaker than exact `LDL^T`: `alpha_exact_q2_pos = 4.267`, whereas `alpha_newton_schatten6_pos = null` (`-8.47555` at `alpha=12.0`) and `alpha_newton_laguerre_samuelson_pos = null` (`-18.54324` at `alpha=12.0`); `shifts_alpha_squier_downward = false`; blind to `Q_hi` | Does not lower $\alpha_{\mathrm{Squier}}$ |
| **2** | **`P_k` Operators** (`k = 1, 2, 3` clause-overlap strata) | `S1` (`30` checks at `n=20`, `alpha in {3.0, 4.267, 5.5}`) | Mean `overlap_k2` tracks clause coupling (`75.4 -> 162.9 -> 262.5`), correlating strongly with Ratchet frontier pruning (`r = -0.6626` vs `log2(ratchet_peak_states)`) and moderately with DPLL branching (`r = +0.2291` vs `log2(1 + dpll_decisions)`) | Structural density diagnostic only; does not remove $\Omega(n)$ expander cutwidth at fixed $\alpha_c = 4.267$ | Diagnostic predictor, not a bypass |
| **3** | **`X^2` & `X^k` Absorbers** (`S2`: `X^2, X^3, X^4` Boolean absorbers; `S3`: `X^3 - 1` cubic absorber) | `S2` (`20` ablations at `n=8`, `ldlt_recon_err <= 1.11e-16`); `S3` (`663,446` PC pivot checks over `F_7`/`F_{13}`) | **`S2`:** Monotonic `MAX-3-SAT` tightening (`no_absorber < x2_diag_only <= x2_plus_deg2 <= x2_plus_x3 <= full_x2_x3_x4`, certifying UNSAT at `alpha=5.0` `-0.5144 -> +0.4747` and `alpha=8.0` `-0.6857 -> +1.5049`). **`S3`:** `k=3` `X^3 - 1` PC beats `k=2` (which fails all `6/6` gadgets), certifies `W_5/W_7/W_9` unpinned & `K_4/Moser` pinned, and local ego `N[v]` `k=3` PC catches `12/19` (`c=4.69`) and `24/25` (`c=5.5`) | **`S2`:** Fails at `alpha = 4.267` (`-1.8568 -> -0.2748 < 0` vs `true_min_E = 1`) and collapses at `n = 10, 12` (Grigoriev–Schoenebeck $\Omega(n)$ wall). **`S3`:** Defeated at `k = 2, 3, 4` by triangle-free `Mycielski_M4` (`1,217` pivots at `k = 4`) → algebraic degree wall `>= 5`; global `k = 3` overflows `600` pivots on `n = 18` ER | Sharpest algebraic gain in bounded degree / local neighborhoods; bounded by degree walls (`GS` & `M_4`) |
| **4** | **`#085` Reciprocity Rules** (`mobiusUnitInversion` `w(1/2 + i*lam)`, `bangZeroCircleSwitch` `J_R(z) = -R^2/z`) | `S3` (`4,264` spectral reciprocity checks across all `6` canonical gadgets) | `w` lands on `|w| = 1` (`err <= 4.44e-16`) and detects odd-cycle asymmetry (`Im sum w != 0`, proving $\chi \ge 3$) on **all `6/6` gadgets** including triangle-free `M_4` (`Im sum w = -1.24075` despite `Tr(A^3) = 0`); `J_R` swaps `+\lambda_{\max} \leftrightarrow \lambda_{\min}` (`err <= 8.88e-16`) and `{1, \omega, \omega^2} \leftrightarrow {-1, -\omega^2, -\omega}` | Preserves spectral gap ratio (`1 - \lambda_{\max}/\lambda_{\min}`), so it cannot lift $\chi \ge 3$ to $\chi \ge 4$ on `M_4` (`Hoffman = 2.37016 < 3`) | Exact $\chi \ge 3$ detector; cannot separate $\chi = 4$ from $\chi = 3$ |
| **5** | **Exact Flicker Factorial Anchoring** (`3!=6`, `4!=24`, `5!=120`, `6!=720`, `lcmAnchorNat`, `korialAnchor`, `squareorialAnchor`) | `S1` (`70` rescaling checks + `3` Wave-Shear `(A, t_wave, r_slot, d, u_cof, rem)` carrier checks) | On `periodic_tiled_3sat` tiled at `3! = 6` (`n=6..36`), `log2(#SAT)` linearizes against `t_tile = n/6` with **`R^2 = 1.0`** (`slope = 3.665513`, `max_abs_resid = 0.00161`) while `ratchet_peak_states` plateaus at `6` | On random 3-SAT at `alpha_c = 4.267` (`n=8..22`), `log2(mean_ratchet_peak_states)` scales as `0.396195 * n - 0.467205` (`R^2 = 0.994796`); fixed finite anchors do not collapse expander cutwidth | Exact linearization on periodic-tiled 3-SAT; blocked by $\Omega(n)$ expander cutwidth on random 3-SAT |

---

## 5. Formal Guardrails (`SAT-GUARD-1`, `SAT-GUARD-2`, `SAT-GUARD-3`)

- **`SAT-GUARD-1` (`ACTIVE` — Lens `S1`):** Disjoint `#067` first-violated-clause ownership ($2^n = \#\mathrm{SAT} + \sum_j |H_j^{\mathrm{first}}|$) holds identically on all 3-SAT instances (`48/48` verified), and One-Arm Ratchet cut-signature deduplication achieves `O(1)` frontier width (`peak_states = 4`) on bounded-bandwidth carry/XOR chains (`~191.2x` speedup at `n = 32` `carry_chain_unsat`) and `R^2 = 1.0` `log2(#SAT)` linearization on `3! = 6` periodic tiles. However, on random 3-SAT near $\alpha_c = 4.267$, expander cutwidth forces exponential frontier growth (`log2(peak_states) ~ 0.396195 n`, `R^2 = 0.994796`), preventing fixed factorial/korial/squarorial anchors from collapsing worst-case 3-SAT frontier width.
- **`SAT-GUARD-2` (`ACTIVE` — Lens `S2`):** The Walsh–Hadamard lift (`E_\varphi(s)`) and `#125` `parsevalE2Q` (`denom = q`) `Q_lo`/`Q_hi` split are algebraically exact (`0` discrepancies across `5,376` assignments, `338` exact additivity checks). However, `Q_hi` (`deg = 3`) holds `~12–14.3%` (`~1/7`) of `L^2` variance while carrying `100%` of odd cubic parity frustration (`||c_3||_1 = m/8 >= c_0`, giving `0%` naive `Q_hi` Parseval-CS UNSAT certification). Sound `deg-2` Squier requires $\alpha_{\mathrm{Squier}} = \Omega(n)$ (`16.0` at `n = 12`); `deg-4` Squier `LDL^T` with `X^2..X^4` absorbers certifies UNSAT at `alpha >= 4.5` (`n = 6`) and `alpha >= 6.0` (`n = 8`), then collapses to `0%` at `n = 10, 12` for $\alpha \in \{5.0, 6.0, 8.0\}$ (Grigoriev–Schoenebeck $\Omega(n)$ degree barrier). Newton Shadow (`P_1..P_6`, Laguerre–Samuelson, Schatten-6) is strictly weaker than `LDL^T` (`shifts_alpha_squier_downward = false`).
- **`SAT-GUARD-3` (`ACTIVE` — Lens `S3`):** Eisenstein `ℤ[ω]` (`x_u^2 + x_u x_v + x_v^2 = 0`) and Mod-12 `4-Rail` (`ℤ[ζ_{12}]`, `𝔽_7`, `𝔽_{13}`) encode 3-Coloring and 3-SAT-to-3-COL with `100%` equivalence (`30/30`, avg reduced degree `-> 4.33`). `#085` `mobiusUnitInversion` detects non-bipartite odd cycles ($\chi \ge 3$) on all `6/6` gadgets including triangle-free `M_4`, and `k = 3` `X^3 - 1` cubic absorber PC certifies `W_5, W_7, W_9` unpinned, `K_4` and `Moser_Spindle` pinned, and `12/19` (`c = 4.69`) / `24/25` (`c = 5.5`) UNSAT `n = 18` ER graphs when localized to ego neighborhoods `N[v]`. However, triangle-free `Mycielski_M4_Grotzsch` defeats `pin+AC3+bipartite`, Hoffman (`2.37016 < 3`), Rayleigh, `#085` spectral lifting, and `k = 2, 3, 4` `X^3 - 1` PC (`1,217` pivots at `k = 4`, algebraic degree wall `>= 5`), while global `k = 3` PC overflows `600` pivots on `n = 18` ER graphs.

---

## 6. Verification & Reproducibility Commands

Run from `/home/nothideokuze/NewMagik/ExactFlickerTheorem` (zero `lake`/`lean` invocations):

```bash
python3 -B research/Run9_SAT3_Flicker_Curiosity_Lab/probe_s1_first_ownership_ratchet_sat3.py
python3 -B research/Run9_SAT3_Flicker_Curiosity_Lab/probe_s2_squier_parseval_unsat_sat3.py
python3 -B research/Run9_SAT3_Flicker_Curiosity_Lab/probe_s3_eisenstein_mod12_3col_sat3.py
python3 -B Tracking/Build_Audits/audit_nff_research_lab.py --mode exploratory research/Run9_SAT3_Flicker_Curiosity_Lab/
```

Expected: all `3` probes exit `0` with `all_checks_ok: true` and `self_audit_nff_law_2c.audit_passed: true`, and `audit_nff_research_lab.py --mode exploratory` outputs `NFF-LAW-2c Audit [PASS] | ... | csv=0 | violations=0`.
