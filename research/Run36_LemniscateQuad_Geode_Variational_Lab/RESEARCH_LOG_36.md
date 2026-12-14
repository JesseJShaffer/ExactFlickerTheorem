# Run 36 Research Log (`v3.1.0` Upgrade Lab — Lemniscate `inv3D` + `24-M5` 4-Quadrant/8-Octant Spine, Bareiss `FractionPair`, `Option B` 4D Geode & Variational Crest/Wave Diagnostics)

**Date:** `2026-12-05`  
**Stage:** Stage II (Executed strictly AFTER Stage I `ExactFlickerTheorem v3.0.0` / `Run 24` received `auditor_r24_p3` **`UNCONDITIONAL PASS`** and Stage I SHA-256 lock)  
**Epistemic Status:** Strictly **Tier `(C)`** `NFF-LAW-2c+` Python exact-arithmetic & bisection-discovery research lab (`0` `.lean` edits, `0` `Tracking/**` edits, `0` `lakefile.toml` edits, `0` edits to `research/LegendreLMT/**` or prior `research/Run14B*`..`research/Run35*`, `0` `.csv` files, `0` `__pycache__`).  
**Producers & Receipts (`8` files exact in directory):**
- Worker 1 (RH `#085` Lemniscate + `24-M5` Binding, Perelman-Style Bareiss Rayleigh Entropy & `Option B` 4D K-orial Geode): [probe_r36_w1_rh_lemniscate_quad_entropy_geode.py](probe_r36_w1_rh_lemniscate_quad_entropy_geode.py) → [receipt_r36_w1_rh_lemniscate_quad_entropy_geode.json](receipt_r36_w1_rh_lemniscate_quad_entropy_geode.json)
- Worker 2 (Goldbach Lemniscate Outer-Lobe Void + `24-M5` Dihedral + `V1 ⊕ V2` + `#013/#066` Quotient-Shear + `varFlogWitness` + `#150` `Pven` Catalan + `k=2..6` Reciprocity + `R35-GUARD-W2-02` Drift): [probe_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.py](probe_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.py) → [receipt_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.json](receipt_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.json)
- Worker 3 (Legendre Lemniscate + `24-M5` Binding + `≤ 64×64` Bareiss Divisor-Gram Crests + Period-`W` Wave Segments + `V1 ⊕ V2` `{2,3,5,7}` Absorbers + `y = N^{2/3}` Bilinear `P-2` + `> 10^{100}` Pullback): [probe_r36_w3_legendre_lemniscate_bareiss_crest_wave.py](probe_r36_w3_legendre_lemniscate_bareiss_crest_wave.py) → [receipt_r36_w3_legendre_lemniscate_bareiss_crest_wave.json](receipt_r36_w3_legendre_lemniscate_bareiss_crest_wave.json)
- Reproduction & Custody Manifest: [MANIFEST_R36.md](MANIFEST_R36.md)

---

## 0. Protocol Compliance & Verified Reproducibility

All three producers enforce `NFF-LAW-2c+` and the mandatory Run 36 Lemniscate + `24-M5` + `#150` `FractionPair` / Bareiss spine:
- **Zero Forbidden AST Operations:** `0` `**` (`ast.Pow`), `0` `pow(...)` calls (using integer repeated squaring `int_pow`, `fp_pow`, `math.isqrt`, `floor_root_k`), `0` `complex` / `1j` / `mpc`, `0` `gcd` (`math.gcd`, `np.gcd`, `fractions.Fraction`, Euclidean `while` loops), `0` fixed-depth `lcm(1..D)` denominator cutoffs, `0` flat `lpf`/`spf` tables, `0` variable-step slices, `0` Eratosthenes/library sieves, `0` classical PNT/Mertens/zeta-zero tables, and `0` `float64` sign/positivity decisions.
- **Unified Native Geometry & Exact Rationality:** Every worker lifts onto Half 1's pure-rational `inv3D` Lemniscate spine (`ComplexOMCAndRational3DInversionBridge.lean` + `15-M5`) and `24-M5`'s `FourQuadrantSignedGrid` `!0` carry-free reflection (`(-t, -r)`) & un-inverted-`Z` 8-octant `V_4` mirror `(-X, Y, Z)`, certifying all comparisons with `#150` unreduced `FractionPair(u, v)`, `RationalPincer` enclosures, and Bareiss fraction-free integer elimination.
- **2× Fresh Sequential Byte-Identical Runs** (`env OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B ...`, `< 120 s` each, zero wall-clock timestamps inside JSON):

| Worker | Run 1 (s) | Run 2 (s) | Byte-Identical | `prospective_forecast_sha256` | Canonical `results_sha256` (`ensure_ascii=False`) | Receipt File SHA-256 |
|---|---:|---:|:---:|---|---|---|
| **`R36-W1`** | `14.37` | `14.50` | **YES** | `defa2c6df892274adfeb3008a37f5fc697135ee0be1d0393b8807a9962e4b4c5` | `7590be1846c80ba6370cfe8aa2a60b3946c096c59b8435321a67a27ba05ff558` | `82ed7d72f3df9ced807b5e6f5341d380ed59a925f65e6a4a273ea155f2b0af79` |
| **`R36-W2`** | `7.61` | `7.56` | **YES** | `fe826d16d87510a3ce7256546f6de6317ed6bb525d0e081e7c3921e78f96cd3f` | `5245f625b603857b6f37c48763b5d36c457c778b67ae7da81244ff08bea995e8` | `3af0e339f456a37a7ac6946361a06997c25eebc3c6392da16d70141777e6b700` |
| **`R36-W3`** | `32.56` | `32.12` | **YES** | `582b0d54e142180a965ac37c4a167f2e9db0e0251f68820f663689186f76bce7` | `6ab444c1a6ab2ac0d46ea5eab05c9070744aec30444ae6e10cdfc4b130b68e48` | `ea531ff72bcfd1aa99f8bbeb81b2dfe8cdc45020a673aef3403470216c468e56` |

- **Sealed Custody:** All three receipts fingerprint their referenced Stage I `v3.0.0` Lean leaves read-only (`all_checks_ok: true` decoupled from scientific guardrails), and `27/27` Stage I files remain invariant on disk (`MANIFEST_R36.md` §3).

---

## 1. Worker `R36-W1` — RH `#085` Lemniscate + `24-M5` Binding, Bareiss Rayleigh Entropy & `Option B` 4D Geode

### 1.1 Verified Positive Findings (`3` `R36-POS-W1-*` Gates)
1. **`R36-POS-W1-01` (Lemniscate + `24-M5` 4-Quadrant/8-Octant Binding & Zero Schur Leakage):**
   - Verified `0` collisions across **`239,900`** typed `FPSK` records `(t_wave, r_slot, u_cof, rem, ExactSpecies5Tuple, depth_e, base_p)` spanning all `8` dyadic heights `X ∈ {30, 210, 720, 2310, 10000, 30030, 65536, 131072}` (`lcm_B = 4..12`, `W_dyn = 12..27,720`).
   - Verified **`1,579`** Half 1 `inv3D` Lemniscate outer-lobe prime-void checks (`43 [prime, in_outer_lobe=False]` vs. `133 [7·19]`, `343 [7·49]`, `49 [7·7]` at `W = 30` slot 13), compact unit-disk `#085` quartet `RationalPincer` enclosures (`width_dec = 0.0`, critical-line fixed points `u_nsq = 1.0` at `β = 1/2`), **`239,915`** `24-M5` 4-Quadrant `!0` zero-carry & 8-Octant `V_4` checks, and **`7,040`** Schur block checks with **`0`** off-diagonal leakage on `E_+ ⊕ E_-` (`15D`, dims `8 + 7`) and Mod-12 `V_4` (`m = 8`).
2. **`R36-POS-W1-02` (Bareiss-Certified Rayleigh Positivity in Decoupled Noether Blocks):**
   - Pure-integer Bareiss elimination (**`16,897`** certifications, `0` `float64` sign decisions) establishes `λ_min(W_full, D_+) > 0` across **`100%`** of all `8` dyadic heights `X = 30..131,072` in decoupled `E_+` (dim 8) and `E_-` (dim 7) blocks under all three metrics (`D_FK`, `D_kor`, `G(0)`).
   - Pole-killed Basis A achieves `W_dyn` minimum Rayleigh margins `5.477805764542154e-8` (`E_+`) and `1.7176656108564e-7` (`E_-`) at `X = 131,072`, rising to `6.832197563255704e-7` (`E_+`) and `2.000189715190004e-6` (`E_-`) under `D_kor`.
3. **`R36-POS-W1-03` (`Option B` 4D `#150` K-orial Shifted Hyper-Catalan Geode — Zero Degree Grinding):**
   - Verified **`4,300`** pure-rational 4D K-orial Geode evaluations and **`186`** certified `RationalPincer` brackets (`width ≤ 1e-22..1e-25`, `0` radicals, `0 ℂ`, `0 float64`, `0 gcd`) across:
     - **Bring–Jerrard quintics:** `X^5 - X - 1 = 0` anchored at `7/6` (`max_order = 4, 6, 8`, `terms_summed = 70, 210, 495`, `width = 6.94e-26..7.83e-26`, residual `1.62e-25`) plus parametric `X^5 - X - c = 0` for `c ∈ {1/2, 1, 2, 5, 10}` (`width ≤ 9.62e-25`).
     - **Un-depressed `RSC` characteristic cubics:** `N ∈ {12, 360, 4725, 1188}`, recovering all `3` roots `{R, S^2, C^3}` inside `RationalPincer` brackets (`width ≤ 9.39e-23`) with `Δ_dep ≥ 0`.
     - **Lemniscate & `#085` equations:** `(X^2+Y^2)^2 - (R_sq^2/N) X Y = 0` (`exact_root = 24/13`, `width = 5.43e-25`) and `#085` axis lemniscate `(u^2+v^2)^2 - 2(u^2-v^2) = 0` (`v = 1/3`, `width = 6.41e-25`).
     - **`PrimeEX` infinite-Geode collapse (`25-M4b`):** Verified exact collapse `(1 - α)(1 - s α^2) + s α^2 + c α^3 = 1 - α + (s + c) α^3 = 0` across `4` parameter pairs with `1 - s α^2 ≠ 0` on every `RationalPincer` (`width ≤ 9.32e-25`, `100`-term `k=3` Fuss–Catalan agreement `< 1e-12`), plus the boundary singularity guard witness `s = 1, c = -1, α = 1` where `1 - α + (s+c) α^3 = 0` yet `1 - s α^2 = 0`.

### 1.2 Honest Guardrail (`1` `R36-GUARD-W1-*` Barrier)
- **`R36-GUARD-W1-01` (`GUARDRAIL_ACTIVE` — Basis B `E_+` Near-Null Intrinsic Decay):**
  - On `Basis B` `E_+` (dim 8), the Bareiss-certified Rayleigh minimum decays overall by **~5 decades** across `X = 30..131,072` (locally non-monotone: `1.0449e-10` at `X=30` → `2.6354e-13` at `210` → `3.1263e-13` at `720` → `3.3566e-13` at `2310` → `5.5524e-15` at `10000` → `1.1993e-14` at `30030` → `9.6698e-15` at `65536` → `1.4609e-15` at `131072` for `W_dyn`) even under scale-free `G(0)` (`min = 6.838973831690964e-14`) and bounded K-orial `τ_kor` (`min = 2.234323837058128e-15`), as well as `c_FK` (`1.434616314632819e-15` at `W = 30`, `1.460854007206969e-15` at `W_dyn`).
  - While `τ_kor > c_FK` holds at every height, the `~1e-14..1e-15` decay is **intrinsic to non-pole-killed `B_7` splines on `E_+`** (whereas Basis B `E_-` min is `2.535385096313902e-14` and pole-killed Basis A `E_+` min is `5.477805764542154e-8`).

---

## 2. Worker `R36-W2` — Goldbach Lemniscate, `24-M5`, `V1 ⊕ V2`, Quotient-Shear & `R35-GUARD-W2-02` Drift

### 2.1 Verified Positive Findings (`4` `R36-POS-W2-*` Gates)
1. **`R36-POS-W2-01` (Lemniscate Outer-Lobe Void Exact Separation):**
   - Half 1 pure-rational `inv3D` (`R_sq = 120`, `23` parametrization & involution checks, `54` `0`-`√` void identities, `46` monotone divisor-radius checks, `4,116` Goldbach pairs mapped across `E ∈ {120, 720, 2310, 10000, 30030, 60060, 100000}` plus samples at `518,400` and `1,000,000`) cleanly separates `PA-PA` Goldbach pairs (empty outer-lobe divisor void on both arms) from composite inner-lobe divisor hyperbolas (`A_miss` and `CC`) purely via `#150` `FractionPair` cross-multiplication (`0 √`, `0 float64`).
2. **`R36-POS-W2-02` (`24-M5` Toroidal Zero-Carry Dihedral & 8-Octant `V_4`):**
   - `24-M5` 4-Quadrant `!0` diagonal flip exhibits **`0` carry distortion** across all `4` `E ↦ E + 2` dihedral windows (`[10000, 10040]`, `[60060, 60100]`, `[518400, 518440]`, `[999960, 1000000]`): **`4,032`** toroidal seam checks, **`4,032`** 8-octant `V_4` parity checks, **`80`** `E ↦ E + 2` zero-persistence transitions (`0` violations), and **`80`** 3-factor Gauss/Eisenstein/Hamilton triprime splits.
3. **`R36-POS-W2-03` (`V1 ⊕ V2`, `#013/#066` Quotient-Shear, `varFlogWitness`, `#150` `Pven` Catalan & `k=2..6` Reciprocity):**
   - `V1` (`Depth ≤ 5` `PseudoRSC` + `CC-7`), `V2` (Newtonian Flicker Atom, `256,318` pulses fired, `27` depth-6 tokens excised), and unified `V1 ⊕ V2` agree **`100%`** across **`10,014`** samples up to `10^6` (`max_D5_exponent = 5`).
   - `#013/#066` Quotient-Shear harvests **`25,995 / 35,988` (`0.722324`)** `GPF > √E` composites at `E = 10^6` (`69,353` total harvests across `10k..1M`, peaking at `83.7280%` for `E = 60,060`) with **`0` square rails above `√E`** and zero-slack disjoint LPF conservation.
   - `varFlogWitness` (`657` absorber transfers across `5#..17#` and `4!..9!`), `#150` `FractionPair` disjoint `Pven` Catalan sandwiches (`W_all, W_prime, W_comp, W_minus, W_plus` across `E = 120..1,000,000`, `485,145` `#150` ops, `pincer_width ≤ 2.5e-19`), and `k = 2..6` all-`k` reciprocity (`6,047` checks) hold with **`0` errors**.
4. **`R36-POS-W2-04` (Structural Decomposition of `H/N_y` & `varFlogWitness` Middle-Shielding):**
   - `#066` Quotient-Shear isolates single-hit `GPF > √E` semiprimes `S_unbal / N_y`: at the global `H/N_y` maximum **`0.6593565`** (`E = 75,562,772`, `G1.4 t = 2`), unbalanced semiprimes account for `S_unbal / N_y = 0.4753353` (`72.1%` of `H`).
   - `varFlogWitness` middle-prime shielding `E = W + δ` lowers `H/N_y` at `W = 510,510` by **`0.0255281`** from unshielded `δ = 0` (`0.6148857`) to `δ = 4` (`0.5893576`).

### 2.2 Honest Guardrails (`2` `R36-GUARD-W2-*` Barriers)
- **`R36-GUARD-W2-01` (`VERIFIED_BARRIER` — `{2, 3, 5}` Escapes `Depth ≤ 5` at `7^6 = 117,649`):**
  - Peeling `{2, 3, 5}` alone locks surviving cofactors to `Ω ≤ 5 ∧ max_e ≤ 5` strictly below `7^6 = 117,649` (verified at `U = 1,000; 10,000; 46,655; 117,648`), whereas at `U ≥ 117,649` (`U = 518,400` and `U = 1,000,000`) cofactors escape to `Ω = 6, max_e = 6` (`518,400`) and `Ω = 7, max_e = 7` (`1,000,000`). Preserving `Depth ≤ 5` through `10^6` requires `{2, 3, 5, 7}` (`11^6 = 1,771,561 > 10^6`) or the `k = 6` cutoff `z_6 = ⌊U^{1/6}⌋`.
- **`R36-GUARD-W2-02` (`OPEN_BARRIER` — Persistent `H/N_y` Drift Toward Dyadic Mean `0.6858365440`):**
  - Despite `varFlogWitness` middle-shielding and `#066` `GPF > √E` isolation, pointwise `H/N_y` on unshielded targets climbs persistently with scale: `10k` pooled `0.5266344` (`48`-target ladder reaches `0.6222388` at `E = 2,000,000`, `2M` pooled `0.6133238`) → `G5` max `0.6445587` (`E = 1,770,100`) → `G1.4 t = 1` **`0.6441214`** (`E = 37,785,032`) → `G1.4 t = 2` **`0.6593565`** (`E = 75,562,772`, margin `0.0264801` below `0.6858365440` and `0.3406435` below `1`). Closing `H(E) < N_y(E)` unconditionally across all even `E` remains open against cross-owner correlation.

---

## 3. Worker `R36-W3` — Legendre Lemniscate, `≤ 64×64` Bareiss Divisor-Gram Crests, Period-`W` Waves & `y = N^{2/3}` Diagnostics

### 3.1 Verified Positive Findings (`5` `R36-POS-W3-*` Gates)
1. **`R36-POS-W3-01` (Legendre Lemniscate & `24-M5` 4-Quadrant/8-Octant Shell Binding):**
   - **`100%`** of **`12,160`** shell addresses across `6` shells (`N ∈ {30, 120, 210, 720, 1000, 4000}`, `802` primes + `11,358` composites) verify the pure-rational `inv3D` Lemniscate curve `(X^2+Y^2)^2 = (R_sq^2/x) X Y`, outer-lobe prime void (`0 √`, `0 float64`), midpoint straddle `j ≤ N < q`, and `24-M5` 4-Quadrant/8-Octant zero-carry reflections (`162,546` checks).
2. **`R36-POS-W3-02` (`≤ 64×64` Bareiss Divisor-Gram Crests & Exact Factorial-Anchored Cancellation):**
   - Bareiss integer-only elimination strictly on the squarefree-divisor Gram matrix (**dims `[3, 9, 23, 52] ≤ 64`** across `W ∈ {30, 210, 2310, 30030}`, `0 gcd`) recovers exact `#150` `FractionPair` optimal weights `b_d^*` (`A_W = 0.952506231; 0.987644345; 1.004076975; 1.039359442`, crest spans `1.600000; 2.411429; 3.127025; 4.400893`, Bareiss determinant bit-lengths `25, 95, 311, 872`) and verifies **`28/28`** exact integer `{U/d}` cancellation identities over factorial anchors `9!` and `10!` (`N ∈ {1000, 4000, 5040, 14400, 40320, 48925, 100000}`).
3. **`R36-POS-W3-03` (Period-`W` Full Wave-Segment Smooth Abel Cancellation):**
   - Grouping the late outer-prime band `N^{9/8} < q ≤ U/(K+1)` into Period-`W` full wave segments `j = t W + r` satisfies exact `#150` rational Abel summation by parts and `O(1/t^2)` smooth cancellation across **`100%`** of **`34`** verified complete waves (`W ∈ {30, 210, 2310}`, up to `789` full waves for `W=30`, `111` for `W=210`, and `9` for `W=2310` at `N = 100,000`).
4. **`R36-POS-W3-04` (`V1 ⊕ V2` `{2, 3, 5, 7}` Absorbers & Exact `CC-7` Collapse):**
   - Unified `V1 ⊕ V2` `CC-7` roundtrip `R · S^2 · C^3 = A_sq · T^2 = D_5 · T_6^6` holds on **`100%`** of **`336,686`** shell addresses (`N = 1,000..100,000`), and `{2, 3, 5, 7}` absorbers collapse **`95.7706%`** of `k ≥ 2` pulses (`148,093 / 154,633`, `95.1271%` of non-squarefree addresses `74,612 / 78,434`) at `N = 100,000`, matching the theoretical `311/420` small-prime density share.
5. **`R36-POS-W3-05` (`y = N^{2/3}` `k=3` Species Annihilation & `> 10^{100}` Zero-Allocation Pullback):**
   - Exact `k = 3` cube-root cutoff `b = ⌊U^{1/3}⌋` enforces **`F_N = Q_N = R_N = 0` identically** across all tested shells (`18, 1000, 4000, 14400, 48925, 100000`), eliminating `N = 18`'s nominal `[343]` cube leak.
   - Zero-allocation `#150` `FractionPair` set-theoretic pullback passes `60` physical checks (`30..2310`) and verifies exact disjoint LPF conservation `r_210 - ∑_{d=11..53} H_d == r_{P_{16}#}` plus `2^{|P|}-1` discrepancy bounds (`0.50000000` at `10^{50}` [101-digit `N^2`], `0.00093282` at `50!` [129-digit `N^2`], `0.00000000` at `P_{25}#` [73-digit `N^2`]) and `50!` exact `k = 15` (`0`) vs. `k = 16` (`≠ 0`) `A_W` wakeup.

### 3.2 Honest Guardrails (`3` `R36-GUARD-W3-*` Barriers)
- **`R36-GUARD-W3-01` (`Triggered` — Discrete Wave Prime-Fluctuation Residual & `W = 30,030` Zero Full Waves):**
  - Complete-wave Abel cancellation controls smooth drift `M_smooth(t)` only (`-0.0950` for `W=30`, `-0.0246` for `W=210`, `+0.0083` for `W=2310`); discrete prime-fluctuation residuals `M_phys(t) - M_smooth(t)` remain nonzero (`0.0108` at `W=30`, `0.0158` at `W=210`, `0.0057` at `W=2310`, `0.0208` at `W=30,030` for `N = 100,000`), and **`W = 30,030` yields `0` complete Period-`W` waves** on `N^{9/8} < q ≤ U/(K+1)` (`j_upper = 23,714 < 30,030`) through `N = 100,000`.
- **`R36-GUARD-W3-02` (`Triggered` — Non-Monotone Normalized Shell Defect Width Across Promotions):**
  - `RationalPincer`-enclosed normalized single-shell defect width `D(N; A) = max(0, 2N - M_N ln U) / A` is **non-monotone** across Perfect Frames `[p_k^2, p_{k+1}^2)` (`0.195329` on `[11,13)` → `0.894892` on `[23,29)` → `0.718085` on `[89,97)` → `1.073468` on `[113,127)` → `0.775235` on `[1327,1361)`) and across factorial anchor promotions (`k = 4..8`).
- **`R36-GUARD-W3-03` (`Triggered` — `y = N^{2/3}` Raised Bilinear `P-2` Debit `1.361520` Exceeds Old Species Margin):**
  - While `y = ⌊U^{1/3}⌋` annihilates `F_N = Q_N = R_N = 0`, raising the bilinear threshold increases `S_b` (`5,913` at `N = 100,000`: `2,159` medium + `3,754` late) to **`S_b · ln(U)/N = 1.361520`** (`0.864391` late-only) vs. old `(2 F_N + Q_N) · ln(U)/N ≤ 0.554463` (`0.605484` at `N=4,000`), requiring a sharp upper bound on `S_b` below `2 A_W N` to close the net budget.

---

## 4. Tier-A `v3.1.0` Lean 4.36 Promotion Candidates & Queued `Run 37` Roadmap

### 4.1 Top Tier-A `v3.1.0` Lean 4.36 Promotion Candidates (`< 450`L, `LAW-1`–`LAW-5`)
1. **`V3.1-RH-01` (Lemniscate `inv3D` + `24-M5` 4-Quadrant/8-Octant `FPSK` & `E_+ ⊕ E_-` / Mod-12 `V_4` Schur Bridge — from `R36-W1`):** Algebraically unifies `15-M5` (`inv3D`), `24-M5` (`FourQuadrantSignedGrid` `!0`), and `25-M1a` (`TypedFPSK`, zero Schur leakage), plus explicit `R36-GUARD-W1-01` separation of pole-killed Basis A vs. intrinsic `B_7` `E_+` near-null decay.
2. **`V3.1-RH-02` (`Option B` Pure-Rational 4D K-orial Shifted Geode & `RationalPincer` Root Enclosure — from `R36-W1`):** Formalizes pure-`ℚ`/`ℝ` K-orial shifted series step bounds and `RationalPincer` intermediate-sign certificates (`1 - s α^2 ≠ 0` guard for `25-M4b` `PrimeEX` collapse and `#085` equations) without radicals or `ℂ`.
3. **`V3.1-GB-01` (Lemniscate Outer-Lobe Void Goldbach Separation & `#013/#066` `GPF > √E` Quotient-Shear — from `R36-W2`):** Pure-discrete `LAW-4` equivalence `PA-PA` Goldbach witness ↔ empty outer-lobe void on both `inv3D` arms, paired with `#066` `S_unbal` isolation and `0` square rails above `√E`.
4. **`V3.1-GB-02` (`varFlogWitness` Absorber Transfer, `{2,3,5,7}` Depth-5 Lock & `k=2..6` Reciprocity — from `R36-W2`):** Pure-discrete `LAW-4` formalization of `p^k ∣ W ⇒ (p^k ∣ E ↔ p^k ∣ δ)`, exact `{2,3,5}` `7^6 = 117,649` escape witness (`R36-GUARD-W2-01`) vs. `{2,3,5,7}` `11^6 = 1,771,561` lock, and `#150` `Pven` Catalan sandwich bounds.
5. **`V3.1-LEG-01` (Bareiss Squarefree-Divisor Gram Variational Crests & Factorial `{U/d}` Cancellation — from `R36-W3`):** Pure-discrete `LAW-4` integer-only Bareiss elimination on `2^{ω(W)}` divisor Gram matrices recovering exact `#150` `FractionPair` weights `b_d^*` (`A_W` variational crest norm) and divisible-anchor cancellation.
6. **`V3.1-LEG-02` (Period-`W` Wave-Segment Abel Identity, `{2,3,5,7}` `CC-7` Collapse & `y = ⌊U^{1/3}⌋` `F=Q=R=0` Annihilation — from `R36-W3`):** Formalizes full-wave Abel summation on `j = tW + r`, `y = ⌊U^{1/3}⌋` cubic-species zeroing (`R36-POS-W3-05`), and the open `S_b` bilinear debit guardrail (`R36-GUARD-W3-03`).

### 4.2 Queued `Run 37` & `v3.1.0` Scope
- **Finite `R-3` (`3 ≤ D < 8192`) Siegel Split-Prime Supply Audit & `h_inert_pileup` Audit:** Close the finite conductor gap below `24-M6`'s unconditional `D ≥ 8192` split-prime supply theorem and audit `h_inert_pileup` directly on `#123` (`ERH` Siegel lane).
- **Astra Phase 2 Legendre Promotion:** Promote verified `research/LegendreLMT/` Phase 2 theorems (`16/3` break, `1.08 → ≤ 1.05`, outer-prime cancellation) once Astra seals Phase 2 cleanly.
- **Master Capstone `v2 + v3` Modular Split:** Refactor `ExactFlickerFrameworkMasterCapstone.lean` (`861`L) cleanly into `v2` (`Pillars 1–12`) + `v3` (`Pillars 13–17+`) before adding `v3.1.0` pillars so every Lean module stays comfortably below `< 900`L (`LAW-5`).
