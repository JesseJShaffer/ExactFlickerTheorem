# Run 35 Research Log (`v3.0.0` Upgrade Lab — RH `#085` Hardening, Goldbach 17-Version `P(n+1)` Factorial Ruler & Legendre Cardano Cubic Summation)

**Date:** `2026-12-04`  
**Stage:** Stage II (Executed strictly AFTER Stage I `ExactFlickerTheorem v2.9.0` / Run 23 received `auditor_r23_p3` **`UNCONDITIONAL PASS`**)  
**Epistemic Status:** Strictly **Tier `(C)`** `NFF-LAW-2c+` Python exact-arithmetic & bisection-discovery research lab (`0` `.lean` edits, `0` `Tracking/**` edits, `0` edits to prior `research/Run14B*`..`research/Run34*`, `0` `.csv` files, `0` `__pycache__`).  
**Producers & Receipts (`8` files exact in directory):**
- Worker 1 (RH `#085` Hardening & Collective `1_S` Cancellation): [probe_r35_w1_rh_typed_fpsk_schur_1s_cancellation.py](probe_r35_w1_rh_typed_fpsk_schur_1s_cancellation.py) → [receipt_r35_w1_rh_typed_fpsk_schur_1s_cancellation.json](receipt_r35_w1_rh_typed_fpsk_schur_1s_cancellation.json)
- Worker 2 (Goldbach 17-Version `P(n+1)` Factorial Ruler + `5iBER` Dihedral + `E^{1/4}` Quartic Cap): [probe_r35_w2_goldbach_17ver_pn1_dihedral_quartic.py](probe_r35_w2_goldbach_17ver_pn1_dihedral_quartic.py) → [receipt_r35_w2_goldbach_17ver_pn1_dihedral_quartic.json](receipt_r35_w2_goldbach_17ver_pn1_dihedral_quartic.json)
- Worker 3 (Legendre Cardano Cubic Summation + Perfect-Frame Square Horizon + `> 10^{100}` Set Pullback): [probe_r35_w3_legendre_cubic_summation_pullback.py](probe_r35_w3_legendre_cubic_summation_pullback.py) → [receipt_r35_w3_legendre_cubic_summation_pullback.json](receipt_r35_w3_legendre_cubic_summation_pullback.json)
- Reproduction & Custody Manifest: [MANIFEST_R35.md](MANIFEST_R35.md)

---

## 0. Protocol Compliance & Verified Reproducibility

All three producers strictly enforce `USE FLICKER / USE EXACT SPECIES` and `NFF-LAW-2c+`:
- **Zero Forbidden AST Operations:** `0` `**` (`ast.Pow`), `0` `pow(...)` calls, `0` `complex` / `1j` / `mpc`, `0` `math.gcd` / `np.gcd`, `0` Euclidean `while` loops, `0` variable-step slices, `0` flat `lpf[...]`/`spf[...]` tables, `0` Eratosthenes/library prime sieves, `0` PNT/Mertens/zeta-zero tables, and `0` fixed-depth `360360` denominator artifacts (`R34-GUARD-09`).
- **Native EFT Carriers:** Every producer preserves `#013` `(t_wave, r_slot, u_cof, rem)` 4-coordinate carriers, `#016` exact integer-division pulses, `#026` Exact Species 5-registers, Square Cutoff `d ≤ ⌊√X⌋` ONLY, cutoff-free arbitrary-depth `lcm(1..D)` via pure prime-power multiplication, exact `Fraction` / integer arithmetic + outward `mpmath` `atanh` FLog (`(2!/1!)(5!/4!) = 10`), and prospective SHA-256 forecast sealing BEFORE target evaluation or archived receipt inspection.
- **2× Fresh Sequential Byte-Identical Runs** (`env OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B ...`, `< 120 s` each, zero wall-clock timestamps inside JSON):

| Worker | Run 1 (s) | Run 2 (s) | Byte-Identical | `prospective_forecast_sha256` | Canonical `results_sha256` (`ensure_ascii=False`) | Receipt File SHA-256 |
|---|---:|---:|:---:|---|---|---|
| **`R35-W1`** | `19.198` | `19.125` | **YES** | `08ddb0b3efb8ffff8495d413c4e9f0b8d60146a75820e27967779de5c422a03d` | `5576668f54cb90c7eccd71bd6b415a41ae868c28085f46859f8a968699fa503e` | `b8d8060164bcc4441fc76c92578adbff35c2023700773c6976a6fd9861453614` |
| **`R35-W2`** | `32.810` | `31.140` | **YES** | `862d58e120f3a6ce27dbea87ca702cf4f966cad06a8d035123b32c5d90039f8b` | `0451f6ecf22fca0764badaefcb0cb1508004bd1fda483ed84b5f678e3c0a1d4e` | `32729d24316cdfd1108c9bb4ad186d8a3e00bddde42e44aaf868cc9279cb01ad` |
| **`R35-W3`** | `11.872` | `11.755` | **YES** | `8620eb9fb369d98dbfe1dd6fad79f63b524328e272f2eaa677807a1788828a3a` | `15250bba3574b95bc51e1506039d35043f6d2d1b862b64b5bbeac1986f18330a` | `102f0a4248695747069ac2a030c2b9be888e1baf6b5e576d5a819d71dd825439` |

- **Read-Only Sealed Input Custody:** All three producers verified read-only SHA-256 digests of the newly sealed `v2.9.0` Lean leaves (`24-M1..24-M6`) and Run 34's sealed receipt (`fe5b9e6e...`; plus Run 33 `1fee1718...` in `W3`), with `all_checks_ok: true` strictly decoupled from scientific `gates`.

---

## 1. Worker `R35-W1` — RH `#085` Hardening & Collective `1_S` Cancellation

### 1.1 Verified Positive Findings (`7` `R35-POS-W1-*` Gates)
1. **`R35-POS-W1-01` (Lossless Typed `FPSK`, `V4-GUARD-6..9` Cure):**
   - `0` collisions across all `299,959` typed records `(t_wave, r_slot, u_cof, rem, ExactSpecies5Tuple, depth_e, base_p)` over `X ∈ {30, 210, 720, 2310, 10000, 30030, 60060, 65536, 131072}`.
   - `0` collisions on Gaussian norm-5 (`1+2i` vs. `2+i`) and all `12` norm-25 integer coordinate pairs (contrasting `11` scalar-norm collisions), plus exact slot-13 separation at `W = 30` (`43 [P_A, d7=0]`, `133 [P_B, d7=1]`, `343 [C_A, d7=3]`, `49 [SQ_A]`).
2. **`R35-POS-W1-02` (Cutoff-Free Arbitrary-Depth `lcm(1..D)`, `R34-GUARD-09` Cure):**
   - Pure prime-power `lcm(1..D)` reproduces exact prime-power weights `1/16` at `65,536 = 2^{16}` (`lcm(1..16) = 720,720`), `1/17` at `131,072 = 2^{17}` (`lcm(1..17) = 12,252,240`), and `e ∣ lcm(1..1000)` for all `1 ≤ e ≤ 1000` (`1,048` depth rungs verified).
3. **`R35-POS-W1-03` (`24-M6` Branch-Cut-Free Signed `!0` `FLog` & Negative-Arch `Γ`):**
   - `!0`-reflected `atanh` `FLog` matches to `< 1e-45` (`dps = 50`) across `24` signed points; alternating `(-1)^k Γ(x + 1) > 0` verified across all `16` negative arches `(-k - 1, -k)` (`k = 0..15`, `80` interior points, recurrence error `< 1e-44`).
4. **`R35-POS-W1-04` (`Flog`/`kFlexp` Conditioning & `24-M1` Congruence Invariance):**
   - Operator-blind `Korial_kFlexp_abs` cuts `m = 8` Euclidean `κ₂(D_+)` on Basis A to **`1.022–1.062`** (**`276.77×` to `1,045.49×` reduction** from uniform) and `κ₂(W_full)` by **`152.77×–573.43×`**; on Basis B `κ₂(D_+)` drops **`5.12×–8.73×`** to `4.26–16.60`.
   - Exact full-rank (`m = 8`) generalized Rayleigh congruence invariance verified across all `60` `(X, basis, ruler)` checks with **`max drift = 0.000e+00`** (`24-M1` / `R34-GUARD-08`).
5. **`R35-POS-W1-05` (`5iBER` Commuting-Group Schur Block-Diagonalization):**
   - Exact **`0`** off-diagonal block leakage across all `7,472` checks: bilateral `ρ_0` reflection splits 15D spline spaces cleanly into `E_+` (dim 8) and `E_-` (dim 7) with BOTH blocks strictly PD across `X ∈ {30, 720, 10000, 60060, 131072}`; `#085` `V_4 = ⟨σ_conj, τ_circleInv⟩` locks critical-line fixed points and quartet excess `4(2β - 1)^2`; symmetry-adapted Mod-12 `V_4` / `χ₄` `32D` Schur lifts achieve **`0`** leakage across all `6` character pairs vs. raw compressed `χ₄` overlap (`4.54e-1..8.45e+3`) and non-commuting truncated leakage (`4.69e-1..1.96e+3`).
6. **`R35-POS-W1-06` (`#026` LPF Strata Conservation & `15–16` Decades IE Suppression):**
   - Disjoint `#026` strata `S = S_2 (100% P-2) ⊔ S_{23} (0 P-4+) ⊔ S_{low}` conserve identically across all `9` horizons (at `X = 131,072, W = 27,720`: `12,248 = 5,190 + 3,256 + 3,802`).
   - On full-support `m = 8` tail-active sign-changing tests, `|P_g(1_S)| / ∑_d (2^{|P_d|} - 1) TV(f_d)` collapses super-exponentially to **`4.76e-16`** (`A_tail_e7`, `15.32` decades) and **`3.87e-17`** (`A_osc_alt8`, `16.41` decades) at `X = 131,072`, while raw cross-owner signed ratio `|P_g(1_S)| / ∑_d |P_g(U_d)|` drops to `0.1777..0.2679` (centered `0.0493`).
7. **`R35-POS-W1-07` (Prospectively Sealed Adaptive Metric `D_+` Certified on `312/312` Cells):**
   - `D_+(g) = c_FK(X, W) G(0) + W_pole(g) + (1/2) Γ_θ^{SQ}(g)` (sealed prospectively BEFORE evaluating targets; `836` `PS_SQ` Möbius checks) is certified SPD on **`312/312`** cells (vs. `D_orig` `169/312` and `D_owner_centered` `199/312`) and satisfies strict two-sided contraction **`‖D_+^{-1/2} R_+ D_+^{-1/2}‖_2 < 1`** (`-1 < λ_min ≤ λ_max ≤ -0.5948 < +1`) via exact fraction-free Bareiss (`5,092` certifications) on **`312/312`** cells — including the `X = 30, W = 12, m = 6` stress cell where `D_orig` and `D_owner_centered` fail (`-0.003787792` Basis A, `-3.6474e-6` [`[-0.000003648, -0.000003647]` certified enclosure] Basis B), whereas `D_+` clears with `1 + λ_min ≥ 7.3385e-5` (Basis A) and `6.1132e-10` (Basis B).

### 1.2 Honest Guardrails (`3` `R35-GUARD-W1-*` Barriers)
- **`R35-GUARD-W1-01` (`GUARDRAIL_ACTIVE`):** On strictly nonnegative full-support kernels (`B_tail_e7`), raw cross-owner cancellation is identically `1.000000` across all `9` horizons; cancellation requires sign-changing test functions or centered `1_S - E_S` subtraction (which drops `B_tail_e7` to `0.1497` at `X = 720` / `0.1556` at `X = 30,030`).
- **`R35-GUARD-W1-02` (`GUARDRAIL_ACTIVE`):** Adding and subtracting any guaranteed-SPD metric `D_+` makes `λ_min(D_+^{-1/2} R_+ D_+^{-1/2}) > -1` algebraically equivalent to `W_full > 0` — eliminating indefinite-DC denominator pathology across `100%` of finite cells, while an unconditional all-support proof of `R_+ > -D_+` still requires a non-circular lower bound on `W_full` / collective `1_S`.
- **`R35-GUARD-W1-03` (`GUARDRAIL_REFINED`):** While `0 < W_full < 2 D_+` holds on `312/312` cells, the minimum Basis B `m = 8` margin `1 + λ_min` shrinks to **`1.2134e-15`** at `X = 131,072, W = 30`, confirming finite-dimensional decay of Basis B near-null modes as support expands.

---

## 2. Worker `R35-W2` — Goldbach Full 17-Version `P(n+1)` Factorial Ruler, `5iBER` Dihedral & `E^{1/4}` Quartic Cap

### 2.1 Verified Positive Findings (`7` `R35-POS-W2-*` Gates)
1. **`R35-POS-W2-01` (Full 17-Version `P(n+1)` Exact Identities):** Verified exact `P_{qW}(x) = P_W(x) R_{W,q}(x) - P_W(x^q)`, struck-copy bijection `b_q(a) = (a + j_q(a) W) / q`, `#033` Catalan recurrence `C_{qW}` (`C_2 = 1 → C_6 = 2 → C_30 = C_210 = C_2310 = 0`), `V7` signed `{-1, 1, 3}` cycle, `228` opposing transported Flicker-root checks `t_-(r) + t_+(r) ≡ -2 M_0 W^{-1} (mod q)`, `V14` Burau coalescence tower `2 → 6 → 30 → 210 → 2310` (`59` merges, exact `+2 d_a d_b` gains `8, 32, 208, 1696`, Yang–Baxter verified), and `1,190` `V17` Fibonacci lock checks (`0` mutual-exclusion collisions across `q ∈ [3..31], k ∈ [2..120]`).
2. **`R35-POS-W2-02` (Zero-Allocation Direct `[y^X]` Extraction at `11! = 39,916,800`):** Exact residue-class `[y^X]` extraction from bivariate `W_{A, q}(x, y)` across `A ∈ {5!, 6!, 7!, 10!}` (`11 · 10! = 11! = 39,916,800` via `48`-residue closed form, `min/max [y^X] = 754,035 / 754,038`, cycle sum `8,294,400 = Γ_10 · φ(2310)`) yields **`0` wave-phase error** vs. exact `Q`-rough counts (eliminating static `V2/V4` floor losses up to `13,718` [`13,712..13,718`] at `10!`).
3. **`R35-POS-W2-03` & `R35-POS-W2-04` (`E^{1/4}` Quartic `Ω ≤ 3`, Zero Leakage & Pointwise `P-2 ⊔ P-3` Cap):**
   - Digit-for-digit reproduction of Run 32's `48`-target 6-rail ladder (`10^4..2×10^6`: `ΣW = 166,040`, `ΣL_1 = 134,718`, `ΣH/ΣN_y = 59.82872%`, max `H/N_y = 0.6222388` at `E = 2,000,000`; `100%` `Ω(u) ≤ 3`, `0` conservation leakage).
   - Adversarial `G5` (`E_k = 60,100 + 5,700 k`, `12` targets up to `1,770,100`): `100%` `Ω(u) ≤ 3`, `0` leakage, `|S| + |T| < |V_b|` on `12/12`, max `H/N_y = 0.6445587`.
   - Adversarial `G1.4` (`E_t = 7292 + 37,777,740 t`): `t = 0` (`H/N_y = 0.5801527`), `t = 1` (`400,950` slots: exact `48,773` child winners, quartic `H/N_y = 0.6441214`, `0` leakage), `t = 2` (`66,825` slots: `H/N_y = 0.6593565`, `0` leakage).
4. **`R35-POS-W2-05` (Cardano Pure-Real Middle-Prime Extraction on `13,774` Triprimes):** `13,774/13,774` (`100%`) upper-rail triprimes satisfy `27 u = S³ - 3 S Δ₂ + Δ₃` and `27 Δ₃² < 4 (3 Δ₂)³`, `500/500` satisfy Ferrari `S_4/V_4 ≅ S_3`, and `13,774/13,774` recover exact `p_2 = round((S + X_1) / 3)` (`12,764` bare `17-M3` Fuss–Catalan + `1,010` `23-M3` reciprocal cubic chart, `max |err| = 3.049e-09`, `7,974` exact `(S, Δ₂)` fibers).
5. **`R35-POS-W2-06` (`24-M5` 4-Quadrant Toroidal & 8-Octant `V_4`):** `720` toroidal seam checks across `A ∈ {120, 720, 5040}` (`0` carry distortion on `!0` diagonal flip, exact `#135` `1`-coboundary), `960` 8-Octant `V_4` parity checks, `100` 3-factor Gauss/Eisenstein/Hamilton closure checks, and `1,080` `#013` carry `2`-cocycle checks (`0` errors).
6. **`R35-POS-W2-07` (`5iBER` Dihedral Zero-Persistence & `A.7` Turnover):** Across `500` consecutive `E ↦ E + 2` steps (`5` windows `10k..2M`), `0` zero-persistence violations, `0` `ΔW = (Rel - Blk) + (Ent_W - Ext_W)` violations, `100%` `ρ_{E+2} ∘ ρ_E = +2`, and max pointwise `H/N_y = 0.6262191` at `E = 1,999,814` (`0.0596` below Run 32's `0.6858365` dyadic limit).

### 2.2 Honest Guardrails (`4` `R35-GUARD-W2-*` Barriers)
- **`R35-GUARD-W2-01` (`OPEN_BARRIER`):** Exact `[y^X]` eliminates wave-phase error for any fixed prime prefix `Q`, while cross-owner composites with `q > max(Q)` remain the open Band-2 frontier.
- **`R35-GUARD-W2-02` (`OPEN_BARRIER`):** Pointwise `H/N_y` climbs steadily with scale (`0.527 → 0.6262` at `2M` → `0.6441` at `G1.4 t = 1` → `0.6594` at `G1.4 t = 2`) toward Run 32's `0.6858365440` dyadic average; proving a uniform pointwise ceiling `< 1` for all even `E` remains open (`G-1`).
- **`R35-GUARD-W2-03` (`VERIFIED_BARRIER`):** `G5` (`60,100 + 5,700 k`) has empty `q_E = 3` guarded upper shield on `12/12` targets and `G1.4 t = 40` (`E_{40} = 1,511,116,892`) admits exact upper-square hit `6763 + 38873^2 = E_{40}`, confirming single-shield shortcuts fail.
- **`R35-GUARD-W2-04` (`VERIFIED_BARRIER`):** Twin-adjacent triprimes push Cardano `K` arbitrarily close to `1` (`max K = 0.9999662936` at `[41, 43, 937]`), requiring `23-M3`'s reciprocal cubic chart for uniform convergence.

---

## 3. Worker `R35-W3` — Legendre Cardano Cubic Summation, Perfect Frames & `> 10^{100}` Pullback

### 3.1 Verified Positive Findings (`6` `R35-POS-W3-*` Gates)
1. **`R35-POS-W3-01` (`100%` Cardano Discriminant & Ferrari Resolvent Match):** Across `10` shells (`N = 1,000..250,000`), `94,844/94,844` middle triples obey `27 a = S³ - 3 S Δ₂ + Δ₃` and `27 Δ₃² < 4 (3 Δ₂)³` (max ratio `0.9997928368`), and `3,453/3,453` physical hits match Ferrari resolvent = Run 33's `3` middle pair-sums (`0` errors; exact Run 33 `Q, B_3, M, R, B_grouped` match).
2. **`R35-POS-W3-02` (Outer-`S` Cross-`h` Cardano Grouping Clears `< 0.10` on `40/40` Cells):** Grouping by outer cubic sum `S = p_1 + p_2 + p_3` (`551` bands compressing `47,905` triples at `N = 250,000`) with signed cross-`h` summation keeps `(M + B_cardano_S) · ln(N+1) / N < 0.10` on **`40/40`** `(N, θ)` cells (`θ ∈ {1/4, 3/10, 1/3, 3/8}`), beating Run 33's `B_grouped_h` by **`2.92×`** at `N = 250,000, θ = 3/8` (`0.010978` vs. `0.032026`), with monotonically strengthening within-band cancellation (`0.9278 → 0.8237 → 0.5544 → 0.4563`).
3. **`R35-POS-W3-03` (Pointwise `1_prime = Φ_W + A_W - 1_S` & Exact `W ∣ N` `A_W` Lock):** Verified on `60,462` physical addresses across `W ∈ {6, 30, 210, 720, 2310}`; `∑_{I_N} A_W == 0` on `25/25` physical `W ∣ N` pairs, plus exact `0` at `N = 50!` for `k = 1..15` (through `P_{15}# = 614,889,782,588,491,410`, exact wakeup at `p = 53 ∤ 50!`) and at `N = P_{25}#` for all `k = 1..16`.
4. **`R35-POS-W3-04` (`#026` LPF Strata Pure-Semiprime & Zero-Quadruple Lock):** Across `8` shells (`N = 30..5,040`), `S_2` (`d³ > (N+1)²`) is `100%` pure `P-2` (`0` violations) and `S_{23}` (`d² > N+1, d³ ≤ (N+1)²`) has `0` quadruples (`24-M2`).
5. **`R35-POS-W3-05` (Perfect-Frame Frozen Alphabet & Up to `29.35×` Owner Telescoping):** Across `8` Perfect Frames `[p_k², p_{k+1}²)` (`116` shells, gaps `2..34`), the active owner alphabet is `100%` frozen, exact `24-M2` square-boundary telescoping yields up to **`29.35×`** signed owner cancellation (`[1327², 1361²)`, `gap = 34`), `A_W` cancels `99.1%–99.3%`, and single-shell prime spikes compress to `9.6%` around the frame mean.
6. **`R35-POS-W3-06` (Zero-Allocation Set-Theoretic Pullback to `129`-Digit Addresses):** `0` discrepancy vs. direct physical enumeration across all `15` `(N, W)` cells (`75` degree-2 Newton moment + `60` exact-depth checks); exact zero-allocation pullback at **`N = 10^{50}`** (`101`-digit `N²`), **`N = 50!`** (`129`-digit `N²`), and **`N = P_{25}#`** (`73`-digit `N²`) satisfies `100%` of `2^{|P|} - 1` discrepancy bounds (`0 / 65,535` on `P_{25}#`, `61.132 / 65,535` at `d = 59` on `50!`, `19.952 / 65,535` at `d = 59` on `10^{50}`) and digit-for-digit disjoint LPF conservation `r_{210} - ∑_{d=11..53} H_d == r_{P_{16}#}`.

### 3.2 Honest Guardrails (`4` `R35-GUARD-W3-*` Barriers)
- **`R35-GUARD-W3-01` (`Triggered`):** Grouping by Cardano `S`-bands *inside* `|c_h|` (`B_h_then_S = ∑_h |c_h| ∑_S |Δ_{S,h}|`) satisfies `B_h_then_S ≥ B_grouped_h` on `100%` of cells (`9.61×` larger at `N = 250,000, θ = 3/8`: `0.307800` vs. `0.032026`); capturing `B_cardano_S`'s `2.92×` gain unconditionally requires a cross-`h` signed cancellation theorem past `#328`'s `θ = 1/4` cliff.
- **`R35-GUARD-W3-02` (`Triggered`):** `W ∤ N` controls break `|∑_{I_N} A_W| ≤ 1` (`6/65` physical pairs up to `137/77 ≈ 1.7792`, `25.263` at `N = 10^{50}, W = P_{16}#`, `2.321` at `N = 50!, k = 16`), proving `W ∣ N` is strictly necessary.
- **`R35-GUARD-W3-03` (`Triggered`):** Across `8/8` Perfect Frames, true primes sit systematically below frozen Euler expectations (`P / rough ∈ [0.8893, 0.9416]`, settling near `e^γ / 2 ≈ 0.8905`), while `S_{30}` exceeds `2N(Φ_{30} - Φ_{P_k#})` by `1.0425×–1.1096×`; single-owner telescoping does not remove this systematic multi-owner excess.
- **`R35-GUARD-W3-04` (`Triggered`):** Exact inclusion–exclusion pullback subset complexity scales as `2^{|P|}` (`65,536` terms at `|P| = 16`), blocking owner-by-owner pullback summation up to `d ≤ 10^{50}`.

---

## 4. Top Tier-A Lean 4.36 Promotion Candidates for `ExactFlickerTheorem v3.0.0`

1. **`V3-RH-01` (Typed `FPSK` Lossless Carrier & Commuting Mod-12 `V_4` / `ρ_0` Schur Block-Diagonalization — from `R35-W1`):** Pure algebraic zero-collision theorem for `(t_wave, r_slot, u_cof, rem, ExactSpecies5Tuple, depth_e, base_p)` + exact `0`-leakage `E_+ ⊕ E_-` and `4`-channel Mod-12 `V_4` Schur projections extending `24-M1.commuting_involution_schur_block_diagonalization` & `24-M4`.
2. **`V3-RH-02` (Two-Sided Whitened Contraction `0 < W_full < 2 D_+ ⟺ ‖D_+^{-1/2} R_+ D_+^{-1/2}‖_2 < 1` + `#026` Stratum Decomposition of `P_g(1_S)` — from `R35-W1`):** Clean pure-`ℝ` matrix/quadratic-form theorem pairing `D_+(g) = c G(0) + W_pole + ½ Γ_θ^{SQ}` with `24-M1.whitened_dc_ac_psd_of_rayleigh_ge_neg_one` and explicitly isolating the open non-circular `W_full > 0` premise (`R35-GUARD-W1-02`).
3. **`V3-GB-01` (Full 17-Version `P(n+1)` Residue-Class `[y^X]` Extraction & Bivariate `W_{A,q}(x, y)` Conservation — from `R35-W2`):** Pure-discrete `LAW-4` Lean formalization of `P_{qW}(x) = P_W(x) R_{W,q}(x) - P_W(x^q)`, struck-copy bijection `b_q(a)`, opposing Flicker-root sum law `t_-(r) + t_+(r) ≡ -2 M_0 W^{-1} (mod q)`, `V14` Burau `+2 d_a d_b` tower, and `V17` Fibonacci mutual exclusion `z(q) ∣ k` vs. `z(q) ∣ k - 1`.
4. **`V3-GB-02` (Cardano Cubic-Band + `24-M5` Toroidal/Octant Quartic `T(E)` & `5iBER` Dihedral `E ↦ E + 2` Turnover Weld — from `R35-W2`):** Pure-discrete `LAW-4` unification of `23-M2` (`Ω ≤ 3`, `W - L_1 = S + R + 2 T`), `24-M4` (`27 a = S³ - 3 S Δ₂ + Δ₃`, Ferrari resolvent), `24-M5` (zero-carry `!0` toroidal seam & 8-octant `V_4`), and `23-M4` (`ΔW = (Rel - Blk) + (Ent_W - Ext_W)`).
5. **`V3-LEG-01` (Divisible-Anchor `W ∣ N ⇒ ∑_{I_N} A_W = 0` & Perfect-Frame Square-Boundary Telescoping — from `R35-W3`):** Pure-discrete `LAW-4` proof of exact zero open-shell `A_W` discrepancy whenever `W ∣ N` (paired with `R35-GUARD-W3-02` necessity witness `N = 720, W = 2310`) and exact multi-shell owner telescoping over frozen Perfect Frames `[p_k², p_{k+1}²)` (`24-M2`), plus exact finite-alphabet set-theoretic pullback conservation `r_{W_1} - ∑_{d ∈ (B_1, B_2]} H_d = r_{W_2}` (`R35-POS-W3-06`).
