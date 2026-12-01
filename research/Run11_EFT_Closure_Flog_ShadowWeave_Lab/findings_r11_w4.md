# Findings — Run 11 Worker 4 (`R11-W4`): Pure-Math Braid Phase-Transport Engine (`#013` Wave-Shear + `B_3`/`B_4` Squier + Universal `LKB`)

**Script:** `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w4_pn1_braid_b3_b4_lkb_engine.py`  
**Receipt:** `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/receipt_r11_w4.json`  
**Compact Canonical `"results"` SHA-256 (`2×` Identical):** `93774aaf46fdb97d41279ca1223c3e13aea275926fdac8efbfa11c9d74a84f27`  
**Runtime:** `17.98 s` (Run 1) / `18.15 s` (Run 2), strictly `< 180 s` (`OPENBLAS_NUM_THREADS=1`)  
**Total Native Operator Receipts (`all_checks_ok: true`):** `65,108` (`division_difference_pulses`: `39,236`, `wave_shear_witness_checks`: `22,588`, `burau_relation_checks`: `37`, `squier_unitarity_checks`: `31`, `mod5_vs_integral_b4_checks`: `13`, `lkb_relation_checks`: `43`, `bigelow_b5_kernel_checks`: `4`, `transport_interface_calls`: `3,156`).

---

## 1. Layer 1 (`#013` Wave-Shear) + Layer 2a (`B_3`/`B_4`/`B_5` Burau, Squier `H_2`/`H_3`, Mod-5 vs. Integral `B_4`)

1. **Exact Reduced Burau Algebra over $\mathbb{Z}[t, t^{-1}]$ (`37` checks):**
   - Verified generator inverses (`M_j M_j^{-1} = M_j^{-1} M_j = I_d`), trace invariants (`\mathrm{tr}(M_j) = (d - 1) - t`), Yang–Baxter relations (`\sigma_i \sigma_{i+1} \sigma_i = \sigma_{i+1} \sigma_i \sigma_{i+1}`), and far commutation (`\sigma_i \sigma_j = \sigma_j \sigma_i` for `|i - j| \ge 2`) across `B_3` (`dim=2`), `B_4` (`dim=3`), and `B_5` (`dim=4`).
2. **Squier Hermitian Unitarity (`31` checks, `R11-POS-BR1`):**
   - **Symbolic $\mathbb{Z}[s, s^{-1}]$ (`t = s^2`, `\bar{s} = s^{-1}`):** All generators and inverses for `B_3` (`H_2`), `B_4` (`H_3`), and `B_5` (`H_4`) satisfy `M_j(s^2) H_d(s) M_j(s^2)^\dagger = H_d(s)` identically.
   - **Exact `GaussRat` Squier Cone Witnesses (`u^4 + v^4 > 6 u^2 v^2`):**
     - `(4, 1)` (`p = 17`): `\det H_2 = 611/289 > 0`, `\det H_3 = 9660/4913 > 0`, `b4_word_eig_unit_err = 2.22e-16`.
     - `(5, 2)` (`p = 29`): `\det H_2 = 923/841 > 0`, `\det H_3 = 3444/24389 > 0`, `b4_word_eig_unit_err = 4.44e-16`.
     - `(6, 1)` (`p = 37`): `\det H_2 = 3531/1369 > 0`, `\det H_3 = 151340/50653 > 0`, `b4_word_eig_unit_err = 4.44e-16`.
     - `(7, 2)` (`p = 53`): `\det H_2 = 5291/2809 > 0`, `\det H_3 = 223380/148877 > 0`, `b4_word_eig_unit_err = 2.22e-16`.
     - **Cone Separation `(2, 1)`:** `\det H_2 = 11/25 > 0` while `\det H_3 = -84/125 < 0` (outside the `H_3` positive-definite cone).
   - **Unit-Circle Eigenvalue Sweep (`\theta \in \{0.10, 0.25, 0.50, \pi/6\}`):** `max ||\lambda| - 1| <= 4.44e-16` across both `B_3` and `B_4`.
3. **`arXiv:2310.02403` Modular Collapse vs. `arXiv:2607.05283` Integral `B_4` Faithfulness (`13` checks, `R11-GUARD-BR1`):**
   - **Unspecialized $\mathbb{F}_2[t, t^{-1}]$ Kernel Word (`\kappa_2 = \Delta^{-4} \cdot \sigma_{24}`):** Found live by the Garside reservoir sampler at step `9` (`24` positive crossings, `48` total crossings with `\Delta^{-4}`): `Burau_4(\kappa_2) \bmod 2 = I_3` identically over `\mathbb{F}_2[t, t^{-1}]`, while over `\mathbb{Z}[t, t^{-1}]` `Burau_4(\kappa_2) \ne I_3` (`diag[0]` has `8` Laurent terms) and `LKB_4(\kappa_2) \ne I_6`.
   - **Unspecialized $\mathbb{F}_5[t, t^{-1}]$ `54`-Step Garside Reservoir Benchmark (`arXiv:2310.02403`):** Under a `40`-item per-span reservoir across `54` Garside steps, `min_span` climbs `0 -> 46` without collapsing (`found: false`), confirming `arXiv:2310.02403`'s observation that unspecialized mod-5 `B_4` kernel collapse requires Garside length `54` with large multi-million-state sampling.
   - **Specialized $\mathbb{F}_5^\times$ Mod-5 Collapse vs. Integral `\mathbb{Z}[t, t^{-1}]` Faithfulness:** Non-central `B_4` words collapse to `I_3 \pmod 5` at all `t_0 \in \{1, 2, 3, 4\} \pmod 5` (including the `Sp(4, \mathbb{Z})` switch `t_0 = 4 \equiv -1 \pmod 5`) while staying strictly `\ne I_3` in `\mathbb{Z}[t, t^{-1}]` (`arXiv:2607.05283`) and `\ne I_6` in `LKB_4`:
     - `s1_s2` (`[1, 2]`): orders `(3, 12, 12, 6)` at `t_0 = (1, 2, 3, 4)`, `Sp(4, \mathbb{Z})` power `6`, universal `\mathbb{F}_5^\times` power `12`, `1` nonzero diag-0 term in `\mathbb{Z}[t, t^{-1}]` at power `6`.
     - `s1_s2_s3inv` (`[1, 2, -3]`): orders `(4, 8, 8, 5)`, `Sp(4, \mathbb{Z})` power `5`, universal `\mathbb{F}_5^\times` power `40`, `5` diag-0 terms at power `5`.
     - `s1_s2inv_s3` (`[1, -2, 3]`): orders `(4, 20, 20, 3)`, `Sp(4, \mathbb{Z})` power `3`, universal `\mathbb{F}_5^\times` power `60`, `4` diag-0 terms at power `3`.

---

## 2. Layer 2b: Universal `LKB` (`n = 4, 5, 6`, `\dim = 6, 10, 15`) & Bigelow `B_5` Burau-Kernel Words

1. **Exact Braid Group Relations over `\mathbb{Z}[q^{\pm 1}, t^{\pm 1}]` (`43` checks, `R11-POS-BR2`):**
   - `LKB_4` (`dim=6`): `3` inverses, `2` Yang–Baxter, `1` far commutation verified exact.
   - `LKB_5` (`dim=10`): `4` inverses, `3` Yang–Baxter, `3` far commutation verified exact.
   - `LKB_6` (`dim=15`): `5` inverses, `4` Yang–Baxter, `6` far commutation verified exact.
2. **Bigelow (1999) Nontrivial `B_5` Burau-Kernel Word (`4` checks, `R11-GUARD-BR2`):**
   - Using `w_bigelow = [\psi_1^{-1} \sigma_4 \psi_1,\; \psi_2^{-1} \sigma_4 \sigma_3 \sigma_2 \sigma_1^2 \sigma_2 \sigma_3 \sigma_4 \psi_2]` (`122` crossings):
     - Reduced Burau `burauMat 4` collapses identically to `I_4` in `\mathbb{Z}[t, t^{-1}]` (`burau_b5_exact_eq_I4: true`).
     - `LKB_5(w_bigelow)` is strictly nontrivial across **all `10/10` columns** (`243,182` monomial terms, `L^1` coefficient sum `20,325,266,902,297,372`, `2,837` trace monomial terms, fingerprint `04ae3b0f1b8d748877336fca97a0e1917662c309e73fbbe7cddd28855cfbf0ad`) — `0` kernel loss under `LKB_5`.
   - Conjugate `\sigma_1 w_bigelow \sigma_1^{-1}` (`124` crossings) likewise collapses identically to `I_4` in `Burau_5` while remaining nontrivial on `LKB_5` column `0` (`25,077` monomial terms).

---

## 3. Deterministic Braid-Phase Transport Interface (`W1` Part B) & `Flog`/`Plog` Benchmarks

### Public API Contract (Guarded for Clean Import, `~0.047 s` Import Time)
- `transport_wave_shadow_braid(anchor_width, t_wave, r_slot, active_primes, mode="B4_SQUIER", s_seed=(4, 1), receipts=None, short_circuit_on_hit=False) -> Dict[str, Any]`
- `BraidShadowWeaveTransport(anchor_width, mode="B4_SQUIER", s_seed=(4, 1), receipts=None)` with `.step(t_wave, r_slot, active_primes, short_circuit_on_hit=False)`, `.reset()`, `.state_certificate()`.
- Modes: `"B3_SQUIER"`, `"B4_SQUIER"`, `"LKB4"`, `"LKB5"`, `"LKB6"`.

### `Flog` (`3!..7!`) & `Plog` (`5#..11#`) Wave-0 / Wave-1 Benchmark Summary (`3,156` interface calls)

| Ladder | `W` | `\lfloor\sqrt{2W}\rfloor` (`|P|`) | Sampled Slots/Wave | `B4_SQUIER` `W0`/`W1` Max Terms | `B4_SQUIER` Max Squier Res. | `B4_SQUIER` `W0`/`W1` Cum. `||\lambda|-1|` | `LKB4` `W0`/`W1` Max Terms | `LKB5` `W0`/`W1` Max Terms | `LKB5` `W0`/`W1` Unique Fingerprints |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Flog_3!` | `6` | `3` (`2`) | `5` | `10` / `9` | `0.0` | `4.44e-16` / `2.22e-16` | `64` / `47` | `129` / `136` | `5` / `5` |
| `Flog_4!` | `24` | `6` (`3`) | `23` | `10` / `11` | `0.0` | `2.22e-16` / `7.77e-16` | `77` / `84` | `122` / `162` | `12` / `14` |
| `Flog_5!` | `120` | `15` (`6`) | `60` | `12` / `11` | `0.0` | `6.88e-15` / `8.88e-16` | `79` / `84` | `146` / `164` | `12` / `12` |
| `Flog_6!` | `720` | `37` (`12`) | `60` | `12` / `11` | `0.0` | `7.11e-15` / `1.11e-15` | `79` / `84` | `146` / `162` | `6` / `6` |
| `Flog_7!` | `5,040` | `100` (`25`) | `60` | `12` / `11` | `0.0` | `9.55e-15` / `2.44e-15` | `79` / `98` | `146` / `162` | `6` / `6` |
| `Plog_5#` | `30` | `7` (`4`) | `29` | `12` / `11` | `0.0` | `9.99e-16` / `4.44e-16` | `79` / `98` | `146` / `159` | `14` / `14` |
| `Plog_7#` | `210` | `20` (`8`) | `60` | `12` / `11` | `0.0` | `4.22e-15` / `2.22e-15` | `79` / `84` | `146` / `159` | `15` / `16` |
| `Plog_11#` | `2,310` | `67` (`19`) | `60` | `12` / `11` | `0.0` | `5.33e-15` / `2.22e-15` | `79` / `98` | `146` / `158` | `12` / `12` |

---

## 4. New Guardrails & Positive Breakthroughs (`R11-GUARD-BR*`, `R11-POS-BR*`)

- **`R11-GUARD-BR1`:** Unspecialized `B_4` mod-5 polynomial kernel collapse (`arXiv:2310.02403`) requires Garside length `54` / wide reservoir beyond a `40`-bucket budget (`min_span` climbs `0 -> 46` at step `54`), whereas mod-2 collapses at Garside step `9` (`24` crossings) and `\mathbb{F}_5^\times` specializations collapse at short powers (`3..60`) while remaining faithful in `\mathbb{Z}[t, t^{-1}]` (`arXiv:2607.05283`).
- **`R11-GUARD-BR2`:** Bigelow (1999) `B_5` Burau-kernel word (`122` crossings) collapses identically to `I_4` in reduced Burau over `\mathbb{Z}[t, t^{-1}]`, while `LKB_5` expands to `243,182` monomial terms across all `10` nontrivial columns (high algebraic faithfulness at higher polynomial memory cost).
- **`R11-POS-BR1`:** Squier `H_2` (`B_3`) and `H_3` (`B_4`) Hermitian unitarity holds identically symbolically over `\mathbb{Z}[s, s^{-1}]` and over exact `GaussRat` inside `u^4 + v^4 > 6 u^2 v^2` with `< 1e-13` (`<= 9.55e-15`) unit-circle eigenvalue stability across cumulative Wave-0/Wave-1 transport.
- **`R11-POS-BR2`:** Universal `LKB` for `n = 4, 5, 6` (`dim = 6, 10, 15`) satisfies `100%` of Artin inverse, Yang–Baxter, and far-commutation laws over `\mathbb{Z}[q^{\pm 1}, t^{\pm 1}]` and detects `0` kernel loss on Bigelow's `B_5` Burau-kernel commutator and its `\sigma_1` conjugate.
