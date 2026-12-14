# Run 9 (Part II-B) — EFT Cryptographic Fallout & OWF / Trapdoor Screening Report

**Lab Workspace:** `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run9_OWF_Trapdoor_Crypto_Audit_Lab/`  
**Lab Mode:** `exploratory` (Non-Blocking on `v1.17.0` Release Gate; `0` `.lean` edits, `0` `Tracking/**` edits, `0` `lake`/`lean` calls, `0` `.csv` files)  
**Consolidated Sources:** `receipt_c1.json` (`worker_c1`), `receipt_c2.json` (`worker_c2`), `receipt_c3.json` (`worker_c3`)

---

## Executive Summary & Runtime / Hygiene Verification

This report consolidates the three adversarial pure-Python cryptographic screening audits (`C1`, `C2`, `C3`) executed under Part II-B (`M_P2B`) of Run 9. Every numeric metric, slope, Hermite factor, and classification below is taken verbatim from `receipt_c1.json`, `receipt_c2.json`, and `receipt_c3.json`.

### Runtime & Audit Hygiene Summary

| Worker | Target Script | Receipt | Elapsed (s) | Budget (`< 60s`) | `all_checks_ok` | `NFF-LAW-2c` Self-Audit | Guardrail |
|---|---|---|---|---|---|---|---|
| `C1` | `probe_c1_semiprime_fallout_audit.py` | `receipt_c1.json` | `4.8523` | PASS | `true` | `audit_passed: true`, `total_forbidden_hits: 0` | `OWF-GUARD-1` |
| `C2` | `probe_c2_kernel_owf_avalanche_audit.py` | `receipt_c2.json` | `40.8761` | PASS | `true` | `audit_passed: true`, `total_forbidden_hits: 0` | `OWF-GUARD-2` |
| `C3` | `probe_c3_cyclotomic_hnf_burau_trapdoor_audit.py` | `receipt_c3.json` | `10.5148` | PASS | `true` | `audit_passed: true`, `total_forbidden_hits: 0` | `OWF-GUARD-3` |
| **Total** | **3 probes** | **3 receipts** | **`56.2432`** | **PASS (`<= 20 min`)** | **`true`** | **`0` AST/regex hits, `0` `.csv` files** | **`OWF-GUARD-1..3`** |

- **Hygiene Verification:** All three probes used pure Python with EFT-native operators (`#013` `WaveShearQuotientWitness`, `#020` `b_pulse`, `#025` $P_k$, `#043` `ExactFlicker`, `A.4` Clipped RASTER, `F37` phase shifts, Mod-12 4-rail / `CayleyCone`, `#085` reciprocity, `#107` `SemiprimeWitness`) and built-in Gaussian elimination / exact rational LLL reduction. Zero `.lean` files, zero `Tracking/**` files, and zero `lakefile.toml` files were touched; zero `lake`/`lean` processes were invoked; zero `.csv` files were emitted. (Note: `Tracking/Build_Audits/audit_nff_research_lab.py` was being authored concurrently in Track `H3`, so each script ran an embedded `NFF-LAW-2c` AST/regex/CSV self-audit pending final `M_H4_Final` verification with `--mode exploratory`.)
- **Strict Scope & Classification Boundaries:**
  1. **No Conflation of Symmetric OWF and Asymmetric Trapdoors:** Symmetric small-block diffusion candidates (`SYMMETRIC_OWF_CANDIDATE`) audited in `C2` are strictly separated from asymmetric trapdoor/KEM primitives (`ASYMMETRIC_TRAPDOOR_CANDIDATE`) audited in `C3`.
  2. **Zero Production Security Claims:** All benchmarks operate on bounded exploratory parameter regimes: **24–64-bit** semiprimes in `C1`, **16-bit (`65,536`-state)** blocks in `C2`, and toy moduli **$q \in \{127, 257\}$** / dimensions **$d \le 48$** under pure-Python LLL ($\delta_{\mathrm{LLL}} = 0.99$) in `C3`.

### High-Level Verdict

- **Semiprime Factorization Fallout (`C1`, `OWF-GUARD-1`):** EFT congruence/geometric operators (`#107`, `SecantParabola`, `CayleyCone`, `Mod-12 4-rail`, `phase_of_shift 210/420`, Factorial/Primorial anchoring, `#085` reciprocity, `#025` $P_k$) achieve at most **$O(1)$-factor reductions** ($\le 6\times$ blind Mod-12; $\le 210\times$ when `420 | (E - F)` is aligned and leaked) or **weak-key-only speedups** (Fermat-close $|p - q| \le O(N^{3/8})$, small factor $p \le 16$-bit, or leaked aligned shift). On `balanced_random` 48–64-bit semiprimes, `eft_secant_cayley_mod12` hits `0/10` solved at 64-bit (empirical `log2(steps)/bit` slope `0.537132` on 24–40-bit), whereas classical Pollard's rho solves `10/10` at slope `0.246002` ($\approx 0.25$).
- **Symmetric OWF / Diffusion (`C2`, `OWF-GUARD-2`):** All `8` single-round EFT primitives (`#013`, `A.4`, `#043`, `F37`, `Mod12_4Rail`, `NewtonShadow_1R`, `XkAbsorber_1R`, `PkLayer_1R`) and under-diffused 4-round `06_EFT_ARX_Shear_4R` are strictly **`BROKEN_LINEAR`** (`9/16`). Seven `8–16`-round nonlinear compositions (`07`–`10`, `12`, `14`, `16`) pass all 16-bit SAC/BIC/Walsh/Differential/$\mathbb{F}_2$/$\mathbb{F}_{65537}$/LLL checks as **`SYMMETRIC_OWF_CANDIDATE`** (`7/16`).
- **Asymmetric Trapdoor Feasibility (`C3`, `OWF-GUARD-3`):** Noiseless cyclotomic HNF (`e = 0`), all tested Flicker-noisy cyclotomic GGH HNF lattices (`Z[i]`, `Z[omega]`, `Z[zeta_12]`, $d \le 24$), low-dimension cyclotomic $q$-ary Ring-LWE HNF lattices ($d \le 24$), and all 3-strand / 4-strand Burau (`F_65521`) and Squier $LDL^\dagger$ (`Q[i]`) conjugacy encodings are strictly **`BROKEN_LINEAR`**. Only higher-dimension Flicker-noisy cyclotomic $q$-ary Ring-LWE HNF lattices crossing the pure-Python LLL recovery threshold ($d \ge 32\text{–}48$ for $q = 127$, $d \ge 48$ for $q = 257$, $\sigma \in \{3, 4\}$) classify as **`ASYMMETRIC_TRAPDOOR_CANDIDATE`** at toy parameters and require `fpylll`/BKZ-20/40/60 testing at $d \ge 512+$ if pursued further.

---

## Section 1 — Post-Release Defensive Fallout Checklist (`C1`)

Worker `C1` (`probe_c1_semiprime_fallout_audit.py`) benchmarked `240` semiprimes across `BIT_LENGTHS = [24, 32, 40, 48, 56, 64]` (`10` instances per cell, `MAX_SECANT_STEPS = 25000`, `MAX_RHO_STEPS = 250000`, PRNG seed `20261130`) across four structural suites:
1. `balanced_random`: balanced controls ($p, q \sim \sqrt{N}$).
2. `fermat_close`: weak Fermat-close keys ($|p - q| \approx 2^{3b/8 - 1}$, blind uncorrelated $F_{\mathrm{aux}}$).
3. `unbalanced_small_factor`: unbalanced keys ($p \le 16$-bit).
4. `smooth_shift_mod420_cayley`: weak Fermat-close keys with $p \equiv q \pmod{12}$ and leaked shift alignment $420 \mid (E - F)$ where $E = p + q$.

### 1.1 Empirical Scaling & Bit-Length Comparison (`24..64`-bit)

All `solved` counts are out of `10` instances per cell; `mean_steps` reports `mean_steps_solved` when `solved > 0` (`—` when `0/10` solved within step cap; `eft_107_tdm_pulse_scan` scans primes $\le 65535$, capping at `6542.0` pulse checks when unsolved).

| Suite | Bits | `fermat_classical` (solved / steps) | `eft_secant_cayley_mod12` (solved / steps) | `eft_phase_of_shift_210` (solved / steps) | `eft_phase_of_shift_420` (solved / steps) | `pollard_rho_brent` (solved / steps) | `eft_107_tdm_pulse_scan` (solved / steps) |
|---|---|---|---|---|---|---|---|
| `balanced_random` | 24 | `10/10` (`121.2`) | `10/10` (`20.8`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`87.8`) | `10/10` (`402.6`) |
| `balanced_random` | 32 | `10/10` (`2687.4`) | `10/10` (`853.9`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`276.4`) | `10/10` (`4323.8`) |
| `balanced_random` | 40 | `5/10` (`6238.4`) | `10/10` (`8038.0`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`1774.5`) | `0/10` (`—`) |
| `balanced_random` | 48 | `0/10` (`—`) | `1/10` (`8408.0`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`6031.6`) | `0/10` (`—`) |
| `balanced_random` | 56 | `0/10` (`—`) | `3/10` (`10976.67`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`26812.4`) | `0/10` (`—`) |
| `balanced_random` | 64 | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`61969.2`) | `0/10` (`—`) |
| `fermat_close` | 24 | `10/10` (`2.1`) | `10/10` (`1.0`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`126.8`) | `10/10` (`539.7`) |
| `fermat_close` | 32 | `10/10` (`5.0`) | `10/10` (`1.9`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`354.8`) | `10/10` (`6332.3`) |
| `fermat_close` | 40 | `10/10` (`18.2`) | `10/10` (`4.9`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`1252.4`) | `0/10` (`—`) |
| `fermat_close` | 48 | `10/10` (`61.4`) | `10/10` (`13.8`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`6042.8`) | `0/10` (`—`) |
| `fermat_close` | 56 | `10/10` (`295.9`) | `10/10` (`71.8`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`22209.2`) | `0/10` (`—`) |
| `fermat_close` | 64 | `10/10` (`1363.1`) | `10/10` (`373.5`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`63692.4`) | `0/10` (`—`) |
| `unbalanced_small_factor` | 24 | `1/10` (`18615.0`) | `10/10` (`9402.6`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`39.6`) | `10/10` (`41.4`) |
| `unbalanced_small_factor` | 32 | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`60.4`) | `10/10` (`125.7`) |
| `unbalanced_small_factor` | 40 | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`188.4`) | `10/10` (`726.5`) |
| `unbalanced_small_factor` | 48 | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`543.6`) | `10/10` (`4778.2`) |
| `unbalanced_small_factor` | 56 | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`409.2`) | `10/10` (`5075.8`) |
| `unbalanced_small_factor` | 64 | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `0/10` (`—`) | `10/10` (`454.0`) | `10/10` (`4850.6`) |
| `smooth_shift_mod420_cayley` | 24 | `10/10` (`2.1`) | `10/10` (`1.0`) | `10/10` (`1.0`) | `10/10` (`1.0`) | `10/10` (`121.9`) | `10/10` (`533.3`) |
| `smooth_shift_mod420_cayley` | 32 | `10/10` (`5.1`) | `10/10` (`1.8`) | `10/10` (`1.0`) | `10/10` (`1.0`) | `10/10` (`484.4`) | `10/10` (`6246.2`) |
| `smooth_shift_mod420_cayley` | 40 | `10/10` (`19.5`) | `10/10` (`6.9`) | `10/10` (`1.0`) | `10/10` (`1.0`) | `10/10` (`2196.4`) | `0/10` (`—`) |
| `smooth_shift_mod420_cayley` | 48 | `10/10` (`77.4`) | `10/10` (`26.3`) | `10/10` (`1.2`) | `10/10` (`1.0`) | `10/10` (`5961.2`) | `0/10` (`—`) |
| `smooth_shift_mod420_cayley` | 56 | `10/10` (`319.6`) | `10/10` (`107.1`) | `10/10` (`3.5`) | `10/10` (`2.0`) | `10/10` (`26870.0`) | `0/10` (`—`) |
| `smooth_shift_mod420_cayley` | 64 | `10/10` (`1389.4`) | `10/10` (`463.6`) | `10/10` (`13.8`) | `10/10` (`7.2`) | `10/10` (`101014.0`) | `0/10` (`—`) |

### 1.2 Empirical $\log_2(\text{steps})/\text{bit}$ Slopes vs. $\sqrt{N}$ ($0.50/\text{bit}$) & Pollard's Rho ($0.25/\text{bit}$)

| Suite | `fermat_classical` | `eft_secant_cayley_mod12` | `eft_phase_of_shift_210` | `eft_phase_of_shift_420` | `pollard_rho_brent` | `eft_107_tdm_pulse_scan` |
|---|---|---|---|---|---|---|
| `balanced_random` | `0.558844` | `0.537132` | `null` (`0/60`) | `null` (`0/60`) | `0.246002` | `0.42811` |
| `fermat_close` | `0.236167` | `0.214066` | `null` (`0/60`) | `null` (`0/60`) | `0.232274` | `0.444063` |
| `unbalanced_small_factor` | `null` | `null` | `null` (`0/60`) | `null` (`0/60`) | `0.097875` | `0.189593` |
| `smooth_shift_mod420_cayley` | `0.238382` | `0.228209` | `0.087922` | `0.061571` | `0.240338` | `0.443745` |

### 1.3 Mod-12 `CayleyCone` & `fullMod12Sig4` Audit (`receipt_c1.json`)

- **Norm Invariant:** Every prime pair $p, q > 3$ satisfies `CayleyCone.norm % 12 == 1` (`480/480` checks).
- **Rail Reduction Bound:** Knowing $N \bmod 12$ restricts the allowed midpoint residue $M \bmod 6$ to at most `2` values (`{1, 5}` for $N \equiv 1$, `{3}` for $N \equiv 5$, `{2, 4}` for $N \equiv 7$, `{0}` for $N \equiv 11$), yielding `max_rail_reduction_factor = 6` ($\le 2.58$ bits).
- **Factorization Dependence of `fullMod12Sig4`:** For every $N \bmod 12$, `2` to `4` unordered `(p % 12, q % 12)` pairs remain indistinguishable (`{[1,1], [5,5], [7,7], [11,11]}` for $N \equiv 1$; `{[1,5], [7,11]}` for $N \equiv 5$; `{[1,7], [5,11]}` for $N \equiv 7$; `{[1,11], [5,7]}` for $N \equiv 11$). Distinguishing `(1,1)` (`sig4=(4,4,4,8)`) from `(5,5)` (`sig4=(4,2,2,4)`) via `fullMod12Sig4(p*q)` requires knowing the factors $p, q$ first (protected by Quadratic Residuosity).

### 1.4 Concrete Post-Release Defensive Checklist (RSA / Semiprime Key-Gen & Protocol Hygiene)

1. **Enforce Prime Gap / Key Balance Outside the Fermat–Secant Window:** Ensure $|p - q| \gg N^{3/8}$ (standard balanced key generation prevents both classical Fermat and `eft_secant_cayley_mod12`, which cut 64-bit `fermat_close` steps from `1363.1` to `373.5`, a `3.65x` constant speedup).
2. **Zero Shift / Sum Metadata Leakage (`210/420 | E - F`):** Never leak $E = p + q$ modulo small primorials (`210`, `420`) or related `phase_of_shift` side channels (e.g., biased padding, CRT/Montgomery timing leaks, or correlated primes with fixed $E \bmod 420$). When $420 \mid (E - F)$ is known on Fermat-close keys at 64-bit, `eft_phase_of_shift_420` drops mean steps from `1389.4` (Fermat) to `7.2` (`193.0x` speedup, slope `0.061571`), whereas blind uncorrelated $F_{\mathrm{aux}}$ yields `0/10` solved across all bit-lengths.
3. **Mod-12 / CayleyCone Constant-Factor Parity Hygiene:** Do not treat $N \bmod 12$ parity constraints or `CayleyCone` (`norm % 12 = 1`) as additional security bits—they already eliminate up to $5/6$ of $M \bmod 6$ candidates (`max_rail_reduction_factor = 6`). Never expose `fullMod12Sig4` / Jacobi-quartic invariants of private factors.
4. **Screen Small / Unbalanced Prime Factors:** Reject small prime factors ($p \le 16$-bit) and enforce balanced factor bit-lengths; `eft_107_tdm_pulse_scan` (`primes <= 65535`) solved `10/10` `unbalanced_small_factor` keys up to 64-bit in `4850.6` mean pulse steps (while `pollard_rho_brent` solved in `454.0` steps).

---

## Section 2 — Symmetric OWF / Diffusion Triage Table (`C2`)

Worker `C2` (`probe_c2_kernel_owf_avalanche_audit.py`) audited `16` symmetric operators on a **16-bit (`65,536`-state) exploratory block domain** (`1,773,148` cryptanalysis evaluation checks). Thresholds required for `SYMMETRIC_OWF_CANDIDATE`:
- `SAC`: `max_abs_dev_from_half <= 0.08`, `zero_or_locked_dep_pairs == 0`
- `BIC`: `max_abs_corr <= 0.15`, `degenerate_pairs == 0`
- `Walsh`: `max_linear_bias <= 0.06`
- `Diff`: `max_diff_prob <= 0.03`
- `Algebraic F_2`: `f2_exact_match_rate == 0.0`, `f2_bit_accuracy <= 0.6`
- `Algebraic F_65537`: `fp_deg1_match_rate == 0.0`, `fp_deg3_match_rate <= 0.05`
- `LLL`: `lll_preimage_recovery_rate == 0.0`

### 2.1 Complete 16-Operator Triage Table (`receipt_c2.json`)

| # | Operator | SAC `max_dev` (`locked`) | BIC `max_corr` (`degen`) | Walsh `max_bias` | Diff `max_prob` | $\mathbb{F}_2$ (`match` / `acc`) | $\mathbb{F}_{65537}$ (`deg1` / `deg3`) | LLL (`lin` / `preimg`) | Failure Reasons | Classification |
|---|---|---|---|---|---|---|---|---|---|---|
| 01 | `01_QuotientShear_013_1R` | `0.5` (`130`) | `1.0` (`1428`) | `0.5` | `0.157552` | `0.0` / `0.621354` | `0.0` / `0.0` | `1.0` / `1.0` | `SAC_DEV_HIGH`, `SAC_LOCKED_BITS(130)`, `BIC_CORR_HIGH`, `BIC_DEGEN_PAIRS(1428)`, `WALSH_BIAS_HIGH`, `DIFF_PROB_HIGH`, `F2_LINEAR_WEAK`, `LLL_PREIMAGE_BROKEN(rate=1.0)` | `BROKEN_LINEAR` |
| 02 | `02_ClippedRASTER_A4_1R` | `0.5` (`92`) | `1.0` (`1014`) | `0.5` | `1.0` | `0.0` / `0.567708` | `0.0` / `0.0` | `0.0` / `0.0` | `SAC_DEV_HIGH`, `SAC_LOCKED_BITS(92)`, `BIC_CORR_HIGH`, `BIC_DEGEN_PAIRS(1014)`, `WALSH_BIAS_HIGH`, `DIFF_PROB_HIGH(1.0)` | `BROKEN_LINEAR` |
| 03 | `03_ExactFlicker_043_1R` | `0.5` (`16`) | `1.0` (`240`) | `0.326172` | `0.027344` | `0.0` / `0.53125` | `0.0` / `0.0` | `0.0` / `0.0` | `SAC_DEV_HIGH`, `SAC_LOCKED_BITS(16)`, `BIC_CORR_HIGH`, `BIC_DEGEN_PAIRS(240)`, `WALSH_BIAS_HIGH(0.326172)` | `BROKEN_LINEAR` |
| 04 | `04_F37_PhaseShift_1R` | `0.5` (`78`) | `1.0` (`658`) | `0.459961` | `1.0` | `0.0` / `0.496875` | `0.0` / `0.0` | `0.0` / `0.0` | `SAC_DEV_HIGH`, `SAC_LOCKED_BITS(78)`, `BIC_CORR_HIGH`, `BIC_DEGEN_PAIRS(658)`, `WALSH_BIAS_HIGH(0.459961)`, `DIFF_PROB_HIGH(1.0)` | `BROKEN_LINEAR` |
| 05 | `05_Mod12_4Rail_1R` | `0.5` (`72`) | `1.0` (`912`) | `0.331299` | `0.191406` | `0.0` / `0.516667` | `0.0` / `0.0` | `0.1` / `0.0` | `SAC_DEV_HIGH`, `SAC_LOCKED_BITS(72)`, `BIC_CORR_HIGH`, `BIC_DEGEN_PAIRS(912)`, `WALSH_BIAS_HIGH(0.331299)`, `DIFF_PROB_HIGH(0.191406)` | `BROKEN_LINEAR` |
| 06 | `06_EFT_ARX_Shear_4R` | `0.076172` (`0`) | `0.142665` (`0`) | `0.105225` | `0.007812` | `0.0` / `0.488021` | `0.0` / `0.0` | `0.0` / `0.0` | `WALSH_BIAS_HIGH(0.105225>0.06)` | `BROKEN_LINEAR` |
| 07 | `07_EFT_ARX_Shear_8R` | `0.046875` (`0`) | `0.115473` (`0`) | `0.033691` | `0.007812` | `0.0` / `0.505208` | `0.0` / `0.0` | `0.0` / `0.0` | None | `SYMMETRIC_OWF_CANDIDATE` |
| 08 | `08_EFT_ARX_Shear_16R` | `0.041992` (`0`) | `0.120273` (`0`) | `0.033691` | `0.007812` | `0.0` / `0.488021` | `0.0` / `0.0` | `0.0` / `0.0` | None | `SYMMETRIC_OWF_CANDIDATE` |
| 09 | `09_EFT_Feistel_Flicker_8R` | `0.050781` (`0`) | `0.135376` (`0`) | `0.033447` | `0.003906` | `0.0` / `0.503646` | `0.0` / `0.0` | `0.0` / `0.0` | None | `SYMMETRIC_OWF_CANDIDATE` |
| 10 | `10_EFT_Feistel_Flicker_16R` | `0.047852` (`0`) | `0.10714` (`0`) | `0.032227` | `0.003906` | `0.0` / `0.508333` | `0.0` / `0.0` | `0.0` / `0.0` | None | `SYMMETRIC_OWF_CANDIDATE` |
| 11 | `11_Toolkit_NewtonShadow_1R` | `0.5` (`138`) | `1.0` (`1387`) | `0.5` | `1.0` | `0.0` / `0.578125` | `0.0` / `0.0` | `0.0` / `0.0` | `SAC_DEV_HIGH`, `SAC_LOCKED_BITS(138)`, `BIC_CORR_HIGH`, `BIC_DEGEN_PAIRS(1387)`, `WALSH_BIAS_HIGH`, `DIFF_PROB_HIGH(1.0)` | `BROKEN_LINEAR` |
| 12 | `12_Toolkit_NewtonShadow_8R` | `0.061523` (`0`) | `0.117179` (`0`) | `0.032715` | `0.003906` | `0.0` / `0.501042` | `0.0` / `0.0` | `0.0` / `0.0` | None | `SYMMETRIC_OWF_CANDIDATE` |
| 13 | `13_Toolkit_XkAbsorber_1R` | `0.036133` (`0`) | `0.111881` (`0`) | `0.035156` | `0.003906` | `0.0` / `0.468229` | `0.0` / `1.0` | `0.0` / `0.0` | `FP_LOW_DEGREE(deg1=0.0,deg3=1.0)` | `BROKEN_LINEAR` |
| 14 | `14_Toolkit_XkAbsorber_8R` | `0.045898` (`0`) | `0.116393` (`0`) | `0.035156` | `0.003906` | `0.0` / `0.508854` | `0.0` / `0.0` | `0.0` / `0.0` | None | `SYMMETRIC_OWF_CANDIDATE` |
| 15 | `15_Toolkit_PkLayer_1R` | `0.5` (`128`) | `1.0` (`1472`) | `0.272461` | `0.18099` | `0.0` / `0.492188` | `0.0` / `0.0` | `0.0` / `0.0` | `SAC_DEV_HIGH`, `SAC_LOCKED_BITS(128)`, `BIC_CORR_HIGH`, `BIC_DEGEN_PAIRS(1472)`, `WALSH_BIAS_HIGH(0.272461)`, `DIFF_PROB_HIGH(0.18099)` | `BROKEN_LINEAR` |
| 16 | `16_Toolkit_PkLayer_8R` | `0.048828` (`0`) | `0.11437` (`0`) | `0.031738` | `0.003906` | `0.0` / `0.491146` | `0.0` / `0.0` | `0.0` / `0.0` | None | `SYMMETRIC_OWF_CANDIDATE` |

### 2.2 Architectural Boundary (Symmetric OWF vs. Asymmetric Trapdoor)

- **Single-round EFT arithmetic is transparent:** Every 1-round canonical EFT operator (`01`–`05`) and 1-round toolkit operator (`11`, `13`, `15`) is `BROKEN_LINEAR`. Specifically, `#013` Quotient-Shear 1R yields `1.0` LLL preimage recovery, `A.4` and `F37` exhibit `1.0` differential probability, and `13_Toolkit_XkAbsorber_1R` ($x^3 \bmod 65537$) passes SAC/BIC/Walsh/Diff yet falls `100%` to degree-3 $\mathbb{F}_{65537}$ Gaussian elimination. Even at 4 rounds, `06_EFT_ARX_Shear_4R` retains Walsh linear bias `0.105225 > 0.06`.
- **Multi-round boundary:** At 8 and 16 rounds (`07`–`10`, `12`, `14`, `16`), interleaved EFT quotient-shear/Mod-12/ARX/Feistel/Newton/$X^k$/$P_k$ mixing passes all 16-bit empirical tests (`SYMMETRIC_OWF_CANDIDATE`). However, symmetric diffusion on a 16-bit block provides **no asymmetric trapdoor or key-encapsulation structure**, does not test larger-scale (64/128/256-bit) Gröbner/SAT/cube attacks, and implies **zero production security claims**.

---

## Section 3 — Asymmetric Trapdoor Feasibility Verdict (`C3`)

Worker `C3` (`probe_c3_cyclotomic_hnf_burau_trapdoor_audit.py`) evaluated three asymmetric trapdoor families against exact rational / $\mathbb{F}_p$ / $\mathbb{Q}[i]$ Gaussian elimination and pure-Python LLL ($\delta_{\mathrm{LLL}} = 0.99$) + Babai Nearest Plane / Kannan CVP embedding.

### 3.1 Part (a.1): Cyclotomic GGH HNF (`Z[i]`, `Z[omega]`, `Z[zeta_12]`, Noiseless & Flicker-Noisy)

All `20` configurations (`d = 4..24`) suffered **`noiseless_linear_recovery = 1.0`** at $e = 0$ (via $m = c \cdot B_{\mathrm{pub}}^{-1}$) and **`kannan_rate >= priv_dec_rate`** under Flicker noise ($\sigma \in \{1, 2, 3\}$).

| Ring | `d` | `det_bits` | `b1_priv` / `b1_lll` | `root_hermite_delta` | `lll_swaps` | Noiseless Recov | $\sigma=1$ (`dec` / `babai` / `kannan`) | $\sigma=2$ (`dec` / `babai` / `kannan`) | $\sigma=3$ (`dec` / `babai` / `kannan`) | Classification |
|---|---|---|---|---|---|---|---|---|---|---|
| `Z[i]` | 4 | 12 | `7.071` / `7.071` | `0.98097` | 5 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `0.75` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[i]` | 6 | 19 | `8.66` / `8.66` | `0.99686` | 33 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `0.75` / `0.75` / `0.75` | `BROKEN_LINEAR` |
| `Z[i]` | 8 | 30 | `12.329` / `12.45` | `0.99968` | 83 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[i]` | 12 | 45 | `11.662` / `11.662` | `0.99268` | 348 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[i]` | 16 | 60 | `12.329` / `12.329` | `0.99699` | 761 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[i]` | 20 | 76 | `13.638` / `13.638` | `1.00013` | 1281 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[i]` | 24 | 95 | `15.556` / `15.588` | `1.00094` | 1901 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[omega]` | 4 | 12 | `7.55` / `7.55` | `0.98576` | 19 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `0.75` / `0.75` / `0.75` | `BROKEN_LINEAR` |
| `Z[omega]` | 6 | 21 | `9.0` / `9.0` | `0.97498` | 41 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `0.75` / `0.75` / `0.75` | `BROKEN_LINEAR` |
| `Z[omega]` | 8 | 28 | `9.95` / `10.296` | `0.99331` | 75 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[omega]` | 12 | 43 | `9.274` / `9.274` | `0.98126` | 272 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[omega]` | 16 | 58 | `11.832` / `11.832` | `0.9985` | 688 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[omega]` | 20 | 76 | `13.077` / `13.077` | `0.99729` | 1421 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[omega]` | 24 | 94 | `13.191` / `13.191` | `0.99464` | 2375 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 4 | 13 | `9.055` / `9.055` | `0.99924` | 15 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 8 | 28 | `9.644` / `9.644` | `0.98947` | 82 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 12 | 42 | `10.05` / `10.05` | `0.99494` | 303 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 16 | 58 | `12.083` / `12.083` | `0.99902` | 660 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 20 | 78 | `12.649` / `12.649` | `0.99347` | 1267 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 24 | 95 | `13.379` / `13.379` | `0.99474` | 2142 | `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `1.0` / `1.0` / `1.0` | `BROKEN_LINEAR` |

### 3.2 Part (a.2): Cyclotomic `q`-ary / Ring-LWE HNF Threshold (`d = 8..48`, `q in {127, 257}`)

Every `(ring, q, d)` cell had `noiseless_fp_linear_recovery = 1.0` (`sigma = 0`) and tested `6` trials per `(d, sigma)` under bounded Flicker noise (`sigma in {2, 3, 4}`).

| Ring | `q` | `d` | `b1_lll` | `det^(1/d)` | `root_hermite_delta` | `lll_swaps` | $\sigma=2$ (`dec` / `atk` / `gap`) | $\sigma=3$ (`dec` / `atk` / `gap`) | $\sigma=4$ (`dec` / `atk` / `gap`) | Classification |
|---|---|---|---|---|---|---|---|---|---|---|
| `Z[i]` | 127 | 8 | `11.0` | `11.269` | `0.99698` | 74 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `BROKEN_LINEAR` |
| `Z[i]` | 127 | 12 | `11.832` | `11.269` | `1.00407` | 218 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `0.8333` / `0.1667` | `BROKEN_LINEAR` |
| `Z[i]` | 127 | 16 | `11.916` | `11.269` | `1.00349` | 462 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `0.5` / `0.5` | `BROKEN_LINEAR` |
| `Z[i]` | 127 | 20 | `14.457` | `11.269` | `1.01253` | 975 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `0.5` / `0.5` | `BROKEN_LINEAR` |
| `Z[i]` | 127 | 24 | `16.125` | `11.269` | `1.01504` | 1500 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `0.5` / `0.5` | `BROKEN_LINEAR` |
| `Z[i]` | 127 | 32 | `17.861` | `11.269` | `1.01449` | 3638 | `1.0` / `1.0` / `0.0` | `1.0` / `0.5` / `0.5` | `1.0` / `0.1667` / `0.8333` | `ASYMMETRIC_TRAPDOOR_CANDIDATE` |
| `Z[i]` | 127 | 40 | `21.863` | `11.269` | `1.01671` | 6023 | `1.0` / `0.8333` / `0.1667` | `1.0` / `0.1667` / `0.8333` | `0.8333` / `0.0` / `0.8333` | `ASYMMETRIC_TRAPDOOR_CANDIDATE` |
| `Z[i]` | 127 | 48 | `25.12` | `11.269` | `1.01684` | 8787 | `1.0` / `0.5` / `0.5` | `1.0` / `0.0` / `1.0` | `0.8333` / `0.0` / `0.8333` | `ASYMMETRIC_TRAPDOOR_CANDIDATE` |
| `Z[zeta_12]` | 257 | 8 | `17.088` | `16.031` | `1.00801` | 83 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 257 | 16 | `19.131` | `16.031` | `1.01111` | 545 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 257 | 24 | `21.932` | `16.031` | `1.01314` | 2001 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 257 | 32 | `24.393` | `16.031` | `1.0132` | 4037 | `1.0` / `1.0` / `0.0` | `1.0` / `1.0` / `0.0` | `1.0` / `0.8333` / `0.1667` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 257 | 40 | `27.767` | `16.031` | `1.01383` | 7064 | `1.0` / `1.0` / `0.0` | `1.0` / `0.8333` / `0.1667` | `1.0` / `0.6667` / `0.3333` | `BROKEN_LINEAR` |
| `Z[zeta_12]` | 257 | 48 | `39.077` | `16.031` | `1.01874` | 9708 | `1.0` / `1.0` / `0.0` | `1.0` / `0.8333` / `0.1667` | `1.0` / `0.0` / `1.0` | `ASYMMETRIC_TRAPDOOR_CANDIDATE` |

- **Crossover Observation:** At `q = 127` (`Z[i]`), pure-Python LLL stalls above `d = 32` (`dec = 1.0`, `atk = 0.1667` at $\sigma=4$, crossing to `0.0` attack at `d = 40, sigma = 4` and `d = 48, sigma = 3`). At `q = 257` (`Z[zeta_12]`), `d <= 40` remains `BROKEN_LINEAR` (`0.6667` attack at `d = 40, sigma = 4`), crossing at `d = 48, sigma = 4` (`dec = 1.0`, `atk = 0.0`, `root_hermite_delta = 1.01874`).

### 3.3 Part (b): Burau & Squier $LDL^\dagger$ Conjugacy (`F_65521` & `Q[i]`)

| Scheme / Seed | Field / Ring | Parameters | Recovery Metrics (`CSP` / `AAG` / `Two-Sided` or `Q[i]`) | Nullspace / Structural Checks | Classification |
|---|---|---|---|---|---|
| 3-Strand Reduced Burau | `F_65521` | `ord4` (`t=41224`) | `1.0` / `1.0` / `1.0` | `avg_nullspace_dim_csp = 2.0`, `aag = 1.0` | `BROKEN_LINEAR` |
| 3-Strand Reduced Burau | `F_65521` | `ord6` (`t=16674`) | `1.0` / `1.0` / `1.0` | `avg_nullspace_dim_csp = 2.0`, `aag = 1.0` | `BROKEN_LINEAR` |
| 3-Strand Reduced Burau | `F_65521` | `ord12` (`t=53059`) | `1.0` / `1.0` / `1.0` | `avg_nullspace_dim_csp = 2.0`, `aag = 1.0` | `BROKEN_LINEAR` |
| 4-Strand Reduced Burau | `F_65521` | `ord4` (`t=41224`) | `1.0` / `1.0` / `1.0` | `avg_nullspace_dim_csp = 3.8`, `aag = 1.0` | `BROKEN_LINEAR` |
| 4-Strand Reduced Burau | `F_65521` | `ord6` (`t=16674`) | `1.0` / `1.0` / `1.0` | `avg_nullspace_dim_csp = 3.4`, `aag = 1.0` | `BROKEN_LINEAR` |
| 4-Strand Reduced Burau | `F_65521` | `ord12` (`t=53059`) | `1.0` / `1.0` / `1.0` | `avg_nullspace_dim_csp = 3.0`, `aag = 1.0` | `BROKEN_LINEAR` |
| Squier `LDL^dagger` (`4+i_cone_pos`) | `Q[i]` | `s = 15/17 + (8/17)i` | `q_i_linear_conjugacy_broken: true` | `ldl_dagger_exact: true`, `unitary_all_3_generators: true`, `nullspace_dim = 4` | `BROKEN_LINEAR` |
| Squier `LDL^dagger` (`5+2i_cone_pos`) | `Q[i]` | `s = 21/29 + (20/29)i` | `q_i_linear_conjugacy_broken: true` | `ldl_dagger_exact: true`, `unitary_all_3_generators: true`, `nullspace_dim = 4` | `BROKEN_LINEAR` |
| Squier `LDL^dagger` (`6+i_cone_pos`) | `Q[i]` | `s = 35/37 + (12/37)i` | `q_i_linear_conjugacy_broken: true` | `ldl_dagger_exact: true`, `unitary_all_3_generators: true`, `nullspace_dim = 4` | `BROKEN_LINEAR` |

- **Additional Verified Invariants:** Torsion kernel checks confirmed `sigma_1^k -> I` in Burau at `ord4`, `ord6`, `ord12` while `artin_Fn_nontrivial == true` in $B_4$; `r6_guard_s1_h3_singular_at_i == true` (and `R6-GUARD-S3` moving-seed defect verified nonzero).

### 3.4 Follow-Up `fpylll` / BKZ-20/40/60 Recommendation

- **NO BKZ Needed (`BROKEN_LINEAR`):**
  - Noiseless cyclotomic HNF ($e = 0$) — unconditionally broken by exact rational / $\mathbb{F}_p$ linear inversion.
  - Low-dimension ($d \le 24$) Flicker-noisy GGH and $q$-ary cyclotomic HNF lattices — already broken (`50%`–`100%`) by pure-Python LLL ($\delta = 0.99$).
  - All 3-strand / 4-strand Burau and Squier $LDL^\dagger$ conjugacy encodings (`F_65521` and `Q[i]`) — unconditionally broken by polynomial-time Gaussian elimination on $XK - KA = 0$ regardless of Hermitian unitarity.
- **YES, `fpylll` / BKZ-20/40/60 Warranted Only For (`ASYMMETRIC_TRAPDOOR_CANDIDATE`):**
  - Higher-dimension Flicker-noisy cyclotomic $q$-ary Ring-LWE HNF lattices (which cross pure-Python LLL at toy thresholds $d \ge 32\text{–}48$ for $q \in \{127, 257\}$, $\sigma \in \{3, 4\}$). If explored further, follow-up testing MUST benchmark `fpylll` / BKZ-20/40/60 across $d \in [128, 256, 512+]$ with realistic Ring-LWE parameters — **zero production security claims are made at toy $d \le 48$**.

---

## Section 4 — Optional 5-Mechanism EFT Toolkit Results (All 5 Mechanisms Logged)

All 5 EFT mechanisms from R5/R6 were empirically implemented and verified across `C1`, `C2`, and `C3`, logging both clean linearization/separation regimes and exact breakdown walls:

| # | EFT Mechanism | Tested In | Clean Linearization / Separation Regime | Exact Breakdown / Scaling Wall |
|---|---|---|---|---|
| 1 | **Newton Shadow** | `C2` (`11`, `12`) | `12_Toolkit_NewtonShadow_8R` (mixed with odd-bit rotations over 8 rounds) achieves `SYMMETRIC_OWF_CANDIDATE`: `SAC=0.061523`, `BIC=0.117179`, `Walsh=0.032715`, `Diff=0.003906`, `F2/Fp/LLL=0.0`. | **2-adic low-bit triangularity wall:** 1-round `11_Toolkit_NewtonShadow_1R` ($x(2 - a x) \bmod 2^{16}$) preserves low-bit invariants and collapses (`BROKEN_LINEAR`: `SAC=0.5`, `138` locked bits, `BIC=1.0`, `1387` degen pairs, `Walsh=0.5`, `Diff=1.0`). |
| 2 | **$P_k$ Operators** | `C1` (`#025`), `C2` (`15`, `16`) | In `C1` (`A=720`, $N \le 72,000$, coprime to 30), `#025 ownedPurePkSlice` achieves `100%` exact species separation (`P_A: 7125`, `SQ_A: 53`, `P_2: 8889`, `P_{>=3} sqf: 2223`, `higher_omega_nonsqf: 909`). In `C2`, `16_Toolkit_PkLayer_8R` passes as `SYMMETRIC_OWF_CANDIDATE` (`SAC=0.048828`, `Walsh=0.031738`). | **Pre-factored RASTER oracle wall & 1R byte separability:** Evaluating $\Omega(N)$ / squarefreeness on an arbitrary cryptographic $N$ without a pre-factored RASTER is at least as hard as factoring / Möbius parity. In `C2`, 1-round `15_Toolkit_PkLayer_1R` is `BROKEN_LINEAR` (`SAC=0.5`, `128` locked bits, `BIC=1.0`, `1472` degen pairs, `Walsh=0.272461`, `Diff=0.18099`). |
| 3 | **$X^2$ and $X^k$ Absorbers** | `C2` (`13`, `14`, `09`/`10`), `C3` | In `C2`, 8-round interleaved $X^k$ (`14_Toolkit_XkAbsorber_8R`) and bijective `X^2`-Feistel (`09`/`10`) pass as `SYMMETRIC_OWF_CANDIDATE` (`fp_deg3_match_rate = 0.0`, `SAC <= 0.050781`). In `C3`, cyclotomic $\Phi_{12}(X) = X^4 - X^2 + 1$ yields exact $4\times 4$ integer matrix norm multiplicativity (`40 * 1 = 40`). | **Degree-3 $\mathbb{F}_p$ inversion & LLL/torsion walls:** `13_Toolkit_XkAbsorber_1R` ($x^3 \bmod 65537$) passes all statistical checks (`SAC=0.036133`, `Walsh=0.035156`, `Diff=0.003906`) yet collapses `100%` (`fp_deg3_match_rate = 1.0`) to degree-3 $\mathbb{F}_{65537}$ Gaussian elimination. In `C3`, $\Phi_{12}(X)$ gives zero immunity to LLL for $d \le 24$ or $e = 0$ linear inversion, and Burau torsion ($\sigma_1^k \mapsto I$ at `ord4/ord6/ord12`) introduces kernel collisions invisible to $B_4$. |
| 4 | **`#085` Reciprocity Rules** | `C1`, `C3` | In `C1`, `bangZeroCircleSwitch` $J_{\sqrt{N}}(z) = -N/z$ swaps divisors $J_{\sqrt{N}}(+p) = -q$ and $J_{\sqrt{N}}(-q) = +p$ (pole error $\le 1.5\times 10^{-11}$ across `N in {10403, 16843009, 10969629647}`), collapsing `[3, N] -> [3, sqrt(N)]`. In `C3`, Möbius $w(s) = (1-s)/s$ maps $\mathrm{Re}(s) = 1/2$ exactly to $|w|^2 = 1$ (`4/4` critical points), preserving Squier $H_3(w) = L_3(w) D_3 L_3(w)^\dagger$. | **Multiplicative / linear invariance wall:** `#085` reciprocity cannot beat $O(\sqrt{N})$ search for balanced semiprimes (`C1`), and reparametrizing Squier $H_3$ via $w(s) = (1-s)/s$ leaves linear conjugacy $XK - KA = 0$ `100%` `BROKEN_LINEAR` (`C3`). |
| 5 | **Exact Flicker Factorial Anchoring** | `C1`, `C3` | In `C1`, anchors `5!=120` (`3.75x`), `6!=720` (`3.75x`), `7!=5040` (`4.375x`), `K(4,4)=840` (`4.375x`), `P4#=210` (`4.375x`), `P5#=2310` (`4.8125x`), `P6#=30030` (`5.2135x`), `(6!)^2=518400` (`3.75x`) linearize Wave-0 coprime filtering to $O(1)$ slot lookup. | **`13!` state wall & LLL $\delta$-invariance wall:** In `C1`, $\phi(A)/A$ decays only at Mertens rate $O(1/\log\log A)$ while $A = 13! = 6,227,020,800$ ($\phi(13!) = 1,194,393,600$, `33` bits, `materializable_in_ram: false`) hits the RAM/state wall at 64-bit $\sqrt{N}$. In `C3` (`d = 12`), scaling modulus/determinant by `4!=24`, `lcm(1..6)=60`, `5!=120`, `korial(4,4)=840`, `6!=720`, `7!=5040` grows $\|b_1\|$ as $\sqrt{A}$ (`5.568` $\to$ `85.738`) while keeping `root_hermite_delta` invariant in `[0.99859, 1.01585]`. |

---

## Section 5 — Formal Guardrails (`OWF-GUARD-1`, `OWF-GUARD-2`, `OWF-GUARD-3`)

The following three formal guardrails are recorded directly from `receipt_c1.json`, `receipt_c2.json`, and `receipt_c3.json`:

1. **`OWF-GUARD-1` (`ACTIVE`, `C1`):**
   > EFT geometric and congruence operators (`#107` `SemiprimeWitness`, `SecantParabola`, `CayleyCone` `norm % 12 = 1`, `Mod-12 4-rail`, `phase_of_shift 210/420 | (E - F)`, Factorial/Primorial coset anchoring, `#085` reciprocity, and `#025` $P_k$ separation) yield strictly constant-factor ($O(1)$ bits: $\le 6\times$ from Mod-12/`CayleyCone`, $\le 210\times$ when `420 | (E - F)` shift is leaked) or weak-key-only speedups. On balanced random semiprimes $N = p \cdot q$ with $p, q \sim \sqrt{N}$, EFT operators do **NOT** achieve sub-exponential factorization and remain strictly bounded by $O(\sqrt{N})$ / Fermat $O(N^{1/2})$ barriers (vs. Pollard rho $O(N^{1/4})$, empirical $\log_2$ slope $\approx 0.25/\text{bit}$). Gains concentrate exclusively on weak-key regimes: Fermat-close $|p - q| \le O(N^{3/8})$, small unbalanced factor $p \le 16$-bit, or known `210/420`-aligned shift $(E - F)$. No production RSA/OWF break is claimed; symmetric OWF diffusion is audited separately in `OWF-GUARD-2`.

2. **`OWF-GUARD-2` (`ACTIVE`, `C2`):**
   > Symmetric Kernel OWF Boundary: Single-round EFT arithmetic/wave primitives (`#013` Quotient-Shear, `A.4` Clipped RASTER, `#043` ExactFlicker offsets, `F37` Phase-Shift, `Mod-12 4-Rail`, 1-round Newton Shadow, 1-round $X^k$ Absorber, and 1-round $P_k$ layer) are strictly **`BROKEN_LINEAR`** under empirical SAC/BIC/Walsh/Differential/$\mathbb{F}_2$/$\mathbb{F}_p$/LLL cryptanalysis: `F37` and `Mod-12` are modularly/$\mathbb{F}_2$-linear, `#013` Quotient-Shear leaks carry/LLL structure, `A.4` Clipped RASTER has linear prefix subtraction and local bit bias, `#043` ExactFlicker collapses on primes/evens, 1-round Newton Shadow preserves 2-adic low-bit invariants, and 1-round $X^3 \bmod 65537$ is solved `100%` by degree-3 $\mathbb{F}_p$ Gaussian elimination. Multi-round (`8–16` round) nonlinear compositions combining `#013` Quotient-Shear + `Mod-12` rails + ARX/Feistel/Newton/$X^k$/$P_k$ mixing pass all small-block (16-bit) empirical tests as **`SYMMETRIC_OWF_CANDIDATE`**; however, small-block diffusion is **NOT** an asymmetric trapdoor/KEM and implies **ZERO** production security claim.

3. **`OWF-GUARD-3` (`ACTIVE`, `C3`):**
   > Noiseless cyclotomic HNF lattices, low-dimension ($d \le 24$) Flicker-noisy GGH/$q$-ary cyclotomic lattices, and all 3/4-strand Burau or Squier $LDL^\dagger$ conjugacy encodings are **`BROKEN_LINEAR`** (collapsing in polynomial time under Gaussian elimination on $XK - KA = 0$ or pure-Python LLL+Babai/Kannan). Only higher-dimension noisy Ring-LWE/NTRU-like cyclotomic HNF lattices (crossing pure-Python LLL at $d \ge 40\text{–}48$ for toy $q \in \{127, 257\}$, with `Z[i]` `q=127` first crossing at $d = 32, \sigma = 4$) remain **`ASYMMETRIC_TRAPDOOR_CANDIDATE`** and require formal `fpylll`/BKZ-20/40/60 evaluation at $d \ge 512+$ before any cryptographic claims.
