# Run 6 v2 Pre-Formalization Verification Log (`V2-A` – `V2-D`)

> **Scope & Isolation:** Executed inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/` while **Run 5** runs in the main session. Zero `.lean` edits, zero `lake` calls, zero `git` mutations, zero `ES_Zeros` imports, and `0` forbidden-shortcut hits (hygiene grep exit code `1`).
>
> **Repro Command:**
> ```bash
> /home/nothideokuze/VirtualFiles/venv/bin/python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/run_r6_v2_probes.py
> ```
> **Audit Receipt:** [run6_v2_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/run6_v2_receipt.json) (`all_checks_ok: true`, elapsed `5.129 s`).

---

## Executive Summary of Verbatim Timings

| Stage | Script | Elapsed (s) | Locked Result |
|---|---|---:|---|
| Precompute Gaussian primaries (`940`) | [run_r6_v2_probes.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/run_r6_v2_probes.py) | `0.012` | `ok` |
| **`V2-A`** Burau–Hecke Local Factor + `LDL^†` Transport | [v2_a_burau_hecke_local_factor_and_transport.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/v2_a_burau_hecke_local_factor_and_transport.py) | `3.921` | `ok: true` (**`9/9` local det + `54/54` traces + exact `LDL^†` moving-seed loop `err = 6.66e-16`!**) |
| **`V2-B`** Owner-Sensitive Non-Backtracking Burau | [v2_b_owner_sensitive_nonbacktracking_burau.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/v2_b_owner_sensitive_nonbacktracking_burau.py) | `0.184` | `ok: true` (**`57.4%–58.6%` `U(2)` / `84.5%–85.3%` `U(3)` owner-erasure diff; `0` cancellations!**) |
| **`V2-C`** Waxman (`\alpha < 1`) & Beyond (`\alpha > 1`) | [v2_c_eft_waxman_and_beyond_alpha1.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/v2_c_eft_waxman_and_beyond_alpha1.py) | `0.108` | `ok: true` (**`R6-GUARD-KS1` + smooth Hann isolates `< 7e-6` for `\alpha < 1` & `+0.1328` at `\alpha = 1.9`!**) |
| **`V2-D`** Inclusive One-Sided Legendre `L^4` (`S ≤ 3,000`) | [v2_d_legendre_one_sided_deficit_and_slack.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/v2_d_legendre_one_sided_deficit_and_slack.py) | `0.903` | `ok: true` (**One-sided Fejér `0.02309 → 0.00748`, Hann `0.03191 → 0.00977`, short `0.000265`!**) |

---

## 1. `V2-A`: Exact Local Burau–Hecke Euler Factor & `LDL^†` Moving-Prime Metric Transport

- **Local Burau–Hecke Algebraic Transfer (Zero Haar Assumption):**
  - Symbolically verified $\det(I + X M_j(t)) = (1 + X)^{d-1}(1 - X t)$ across all **`9`** generators (`d ∈ {2, 3, 4}`) and normalized traces $(-1)^m(\operatorname{tr}(M_j(t)^m) - (d - 1)) = t^m$ across **`54`** `(d, j, m)` cases (`m = 1..6`).
  - Verified **`36 / 36`** conjugate split Hecke Euler denominators $(1 - X \psi_k(\pi))(1 - X \psi_k(\bar{\pi}))$ across all split primes $p \le 100$ (`k = 1, 2, 3`), matching `p = 17, k = 1 → 322/289`, inert $1 - X^2$, and ramified $p = 2 \mapsto \psi_k(1 + i) = (-1)^k$.
- **`R6-GUARD-S3` Reproduced & Resolved via Exact `LDL^†` Metric Transport:**
  - Untransported moving-seed product $M_1(a) M_2(b)$ (`4 + i` vs `5 + 2i`) yields exact self-inversive defect **`123552/243049 - 40920*I/243049`** and pushes an eigenvalue **`0.16377`** off $|z| = 1$.
  - **Exact Symbolic `LDL^†` Solution:** Squier's $H_3(s)$ factors symbolically over pure $\mathbb{Q}(i)$ as $H_3(s) = L(s) D(s) L(s)^\dagger$ (`L(s)` unit lower-triangular pure-`GaussInt` rational; `D(s) = diag(a, (a^2-1)/a, a(a^2-2)/(a^2-1)) > 0` in the cone `u^4 + v^4 > 6 u^2 v^2`). The sheared generators $B_k(s) = L(s)^{-1} M_k(t) L(s)$ stay 100% pure-`GaussInt` rational and preserve the diagonal metric $D(s)^{-1}$ identically.
  - Across a 4-prime moving-seed closed loop `(4, 1) → (5, 2) → (6, 1) → (7, 2) → (4, 1)`, the transport $T_{j \to j+1} = L_{j+1} (D_{j+1}/D_j)^{1/2} L_j^{-1}$ satisfies $T_{12}^\dagger H_2^{-1} T_{12} = H_1^{-1}$ **symbolically to exact `0`**, with numerical `max_transport_metric_err = 1.208e-14`, `max_energy_drift = 3.553e-14`, **`closed_loop_metric_err = 9.437e-16`**, and **`closed_loop_max_eig_unit_err = 6.661e-16`**!

---

## 2. `V2-B`: Strictly Pure-Pulse, Owner-Sensitive, Non-Backtracking Burau Scaling (`L = 20, 40, 80`)

- **Native Pure-Pulse Pven Check:** `b_pulse_z`-only LPF scan through `35,000` matches `BurauPseudoGapRepresentation.physicalGapLabelOf` on `113..127 → [5, 3, 7, 11, 3, 5]`.
- **Zero Backtracking & Mandatory Owner-Erasure Control Passed in BOTH Groups:**

| Group & Length `L` | Words | Adj. Cancellations | Owner-Erasure Changed Letters | `θ`-Avg Moments / Haar (`k=1,2,3`) | Fixed `θ=0` Moments / Haar (`k=1,2,3`) | Erased-Owner Moments / Haar (`k=1,2,3`) | `|E[det(W)^m]|` (`m=1,2,3`) |
|---|---:|---:|---:|---|---|---|---|
| `U(2)`, `L=20` | `150` | `0` | **`1,722 / 3,000` (`57.4%`)** | `0.996, 0.989, 0.977` | `1.014, 1.015, 1.010` | `0.992, 0.983, 0.978` | `0.134, 0.038, 0.066` |
| `U(2)`, `L=40` | `93` | `0` | **`2,162 / 3,720` (`58.1%`)** | `1.015, 1.039, 1.070` | `0.949, 0.953, 1.028` | `1.037, 1.093, 1.157` | `0.090, 0.020, 0.074` |
| `U(2)`, `L=80` | `46` | `0` | **`2,157 / 3,680` (`58.6%`)** | `0.979, 0.949, 0.916` | `0.900, 0.701, 0.524` | `1.049, 1.107, 1.143` | `0.112, 0.222, 0.205` |
| `U(3)`, `L=20` | `150` | `0` | **`2,560 / 3,000` (`85.3%`)** | `0.977, 0.913, 0.790` | `1.013, 1.084, 1.177` | `1.066, 1.147, 1.225` | `0.056, 0.110, 0.697` |
| `U(3)`, `L=40` | `93` | `0` | **`3,152 / 3,720` (`84.7%`)** | `0.951, 0.896, 0.837` | `0.896, 0.698, 0.564` | `0.966, 0.936, 1.003` | `0.068, 0.058, 0.450` |
| `U(3)`, `L=80` | `46` | `0` | **`3,109 / 3,680` (`84.5%`)** | **`1.001, 0.932, 0.782`** | `1.233, 1.449, 1.633` | `0.977, 0.988, 0.998` | `0.229, 0.225, 0.370` |

- **Key Diagnostic Takeaway:** Non-backtracking completely removes the `2.41×` $U(3)$ $k = 3$ blowup (`0.782–0.837`), while determinant Fourier mode `m = 3` in $U(3)$ (`0.697 → 0.450 → 0.370`) exposes a subtle near-3rd-root phase resonance of `(-t_{4+i})^3` (`arg ≈ -11.6°`), proving why determinant-sensitive statistics matter.

---

## 3. `V2-C`: Waxman Baseline (`\alpha < 1`) & Beyond-Waxman (`\alpha > 1`) via EFT `GRH8` Channels — **`R6-GUARD-KS1`**

Evaluated with **zero prime truncation** (`n_req ≤ 189,782 ≤ 200,000`, `8,977` exact split-prime Gaussian angles) across `K = 100` (`L_avg = 6.397`) and `K = 500` (`L_avg = 9.549`):

| `K`, `\alpha` | Regime (`n_req`) | Inert `q^2` (`GRH8`) | Sharp Boxcar Split `p^1` (`-1/K` Sidelobe) | **Smooth Hann Split `p^1`** | Smooth Total Density | Exact `USp` (`1 - \alpha/2` or `1/(2\alpha)`) | Needed Split Beyond `1` |
|---|---|---:|---:|---:|---:|---:|---:|
| `K=500, \alpha=0.50` | Waxman (`120`) | `-0.1043` | `+0.00087` (`+0.00077`) | **`-6.90e-08`** | `0.8226` | `0.7500` | `0.0000` |
| `K=500, \alpha=0.75` | Waxman (`1,290`) | `-0.2102` | `+0.00304` (`+0.00285`) | **`+7.59e-08`** | `0.6782` | `0.6250` | `0.0000` |
| `K=500, \alpha=0.90` | Waxman (`5,400`) | `-0.2738` | `+0.00596` (`+0.00567`) | **`-6.99e-06`** | `0.5968` | `0.5500` | `0.0000` |
| **`K=500, \alpha=1.25`** | **Beyond (`152,660`)** | `-0.4338` | `+0.02846` (`+0.02558`) | **`+0.00374`** | **`0.4095`** | **`0.4000`** | `+0.0250` |
| **`K=100, \alpha=1.50`** | **Beyond (`14,692`)** | `-0.4795` | `+0.08462` (`+0.06707`) | **`+0.02322`** | **`0.3348`** | **`0.3333`** | `+0.0833` |
| **`K=100, \alpha=1.90`** | **Beyond (`189,782`)** | `-0.6632` | `+0.20128` (`+0.21021`) | **`+0.13280`** | `0.2286` | `0.2632` | `+0.2132` |

- **`R6-GUARD-KS1` (Crucial Guardrail Discovered!):** Sharp boxcar averaging `1_{1 ≤ k ≤ K}` leaks a `-1/K` sidelobe from excluding the trivial `k = 0` pole of $\zeta_{\mathbb{Q}(i)}(s)$ that grows like $K^{\alpha - 1} / (\log K)^2$ for $\alpha > 1$ (explaining `0.21021` of sharp boxcar's `0.20128` at `K = 100, \alpha = 1.9`). Switching to **smooth Hann family weighting** `w_k = \sin^2(\pi k / (K + 1))` kills that sidelobe completely (`< 7 × 10^{-6}` across ALL `\alpha < 1`!) and cleanly isolates the **genuine beyond-Waxman `FPSK` split-prime phase-lock signal** turning strictly positive right past `\alpha = 1` (`+0.00374` at `K = 500, \alpha = 1.25`; `+0.02322` at `\alpha = 1.50`; `+0.13280` at `\alpha = 1.90`, tracking `USp` to `0.0015–0.0095` at `\alpha = 1.25, 1.50`!).

---

## 4. `V2-D`: Inclusive One-Sided Normalized-Deficit Legendre Fourth-Moment (`S_0 = 250..1,500`, through `S = 3,000`)

Uses the **exact native Lean `oddPowerCap(S)`** (`HemisphereZeroDensityToLegendreBridge.lean:69`), $T_s = s + 1/2 - \mathrm{oddPowerCap}(s)$, and inclusive blocks `[S_0, 2 S_0]`:

| Inclusive Block `[S_0, 2 S_0]` | `min T_s` | 2-Sided Min-Margin `L^4` (Fejér / Hann) | **One-Sided Deficit `L^4` (Fejér / Hann)** | Bisected Halves One-Sided Fejér (`H_1` / `H_2`) | Short `H = \lfloor\sqrt{S_0}\rfloor` One-Sided (Fejér / Hann) |
|---|---:|---:|---:|---:|---:|
| `250–500` | `239.208` | `0.28120` / `0.39637` | **`0.02309` / `0.03191`** | `0.01062` / `0.01248` | `0.00273` / `0.00326` |
| `500–1,000` | `487.064` | `0.17998` / `0.24481` | **`0.02247` / `0.03021`** | `0.01769` / `0.00478` | `0.00423` / `0.00611` |
| `1,000–2,000` | `984.841` | `0.10594` / `0.14144` | **`0.01049` / `0.01376`** | `0.00679` / `0.00370` | `0.00035` / `0.00044` |
| `1,250–2,500` | `1234.336` | `0.08522` / `0.10943` | **`0.00837` / `0.01075`** | `0.00524` / `0.00313` | `0.00063` / `0.00066` |
| **`1,500–3,000`** | `1483.226` | **`0.07289` / `0.09442`** | **`0.00748` / `0.00977`** | `0.00469` / `0.00279` | **`0.000265` / `0.000302`** |

- Exact `15`-digit match with Astra's independent audit on `250–500` through `1250–2500`, and monotonic decline through `1500–3000` (`0.00748`, `> 133×` below the `< 1` zero-empty-shell certification threshold; short window `0.000265`, `> 3,700×` below `1`).
