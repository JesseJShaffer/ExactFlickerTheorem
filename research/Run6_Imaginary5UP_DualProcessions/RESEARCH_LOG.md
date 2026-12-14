# Run 6 Imaginary 5UP Dual-Procession Verification Log (`Unit` + `Inverse` + `Squares`)

> **Scope & Isolation:** Executed in `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_Imaginary5UP_DualProcessions/` while **Run 5** runs in the main session. Zero `.lean` edits, zero `lake` calls, zero `git` mutations, zero `ES_Zeros` imports, and `0` forbidden shortcuts (hygiene grep exit code `1`).
>
> **Repro Command:**
> ```bash
> /home/nothideokuze/VirtualFiles/venv/bin/python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_Imaginary5UP_DualProcessions/verify_imaginary_5up_processions.py
> ```
> **Audit Receipt:** [imaginary_5up_dual_processions_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_Imaginary5UP_DualProcessions/imaginary_5up_dual_processions_receipt.json) (`all_checks_ok: true`, elapsed `0.829 s`).

---

## 1. Head-to-Head Comparison of Formulations (`Q1` `ℤ[i]`, `7,853` Addresses `2 ≤ N ≤ 10,000` & `S6` `ℤ[ω]`, `6,048` Addresses)

| Property / Law | **Formulation A** (`(N, a, b)` Lex — `#002`/`#009` Direct Lift) | **Formulation B** (`(N, θ)` Pure-Int `b_1 a_2 < b_2 a_1` + Symmetric Fibers `F_min, F_sq`) | **Recommended Hybrid (`NumericSignature5UP_2D`)** |
|---|---|---|---|
| `2D-C01`–`C04` Prime-Free Detector | **`7,853 / 7,853`** `ℤ[i]` · **`6,048 / 6,048`** `ℤ[ω]` | **`7,853 / 7,853`** `ℤ[i]` · **`6,048 / 6,048`** `ℤ[ω]` | Exact prime-free `detZeroSupp` shared by both |
| `2D-C05` Inverse Truncation `Y_U ≤ LPF(Z_U)` | **`6,621 / 6,621`** `ℤ[i]` · **`4,812 / 4,812`** `ℤ[ω]` | **`6,621 / 6,621`** `ℤ[i]` · **`4,812 / 4,812`** `ℤ[ω]` | Holds identically under both orders |
| `2D-C12` High-Stage Primes (`N > 100`) | **`1,207 / 1,207`** exact (`0` leaks) | **`1,207 / 1,207`** exact (`0` leaks) | Exact disjoint owner extraction |
| `2D-C07` Gaussian Perfect Squares (`78` true) | `77 / 78` (misses `(50, 0)`) | `75 / 78` single-pick; **`78 / 78` on `F_sq` fiber!** | **Fiber-exact `2D-C07` on `F_sq` (`78 / 78`)!** |
| Split-Tie Squier $3 \times 3$ Cone Alignment | `0 / 9` picks cone prime first | **`9 / 9` picks cone prime first!** | Angle-first canonical rep inside `F_min` |
| Conjugation Symmetry (`PVEN-GUARD-CONJ`) | Broken on `183` split ties | **Preserved by `F_min` (`|F_min| ≤ 2`) & `F_sq`** | Full fiber retained alongside unique owner |

---

## 2. Four New Architectural Laws Verified Verbatim

1. **`R6-GUARD-P1` (Multi-Balanced Gaussian Squares & Fiber-Exact `2D-C07`):**
   - There are **`78`** true primary Gaussian squares with $2 \le N(\beta) \le 100$ ($N(\beta^2) \le 10,000$).
   - Three real-axis squares have **size-`3` balanced norm fibers `F_sq`**:
     - `(25, 0)` (root `(5, 0)`, `F_sq = [(5,0), (4,3), (3,4)]` — missed by angle-max `B`),
     - `(50, 0)` (root `(5, 5)`, `F_sq = [(7,1), (5,5), (1,7)]` — **missed by BOTH Lex-max `A` and Angle-max `B`!**),
     - `(100, 0)` (root `(10, 0)`, `F_sq = [(10,0), (8,6), (6,8)]` — missed by angle-max `B`).
   - Testing `∃ β ∈ F_sq(α), primary(β^2) = α` recovers **`78 / 78`** algebraic squares + **`40`** conjugate-norm-balanced-only composites + **`6,503`** off-diagonal composites + **`1,232`** primes (`= 7,853` exact partition!).
2. **1-Bit Binary Chiral Carry Law (`u ∈ {1, -i}` ONLY on `Q1`):**
   - Across all `6,621` Gaussian composites, `unit_rotor_carry_distribution_A` is strictly **`(1, 0): 3,469`** and **`(0, -1): 3,152`** (`0` occurrences of `(-1, 0)` or `(0, 1)`!) because $Q_1 \cdot Q_1 \subset Q_1 \cup Q_2$. The 2D Gaussian unit carry is a **1-bit binary chiral borrow** `u = (-i)^b`.
3. **Exact Minimal-Norm Fiber Cap (`|F_min(α)| ≤ 2`) & Hecke Phase Reciprocity:**
   - `F_min` size histogram: `0` (`1,232` primes), `1` (`6,438`), `2` (`183` split ties), **never `≥ 3`**; `F_sq` size histogram: `1` (`7,650`), `2` (`191`), `3` (`9`), `4` (`3`).
   - Hecke phase reciprocity $\psi_k(Z_{\mathrm{prim}}) = \psi_k(\alpha)\,\overline{\psi_k(Y)}$ holds across all `6,621` composites with **`max_err = 2.483e-16`** (`k = 1` and `k = 2`).
4. **Complex-Plane Procession-of-Squares Prime Trichotomy (`R_□(p) = Z_raw / Y_□`):**
   - Across all `25` rational primes `p ≤ 100` embedded in `ℤ[i]`:
     - **`1` Ramified (`p = 2`):** `R_□(2) = -i ∈ μ_4` (algebraic square diagonal `2 = (-i)(1+i)^2`),
     - **`13` Inert (`p ≡ 3 mod 4`):** `Y_□ = (1, 0)`, `|R_□(p)| = p > 1` (off the unit circle → `GRH8` `+2` Symplectic `USp` channel!),
     - **`11` Split (`p ≡ 1 mod 4`):** `|R_□(p)| = 1 \ μ_4`, **`11 / 11` exact match** `conj(R_□(p)) == s_π` (Squier's rational Cayley seed!) and `conj(R_□(p))^2 == ψ_1(π)`, extracting all `5` Squier $3\times 3$ cone primes `≤ 100`: `17 (4+i), 29 (5+2i), 37 (6+i), 53 (7+2i), 73 (8+3i)`.
   - Across all `25` rational primes `p ≤ 100` embedded in `ℤ[ω]` (`S6`): `1` ramified (`p = 3` in `μ_6`), `13` inert (`p ≡ 2 mod 3`, `|R_□| = p`), `11` split (`p ≡ 1 mod 3`, `|R_□| = 1 \ μ_6`).
