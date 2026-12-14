# Phase 2 Design D — 4D Hurwitz / Lipschitz Quaternions `ℍ(ℤ)` (`S³` Hypersphere Control)

> **Design Team D** | Target Scope: 4D Quaternionic Modular Signatures, Metacommutation & `14`-Species Stress Test, 4D Complex Gamma Anchor (`Re(A) > 0`), Stereographic/Hopf `S³ → ℝ³ / ℂ̂` Flattening, and Honest Siegel-Zero Sensitivity Verdict.
> **Connector Baseline:** [`01_connector_audit.md`](/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ComplexGammaAnchor_ImaginaryModSig/01_connector_audit.md) | **Verification Script:** [`probe_D_hurwitz_quaternions.py`](/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ComplexGammaAnchor_ImaginaryModSig/probe_D_hurwitz_quaternions.py)

---

## Executive Summary & Architectural Verdict

4D quaternionic arithmetic over `ℍ(ℤ)` supplies a genuine non-commutative norm-Euclidean extension of `#130` `SignedQRSignature` (via the **Hurwitz order** `ℍ_H`, **not** the Lipschitz order `ℍ_L`), an exact **24-unit** binary tetrahedral (`2T ≅ SL(2, 𝔽₃)`) symmetry group on `S³`, and a `< 1e-12` analytic **4D Complex Gamma Anchor** (`Re(A) > 0`, `∂_A ≡ 0`, `(s, A) ↔ (2 - s, 1/A)`).

However, stress-testing `ℍ_H` against ExactFlickerTheorem's discrete and Stage-10 GRH requirements exposes **three structural boundaries** that must be stated honestly:

1. **Lipschitz `ℍ_L = ℤ[i, j, k]` Fails Euclidean Division:** `α = (1, 1, 1, 1)`, `β = (2, 0, 0, 0)` has `min_{q ∈ ℍ_L} N(α - qβ) = 4 = N(β)` (`96/900` tested pairs fail `N(r) < N(β)`). Passing to the index-2 Hurwitz lattice `ℍ_H = ℤ[i, j, k, (1+i+j+k)/2]` (`D_4`) restores **100% left and right Euclidean division** with `2 N(r) ≤ N(β)` (`1296/1296` verified).
2. **Non-Commutativity & Metacommutation Break `Σ₀`, `Ω = 2`, `#146`, and `14` Species at Element Level:** Conway–Smith metacommutation (`π₁ π₂ = π₂' π₁'`) swaps prime factors across non-associate classes (`N = 65 = 13 · 5` produces `π₁'` not even two-sided associate to `π₁`), rational primes `p` split into `p + 1` right-ideal divisors while primitive norm-`p²` elements have `1`, and `i j = k ≠ -k = j i` breaks abelian `#146` quarter-turn (`i^Ω`) and `GlobalExactSpeciesFormulaBundle` (`[CommRing R]`). Discrete `14`-species conservation therefore **must** pass through scalar reduced norm `N(α) ∈ ℕ` before entering `#011`/`#012`/`ExactSpecies14`.
3. **4D `Θ_ℍ(A)` Completely Loses Quadratic / Siegel-Zero Discrimination:** The 4D Epstein/Dedekind zeta functions factor identically through trivial-character weight-2 Riemann products:
   $$Z_{\mathbb{H}_L}(s) = 8(1 - 4^{1-s}) \zeta(s)\zeta(s - 1), \qquad Z_{\mathbb{H}_H}(s) = 24(1 - 2^{1-s}) \zeta(s)\zeta(s - 1)$$
   (note the exact Hurwitz Euler factor is **`1 - 2^{1-s}`**, **not** `1 - 2^{-s}`), placing zeros on **two** critical lines (`Re(s) = 1/2` and `Re(s) = 3/2`) around symmetry axis `Re(s) = 1`, cancelling the `s = 1` pole (`Z_{\mathbb{H}_L}(1) = -8\ln 2`), and staying **100% blind to `L(s, χ_{-D})`** across all discriminants `-D`. Consequently, `ℍ(ℤ)` is best suited as a **universal weight-2 / `S³`-envelope control**, while Siegel-zero isolation requires keeping the 2D `ℚ(√-D)` quadratic anchors.

---

## 1. 4D Quaternionic Modular Signature (`HurwitzQRSignature`) vs `ℍ_L` Falsification

### 1.1 Exact Doubled-Integer Representation (`LAW-4` Pure Discrete)
To keep all arithmetic purely discrete in Lean (`ℕ`/`ℤ`, zero `ℝ`/`ℂ` imports) and Python (`int` only), every element of the Hurwitz order
$$\mathbb{H}_H = \mathbb{Z}[i, j, k, \omega], \qquad \omega = \frac{1 + i + j + k}{2}$$
is stored as a doubled integer 4-tuple $d = (x_0, x_1, x_2, x_3) \in \mathbb{Z}^4$ representing $\frac{1}{2}(x_0 + x_1 i + x_2 j + x_3 k)$ with uniform parity $x_0 \equiv x_1 \equiv x_2 \equiv x_3 \pmod 2$:
- **Lipschitz subring `ℍ_L`:** all $x_m \equiv 0 \pmod 2$ (`8` units `{±1, ±i, ±j, ±k}`).
- **Half-integer coset `ℍ_H \ ℍ_L`:** all $x_m \equiv 1 \pmod 2$ (`16` additional units `(±1 ± i ± j ± k)/2`, total **`24` units** forming the closed binary tetrahedral group `2T`).
- **Exact norm:** $N(q) = q \bar{q} = (x_0^2 + x_1^2 + x_2^2 + x_3^2)/4 \in \mathbb{N}$ (always divisible by `4` whenever all `x_m` share parity), multiplicative: $N(\alpha \beta) = N(\alpha) N(\beta)$.

### 1.2 Left and Right `HurwitzQRSignature` (`GUARD-44` + `!0` Totalization)
Generalizing `#130` `SignedQRSignature` (`Topologies/SignedModularSignatures.lean:19–115`), a 4D quaternionic modular signature splits into **Left** and **Right** variants:
- **`!0` totalization:** for modulus $\beta = 0$, both `hurwitzQRLeft α 0` and `hurwitzQRRight α 0` return `{ quotient := 0, remainder := 0 }`.
- **Left division ($\beta \neq 0$):** $\alpha = q_L \beta + r_L$ where $q_L \in \mathbb{H}_H$ is the closer of the nearest $\mathbb{Z}^4$ lattice point and nearest $(\mathbb{Z} + \frac{1}{2})^4$ lattice point to $\alpha \bar{\beta} / N(\beta)$ (computed purely via integer cross-multiplication against $2 N(\beta)$).
- **Right division ($\beta \neq 0$):** $\alpha = \beta q_R + r_R$ using $\bar{\beta} \alpha / N(\beta)$.
- **Exact Norm-Euclidean Bound:** because `ℍ_H` is the `D_4` root lattice with covering radius $1/\sqrt{2}$, both divisions satisfy
  $$2 N(r_L) \le N(\beta) \qquad \text{and} \qquad 2 N(r_R) \le N(\beta).$$
  Empirically verified across `1296` pairs (`1296/1296 = 100%`), with $q_L \neq q_R$ or $r_L \neq r_R$ on `1008/1296` (`77.8%`) of pairs due to non-commutativity.
- **`GUARD-44` Carry & Reflection:** unlike 1D `SignedQRSignature` (where unsigned remainder $r \in [0, F)$ forces $-Q - 1$ and $F - r$ on negation), the `D_4` Voronoi cell is centrally symmetric around `0`. With symmetric away-from-zero integer tie-breaking, `-α` negates `(q, r) ↦ (-q, -r)` cleanly (`0/216` boundary tie-break flips observed on `2 N(r) = N(β)` faces).

### 1.3 Explicit Falsification of Lipschitz `ℍ_L` Euclidean Division
Taking $\alpha = (1, 1, 1, 1) \in \mathbb{H}_L$ ($N(\alpha) = 4$) and $\beta = (2, 0, 0, 0) \in \mathbb{H}_L$ ($N(\beta) = 4$):
- For every $q = (q_0, q_1, q_2, q_3) \in \mathbb{H}_L$, $r = \alpha - q\beta = (1 - 2q_0, 1 - 2q_1, 1 - 2q_2, 1 - 2q_3)$ has four odd integer coordinates, so $N(r) \ge 1 + 1 + 1 + 1 = 4 = N(\beta)$. Euclidean norm reduction **fails** in `ℍ_L` (`96/900` batch pairs fail `N(r) < N(β)`).
- In `ℍ_H`, $q_L = \frac{1+i+j+k}{2}$ gives $r_L = 0$ ($2 N(r_L) = 0 \le 4$).

---

## 2. 4-Square Divisor Structure, Metacommutation Falsification & `14` Species Stress-Test

### 2.1 Exact Lipschitz vs Hurwitz Norm Counts
Brute-force lattice enumeration across $n = 1, \dots, 60$ confirms exact identity with:
- **Lipschitz `ℍ_L` (Jacobi's 4-square theorem):**
  $$R_4(n) = 8 \sum_{d \mid n,\, 4 \nmid d} d.$$
- **Hurwitz `ℍ_H` (`D_4` shell count):**
  $$H_4(n) = 24 \sum_{d \mid n,\, 2 \nmid d} d = 24\,\sigma_{\mathrm{odd}}(n).$$
Notice that for odd $n$, $H_4(n) = 3 R_4(n)$ (matching `24` Hurwitz units vs `8` Lipschitz units), whereas for even $n = 2m$ ($m \ge 1$), $R_4(2m) = H_4(2m) = 24 \sigma_{\mathrm{odd}}(2m)$ because every norm-`2m` Hurwitz quaternion already lies in `ℍ_L` (its doubled coordinates satisfy $\sum x_m^2 \equiv 0 \pmod 8$, which forces even parity).

### 2.2 Non-Commutativity, Metacommutation & Rational-Prime Splitting
Using right/left Euclidean `gcrd`/`gcld` built from `HurwitzQRSignature`, the probe explicitly falsifies order-invariant unique factorization:
1. **`N = 15 = 3 · 5`:** $\alpha = (1 + i + j)(1 + 2i) = (-1, 3, 1, -2) \neq (-1, 3, 1, 2) = (1 + 2i)(1 + i + j)$. The swapped right-to-left factorization is $\alpha = (-2j + k)(-1 + j + k)$, where $\pi_1'$ is **not** right-associate to $\pi_1$.
2. **`N = 65 = 13 · 5` (Strong Two-Sided Counterexample):**
   $$\alpha = (2 + 3j)(1 + 2i) = (2, 4, 3, -6) = (-2 + k)(-2 - i - 2j + 2k).$$
   Here the swapped norm-`13` factor $\pi_1' = -2 - i - 2j + 2k$ is **neither** right-associate, **nor** left-associate, **nor even two-sided associate** ($u \pi_1 v \neq \pi_1'$ for all $u, v \in \mathbb{H}_H^\times$) to $\pi_1 = 2 + 3j$! (Because `p = 13` has `p + 1 = 14` right-ideal classes, exceeding `|A_4| = 12`.)
3. **Norm-`p²` Bifurcation (`p = 3`, `N = 9`):** rational $3 \in \mathbb{H}_H$ admits `p + 1 = 4` distinct right-ideal norm-`3` divisors, whereas primitive $\alpha = 1 + 2i + 2j$ ($\gcd(\alpha, 3) = 1$) has only `1` right-ideal norm-`3` divisor.

### 2.3 Impact on `#012`, `#146` Quarter-Turn Rotor, and `ExactSpecies14`
- **`#012` `properPMSZeroSet` & `Σ₀` (`Ω = 2` Seam):** In `ℤ`, `t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero` equates `Σ₀(n) = 0` with `Ω(n) = 2`. In `ℍ_H`, left and right prime divisor sets disagree (`pi_1' != u * pi_1 * v`), and scalar `p` at `N = p²` explodes to `p + 1` right-divisors, breaking `properPMSZeroSet` symmetry at the quaternion level.
- **`#146` `omegaQuarterTurnRotor` (`i^Ω`):** Assigning imaginary units $\{i, j, k\}$ directly to quaternionic prime steps fails multiplicativity because $(i j)(j i) = k(-k) = +1 \neq -1 = (i j)(i j)$ on the exact same multiset $\{i, j\}^2$, destroying abelian `χ₄` character extraction.
- **`ExactSpecies14` (`ExactSpecies_canonicalDefinitions.lean:13–90`):** `GlobalExactSpeciesFormulaBundle` assumes `[CommRing R]` (`∏ p ∈ S, (1 + P_p + Q_p + C_p)`). Stress-testing `SQ_A` (`N = 9`) and `C_A` (`N = 27`) confirms `3` vs `1 + 2i + 2j` and `3 π₃` vs `π₃³` have incompatible divisor lattices (`4` vs `1` right-ideal norm-`3` divisors). **Design rule:** `14`-species classification must apply strictly to the scalar reduced norm $N(\alpha) \in \mathbb{N}$ (or to commutative subrings `ℤ[i] ⊂ ℍ_H`).

---

## 3. 4D Complex Gamma Anchor (`Re(A) > 0`), Stereographic/Hopf Flattening & Siegel Verdict

### 3.1 Exact 4D Theta Functional Equations & Corrected Hurwitz Euler Factor
For $\mathrm{Re}(A) > 0$:
- **Lipschitz `ℍ_L` theta:**
  $$\Theta_{\mathbb{H}_L}(A) = \theta(A)^4 = 1 + \sum_{n=1}^\infty R_4(n) e^{-\pi A n}, \qquad \Theta_{\mathbb{H}_L}(1/A) = A^2 \Theta_{\mathbb{H}_L}(A)$$
  (verified to `4.293e-16` max relative error across complex `A`). Its Dirichlet series is:
  $$Z_{\mathbb{H}_L}(s) = \sum_{n=1}^\infty R_4(n) n^{-s} = 8\bigl(1 - 4^{1-s}\bigr)\zeta(s)\zeta(s - 1)$$
  (verified to `2.064e-15` at `s = 6.5 + 0.7i`).
- **Hurwitz `ℍ_H` (`D_4`) theta:** Because $\mathrm{vol}(\mathbb{R}^4 / \mathbb{H}_H) = \frac{1}{2}$ and the dual lattice is $\mathbb{H}_H^* = (1 + i)\mathbb{H}_H$ (norm scaled by `2`), Poisson summation yields a **level-2** modular law:
  $$\Theta_{\mathbb{H}_H}(2/A) = \frac{A^2}{2}\,\Theta_{\mathbb{H}_H}(A) \quad \Longleftrightarrow \quad \Theta_{\mathbb{H}_H}(\sqrt{2}/B) = B^2\,\Theta_{\mathbb{H}_H}(\sqrt{2}\,B)$$
  (verified to `2.419e-16` max relative error). Its exact Dirichlet series is:
  $$Z_{\mathbb{H}_H}(s) = \sum_{n=1}^\infty H_4(n) n^{-s} = 24\bigl(1 - 2^{1-s}\bigr)\zeta(s)\zeta(s - 1)$$
  (verified to `3.305e-15` at `s = 6.5 + 0.7i`; the candidate Euler factor `1 - 2^{-s}` is **falsified** at `1.116e-02` relative error because $H_4(2^k) = 24$ for all $k \ge 0$ gives $\sum_{k \ge 0} 24 \cdot 2^{-ks} = 24/(1 - 2^{-s})$).

### 3.2 Complex-`A` Gamma Anchor (`Re(A) > 0`, `∂_A ≡ 0`, `(s, A) ↔ (2 - s, 1/A)`)
Splitting the Mellin ray $t \mapsto A t$ at $t = 1$ gives the exact analytic continuation valid for all $s \in \mathbb{C} \setminus \{0, 2\}$ and all $\mathrm{Re}(A) > 0$:
$$\Lambda_{\mathbb{H}_L}(s) := \pi^{-s}\Gamma(s) Z_{\mathbb{H}_L}(s) = A^s \int_1^\infty \bigl(\Theta_{\mathbb{H}_L}(Au) - 1\bigr) u^{s-1}\,du + A^{s-2}\int_1^\infty \bigl(\Theta_{\mathbb{H}_L}(u/A) - 1\bigr) u^{1-s}\,du + \frac{A^{s-2}}{s - 2} - \frac{A^s}{s},$$
and analogously for $\Lambda_{\mathbb{H}_H}(s) := (\sqrt{2}\pi)^{-s}\Gamma(s) Z_{\mathbb{H}_H}(s)$ with $\Theta_{\mathbb{H}_H}(\sqrt{2} A u)$ and $\Theta_{\mathbb{H}_H}(\sqrt{2} u / A)$.
- **`(s, A) ↔ (2 - s, 1/A)` duality:** verified across `Re(A) > 0` (`A = 1, 1.2 + 0.35i, 0.85 - 0.45i, 1.4 + 0.7i`) to **`1.122e-14`** (`ℍ_L`) and **`2.835e-15`** (`ℍ_H`).
- **`∂_A ≡ 0` anchor invariance vs analytic `Γ(s)ζ(s)ζ(s-1)`:** verified to **`2.766e-13`** across all tested `A` and critical-strip points `s ∈ {0.7+1.3i, 0.5+2.4i, 1+10^{-6}+3.1i, 1.3-1.3i}`.

### 3.3 Stereographic `S³ \ {N} → ℝ³` and Hopf `S³ → S² → ℂ̂` Flattening
- **Stereographic chart:** $\sigma(w, x, y, z) = \left(\frac{x}{1-w}, \frac{y}{1-w}, \frac{z}{1-w}\right) \in \mathbb{R}^3$, inverse $\sigma^{-1}(X,Y,Z) = \frac{(r^2-1, 2X, 2Y, 2Z)}{r^2+1}$ (round-trip error `7.772e-16`).
- **Hopf fibration:** writing $q = z_1 + z_2 j$ ($z_1, z_2 \in \mathbb{C}$), $\pi_{\mathrm{Hopf}}(q) = (2 z_1 \bar{z}_2, |z_1|^2 - |z_2|^2) \in S^2 \mapsto z_1/z_2 \in \widehat{\mathbb{C}}$ (`S²` norm error `6.661e-16`, exact $U(1)$-fiber invariance).

### 3.4 Honest Siegel-Zero Sensitivity Comparison (2D `ℚ(√-D)` vs 4D `ℍ(ℤ)`)
Comparing `ζ_K(s) = ζ(s) L(s, χ_{-D})` across 9 negative fundamental discriminants ($D \in \{3, 4, 7, 11, 19, 43, 67, 163, 431\}$) against `Z_{ℍ_L}(s)` and `Z_{ℍ_H}(s)` at `σ = 0.99` (the Siegel-zero window) and `s = 1/2 + i γ₁`, `3/2 + i γ₁`:
- **2D `ℚ(√-D)` disks:** `L(0.99, χ_{-D})` ranges over `[0.2407, 3.2165]` and `ζ_K(0.99)` varies directly across `[-23.93, -319.79]`, preserving full sensitivity to potential real Siegel zeros near `s = 1`.
- **4D `ℍ(ℤ)` hypersphere:** `Z_{\mathbb{H}_L}(0.99) = -5.450673` and `Z_{\mathbb{H}_H}(0.99) = -8.147674` are **strictly independent of `D`**, cancel the `s = 1` simple pole (`Z_{\mathbb{H}_L}(1) = -8\ln 2 = -5.545177`), and place zeros on **both** `Re(s) = 1/2` (`|Z_{ℍ_L}(1/2+iγ₁)| = 3.875e-14`) and `Re(s) = 3/2` (`|Z_{ℍ_L}(3/2+iγ₁)| = 8.608e-15`) around `Re(s) = 1`.
- **Why:** algebraically `ℍ_ℚ = (-1, -1)_ℚ` has ramification `{2, ∞}` and class number `1`, so its 4-square norm form averages over all `S³` directions and **washes out all odd quadratic twists `χ_{-D}`**. Re-extracting `χ_{-D}` requires breaking `S³` symmetry back down to 2D sub-lattices (such as `ℤ[i] ⊂ ℍ_L` for `D = 4` or `ℤ[ω₃] ⊂ ℍ_H` for `D = 3`).

---

## 4. Lean 4.36 Integration Blueprint (`LAW-1`–`LAW-5` Compliant)

If Design D is selected for the weight-2 / `S³`-control lane (paired with 2D `ℚ(√-D)` for Siegel control), the cleanest zero-debt Lean 4.36 decomposition under `RiemannHypothesis/Research/` is:
1. **`Topologies/Domains/` or `RiemannHypothesis/Research/HurwitzQuaternionDomain.lean` (`LAW-4` pure discrete `ℤ`, `< 450` lines):** doubled-integer `HurwitzQ` (`Ring`, *not* `CommRing`), `hurwitzNormSq : HurwitzQ → ℕ`, `HurwitzQRSignature` Left/Right + `!0` totalization, proof of `2 * (hurwitzQRLeft α β).2.norm ≤ β.norm`, explicit `ℍ_L` counterexample `(1,1,1,1), (2,0,0,0)`, and scalar norm projection `N(α) ↦ exactSpeciesOf (N α)` into `#011`/`#012`/`#130`.
2. **`RiemannHypothesis/Research/QuaternionicThetaAndMellinAnchor.lean` (`ℝ`/`ℂ` analytic, `< 500` lines):** connects `theta(A)^4` to Mathlib `jacobiTheta` (`#122` `parityThetaKernel`), proves the complex-`A` (`Re(A) > 0`) Mellin split `(s, A) ↔ (2 - s, 1/A)` and `Z_{ℍ_L}(s) = 8(1 - 4^{1-s})ζ(s)ζ(s-1)` / `Z_{ℍ_H}(s) = 24(1 - 2^{1-s})ζ(s)ζ(s-1)`, plus stereographic/Hopf projection onto `#085` `ComplexReciprocalRules`.
3. **Hygiene:** zero `sorry`, `admit`, `lia`, `omega`, `decide`, `native_decide`, `bv_decide`, `grind`, `maxHeartbeats`, `maxRecDepth`; standard `module` + `public import` + `@[expose] public section`; `< 900` lines per file.

---

## 5. Exact Verified Probe Receipt (`python3 -B .../probe_D_hurwitz_quaternions.py`)

```text
==============================================================================
PHASE 2 DESIGN TEAM D PROBE: 4D HURWITZ / LIPSCHITZ QUATERNIONS H(Z)
==============================================================================

[1] UNITS & LIPSCHITZ EUCLIDEAN FALSIFICATION
    |H_L^x| = 8 (all norm 1), |H_H^x| = 24 (closed binary tetrahedral 2T)
    Lipschitz counterexample: alpha = L(1, 1, 1, 1), beta = L(2, 0, 0, 0), N(beta) = 4
      -> min_{q in H_L} N(alpha - q*beta) = 4 == N(beta) (Euclidean FAILS; best r_lip=L(-1, -1, -1, -1))
      -> Hurwitz H_H: q_L = H(1, 1, 1, 1)/2, r_L = L(0, 0, 0, 0), N(r_L) = 0 <= N(beta)/2 = 2
    Batch verification: H_H pairs=1296, 2*N(r)<=N(beta) passes=1296/1296 (100%)
    Left != Right QR pairs in H_H: 1008/1296 (77.8%)
    H_L Euclidean failures (N(r) >= N(beta)): 96/900 pairs
    GUARD-44 !0 totalization OK; Voronoi boundary (2*N(r)=N(beta)) cases=216, tie-break flips=0

[2] 4-SQUARE COUNTS, METACOMMUTATION & SPECIES STRESS-TEST
    n=1..60 exact count match: R_4(n) == 8*sum_{d|n, 4!|d} d: True; H_4(n) == 24*sum_{d|n, 2!|d} d: True
    Sample (n, R_4, H_4): [(1, 8, 24), (2, 24, 24), (3, 32, 96), (4, 24, 24), (5, 48, 144), (6, 96, 96), (8, 24, 24), (12, 96, 96), (15, 192, 576)]
    Metacommutation N=15 (3*5): alpha = L(1, 1, 1, 0) * L(1, 2, 0, 0) = L(-1, 3, 1, -2) != L(-1, 3, 1, 2)
      Swapped factorization: alpha = L(0, -2, 1, 0) * L(-1, 0, 1, 1)
      pi_1' vs pi_1: right-assoc=False, left-assoc=True, two-sided-assoc=True; pi_2' vs pi_2 right-assoc=False
    Metacommutation N=65 (13*5): alpha = L(2, 0, 3, 0) * L(1, 2, 0, 0) = L(2, 4, 3, -6) != L(2, 4, 3, 6)
      Swapped factorization: alpha = L(-2, 0, 0, 1) * L(-2, -1, -2, 2)
      pi_1' vs pi_1: right-assoc=False, left-assoc=False, two-sided-assoc=False; pi_2' vs pi_2 right-assoc=False
    Metacommutation N=91 (13*7): alpha = L(2, 0, 3, 0) * L(1, 1, 1, 2) = L(-1, 8, 5, 1) != L(-1, -4, 5, 7)
      Swapped factorization: alpha = L(1, 2, 1, 1) * L(3, 2, 0, 0)
      pi_1' vs pi_1: right-assoc=False, left-assoc=False, two-sided-assoc=True; pi_2' vs pi_2 right-assoc=False
    Norm-9 bifurcation (p=3): rational 3 has 4 (= p+1) right-ideal norm-3 divisors;
      primitive L(1, 2, 2, 0) has 1 right-ideal norm-3 divisor (unique up to left unit!)
    14-Species Stress-Test (SQ_A at N=9, C_A at N=27):
      N=9 (scalar SQ_A): rat(3) right-divisors=4 vs prim(1+2i+2j) right-divisors=1
      N=27 (scalar C_A): 3*pi_3 divisible by 3 (True), right-divisors=4; pi_3^3 divisible by 3 (False), right-divisors=1
    #146 Rotor Obstruction: (i*j)*(j*i) = L(1, 0, 0, 0) != (i*j)*(i*j) = L(-1, 0, 0, 0) (same multiset {i,j}^2, opposite sign!)

[3] 4D COMPLEX GAMMA ANCHOR, EULER FACTOR & SIEGEL SENSITIVITY
    Theta_HL(1/A) = A^2 Theta_HL(A) max rel err (complex A): 4.293e-16
    Theta_HH(2/A) = (A^2/2) Theta_HH(A) max rel err (complex A): 2.419e-16
    Z_HL(6.5+0.7i) Dirichlet vs 8(1-4^(1-s))zeta(s)zeta(s-1) rel err: 2.064e-15
    Z_HH(6.5+0.7i) vs 24(1-2^(1-s))zeta(s)zeta(s-1) rel err: 3.305e-15
    Z_HH(6.5+0.7i) vs WRONG 24(1-2^(-s))zeta(s)zeta(s-1) rel err: 1.116e-02
    Complex-A (s, A) <-> (2-s, 1/A) duality max rel err: H_L=1.122e-14, H_H=2.835e-15
    Complex-A vs analytic Lambda(s) max rel err (d_A == 0): H_L=2.766e-13, H_H=2.766e-13
    Stereographic round-trip max err: 7.772e-16; Hopf S^2 radius err: 6.661e-16; U(1) fiber invariance verified

    [3E] Honest Siegel Sensitivity Comparison (2D Q(sqrt(-D)) vs 4D H(Z)):
      2D D=  3: L(1, chi)=0.604600, L(0.99, chi)=0.602368, zeta_K(0.99)= -59.8896, |zeta_K(1/2+i*gamma1)|=7.977e-15
      2D D=  4: L(1, chi)=0.785398, L(0.99, chi)=0.783461, zeta_K(0.99)= -77.8945, |zeta_K(1/2+i*gamma1)|=6.137e-15
      2D D=  7: L(1, chi)=1.187410, L(0.99, chi)=1.187215, zeta_K(0.99)=-118.0371, |zeta_K(1/2+i*gamma1)|=5.208e-15
      2D D= 11: L(1, chi)=0.947226, L(0.99, chi)=0.948027, zeta_K(0.99)= -94.2562, |zeta_K(1/2+i*gamma1)|=7.041e-15
      2D D= 19: L(1, chi)=0.720731, L(0.99, chi)=0.721361, zeta_K(0.99)= -71.7202, |zeta_K(1/2+i*gamma1)|=9.278e-15
      2D D= 43: L(1, chi)=0.479088, L(0.99, chi)=0.477919, zeta_K(0.99)= -47.5164, |zeta_K(1/2+i*gamma1)|=2.161e-14
      2D D= 67: L(1, chi)=0.383807, L(0.99, chi)=0.381303, zeta_K(0.99)= -37.9104, |zeta_K(1/2+i*gamma1)|=2.473e-14
      2D D=163: L(1, chi)=0.246069, L(0.99, chi)=0.240735, zeta_K(0.99)= -23.9348, |zeta_K(1/2+i*gamma1)|=3.074e-14
      2D D=431: L(1, chi)=3.177829, L(0.99, chi)=3.216491, zeta_K(0.99)=-319.7948, |zeta_K(1/2+i*gamma1)|=8.592e-16
      4D H_L (independent of D!): Z_HL(0.99)=-5.450673, Z_HL(1)=-5.545177, |Z_HL(1/2+i*gamma1)|=3.875e-14, |Z_HL(3/2+i*gamma1)|=8.608e-15
      4D H_H (independent of D!): Z_HH(0.99)=-8.147674, Z_HH(1)=-8.317766

SUMMARY_JSON={"hurwitz_units": 24, "lipschitz_units": 8, "hurwitz_qr_pairs": 1296, "hurwitz_qr_bound_pass": 1296, "lipschitz_qr_failures": 96, "r4_h4_match_1_to_60": true, "max_theta_err_L": 4.292747803106553e-16, "max_theta_err_H": 2.419152300191482e-16, "max_duality_L": 1.121906845051006e-14, "max_duality_H": 2.835201582200592e-15, "max_anchor_L": 2.766277643272003e-13, "max_anchor_H": 2.7664776290940034e-13, "max_stereo_err": 7.771561172376096e-16}
```
