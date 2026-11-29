# Projective Circle, Möbius Double Cover & Complete Hyperbola Dual: Codified Principles & Post-Teamwork Integration Spec

**Status:** Verified Step-1 Research & Codification Package (`all_checks_ok: true`, isolated from active `/teamwork` build in `research/ComplexGammaAnchor_ImaginaryModSig/`).  
**Primary Artifacts:**
- Verification script: [verify_projective_circle_mobius_hyperbola.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ProjectiveCircle_MobiusCover_HyperbolaDual/verify_projective_circle_mobius_hyperbola.py)
- Verified JSON receipt: [verification_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ProjectiveCircle_MobiusCover_HyperbolaDual/verification_receipt.json)

**Anchored Existing Kernel Connectors:**
- `#009` [GeometricTopologies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/GeometricTopologies.lean#L27-L43) (`HyperbolaDivisorPair`, `squareGap`, `squareYV4`, `squareZV4`)
- `#012` [PrimeModularSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/PrimeModularSignatures.lean#L111-L116) (`T8`: `fmsPmsZeroSurplus n = 0 ↔ bigOmega n = 2`)
- `#015` [ComplexExtensionTopology.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ComplexExtensionTopology.lean#L38-L88) (`signedComplexGridEmbed`, `gaussIntToComplex`)
- `#085` [ComplexReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ComplexReciprocalRules.lean#L25-L320) (`mobiusUnitDiskU`, `kRootTowerGridLift`, `bangZeroCircleSwitch`)
- `#129` [SignedIntegerDomains.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/SignedIntegerDomains.lean#L166-L246) (`GaussInt`, `gaussNormSq`, `gaussConj`, `gaussI_pow_four`)
- `#146` [NativeOmegaV4_QuarterTurnRotor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/NativeOmegaV4_QuarterTurnRotor.lean#L51-L96) (`omegaQuarterTurnRotor`, `negImaginaryForcedEven`)
- `#149` [SignedPseudoRSC_AbsorberBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SignedPseudoRSC_AbsorberBridge.lean#L29-L64) (`GaussCanonicalRSC`, `neg_pseudosquare_forces_pure_imag_sAmp`)
- [SignedModularSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/SignedModularSignatures.lean#L19-L65) (`SignedQRSignature`, `GUARD-44` quotient carry + `!0` totalization)
- [ProjRatHemisphereBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/ProjRatHemisphereBridge.lean#L44-L100) (`projRatToCircle`, `cayleyUpperHalfToUnitDisk`)

---

## 1. Codified Principles (`PC-1` through `PC-8`)

### `PC-1` — Orientable Double Cover Principle (Projected Circle $S^1$ vs. Möbius Ring)
- Identifying $+\infty \sim -\infty$ on $\mathbb{R}\mathrm{P}^1 \cong S^1$ without a sign fiber loses the global sign (like `|x|`); attaching the sign fiber $\sigma \in \{+1, -1\}$ with sign-flip transition across $\infty$ forms the **tautological line bundle (Möbius strip)** over $\mathbb{R}\mathrm{P}^1$.
- **Design Rule:** Keep all complex-analytic work (Gamma anchors, Mellin transforms, Cauchy integrals) on the **orientable 2-to-1 double cover** — the Projected Circle $S^1 \subset \mathbb{C}$ and `#085` disk $|u| < 1$ via the Cayley map:
  $$\Phi(x) = \frac{1 + ix}{1 - ix} \in S^1, \qquad \Phi\!\left(\frac{p}{q}\right) = \frac{(q^2 - p^2) + i(2pq)}{p^2 + q^2}.$$
- Under $\Phi$, the sign flip $x \mapsto -x$ is smooth complex conjugation $\Phi(-x) = \overline{\Phi(x)}$ (zero branching at $0$ or $\infty$), and crossing $\infty$ twice lifts the Möbius 2-cycle $(\theta + 2\pi, \sigma) \sim (\theta, -\sigma)$ into the closed double-cover loop $(\theta + 4\pi, \sigma) \sim (\theta, +\sigma)$, matching $\Omega = 2$ squaring $z \mapsto z^2$ and `#146` $i^\Omega$.

### `PC-2` — Zero-`abs` Polynomial Norm Replacement for Euclidean Division
- Replace `|x|` / `natAbs` in Euclidean division and remainder bounds with the everywhere-smooth polynomial norm $N(z) = z \bar{z} = a^2 + b^2$ (`gaussNormSq` in `#129`).
- Define pure-integer symmetric rounding division without any `abs` branch:
  $$\operatorname{intRoundDiv}(x, d) = \left\lfloor \frac{2x + d}{2d} \right\rfloor \quad (d > 0), \qquad 2|x - \operatorname{intRoundDiv}(x, d)\cdot d| \le d.$$
- In $\mathbb{Z}[i]$, setting $X + iY = a \bar{b}$ and $q = \operatorname{intRoundDiv}(X, N(b)) + i\,\operatorname{intRoundDiv}(Y, N(b))$ yields $a = qb + r$ with $2 N(r) \le N(b)$ universally across positive, zero, and negative quadrants.

### `PC-3` — Projective Asymptote Closure of `HyperbolaDivisorPair`
- In `#009` `GeometricTopologies.lean`, `HyperbolaDivisorPair n` (`d * u = n`, `1 ≤ d ≤ u`) is confined to the first quadrant and breaks off at $+\infty$ along both coordinate axes.
- Lifting to homogeneous coordinates $[d : u : Z]$ on the smooth conic $d \cdot u = n Z^2$ closes both disconnected real hyperbola branches into a single smooth projective loop:
  - Chart 1 ($[m^2 : n : m]$): passes smoothly through $[0 : 1 : 0]$ at $m = 0$, flipping $(+d, +u)$ for $m > 0$ cleanly to $(-d, -u)$ for $m < 0$.
  - Chart 2 ($[1 : n s^2 : s]$): passes smoothly through $[1 : 0 : 0]$ at $s = 0$, returning from $(-d, -u)$ back to $(+d, +u)$.

### `PC-4` — 4-Branch Hyperbola Unification via `#146` Quarter-Turn Rotor (`i`-Rotation)
- Writing $z = x + i y$ on $\operatorname{Re}(z^2) = x^2 - y^2 = +n$, the `#146` quarter-turn unit orbit $\{1, i, -1, -i\}$ rotates the real hyperbola ($+n$, vertices $\pm\sqrt{n}$ representing $+T^2$) by $90^\circ$ onto the conjugate imaginary hyperbola ($\operatorname{Re}((iz)^2) = -n$, vertices $\pm i\sqrt{n}$ representing `#149` negative pseudosquares $-T^2$):
  $$\operatorname{Re}(z^2) = +n \;\xrightarrow{\times i}\; \operatorname{Re}((iz)^2) = -n \;\xrightarrow{\times i}\; \operatorname{Re}((-z)^2) = +n \;\xrightarrow{\times i}\; \operatorname{Re}((-iz)^2) = -n.$$

### `PC-5` — `#085` `bangZeroCircleSwitch`: Lemniscate & $\Omega = 2$ Circle-Pencil Laws
- Under `#085` `bangZeroCircleSwitch` $J_{\sqrt{n}}(z) = -n/z$ (totalized by $J_{\sqrt{n}}(0) = 0$ at `!0`):
  1. $J_{\sqrt{n}}$ swaps every interior LPF divisor $+d$ ($d \le \sqrt{n}$) with its negated exterior GPF cofactor $-u$ ($u \ge \sqrt{n}$) and fixes the imaginary pseudosquare poles $\pm i\sqrt{n}$.
  2. Applying $J_{\sqrt{n}}$ to the hyperbola $x^2 - y^2 = n$ produces the **Bernoulli lemniscate** pinched smoothly at `!0`:
     $$(U^2 + V^2)^2 = n (U^2 - V^2), \qquad w = U + i V = -\frac{n}{z}, \quad |w| \xrightarrow{|z| \to \infty} 0.$$
  3. Under the $\Omega = 2$ squaring map $w = z^2$ followed by reciprocal inversion $\zeta = 1/w = 1/z^2$, the entire hyperbola $\operatorname{Re}(z^2) = n$ maps onto the `#085`-type tangent circle through `!0`:
     $$\left|\zeta - \frac{1}{2n}\right| = \frac{1}{2n}.$$

### `PC-6` — Scaled Parity-Free Fermat Hyperbola
- Unscaled Fermat midpoint/gap coordinates $x = (u+d)/2$, $y = (u-d)/2$ fail whenever $d \not\equiv u \pmod 2$.
- Using the scaled 2-lattice identity
  $$(u + d)^2 - (u - d)^2 = 4n$$
  holds universally for **all** $n \ge 1$ and all divisor pairs $d \cdot u = n$ with zero parity holes.

### `PC-7` — Elliptic Circle ($r_4(n)$) vs. Hyperbolic Divisor ($\tau(n)$) Exact Dual Accounting
- On the same complex plane $z = x + i y$:
  - **Elliptic norm circle** $x^2 + y^2 = n$ counts the signed $\chi_{-4}$ divisor sum $r_4(n) = \sum_{d \mid n} \chi_{-4}(d)$ (with $4 r_4(n)$ full lattice points).
  - **Hyperbolic divisor curve** $x^2 - y^2 = n$ counts the unsigned divisor sum $\tau(n) = \sum_{d \mid n} 1$ (via scaled Fermat pairs).
- Across all $n \ge 1$:
  1. $0 \le r_4(n) \le \tau(n)$ always;
  2. $r_4(n) = \tau(n)$ if and only if every prime $p \mid n$ satisfies $p \equiv 1 \pmod 4$ (including $n = 1$);
  3. $r_4(n) = 0$ if and only if some inert prime $p \equiv 3 \pmod 4$ divides $n$ with odd valuation $v_p(n)$.

### `PC-8` — 2D Complex Divisor Hyperbola $\alpha \cdot \beta = \gamma$ & `T8_Gauss`
- Lifting `HyperbolaDivisorPair` to primary Gaussian integers $\gamma \in \mathbb{Z}[i]$ ($\operatorname{Re}(\gamma) > 0$, $\operatorname{Im}(\gamma) \ge 0$, modulo $\{1, -1, i, -i\}$):
  1. Every 2D primary divisor pair $(\alpha, \beta)$ with $\alpha \cdot \beta \sim \gamma$ projects cleanly to a 1D `HyperbolaDivisorPair (N(γ))` via $N(\alpha)\cdot N(\beta) = N(\gamma)$.
  2. Every composite primary $\gamma$ ($\Omega_G(\gamma) \ge 2$) admits a primary Gaussian prime divisor $\pi \mid \gamma$ inside the **2D Square Cutoff** $N(\pi)^2 \le N(\gamma)$ (zero CubeShell), paired via $J$-inversion with exterior cofactor $\beta = \operatorname{primary}(-\gamma / \pi)$ satisfying $N(\beta) \ge \sqrt{N(\gamma)}$.
  3. **2D Zero-Surplus Theorem (`T8_Gauss`):** Defining $\tau_G(\gamma)$ (count of primary divisors of $\gamma$) and $\omega_G(\gamma)$ (distinct primary prime divisors of $\gamma$),
     $$\Sigma_0^{\mathbb{Z}[i]}(\gamma) := \tau_G(\gamma) - 2 - \omega_G(\gamma) = 0 \;\Longleftrightarrow\; \Omega_G(\gamma) = 2.$$

---

## 2. Verified Step-1 Receipts & Formal Guardrails

All assertions below were verified by [verify_projective_circle_mobius_hyperbola.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ProjectiveCircle_MobiusCover_HyperbolaDual/verify_projective_circle_mobius_hyperbola.py) (`all_checks_ok: true`, see [verification_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ProjectiveCircle_MobiusCover_HyperbolaDual/verification_receipt.json)):

| Module | Scope Tested | Failures | Max Numeric Residual |
| :--- | :--- | :---: | :--- |
| **A (Projected Circle & Double Cover)** | `1,001` integers `[-500, 500]`; `1,959` reduced rationals `p/q`; `194,040` zero-`abs` Gaussian Euclidean division pairs `[-10,10]^2` | `0` | Unit circle `2.22e-16`, `Phi(-x)=conj`: `0.0`, `ProjRat`: `2.29e-16`, Double-cover monodromy: `1.20e-15`, `max(N(r)/N(b)) = 0.5` |
| **B (Hyperbola, Lemniscate & Gluing)** | All `7,781` divisor pairs for `1 ≤ n ≤ 2,000`; `7` curves `n ∈ {1,2,5,12,25,36,100}` | `0` | Scaled Fermat: `0` fails; LPF↔GPF swap: `0` fails; 4-branch `i`-rot: `5.46e-12`; Lemniscate: `5.46e-12`; `Ω=2` circle: `2.22e-16`; Projective conic: `0.0` |
| **C (Elliptic/Hyperbolic Dual & 2D Gauss)** | Rational dual `1 ≤ n ≤ 5,000`; `1,572` primary $\gamma$ (`2 ≤ N(γ) ≤ 2,000`, `514` at $\Omega_G = 2$) | `0` | `0 ≤ r_4(n) ≤ τ(n)` (`0` fails); `τ_G` enumeration (`0` fails); `T8_Gauss` (`0` fails); 2D Norm Proj (`0` fails); 2D Square Cutoff (`0` fails) |

### Logged Formal Guardrails
- **`PC-GUARD-1` (Non-Orientability & Order Loss on Raw Möbius Strip):** The Möbius transition $(\theta, \sigma) \mapsto (\theta + 2\pi, -\sigma)$ has Jacobian determinant `-1`, and projective wrap-around identifies $\Phi(+10^8) \approx \Phi(-10^8) \approx -1$ (gap `< 2e-8`), breaking both holomorphy and linear order on the raw quotient. Always execute complex analysis on the orientable double cover ($S^1$ / `#085` disk $|u| < 1$).
- **`PC-GUARD-2` (Norm-Fiber Non-Invariance of 2D Divisor Counts):** Same-norm primary Gaussian integers need NOT share the same 2D hyperbola divisor structure:
  - `N = 25`: `(3, 4)` and `(4, 3)` have `τ_G = 3, ω_G = 1, Ω_G = 2` (squares of split primes), whereas `(5, 0) = (2+i)(1+2i)` (up to unit) has `τ_G = 4, ω_G = 2, Ω_G = 2`;
  - `N = 50`: `(1, 7)` and `(7, 1)` have `τ_G = 6, ω_G = 2, Ω_G = 3`, whereas `(5, 5)` has `τ_G = 8, ω_G = 3, Ω_G = 3`.
  So the 2D complex divisor hyperbola strictly refines the 1D norm hyperbola.
- **`PC-GUARD-3` (Unscaled Fermat Parity Failure at `n ≡ 2 mod 4`):** Out of `7,781` divisor pairs in `[1, 2000]`, `3,879` (`49.8522%`) fail integrality of unscaled `(u+d)/2`, including **100%** of pairs across all `500` integers with `n ≡ 2 (mod 4)`. Always use `(u+d)^2 - (u-d)^2 = 4n` (`PC-6`).

---

## 3. Post-Teamwork Lean 4.36 Integration Blueprint (`LAW-4` / `LAW-5` Ready)

Once the active `/teamwork` run in `research/ComplexGammaAnchor_ImaginaryModSig/` completes and compiles cleanly, integrate `PC-1`–`PC-8` via two modular `< 650`-line files adhering strictly to `LAW-4` and `LAW-5`:

### File 1 — Pure-Discrete Core (`0` `ℝ`/`ℂ` Imports, `< 600` lines)
- **Target Path:** `RiemannHypothesis/Research/GaussHyperbolaAndZeroAbsEuclidCore.lean`
- **Public Imports:** `Topologies.Domains.SignedIntegerDomains`, `Topologies.GeometricTopologies`, `ExactSpecies.NativeOmegaV4_QuarterTurnRotor` (plus only discrete Mathlib integer/algebra imports — NO `Real`/`Complex`).
- **Key Declarations:**
  - `def intRoundDiv (x d : ℤ) : ℤ := (2 * x + d) / (2 * d)`
  - `theorem two_mul_abs_sub_intRoundDiv_le {x d : ℤ} (hd : 0 < d) : 2 * |x - intRoundDiv x d * d| ≤ d`
  - `theorem scaled_fermat_hyperbola_pair {n d u : ℕ} (h : d * u = n) : ((u + d : ℕ) : ℤ) ^ 2 - ((u - d : ℕ) : ℤ) ^ 2 = 4 * (n : ℤ)`
  - `theorem gauss_hyperbola_four_branch_rotation (z : GaussInt) (n : ℤ) : ...` (proving `((z*z).re = n)` flips cleanly to `(-n, +n, -n)` across `{1, gaussI, -1, -gaussI}`)
  - `structure GaussHyperbolaDivisorPair (γ : GaussInt)` (`α β : GaussInt`, `h_prod : α * β = γ`) + norm projection theorem `toNatHyperbolaDivisorPair : HyperbolaDivisorPair (gaussNorm γ)`
  - Weld directly to the `/teamwork` Gaussian Exact Species / `T8_Gauss` theorems once finalized.

### File 2 — Complex Projective Circle, Lemniscate & Gamma-Anchor Dual Bridge (`< 600` lines)
- **Target Path:** `RiemannHypothesis/Research/ProjectiveCircleHyperbolaDualBridge.lean`
- **Public Imports:** `RiemannHypothesis.Research.GaussHyperbolaAndZeroAbsEuclidCore`, `Operations.ReciprocityRules.ComplexReciprocalRules`, `RiemannHypothesis.Research.ProjRatHemisphereBridge` (plus the `/teamwork` Complex Gamma Anchor module).
- **Key Declarations:**
  - `noncomputable def cayleyProjCircle (x : ℝ) : ℂ := (1 + Complex.I * x) / (1 - Complex.I * x)`
  - `theorem cayleyProjCircle_norm_and_sign_flip (x : ℝ) : ‖cayleyProjCircle x‖ = 1 ∧ cayleyProjCircle (-x) = starRingEnd ℂ (cayleyProjCircle x)`
  - `theorem bangZeroCircleSwitch_hyperbola_lemniscate {n : ℝ} {z : ℂ} (hz : z ≠ 0) (hhyp : (z * z).re = n) : ...` (`(U^2 + V^2)^2 = n * (U^2 - V^2)` for `w = bangZeroCircleSwitch √n z`)
  - `theorem omega2_sq_inversion_circle_through_zero {n : ℝ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) (hhyp : (z * z).re = n) : ‖(1 / (z * z)) - ((1 / (2 * n) : ℝ) : ℂ)‖ = 1 / (2 * n)`
  - `theorem projective_hyperbola_conic_charts (n : ℝ) (m : ℝ) : (m ^ 2) * n = n * m ^ 2 ∧ 1 * (n * m ^ 2) = n * m ^ 2` (smooth homogeneous `[m^2 : n : m]` and `[1 : n*s^2 : s]` closure across `[0:1:0]` and `[1:0:0]`).

### Serial Verification Commands (Run ONLY After Active `/teamwork` Build Finishes)
1. `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem env lean -D warningAsError=true ExactFlickerTheorem/RiemannHypothesis/Research/GaussHyperbolaAndZeroAbsEuclidCore.lean`
2. `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem env lean -D warningAsError=true ExactFlickerTheorem/RiemannHypothesis/Research/ProjectiveCircleHyperbolaDualBridge.lean`
3. One-shot `#print axioms` check via `lake env lean --stdin` confirming `{propext, Classical.choice, Quot.sound}` only.
4. `python3 -B ExactFlickerTheorem/Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py --strict-mathlib --audit-research` confirming `passed=True` and zero `LAW-4` / `LAW-5` regressions.
