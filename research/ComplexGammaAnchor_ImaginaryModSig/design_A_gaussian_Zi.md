# Design Team A: 2D Gaussian $\mathbb{Z}[i]$ ($D = 4$, 4-Unit Quarter-Turn Disk)

- **Deliverable 1 (Executable Probe):** [`probe_A_gaussian_Zi.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ComplexGammaAnchor_ImaginaryModSig/probe_A_gaussian_Zi.py)
- **Deliverable 2 (Design Specification):** [`design_A_gaussian_Zi.md`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ComplexGammaAnchor_ImaginaryModSig/design_A_gaussian_Zi.md)
- **Audit Baseline:** [`01_connector_audit.md`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ComplexGammaAnchor_ImaginaryModSig/01_connector_audit.md)

---

## 1. Gaussian Modular Signature (`GaussQRSignature`) & Canonical Quarter-Turn Primary Representative

### 1.1 Lifting `#130` `SignedQRSignature` (`GUARD-44` + `!0`) to `#129` `GaussInt`
In `#129` (`Topologies.Domains.SignedIntegerDomains`), Gaussian integers are represented purely discretely by `GaussInt := ⟨re : ℤ, im : ℤ⟩` with conjugation `gaussConj z = ⟨z.re, -z.im⟩` and squared norm `gaussNormSq z = z.re^2 + z.im^2` (`gaussNormSq (a * b) = gaussNormSq a * gaussNormSq b`).

We extend `#130` `SignedQRSignature` (`Topologies.SignedModularSignatures`) to `GaussQRSignature`:
- **Structure:** `GaussQRSignature (β : GaussInt)` stores `(quotient : GaussInt, remainder : GaussInt)`.
- **`!0` Totalization:** If `β = ⟨0, 0⟩` (`N(β) = 0`), return `(⟨0, 0⟩, ⟨0, 0⟩)` — matching `signedQRSignatureOf_bangZero_modulus`.
- **Canonical Half-Open Rotated Voronoi Euclidean Division (`β ≠ 0`):**
  Let $D = N(\beta) = \beta.\mathrm{re}^2 + \beta.\mathrm{im}^2 \ge 1$, and form the exact integer numerator pair
  $$U + i V := \alpha \cdot \overline{\beta}, \qquad U = \alpha.\mathrm{re}\,\beta.\mathrm{re} + \alpha.\mathrm{im}\,\beta.\mathrm{im},\quad V = \alpha.\mathrm{im}\,\beta.\mathrm{re} - \alpha.\mathrm{re}\,\beta.\mathrm{im}.$$
  Define the pure-integer half-open rounding operator (`[-1/2, 1/2)`):
  $$\mathrm{roundHalfOpenZ}(X, D) := \left\lfloor \frac{2X + D}{2D} \right\rfloor \in \mathbb{Z},$$
  which uniquely satisfies $-D \le 2(X - q_X D) < D$ for all $X \in \mathbb{Z},\, D \in \mathbb{Z}_{>0}$. Setting
  $$q := \langle \mathrm{roundHalfOpenZ}(U, D),\; \mathrm{roundHalfOpenZ}(V, D) \rangle, \qquad r := \alpha - q \cdot \beta$$
  yields three pure-`ℤ` theorems with zero `ℝ`/`ℂ`:
  1. **Exact Reconstruction (`GUARD-44`):** $q \cdot \beta + r = \alpha$ for all $\beta \neq 0$.
  2. **Norm-Euclidean Bound:** Since $N(r) D = N(r \overline{\beta}) = (U - q_{\mathrm{re}} D)^2 + (V - q_{\mathrm{im}} D)^2$ and $|2(U - q_{\mathrm{re}} D)| \le D$, $|2(V - q_{\mathrm{im}} D)| \le D$, multiplying by $4$ gives $4 N(r) D \le D^2 + D^2 = 2 D^2$, hence
     $$2\, N(r) \le N(\beta) \qquad \Bigl(N(r) \le \tfrac{1}{2} N(\beta)\Bigr).$$
  3. **Disjoint Voronoi Uniqueness & Exact Dual-Clock Projection ($\pi^2 \to \pi$):**
     Because $\mathbb{Z}^2 + [-\tfrac{1}{2}, \tfrac{1}{2})^2$ tiles $\mathbb{R}^2$ disjointly, $(q, r)$ is the **unique** pair with $\alpha = q\beta + r$ and $r \overline{\beta}$ inside the half-open box $[-D/2, D/2)^2$. Consequently, for any $\pi \neq 0$, setting $(q_2, r_2) = \mathrm{gaussQR}(\alpha, \pi^2)$, $(q', r') = \mathrm{gaussQR}(r_2, \pi)$, and $(q_1, r_1) = \mathrm{gaussQR}(\alpha, \pi)$ forces
     $$\alpha = (q_2 \pi + q') \pi + r' \quad \text{with } r'\overline{\pi} \text{ in } [-N(\pi)/2, N(\pi)/2)^2 \implies q_1 = q_2 \pi + q' \;\land\; r_1 = r'.$$
     This lifts `#130` `second_clock_projects_to_first_clock` identically to $\mathbb{Z}[i]$ with **zero boundary tie-drift**. Moreover, pure `SQ-A` squares $\pi^2$ up to units are isolated by $r_2 = 0 \land N(q_2) = 1$, lifting `pure_sqa_iff_r2_zero_and_natAbs_q2_eq_one` (`|Q_2|_{\mathbb{Z}} = 1 \mapsto N(q_2) = 1`).

### 1.2 Canonical First-Quadrant Primary Representative mod $\{\pm 1, \pm i\}$ (`#146`)
The unit group $\mathbb{Z}[i]^\times = \{1, i, -1, -i\} = \{\mathrm{omegaQuarterTurnRotor}(m) : m \in \{0,1,2,3\}\}$ (`#146`) partitions $\mathbb{Z}[i] \setminus \{0\}$ into four disjoint quadrants. Every nonzero $\alpha \in \mathbb{Z}[i]$ has a **unique** unit $u \in \mathbb{Z}[i]^\times$ and **unique primary representative** $\alpha_1 \in Q_1 := \{z \in \mathbb{Z}[i] : z.\mathrm{re} > 0 \land z.\mathrm{im} \ge 0\}$ with $\alpha = u \cdot \alpha_1$:
- $\alpha.\mathrm{re} > 0, \alpha.\mathrm{im} \ge 0 \implies u = 1,\, \alpha_1 = \alpha$;
- $\alpha.\mathrm{re} \le 0, \alpha.\mathrm{im} > 0 \implies u = i,\, \alpha_1 = (-i)\alpha = (\alpha.\mathrm{im}, -\alpha.\mathrm{re})$;
- $\alpha.\mathrm{re} < 0, \alpha.\mathrm{im} \le 0 \implies u = -1,\, \alpha_1 = -\alpha$;
- $\alpha.\mathrm{re} \ge 0, \alpha.\mathrm{im} < 0 \implies u = -i,\, \alpha_1 = i\alpha = (-\alpha.\mathrm{im}, \alpha.\mathrm{re})$.

If $\alpha_1, \beta_1 \in Q_1$, then $\arg(\alpha_1 \beta_1) \in [0, \pi)$ lies in Quadrant I or II, so primary normalization on multiplication carries a single quarter-turn bit $u(\alpha_1, \beta_1) \in \{1, i\}$ (e.g. $(1+i)^2 = i \cdot 2$ and $(1+2i)(2+i) = 5 = 1 \cdot 5$).

---

## 2. `#012` `T6`–`T8` Zero-Surplus Lift & the $\Omega_G = 2$ Hinge

For primary $\alpha \in Q_1$ with $N(\alpha) \ge 2$, define the primary proper divisor zero-sets (via `gaussQR α δ .remainder = 0`):
$$\mathrm{properFMS}_G(\alpha) := \{\delta \in Q_1 : 1 < N(\delta) < N(\alpha) \land \delta \mid \alpha\},$$
$$\mathrm{properPMS}_G(\alpha) := \{\pi \in \mathrm{properFMS}_G(\alpha) : \mathrm{GaussPrime}(\pi)\},$$
$$\mathrm{compositeZeroFiber}_G(\alpha) := \mathrm{properFMS}_G(\alpha) \setminus \mathrm{properPMS}_G(\alpha), \qquad \Sigma_0^{\mathbb{Z}[i]}(\alpha) := |\mathrm{properFMS}_G(\alpha)| - |\mathrm{properPMS}_G(\alpha)|.$$

Let $\tau_G(\alpha) = \#\{\delta \in Q_1 : \delta \mid \alpha\}$, $\omega_G(\alpha) = \#\{\pi \in Q_1 : \mathrm{GaussPrime}(\pi) \land \pi \mid \alpha\}$, and $\Omega_G(\alpha) = \sum_{\pi \mid \alpha} v_\pi(\alpha)$ (UFD prime multiplicity over $Q_1$). Then `#011` `T7` and `#012` `T6`, `T8` lift verbatim:
1. **`T7_G`:** Because $1$ and $\alpha$ are the sole primary divisors outside $1 < N(\delta) < N(\alpha)$,
   $$|\mathrm{properFMS}_G(\alpha)| + 2 = \tau_G(\alpha), \qquad \mathrm{properFMS}_G(\alpha) = \emptyset \iff \mathrm{GaussPrime}(\alpha).$$
2. **`T6_G`:** For composite $\alpha \in Q_1$ ($N(\alpha) \ge 2$, $\neg\mathrm{GaussPrime}(\alpha)$), every primary prime factor $\pi \mid \alpha$ satisfies $1 < N(\pi) < N(\alpha)$, so $|\mathrm{properPMS}_G(\alpha)| = \omega_G(\alpha)$ and
   $$\Sigma_0^{\mathbb{Z}[i]}(\alpha) = |\mathrm{compositeZeroFiber}_G(\alpha)|, \qquad \Sigma_0^{\mathbb{Z}[i]}(\alpha) + 2 + \omega_G(\alpha) = \tau_G(\alpha).$$
3. **`T8_G` ($\Omega_G = 2$ Hinge):** For composite $\alpha \in Q_1$, $\Omega_G(\alpha) \ge 2$:
   - If $\Omega_G(\alpha) = 2$, then either $\alpha = \mathrm{primary}(\pi^2)$ ($\omega_G = 1, \tau_G = 3, \Sigma_0^{\mathbb{Z}[i]} = 0$) or $\alpha = \mathrm{primary}(\pi_1 \pi_2)$ with $\pi_1 \neq \pi_2$ ($\omega_G = 2, \tau_G = 4, \Sigma_0^{\mathbb{Z}[i]} = 0$).
   - If $\Omega_G(\alpha) \ge 3$, factoring out any two primary primes leaves a nontrivial cofactor, so $\delta = \mathrm{primary}(\pi_1 \pi_2) \in \mathrm{compositeZeroFiber}_G(\alpha)$ and $\Sigma_0^{\mathbb{Z}[i]}(\alpha) \ge 1$.
   - Hence **$\Sigma_0^{\mathbb{Z}[i]}(\alpha) = 0 \iff \Omega_G(\alpha) = 2$** (verified across all `394` primary $\alpha$ with $2 \le N(\alpha) \le 500$, hitting `135` exact $\Omega_G = 2$ states).

### How Rational Integers Cross the $\Omega_G = 2$ Hinge
| Rational Class | Rational $\Omega_{\mathbb{Z}}$ | $\mathbb{Z}[i]$ Primary Factorization | $\Omega_G$ | $\omega_G$ | $\Sigma_0^{\mathbb{Z}[i]}$ | Hinge Crossing Behavior |
|---|---:|---|---:|---:|---:|---|
| Split prime $p \equiv 1 \pmod 4$ | `1` | $p = \pi \overline{\pi}$ (e.g. $5 = (1+2i)(2+i)$) | **`2`** | `2` | **`0`** | Enters $\Omega_G = 2$ from $\Omega_{\mathbb{Z}} = 1$ (`P_B`, $k=2$) |
| Ramified prime $2$ | `1` | $2 = (-i)(1+i)^2$ (primary $(1+i)^2$, unit $-i$) | **`2`** | `1` | **`0`** | Enters $\Omega_G = 2$ from $\Omega_{\mathbb{Z}} = 1$ (`SQ_A`, $j=B=1$) |
| Inert prime $q \equiv 3 \pmod 4$ | `1` | $q = q + 0i$ (norm $q^2$) | **`1`** | `1` | `0` (`FMS=∅`) | Stays Gaussian prime (`P_A`, $k=1$) |
| Inert semiprime $q_1 q_2$ ($3\cdot 3, 3\cdot 7$) | `2` | $q_1 \cdot q_2$ | **`2`** | `1` or `2` | **`0`** | Remains on $\Omega_G = 2$ hinge (`SQ_A` or `P_B`) |
| Mixed semiprime $2q$ or $pq$ ($2\cdot 3, 5\cdot 3$) | `2` | $(-i)(1+i)^2 q$ or $\pi\overline{\pi} q$ | **`3`** | `2` or `3` | `2` or `3` | Crosses to $\Omega_G = 3$ (`P_SQ` or `P_B(k=3)`) |
| Split semiprime $p_1 p_2$ ($5 \cdot 13$) | `2` | $\pi_1 \overline{\pi_1} \pi_2 \overline{\pi_2}$ | **`4`** | `4` | `> 0` (`9`) | Crosses to $\Omega_G = 4$ (`P_B(k=4)`) |

---

## 3. 14 Gaussian Exact Species, Square Cutoff, & Catalan's Constant $G$

### 3.1 14 Gaussian Exact Species `(k, j, ℓ, s, B)` with Square Cutoff ONLY
For every primary $\alpha \in Q_1$ ($N(\alpha) \ge 1$), unique UFD factorization $\alpha = u \prod_{\pi \in S_G(\alpha)} \pi^{e_\pi}$ feeds the exact `#021` `PrimeExDefinitions` registers `(linExp, sqExp, cbExp, sqInd, sharedInd)` per primary prime $\pi$:
$$k = \sum_{\pi} \mathrm{linExp}(e_\pi), \quad j = \sum_{\pi} \mathrm{sqInd}(e_\pi), \quad \ell = \sum_{\pi} \mathrm{cbExp}(e_\pi), \quad s = \sum_{\pi} \mathrm{sharedInd}(e_\pi), \quad B = \sum_{\pi} \mathrm{sqExp}(e_\pi),$$
satisfying $k + (j - s) + \ell = \omega_G(\alpha)$ and $k + 2B + 3\ell = \Omega_G(\alpha)$. Passing $(k, j, \ell, s, B)$ into `#023` `classify5Tuple` partitions $Q_1$ into the **14 Gaussian Exact Species** (`UNIT`, `P_A`, `P_B`, `SQ_A`, `SQ_B`, `SQ_SQ`, `C_A`, `SQ_A_C_A`, `SQ_B_C_A`, `C_C`, `P_SQ`, `P_C`, `SQ_C`, `P_SQ_C`).

- **Square Cutoff ONLY ($N(\pi) \le \lfloor\sqrt{N(\alpha)}\rfloor$):** A primary $\alpha$ with $N(\alpha) \ge 2$ is Gaussian prime (`P_A`) **iff** no primary $\delta$ with $2 \le N(\delta) \le \lfloor\sqrt{N(\alpha)}\rfloor$ divides $\alpha$ (zero CubeShell proxy!). For rough $\alpha$ with all $N(\pi) > M$ below the cubic norm horizon $N(\alpha) < M^3$, composite rough elements collapse **100%** onto `SQ_A ⊔ P_B(k=2)` ($\Omega_G = 2$), matching `sub_cubic_rough_composite_pure_group1_or_group2a`.
- **`H_P * H_Q` Decoupling & `e = 1` Squarefree Conservation:** For local Euler weights $z_\pi = N(\pi)^{-s}$ ($\operatorname{Re}(s) > 1$), setting $P_\pi = z_\pi$ ($e=1$ linear spine), $Q_\pi = \sum_{b \ge 1} z_\pi^{2b}$ (even-square spine), and $C_\pi = z_\pi^3 + \sum_{b \ge 1} z_\pi^{2b+3} = P_\pi Q_\pi$ satisfies `#023` `master_fourteen_species_partition_and_HP_HQ_decoupling`:
  $$H_{PQC}(s) = \prod_{\pi \in Q_1\text{-primes}} (1 + P_\pi + Q_\pi + C_\pi) = \prod_\pi (1 + P_\pi)(1 + Q_\pi) = H_P(s) \cdot H_Q(s),$$
  where `e = 1` squarefree conservation (`linExp(e) = 1 ↔ e = 1`, `eft_logFree_euler_reconstitution`) splits $\zeta_{\mathbb{Q}(i)}(s) = H_{PQC}(s)$ into:
  $$H_P(s) = \prod_\pi \bigl(1 + N(\pi)^{-s}\bigr) = \frac{\zeta_{\mathbb{Q}(i)}(s)}{\zeta_{\mathbb{Q}(i)}(2s)}, \qquad H_Q(s) = \prod_\pi \frac{1}{1 - N(\pi)^{-2s}} = \zeta_{\mathbb{Q}(i)}(2s).$$

### 3.2 Exact Norm-Fiber Count $r_4(n)$ & Catalan's Constant $G$
By prime splitting in $\mathbb{Z}[i]$ ($p=2$ ramifies with $N(1+i)=2$; $p\equiv 1 \pmod 4$ splits into two primary primes of norm $p$; $q\equiv 3 \pmod 4$ stays inert of norm $q^2$), the Dedekind zeta Euler product matches $\zeta(s)\, L(s, \chi_{-4})$ identically:
$$\zeta_{\mathbb{Q}(i)}(s) = \sum_{\alpha \in Q_1} N(\alpha)^{-s} = \sum_{n=1}^\infty r_4(n)\, n^{-s} = \zeta(s) \sum_{m=1}^\infty \chi_{-4}(m)\, m^{-s}, \qquad r_4(n) = \#\{\alpha \in Q_1 : N(\alpha) = n\} = \sum_{d \mid n} \chi_{-4}(d),$$
where $\chi_{-4}$ is `#129` `chi4Int`, and the full lattice count is $R_2(n) = 4\, r_4(n)$ for all $n \ge 1$. At $s = 2$:
$$\zeta(2) = \frac{\pi^2}{6}, \qquad L(2, \chi_{-4}) = \sum_{k=0}^\infty \frac{(-1)^k}{(2k+1)^2} = G \approx 0.9159655942\dots \implies \frac{1}{\zeta_{\mathbb{Q}(i)}(2)} = \frac{1}{H_Q(1)} = \frac{6}{\pi^2 G} \approx 0.6637008046,$$
which is simultaneously the **exact asymptotic density of $e = 1$ squarefree primary Gaussian integers** (and gives quadrant squarefree density $\frac{\pi}{4} \cdot \frac{6}{\pi^2 G} = \frac{3}{2\pi G}$).

---

## 4. Flattened Disk Projection (`#146`, `#139`, `#085`) & Pure-Discrete `LAW-4` Boundary

| Layer | Declarations / Objects | Role in 2D Gaussian Design | `LAW-4` Status |
|---|---|---|---|
| **Discrete Lattice & Signatures** | `#129` `GaussInt`, `chi4Int`; `#130` lift `GaussQRSignature`; `#012` lift `Σ_0^{ℤ[i]}` | Exact `α = q β + r` with $2 N(r) \le N(\beta)$, dual-clock $\pi^2 \to \pi$, $\Omega_G = 2$ hinge | **Pure Discrete** (`0` `ℝ`/`ℂ`) |
| **Quarter-Turn & Pseudoprime Offset** | `#146` `omegaQuarterTurnRotor`; `#139` `GaussCanonicalRSC` (`rSpine, cPhase : ℤ`, `sAmp : GaussInt`) | Maps $\Omega_G(\alpha) \bmod 4 \mapsto i^{\Omega_G}$, primary unit carry, and negative squares $-T^2 = 1\cdot(\pm iT)^2\cdot 1^3$ (`χ₄ = -1`, `11 mod 12`) | **Pure Discrete** (`0` `ℝ`/`ℂ`) |
| **Gaussian Exact Species** | `#021` `PrimeExDefinitions`; `#023` `ExactSpecies14`; `sub_cubic_rough...` | 14-class partition on $Q_1$, Square Cutoff $N(\pi)\le\sqrt{N(\alpha)}$, $H_P H_Q$ decoupling | **Pure Discrete** (`0` `ℝ`/`ℂ`) |
| **Flattened Quotient & Möbius Disk** | `#015` `gaussIntToComplex`, `signedComplexGridEmbed`; `#085` `mobiusUnitDiskU`, `hilbert90GridUnit`, `kRootTowerGridLift` | Embeds remainder cell $r/\beta$ inside the open disk $|z| \le 1/\sqrt{2} < 1$, maps $(t, r) \in \mathbb{Z}^2$ via $\overline{\beta}/\beta \in S^1$ onto the `k`-root line $\operatorname{Re}(s) = \frac{1}{2k}$, and maps $\operatorname{Re}(s) > \frac{1}{2}$ to $|u(s)| < 1$ | **Quarantined `ℝ`/`ℂ`** (`RiemannHypothesis/Research/` or `ComplexBridge/`) |
| **Complex Gamma Anchor** | `#122` generalization $\Theta_{\mathbb{Z}[i]}(A)$, $\Xi_{\mathbb{Z}[i]}(s; A)$ ($\operatorname{Re}(A) > 0$) | Complex anchor split, single-valued modular inversion $\Theta_{\mathbb{Z}[i]}(1/A) = A\Theta_{\mathbb{Z}[i]}(A)$ | **Quarantined `ℝ`/`ℂ`** (`RiemannHypothesis/Research/`) |

---

## 5. Complex Gamma Anchor ($\operatorname{Re}(A) > 0$): Full-$\Gamma(s)$, Zero-Branch-Cut Theta & Split Invariance

### 5.1 Branch-Cut-Free Modular Inversion on $\operatorname{Re}(A) > 0$
For complex $A \in \mathbb{C}$ with $\operatorname{Re}(A) > 0$, define the 2D Gaussian lattice theta series and primary exponential wave:
$$\Theta_{\mathbb{Z}[i]}(A) := \sum_{(m,n)\in\mathbb{Z}^2} e^{-\pi A (m^2 + n^2)} = \theta(A)^2 = 1 + 4 \sum_{k=1}^\infty r_4(k)\, e^{-\pi A k} = 1 + 4\, W_{\mathbb{Z}[i]}(A).$$
Because $\operatorname{Re}(A) > 0 \iff \operatorname{Re}(1/A) = \operatorname{Re}(A)/|A|^2 > 0$, both sides are holomorphic on the open right half-plane $\mathbb{H}_R = \{\operatorname{Re}(A) > 0\}$. Squaring the 1D Jacobi inversion $\theta(1/A) = \sqrt{A}\,\theta(A)$ eliminates the square root completely, giving the **exact, branch-cut-free** modular inversion:
$$\Theta_{\mathbb{Z}[i]}(1/A) = A\, \Theta_{\mathbb{Z}[i]}(A), \qquad W_{\mathbb{Z}[i]}(1/A) = A\, W_{\mathbb{Z}[i]}(A) + \frac{A - 1}{4} \qquad (\forall A \in \mathbb{C},\; \operatorname{Re}(A) > 0).$$

### 5.2 Full Complex Factorial $\Gamma(s)$ Split-Anchor Representation
Because $N(\alpha) = m^2 + n^2$ is already quadratic, the Mellin transform of $W_{\mathbb{Z}[i]}(t)$ yields **full $\Gamma(s)$ directly** (no $s/2$, no Legendre duplication!):
$$\int_0^\infty t^{s-1} W_{\mathbb{Z}[i]}(t)\, dt = \sum_{k=1}^\infty r_4(k) (\pi k)^{-s} \Gamma(s) = \pi^{-s} \Gamma(s)\, \zeta_{\mathbb{Q}(i)}(s) \qquad (\operatorname{Re}(s) > 1).$$
Deforming $(0, \infty)$ through any complex anchor $A$ ($\operatorname{Re}(A) > 0$) via $t = A e^u$ ($u \in [0, \infty)$) on $[A, \infty)$ and $t = A e^{-u}$ followed by $W_{\mathbb{Z}[i]}(e^u / A)$ inversion on $[0, A]$ produces the globally meromorphic (holomorphic except simple poles at $s = 0, 1$) **Complex-Anchored $\Xi_{\mathbb{Z}[i]}(s; A)$**:
$$\Xi_{\mathbb{Z}[i]}(s; A) := \int_A^\infty t^{s-1} W_{\mathbb{Z}[i]}(t)\, dt + \int_{1/A}^\infty u^{(1-s)-1} W_{\mathbb{Z}[i]}(u)\, du - \frac{1}{4}\left(\frac{A^s}{s} + \frac{A^{s-1}}{1 - s}\right),$$
or equivalently along the branch-cut-free radial ray $\tau = e^u$ ($u \in [0, \infty)$, principal $\log A$ with $|\arg A| < \pi/2$):
$$\Xi_{\mathbb{Z}[i]}(s; A) = A^s \int_0^\infty e^{s u} W_{\mathbb{Z}[i]}(A e^u)\, du + A^{s-1} \int_0^\infty e^{(1-s) u} W_{\mathbb{Z}[i]}\!\left(\frac{e^u}{A}\right) du - \frac{1}{4}\left(\frac{A^s}{s} + \frac{A^{s-1}}{1 - s}\right).$$
*(Note on $4 r_4$ normalization: using $W_{\mathbb{Z}[i]} = \frac{1}{4}(\Theta_{\mathbb{Z}[i]} - 1)$ gives $\Xi_{\mathbb{Z}[i]}(s; A) = \pi^{-s} \Gamma(s)\zeta_{\mathbb{Q}(i)}(s)$ with pole $-\frac{1}{4}\bigl(\frac{A^s}{s} + \frac{A^{s-1}}{1-s}\bigr)$ and $\Xi(2) = \frac{G}{6}$; using $4 W_{\mathbb{Z}[i]} = \Theta_{\mathbb{Z}[i]} - 1$ over all $\mathbb{Z}^2 \setminus \{0\}$ multiplies everything by $4$ and removes the $\frac{1}{4}$ factor.)*

Notice the **exact `(s, A) ↔ (1 - s, 1/A)` duality** and **exact $\partial_A \Xi_{\mathbb{Z}[i]}(s; A) \equiv 0$ invariance**:
- Replacing $(s, A) \mapsto (1-s, 1/A)$ swaps the two integrals and maps $(1/A)^{1-s}/(1-s) + (1/A)^{-s}/s = A^{s-1}/(1-s) + A^s/s$, preserving $\Xi_{\mathbb{Z}[i]}(1-s; 1/A) = \Xi_{\mathbb{Z}[i]}(s; A)$ identically.
- Differentiating with respect to $A$:
  $$\frac{\partial \Xi_{\mathbb{Z}[i]}}{\partial A} = -A^{s-1} W_{\mathbb{Z}[i]}(A) + A^{s-2} W_{\mathbb{Z}[i]}(1/A) - \frac{1}{4}\left(A^{s-1} - A^{s-2}\right) = A^{s-2}\!\left[W_{\mathbb{Z}[i]}(1/A) - A W_{\mathbb{Z}[i]}(A) - \frac{A - 1}{4}\right] \equiv 0!$$

---

## 6. Verified Numerical Receipt & Formal Guardrails

### 6.1 Exact Stdout Receipt (`python3 -B probe_A_gaussian_Zi.py`)
```text
==============================================================================
DESIGN TEAM A PROBE: 2D GAUSSIAN Z[i] (D=4), OMEGA=2 HINGE & COMPLEX ANCHOR
==============================================================================
[PASS 1] GaussQRSignature & Dual-Clock (pi^2 -> pi) verified across 169 pairs (incl. beta=0, negatives, unit edges).
[PASS 2] #012 T6-T8 Zero-Surplus Lift verified for all 394 primary Z[i] with 2 <= N(alpha) <= 500 (135 at Omega_G = 2).
  Rational primes & semiprimes across the Omega_G = 2 hinge:
    n= 2 (ramified p=2          ): Omega_G=2, omega_G=1, Sigma_0= 0 | (1+1i)^2
    n= 5 (split p=5 (1 mod 4)   ): Omega_G=2, omega_G=2, Sigma_0= 0 | (1+2i) * (2+1i)
    n=13 (split p=13 (1 mod 4)  ): Omega_G=2, omega_G=2, Sigma_0= 0 | (2+3i) * (3+2i)
    n= 3 (inert q=3 (3 mod 4)   ): Omega_G=1, omega_G=1, Sigma_0= 0 | 3
    n= 7 (inert q=7 (3 mod 4)   ): Omega_G=1, omega_G=1, Sigma_0= 0 | 7
    n= 9 (inert^2 3*3           ): Omega_G=2, omega_G=1, Sigma_0= 0 | 3^2
    n=21 (inert*inert 3*7       ): Omega_G=2, omega_G=2, Sigma_0= 0 | 3 * 7
    n= 6 (ramified*inert 2*3    ): Omega_G=3, omega_G=2, Sigma_0= 2 | (1+1i)^2 * 3
    n=15 (split*inert 5*3       ): Omega_G=3, omega_G=3, Sigma_0= 3 | (1+2i) * (2+1i) * 3
    n=65 (split*split 5*13      ): Omega_G=4, omega_G=4, Sigma_0>0  | (1+2i) * (2+1i) * (2+3i) * (3+2i)
[PASS 3a] 14 Gaussian Exact Species partition 395 primary Z[i] (1 <= N <= 500); 36 rough composites (N(pi)>8, N<512) collapse 100% onto {SQ_A, P_B} (Omega_G=2).
  Species counts (N <= 500): C_A:3, P_A:93, P_B:167, P_C:28, P_SQ:81, SQ_A:8, SQ_A_C_A:1, SQ_B:3, SQ_B_C_A:1, SQ_C:4, SQ_SQ:5, UNIT:1
[PASS 3b] Norm-fiber count #{primary : N=n} == r_4(n) exact for ALL 1 <= n <= 500.
  Catalan G (50-digit) = 0.91596559417721901505460351...
  1/zeta_{Q(i)}(2) = 6/(pi^2 G) = 0.6637008046; Euler prod (N(pi)<=5000) = 0.6637147772 (err=1.40e-05)
  Squarefree primary Z[i] (1 <= N <= 500): 261/395 = 0.660759 vs 6/(pi^2 G) = 0.663701
[PASS 4a] Modular inversion Theta_{Z[i]}(1/A) = A * Theta_{Z[i]}(A) verified across 5 complex anchors (max_err = 3.72e-16).
  s = (2+0j): Xi = +1.526609323629e-01 +0.000000000000e+00j | anchor_drift = 1.24e-16 | FE_err = 6.83e-17
  s = (0.5+14.134725141734693j): Xi = +2.168404344971e-18 +0.000000000000e+00j | anchor_drift = 6.72e-14 | FE_err = 2.17e-18
  s = (0.5+6.020948904697597j): Xi = -2.602085213965e-18 +0.000000000000e+00j | anchor_drift = 6.96e-16 | FE_err = 2.60e-18
  s = (0.7+3.2j): Xi = -7.505181560755e-03 -2.060706683542e-03j | anchor_drift = 2.97e-16 | FE_err = 1.59e-17
[PASS 4b] Exact s=2 check: |Xi_{Z[i]}(2; 0.7+0.5i) - G/6| = 6.83e-17; max anchor drift = 6.72e-14, max FE err = 6.83e-17.
------------------------------------------------------------------------------
HONEST FALSIFICATION PROBES (Boundary Failures & Formal Guardrails):
  [Falsification 5a] Imaginary-axis cusp blowup as Re(A) -> 0^+ at A = eps + 2i:
    eps=0.500: |Theta_{Z[i]}(eps+2i)| =     2.0150  (eps * |Theta| = 1.007484, exact limit = 1.0)
    eps=0.100: |Theta_{Z[i]}(eps+2i)| =    10.0000  (eps * |Theta| = 1.000000, exact limit = 1.0)
    eps=0.020: |Theta_{Z[i]}(eps+2i)| =    50.0000  (eps * |Theta| = 1.000000, exact limit = 1.0)
    eps=0.005: |Theta_{Z[i]}(eps+2i)| =   200.0000  (eps * |Theta| = 1.000000, exact limit = 1.0)
  [Falsification 5b] High-t phase-steering at s = 0.5 + i*t (A=1.0 vs arg(A)=+0.42/+0.45*pi vs -0.42*pi):
    t= 10.0: |Xi(g1)|=1.466e-07 | steer_rel_diff=1.17e-14 | A=1_rel_err=3.51e-11 | bad_rel_err=1.61e-04
    t= 18.0: |Xi(g1)|=1.035e-12 | steer_rel_diff=1.17e-14 | A=1_rel_err=2.34e-06 | bad_rel_err=2.52e+06
    t= 30.0: |Xi(g1)|=2.699e-21 | steer_rel_diff=4.76e-13 | A=1_rel_err=8.13e+01 | bad_rel_err=9.56e+21
    t= 45.0: |Xi(g1)|=5.307e-31 | steer_rel_diff=1.74e-13 | A=1_rel_err=1.25e+12 | bad_rel_err=1.88e+39
==============================================================================
ALL DESIGN TEAM A PROBES COMPLETED CLEANLY.
```

### 6.2 Formal Guardrails Recorded From Falsification
- **`CGA-GUARD-A1` (Strict $\operatorname{Re}(A) > 0$ Domain Lock):** At the imaginary boundary $A = \epsilon + 2i$, $e^{-2\pi i (m^2 + n^2)} \equiv 1$ causes cusp blowup $\Theta_{\mathbb{Z}[i]}(\epsilon + 2i) \sim 1/\epsilon$ (`200.0` at $\epsilon = 0.005$), and $W_{\mathbb{Z}[i]}(iy)$ diverges on $\operatorname{Re}(A) = 0$. Moreover, $\operatorname{Re}(1/A) = \operatorname{Re}(A)/|A|^2$ forces series cutoff $k_{\max} = \Omega(|A|^2 / \operatorname{Re}(A))$. Every Lean 4.36 theorem on $\Theta_{\mathbb{Z}[i]}(A)$ and $\Xi_{\mathbb{Z}[i]}(s; A)$ must require `0 < A.re` unconditionally.
- **`CGA-GUARD-A2` (High-$t$ Phase-Steering & `A = 1` Cancellation Cliff):** On $s = \tfrac{1}{2} + i t$, $|\Xi_{\mathbb{Z}[i]}(s)| \asymp e^{-\pi |t|/2}$ drops below IEEE-754 double precision (`2.2e-16`) by $t \approx 24$. Thus fixed real anchors $A = 1$ (`#122`) suffer total catastrophic cancellation (`1.25e+12` relative error at $t = 45$), and wrong-sign complex anchors $\arg(A) = -\operatorname{sgn}(t)\cdot 0.42\pi$ amplify cancellation by $e^{0.42\pi t}$ (`1.88e+39` error at $t = 45$). Conversely, **right-sign phase-steered complex anchors** $\arg(A) = +\operatorname{sgn}(t)(\pi/2 - \delta)$ (`0.42π`, `0.45π`) absorb the Stirling decay into $A^s$ out front, maintaining `1.74e-13` relative stability at $t = 45$ (`|Xi| = 5.31e-31`) — while trading off $O(1/\sin \delta)$ series length as $\delta \to 0^+$.
- **`CGA-GUARD-A3` (Exact $A^{s-1}/(1-s)$ Pole Exponent):** The dual pole term in $\Xi_{\mathbb{Z}[i]}(s; A)$ is $-\frac{1}{4}\bigl(\frac{A^s}{s} + \frac{A^{s-1}}{1 - s}\bigr)$ — **not** $A^{1-s}/(1-s)$! Using $A^{1-s}$ violates both $(s, A) \leftrightarrow (1-s, 1/A)$ duality and $\partial_A \Xi_{\mathbb{Z}[i]}(s; A) \equiv 0$ whenever $A \neq 1$.
- **`CGA-GUARD-A4` (Unit Guard in Gaussian Factorization):** Canonical primary listings including $1 = (1,0)$ must never be fed directly into trial-division loops (`pi.norm_sq() >= 2` is mandatory).

### 6.3 Proposed Lean 4.36 Module Layout (`LAW-1`–`LAW-5`, `< 900` lines each, `0` debt)
1. **Pure-Discrete Module (future `Topologies/` or `RiemannHypothesis/Research/GaussianModularSignatureAndSpecies.lean`, `0` `ℝ`/`ℂ`):**
   - `GaussQRSignature`, `!0` totalization, `GUARD-44` carry, `2 * N(r) ≤ N(β)`, dual-clock $\pi^2 \to \pi$ projection, `gaussPrimaryDecompose`, `#012` `T6`–`T8` lift (`Σ_0^{ℤ[i]}(α) = 0 ↔ Ω_G(α) = 2`), and 14 Gaussian Exact Species with Square Cutoff.
2. **Quarantined Analytic Module (`RiemannHypothesis/Research/GaussianComplexGammaAnchorBridge.lean`):**
   - Imports `#015`, `#085`, `#122`, `#141`, `#148`, and `EpsteinThetaInvolutionAndMellinBridge`: formalizes $\Theta_{\mathbb{Z}[i]}(1/A) = A\Theta_{\mathbb{Z}[i]}(A)$ for `0 < A.re`, full-$\Gamma(s)$ $\Xi_{\mathbb{Z}[i]}(s; A)$, `(s, A) ↔ (1-s, 1/A)` invariance, and `∂_A Ξ = 0` (`< 900` lines, `0` `lia`/`omega`/`decide`/`sorry`).
