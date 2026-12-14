# Design Team C — Flattened PseudoPrime-Offset Disk (`#085` $k$-Root Pencil + Full-Lifted `#139` `R, S, C` + Complex `#122` Anchor)

- **Role:** Design Team C in the 4-way Phase 2 design bake-off for `ComplexGammaAnchor_ImaginaryModSig`.
- **Deliverables:**
  1. [probe_C_flattened_pseudoprime_disk.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ComplexGammaAnchor_ImaginaryModSig/probe_C_flattened_pseudoprime_disk.py) (pure-stdlib Python verification & falsification probe).
  2. [design_C_flattened_pseudoprime_disk.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ComplexGammaAnchor_ImaginaryModSig/design_C_flattened_pseudoprime_disk.md) (this specification, Lean 4.36 blueprint, guardrails, and verbatim probe receipt).
- **Referenced Canonical / Research Connectors (Read-Only):**
  - `#011` (`Topologies.ModularSignatures`), `#012` (`Topologies.PrimeModularSignatures`), `#130` (`Topologies.SignedModularSignatures`)
  - `#129` (`Topologies.Domains.SignedIntegerDomains`), `#015` (`Topologies.ComplexExtensionTopology`)
  - `#139` (`ExactSpecies.SignedPseudoRSC_AbsorberBridge`), `#146` (`ExactSpecies.NativeOmegaV4_QuarterTurnRotor`)
  - `#141` (`RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge`), `#148` (`RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge`)
  - `#085` (`Operations.ReciprocityRules.ComplexReciprocalRules`), `#122` (`RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber`)
  - `RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker`, `RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge`, `RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge`

---

## 1. Full 3-Channel Complex/Signed `FullGaussRSC` & Imaginary Modular Signature

### 1.1 Lifting `#139` `GaussCanonicalRSC` to `(GaussInt)³` + 5-Marker Address State
In canonical `#139` (`SignedPseudoRSC_AbsorberBridge.lean` L29–L38), `GaussCanonicalRSC` promotes only `sAmp : GaussInt` while keeping `rSpine, cPhase : Int`. Design Team C lifts all three RSC channels into `GaussInt` (`ℤ[i]`) and attaches the exact 5-marker `(k, j, ℓ, s, B)` state (`IndexedRSC5Tuple` from `ExactSpecies.RSC_canonicalDefinitions`):

```lean
structure FullGaussRSC where
  rSpine  : GaussInt
  sAmp    : GaussInt
  cPhase  : GaussInt
  k       : Nat
  j       : Nat
  ell     : Nat
  sShared : Nat
  B       : Nat
  deriving DecidableEq, Repr

def evalFullGaussRSC (g : FullGaussRSC) : GaussInt :=
  g.rSpine * (g.sAmp * g.sAmp) * (g.cPhase * g.cPhase * g.cPhase)
```

For any integer $n \ge 1$ with canonical positive RSC factors $(R, S, C)$ ($n = R S^2 C^3$, `h_eq` in `CanonicalRSC n`) and 5-marker tuple $I = \mathrm{indexedRSC5Of}(n)$ ($\Omega(n) = I.k + 2 I.B + 3 I.\ell$), the **Canonical Quarter-Turn Gauge Lift** assigns one $+i$ turn per prime factor across every channel:
$$R_G := i^{I.k} R, \qquad S_G := i^{I.B} S, \qquad C_G := i^{I.\ell} C.$$
Evaluating inside $\mathbb{Z}[i]$ yields an exact algebraic match with `#146`'s `triadicIndexedRotor` and `omegaQuarterTurnRotor`:
$$\mathrm{evalFullGaussRSC}(R_G, S_G, C_G) = (i^{I.k} R)(i^{I.B} S)^2 (i^{I.\ell} C)^3 = \underbrace{i^{I.k} (-1)^{I.B} (-i)^{I.\ell}}_{\mathrm{triadicIndexedRotor}(I.k, I.B, I.\ell)} \cdot (R S^2 C^3) = i^{\Omega(n)} n.$$

### 1.2 Quotient-Preserving Gaussian Modular Signatures (`GUARD-44` Carry + `!0` Totalization)
To extend `#130` `SignedQRSignature` (`signedQRSignatureOf`) cleanly onto `GaussInt` without losing carry sign or dividing by zero:

1. **Axis-Aligned `#130` Box Carry (Integer Modulus $F \in \mathbb{N}$):**
   Apply `#130` `signedQRSignatureOf` componentwise to `(z.re, z.im)`:
   $$\Sigma_{\mathrm{box}}(z, F) := \begin{cases} ((0,0),\, (0,0)), & F = 0 \text{ (`!0` totalization)}, \\ \bigl(\langle q_{\mathrm{re}}, q_{\mathrm{im}}\rangle,\, \langle r_{\mathrm{re}}, r_{\mathrm{im}}\rangle\bigr), & F \ge 1, \end{cases}$$
   where $z.\mathrm{re} = q_{\mathrm{re}} F + r_{\mathrm{re}}$ and $z.\mathrm{im} = q_{\mathrm{im}} F + r_{\mathrm{im}}$ with $0 \le r_{\mathrm{re}}, r_{\mathrm{im}} < F$.
   - **Exact Reconstruction:** $Q_G \cdot \langle F, 0 \rangle + r_G = z$.
   - **`GUARD-44` Reflection Law:** Negating $z \mapsto -z$ triggers `#130`'s exact carry shift $(-Q - 1, F - r)$ independently on each non-zero coordinate.
2. **Euclidean Norm-Bounded Carry (Gaussian Modulus $\mu \in \mathbb{Z}[i]$):**
   For any $\mu \in \mathbb{Z}[i]$, totalize $\mu = 0 \mapsto (\langle 0,0\rangle, \langle 0,0\rangle)$; for $N(\mu) = \mu.\mathrm{re}^2 + \mu.\mathrm{im}^2 \ge 1$, round $z \bar{\mu} / N(\mu)$ to nearest Gaussian integer $Q_G$ and set $r_G = z - Q_G \mu$, guaranteeing $Q_G \mu + r_G = z$ and $N(r_G) \le \frac{1}{2} N(\mu) < N(\mu)$.
3. **Imaginary Modular Signature (`χ₄` / Mod-12 Polarity):**
   Specializing to $F = 4$ and $F = 12$ preserves `#139`'s polarity split: real `+T²` sits at `r_re ∈ {1}, r_im = 0` (`χ₄ = +1`, `1 mod 12` for $\gcd(T,6)=1$), while `!0`-reflected `-T²` (`sAmp = ±i T`) lands at `r_re = 3 mod 4` (`χ₄ = -1`, `11 mod 12`).

### 1.3 Algebraic Proof: How the `Ω = 2` Hinge Resolves Unit-Rotation Ambiguity & Recovers `(-1)^Ω` / `χ₄`
- **Raw Gauge Ambiguity (`GUARD-C1`):** On unlabelled triples $(R_G, S_G, C_G) \in (\mathbb{Z}[i])^3$, scaling by unit triples $(u_R, u_S, u_C) \in \mu_4^3$ ($\mu_4 = \{1, i, -1, -i\}$) leaves `evalFullGaussRSC` invariant whenever $u_R u_S^2 u_C^3 = 1$. Since $u_C \mapsto u_C^3 = u_C^{-1}$ is bijective on $\mu_4$, the stabilizer kernel has exact cardinality $|\ker(u_R u_S^2 u_C^3 = 1)| = 4 \times 4 = 16$.
- **Why `Ω = 2` Is the Unique Hinge (`#012` T8 + `#146` `V4-N01/N02` + `EvenOmegaSquareAndPBExactFlicker`):**
  1. By `#012` Theorem T8 (`t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero`), for composite $n \ge 2$, the FMS-PMS zero surplus vanishes **if and only if** $\Omega(n) = 2$ (splitting cleanly into `SQ-A` prime squares $p^2$ with $k=0, B=1, \ell=0$ and `P-2` distinct semiprimes $p q$ with $k=2, B=0, \ell=0$). Below the cubic horizon $n < q_{\mathrm{next}}^3$, `sub_cubic_rough_composite_pure_group1_or_group2a` proves 100% of rough composites collapse onto this `Ω = 2` hinge.
  2. By `#146` `V4-N01` (`neg_grid_homogeneous_iff_odd_bigOmega`), $\Omega = 2$ is the minimal depth where negative integers $-n$ fail homogeneous negative factorization $\prod(-q_r) = -n$, forcing a $90^\circ$ lift into $i\mathbb{Z}$.
  3. **Resolution of Unit-Rotation Ambiguity & Polarity Recovery:**
     - On **`SQ-A` / `PS_SQ`** ($R_G = C_G = 1$, $k = \ell = 0, B = 1$), `evalFullGaussRSC(1, S_G, 1) = S_G^2`. Solving $S_G^2 = +T^2$ restricts $u_S \in \{+1, -1\}$ ($\chi_4(+T^2) = +1$ for odd $T$), while solving $S_G^2 = -T^2$ restricts $u_S \in \{+i, -i\}$ ($\chi_4(-T^2) = -1$). Squaring kills the $\pm 1$ `orientPos` ambiguity while separating positive real vs. negative pseudoprime channels orthogonally onto the real vs. imaginary axes of $\mathbb{Z}[i]$.
     - On **`P-2`** ($S_G = C_G = 1$, $k = 2, B = \ell = 0$), assigning $+i$ per prime gives $R_G = (i p)(i q) = i^2 p q = -p q = \mathrm{triadicIndexedRotor}(2, 0, 0) \cdot (p q)$.
     - Globally, once $(R_G, S_G, C_G)$ is pinned to $(k, B, \ell)$ via the Canonical Quarter-Turn Gauge, the 16-fold gauge ambiguity is eliminated completely, and squaring the `#146` rotor recovers Liouville parity identically:
       $$\bigl(\mathrm{triadicIndexedRotor}(k, B, \ell)\bigr)^2 = (i^\Omega)^2 = (-1)^\Omega, \qquad \mathrm{evalFullGaussRSC}(R_G, S_G, C_G)^2 = (-1)^{\Omega(n)} n^2.$$

---

## 2. Flattened Disk Projection (`#085` $k$-Root Pencil + Pseudoprime Offsets + `zEFT5Marker`)

### 2.1 Explicit Projection of Discrete Pseudoprime/Power Offsets `(k, t_wave, r_slot)`
Given a wave coordinate $n = A_{\mathrm{anc}} \cdot t_{\mathrm{wave}} + r_{\mathrm{slot}}$ ($t_{\mathrm{wave}} \ge 1$, $0 \le r_{\mathrm{slot}} < A_{\mathrm{anc}}$) and RSC shell index $k \ge 1$ determined by `indexedRSC5Of n`:
- **$k = 1$ (Prime / `PureP` / Squarefree `R` shell):** $I.j = 0 \wedge I.\ell = 0$.
- **$k = 2$ (Square `SQ-A` / `PS_SQ` shell):** $I.k = 0 \wedge I.\ell = 0$ ($n = T^2$).
- **$k \ge 3$ (Cubic+ / `EvenΩ-PB` / `PS_PB` shells):** $I.\ell \ge 1$ or mixed higher-order shells.

Using `#085` (`ComplexReciprocalRules.lean`), define the Möbius coordinates and Hilbert-90 unit:
$$w(s) = \frac{1 - s}{s}, \qquad s(w) = \frac{1}{1 + w}, \qquad u(s) = 1 - \frac{1}{s} = -w(s), \qquad h_{90}(t, r) = \frac{t - i r}{t + i r}.$$
The `#085` $k$-root tower lift projects $(k, t_{\mathrm{wave}}, r_{\mathrm{slot}})$ onto the nested circle pencil $|w - (k - 1)| = k$:
$$w_k(t_{\mathrm{wave}}, r_{\mathrm{slot}}) := (k - 1) + k \cdot h_{90}(t_{\mathrm{wave}}, r_{\mathrm{slot}}), \qquad s_k(t_{\mathrm{wave}}, r_{\mathrm{slot}}) := \frac{1}{1 + w_k} = \frac{1}{2k} + i \frac{r_{\mathrm{slot}}}{2 k t_{\mathrm{wave}}}.$$

### 2.2 Critical Disk Geometry Correction (`GUARD-C2`)
A key geometric check from `#085` `mobiusUnitInversion_kRoot_normSq_sub`:
$$|u(s)|^2 - 1 = |w(s)|^2 - 1 = \frac{1 - 2\,\mathrm{Re}(s)}{|s|^2}.$$
Because $\mathrm{Re}(s_k) = \frac{1}{2k}$:
- For **$k = 1$**, $\mathrm{Re}(s_1) = \frac{1}{2}$, so $u(s_1) = -h_{90}(t_{\mathrm{wave}}, r_{\mathrm{slot}})$ lies **exactly on the unit circle** $|u| = 1$.
- For **$k \ge 2$**, $\mathrm{Re}(s_k) = \frac{1}{2k} < \frac{1}{2}$, so $|u(s_k)|^2 = 1 + \frac{1 - 1/k}{|s_k|^2} > 1$: the nested $k$-root circles $|w - (k-1)| = k$ (internally tangent at $w = -1 \leftrightarrow u = +1 \leftrightarrow s = \infty$) map **strictly OUTSIDE** the open unit disk $|u| < 1$!
- **Rescaled $k$-Root Disk Map:** Only under the **$k$-dilated disk coordinate**
  $$u_k(s) := u(k s) = 1 - \frac{1}{k s} = -\frac{w(s) - (k - 1)}{k}$$
  does $\mathrm{Re}(s) = \frac{1}{2k}$ map back onto $|u_k| = 1$ (with $u_k(s_k) = -h_{90}(t_{\mathrm{wave}}, r_{\mathrm{slot}})$) and $\mathrm{Re}(s) > \frac{1}{2k}$ map inside the open unit disk $|u_k| < 1$! This matches the exact scaling $s \mapsto 2s$ in `zEFT5Marker`'s square channel `(0,1,0,1,1) ↦ L(χ², 2s)`.

### 2.3 Connection to `zEFT5Marker` & `gaussianToeplitzWeilKernel` / `primePowerWeilSum`
In `SmoothFlickerWaveSetPoissonAndSphereBridge.lean` (L489–L595), evaluating `zEFT5Marker χ W s u v₀ w h a` with our 5-marker weights reproduces:
- $(1, 1, 1, 1, 1) \mapsto L(\chi, s)$ (`W=1`),
- $(0, 1, 0, 1, 1) \mapsto L(\chi^2, 2s)$ (`PS_SQ` $k=2$ square channel, living in $|u_2(s)| < 1$ for $\mathrm{Re}(s) > 1/4$),
- $(1, 0, 0, 1, 1) \mapsto \mathrm{kFreeLFunctionContinuation}\ \chi\ 2\ s$ (squarefree `PureP` channel),
- $\partial_u Z_{\mathrm{EFT}}(s; \chi; W; u, 0, 0, 1, 1)\big|_{u=0} = \sum_{p \nmid W} \chi(p) p^{-s}$,
- **Quarter-Turn Rotor Specialization `(i, 1, -i, 1, -1)`:** By `triadicIndexedRotor(I.k, I.B, I.ell) = i^{I.k} (-1)^{I.B} (-i)^{I.\ell}`,
  $$Z_{\mathrm{EFT}}(s; \chi; W; i, 1, -i, 1, -1) = \sum_{\substack{n \ge 1 \\ \gcd(n, W) = 1}} i^{\Omega(n)} \chi(n) n^{-s} = \prod_{p \nmid W} \frac{1 + i \chi(p) p^{-s}}{1 + \chi(p)^2 p^{-2s}},$$
  directly instantiating `#148` `V4-G01` (`quarter_turn_euler_factor_identity`) inside `zEFT5Marker`!

---

## 3. Complex Gamma Anchor ($\mathrm{Re}(A) > 0$) on `#122` Spectral Absorber & Disk Coupling

### 3.1 Complex-Scale-Anchor Generalization of `#122` (`t₀ = 1` → `A`, $\mathrm{Re}(A) > 0$)
Keeping the `#122` spectral eigenvalue $\Lambda_s := \mathrm{spectralAbsorberA}(s - \frac{1}{2}) = s(1 - s) = -\frac{u}{(1 - u)^2}$ (where $u = 1 - 1/s$, $s = \frac{1}{1-u}$, $1 - s = -\frac{u}{1-u}$, and $\frac{1}{4} - \Lambda_s = \bigl(\frac{1+u}{2(1-u)}\bigr)^2$) distinct from the complex Mellin split anchor $A \in \mathbb{C}$ ($\mathrm{Re}(A) > 0$):

1. **Riemann $\Xi(s; A)$ (`q = 1`, `.even0`):** Splitting $\int_0^\infty t^{s/2 - 1} \psi(t)\, dt$ at $t = A$ along $\mathrm{Re}(t) > 0$ and applying $\theta(t) = t^{-1/2}\theta(1/t)$ yields the globally entire representation:
   $$\Xi(s; A) = \frac{1}{2}\Bigl(s A^{(s-1)/2} - (s - 1) A^{s/2}\Bigr) + \frac{s(s - 1)}{4}\left[A^{s/2}\int_1^\infty (\theta(A y) - 1) y^{s/2 - 1}\, dy + A^{(s-1)/2}\int_1^\infty (\theta(y/A) - 1) y^{(1-s)/2 - 1}\, dy\right].$$
   Writing $z = s - \frac{1}{2} = \frac{1+u}{2(1-u)}$, both terms share the common prefactor $A^{z/2}$:
   $$\Xi(s; A) = A^{z/2}\left[\frac{1}{2}\left(\left(\tfrac{1}{2}+z\right)A^{-1/4} - \left(z-\tfrac{1}{2}\right)A^{1/4}\right) - \frac{\Lambda_s}{2}\int_1^\infty y^{-3/4}\left(K_+(A, y) y^{z/2} + K_-(A, y) y^{-z/2}\right) dy\right],$$
   where $K_+(A, y) := A^{1/4}(\theta(A y) - 1)$ and $K_-(A, y) := A^{-1/4}(\theta(y/A) - 1)$. At $A = 1$, $K_+ = K_- = \theta(y)-1$, recovering `#122` `completedXiAbsorber(s(1-s))` identically.
2. **Primitive Character Absorber $\Lambda(s, \chi; A)$ (Odd $\varepsilon = 1$, e.g. $q = 4, \chi_{-4}, W(\chi_{-4}) = 1$):**
   Using $\Theta_{\chi, 1}(t) = W(\chi) t^{-3/2} \Theta_{\bar{\chi}, 1}(1/t)$ and splitting at $t = A$ ($\mathrm{Re}(A) > 0$):
   $$\Lambda_{\mathrm{odd}}(s, \chi; A) = \frac{1}{2}\left[A^{(s+1)/2}\int_1^\infty \Theta_{\chi, 1}(A y) y^{(s+1)/2 - 1}\, dy + W(\chi) A^{(s-2)/2}\int_1^\infty \Theta_{\bar{\chi}, 1}(y/A) y^{(2-s)/2 - 1}\, dy\right].$$
   At $A = 1$, $(y^{(s+1)/2-1} + y^{(2-s)/2-1})/2 = y^{-1/4}\cosh(\frac{z}{2}\log y)$, recovering `#122` `completedCharAbsorber 4 chi4 .odd1 (s(1-s))`.

### 3.2 Exact Anchor Invariance, Duality, and Stirling/Hankel Saddle Steering
- **Invariance & Duality:** Because $\theta(A) = A^{-1/2}\theta(1/A)$ and $\Theta_{\chi, 1}(A) = W(\chi) A^{-3/2}\Theta_{\bar{\chi}, 1}(1/A)$ holomorphically on $\mathrm{Re}(A) > 0$, $\partial_A \Xi(s; A) \equiv 0$ and $\partial_A \Lambda_{\mathrm{odd}}(s, \chi; A) \equiv 0$, while $(s, A) \leftrightarrow (1 - s, 1/A)$ swaps the two Mellin branches identically.
- **Saddle Steering (`A = e^{i\phi}`, $|\phi| < \pi/2$):** On the critical line $s = \frac{1}{2} + i t$ ($t > 0$), the two Mellin integrals have stationary-phase saddles at
  $$y_* = \frac{t}{2\pi} e^{+i(\pi/2 - \phi)}, \qquad y_{**} = \frac{t}{2\pi} e^{-i(\pi/2 - \phi)}.$$
  Rotating $\phi \to +\pi/2^-$ pulls **both** saddles onto the real integration path $y \approx \frac{t}{2\pi}$ while factoring the Stirling decay $e^{-\phi t / 2}$ cleanly into $A^{it/2}$. At $s = \frac{1}{2} + 30 i$, the total polar-vs-integral condition number drops from $4.75 \times 10^8$ ($\phi = 0$) to $3.66 \times 10^1$ ($\phi = +0.42\pi$), whereas $\phi = -0.30\pi$ pushes the saddles off-axis and inflates the condition number to $2.04 \times 10^{15}$.

---

## 4. Honest Bake-Off Guardrails (`GUARD-C1` – `GUARD-C5`)

| Guardrail | Mechanism Tested | Verified Empirical / Algebraic Finding |
|---|---|---|
| **`GUARD-C1`** | Unit-rotation double-counting in `FullGaussRSC` | Flattening into `(R_G, S_G, C_G) ∈ GaussInt³` does **NOT** avoid unit-rotation double-counting unless paired with the 5-marker `(k, B, ℓ)` gauge (`R_G = i^k R, S_G = i^B S, C_G = i^ℓ C`): unlabelled `(R_G, S_G, C_G)` has a **16-element** stabilizer $\ker(u_R u_S^2 u_C^3 = 1) \subset \mu_4^3$, and `SQ-A` has a 2-to-1 `±` sign fold. |
| **`GUARD-C2`** | Placement of `#085` $k$-root circles in the $u$-disk | Nested $k$-root circles $\|w - (k-1)\| = k$ ($\mathrm{Re}(s) = \frac{1}{2k}$) for $k \ge 2$ map **strictly OUTSIDE** $\|u(s)\| < 1$ (since $\mathrm{Re}(s) < \frac{1}{2}$). Only the dilated coordinate $u_k(s) = u(ks) = -(w(s) - (k-1))/k$ maps them back onto $\|u_k\| = 1$. |
| **`GUARD-C3`** | Complex Gamma anchor $A = r e^{i\phi}$ vs. zero elimination | Because $\partial_A \Xi(s; A) \equiv 0$ on $\mathrm{Re}(A) > 0$, rotating $A$ **never** eliminates zero-crossings ($\|\Xi(\frac{1}{2}+i\gamma_1; A)\| \le 10^{-13}$ for all tested $A$). It strictly steers the Stirling/Hankel saddle and reduces high-$t$ numerical cancellation (`4.75e8 → 36.6` at $t=30$). |
| **`GUARD-C4`** | Complex Gaussian width $\alpha \mapsto \alpha e^{i\phi}$ in Weil kernel | Substituting a non-real $\alpha$ into `gaussianToeplitzWeilKernel` **without** Hermitian conjugation $\phi_A * \widetilde{\phi_A}$ destroys critical-line real nonnegativity (`Im = -4.48e-1` at $\alpha = 0.5 e^{i\pi/4}$). Only Hermitian $\phi_A * \widetilde{\phi_A}$ preserves `GRH5.4` PSD. |
| **`GUARD-C5`** | Pseudoprime log-offset shifts & quarter-turn `zEFT5Marker` | Constant log-offset shifts $x_j \mapsto x_j - c$ leave `expToeplitzQuadForm` identically invariant (`0.00e+00` diff, zero ZFR leverage). Meanwhile `(i,1,-i,1,-1)` in `zEFT5Marker` yields $G_i(s,\chi)$, which alters the Euler denominator to $(1 + \chi(p)^2 p^{-2s})/(1 + i\chi(p)p^{-s})$ and therefore tracks $G_i$ rather than directly shifting $L(s,\chi)$ zeros. |

---

## 5. Lean 4.36 Module Blueprint (`LAW-1`–`LAW-5` Zero-Debt)

Target file (unbaselined opt-in research module, strictly `< 900` lines, `0` `lia`/`omega`/`decide`/`sorry`/`maxHeartbeats`):
`ExactFlickerTheorem/RiemannHypothesis/Research/FlattenedPseudoPrimeDiskComplexAnchorBridge.lean`

- **Header:** `module`, `public import` of `#015`, `#085`, `#122`, `#130`, `#139`, `#141`, `#146`, `#148`, `SmoothFlickerWaveSetPoissonAndSphereBridge`, `set_option autoImplicit false`, `namespace ExactFlickerTheorem.RiemannHypothesis.Research.FlattenedPseudoPrimeDiskComplexAnchorBridge`, `@[expose] public section`.
- **Planned Declarations (~320 lines total):**
  1. `FullGaussRSC`, `evalFullGaussRSC`, `mkCanonicalFullGaussRSC`: proves `evalFullGaussRSC (mkCanonicalFullGaussRSC n) = triadicIndexedRotor I.k I.B I.ell * n = omegaQuarterTurnRotor (bigOmega5UP n) * n`, plus `unitGaugeStabilizerCard_eq_16` and `omegaTwoHinge_SQA_P2_polarity`.
  2. `gaussBoxQRSignature` (`!0`-totalized `#130` lift) & `gaussBoxQRSignature_reconstruct`: proves `Q_G * ⟨F, 0⟩ + r_G = z` and `GUARD-44` reflection carry.
  3. `dilatedKRootDiskU k s := mobiusUnitDiskU ((k : ℂ) * s)`: proves `dilatedKRootDiskU_eq_neg_kRoot_shift` (`u(ks) = -(w(s) - (k-1))/k`), `kRootCircle_outside_unrescaled_unitDisk` (`2 ≤ k → s.re = 1/(2k) → 1 < normSq (mobiusUnitDiskU s)`), and `zEFT5Marker_quarterTurn_euler` connecting `(i, 1, -i, 1, -1)` to `#148` `V4-G01`.
  4. `complexAnchorXiAbsorber (s A : ℂ)` (`Re(A) > 0`) & `complexAnchorCharOddAbsorber`: proves `complexAnchor_one_eq_completedXiAbsorber` (reducing to `#122`), `complexAnchor_duality` (`Ξ(s, A) = Ξ(1-s, 1/A)`), and `complexAnchor_disk_u_coupling` (`s(1-s) = -u/(1-u)^2`).

---

## 6. Exact Verified Probe Stdout Receipt

Command: `python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ComplexGammaAnchor_ImaginaryModSig/probe_C_flattened_pseudoprime_disk.py`

```text
==============================================================================
DESIGN TEAM C PROBE: Flattened PseudoPrime-Offset Disk (#085 + #139 + #122)
==============================================================================

[TEST 1] FullGaussRSC (GaussInt^3), GUARD-44 Carry, & Omega=2 Gauge Hinge
  1a. Canonical FullGaussRSC eval == triadicRotor * n == i^Omega * n (1..500): errors = 0
  1b. GUARD-44 box & Euclidean Gaussian carries + !0 totalization: errors = 0
  1c. Unlabelled FullGaussRSC unit-gauge stabilizer |ker(uR*uS^2*uC^3=1)| = 16 (GUARD-C1)
      SQ-A (+T^2) unit roots = [(1, 0), (-1, 0)] (chi4=+1); (-T^2) unit roots = [(0, 1), (0, -1)] (chi4=-1)
  1d. #012 T8 Omega=2 hinge (FMS-PMS surplus == 0 iff Omega == 2, 4..199): errors = 0

[TEST 2] #085 k-Root Circle Pencil, Disk Placement, & zEFT5Marker Bridge
  2a. k=1 (Re(s)=0.5000): min|u(s)|=1.000000 [ON |u|=1], max_circle_err=4.33e-15, |u(ks)|-1_err=4.44e-16
  2a. k=2 (Re(s)=0.2500): min|u(s)|=1.004739 [OUTSIDE |u|>1], max_circle_err=2.16e-15, |u(ks)|-1_err=4.44e-16
  2a. k=3 (Re(s)=0.1667): min|u(s)|=1.014152 [OUTSIDE |u|>1], max_circle_err=4.55e-15, |u(ks)|-1_err=2.22e-16
  2a. k=4 (Re(s)=0.1250): min|u(s)|=1.028109 [OUTSIDE |u|>1], max_circle_err=1.08e-15, |u(ks)|-1_err=4.44e-16
  2a. k=5 (Re(s)=0.1000): min|u(s)|=1.046428 [OUTSIDE |u|>1], max_circle_err=2.21e-15, |u(ks)|-1_err=2.22e-16
  2b. zEFT5Marker(chi_-4, s=2+0.5i, N=10000):
      |(1,1,1,1,1) - L(s,chi4)|           = 5.000e-09
      |(0,1,0,1,1) - L(2s,chi4^2)|        = 1.581e-07
      |(1,0,0,1,1) - L_2free(s,chi4)|     = 1.878e-08
      |du Z_EFT|_0 - sum_p chi4(p) p^-s|  = 3.148e-09
      |(i,1,-i,1,-1) - prod V4-G01 Euler| = 1.299e-07
  2c. Wave-30 flattened shell counts [30,300): k=1:165, k=2(SQ):12, k>=3:93; k>=2 points falsely inside |u|<=1: 0 (GUARD-C2)

[TEST 3] Complex Gamma Anchor (Re(A) > 0) on #122 Absorbers & Saddle Steering
  3a. Xi(off-line s=2.5+1.0i; A = 1           ): |got - ref| = 2.009e-15, |got| = 5.329e-01
  3a. Xi(off-line s=2.5+1.0i; A = 2           ): |got - ref| = 1.894e-15, |got| = 5.329e-01
  3a. Xi(off-line s=2.5+1.0i; A = 0.7+0.6i    ): |got - ref| = 1.777e-15, |got| = 5.329e-01
  3a. Xi(off-line s=2.5+1.0i; A = exp(+i*pi/6)): |got - ref| = 1.840e-15, |got| = 5.329e-01
  3a. Xi(off-line s=2.5+1.0i; A = exp(+i*pi/3)): |got - ref| = 1.904e-15, |got| = 5.329e-01
  3a. Xi(off-line s=2.5+1.0i; A = exp(-i*pi/4)): |got - ref| = 2.020e-15, |got| = 5.329e-01
  3a. Xi(strip    s=0.7+14.13i; A = 1           ): |got - ref| = 5.298e-16, |got| = 2.769e-04
  3a. Xi(strip    s=0.7+14.13i; A = 2           ): |got - ref| = 2.447e-15, |got| = 2.769e-04
  3a. Xi(strip    s=0.7+14.13i; A = 0.7+0.6i    ): |got - ref| = 9.249e-18, |got| = 2.769e-04
  3a. Xi(strip    s=0.7+14.13i; A = exp(+i*pi/6)): |got - ref| = 2.587e-17, |got| = 2.769e-04
  3a. Xi(strip    s=0.7+14.13i; A = exp(+i*pi/3)): |got - ref| = 7.606e-18, |got| = 2.769e-04
  3a. Xi(strip    s=0.7+14.13i; A = exp(-i*pi/4)): |got - ref| = 2.927e-13, |got| = 2.769e-04
  3a. Xi(zeta_z1  s=0.5+i*g1; A = 1           ): |got - ref| = 1.193e-16, |got| = 1.110e-16
  3a. Xi(zeta_z1  s=0.5+i*g1; A = 2           ): |got - ref| = 1.051e-15, |got| = 1.047e-15
  3a. Xi(zeta_z1  s=0.5+i*g1; A = 0.7+0.6i    ): |got - ref| = 1.373e-17, |got| = 3.576e-18
  3a. Xi(zeta_z1  s=0.5+i*g1; A = exp(+i*pi/6)): |got - ref| = 2.967e-17, |got| = 2.082e-17
  3a. Xi(zeta_z1  s=0.5+i*g1; A = exp(+i*pi/3)): |got - ref| = 9.895e-18, |got| = 3.127e-18
  3a. Xi(zeta_z1  s=0.5+i*g1; A = exp(-i*pi/4)): |got - ref| = 1.137e-13, |got| = 1.137e-13
  --> Max Xi(s; A) error across all (s, A) pairs: 2.927e-13
  3b. (s, A) <-> (1-s, 1/A) duality err = 1.001e-16; |d_A Xi| = 3.469e-11
  3c. #085 disk coupling |s(1-s) - (-u/(1-u)^2)| = 9.566e-15, |u| = 0.992766
  3d. Lambda_chi4(off-line s=2.0+0.5i; A = 1           ): |got - ref| = 5.455e-15, |got| = 1.145e+00
  3d. Lambda_chi4(off-line s=2.0+0.5i; A = exp(+i*pi/6)): |got - ref| = 5.118e-15, |got| = 1.145e+00
  3d. Lambda_chi4(off-line s=2.0+0.5i; A = exp(+i*pi/3)): |got - ref| = 5.505e-15, |got| = 1.145e+00
  3d. Lambda_chi4(off-line s=2.0+0.5i; A = exp(-i*pi/6)): |got - ref| = 5.507e-15, |got| = 1.145e+00
  3d. Lambda_chi4(strip    s=0.7+6.02i; A = 1           ): |got - ref| = 1.833e-16, |got| = 9.181e-03
  3d. Lambda_chi4(strip    s=0.7+6.02i; A = exp(+i*pi/6)): |got - ref| = 3.945e-17, |got| = 9.181e-03
  3d. Lambda_chi4(strip    s=0.7+6.02i; A = exp(+i*pi/3)): |got - ref| = 2.410e-17, |got| = 9.181e-03
  3d. Lambda_chi4(strip    s=0.7+6.02i; A = exp(-i*pi/6)): |got - ref| = 1.308e-15, |got| = 9.181e-03
  3d. Lambda_chi4(chi4_z1  s=0.5+i*g1; A = 1           ): |got - ref| = 4.084e-17, |got| = 7.230e-17
  3d. Lambda_chi4(chi4_z1  s=0.5+i*g1; A = exp(+i*pi/6)): |got - ref| = 1.125e-16, |got| = 1.492e-16
  3d. Lambda_chi4(chi4_z1  s=0.5+i*g1; A = exp(+i*pi/3)): |got - ref| = 4.129e-17, |got| = 7.286e-17
  3d. Lambda_chi4(chi4_z1  s=0.5+i*g1; A = exp(-i*pi/6)): |got - ref| = 8.723e-16, |got| = 8.327e-16
  --> Max Lambda_chi4(s; A) error across all (s, A) pairs: 5.507e-15

  3e. Phase-Steering Total Cancellation Condition Number (A = exp(i*phi)):
      [s = 0.5 + 18.0i, |Xi| = 2.986e-04]
        phi=-0.30*pi: cond_total=  2.94e+08, |polar|= 1.79e+04, L1_int= 6.98e+04, |Xi_err|=8.28e-12
        phi=-0.15*pi: cond_total=  1.17e+06, |polar|= 1.13e+02, L1_int= 2.36e+02, |Xi_err|=5.46e-14
        phi=+0.00*pi: cond_total=  9.81e+03, |polar|= 5.00e-01, L1_int= 2.43e+00, |Xi_err|=6.81e-18
        phi=+0.15*pi: cond_total=  3.17e+02, |polar|= 3.76e-02, L1_int= 5.70e-02, |Xi_err|=6.69e-18
        phi=+0.30*pi: cond_total=  1.14e+01, |polar|= 9.71e-04, L1_int= 2.42e-03, |Xi_err|=1.89e-18
        phi=+0.42*pi: cond_total=  1.91e+00, |polar|= 4.39e-05, L1_int= 5.25e-04, |Xi_err|=2.44e-18
      [s = 0.5 + 30.0i, |Xi| = 1.502e-08]
        phi=-0.30*pi: cond_total=  2.04e+15, |polar|= 8.99e+06, L1_int= 5.43e+07, |Xi_err|=1.62e-08
        phi=-0.15*pi: cond_total=  1.00e+12, |polar|= 3.56e+03, L1_int= 1.15e+04, |Xi_err|=2.93e-12
        phi=+0.00*pi: cond_total=  4.75e+08, |polar|= 5.00e-01, L1_int= 6.63e+00, |Xi_err|=2.31e-15
        phi=+0.15*pi: cond_total=  8.37e+05, |polar|= 3.43e-03, L1_int= 9.14e-03, |Xi_err|=1.96e-19
        phi=+0.30*pi: cond_total=  2.06e+03, |polar|= 5.43e-06, L1_int= 2.55e-05, |Xi_err|=8.74e-21
        phi=+0.42*pi: cond_total=  3.66e+01, |polar|= 2.59e-08, L1_int= 5.23e-07, |Xi_err|=4.96e-23

[TEST 4] Honest Weil-Kernel Positivity & Pseudoprime-Offset / Complex-Alpha Check
  4a. Critical-line Hermitian Weil kernel (rotor c):  Re=6.335748e-01, Im=3.05e-16 (>= 0)
  4b. Off-line (z=0.25+i*g1) Weil kernel refutation:  Re=-1.153770e+00 (< 0)
  4c. Non-Hermitian complex alpha=0.5*e^(i*pi/4):     Re=4.480151e-01, Im=-4.480009e-01 (BREAKS R>=0!)
  4d. Constant log-offset translation invariance:     |Q_orig - Q_shift| = 0.00e+00 (NO ZFR gain!)

==============================================================================
SUMMARY RECEIPT: ALL CHECKS COMPLETED
==============================================================================
```
