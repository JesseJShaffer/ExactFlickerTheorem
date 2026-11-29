# Stage 7 Specsheet — `Operations/` (`16` Modules: `#082`–`#097`)

- **Folder:** [Operations/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations) (`4` in `ReciprocityRules/`, `6` in `OMC/`, `5` in `MUR/`, + `1` root `OvercomingSelbergParity`)
- **Authoritative Sources:**
  - `OMC — Omega-Modular-Complement` (`2026-10-29` synthesis: Canonical vs. Strict-Half OMC, Dependent Fiber $\mathcal{X}_E$, Active Obstruction $O_E(p) = \varnothing \iff \mathrm{Prime}(E - p)$, Saturated Anti-Shield $\mathcal{C}_{\mathrm{OMC}}$, 2-Level PrimeEX Carries, Prime-Power Collision Hierarchy $\nu_{q,j}(E)$, Owner Conservation $K = G + \sum H_q$, Unrestricted UP–PoS Pincer & Mod-420/210 Cube Classifier, and Signed-Discrepancy Recurrence)
  - `Complementary-Defect OMC` (`2026-10-29` synthesis: Lossless `(Q, d_m(N))` Zero-Distance Coordinate, Defect Reciprocity $d_Q(N) - d_m(N) = Q - m$, Diagonal Lighthouse Constant-Defect Shear, One-Cell Rational-Mirror Reflection $\varepsilon_{k,m}(N)$, Coherent $p^j$ Defect Tower, and Full-Period Defect Moments)
  - `Window-Selection Theorem and OMC–Physical MUR Adapters` (`2026-10-29` syntheses + `K07-001`, `K07-002`, `V8.2`, `B32/B34`, `R011`, `R16A`: Window Identity $K(S) + P(S) = I(S) + G(S)$, Certified Selection $U < K + L \implies G \ge 1$, Weighted Coverage $w_\ell(j)$ & 4-Way Normalized Minimum, **Adapters A / B / C**, 4-Part `New + Same + Cross + Endpoint` Ledger, Matched-Overlap Certificates $B_W(\mathcal{M})$, and Second-Moment Overlap Floor $\lceil 2S_2 / K_*\rceil$)
  - `Composite-Modulus CRT, Higher-Order Bonferroni, and Owner/Coset Compatibility` (`2026-10-29` synthesis + `B38`, `B48`, `G0.5/G0.6`, `R13A`: Generalized Composite-Modulus `gcd`/`lcm` Compatibility with Full `QRCoordinate` Wave Rebase, Prime-Power Zero vs. Support Cosets, Noncoprime Wave-Quotient Flicker Clock, Split-Endpoint $(L_T, R_T, C_T)$ Wave Reconstruction, Higher-Order Bonferroni $T_r$ & $D_5$ Defect, Cubic Cutoff $2M < (N+1)^3 \implies T_1 - T_2$, and Four-Prime Frontier $E - 3 < q_1 q_2 q_3 q_4 \implies T_3$)
  - `MUR — Comprehensive Mathematical and Kernel Review` (`2026-10-28`) & `The Classes of MUR Arithmetic` (`8` Families / `28` Classes; double-checked against clean-room EFT guards): Physical Zero-Fiber Survivor & First-Owner Partition, Arbitrary-Anchor `QRCoordinate` Phase Transport, Off-Diagonal vs. Diagonal Reciprocal Quotient Lock, Bilateral `Adm_z` Prime-Self Rescue Split at $z = \lfloor\sqrt{2M - 3}\rfloor$, Base-Safe Fresh-Tail Cubic Overlap Credit, Master Endpoint Shear $L'U' - LU$, $+2W$ Prime-Self Expiration Turnover, `Step56` Square-Predecessor & Fibonacci–Cassini Dual Quotient Locks, `14 × 14` / `13 × 13` Endpoint-Species Matrix Conservation, and Pure-`ℚ` Paired $+2$ Catalan Weight $B(x)$ + Construction-History Multiplicity
  - [Step253a](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean), [OMCPincerBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/OMCPincerBridge.lean), [Step19](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/Step19_UnrestrictedPincerAnd420CubeClassifier_v1.lean), [TrackBC_V58PhysicalWaveShear.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackBC/Capacity_and_Transfer/TrackBC_V58PhysicalWaveShear.lean), [UnitModularMURAdapter.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Bridges/UnitModular_MUR/UnitModularMURAdapter.lean), [UnitModularV82OwnerOverlapBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Bridges/UnitModular_MUR/UnitModularV82OwnerOverlapBridge.lean), [MURHPCRayBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Bridges/HPC_MUR/MURHPCRayBridge.lean), [LPFSlidingCoverageWeights.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackA/Windows_and_Coverage/LPFSlidingCoverageWeights.lean), [SquareRootReciprocityAndShearWaveMap.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/SquareRootReciprocityAndShearWaveMap.lean), [MURZeroFiberPhysicalSets.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberPhysicalSets.lean), [MURZeroFiberOwnerPartition.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberOwnerPartition.lean), [MURZeroFiberAnchorPhase.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberAnchorPhase.lean), [MURZeroFiberOverlapCredit.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberOverlapCredit.lean), [Step56_FibonacciCassiniRadiusLockAnd240WaveAtlas_v1.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/Step56_FibonacciCassiniRadiusLockAnd240WaveAtlas_v1.lean)
- **Stage Role (`GUARD-44` — Full Quotient-Residue Prefix / Wave / Shear Architecture, Never Residue-Only CRT):**
  Every modular, coset, or CRT operation in `Operations/` preserves **both Quotient and Residue** via `Topologies.ModularTopologies.QRCoordinate` (`qrEncode`, `qrDecode`, `qrAdd`, `qrSubBorrow`, `qrRebase`), `Topologies.CoordinateGridTopology.GridCoord` (`prefixGridFinset`, `waveGridFinset`, `diagX`, `transportWaveCosetPair`), `FlickerWaveform.WaveSegmentDefinition.ThreeLevelWaveCosetCoord` (`x = waveJ * A + cosetC * W + slotA`), and `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness`:
  1. **`ReciprocityRules/` (`#082`–`#085`):** Anchor-decomposed Quotient-Cofactor Reciprocity, $\le \sqrt{N}$ `QRCoordinate` divisor/quotient exchange, Complementary-Defect `(Q, d_m(N))` zero-distance arithmetic, 2-level PrimeEX carries $(\kappa_0, \kappa_1)$, and one-cell rational-mirror reflection $\varepsilon_{k,m}(N)$.
  2. **`OMC/` (`#086`–`#091`):** Dependent OMC fibers, Canonical vs. Strict-Half & Saturated Anti-Shield $\mathcal{C}_{\mathrm{OMC}}$, Unrestricted UP–PoS Pincer (`PIN-01`–`PIN-05`), Prime-Power Collision Hierarchy, Generalized Composite-Modulus QR-Wave Compatibility (`qrRebase` over $\mathrm{lcm}(m,n)$), Paired Prefix/Wave/Shear Transport + Placed-Prefix Rescue, Noncoprime Wave-Quotient Flicker Clock, Split-Endpoint $(L_T, R_T, C_T)$ Wave Cells, Higher-Order Bonferroni ($T_4 \le |B| \le T_5$, $D_5$, Cubic & Four-Prime Frontiers), and **Adapters A, B (`K07-002` + `V8.2`), & C (`K07-001`)**.
  3. **`MUR/` (`#092`–`#096`):** Complete 28-Class MUR Operational Realization: Window-Selection Identity $K(S) + P(S) = I(S) + G(S)$, Certified Survival $U < K + L \implies G \ge 1$, Bilateral `Adm_z` Prime-Self Rescue Split ($A_{E,z} = R_{E,z} \sqcup X_{E,z}$) at $z = \lfloor\sqrt{2M - 3}\rfloor$, Zero-Fiber Survivor & First-Owner Partition + Arbitrary-Anchor `QRCoordinate` Phase Transport, Off-Diagonal vs. Diagonal Reciprocal Quotient Lock, Sliding Boundary Exchange & Weighted Coverage $w_\ell(j)$, Decoupled `(L_up d, L_low)` Screens, Base-Safe Fresh-Tail Cubic Overlap Credit, `R011` Matched-Overlap & `R16A` $\lceil 2S_2 / K_*\rceil$ Certificates, Master Endpoint Shear $L'U' - LU$, $+2W$ Prime-Self Expiration Turnover, Fibonacci–Cassini & Square-Predecessor Quotient Locks, and Weighted MUR Mass Summation (`14 × 14` / `13 × 13` Species Matrix + Pure-`ℚ` Paired $+2$ Catalan $B(x)$ + History Multiplicity).
  4. **`OvercomingSelbergParity` (`#097`):** `OSP-01`–`OSP-06` turning the Selberg parity barrier into a machine-verified discrete asymmetry-breaking theorem.
- **Quarantine Summary:** `15` Main Discrete Backbone modules (`quarantined_rc: false`; **`0` `ℝ`/`ℂ` imports — all signed discrepancies, angles, and Bonferroni weights live in `ℕ`/`ℤ`/`ℚ`**); `1` Quarantined Analytic Leaf (`#085` `Operations.ReciprocityRules.ComplexReciprocalRules`, `quarantined_rc: true`, `0` downstream consumers).

---

## Master Quotient-Residue (Prefix / Wave / Shear) Replacement of Bare CRT Across `OMC/` & `MUR/`

| Classical / Reference "CRT" Concept | Full Quotient-Residue (`Prefix / Wave / Shear`) Realization in `Operations/` (`GUARD-44`) | Module(s) |
|---|---|---|
| Residue complement $b \equiv E - a \pmod d$ | `qrSubBorrow d (qrEncode E d) (qrEncode a d)`, 2-level PrimeEX carries $(\kappa_0, \kappa_1)$, & lossless `(Q, omcDefect N d)` reconstruction `N = d(Q + ε) - d_def` | `#084` |
| Paired wheel CRT $\prod_{q \mid W}(q - \nu_q(E))$ | `PairedWaveShearAddress A W M R` bundling 3-level `(waveJ, cosetC, slotA)`, `(lowerQR, upperQR)`, & `WaveShearQuotientWitness` | `#087`, `#088` |
| Composite-modulus CRT $x \equiv a_i \pmod{m_i}$ | `AreModuliCompatible` ($\gcd(m,n) \mid (a - b)$) + `CompositeWaveQRState` lifting `(q_wave, r_ab)` mod $L = \mathrm{lcm}(m,n)$ via `qrRebase L m` (`q_wave * (L/m) + r_ab / m`) | `#087` |
| Clipped CRT density $\delta_W(E) \cdot L$ | `placedWaveWindowBreakdown`: `qrEncode len W = (q_blocks, t_rem)` $\implies$ exact `completeWaveCount + terminalShearRemainderCount + properPrimeSelfRescueCount` (`inStageCoset`) | `#088` |
| Higher-prime / composite CRT Flicker $j \equiv -s W^{-1} \pmod q$ | Noncoprime Wave-Quotient Clock on `A + j * W` (`gcd(W, m) ∣ (c - A)` with orbit period `m / gcd(W, m)`), Anchor Quotient-to-Wave transduction, & `Q_shear` zero-slack cofactor fibers | `#088` |
| Split-endpoint 6-owner CRT (`R13A`) | `SplitEndpointOwnerAllocation` ($L_T \dot\cup R_T \dot\cup C_T$, $\gcd(u,v) = R_E(T) \mid E$, $\mathrm{lcm}(u,v) = P(T)$) with unique Quotient-Wave address `(a / P(T), r_T)` | `#088` |
| OMC ↔ Physical MUR / HPC row CRT bridges | **Adapter A** (`Ψ_E(s) = M - s`), **Adapter B** (`QRCoordinate`-zero `New + Same + Cross + Endpoint` ledger + `ℤ`/`ℚ` stage discrepancy), & **Adapter C** (`R_j = f + 2j`, `Q(b;p,r) - Q(a;p,r)`) | `#086`, `#090`, `#091` |
| Short-window CRT & Bonferroni overlap (`R011`, `R16A`) | Window Identity $K + P = I + G$, weighted coverage $w_\ell(j)$, `matchedWindowCertificateInt`, Prefix-Wave quotient-cell reserve $b_0(M,z)$, & $\lceil 2S_2 / K_*\rceil$ floor | `#089`, `#090`, `#092`–`#096` |

---

## `#082` — `Operations.ReciprocityRules.ReciprocityRules`
- **Live Module:** [ReciprocityRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ReciprocityRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Non-binary zero-fiber Quotient-Cofactor Reciprocity ($t_{\mathrm{zero}}(d, u) = t_d u_Q + c(u_d, u_Q)$) from `TP-CC.pdf` p. 25 + **`SquareRootReciprocityAndShearWaveMap.lean` (`sqrt_quotient_reciprocity`, `true_factorization_fixed_point_iff`, `floor_quotient_fixed_point_iff`, `semiprime_qr_lpf_gpf`, `early_interference_lpf_inherited`)** (`OMC` §9.4 & `Complementary-Defect OMC` §5.2, §13.1; `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.GeometricTopologies
  public import LimitsAndBounds.GPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.ReciprocityRules.ReciprocityRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Anchor-decomposed Quotient-Cofactor Reciprocity carry `c(A, u_d, u_Q) = (u_d * u_Q) / A`. -/
  def reciprocityCarry (A u_d u_Q : ℕ) : ℕ := (u_d * u_Q) / A

  /-- Exact wave index `t_zero` at which divisor `d = A * t_d + u_d` and cofactor `u = A * t_u + u_Q` collide (`d * u`). -/
  def zeroFiberWaveIndex (A t_d u_d t_u u_Q : ℕ) : ℕ :=
    A * t_d * t_u + t_d * u_Q + u_d * t_u + reciprocityCarry A u_d u_Q
  ```
- **Exported Theorems:**
  ```lean
  theorem quotient_cofactor_reciprocity_symm (A t_d u_d t_u u_Q : ℕ) :
      zeroFiberWaveIndex A t_d u_d t_u u_Q = zeroFiberWaveIndex A t_u u_Q t_d u_d
  theorem quotient_cofactor_wave_reconstruct {A t_d u_d t_u u_Q : ℕ} (hA : 1 ≤ A) :
      let d := A * t_d + u_d
      let u := A * t_u + u_Q
      A * zeroFiberWaveIndex A t_d u_d t_u u_Q + (u_d * u_Q) % A = d * u
  /-- **Square-Root `QRCoordinate` Exchange, Fixed-Point Dichotomy & Semiprime Shear Reflection (`SquareRootReciprocityAndShearWaveMap`):**
      1. For `0 < d` and `d * d ≤ N`, `qrEncode N d = (Q, r)` gives `d ≤ Q` and `qrEncode N Q = (d, r)`,
      2. True square diagonal (`qrEncode N d = (d, 0) ↔ d * d = N`) vs. floor-quotient fixed band (`N / d = d ↔ d * d ≤ N ∧ N < (d + 1) * d`),
      3. Semiprime LPF/GPF Shear reflection (`q ≤ r` prime): `qrEncode (q * r) q = (r, 0) ∧ qrEncode (q * r) r = (q, 0)`,
         and early interference (`2 ≤ k < p` prime) inherits `(k * p).minFac = k.minFac < p`! -/
  theorem sqrt_qrEncode_reciprocity_and_semiprime_shear
      {N d q r p k : ℕ} (hd : 0 < d) (hq : Nat.Prime q) (hr : Nat.Prime r) (hqr : q ≤ r)
      (hp : Nat.Prime p) (hk2 : 2 ≤ k) (hkp : k < p) :
      (d * d ≤ N → d ≤ N / d ∧ Topologies.ModularTopologies.qrEncode N (N / d) = (d, N % d)) ∧
      ((Topologies.ModularTopologies.qrEncode N d = (d, 0)) ↔ d * d = N) ∧
      ((Topologies.ModularTopologies.qrEncode N d).1 = d ↔ d * d ≤ N ∧ N < (d + 1) * d) ∧
      (Topologies.ModularTopologies.qrEncode (q * r) q = (r, 0) ∧
       Topologies.ModularTopologies.qrEncode (q * r) r = (q, 0)) ∧
      ((k * p).minFac = k.minFac ∧ (k * p).minFac < p)
  ```

---

## `#083` — `Operations.ReciprocityRules.ReciprocalRules`
- **Live Module:** [ReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ReciprocalRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Reciprocal √$N$ First-Wave-Segment Reduction (`TP-CC.pdf` `active_prime_divisor_of_composite_in_segment`, scrubbed of `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.ReciprocityRules.ReciprocityRules
  public import LimitsAndBounds.PrimeProgressionPnPlusOneRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.ReciprocityRules.ReciprocalRules

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem reciprocal_first_segment_active_divisor
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      {m : ℕ} (hm2 : 2 ≤ m) (hm_lt : m < A.p_next * A.p_next) (hnp : ¬ Nat.Prime m) :
      ∃ d : ℕ, Nat.Prime d ∧ d ≤ A.p_curr ∧ d ∣ m
  ```

---

## `#084` — `Operations.ReciprocityRules.ModularComplementRules`
- **Live Module:** [ModularComplementRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ModularComplementRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room target complement involution $x \mapsto E - x$, midpoint radius reflection $(M - r, M + r)$, **Lossless `(Q, d_m(N))` Complementary-Defect OMC Arithmetic & Defect Reciprocity** (`Complementary-Defect OMC` §§1–7, §11.2), **Full `QRCoordinate` Carry/Borrow + 2-Level PrimeEX Carries $(\kappa_0, \kappa_1)$ + Complementary Valuation Law** (`OMC` §§6.1–6.5, §7, §13.2), and **One-Cell Rational-Mirror Reflection Defect $\varepsilon_{k,m}(N)$ + Prime-Denominator Fan Identities** (`PrimeDenominatorAnchor.lean` & `Complementary-Defect OMC` §§7.1–7.7).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.ReciprocityRules.ReciprocityRules
  public import Topologies.ModularTopologies

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.ReciprocityRules.ModularComplementRules

  @[expose] public section
  ```
- **Exported Definitions & Types (Complement, Lossless `(Q, d)` Defect Coordinate, 2-Level PrimeEX Carries & Rational-Mirror Defect):**
  ```lean
  def targetComplement (E x : ℕ) : ℕ := E - x
  def midpointPair (M r : ℕ) : ℕ × ℕ := (M - r, M + r)

  /-- **Complementary-Defect Coordinate `omcDefect N m = (m - N % m) % m = (-N) mod m` (`Complementary-Defect OMC` §1):**
      Forward modular distance to the next zero of modulus `m`, always paired with its quotient `Q = N / m` in `omcDefectCoord`! -/
  def omcDefect (N m : ℕ) : ℕ := (m - (N % m)) % m

  def omcDefectCoord (N m : ℕ) : Topologies.ModularTopologies.QRCoordinate :=
    (N / m, omcDefect N m)

  /-- Lossless `(Q, d) ↦ N = m * (Q + ε) - d` reconstruction (`ε = 0` if `d = 0`, `1` if `0 < d < m`). -/
  def omcDefectDecode (m : ℕ) (qd : Topologies.ModularTopologies.QRCoordinate) : ℕ :=
    if qd.2 == 0 then m * qd.1 else m * (qd.1 + 1) - qd.2

  /-- **Second-Level PrimeEX Complementary Carry Pair `(κ_0, κ_1)` (`OMC` §7):**
      For `a + b = E` at modulus `d`, tracks both first-level remainder carry `κ_0` and second-level quotient-residual carry `κ_1`. -/
  def primeEXCarryPair (d a b : ℕ) : ℕ × ℕ :=
    let κ₀ := (a % d + b % d) / d
    let κ₁ := ((a / d) % d + (b / d) % d + κ₀) / d
    (κ₀, κ₁)

  /-- **One-Cell Rational-Mirror Anchors `A_{k,m}(N) = ⌊kN/m⌋`, `B_{k,m}(N) = ⌊(m-k)N/m⌋` & Defect `ε_{k,m}(N) ∈ {0, 1}` (`Complementary-Defect OMC` §7):** -/
  def rationalMirrorFloorA (k m N : ℕ) : ℕ := (k * N) / m
  def rationalMirrorFloorB (k m N : ℕ) : ℕ := ((m - k) * N) / m
  def oneCellReflectionDefect (k m N : ℕ) : ℕ := if (k * N) % m == 0 then 0 else 1

  /-- **Midpoint Lower Borrow `b_d(M, R)`, Upper Carry `c_d(M, R)` & Additive Carry Cocycle (`PrimeEX Complementary Carries` §§2–4, 23):** -/
  def midpointLowerBorrow (M R d : ℕ) : ℤ := if M % d < R % d then 1 else 0
  def midpointUpperCarry (M R d : ℕ) : ℤ := if d ≤ M % d + R % d then 1 else 0
  def qrAddCarry (d a b : ℕ) : ℕ := (a % d + b % d) / d
  ```
- **Exported Theorems:**
  ```lean
  theorem targetComplement_involutive {E x : ℕ} (hx : x ≤ E) :
      targetComplement E (targetComplement E x) = x
  theorem dvd_targetComplement_iff_of_dvd_target {E x d : ℕ} (hx : x ≤ E) (hdE : d ∣ E) :
      d ∣ x ↔ d ∣ targetComplement E x
  theorem midpointPair_sum {M r : ℕ} (hr : r ≤ M) :
      (midpointPair M r).1 + (midpointPair M r).2 = 2 * M
  theorem midpointPair_coprime_transfer {M r : ℕ} (hr : r ≤ M) :
      Nat.Coprime (M - r) M ↔ Nat.Coprime M r
  /-- **Lossless Complementary-Defect Reconstruction, Zero-Distance, Algebra, Reciprocity & Period Moments (`Complementary-Defect OMC` §§1–6, §11.2, §13.6):**
      For `1 ≤ m`:
      1. `omcDefectDecode m (omcDefectCoord N m) = N`, `(N % m + omcDefect N m) % m = 0`, and `omcDefect N m = 0 ↔ m ∣ N`,
      2. Forward step, addition, multiplication & multi-complement sum (`∑ a_i = E`):
         `omcDefect (N + 1) m = (omcDefect N m + m - 1) % m`,
         `omcDefect (a + b) m = (omcDefect a m + omcDefect b m) % m`,
         `omcDefect (a * b) m = (m - (omcDefect a m * omcDefect b m) % m) % m`,
         and `(∑ x ∈ S, omcDefect x m) % m = omcDefect (∑ x ∈ S, x) m`,
      3. **Square-Root Defect Reciprocity (`§5.2`):** if `m * m ≤ N` and `0 < N % m`, setting `Q = N / m` gives `omcDefect N Q - omcDefect N m = Q - m`,
      4. **Full-Period First & Second Moments (`§11.2`):** `2 * ∑_{N < m} omcDefect N m = m * (m - 1)` and `6 * ∑_{N < m} (omcDefect N m)^2 = m * (m - 1) * (2 * m - 1)`. -/
  theorem omcDefect_reconstruct_algebra_reciprocity_and_moments
      {N m a b : ℕ} (S : Finset ℕ) (hm : 1 ≤ m) :
      omcDefectDecode m (omcDefectCoord N m) = N ∧
      (N % m + omcDefect N m) % m = 0 ∧
      (omcDefect N m = 0 ↔ m ∣ N) ∧
      omcDefect (N + 1) m = (omcDefect N m + m - 1) % m ∧
      omcDefect (a + b) m = (omcDefect a m + omcDefect b m) % m ∧
      omcDefect (a * b) m = (m - (omcDefect a m * omcDefect b m) % m) % m ∧
      (∑ x ∈ S, omcDefect x m) % m = omcDefect (∑ x ∈ S, x) m ∧
      (m * m ≤ N → 0 < N % m → omcDefect N (N / m) - omcDefect N m = N / m - m) ∧
      2 * (∑ x ∈ Finset.range m, omcDefect x m) = m * (m - 1) ∧
      6 * (∑ x ∈ Finset.range m, (omcDefect x m) ^ 2) = m * (m - 1) * (2 * m - 1)
  /-- **Full `QRCoordinate` Carry/Borrow, 2-Level PrimeEX Carry Transport & Complementary Valuation Law (`OMC` §§6.2–6.3, §6.10, §7):**
      For `1 ≤ a, b`, `a + b = E`, `2 ≤ d`, and prime `q`:
      1. `qrEncode E d = qrAdd d (qrEncode a d) (qrEncode b d)` and `qrEncode b d = qrSubBorrow d (qrEncode E d) (qrEncode a d)`,
      2. **2-Level PrimeEX Carry (`(κ_0, κ_1) = primeEXCarryPair d a b`):**
         `(E / d) / d = (a / d) / d + (b / d) / d + κ₁ ∧ (E / d) % d = ((a / d) % d + (b / d) % d + κ₀) % d`,
      3. Shared complement gcd `Nat.gcd a b = Nat.gcd a E ∧ Nat.gcd a E = Nat.gcd b E`,
      4. Complementary valuation: `eDepthExec a q ≠ eDepthExec b q → eDepthExec E q = natMin (eDepthExec a q) (eDepthExec b q)`,
         and `eDepthExec a q = eDepthExec b q → eDepthExec a q ≤ eDepthExec E q`. -/
  theorem qrComplement_carry_borrow_primeEX_and_valuation
      {a b E d q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = E) (hd : 2 ≤ d) (hq : Nat.Prime q) :
      let (κ₀, κ₁) := primeEXCarryPair d a b
      let va := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a q
      let vb := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec b q
      let vE := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E q
      Topologies.ModularTopologies.qrEncode E d =
        Topologies.ModularTopologies.qrAdd d
          (Topologies.ModularTopologies.qrEncode a d)
          (Topologies.ModularTopologies.qrEncode b d) ∧
      Topologies.ModularTopologies.qrEncode b d =
        Topologies.ModularTopologies.qrSubBorrow d
          (Topologies.ModularTopologies.qrEncode E d)
          (Topologies.ModularTopologies.qrEncode a d) ∧
      (E / d) / d = (a / d) / d + (b / d) / d + κ₁ ∧
      (E / d) % d = ((a / d) % d + (b / d) % d + κ₀) % d ∧
      Nat.gcd a b = Nat.gcd a E ∧ Nat.gcd a E = Nat.gcd b E ∧
      (va ≠ vb → vE = Topologies.Domains.NaturalNumbers.natMin va vb) ∧
      (va = vb → va ≤ vE)
  /-- **Universal One-Cell Rational-Mirror Reflection, Prime-Fraction Fan & 2nd-Order `mod p^2` Anchor Phase (`Complementary-Defect OMC` §§7.1–7.7):**
      For `2 ≤ m`, `1 ≤ k < m`, prime `p` (`1 ≤ kp < p`), and `r < p`:
      1. `rationalMirrorFloorA k m N + rationalMirrorFloorB k m N + oneCellReflectionDefect k m N = N`,
      2. Exact defect bridge: `m * oneCellReflectionDefect k m N = (k * N) % m + omcDefect (k * N) m`,
      3. Prime-denominator specialization: `oneCellReflectionDefect kp p N = (if p ∣ N then 0 else 1)`,
      4. Complete fan permutation & floor sum: `(¬ (p ∣ N) → 2 * ∑_{j ∈ Icc 1 (p - 1)} omcDefect (j * N) p = p * (p - 1))` and
         `2 * ∑_{j ∈ Icc 1 (p - 1)} rationalMirrorFloorA j p N = (if p ∣ N then (p - 1) * N else (p - 1) * (N - 1))`,
      5. Second-order `mod p^2` anchor decomposition (`N = p * t + r`): `rationalMirrorFloorA kp p (p * t + r) = kp * t + (kp * r) / p`. -/
  theorem oneCell_rational_mirror_and_prime_fan_identities
      {N m k p kp t r : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k ∧ k < m)
      (hp : Nat.Prime p) (hkp : 1 ≤ kp ∧ kp < p) (hr : r < p) :
      rationalMirrorFloorA k m N + rationalMirrorFloorB k m N + oneCellReflectionDefect k m N = N ∧
      m * oneCellReflectionDefect k m N = (k * N) % m + omcDefect (k * N) m ∧
      oneCellReflectionDefect kp p N = (if p ∣ N then 0 else 1) ∧
      (¬ (p ∣ N) → 2 * (∑ j ∈ Finset.Icc 1 (p - 1), omcDefect (j * N) p) = p * (p - 1)) ∧
      2 * (∑ j ∈ Finset.Icc 1 (p - 1), rationalMirrorFloorA j p N) =
        (if p ∣ N then (p - 1) * N else (p - 1) * (N - 1)) ∧
      rationalMirrorFloorA kp p (p * t + r) = kp * t + (kp * r) / p
  /-- **Midpoint Borrow/Carry Conservation, Equal-Depth `p`-adic Valuation Promotion, Carry Cocycle & Target-Divisor Law (`PrimeEX Complementary Carries` §§3, 7, 23; `Native Prime Generation` §14):**
      For `1 ≤ d`, `R ≤ M`, complementary sum `L + U = E` (`1 ≤ L, U`), and primes `p, q_p, r_p`:
      1. **Midpoint Quotient/Remainder Conservation (`M = 30, d = 7, R = 9 vs. 11`):**
         `((M - R) / d : ℤ) + ((M + R) / d : ℤ) = 2 * (M / d : ℤ) + midpointUpperCarry M R d - midpointLowerBorrow M R d`,
         `((M - R) % d : ℤ) + ((M + R) % d : ℤ) = 2 * (M % d : ℤ) + (d : ℤ) * (midpointLowerBorrow M R d - midpointUpperCarry M R d)`,
         and `(d : ℤ) * (midpointUpperCarry M R d - midpointLowerBorrow M R d) + (((M - R) % d : ℤ) + ((M + R) % d : ℤ) - 2 * (M % d : ℤ)) = 0`,
      2. **Equal-Depth `p`-adic Valuation Promotion (`60 = 15 + 45` at `p = 3`):**
         when `eDepthExec E p = eDepthExec L p` (`a := eDepthExec E p`), setting `e_u := E / p ^ a` and `ℓ_u := L / p ^ a`,
         `ℓ_u < e_u ∧ eDepthExec U p = a + eDepthExec (e_u - ℓ_u) p`,
      3. **Additive Carry Cocycle:** `qrAddCarry d x y + qrAddCarry d ((x + y) % d) z = qrAddCarry d y z + qrAddCarry d x ((y + z) % d)`,
      4. **Prime-Source Target-Divisor Semiprime Law:** `p ∣ (p + q_p * r_p) ↔ (p = q_p ∨ p = r_p)`. -/
  theorem midpoint_carry_conservation_equalDepth_valuation_and_cocycle
      {M R d L U E x y z p q_p r_p : ℕ}
      (hd1 : 1 ≤ d) (hRM : R ≤ M) (hL1 : 1 ≤ L) (hU1 : 1 ≤ U) (hsum : L + U = E)
      (hp : Nat.Prime p) (hqp : Nat.Prime q_p) (hrp : Nat.Prime r_p) :
      let b_d := midpointLowerBorrow M R d
      let c_d := midpointUpperCarry M R d
      let a_v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E p
      ((M - R) / d : ℤ) + ((M + R) / d : ℤ) = 2 * (M / d : ℤ) + c_d - b_d ∧
      ((M - R) % d : ℤ) + ((M + R) % d : ℤ) = 2 * (M % d : ℤ) + (d : ℤ) * (b_d - c_d) ∧
      (d : ℤ) * (c_d - b_d) + (((M - R) % d : ℤ) + ((M + R) % d : ℤ) - 2 * (M % d : ℤ)) = 0 ∧
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec L p = a_v →
        L / (p ^ a_v) < E / (p ^ a_v) ∧
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec U p =
          a_v + Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (E / (p ^ a_v) - L / (p ^ a_v)) p) ∧
      qrAddCarry d x y + qrAddCarry d ((x + y) % d) z =
        qrAddCarry d y z + qrAddCarry d x ((y + z) % d) ∧
      (p ∣ (p + q_p * r_p) ↔ (p = q_p ∨ p = r_p))
  ```

---

## `#085` — `Operations.ReciprocityRules.ComplexReciprocalRules` `[QUARANTINED ℝ/ℂ]`
- **Live Module:** [ComplexReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ComplexReciprocalRules.lean)
- **Quarantine Status:** **`[QUARANTINED ℝ/ℂ]` (`quarantined_rc: true`, Strict Leaf)** — Has **`0` downstream importers** anywhere in `ExactFlickerTheorem` (`GUARD-06`, `GUARD-30`). Isolates optional `ℂ` grid norm and roots-of-unity defect indicators (`Complementary-Defect OMC` §13.4) off the discrete backbone, which instead uses the integer-scaled Ramanujan comb `wOrth` (`#053`).
- **Allowed Source Provenance:** Clean-room complex conjugation symmetry & finite Fourier defect-indicator leaf over `ComplexExtensionTopology`.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.ReciprocityRules.ReciprocityRules
  public import Topologies.ComplexExtensionTopology

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  noncomputable def bangZeroCircleSwitch (R : ℝ) (z : ℂ) : ℂ
  noncomputable def signedHilbert90GridSwitch (t r : ℤ) : ℂ

  theorem conj_complexGridEmbed_normSq (t_wave r_slot : ℕ) :
      Complex.normSq (Topologies.ComplexExtensionTopology.complexGridEmbed t_wave r_slot) =
        (t_wave : ℝ) ^ 2 + (r_slot : ℝ) ^ 2
  theorem bangZeroCircleSwitch_zero (R : ℝ) :
      bangZeroCircleSwitch R 0 = 0
  theorem bangZeroCircleSwitch_involutive {R : ℝ} (hR : R ≠ 0) (z : ℂ) :
      bangZeroCircleSwitch R (bangZeroCircleSwitch R z) = z
  theorem bangZeroCircleSwitch_swaps_lpf_and_neg_gpf {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
      let R := Real.sqrt ((d * q : ℕ) : ℝ)
      bangZeroCircleSwitch R (d : ℂ) = -((q : ℕ) : ℂ) ∧
      bangZeroCircleSwitch R (-((q : ℕ) : ℂ)) = (d : ℂ)
  theorem bangZeroCircleSwitch_pven_owner_to_neg_cofactor {n d u : ℕ}
      (hd : 0 < d) (hu : 0 < u) (h_fac : d * u = n) :
      let R := Real.sqrt (n : ℝ)
      bangZeroCircleSwitch R (d : ℂ) = -((u : ℕ) : ℂ) ∧
      bangZeroCircleSwitch R (-((u : ℕ) : ℂ)) = (d : ℂ)
  theorem bangZeroCircleSwitch_fixed_iff_neg_sq_absorber {R : ℝ} {z : ℂ} (hz : z ≠ 0) :
      bangZeroCircleSwitch R z = z ↔ z ^ 2 = -((R : ℂ) ^ 2)
  theorem bangZeroCircleSwitch_unit_poles :
      bangZeroCircleSwitch 1 1 = -1 ∧ bangZeroCircleSwitch 1 (-1) = 1 ∧
      bangZeroCircleSwitch 1 Complex.I = Complex.I ∧ bangZeroCircleSwitch 1 (-Complex.I) = -Complex.I
  theorem signedHilbert90GridSwitch_compat_nat (t r : ℕ) :
      signedHilbert90GridSwitch (t : ℤ) (r : ℤ) = hilbert90GridUnit t r
  theorem signedHilbert90GridSwitch_bangZero_axes_and_inv (t r : ℤ) :
      signedHilbert90GridSwitch 0 0 = 0 ∧
      (t ≠ 0 → signedHilbert90GridSwitch t 0 = 1) ∧
      (r ≠ 0 → signedHilbert90GridSwitch 0 r = -1) ∧
      ((t ≠ 0 ∨ r ≠ 0) → Complex.normSq (signedHilbert90GridSwitch t r) = 1) ∧
      signedHilbert90GridSwitch t (-r) = starRingEnd ℂ (signedHilbert90GridSwitch t r) ∧
      signedHilbert90GridSwitch t (-r) = (signedHilbert90GridSwitch t r)⁻¹
  ```

---

## `#086` — `Operations.OMC.OMC5iBER_Definition`
- **Live Module:** [OMC5iBER_Definition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMC5iBER_Definition.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Scale5iBERBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic/Scale_and_Quotients/Scale5iBERBridge.lean) (Tier 1, `0` `omega`) + [OMCPincerBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/OMCPincerBridge.lean) + [Step19_UnrestrictedPincerAnd420CubeClassifier_v1.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/Step19_UnrestrictedPincerAnd420CubeClassifier_v1.lean) (scrubbed of hardcoded prime lists via symbolic `stagePrimorial 4`) + **`OMC — Omega-Modular-Complement` (`2026-10-29` §§2–4, §11, §12.1, §15.1) & `OMC–Physical MUR Adapter A` (`Ψ_E(s) = M - s`)**.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.ReciprocityRules.ModularComplementRules
  public import LimitsAndBounds.LPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition

  @[expose] public section
  ```
- **Exported Definitions & Types (Canonical & Strict-Half OMC Fibers, Adapter A & Unrestricted UP–PoS Pincer):**
  ```lean
  /-- Canonical 5iBER bilateral candidate state `(M, r, x_lo, x_hi)` for `1 ≤ r ≤ M - 3` with `x_lo = M - r`, `x_hi = M + r`. -/
  structure OMC5iBERCandidate (M : ℕ) where
    r : ℕ
    hr_pos : 1 ≤ r
    hr_le : r ≤ M - 3

  def OMC5iBERCandidate.xLo {M : ℕ} (c : OMC5iBERCandidate M) : ℕ := M - c.r
  def OMC5iBERCandidate.xHi {M : ℕ} (c : OMC5iBERCandidate M) : ℕ := M + c.r

  /-- **Canonical (`2 ≤ p ≤ E/2`) vs. Strict-Half (`3 ≤ p < M` + Diagonal `D(2M)`) Source-Prime Carriers (`OMC` §§2, 4.1):** -/
  def omcCanonicalPrimeSources (E : ℕ) : Finset ℕ :=
    (Finset.Icc 2 (E / 2)).filter Nat.Prime

  def omcStrictOddPrimeSources (M : ℕ) : Finset ℕ :=
    (Finset.Icc 3 (M - 1)).filter Nat.Prime

  def omcDiagonalIndicator (M : ℕ) : ℕ :=
    if Nat.Prime M then 1 else 0

  /-- **Complete OMC Complement Fiber Entry `F_E(p)` (`OMC` §§2, 7):**
      Retains modulus `q`, full `QRCoordinate` `(Q, r) = qrEncode c q`, forward defect `omcDefect c q`,
      second-level PrimeEX `(eQ, er) = qrEncode Q q`, and exact valuation `v_q(c) = eDepthExec c q` (`c = q^2 * eQ + q * er + r`). -/
  structure OMCComplementFiberEntry where
    q : ℕ
    qr : Topologies.ModularTopologies.QRCoordinate
    defect : ℕ
    eQ : ℕ
    er : ℕ
    vDepth : ℕ
    deriving DecidableEq, Repr

  def mkOMCComplementFiberEntry (c q : ℕ) : OMCComplementFiberEntry :=
    let qr := Topologies.ModularTopologies.qrEncode c q
    let qr2 := Topologies.ModularTopologies.qrEncode qr.1 q
    { q := q
      qr := qr
      defect := ReciprocityRules.ModularComplementRules.omcDefect c q
      eQ := qr2.1
      er := qr2.2
      vDepth := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec c q }

  def omcPrimeComplementFiber (E p : ℕ) : Finset OMCComplementFiberEntry :=
    ((Finset.Icc 2 (E - p)).filter Nat.Prime).image (mkOMCComplementFiberEntry (E - p))

  /-- **Active Square-Root Obstruction-Owner Set `O(c) = {q ≤ ⌊√c⌋ prime | (qrEncode c q).2 = 0 ∧ q < c}` (`OMC` §§3, 4.2):** -/
  def omcActiveObstructionOwners (c : ℕ) : Finset ℕ :=
    (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec c)).filter
      (fun q => Nat.Prime q ∧ (Topologies.ModularTopologies.qrEncode c q).2 == 0 ∧ q < c)

  /-- **Strict-Half Disjoint First-Owner Slice `H_q(2M)` & Saturated Anti-Shield Predicate `A(E) = P_E` (`OMC` §§3, 11):** -/
  noncomputable def omcStrictFirstOwnerSlice (M q : ℕ) : Finset ℕ :=
    (omcStrictOddPrimeSources M).filter (fun p =>
      LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (2 * M - p) ∧
      LimitsAndBounds.LPFownershipRules.lpfOf (2 * M - p) = q)

  def IsOMCSaturatedCountercase (E : ℕ) : Prop :=
    4 ≤ E ∧ E % 2 = 0 ∧
    ∀ p ∈ omcCanonicalPrimeSources E, (omcActiveObstructionOwners (E - p)).Nonempty

  /-- **Adapter A (`Ψ_E(s) = M - s`, `OMC–Physical MUR Adapter` §8 / §10):**
      Maps strict prime source `s ∈ omcStrictOddPrimeSources M` injectively onto its physical MUR radius `M - s`. -/
  def omcSourceToRadius (M s : ℕ) : ℕ := M - s

  /-- **Symbolic Mod-420 / Mod-210 Cube-Pincer Class Filter (`PIN-04`–`PIN-05`, `0` hardcoded prime tables):**
      Built symbolically from `W4 = stagePrimorial 4` (`= 210`) and `2 * W4` (`= 420`). -/
  def isCubePincerEvenMod420 (r : ℕ) : Bool :=
    let W4 := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4
    let M420 := 2 * W4
    let cands := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList 4 ++
      (List.range M420).filter (fun u => Nat.gcd u M420 == 1)
    r % 2 == 0 && cands.any (fun p => (p * (p + 1)) % M420 == r)
  ```
- **Exported Theorems:**
  ```lean
  theorem omc5iBER_sum_eq_two_mul_M {M : ℕ} (hM : 4 ≤ M) (c : OMC5iBERCandidate M) :
      c.xLo + c.xHi = 2 * M ∧ 3 ≤ c.xLo ∧ c.xLo < M ∧ M < c.xHi ∧ c.xHi ≤ 2 * M - 3
  /-- **Fundamental OMC Obstruction Equivalence, Lossless Fiber Reconstruction & Owner Conservation (`OMC` §§2–3, §11):**
      1. Every `e := mkOMCComplementFiberEntry c q` (`q ≥ 2`) reconstructs `q ^ 2 * e.eQ + q * e.er + e.qr.2 = c`,
      2. For `2 ≤ c`, `omcActiveObstructionOwners c = ∅ ↔ Nat.Prime c`, and `Nat.Prime c ↔ ∀ q ≤ isqrtExec c, Nat.Prime q → 0 < omcDefect c q`,
      3. Strict-half owner conservation (`5 ≤ M`): `K(2M) = G_strict(2M) + ∑_{q ≤ isqrtExec (2M)} |H_q(2M)|`,
      4. **Adapter A (`Ψ_E(s) = M - s`):** maps `(s, 2M - s)` injectively to `(M - R, M + R)` and equates
         `omcDiagonalIndicator M + K(2M) - U(2M) = #{R ∈ midpointOddRadiusFinset M | Nat.Prime (M - R) ∧ Nat.Prime (M + R)}`. -/
  theorem omc_fundamental_obstruction_conservation_and_adapterA
      {M c q : ℕ} (hM : 5 ≤ M) (hc : 2 ≤ c) (hq : 2 ≤ q) :
      let e := mkOMCComplementFiberEntry c q
      let P_lt := omcStrictOddPrimeSources M
      let G_strict := (P_lt.filter (fun p => Nat.Prime (2 * M - p))).card
      let U_strict := (P_lt.filter (fun p => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (2 * M - p))).card
      let Q_act := (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime
      q ^ 2 * e.eQ + q * e.er + e.qr.2 = c ∧
      (omcActiveObstructionOwners c = ∅ ↔ Nat.Prime c) ∧
      (Nat.Prime c ↔ ∀ r_p ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec c)).filter Nat.Prime,
        0 < ReciprocityRules.ModularComplementRules.omcDefect c r_p) ∧
      P_lt.card = G_strict + (∑ p_ow ∈ Q_act, (omcStrictFirstOwnerSlice M p_ow).card) ∧
      omcDiagonalIndicator M + P_lt.card =
        ((LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
          (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))).card + U_strict
  /-- **Unrestricted OMC–PoS Pincer Theorem & Symbolic Mod-420 / Mod-210 Cube Classifier (`PIN-01`–`PIN-05`, `OMC` §12.1):**
      1. **Unrestricted Pincer (`semiprime_pincer_or_cube`):** For ANY `1 < a < b` and `N = a * b`,
         `(unitYV4 N = a ∧ squareYV4 N = a) ↔ (Nat.Prime a ∧ (Nat.Prime b ∨ b = a * a))`,
      2. **Coprime Pincer Lock:** Under `Nat.Coprime a b`, `(unitYV4 (a * b) = a ∧ squareYV4 (a * b) = a) ↔ (Nat.Prime a ∧ Nat.Prime b)`,
      3. **Odd Cube-Exception GCD Exclusion (`PIN-02`):** For odd `p`, `M = p*(p+1)/2` and `K = p*(p-1)/2` satisfy `p ∣ Nat.gcd M K`,
      4. **Mod-420 (`48` vs. `162`) & Mod-210 (`24` vs. `81`) Even Cube Classifiers (`PIN-04`–`PIN-05`):**
         `E = p * (p + 1)` attains `48` of `210` even classes mod `420`, leaving `162` mod-`420` (and `81` of `105` mod-`210`) even classes universally cube-pincer-free! -/
  theorem omc_unrestricted_pincer_and_cube_mod420_classifier
      {a b N p : ℕ} (ha : 1 < a) (hab : a < b) (hN : N = a * b) (hp_odd : p % 2 = 1) :
      let W4 := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4
      ((Topologies.Domains.PvenDomains.unitYV4 N = a ∧ Topologies.GeometricTopologies.squareYV4 N = a) ↔
        (Nat.Prime a ∧ (Nat.Prime b ∨ b = a * a))) ∧
      (Nat.Coprime a b →
        ((Topologies.Domains.PvenDomains.unitYV4 N = a ∧ Topologies.GeometricTopologies.squareYV4 N = a) ↔
          (Nat.Prime a ∧ Nat.Prime b))) ∧
      (p ∣ Nat.gcd (p * (p + 1) / 2) (p * (p - 1) / 2)) ∧
      ((Finset.range (2 * W4)).filter (fun r => isCubePincerEvenMod420 r)).card = 48 ∧
      ((Finset.range (2 * W4)).filter (fun r => r % 2 == 0 && !isCubePincerEvenMod420 r)).card = 162
  theorem isOMCSaturatedCountercase_iff_and_adapterA_injOn {E M : ℕ} :
      (IsOMCSaturatedCountercase E ↔
        4 ≤ E ∧ E % 2 = 0 ∧ ∀ p ∈ omcCanonicalPrimeSources E, ¬ Nat.Prime (E - p)) ∧
      Set.InjOn (omcSourceToRadius M) (↑(omcStrictOddPrimeSources M) : Set ℕ)
  ```

---

## `#087` — `Operations.OMC.OMCsubgroupDefinitions`
- **Live Module:** [OMCsubgroupDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCsubgroupDefinitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room decomposition of wheel prime divisors vs. non-divisors + **Prime-Power Collision Hierarchy $\nu_{q,j}(E)$ & Zero-vs-Support Prime-Power Wheels** (`OMC` §§6.7–6.9, `Composite-Modulus CRT` §§5–6) + **Generalized Composite-Modulus `gcd`/`lcm` Compatibility with Full `QRCoordinate` Wave Rebase (`qrRebase`)** (`Composite-Modulus CRT` §§3–4, §7 — **zero bare residue-only CRT!**) + **First-Owner Wheel Cosets & Lighthouse Diagonal Constant-Defect Shear** (`Complementary-Defect OMC` §8, `Composite-Modulus CRT` §§16–17).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMC5iBER_Definition
  public import FlickerWaveform.PrefixCoset_Definition

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.OMCsubgroupDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Types (Paired Ray Multiplicity, Prime-Power Screens & Composite-Modulus Wave `QRCoordinate` States):**
  ```lean
  /-- Admissible `W_s`-bilateral radius coset `{r < W_s | Coprime (M + W_s - r % W_s) W_s ∧ Coprime (M + r) W_s}`. -/
  def omcBilateralRadiusCoset (W_s M : ℕ) : Finset ℕ :=
    (Finset.range W_s).filter (fun r =>
      Nat.Coprime (Topologies.ModularTopologies.modularReflect W_s M r) W_s ∧
      Nat.Coprime (M + r) W_s)

  /-- **General Composite/Prime Paired-Ray Class Count `ν_m(E) ∈ {1, 2}` (`Composite-Modulus CRT` §5):**
      Counts distinct residues `{0, E mod m}` (`1` if `m ∣ E`, `2` if `¬ m ∣ E`, for `m ≥ 2`). -/
  def pairedRayClassCount (m E : ℕ) : ℕ :=
    if m ∣ E then 1 else 2

  /-- **Prime-Power Collision Depth Count `ν_{q,j}(E)` (`OMC` §6.8):**
      `1` when `j ≤ v_q(E)` (`q^j ∣ E` coalesced shield), `2` when `v_q(E) < j` (`q^j ∤ E` separated rays). -/
  def primePowerPairedRayCount (q j E : ℕ) : ℕ :=
    if j ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E q then 1 else 2

  /-- **Two Distinct Prime-Power Prefix-Wheel Screens (`Composite-Modulus CRT` §§6.1–6.2):**
      1. `primePowerZeroAvoidCoset`: avoids `r ≡ 0, E (mod p^e)` (exponent-depth filter, count `p^e - ν_{p^e}(E)`),
      2. `primeSupportLiftedCoset`: avoids `p ∣ r ∨ p ∣ (E - r)` on `[0, p^e)` (prime-support filter, count `p^{e-1}(p - ν_p(E))`). -/
  def primePowerZeroAvoidCoset (p e E : ℕ) : Finset ℕ :=
    (Finset.range (p ^ e)).filter (fun r => r % (p ^ e) ≠ 0 ∧ r % (p ^ e) ≠ E % (p ^ e))

  def primeSupportLiftedCoset (p e E : ℕ) : Finset ℕ :=
    (Finset.range (p ^ e)).filter (fun r => r % p ≠ 0 ∧ r % p ≠ E % p)

  /-- **Generalized Composite-Modulus Compatibility & Full Wave-`QRCoordinate` State (`Composite-Modulus CRT` §§3–4, `GUARD-44`):**
      Pairs `AreModuliCompatible m a n b` (`a % gcd(m,n) = b % gcd(m,n)`) with the complete Wave/Prefix coordinate `(q_wave, r_slot)`
      at combined period `L = Nat.lcm m n`, rebasing losslessly to both component `QRCoordinate`s via `qrRebase`! -/
  def AreModuliCompatible (m a n b : ℕ) : Prop :=
    a % Nat.gcd m n = b % Nat.gcd m n

  structure CompositeWaveQRState (m n : ℕ) where
    q_wave : ℕ
    r_slot : ℕ
    h_lt_lcm : r_slot < Nat.lcm m n
    deriving DecidableEq, Repr

  def CompositeWaveQRState.cardinal {m n : ℕ} (st : CompositeWaveQRState m n) : ℕ :=
    Topologies.ModularTopologies.qrDecode (Nat.lcm m n) (st.q_wave, st.r_slot)

  def CompositeWaveQRState.rebaseLeft {m n : ℕ} (st : CompositeWaveQRState m n) :
      Topologies.ModularTopologies.QRCoordinate :=
    Topologies.ModularTopologies.qrRebase (Nat.lcm m n) m (st.q_wave, st.r_slot)

  def CompositeWaveQRState.rebaseRight {m n : ℕ} (st : CompositeWaveQRState m n) :
      Topologies.ModularTopologies.QRCoordinate :=
    Topologies.ModularTopologies.qrRebase (Nat.lcm m n) n (st.q_wave, st.r_slot)

  /-- **First-Owner Primorial Prefix Coset `{r < P_p | p ∣ r ∧ ∀ q < p prime, ¬ q ∣ r}` (`Composite-Modulus CRT` §16.1):** -/
  noncomputable def firstOwnerPrimorialCoset (p : ℕ) : Finset ℕ :=
    let P_p := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo p
    (Finset.range P_p).filter (fun r => p ∣ r ∧ ∀ q : ℕ, Nat.Prime q → q < p → ¬ (q ∣ r))
  ```
- **Exported Theorems:**
  ```lean
  theorem omcBilateralRadiusCoset_mul_odd_prime {W_s M q : ℕ}
      (hW : 2 ≤ W_s) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqW : ¬ (q ∣ W_s)) :
      (omcBilateralRadiusCoset (q * W_s) M).card =
        (if q ∣ M then q - 1 else q - 2) * (omcBilateralRadiusCoset W_s M).card
  /-- **`P(n+1)` Version 10 (`S1 R01-02` Theorem M09 — Shifted-Even Target `E + 2k` Strike-Phase Difference Law):**
      For `L_j = L_0 + j * W_s` and `U_j = (E + 2 * k) - L_j` modulo `q` (`W_s * invW = 1` in `ZMod q`),
      the upper and lower strike phases satisfy `j_U - j_L = ((E + 2 * k : ℕ) : ZMod q) * invW`,
      merging (`j_U = j_L`) IF AND ONLY IF `q ∣ (E + 2 * k)`! -/
  theorem paired_shifted_target_strike_phase_diff_iff
      {q E k : ℕ} (L_0 W_s invW : ZMod q) (h_inv : W_s * invW = 1) :
      let j_L := (-L_0) * invW
      let j_U := (((E + 2 * k : ℕ) : ZMod q) - L_0) * invW
      j_U - j_L = ((E + 2 * k : ℕ) : ZMod q) * invW ∧
      (j_U = j_L ↔ q ∣ (E + 2 * k))
  /-- **Prime-Power Collision Hierarchy & Dual Prime-Power Prefix-Wheel Counts (`OMC` §6.8, `Composite-Modulus CRT` §§5–6):**
      For prime `p ≥ 2`, `1 ≤ e`, and `1 ≤ E`:
      1. `pairedRayClassCount (p ^ e) E = primePowerPairedRayCount p e E` (`1 ↔ p^e ∣ E`),
      2. `(primePowerZeroAvoidCoset p e E).card = p ^ e - pairedRayClassCount (p ^ e) E`,
      3. `(primeSupportLiftedCoset p e E).card = p ^ (e - 1) * (p - pairedRayClassCount p E)`. -/
  theorem primePower_collision_and_dual_wheel_counts
      {p e E : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (hE : 1 ≤ E) :
      pairedRayClassCount (p ^ e) E = primePowerPairedRayCount p e E ∧
      (primePowerZeroAvoidCoset p e E).card = p ^ e - pairedRayClassCount (p ^ e) E ∧
      (primeSupportLiftedCoset p e E).card = p ^ (e - 1) * (p - pairedRayClassCount p E)
  /-- **Generalized Composite-Modulus Wave `QRCoordinate` Compatibility, Rebase Shear & Paired-Ray Sign Law (`Composite-Modulus CRT` §§3–4, §7):**
      For `2 ≤ m, n` (`L = Nat.lcm m n`):
      1. `(∃ x : ℕ, (qrEncode x m).2 = a % m ∧ (qrEncode x n).2 = b % n) ↔ AreModuliCompatible m a n b`,
      2. Under `AreModuliCompatible m a n b`, there is a **unique** canonical prefix slot `r_ab < L` such that every solution `x`
         has `qrEncode x L = (x / L, r_ab)`, and `st.rebaseLeft = (st.q_wave * (L / m) + r_ab / m, a % m)` /
         `st.rebaseRight = (st.q_wave * (L / n) + r_ab / n, b % n)` (explicitly preserving both wave quotients!),
      3. **Paired-Ray Sign Compatibility (`§7`):** Same-side rays `(M mod m, M mod n)` and `(-M mod m, -M mod n)` are **always** compatible;
         cross-side rays `(M mod m, -M mod n)` are compatible **if and only if `Nat.gcd m n ∣ 2 * M`**! -/
  theorem composite_qr_crt_compatibility_rebase_and_paired_rays
      {m n a b M q_wave : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
      let L := Nat.lcm m n
      let negM := fun d => (d - (M % d)) % d
      ((∃ x : ℕ, (Topologies.ModularTopologies.qrEncode x m).2 = a % m ∧
                 (Topologies.ModularTopologies.qrEncode x n).2 = b % n) ↔
        AreModuliCompatible m a n b) ∧
      (AreModuliCompatible m a n b →
        ∃! r_ab : ℕ, r_ab < L ∧
          (∀ x : ℕ, ((Topologies.ModularTopologies.qrEncode x m).2 = a % m ∧
                     (Topologies.ModularTopologies.qrEncode x n).2 = b % n) ↔
            (Topologies.ModularTopologies.qrEncode x L).2 = r_ab) ∧
          ∀ h_lt : r_ab < L,
            let st : CompositeWaveQRState m n := ⟨q_wave, r_ab, h_lt⟩
            st.rebaseLeft = (q_wave * (L / m) + r_ab / m, a % m) ∧
            st.rebaseRight = (q_wave * (L / n) + r_ab / n, b % n)) ∧
      AreModuliCompatible m M n M ∧
      AreModuliCompatible m (negM m) n (negM n) ∧
      (AreModuliCompatible m M n (negM n) ↔ Nat.gcd m n ∣ 2 * M)
  /-- **Owner/Coset Compatibility, First-Owner Primorial Count & Lighthouse Constant-Defect Diagonal Shear (`Complementary-Defect OMC` §8, `Composite-Modulus CRT` §§16–17):**
      1. First-owner + coset (`Nat.Prime p`, `1 ≤ m`): `(∃ N, IsProperComposite N ∧ lpfOf N = p ∧ (qrEncode N m).2 = a % m) ↔ (Nat.gcd p m ∣ a ∧ ∀ q : ℕ, Nat.Prime q → q < p → q ∣ m → ¬ (q ∣ a))`,
      2. `(firstOwnerPrimorialCoset p).card = ∏ q ∈ (Finset.Ico 2 p).filter Nat.Prime, (q - 1)`,
      3. Lighthouse diagonal stack shear (`X_m = diagX A p m = A + (m - p)` for `m ∣ A, 0 < p < m`):
         `qrEncode X_m m = (A / m, m - p)` and **constant defect `omcDefect X_m m = p`**,
      4. Retained quotient-band diagonal defect shear (`X / m = Q`, `(X + 1) / (m + 1) = Q`):
         `omcDefect (X + 1) (m + 1) = (m + Q - (X % m)) % (m + 1)`. -/
  theorem owner_coset_and_lighthouse_diagonal_defect_shear
      {p m a A X Q : ℕ} (hp : Nat.Prime p) (hm1 : 1 ≤ m) :
      ((∃ N : ℕ, LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite N ∧
                 LimitsAndBounds.LPFownershipRules.lpfOf N = p ∧
                 (Topologies.ModularTopologies.qrEncode N m).2 = a % m) ↔
        (Nat.gcd p m ∣ a ∧ ∀ q : ℕ, Nat.Prime q → q < p → q ∣ m → ¬ (q ∣ a))) ∧
      (firstOwnerPrimorialCoset p).card =
        (∏ q ∈ (Finset.Ico 2 p).filter Nat.Prime, (q - 1)) ∧
      (m ∣ A → p < m →
        Topologies.ModularTopologies.qrEncode (Topologies.CoordinateGridTopology.diagX A p m) m = (A / m, m - p) ∧
        ReciprocityRules.ModularComplementRules.omcDefect (Topologies.CoordinateGridTopology.diagX A p m) m = p) ∧
      (1 ≤ Q → X / m = Q → (X + 1) / (m + 1) = Q →
        ReciprocityRules.ModularComplementRules.omcDefect (X + 1) (m + 1) = (m + Q - (X % m)) % (m + 1))
  ```

---

## `#088` — `Operations.OMC.QuotientWaveShearCRT`
- **Live Module:** [QuotientWaveShearCRT.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/QuotientWaveShearCRT.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **`GUARD-44` Core Full Quotient-Residue (Prefix / Wave / Shear) Operator Module** — Clean-room synthesis of division-free `Q_shear` peeling (`TP-CC.pdf` pp. 12–15) + **`Step253a` Zero-Slack Top-Down Quotient-Shear Cofactor Partition** ([ResearchConvoBisections.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ResearchConvoBisections.pdf) pp. 2, 44, 73–74) + **[TrackBC_V58PhysicalWaveShear.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackBC/Capacity_and_Transfer/TrackBC_V58PhysicalWaveShear.lean) Paired Wave/Shear Address** + **[TrackA_ExactPlacedPrefix_v0_2_1.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackA/Exact_Prefix_and_Advance/TrackA_ExactPlacedPrefix_v0_2_1.lean) & [TrackA_FlickerPhysicalBridge_v0_6_0.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackA/Exact_Prefix_and_Advance/TrackA_FlickerPhysicalBridge_v0_6_0.lean) Placed-Prefix Complete-Block + Terminal-Shear + Proper-Source-Rescue Decomposition** + **General Noncoprime Wave-Quotient Flicker Clock, Anchor Quotient-to-Wave Transduction, Signed Stage-Discrepancy Recurrence, & `R13A` Split-Endpoint $(L_T, R_T, C_T)$ Owner-Wave Reconstruction** (`OMC` §§10, 15.2; `Composite-Modulus CRT` §§8, 18–19, Part V), welded directly to `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness`.
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMCsubgroupDefinitions
  public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT

  @[expose] public section
  ```
- **Exported Definitions & Types (Full Prefix / Wave / Shear Addresses, Placed-Prefix Rescue, `Q_shear` & Split-Endpoint Wave Cells):**
  ```lean
  /-- Largest prime factor `gpfMaxSupport n` and top-down Quotient-Shear cofactor `m(n) = n / gpfMaxSupport n` (`Step253a`). -/
  def gpfMaxSupport (n : ℕ) : ℕ :=
    if h : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty then
      (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).max' h
    else 1

  def quotientShearCofactor (n : ℕ) : ℕ := n / gpfMaxSupport n

  /-- **Disjoint Top-Down Quotient-Shear Fiber (`Step253a.quotientShearCofactorFiber`, `ResearchConvoBisections.pdf` p. 73):**
      Enumerates obstructed upper mirrors `M + r` (`r ∈ R_s`) by their exact `W_s`-rough cofactor `m = (M + r) / GPF(M + r)` with `0` `+1` slack! -/
  noncomputable def quotientShearUpperFiber (M : ℕ) (R_s : Finset ℕ) (m : ℕ) : Finset ℕ :=
    R_s.filter (fun r =>
      LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r) ∧
      quotientShearCofactor (M + r) = m)

  /-- Computable `≤ ⌊√n⌋` prime-power peeled divisor & surviving quotient shear (`CHG-S7-01` Repair 2, `0` decidability tactic). -/
  def sqrtPeeledDivisor (n : ℕ) : ℕ :=
    if n == 0 then 1
    else
      let P_le := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec n)).filter
        (fun p => Topologies.Domains.PvenDomains.detectionZeroSupport p == ∅)
      ∏ p ∈ P_le, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p

  def sqrtQuotientShear (n : ℕ) : ℕ := n / sqrtPeeledDivisor n

  /-- **Division-Free Quotient-Wave-Shear Peeling State (`Q_shear`, `CHG-S7-01` Repair 2):**
      Tracks a physical coordinate `n = d_peeled * q_shear` where `d_peeled` accumulates only prime-power hits `≤ ⌊√n⌋`,
      leaving `q_shear = 1` (completely factored) or `q_shear > 1` (certified single large prime `gpfMaxSupport n = q_shear`!). -/
  structure QuotientShearPeelState (n : ℕ) where
    d_peeled : ℕ
    q_shear : ℕ
    witness : Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness
    h_cardinal : witness.cardinal = n
    h_prod : d_peeled * q_shear = n
    h_peeled_le_sqrt : ∀ p : ℕ, Nat.Prime p → p ∣ d_peeled → d_peeled ≠ 0 →
      p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n

  /-- Computable canonical `≤ ⌊√n⌋` peel state constructor (`4 ↦ (4, 1)`, `6 ↦ (2, 3)`, `7 ↦ (1, 7)` by `rfl`). -/
  def buildSqrtQuotientShearPeelState (A : ℕ) (hA : 1 ≤ A) (n : ℕ) (hn : 1 ≤ n) :
      QuotientShearPeelState n :=
    let d := sqrtPeeledDivisor n
    let q := sqrtQuotientShear n
    have hd_spec := sqrtPeeledDivisor_dvd_and_pos hn
    have hprod : d * q = n := Nat.mul_div_cancel' hd_spec.1
    { d_peeled := d, q_shear := q
      witness := { A := A, t_wave := n / A, r_slot := n % A, d := d, u_cof := q, rem := 0
                   hA := hA, hd := hd_spec.2, hr_lt := Nat.mod_lt n hA, hrem_lt := hd_spec.2
                   h_grid_eq := (Nat.div_add_mod n A).trans (by rw [add_zero]; exact hprod.symm) }
      h_cardinal := Nat.div_add_mod n A, h_prod := hprod
      h_peeled_le_sqrt := by
        intro p hp hpd _; dsimp only [d] at hpd
        have hn0 : (n == 0) = false := beq_false_of_ne (by linarith)
        unfold sqrtPeeledDivisor at hpd; rw [hn0] at hpd; dsimp only at hpd
        exact (prime_of_mem_sqrt_filter
          (prime_dvd_finset_prod_pow hp (fun r hr => (prime_of_mem_sqrt_filter hr).1) hpd)).2 }

  /-- **`GUARD-44` Complete Paired Prefix / Wave / Shear Address (`TrackBC_V58PhysicalWaveShear` + `WaveSegmentDefinition`):**
      Retains BOTH endpoints' 3-level `(waveJ, cosetC, slotA)` coordinates AND `(lowerQR, upperQR)` modulo `W`
      so neither endpoint's quotient shear is ever dropped! -/
  structure PairedWaveShearAddress (A W M R : ℕ) where
    lower3 : FlickerWaveform.WaveSegmentDefinition.ThreeLevelWaveCosetCoord A W
    upper3 : FlickerWaveform.WaveSegmentDefinition.ThreeLevelWaveCosetCoord A W
    lowerQR : Topologies.ModularTopologies.QRCoordinate
    upperQR : Topologies.ModularTopologies.QRCoordinate
    deriving DecidableEq, Repr

  def mkPairedWaveShearAddress (A W M R : ℕ) : PairedWaveShearAddress A W M R :=
    { lower3 := FlickerWaveform.WaveSegmentDefinition.toThreeLevelWaveCoset A W (M - R)
      upper3 := FlickerWaveform.WaveSegmentDefinition.toThreeLevelWaveCoset A W (M + R)
      lowerQR := Topologies.ModularTopologies.qrEncode (M - R) W
      upperQR := Topologies.ModularTopologies.qrEncode (M + R) W }

  /-- **`ℕ`-Safe Clipped Progression Slot Count (`0` `ℤ` underflow, `OMC` §10.3 & `Composite-Modulus CRT` §8):**
      Counts `{x ∈ Icc lo hi | (qrEncode x W).2 = s}` (`0` if `hi < lo` or `W ≤ s`). -/
  def progSlotCount (W lo hi s : ℕ) : ℕ :=
    if lo ≤ hi ∧ s < W ∧ 1 ≤ W then
      ((hi + W - s) / W) - ((lo + W - 1 - s) / W)
    else 0

  /-- **Exact Placed-Prefix Wave/Shear Window Breakdown (`TrackA_ExactPlacedPrefix_v0_2_1`, `OMC` §10.3):**
      Splits a stage-`s` (`W = stagePrimorial s`) physical lower-source window `[a, a + len)` (`qrEncode len W = (q_blocks, t_rem)`) into:
      1. `completeWaveCount = q_blocks * A_W(2M)`,
      2. `terminalShearRemainderCount` (`0 ≤ e ≤ A_W(2M)` over `[a + q_blocks * W, a + len)`),
      3. `properPrimeSelfRescueCount` (deduplicated prime-self rescues `p ≤ stageMaxPrime s` in `[a, a + len)` via `inStageCoset s`!). -/
  noncomputable def placedWaveWindowBreakdown (s M a len : ℕ) : ℕ × ℕ × ℕ :=
    let W := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
    let rawAllowed := fun x : ℕ => Nat.Coprime x W ∧ Nat.Coprime (2 * M - x) W
    let properAllowed := fun x : ℕ =>
      FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s x ∧
      FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (2 * M - x)
    let qrLen := Topologies.ModularTopologies.qrEncode len W
    let fullBlockCard := ((Finset.range W).filter (fun r => Nat.Coprime r W ∧
      Nat.Coprime (Topologies.ModularTopologies.modularReflect W (2 * M) r) W)).card
    let completeCnt := qrLen.1 * fullBlockCard
    let remCnt := ((Finset.Ico (a + qrLen.1 * W) (a + len)).filter rawAllowed).card
    let rescueCnt := ((Finset.Ico a (a + len)).filter (fun x => properAllowed x ∧ ¬ rawAllowed x)).card
    (completeCnt, remCnt, rescueCnt)

  /-- **Typed Split-Endpoint Owner Allocation (`R13A`, `Composite-Modulus CRT` §§18–19):**
      Partitions any finite distinct-prime owner set `T` striking `(a, E - a)` into disjoint `(L_T, R_T, C_T)`. -/
  structure SplitEndpointOwnerAllocation (E a : ℕ) (T : Finset ℕ) where
    L_T : Finset ℕ := T.filter (fun q => q ∣ a ∧ ¬ (q ∣ (E - a)))
    R_T : Finset ℕ := T.filter (fun q => ¬ (q ∣ a) ∧ q ∣ (E - a))
    C_T : Finset ℕ := T.filter (fun q => q ∣ a ∧ q ∣ (E - a))

  /-- **`v1.5.5` Bilateral Modulated Pair Carrier (`BilateralFTDMPairCarrier`, `PREF-1/2/4` + `GUARD-44`):**
      Threads `#064`'s `FTDMLocalWindowSet A 2 (2 * M)` across admissible physical radii `R_adm`,
      pairing each `r` with `(loSample r, hiSample r) : FTDMCodedSample A × FTDMCodedSample A`,
      `waveShearAddr r : PairedWaveShearAddress A W M r`, and `#052`'s bilateral `TDMTimeSlot`! -/
  structure BilateralFTDMPairCarrier (A W M : ℕ) where
    window : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMLocalWindowSet A 2 (2 * M)
    radii : Finset ℕ
    loSample : ℕ → FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A
    hiSample : ℕ → FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A
    waveShearAddr : (r : ℕ) → PairedWaveShearAddress A W M r
    tdmSlot : ℕ → FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor.TDMTimeSlot

  def buildBilateralFTDMPairCarrier (A W M : ℕ) (hW : 0 < W) (R_adm : Finset ℕ) :
      BilateralFTDMPairCarrier A W M :=
    let win := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet A 2 (2 * M) le_rfl
    { window := win
      radii := R_adm
      loSample := fun r => win.sampleAt (M - r)
      hiSample := fun r => win.sampleAt (M + r)
      waveShearAddr := fun r => mkPairedWaveShearAddress A W M r
      tdmSlot := fun r =>
        FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor.mkBurauDepthTimeSlot W M (M - r) hW }
  ```
- **Exported Theorems:**
  ```lean
  theorem buildSqrtQuotientShearPeelState_sqrt_clear {A n : ℕ} (hA : 1 ≤ A) (hn : 1 ≤ n) :
      let S := buildSqrtQuotientShearPeelState A hA n hn
      S.d_peeled = sqrtPeeledDivisor n ∧ S.q_shear = sqrtQuotientShear n ∧
      ∀ p : ℕ, Nat.Prime p → p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n → ¬ (p ∣ S.q_shear)
  theorem q_shear_gt_one_above_sqrt_is_prime {n : ℕ} (S : QuotientShearPeelState n)
      (hn : 2 ≤ n)
      (h_sqrt_peeled : ∀ p : ℕ, Nat.Prime p → p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
        ¬ (p ∣ S.q_shear))
      (h_gt_one : 1 < S.q_shear) :
      S.q_shear ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      S.q_shear = gpfMaxSupport n
  theorem q_shear_eq_n_iff_prime {n : ℕ} (S : QuotientShearPeelState n)
      (hn : 2 ≤ n)
      (h_sqrt_peeled : ∀ p : ℕ, Nat.Prime p → p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
        ¬ (p ∣ S.q_shear)) :
      (S.d_peeled = 1 ∧ S.q_shear = n) ↔
        n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  /-- **`Step253a.obstructed_card_eq_quotientShear_sum_zero_slack` (`ResearchConvoBisections.pdf` pp. 44, 73–74):**
      On any `W_s`-rough candidate Finset `R_s` (`∀ r ∈ R_s, r ≤ b_hi ∧ Nat.Coprime (M + r) W_s`) with least non-divisor prime `q_next`:
      1. Every composite `M + r` has `Nat.Coprime (quotientShearCofactor (M + r)) W_s` and `q_next ≤ quotientShearCofactor (M + r) ≤ (M + b_hi) / q_next`,
      2. The obstructed set partitions disjointly across `W_s`-rough cofactors `m ∈ [q_next, (M + b_hi) / q_next]` with **zero `+1` progression slack**,
      3. For every `PureP(2)` hit `M + r`, strictly `quotientShearCofactor (M + r) < gpfMaxSupport (M + r)`. -/
  theorem obstructed_card_eq_quotientShear_sum_zero_slack
      {W_s q_next M b_hi : ℕ} (R_s : Finset ℕ)
      (hq2 : 2 ≤ q_next)
      (hq_min : ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ W_s) → q_next ≤ p)
      (hR_rough : ∀ r ∈ R_s, r ≤ b_hi ∧ Nat.Coprime (M + r) W_s) :
      let M_cof := (Finset.Icc q_next ((M + b_hi) / q_next)).filter (fun m => Nat.Coprime m W_s)
      (R_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card =
        (∑ m ∈ M_cof, (quotientShearUpperFiber M R_s m).card) ∧
      (∀ r ∈ R_s, ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 (M + r) →
        quotientShearCofactor (M + r) < gpfMaxSupport (M + r))
  /-- **Paired Wave/Shear Reconstruction, Exact Placed-Prefix Rescue & Anchor Quotient-to-Wave Transduction:**
      1. `addr := mkPairedWaveShearAddress A W M R` (`R ≤ M, 1 ≤ W, W ∣ A`) reconstructs `M - R` and `M + R` losslessly,
         satisfies `addr.upperQR = qrSubBorrow W (qrEncode (2 * M) W) addr.lowerQR`, and for `3 ≤ M - R ≤ M` bounds `6 * M - 9 ≤ (M - R) * (M + R) ≤ M ^ 2`,
      2. `progSlotCount W lo hi r_s = ((Finset.Icc lo hi).filter (fun x => x % W = r_s)).card`, with single-defect bound `∈ {len / W, len / W + 1}` on `[a, a + len - 1]`,
      3. **Exact Placed-Prefix Decomposition (`TrackA_ExactPlacedPrefix_v0_2_1`):** for `2 ≤ a`, `2 ≤ M`, and `a + len ≤ M + 1` (`1 ≤ s`),
         `completeCnt + remCnt + rescueCnt = ((Finset.Ico a (a + len)).filter (fun x => inStageCoset s x ∧ inStageCoset s (2 * M - x))).card`,
      4. **Anchor Quotient-to-Wave Transduction (`SquareRootReciprocityAndShearWaveMap` Thm 4.1):** for `m ∣ A` (`1 ≤ m`) and `p = A + c`,
         `qrEncode (k * p) m = (k * (A / m) + (k * c) / m, (k * c) % m)`! -/
  theorem pairedWaveShear_placed_prefix_and_transduction
      {s A W M R lo hi r_s a len m c k : ℕ}
      (hs1 : 1 ≤ s) (hW : 1 ≤ W) (hWA : W ∣ A) (hM2 : 2 ≤ M) (hRM : R ≤ M)
      (ha2 : 2 ≤ a) (ha_len : a + len ≤ M + 1) (hm1 : 1 ≤ m) (hmA : m ∣ A) :
      let addr := mkPairedWaveShearAddress A W M R
      let (completeCnt, remCnt, rescueCnt) := placedWaveWindowBreakdown s M a len
      Topologies.ModularTopologies.qrDecode W addr.lowerQR = M - R ∧
      Topologies.ModularTopologies.qrDecode W addr.upperQR = M + R ∧
      addr.upperQR =
        Topologies.ModularTopologies.qrSubBorrow W
          (Topologies.ModularTopologies.qrEncode (2 * M) W) addr.lowerQR ∧
      (3 ≤ M - R → 6 * M - 9 ≤ (M - R) * (M + R) ∧ (M - R) * (M + R) ≤ M ^ 2) ∧
      (lo ≤ hi → r_s < W → progSlotCount W lo hi r_s = ((Finset.Icc lo hi).filter (fun x => x % W = r_s)).card) ∧
      completeCnt + remCnt + rescueCnt =
        ((Finset.Ico a (a + len)).filter (fun x =>
          FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s x ∧
          FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (2 * M - x))).card ∧
      Topologies.ModularTopologies.qrEncode (k * (A + c)) m = (k * (A / m) + (k * c) / m, (k * c) % m)
  /-- **General Noncoprime Wave-Quotient Flicker Clock, Signed Stage-Discrepancy Recurrence & `R13A` Split-Endpoint Wave Reconstruction:**
      1. **Composite/Prime-Power Wave-Quotient Clock (`Composite-Modulus CRT` Part V):** For `N_j = A_anc + j * W` and ANY `1 ≤ m`,
         `(∃ j, (qrEncode (A_anc + j * W) m).2 = c % m) ↔ Nat.gcd W m ∣ (c % m + m - A_anc % m)`, with exact quotient-orbit period `m / Nat.gcd W m`,
      2. **Exact Signed Stage-Discrepancy Recurrence (`OMC` §15.2):** For `Δ_j = Q_j * S_j - L * A_j` over `ℤ` (`Q_j = q_j * Q_{j-1}`, `A_j = (q_j - ν_j) * A_{j-1}`),
         `Q_j * S_j - L * A_j = (q_j - ν_j) * (Q_prev * S_prev - L * A_prev) + Q_prev * (ν_j * S_prev - q_j * (S_prev - S_j))`,
      3. **`R13A` Split-Endpoint Owner-Wave Cell (`Composite-Modulus CRT` §§18–19):** For distinct primes `T` striking `(a, E - a)` (`a ≤ E`),
         `alloc := SplitEndpointOwnerAllocation.mk` partitions `T = L_T ⊔ R_T ⊔ C_T` with `C_T = T.filter (· ∣ E)`,
         `u := ∏_{q ∈ L_T ∪ C_T} q`, `v := ∏_{q ∈ R_T ∪ C_T} q`, `P_T := ∏_{q ∈ T} q`, `R_ET := ∏_{q ∈ C_T} q`,
         satisfying `Nat.gcd u v = R_ET`, `R_ET ∣ E`, `Nat.lcm u v = P_T`, `u * v = P_T * R_ET`, and unique Wave-`QRCoordinate` slot `a % P_T < P_T`! -/
  theorem noncoprime_wave_clock_discrepancy_and_splitEndpoint_crt
      {A_anc W m c E a : ℕ} (T : Finset ℕ) (Q_prev A_prev S_prev S_j L q_j ν_j : ℤ)
      (hm1 : 1 ≤ m) (haE : a ≤ E)
      (hT_primes : ∀ q ∈ T, Nat.Prime q ∧ (q ∣ a ∨ q ∣ (E - a))) :
      let alloc : SplitEndpointOwnerAllocation E a T := {}
      let u := ∏ q ∈ (alloc.L_T ∪ alloc.C_T), q
      let v := ∏ q ∈ (alloc.R_T ∪ alloc.C_T), q
      let P_T := ∏ q ∈ T, q
      let R_ET := ∏ q ∈ alloc.C_T, q
      ((∃ j : ℕ, (Topologies.ModularTopologies.qrEncode (A_anc + j * W) m).2 = c % m) ↔
        Nat.gcd W m ∣ (c % m + m - A_anc % m)) ∧
      ((q_j * Q_prev) * S_j - L * ((q_j - ν_j) * A_prev) =
        (q_j - ν_j) * (Q_prev * S_prev - L * A_prev) + Q_prev * (ν_j * S_prev - q_j * (S_prev - S_j))) ∧
      alloc.C_T = T.filter (fun q => q ∣ E) ∧
      alloc.L_T.card + alloc.R_T.card + alloc.C_T.card = T.card ∧
      Nat.gcd u v = R_ET ∧ R_ET ∣ E ∧ Nat.lcm u v = P_T ∧ u * v = P_T * R_ET
  /-- **`v1.5.5` Carrier Continuity: `BilateralFTDMPairCarrier` Quotient-Shear Fiber Equivalence & Lossless Address Soundness:** -/
  theorem bilateralFTDMPairCarrier_quotientShear_and_address_sound
      {A W M m : ℕ} (hA : 1 ≤ A) (hW : 0 < W) (hM : 2 ≤ M)
      (R_s : Finset ℕ) (hR : ∀ r ∈ R_s, r ≤ M - 2) :
      let C := buildBilateralFTDMPairCarrier A W M hW R_s
      quotientShearUpperFiber M R_s m =
        R_s.filter (fun r => (C.hiSample r).species14 ≠ .P_A ∧ (C.hiSample r).gpfCofactor = m) ∧
      (∀ r ∈ R_s,
        A * (C.loSample r).waveQuot + (C.loSample r).waveSlot = M - r ∧
        A * (C.hiSample r).waveQuot + (C.hiSample r).waveSlot = M + r ∧
        Topologies.ModularTopologies.qrDecode W (C.waveShearAddr r).lowerQR = M - r ∧
        Topologies.ModularTopologies.qrDecode W (C.waveShearAddr r).upperQR = M + r ∧
        W * (C.tdmSlot r).Qref + (C.tdmSlot r).rref = M + r)
  theorem gpfMaxSupport_eq_gpfOf (n : ℕ) :
      gpfMaxSupport n = LimitsAndBounds.GPFownershipRules.gpfOf n := rfl
  ```

---

## `#089` — `Operations.OMC.OMCBitwiseOperations`
- **Live Module:** [OMCBitwiseOperations.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCBitwiseOperations.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Pointwise `(0, 1)` Boolean / `ℕ` indicator algebra `(1 - c_lo) * (1 - c_hi) + c_lo + c_hi = 1 + c_lo * c_hi` (`0` subtraction underflow in `ℕ`!) + **Sitewise Window Identity $1 + \max(k - 1, 0) = k + \mathbf{1}_{k = 0}$** (`Window-Selection Theorem` §2 / §4) + **Truncated Inclusion–Exclusion Binomial Polynomials $t_r(k) = 1 + (-1)^{r+1}\binom{k-1}{r}$** (`OMC` §11.2, `Composite-Modulus CRT` §11).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.QuotientWaveShearCRT

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.OMCBitwiseOperations

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Binary composite-obstruction bit `compBit x ∈ {0, 1}` (`1` iff `2 ≤ x ∧ ¬ Nat.Prime x`). -/
  noncomputable def compBit (x : ℕ) : ℕ :=
    if LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite x then 1 else 0

  noncomputable def primeBit (x : ℕ) : ℕ :=
    if x ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier then 1 else 0

  /-- Pointwise repeated-owner excess `max(k - 1, 0)` in `ℕ` (`k - 1` automatically `0` at `k = 0`). -/
  def windowSiteExcess (k : ℕ) : ℕ := k - 1

  /-- Truncated order-`r` inclusion–exclusion site weight `t_r(k) = ∑_{j=1}^r (-1)^{j+1} * C(k, j)` (`Composite-Modulus CRT` §11). -/
  def bonferroniTruncWeight (r k : ℕ) : ℤ :=
    ∑ j ∈ Finset.Icc 1 r, ((-1 : ℤ) ^ (j + 1)) * (Nat.choose k j : ℤ)
  ```
- **Exported Theorems:**
  ```lean
  theorem primeBit_add_compBit_eq_one {x : ℕ} (hx : 2 ≤ x) :
      primeBit x + compBit x = 1
  theorem bilateral_pointwise_four_cell_identity {x_lo x_hi : ℕ}
      (hlo : 2 ≤ x_lo) (hhi : 2 ≤ x_hi) :
      primeBit x_lo * primeBit x_hi + compBit x_lo + compBit x_hi =
        1 + compBit x_lo * compBit x_hi
  /-- **Pointwise Window Identity & Truncated Bonferroni Binomial Defect (`Window-Selection` §4, `Composite-Modulus CRT` §11):**
      1. Sitewise identity `1 + windowSiteExcess k = k + (if k == 0 then 1 else 0)` for every `k : ℕ`,
      2. For `1 ≤ k` and `1 ≤ r`, `bonferroniTruncWeight r k = 1 + ((-1 : ℤ) ^ (r + 1)) * (Nat.choose (k - 1) r : ℤ)`,
      3. `bonferroniTruncWeight 4 k = 1 - (Nat.choose (k - 1) 4 : ℤ) ≤ 1 ≤ 1 + (Nat.choose (k - 1) 5 : ℤ) = bonferroniTruncWeight 5 k`,
         and for `1 ≤ k ≤ 2`, `bonferroniTruncWeight 2 k = 1 ∧ bonferroniTruncWeight 4 k = 1 ∧ bonferroniTruncWeight 5 k = 1`
         (also verifying `bonferroniTruncWeight 3 7 = 21`, correcting the historical `22` table typo in `Composite-Modulus CRT` §29!). -/
  theorem window_sitewise_and_bonferroni_binomial_identities
      {r k : ℕ} (hr1 : 1 ≤ r) (hk1 : 1 ≤ k) :
      1 + windowSiteExcess k = k + (if k == 0 then 1 else 0) ∧
      bonferroniTruncWeight r k = 1 + ((-1 : ℤ) ^ (r + 1)) * (Nat.choose (k - 1) r : ℤ) ∧
      bonferroniTruncWeight 4 k ≤ 1 ∧
      1 ≤ bonferroniTruncWeight 5 k ∧
      (k ≤ 2 → bonferroniTruncWeight 2 k = 1 ∧ bonferroniTruncWeight 4 k = 1 ∧ bonferroniTruncWeight 5 k = 1) ∧
      bonferroniTruncWeight 3 7 = 21
  ```

---

## `#090` — `Operations.OMC.OMCPairwiseOperations`
- **Live Module:** [OMCPairwiseOperations.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCPairwiseOperations.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Zero-slack 4-cell OMC conservation law `N_PP + T_lo + T_hi = |A_E| + N_CC` + **`Adapter B` (`K07-002` [UnitModularMURAdapter.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Bridges/UnitModular_MUR/UnitModularMURAdapter.lean) + `V8.2` [UnitModularV82OwnerOverlapBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Bridges/UnitModular_MUR/UnitModularV82OwnerOverlapBridge.lean): 6 Exact Modular-to-Physical Stage Sets, 4-Part `New + Same + Cross + Endpoint` Ledger, & Pure-`ℤ`/`ℚ` Stage Signed Discrepancy)** + **Higher-Order Bonferroni Moments $S_j$, `Track C` $D_5$ Defect (`B48`), Cubic Cutoff $2M < (N+1)^3$ (`B38` [MURZeroFiberExactBonferroni.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberExactBonferroni.lean)), Four-Prime Frontier (`G0.5`), & Owner-Refined Stage Bounds** (`Composite-Modulus CRT` §§10–14, §25).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMCBitwiseOperations
  public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.OMCPairwiseOperations

  @[expose] public section
  ```
- **Exported Definitions & Types (4-Cell Ledger, `Adapter B` 6-Set / 4-Part Overlap Bridge & Higher-Order Bonferroni):**
  ```lean
  /-- Exact 4-Cell Bilateral OMC Ledger over an admissible radius Finset `R_adm ⊆ [1, M - 3]`. -/
  structure OMCPairwiseLedger (M : ℕ) (R_adm : Finset ℕ) where
    N_PP : ℕ  -- Both M - r and M + r prime (Goldbach pairs G_E)
    T_lo : ℕ  -- Lower composite count #{r ∈ R_adm | compBit (M - r) = 1}
    T_hi : ℕ  -- Upper composite count #{r ∈ R_adm | compBit (M + r) = 1}
    N_CC : ℕ  -- Bilateral composite-composite collision count R_E

  /-- **Adapter B (`K07-002` + `V8.2`) `QRCoordinate`-Zero Paired-Stage Sets on `midpointOddRadiusFinset M`:** -/
  def omcProperPairedAt (M p R : ℕ) : Prop :=
    ((Topologies.ModularTopologies.qrEncode (M - R) p).2 = 0 ∧ p < M - R) ∨
    ((Topologies.ModularTopologies.qrEncode (M + R) p).2 = 0 ∧ p < M + R)

  def modularActiveOddStages (M : ℕ) : Finset ℕ :=
    (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime

  def modularRawHitsOdd (M p : ℕ) : Finset ℕ :=
    (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter (fun R =>
      (Topologies.ModularTopologies.qrEncode (M - R) p).2 = 0 ∨
      (Topologies.ModularTopologies.qrEncode (M + R) p).2 = 0)

  def modularStrictHitsOdd (M p : ℕ) : Finset ℕ :=
    (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter (fun R => omcProperPairedAt M p R)

  def modularBeforeOdd (M p : ℕ) : Finset ℕ :=
    (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter (fun R =>
      ∀ q ∈ modularActiveOddStages M, q < p → ¬ omcProperPairedAt M q R)

  def modularNewHitsOdd (M p : ℕ) : Finset ℕ := modularBeforeOdd M p ∩ modularStrictHitsOdd M p
  def modularPriorHitsOdd (M p : ℕ) : Finset ℕ := modularStrictHitsOdd M p \ modularBeforeOdd M p
  def modularEndpointCorrectionOdd (M p : ℕ) : Finset ℕ := modularRawHitsOdd M p \ modularStrictHitsOdd M p

  /-- **Canonical Obstructed Endpoint & `V8.2` Same-Endpoint vs. Cross-Endpoint Prior-Overlap Split (`UnitModularV82OwnerOverlapBridge`):**
      Selects the lower obstructed endpoint first (`p ∣ M - R ∧ p < M - R`), else `M + R`; splits `modularPriorHitsOdd M p`
      disjointly into `same` (`minFac(canon) < p`) vs. `cross` (`minFac(canon) = p` while an earlier stage owns the opposite endpoint)! -/
  def canonicalObstructedEndpoint (M p R : ℕ) : ℕ :=
    if (Topologies.ModularTopologies.qrEncode (M - R) p).2 = 0 ∧ p < M - R then M - R else M + R

  def modularSameEndpointPriorHits (M p : ℕ) : Finset ℕ :=
    (modularPriorHitsOdd M p).filter (fun R => (canonicalObstructedEndpoint M p R).minFac < p)

  def modularCrossEndpointPriorHits (M p : ℕ) : Finset ℕ :=
    (modularPriorHitsOdd M p).filter (fun R => (canonicalObstructedEndpoint M p R).minFac = p)

  /-- **Pure-`ℤ` Integer-Scaled Stage Signed Discrepancy `Δ_p(M) = p * N_p - ν_p(2M) * S_p`, Raw Signed Error `ε_p^{raw}`, Pure-`ℚ` Potential Telescope & CRT Orbit Phase Error (`PrimeEX Complementary Carries` §§11–19, `GUARD-06`):** -/
  def stageSignedDiscrepancyInt (M p : ℕ) : ℤ :=
    (p : ℤ) * ((modularNewHitsOdd M p).card : ℤ) -
      (OMCsubgroupDefinitions.pairedRayClassCount p (2 * M) : ℤ) * ((modularBeforeOdd M p).card : ℤ)

  def stageRawSignedErrorInt (M p : ℕ) : ℤ :=
    (p : ℤ) * ((modularRawHitsOdd M p).card : ℤ) -
      (OMCsubgroupDefinitions.pairedRayClassCount p (2 * M) : ℤ) * ((modularBeforeOdd M p).card : ℤ)

  def stageIdealSurvivalRateQ (M p : ℕ) : ℚ :=
    1 - (OMCsubgroupDefinitions.pairedRayClassCount p (2 * M) : ℚ) / (p : ℚ)

  def idealPhysicalMassQ (M : ℕ) : ℚ :=
    ((LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).card : ℚ) *
      ∏ p ∈ modularActiveOddStages M, stageIdealSurvivalRateQ M p

  def stageDiscrepancyWeightQ (M p : ℕ) : ℚ :=
    (1 / (p : ℚ)) * ∏ q ∈ (modularActiveOddStages M).filter (p < ·), stageIdealSurvivalRateQ M q

  def cumulativeSignedDiscrepancyQ (M : ℕ) : ℚ :=
    ∑ p ∈ modularActiveOddStages M,
      stageDiscrepancyWeightQ M p * (stageSignedDiscrepancyInt M p : ℚ)

  def translatedPhaseHits (S : Finset ℕ) (M p a : ℕ) : Finset ℕ :=
    S.filter (fun R => (R + a) % p = M % p ∨ (R + a) % p = (p - M % p) % p)

  def translatedPhaseErrorInt (S : Finset ℕ) (M p a : ℕ) : ℤ :=
    (p : ℤ) * ((translatedPhaseHits S M p a).card : ℤ) -
      (OMCsubgroupDefinitions.pairedRayClassCount p (2 * M) : ℤ) * (S.card : ℤ)

  /-- **Higher-Order Bonferroni Intersection Moments `S_j`, Truncations `T_r`, & 5th-Order Defect `D_5` (`Composite-Modulus CRT` §§10–12):** -/
  def familyIntersectionMoment (S I : Finset ℕ) (A : ℕ → Finset ℕ) (j : ℕ) : ℕ :=
    ∑ x ∈ S, Nat.choose ((I.filter (fun i => x ∈ A i)).card) j

  def bonferroniTruncation (S I : Finset ℕ) (A : ℕ → Finset ℕ) (r : ℕ) : ℤ :=
    ∑ j ∈ Finset.Icc 1 r, ((-1 : ℤ) ^ (j + 1)) * (familyIntersectionMoment S I A j : ℤ)

  def bonferroniFourthDefect (S I : Finset ℕ) (A : ℕ → Finset ℕ) : ℕ :=
    ∑ x ∈ I.biUnion (fun i => S ∩ A i), Nat.choose ((I.filter (fun i => x ∈ A i)).card - 1) 4

  def bonferroniFifthDefect (S I : Finset ℕ) (A : ℕ → Finset ℕ) : ℕ :=
    ∑ x ∈ I.biUnion (fun i => S ∩ A i), Nat.choose ((I.filter (fun i => x ∈ A i)).card - 1) 5
  ```
- **Exported Theorems:**
  ```lean
  theorem mkOMCPairwiseLedger_conservation {M : ℕ} (R_adm : Finset ℕ)
      (h_bounds : ∀ r ∈ R_adm, 1 ≤ r ∧ r ≤ M - 2) :
      ∃ L : OMCPairwiseLedger M R_adm,
        L.N_PP = (R_adm.filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))).card ∧
        L.N_PP + L.T_lo + L.T_hi = R_adm.card + L.N_CC
  theorem goldbach_pos_of_strict_omc_margin {M : ℕ} {R_adm : Finset ℕ}
      (L : OMCPairwiseLedger M R_adm)
      (h_con : L.N_PP + L.T_lo + L.T_hi = R_adm.card + L.N_CC)
      (h_margin : L.T_lo + L.T_hi < R_adm.card + L.N_CC) :
      1 ≤ L.N_PP
  /-- **`Step253a` Symmetric Bilateral Stage-`s` M6.4 Quotient-Shear Coset Conservation (`ResearchConvoBisections.pdf` p. 74):**
      Over any rescued stage-`s` bilateral candidate Finset `A_s ⊆ [1, M - 3]` (`∀ r ∈ A_s, inStageCoset s (M - r) ∧ inStageCoset s (M + r)`),
      `N_PP + T_lo^{QS} + T_hi^{QS} = A_s.card + J_both` where `T_lo^{QS}` and `T_hi^{QS}` sum disjoint Quotient-Shear cofactor fibers! -/
  theorem m64_stage_coset_quotient_shear_conservation
      {M : ℕ} (A_s : Finset ℕ) (h_bounds : ∀ r ∈ A_s, 1 ≤ r ∧ r ≤ M - 2) :
      let N_PP := (A_s.filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))).card
      let T_lo := (A_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r))).card
      let T_hi := (A_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card
      let J_both := (A_s.filter (fun r =>
        LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r) ∧
        LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card
      N_PP + T_lo + T_hi = A_s.card + J_both
  /-- **Adapter B (`K07-002` + `V8.2`) Disjoint First-Owner Union & Exact 4-Part (`New + Same + Cross + Endpoint`) MUR Ledger:**
      For `3 ≤ M` and active odd prime stages `P_M = modularActiveOddStages M`:
      1. Pairwise disjoint `modularNewHitsOdd M p` partition blocked radii `B_M = R_M \ G_M` (`|B_M| = ∑_{p ∈ P_M} |N_p|`),
      2. Disjoint prior split `modularPriorHitsOdd M p = modularSameEndpointPriorHits M p ⊔ modularCrossEndpointPriorHits M p`,
      3. Local 4-part identity: `|R_p^{raw}| = |N_p| + |O_p^{same}| + |O_p^{cross}| + |C_p|`,
      4. Global 4-part & witness conservation (`E = 34 ↦ 8 = 4 + 1 + 1 + 2`, `E = 60 ↦ 12 = 8 + 3 + 0 + 1`):
         `G(M) + ∑_{p ∈ P_M} |R_p^{raw}| = |R_M| + ∑_{p ∈ P_M} |O_p^{same}| + ∑_{p ∈ P_M} |O_p^{cross}| + ∑_{p ∈ P_M} |C_p|`. -/
  theorem adapterB_unitModular_four_part_mur_conservation
      {M p : ℕ} (hM : 3 ≤ M) (hp : p ∈ modularActiveOddStages M) :
      let R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
      let P_M := modularActiveOddStages M
      let G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
      let B_M := R_M \ G_M
      Disjoint (modularSameEndpointPriorHits M p) (modularCrossEndpointPriorHits M p) ∧
      (modularRawHitsOdd M p).card =
        (modularNewHitsOdd M p).card +
        (modularSameEndpointPriorHits M p).card +
        (modularCrossEndpointPriorHits M p).card +
        (modularEndpointCorrectionOdd M p).card ∧
      B_M.card = (∑ q ∈ P_M, (modularNewHitsOdd M q).card) ∧
      G_M.card + (∑ q ∈ P_M, (modularRawHitsOdd M q).card) =
        R_M.card +
        (∑ q ∈ P_M, (modularSameEndpointPriorHits M q).card) +
        (∑ q ∈ P_M, (modularCrossEndpointPriorHits M q).card) +
        (∑ q ∈ P_M, (modularEndpointCorrectionOdd M q).card)
  /-- **Higher-Order Bonferroni Sandwich, `Track C` $D_5$ Defect, Owner-Refined Stage Bound, Cubic Cutoff & Four-Prime Frontier (`Composite-Modulus CRT` §§11–14, §25):**
      For any finite carrier `S`, index set `I`, and obstruction family `A : ℕ → Finset ℕ` (`B = I.biUnion (fun i => S ∩ A i)`):
      1. `bonferroniTruncation S I A 4 + (bonferroniFourthDefect S I A : ℤ) = (B.card : ℤ)` and
         `bonferroniTruncation S I A 5 = (B.card : ℤ) + (bonferroniFifthDefect S I A : ℤ)` (`T_4 ≤ |B| ≤ T_5`, `|B| ≤ T_5 - δ` for `δ ≤ D_5`),
      2. **Owner-Refined Stage Bound (`§25`):** for `I_lt ⊆ I_le` with `N_new = |B_{≤}| - |B_{<}|`,
         `(N_new : ℤ) + bonferroniTruncation S I_lt A 4 ≤ bonferroniTruncation S I_le A 5`,
      3. **Cubic Cutoff (`2 * M < (N + 1) ^ 3`, `B38`):** on `S = omcStrictOddPrimeSources M` and tail primes `I_tail = {N < q ≤ 2M prime}`
         striking `2M - s`, multiplicity `≤ 2` forces `(B.card : ℤ) = (S_1 : ℤ) - (S_2 : ℤ)` (`T_4 = |B| = T_5`),
      4. **Four-Prime Frontier (`2 * M - 3 < q₁ * q₂ * q₃ * q₄`, `G0.5`):** when the product of any 4 distinct primes in `I_up` exceeds `2 * M - 3`,
         multiplicity `≤ 3` on `2 * M - x` (`3 ≤ x ≤ M`) forces `(B_up.card : ℤ) = bonferroniTruncation X_src I_up A_up 3` (`= S_1 - S_2 + S_3`)! -/
  theorem higher_order_bonferroni_and_cubic_fourPrime_frontiers
      (S I_lt I_le : Finset ℕ) (A : ℕ → Finset ℕ) {M N : ℕ}
      (h_sub : I_lt ⊆ I_le) (hM : 3 ≤ M) :
      let B_lt := I_lt.biUnion (fun i => S ∩ A i)
      let B_le := I_le.biUnion (fun i => S ∩ A i)
      bonferroniTruncation S I_le A 4 + (bonferroniFourthDefect S I_le A : ℤ) = (B_le.card : ℤ) ∧
      bonferroniTruncation S I_le A 5 = (B_le.card : ℤ) + (bonferroniFifthDefect S I_le A : ℤ) ∧
      ((B_le.card - B_lt.card : ℕ) : ℤ) + bonferroniTruncation S I_lt A 4 ≤ bonferroniTruncation S I_le A 5 ∧
      (2 * M < (N + 1) ^ 3 →
        let S_src := OMC5iBER_Definition.omcStrictOddPrimeSources M
        let I_tail := (Finset.Icc (N + 1) (2 * M)).filter Nat.Prime
        let A_tail := fun q : ℕ => S_src.filter (fun s => q ∣ (2 * M - s) ∧ q < 2 * M - s)
        let B_tail := I_tail.biUnion (fun q => S_src ∩ A_tail q)
        (B_tail.card : ℤ) = (familyIntersectionMoment S_src I_tail A_tail 1 : ℤ) -
          (familyIntersectionMoment S_src I_tail A_tail 2 : ℤ) ∧
        bonferroniTruncation S_src I_tail A_tail 4 = bonferroniTruncation S_src I_tail A_tail 5)
  /-- **Pure-`ℚ` Signed Stage-Discrepancy Potential Telescope, 4-Part Raw Error Bridge & Complete-Orbit CRT Phase Cancellation (`PrimeEX Complementary Carries` §§13–19):**
      For `3 ≤ M`, `p ∈ modularActiveOddStages M`, finite offset carrier `S`, odd prime `q_orb ≥ 3` dividing `P_per ≥ 1`, and nonempty finite orbit `A_orb`:
      1. **4-Part Raw-to-Proper Discrepancy Identity (`E = 60, p = 7 ↦ -7 + 7*(2 + 0 + 1) = 14`):**
         `stageSignedDiscrepancyInt M p + (p : ℤ) * (((modularSameEndpointPriorHits M p).card + (modularCrossEndpointPriorHits M p).card + (modularEndpointCorrectionOdd M p).card : ℕ) : ℤ) = stageRawSignedErrorInt M p`,
      2. **Exact Pure-`ℚ` Potential Telescope (`E = 34 ↦ 4 = 8/5 - (-12/5)`, `E = 60 ↦ 6 = 16/3 - (-2/3)`):**
         `(G_M.card : ℚ) = idealPhysicalMassQ M - cumulativeSignedDiscrepancyQ M`,
         `(0 < G_M.card ↔ cumulativeSignedDiscrepancyQ M < idealPhysicalMassQ M)`,
         and `(G_M.card = 0 ↔ cumulativeSignedDiscrepancyQ M = idealPhysicalMassQ M)`,
      3. **Complete-Orbit CRT Phase Cancellation (`K09-001`):**
         `(∑ a ∈ Finset.range q_orb, (translatedPhaseHits S M q_orb a).card) = OMCsubgroupDefinitions.pairedRayClassCount q_orb (2 * M) * S.card` and
         `(∑ a ∈ Finset.range P_per, translatedPhaseErrorInt S M q_orb a) = 0`,
      4. **Pure-`ℚ` Rational Averaging Extraction:** `(∑ a ∈ A_orb, D_fn a) < (A_orb.card : ℚ) * T_thresh → ∃ a ∈ A_orb, D_fn a < T_thresh`. -/
  theorem signed_stage_discrepancy_telescope_and_orbit_cancellation
      {M p q_orb P_per : ℕ} (S A_orb : Finset ℕ) (D_fn : ℕ → ℚ) (T_thresh : ℚ)
      (hM : 3 ≤ M) (hp : p ∈ modularActiveOddStages M)
      (hq_orb : Nat.Prime q_orb) (hq_odd : 3 ≤ q_orb) (hP1 : 1 ≤ P_per) (hdvd_per : q_orb ∣ P_per)
      (hA_ne : A_orb.Nonempty) :
      let R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
      let G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
      let corrCard := (modularSameEndpointPriorHits M p).card +
        (modularCrossEndpointPriorHits M p).card +
        (modularEndpointCorrectionOdd M p).card
      stageSignedDiscrepancyInt M p + (p : ℤ) * (corrCard : ℤ) = stageRawSignedErrorInt M p ∧
      (G_M.card : ℚ) = idealPhysicalMassQ M - cumulativeSignedDiscrepancyQ M ∧
      (0 < G_M.card ↔ cumulativeSignedDiscrepancyQ M < idealPhysicalMassQ M) ∧
      (G_M.card = 0 ↔ cumulativeSignedDiscrepancyQ M = idealPhysicalMassQ M) ∧
      (∑ a ∈ Finset.range q_orb, (translatedPhaseHits S M q_orb a).card) =
        OMCsubgroupDefinitions.pairedRayClassCount q_orb (2 * M) * S.card ∧
      (∑ a ∈ Finset.range P_per, translatedPhaseErrorInt S M q_orb a) = 0 ∧
      ((∑ a ∈ A_orb, D_fn a) < (A_orb.card : ℚ) * T_thresh → ∃ a ∈ A_orb, D_fn a < T_thresh)
  theorem fourPrime_frontier_bonferroni_trunc3 {M : ℕ} (hM : 3 ≤ M)
      (X_src I_up : Finset ℕ)
      (hX : ∀ x ∈ X_src, 3 ≤ x ∧ x ≤ M)
      (hI_prime : ∀ q ∈ I_up, Nat.Prime q)
      (h_four : ∀ q₁ ∈ I_up, ∀ q₂ ∈ I_up, ∀ q₃ ∈ I_up, ∀ q₄ ∈ I_up,
        q₁ < q₂ → q₂ < q₃ → q₃ < q₄ → 2 * M - 3 < q₁ * q₂ * q₃ * q₄) :
      let A_up := fun q : ℕ => X_src.filter (fun x => q ∣ (2 * M - x))
      let B_up := I_up.biUnion (fun q => X_src ∩ A_up q)
      (B_up.card : ℤ) = bonferroniTruncation X_src I_up A_up 3
  ```

---

## `#091` — `Operations.OMC.O_5iBER_Topology_Extension`
- **Live Module:** [O_5iBER_Topology_Extension.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/O_5iBER_Topology_Extension.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** 6D `alpha6DLift` fibers (`CoordinateGridTopology`) + **`Adapter C` (`K07-001` [MURHPCRayBridge.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Bridges/HPC_MUR/MURHPCRayBridge.lean): HPC Row-Index Enumeration $R_j = f + 2j$, Order Reflection $t = n - 1 - j$, Half-Inverse Ray Phases $\lambda_p, \mu_p$, Ray Collapse, & Exact Clipped Segment Count `Q(b;p,r) - Q(a;p,r)`)** + **Coherent Prime-Power Defect Tower $d_b(N) \bmod a = d_a(N)$ & Path-Graph $\beta_0$ Connected-Run Count** (`Complementary-Defect OMC` §§10.5, 13.3; `Window-Selection` §17.1).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMCPairwiseOperations
  public import Topologies.CoordinateGridTopology

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.O_5iBER_Topology_Extension

  @[expose] public section
  ```
- **Exported Definitions & Types (`alpha6DLift`, `Adapter C` HPC Row Progressions & Path-Graph $\beta_0$):**
  ```lean
  /-- Fiber of `R_adm` over a 6D floor cell `v : Fin 6 → ℕ` under `alpha6DLift q`. -/
  def omc6DCellFiber (q : Fin 6 → ℕ) (R_adm : Finset ℕ) (v : Fin 6 → ℕ) : Finset ℕ :=
    R_adm.filter (fun r => Topologies.CoordinateGridTopology.alpha6DLift q r = v)

  /-- **Adapter C (`K07-001` / `MURHPCRayBridge`, `Window-Selection` §14): HPC Indexed Row Coordinates & Half-Inverse Rays:** -/
  def hpcRowCount (M : ℕ) : ℕ := (M - 1) / 2
  def hpcFirstOffset (M : ℕ) : ℕ := (M + 1) % 2
  def hpcRadiusAt (M j : ℕ) : ℕ := hpcFirstOffset M + 2 * j
  def hpcSourceRowReflect (M j : ℕ) : ℕ := hpcRowCount M - 1 - j
  def oddHalfInverse (p : ℕ) : ℕ := (p + 1) / 2

  def hpcLowerRayPhase (M p : ℕ) : ℕ :=
    (((M - hpcFirstOffset M) % p) * oddHalfInverse p) % p

  def hpcUpperRayPhase (M p : ℕ) : ℕ :=
    (((p - (M + hpcFirstOffset M) % p) % p) * oddHalfInverse p) % p

  /-- Prefix row-residue accumulator `Q(h; p, r) = h / p + [r < h % p]` (`#{j ∈ [a, b) | j % p = r} = Q(b;p,r) - Q(a;p,r)`). -/
  def hpcPrefixResidueCount (h p r : ℕ) : ℕ :=
    h / p + (if r < h % p then 1 else 0)

  /-- **Path-Graph Connected Survivor Runs `β_0 = ∑_{j=0}^{n-1} h_j * (1 - h_{j-1})` (`Window-Selection` §17.1):** -/
  def survivorConnectedRunsBeta0 (surv : ℕ → Bool) (n : ℕ) : ℕ :=
    ((Finset.range n).filter (fun j => surv j && (j == 0 || !surv (j - 1)))).card
  ```
- **Exported Theorems:**
  ```lean
  theorem omc6DCellFiber_partition_sum (q : Fin 6 → ℕ) (R_adm : Finset ℕ) :
      ∑ v ∈ R_adm.image (Topologies.CoordinateGridTopology.alpha6DLift q),
        (omc6DCellFiber q R_adm v).card = R_adm.card
  /-- **Adapter C (`K07-001`) Row-Ray Exactness, Ray Collapse, Prefix-Quotient Segment Count & Coherent Defect Tower:**
      For `3 ≤ M`, odd prime `p ≥ 3`, `j < hpcRowCount M`, `a ≤ b ≤ hpcRowCount M`, and `d₁ ∣ d₂` (`1 ≤ d₁`):
      1. `2 * oddHalfInverse p = p + 1`, `hpcSourceRowReflect M (hpcSourceRowReflect M j) = j`,
         and `(Finset.range (hpcRowCount M)).image (hpcRadiusAt M) = midpointOddRadiusFinset M`,
      2. Exact row-ray divisibility: `(p ∣ (M - hpcRadiusAt M j) ↔ j % p = hpcLowerRayPhase M p)` and
         `(p ∣ (M + hpcRadiusAt M j) ↔ j % p = hpcUpperRayPhase M p)`,
      3. Ray collapse: `hpcLowerRayPhase M p = hpcUpperRayPhase M p ↔ p ∣ 2 * M`,
      4. Exact clipped half-open row count: `((Finset.Ico a b).filter (fun i => p ∣ (M - hpcRadiusAt M i) ∨ p ∣ (M + hpcRadiusAt M i))).card`
         equals `(Q(b, p, λ_p) - Q(a, p, λ_p)) + (if p ∣ 2 * M then 0 else Q(b, p, μ_p) - Q(a, p, μ_p))`,
      5. **Coherent Defect Tower (`Complementary-Defect OMC` §§10.5, 13.3):**
         `omcDefect N d₂ % d₁ = omcDefect N d₁` (hence `omcDefect N (p ^ (k + 1)) % (p ^ k) = omcDefect N (p ^ k)`). -/
  theorem adapterC_hpc_row_rays_and_coherent_defect_tower
      {M p j a b d₁ d₂ N : ℕ}
      (hM : 3 ≤ M) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hj : j < hpcRowCount M)
      (hab : a ≤ b) (hb_row : b ≤ hpcRowCount M) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hdvd : d₁ ∣ d₂) :
      let lam_p := hpcLowerRayPhase M p
      let μ_p := hpcUpperRayPhase M p
      2 * oddHalfInverse p = p + 1 ∧
      hpcSourceRowReflect M (hpcSourceRowReflect M j) = j ∧
      (Finset.range (hpcRowCount M)).image (hpcRadiusAt M) =
        LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M ∧
      (p ∣ (M - hpcRadiusAt M j) ↔ j % p = lam_p) ∧
      (p ∣ (M + hpcRadiusAt M j) ↔ j % p = μ_p) ∧
      (lam_p = μ_p ↔ p ∣ 2 * M) ∧
      ((Finset.Ico a b).filter (fun i =>
          p ∣ (M - hpcRadiusAt M i) ∨ p ∣ (M + hpcRadiusAt M i))).card =
        (hpcPrefixResidueCount b p lam_p - hpcPrefixResidueCount a p lam_p) +
        (if p ∣ 2 * M then 0 else hpcPrefixResidueCount b p μ_p - hpcPrefixResidueCount a p μ_p) ∧
      ReciprocityRules.ModularComplementRules.omcDefect N d₂ % d₁ =
        ReciprocityRules.ModularComplementRules.omcDefect N d₁
  theorem survivorConnectedRunsBeta0_bounds (surv : ℕ → Bool) (n : ℕ) :
      let survSet := (Finset.range n).filter (fun j => surv j)
      survivorConnectedRunsBeta0 surv n ≤ survSet.card ∧
      (0 < survSet.card → 1 ≤ survivorConnectedRunsBeta0 surv n)
  ```

---

## Double-Check Audit of Earlier MUR Notes (`2026-10-28` Synthesis & `28`-Class Catalog)

Per our clean-room architecture (`GUARD-01`, `GUARD-06`, `GUARD-30`, `GUARD-38`, `GUARD-39`, `GUARD-44`), double-checking the October 28 MUR review and 28-class catalog against the underlying Lean sources caught **8 historical/edge-case items** corrected below:

1. **Quarantined Unfinished / `sorryAx` V5 Modules (`V72`, `V77`, `BC26`):** `TrackBC_V72RemainingMidpointPortfolioSupplier.lean` (type mismatch at job `9,600/9,602`), `TrackBC_V77UnconditionalCubicCofactorAndStrideBounds.lean` (`sorryAx` dependencies), and `bc26_unbounded_ten_route_portfolio_closes_all_native_and_5upOmega` (conditional portfolio wrapper + empirical `[4, 255255]` benchmark) remain **excluded** (`GUARD-01`, `GUARD-38`), replaced in EFT by `WindowSelectionCertificate` (`#096`), `ParityBypassCertificate` (`#097`), `erdosDyadicPrimeFloor` (`#102`), and `Step253a` decoupled Fubini screens (`#094`, `#112`).
2. **Coarse Early Species Counts Upgraded (`5 local` / `8 × 8 = 64` $\to$ `7 local` / `14 × 14` & `13 × 13 = 169`):** Doc 1 §6's *"five local present-prime states"* omitted the `SQ_A_C_A` ($p^5$) vs. `SQ_B_C_A` ($p^{2b+3}, b \ge 2$) split (`6` present-prime states + `UNIT` = `7` local states in `#023`), and Class 19's early `8 × 8 = 64` endpoint grid is superseded by our canonical `14 × 14 = 196` (`13 × 13 = 169` non-unit interior) `ExactSpecies14` pair matrix in `#096` (with coarse `PseudoSpecies9` projections in `#029`).
3. **`MURZeroFiberPhysicalSets` False-Block Bug at $M = 2$ ($E = 4$) Fixed:** `upperZeroFiber M q` in `MURZeroFiberPhysicalSets.lean` tested `p % q = (2 * M) % q` without `q < 2 * M - p`, causing $q = 2 \le \lfloor\sqrt{4}\rfloor$ to false-block the prime complement $4 - 2 = 2$ (`zeroFiberSurvivors 2 = ∅ ≠ {2}`). Adding the explicit proper-divisor guard `(qrEncode (2 * M - p) q).2 = 0 ∧ q < 2 * M - p` in `murUpperZeroFiber` (`#093`) makes zero-fiber survivor and owner-partition laws exact for **every $M \ge 2$**.
4. **Class 9 Off-Diagonal vs. Diagonal Reciprocal `QRCoordinate` Split:** Class 9's $\lfloor E/q\rfloor = 1, E \bmod q = p$ requires strict $p < q$ ($r > 0$); at the prime-midpoint diagonal $p = q = M$ ($r = 0$, e.g. $6 = 3 + 3$), `qrEncode (2 * p) p = (2, 0)`. Both branches are stated explicitly in `#093`.
5. **Class 14 Bilateral `Adm_z` Requirement at $z = \lfloor\sqrt{2M - 3}\rfloor$:** The tighter horizon $z = \lfloor\sqrt{2M - 3}\rfloor$ (e.g. $E = 50, M = 25 \implies z = 6 < 7 = \lfloor\sqrt{50}\rfloor$, since $7^2 = 49 = 50 - 1$ hits $L = 1 \notin [3, 25]$) is complete **when `isProperPrimeAdmissible z` is enforced bilaterally on both `M - R` and `M + R`** (`#092`).
6. **Class 20 Active-Tail Stage Domain `(N, ⌊√(2M)⌋]`:** In `freshTailDoubleOverlapSources M N` (`#094`), tail multiplicity must be counted over **active** zero-fiber stages `N < q ≤ isqrtExec (2 * M)` (not unbounded `q > N`, which at e.g. $E = 80, N = 4, 2M - 3 = 77 = 7 \cdot 11$ would miscount $11 > \sqrt{80}$).
7. **Class 24 Primorial-Divisibility Guard (`∀ q ≤ z prime, q ∣ W`) & Subtraction-Free Turnover:** Under $E' = E + 2W$ ($M' = M + W$), exact prime-self expiration (`x = q \mapsto q + W` composite) and raw-pair preservation hold when `2 ≤ z`, `1 ≤ W`, and `∀ q ≤ z prime, q ∣ W` (automatically forcing $2 \mid W$ and $q < 3 + W$), expressed subtraction-free in `ℕ` as `|A_{M+W, z}| + |Self_{M, z}| = |A_{M, z}| + |Entrants_{M, W, z}|` (`#095`).
8. **Class 26 Pure-`ℚ` Paired $+2$ Catalan Identity vs. Quarantined `ℝ` Enclosures:** Because $\chi_4(x + 2) = -\chi_4(x)$ for every odd $x \ge 1$, $B(x) = \frac{\chi_4(x)}{x^2} + \frac{\chi_4(x+2)}{(x+2)^2} = \frac{4(x+1)\chi_4(x)}{x^2(x+2)^2} \in \mathbb{Q}$ is 100% exact in pure `ℚ` (`#096`), whereas `CF08` real enclosures for $F_W / G$ (`G ∈ ℝ`) and empirical `131/100` tables remain excluded (`GUARD-01`, `GUARD-06`, `GUARD-39`).

### Master 8-Family / 28-Class MUR Arithmetic Crosswalk

| Family | Classes in `The Classes of MUR Arithmetic` | Canonical EFT Producer / Consumer Modules |
|---|---|---|
| **I. Set-Theoretic & Procession** | `1` Union-Set / Weighted MUR Summation · `2` Processions · `3` Truncation & Horizons | `#001`–`#014` (`Topologies/`), `#066`–`#071` (`LimitsAndBounds/`), `#096` (`murWeightedMass`) |
| **II. Multiplicative & Factor** | `4` LPF First-Owner · `5` GPF Cofactor · `6` Valuation & `(Ω, ω, Δ, τ)` | `#003`, `#006`, `#022`–`#026`, `#066`–`#069` |
| **III. Mirrored Midpoint** | `7` Midpoint/Radius · `8` Product/Parabola/Secant · `9` Reciprocal Quotient · `10` Zero-Fiber Reflection | `#082`, `#086`, `#093` (`murUpperZeroFiber`, reciprocal `qrEncode`), `#095` (`parabolaEvalZ`) |
| **IV. Modular, Phase & Wheel** | `11` Residue/Coset · `12` Paired Wheel `ν_q(E)` · `13` Noncoprime QR-CRT · `14` `Adm_z` Prime-Self Rescue · `15` Anchor-Phase QR | `#008`, `#013`, `#087`, `#088`, `#092` (`murProperScreenedRadii`), `#093` (`murAnchorPoint` / `murAnchorPhase`) |
| **V. Partition, Overlap & Capacity** | `16` First-Owner Partition · `17` Joint `(LPF, GPF)` · `18` 6-Owner Split · `19` Species Matrix · `20` Bonferroni/Overlap · `21` Window Certificates · `22` Multi-Band Portfolio | `#066`, `#069`, `#088`–`#090`, `#092`–`#094`, `#096` (`14 × 14` / `13 × 13` matrix & `WindowSelectionCertificate`), `#097` |
| **VI. Dynamic Stage & Gap** | `23` `P_{n+1}` Primorial Lift · `24` `+2W` Shear/Flicker/Expiration · `25` `ExactGap` & $\Delta^2$ | `#027`, `#036`–`#050`, `#074`, `#075`, `#095` (`murStep2WEntrantRadii`, `generalEndpointShearDelta`) |
| **VII. Weighted & Analytic** | `26` Signed $\chi_4$, Paired $+2$ Catalan $B(x) \in \mathbb{Q}$ & History Multiplicity $m(n)$ | `#032`, `#033`, `#069`, `#096` (`pairedCatalanStep2WeightQ`, history-weighted mass) |
| **VIII. Fractional & Recurrence** | `27` Fibonacci/Cassini/Lucas Quotient Locks · `28` Fractional Landmarks, Rational Tangents & Master Shear | `#014`, `#046`–`#049`, `#081`, `#094` (`H = p^2 - 1`), `#095` (Cassini & `generalEndpointShearDelta`) |

---

## `#092` — `Operations.MUR.MURminWindowRules`
- **Live Module:** [MURminWindowRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURminWindowRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Near-midpoint minimum MUR window `[1, H_3(M) - M)` combining `ThreePrimeHorizonPincer` and `OMCPairwiseOperations` + **Fundamental 5UP Window-Selection Identity $K(S) + P(S) = I(S) + G(S)$, Certified Survival Margin $U(M, S) < K(S) + L(M, S) \implies G(S) \ge 1$, Prefix/Tail Cutoff Window Decomposition $G(S) = |V_z(S)| - |T_z(S)|$, & Class 14 Bilateral `QRCoordinate` Proper-Divisor Admissibility `Adm_z` ($A_{E,z} = R_{E,z} \sqcup X_{E,z}$) at $z = \lfloor\sqrt{2M - 3}\rfloor$** (`Window-Selection Theorem` §§2–3, §16; `MUR Review` §4.D & `Class 14`; [LPFSlidingWindow.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackA/Windows_and_Coverage/LPFSlidingWindow.lean)).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMCPairwiseOperations
  public import LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURminWindowRules

  @[expose] public section
  ```
- **Exported Definitions & Types (Near-Midpoint Window, Window-Selection Statistics & Bilateral `Adm_z` Prime-Self Split):**
  ```lean
  /-- Near-midpoint coprime odd-step radius window `[1, r_cap]` (`(M - r) % 2 = 1`, `Coprime M r`). -/
  def murCoprimeRadiusWindow (M r_cap : ℕ) : Finset ℕ :=
    (Finset.Icc 1 r_cap).filter (fun r => (M - r) % 2 = 1 ∧ Nat.Coprime M r)

  /-- **Four Exact Window-Selection Statistics `(K, I, P, G)` on Any Finite Subset `S ⊆ R_M` (`Window-Selection` §§2, 4, `CHG-S7-03`):**
      Computable proper-prime support `windowPairProperSupport M R J` (`= pairProperSupport M R J` by `rfl` in `#093`) so a resonant prime striking both endpoints counts once! -/
  def windowProperPrimeSupport (J : Finset ℕ) (n : ℕ) : Finset ℕ :=
    (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n ∩ J).filter (· < n)

  def windowPairProperSupport (M R : ℕ) (J : Finset ℕ) : Finset ℕ :=
    windowProperPrimeSupport J (M - R) ∪ windowProperPrimeSupport J (M + R)

  def windowCandidateCard (S : Finset ℕ) : ℕ := S.card

  def windowRawProperIncidence (M : ℕ) (J S : Finset ℕ) : ℕ :=
    ∑ R ∈ S, (windowPairProperSupport M R J).card

  def windowPriorOverlapCredit (M : ℕ) (J S : Finset ℕ) : ℕ :=
    ∑ R ∈ S, ((windowPairProperSupport M R J).card - 1)

  def windowUnobstructedSurvivors (M : ℕ) (J S : Finset ℕ) : Finset ℕ :=
    S.filter (fun R => (windowPairProperSupport M R J).card = 0)

  /-- **Prefix/Tail Cutoff Window Survivors `V_z(S)` & Tail-Obstructed Subset `T_z(S)` (`Window-Selection` §16):** -/
  def windowPrefixSurvivors (M z : ℕ) (J S : Finset ℕ) : Finset ℕ :=
    windowUnobstructedSurvivors M (J.filter (· ≤ z)) S

  def windowTailObstructed (M z : ℕ) (J S : Finset ℕ) : Finset ℕ :=
    (windowPrefixSurvivors M z J S) \ (windowUnobstructedSurvivors M J S)

  /-- **Class 14 Bilateral `QRCoordinate` Proper-Divisor Admissibility `Adm_z(n)` (`MUR Review` §4.D, `GUARD-44`):**
      Tests `(qrEncode n q).2 ≠ 0 ∨ n = q` for every prime `q ≤ z`, decomposing physical radii into
      raw-coprime survivors `R_{E,z}` and prime-self rescues `X_{E,z}` (`A_{E,z} = R_{E,z} ⊔ X_{E,z}`)! -/
  def isProperPrimeAdmissible (z n : ℕ) : Prop :=
    2 ≤ n ∧ ∀ q : ℕ, q ≤ z → Nat.Prime q →
      (Topologies.ModularTopologies.qrEncode n q).2 ≠ 0 ∨ n = q

  noncomputable def murProperScreenedRadii (M z : ℕ) : Finset ℕ :=
    (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun R => isProperPrimeAdmissible z (M - R) ∧ isProperPrimeAdmissible z (M + R))

  noncomputable def murRawScreenedRadii (M z : ℕ) : Finset ℕ :=
    (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun R => 2 ≤ M - R ∧ ∀ q : ℕ, q ≤ z → Nat.Prime q →
        (Topologies.ModularTopologies.qrEncode (M - R) q).2 ≠ 0 ∧
        (Topologies.ModularTopologies.qrEncode (M + R) q).2 ≠ 0)

  noncomputable def murPrimeSelfRescueRadii (M z : ℕ) : Finset ℕ :=
    murProperScreenedRadii M z \ murRawScreenedRadii M z
  ```
- **Exported Theorems:**
  ```lean
  theorem murMinWindow_upper_composites_le_two
      {M r_cap : ℕ}
      (T : LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer.FirstThreeNonDivisorPrimes M)
      (h_cap : M + r_cap < LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer.threePrimeHorizonH3 T) :
      ((murCoprimeRadiusWindow M r_cap).filter (fun r => ¬ Nat.Prime (M + r))).card ≤ 2
  /-- **Fundamental 5UP Window Identity, Certified Selection Criterion & Prefix/Tail Decomposition (`Window-Selection` §§2–5, §16):**
      For any finite window `S` and stage alphabet `J`:
      1. **Universal Window Identity:** `windowCandidateCard S + windowPriorOverlapCredit M J S = windowRawProperIncidence M J S + (windowUnobstructedSurvivors M J S).card`,
      2. **Certified Selection Criterion (`U < K + L → G ≥ 1`):** if `I(S) ≤ U_inc`, `L_ov ≤ P(S)`, and `U_inc < K(S) + L_ov`,
         then `(windowUnobstructedSurvivors M J S).Nonempty`,
      3. **Prefix/Tail Certificate (`L_z > U_z → G ≥ 1`):** `(windowUnobstructedSurvivors M J S).card = (windowPrefixSurvivors M z J S).card - (windowTailObstructed M z J S).card`,
         and when `S ⊆ midpointOddRadiusFinset M` and `OMC.OMCPairwiseOperations.modularActiveOddStages M ⊆ J`,
         every `R ∈ windowUnobstructedSurvivors M J S` satisfies `Nat.Prime (M - R) ∧ Nat.Prime (M + R)`! -/
  theorem fundamental_window_identity_and_certified_selection
      {M z U_inc L_ov L_z U_z : ℕ} (J S : Finset ℕ) (hM : 3 ≤ M) :
      let K := windowCandidateCard S
      let I := windowRawProperIncidence M J S
      let P := windowPriorOverlapCredit M J S
      let G := windowUnobstructedSurvivors M J S
      K + P = I + G.card ∧
      (0 < G.card ↔ I < K + P) ∧
      (I ≤ U_inc → L_ov ≤ P → U_inc < K + L_ov → G.Nonempty) ∧
      G.card + (windowTailObstructed M z J S).card = (windowPrefixSurvivors M z J S).card ∧
      (L_z ≤ (windowPrefixSurvivors M z J S).card →
        (windowTailObstructed M z J S).card ≤ U_z → U_z < L_z → G.Nonempty) ∧
      (S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M →
        OMC.OMCPairwiseOperations.modularActiveOddStages M ⊆ J →
        ∀ R ∈ G, Nat.Prime (M - R) ∧ Nat.Prime (M + R))
  /-- **Class 14 Proper-Divisor Raw/Rescue Partition & Exact `⌊√(2M - 3)⌋` Horizon Theorem (`MUR Review` §4.D):**
      1. Unconditionally `Disjoint (murRawScreenedRadii M z) (murPrimeSelfRescueRadii M z)`,
         `murRawScreenedRadii M z ∪ murPrimeSelfRescueRadii M z = murProperScreenedRadii M z`, and
         `(murProperScreenedRadii M z).card = (murRawScreenedRadii M z).card + (murPrimeSelfRescueRadii M z).card`,
      2. For `3 ≤ M` and any `z ≥ isqrtExec (2 * M - 3)`, because `3 ≤ M - R` and `M + R ≤ 2 * M - 3` across `midpointOddRadiusFinset M`,
         `murProperScreenedRadii M z = (midpointOddRadiusFinset M).filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))`! -/
  theorem properScreened_raw_rescue_split_and_sqrt_horizon
      {M z : ℕ} (hM : 3 ≤ M) :
      Disjoint (murRawScreenedRadii M z) (murPrimeSelfRescueRadii M z) ∧
      murRawScreenedRadii M z ∪ murPrimeSelfRescueRadii M z = murProperScreenedRadii M z ∧
      (murProperScreenedRadii M z).card =
        (murRawScreenedRadii M z).card + (murPrimeSelfRescueRadii M z).card ∧
      (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M - 3) ≤ z →
        murProperScreenedRadii M z =
          (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
            (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R)))
  ```

---

## `#093` — `Operations.MUR.MURmaxWindowRules`
- **Live Module:** [MURmaxWindowRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURmaxWindowRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Full MUR corridor `[1, M - 3]` (`Step243.bertrandLowerClearRadii` bijection, Tier 1 `0` `omega`!) + **Canonical Source/Radius Bijection, Sliding Boundary-Exchange Recurrence, & Weighted Window-Coverage Theorem (`w_ℓ(j)` & 4-Way Normalized Minimum)** ([LPFSlidingWindow.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackA/Windows_and_Coverage/LPFSlidingWindow.lean), [LPFSlidingCoverageWeights.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackA/Windows_and_Coverage/LPFSlidingCoverageWeights.lean), `Window-Selection` §§1, 4–5, 7–8) + **Physical Zero-Fiber Set / First-Owner Partition (Properly Guarded for All $M \ge 2$), Arbitrary-Anchor `QRCoordinate` Phase Transport, & Off-Diagonal vs. Diagonal Reciprocal Quotient Lock** (`Classes 9, 10, 15, 16, 21`; [MURZeroFiberPhysicalSets.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberPhysicalSets.lean), [MURZeroFiberOwnerPartition.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberOwnerPartition.lean), [MURZeroFiberAnchorPhase.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberAnchorPhase.lean)).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.MUR.MURminWindowRules
  public import LimitsAndBounds.UniversalExactSpeciesDensities

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURmaxWindowRules

  @[expose] public section
  ```
- **Exported Definitions & Types (Full MUR Bijection, Zero-Fiber Owner Partition, Anchor `QRCoordinate` Phase & Weighted Coverage):**
  ```lean
  def lowerPrimeToRadius (M p : ℕ) : ℕ := M - p

  /-- Primes in `[natMax 3 (isqrtExec (2 * M) + 1), M - 1]` not dividing `2 * M`. -/
  def bertrandCoprimeLowerPrimes (M : ℕ) : Finset ℕ :=
    ((Finset.Icc (Topologies.Domains.NaturalNumbers.natMax 3
        (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) + 1)) (M - 1)).filter Nat.Prime).filter
      (fun p => ¬ (p ∣ 2 * M))

  /-- **Canonical Increasing-Source Row `s_j = 3 + 2j` (`R_j = M - 3 - 2j`), Consecutive `ℓ`-Row Window & Integer `[a, a + L)` Window:** -/
  def canonicalLowerSourceAt (j : ℕ) : ℕ := 3 + 2 * j
  def canonicalRadiusFromSourceRow (M j : ℕ) : ℕ := M - (3 + 2 * j)

  def canonicalRowRadiusWindow (M a ℓ : ℕ) : Finset ℕ :=
    (Finset.Ico a (a + ℓ)).image (canonicalRadiusFromSourceRow M)

  def integerSlidingRadiusWindow (M a L : ℕ) : Finset ℕ :=
    (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun R => a ≤ M - R ∧ M - R < a + L)

  /-- **Exact Sliding-Window Coverage Multiplicity `w_ℓ(j)` & Normalized 4-Way Minimum (`LPFSlidingCoverageWeights`):** -/
  def rowWindowCoverageWeight (n ℓ j : ℕ) : ℕ :=
    if j < n ∧ 1 ≤ ℓ ∧ ℓ ≤ n then
      Topologies.Domains.NaturalNumbers.natMin j (n - ℓ) + 1 - (j + 1 - ℓ)
    else 0

  def offsetCoverageMinFour (M L R : ℕ) : ℕ :=
    Topologies.Domains.NaturalNumbers.natMin
      (Topologies.Domains.NaturalNumbers.natMin L (M - L))
      (Topologies.Domains.NaturalNumbers.natMin (M - R - 1) (R + 1))

  /-- **Arbitrary-Anchor `QRCoordinate` Point & Phase (`MURZeroFiberAnchorPhase`, `Class 15`, `GUARD-44`):**
      Realizes `x = A * k + t` via `qrDecode A (k, t)` and transports quotient-residue phase to any modulus `q`! -/
  def murAnchorPoint (A k t : ℕ) : ℕ :=
    Topologies.ModularTopologies.qrDecode A (k, t)

  def murAnchorPhase (A k t q : ℕ) : ℕ :=
    (k * (Topologies.ModularTopologies.qrEncode A q).2 + t) % q

  /-- **Physical Lower-Prime Zero-Fiber Sets & Canonical First-Owner Partition (`Classes 10, 16, 21`):**
      Includes explicit properness `q < 2 * M - p` so `M = 2` (`E = 4 = 2 + 2`) never false-blocks! -/
  def murLowerPrimeSources (M : ℕ) : Finset ℕ :=
    (Finset.Icc 2 M).filter Nat.Prime

  def murActiveZeroStages (M : ℕ) : Finset ℕ :=
    (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime

  noncomputable def murUpperZeroFiber (M q : ℕ) : Finset ℕ :=
    if q ∈ murActiveZeroStages M then
      (murLowerPrimeSources M).filter (fun p =>
        (Topologies.ModularTopologies.qrEncode (2 * M - p) q).2 = 0 ∧ q < 2 * M - p)
    else ∅

  noncomputable def murOwnerZeroFiber (M q : ℕ) : Finset ℕ :=
    (murUpperZeroFiber M q).filter (fun p => (2 * M - p).minFac = q)

  noncomputable def murZeroFiberBlocked (M : ℕ) : Finset ℕ :=
    (murActiveZeroStages M).biUnion (murUpperZeroFiber M)

  noncomputable def murZeroFiberSurvivors (M : ℕ) : Finset ℕ :=
    murLowerPrimeSources M \ murZeroFiberBlocked M
  ```
- **Exported Theorems:**
  ```lean
  theorem lowerPrimeToRadius_bijOn {M : ℕ} (hM : 6 ≤ M) :
      Set.BijOn (lowerPrimeToRadius M)
        (↑(bertrandCoprimeLowerPrimes M))
        (↑((bertrandCoprimeLowerPrimes M).image (lowerPrimeToRadius M)))
  /-- **Sliding Boundary-Exchange Recurrence & Exact Weighted Window-Coverage Theorem (`Window-Selection` §§4.2, 5, 7–8):**
      For `1 ≤ ℓ ≤ n` (`n = (M - 1) / 2`) and any row statistic `f : ℕ → ℕ`:
      1. **Exact Boundary Exchange:** `(∑ j ∈ Finset.Ico (a + 1) (a + 1 + ℓ), f j) + f a = (∑ j ∈ Finset.Ico a (a + ℓ), f j) + f (a + ℓ)`,
      2. **Rise–Plateau–Fall Bounds & Total Mass:** `∀ j < n, 1 ≤ rowWindowCoverageWeight n ℓ j ∧ rowWindowCoverageWeight n ℓ j ≤ ℓ`,
         and `∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j = ℓ * (n - ℓ + 1)`
         (plus `∑ R ∈ Finset.range (M - 1), offsetCoverageMinFour M L R = L * (M - L)` for `2 ≤ M, 1 ≤ L ≤ M - 1`),
      3. **Weighted Double-Count & Witness Covering Equivalence:**
         `∑ a ∈ Finset.range (n - ℓ + 1), (∑ j ∈ Finset.Ico a (a + ℓ), f j) = ∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j * f j`,
         hence `(0 < ∑ j ∈ Finset.range n, f j) ↔ (∃ a ∈ Finset.range (n - ℓ + 1), 0 < ∑ j ∈ Finset.Ico a (a + ℓ), f j)`! -/
  theorem sliding_boundary_exchange_and_weighted_coverage
      {M n ℓ L a : ℕ} (f : ℕ → ℕ)
      (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (hM2 : 2 ≤ M) (hL1 : 1 ≤ L) (hLM : L ≤ M - 1) :
      (∑ j ∈ Finset.Ico (a + 1) (a + 1 + ℓ), f j) + f a =
        (∑ j ∈ Finset.Ico a (a + ℓ), f j) + f (a + ℓ) ∧
      (∀ j < n, 1 ≤ rowWindowCoverageWeight n ℓ j ∧ rowWindowCoverageWeight n ℓ j ≤ ℓ) ∧
      (∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j) = ℓ * (n - ℓ + 1) ∧
      (∑ R ∈ Finset.range (M - 1), offsetCoverageMinFour M L R) = L * (M - L) ∧
      (∑ st ∈ Finset.range (n - ℓ + 1), ∑ j ∈ Finset.Ico st (st + ℓ), f j) =
        (∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j * f j) ∧
      ((0 < ∑ j ∈ Finset.range n, f j) ↔
        (∃ st ∈ Finset.range (n - ℓ + 1), 0 < ∑ j ∈ Finset.Ico st (st + ℓ), f j))
  /-- **Zero-Fiber Survivor / Owner Conservation (`M ≥ 2`), Arbitrary-Anchor `QRCoordinate` Phase & Reciprocal Quotient Laws (`Classes 9, 10, 15, 16, 21`):**
      1. **Arbitrary-Anchor `QRCoordinate` Phase (`Class 15`):** for `0 < q`, `(qrEncode (murAnchorPoint A k t) q).2 = murAnchorPhase A k t q`
         (and if `q ∣ A`, `(qrEncode (murAnchorPoint A k t) q).1 = k * (A / q) + t / q` and `(qrEncode (murAnchorPoint A k t) q).2 = t % q`),
      2. **Zero-Fiber Survivor & Disjoint First-Owner Conservation (`M ≥ 2`, `Classes 10, 16, 21`):**
         `murZeroFiberSurvivors M = (murLowerPrimeSources M).filter (fun p => Nat.Prime (2 * M - p))`,
         `murZeroFiberBlocked M = (murActiveZeroStages M).biUnion (murOwnerZeroFiber M)` with pairwise-disjoint owner fibers,
         `(murLowerPrimeSources M).card = (murZeroFiberSurvivors M).card + ∑ q ∈ murActiveZeroStages M, (murOwnerZeroFiber M q).card`,
         and `(murZeroFiberSurvivors M).Nonempty ↔ murZeroFiberBlocked M ≠ murLowerPrimeSources M`,
      3. **Off-Diagonal vs. Diagonal Reciprocal `QRCoordinate` Lock (`Class 9`):** for `p + q = E`,
         `(p < q → qrEncode E q = (1, p)) ∧ (p = q → 0 < p → qrEncode E q = (2, 0))`! -/
  theorem zeroFiber_anchorQR_and_reciprocal_quotient_laws
      {M A k t q p E : ℕ} (hM : 2 ≤ M) (hq_pos : 0 < q) (hpq : p + q = E) :
      (Topologies.ModularTopologies.qrEncode (murAnchorPoint A k t) q).2 = murAnchorPhase A k t q ∧
      (q ∣ A → Topologies.ModularTopologies.qrEncode (murAnchorPoint A k t) q =
        (k * (A / q) + t / q, t % q)) ∧
      murZeroFiberSurvivors M =
        (murLowerPrimeSources M).filter (fun s => Nat.Prime (2 * M - s)) ∧
      (∀ q₁ q₂ : ℕ, q₁ ≠ q₂ → Disjoint (murOwnerZeroFiber M q₁) (murOwnerZeroFiber M q₂)) ∧
      murZeroFiberBlocked M = (murActiveZeroStages M).biUnion (murOwnerZeroFiber M) ∧
      (murLowerPrimeSources M).card =
        (murZeroFiberSurvivors M).card +
          ∑ q_st ∈ murActiveZeroStages M, (murOwnerZeroFiber M q_st).card ∧
      ((murZeroFiberSurvivors M).Nonempty ↔ murZeroFiberBlocked M ≠ murLowerPrimeSources M) ∧
      (p < q → Topologies.ModularTopologies.qrEncode E q = (1, p)) ∧
      (p = q → 0 < p → Topologies.ModularTopologies.qrEncode E q = (2, 0))
  theorem windowPairProperSupport_eq_pairProperSupport (M R : ℕ) (J : Finset ℕ) :
      MURminWindowRules.windowPairProperSupport M R J =
        LimitsAndBounds.PseudoLPFownershipRules.pairProperSupport M R J := rfl
  theorem canonicalRow_and_integerSliding_window_laws {M a ℓ L : ℕ} (hM : 3 ≤ M) :
      (a + ℓ ≤ (M - 1) / 2 →
        canonicalRowRadiusWindow M a ℓ ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M ∧
        (canonicalRowRadiusWindow M a ℓ).card = ℓ) ∧
      integerSlidingRadiusWindow M a L ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
  ```

---

## `#094` — `Operations.MUR.MURVariableWindowRules`
- **Live Module:** [MURVariableWindowRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURVariableWindowRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean) (`SR-01` **decoupled `(L_up d, L_low)` cofactor screens** + **$2 b_{\mathrm{hi}} < M$ resonant deletion**; Tier 1 `0` `omega`!) + **`R011` Disjoint Owner-Label Matched-Overlap Window Certificates $B_W(\mathcal{M}) \le G(W)$** (`Window-Selection` §6 / §9) + **`R16A` Prefix-Wave Quotient-Cell Later-Prime Reserve $b_0(M, z)$ & Second-Moment Overlap Credit $\lceil 2S_2 / K_*\rceil \le R_{\mathrm{overlap}}$** (`Window-Selection` §16.2, §§20–22) + **Base-Safe Fresh-Tail Cubic Overlap Credit (`Class 20`, [MURZeroFiberOverlapCredit.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackB/Zero_Fiber/MURZeroFiberOverlapCredit.lean)) & `Step56` Square-Predecessor `H = p^2 - 1` `QRCoordinate` Neighbor Lock** ([Step56_FibonacciCassiniRadiusLockAnd240WaveAtlas_v1.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/Step56_FibonacciCassiniRadiusLockAnd240WaveAtlas_v1.lean)).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.MUR.MURmaxWindowRules
  public import Operations.OMC.O_5iBER_Topology_Extension

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURVariableWindowRules

  @[expose] public section
  ```
- **Exported Definitions & Types (Decoupled Screens, `R011`/`R16A` Certificates & Base-Safe Fresh-Tail Overlap Credit):**
  ```lean
  /-- **Decoupled `(L_up d, L_low)` Cofactor Screen (`Step253a` / `SR-01`):**
      - `L_up : ℕ → Finset ℕ` screens upper cofactor `(M + r) / d` by odd primes `ℓ ∈ L_up d ⊆ [3, d)` (`L_up 3 = ∅` never stalls!),
      - `L_low : Finset ℕ` screens lower mirror `M - r` by odd primes `ℓ ∈ L_low ⊆ [3, M - b_hi)`. -/
  structure DecoupledMURVariableWindow (M a b_hi : ℕ) where
    L_up : ℕ → Finset ℕ
    L_low : Finset ℕ
    ha_pos : 1 ≤ a
    hab : a ≤ b_hi
    h_sub_half : 2 * b_hi < M
    h_up_valid : ∀ d : ℕ, ∀ ℓ ∈ L_up d, Nat.Prime ℓ ∧ 3 ≤ ℓ ∧ ℓ < d
    h_low_valid : ∀ ℓ ∈ L_low, Nat.Prime ℓ ∧ 3 ≤ ℓ ∧ ℓ < M - b_hi

  /-- Constructive integer ceiling division `⌈a / b⌉ = (a + b - 1) / b` (`0` for `b = 0`, `0` `ℝ`!). -/
  def ceilDivExec (a b : ℕ) : ℕ := (a + b - 1) / b

  /-- **`R011` Pairwise-Disjoint Owner-Label Matching & Local Matched-Overlap Certificate `B_W(M) ∈ ℤ` (`Window-Selection` §6 / §9):** -/
  def IsDisjointLabelMatching (J : Finset ℕ) (M_pairs : Finset (ℕ × ℕ)) : Prop :=
    (∀ uv ∈ M_pairs, uv.1 ∈ J ∧ uv.2 ∈ J ∧ uv.1 ≠ uv.2) ∧
    (∀ u ∈ M_pairs, ∀ v ∈ M_pairs, u ≠ v →
      u.1 ≠ v.1 ∧ u.1 ≠ v.2 ∧ u.2 ≠ v.1 ∧ u.2 ≠ v.2)

  def matchedWindowCertificateInt
      (W J : Finset ℕ) (A : ℕ → Finset ℕ) (M_pairs : Finset (ℕ × ℕ)) : ℤ :=
    (W.card : ℤ) -
      (∑ i ∈ J, ((W ∩ A i).card : ℤ)) +
      (∑ uv ∈ M_pairs, ((W ∩ A uv.1 ∩ A uv.2).card : ℤ))

  /-- **`R16A` Prefix-Wave Quotient-Cell Union-Bound Reserve `b_0(M, s, Q_lat, N_cell)` (`Window-Selection` §21):**
      Evaluates `∑_{r ∈ allowed} (N_r - ∑_{q ∈ Q_lat} ν_q(2M) * ⌈N_r / q⌉)` (`ℕ` saturating subtraction = `max(0, ...)`!)
      across the `W_s`-Prefix allowed slots `r`, where `N_cell r` is the exact clipped Wave-quotient count in slot `r`! -/
  def waveCellLaterPrimeReserve (M s : ℕ) (Q_lat : Finset ℕ) (N_cell : ℕ → ℕ) : ℕ :=
    let W_s := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
    ∑ r ∈ OMC.OMCsubgroupDefinitions.omcBilateralRadiusCoset W_s M,
      (N_cell r - ∑ q ∈ Q_lat, OMC.OMCsubgroupDefinitions.pairedRayClassCount q (2 * M) * ceilDivExec (N_cell r) q)

  /-- **Base-Safe Zero-Fiber Sources, Fresh-Tail Blocked Set, First Moment & Multiplicity-Two Overlap (`Class 20`):**
      Scoped strictly to active tail stages `N < q ≤ isqrtExec (2 * M)` (`Double-Check #6`). -/
  noncomputable def baseSafeLowerSources (M N : ℕ) : Finset ℕ :=
    MURmaxWindowRules.murLowerPrimeSources M \
      (((MURmaxWindowRules.murActiveZeroStages M).filter (· ≤ N)).biUnion
        (MURmaxWindowRules.murUpperZeroFiber M))

  noncomputable def freshTailActiveStages (M N : ℕ) : Finset ℕ :=
    (MURmaxWindowRules.murActiveZeroStages M).filter (N < ·)

  noncomputable def freshTailBlockedSources (M N : ℕ) : Finset ℕ :=
    (freshTailActiveStages M N).biUnion
      (fun q => baseSafeLowerSources M N ∩ MURmaxWindowRules.murUpperZeroFiber M q)

  noncomputable def freshTailFirstMoment (M N : ℕ) : ℕ :=
    ∑ q ∈ freshTailActiveStages M N,
      (baseSafeLowerSources M N ∩ MURmaxWindowRules.murUpperZeroFiber M q).card

  noncomputable def freshTailDoubleOverlapSources (M N : ℕ) : Finset ℕ :=
    (freshTailBlockedSources M N).filter (fun s =>
      ((freshTailActiveStages M N).filter (fun q => s ∈ MURmaxWindowRules.murUpperZeroFiber M q)).card = 2)

  /-- **`BC15` Shield-Aligned Prime-Lower Sources `S(M, z)` & Cubic Square/Mixed Cofactor Slots (`TrackBC_V72BC15`, `Native Prime Generation` §17):** -/
  noncomputable def bc15PrimeLowerSources (M z : ℕ) : Finset ℕ :=
    (MURminWindowRules.murProperScreenedRadii M z).filter (fun R => Nat.Prime (M - R))

  def bc15SquareCofactorSlot (M z q : ℕ) : Finset ℕ :=
    if z < q ∧ 3 ≤ q ∧ Nat.Prime q ∧ M ≤ q * q ∧ q * q ≤ 2 * M - 3 ∧ Nat.Prime (2 * M - q * q) then
      {q}
    else ∅

  def bc15MixedCofactorSlot (M z q : ℕ) : Finset ℕ :=
    if z < q ∧ 3 ≤ q ∧ Nat.Prime q then
      (Finset.Icc (q + 1) ((2 * M - 3) / q)).filter (fun k =>
        Nat.Prime k ∧ M ≤ q * k ∧ Nat.Prime (2 * M - q * k))
    else ∅
  ```
- **Exported Theorems:**
  ```lean
  theorem sub_half_non_resonance_zero_divisor_hits
      {M a b_hi r d : ℕ}
      (W : DecoupledMURVariableWindow M a b_hi)
      (hr : a ≤ r ∧ r ≤ b_hi)
      (hp_low : Nat.Prime (M - r))
      (hd_prime : Nat.Prime d) (hd_dvd_2M : d ∣ 2 * M) (hd3 : 3 ≤ d) :
      ¬ (d ∣ M + r)
  theorem sub_half_prime_lower_auto_coprime_zero_gcd
      {M r : ℕ} (hr_pos : 1 ≤ r) (h_sub_half : 2 * r < M) (hp_low : Nat.Prime (M - r)) :
      Nat.Coprime M r
  /-- **`Step253a.unconditional_native_mirror_and_gpf_roughness` (`ResearchConvoBisections.pdf` pp. 44, 73–74 — Artifact 3 Fix):**
      Retires `Step252a`'s broken `W_s < M` cap! For any `r ≤ b_hi < M` with `Nat.Prime (M - r)` and `M + r = m * p`,
      `2 * M - m * p = M - r`, hence `∀ ℓ < M - b_hi, ¬ (ℓ ∣ (2 * M - m * p))` unconditionally (even when `W_s ≫ M`!). -/
  theorem unconditional_native_mirror_and_gpf_roughness
      {M b_hi r m p ℓ : ℕ}
      (hb_lt : b_hi < M) (hr_le : r ≤ b_hi)
      (hp_low : Nat.Prime (M - r)) (h_prod : m * p = M + r) (hℓ_lt : ℓ < M - b_hi) (hℓ2 : 2 ≤ ℓ) :
      2 * M - m * p = M - r ∧ ¬ (ℓ ∣ (2 * M - m * p))
  /-- **`Check 8` Fourth-Root Reciprocal Partner Set Exactness (`ResearchConvoBisections.pdf` p. 2, `slack = 0`):**
      For `49 ≤ M` and any partner cofactor `1 ≤ c` satisfying `3 * c ^ 4 < 4 * M`, strictly `c < (isqrtExec M + 1) ^ 2`,
      so every non-prime cofactor below the fourth-root envelope is already factored inside `[2, isqrtExec M]` with `0` slack! -/
  theorem fourthRoot_partner_catalog_zero_slack
      {M c : ℕ} (hM : 49 ≤ M) (hc2 : 2 ≤ c) (h_fourth : 3 * (c ^ 4) < 4 * M)
      (hnp : ¬ Nat.Prime c) :
      c < (Topologies.Domains.NaturalNumbers.isqrtExec M + 1) ^ 2 ∧
      c.minFac ≤ Topologies.Domains.NaturalNumbers.isqrtExec M
  /-- **`R011` Matched-Overlap Window Certificate Soundness & `R16A` Second-Moment Overlap Floor (`Window-Selection` §§6, 9, 16.2, 22):**
      1. For any valid disjoint matching `IsDisjointLabelMatching J M_pairs` on window `W`,
         `(G_W.card : ℤ) - matchedWindowCertificateInt W J A M_pairs = ∑_{x ∈ W, 1 ≤ k(x)} ((k(x) - 1 - c_M(x) : ℕ) : ℤ) ≥ 0`,
         hence `matchedWindowCertificateInt W J A M_pairs ≤ (G_W.card : ℤ)` (`1 ≤ B_W(M) → G_W.Nonempty`),
      2. **Second-Moment Overlap Floor (`R16A`):** if `1 ≤ K_star` caps multiplicity (`∀ x ∈ W, k(x) ≤ K_star`) with
         `S_2 = ∑_{x ∈ W} Nat.choose (k x) 2` and `R_ov = ∑_{x ∈ W} (k x - 1)`, then
         `2 * S_2 ≤ K_star * R_ov` and **`ceilDivExec (2 * S_2) K_star ≤ R_ov`**! -/
  theorem matched_overlap_certificate_and_second_moment_floor
      (W J : Finset ℕ) (A : ℕ → Finset ℕ) (M_pairs : Finset (ℕ × ℕ)) {K_star : ℕ}
      (h_match : IsDisjointLabelMatching J M_pairs) (hK_pos : 1 ≤ K_star)
      (hK_cap : ∀ x ∈ W, (J.filter (fun i => x ∈ A i)).card ≤ K_star) :
      let kOf := fun x => (J.filter (fun i => x ∈ A i)).card
      let cOf := fun x => (M_pairs.filter (fun uv => x ∈ A uv.1 ∧ x ∈ A uv.2)).card
      let G_W := W.filter (fun x => kOf x = 0)
      let S_2 := ∑ x ∈ W, Nat.choose (kOf x) 2
      let R_ov := ∑ x ∈ W, (kOf x - 1)
      (∀ x ∈ W, 2 * cOf x ≤ kOf x) ∧
      (G_W.card : ℤ) - matchedWindowCertificateInt W J A M_pairs =
        (∑ x ∈ W.filter (fun x => 1 ≤ kOf x), ((kOf x - 1 - cOf x : ℕ) : ℤ)) ∧
      matchedWindowCertificateInt W J A M_pairs ≤ (G_W.card : ℤ) ∧
      (1 ≤ matchedWindowCertificateInt W J A M_pairs → G_W.Nonempty) ∧
      2 * S_2 ≤ K_star * R_ov ∧
      ceilDivExec (2 * S_2) K_star ≤ R_ov
  /-- **Base-Safe Fresh-Tail Cubic Overlap-Credit Certificate & `Step56` Square-Predecessor `QRCoordinate` Lock (`Class 20`, `MUR Review` §2):**
      1. For `2 ≤ M`, `(baseSafeLowerSources M N).card = (MURmaxWindowRules.murZeroFiberSurvivors M).card + (freshTailBlockedSources M N).card`,
      2. Under the cubic tail cutoff `2 * M < (N + 1) ^ 3` (`3 ≤ M`), active-tail multiplicity is `≤ 2`, so
         `freshTailFirstMoment M N = (freshTailBlockedSources M N).card + (freshTailDoubleOverlapSources M N).card`,
         and any bounds `L ≤ |baseSafeLowerSources M N|`, `freshTailFirstMoment M N ≤ U`, `K ≤ |freshTailDoubleOverlapSources M N|`
         with `U < K + L` force `(MURmaxWindowRules.murZeroFiberSurvivors M).Nonempty`,
      3. **`Step56` Square-Predecessor Neighbor `QRCoordinate` Lock:** for `5 ≤ p` with `Nat.Coprime p 6` and `H = p ^ 2 - 1`,
         `24 ∣ H`, `Nat.Coprime (H - 1) (H + 1)`, `qrEncode (2 * H) (H + 1) = (1, H - 1)`, and `qrEncode (2 * H) (H - 1) = (2, 2)`! -/
  theorem freshTail_cubic_overlap_credit_and_sqPred_qr_laws
      {M N L U K p : ℕ} (hM : 3 ≤ M) (h_cube : 2 * M < (N + 1) ^ 3)
      (hp5 : 5 ≤ p) (hp6 : Nat.Coprime p 6) :
      let H := p ^ 2 - 1
      (baseSafeLowerSources M N).card =
        (MURmaxWindowRules.murZeroFiberSurvivors M).card + (freshTailBlockedSources M N).card ∧
      freshTailFirstMoment M N =
        (freshTailBlockedSources M N).card + (freshTailDoubleOverlapSources M N).card ∧
      (L ≤ (baseSafeLowerSources M N).card →
        freshTailFirstMoment M N ≤ U →
        K ≤ (freshTailDoubleOverlapSources M N).card →
        U < K + L →
        (MURmaxWindowRules.murZeroFiberSurvivors M).Nonempty) ∧
      24 ∣ H ∧
      Nat.Coprime (H - 1) (H + 1) ∧
      Topologies.ModularTopologies.qrEncode (2 * H) (H + 1) = (1, H - 1) ∧
      Topologies.ModularTopologies.qrEncode (2 * H) (H - 1) = (2, 2)
  /-- **`BC15` & `BC16` Cubic Prime-Source Square/Mixed Cofactor Balance & Countercase Saturation (`TrackBC_V72BC15`, `Native Prime Generation` §17):**
      For `3 ≤ M` and cubic cutoff `2 * M < (z + 1) ^ 3`:
      1. Every owner `q` has `(bc15SquareCofactorSlot M z q).card ≤ 1`, and under resonance `q ∣ 2 * M`,
         `q + q * k = 2 * M` forces `(bc15SquareCofactorSlot M z q).card + (bc15MixedCofactorSlot M z q).card ≤ 1`,
      2. **Exact Witness + Square/Mixed Cofactor Balance:**
         `G_M.card + ∑_{q ∈ (z, isqrtExec(2M)] prime} (|bc15SquareCofactorSlot M z q| + |bc15MixedCofactorSlot M z q|) = |bc15PrimeLowerSources M z|`,
      3. **Countercase Saturation Equivalence:** `G_M.card = 0 ↔ cofactorMass = (bc15PrimeLowerSources M z).card`
         (so `cofactorMass + 1 ≤ (bc15PrimeLowerSources M z).card → G_M.Nonempty`). -/
  theorem bc15_cubic_primeSource_square_mixed_cofactor_balance
      {M z q : ℕ} (hM : 3 ≤ M) (h_cube : 2 * M < (z + 1) ^ 3) :
      let G_M := (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
        (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
      let Q_tail := (Finset.Icc (z + 1) (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime
      let cofactorMass := ∑ r_q ∈ Q_tail,
        ((bc15SquareCofactorSlot M z r_q).card + (bc15MixedCofactorSlot M z r_q).card)
      (bc15SquareCofactorSlot M z q).card ≤ 1 ∧
      (q ∣ 2 * M → (bc15SquareCofactorSlot M z q).card + (bc15MixedCofactorSlot M z q).card ≤ 1) ∧
      G_M.card + cofactorMass = (bc15PrimeLowerSources M z).card ∧
      (G_M.card = 0 ↔ cofactorMass = (bc15PrimeLowerSources M z).card) ∧
      (cofactorMass + 1 ≤ (bc15PrimeLowerSources M z).card → G_M.Nonempty)
  theorem waveCellLaterPrimeReserve_bounds (M s : ℕ) (Q_lat : Finset ℕ) (N_cell : ℕ → ℕ) :
      let W_s := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
      let allow := OMC.OMCsubgroupDefinitions.omcBilateralRadiusCoset W_s M
      waveCellLaterPrimeReserve M s Q_lat N_cell ≤ ∑ r ∈ allow, N_cell r ∧
      ((∃ r ∈ allow,
        (∑ q ∈ Q_lat, OMC.OMCsubgroupDefinitions.pairedRayClassCount q (2 * M) * ceilDivExec (N_cell r) q) < N_cell r) →
        1 ≤ waveCellLaterPrimeReserve M s Q_lat N_cell)
  ```

---

## `#095` — `Operations.MUR.MURWaveSymmetricSumRules`
- **Live Module:** [MURWaveSymmetricSumRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURWaveSymmetricSumRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Symmetric MUR wave-pair sums `(M - r) + (M + r) = 2M` and quadratic secant sums `(M - r)(M + r) = M^2 - r^2` + **`Step33` ESR6 Source-Retaining vs. Complement-Retaining Target-Advance Wave/QR Transport** (`Window-Selection` §4.3) + **Parabola–Hypotenuse Identity $E^2 = H + 2N$, Ordered-Radius Product/Hypotenuse Displacements, & Pure-`ℚ` Secant Angle-Tangent Shear $\tan\theta = \frac{1 - \tan\phi}{1 + \tan\phi}$** (`OMC` §§12, 12.3; **`0` `ℝ` trigonometric imports!**) + **Master Endpoint Shear $L'U' - LU = 2kL + s(U - L + 2k) - s^2$, $+2W$ Prime-Self Expiration Turnover, & `Step56` Fibonacci–Cassini Dual Quotient Lock** (`Classes 8, 24, 27, 28`; [Step56_FibonacciCassiniRadiusLockAnd240WaveAtlas_v1.lean](file:///home/nothideokuze/NewMagik/FiberSpace/ESRH/Step56_FibonacciCassiniRadiusLockAnd240WaveAtlas_v1.lean)).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.MUR.MURVariableWindowRules
  public import Topologies.PureBaseN

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURWaveSymmetricSumRules

  @[expose] public section
  ```
- **Exported Definitions & Types (Hypotenuse, Pure-`ℚ` Tangents, Master Endpoint Shear & `+2W` Entrant Radii):**
  ```lean
  def murSquaredHypotenuse (M r : ℕ) : ℕ := (M - r) ^ 2 + (M + r) ^ 2
  def murEndpointTanThetaQ (M r : ℕ) : ℚ := ((M - r : ℕ) : ℚ) / ((M + r : ℕ) : ℚ)
  def murRadiusTanPhiQ (M r : ℕ) : ℚ := (r : ℚ) / (M : ℚ)

  /-- **Class 8 & Class 28 `ℤ`-Safe Parabola Secant & Master Endpoint Shear `(L', U') = (L + s, U + 2k - s)`:**
      Unifies `s = 0` (`+2kL`), `s = k` (`+k(L + U + k)` fixed-radius shift), and `s = 2k` (`+2kU`)! -/
  def parabolaEvalZ (E x : ℤ) : ℤ := E * x - x ^ 2

  def generalEndpointShearDelta (L U k s : ℤ) : ℤ :=
    (L + s) * (U + 2 * k - s) - L * U

  /-- **Class 24 Newly Admitted Lower-Window Entrant Radii under `M ↦ M + W` (`3 ≤ M + W - R ≤ 2 + W`):** -/
  noncomputable def murStep2WEntrantRadii (M W z : ℕ) : Finset ℕ :=
    (MURminWindowRules.murProperScreenedRadii (M + W) z).filter (fun R => M - 2 ≤ R)

  /-- **`TrackF_ES_SignedPhysicalContinuance` & `S14` Source-Retained Witness Gain / Loss / Entrant Sets (`PrimeEX Complementary Carries` §§21–22):** -/
  def murWitnessRadii (M : ℕ) : Finset ℕ :=
    (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))

  def murLostWitnesses (M k : ℕ) : Finset ℕ :=
    (murWitnessRadii M).filter (fun R => R + k ∉ murWitnessRadii (M + k))

  def murGainedCarriedWitnesses (M k : ℕ) : Finset ℕ :=
    ((LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun R => R ∉ murWitnessRadii M ∧ R + k ∈ murWitnessRadii (M + k))).image (· + k)

  def murEntrantWitnesses (M k : ℕ) : Finset ℕ :=
    (murWitnessRadii (M + k)).filter (fun R' => R' < k)
  ```
- **Exported Theorems:**
  ```lean
  theorem mur_wave_symmetric_linear_sum {M : ℕ} (S : Finset ℕ) (hS : ∀ r ∈ S, r ≤ M) :
      ∑ r ∈ S, ((M - r) + (M + r)) = 2 * M * S.card
  theorem mur_secant_product_identity {M r : ℕ} (hr : r ≤ M) :
      (M - r) * (M + r) + r * r = M * M
  /-- **`Step33` Contracts `H06`–`H07` (ESR6 Source-Retaining Wave Phase Transport & Upper QR Carry):**
      Under `(M, r) ↦ (M + k, r + k)` (`r ≤ M`, `0 < q`):
      1. `L' = (M + k) - (r + k) = M - r` (lower prime source retained) and `U' = (M + k) + (r + k) = (M + r) + 2 * k`,
      2. Secant product shear `((M + k) - (r + k)) * ((M + k) + (r + k)) - (M - r) * (M + r) = 2 * k * (M - r)`,
      3. Primorial shift `k = t * W` (`q ∣ W`) leaves BOTH `(M - r) % q` and `(M + r) % q` invariant, and
      4. Upper QR carry `((M + r) + 2 * k) / q = (M + r) / q + ((M + r) % q + 2 * k) / q`! -/
  theorem source_retained_wave_transport_and_upper_qr_carry
      {M r k q t W : ℕ} (hr : r ≤ M) (hq : 0 < q) :
      (M + k) - (r + k) = M - r ∧
      (M + k) + (r + k) = (M + r) + 2 * k ∧
      ((M + k) - (r + k)) * ((M + k) + (r + k)) - (M - r) * (M + r) = 2 * k * (M - r) ∧
      (q ∣ W → ((M + t * W) + (r + t * W)) % q = (M + r) % q) ∧
      ((M + r) + 2 * k) / q = (M + r) / q + ((M + r) % q + 2 * k) / q
  /-- **Parabola–Hypotenuse Conservation, Ordered-Radius Displacements & Pure-`ℚ` Secant Tangent Law (`OMC` §§12, 12.3):**
      For `1 ≤ M` and `r₁ ≤ r₂ ≤ M` (`d = r₂ - r₁`):
      1. `murSquaredHypotenuse M r₁ = 2 * (M ^ 2 + r₁ ^ 2)` and `(2 * M) ^ 2 = murSquaredHypotenuse M r₁ + 2 * ((M - r₁) * (M + r₁))`,
      2. Exact product & hypotenuse displacements:
         `(M - r₁) * (M + r₁) - (M - r₂) * (M + r₂) = d * (r₁ + r₂)` and
         `murSquaredHypotenuse M r₂ - murSquaredHypotenuse M r₁ = 2 * d * (r₁ + r₂)`,
      3. Pure-`ℚ` Cayley/secant tangent identity:
         `murEndpointTanThetaQ M r₁ = (1 - murRadiusTanPhiQ M r₁) / (1 + murRadiusTanPhiQ M r₁)`! -/
  theorem parabola_hypotenuse_displacement_and_rational_tangent
      {M r₁ r₂ : ℕ} (hM : 1 ≤ M) (hr12 : r₁ ≤ r₂) (hr2M : r₂ ≤ M) :
      let d := r₂ - r₁
      murSquaredHypotenuse M r₁ = 2 * (M ^ 2 + r₁ ^ 2) ∧
      (2 * M) ^ 2 = murSquaredHypotenuse M r₁ + 2 * ((M - r₁) * (M + r₁)) ∧
      (M - r₁) * (M + r₁) - (M - r₂) * (M + r₂) = d * (r₁ + r₂) ∧
      murSquaredHypotenuse M r₂ - murSquaredHypotenuse M r₁ = 2 * d * (r₁ + r₂) ∧
      murEndpointTanThetaQ M r₁ =
        (1 - murRadiusTanPhiQ M r₁) / (1 + murRadiusTanPhiQ M r₁)
  /-- **Master Endpoint Shear, `+2W` Prime-Self Expiration Turnover & `Step56` Fibonacci–Cassini Quotient Lock (`Classes 8, 24, 27, 28`):**
      1. **Parabola Secant & General Shear (`Classes 8, 28`):** `parabolaEvalZ E b - parabolaEvalZ E a = (b - a) * (E - a - b)`,
         `generalEndpointShearDelta L U k s = 2 * k * L + s * (U - L + 2 * k) - s ^ 2`, and at `s = k = W_z` (`L + U = E`),
         `generalEndpointShearDelta L U W_z W_z = W_z * E + W_z ^ 2` (`Class 24` fixed-radius shift),
      2. **Subtraction-Free `+2W` Prime-Self Expiration (`Class 24`, `Double-Check #7`):** for `3 ≤ M`, `2 ≤ z`, `1 ≤ W`,
         and `∀ q ≤ z, Nat.Prime q → q ∣ W`, raw survivors persist while every prime-self rescue expires (`q ↦ q + W` composite):
         `(murProperScreenedRadii (M + W) z).card + (murPrimeSelfRescueRadii M z).card = (murProperScreenedRadii M z).card + (murStep2WEntrantRadii M W z).card`,
      3. **Fibonacci–Cassini Dual Quotient Lock (`Class 27` / `Step56`):** for any triple `(f_prev, f_cur, f_next : ℤ)` with
         `f_next = f_cur + f_prev` and `s = f_next * f_prev - f_cur ^ 2`, setting `M_f = f_cur, r_f = f_prev` yields
         `r_f ^ 2 - s = M_f * (M_f - r_f)`, `M_f ^ 2 + s = r_f * (M_f + r_f)`, and `(M_f ^ 2 + s) * (r_f ^ 2 - s) = M_f * r_f * (M_f ^ 2 - r_f ^ 2)`! -/
  theorem master_endpoint_shear_primeSelf_expiration_and_cassini_lock
      {E a b L U k s W_z f_prev f_cur : ℤ} {M W z : ℕ}
      (hM : 3 ≤ M) (hz2 : 2 ≤ z) (hW1 : 1 ≤ W)
      (hW_div : ∀ q : ℕ, q ≤ z → Nat.Prime q → q ∣ W) :
      let f_next := f_cur + f_prev
      let s_cas := f_next * f_prev - f_cur ^ 2
      parabolaEvalZ E b - parabolaEvalZ E a = (b - a) * (E - a - b) ∧
      generalEndpointShearDelta L U k s = 2 * k * L + s * (U - L + 2 * k) - s ^ 2 ∧
      (L + U = E → generalEndpointShearDelta L U W_z W_z = W_z * E + W_z ^ 2) ∧
      (MURminWindowRules.murProperScreenedRadii (M + W) z).card +
        (MURminWindowRules.murPrimeSelfRescueRadii M z).card =
        (MURminWindowRules.murProperScreenedRadii M z).card +
          (murStep2WEntrantRadii M W z).card ∧
      f_prev ^ 2 - s_cas = f_cur * (f_cur - f_prev) ∧
      f_cur ^ 2 + s_cas = f_prev * (f_cur + f_prev) ∧
      (f_cur ^ 2 + s_cas) * (f_prev ^ 2 - s_cas) =
        f_cur * f_prev * (f_cur ^ 2 - f_prev ^ 2)
  /-- **`ESR6` Signed `k`-Step / `1`-Step Witness Balance & `S14` Slack-Adjusted Signed Reserve Continuation (`PrimeEX Complementary Carries` §§21–22):**
      For `3 ≤ M`, step `k : ℕ`, and `S14` demand/capacity triples `(D6_curr, T_curr, C_curr)` at `M` and `(D6_next, T_next, C_next)` at `M + 1`
      satisfying `D6_curr = W(M) + T_curr` and `D6_next = W(M + 1) + T_next` (`σ = C_wheel - T`, `Z = D6 - C_wheel`):
      1. **General `k`-Step Signed Witness Balance:**
         `(murWitnessRadii (M + k)).card + (murLostWitnesses M k).card = (murWitnessRadii M).card + (murGainedCarriedWitnesses M k).card + (murEntrantWitnesses M k).card`,
      2. **Exact `k = 1` Diagonal Entrant Law (`M = 5 → 6: 1 + 1 = 2 + 0 + 0`):**
         `(murEntrantWitnesses M 1).card = (if Nat.Prime (M + 1) then 1 else 0)` and
         `(murWitnessRadii (M + 1)).card + (murLostWitnesses M 1).card = (murWitnessRadii M).card + (murGainedCarriedWitnesses M 1).card + (if Nat.Prime (M + 1) then 1 else 0)`,
      3. **`S14` Signed Reserve Continuation & Nonnegative-Overcount Positivity Receiver (`0 ≤ σ_next`):**
         `Z_next + L_1 + σ_next = Z_curr + G_1 + 1_{Prime(M+1)} + σ_curr`, and when `0 ≤ σ_next` (`T_next ≤ C_next`),
         `L_1 + σ_next < Z_curr + G_1 + 1_{Prime(M+1)} + σ_curr → (0 < Z_next ∧ 1 ≤ (murWitnessRadii (M + 1)).card)`. -/
  theorem esr6_signed_witness_balance_and_s14_reserve_continuation
      {M k : ℕ} {D6_curr T_curr C_curr D6_next T_next C_next : ℤ}
      (hM : 3 ≤ M)
      (hD_curr : D6_curr = ((murWitnessRadii M).card : ℤ) + T_curr)
      (hD_next : D6_next = ((murWitnessRadii (M + 1)).card : ℤ) + T_next) :
      let σ_curr := C_curr - T_curr
      let Z_curr := D6_curr - C_curr
      let σ_next := C_next - T_next
      let Z_next := D6_next - C_next
      let L_1 := ((murLostWitnesses M 1).card : ℤ)
      let G_1 := ((murGainedCarriedWitnesses M 1).card : ℤ)
      let diag_M1 : ℤ := if Nat.Prime (M + 1) then 1 else 0
      (murWitnessRadii (M + k)).card + (murLostWitnesses M k).card =
        (murWitnessRadii M).card + (murGainedCarriedWitnesses M k).card + (murEntrantWitnesses M k).card ∧
      (murEntrantWitnesses M 1).card = (if Nat.Prime (M + 1) then 1 else 0) ∧
      Z_curr + σ_curr = ((murWitnessRadii M).card : ℤ) ∧
      Z_next + σ_next = ((murWitnessRadii (M + 1)).card : ℤ) ∧
      Z_next + L_1 + σ_next = Z_curr + G_1 + diag_M1 + σ_curr ∧
      (0 ≤ σ_next → L_1 + σ_next < Z_curr + G_1 + diag_M1 + σ_curr →
        0 < Z_next ∧ 1 ≤ (murWitnessRadii (M + 1)).card)
  ```

---

## `#096` — `Operations.MUR.MURsummation`
- **Live Module:** [MURsummation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURsummation.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Master multi-band MUR summation ledger aggregating `MURminWindowRules`, `MURmaxWindowRules`, `MURVariableWindowRules`, and `MURWaveSymmetricSumRules` + **Unified Window-Selection & Weighted-Certificate Summation Consumer** (`Window-Selection` §22 / §26; `0` `omega`) + **Weighted MUR Mass Summation, Canonical `14 × 14` / `13 × 13` `ExactSpecies14` Endpoint-Pair Matrix Conservation, & Pure-`ℚ` Paired $+2$ Catalan Weight $B(x)$ + Construction-History Multiplicity** (`MUR Review` §§6, 8 & `Classes 1, 19, 26`).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.MUR.MURWaveSymmetricSumRules
  public import LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.MURsummation

  @[expose] public section
  ```
- **Exported Definitions & Types (Window Certificates, Weighted MUR Mass, `14 × 14` / `13 × 13` Species Matrix & Catalan $+2$ Weight):**
  ```lean
  /-- Aggregated MUR Sub-Half Prime-Lower Supply & Upper-Composite Owner Summation Record. -/
  structure MURSummationLedger (M a b_hi : ℕ) where
    lowerPrimeRadii : Finset ℕ
    upperCompositeRadii : Finset ℕ
    goldbachWinnerRadii : Finset ℕ
    h_disj : Disjoint goldbachWinnerRadii upperCompositeRadii
    h_union : goldbachWinnerRadii ∪ upperCompositeRadii = lowerPrimeRadii

  /-- **Certified Window-Selection Witness Package (`Window-Selection` §22 / §26):**
      Bundles an admissible physical window `S ⊆ midpointOddRadiusFinset M`, complete proper-stage alphabet `J`,
      incidence ceiling `U_inc`, and prior-overlap floor `L_ov` with `U_inc < S.card + L_ov`. -/
  structure WindowSelectionCertificate (M : ℕ) where
    S : Finset ℕ
    J : Finset ℕ
    U_inc : ℕ
    L_ov : ℕ
    h_sub_carrier : S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
    h_stages_complete : OMC.OMCPairwiseOperations.modularActiveOddStages M ⊆ J
    h_inc_le : MURminWindowRules.windowRawProperIncidence M J S ≤ U_inc
    h_ov_le : L_ov ≤ MURminWindowRules.windowPriorOverlapCredit M J S
    h_strict_margin : U_inc < S.card + L_ov

  /-- **Class 1 Universal Weighted MUR Mass Functional `M_w(S) = ∑_{x ∈ S} w(x)`:** -/
  def murWeightedMass {α R : Type*} [AddCommMonoid R] (S : Finset α) (w : α → R) : R :=
    ∑ x ∈ S, w x

  /-- **Class 19 Canonical `14`-Species & `13`-Non-Unit Endpoint-Pair Matrix Cells (`Double-Check #2`):** -/
  def allExactSpecies14 : Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
    {.UNIT, .P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ,
     .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C}

  def nonUnitExactSpecies13 : Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
    allExactSpecies14.erase .UNIT

  def murEndpointSpeciesCell
      (M : ℕ) (S : Finset ℕ)
      (spL spU : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) : Finset ℕ :=
    S.filter (fun R =>
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - R) = spL ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + R) = spU)

  /-- **Class 26 Pure-`ℚ` Paired `+2` Catalan Weight `B(x) = w_G(x) + w_G(x + 2)` (`0` `ℝ`!):** -/
  def pairedCatalanStep2WeightQ (x : ℕ) : ℚ :=
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ x +
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (x + 2)

  /-- **High-Scale Coprime-to-6 MUR Radius Finset (`r ∈ [0, M - 7]`, includes `r = 0` Homo-Rail Midpoints, `Primes Minus One Modulo` pp. 29, 44):** -/
  def murAdmissibleRadiiGe7 (M : ℕ) : Finset ℕ :=
    (Finset.range (M - 6)).filter (fun r => Nat.Coprime (M - r) 6 ∧ Nat.Coprime (M + r) 6)

  /-- **Active Odd Striker Primes `5 ≤ q ≤ isqrtExec (2 * M)` & Endpoint Striker Hit Count `d(z)`:** -/
  noncomputable def activeOddStrikersGe5 (M : ℕ) : Finset ℕ :=
    (Finset.Icc 5 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter
      (fun q => q ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)

  noncomputable def endpointStrikerHitCount (M z : ℕ) : ℕ :=
    ((activeOddStrikersGe5 M).filter (fun q => q ∣ z)).card

  /-- **Subtraction-Free 5-Term Parent-Prime-Corrected & Two-Tier MUR Ledger (`Primes Minus One Modulo` pp. 15, 28–29, 44; Referee Traps 3 & 4):**
      Resolves parent-prime self-hits (`1 · q` for primes `7 ≤ q ≤ ⌊√(2M)⌋`) and intra-endpoint multi-striker overlaps `∑_{comp} (d(z) - 1)`
      in pure `ℕ` across all six mod-12 lanes (including `r = 0`):
      - 5-Term Wave Conservation: `G_ge7 + I_div = A_ge7 + P_self + R_intra + R_bilateral`,
      - Two-Tier Bilateral Conservation: `I_bilateral + P_self + R_intra = I_div` and `G_ge7 + I_bilateral = A_ge7 + R_bilateral`! -/
  structure FiveTermMURLedger (M : ℕ) where
    A_ge7 : ℕ       -- (murAdmissibleRadiiGe7 M).card
    I_div : ℕ       -- ∑ r, (endpointStrikerHitCount M (M - r) + endpointStrikerHitCount M (M + r))
    P_self : ℕ      -- Self-hit credit for primes 7 ≤ q ≤ isqrtExec (2 * M) landing on endpoints
    R_intra : ℕ     -- Intra-endpoint multi-striker overlap ∑_{comp} (d(z) - 1)
    I_bilateral : ℕ -- Composite endpoint count C_left + C_right
    R_bilateral : ℕ -- Bilateral composite-composite chord collisions
    G_ge7 : ℕ       -- Unordered prime-prime witnesses with 7 ≤ M - r ≤ M + r

  noncomputable def mkFiveTermMURLedger (M : ℕ) : FiveTermMURLedger M :=
    let R := murAdmissibleRadiiGe7 M
    let isP := fun z => z ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
    let dOf := endpointStrikerHitCount M
    { A_ge7 := R.card
      I_div := ∑ r ∈ R, (dOf (M - r) + dOf (M + r))
      P_self := (R.filter (fun r => isP (M - r) ∧ 1 ≤ dOf (M - r))).card +
                (R.filter (fun r => isP (M + r) ∧ 1 ≤ dOf (M + r))).card
      R_intra := (∑ r ∈ R.filter (fun r => ¬ isP (M - r)), (dOf (M - r) - 1)) +
                 (∑ r ∈ R.filter (fun r => ¬ isP (M + r)), (dOf (M + r) - 1))
      I_bilateral := (R.filter (fun r => ¬ isP (M - r))).card + (R.filter (fun r => ¬ isP (M + r))).card
      R_bilateral := (R.filter (fun r => ¬ isP (M - r) ∧ ¬ isP (M + r))).card
      G_ge7 := (R.filter (fun r => isP (M - r) ∧ isP (M + r))).card }
  ```
- **Exported Theorems:**
  ```lean
  theorem murSummationLedger_winner_pos_of_upper_lt_lower
      {M a b_hi : ℕ} (L : MURSummationLedger M a b_hi)
      (h_lt : L.upperCompositeRadii.card < L.lowerPrimeRadii.card) :
      L.goldbachWinnerRadii.Nonempty
  /-- **Master Single-Window & Weighted-Family Window-Selection Consumer Theorems (`Window-Selection` §22 / §26):**
      1. Any `C : WindowSelectionCertificate M` (`3 ≤ M`) certifies `∃ R ∈ C.S, Nat.Prime (M - R) ∧ Nat.Prime (M + R)`,
      2. Across any finite family `F_win` of admissible windows `S ⊆ midpointOddRadiusFinset M` with valid integer lower certificates
         `B S ≤ (G(S) : ℤ)` (such as `K - U + L`, `R011` `matchedWindowCertificateInt`, or `R16A` second-moment `d_2`),
         `1 ≤ ∑ S ∈ F_win, B S` forces `∃ S ∈ F_win, ∃ R ∈ S, Nat.Prime (M - R) ∧ Nat.Prime (M + R)`! -/
  theorem goldbach_pos_of_windowSelection_or_certificate_sum
      {M : ℕ} (hM : 3 ≤ M) (F_win : Finset (Finset ℕ)) (B : Finset ℕ → ℤ)
      (h_adm : ∀ S ∈ F_win, S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M)
      (h_cert : ∀ S ∈ F_win, B S ≤
        ((MURminWindowRules.windowUnobstructedSurvivors M
            (OMC.OMCPairwiseOperations.modularActiveOddStages M) S).card : ℤ)) :
      (∀ C : WindowSelectionCertificate M, ∃ R ∈ C.S, Nat.Prime (M - R) ∧ Nat.Prime (M + R)) ∧
      (1 ≤ (∑ S ∈ F_win, B S) → ∃ S ∈ F_win, ∃ R ∈ S, Nat.Prime (M - R) ∧ Nat.Prime (M + R))
  /-- **Weighted MUR Mass Conservation, `14 × 14` / `13 × 13` Endpoint-Species Matrix & Pure-`ℚ` Catalan `+2` Laws (`Classes 1, 19, 26`):**
      1. **Weighted Union-Set Inclusion–Exclusion (`Class 1`):**
         `murWeightedMass (A ∪ B_set) w + murWeightedMass (A ∩ B_set) w = murWeightedMass A w + murWeightedMass B_set w`,
      2. **Canonical `14 × 14` & Interior `13 × 13` Endpoint-Species Matrix Conservation (`Class 19`):**
         `murWeightedMass S w = ∑ uv ∈ allExactSpecies14 ×ˢ allExactSpecies14, murWeightedMass (murEndpointSpeciesCell M S uv.1 uv.2) w`,
         and whenever `S ⊆ midpointOddRadiusFinset M` (`3 ≤ M`), `1` never occurs as an endpoint so the `13 × 13 = 169` non-unit matrix exhausts `S`
         with `murEndpointSpeciesCell M S .P_A .P_A = S.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))`,
      3. **Pure-`ℚ` Paired `+2` Catalan Identity (`Class 26` / `MUR Review` §8):** for odd `x ≥ 1`,
         `pairedCatalanStep2WeightQ x = (4 * ((x + 1 : ℕ) : ℚ) * (Topologies.ModularSignatures.chi4Nat x : ℚ)) / (((x : ℚ) ^ 2) * (((x + 2 : ℕ) : ℚ) ^ 2))`,
      4. **Construction-History Multiplicity Decomposition (`Class 26`):** on any `N_set : Finset ℕ`,
         `∑ n ∈ N_set, (LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity n : ℚ) * catalanWeightQ n = murWeightedMass N_set catalanWeightQ + ∑ n ∈ N_set, (LimitsAndBounds.PseudoGPFownershipRules.historySurplus n : ℚ) * catalanWeightQ n`! -/
  theorem murWeightedMass_speciesMatrix_and_catalan_step2_laws
      {M x : ℕ} (hM : 3 ≤ M) (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
      (A B_set S N_set : Finset ℕ) (w : ℕ → ℚ) :
      murWeightedMass (A ∪ B_set) w + murWeightedMass (A ∩ B_set) w =
        murWeightedMass A w + murWeightedMass B_set w ∧
      allExactSpecies14.card = 14 ∧
      nonUnitExactSpecies13.card = 13 ∧
      murWeightedMass S w =
        (∑ uv ∈ allExactSpecies14 ×ˢ allExactSpecies14,
          murWeightedMass (murEndpointSpeciesCell M S uv.1 uv.2) w) ∧
      (S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M →
        murWeightedMass S w =
          (∑ uv ∈ nonUnitExactSpecies13 ×ˢ nonUnitExactSpecies13,
            murWeightedMass (murEndpointSpeciesCell M S uv.1 uv.2) w) ∧
        murEndpointSpeciesCell M S .P_A .P_A =
          S.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))) ∧
      pairedCatalanStep2WeightQ x =
        (4 * ((x + 1 : ℕ) : ℚ) * (Topologies.ModularSignatures.chi4Nat x : ℚ)) /
          (((x : ℚ) ^ 2) * (((x + 2 : ℕ) : ℚ) ^ 2)) ∧
      (∀ n ∈ N_set, 2 ≤ n → 1 ≤ LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity n) ∧
      ((∀ n ∈ N_set, 2 ≤ n) →
        (∑ n ∈ N_set,
          (LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity n : ℚ) *
            ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ n) =
          murWeightedMass N_set ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ +
            (∑ n ∈ N_set,
              (LimitsAndBounds.PseudoGPFownershipRules.historySurplus n : ℚ) *
                ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ n))
  /-- **Unconditional 5-Term Parent-Prime-Corrected & Two-Tier MUR Conservation + Strict Recovery Criterion (`Primes Minus One Modulo` pp. 15, 29, 44):**
      For every `7 ≤ M`:
      1. `mkFiveTermMURLedger_exact_conservation` constructs `L : FiveTermMURLedger M` satisfying
         `L.A_ge7 = (murAdmissibleRadiiGe7 M).card`,
         `L.G_ge7 = ((murAdmissibleRadiiGe7 M).filter (fun r => (M - r) ∈ UnifiedPrimeCarrier ∧ (M + r) ∈ UnifiedPrimeCarrier)).card`,
         `L.I_bilateral + L.P_self + L.R_intra = L.I_div`,
         `L.G_ge7 + L.I_bilateral = L.A_ge7 + L.R_bilateral`,
         and **`L.G_ge7 + L.I_div = L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral`**,
      2. Whenever `L.I_div < L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral`, strictly `1 ≤ L.G_ge7`! -/
  theorem fiveTerm_and_twoTier_mur_ledger_conservation
      {M : ℕ} (hM : 7 ≤ M) (L_in : FiveTermMURLedger M) :
      (∃ L : FiveTermMURLedger M,
        L.A_ge7 = (murAdmissibleRadiiGe7 M).card ∧
        L.G_ge7 = ((murAdmissibleRadiiGe7 M).filter (fun r =>
          (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card ∧
        L.I_bilateral + L.P_self + L.R_intra = L.I_div ∧
        L.G_ge7 + L.I_bilateral = L.A_ge7 + L.R_bilateral ∧
        L.G_ge7 + L.I_div = L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral) ∧
      (L_in.G_ge7 + L_in.I_div = L_in.A_ge7 + L_in.P_self + L_in.R_intra + L_in.R_bilateral →
        L_in.I_div < L_in.A_ge7 + L_in.P_self + L_in.R_intra + L_in.R_bilateral →
        1 ≤ L_in.G_ge7)
  /-- **`v1.5.5` Carrier Continuity: `BilateralFTDMPairCarrier` `13 × 13` Species Matrix & Reflected Catalan Product Conservation:** -/
  theorem bilateralFTDM_speciesMatrix_and_catalan_conservation
      {A W M : ℕ} (hW : 0 < W) (hM : 3 ≤ M)
      (S : Finset ℕ) (hS : S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M)
      (spL spU : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) :
      let C := OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW S
      murEndpointSpeciesCell M S spL spU =
        S.filter (fun R => (C.loSample R).species14 = spL ∧ (C.hiSample R).species14 = spU) ∧
      murEndpointSpeciesCell M S .P_A .P_A =
        MURWaveSymmetricSumRules.murWitnessRadii M ∩ S ∧
      (∀ R ∈ S,
        (C.loSample R).catalanWeightQ * (C.hiSample R).catalanWeightQ =
          ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M - R) *
          ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M + R))
  ```

---

## `#097` — `Operations.OvercomingSelbergParity`
- **Live Module:** [OvercomingSelbergParity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Explicit **`OSP-01`–`OSP-06` Specification** locked in [ProceedConfirmation.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ProceedConfirmation.pdf) and [Crosswalk_Ledger_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Crosswalk_Ledger_v1.md) (`CANDIDATE-GUARD-43` + 4 discrete asymmetry-breaking mechanisms).
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.QuotientWaveShearCRT
  public import Operations.MUR.MURsummation
  public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
  public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OvercomingSelbergParity

  @[expose] public section
  ```
- **Exported Definitions & Types (`OSP-01`–`OSP-06`):**
  ```lean
  /-- **`OSP-01` (Binary Divisibility Shadow & Symmetric 1D Parity Cancellation Trap — `CANDIDATE-GUARD-43`):**
      Formalizes both the flat-congruence divisibility shadow `binaryDivisibilityShadow z n = {2 ≤ q ≤ z prime | q ∣ n}`
      (which evaluates to `∅` identically on a prime `p₁ > z` and a rough semiprime `q₁ * q₂` with `z < q₁ ≤ q₂`)
      and why any parity-blind symmetric bound `B` cancels to `0` margin (`B - B = 0`). -/
  def binaryDivisibilityShadow (z n : ℕ) : Finset ℕ :=
    (Finset.Icc 2 z).filter
      (fun q => (Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅) && (n % q == 0))

  structure Symmetric1DSieveTrap where
    A_supply : ℕ
    T_sym_cap : ℕ
    h_blind : A_supply ≤ T_sym_cap

  /-- **`OSP-05` Bilateral `Ω`-Excess (`0` iff `.P_A × .P_A`, `1` on Chen `1+2` pairs):** -/
  def bilateralOmegaExcess (a b : ℕ) : ℕ :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega a +
     Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega b) - 2

  /-- **`OSP-02`–`OSP-05` Four Discrete Asymmetry-Breaking Parity-Bypass Mechanisms:** -/
  inductive ParityBypassMechanism where
    | M1_PreClipped2QupFubiniTranspose   -- OSP-02: ≤ 1 composite owner per (cell, d) fiber (< 2q_up odd span)
    | M2_TopDownQuotientShearSeparation  -- OSP-03: exact m = x / GPF(x) cofactor without +1/+2 bottom-up slack
    | M3_FTDMPrimeEXPolarityDeconstruct  -- OSP-04: mod-12/mod-24 Chain-2 PseudoSquare immunity & RSC 5-tuple filter
    | M4_MultiStepPredecessorTurnover    -- OSP-05: deduplicated predecessor-slice union & bilateral Ω-excess = 0 lock
    deriving DecidableEq, Repr

  /-- **`OSP-06` Unified `ParityBypassCertificate`:**
      Consumed by Stage 8 (`SemiprimeWitnessLock`, `FubiniCellTranspose6dPlacement`, `ExactFlickerGeneralizedGoldbachBinary`)
      and Stage 9 (`TwinSegmentRelayAndBisection`). Certifies that actual composite obstructions `O_actual`
      are strictly bounded by an asymmetric capacity `C_asym < A_supply + C_credit`. -/
  structure ParityBypassCertificate where
    mechanism : ParityBypassMechanism
    A_supply : ℕ
    C_credit : ℕ
    O_actual : ℕ
    C_asym : ℕ
    N_winners : ℕ
    h_conservation : N_winners + O_actual = A_supply + C_credit
    h_asym_dom : O_actual ≤ C_asym
    h_strict_margin : C_asym < A_supply + C_credit

  /-- **`OSP-06` Grounded `ParityBypassCertificate`:**
      Extends `ParityBypassCertificate` with explicit finite carrier sets `(supplySet, winnerSet, obstructedSet)`
      certifying `Disjoint winnerSet obstructedSet`, `winnerSet ⊆ supplySet`, and exact cardinality grounding. -/
  structure GroundedParityBypassCertificate extends ParityBypassCertificate where
    supplySet : Finset ℕ
    winnerSet : Finset ℕ
    obstructedSet : Finset ℕ
    h_disj_wo : Disjoint winnerSet obstructedSet
    h_sub_w : winnerSet ⊆ supplySet
    h_card_sup : supplySet.card = A_supply
    h_card_win : winnerSet.card = N_winners
    h_card_obs : obstructedSet.card = O_actual
  ```
- **Exported Theorems (`OSP-01`–`OSP-06`):**
  ```lean
  /-- `OSP-01`: Symmetric 1D cancellation (`T.A_supply - T.T_sym_cap = 0`), binary divisibility shadow indistinguishability,
      Liouville sign cancellation, and Native Omega v4.0 quarter-turn axis separation (`gaussI` vs `-1`). -/
  theorem osp01_selberg_symmetric_bound_cancels_to_zero
      (T : Symmetric1DSieveTrap) {z p₁ q₁ q₂ n : ℕ}
      (hp₁ : Nat.Prime p₁) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
      (hzp : z < p₁) (hzq : z < q₁) (hq_le : q₁ ≤ q₂) :
      T.A_supply - T.T_sym_cap = 0 ∧
      binaryDivisibilityShadow z p₁ = ∅ ∧
      binaryDivisibilityShadow z (q₁ * q₂) = ∅ ∧
      (-1 : ℤ) ^ (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP p₁) +
        (-1 : ℤ) ^ (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP (q₁ * q₂)) = 0 ∧
      ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP p₁) =
          Topologies.Domains.SignedIntegerDomains.gaussI ∧
      ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP (q₁ * q₂)) =
          (-1 : Topologies.Domains.SignedIntegerDomains.GaussInt) ∧
      (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n % 2 = 0 →
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
          (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n)).im = 0) ∧
      (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n % 2 = 1 →
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
          (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n)).re = 0)
  theorem selberg_binary_shadow_indistinguishable {z p₁ q₁ q₂ : ℕ}
      (hp₁ : Nat.Prime p₁) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
      (hzp : z < p₁) (hzq : z < q₁) (hq_le : q₁ ≤ q₂) :
      binaryDivisibilityShadow z p₁ = ∅ ∧
      binaryDivisibilityShadow z (q₁ * q₂) = ∅ ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega p₁ = 1 ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (q₁ * q₂) = 2
  /-- `OSP-02`: Pre-clipped `< 2d` cell transpose bounds composite hits by distinct owner image cardinality. -/
  theorem osp02_preclipped_cell_transpose_cap
      {d x y : ℕ} (hd_odd : d % 2 = 1) (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1)
      (hdx : d ∣ x) (hdy : d ∣ y) (hle : x ≤ y) (h_span : y - x < 2 * d) :
      x = y
  /-- `OSP-03`: Top-Down Quotient-Shear `m = x / GPF(x)` eliminates bottom-up progression slack. -/
  theorem osp03_quotient_shear_zero_slack_partition (W : Finset ℕ) (h2 : ∀ x ∈ W, 2 ≤ x) :
      (W.filter LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite).card =
        ∑ q ∈ W.image LimitsAndBounds.GPFownershipRules.gpfOf,
          ((W.filter LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite).filter
            (fun x => LimitsAndBounds.GPFownershipRules.gpfOf x = q)).card
  /-- `OSP-04`: Mod-6 / Mod-12 polarity strictly excludes all Chain-2 PseudoSquares from `5 mod 6` and `{5,7,11} mod 12`. -/
  theorem osp04_chain2_polarity_exclusion {x : ℕ} (h_mod6 : x % 6 = 5) :
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf x ≠ .PS_SQ
  /-- `OSP-05`: Bilateral `Ω`-excess vanishes iff `(a, b)` is a genuine prime–prime pair (`.P_A × .P_A`), whereas Chen `1+2` pairs evaluate strictly to `1`. -/
  theorem bilateralOmegaExcess_eq_zero_iff_pa_pair {a b : ℕ} (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) :
      (bilateralOmegaExcess a b = 0 ↔
        a ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        b ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ∧
      ((a ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega b = 2) →
        bilateralOmegaExcess a b = 1)
  /-- `OSP-06`: Master Parity-Bypass Producer Theorem (`C_asym < A_supply + C_credit → 1 ≤ N_winners`). -/
  theorem osp06_winners_pos_of_parity_bypass (P : ParityBypassCertificate) :
      1 ≤ P.N_winners
  /-- **`v1.5.5` Carrier Continuity (`OSP-04`–`OSP-06` Directly on Modulated `FTDMCodedSample` & `BilateralFTDMPairCarrier`):** -/
  theorem osp04_ftdm_sample_polarity_exclusion {A n : ℕ} :
      let s := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A n
      s.mod12Rail ∈ ({some .R5, some .R7, some .R11} :
        Finset (Option ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail)) →
        s.pseudo9 ≠ .PS_SQ
  theorem osp05_ftdm_pair_omegaExcess_eq_zero_iff_PA_PA {A a b : ℕ}
      (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) :
      let lo := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A a
      let hi := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A b
      (lo.bigOmega + hi.bigOmega) - 2 = 0 ↔ lo.species14 = .P_A ∧ hi.species14 = .P_A
  theorem osp06_grounded_winners_of_bilateralFTDM_margin
      {A W M C_asym : ℕ} (hW : 0 < W) (hM : 3 ≤ M)
      (R_cand : Finset ℕ) (hR : ∀ r ∈ R_cand, r ≤ M - 2)
      (h_dom : (R_cand.filter (fun r =>
        ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).loSample r).species14 = .P_A ∧
        ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).hiSample r).species14 ≠ .P_A)).card ≤ C_asym)
      (h_margin : C_asym < (R_cand.filter (fun r =>
        ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).loSample r).species14 = .P_A)).card) :
      let C := OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand
      let G_win := R_cand.filter (fun r => (C.loSample r).species14 = .P_A ∧ (C.hiSample r).species14 = .P_A)
      (∃ P : GroundedParityBypassCertificate,
        P.winnerSet = G_win ∧ P.N_winners = G_win.card ∧ 1 ≤ P.N_winners) ∧
      G_win.Nonempty ∧
      (∀ r ∈ G_win,
        (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
  theorem osp06_winners_of_bilateralFTDM_margin
      {A W M C_asym : ℕ} (hW : 0 < W) (hM : 3 ≤ M)
      (R_cand : Finset ℕ) (hR : ∀ r ∈ R_cand, r ≤ M - 2)
      (h_dom : (R_cand.filter (fun r =>
        ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).loSample r).species14 = .P_A ∧
        ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).hiSample r).species14 ≠ .P_A)).card ≤ C_asym)
      (h_margin : C_asym < (R_cand.filter (fun r =>
        ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).loSample r).species14 = .P_A)).card) :
      let C := OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand
      let G_win := R_cand.filter (fun r => (C.loSample r).species14 = .P_A ∧ (C.hiSample r).species14 = .P_A)
      (∃ P : ParityBypassCertificate, P.N_winners = G_win.card ∧ 1 ≤ P.N_winners) ∧
      G_win.Nonempty ∧
      (∀ r ∈ G_win,
        (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
  ```
