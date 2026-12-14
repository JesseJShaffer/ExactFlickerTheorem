# Stage 4 Specsheet — `FlickerWaveform/` (`15` Modules: `#034`–`#048`)

- **Folder:** [FlickerWaveform/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform) (`10` root modules + `5` in `Evolution/`)
- **Authoritative Sources:**
  - [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) (pp. 1–15, 16–20, 29, 52; per [ExactFlicker.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactFlicker.lean): *"IdeasConvoContinued.pdf — It has all the formulas"*)
  - [5UP_ExactSpecies_Flicker_RSC_Formulations_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_ExactSpecies_Flicker_RSC_Formulations_2026-11-09_v1.md) (`F1`–`F48`)
  - [5UP_Fibonacci_Gear_Equations_Species_Gaps_Catalan_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Fibonacci_Gear_Equations_Species_Gaps_Catalan_2026-11-09_v1.md) (§§1–13)
  - [5UP_Fibonacci_ExactSignature_TDM_Burau_Goldbach_Lean_Expansion_2026-10-27_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Fibonacci_ExactSignature_TDM_Burau_Goldbach_Lean_Expansion_2026-10-27_v1.md) (§§1–11)
  - [ResearchConvoBisections.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ResearchConvoBisections.pdf) (pp. 1–77: Progressive Lighthouse + OFM 3-Regime Coset Construction, $P_7\# / P_8\#$ Stage-Selector Bisection, 4-Chain Pseudoprime Timing & Squareorial/Cuborial `91.57%` Power-Free Lane Extinction, Square-Horizon Caterpillar Gait Guard, and 5-Population Peano Turnover)
  - `5UP_Flicker_Prefix_Waves_Shears_Rays_ZeroFibers_Anchors_PNext_2026-10-12.md` (§§0–16: Two-Regime Number-Line Bisection `[0, N!) ⊔ ⨆_{j ≥ 1} [jN!, (j+1)N!)`, Raw Shadow $H_q(j) = a_q\varphi(W) + E_q(j)$ vs. Disjoint First-Owner $D_q(j)$, Diagonal Shear, and Segment Coordinate Transport) & Google Drive `5UP_Full_Modular_Lighthouse_Diagonal_Shear_Conversation_2026-09-30` / `Branch • Lean Twin Primes.pdf`
  - [Step225](file:///home/nothideokuze/NewMagik/ES_Zeros/Step225_NativeFlickerClockAndPrimeEXPlacement_v1.lean), [Step228](file:///home/nothideokuze/NewMagik/ES_Zeros/Step228_PrefixCosetPn1Continuance_v1.lean), [Step230](file:///home/nothideokuze/NewMagik/ES_Zeros/Step230_ExactFlickerPhysicalClosure_v1.lean), [Step231](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean), [Step232](file:///home/nothideokuze/NewMagik/ES_Zeros/Step232_ExactFlickerGapAndFibonacciSeries_v1.lean), [Step253a](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean), [LucasPullbackSquareorialBridge_v1](file:///home/nothideokuze/NewMagik/ES_Zeros/LucasPullbackSquareorialBridge_v1.lean)
- **Stage Role (Downstream of Stage 3 `ExactSpecies/` $\longrightarrow$ Feeding Stage 5 `FTDM_Orthogonal_WaveModulator/`):**
  - **Stage 4A (`#034`–`#039`):** Prefix Cosets ($b_W(r) = [\gcd(r, W)=1]$, $Q_A = \frac{A}{W}\varphi(W)$), 3-level Wave/Coset displacements $x = jA + cW + a$, Factorial/Primorial & Squareorial/Cuborial Lighthouses (including `F35`–`F36` mod-120 power confinement), Variable Anchor transport, and $P_s\#$ Obstruction-Density Bisection.
  - **Stage 4B (`#040`–`#043`):** Quotient-digit towers (`F2`), guarded depth pulses $D_{p,e}(t,r)$ & valuation selectors $V_{p,e}(t,r)$ (`F1`–`F4`), $+T_{p,e}$-shifted `ℕ`-safe window counts $C_{p,e}(t_0, J, r)$, taxonomy-aligned RSC pulse registers (`F16a`–`F16d` with $J_{p,0} = J_p - s_p$), 5-marker $\Phi_{A;t,r}^{\mathrm{corr}}$ & 6-marker $\Psi_{A;t,r}(\mathbf{u}, a)$ WaveSet Flicker polynomials, $\sqrt{U}$ Quotient-Shear closure (`F22`), per-species Pseudo-Model A & B 13-row decompositions (p. 10), **dual Pulse-Grid vs. Disjoint Quotient-Zone Positional WaveSet Flicker series** $F_\tau^{\mathrm{Wave}}(q, x; A, W, U)$ (p. 11), **standardized 3-tier odd-lattice gap series** ($\mathcal{G}, \mathcal{H}^{\mathbb{Z}}, \mathcal{Z}^{\mathrm{odd}}$), **genealogical parent-prime-to-composite TDM generators** ($\mathcal{T}_{\mathrm{LPF}\to\tau}, \mathcal{T}_{\mathrm{GPF}\to\tau}$, p. 12), wave-to-wave species turnover $K_{\sigma,\tau}(t)$ (`F47`–`F48`), and the **Mirrored MUR Goldbach Flicker Generator** $\mathcal{M}_E(z; u, v_0, w, h, a)$, $B_\tau^{\mathrm{odd}}(E)$, $K(E)$, & bilateral phase locks $\nu_{q,e}^{\mathrm{odd}}(E)$ (p. 12 & `F37`–`F42`).
  - **Stage 4C (`#044`–`#048`):** First, square (`F43`–`F44`), cube (`F46`), and general $d$-th power binomial (`F45`) Fibonacci gears, cleared-denominator $S_1, S_2, S_3$ timing polynomials, domain-guarded Catalan gear teeth & $\chi_4(2(F_n+s)-a)$ reflection laws, prime-source ranks of apparition $z(p)$ & mod-840 Pisano return, **unconditional 4-step Lucas escape** ($X_{n+4} - X_n = 2L_{n+2}$), stride-$h$ Lucas gap recurrences ($g_{j+2} = L_h g_{j+1} - \varepsilon g_j + L_h - \varepsilon - 1$, $L_{12} = 322$), power-gear gap factorizations, and $P_n \to P_{n+1}$ Flicker evolution.
- **Quarantine Summary:** `15 / 15` Main Discrete Backbone (`quarantined_rc: false`; **`0` `ℝ`/`ℂ` imports**).

---

## Mathematical Audit of `IdeasConvoContinued.pdf` (pp. 1–18): Preserved Locks vs. Caught Edge-Case Guards & Flaws

| # | Location in `IdeasConvoContinued.pdf` | Audit Verdict | How Preserved / Guarded in Specsheets |
|---:|---|---|---|
| 1 | **pp. 1, 3–4, 9–10:** `j_0 = j - s` gating, retained amplitude `B`, `+T_{p,e}` `ℕ`-safe $C_{p,e}(t_0,J,r)$ with $[g_{p,e}\mid r]$, odd-restricted $3 \le p \le M$ in $B_\tau^{\mathrm{odd}}(E)$, $E \ge 6$ in $K(E) > 0 \iff N_{\mathrm{odd}}(E) > 0$, odd-interior $\mathcal{Z}_{\mathrm{pseudoSQ,odd}}^{\mathrm{odd}}(w) = \frac{w^7}{1-w^4}$ | **100% Verified** | Preserved verbatim across `#040`, `#042`, `#043`. |
| 2 | **p. 10 Table:** 13-species Pseudo-Model A ($\widetilde{\mathcal{D}}_{\tau,A}$) & Pseudo-Model B ($\widetilde{\mathcal{D}}_{\tau,B}$) rows | **100% Verified** (sum of Unit + 13 Model-B rows telescopes via $H_{PQC}^B = H_P^B H_Q^B$ to $H_P^B[1 + r(H_Q^B - 1)]$) | Preserved in `#042` (`mkPseudoModelASpeciesFormulas`, `mkPseudoModelBSpeciesFormulas`). |
| 3 | **p. 11 §3:** WaveSet Catalan sign-transport $\chi_4(At + r) = (-1)^{t \cdot [A \equiv 2 \bmod 4]}\chi_4(r)$ | **Missing Hypothesis Caught:** Fails if $A$ is **odd** (e.g. $A=1$ or $A=15$: for odd $r$ and $t=1$, $At+r$ is even so $\chi_4(At+r)=0 \ne \chi_4(r)$). Holds iff **`2 ∣ A` (`A % 2 = 0`)**. | Guarded explicitly with `(hA_even : A % 2 = 0)` in `#043` (satisfied by all $N!\ge 2!, P_n\#, \mathrm{Sq}\#, \mathrm{Cb}\#$). |
| 4 | **pp. 6–8, 11 §3.2, 12 §4, 19:** Overloaded symbol `$m$` for GPF cofactor | **Notation Collision Caught:** Pages 7, 12 (`y^{(m-1)p}`), and 19 define $m_{\mathrm{one}} = n / \mathrm{GPF}(n)$ ($\mathrm{GPF}(m_{\mathrm{one}}) \le p$), whereas Page 11 §3.2 defines $m_{\mathrm{shell}} = n / \mathrm{GPF}(n)^{v_p(n)}$ ($\mathrm{GPF}(m_{\mathrm{shell}}) < p$). Also in Page 11 §3.2 mixed rows, `(P, Q, C)` flags **must** gate `Q` on $j_0 > 0$ (`e = 2b`), never $j > 0$ (`e = 2b+3`), or $3 \cdot 5^5 = 9375$ (`P/C`) misroutes to `P/SQ/C`. | Separated into distinct Lean functions (`gpfCofactorOne` vs. `gpfShellPrecursor`) with `j_0 > 0` flag composition in `#043` & Stage 6 `#068`. |
| 5 | **p. 13 Table 1:** Master List of Parameterized GPF Upper Limits $\mathrm{GPF}_{\max}(\tau, X)$ across $(q_0, q_1, q_2)$ | **100% Verified** across all 13 species & $q_E$-shielded carriers ($0$ violations across $n \le 100{,}000$; lowest-exponent branch dominates whenever $X \ge N_{\min}(\tau)$ since $q_2 > q_1 > q_0$). | Preserved in Stage 6 `#068` (`GPFownershipRules`). |
| 6 | **p. 14 §§1–4:** Exact Zero-Overlap Species Sums vs. 3 Right-Hand Heuristic Ceilings | **Exact Sums 100% Verified; 3 Right-Hand Rough Ceilings FALSE:**<br>• **Flaw A (`C/C`):** $\le \lfloor(\lfloor X^{1/3}/3\rfloor - 1)/2\rfloor$ drops all $m \ge 125$ (`5^3, 7^3, 3^5, ...`) branches; **fails for $X \ge 91{,}125$** ($N_{\mathrm{C/C}}^{\mathrm{odd}}(91125) = 8 > 7$; at $X = 2.7\times 10^7$, $104 > 49$; true asymptote $> \frac{4}{\pi^2}X^{1/3} \approx 0.405 X^{1/3} > \frac{1}{6}X^{1/3}$).<br>• **Flaw B (`SQ/C`):** $< 0.145 X^{1/2}$ **fails at $X = 49{,}999$** (exact $N_{\mathrm{SQ/C}}^{\mathrm{odd}}(49999) = 34 > 32.42$, middle floor sum $= 48 > 32.42$).<br>• **Flaw C (`P/C`):** middle floor sum $< 0.0224 X$ **fails asymptotically** (converges to $\approx 0.027696 X > 0.0224 X$, though exact $N_{\mathrm{P/C}}^{\mathrm{odd}}(X) \sim 0.017381 X$). | All **exact** root, `SQ/SQ`, `PureP(k)`, and pairwise-coprime `(R, S_0^2, K_odd)` formulas + valid discrete floor sums are preserved in Stage 6 `#072`; the 3 flawed tail-truncated rough constants are **excluded**. |

## Mathematical Audit of `ResearchConvoBisections.pdf` (pp. 44–48, 72–77): Preserved Bisection Architecture & 6 Caught Artifacts Fixed

| # | Location in `ResearchConvoBisections.pdf` | Audit Verdict | How Preserved / Guarded in Specsheets |
|---:|---|---|---|
| 1 | **Artifact 1 (pp. 45, 74):** Chain-3 `(k = 0 ∧ j_0 = 0 ∧ 1 ≤ ℓ)` conflating pure `p^3` cubes with shared `e ≥ 5` powers | **Bug + Asymptotic Edge Case Caught & Fixed:**<br>• `23^5 = 6,436,343 < P_8#` (`SQ-A/C-A`, $\ell=1, s=1$) has `(k, j_0, ℓ) = (0, 0, 1)` and $\rho_B = 2$ yet is **not** a cube;<br>• `p^9` (e.g. $2^9 = 512$, $\ell=1, s=1, B=3$, `.SQ_B_C_A`) has $s = 1$ yet **is** a cube $(p^3)^3$;<br>• `q_1^5 q_2^3` (e.g. $11^5 \cdot 13^3 = 353{,}829{,}047$ mod $210$, $\ell=2, s=1$) has species `.C_C` with $s \ge 1$ and is **neither** a QR nor a cube mod $W_s$! | `#039` (`modelB_rank_one_dichotomy_and_cube_split`) & `#071` (`powerFreeMURLaneSet_simultaneous_five_species_extinction`) gate pure exponent-3 cubes strictly on `s = 0` (`isPureCubeTower`: all `.C_A` and all `s = 0` `.C_C` $\implies n = C^3$), while tracking `s ≥ 1` (`ell = 1 ↦ .SQ_A_C_A / .SQ_B_C_A`, `ell ≥ 2 ↦ .C_C` born only at $q_1^5 q_2^3 > 3\times 10^{10}$ at $P_7\#$). |
| 2 | **Artifact 2 (pp. 45–46):** Hardcoded prime lists / stage constants & `W_1 = 2` Segment-0 edge case | **Guard Enforced (`GUARD-01`, `GUARD-39`, `GUARD-42`):** At $W_1 = 2$, `unitResidueFinset 2 = {1}` has no second Segment-0 unit, so $p_2 = 3$ is born at Segment-1 `W_1 + 1 = 3` before Segment-0 `U_{W_k} \setminus \{1\}` takes over for $k \ge 2$. | `#039` (`stagePrimeList s`, `stagePrimorial s`) self-bootstraps symbolically from `s : ℕ` with **zero** hardcoded prime/primorial tables. |
| 3 | **Artifact 3 (pp. 44, 46, 73–74):** `Step252a` broken `W_s < M` cap & small-prime deletion when `W_s > M` | **Bug Caught & Fixed:** Naive `gcd(M - r, W_s) = 1` deletes genuine small primes $p \le p_s$ when $W_s > M$ (e.g. $P_8\# = 9{,}699{,}690 > M$), and `Step252a`'s `W_s < M` cap blocked high-stage bisections. | `#039` (`inStageCoset s n`) rescues `n ≤ stageMaxPrime s ∧ Nat.Prime n`, and Stage 7 `#094` (`unconditional_native_mirror_and_gpf_roughness`) retires `W_s < M` unconditionally via `r ≤ b_hi < M`. |
| 4 | **Artifact 4 (pp. 33, 46, 74):** Conflating `n - LPF(n)`, `(m - 1) * GPF(n)`, and `p^e - p^{e-1}` | **Notation Split Locked:** `offsetFromLPF = n - minFac n ≥ p(p - 1)` ($\ge 342$ at $P_7\#$, $\ge 506$ at $P_8\#$) differs from `offsetFromGPF = (m - 1) * gpf n` on multi-prime composites and from pure-power step `powerStepOffset = p^e - p^{e-1}` ($p^3 - p^2 = p^2(p-1) \ge 6{,}498$ at $P_7\#$, $\ge 11{,}638$ at $P_8\#$). | All three genealogical TDM distances are exported as distinct functions in `#043` (`three_genealogical_tdm_distances_identities`). |
| 5 | **Artifact 5 (pp. 47–48, 74):** Caterpillar body stretch overrunning unactivated self-squares | **Horizon Guard Locked:** Stretching odd slots beyond `(x_lo^2 - x_lo) / 2` lets `x_hi ≥ p^2` for a prime `p` born inside `[x_lo, x_hi]` before its ray enters the heap. | `#039` (`squareHorizonGaitSafe`) proves `n_slots ≤ (x_lo^2 - x_lo) / 2 → x_hi < p^2` for every prime `p ∈ [x_lo, x_hi]`. |
| 6 | **Artifact 6 (pp. 65–66, 75):** Signed `ℤ` subtraction & single-bucket turnover hiding wheel vs. rough dynamics | **Addition-Only 5-Population Ledger Locked:** `Win(N) + Blk_Rough + Blk_Wheel + ExitWin = Win(m) + Rel_Rough + Rel_Wheel + EntrantWin` in pure `ℕ`, with unconditional 1-step owner escape `gcd(2m - p, 2(m+1) - p) = 1`. | Preserved in Stage 8 `#106` (`PeanoFivePopulationLedger`, `peano_five_population_winner_conservation`). |

---

## `#034` — `FlickerWaveform.PrefixCoset_Definition`
- **Live Module:** [PrefixCoset_Definition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrefixCoset_Definition.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [PrefixWaveRecurrence.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/PrefixWaveRecurrence.lean) + `5UP_ExactSpecies_Flicker_RSC_Formulations` §1 (`b_W(r) = [gcd(r, W) = 1]`, $Q_A = \frac{A}{W}\varphi(W)$) + `Step224` / `Step228` (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.ModularTopologies
  public import PrimePulseGenerator.PrimeWavePulseGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Lower-prime Prefix filter indicator `b_W(r) = [gcd(r, W) = 1] ∈ {0, 1}` (`F1` §1). -/
  def bFilterW (W r : ℕ) : ℕ :=
    if r.gcd W == 1 then 1 else 0

  /-- Conditional wave survivor capacity `Q_A(A, W) = (A / W) * φ(W)` when `W ∣ A` (e.g. `A = N!, W = N#`). -/
  def conditionalAnchorCapacity (A W : ℕ) : ℕ :=
    (A / W) * Nat.totient W

  /-- Canonical Prefix Coset at anchor `A ≥ 2`: pairs unit residue slots `U_A = unitResidueFinset A`
      with bilateral reflection pairs `{r ∈ U_A | Coprime (E + A - r % A) A}` for target `E`. -/
  structure PrefixCoset (A : ℕ) where
    hA : 2 ≤ A
    survivors : Finset ℕ := Topologies.ModularTopologies.unitResidueFinset A

  def bilateralPrefixCoset (A E : ℕ) : Finset ℕ :=
    (Topologies.ModularTopologies.unitResidueFinset A).filter
      (fun r => Nat.Coprime (Topologies.ModularTopologies.modularReflect A E r) A)

  /-- **`Step178` Circular 1-Bit Slot Rotation & Track-Promoted Coset (`W_n → p * W_n`):** -/
  def rotWaveSlot (W r : ℕ) : ℕ := if r + 1 < W then r + 1 else 0
  def liftSlotTrack (W r : ℕ) (S_r : Finset ℕ) : Finset ℕ := S_r.image (fun j => j * W + r)
  def promotedCosetFromTracks (C : Finset ℕ) (W : ℕ) (S : ℕ → Finset ℕ) : Finset ℕ :=
    C.biUnion (fun r => liftSlotTrack W r (S r))
  ```
- **Exported Theorems:**
  ```lean
  theorem one_mem_prefixCoset {A : ℕ} (hA : 2 ≤ A) :
      1 ∈ Topologies.ModularTopologies.unitResidueFinset A
  theorem symm_prefixCoset_reflect {A r : ℕ} (hA : 2 ≤ A)
      (hr : r ∈ Topologies.ModularTopologies.unitResidueFinset A) :
      A - r ∈ Topologies.ModularTopologies.unitResidueFinset A
  theorem sum_bFilterW_eq_conditionalAnchorCapacity {A W : ℕ}
      (hW : 1 ≤ W) (hdvd : W ∣ A) :
      (∑ r ∈ Finset.range A, bFilterW W r) = conditionalAnchorCapacity A W
  theorem card_prefixSurvivors_mul_prime {W q : ℕ}
      (hW : 1 ≤ W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
      (Topologies.ModularTopologies.unitResidueFinset (q * W)).card =
        (q - 1) * (Topologies.ModularTopologies.unitResidueFinset W).card
  /-- `Step178`: Circular 1-bit rotation invariance, non-repeating flicker across `< p` segments, and zero consecutive-segment flicker. -/
  theorem circular_bit_rotation_and_non_repeating_flicker
      (C : Finset ℕ) {W p j k r : ℕ}
      (hC : C ⊆ Finset.range W) (h_cop : Nat.Coprime W p)
      (hp2 : 2 ≤ p) (hk_pos : 1 ≤ k) (hk_lt : k < p) (h_hit : p ∣ j * W + r) :
      (C.image (rotWaveSlot W)).card = C.card ∧
      ¬ (p ∣ (j + k) * W + r) ∧
      ¬ (p ∣ (j + 1) * W + r)
  ```

---

## `#035` — `FlickerWaveform.WaveSegmentDefinition`
- **Live Module:** [WaveSegmentDefinition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/WaveSegmentDefinition.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [CoordinateGridTopology](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage01_Topologies_Specsheet.md) + `IdeasConvoContinued.pdf` Wave Segment $[tA, (t+1)A)$, First-Wave Square-Horizon $[p_n^2, p_{n+1}^2)$, and 3-level Factorial/Primorial signed gap displacement $x = jA + cW + a$ (`2026-10-27` §6).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrefixCoset_Definition
  public import Topologies.CoordinateGridTopology

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Wave segment `t ≥ 1` lifted onto survivor lanes `r ∈ unitResidueFinset A`: `{A * t + r | r ∈ U_A}`. -/
  def waveSurvivorSegment (A t : ℕ) : Finset ℕ :=
    (Topologies.ModularTopologies.unitResidueFinset A).image (fun r => A * t + r)

  /-- 3-level Factorial/Primorial coordinate `x = j * A + c * W + a` (`Γ = A / W`, `0 ≤ c < Γ`, `0 ≤ a < W`). -/
  structure ThreeLevelWaveCosetCoord (A W : ℕ) where
    waveJ : ℕ
    cosetC : ℕ
    slotA : ℕ
    deriving DecidableEq, Repr

  def toThreeLevelWaveCoset (A W x : ℕ) : ThreeLevelWaveCosetCoord A W :=
    { waveJ := x / A, cosetC := (x % A) / W, slotA := (x % A) % W }

  /-- Consecutive prime pair anchor `(p_curr, p_next)` defining the unobstructed square-root wave segment `[p_curr^2, p_next^2)`. -/
  structure ConsecutivePrimeSegmentAnchor where
    p_curr : ℕ
    p_next : ℕ
    h_curr_prime : Nat.Prime p_curr
    h_next_prime : Nat.Prime p_next
    h_lt : p_curr < p_next
    h_adjacent : ∀ m : ℕ, p_curr < m → m < p_next → ¬ Nat.Prime m

  def squareHorizonSegment (S : ConsecutivePrimeSegmentAnchor) : Finset ℕ :=
    Finset.Ico (S.p_curr * S.p_curr) (S.p_next * S.p_next)
  ```
- **Exported Theorems:**
  ```lean
  theorem waveSurvivorSegment_card (A t : ℕ) :
      (waveSurvivorSegment A t).card = (Topologies.ModularTopologies.unitResidueFinset A).card
  theorem mem_waveSurvivorSegment_iff {A t n : ℕ} (hA : 2 ≤ A) (ht : 1 ≤ t) :
      n ∈ waveSurvivorSegment A t ↔
        n ∈ Topologies.CoordinateGridTopology.waveGridFinset A t ∧ Nat.Coprime n A
  /-- Exact 3-level signed wave/coset open-gap displacement (`2026-10-27` §6 `wave_coordinate_gap_displacement`):
      `G = (x₂ - x₁ - 1) = (j₂ - j₁) * Γ * W + (c₂ - c₁) * W + (a₂ - a₁) - 1` over `ℤ`. -/
  theorem threeLevel_wave_coset_open_gap_displacement {A W x₁ x₂ : ℕ}
      (hW : 1 ≤ W) (hdvd : W ∣ A) (hlt : x₁ < x₂) :
      let γ : ℤ := (A / W : ℕ)
      let C₁ := toThreeLevelWaveCoset A W x₁
      let C₂ := toThreeLevelWaveCoset A W x₂
      ((x₂ - x₁ - 1 : ℕ) : ℤ) =
        ((C₂.waveJ : ℤ) - C₁.waveJ) * γ * W +
        ((C₂.cosetC : ℤ) - C₁.cosetC) * W +
        ((C₂.slotA : ℤ) - C₁.slotA) - 1
  theorem composite_in_squareHorizonSegment_minFac_le_p_curr
      (S : ConsecutivePrimeSegmentAnchor) {n : ℕ}
      (hn : n ∈ squareHorizonSegment S) (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
      n.minFac ≤ S.p_curr
  ```

---

## `#036` — `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse`
- **Live Module:** [FactorialPrimorial_Anchor_Lighthouse.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/FactorialPrimorial_Anchor_Lighthouse.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [FactorialDipoleCancellation.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/Dipole/FactorialDipoleCancellation.lean) (Tier 2: scrub `omega`) + `5UP_ExactSpecies_Flicker_RSC_Formulations` §10 (`A = 120 = 5!, W = 30 = 5#` spatial power restrictions `F35`–`F36`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrefixCoset_Definition
  public import PrimePulseGenerator.FactorialPrimorialGeneratorSource

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Primorial Lighthouse `L_prim(N) = primorialUpTo N` and Factorial Lighthouse `L_fact(N) = factorialExec N`. -/
  def primorialLighthouse (N : ℕ) : ℕ :=
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo N

  def factorialLighthouse (N : ℕ) : ℕ :=
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec N

  /-- Dipole mirror window `[A - k, A + k]` centered at a Lighthouse anchor `A`. -/
  def lighthouseDipolePair (A k : ℕ) : ℕ × ℕ := (A - k, A + k)

  /-- **Expanded Zero-Phase Next-Prime Lighthouse `A*(N, q) = q * N!` (`P(n+1)` Version 8):**
      Preserves the composite multiplier `Γ_N = N! / N#` (`q * (Γ_N * W) = Γ_N * (q * W)`). -/
  def expandedZeroPhaseLighthouse (N q : ℕ) : ℕ :=
    q * factorialLighthouse N

  /-- **Part III §7 Factorial Prefix Polynomial `P_{m!}^{(W)}(x) = P_W(x) * ∑_{c=0}^{Γ_m - 1} x^{cW}`:**
      Contrasts factorial expansion `W → m!` (replicates without new prime filter) against primorial `W → qW` (replicates + filters by `q`). -/
  noncomputable def factorialPrefixPoly (m : ℕ) : Polynomial ℤ :=
    let W := primorialLighthouse m
    let gamma := factorialLighthouse m / W
    PrimePulseGenerator.PrimeWavePulseGeneratorSource.P_poly W *
      PrimePulseGenerator.PrimeWavePulseGeneratorSource.R_poly W gamma

  /-- **`2026-10-12` §8.3 Coprime Prefix Count `C_W(x)` & Raw vs. First-Owner Wave Strike Counts (`H_q(j)` vs. `D_q(j)`):** -/
  def coprimePrefixCount (W x : ℕ) : ℕ :=
    ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n W)).card

  def waveExternalStrikeCount (A W q j : ℕ) : ℕ :=
    ((Finset.Ico (j * A) ((j + 1) * A)).filter (fun n => Nat.Coprime n W ∧ q ∣ n)).card

  def firstOwnerWaveCount (A W q j : ℕ) : ℕ :=
    ((Finset.Ico (j * A) ((j + 1) * A)).filter
      (fun n => 2 ≤ n ∧ ¬ Nat.Prime n ∧ Nat.Coprime n W ∧ n.minFac = q)).card
  ```
- **Exported Theorems (`F35`–`F36`, Dipole Corridor, Two-Regime Lighthouse Bisection & `P(n+1)` Version 8 Laws):**
  ```lean
  theorem primorialLighthouse_dvd_factorialLighthouse (N : ℕ) :
      primorialLighthouse N ∣ factorialLighthouse N
  /-- **Orthogonal Anchor-vs-Signature Guard (`2026-09-30` Full-Modular Lighthouse §§1–3):**
      `primorialLighthouse N` zeroes every prime fiber `p ≤ N` (prime-modular zero spine), whereas
      `factorialLighthouse N` zeroes **every** Full Modular Signature fiber `2 ≤ m ≤ N` simultaneously (full-modular lighthouse). -/
  theorem primorial_zero_spine_vs_factorial_full_lighthouse {N m p : ℕ} :
      (Nat.Prime p → p ≤ N → primorialLighthouse N % p = 0) ∧
      (2 ≤ m → m ≤ N → factorialLighthouse N % m = 0)
  /-- **`2026-10-12` §§0 & 10.1 Two-Regime Lighthouse Number-Line Bisection (`[0, A) ⊔ ⨆_{j ≥ 1} [jA, (j+1)A)`):**
      Separates the Foundational Prefix Region (`j = 0`: contains all source primes `p ≤ N` as self-zeros `v_p(p) = 1` with `p % p = 0`)
      from the Following Wave-Segment Region (`j ≥ 1`: zero source-prime survivors; every `W_N`-coprime survivor is either prime `> N`
      or a composite owned by an external prime `q > N`). -/
  theorem two_regime_lighthouse_numberLine_bisection {N n : ℕ} (hN : 2 ≤ N) :
      let A := factorialLighthouse N
      let W := primorialLighthouse N
      (n < A ∨ (1 ≤ n / A ∧ n ∈ Finset.Ico ((n / A) * A) (((n / A) + 1) * A))) ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ N → (3 ≤ N → p < A) ∧ p ≤ A ∧ ¬ Nat.Coprime p W) ∧
      (A ≤ n → Nat.Coprime n W → ¬ Nat.Prime n → N < n.minFac)
  /-- **`2026-10-12` §8.3 External Prime Wave-Strike Prefix Difference, Remainder Bound & Period-`q` Sum Conservation:**
      For `W ∣ A` (`γ = A / W`), `Nat.Coprime q W` (`q ≥ 2`), and `j ≥ 1`:
      1. `H_q(j) = C_W(((j + 1) * A - 1) / q) - C_W((j * A - 1) / q)`,
      2. `(γ / q) * φ(W) ≤ H_q(j)` and `H_q(j) ≤ (γ / q + 1) * φ(W)` (`0 ≤ E_q(j) ≤ φ(W)`),
      3. `∑_{s ∈ range q} H_q(j + s) = γ * φ(W)` (`= |P_N|`), and
      4. Disjoint first-owner count satisfies `D_q(j) ≤ H_q(j)`. -/
  theorem waveExternalStrikeCount_prefix_diff_and_period_sum {A W q j : ℕ}
      (hW : 1 ≤ W) (hA : W ≤ A) (hdvd : W ∣ A) (hq2 : 2 ≤ q) (hcop : Nat.Coprime q W) (hj1 : 1 ≤ j) :
      let γ := A / W
      waveExternalStrikeCount A W q j =
        coprimePrefixCount W (((j + 1) * A - 1) / q) - coprimePrefixCount W ((j * A - 1) / q) ∧
      (γ / q) * Nat.totient W ≤ waveExternalStrikeCount A W q j ∧
      waveExternalStrikeCount A W q j ≤ (γ / q + 1) * Nat.totient W ∧
      (∑ s ∈ Finset.range q, waveExternalStrikeCount A W q (j + s)) = γ * Nat.totient W ∧
      firstOwnerWaveCount A W q j ≤ waveExternalStrikeCount A W q j
  theorem lighthouse_dipole_simultaneous_divisibility {A k d : ℕ}
      (hk : k ≤ A) (hdA : d ∣ A) :
      d ∣ (A - k) ↔ d ∣ (A + k)
  theorem lighthouse_dipole_prime_free_corridor {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
      ¬ Nat.Prime (factorialLighthouse N + k) ∧
      (2 * k < factorialLighthouse N → ¬ Nat.Prime (factorialLighthouse N - k))
  /-- **`P_n+1` Part II Version 8 (Two-Regime Factorial-Shift Phase Rotation vs. Phase Lock):**
      For consecutive primes `p < q` (`W = primorialLighthouse p`):
      1. When `p ≤ m < q`, `W ∣ m!` and `¬ (q ∣ m!)` (shift by `m!` fixes old Prefix phases and **rotates** the `q`-phase);
      2. When `q ≤ m`, `q * W ∣ m!` (shift by `m!` **fixes both** old Prefix and new `q`-phases);
      3. At `N = 10, q = 11`, `11 * 10! = 11!` (whereas at `N = 7, q = 11`, `11 * 7! ≠ 11!`). -/
  theorem factorial_shift_rotates_below_and_locks_from_nextPrime {p q m : ℕ}
      (hp : Nat.Prime p) (hq : Nat.Prime q)
      (h_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p q) :
      (p ≤ m → m < q → primorialLighthouse p ∣ factorialLighthouse m ∧ ¬ (q ∣ factorialLighthouse m)) ∧
      (q ≤ m → q * primorialLighthouse p ∣ factorialLighthouse m) ∧
      expandedZeroPhaseLighthouse 10 11 = factorialLighthouse 11 ∧
      expandedZeroPhaseLighthouse 7 11 ≠ factorialLighthouse 11
  /-- **`P(n+1)` Version 8 Wave-to-Prefix Cycle Reconstruction Identity (`PrefixWaveAndSegmentGenerator` Thms 3A–3B):**
      Summing `q` consecutive `N!`-waves after deleting `q`-strikes reconstructs the expanded primorial Prefix:
      `∑_{X=0}^{q-1} x^{X * N!} * ∑_{u < N!, gcd(u, W)=1, q ∤ (X * N! + u)} x^u = P_{qW}(x) * ∑_{c=0}^{Γ - 1} x^{c * q * W}`! -/
  theorem wave_to_prefix_cycle_reconstruction_poly {N q : ℕ}
      (hN : 2 ≤ N)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q) :
      let A := factorialLighthouse N
      let W := primorialLighthouse N
      let gamma := A / W
      (∑ X ∈ Finset.range q,
        (Polynomial.X : Polynomial ℤ) ^ (X * A) *
          ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u)),
            (Polynomial.X : Polynomial ℤ) ^ u) =
      PrimePulseGenerator.PrimeWavePulseGeneratorSource.P_poly (q * W) *
        PrimePulseGenerator.PrimeWavePulseGeneratorSource.R_poly (q * W) gamma
  /-- `F35`–`F36` (`IdeasConvoContinued.pdf` p. 2): On `gcd(b, 30) = 1` (`A = 120 = 5!, W = 30 = 5#`),
      squares collapse to the 2 CRT slots `{1, 49}` mod `120` and fourth powers collapse to slot `1` mod `120`. -/
  theorem mod120_rough30_square_and_fourth_power_slots {b : ℕ} (hcop : Nat.Coprime b 30) :
      ((b ^ 2) % 120 = 1 ∨ (b ^ 2) % 120 = 49) ∧
      (b ^ 4) % 120 = 1
  ```

---

## `#037` — `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse`
- **Live Module:** [SquariorialCuborial_Anchor_Lighthouse.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/SquariorialCuborial_Anchor_Lighthouse.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step141_TwoDimensionalTDMFDMOrthogonalMultiplexer_v1.lean) (`squareorial_dual_band_period_and_qr_carry_lock`) + Cuborial `Cb#` & numeric-stage `A_P, A_{SQ}, A_C` anchors (`README_5UP_RecordGap_BurauPrefixTensor_v4` §3) + **`Step253b` Generalized Stage-`s` Squareorial & Cuborial Unit-Group Compression & Difference-of-Powers Mod-24 Laws** ([ResearchConvoBisections.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ResearchConvoBisections.pdf) pp. 33, 74–75).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  public import Topologies.GeometricTopologies
  public import Topologies.ModularSignatures
  public import Mathlib.FieldTheory.Finite.Basic
  public import Mathlib.Algebra.Polynomial.Roots

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Full Squareorial Lighthouse `Sq#(N) = (primorialUpTo N)^2 = ∏_{p ≤ N} p^2`. -/
  def squareorialLighthouse (N : ℕ) : ℕ :=
    (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N) ^ 2

  /-- Full Cuborial Lighthouse `Cb#(N) = (primorialUpTo N)^3 = ∏_{p ≤ N} p^3`. -/
  def cuborialLighthouse (N : ℕ) : ℕ :=
    (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N) ^ 3

  /-- Horizon-graded Squariorial `A_{SQ}(N) = (∏_{p ≤ N} p) * (∏_{p^2 ≤ N} p^2)` and Cubeorial `A_C(N) = A_{SQ}(N) * (∏_{p^3 ≤ N} p^3)`
      (`BurauPrefixTensor_v4` §3: at `N = 10`, `A_P = 210, A_{SQ} = 210 * 36 = 7560, A_C = 7560 * 8 = 60480`). -/
  def horizonGradedSquariorial (N : ℕ) : ℕ :=
    let P1 := (Finset.Icc 2 N).filter (fun p => Topologies.Domains.PvenDomains.detectionZeroSupport p == ∅)
    let P2 := P1.filter (fun p => p * p ≤ N)
    (∏ p ∈ P1, p) * (∏ p ∈ P2, p ^ 2)

  def horizonGradedCubeorial (N : ℕ) : ℕ :=
    let P3 := ((Finset.Icc 2 N).filter (fun p => Topologies.Domains.PvenDomains.detectionZeroSupport p == ∅)).filter
      (fun p => p ^ 3 ≤ N)
    horizonGradedSquariorial N * (∏ p ∈ P3, p ^ 3)

  /-- Unit quadratic residue tracks `QRUnits(W)` and unit cubic residue tracks `CubeUnits(W)`,
      definitional aliases (`abbrev`) of `Topologies.ModularSignatures.unitQuadraticResidues` / `unitCubicResidues`. -/
  abbrev qrUnitResidues : ℕ → Finset ℕ :=
    Topologies.ModularSignatures.unitQuadraticResidues

  abbrev cubeUnitResidues : ℕ → Finset ℕ :=
    Topologies.ModularSignatures.unitCubicResidues
  ```
- **Exported Theorems:**
  ```lean
  theorem squareorial_dual_band_phase_and_carry_lock {N p X t : ℕ}
      (hp : Nat.Prime p) (hpN : p ≤ N) :
      let Sq := squareorialLighthouse N
      (X + t * Sq) % p = X % p ∧
      ((X + t * Sq) / p) % p = (X / p) % p ∧
      (X + t * Sq) % (p ^ 2) = X % (p ^ 2)
  theorem cuborial_triadic_rsc_depth_lock {N p X t : ℕ}
      (hp : Nat.Prime p) (hpN : p ≤ N) :
      let Cb := cuborialLighthouse N
      (X + t * Cb) % (p ^ 3) = X % (p ^ 3)
  theorem horizonGraded_stage10_checkpoints :
      horizonGradedSquariorial 10 = 7560 ∧ horizonGradedCubeorial 10 = 60480
  /-- **`Step253b` Generalized Stage-`P` Squareorial & Cuborial Unit-Group Compression (`ResearchConvoBisections.pdf` p. 75):**
      For any finite prime Finset `P` containing `2` (`2 ∈ P`, `2 ≤ P.card`, `W_P = ∏ p ∈ P, p`), multiplication-only CRT group homomorphisms prove:
      1. `2 ^ (P.card - 1) * (qrUnitResidues W_P).card = (unitResidueFinset W_P).card` (`1/64` at `P_7#`, `1/128` at `P_8#`!),
      2. `(∏ p ∈ P.erase 2, Nat.gcd 3 (p - 1)) * (cubeUnitResidues W_P).card = (unitResidueFinset W_P).card` (`1/9` at `P_6#, P_7#`, `1/27` at `P_8#`!). -/
  theorem squareorial_and_cuborial_unit_group_compression (P : Finset ℕ)
      (hP_primes : ∀ p ∈ P, Nat.Prime p) (h2_mem : 2 ∈ P) (h_card : 2 ≤ P.card) :
      let W_P := ∏ p ∈ P, p
      let phi_W := (Topologies.ModularTopologies.unitResidueFinset W_P).card
      2 ^ (P.card - 1) * (qrUnitResidues W_P).card = phi_W ∧
      (∏ p ∈ P.erase 2, Nat.gcd 3 (p - 1)) * (cubeUnitResidues W_P).card = phi_W
  /-- **`Step253b` Difference-of-Squares Mod-24 & Difference-of-Cubes Pseudoprime Step Laws (`ResearchConvoBisections.pdf` pp. 33, 74):** -/
  theorem pseudoprime_diff_squares_mod24_and_cubes (T δ : ℕ) :
      (T + δ) ^ 2 - T ^ 2 = δ * (2 * T + δ) ∧
      (Nat.Coprime T 6 → Nat.Coprime (T + δ) 6 → 24 ∣ ((T + δ) ^ 2 - T ^ 2)) ∧
      (T + δ) ^ 3 - T ^ 3 = δ * (3 * T ^ 2 + 3 * T * δ + δ ^ 2)
  ```

---

## `#038` — `FlickerWaveform.VariableAnchor`
- **Live Module:** [VariableAnchor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/VariableAnchor.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room formalization of Anchor Refinement & Variable Anchor Transport (`A₁ ∣ A₂` with magnification factor `κ = A₂ / A₁`) from `IdeasConvoContinued.pdf`.
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.VariableAnchor

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Anchor refinement morphism `A₁ ∣ A₂` (`A₂ = κ * A₁`, `κ ≥ 1`) transporting `(t₂, r₂)` to `(κ * t₂ + r₂ / A₁, r₂ % A₁)`. -/
  structure AnchorRefinement (A₁ A₂ : ℕ) where
    kappa : ℕ
    hA₁ : 1 ≤ A₁
    h_kappa : 1 ≤ kappa
    h_mul : kappa * A₁ = A₂

  /-- **`P(n+1)` Version 14 (`S1ML-EQ-164` / `CR-RAT-10` Six-Wave & Generalized Joint-Modulus Return):**
      `T(A; q) = lcm(4 / gcd(4, A), 9 / gcd(9, A), q)` synchronizing `(mod 4, mod 9, mod q)` across Wave Segments! -/
  def jointModulusWaveReturn (A q : ℕ) : ℕ :=
    Nat.lcm (Nat.lcm (4 / Nat.gcd 4 A) (9 / Nat.gcd 9 A)) q
  ```
- **Exported Theorems:**
  ```lean
  theorem variableAnchor_grid_transport {A₁ A₂ : ℕ} (R : AnchorRefinement A₁ A₂) (n : ℕ) :
      n / A₁ = R.kappa * (n / A₂) + (n % A₂) / A₁ ∧
      n % A₁ = (n % A₂) % A₁
  theorem primorial_to_squareorial_refinement (N : ℕ) :
      ∃ R : AnchorRefinement
        (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N)
        (SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse N),
        R.kappa = FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N
  theorem squareorial_to_cuborial_refinement (N : ℕ) :
      ∃ R : AnchorRefinement
        (SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse N)
        (SquariorialCuborial_Anchor_Lighthouse.cuborialLighthouse N),
        R.kappa = FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N
  /-- **`P(n+1)` Version 14 (`S1ML-EQ-164`) Joint-Modulus Return Invariance & Primorial (`6q`) vs. Factorial (`21`, `11`) Specializations:**
      1. Advancing wave index `X ↦ X + T(A; q)` preserves `((X*A + u) % 4, (X*A + u) % 9, (X*A + u) % q)` identically;
      2. For any squarefree primorial `W` containing `2` and `3` (`W % 4 = 2`, `W % 9 = 3` or `6`) and prime `q > 3`, `T(W; q) = 6 * q`;
      3. At `A = 5! = 120, q = 7`, `T(120; 7) = 21` (`= 3q`), and at `A = 7! = 5040, q = 11`, `T(5040; 11) = 11` (`= q`). -/
  theorem jointModulusWaveReturn_invariance_and_specializations {A W q X u : ℕ}
      (hq3 : 3 < q) (hq : Nat.Prime q) (hW_mod4 : W % 4 = 2) (hW_3 : 3 ∣ W ∧ ¬ (9 ∣ W)) :
      let T := jointModulusWaveReturn A q
      (((X + T) * A + u) % 4 = (X * A + u) % 4 ∧
       ((X + T) * A + u) % 9 = (X * A + u) % 9 ∧
       ((X + T) * A + u) % q = (X * A + u) % q) ∧
      jointModulusWaveReturn W q = 6 * q ∧
      -- Closed by explicit `Nat.gcd` / `Nat.lcm` arithmetic (`gcd(4,120)=4, gcd(9,120)=3 ↦ lcm(3,7)=21`; `gcd(9,5040)=9 ↦ 11`):
      jointModulusWaveReturn 120 7 = 21 ∧
      jointModulusWaveReturn 5040 11 = 11
  /-- `Step228`: Anchor refinement `A ↦ p * A` partitions any filtered phase window across `j ∈ range p` without losing a single witness. -/
  theorem anchor_refinement_phase_window_partition {A p a : ℕ}
      (S : Finset ℕ) (hA : 0 < A) (hp : 0 < p) (ha : a < A) :
      (S.filter (fun n => n % A = a)).card =
        ∑ j ∈ Finset.range p, (S.filter (fun n => n % (p * A) = j * A + a)).card
  ```

---

## `#039` — `FlickerWaveform.NumberLine_ObstructionDensity_Bisection`
- **Live Module:** [NumberLine_ObstructionDensity_Bisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/NumberLine_ObstructionDensity_Bisection.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **Primary Stage-Selector Bisection Hub** — [ResearchConvoBisections.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ResearchConvoBisections.pdf) (pp. 31–34, 43–48, 72–77: `Step253a` / `Step253b` Pure Stage-Selector Primorial Tower $s \mapsto W_s = P_s\#$ with `0` hardcoded constants, Rescued Coset `inStageCoset s n`, 1D vs. 2D Bilateral Odd-MUR Coverage crossing `> 90%` at $s \ge 6$ (`P_6#, P_7# = 510,510, P_8# = 9,699,690`), 4-Chain Pseudoprime Timing with `modelB_rank_one_iff_prime_xor_pseudoSquare` & Artifact-1 `pseudoCube_pure_vs_shared_split`, and Square-Horizon Caterpillar Gait Guard) + Clean-Room Cascading Combinatorial Exponent Staircase (`2026-10-12` §9) + **Post-Cube-Root Species Collapse** (`IdeasConvoContinued.pdf` pp. 4–5) + **`P(n+1)` Version 16 Prime-Successor Cubic-Cutoff Criterion** (`OEIS F0238`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.WaveSegmentDefinition
  public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection

  @[expose] public section
  ```
- **Exported Definitions & Types (Symbolic Stage-Selector Bisection, Rescued Coset, 4-Chain Predicates & Gait Guard):**
  ```lean
  /-- **Pure Symbolic Stage-Selector Primorial Tower (`GUARD-01`, `GUARD-39`, `GUARD-42`, `ResearchConvoBisections.pdf` p. 73):**
      Iterates the `P_{n+1}` generator `s` steps from `2` with **zero hardcoded prime or primorial literals**:
      - `s = 0 ↦ ([], 1)`
      - `s = 1 ↦ ([2], 2)` (Segment-1 bootstrap `W_1 + 1 = 3` at `s = 1 → 2` since `U_2 = {1}`),
      - `s ≥ 2`: selects the minimum non-`1` unit residue `(unitResidueFinset W_k \ {1}).min'` in Segment `0`,
        producing `s = 4 ↦ P_4# = 210`, `s = 6 ↦ P_6# = 30,030`, `s = 7 ↦ P_7# = 510,510`, `s = 8 ↦ P_8# = 9,699,690`. -/
  def stagePrimeList : ℕ → List ℕ
    | 0 => []
    | 1 => [2]
    | k + 2 =>
      let prev := stagePrimeList (k + 1)
      let W := prev.prod
      let U_nonunit := (Topologies.ModularTopologies.unitResidueFinset W).erase 1
      let p_next := if h : U_nonunit.Nonempty then U_nonunit.min' h else W + 1
      prev ++ [p_next]

  def stagePrimorial (s : ℕ) : ℕ := (stagePrimeList s).prod
  def stageMaxPrime  (s : ℕ) : ℕ := (stagePrimeList s).getLastD 1
  def stageNextPrime (s : ℕ) : ℕ := stageMaxPrime (s + 1)

  /-- **Progressive Rescued Stage-`s` Coset Predicate (`Step253a.inStageCoset`, `ResearchConvoBisections.pdf` pp. 46, 73):**
      Preserves genuine small source primes `n ≤ stageMaxPrime s` even when `stagePrimorial s > M`,
      while screening all composite multiples of `stagePrimorial s` above `stageMaxPrime s`! -/
  def inStageCoset (s n : ℕ) : Prop :=
    (n ≤ stageMaxPrime s ∧ Nat.Prime n) ∨
    (stageMaxPrime s < n ∧ Nat.Coprime n (stagePrimorial s))

  /-- Bisects any finite number-line window `I : Finset ℕ` by a Lighthouse modulus `W_s`: -/
  def wheelEliminatedSlice (W_s : ℕ) (I : Finset ℕ) : Finset ℕ :=
    I.filter (fun n => ¬ Nat.Coprime n W_s)

  def roughCosetSlice (W_s : ℕ) (I : Finset ℕ) : Finset ℕ :=
    I.filter (fun n => Nat.Coprime n W_s)

  /-- **1D Single-Rail vs. 2D Worst-Case Bilateral Odd-MUR Wheel Survival Fractions (`ResearchConvoBisections.pdf` pp. 31–32):** -/
  def singleRailWheelSurvivalQ (s : ℕ) : ℚ :=
    ∏ p ∈ (stagePrimeList s).toFinset, (((p - 1 : ℕ) : ℚ) / (p : ℚ))

  def bilateralOddMURSurvivalQ (s : ℕ) : ℚ :=
    ∏ p ∈ ((stagePrimeList s).toFinset).erase 2, (((p - 2 : ℕ) : ℚ) / (p : ℚ))

  /-- **4-Chain Pseudoprime Predicates Separating Pure Cubes from Shared Powers (`Step253b` / Artifact 1 Fix):** -/
  def isPseudoSquare (n : ℕ) : Prop :=
    2 ≤ n ∧ (let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
             I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0)

  def isPureCubeTower (n : ℕ) : Prop :=
    2 ≤ n ∧ (let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
             I.k = 0 ∧ I.j0 = 0 ∧ 1 ≤ I.ell ∧ I.s = 0)

  def isSharedCubePower (n : ℕ) : Prop :=
    2 ≤ n ∧ (let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
             I.k = 0 ∧ I.j0 = 0 ∧ 1 ≤ I.ell ∧ 1 ≤ I.s)

  /-- **Square-Horizon Caterpillar Gait Slot Budget (`ResearchConvoBisections.pdf` pp. 47–48, 74):**
      Maximum odd slots `(x_lo * x_lo - x_lo) / 2` from odd `x_lo ≥ 3` keeping `x_hi < x_lo ^ 2`. -/
  def maxSafeOddSlots (x_lo : ℕ) : ℕ :=
    (x_lo * x_lo - x_lo) / 2
  ```
- **Exported Theorems:**
  ```lean
  theorem bisection_disjoint_partition (W_s : ℕ) (I : Finset ℕ) :
      Disjoint (wheelEliminatedSlice W_s I) (roughCosetSlice W_s I) ∧
      wheelEliminatedSlice W_s I ∪ roughCosetSlice W_s I = I ∧
      (wheelEliminatedSlice W_s I).card + (roughCosetSlice W_s I).card = I.card
  /-- **Soundness of Pure Symbolic Stage-Selector Tower & Rescued Coset (`Step253a`, `0` hardcoded tables):**
      Every entry of `stagePrimeList s` is prime and strictly increasing, `stageNextPrime s` is the exact next prime above `stageMaxPrime s`,
      every prime `p : ℕ` satisfies `inStageCoset s p`, and every non-prime `n ≥ 2` satisfying `inStageCoset s n` has `stageNextPrime s ≤ n.minFac`. -/
  theorem stagePrimeList_sound_and_inStageCoset_laws {s n : ℕ} (hs1 : 1 ≤ s) :
      (∀ p ∈ stagePrimeList s, Nat.Prime p) ∧
      Nat.Prime (stageNextPrime s) ∧
      (Nat.Prime n → inStageCoset s n) ∧
      (2 ≤ n → ¬ Nat.Prime n → inStageCoset s n →
        Nat.Coprime n (stagePrimorial s) ∧ stageNextPrime s ≤ n.minFac)
  /-- **1D vs. 2D Bilateral Odd-MUR Coverage Monotonicity & `> 90%` (`< 1/10` Survival) Flattening Threshold (`s ≥ 6`):**
      Proves strict monotone decrease of both survival ratios with `s`, and proves that for every stage `s ≥ 6`
      (`P_6#, P_7#, P_8#, ...`), `bilateralOddMURSurvivalQ s < (1 : ℚ) / 10` (`> 90%` of odd MUR slots and `> 95%` of all integers eliminated by the wheel)! -/
  theorem stage_coverage_strict_antitone_and_ninety_pct_threshold {s : ℕ} :
      (2 ≤ s → bilateralOddMURSurvivalQ (s + 1) < bilateralOddMURSurvivalQ s) ∧
      (6 ≤ s → bilateralOddMURSurvivalQ s < (1 : ℚ) / 10) ∧
      (1 ≤ s → singleRailWheelSurvivalQ (s + 1) < singleRailWheelSurvivalQ s)
  /-- **Stage-`s` Composite Species First-Birth Pushouts (`ResearchConvoBisections.pdf` p. 32):**
      For `1 ≤ s`, `q₁ = stageNextPrime s`, `q₂ = stageNextPrime (s + 1)`, `q₃ = stageNextPrime (s + 2)`, and any `W_s`-rough composite `n ≥ 2`:
      - Global / `.SQ_A`: `q₁ ^ 2 ≤ n`,
      - `.P_B` (`Pure P-2`): `exactSpeciesOf n = .P_B → q₁ * q₂ ≤ n`,
      - `.C_A`: `exactSpeciesOf n = .C_A → q₁ ^ 3 ≤ n`,
      - `.P_SQ`: `exactSpeciesOf n = .P_SQ → q₁ ^ 2 * q₂ ≤ n`,
      - `Pure P-3`: `(indexedRSC5Of n).k = 3 ∧ (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0 → q₁ * q₂ * q₃ ≤ n`. -/
  theorem stage_rough_species_birth_pushouts {s n : ℕ}
      (hs1 : 1 ≤ s) (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n)
      (h_cop : Nat.Coprime n (stagePrimorial s)) :
      let q₁ := stageNextPrime s
      let q₂ := stageNextPrime (s + 1)
      let q₃ := stageNextPrime (s + 2)
      let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
      q₁ ^ 2 ≤ n ∧
      (sp = .P_B → q₁ * q₂ ≤ n) ∧
      (sp = .C_A → q₁ ^ 3 ≤ n) ∧
      (sp = .P_SQ → q₁ ^ 2 * q₂ ≤ n) ∧
      (I.k = 3 ∧ I.j0 = 0 ∧ I.ell = 0 → q₁ * q₂ * q₃ ≤ n)
  /-- **Clean-Room Cascading Combinatorial Exponent Staircase (`c * q^e ≤ N - 1 ↔ q^e ≤ (N - 1) / c`, `2026-10-12` §9):** -/
  theorem cascading_exponent_staircase_antitone {N c₁ c₂ q₁ q₂ e : ℕ}
      (hc₁ : 1 ≤ c₁) (hc_le : c₁ ≤ c₂) (hq_le : q₁ ≤ q₂) :
      (c₁ * q₁ ^ e ≤ N - 1 ↔ q₁ ^ e ≤ (N - 1) / c₁) ∧
      (N - 1) / c₂ ≤ (N - 1) / c₁ ∧
      (c₂ * q₂ ^ e ≤ N - 1 → c₁ * q₁ ^ e ≤ N - 1) ∧
      (Topologies.Domains.NaturalNumbers.isqrtExec (N - 1) < q₁ → c₁ * q₁ ^ e ≤ N - 1 → e ≤ 1)
  /-- **`Step253b` Exact Model B Rank-1 Dichotomy & Artifact-1 Pure-Cube (`s = 0`) vs. Shared-Power (`s ≥ 1`) Split:**
      1. For `n ≥ 2`, `pseudoRankModelB (indexedRSC5Of n) = 1 ↔ (Nat.Prime n ∧ ¬ isPseudoSquare n) ∨ (¬ Nat.Prime n ∧ isPseudoSquare n)`,
         where `isPseudoSquare n ↔ exactSpeciesOf n ∈ ({.SQ_A, .SQ_B, .SQ_SQ} : Finset _) ↔ ∃ T ≥ 2, n = T ^ 2`,
      2. On `(k = 0 ∧ j0 = 0 ∧ 1 ≤ ell)`, `isPureCubeTower n` (`s = 0`: `.C_A` or `s = 0` `.C_C`, every prime exponent `= 3`, hence `∃ C ≥ 2, n = C ^ 3`)
         is strictly disjoint from `isSharedCubePower n` (`s ≥ 1`: `ell = 1` gives `.SQ_A_C_A` / `.SQ_B_C_A` born at `q_1^5`, while `ell ≥ 2` gives `s ≥ 1` `.C_C` born at `q_1^5 * q_2^3`)! -/
  theorem modelB_rank_one_dichotomy_and_cube_split {n : ℕ} (h2 : 2 ≤ n) :
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
      let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
      (ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 ↔
        (Nat.Prime n ∧ ¬ isPseudoSquare n) ∨ (¬ Nat.Prime n ∧ isPseudoSquare n)) ∧
      (isPseudoSquare n ↔ (sp = .SQ_A ∨ sp = .SQ_B ∨ sp = .SQ_SQ)) ∧
      (isPureCubeTower n → (sp = .C_A ∨ sp = .C_C) ∧ ∃ C : ℕ, 2 ≤ C ∧ n = C ^ 3) ∧
      (isSharedCubePower n →
        (I.ell = 1 → sp = .SQ_A_C_A ∨ sp = .SQ_B_C_A) ∧
        (2 ≤ I.ell → sp = .C_C))
  /-- **Square-Horizon Caterpillar Gait Guard (`ResearchConvoBisections.pdf` pp. 47–48, 74):**
      From any odd `x_lo ≥ 3`, stretching `1 ≤ n_slots ≤ maxSafeOddSlots x_lo` odd slots keeps `x_hi < x_lo ^ 2`,
      so **every** prime `p` born inside `[x_lo, x_hi]` satisfies `x_hi < p * p` (zero unactivated self-squares)! -/
  theorem squareHorizonGaitSafe {x_lo n_slots p : ℕ}
      (hx_odd : x_lo % 2 = 1) (hx3 : 3 ≤ x_lo)
      (hs1 : 1 ≤ n_slots) (hs_safe : n_slots ≤ maxSafeOddSlots x_lo) :
      let x_hi := x_lo + 2 * (n_slots - 1)
      x_hi < x_lo * x_lo ∧
      (x_lo ≤ p → p ≤ x_hi → Nat.Prime p → x_hi < p * p)
  theorem roughCoset_composite_minFac_gt_stage
      {N_s n : ℕ}
      (hn_rough : n ∈ roughCosetSlice (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s) (Finset.Icc 2 n))
      (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
      N_s < n.minFac ∧ (N_s + 1) ^ 2 ≤ n
  /-- **Post-Cube-Root 10-Species Collapse (`IdeasConvoContinued.pdf` p. 5):**
      Every `W_s`-rough composite `n < q_next^3` is strictly either `.SQ_A` (`p^2`) or `PureP(2)` (`.P_B` with `k = 2`),
      eliminating all 10 composite families with `Ω(n) ≥ 3` identically! -/
  theorem roughCoset_sub_cubic_pure_semiprime_or_sqa
      {N_s q_next n : ℕ}
      (hq_min : ∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p)
      (hn_cop : Nat.Coprime n (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s))
      (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) (h_sub_cb : n < q_next ^ 3) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .SQ_A ∨
      (ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_B ∧
       (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).k = 2)
  /-- **`P(n+1)` Version 16 (`OEIS F0238` — Prime-Successor Cubic-Cutoff Criterion `↔` Equivalence):**
      For any processed cutoff `z ≥ 2`, `q = P_{next}(z)`, and even `E ≥ 6`, EVERY `z`-screened odd integer
      `n ∈ [3, E - 3]` satisfies `Ω(n) ≤ 2` IF AND ONLY IF `E - 3 < q ^ 3` (using `q ^ 3 ∈ [3, E - 3]` for the converse)! -/
  theorem prime_successor_cubic_cutoff_iff {z q E : ℕ}
      (hz2 : 2 ≤ z) (hE6 : 6 ≤ E) (hEven : E % 2 = 0)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff z q) :
      (∀ n ∈ roughCosetSlice (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse z) (Finset.Icc 3 (E - 3)),
        Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n ≤ 2) ↔
      E - 3 < q ^ 3
  ```

---

## `#040` — `FlickerWaveform.PrimeFlicker_Definitions`
- **Live Module:** [PrimeFlicker_Definitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrimeFlicker_Definitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step225_NativeFlickerClockAndPrimeEXPlacement_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step225_NativeFlickerClockAndPrimeEXPlacement_v1.lean) (`0` `omega`!) + `5UP_ExactSpecies_Flicker_RSC_Formulations` §§2–4 (`F1`–`F6`) + `IdeasConvoContinued.pdf` p. 9 §1 (**Guarded Depth Pulse $D_{p,e}(t, r)$, Valuation Selector $V_{p,e}(t, r)$, Quotient-Digit Tower `F2`, and `+T_{p,e}`-Shifted `ℕ`-Safe Window Count $C_{p,e}(t_0, J, r)$**).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
  public import ExactSpecies.PvenDefinitions
  public import Mathlib.Data.Int.Interval
  public import Mathlib.Data.Int.ModEq

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions

  @[expose] public section
  ```
- **Exported Definitions & Types (`F1`–`F6` & `IdeasConvoContinued.pdf` p. 9 §1):**
  ```lean
  /-- Quotient-carry tower `Q_i(X, p) = ⌊X / p^i⌋` and digit `d_i(X, p) = Q_i mod p` (`F2`). -/
  def quotientTowerQ (X p i : ℕ) : ℕ := X / (p ^ i)
  def quotientTowerDigit (X p i : ℕ) : ℕ := (quotientTowerQ X p i) % p

  /-- Reduced clock period `T_m = m / gcd(A, m)` after removing anchor `A`'s gcd share `g_m = gcd(A, m)`. -/
  def clockPeriod (A m : ℕ) : ℕ := m / A.gcd m

  /-- Canonical nonnegative phase `β_m(A, u) ∈ [0, T_m)` over `ℤ` (`Step225.clockPhase`), cast safely to `ℕ` (`F3`). -/
  def clockPhaseInt (A m : ℕ) (u : ℤ) : ℤ :=
    let g := A.gcd m
    let T := clockPeriod A m
    (-(u / (g : ℤ)) * Nat.gcdA (A / g) T) % (T : ℤ)

  def clockPhaseNat (A m : ℕ) (u : ℤ) : ℕ :=
    (clockPhaseInt A m u).toNat

  /-- **Guarded WaveSet Depth Pulse `D_{p,e}(A, t, r)` (`IdeasConvoContinued.pdf` p. 9 §1 & `F1`, `F3`):**
      `D_{p,0} = 1`, and for `e ≥ 1`, `[g_{p,e} ∣ r] * [t ≡ β_{p,e}(r) (mod T_{p,e})] = [p^e ∣ A * t + r]`. -/
  def wavesetDepthPulse (A p e t r : ℕ) : ℤ :=
    if e == 0 then 1
    else
      let pe := p ^ e
      let g := A.gcd pe
      let T := clockPeriod A pe
      if r % g == 0 ∧ t % T == clockPhaseNat A pe (r : ℤ) then 1 else 0

  /-- **Disjoint Exact-Valuation Selector `V_{p,e}(A, t, r) = D_{p,e} - D_{p,e+1} = [v_p(At + r) = e]` (`F1`):** -/
  def wavesetExactSelector (A p e t r : ℕ) : ℤ :=
    wavesetDepthPulse A p e t r - wavesetDepthPulse A p (e + 1) t r

  /-- **`+T_{p,e}`-Shifted `ℕ`-Safe Window Hit Count `C_{A,m}(t_0, J, u)` (`IdeasConvoContinued.pdf` p. 9 §1):**
      Counts `t ∈ [t_0, t_0 + J)` with `m ∣ A * t + u` using pure `ℕ` floor division with `+ T` shift so `t_0 ≤ β` never underflows `ℕ` subtraction:
      `if (A.gcd m : ℤ) ∣ u then (t_0 + J + T - 1 - β) / T - (t_0 + T - 1 - β) / T else 0`. -/
  def shiftedClockCountNat (A m t_0 J : ℕ) (u : ℤ) : ℕ :=
    let g := A.gcd m
    let T := clockPeriod A m
    let tau := clockPhaseNat A m u
    if (g : ℤ) ∣ u then
      (t_0 + J + T - 1 - tau) / T - (t_0 + T - 1 - tau) / T
    else 0

  /-- Signed `ℤ`-floor window hit count `F5` (`⌊(t_0 + J - 1 - β)/T⌋ - ⌊(t_0 - 1 - β)/T⌋`), proved equal to `shiftedClockCountNat`. -/
  def intFloorClockCount (A m t_0 J : ℕ) (u : ℤ) : ℤ :=
    let g := A.gcd m
    let T : ℤ := clockPeriod A m
    let beta := clockPhaseInt A m u
    if (g : ℤ) ∣ u then
      ((t_0 : ℤ) + (J : ℤ) - 1 - beta) / T - ((t_0 : ℤ) - 1 - beta) / T
    else 0

  /-- Exact-depth PrimeEX flicker count `F_{p,e}(A, t_0, J, u) = C_{A, p^e} - C_{A, p^{e+1}}` in `ℕ` (`F6`). -/
  def exactDepthFlickerCount (A p e t_0 J : ℕ) (u : ℤ) : ℕ :=
    shiftedClockCountNat A (p ^ e) t_0 J u - shiftedClockCountNat A (p ^ (e + 1)) t_0 J u
  ```
- **Exported Theorems (`F1`–`F6`):**
  ```lean
  theorem f2_quotient_digit_tower_valuation {X p e : ℕ} (hX : 1 ≤ X) (hp : 2 ≤ p) :
      (p ^ e ∣ X ↔ ∀ i < e, quotientTowerDigit X p i = 0) ∧
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = e ↔
        (∀ i < e, quotientTowerDigit X p i = 0) ∧ quotientTowerDigit X p e ≠ 0) ∧
      X = p ^ e * quotientTowerQ X p e + ∑ i ∈ Finset.range e, p ^ i * quotientTowerDigit X p i
  theorem clockPeriod_pos {A m : ℕ} (hm : 0 < m) : 0 < clockPeriod A m
  theorem clockPhaseInt_bounds {A m : ℕ} (u : ℤ) (hm : 0 < m) :
      0 ≤ clockPhaseInt A m u ∧ clockPhaseInt A m u < (clockPeriod A m : ℤ)
  theorem clockPhaseNat_lt_period {A m : ℕ} (u : ℤ) (hm : 0 < m) :
      clockPhaseNat A m u < clockPeriod A m
  theorem dvd_wave_iff_clock {A m : ℕ} (j u : ℤ) (hm : 0 < m) :
      (m : ℤ) ∣ (A : ℤ) * j + u ↔
        (A.gcd m : ℤ) ∣ u ∧ j ≡ clockPhaseInt A m u [ZMOD (clockPeriod A m : ℤ)]
  theorem wavesetDepthPulse_eq_dvd_indicator {A p e t r : ℕ} (hp : 0 < p) :
      wavesetDepthPulse A p e t r = if p ^ e ∣ A * t + r then 1 else 0
  /-- `F1` & `F4`: `wavesetDepthPulse` matches `[p^e ∣ At + r]`, `wavesetExactSelector` is pairwise orthogonal across `e ≠ f`,
      and for external primes `p ∤ A`, higher phases project onto lower phases `β_{p,e+1}(r) % p^e = β_{p,e}(r)`. -/
  theorem wavesetExactSelector_orthogonality_and_projection {A p e f t r : ℕ}
      (hA : 1 ≤ A) (hp : Nat.Prime p) (hpos : 1 ≤ A * t + r) :
      (wavesetExactSelector A p e t r =
        if Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p = e then 1 else 0) ∧
      (e ≠ f → wavesetExactSelector A p e t r * wavesetExactSelector A p f t r = 0) ∧
      (¬ (p ∣ A) → clockPhaseNat A (p ^ (e + 1)) (r : ℤ) % (p ^ e) = clockPhaseNat A (p ^ e) (r : ℤ))
  theorem shiftedClockCountNat_eq_intFloor_and_card {A m t_0 J : ℕ} (u : ℤ) (hm : 0 < m) :
      (shiftedClockCountNat A m t_0 J u : ℤ) = intFloorClockCount A m t_0 J u ∧
      shiftedClockCountNat A m t_0 J u =
        ((Finset.Ico t_0 (t_0 + J)).filter (fun t => (m : ℤ) ∣ (A : ℤ) * (t : ℤ) + u)).card
  theorem exactDepthFlickerCount_eq_card_exactDepth {A p e t_0 J r : ℕ}
      (hA : 1 ≤ A) (hp : 2 ≤ p) (hr : 1 ≤ A * t_0 + r) :
      exactDepthFlickerCount A p e t_0 J (r : ℤ) =
        ((Finset.Ico t_0 (t_0 + J)).filter
          (fun t => Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p = e)).card
  ```

---

## `#041` — `FlickerWaveform.PrimeWavePulseFlickerBridge`
- **Live Module:** [PrimeWavePulseFlickerBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrimeWavePulseFlickerBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Welds Stage 2 `bPulse` / `UnifiedPrimeCarrier` and `Step230.tdmEndpointPulse` ($\Pi(n) = \prod_{q \le \lfloor\sqrt{n}\rfloor}(1 - [q^2 \le n] B_q(n))$) directly to Stage 4B `shiftedClockCountNat` (`J = 1`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrimeFlicker_Definitions
  public import PrimePulseGenerator.FTDMPrimeSourceGenerator

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.PrimeWavePulseFlickerBridge

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Total proper P-ven clock hit sum across active primes `p ≤ isqrtExec X_hi` on slot `(A, t_0, J, r)`. -/
  def windowPrimeWaveHitMass (A t_0 J r X_hi : ℕ) : ℕ :=
    ∑ p ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X_hi)).filter Nat.Prime,
      PrimeFlicker_Definitions.shiftedClockCountNat A p t_0 J (r : ℤ)

  /-- Finite square-onset Flicker prime indicator `Π(n) = ∏_{p ≤ cut prime} (1 - [p^2 ≤ n] * D_{p,1}(A, t, r))`
      (`5UP_Generalized_Goldbach_Pair_Selector` §3 eq. 78 & `Step230.tdmEndpointPulse`). -/
  def squareOnsetPrimePulse (A cut t r : ℕ) : ℤ :=
    ∏ p ∈ (Finset.Icc 2 cut).filter Nat.Prime,
      (1 - (if p * p ≤ A * t + r then PrimeFlicker_Definitions.wavesetDepthPulse A p 1 t r else 0))

  /-- **`P(n+1)` Version 11 (`S1ML-EQ-158`): Positive-Wave Strike Phase `ρ_q^+(u) ∈ {1, ..., q}` & Bivariate Survivor GF `W_{A, W, q, J}(x, y)`:**
      Represents residue `0` by `q` so `j ≥ 1` is struck iff `j ≡ ρ_q^+(u) (mod q)`, and encodes positive Waves `1 ≤ j ≤ J`
      as `Polynomial (Polynomial ℤ)` (`outer X = y` wave index, `inner X = x` Prefix-safe slot `u < A`). -/
  def positiveStrikePhaseOneToQ (A q u : ℕ) : ℕ :=
    let rho := PrimeFlicker_Definitions.clockPhaseNat A q (u : ℤ)
    if rho == 0 then q else rho

  noncomputable def positiveWaveSurvivorPoly (A W q j : ℕ) : Polynomial ℤ :=
    ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ j * A + u)),
      (Polynomial.X : Polynomial ℤ) ^ u

  noncomputable def positiveWaveSurvivorBivariateTrunc (A W q J : ℕ) :
      Polynomial (Polynomial ℤ) :=
    ∑ j ∈ Finset.Icc 1 J,
      Polynomial.monomial j (positiveWaveSurvivorPoly A W q j)
  ```
- **Exported Theorems:**
  ```lean
  theorem single_step_shiftedClockCount_eq_bPulse {A m t r : ℕ}
      (hm : 1 ≤ m) (hpos : 1 ≤ A * t + r) :
      PrimeFlicker_Definitions.shiftedClockCountNat A m t 1 (r : ℤ) =
        PrimePulseGenerator.PrimePulseGeneratorSource.bPulse m (A * t) r
  theorem squareOnsetPrimePulse_eq_prime_indicator {A cut t r : ℕ}
      (hA : 1 ≤ A) (hn2 : 2 ≤ A * t + r)
      (hcut : Topologies.Domains.NaturalNumbers.isqrtExec (A * t + r) ≤ cut) :
      squareOnsetPrimePulse A cut t r =
        if (A * t + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier then 1 else 0
  /-- **`P(n+1)` Version 11 (`S1ML-EQ-158`) Positive-Wave Bivariate Survivor Coefficient & Period-`q` Recurrence:**
      For `Nat.Coprime A q` and `1 ≤ j ≤ J`, `[y^j] W_{A, W, q, J}(x, y)` selects the exact `q`-filtered Prefix-safe slots
      of positive Wave `j`, with `positiveWaveSurvivorPoly A W q (j + q) = positiveWaveSurvivorPoly A W q j`! -/
  theorem positiveWaveSurvivorBivariate_coeff_and_period {A W q j J : ℕ}
      (hq : 0 < q) (hcop : Nat.Coprime A q) (hj1 : 1 ≤ j) (hjJ : j ≤ J) :
      (positiveWaveSurvivorBivariateTrunc A W q J).coeff j =
        (∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W),
          (if (j - positiveStrikePhaseOneToQ A q u) % q == 0 ∧ positiveStrikePhaseOneToQ A q u ≤ j
           then 0 else (Polynomial.X : Polynomial ℤ) ^ u)) ∧
      positiveWaveSurvivorPoly A W q (j + q) = positiveWaveSurvivorPoly A W q j
  theorem zero_windowPrimeWaveHitMass_imp_all_prime
      {A t_0 J r : ℕ} (hA : 2 ≤ A) (ht : 1 ≤ t_0) (hr : r < A)
      (h_zero : windowPrimeWaveHitMass A t_0 J r (A * (t_0 + J) + r) = 0) :
      ∀ t ∈ Finset.Ico t_0 (t_0 + J),
        A * t + r ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  ```

---

## `#042` — `FlickerWaveform.ExactSpeciesBridge`
- **Live Module:** [ExactSpeciesBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactSpeciesBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) pp. 9–10, 12, 20 (`F16a`–`F22`, `F37`–`F42`: **Taxonomy-Aligned Pulse Registers with $J_{p,0} = J_p - s_p$, 5-Marker $\Phi_{A;t,r}^{\mathrm{corr}}$ & 6-Marker $\Psi_{A;t,r}(\mathbf{u}, a)$ WaveSet Flicker Polynomials, $\sqrt{X}$ Quotient-Shear Realization `F22`, Per-Species Pseudo-Model A & B 13-Row Table, Mirrored MUR Goldbach Flicker Generator $\mathcal{M}_E$, $B_\tau^{\mathrm{odd}}(E)$, $K(E)$, and Bilateral Phase Locks $\nu_{q,e}^{\mathrm{odd}}(E)$**) + [Step230](file:///home/nothideokuze/NewMagik/ES_Zeros/Step230_ExactFlickerPhysicalClosure_v1.lean) (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrimeFlicker_Definitions
  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import ExactSpecies.PseudoExactSpeciesDefinitions
  public import ExactSpecies.Catalan.AdditionalCatalan

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge

  @[expose] public section
  ```
- **Exported Definitions & Types (`IdeasConvoContinued.pdf` pp. 9–10, 12 & `F16a`–`F22`, `F37`–`F42`):**
  ```lean
  /-- **Taxonomy-Aligned WaveSet Pulse Registers (`IdeasConvoContinued.pdf` p. 9 §1 & p. 20 `verify_pulse_reconstruction`):**
      Computes `(ρ_p, J_p, J_{p,0}, κ_p, s_p, α_p)` directly from `wavesetDepthPulse A p e t r` up to `E_max`! -/
  def wavesetPulseRegisterTuple (A p E_max t r : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
    let D := fun e => PrimeFlicker_Definitions.wavesetDepthPulse A p e t r
    let rho := D 1 - D 2
    let J_tot := D 2 - D 3 + D 4
    let kappa := ∑ b ∈ Finset.Icc 1 E_max, (D (2 * b + 1) - D (2 * b + 2))
    let s := kappa - D 3 + D 4
    let J_0 := J_tot - s
    let alpha := (∑ b ∈ Finset.Icc 1 E_max, D (2 * b)) - kappa
    (rho, J_tot, J_0, kappa, s, alpha)

  /-- **Corrected 5-Marker Pointwise WaveSet Flicker Monomial `Φ^{corr}_{A;t,r}(u, v_0, w, h, a)` (`IdeasConvoContinued.pdf` p. 9 §1):**
      Uses `v_0` to mark purely even-exponent `j_0 = j - s` (recoverable to total `j` via `h ↦ v_0 * h`)! -/
  noncomputable def wavesetFlicker5MarkerPoly (A t r : ℕ) : MvPolynomial (Fin 5) ℤ :=
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (A * t + r)
    (MvPolynomial.X 0) ^ I.k *
    (MvPolynomial.X 1) ^ I.j0 *
    (MvPolynomial.X 2) ^ I.ell *
    (MvPolynomial.X 3) ^ I.s *
    (MvPolynomial.X 4) ^ I.B

  noncomputable def fiveMarkerDeg (k j0 ell s B : ℕ) : Fin 5 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin 5 =>
      match i.1 with
      | 0 => k
      | 1 => j0
      | 2 => ell
      | 3 => s
      | _ => B)

  /-- Conditional indexed Flicker indicator `F^{corr}_{k, j_0, ℓ, s; B}(A, W, t, r) = b_W(r) * [u^k v_0^{j_0} w^ℓ h^s a^B] Φ^{corr}_{A;t,r}`. -/
  noncomputable def conditionalIndexedFlickerSelector
      (A W t r k j0 ell s B : ℕ) : ℤ :=
    (PrefixCoset_Definition.bFilterW W r : ℤ) *
      (wavesetFlicker5MarkerPoly A t r).coeff (fiveMarkerDeg k j0 ell s B)

  /-- **6-Marker Local-Species + Amplitude WaveSet Generator `Ψ_{A;t,r}(u_P, u_{SQA}, u_{SQB}, u_{CA}, u_{SQACA}, u_{SQBCA}, a)` (p. 9 §1):**
      Uses `ψ_{PA}=V_1, ψ_{SQA}=V_2, ψ_{SQB}=J_{p,0}-V_2, ψ_{CA}=V_3, ψ_{SQACA}=V_5, ψ_{SQBCA}=s_p-V_5` in `MvPolynomial (Fin 7) ℤ`. -/
  noncomputable def wavesetLocalSpecies7MarkerPoly (A t r : ℕ) : MvPolynomial (Fin 7) ℤ :=
    let X := A * t + r
    let S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset X
    ∏ p ∈ S,
      let e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p
      (MvPolynomial.X 0) ^ (if e == 1 then 1 else 0) *
      (MvPolynomial.X 1) ^ (if e == 2 then 1 else 0) *
      (MvPolynomial.X 2) ^ (if 4 ≤ e ∧ e % 2 == 0 then 1 else 0) *
      (MvPolynomial.X 3) ^ (if e == 3 then 1 else 0) *
      (MvPolynomial.X 4) ^ (if e == 5 then 1 else 0) *
      (MvPolynomial.X 5) ^ (if 7 ≤ e ∧ e % 2 == 1 then 1 else 0) *
      (MvPolynomial.X 6) ^ (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e)

  /-- **Page 10 Table: Complete 13-Row Per-Species Pseudo-Model A (`D̃_{τ, A}(r)`) & Pseudo-Model B (`D̃_{τ, B}(r)`) Formula Bundles:** -/
  def mkPseudoModelASpeciesFormulas {R : Type*} [CommRing R]
      (S : Finset ℕ) (z : ℕ → R) (r : R) (B_max : ℕ) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.GlobalExactSpeciesFormulaBundle R :=
    ExactSpecies.ExactSpecies_canonicalDefinitions.mkGlobalExactSpeciesFormulas S
      (fun p => r * z p)
      (fun p => if 1 ≤ B_max then r * (z p) ^ 2 else 0)
      (fun p => ∑ b ∈ Finset.Icc 2 B_max, r ^ b * (z p) ^ (2 * b))
      (fun p => r ^ 2 * (z p) ^ 3)
      (fun p => if 1 ≤ B_max then r ^ 3 * (z p) ^ 5 else 0)
      (fun p => ∑ b ∈ Finset.Icc 2 B_max, r ^ (b + 2) * (z p) ^ (2 * b + 3))

  def mkPseudoModelBSpeciesFormulas {R : Type*} [CommRing R]
      (S : Finset ℕ) (z : ℕ → R) (r : R) (B_max : ℕ) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.GlobalExactSpeciesFormulaBundle R :=
    let base := ExactSpecies.ExactSpecies_canonicalDefinitions.mkGlobalExactSpeciesFormulas S
      (fun p => r * z p)
      (fun p => if 1 ≤ B_max then (z p) ^ 2 else 0)
      (fun p => ∑ b ∈ Finset.Icc 2 B_max, (z p) ^ (2 * b))
      (fun p => r * (z p) ^ 3)
      (fun p => if 1 ≤ B_max then r * (z p) ^ 5 else 0)
      (fun p => ∑ b ∈ Finset.Icc 2 B_max, r * (z p) ^ (2 * b + 3))
    { H_P := base.H_P, H_Q := base.H_Q, H_C := base.H_C, H_PQ := base.H_PQ
      H_PC := base.H_PC, H_QC := base.H_QC, H_PQC := base.H_PQC
      D_PA := base.D_PA, D_PB := base.D_PB, D_SQA := r * base.D_SQA, D_SQB := r * base.D_SQB
      D_SQSQ := r * base.D_SQSQ, D_CA := r * base.D_CA, D_SQACA := r * base.D_SQACA
      D_SQBCA := r * base.D_SQBCA, D_CC := r * base.D_CC, D_PSQ := r * base.D_PSQ
      D_PC := r * base.D_PC, D_SQC := r * base.D_SQC, D_PSQC := r * base.D_PSQC
      D_PP_distinct := base.D_PP_distinct, D_SP_semiprime := base.D_PP_distinct + r * base.D_SQA }

  /-- Exact 14-species count on affine progression `{A * t + r | t ∈ [t_0, t_0 + J)}`. -/
  def affineExactSpeciesQuota
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (A t_0 J r : ℕ) : ℕ :=
    ((Finset.Ico t_0 (t_0 + J)).filter
      (fun t => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = sp)).card

  /-- Full odd-corridor reflected species count `#{x ∈ [3, 2M - 3] odd | exactSpeciesOf (2M - x) = sp}`. -/
  def oddReflectedGoldbachSpeciesQuota
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (M : ℕ) : ℕ :=
    (((Finset.Icc 3 (2 * M - 3)).filter (fun x => x % 2 = 1)).filter
      (fun x => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (2 * M - x) = sp)).card

  /-- **Corrected Prime-Conditioned Reflected Obstruction Bucket `B_τ^{odd}(E)` (`IdeasConvoContinued.pdf` p. 1 & p. 12):**
      `{3 ≤ p ≤ M : p odd prime ∧ exactSpeciesOf (2 * M - p) = sp}` (`E = 2M ≥ 6`, strictly excluding `p = 2`!). -/
  def primeConditionedReflectedBucket
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (M : ℕ) : Finset ℕ :=
    ((Finset.Icc 3 M).filter Nat.Prime).filter
      (fun p => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (2 * M - p) = sp)

  /-- **Corrected Mirrored MUR Goldbach Flicker Polynomial `M_E(z; u, v_0, w, h, a)` (`IdeasConvoContinued.pdf` p. 12):**
      `∑_{3 ≤ p ≤ M, p odd prime} z^p * Φ^{corr}_{A; ⌊(2M-p)/A⌋, (2M-p) mod A}(u, v_0, w, h, a)`. -/
  noncomputable def mirroredGoldbachFlickerPoly (A M : ℕ) :
      Polynomial (MvPolynomial (Fin 5) ℤ) :=
    ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime,
      Polynomial.monomial p (wavesetFlicker5MarkerPoly A ((2 * M - p) / A) ((2 * M - p) % A))

  /-- **Positive Catalan Goldbach Pair Mass `K(E)` on Odd Primes `3 ≤ p ≤ M` (`IdeasConvoContinued.pdf` p. 12):** -/
  def catalanGoldbachPairMassK (M : ℕ) : ℚ :=
    ∑ p ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun p => Nat.Prime (2 * M - p)),
      1 / (((p : ℚ) ^ 2) * (((2 * M - p : ℕ) : ℚ) ^ 2))

  /-- **Bilateral Odd-MUR Phase-Rail Multiplicity `ν_{q, e}^{odd}(E)` (`IdeasConvoContinued.pdf` p. 1 & p. 12 & `F38`):**
      `0` for `q = 2`; `1 + [e > v_q(E)]` (`1` for `e ≤ v_q(E)`, `2` for `e > v_q(E)`) for odd primes `q ≥ 3`. -/
  def bilateralOddMURPhaseCount (E q e : ℕ) : ℕ :=
    if q % 2 == 0 then 0
    else if e ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E q then 1 else 2

  /-- **Two-Sided `13 × 13` Mirrored Species-Pair Tensor `T_E(σ, τ)` (`F41` & `IdeasConvoContinued.pdf` p. 27):** -/
  def mirroredSpeciesPairTensor
      (M : ℕ) (D_radii : Finset ℕ)
      (spL spU : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) : ℕ :=
    (D_radii.filter (fun d =>
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - d) = spL ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + d) = spU)).card
  ```
- **Exported Theorems:**
  ```lean
  /-- Sourcewise sum of `wavesetPulseRegisterTuple` reconstructs `(k, j, j_0, ℓ, s, B)` of `A * t + r` identically (p. 9 & p. 20). -/
  theorem wavesetPulseRegisters_reconstruct_indexedRSC5
      {A t r E_max : ℕ} (hA : 1 ≤ A) (hpos : 2 ≤ A * t + r) (hE : A * t + r ≤ 2 ^ E_max) :
      let X := A * t + r
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of X
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).1) = (I.k : ℤ) ∧
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).2.2.1) = (I.j0 : ℤ) ∧
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).2.2.2.1) = (I.ell : ℤ) ∧
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).2.2.2.2.1) = (I.s : ℤ) ∧
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).2.2.2.2.2) = (I.B : ℤ)
  /-- Page 9 §1 Specialization Theorem: `Ψ_{A;t,r}((u, v_0, v_0, w, w*h, w*h), a) = Φ^{corr}_{A;t,r}(u, v_0, w, h, a)`. -/
  theorem wavesetLocalSpecies7Marker_specializes_to_5Marker (A t r : ℕ) :
      let map7to5 : Fin 7 → MvPolynomial (Fin 5) ℤ
        | ⟨0, _⟩ => MvPolynomial.X 0
        | ⟨1, _⟩ => MvPolynomial.X 1
        | ⟨2, _⟩ => MvPolynomial.X 1
        | ⟨3, _⟩ => MvPolynomial.X 2
        | ⟨4, _⟩ => MvPolynomial.X 2 * MvPolynomial.X 3
        | ⟨5, _⟩ => MvPolynomial.X 2 * MvPolynomial.X 3
        | ⟨6, _⟩ => MvPolynomial.X 4
      MvPolynomial.aeval map7to5 (wavesetLocalSpecies7MarkerPoly A t r) =
        wavesetFlicker5MarkerPoly A t r
  /-- **`F22` (`√X` Quotient-Shear Horizon Realization, `IdeasConvoContinued.pdf` p. 29):**
      Stripping `p ≤ isqrtExec X` leaves `q_shear = 1` or a single certified prime `> isqrtExec X` contributing `u^1`. -/
  theorem f22_sqrt_quotient_shear_closes_flicker {X : ℕ} (hX : 2 ≤ X) :
      let Q := Topologies.Domains.NaturalNumbers.isqrtExec X
      let P_le := (Finset.Icc 2 Q).filter Nat.Prime
      let q_shear := X / (∏ p ∈ P_le, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p)
      q_shear = 1 ∨
      (Q < q_shear ∧ Nat.Prime q_shear ∧
       ∀ p : ℕ, Nat.Prime p → p ∣ X → p ≤ Q ∨ p = q_shear)
  theorem affine_bigOmega_mass_eq_sum_shiftedClockCount
      {A t_0 J r X_hi : ℕ} (hA : 1 ≤ A) (hr_pos : 1 ≤ A * t_0 + r)
      (h_bound : A * (t_0 + J) + r ≤ X_hi) :
      (∑ t ∈ Finset.Ico t_0 (t_0 + J),
        let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (A * t + r)
        I.k + 2 * I.B + 3 * I.ell) =
      ∑ p ∈ (Finset.Icc 2 X_hi).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 1 X_hi,
          PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ e) t_0 J (r : ℤ)
  theorem exactSpeciesOf_ne_unit_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .UNIT
  theorem mem_thirteen_species_of_ne_unit
      {sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14} (h : sp ≠ .UNIT) :
      sp ∈ ([.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
             .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] :
               List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset
  theorem exactSpeciesOf_eq_PA_iff_prime {n : ℕ} (hn : 2 ≤ n) :
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A ↔ Nat.Prime n
  theorem oddReflectedGoldbachSpeciesQuota_partition {M : ℕ} (hM : 3 ≤ M) :
      ((Finset.Icc 3 (2 * M - 3)).filter (fun x => x % 2 = 1)).card =
        ∑ sp ∈ ([.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
                 .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] :
                   List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset,
          oddReflectedGoldbachSpeciesQuota sp M
  theorem oddReflectedGoldbach_PA_eq_odd_primes_in_corridor {M : ℕ} (hM : 3 ≤ M) :
      oddReflectedGoldbachSpeciesQuota .P_A M =
        ((Finset.Icc 3 (2 * M - 3)).filter Nat.Prime).card
  /-- **Page 12 Mirrored MUR Goldbach Quota & Catalan Positivity Equivalence (`E = 2M ≥ 6`, i.e. `M ≥ 3`):**
      `N_{odd}(E) = π_{odd}(M) - ∑_{τ ∈ S_comp} |B_τ^{odd}(E)|` and `K(E) > 0 ↔ N_{odd}(E) > 0`! -/
  theorem mirrored_goldbach_reflected_quota_and_catalan_iff {M : ℕ} (hM : 3 ≤ M) :
      let N_odd := (primeConditionedReflectedBucket .P_A M).card
      let pi_odd_M := ((Finset.Icc 3 M).filter Nat.Prime).card
      let S_comp : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
        [.P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
      N_odd + (∑ sp ∈ S_comp.toFinset, (primeConditionedReflectedBucket sp M).card) = pi_odd_M ∧
      (0 < catalanGoldbachPairMassK M ↔ 0 < N_odd)
  /-- `F39`: Exact bilateral valuation lock on `L + U = 2M` (`a ≠ b → min(a, b) = v_p(2M)`, `a = b → a ≤ v_p(2M)`). -/
  theorem f39_bilateral_mur_valuation_lock {M L p : ℕ}
      (hL1 : 1 ≤ L) (hLE : L < 2 * M) (hp : Nat.Prime p) :
      let a := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec L p
      let b := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (2 * M - L) p
      let h := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (2 * M) p
      (a ≠ b → Topologies.Domains.NaturalNumbers.natMin a b = h) ∧
      (a = b → a ≤ h)
  /-- **Page 10 Table 14-Term Partition Law (`CHG-R4-02`):**
      Pseudo-Model A sums to `B_A.H_PQC`, while Pseudo-Model B (`P-A, P-B` unscaled, `11` non-`P` species scaled by `r`)
      sums to `r * B_B.H_PQC + (1 - r) * B_B.H_P` (matching `#028` `CC-3`). -/
  theorem pseudoModelAB_speciesFormulas_partition {R : Type*} [CommRing R]
      (S : Finset ℕ) (z : ℕ → R) (r : R) (B_max : ℕ) :
      let B_A := mkPseudoModelASpeciesFormulas S z r B_max
      let B_B := mkPseudoModelBSpeciesFormulas S z r B_max
      1 + B_A.D_PA + B_A.D_PB + B_A.D_SQA + B_A.D_SQB + B_A.D_SQSQ
        + B_A.D_CA + B_A.D_SQACA + B_A.D_SQBCA + B_A.D_CC
        + B_A.D_PSQ + B_A.D_PC + B_A.D_SQC + B_A.D_PSQC = B_A.H_PQC ∧
      1 + B_B.D_PA + B_B.D_PB + B_B.D_SQA + B_B.D_SQB + B_B.D_SQSQ
        + B_B.D_CA + B_B.D_SQACA + B_B.D_SQBCA + B_B.D_CC
        + B_B.D_PSQ + B_B.D_PC + B_B.D_SQC + B_B.D_PSQC =
        r * B_B.H_PQC + (1 - r) * B_B.H_P
  /-- **Page 12 Forward `M_E` Evaluation & `P_A` Selector Bridge (`CHG-R4-02`, valid for all `A M : ℕ`):** -/
  theorem mirroredGoldbachFlickerPoly_eval_one_PA_and_total (A M : ℕ) :
      ((mirroredGoldbachFlickerPoly A M).eval 1).coeff (fiveMarkerDeg 1 0 0 0 0) =
        ((primeConditionedReflectedBucket .P_A M).card : ℤ) ∧
      MvPolynomial.eval (fun _ => (1 : ℤ)) ((mirroredGoldbachFlickerPoly A M).eval 1) =
        (((Finset.Icc 3 M).filter Nat.Prime).card : ℤ)
  ```

---

## `#043` — `FlickerWaveform.ExactFlicker`
- **Live Module:** [ExactFlicker.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactFlicker.lean) (`IdeasConvoContinued.pdf — It has all the formulas`)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) pp. 11–12 §§3–4 + `5UP_ExactSpecies_Flicker_RSC_Formulations` §§8, 13 (`F23`–`F27`, `F47`–`F48`) + [Step230](file:///home/nothideokuze/NewMagik/ES_Zeros/Step230_ExactFlickerPhysicalClosure_v1.lean) (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.PrimeWavePulseFlickerBridge
  public import FlickerWaveform.ExactSpeciesBridge

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.ExactFlicker

  @[expose] public section
  ```
- **Exported Definitions & Types (`IdeasConvoContinued.pdf` pp. 11–12 §§3–4 & `F23`–`F27`, `F47`–`F48`):**
  ```lean
  /-- **WaveSet Placement Monomial `W_A(n; q, x) = w(n) * q^{⌊n/A⌋} * x^{n mod A}` (`IdeasConvoContinued.pdf` p. 11 §3):**
      Represented as `Polynomial (Polynomial ℚ)` where outer `X` is `q` (wave index `t = ⌊n/A⌋`) and inner `X` is `x` (slot `r = n mod A`). -/
  noncomputable def wavesetPlacementMonomial (A n : ℕ) (w : ℕ → ℚ) :
      Polynomial (Polynomial ℚ) :=
    Polynomial.monomial (n / A) (Polynomial.monomial (n % A) (w n))

  /-- **Representation 1 — WaveSet Pulse-Grid Positional Flicker Series `F_τ^{Wave, Grid}(q, x; A, W, U)` (p. 11 §3.1, over `2 ≤ n ≤ U`, `t = 0..⌊U/A⌋`):** -/
  noncomputable def pulseGridFlickerPoly
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (w : ℕ → ℚ) (A W U : ℕ) : Polynomial (Polynomial ℚ) :=
    ∑ t ∈ Finset.range (U / A + 1),
      ∑ r ∈ (Finset.range A).filter (fun r => Nat.Coprime r W),
        let n := A * t + r
        if 2 ≤ n ∧ n ≤ U ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp then
          wavesetPlacementMonomial A n w
        else 0

  /-- Coprime GPF-shell precursor `m_{shell}(n) = n / gpf(n)^{v_{gpf}(n)}` (`GPF(m_{shell}) < GPF(n)`) vs.
      one-step GPF cofactor `m_{one}(n) = n / gpf(n)` (`GPF(m_{one}) ≤ GPF(n)`), resolving the Page 7/11/12 `$m$` overload! -/
  def gpfMaxPrime (n : ℕ) : ℕ :=
    if h : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty then
      (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).max' h
    else 1

  def gpfCofactorOne (n : ℕ) : ℕ := n / gpfMaxPrime n
  def gpfShellPrecursor (n : ℕ) : ℕ :=
    let p := gpfMaxPrime n
    n / (p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)

  /-- **Representation 2 — Disjoint GPF / Quotient-Zone Source Positional Flicker Series `F_τ^{Wave, QZ}(q, x; A, W, U)` (p. 11 §3.2, over `2 ≤ n ≤ U`, `Coprime n W`):**
      - Single-source timing-chain births (`PA, SQA, CA, SQACA, SQB, SQBCA`) summed over `p ∈ P_W, p^e ≤ U` (including `t = 0` prefix primes `p < A`),
      - Multi-source GPF-shell progressions (`PureP(k)` / `PB`, `SQ/SQ`, `C/C`, `P/SQ`, `P/C`, `SQ/C`, `P/SQ/C`)
        summed over `GPF(m_{shell}) < p ≤ ⌊(U / m_{shell})^{1/e}⌋` with `Q`-flag gated strictly on `j_0 > 0`! -/
  noncomputable def quotientZoneFlickerPoly
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (w : ℕ → ℚ) (A W U : ℕ) : Polynomial (Polynomial ℚ) :=
    ∑ p ∈ (Finset.Icc 2 U).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ W)),
      ∑ m_sh ∈ (Finset.Icc 1 (U / p)).filter (fun m => Nat.Coprime m W ∧ (m = 1 ∨ gpfMaxPrime m < p)),
        ∑ e ∈ Finset.Icc 1 (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec (U / m_sh) p),
          let n := m_sh * (p ^ e)
          if n ≤ U ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp then
            wavesetPlacementMonomial A n w
          else 0

  /-- **Standardized 3-Tier Odd-Carrier Gap Polynomials (`IdeasConvoContinued.pdf` p. 11 §4):**
      Physical step `G_{F,I}(y) = ∑ w_{ep}(b_i) y^{Δ_i}`, integer open gap `H^ℤ_{F,I}(z) = ∑ w_{ep}(b_i) z^{Δ_i - 1}`,
      and odd-slot interior count `Z^{odd}_{F,I}(w) = ∑ w_{ep}(b_i) w^{Δ_i / 2 - 1}`! -/
  noncomputable def oddCarrierStepPolyG (w_ep : ℕ → ℚ) : List ℕ → Polynomial ℚ
    | [] | [_] => 0
    | x :: y :: xs =>
      Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ (y - x) +
        oddCarrierStepPolyG w_ep (y :: xs)

  noncomputable def oddCarrierIntGapPolyH (w_ep : ℕ → ℚ) : List ℕ → Polynomial ℚ
    | [] | [_] => 0
    | x :: y :: xs =>
      Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ (y - x - 1) +
        oddCarrierIntGapPolyH w_ep (y :: xs)

  noncomputable def oddCarrierInteriorPolyZ (w_ep : ℕ → ℚ) : List ℕ → Polynomial ℚ
    | [] | [_] => 0
    | x :: y :: xs =>
      Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ ((y - x) / 2 - 1) +
        oddCarrierInteriorPolyZ w_ep (y :: xs)

  /-- **Parent-Prime-to-Composite TDM Genealogical Generators (`IdeasConvoContinued.pdf` p. 12 top!):**
      `T_{LPF → τ, I}(y) = ∑_{n ∈ τ ∩ I} w(n) y^{n - LPF(n)}` and
      `T_{GPF → τ, I}(y) = ∑_{n ∈ τ ∩ I} w(n) y^{n - GPF(n)} = ∑_{n = m_{one} * p} w(m_{one} * p) y^{(m_{one} - 1) * p}`! -/
  noncomputable def tdmParentLPFToSpeciesPoly
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (w : ℕ → ℚ) (I : Finset ℕ) : Polynomial ℚ :=
    ∑ n ∈ I.filter (fun n => 2 ≤ n ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp),
      Polynomial.monomial (n - n.minFac) (w n)

  noncomputable def tdmParentGPFToSpeciesPoly
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (w : ℕ → ℚ) (I : Finset ℕ) : Polynomial ℚ :=
    ∑ n ∈ I.filter (fun n => 2 ≤ n ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp),
      Polynomial.monomial (n - gpfMaxPrime n) (w n)

  /-- **`Step253b` Three Distinct Genealogical TDM Distances (`ResearchConvoBisections.pdf` pp. 33, 46, 74 — Artifact 4 Fix):**
      1. `offsetFromLPF n = n - n.minFac` (first-owner distance, `≥ p * (p - 1)` for composites),
      2. `offsetFromGPF n = (gpfCofactorOne n - 1) * gpfMaxPrime n` (largest-prime Quotient-Shear distance `n - GPF(n)`),
      3. `powerStepOffset n = n - n / n.minFac` (pure prime-power ladder step `p^e - p^{e-1} = p^{e-1} * (p - 1)`). -/
  def offsetFromLPF (n : ℕ) : ℕ := n - n.minFac
  def offsetFromGPF (n : ℕ) : ℕ := (gpfCofactorOne n - 1) * gpfMaxPrime n
  def powerStepOffset (n : ℕ) : ℕ := n - n / n.minFac

  /-- **Wave-to-Wave Flicker Species Turnover Matrix `K_{σ, τ}(A, W, t)` & `Turn(A, W, t)` (`F47`–`F48`):** -/
  def waveSpeciesTurnoverEntry
      (A W t : ℕ)
      (spCurr spNext : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) : ℕ :=
    ((Finset.range A).filter (fun r =>
      r.gcd W = 1 ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = spCurr ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * (t + 1) + r) = spNext)).card

  def waveTotalSpeciesSwitching (A W t : ℕ) : ℕ :=
    ((Finset.range A).filter (fun r =>
      r.gcd W = 1 ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) ≠
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * (t + 1) + r))).card

  /-- **Master Exact Flicker Window Ledger (`ExactFlickerCertificate`):** -/
  structure ExactFlickerCertificate (A t_0 J r : ℕ) where
    windowCard : ℕ
    primePAQuota : ℕ
    pseudoSquareQuota : ℕ
    chain3CubeQuota : ℕ
    lpfResidualQuota : ℕ
    compositeOtherQuota : ℕ
    unitQuota : ℕ
    h_card_eq : windowCard = J
    h_other_split : chain3CubeQuota + lpfResidualQuota = compositeOtherQuota
    h_conservation : unitQuota + primePAQuota + pseudoSquareQuota + compositeOtherQuota = windowCard
    h_unit_eq : unitQuota = ExactSpeciesBridge.affineExactSpeciesQuota .UNIT A t_0 J r
    h_primePA_eq : primePAQuota = ExactSpeciesBridge.affineExactSpeciesQuota .P_A A t_0 J r
    h_pseudoSq_eq : pseudoSquareQuota =
      ExactSpeciesBridge.affineExactSpeciesQuota .SQ_A A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .SQ_B A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .SQ_SQ A t_0 J r
    h_chain3_eq : chain3CubeQuota =
      ExactSpeciesBridge.affineExactSpeciesQuota .C_A A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .SQ_A_C_A A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .SQ_B_C_A A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .C_C A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .P_C A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .SQ_C A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .P_SQ_C A t_0 J r
    h_lpfRes_eq : lpfResidualQuota =
      ExactSpeciesBridge.affineExactSpeciesQuota .P_B A t_0 J r +
      ExactSpeciesBridge.affineExactSpeciesQuota .P_SQ A t_0 J r
    h_other_eq : compositeOtherQuota =
      ∑ sp ∈ ({.P_B, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C} :
        Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14),
        ExactSpeciesBridge.affineExactSpeciesQuota sp A t_0 J r
  ```
- **Exported Theorems (`IdeasConvoContinued.pdf` pp. 11–12 & `Step253b` Master Identities):**
  ```lean
  /-- **`Step253b` Three Genealogical TDM Distance Laws & Stage-`s` Rough Floor Bounds (`ResearchConvoBisections.pdf` p. 74):** -/
  theorem three_genealogical_tdm_distances_identities {s n p e : ℕ}
      (hs1 : 1 ≤ s) (h2 : 2 ≤ n) :
      let q_next := NumberLine_ObstructionDensity_Bisection.stageNextPrime s
      offsetFromGPF n = n - gpfMaxPrime n ∧
      (¬ Nat.Prime n → Nat.Coprime n (NumberLine_ObstructionDensity_Bisection.stagePrimorial s) →
        q_next * (q_next - 1) ≤ offsetFromLPF n) ∧
      (Nat.Prime p → 2 ≤ e → powerStepOffset (p ^ e) = p ^ (e - 1) * (p - 1)) ∧
      (Nat.Prime p → q_next ≤ p → q_next ^ 2 * (q_next - 1) ≤ powerStepOffset (p ^ 3))
  /-- **Guarded WaveSet Catalan Sign-Transport Law (`IdeasConvoContinued.pdf` p. 11 §3, with caught `2 ∣ A` guard):**
      For any **even** anchor `A` (`hA_even : A % 2 = 0`), `χ_4(At + r) = (-1)^{t * [A % 4 == 2]} * χ_4(r)`. -/
  theorem waveset_chi4_sign_transport {A t r : ℕ} (hA_even : A % 2 = 0) :
      Topologies.ModularSignatures.chi4Nat (A * t + r) =
        (if A % 4 == 2 then (-1 : ℤ) ^ t else 1) * Topologies.ModularSignatures.chi4Nat r
  /-- **Master Dual Positional WaveSet Flicker Equivalence (`IdeasConvoContinued.pdf` p. 11 §3.1 = §3.2):**
      WaveSet Pulse-Grid Form (`pulseGridFlickerPoly`) equals Disjoint GPF / Quotient-Zone Form (`quotientZoneFlickerPoly`)
      identically in `Polynomial (Polynomial ℚ)` for every species `sp ≠ .UNIT`! -/
  theorem pulseGridFlickerPoly_eq_quotientZoneFlickerPoly
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (hsp : sp ≠ .UNIT) (w : ℕ → ℚ) {A W U : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) :
      pulseGridFlickerPoly sp w A W U = quotientZoneFlickerPoly sp w A W U
  /-- **Standardized Odd-Lattice Gap Bridge (`IdeasConvoContinued.pdf` p. 11 §4):**
      For any strictly increasing list `bs` of odd integers, `G_{F,I}(y) = y * H^ℤ_{F,I}(y) = y^2 * Z^{odd}_{F,I}(y^2)`. -/
  theorem oddCarrier_gap_three_tier_identities (w_ep : ℕ → ℚ) {bs : List ℕ}
      (h_inc : List.IsChain (· < ·) bs) (h_odd : ∀ b ∈ bs, b % 2 = 1) :
      oddCarrierStepPolyG w_ep bs = Polynomial.X * oddCarrierIntGapPolyH w_ep bs ∧
      oddCarrierStepPolyG w_ep bs =
        (Polynomial.X : Polynomial ℚ) ^ 2 *
          (oddCarrierInteriorPolyZ w_ep bs).comp ((Polynomial.X : Polynomial ℚ) ^ 2)
  /-- **Parent-Prime-to-Composite TDM Propagation Lower Bound & GPF Cofactor Identity (`IdeasConvoContinued.pdf` p. 12 top):**
      Every composite `n` satisfies `n - n.minFac ≥ n.minFac * (n.minFac - 1)` (`p^2 - p`), and `n - gpf(n) = (m_{one}(n) - 1) * gpf(n)`! -/
  theorem tdm_parent_to_composite_offset_laws {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
      n.minFac * (n.minFac - 1) ≤ n - n.minFac ∧
      n - gpfMaxPrime n = (gpfCofactorOne n - 1) * gpfMaxPrime n
  /-- `F47`–`F48`: Wave-to-wave turnover marginal & diagonal-plus-switching conservation on `t ≥ 1, W ∣ A`. -/
  theorem waveSpeciesTurnover_marginals_and_sum {A W t : ℕ}
      (hA : 2 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) (ht : 1 ≤ t) :
      let S13 : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
        [.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
      (∑ sp₁ ∈ S13.toFinset, ∑ sp₂ ∈ S13.toFinset, waveSpeciesTurnoverEntry A W t sp₁ sp₂) =
        PrefixCoset_Definition.conditionalAnchorCapacity A W ∧
      (∑ sp ∈ S13.toFinset, waveSpeciesTurnoverEntry A W t sp sp) + waveTotalSpeciesSwitching A W t =
        PrefixCoset_Definition.conditionalAnchorCapacity A W
  /-- **`Step35` Bridge F (`F01`–`F03` — Adjacent-Wave Flicker Net Drift, Symmetric-Difference Turnover & OMC Slot Conservation):** -/
  theorem wave_adjacent_flicker_net_drift_and_turnover {α : Type*} [DecidableEq α]
      (U_A K_X K_next : Finset α) (hX : K_X ⊆ U_A) (hNext : K_next ⊆ U_A) :
      K_next.card + (K_X \ K_next).card = K_X.card + (K_next \ K_X).card ∧
      (symmDiff K_X K_next).card = (K_next \ K_X).card + (K_X \ K_next).card ∧
      K_X.card + (U_A \ K_X).card = U_A.card ∧
      K_next.card + (U_A \ K_next).card = K_X.card + (U_A \ K_X).card
  theorem exactFlicker_master_conservation {A t_0 J r : ℕ} (hA : 1 ≤ A) (hr_pos : 1 ≤ A * t_0 + r) :
      ∃ C : ExactFlickerCertificate A t_0 J r,
        C.primePAQuota = ExactSpeciesBridge.affineExactSpeciesQuota .P_A A t_0 J r ∧
        C.pseudoSquareQuota =
          ExactSpeciesBridge.affineExactSpeciesQuota .SQ_A A t_0 J r +
          ExactSpeciesBridge.affineExactSpeciesQuota .SQ_B A t_0 J r +
          ExactSpeciesBridge.affineExactSpeciesQuota .SQ_SQ A t_0 J r
  theorem exactFlicker_square_horizon_pure_PA
      (S : WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      {A t_0 J r : ℕ} (hA : 2 ≤ A)
      (h_dvd_all : ∀ p : ℕ, Nat.Prime p → p ≤ S.p_curr → p ∣ A)
      (h_cop : Nat.Coprime r A)
      (h_in_seg : ∀ t ∈ Finset.Ico t_0 (t_0 + J), A * t + r ∈ WaveSegmentDefinition.squareHorizonSegment S) :
      ExactSpeciesBridge.affineExactSpeciesQuota .P_A A t_0 J r = J
  ```

---

## `#044` — `FlickerWaveform.Evolution.FibonacciGearTransitions`
- **Live Module:** [FibonacciGearTransitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/FibonacciGearTransitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) pp. 2, 12, 52 + [5UP_Fibonacci_Gear_Equations_Species_Gaps_Catalan_2026-11-09_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/5UP_Fibonacci_Gear_Equations_Species_Gaps_Catalan_2026-11-09_v1.md) §§1–4, 6, 8, 12 (`F43`–`F46`) + [Step231](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) & [Step232](file:///home/nothideokuze/NewMagik/ES_Zeros/Step232_ExactFlickerGapAndFibonacciSeries_v1.lean) (`0` `omega`!).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.ExactFlicker
  public import ExactSpecies.Catalan.AdditionalCatalan

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions

  @[expose] public section
  ```
- **Exported Definitions & Types (`F43`–`F46`, Timing Polynomials, Ranks of Apparition & Catalan Gear Teeth):**
  ```lean
  /-- Constructive Fibonacci sequence `fibExec 0 = 0, fibExec 1 = 1, fibExec (n + 2) = fibExec n + fibExec (n + 1)`. -/
  def fibExec : ℕ → ℕ
    | 0 => 0
    | 1 => 1
    | n + 2 => fibExec n + fibExec (n + 1)

  /-- First gear step `(a, b) ↦ (b, a + b)` (`Q = [[0,1],[1,1]]`, `det Q = -1`, `gcd(b, a+b) = gcd(a, b)`). -/
  def fibGearStep (state : ℕ × ℕ) : ℕ × ℕ := (state.2, state.1 + state.2)

  /-- Second gear `3 × 3` square-state update `(F_n^2, F_n F_{n+1}, F_{n+1}^2) ↦ (F_{n+1}^2, F_{n+1} F_{n+2}, F_{n+2}^2)` (`F44`). -/
  def fibSquareGearStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    (s.2.2, s.2.1 + s.2.2, s.1 + 2 * s.2.1 + s.2.2)

  /-- Third gear `4 × 4` cube-state update (`5UP_Fibonacci_Gear_Equations` §3). -/
  def fibCubeGearStep (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
    (s.2.2.2, s.2.2.1 + s.2.2.2, s.2.1 + 2 * s.2.2.1 + s.2.2.2,
     s.1 + 3 * s.2.1 + 3 * s.2.2.1 + s.2.2.2)

  /-- Truncated Fibonacci power-gear timing polynomial `S_{d, N}(t) = ∑_{n=0}^N F_n^d t^n ∈ Polynomial ℤ` (`d = 1, 2, 3, ...`). -/
  noncomputable def fibGearTimingPolyTrunc (d N : ℕ) : Polynomial ℤ :=
    ∑ n ∈ Finset.range (N + 1), Polynomial.C ((fibExec n : ℤ) ^ d) * (Polynomial.X : Polynomial ℤ) ^ n

  /-- Fibonacci midpoint shell cover `(n, s)` for `M = F_n + s` (`0 ≤ s < F_{n-1}`) and reflected endpoint `X_{n,s}(a) = 2(F_n + s) - a` (`p. 12`). -/
  def fibReflectedEndpoint (n s a : ℕ) : ℕ := 2 * (fibExec n + s) - a
  ```
- **Exported Theorems (`F43`–`F46` & Domain-Guarded Catalan Gear Equations):**
  ```lean
  theorem fibGearStep_iter (n : ℕ) :
      fibGearStep^[n] (0, 1) = (fibExec n, fibExec (n + 1))
  /-- **`F44` & `5UP_Fibonacci_Gear_Equations` §2–§3:** Iterated second (`3 × 3` square) and third (`4 × 4` cube)
      Fibonacci gear operators generate `(F_n^2, F_n F_{n+1}, F_{n+1}^2)` and `(F_n^3, F_n^2 F_{n+1}, F_n F_{n+1}^2, F_{n+1}^3)`. -/
  theorem fibSquareGearStep_and_cubeGearStep_iter (n : ℕ) :
      fibSquareGearStep^[n] (0, 0, 1) =
        (fibExec n ^ 2, fibExec n * fibExec (n + 1), fibExec (n + 1) ^ 2) ∧
      fibCubeGearStep^[n] (0, 0, 0, 1) =
        (fibExec n ^ 3, fibExec n ^ 2 * fibExec (n + 1),
         fibExec n * fibExec (n + 1) ^ 2, fibExec (n + 1) ^ 3)
  theorem fibExec_coprime_succ (n : ℕ) :
      Nat.Coprime (fibExec n) (fibExec (n + 1))
  theorem fibExec_cassini_int (n : ℕ) :
      (fibExec (n + 2) : ℤ) * (fibExec n : ℤ) - (fibExec (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1)
  theorem fibExec_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ fibExec n
  theorem fib_weighted_gap_generating_rec (n : ℕ) :
      fibExec (n + 2) = fibExec (n + 1) + fibExec n
  theorem fibExec_add (m n : ℕ) :
      fibExec (m + n + 1) = fibExec m * fibExec n + fibExec (m + 1) * fibExec (n + 1)
  /-- **`F43` & `F46` (`Step231.fibonacci_square_cube_recurrences`):**
      Square recurrence `F_{n+3}^2 + F_n^2 = 2(F_{n+2}^2 + F_{n+1}^2)` and cube recurrence
      `F_{n+4}^3 = 3 F_{n+3}^3 + 6 F_{n+2}^3 - 3 F_{n+1}^3 - F_n^3`! -/
  theorem fib_second_and_third_gear_scalar_recurrences (n : ℕ) :
      fibExec (n + 3) ^ 2 + fibExec n ^ 2 = 2 * (fibExec (n + 2) ^ 2 + fibExec (n + 1) ^ 2) ∧
      (fibExec (n + 4) : ℤ) ^ 3 =
        3 * (fibExec (n + 3) : ℤ) ^ 3 + 6 * (fibExec (n + 2) : ℤ) ^ 3 -
        3 * (fibExec (n + 1) : ℤ) ^ 3 - (fibExec n : ℤ) ^ 3
  /-- **`F45` (`Step231.powerGear_update` — Universal `d`-th Power Gear Binomial Law):**
      `b^{d - i} * (a + b)^i = ∑_{h = 0}^i Choose(i, h) * a^{i - h} * b^{d - i + h}`! -/
  theorem f45_general_power_gear_binomial_update (a b d i : ℕ) :
      b ^ (d - i) * (a + b) ^ i =
        ∑ h ∈ Finset.range (i + 1), Nat.choose i h * (a ^ (i - h) * b ^ (d - i + h))
  /-- **Fibonacci Shell Cover (`Step231.fibShell_cover` & `IdeasConvoContinued.pdf` p. 12):**
      Every midpoint `M ≥ 1` decomposes as `M = fibExec (k + 1) + s` with `s < fibExec k`. -/
  theorem fibShell_midpoint_cover {M : ℕ} (hM : 1 ≤ M) :
      ∃ k s : ℕ, M = fibExec (k + 1) + s ∧ s < fibExec k
  /-- **Domain-Guarded Catalan Gear Teeth & Reflection Laws (`IdeasConvoContinued.pdf` p. 1 & p. 12):**
      1) `2 ∣ F_n ↔ 3 ∣ n`,
      2) For `n ≥ 1`, `c(B_0 * F_n^d) = c(B_0) * χ_4(F_n)^d / F_n^{2d}` (`= 0` when `3 ∣ n`),
      3) For odd `a < 2 * (F_n + s)` (`1 ≤ F_n + s`), `χ_4(2(F_n + s) - a) = (-1)^{F_n + s - 1} * χ_4(a)`,
      4) At `s = 0` (`a < 2 * F_n` odd), `c(2 * F_n - a) = χ_4(a) * (1 - 2 * [3 ∣ n]) / (2 * F_n - a)^2`,
      5) Exact 3-step Catalan tooth ratio `c(X_{n+3}) * (X_n + 4 * F_{n+1})^2 = c(X_n) * X_n^2` (`n ≥ 2`). -/
  theorem fib_catalan_gear_and_mod4_parity_laws {n s a B_0 d : ℕ}
      (hn1 : 1 ≤ n) (hd1 : 1 ≤ d) (ha_odd : a % 2 = 1) (ha_lt : a < 2 * fibExec n) :
      (2 ∣ fibExec n ↔ 3 ∣ n) ∧
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (B_0 * (fibExec n ^ d)) =
        ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ B_0 *
          ((Topologies.ModularSignatures.chi4Nat (fibExec n) : ℚ) ^ d) / (((fibExec n : ℚ) ^ (2 * d))) ∧
      Topologies.ModularSignatures.chi4Nat (fibReflectedEndpoint n s a) =
        ((-1 : ℤ) ^ (fibExec n + s - 1)) * Topologies.ModularSignatures.chi4Nat a ∧
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec n - a) =
        ((Topologies.ModularSignatures.chi4Nat a : ℚ) * (if n % 3 == 0 then -1 else 1)) /
          (((2 * fibExec n - a : ℕ) : ℚ) ^ 2) ∧
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec (n + 3) - a) *
          (((2 * fibExec n - a + 4 * fibExec (n + 1) : ℕ) : ℚ) ^ 2) =
        ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec n - a) *
          (((2 * fibExec n - a : ℕ) : ℚ) ^ 2)
  /-- **Small-Prime Ranks of Apparition (`z(2)=3, z(3)=4, z(5)=5, z(7)=8, z(11)=10`) & Period-240 Mod-840 Return (`p. 52` & `2026-10-27` §§3, 8):** -/
  theorem fib_ranks_of_apparition_and_mod840_return (n k : ℕ) :
      (3 ∣ fibExec n ↔ 4 ∣ n) ∧
      (5 ∣ fibExec n ↔ 5 ∣ n) ∧
      (7 ∣ fibExec n ↔ 8 ∣ n) ∧
      (840 ∣ fibExec (120 * k)) ∧
      fibExec (n + 240) % 840 = fibExec n % 840
  /-- **`P_n+1` Part II Version 17 (Fibonacci-Indexed `P_{n+1}` Phase & Temporal-Persistence Mutually Exclusive Locks):**
      For any odd prime `q ≥ 3` with rank of apparition `z_q` (`3 ≤ z_q` and `∀ m, q ∣ fibExec m ↔ z_q ∣ m`) and index `k ≥ 2`:
      1. **Midpoint In-Phase Lock:** `ExactSpeciesBridge.bilateralOddMURPhaseCount (2 * fibExec k) q 1 = if z_q ∣ k then 1 else 2`,
      2. **Retained-Source Temporal Persistence (`F_k → F_{k+1}`):** `(2 * fibExec (k + 1) - a) - (2 * fibExec k - a) = 2 * fibExec (k - 1)`,
         so `q` strikes both `2 * F_k - a` and `2 * F_{k+1} - a` (`a ≤ 2 * F_k`) iff `q ∣ (2 * fibExec k - a) ∧ z_q ∣ (k - 1)`, and
      3. **Mutual Exclusion:** `¬ (z_q ∣ k ∧ z_q ∣ (k - 1))`! -/
  theorem fib_indexed_pnPlusOne_phase_and_temporal_locks {q z_q k a : ℕ}
      (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hz3 : 3 ≤ z_q)
      (h_app : ∀ m : ℕ, q ∣ fibExec m ↔ z_q ∣ m)
      (hk2 : 2 ≤ k) (ha : a ≤ 2 * fibExec k) :
      ExactSpeciesBridge.bilateralOddMURPhaseCount (2 * fibExec k) q 1 =
        (if z_q ∣ k then 1 else 2) ∧
      ((q ∣ (2 * fibExec k - a) ∧ q ∣ (2 * fibExec (k + 1) - a)) ↔
        (q ∣ (2 * fibExec k - a) ∧ z_q ∣ (k - 1))) ∧
      ¬ (z_q ∣ k ∧ z_q ∣ (k - 1))
  ```

---

## `#045` — `FlickerWaveform.Evolution.LucasLimiters`
- **Live Module:** [LucasLimiters.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/LucasLimiters.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) pp. 2, 12 (**4-Step Lucas-Square Factorization $F_{n+4}^2 - F_n^2 = 3 F_{n+2} L_{n+2}$, Reflected MUR Jumps, 2/3-Step Persistence, Unconditional 4-Step Lucas Escape $X_{n+4} - X_n = 2 L_{n+2}$, and Stride-$h$ Lucas Gap Recurrence $g_{j+2} = L_h g_{j+1} - \varepsilon g_j + L_h - \varepsilon - 1$**) + [LucasPullbackSquareorialBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/LucasPullbackSquareorialBridge_v1.lean) & [SquareOnsetWaveSumBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/SquareOnsetWaveSumBridge_v1.lean) (`0` `omega`!).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.Evolution.FibonacciGearTransitions
  public import Topologies.PureBaseN

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Constructive Lucas sequence `lucasExec 0 = 2, lucasExec 1 = 1, lucasExec (n + 2) = lucasExec n + lucasExec (n + 1)`. -/
  def lucasExec : ℕ → ℕ
    | 0 => 2
    | 1 => 1
    | n + 2 => lucasExec n + lucasExec (n + 1)

  /-- Re-exported linear difference-of-squares wave sums from `Topologies.PureBaseN` (`#005`, `GUARD-33`),
      plus step-offset convenience wrappers `(A, g) ↦ [A, A + g]`. -/
  abbrev interiorGapSum : ℕ → ℕ → ℕ := Topologies.PureBaseN.interiorGapSum
  abbrev trapezoidWaveSum : ℕ → ℕ → ℕ := Topologies.PureBaseN.trapezoidWaveSum

  /-- Signed reflected Fibonacci/MUR stream `X_n(p_0) = 2 * F_n - p_0 ∈ ℤ` (`IdeasConvoContinued.pdf` p. 12). -/
  def reflectedFibStreamInt (p_0 : ℤ) (n : ℕ) : ℤ :=
    2 * (FibonacciGearTransitions.fibExec n : ℤ) - p_0

  /-- Stride-`h` Fibonacci value `a_j = F_{r + h * j}` and open-interior gap `g_j = a_{j+1} - a_j - 1` (`Gear` §10). -/
  def fibStrideValue (r h j : ℕ) : ℤ :=
    FibonacciGearTransitions.fibExec (r + h * j)
  def fibStrideOpenGap (r h j : ℕ) : ℤ :=
    fibStrideValue r h (j + 1) - fibStrideValue r h j - 1
  ```
- **Exported Theorems (`IdeasConvoContinued.pdf` pp. 2, 12 & `Gear` §§2, 6–7, 10):**
  ```lean
  theorem lucasExec_eq_fib_add (n : ℕ) :
      lucasExec (n + 1) = FibonacciGearTransitions.fibExec n + FibonacciGearTransitions.fibExec (n + 2)
  /-- **Four-Step Lucas-Square Factorization (`IdeasConvoContinued.pdf` p. 2 & `Gear` §2):**
      `F_{n+4}^2 - F_n^2 = (F_n + 3 F_{n+1}) * (3 F_n + 3 F_{n+1}) = 3 * F_{n+2} * L_{n+2}`! -/
  theorem fib_four_step_sq_diff_eq_three_fib_mul_lucas (n : ℕ) :
      let a := FibonacciGearTransitions.fibExec n
      let b := FibonacciGearTransitions.fibExec (n + 1)
      FibonacciGearTransitions.fibExec (n + 4) ^ 2 - a ^ 2 = (a + 3 * b) * (3 * a + 3 * b) ∧
      FibonacciGearTransitions.fibExec (n + 4) ^ 2 - a ^ 2 =
        3 * FibonacciGearTransitions.fibExec (n + 2) * lucasExec (n + 2)
  /-- **Reflected Stream Multi-Step Jumps & 2/3-Step Persistence (`Gear` §§6–7):**
      `X_{n+2} - X_n = 2 F_{n+1}`, `X_{n+3} - X_n = 4 F_{n+1}`, and `X_{n+4} - X_n = 2 L_{n+2} = 6 F_{n+1} + 2 F_n`. -/
  theorem reflectedFibStream_jumps_and_persistence (p_0 : ℤ) (n : ℕ) :
      let X := reflectedFibStreamInt p_0
      X (n + 2) - X n = 2 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) ∧
      X (n + 3) - X n = 4 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) ∧
      X (n + 4) - X n = 2 * (lucasExec (n + 2) : ℤ) ∧
      2 * (lucasExec (n + 2) : ℤ) =
        6 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) + 2 * (FibonacciGearTransitions.fibExec n : ℤ)
  /-- **Unconditional Four-Step Lucas Escape Theorem (`IdeasConvoContinued.pdf` p. 2 & p. 12!):**
      For any odd prime `q` and integer `p_0`, `q ∣ X_n ∧ (q ∣ X_{n+2} ∨ q ∣ X_{n+3}) → q ∣ F_{n+1} ∧ ¬ (q ∣ X_{n+4})`
      without requiring `q^2 ∣ X_n`! -/
  theorem unconditional_four_step_lucas_escape {q n : ℕ} (p_0 : ℤ)
      (hq : Nat.Prime q) (hq_odd : q % 2 = 1)
      (h0 : (q : ℤ) ∣ reflectedFibStreamInt p_0 n)
      (h23 : (q : ℤ) ∣ reflectedFibStreamInt p_0 (n + 2) ∨
             (q : ℤ) ∣ reflectedFibStreamInt p_0 (n + 3)) :
      q ∣ FibonacciGearTransitions.fibExec (n + 1) ∧
      ¬ ((q : ℤ) ∣ reflectedFibStreamInt p_0 (n + 4))
  /-- **Stride-`h` Lucas Value & Open-Gap Recurrence (`IdeasConvoContinued.pdf` p. 2 & `Gear` §10):**
      `a_{j+2} = L_h * a_{j+1} - (-1)^h * a_j` and `g_{j+2} = L_h * g_{j+1} - (-1)^h * g_j + L_h - (-1)^h - 1`
      (specializing at `r = 6, h = 12, L_{12} = 322` to `g_{j+2} = 322 * g_{j+1} - g_j + 320`!). -/
  theorem fibStride_lucas_value_and_gap_recurrence (r h j : ℕ) (hh : 1 ≤ h) :
      let eps : ℤ := (-1 : ℤ) ^ h
      let Lh : ℤ := lucasExec h
      fibStrideValue r h (j + 2) = Lh * fibStrideValue r h (j + 1) - eps * fibStrideValue r h j ∧
      fibStrideOpenGap r h (j + 2) =
        Lh * fibStrideOpenGap r h (j + 1) - eps * fibStrideOpenGap r h j + Lh - eps - 1 ∧
      fibStrideOpenGap 6 12 (j + 2) = 322 * fibStrideOpenGap 6 12 (j + 1) - fibStrideOpenGap 6 12 j + 320
  theorem sq_eq_add_trapezoidWaveSum (A g : ℕ) :
      (A + g) * (A + g) = A * A + trapezoidWaveSum A (A + g)
  theorem diff_sq_eq_endpoints_add_two_mul_interiorGapSum (A d : ℕ) :
      (A + (d + 1)) * (A + (d + 1)) - A * A =
        (A + (A + (d + 1))) + 2 * interiorGapSum A (A + (d + 1))
  theorem add_sq_sub_sq_eq_mul (a g : ℕ) :
      (a + g) * (a + g) - a * a = g * (a + (a + g))
  ```

---

## `#046` — `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions`
- **Live Module:** [PseudoFibonacciGearTransitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PseudoFibonacciGearTransitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step231](file:///home/nothideokuze/NewMagik/ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean) & `5UP_Fibonacci_Gear_Equations` §§4, 5, 9, 11 (**Power-Gear Coordinate $Y_n = B_0 F_n^d$, Step Factorization $\Delta_n^{(d)} = B_0 F_{n-1}\sum F_{n+1}^{d-1-h} F_n^h$, Pseudo-Ranks $\rho_B(F_n^{2b}) = 1, \rho_A(F_n^{2b}) = b \cdot \Omega(F_n)$, and One-Step Exponent Promotion**).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.Evolution.FibonacciGearTransitions
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoFibonacciGearTransitions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- One-step prime-factor promotion on `IndexedRSC5Tuple` when multiplying by a prime `q`:
      tracks exact `(e = 0 → 1 → 2 → 3 → 4 → 2b+1 → 2b+2)` transitions (`IdeasConvoContinued.pdf` pp. 32–33). -/
  def promoteExponent5Tuple (oldExp : ℕ) (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple) :
      ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple :=
    let k' := I.k - ExactSpecies.PrimeEX.PrimeExDefinitions.linExp oldExp +
                ExactSpecies.PrimeEX.PrimeExDefinitions.linExp (oldExp + 1)
    let j' := I.j - ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd oldExp +
                ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd (oldExp + 1)
    let ell' := I.ell - ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp oldExp +
                  ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (oldExp + 1)
    let s' := I.s - ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd oldExp +
                ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd (oldExp + 1)
    let B' := I.B - ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp oldExp +
                ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (oldExp + 1)
    { k := k', j := j', j0 := j' - s', ell := ell', c0 := ell' - s', s := s', B := B' }

  /-- Power-gear coordinate `Y_n(B_0, d) = B_0 * F_n^d` and physical step `Δ_n^{(d)} = B_0 * (F_{n+1}^d - F_n^d)` (`Gear` §9). -/
  def powerGearCoord (B_0 d n : ℕ) : ℕ := B_0 * (FibonacciGearTransitions.fibExec n) ^ d
  def powerGearStep (B_0 d n : ℕ) : ℕ := powerGearCoord B_0 d (n + 1) - powerGearCoord B_0 d n
  ```
- **Exported Theorems:**
  ```lean
  theorem promoteExponent5Tuple_matches_indexedRSC5Of
      {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
      promoteExponent5Tuple
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q)
        (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n) =
      ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (n * q)
  theorem pseudoRankModelA_step_bound {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
      let r0 := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA
                  (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n)
      let r1 := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA
                  (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (n * q))
      r0 ≤ r1 ∧ r1 ≤ r0 + 1
  /-- **`Gear` §9 Power-Gear Step Factorization (`Δ_n^{(2)} = B_0 * F_{n-1} * F_{n+2}` for squares):** -/
  theorem powerGearStep_factorization_and_square_step (B_0 d n : ℕ) (hn : 2 ≤ n) :
      let F := FibonacciGearTransitions.fibExec
      powerGearStep B_0 d n =
        B_0 * F (n - 1) * (∑ h ∈ Finset.range d, F (n + 1) ^ (d - 1 - h) * F n ^ h) ∧
      powerGearStep B_0 2 n = B_0 * F (n - 1) * F (n + 2)
  /-- **`Gear` §5 Even-Power Pseudo-Rank Compression:** For `n ≥ 3` (`F_n ≥ 2`) and `b ≥ 1`,
      `F_n^{2b}` has Model B rank `ρ_B = 1` (`Chain-2 PseudoSquare`) and Model A rank `ρ_A = b * Ω(F_n)`. -/
  theorem even_power_fib_pseudoRanks {n b : ℕ} (hn : 3 ≤ n) (hb : 1 ≤ b) :
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of ((FibonacciGearTransitions.fibExec n) ^ (2 * b))
      ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 ∧
      ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I =
        b * Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (FibonacciGearTransitions.fibExec n)
  ```

---

## `#047` — `FlickerWaveform.Evolution.PseudoLucasLimiters`
- **Live Module:** [PseudoLucasLimiters.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PseudoLucasLimiters.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room pseudo-rank / squareorial Lucas envelope + `5UP_ExactSpecies_Flicker_RSC_Formulations` §9 (`F30`–`F32` pure `p^e` root-interval & minimum-separation cap `1 + ⌊(U - L)/Δ_e⌋` with `Δ_e = (q_min + 2)^e - q_min^e`).
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.Evolution.PseudoFibonacciGearTransitions
  public import FlickerWaveform.Evolution.LucasLimiters

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoLucasLimiters

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Maximum Chain-2 PseudoSquare hits `⌊√hi⌋ - ⌊√(lo - 1)⌋` on any positive interval `[lo, hi]`. -/
  def pseudoSquareIntervalCap (lo hi : ℕ) : ℕ :=
    Topologies.Domains.NaturalNumbers.isqrtExec hi -
      Topologies.Domains.NaturalNumbers.isqrtExec (lo - 1)

  /-- Minimum odd-prime power spacing `Δ_e(q_min) = (q_min + 2)^e - q_min^e` and `F32` spacing cap `1 + (U - L) / Δ_e`. -/
  def minOddPrimePowerStep (q_min e : ℕ) : ℕ := (q_min + 2) ^ e - q_min ^ e
  def purePowerSpacingCap (L U q_min e : ℕ) : ℕ := 1 + (U - L) / minOddPrimePowerStep q_min e
  ```
- **Exported Theorems (`F32` & Square/Cube Floors):**
  ```lean
  theorem chain2PseudoSquare_card_le_pseudoSquareIntervalCap {lo hi : ℕ} (hlo : 2 ≤ lo) :
      ((Finset.Icc lo hi).filter
        (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)).card ≤
      pseudoSquareIntervalCap lo hi
  theorem adjacent_square_gap_lucas_floor {m : ℕ} (hm : 1 ≤ m) :
      (m + 1) * (m + 1) - m * m = 2 * m + 1
  theorem adjacent_cube_gap_floor {m : ℕ} (hm : 1 ≤ m) :
      (m + 1) ^ 3 - m ^ 3 = 3 * m ^ 2 + 3 * m + 1
  /-- `F32`: For odd primes `p ≥ q_min ≥ 3` and `e ≥ 2`, `Δ_2(q_min) = 4 * q_min + 4`, and at most `purePowerSpacingCap L U q_min e`
      pure `p^e` values (`q_min ≤ p` odd prime) lie in `[L, U]`. -/
  theorem f32_odd_prime_power_spacing_cap {L U q_min e : ℕ}
      (hq3 : 3 ≤ q_min) (he2 : 2 ≤ e) (hLU : L ≤ U) :
      minOddPrimePowerStep q_min 2 = 4 * q_min + 4 ∧
      (((Finset.Icc q_min U).filter (fun p => Nat.Prime p ∧ p % 2 = 1 ∧ L ≤ p ^ e ∧ p ^ e ≤ U)).card ≤
        purePowerSpacingCap L U q_min e)
  ```

---

## `#048` — `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution`
- **Live Module:** [PnPlusOneFlickerEvolution.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **Master Stage 4C `P(n+1)` / `P_{next}(N)` Continuance Hub** uniting [PrefixWaveAndSegmentGenerator.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/PrefixWaveAndSegmentGenerator.lean), [Step24_PrimorialTransportFlickerPhaseBridge_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step24_PrimorialTransportFlickerPhaseBridge_v1.lean), [Step35_PrimePulsePrefixWaveFlickerAndPositiveSignature_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step35_PrimePulsePrefixWaveFlickerAndPositiveSignature_v1.lean), and [Step228_PrefixCosetPn1Continuance_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step228_PrefixCosetPn1Continuance_v1.lean) (`0` `omega` across all declarations!) + `IdeasConvoContinued.pdf` pp. 29–31:
  - **Inside-Prefix Continuance (`P(n+1)` V4–V5):** Unique-struck-copy `j_q(a) = (-a * W_n^{-1}) mod q`, survivor multiplication `(q - 1) * |U_{W_n}|`, and bilateral `pn1ClockCoset` `(q - ν_q(E)) * |C|`,
  - **Outside-Prefix / Factorial-Wave Continuance (`P(n+1)` V6–V9, V15):** Full-slot `u = c * W + a` wave clock `X ≡ -u * A^{-1} (mod q)` (`A=120, W=30, q=7, u=1 → X=6 → 721`), **exact next-prime LPF first-owner theorem (`factorial_nextPrime_first_owner`)**, **Multi-Prime Return Hierarchy `H_m = ∏ q_i` (`11, 143, 2431` at `N = 10`) & residual first-owner ledger `R_m(X) = |A_{N,X}| - B_{≤ q_m}(X)`**, and **same-phase (`X` vs. `X + q`) residual higher-owner separation** *(noting the October 7 `N=10, q=11` `60.5% / 64.9%` empirical drift reductions as finite audit context while formalizing the exact owner-layer cancellation theorem)*,
  - **Square-Frontier & Exponent-Depth Continuance (`P(n+1)` V12A–12C / Part II V5 & V10):** Active external-prime set `A(m) = {r > N prime : r^2 ≤ m}`, exact `p < m < q^2 → (Coprime m W_n ↔ Prime m)` certification, higher prime-power clocks `q^e ∣ (XA + u)`, pure `q^e = X_{q,e} A + u_{q,e}` placement, and periodic cofactor shift `q^e + kqA = q(q^{e-1} + kA)` (`343 = 7^3` vs. `1183 = 7 * 13^2`),
  - **Transported-Radius Flicker-Root & Clipped Bilateral Continuance (`P_n+1` Part II V6 & V9):** `lowerFlickerRoot` / `upperFlickerRoot`, opposing `±Δr * W_n^{-1}` step shift, invariant root sum `-2 * M_0 * W_n^{-1}`, unique strike per `q`-cycle, `∀ k` multi-cycle invariance, and `Step228` `clippedClockTrack_card`.
- **Exact Module Header:**
  ```lean
  module

  public import FlickerWaveform.Evolution.LucasLimiters
  public import FlickerWaveform.Evolution.PseudoLucasLimiters
  public import FlickerWaveform.VariableAnchor

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Stage transition package advancing Lighthouse `W_n = P_n#` to `W_{n+1} = p_{n+1} * P_n#`:
      replicates `U_{W_n}` `p_{n+1}` times, deletes the single modular-inverse struck copy `j_q(a) = (-a * W_n^{-1}) mod q`,
      and shifts the unobstructed pure-`P_A` square-frontier window from `p_{n+1}^2` to `p_{n+2}^2` (`IdeasConvoContinued.pdf` p. 29). -/
  structure PnPlusOneEvolutionStep where
    W_n : ℕ
    p_next : ℕ
    p_after : ℕ
    hW_pos : 2 ≤ W_n
    hp_next : Nat.Prime p_next
    hp_after : Nat.Prime p_after
    h_not_dvd : ¬ (p_next ∣ W_n)
    h_primes_lt : ∀ q : ℕ, Nat.Prime q → q ∣ W_n → q < p_next
    h_lt : p_next < p_after
    h_adj : ∀ m : ℕ, p_next < m → m < p_after → ¬ Nat.Prime m

  /-- Unique struck copy index `j_q(W_n, a) ∈ [0, q)` such that `q ∣ (a + j_q * W_n)` (`IdeasConvoContinued.pdf` pp. 29–30). -/
  def uniqueStruckCopyIndex (W_n q a : ℕ) : ℕ :=
    PrimeFlicker_Definitions.clockPhaseNat W_n q (a : ℤ)

  /-- **`P(n+1)` Version 12A: Complete Active External-Prime Set `A(N, m) = {r > N prime : r^2 ≤ m}`:** -/
  def activeExternalPrimes (N m : ℕ) : Finset ℕ :=
    ((Finset.Icc (N + 1) (Topologies.Domains.NaturalNumbers.isqrtExec m)).filter Nat.Prime)

  /-- **`P(n+1)` Version 9: Multi-Prime Return Distance `H_m = ∏_{q ∈ qs} q` (`11, 143, 2431` for `[11], [11,13], [11,13,17]`):** -/
  def multiPrimeReturnDistance (qs : List ℕ) : ℕ := qs.prod

  /-- **`P_n+1` Part II Version 9 (`Step24`): Transported-Radius Flicker Strike Roots on `M_t = M₀ + t * W_n`:** -/
  def lowerFlickerRoot {R : Type*} [CommRing R] (M₀ r invW : R) : R := (r - M₀) * invW
  def upperFlickerRoot {R : Type*} [CommRing R] (M₀ r invW : R) : R := (-r - M₀) * invW

  /-- **`P(n+1)` Version 10 (`Step228`): Bilateral `P_{n+1}`-Promoted Coset & Clipped Two-Rail Track:** -/
  def pn1BilateralClockCoset (C : Finset ℕ) (A E m : ℕ) : Finset ℕ :=
    PrefixCoset_Definition.promotedCosetFromTracks C A (fun a =>
      Finset.range m \
        {PrimeFlicker_Definitions.clockPhaseNat A m (a : ℤ),
         PrimeFlicker_Definitions.clockPhaseNat A m ((a : ℤ) - (E : ℤ))})

  def clippedBilateralClockTrack (A m : ℕ) (a E : ℤ) (t_0 J : ℕ) : Finset ℕ :=
    (Finset.Ico t_0 (t_0 + J)).filter (fun t =>
      ¬ ((m : ℤ) ∣ (A : ℤ) * (t : ℤ) + a) ∧ ¬ ((m : ℤ) ∣ (A : ℤ) * (t : ℤ) + a - E))
  ```
- **Exported Theorems (All Levels of `P(n+1)` Inside-Prefix & Outside-Wave Continuance):**
  ```lean
  theorem pnPlusOne_unique_struck_copy_iff (E : PnPlusOneEvolutionStep) {a j : ℕ}
      (ha : a ∈ Topologies.ModularTopologies.unitResidueFinset E.W_n)
      (hj : j < E.p_next) :
      (a + j * E.W_n) ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n) ↔
        j ≠ uniqueStruckCopyIndex E.W_n E.p_next a
  theorem pnPlusOne_survivor_card_evolution (E : PnPlusOneEvolutionStep) :
      (Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n)).card =
        (E.p_next - 1) * (Topologies.ModularTopologies.unitResidueFinset E.W_n).card
  theorem pnPlusOne_square_onset_lucas_jump (E : PnPlusOneEvolutionStep) :
      E.p_after * E.p_after - E.p_next * E.p_next =
        (E.p_after - E.p_next) * (E.p_next + E.p_after)
  /-- **`P(n+1)` Versions 5 & 12A (`Step35.next_prime_sq_window_coprime_iff_prime`):**
      Across `p < m < q * q`, `Nat.Coprime m W_n ↔ Nat.Prime m`, and every non-unit survivor in `U_{p_{n+1} * W_n}`
      below `p_{n+2}^2` is unconditionally in `UnifiedPrimeCarrier`! -/
  theorem pnPlusOne_square_frontier_certifies_primes
      (E : PnPlusOneEvolutionStep)
      (h_all_le : ∀ q : ℕ, Nat.Prime q → q ≤ E.p_next → q ∣ (E.p_next * E.W_n))
      {u : ℕ} (hu_mem : u ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n))
      (hu2 : 2 ≤ u) (hu_sq : u < E.p_after * E.p_after) :
      u ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  theorem pnPlusOne_first_nonUnit_survivor_is_p_after
      (E : PnPlusOneEvolutionStep)
      (h_all_le : ∀ q : ℕ, Nat.Prime q → q ≤ E.p_next → q ∣ (E.p_next * E.W_n))
      (h_lt_W : E.p_after < E.p_next * E.W_n) :
      E.p_after ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n) ∧
      ∀ m ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n), 2 ≤ m → E.p_after ≤ m
  /-- **`P(n+1)` Versions 6 & 7 (`Step35.factorial_nextPrime_first_owner` — Full-Slot Wave Clock & Exact First-Owner Law):**
      For full factorial slot `u = c * W + a` (`W ∣ A`, `Nat.Coprime u W`) and `q = P_{next}(N)` (`∀ r ≤ N prime, r ∣ W`):
      1. `q ∣ (X * A + u) ↔ X % q = PrimeFlicker_Definitions.clockPhaseNat A q (u : ℤ)` (recurring identically at `X + k * q`),
      2. Whenever `1 < X * A + u` and `q ∣ (X * A + u)`, `(X * A + u).minFac = q` (composite LPF-`q` first-owner when `q < X * A + u`, prime-self at `X * A + u = q`),
      3. Benchmark `A = 120, W = 30, q = 7, u = 1`: first strike at `X = 6` (`6 * 120 + 1 = 721 = 7 * 103`, `(721).minFac = 7`)! -/
  theorem fullSlot_wave_clock_and_nextPrime_first_owner
      {N A W q X k u : ℕ}
      (hWA : W ∣ A) (hA_cop : Nat.Coprime A q) (hu_cop : Nat.Coprime u W)
      (h_base : ∀ r : ℕ, Nat.Prime r → r ≤ N → r ∣ W)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q) :
      (q ∣ (X * A + u) ↔ X % q = PrimeFlicker_Definitions.clockPhaseNat A q (u : ℤ)) ∧
      (q ∣ ((X + k * q) * A + u) ↔ q ∣ (X * A + u)) ∧
      (1 < X * A + u → q ∣ (X * A + u) →
        (X * A + u).minFac = q ∧ (q < X * A + u → ¬ Nat.Prime (X * A + u))) ∧
      -- Closed via clock-phase uniqueness (`6 < 7 ∧ 120 * 6 + 1 = 7 * 103`, `0` `decide`):
      PrimeFlicker_Definitions.clockPhaseNat 120 7 1 = 6
  /-- **`P(n+1)` Versions 12B & 12C / Part II Version 10 (`Step35.pure_exponent_physical_placement` & Cofactor Shift):**
      For any external prime `q` (`Nat.Coprime A q`, `W ∣ A`, `Nat.Coprime q W`) and `e ≥ 1`:
      1. `q ^ e ∣ (X * A + u) ↔ X % (q ^ e) = PrimeFlicker_Definitions.clockPhaseNat A (q ^ e) (u : ℤ)`,
      2. Pure-power placement `q ^ e = (q ^ e / A) * A + (q ^ e % A)` lands in a Prefix-safe slot `Nat.Coprime (q ^ e % A) W`,
      3. Shifting by `k * q` waves transforms the cofactor via `((q ^ e / A) + k * q) * A + (q ^ e % A) = q * (q ^ (e - 1) + k * A)`
         (explaining why `343 = 2*120 + 103 = 7^3` `.C_A` and `1183 = 9*120 + 103 = 7 * 13^2` `.P_SQ` share LPF `7` & phase `2 mod 7`
         while differing in Exact Species!). -/
  theorem higher_power_clock_placement_and_species_cofactor_shift
      {A W q e X k u : ℕ}
      (hq : Nat.Prime q) (he1 : 1 ≤ e) (hWA : W ∣ A)
      (hA_cop : Nat.Coprime A q) (hqW_cop : Nat.Coprime q W) :
      (q ^ e ∣ (X * A + u) ↔
        X % (q ^ e) = PrimeFlicker_Definitions.clockPhaseNat A (q ^ e) (u : ℤ)) ∧
      (q ^ e / A) * A + (q ^ e % A) = q ^ e ∧
      Nat.Coprime (q ^ e % A) W ∧
      ((q ^ e / A) + k * q) * A + (q ^ e % A) = q * (q ^ (e - 1) + k * A)
  /-- **`P(n+1)` Versions 9 & 15 (Multi-Prime Return Hierarchy `H_m` & Aligned-Phase Residual Higher-Owner Separation):**
      1. Shifting `X ↦ X + multiPrimeReturnDistance qs` simultaneously preserves `(X * A + u) % q_i` for every `q_i ∈ qs`
         (`multiPrimeReturnDistance [11] = 11`, `[11, 13] = 143`, `[11, 13, 17] = 2431`), and
      2. At aligned waves `X` and `X + q` (`1 ≤ X`, `q < X * A + u`), the LPF-`q` first-owner slot masks coincide identically,
         so any survivor difference between Wave `X` and Wave `X + q` arises strictly from higher external primes `ℓ > q`! -/
  theorem multiPrime_return_and_aligned_residual_separation
      (qs : List ℕ) {N A W q X u : ℕ}
      (hWA : W ∣ A) (hu_cop : Nat.Coprime u W)
      (h_base : ∀ r : ℕ, Nat.Prime r → r ≤ N → r ∣ W)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q)
      (hq_gt : q < X * A + u) :
      (∀ q_i ∈ qs, ((X + multiPrimeReturnDistance qs) * A + u) % q_i = (X * A + u) % q_i) ∧
      multiPrimeReturnDistance [11, 13] = 143 ∧
      multiPrimeReturnDistance [11, 13, 17] = 2431 ∧
      (((X * A + u).minFac = q) ↔ (((X + q) * A + u).minFac = q))
  /-- **`P_n+1` Part II Versions 6 & 9 (`Step24` & `Step228` — Transported Flicker Roots & Bilateral Clipped/Full Continuance):** -/
  theorem transported_flicker_roots_and_bilateral_pn1_continuance
      {R : Type*} [CommRing R] {A E q t_0 J : ℕ} {M₀ r Δr invW : R} {C : Finset ℕ} (a : ℤ)
      (hA : 0 < A) (hq3 : 3 ≤ q) (hCop : Nat.Coprime A q) (hC : C ⊆ Finset.range A) :
      lowerFlickerRoot M₀ (r + Δr) invW - lowerFlickerRoot M₀ r invW = Δr * invW ∧
      upperFlickerRoot M₀ (r + Δr) invW - upperFlickerRoot M₀ r invW = -Δr * invW ∧
      lowerFlickerRoot M₀ r invW + upperFlickerRoot M₀ r invW = -2 * M₀ * invW ∧
      (pn1BilateralClockCoset C A E q).card = C.card * (q - if q ∣ E then 1 else 2) ∧
      (clippedBilateralClockTrack A q a (E : ℤ) t_0 J).card =
        J - (if (q : ℤ) ∣ (E : ℤ) then
               PrimeFlicker_Definitions.shiftedClockCountNat A q t_0 J a
             else
               PrimeFlicker_Definitions.shiftedClockCountNat A q t_0 J a +
               PrimeFlicker_Definitions.shiftedClockCountNat A q t_0 J (a - (E : ℤ)))
  ```
